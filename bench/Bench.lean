import DiGraph.Graph

/-!
# BFS/DFS benchmark: `ArrayGraph` vs. plain C (`bench/bench.c`)

Both programs build the same random graph (same PRNG, same memory layout) and run the same
traversals in the same order, so their checksums must agree.

Graph: `N` nodes, one payload word each. Node `i > 0` has `D` children, chosen uniformly among the
nodes `0 … i-1` (a DAG, like a term graph built bottom-up). Traversals start from the last
`R` nodes and count the reachable nodes and sum their payloads.

Lean variants:
* build (boxed): `new` with an `Array (Node g)` of children and a `Vector` payload
* build: `newOfNodeArray` with a `NodeArray` (unboxed) and a payload function, in a
  tail-recursive loop
* all sizes, indices and loop counters are `UInt64` (except the `Nat` index of the boxed BFS
  queue, an `Array`)
* both builders preallocate the graph's arrays (`ArrayGraph.empty 1 n (n * d)`), like the C code
* bfs (boxed): work list `Array (Node g)` (one heap object per queued node)
* bfs / dfs: work list `NodeArray g`
* bfs / dfs (boxed, plain): `do` notation, iterating over the children with
  `for c in n.children g do …`
* bfs / dfs (library): `foldReachable`, the library traversal, a single tail-recursive function
  per traversal order that compiles to a C loop
* all traversals keep the visited set in a `NodeMarks g` (one byte per node)

Why the library variants are faster: in a `do` loop, the mutable variables are a nested
tuple of heap objects that is unpacked and repacked (with uniqueness checks) in every iteration;
a `UInt64` in it (the BFS `head`) is boxed, i.e. allocated per iteration; and the children loop is
a separate function that returns the updated work list and visited set as another tuple. In the
library's loops, all of the state is in unboxed arguments.
-/

open ArrayGraph

abbrev G := ArrayGraph 1

instance : Inhabited G := ⟨ArrayGraph.empty 1⟩

/-- splitmix64 -/
@[inline] def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- Words per node record: header, children pointer, 1 payload word. -/
def recSize : UInt64 := 3

-- Note for both builders: the old `g` must not be used after `new`, not even in the failure case
-- (and an early `return` here would keep it alive as part of the loop state). Otherwise its
-- arrays are still shared during `new`, which then has to copy them: quadratic instead of linear
-- build time. Also, the random numbers are reduced with `UInt64` arithmetic: `r.toNat % i` would
-- turn every `r ≥ 2^63` into a heap-allocated big number.

/-- Build with `new`: boxed children array and payload vector. -/
@[noinline] def buildBoxed (n d : UInt64) : G := Id.run do
  let mut g := ArrayGraph.empty 1 n (n * d)
  let mut s : UInt64 := 42
  for i in (0 : UInt64)...<n do
    let mut kids : Array (Node g) := Array.emptyWithCapacity d.toNat
    if i > 0 then
      for _ in (0 : UInt64)...<d do
        let (r, s') := next s
        s := s'
        if let some k := g.node? (recSize * (r % i)) then
          kids := kids.push k
    let (r, s') := next s
    s := s'
    match g.new i kids #v[r % 1000] with
    | some res => g := res.graph
    | none => g := ArrayGraph.empty 1
  return g

/-- The loop of `build`: one tail-recursive function, so that it compiles to a C loop with the
PRNG state `s` unboxed. (In a `do` block, the loop state is a tuple, in which a `UInt64` is boxed:
one allocation per random number.) `j` counts the children of node `i` collected in `kids`.
(`partial`: with `termination_by`, elaboration of this definition does not finish in Lean 4.36.) -/
partial def buildLoop (n d : UInt64) (g : G) (i j : UInt64) (s : UInt64) (kids : NodeArray g) : G :=
  if i < n then
    if j < d ∧ 0 < i then
      let (r, s) := next s
      match g.node? (recSize * (r % i)) with
      | some k => buildLoop n d g i (j + 1) s (kids.push g k)
      | none => buildLoop n d g i (j + 1) s kids
    else
      let (r, s) := next s
      match g.newOfNodeArray i kids (fun _ _ => r % 1000) with
      | some res => buildLoop n d res.graph (i + 1) 0 s (NodeArray.empty res.graph d)
      | none => ArrayGraph.empty 1
  else g

/-- Build with `newOfNodeArray`: unboxed children, payload function, tight loop. -/
@[noinline] def build (n d : UInt64) : G :=
  let g := ArrayGraph.empty 1 n (n * d)
  buildLoop n d g 0 0 42 (NodeArray.empty g d)

structure Result where
  count : UInt64 := 0
  sum : UInt64 := 0

/-- BFS with a boxed work list (an `Array`, hence the `Nat` head index). -/
@[noinline] def bfsBoxed (g : G) (root : Node g) : Result := Id.run do
  let mut visited := (NodeMarks.empty g).mark g root
  let mut queue : Array (Node g) := #[root]
  let mut head := 0
  let mut res : Result := {}
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    res := { count := res.count + 1, sum := res.sum + n.payload g 0 }
    for c in n.children g do
      if !visited.isMarked g c then
        visited := visited.mark g c
        queue := queue.push c
  return res

/-- BFS with an unboxed work list. -/
@[noinline] def bfs (g : G) (root : Node g) : Result := Id.run do
  let mut visited := (NodeMarks.empty g).mark g root
  let mut queue : NodeArray g := (NodeArray.empty g 1024).push g root
  let mut head : UInt64 := 0
  let mut res : Result := {}
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    res := { count := res.count + 1, sum := res.sum + n.payload g 0 }
    for c in n.children g do
      if !visited.isMarked g c then
        visited := visited.mark g c
        queue := queue.push g c
  return res

/-- DFS (explicit stack, mark on push) with an unboxed stack. -/
@[noinline] def dfs (g : G) (root : Node g) : Result := Id.run do
  let mut visited := (NodeMarks.empty g).mark g root
  let mut stack : NodeArray g := (NodeArray.empty g 1024).push g root
  let mut res : Result := {}
  while h : 0 < stack.size do
    let n := stack.back g h
    stack := stack.pop g
    res := { count := res.count + 1, sum := res.sum + n.payload g 0 }
    for c in n.children g do
      if !visited.isMarked g c then
        visited := visited.mark g c
        stack := stack.push g c
  return res

/-- BFS with the library traversal `foldReachable`. -/
@[noinline] def bfsLib (g : G) (root : Node g) : Result :=
  root.foldReachable g {} fun r n => { count := r.count + 1, sum := r.sum + n.payload g 0 }

/-- DFS with the library traversal `foldReachable`. -/
@[noinline] def dfsLib (g : G) (root : Node g) : Result :=
  root.foldReachable g {} (fun r n => { count := r.count + 1, sum := r.sum + n.payload g 0 }) .dfs

def ms (t0 t1 : Nat) : String :=
  let t := (t1 - t0) / 100000
  s!"{t / 10}.{t % 10} ms"

def timeIt (name : String) (g : G) (roots : Array (Node g)) (f : (g : G) → Node g → Result) :
    IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut count : UInt64 := 0
  let mut sum : UInt64 := 0
  for r in roots do
    let res := f g r
    count := count + res.count
    sum := sum + res.sum
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {ms t0 t1}  (visited {count}, checksum {sum})"

def timeBuild (name : String) (f : UInt64 → UInt64 → G) (n d : UInt64) : IO G := do
  let t0 ← IO.monoNanosNow
  let g := f n d
  -- force construction before stopping the clock
  let edges := g.children.size
  let t1 ← IO.monoNanosNow
  IO.println s!"{name}: {ms t0 t1}  ({g.nodes.size / 3} nodes, {edges} edges)"
  return g

def main (args : List String) : IO Unit := do
  let n := ((args[0]? >>= String.toNat?).getD 1000000).toUInt64
  let d := ((args[1]? >>= String.toNat?).getD 4).toUInt64
  let rs := (args[2]? >>= String.toNat?).getD 5
  let gb ← timeBuild "lean  build (boxed)" buildBoxed n d
  let g ← timeBuild "lean  build        " build n d
  if gb.children.size != g.children.size then IO.println "MISMATCH between builders"
  let roots := (List.range rs).toArray.filterMap fun k => g.node? (recSize * (n - 1 - k.toUInt64))
  timeIt "lean  bfs (boxed)  " g roots bfsBoxed
  timeIt "lean  bfs          " g roots bfs
  timeIt "lean  bfs (library)" g roots bfsLib
  timeIt "lean  dfs          " g roots dfs
  timeIt "lean  dfs (library)" g roots dfsLib
