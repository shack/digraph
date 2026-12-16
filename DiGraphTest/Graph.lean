import DiGraph.Graph

/-!
# Examples and tests: `ArrayGraph`

Graph operations are persistent: adding a node returns a *new* graph. Because a `Node g` is tied
to its graph `g` (its validity is part of its type), adding nodes returns an
`Extended g α` with
* `r.graph`: the new graph,
* `r.val`: the new node (or, for `newMutable`, a writable view of its children),
* `r.ext : g.Extends r.graph`, used to move nodes of the old graph into the new one:
  `n.lift r.ext`. Several steps combine with `Extends.trans`.

`new` and `newMutable` return `Option`; they fail only for more than 255 children or if the
arrays outgrow `UInt64` ids. The examples below use `Option`'s `do` notation for this.
-/

namespace DiGraphTest.GraphExamples

open ArrayGraph

/-- Graphs whose nodes carry one payload word. -/
abbrev G := ArrayGraph 1

/-! ## An immutable DAG -/

/-- The term graph of `f(a, b, a)`: leaves `a` (data 1) and `b` (data 2), root `f` (data 3).
The payload of each node is `100 * data`. Note how `a` is lifted into the graph that also
contains `b`. -/
def fab : Option ((g : G) × Node g) := do
  let r1 ← (ArrayGraph.empty 1).new 1 #[] #v[100]        -- a
  let r2 ← r1.graph.new 2 #[] #v[200]                    -- b
  let a := r1.val.lift r2.ext
  let b := r2.val
  let r3 ← r2.graph.new 3 #[a, b, a] #v[300]             -- f(a, b, a)
  return ⟨r3.graph, r3.val⟩

#guard match fab with
  | some ⟨g, f⟩ =>
    f.data g == 3 && f.arity g == 3 && f.payload g 0 == 300
  | none => false

/- The children of a node, as a view: `size`, `c[i]`, `map`, `foldl`, `for` loops, …
Sizes, arities and indices are `UInt64`. -/
#guard match fab with
  | some ⟨g, f⟩ =>
    let c := f.children g
    c.size g == 3 &&
    c.map g (·.data g) == #[1, 2, 1] &&                   -- children in order
    c.foldl g (fun s n => s + n.payload g 0) 0 == 400 &&
    (if h : (1 : UInt64) < c.n.arity g then c[(1 : UInt64)].data g == 2 else false) &&
    -- shared children are the same node
    (c.map g (·.id))[0]! == (c.map g (·.id))[2]!
  | none => false

/- Leaves have no children. -/
#guard match fab with
  | some ⟨g, f⟩ => (f.children g).all g (fun n => n.arity g == 0)
  | none => false

/-- Sum of `data` over all paths below `n` (a tree view of the DAG; fine for acyclic graphs). -/
def treeSum {g : G} (fuel : Nat) (n : Node g) : UInt64 :=
  match fuel with
  | 0 => 0
  | fuel + 1 => n.data g + (n.children g).foldl g (fun s c => s + treeSum fuel c) 0

#guard match fab with
  | some ⟨_, f⟩ => treeSum 10 f == 3 + 1 + 2 + 1
  | none => false

/-! ## Persistence -/

/- Adding nodes does not change the old graph. -/
#guard Id.run do
  let some r1 := (ArrayGraph.empty 1).new 1 #[] #v[0] | return false
  let some r2 := r1.graph.new 2 #[r1.val] #v[0] | return false
  -- one node record = header, children pointer, 1 payload word
  return r1.graph.nodes.size == 3 && r2.graph.nodes.size == 6 &&
    r1.graph.children.size == 0 && r2.graph.children.size == 1

/-! ## Cycles via mutable nodes -/

/- `newMutable` allocates the children, which initially point to the node itself. -/
#guard Id.run do
  let some r := (ArrayGraph.empty 1).newMutable 7 2 #v[0] | return false
  let m := r.val                                         -- `MutChildren r.graph`
  return m.size r.graph == 2 && (m.toChildren.map r.graph (·.id)) == #[m.n.id, m.n.id]

/-- Two mutable nodes `x` and `y` pointing to each other: `x → y → x`.
Each `set` yields a new graph, so the views are threaded through the steps. -/
def xyCycle : Option ((g : G) × Node g × Node g) := do
  let rx ← (ArrayGraph.empty 1).newMutable 10 1 #v[0]    -- x, one child
  let ry ← rx.graph.newMutable 20 1 #v[0]                -- y, one child
  let x := rx.val.lift ry.ext
  let y := ry.val
  if hx : 0 < x.n.arity ry.graph then
    let r1 := x.set ry.graph 0 hx y.n                    -- x.child[0] := y
    let y1 := y.lift r1.ext
    if hy : 0 < y1.n.arity r1.graph then
      let r2 := y1.set r1.graph 0 hy (r1.val.n)          -- y.child[0] := x
      return ⟨r2.graph, (r1.val.lift r2.ext).n, r2.val.n⟩
    else none
  else none

/-- Follow child 0 `k` times. -/
def follow {g : G} : Nat → Node g → Node g
  | 0, n => n
  | k + 1, n => if h : 0 < n.arity g then follow k ((n.children g)[(0 : UInt64)]'h) else n

#guard match xyCycle with
  | some ⟨g, x, y⟩ =>
    (follow 1 x).data g == 20 && (follow 2 x).id == x.id && (follow 5 y).data g == 10
  | none => false

/-- Number of nodes reachable from `start`, following all children. `foldReachable` visits each
reachable node once, so this works with cycles. -/
def reachable {g : G} (start : Node g) : Nat :=
  start.foldReachable g 0 fun k _ => k + 1

#guard match xyCycle with
  | some ⟨_, x, _⟩ => reachable x == 2
  | none => false

#guard match fab with
  | some ⟨_, f⟩ => reachable f == 3
  | none => false

/- Immutable nodes can point into a cycle; the cycle's nodes stay mutable. -/
#guard Id.run do
  let some ⟨g, x, _⟩ := xyCycle | return false
  let some r := g.new 30 #[x] #v[0] | return false
  return reachable r.val == 3

/-! ## Unboxed node arrays and allocation-free construction

A `NodeArray g` stores nodes as their ids (8 bytes each, no boxing). It serves as a work list for
traversals and as the children of `newOfNodeArray`, which takes the payload as a function of the
(`UInt64`) payload index. -/

/- The same `f(a, b, a)`, built with `newOfNodeArray`. -/
def fab' : Option ((g : G) × Node g) := do
  let r1 ← (ArrayGraph.empty 1 3 3).newOfNodeArray 1 (NodeArray.empty _) (fun _ _ => 100)
  let r2 ← r1.graph.newOfNodeArray 2 (NodeArray.empty _) (fun _ _ => 200)
  let a := r1.val.lift r2.ext
  let kids := ((NodeArray.empty _ 3).push _ a).push _ r2.val |>.push _ a
  let r3 ← r2.graph.newOfNodeArray 3 kids (fun _ _ => 300)
  return ⟨r3.graph, r3.val⟩

#guard match fab, fab' with
  | some ⟨g, f⟩, some ⟨g', f'⟩ =>
    g.nodes.size == g'.nodes.size && f.id == f'.id && f'.data g' == 3 && f'.payload g' 0 == 300 &&
    (f.children g).toArray g == (f'.children g').toArray g'
  | _, _ => false

/-! ## Traversals

`foldReachable` visits every node reachable from the roots once, breadth first (`.bfs`, the
default) or depth first (`.dfs`). It compiles to a single loop with an unboxed work list and a
`NodeMarks` visited set. -/

/-- The `data` of the reachable nodes, in visiting order. -/
def order {g : G} (root : Node g) (o : TraversalOrder) : Array UInt64 :=
  root.foldReachable g #[] (fun out n => out.push (n.data g)) o

-- `f(a, b, a)`: `f` first; BFS visits the children in order, DFS from the last one
#guard match fab' with
  | some ⟨_, f⟩ => order f .bfs == #[3, 1, 2] && order f .dfs == #[3, 2, 1]
  | none => false

/-- A chain `x₁ → x₂ → x₃` plus a shortcut `x₁ → x₃`, and `r → (x₁, x₃)`. -/
def chain : Option ((g : G) × Node g) := do
  let r3 ← (ArrayGraph.empty 1).new 3 #[] #v[0]
  let r2 ← r3.graph.new 2 #[r3.val] #v[0]
  let x3 := r3.val.lift r2.ext
  let r1 ← r2.graph.new 1 #[r2.val, x3] #v[0]
  let x3 := x3.lift r1.ext
  let r0 ← r1.graph.new 0 #[r1.val, x3] #v[0]
  return ⟨r0.graph, r0.val⟩

#guard match chain with
  | some ⟨_, r⟩ => order r .bfs == #[0, 1, 3, 2] && order r .dfs == #[0, 3, 1, 2]
  | none => false

/- Several roots, given as a `NodeArray` (duplicates are visited once). -/
#guard match xyCycle with
  | some ⟨g, x, y⟩ =>
    g.foldReachable (((NodeArray.empty g).push g y).push g x |>.push g y) #[]
      (fun out n => out.push (n.data g)) == #[20, 10]
  | none => false

/- Reading the children one by one with a `UInt64` index. -/
#guard match fab with
  | some ⟨g, f⟩ => Id.run do
    let c := f.children g
    let mut ids := #[]
    let mut i : UInt64 := 0
    while h : i < c.n.arity g do
      ids := ids.push (c[i]'h).id
      i := i + 1
    return ids == c.toArray g
  | none => false

/- `NodeMarks`: one mark per node, e.g. the visited set of a traversal. -/
#guard match fab with
  | some ⟨g, f⟩ =>
    if h : 0 < f.arity g then
      let m := NodeMarks.empty g
      let a := (f.children g)[(0 : UInt64)]'h
      let m' := m.mark g a
      !m.isMarked g a && m'.isMarked g a && !m'.isMarked g f
    else false
  | none => false

/-! ## Failure cases -/

/- At most 255 children (the arity is stored in 8 bits). -/
#guard Id.run do
  let some r := (ArrayGraph.empty 1).new 0 #[] #v[0] | return false
  return (r.graph.new 0 (Array.replicate 255 r.val) #v[0]).isSome &&
    (r.graph.new 0 (Array.replicate 256 r.val) #v[0]).isNone

/-! ## Reasoning about graphs -/

/-- Lifting keeps the node id. -/
example {g g' : G} (h : g.Extends g') (n : Node g) : (n.lift h).id = n.id := rfl

/-- Extensions compose. -/
example {g₁ g₂ g₃ : G} (n : Node g₁) (h₁ : g₁.Extends g₂) (h₂ : g₂.Extends g₃) :
    Node g₃ := n.lift (h₁.trans h₂)

/-- The payload length is part of the type: this does not typecheck for a graph with one
payload word.

`example := (ArrayGraph.empty 1).new 0 #[] #v[1, 2]` -/
example : Option (Extended (ArrayGraph.empty 2) Node) := (ArrayGraph.empty 2).new 0 #[] #v[1, 2]

end DiGraphTest.GraphExamples
