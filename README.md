# DiGraph

A Lean 4 library for directed graphs stored in flat, unboxed arrays of 64-bit words.

`ArrayGraph` keeps all nodes and edges in two `UInt64` arrays, much as a C programmer would lay them out by hand.
The validity of every node is part of its type, so reading a node, its payload or its children needs no runtime bounds check and cannot fail.
Graphs may contain cycles, and traversals compile to tight native loops whose speed is close to that of an equivalent C program (see [Benchmark](#benchmark)).

The library is intended for performance-sensitive code such as term graphs, IRs and dependency graphs, where `Array (Node)` with one heap object per node is too slow.

## Features

- **Flat memory layout.**
  A node is a fixed-size record in one array; its children are a contiguous range in a second array.
  Nothing is boxed.
- **Checked by types, not at runtime.**
  A `Node g` can only be a valid node of graph `g`, and the invariants of `ArrayGraph` guarantee that its children are valid nodes too.
- **Machine-word arithmetic.**
  All ids, sizes, indices and loop counters are `UInt64`.
  `Nat` only occurs in proofs, which are erased at runtime.
- **Persistent, and in place when possible.**
  Adding a node returns a new graph.
  If the old graph is no longer used, its arrays are extended in place, in amortized constant time per word written.
- **Cycles.**
  Nodes created with `newMutable` have children that can be set after creation.
- **Fast traversals.**
  `foldReachable` visits every node reachable from a set of roots once, breadth first or depth first, without allocating anything besides the visited set and the work list.

## Requirements

- Lean `v4.36.0` (pinned in `lean-toolchain`; installed automatically by `elan`).
- No dependencies besides the Lean core library.
- A little-endian 64-bit target (x86-64 or arm64): the array primitives are implemented in inline C.

## Getting started

Build the library and run the tests:

```sh
lake build
lake test
```

To use DiGraph from another Lake project, add it to that project's `lakefile.lean`:

```lean
require DiGraph from git "https://github.com/shack/digraph.git" @ "main"
```

and `import DiGraph` in your code.

Because some functions are implemented as inline C (`@[extern]`), the interpreter cannot run them.
The library sets `precompileModules := true`, so `#eval` and `#guard` still work in the editor.

## Example

```lean
import DiGraph

open ArrayGraph

/-- Graphs whose nodes carry one 64-bit payload word. -/
abbrev G := ArrayGraph 1

/-- The term graph of `f(a, b, a)`: two leaves and a root that shares `a`. -/
def fab : Option ((g : G) × Node g) := do
  let r1 ← (ArrayGraph.empty 1).new 1 #[] #v[100]      -- leaf a: data 1, payload 100
  let r2 ← r1.graph.new 2 #[] #v[200]                  -- leaf b: data 2, payload 200
  let a := r1.val.lift r2.ext                          -- a, as a node of the larger graph
  let r3 ← r2.graph.new 3 #[a, r2.val, a] #v[300]      -- f(a, b, a)
  return ⟨r3.graph, r3.val⟩

#guard match fab with
  | some ⟨g, f⟩ =>
    f.arity g == 3 &&
    (f.children g).map g (·.data g) == #[1, 2, 1] &&
    f.foldReachable g 0 (fun s n => s + n.payload g 0) == 600   -- each node once
  | none => false
```

Since a `Node g` is tied to the graph `g`, adding a node returns an `Extended g α` with three parts:

- `r.graph`: the new graph;
- `r.val`: the new node (or, for `newMutable`, a writable view of its children);
- `r.ext : g.Extends r.graph`: a proof that lets you move nodes of the old graph into the new one with `n.lift r.ext`, at no runtime cost.

Adding a node returns `Option`, because it fails if a node has more than 255 children or if the arrays would outgrow `UInt64` ids.

More examples, including cyclic graphs, unboxed node arrays and traversal orders, are in [`DiGraphTest/Graph.lean`](DiGraphTest/Graph.lean).

## Memory layout

An `ArrayGraph payloadSize` consists of two `U64Array`s:

```
nodes:     … | header | children ptr | payload[0] … payload[payloadSize-1] | …
                  ▲            │
   node id ───────┘            ▼
children:  … | child id | child id | … |          (arity consecutive entries)
```

- A node's id is the offset of its record in `nodes`; every record has `2 + payloadSize` words.
- The header packs 56 bits of user data and the 8-bit arity: `data <<< 8 ||| arity`.
- The children pointer is the position of the node's first child in `children`.
- `payloadSize` is part of the type, so the payload length is checked at compile time.

## API overview

| Module | Contents |
| --- | --- |
| `DiGraph.Graph` | `ArrayGraph`, `Node` (`data`, `arity`, `payload`, `children`), `Children` (indexing, `for`, `foldl`, `map`, `any`, `all`) |
| | Building: `empty`, `new`, `newOfNodeArray`, `newWith`, `newMutable`, `MutChildren.set`, `Node.lift`, `node?` |
| | `NodeArray`: unboxed arrays of nodes, e.g. for work lists |
| | `NodeMarks`: one mark byte per node, e.g. for visited sets |
| | `foldReachable` (`.bfs` or `.dfs`) |
| `DiGraph.UInt64Array` | `U64Array`: flat `UInt64` array with `UInt64` indices, implemented in C, with a Lean reference model for proofs |
| | `U64Subarray`: views (`a[i...<j]`) |
| | `ByteArray.uget64`, `uset64`, `zeros`: byte access with `UInt64` indices |
| | `u64_omega`: `omega` for `UInt64` arithmetic, for the bounds proofs that `UInt64` indexing needs |

### How the C primitives are trusted

`U64Array.size`, `empty`, `push`, `get`, `set`, `pop` and `zeros` are implemented as inline C in their `@[extern]` attributes.
Each also has a Lean body that serves as its reference model: the lemmas about `U64Array` (e.g. `get_push`, `get_set`) are proved from the model, and the C code must agree with it.
This agreement is the trusted part of the library; everything above it is checked by Lean.

## Performance notes

- **Use graphs linearly.**
  Do not use the old graph after adding a node, not even in an error branch.
  Otherwise its arrays are shared, `new` has to copy them, and building a graph becomes quadratic.
- **Prefer `newOfNodeArray` to `new` in hot loops.**
  `new` takes an `Array (Node g)` and a `Vector`, which are boxed.
  `newOfNodeArray` takes an unboxed `NodeArray` and a payload function.
- **Prefer `foldReachable` to hand-written traversals.**
  In a `do` loop, mutable variables live in a tuple that is unpacked and repacked in every iteration, and a `UInt64` in that tuple is boxed.
  `foldReachable` keeps all of its state in unboxed arguments of a single loop.

## Benchmark

`bench/` builds the same random DAG in Lean and in plain C (same PRNG, same memory layout) and runs the same traversals; the checksums must agree.

```sh
bench/run.sh [nodes] [children per node] [roots]     # defaults: 1000000 4 5
```

Results with the defaults on an Apple M1 Max (one run; times vary by a millisecond or so between runs):

| Variant | Lean | C |
| --- | ---: | ---: |
| Build with `new` (boxed) | 154.5 ms | |
| Build with `newOfNodeArray` | 26.0 ms | 15 ms |
| BFS, hand-written, `Array` work list | 13.3 ms | |
| BFS, hand-written, `NodeArray` work list | 10.1 ms | |
| BFS, `foldReachable` | 5.0 ms | 6 ms |
| DFS, hand-written, `NodeArray` stack | 8.0 ms | |
| DFS, `foldReachable` | 4.7 ms | 5 ms |

The C version reports whole milliseconds.
`bench/bench.c` can also emulate some of the Lean version's overheads (`CFLAGS=-DRTDIV` or `-DGROW`, see the comment at the top of the file).

## Project layout

```
DiGraph.lean               library root
DiGraph/UInt64Array.lean   U64Array, U64Subarray, u64_omega
DiGraph/Graph.lean         ArrayGraph, nodes, construction, NodeArray, NodeMarks, traversals
DiGraphTest/               examples and tests (#guard, checked at build time)
bench/                     Lean vs. C benchmark
```

The tests are `#guard` commands that are checked when `DiGraphTest` is compiled, so `lake test` fails with a build error if a test fails.
