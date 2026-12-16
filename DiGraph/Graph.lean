import DiGraph.UInt64Array

/-!
# `ArrayGraph`: directed graphs in flat arrays

Layout: `nodes` is a sequence of node records of `nodeSize payloadSize` words each,
`[header][children ptr][payload …]`, where the header is `data <<< 8 ||| arity`. The children of a
node are the `arity` consecutive entries of `children` starting at its children ptr; each entry is
the id (offset into `nodes`) of the child's record. Cycles are allowed.

All runtime computation uses `UInt64`: ids, positions, sizes, arities, indices and loop counters.
`Nat` only occurs in propositions (bounds proofs and invariants), which are erased at runtime, and
in the `Array`/`Vector` arguments of `new`. The size of a node record, which depends on the type
parameter `payloadSize : Nat`, is stored in the graph as `recordSize : UInt64` for this reason.

Contents:
* `ArrayGraph.Raw`: access to the fields of node records in a raw `nodes` array (used to state the
  invariants of `ArrayGraph`)
* `ArrayGraph`, `Node`, `Children`: the graph, its nodes, and the view of a node's children
* `empty`, `new`, `newOfNodeArray`, `newWith`, `newMutable`, `MutChildren.set`: building graphs
* `NodeArray`: unboxed arrays of nodes (work lists); `NodeMarks`: one mark byte per node
* `foldReachable`: BFS/DFS over the nodes reachable from given roots
-/

namespace ArrayGraph

-- payloadSize is in 64-bit units, so a payloadSize of 2 means 128 bits of payload
abbrev nodeSize (n : Nat) := 2 + n

/-- `u64_omega`, after unfolding `nodeSize` (which `omega` treats as an atom). -/
scoped macro "graph_omega" : tactic =>
  `(tactic| ((try simp only [ArrayGraph.nodeSize] at *) <;> u64_omega))

/-- `id` is the start of a node record in `nodes`. -/
structure NodeIdValid (payloadSize : Nat) (nodes : U64Array) (id : UInt64) : Prop where
  bound : id.toNat + nodeSize payloadSize ≤ nodes.size.toNat
  aligned : id.toNat % nodeSize payloadSize = 0

variable {payloadSize : Nat}

/-- Validity of a node id only depends on the size of `nodes`. -/
theorem NodeIdValid.mono {nodes nodes' : U64Array} {id : UInt64}
    (hs : nodes.size.toNat ≤ nodes'.size.toNat)
    (hid : NodeIdValid payloadSize nodes id) : NodeIdValid payloadSize nodes' id :=
  ⟨Nat.le_trans hid.bound hs, hid.aligned⟩

/-! ## Raw node records -/

namespace Raw

theorem field_lt {nodes : U64Array} {id : UInt64} (hid : NodeIdValid payloadSize nodes id)
    (off : UInt64) (hoff : off.toNat < nodeSize payloadSize) : id + off < nodes.size := by
  have := hid.bound; u64_omega

/-- Word `off` of the node record at `id`. -/
@[inline] def field (nodes : U64Array) (id : UInt64) (hid : NodeIdValid payloadSize nodes id)
    (off : UInt64) (hoff : off.toNat < nodeSize payloadSize) : UInt64 :=
  nodes.get (id + off) (field_lt hid off hoff)

@[inline] def header (nodes : U64Array) (id : UInt64) (hid : NodeIdValid payloadSize nodes id) :=
  field nodes id hid 0 (by graph_omega)

@[inline] def childrenPtr (nodes : U64Array) (id : UInt64) (hid : NodeIdValid payloadSize nodes id) :=
  field nodes id hid 1 (by graph_omega)

@[inline] def headerArity (header : UInt64) : UInt64 := header &&& 0xff
@[inline] def headerData (header : UInt64) : UInt64 := header >>> 8
@[inline] def mkHeader (arity : UInt8) (data : UInt64) : UInt64 := (data <<< 8) ||| arity.toUInt64

private theorem or_eq_add (x b : Nat) (hx : x % 256 = 0) (hb : b < 256) : x ||| b = x + b := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := 8) (by simpa using hb) (x / 256)
  have e : 2 ^ 8 * (x / 256) = x := by omega
  rw [e] at h
  exact h.symm

theorem arity_mkHeader (a : UInt8) (d : UInt64) : (headerArity (mkHeader a d)).toNat = a.toNat := by
  have ha := a.toNat_lt
  simp only [headerArity, mkHeader, UInt64.toNat_and, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
  rw [or_eq_add _ _ (by simp <;> omega) (by simpa using ha)]
  rw [show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem headerArity_lt (h : UInt64) : (headerArity h).toNat < 256 := by
  simp only [headerArity, UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Reading a field of a node that lies in a prefix on which two arrays agree. -/
theorem field_congr {nodes nodes' : U64Array} {id : UInt64}
    (hid : NodeIdValid payloadSize nodes id) (hid' : NodeIdValid payloadSize nodes' id)
    (hagree : ∀ k (hk : k < nodes.size) (hk' : k < nodes'.size), nodes'.get k hk' = nodes.get k hk)
    (off : UInt64) (hoff : off.toNat < nodeSize payloadSize) :
    field nodes' id hid' off hoff = field nodes id hid off hoff :=
  hagree _ _ _

end Raw

/-- Consecutive multiples of `n`. -/
private theorem add_le_of_mod_eq_zero {a b n : Nat} (ha : a % n = 0) (hb : b % n = 0)
    (h : a < b) : a + n ≤ b := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  have : q < r := Nat.lt_of_mul_lt_mul_left h
  have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt this)
  simp only [Nat.mul_succ] at this
  omega

end ArrayGraph

open ArrayGraph in
structure ArrayGraph (payloadSize : Nat) where
  nodes : U64Array
  children : U64Array
  /-- Words per node record, `nodeSize payloadSize`, as a `UInt64` for runtime arithmetic. -/
  recordSize : UInt64
  hrecord : recordSize.toNat = nodeSize payloadSize
  /-- Every entry of `children` is the id of a node record in `nodes`. -/
  hkids : ∀ i (hi : i < children.size), NodeIdValid payloadSize nodes (children.get i hi)
  /-- Every node's children range lies inside `children`. -/
  hrange : ∀ id (hid : NodeIdValid payloadSize nodes id),
    (Raw.childrenPtr nodes id hid).toNat + (Raw.headerArity (Raw.header nodes id hid)).toNat
      ≤ children.size.toNat
  /-- `nodes` consists of whole node records (so the next record starts at `nodes.size`). -/
  hsize : nodes.size.toNat % nodeSize payloadSize = 0

namespace ArrayGraph

variable {payloadSize : Nat} (g : ArrayGraph payloadSize)

/-- A node of `g`. Thanks to the global invariants of `ArrayGraph`, every node record is a
valid node, so all node accesses below need no further checks. -/
structure Node where
  id : UInt64
  valid : NodeIdValid payloadSize g.nodes id

namespace Node

/-- The header data (56 bits). -/
@[inline] def data (n : Node g) : UInt64 := Raw.headerData (Raw.header g.nodes n.id n.valid)

/-- The number of children (at most 255). -/
@[inline] def arity (n : Node g) : UInt64 := Raw.headerArity (Raw.header g.nodes n.id n.valid)

/-- The position of the first child in `g.children`. -/
@[inline] def childrenPtr (n : Node g) : UInt64 := Raw.childrenPtr g.nodes n.id n.valid

theorem arity_toNat_lt (n : Node g) : (n.arity g).toNat < 256 := Raw.headerArity_lt _

/-- Word `i` of the node's payload. -/
@[inline] def payload (n : Node g) (i : UInt64) (h : i.toNat < payloadSize := by decide) : UInt64 :=
  Raw.field g.nodes n.id n.valid (2 + i) (by graph_omega)

/-- A node's children range lies inside `g.children` (from `ArrayGraph.hrange`). -/
theorem children_in_bounds (n : Node g) :
    (n.childrenPtr g).toNat + (n.arity g).toNat ≤ g.children.size.toNat :=
  g.hrange n.id n.valid

theorem child_in_bounds (n : Node g) (i : UInt64) (h : i < n.arity g) :
    n.childrenPtr g + i < g.children.size := by
  have := n.children_in_bounds g; u64_omega

end Node

/-- The children of a node, as a view. -/
structure Children (g : ArrayGraph payloadSize) where
  n : Node g

namespace Children

@[inline] def size (c : Children g) : UInt64 := c.n.arity g

/-- Child `i`. -/
@[inline] def get (c : Children g) (i : UInt64) (h : i < c.n.arity g) : Node g :=
  ⟨g.children.get (c.n.childrenPtr g + i) (Node.child_in_bounds g c.n i h), g.hkids _ _⟩

instance : GetElem (Children g) UInt64 (Node g) (fun c i => i < c.n.arity g) where
  getElem c i h := c.get g i h

/-- Iterate over the children in order. Like `Std.Range.forIn'`, it is inlined into the caller
and specialized for `f`, so no closure is allocated and no node is boxed. -/
@[inline] protected def forIn {β : Type u} {m : Type u → Type v} [Monad m]
    (s : Children g) (init : β) (f : (Node g) → β → m (ForInStep β)) : m β :=
  let rec @[specialize] loop (i : UInt64) (b : β) : m β := do
    if h : i < s.n.arity g then
      match ← f (s.get g i h) b with
      | .done b => pure b
      | .yield b => loop (i + 1) b
    else pure b
  termination_by (s.n.arity g).toNat - i.toNat
  decreasing_by u64_omega
  loop 0 init

instance [Monad m] : ForIn m (Children g) (Node g) where
  forIn := Children.forIn g

@[inline] def foldlM {β : Type u} {m : Type u → Type v} [Monad m]
    (f : β → Node g → m β) (init : β) (s : Children g) : m β :=
  s.forIn g init fun v b => ForInStep.yield <$> f b v

@[inline] def foldl {β : Type u} (f : β → Node g → β) (init : β) (s : Children g) : β :=
  Id.run (s.foldlM g (pure <| f · ·) init)

/-- Apply `f` to each child, collecting the results in an array (in child order). -/
@[inline] def map {α : Type u} (f : Node g → α) (s : Children g) : Array α :=
  s.foldl g (fun acc n => acc.push (f n)) (Array.emptyWithCapacity (s.size g).toNat)

@[inline] def any (s : Children g) (p : Node g → Bool) : Bool := Id.run do
  for v in s do
    if p v then return true
  return false

@[inline] def all (s : Children g) (p : Node g → Bool) : Bool :=
  !s.any g (!p ·)

/-- The children's ids, in a fresh `U64Array`. -/
def toU64Array (c : Children g) : U64Array :=
  c.foldl g (fun a n => a.push n.id) (U64Array.empty (c.size g))

/-- The children's ids. -/
def toArray (c : Children g) : Array UInt64 := c.map g (·.id)

instance : Repr (Children g) where
  reprPrec c _ := (repr (c.toArray g)).append ".children"

end Children

@[inline] def Node.children (n : Node g) : Children g := ⟨n⟩

/-- The node with id `id`, if `id` is the start of a node record of `g` (checked at runtime). -/
@[inline] def node? (id : UInt64) : Option (Node g) :=
  if h : id % g.recordSize = 0 ∧ id < g.nodes.size ∧ g.recordSize ≤ g.nodes.size - id then
    some ⟨id, by
      obtain ⟨h1, h2, h3⟩ := h
      have hr := g.hrecord
      have h1' := congrArg UInt64.toNat h1
      rw [UInt64.toNat_mod, hr] at h1'
      exact ⟨by rw [← hr]; u64_omega, h1'⟩⟩
  else none

/-! ## Building graphs -/

/-- The graph without nodes, with room for `nodeCap` nodes and `edgeCap` children entries in
total before its arrays have to grow. -/
def empty (payloadSize : Nat) (nodeCap edgeCap : UInt64 := 0)
    (h : nodeSize payloadSize < UInt64.size := by decide) : ArrayGraph payloadSize where
  nodes := U64Array.empty ((nodeSize payloadSize).toUInt64 * nodeCap)
  children := U64Array.empty edgeCap
  recordSize := (nodeSize payloadSize).toUInt64
  hrecord := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
  hkids _ hi := absurd hi U64Array.not_lt_size_empty
  hrange _ hid := by have := hid.bound; simp at this
  hsize := by simp

/-- `g'` extends `g`: no node record of `g` was removed, so every node of `g` is a node of `g'`
(see `Node.lift`). -/
def Extends (g g' : ArrayGraph payloadSize) : Prop := g.nodes.size.toNat ≤ g'.nodes.size.toNat

theorem Extends.refl : g.Extends g := Nat.le_refl _

theorem Extends.trans {g₁ g₂ g₃ : ArrayGraph payloadSize} (h₁ : g₁.Extends g₂) (h₂ : g₂.Extends g₃) :
    g₁.Extends g₃ := Nat.le_trans h₁ h₂

/-- A node of `g` is a node of every extension of `g`. Free at runtime. -/
@[inline] def Node.lift {g g' : ArrayGraph payloadSize} (h : g.Extends g') (n : Node g) : Node g' :=
  ⟨n.id, n.valid.mono h⟩

/-- The result of an operation that extends `g`: the new graph, a value that lives in it (e.g. the
new node), and the proof that nodes of `g` lift to it. -/
structure Extended (g : ArrayGraph payloadSize) (α : ArrayGraph payloadSize → Type) where
  graph : ArrayGraph payloadSize
  val : α graph
  ext : g.Extends graph

section AddNode

/-- Room for one more node record with up to 255 children, with ids and positions in `children`
representable as `UInt64`. -/
private abbrev Room := g.nodes.size.toNat + nodeSize payloadSize < UInt64.size ∧
  g.children.size.toNat + 256 < UInt64.size

/-- The runtime test for `Room`, in `UInt64` arithmetic. -/
private abbrev RoomCheck : Prop :=
  g.nodes.size < 0xFFFFFFFFFFFFFFFF - g.recordSize ∧ g.children.size < 0xFFFFFFFFFFFFFF00

private theorem room_of_check (h : RoomCheck g) : Room g := by
  obtain ⟨h1, h2⟩ := h
  have := g.hrecord
  constructor <;> graph_omega

variable (data : UInt64) (arity : UInt8) (kid : (j : UInt64) → j < arity.toUInt64 → UInt64)

/-- The `nodes` array after appending a node record (`csize`: size of the `children` array, `np`:
number of payload words). Takes the arrays rather than the graph, so that they are not shared
while being extended. -/
@[inline] private def addNodes (nodes : U64Array) (csize np : UInt64)
    (payload : (j : UInt64) → j < np → UInt64) : U64Array :=
  ((nodes.push (Raw.mkHeader arity data)).push csize).pushFn np payload

/-- The `children` array after appending the new node's children entries. -/
@[inline] private def addChildren (children : U64Array) : U64Array :=
  children.pushFn arity.toUInt64 kid

variable (payload : (j : UInt64) → j < g.recordSize - 2 → UInt64)

private theorem np_toNat : (g.recordSize - 2).toNat = payloadSize := by
  have := g.hrecord; graph_omega

/-- The `nodes` array of the graph with the new node. -/
private abbrev newNodes := addNodes data arity g.nodes g.children.size (g.recordSize - 2) payload

/-- The sizes of the intermediate arrays of `newNodes`. -/
private theorem newNodes_sizes (hb : Room g) :
    (g.nodes.push (Raw.mkHeader arity data)).size.toNat = g.nodes.size.toNat + 1 ∧
    ((g.nodes.push (Raw.mkHeader arity data)).push g.children.size).size.toNat
      = g.nodes.size.toNat + 2 := by
  have h1 := hb.1
  have e1 := U64Array.toNat_size_push g.nodes (Raw.mkHeader arity data) (by graph_omega)
  have e2 := U64Array.toNat_size_push (g.nodes.push (Raw.mkHeader arity data)) g.children.size
    (by graph_omega)
  omega

private theorem size_newNodes (hb : Room g) :
    (newNodes g data arity payload).size.toNat = g.nodes.size.toNat + nodeSize payloadSize := by
  have ⟨_, e2⟩ := newNodes_sizes g data arity hb
  have h1 := hb.1
  have := np_toNat g
  simp only [newNodes, addNodes]
  rw [U64Array.toNat_size_pushFn _ _ _ (by graph_omega)]
  graph_omega

private theorem newNodes_get_lt (hb : Room g) (k : UInt64) (hk : k < g.nodes.size)
    (hk' : k < (newNodes g data arity payload).size) :
    (newNodes g data arity payload).get k hk' = g.nodes.get k hk := by
  have ⟨e1, e2⟩ := newNodes_sizes g data arity hb
  simp only [newNodes, addNodes]
  rw [U64Array.get_pushFn_lt _ _ _ _ _ (by u64_omega), U64Array.get_push_lt _ _ _ _ (by u64_omega),
    U64Array.get_push_lt _ _ _ _ hk]

private theorem newNodes_get_header (hb : Room g)
    (hk' : g.nodes.size < (newNodes g data arity payload).size) :
    (newNodes g data arity payload).get g.nodes.size hk' = Raw.mkHeader arity data := by
  have ⟨e1, e2⟩ := newNodes_sizes g data arity hb
  simp only [newNodes, addNodes]
  rw [U64Array.get_pushFn_lt _ _ _ _ _ (by u64_omega), U64Array.get_push_lt _ _ _ _ (by u64_omega),
    U64Array.get_push_size]

private theorem newNodes_get_ptr (hb : Room g)
    (hk' : g.nodes.size + 1 < (newNodes g data arity payload).size) :
    (newNodes g data arity payload).get (g.nodes.size + 1) hk' = g.children.size := by
  have ⟨e1, e2⟩ := newNodes_sizes g data arity hb
  have hidx : g.nodes.size + 1 = (g.nodes.push (Raw.mkHeader arity data)).size := by u64_omega
  simp only [newNodes, addNodes]
  rw [U64Array.get_pushFn_lt _ _ _ _ _ (by u64_omega)]
  simp only [hidx, U64Array.get_push_size]

/-- The id of the new node is valid in the new `nodes` array. -/
private theorem newId_valid (hb : Room g) :
    NodeIdValid payloadSize (newNodes g data arity payload) g.nodes.size :=
  ⟨Nat.le_of_eq (size_newNodes g data arity payload hb).symm, g.hsize⟩

private theorem size_addChildren (hb : Room g) :
    (addChildren arity kid g.children).size.toNat = g.children.size.toNat + arity.toNat := by
  have h2 := hb.2
  simp only [addChildren]
  rw [U64Array.toNat_size_pushFn _ _ _ (by u64_omega), UInt8.toNat_toUInt64]

/-- The graph with the new node appended. -/
@[inline] private def addGraph (hb : Room g)
    (hkid : ∀ j h, kid j h = g.nodes.size ∨ NodeIdValid payloadSize g.nodes (kid j h)) :
    ArrayGraph payloadSize where
  nodes := newNodes g data arity payload
  children := addChildren arity kid g.children
  recordSize := g.recordSize
  hrecord := g.hrecord
  hsize := by
    rw [size_newNodes g data arity payload hb, Nat.add_mod_right]; exact g.hsize
  hkids i hi := by
    have hs : g.nodes.size.toNat ≤ (newNodes g data arity payload).size.toNat := by
      rw [size_newNodes g data arity payload hb]; omega
    have h2 := hb.2
    have hcs := size_addChildren g arity kid hb
    by_cases hlt : i < g.children.size
    · rw [show (addChildren arity kid g.children).get i hi = g.children.get i hlt from
        U64Array.get_pushFn_lt _ _ _ _ _ hlt]
      exact (g.hkids i hlt).mono hs
    · have hj : i - g.children.size < arity.toUInt64 := by u64_omega
      rw [show (addChildren arity kid g.children).get i hi = kid _ hj from
        U64Array.get_pushFn_ge _ _ _ (by u64_omega) _ _ (by u64_omega) _ hj (by u64_omega)]
      rcases hkid _ hj with h | h
      · rw [h]; exact newId_valid g data arity payload hb
      · exact h.mono hs
  hrange id hid := by
    have hns := size_newNodes g data arity payload hb
    have hsz := g.hsize
    have h1 := hid.bound
    have h3 := hid.aligned
    rw [size_addChildren g arity kid hb]
    by_cases hlt : id.toNat < g.nodes.size.toNat
    · -- an old node: its fields are unchanged
      have hold : NodeIdValid payloadSize g.nodes id := ⟨add_le_of_mod_eq_zero h3 hsz hlt, h3⟩
      have hagree := newNodes_get_lt g data arity payload hb
      simp only [Raw.childrenPtr, Raw.header]
      rw [Raw.field_congr hold _ (fun k hk hk' => hagree k hk hk'),
        Raw.field_congr hold _ (fun k hk hk' => hagree k hk hk')]
      have := g.hrange id hold
      simp only [Raw.childrenPtr, Raw.header] at this
      omega
    · -- the new node
      have he : id = g.nodes.size := by u64_omega
      subst he
      simp only [Raw.childrenPtr, Raw.header, Raw.field, UInt64.add_zero,
        newNodes_get_header g data arity payload hb, newNodes_get_ptr g data arity payload hb,
        Raw.arity_mkHeader]
      omega

private theorem addGraph_extends (hb : Room g)
    (hkid : ∀ j h, kid j h = g.nodes.size ∨ NodeIdValid payloadSize g.nodes (kid j h)) :
    g.Extends (addGraph g data arity kid payload hb hkid) := by
  show g.nodes.size.toNat ≤ (newNodes g data arity payload).size.toNat
  rw [size_newNodes g data arity payload hb]; omega

/-- In `addGraph`, the last node record is the new node. -/
private theorem addGraph_last_valid (hb : Room g)
    (hkid : ∀ j h, kid j h = g.nodes.size ∨ NodeIdValid payloadSize g.nodes (kid j h)) :
    NodeIdValid payloadSize (addGraph g data arity kid payload hb hkid).nodes
      ((addGraph g data arity kid payload hb hkid).nodes.size
        - (addGraph g data arity kid payload hb hkid).recordSize) := by
  have hs : (addGraph g data arity kid payload hb hkid).nodes.size.toNat
      = g.nodes.size.toNat + nodeSize payloadSize := size_newNodes g data arity payload hb
  have hrs : (addGraph g data arity kid payload hb hkid).recordSize = g.recordSize := rfl
  have hr := g.hrecord
  have e : (addGraph g data arity kid payload hb hkid).nodes.size
      - (addGraph g data arity kid payload hb hkid).recordSize = g.nodes.size := by
    rw [hrs]; u64_omega
  rw [e]; exact newId_valid g data arity payload hb

end AddNode

/-- The node whose record is the last one in `g'`. It is computed from `g'` alone: in `new`, the
old graph must not be used after `addGraph`, otherwise its arrays would still be shared while they
are extended, and every insertion would copy them. -/
@[inline] private def lastNode (g' : ArrayGraph payloadSize)
    (hv : NodeIdValid payloadSize g'.nodes (g'.nodes.size - g'.recordSize)) : Node g' :=
  ⟨g'.nodes.size - g'.recordSize, hv⟩

private theorem payload_lt {j : UInt64} (h : j < g.recordSize - 2) : j.toNat < payloadSize := by
  have := np_toNat g; u64_omega

/-- Writable view of the children of a node created by `newMutable`. Only `newMutable`, `set`
and `lift` produce it, so the children of immutable nodes (created by `new`) cannot be changed
through it. -/
structure MutChildren (g : ArrayGraph payloadSize) where
  private mk ::
  n : Node g

/-- Add an immutable node with header data `data` (only the low 56 bits are stored), `arity`
children `child 0, …, child (arity-1)` and payload words `payload 0, …`. This is the
allocation-free core of `new` and `newOfNodeArray`: it is inlined, so `child` and `payload` are
inlined into the loops that write the node. Returns `none` if the graph's arrays would exceed the
range of `UInt64` ids. -/
@[inline] def newWith (data : UInt64) (arity : UInt8)
    (child : (j : UInt64) → j < arity.toUInt64 → Node g)
    (payload : (j : UInt64) → j.toNat < payloadSize → UInt64) : Option (Extended g Node) :=
  if hc : RoomCheck g then
    have hb := room_of_check g hc
    let kid (j : UInt64) (h : j < arity.toUInt64) : UInt64 := (child j h).id
    have hkid : ∀ j h, kid j h = g.nodes.size ∨ NodeIdValid payloadSize g.nodes (kid j h) :=
      fun j h => .inr (child j h).valid
    let pl (j : UInt64) (h : j < g.recordSize - 2) : UInt64 := payload j (payload_lt g h)
    let g' := addGraph g data arity kid pl hb hkid
    some ⟨g', lastNode g' (addGraph_last_valid g data arity kid pl hb hkid),
      addGraph_extends g data arity kid pl hb hkid⟩
  else none

/-- Add an immutable node with header data `data` (only the low 56 bits are stored), the given
`children` (arity `children.size`) and `payload`. Returns `none` if there are more than 255
children, or if the graph's arrays would exceed the range of `UInt64` ids. (`Array` and `Vector`
are indexed by `Nat`; `newOfNodeArray` avoids them.) -/
@[inline] def new (data : UInt64) (children : Array (Node g)) (payload : Vector UInt64 payloadSize) :
    Option (Extended g Node) :=
  if ha : children.size < 256 then
    have harity : children.size.toUInt8.toUInt64.toNat = children.size := by
      simp only [UInt8.toNat_toUInt64, Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    g.newWith data children.size.toUInt8
      (fun j h => children[j.toNat]'(by have := UInt64.lt_iff_toNat_lt.1 h; omega))
      (fun j _ => payload[j.toNat])
  else none

/-- Add a mutable node with header data `data` (only the low 56 bits are stored), `arity`
children and `payload`. The children entries are allocated but not set: initially they all
point to the new node itself. Set them with `MutChildren.set` on the returned view.
Returns `none` if the graph's arrays would exceed the range of `UInt64` ids. -/
@[inline] def newMutable (data : UInt64) (arity : UInt8) (payload : Vector UInt64 payloadSize) :
    Option (Extended g MutChildren) :=
  if hc : RoomCheck g then
    have hb := room_of_check g hc
    -- the id is read before `g` is consumed; the closure must not capture `g`
    let id := g.nodes.size
    let kid (_ : UInt64) (_ : _ < arity.toUInt64) : UInt64 := id
    have hkid : ∀ j h, kid j h = g.nodes.size ∨ NodeIdValid payloadSize g.nodes (kid j h) :=
      fun _ _ => .inl rfl
    let pl (j : UInt64) (h : j < g.recordSize - 2) : UInt64 := payload[j.toNat]'(payload_lt g h)
    let g' := addGraph g data arity kid pl hb hkid
    some ⟨g', ⟨lastNode g' (addGraph_last_valid g data arity kid pl hb hkid)⟩,
      addGraph_extends g data arity kid pl hb hkid⟩
  else none

namespace MutChildren

/-- Read-only view of the same children. -/
@[inline] def toChildren (c : MutChildren g) : Children g := ⟨c.n⟩

@[inline] def size (c : MutChildren g) : UInt64 := c.n.arity g

@[inline] def get (c : MutChildren g) (i : UInt64) (h : i < c.n.arity g) : Node g :=
  c.toChildren.get g i h

instance : GetElem (MutChildren g) UInt64 (Node g) (fun c i => i < c.n.arity g) where
  getElem c i h := c.get g i h

@[inline] def lift {g g' : ArrayGraph payloadSize} (h : g.Extends g') (c : MutChildren g) :
    MutChildren g' :=
  ⟨c.n.lift h⟩

/-- `g` with child entry `idx` replaced by the node `k`. -/
@[inline] private def setChild (idx : UInt64) (hidx : idx < g.children.size) (k : Node g) :
    ArrayGraph payloadSize where
  nodes := g.nodes
  children := g.children.set idx k.id hidx
  recordSize := g.recordSize
  hrecord := g.hrecord
  hsize := g.hsize
  hkids j hj := by
    rw [U64Array.get_set]
    split
    · exact k.valid
    · exact g.hkids j (by simpa using hj)
  hrange id hid := by
    rw [U64Array.size_set]; exact g.hrange id hid

private theorem setChild_extends (idx : UInt64) (hidx : idx < g.children.size) (k : Node g) :
    g.Extends (setChild g idx hidx k) :=
  Nat.le_refl _

/-- Set the `i`-th child to `k`. Only the `children` array changes, so all nodes of `g` stay nodes
of the result. -/
@[inline] def set (c : MutChildren g) (i : UInt64) (h : i < c.n.arity g) (k : Node g) :
    Extended g MutChildren :=
  have hidx := Node.child_in_bounds g c.n i h
  ⟨setChild g _ hidx k, ⟨c.n.lift (setChild_extends g _ hidx k)⟩, setChild_extends g _ hidx k⟩

end MutChildren

/-! ## Unboxed node arrays -/

/-- An array of nodes of `g`, stored as their ids in a `U64Array`: 8 bytes per node and no
boxing, unlike `Array (Node g)`, which allocates a heap object per node. For work lists of
traversals and for collecting the children of a new node (`newOfNodeArray`). -/
structure NodeArray (g : ArrayGraph payloadSize) where
  private mk ::
  ids : U64Array
  valid : ∀ i h, NodeIdValid payloadSize g.nodes (ids.get i h)

namespace NodeArray

/-- The empty array, with room for `cap` nodes. -/
@[inline] def empty (cap : UInt64 := 0) : NodeArray g :=
  ⟨U64Array.empty cap, fun _ h => absurd h U64Array.not_lt_size_empty⟩

@[inline] def size (a : NodeArray g) : UInt64 := a.ids.size

@[inline] def isEmpty (a : NodeArray g) : Bool := a.size == 0

@[inline] def push (a : NodeArray g) (n : Node g) : NodeArray g :=
  ⟨a.ids.push n.id, fun i h => by
    rw [U64Array.get_push]
    split
    · exact a.valid _ _
    · exact n.valid⟩

/-- The array with the single node `n`. -/
@[inline] def singleton (n : Node g) : NodeArray g := (empty g 1).push g n

@[inline] def get (a : NodeArray g) (i : UInt64) (h : i < a.size) : Node g :=
  ⟨a.ids.get i h, a.valid _ _⟩

instance : GetElem (NodeArray g) UInt64 (Node g) (fun a i => i < a.size) where
  getElem a i h := a.get g i h

/-- The last node. -/
@[inline] def back (a : NodeArray g) (h : 0 < a.size) : Node g :=
  a.get g (a.size - 1) (by simp only [size] at h ⊢; u64_omega)

/-- Remove the last node (if any). -/
@[inline] def pop (a : NodeArray g) : NodeArray g :=
  ⟨a.ids.pop, fun i h => by rw [U64Array.get_pop]; exact a.valid _ _⟩

/-- Nodes of `g` are nodes of every extension of `g`. Free at runtime. -/
@[inline] def lift {g g' : ArrayGraph payloadSize} (h : g.Extends g') (a : NodeArray g) :
    NodeArray g' :=
  ⟨a.ids, fun i hi => (a.valid i hi).mono h⟩

@[inline] protected def forIn {β : Type u} {m : Type u → Type v} [Monad m]
    (a : NodeArray g) (init : β) (f : Node g → β → m (ForInStep β)) : m β :=
  let rec @[specialize] loop (i : UInt64) (b : β) : m β := do
    if h : i < a.size then
      match ← f (a.get g i h) b with
      | .done b => pure b
      | .yield b => loop (i + 1) b
    else pure b
  termination_by a.size.toNat - i.toNat
  decreasing_by u64_omega
  loop 0 init

instance [Monad m] : ForIn m (NodeArray g) (Node g) where
  forIn := NodeArray.forIn g

def toArray (a : NodeArray g) : Array (Node g) := Id.run do
  let mut r := Array.emptyWithCapacity a.size.toNat
  for n in a do r := r.push n
  return r

instance : Repr (NodeArray g) where
  reprPrec a _ := repr ((a.toArray g).map (·.id))

end NodeArray

/-- `new` with the children in a `NodeArray` and the payload given by a function, so that adding
the node allocates nothing besides growing the graph's arrays. Returns `none` if there are more
than 255 children, or if the graph's arrays would exceed the range of `UInt64` ids. -/
@[inline] def newOfNodeArray (data : UInt64) (children : NodeArray g)
    (payload : (j : UInt64) → j.toNat < payloadSize → UInt64) : Option (Extended g Node) :=
  if ha : children.size < 256 then
    have harity : children.size.toUInt8.toUInt64 = children.size := by u64_omega
    g.newWith data children.size.toUInt8 (fun j h => children.get g j (harity ▸ h)) payload
  else none

/-! ## Node marks -/

/-- One mark (a byte) per node of `g`, e.g. the visited set of a traversal. Node `n` is entry
`n.id / recordSize`. -/
structure NodeMarks (g : ArrayGraph payloadSize) where
  private mk ::
  bytes : ByteArray
  hsize : g.nodes.size.toNat / nodeSize payloadSize ≤ bytes.size

namespace NodeMarks

private theorem idx_lt (m : NodeMarks g) (n : Node g) :
    (n.id / g.recordSize).toNat < m.bytes.size := by
  rw [UInt64.toNat_div, g.hrecord]
  have h1 := n.valid.bound
  have h3 := n.valid.aligned
  have := m.hsize
  have hpos : 0 < nodeSize payloadSize := by simp only [nodeSize]; omega
  have hq : n.id.toNat / nodeSize payloadSize * nodeSize payloadSize = n.id.toNat :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)
  have : n.id.toNat / nodeSize payloadSize + 1 ≤ g.nodes.size.toNat / nodeSize payloadSize := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.add_mul, Nat.one_mul, hq]; exact h1
  omega

/-- No node marked. -/
@[inline] def empty : NodeMarks g :=
  ⟨ByteArray.zeros (g.nodes.size / g.recordSize), by
    rw [ByteArray.size_zeros, UInt64.toNat_div, g.hrecord]; exact Nat.le_refl _⟩

@[inline] def isMarked (m : NodeMarks g) (n : Node g) : Bool :=
  m.bytes.uget64 (n.id / g.recordSize) (idx_lt g m n) != 0

@[inline] def mark (m : NodeMarks g) (n : Node g) : NodeMarks g :=
  ⟨m.bytes.uset64 (n.id / g.recordSize) 1 (idx_lt g m n), by
    rw [ByteArray.size_uset64]; exact m.hsize⟩

end NodeMarks

/-! ## Traversals -/

/-- The order in which `foldReachable` visits the nodes. -/
inductive TraversalOrder where
  /-- Breadth first: the roots first, then by distance from the roots. -/
  | bfs
  /-- Depth first, with an explicit stack: the next node is the most recently discovered
  unvisited one, so the children of a node are visited last to first. -/
  | dfs
  deriving Inhabited, BEq, Repr

section Traversal

variable {β : Type u}

/-- The entry at position `p` of `g.children`, for `p < stop ≤ g.children.size`. -/
@[inline] private def childAt {p stop : UInt64} (hstop : stop.toNat ≤ g.children.size.toNat)
    (h : p < stop) : Node g :=
  ⟨g.children.get p (by u64_omega), g.hkids _ _⟩

private theorem children_stop (n : Node g) :
    (n.childrenPtr g + n.arity g).toNat ≤ g.children.size.toNat := by
  have := n.children_in_bounds g; u64_omega

/-- The loop of `foldReachable .bfs`: the children entries `[p, stop)` of the node visited last
are still to be scanned, and the nodes `queue[head…]` are still to be visited. All of the state
is in arguments, so the loop compiles to a C loop on unboxed values. -/
@[specialize] private partial def bfsLoop (f : β → Node g → β) (marks : NodeMarks g)
    (queue : NodeArray g) (head p stop : UInt64) (hstop : stop.toNat ≤ g.children.size.toNat)
    (acc : β) : β :=
  if h : p < stop then
    let c := childAt g hstop h
    if marks.isMarked g c then bfsLoop f marks queue head (p + 1) stop hstop acc
    else bfsLoop f (marks.mark g c) (queue.push g c) head (p + 1) stop hstop acc
  else if h : head < queue.size then
    let n := queue[head]
    bfsLoop f marks queue (head + 1) (n.childrenPtr g) (n.childrenPtr g + n.arity g)
      (children_stop g n) (f acc n)
  else acc

/-- The loop of `foldReachable .dfs`, like `bfsLoop` with a stack. -/
@[specialize] private partial def dfsLoop (f : β → Node g → β) (marks : NodeMarks g)
    (stack : NodeArray g) (p stop : UInt64) (hstop : stop.toNat ≤ g.children.size.toNat)
    (acc : β) : β :=
  if h : p < stop then
    let c := childAt g hstop h
    if marks.isMarked g c then dfsLoop f marks stack (p + 1) stop hstop acc
    else dfsLoop f (marks.mark g c) (stack.push g c) (p + 1) stop hstop acc
  else if h : 0 < stack.size then
    let n := stack.back g h
    dfsLoop f marks (stack.pop g) (n.childrenPtr g) (n.childrenPtr g + n.arity g)
      (children_stop g n) (f acc n)
  else acc

/-- Fold `f` over the nodes reachable from `roots` (the roots included), visiting each node once,
in the given order (breadth first by default). Works on cyclic graphs.

This is the fast way to traverse a graph: it compiles to a single loop that allocates nothing
besides the visited set and the work list. (In a `do` loop with `for c in n.children g`, the
mutable variables are kept in tuples that are unpacked and repacked in every iteration.) -/
@[inline] def foldReachable (roots : NodeArray g) (init : β) (f : β → Node g → β)
    (order : TraversalOrder := .bfs) : β :=
  -- the roots are the initial work list, each once
  let (marks, work) := Id.run do
    let mut marks := NodeMarks.empty g
    let mut work := NodeArray.empty g 1024
    for r in roots do
      if !marks.isMarked g r then
        marks := marks.mark g r
        work := work.push g r
    return (marks, work)
  match order with
  | .bfs => bfsLoop g f marks work 0 0 0 (by simp) init
  | .dfs => dfsLoop g f marks work 0 0 (by simp) init

/-- `foldReachable` from the single root `n`. -/
@[inline] def Node.foldReachable (n : Node g) (init : β) (f : β → Node g → β)
    (order : TraversalOrder := .bfs) : β :=
  g.foldReachable (NodeArray.singleton g n) init f order

end Traversal

end ArrayGraph
