/-!
# `U64Array`: a flat array of `UInt64`

Stored in a `ByteArray` (8 bytes per element) and indexed with `UInt64`: sizes and indices are
`UInt64` throughout, so code using it computes in machine words. `Nat` only occurs in proofs.

Contents:
* `u64_omega`: `omega` for `UInt64` arithmetic, for the bounds proofs that `UInt64` indexing needs
* `U64Array`: the array (operations implemented in C), with lemmas and conveniences (`for`,
  `foldl`, `toArray`, `ofArray`, …)
* `U64Subarray`: a view of a region of a `U64Array` (`a[i...<j]`)
* `ByteArray.uget64`, `ByteArray.uset64`, `ByteArray.zeros`: byte access with `UInt64` indices
-/

/-- `omega` for goals and hypotheses about `UInt64` (and `UInt8`) arithmetic and comparisons.
It rewrites them to `Nat` via `toNat` (wrap-around becomes `% 2^64`), and the remaining atoms
`x.toNat` to `x.toBitVec.toNat`, for which `omega` knows the bound `< 2^64`. -/
macro "u64_omega" : tactic => `(tactic| (
  (try simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, ne_eq,
    UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.reduceToNat, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.size, Nat.reducePow] at *) <;>
  (try simp only [← UInt64.toNat_toBitVec, ← UInt8.toNat_toBitVec] at *) <;>
  omega))

structure U64Array where
  private mk ::
  data : ByteArray
  /-- `data` holds whole 8-byte elements. (A proof, erased at runtime: a `U64Array` is still
  represented by its `ByteArray`, which is what the C code operates on.) -/
  size_mod : data.size % 8 = 0
  /-- At most `2^64 - 1` elements, so that `size` is exact as a `UInt64`. -/
  size_lt : data.size / 8 < UInt64.size

namespace U64Array

/-! `size`, `empty`, `push`, `get`, `set`, `pop` and `zeros` are implemented in C, inline in the
`extern` attribute, using only `lean.h` and the Lean runtime. Their Lean bodies are the reference
model: they define the functions' meaning in proofs, and must agree with the C code. Element `i`
occupies bytes `8 * i … 8 * i + 7`, least significant byte first (the native byte order of x86-64
and arm64, which the C code uses). The model is written arithmetically
(`byte v k = v / 256^k % 256`) so that `omega` can reason about it. -/

/-- The number of elements. Inline C. -/
@[extern c inline "((uint64_t)(lean_sarray_size(#1) >> 3))"]
def size (a : @& U64Array) : UInt64 := (a.data.size / 8).toUInt64

theorem size_toNat (a : U64Array) : a.size.toNat = a.data.size / 8 := by
  simp only [size, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt a.size_lt

/-- The empty array, with room for `cap` elements. Inline C. -/
@[extern c inline "lean_alloc_sarray(1, 0, 8*(#1))"]
def empty (cap : UInt64 := 0) : U64Array :=
  ⟨ByteArray.emptyWithCapacity (8 * cap.toNat), rfl,
    by rw [show (ByteArray.emptyWithCapacity (8 * cap.toNat)).size = 0 from rfl]; decide⟩

instance : Inhabited U64Array := ⟨empty⟩

/-- Byte `k` of `v`, least significant first. -/
def byte (v : UInt64) (k : Nat) : UInt8 := UInt8.ofNat (v.toNat / 256 ^ k)

/-- Append `v`, in place if `a` is not shared and has spare capacity. Otherwise (the unlikely
branch) `a` is copied, doubling the capacity when it is full, so pushing is amortized O(1) like
`ByteArray.push`. Inline C. The model leaves a full array (`2^64 - 1` elements) unchanged; the C
code needs no check for that, because the byte size of an array is a `size_t` and so an array
never has more than `2^61` elements. -/
@[extern c inline "({ lean_object *_a = #1; uint64_t _v = #2;
  size_t _s = lean_sarray_size(_a), _c = lean_sarray_capacity(_a);
  if (LEAN_UNLIKELY(!lean_is_exclusive(_a) || _s + 8 > _c)) {
    size_t _n = _s + 8 > _c ? 2 * _c + 8 : _c;
    _a = lean_is_exclusive(_a) ? lean_copy_sarray(_a, _n) : lean_copy_sarray_nonlinear(_a, _n); }
  __builtin_memcpy(lean_sarray_cptr(_a) + _s, &_v, 8); lean_to_sarray(_a)->m_size = _s + 8;
  _a; })"]
def push (a : U64Array) (v : UInt64) : U64Array :=
  if h : a.data.size / 8 + 1 < UInt64.size then
    ⟨a.data.push (byte v 0) |>.push (byte v 1) |>.push (byte v 2) |>.push (byte v 3)
      |>.push (byte v 4) |>.push (byte v 5) |>.push (byte v 6) |>.push (byte v 7),
     by simp only [ByteArray.size_push]; have := a.size_mod; omega,
     by simp only [ByteArray.size_push]; have := a.size_mod; omega⟩
  else a

/-- Element `i`. Inline C, which the C compiler turns into a single load. -/
@[extern c inline "({ uint64_t _v; __builtin_memcpy(&_v, lean_sarray_cptr(#1) + 8*(#2), 8); _v; })"]
def get (a : @& U64Array) (i : UInt64) (_h : i < a.size) : UInt64 :=
  let k := 8 * i.toNat
  UInt64.ofNat (a.data[k]!.toNat + a.data[k + 1]!.toNat * 256 ^ 1
    + a.data[k + 2]!.toNat * 256 ^ 2 + a.data[k + 3]!.toNat * 256 ^ 3
    + a.data[k + 4]!.toNat * 256 ^ 4 + a.data[k + 5]!.toNat * 256 ^ 5
    + a.data[k + 6]!.toNat * 256 ^ 6 + a.data[k + 7]!.toNat * 256 ^ 7)

/-- Replace element `i` by `v`, in place if `a` is not shared. Inline C. -/
@[extern c inline "({ lean_object *_a = lean_sarray_ensure_exclusive(#1); uint64_t _v = #3; __builtin_memcpy(lean_sarray_cptr(_a) + 8*(#2), &_v, 8); _a; })"]
def set (a : U64Array) (i : UInt64) (v : UInt64) (_h : i < a.size) : U64Array :=
  let k := 8 * i.toNat
  ⟨a.data.set! k (byte v 0) |>.set! (k + 1) (byte v 1) |>.set! (k + 2) (byte v 2)
    |>.set! (k + 3) (byte v 3) |>.set! (k + 4) (byte v 4) |>.set! (k + 5) (byte v 5)
    |>.set! (k + 6) (byte v 6) |>.set! (k + 7) (byte v 7),
   by simp only [ByteArray.size_set!]; exact a.size_mod,
   by simp only [ByteArray.size_set!]; exact a.size_lt⟩

/-- `a[i]`, `a[i]?`, `a[i]!` -/
instance : GetElem U64Array UInt64 UInt64 (fun a i => i < a.size) where
  getElem a i h := a.get i h

@[simp] theorem getElem_eq_get (a : U64Array) (i : UInt64) (h : i < a.size) :
    a[i] = a.get i h := rfl

/-- An array of `n` zeros. Inline C. -/
@[extern c inline "({ size_t _n = 8*(#1); lean_object *_a = lean_alloc_sarray(1, _n, _n); __builtin_memset(lean_sarray_cptr(_a), 0, _n); _a; })"]
def zeros (n : UInt64) : U64Array :=
  ⟨⟨Array.replicate (8 * n.toNat) 0⟩, by simp [ByteArray.size],
   by have := n.toNat_lt_size; simp only [ByteArray.size, Array.size_replicate]; omega⟩

/-- The loop of `pushFn`: appends `f j, …, f (n-1)`. -/
@[specialize] def pushFn.loop (n : UInt64) (f : (j : UInt64) → j < n → UInt64)
    (a : U64Array) (j : UInt64) : U64Array :=
  if h : j < n then loop n f (a.push (f j h)) (j + 1) else a
termination_by n.toNat - j.toNat
decreasing_by u64_omega

/-- Append `f 0, …, f (n-1)`. -/
@[inline] def pushFn (a : U64Array) (n : UInt64) (f : (j : UInt64) → j < n → UInt64) :
    U64Array :=
  pushFn.loop n f a 0

/-- Remove the last element (the empty array stays empty), in place if `a` is not shared.
Inline C. (The model rebuilds the prefix, so that its lemmas follow from those of `pushFn`.) -/
@[extern c inline "({ lean_object *_a = #1; size_t _s = lean_sarray_size(_a); if (_s) { _a = lean_sarray_ensure_exclusive(_a); lean_to_sarray(_a)->m_size = _s - 8; } _a; })"]
def pop (a : U64Array) : U64Array :=
  if h : 0 < a.size then (empty).pushFn (a.size - 1) (fun j hj => a.get j (by u64_omega)) else a

/-! ### Lemmas

Sizes are stated via `toNat`, so that `omega` can use them. -/

@[simp] theorem size_empty (cap : UInt64) : (empty cap).size = 0 := by
  have : (ByteArray.emptyWithCapacity (8 * cap.toNat)).size = 0 := rfl
  simp [empty, size, this]

theorem not_lt_size_empty {cap i : UInt64} : ¬ i < (empty cap).size := by
  rw [size_empty]; u64_omega

theorem toNat_size_push (a : U64Array) (v : UInt64) (h : a.size.toNat + 1 < UInt64.size) :
    (a.push v).size.toNat = a.size.toNat + 1 := by
  rw [size_toNat] at h
  have hm := a.size_mod
  simp only [push, h, ↓reduceDIte, size_toNat, ByteArray.size_push]
  omega

/-- `push` never shrinks the array. -/
theorem size_le_size_push (a : U64Array) (v : UInt64) : a.size.toNat ≤ (a.push v).size.toNat := by
  by_cases h : a.size.toNat + 1 < UInt64.size
  · rw [toNat_size_push a v h]; omega
  · have h' : ¬ a.data.size / 8 + 1 < UInt64.size := by rw [size_toNat] at h; exact h
    simp only [push, h', ↓reduceDIte]; exact Nat.le_refl _

/-- Recombining the bytes of `v` gives `v`. -/
private theorem ofNat_bytes (v : UInt64) :
    UInt64.ofNat ((byte v 0).toNat + (byte v 1).toNat * 256 ^ 1 + (byte v 2).toNat * 256 ^ 2
      + (byte v 3).toNat * 256 ^ 3 + (byte v 4).toNat * 256 ^ 4 + (byte v 5).toNat * 256 ^ 5
      + (byte v 6).toNat * 256 ^ 6 + (byte v 7).toNat * 256 ^ 7) = v := by
  apply UInt64.toNat_inj.1
  have := v.toNat_lt
  simp only [byte, UInt8.toNat_ofNat', UInt64.toNat_ofNat', Nat.reducePow, Nat.pow_zero] at this ⊢
  omega

/-- `push` leaves the existing bytes alone. -/
private theorem push_data_lt (a : U64Array) (v : UInt64) (j : Nat) (hj : j < a.data.size) :
    (a.push v).data[j]! = a.data[j]! := by
  unfold push
  split
  · simp only
    repeat rw [ByteArray.getElem!_push_lt _ _ _ (by first | omega | simp only [ByteArray.size_push]; omega)]
  · rfl

/-- The bytes appended by `push`. -/
private theorem push_data_new (a : U64Array) (v : UInt64) (hn : a.data.size / 8 + 1 < UInt64.size)
    (k : Nat) (hk : k < 8) :
    (a.push v).data[a.data.size + k]! = byte v k := by
  simp only [push, hn, ↓reduceDIte, ByteArray.getElem!_push, ByteArray.size_push]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (repeat' split) <;> first | rfl | omega

theorem get_push (a : U64Array) (v : UInt64) (i : UInt64) (h : i < (a.push v).size) :
    (a.push v).get i h = if h' : i < a.size then a.get i h' else v := by
  have hm := a.size_mod
  have ha := size_toNat a
  split
  · next h' =>
    have h' : 8 * i.toNat + 7 < a.data.size := by u64_omega
    simp only [get, push_data_lt a v _ (by omega : 8 * i.toNat < _),
      push_data_lt a v _ (by omega : 8 * i.toNat + 1 < _), push_data_lt a v _ (by omega : 8 * i.toNat + 2 < _),
      push_data_lt a v _ (by omega : 8 * i.toNat + 3 < _), push_data_lt a v _ (by omega : 8 * i.toNat + 4 < _),
      push_data_lt a v _ (by omega : 8 * i.toNat + 5 < _), push_data_lt a v _ (by omega : 8 * i.toNat + 6 < _),
      push_data_lt a v _ h']
  · next h' =>
    have hn : a.data.size / 8 + 1 < UInt64.size := by
      by_cases hn : a.data.size / 8 + 1 < UInt64.size
      · exact hn
      · have e : a.push v = a := by simp only [push, hn, ↓reduceDIte]
        rw [e] at h; exact absurd h h'
    have hs := toNat_size_push a v (by rw [size_toNat]; exact hn)
    have hi : 8 * i.toNat = a.data.size + 0 := by u64_omega
    simp only [get, hi, push_data_new a v hn _ (by omega : 0 < 8),
      push_data_new a v hn _ (by omega : 1 < 8), push_data_new a v hn _ (by omega : 2 < 8),
      push_data_new a v hn _ (by omega : 3 < 8), push_data_new a v hn _ (by omega : 4 < 8),
      push_data_new a v hn _ (by omega : 5 < 8), push_data_new a v hn _ (by omega : 6 < 8),
      push_data_new a v hn _ (by omega : 7 < 8)]
    exact ofNat_bytes v

@[simp] theorem get_push_lt (a : U64Array) (v : UInt64) (i : UInt64) (h : i < (a.push v).size)
    (h' : i < a.size) : (a.push v).get i h = a.get i h' := by
  rw [get_push]; simp [h']

@[simp] theorem get_push_size (a : U64Array) (v : UInt64) (h : a.size < (a.push v).size) :
    (a.push v).get a.size h = v := by
  rw [get_push]; simp

@[simp] theorem size_set (a : U64Array) (i : UInt64) (v : UInt64) (h : i < a.size) :
    (a.set i v h).size = a.size := by
  simp [set, size]

/-- `set` changes exactly the bytes of element `i`. -/
private theorem set_data (a : U64Array) (i : UInt64) (v : UInt64) (h : i < a.size) (j : Nat) :
    (a.set i v h).data[j]! =
      if 8 * i.toNat ≤ j ∧ j < 8 * i.toNat + 8 then byte v (j - 8 * i.toNat) else a.data[j]! := by
  have hm := a.size_mod
  have ha := size_toNat a
  have h : 8 * i.toNat + 7 < a.data.size := by u64_omega
  simp only [set]
  simp only [ByteArray.getElem!_set!, ByteArray.size_set!, (by omega : 8 * i.toNat < a.data.size),
    (by omega : 8 * i.toNat + 1 < a.data.size), (by omega : 8 * i.toNat + 2 < a.data.size),
    (by omega : 8 * i.toNat + 3 < a.data.size), (by omega : 8 * i.toNat + 4 < a.data.size),
    (by omega : 8 * i.toNat + 5 < a.data.size), (by omega : 8 * i.toNat + 6 < a.data.size), h]
  by_cases h0 : 8 * i.toNat ≤ j ∧ j < 8 * i.toNat + 8
  · simp only [h0, and_self, ↓reduceIte]
    rcases (by omega : j = 8 * i.toNat + 0 ∨ j = 8 * i.toNat + 1 ∨ j = 8 * i.toNat + 2 ∨
      j = 8 * i.toNat + 3 ∨ j = 8 * i.toNat + 4 ∨ j = 8 * i.toNat + 5 ∨ j = 8 * i.toNat + 6 ∨
      j = 8 * i.toNat + 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [h0, ↓reduceIte, show 8 * i.toNat + 7 ≠ j by omega, show 8 * i.toNat + 6 ≠ j by omega,
      show 8 * i.toNat + 5 ≠ j by omega, show 8 * i.toNat + 4 ≠ j by omega,
      show 8 * i.toNat + 3 ≠ j by omega, show 8 * i.toNat + 2 ≠ j by omega,
      show 8 * i.toNat + 1 ≠ j by omega, show 8 * i.toNat ≠ j by omega]

theorem get_set (a : U64Array) (i : UInt64) (v : UInt64) (h : i < a.size) (j : UInt64)
    (hj : j < (a.set i v h).size) :
    (a.set i v h).get j hj = if i = j then v else a.get j (by simpa using hj) := by
  split
  · next hij =>
    subst hij
    simp only [get, set_data, show 8 * i.toNat ≤ 8 * i.toNat ∧ 8 * i.toNat < 8 * i.toNat + 8 by omega,
      show ∀ k, k < 8 → 8 * i.toNat ≤ 8 * i.toNat + k ∧ 8 * i.toNat + k < 8 * i.toNat + 8 from
        fun k hk => by omega,
      Nat.sub_self, Nat.add_sub_cancel_left, Nat.reduceLT]
    exact ofNat_bytes v
  · next hij =>
    have hij : i.toNat ≠ j.toNat := fun e => hij (UInt64.toNat_inj.1 e)
    have hn : ∀ k, k < 8 → ¬ (8 * i.toNat ≤ 8 * j.toNat + k ∧ 8 * j.toNat + k < 8 * i.toNat + 8) := by
      omega
    have h0 : ¬ (8 * i.toNat ≤ 8 * j.toNat ∧ 8 * j.toNat < 8 * i.toNat + 8) := by omega
    simp only [get, set_data, h0, ↓reduceIte, hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
      hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), hn 7 (by omega)]

/-! ### `pushFn` -/

section pushFn
variable (n : UInt64) (f : (j : UInt64) → j < n → UInt64)

private theorem loop_of_not_lt (a : U64Array) (j : UInt64) (h : ¬ j < n) :
    pushFn.loop n f a j = a := by
  rw [pushFn.loop]; simp [h]

private theorem loop_of_lt (a : U64Array) (j : UInt64) (h : j < n) :
    pushFn.loop n f a j = pushFn.loop n f (a.push (f j h)) (j + 1) := by
  rw [pushFn.loop]; simp [h]

private theorem size_loop : ∀ (k : Nat) (a : U64Array) (j : UInt64), n.toNat - j.toNat = k →
    a.size.toNat + k < UInt64.size →
    (pushFn.loop n f a j).size.toNat = a.size.toNat + k := by
  intro k
  induction k with
  | zero =>
    intro a j hk _
    rw [loop_of_not_lt n f a j (by u64_omega)]; rfl
  | succ k ih =>
    intro a j hk hs
    have hj : j < n := by u64_omega
    have hp := toNat_size_push a (f j hj) (by omega)
    rw [loop_of_lt n f a j hj, ih _ _ (by u64_omega) (by omega), hp]; omega

private theorem get_loop_lt : ∀ (k : Nat) (a : U64Array) (j : UInt64), n.toNat - j.toNat = k →
    ∀ i (h : i < (pushFn.loop n f a j).size) (h' : i < a.size),
    (pushFn.loop n f a j).get i h = a.get i h' := by
  intro k
  induction k with
  | zero =>
    intro a j hk i h h'
    simp only [loop_of_not_lt n f a j (by u64_omega)]
  | succ k ih =>
    intro a j hk i h h'
    have hj : j < n := by u64_omega
    have hle := size_le_size_push a (f j hj)
    simp only [loop_of_lt n f a j hj]
    rw [ih _ _ (by u64_omega) i _ (by u64_omega), get_push_lt]

private theorem get_loop_ge : ∀ (k : Nat) (a : U64Array) (j : UInt64), n.toNat - j.toNat = k →
    a.size.toNat + k < UInt64.size →
    ∀ i (h : i < (pushFn.loop n f a j).size), a.size ≤ i →
    ∀ x (hx : x < n), x.toNat = j.toNat + (i.toNat - a.size.toNat) →
    (pushFn.loop n f a j).get i h = f x hx := by
  intro k
  induction k with
  | zero =>
    intro a j hk hs i h hi
    have := size_loop n f 0 a j hk hs
    u64_omega
  | succ k ih =>
    intro a j hk hs i h hi x hx e
    have hjn : j < n := by u64_omega
    have hp := toNat_size_push a (f j hjn) (by omega)
    simp only [loop_of_lt n f a j hjn]
    by_cases he : i = a.size
    · subst he
      rw [get_loop_lt n f k _ _ (by u64_omega) _ _ (by u64_omega), get_push_size]
      have : j = x := by u64_omega
      subst this; rfl
    · exact ih _ _ (by u64_omega) (by omega) i (by rw [← loop_of_lt n f a j hjn]; exact h)
        (by u64_omega) x hx (by u64_omega)

theorem toNat_size_pushFn (a : U64Array) (h : a.size.toNat + n.toNat < UInt64.size) :
    (a.pushFn n f).size.toNat = a.size.toNat + n.toNat :=
  size_loop n f n.toNat a 0 (by simp) h

theorem get_pushFn_lt (a : U64Array) (i : UInt64) (h : i < (a.pushFn n f).size)
    (h' : i < a.size) : (a.pushFn n f).get i h = a.get i h' :=
  get_loop_lt n f n.toNat a 0 (by simp) i h h'

/-- An appended element is `f x`, where `x = i - a.size`. -/
theorem get_pushFn_ge (a : U64Array) (hs : a.size.toNat + n.toNat < UInt64.size) (i : UInt64)
    (h : i < (a.pushFn n f).size) (hi : a.size ≤ i) (x : UInt64) (hx : x < n)
    (e : x.toNat = i.toNat - a.size.toNat) : (a.pushFn n f).get i h = f x hx :=
  get_loop_ge n f n.toNat a 0 (by simp) hs i h hi x hx (by simpa using e)

end pushFn

theorem toNat_size_pop (a : U64Array) : a.pop.size.toNat = a.size.toNat - 1 := by
  unfold pop
  split
  · rw [toNat_size_pushFn _ _ _ (by simp only [size_empty]; u64_omega)]
    simp only [size_empty]; u64_omega
  · u64_omega

theorem get_pop (a : U64Array) (i : UInt64) (h : i < a.pop.size) :
    a.pop.get i h = a.get i (by have := toNat_size_pop a; u64_omega) := by
  have hp := toNat_size_pop a
  have h0 : 0 < a.size := by u64_omega
  simp only [pop, h0, ↓reduceDIte]
  rw [get_pushFn_ge _ _ _ (by simp only [size_empty]; u64_omega) i _
    (by simp only [size_empty]; u64_omega) i (by u64_omega) (by simp)]

/- The model bodies of the C-implemented functions are only for the lemmas above: from here on,
reason with the lemmas. Irreducibility keeps definitional unfolding (e.g. in `rfl` or when
unifying graphs that contain modified arrays) from evaluating the byte-level model. -/
attribute [irreducible] size empty push get set zeros pop

end U64Array

/-- A region `[start, stop)` of a `U64Array`, analogous to `Subarray`.
    Indices into the view are relative to `start`. No copying happens. -/
structure U64Subarray where
  array : U64Array
  start : UInt64
  stop : UInt64
  start_le_stop : start ≤ stop
  stop_le_array_size : stop ≤ array.size

namespace U64Subarray

@[inline] def size (s : U64Subarray) : UInt64 := s.stop - s.start

@[inline] def get (s : U64Subarray) (i : UInt64) (h : i < s.size) : UInt64 :=
  s.array.get (s.start + i) (by
    have := s.start_le_stop; have := s.stop_le_array_size; simp only [size] at h; u64_omega)

/-- `s[i]`, `s[i]?`, `s[i]!` -/
instance : GetElem U64Subarray UInt64 UInt64 (fun s i => i < s.size) where
  getElem s i h := s.get i h

/-- The whole array. -/
def ofArray (a : U64Array) : U64Subarray := ⟨a, 0, a.size, by u64_omega, by u64_omega⟩

instance : EmptyCollection U64Subarray := ⟨ofArray U64Array.empty⟩
instance : Inhabited U64Subarray := ⟨{}⟩

/-- Drop the first element, if any. -/
def popFront (s : U64Subarray) : U64Subarray :=
  if h : s.start < s.stop then { s with start := s.start + 1, start_le_stop := by u64_omega }
  else s

/-- Sub-view of a view; bounds are relative to `s` and clamped to `s.size`. -/
def slice (s : U64Subarray) (start : UInt64 := 0) (stop : UInt64 := s.size) : U64Subarray :=
  let e := if stop ≤ s.size then stop else s.size
  let b := if start ≤ e then start else e
  have he : e ≤ s.size := by simp only [e]; split <;> u64_omega
  have hb : b ≤ e := by simp only [b]; split <;> u64_omega
  have h1 := s.start_le_stop
  have h2 := s.stop_le_array_size
  { array := s.array, start := s.start + b, stop := s.start + e,
    start_le_stop := by simp only [size] at he; u64_omega,
    stop_le_array_size := by simp only [size] at he; u64_omega }

def drop (s : U64Subarray) (n : UInt64) : U64Subarray := s.slice n
def take (s : U64Subarray) (n : UInt64) : U64Subarray := s.slice 0 n

@[inline] protected def forIn {β : Type u} {m : Type u → Type v} [Monad m]
    (s : U64Subarray) (init : β) (f : UInt64 → β → m (ForInStep β)) : m β :=
  let rec @[specialize] loop (i : UInt64) (b : β) : m β := do
    if h : i < s.stop then
      match ← f (s.array.get i (by have := s.stop_le_array_size; u64_omega)) b with
      | .done b => pure b
      | .yield b => loop (i + 1) b
    else pure b
  termination_by s.stop.toNat - i.toNat
  decreasing_by u64_omega
  loop s.start init

instance [Monad m] : ForIn m U64Subarray UInt64 where
  forIn := U64Subarray.forIn

@[inline] def foldlM {β : Type u} {m : Type u → Type v} [Monad m]
    (f : β → UInt64 → m β) (init : β) (s : U64Subarray) : m β :=
  s.forIn init fun v b => ForInStep.yield <$> f b v

@[inline] def foldl {β : Type u} (f : β → UInt64 → β) (init : β) (s : U64Subarray) : β :=
  Id.run (s.foldlM (pure <| f · ·) init)

@[inline] def any (s : U64Subarray) (p : UInt64 → Bool) : Bool := Id.run do
  for v in s do
    if p v then return true
  return false

@[inline] def all (s : U64Subarray) (p : UInt64 → Bool) : Bool :=
  !s.any (!p ·)

/-- Copy the viewed region into a fresh `U64Array`. -/
def toU64Array (s : U64Subarray) : U64Array :=
  s.foldl U64Array.push (U64Array.empty s.size)

def toArray (s : U64Subarray) : Array UInt64 :=
  s.foldl Array.push (Array.emptyWithCapacity s.size.toNat)

instance : Repr U64Subarray where
  reprPrec s _ := repr s.toArray ++ ".toU64Subarray"

end U64Subarray

namespace U64Array

/-- View of `a[start:stop]`. Like `Array.toSubarray`, out-of-range bounds are clamped. -/
@[inline] def toSubarray (a : U64Array) (start : UInt64 := 0) (stop : UInt64 := a.size) :
    U64Subarray :=
  (U64Subarray.ofArray a).slice start stop

/-! ### Conveniences (via the view of the whole array) -/

/-- `for v in a do …` -/
@[inline] protected def forIn {β : Type u} {m : Type u → Type v} [Monad m]
    (a : U64Array) (init : β) (f : UInt64 → β → m (ForInStep β)) : m β :=
  (U64Subarray.ofArray a).forIn init f

instance [Monad m] : ForIn m U64Array UInt64 where
  forIn := U64Array.forIn

@[inline] def foldlM {β : Type u} {m : Type u → Type v} [Monad m]
    (f : β → UInt64 → m β) (init : β) (a : U64Array) : m β :=
  (U64Subarray.ofArray a).foldlM f init

@[inline] def foldl {β : Type u} (f : β → UInt64 → β) (init : β) (a : U64Array) : β :=
  (U64Subarray.ofArray a).foldl f init

@[inline] def any (a : U64Array) (p : UInt64 → Bool) : Bool := (U64Subarray.ofArray a).any p

@[inline] def all (a : U64Array) (p : UInt64 → Bool) : Bool := (U64Subarray.ofArray a).all p

def toArray (a : U64Array) : Array UInt64 := (U64Subarray.ofArray a).toArray

/-- The elements of `xs`, in order. -/
def ofArray (xs : Array UInt64) : U64Array :=
  xs.foldl push (empty xs.size.toUInt64)

instance : Repr U64Array where
  reprPrec a _ := "U64Array.ofArray " ++ repr a.toArray

end U64Array

section SliceNotation
open Std
-- `a[i...<j]`, `a[i...*]`, `a[*...<j]`, `a[*...*]` (and the same on views)

instance : Rco.Sliceable U64Array UInt64 U64Subarray where
  mkSlice a r := a.toSubarray r.lower r.upper
instance : Rci.Sliceable U64Array UInt64 U64Subarray where
  mkSlice a r := a.toSubarray r.lower
instance : Rio.Sliceable U64Array UInt64 U64Subarray where
  mkSlice a r := a.toSubarray 0 r.upper
instance : Rii.Sliceable U64Array UInt64 U64Subarray where
  mkSlice a _ := a.toSubarray

instance : Rco.Sliceable U64Subarray UInt64 U64Subarray where
  mkSlice s r := s.slice r.lower r.upper
instance : Rci.Sliceable U64Subarray UInt64 U64Subarray where
  mkSlice s r := s.slice r.lower
instance : Rio.Sliceable U64Subarray UInt64 U64Subarray where
  mkSlice s r := s.slice 0 r.upper
instance : Rii.Sliceable U64Subarray UInt64 U64Subarray where
  mkSlice s _ := s

end SliceNotation

/-! ## Byte arrays with `UInt64` indices

Like `ByteArray.uget`/`uset` (which take a `USize` index), for code that computes its indices in
`UInt64`, e.g. one mark byte per node in `ArrayGraph.NodeMarks`. -/

namespace ByteArray

/-- Byte `i`. Inline C. -/
@[extern c inline "lean_sarray_cptr(#1)[#2]"]
def uget64 (a : @& ByteArray) (i : UInt64) (_h : i.toNat < a.size) : UInt8 := a[i.toNat]

/-- Set byte `i` to `v`, in place if `a` is not shared. Inline C. -/
@[extern c inline "({ lean_object *_a = lean_sarray_ensure_exclusive(#1); lean_sarray_cptr(_a)[#2] = #3; _a; })"]
def uset64 (a : ByteArray) (i : UInt64) (v : UInt8) (_h : i.toNat < a.size) : ByteArray :=
  a.set! i.toNat v

/-- `n` zero bytes. Inline C. -/
@[extern c inline "({ size_t _n = #1; lean_object *_a = lean_alloc_sarray(1, _n, _n); __builtin_memset(lean_sarray_cptr(_a), 0, _n); _a; })"]
def zeros (n : UInt64) : ByteArray := ⟨Array.replicate n.toNat 0⟩

@[simp] theorem size_uset64 (a : ByteArray) (i : UInt64) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset64 i v h).size = a.size := by simp [uset64]

@[simp] theorem size_zeros (n : UInt64) : (zeros n).size = n.toNat := by
  simp [zeros, ByteArray.size]

theorem uget64_uset64 (a : ByteArray) (i j : UInt64) (v : UInt8) (h : i.toNat < a.size)
    (hj : j.toNat < (a.uset64 i v h).size) :
    (a.uset64 i v h).uget64 j hj = if i = j then v else a.uget64 j (by simpa using hj) := by
  show (a.set! i.toNat v)[j.toNat]'(by rw [ByteArray.size_set!]; simpa using hj) = _
  rw [ByteArray.getElem_set! _ _ _ _ h (by simpa using hj)]
  by_cases e : i = j
  · subst e; simp
  · have : i.toNat ≠ j.toNat := fun c => e (UInt64.toNat_inj.1 c)
    simp [e, this, uget64]

theorem uget64_zeros (n i : UInt64) (h : i.toNat < (zeros n).size) : (zeros n).uget64 i h = 0 := by
  show (Array.replicate n.toNat (0 : UInt8))[i.toNat]'(by simpa using h) = 0
  simp

attribute [irreducible] uget64 uset64 zeros

end ByteArray
