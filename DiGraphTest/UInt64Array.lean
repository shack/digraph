import DiGraph.UInt64Array

/-!
# Examples and tests: `U64Array` and `U64Subarray`

Every `#guard` is checked when this file is compiled (`lake test` or `lake build DiGraphTest`),
so a failing test is a build error. The C implementations are called here, as in compiled code.
-/

namespace DiGraphTest.U64ArrayExamples

/-! ## Building and reading -/

/-- `0, 10, 20, 30, 40` -/
def a5 : U64Array := (List.range 5).foldl (fun a i => a.push (i.toUInt64 * 10)) U64Array.empty

#guard a5.size == 5
-- Indices are `UInt64`. A literal index needs a type ascription, because `GetElem` does not fix
-- the index type and a bare literal would default to `Nat` (for which there is no instance).
#guard a5[(2 : UInt64)]! == 20           -- `a[i]!`: bounds-checked at runtime (panics out of bounds)
#guard a5[(7 : UInt64)]? == none         -- `a[i]?`: `Option`
#guard (if h : 3 < a5.size then a5[(3 : UInt64)] else 0) == 30   -- `a[i]`: needs a proof of `i < a.size`

/-- Full 64-bit values survive the byte encoding. -/
def big : U64Array := U64Array.empty.push 0xffffffffffffffff |>.push 0x0123456789abcdef |>.push 0
#guard big[(0 : UInt64)]! == 0xffffffffffffffff && big[(1 : UInt64)]! == 0x0123456789abcdef && big[(2 : UInt64)]! == 0

/- With a capacity hint, `push` does not reallocate for the first `cap` elements. -/
#guard ((List.range 100).foldl (fun a i => a.push i.toUInt64) (U64Array.empty 100)).size == 100

/- Pushing onto a shared array copies it, so the original is unchanged. (`a5` is a global
constant and therefore always shared.) -/
#guard (a5.push 50).toArray == #[0, 10, 20, 30, 40, 50] && a5.toArray == #[0, 10, 20, 30, 40]
#guard (let a := U64Array.empty.push 1; let b := a.push 2; let c := a.push 3
        a.toArray == #[1] && b.toArray == #[1, 2] && c.toArray == #[1, 3])

/-! ## Updating: arrays are persistent values -/

/- `set` returns the updated array; the original is unchanged (it is copied when shared, and
updated in place when it is not). -/
#guard
  if h : 1 < a5.size then
    let b := a5.set 1 99 h
    b[(1 : UInt64)]! == 99 && a5[(1 : UInt64)]! == 10 && b[(0 : UInt64)]! == 0 && b[(2 : UInt64)]! == 20
  else false

/-- An array of zeros, then filled in place in a loop. -/
def squares (n : UInt64) : U64Array := Id.run do
  let mut a := U64Array.zeros n
  let mut i : UInt64 := 0
  while i < n do
    if hi : i < a.size then a := a.set i (i * i) hi
    i := i + 1
  return a

#guard (squares 10).size == 10 && (squares 10)[(9 : UInt64)]! == 81

-- `pop` removes the last element (and leaves the empty array alone).
#guard a5.pop.size == 4 && a5.pop[(3 : UInt64)]! == 30 && U64Array.empty.pop.size == 0
-- Sizes and indices are `UInt64`; `get` is `a[i]` with an explicit bounds proof.
#guard (if h : (2 : UInt64) < a5.size then a5.get 2 h else 0) == 20

/-! ## Conversions and loops -/

#guard (U64Array.ofArray #[1, 2, 3]).toArray == #[1, 2, 3]
#guard a5.toArray == #[0, 10, 20, 30, 40]
#guard a5.foldl (· + ·) 0 == 100 && a5.all (· % 10 == 0) && a5.any (· == 40)
#guard reprStr (U64Array.ofArray #[7, 8]) == "U64Array.ofArray #[7, 8]"

/-- `for` loops over arrays directly, with early exit. -/
def firstOver (a : U64Array) (t : UInt64) : Option UInt64 := Id.run do
  for v in a do
    if v > t then return some v
  return none

#guard firstOver a5 25 == some 30 && firstOver a5 50 == none

/-! ## Views: `U64Subarray` -/

#guard a5[1...<4].toArray == #[10, 20, 30]      -- elements 1, 2, 3
#guard a5[3...*].toArray == #[30, 40]           -- from index 3
#guard a5[*...<2].toArray == #[0, 10]           -- up to index 2 (exclusive)
#guard a5[1...<4][1...*].toArray == #[20, 30]   -- a view of a view: indices are relative
#guard a5[2...<100].size == 3                   -- out-of-range bounds are clamped
#guard a5[1...<4].foldl (· + ·) 0 == 60
#guard a5[1...<4].all (· % 10 == 0) && !a5[1...<4].any (· > 30)

/-- `for` loops over views, with early exit. -/
def firstAbove (s : U64Subarray) (t : UInt64) : Option UInt64 := Id.run do
  for v in s do
    if v > t then return some v
  return none

#guard firstAbove a5[*...*] 15 == some 20
#guard firstAbove a5[*...<2] 15 == none

/-! ## Byte arrays with `UInt64` indices -/

#guard Id.run do
  let b := ByteArray.zeros 4
  if h : (2 : UInt64).toNat < b.size then
    let b' := b.uset64 2 7 h
    if h' : (2 : UInt64).toNat < b'.size then
      return b'.uget64 2 h' == 7 && b'.size == 4 && b.toList == [0, 0, 0, 0]
  return false

/-! ## Reasoning about arrays

The C functions are opaque to the kernel; proofs use the lemmas from `DiGraph.UInt64Array`. -/

/- `push` saturates at `2^64 - 1` elements (the size is a `UInt64`), so its size lemma needs room. -/
example (a : U64Array) (v : UInt64) (h : a.size.toNat + 1 < UInt64.size) :
    (a.push v).size.toNat = a.size.toNat + 1 := U64Array.toNat_size_push a v h

example (a : U64Array) (v : UInt64) (h : a.size < (a.push v).size) : (a.push v)[a.size] = v := by
  simp

example (a : U64Array) (v w : UInt64) (h : a.size.toNat + 2 < UInt64.size) :
    ((a.push v).push w).size.toNat = a.size.toNat + 2 := by
  rw [U64Array.toNat_size_push _ _ (by rw [U64Array.toNat_size_push _ _ (by omega)]; omega),
    U64Array.toNat_size_push _ _ (by omega)]

/-- Setting an element and reading it back. -/
example (a : U64Array) (i : UInt64) (v : UInt64) (h : i < a.size) (h' : i < (a.set i v h).size) :
    (a.set i v h)[i] = v := by
  simp [U64Array.get_set]

/-- Setting an element leaves the others alone. -/
example (a : U64Array) (i j : UInt64) (v : UInt64) (h : i < a.size) (hj : j < (a.set i v h).size)
    (hij : i ≠ j) : (a.set i v h)[j] = a[j]'(by simpa using hj) := by
  simp [U64Array.get_set, hij]

end DiGraphTest.U64ArrayExamples
