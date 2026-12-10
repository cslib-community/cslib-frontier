/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString

/-!
# Cyclic right shifts of bit strings

`Cslib.BitString.cyclicShift n s x` shifts an `n`-bit string `x : BitString n` cyclically to the
right by `s` positions: bit `j` moves to `(j + s) mod n`, so output coordinate `i : Fin n` reads
`x ((i + (n - s % n)) % n)`.

## Main definitions

* `Cslib.BitString.cyclicShift`: cyclic right shift of `BitString n` by `s` positions.

## Main results

* `Cslib.BitString.cyclicShift_add`: shifting by `s₁` and then by `s₂` shifts by `s₁ + s₂`.
* `Cslib.BitString.cyclicShift_apply_of_lt`: piecewise index formula when `s < n`.
-/

public section

namespace Cslib.BitString

/-- Cyclic right shift of an `n`-bit string by `s` positions: bit `j` moves to `(j + s) mod n`,
so output coordinate `i : Fin n` reads `x ((i + (n - s % n)) % n)`. -/
@[expose] def cyclicShift (n s : ℕ) (x : BitString n) : BitString n :=
  fun i => x ⟨(i.val + (n - s % n)) % n, Nat.mod_lt _ i.pos⟩

/-- Shifting by `0` positions is the identity on `BitString n`. -/
@[simp] theorem cyclicShift_zero (n : ℕ) (x : BitString n) :
    cyclicShift n 0 x = x := by
  funext i
  refine congrArg x (Fin.ext ?_)
  dsimp only
  rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Shifting cyclically by `s₁` and then by `s₂` shifts by `s₁ + s₂`. -/
theorem cyclicShift_add (n s₁ s₂ : ℕ) (x : BitString n) :
    cyclicShift n s₂ (cyclicShift n s₁ x) = cyclicShift n (s₁ + s₂) x := by
  funext i
  refine congrArg x (Fin.ext ?_)
  dsimp only
  have h1 : s₁ % n < n := Nat.mod_lt s₁ i.pos
  have h2 : s₂ % n < n := Nat.mod_lt s₂ i.pos
  rw [Nat.mod_add_mod]
  have hmod : (n - s₂ % n + (n - s₁ % n)) % n = (n - (s₁ + s₂) % n) % n := by
    rw [Nat.add_mod s₁ s₂ n]
    by_cases hsum : s₁ % n + s₂ % n < n
    · rw [Nat.mod_eq_of_lt hsum,
        show n - s₂ % n + (n - s₁ % n) = n + (n - (s₁ % n + s₂ % n)) by omega, Nat.add_mod_left]
    · have hmod2 : (s₁ % n + s₂ % n) % n = s₁ % n + s₂ % n - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod2, show n - s₂ % n + (n - s₁ % n) = n - (s₁ % n + s₂ % n - n) by omega]
  rw [Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod]

/-- Explicit piecewise index formula for `cyclicShift n s x i` when `s < n`. -/
theorem cyclicShift_apply_of_lt {n s : ℕ} (hs : s < n) (x : BitString n) (i : Fin n) :
    cyclicShift n s x i =
      if h : i.val < s then
        x ⟨n + i.val - s,
          Nat.sub_lt_left_of_lt_add (Nat.le_add_right_of_le hs.le)
            (Nat.add_comm s n ▸ Nat.add_lt_add_left h n)⟩
      else
        x ⟨i.val - s, Nat.sub_lt_of_lt i.isLt⟩ := by
  simp only [cyclicShift]
  by_cases h : i.val < s
  · simp only [h, ↓reduceDIte]
    refine congrArg x (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt hs, show i.val + (n - s) = n + i.val - s by omega,
      Nat.mod_eq_of_lt (by omega : n + i.val - s < n)]
  · simp only [h, ↓reduceDIte]
    refine congrArg x (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt hs, show i.val + (n - s) = n + (i.val - s) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - s < n)]

end Cslib.BitString
