/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification

/-!
# Tests: `groupWordLanguage` boundary behavior and wire count

Exercises the model boundaries of `groupWordLanguage` (invalid `k`-bit blocks decoded to `1`,
trailing `n % k` bits ignored, and short inputs `n < k` accepted via the empty product) together
with valid member and non-member witnesses on both a 2-bit non-surjective encoding of `ℤ / 2ℤ`
and the 15-bit encoding `encPermFive` behind `s5WordLanguage`.
-/

namespace CslibFrontierTests.SelfReducibilityAmplification

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Non-surjective 2-bit encoding of `Multiplicative (ZMod 2)`: `1 ↦ [false, false]` and
`ofAdd 1 ↦ [false, true]`, leaving `[true, false]` and `[true, true]` outside `Set.range`. -/
private def encZ2TwoBit : Multiplicative (ZMod 2) ↪ BitString 2 where
  toFun g i := if i.val = 0 then false else decide (Multiplicative.toAdd g = 1)
  inj' g₁ g₂ h := by
    have h1 : decide (Multiplicative.toAdd g₁ = 1) = decide (Multiplicative.toAdd g₂ = 1) :=
      congrFun h ⟨1, by decide⟩
    have hiff : Multiplicative.toAdd g₁ = 1 ↔ Multiplicative.toAdd g₂ = 1 :=
      decide_eq_decide.mp h1
    apply Multiplicative.toAdd.injective
    match h₁ : Multiplicative.toAdd g₁, h₂ : Multiplicative.toAdd g₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => cases congrArg Fin.val (h₁.symm.trans (hiff.2 h₂))
    | ⟨1, _⟩, ⟨0, _⟩ => cases congrArg Fin.val (h₂.symm.trans (hiff.1 h₁))

private theorem decodeGroupBlock_encZ2TwoBit_invalid {b : BitString 2}
    (hb : b ⟨0, by decide⟩ = true) : decodeGroupBlock encZ2TwoBit b = 1 := by
  have hnot : ¬ ∃ g : Multiplicative (ZMod 2), encZ2TwoBit g = b := by
    rintro ⟨g, hg⟩
    have h0 := congrFun hg ⟨0, by decide⟩
    change false = b ⟨0, by decide⟩ at h0
    rw [hb] at h0
    cases h0
  classical
  simp [decodeGroupBlock, hnot]

/-- An invalid 2-bit block (`[true, false]`) decodes to `1`. -/
example : decodeGroupBlock encZ2TwoBit ![true, false] = 1 :=
  decodeGroupBlock_encZ2TwoBit_invalid rfl

/-- Invalid 2-bit blocks are accepted by `groupWordLanguage encZ2TwoBit`. -/
example : (groupWordLanguage encZ2TwoBit).slice 2 ![true, false] = true := by
  rw [slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 1 => decodeGroupBlock encZ2TwoBit fun j : Fin 2 =>
    (![true, false] : BitString 2) ⟨i.val * 2 + j.val, by omega⟩).prod = 1
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact decodeGroupBlock_encZ2TwoBit_invalid rfl

/-- A valid non-identity 2-bit block (`[false, true]`) is rejected, and a trailing bit (`n % 2 = 1`)
is ignored. -/
example : (groupWordLanguage encZ2TwoBit).slice 3 ![false, true, true] = false := by
  rw [Bool.eq_false_iff, ne_eq, slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 1 => decodeGroupBlock encZ2TwoBit fun j : Fin 2 =>
    (![false, true, true] : BitString 3) ⟨i.val * 2 + j.val, by omega⟩).prod ≠ 1
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have hblk : (fun j : Fin 2 =>
      (![false, true, true] : BitString 3) ⟨(0 : Fin 1).val * 2 + j.val, by omega⟩) =
      encZ2TwoBit (Multiplicative.ofAdd (1 : ZMod 2)) := by
    funext j
    fin_cases j <;> rfl
  rw [hblk, decodeGroupBlock_enc]
  intro h
  have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  exact absurd h0 (by decide)

/-- Trailing bits after an invalid block are also ignored (still accepted). -/
example : (groupWordLanguage encZ2TwoBit).slice 3 ![true, true, true] = true := by
  rw [slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 1 => decodeGroupBlock encZ2TwoBit fun j : Fin 2 =>
    (![true, true, true] : BitString 3) ⟨i.val * 2 + j.val, by omega⟩).prod = 1
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact decodeGroupBlock_encZ2TwoBit_invalid rfl

/-- Inputs strictly shorter than the block width (`n < k`) have empty block product `1` and are
accepted. -/
example : (groupWordLanguage encZ2TwoBit).slice 1 ![true] = true := by
  rw [slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 0 => decodeGroupBlock encZ2TwoBit fun j : Fin 2 =>
    (![true] : BitString 1) ⟨i.val * 2 + j.val, by omega⟩).prod = 1
  simp

/-- On `s5WordLanguage` (`k = 15`), an invalid all-`true` 15-bit block decodes to `1` and is
accepted (no `σ : Equiv.Perm (Fin 5)` has `(σ 0).val = 7`). -/
example : s5WordLanguage.slice 15 (fun _ => true) = true := by
  rw [s5WordLanguage_eq, slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 1 => decodeGroupBlock encPermFive fun j : Fin 15 =>
    (fun _ : Fin 15 => true) ⟨i.val * 15 + j.val, by omega⟩).prod = 1
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have hnot : ¬ ∃ σ : Equiv.Perm (Fin 5), encPermFive σ = fun _ : Fin 15 => true := by
    rintro ⟨σ, hσ⟩
    have h0 := congrFun hσ ⟨0, by decide⟩
    have h1 := congrFun hσ ⟨1, by decide⟩
    have h2 := congrFun hσ ⟨2, by decide⟩
    change (σ 0).val.testBit 0 = true at h0
    change (σ 0).val.testBit 1 = true at h1
    change (σ 0).val.testBit 2 = true at h2
    have hlt := (σ 0).isLt
    revert h0 h1 h2
    generalize (σ 0).val = a at hlt
    interval_cases a <;> decide
  classical
  simp [decodeGroupBlock, hnot]

/-- On `s5WordLanguage`, a single transposition `swap 0 1` is rejected, even with trailing bits
(`n = 17`, `n % 15 = 2`) appended. -/
example :
    s5WordLanguage.slice 17 (Fin.append (encPermFive (Equiv.swap 0 1)) ![true, false]) = false := by
  rw [Bool.eq_false_iff, ne_eq, s5WordLanguage_eq, slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 1 => decodeGroupBlock encPermFive fun j : Fin 15 =>
    (Fin.append (encPermFive (Equiv.swap 0 1)) ![true, false])
      ⟨i.val * 15 + j.val, by omega⟩).prod ≠ 1
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have hblk : (fun j : Fin 15 =>
      (Fin.append (encPermFive (Equiv.swap 0 1)) ![true, false])
        ⟨(0 : Fin 1).val * 15 + j.val, by omega⟩) =
      encPermFive (Equiv.swap 0 1) := by
    funext j
    have hidx : (⟨(0 : Fin 1).val * 15 + j.val, by omega⟩ : Fin 17) = Fin.castAdd 2 j :=
      Fin.ext (by simp)
    rw [hidx]
    exact Fin.append_left (encPermFive (Equiv.swap 0 1)) (![true, false] : BitString 2) j
  rw [hblk, decodeGroupBlock_enc]
  intro h
  have h0 : Equiv.swap (0 : Fin 5) 1 0 = (1 : Equiv.Perm (Fin 5)) 0 := Equiv.congr_fun h 0
  exact absurd h0 (by decide)

/-- On `s5WordLanguage`, two copies of `swap 0 1` multiply to `1` and are accepted. -/
example :
    s5WordLanguage.slice 30
      (Fin.append (encPermFive (Equiv.swap 0 1)) (encPermFive (Equiv.swap 0 1))) = true := by
  rw [s5WordLanguage_eq, slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 2 => decodeGroupBlock encPermFive fun j : Fin 15 =>
    (Fin.append (encPermFive (Equiv.swap 0 1)) (encPermFive (Equiv.swap 0 1)))
      ⟨i.val * 15 + j.val, by omega⟩).prod = 1
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one]
  have hblk0 : (fun j : Fin 15 =>
      (Fin.append (encPermFive (Equiv.swap 0 1)) (encPermFive (Equiv.swap 0 1)))
        ⟨(0 : Fin 2).val * 15 + j.val, by omega⟩) = encPermFive (Equiv.swap 0 1) := by
    funext j
    have hidx : (⟨(0 : Fin 2).val * 15 + j.val, by omega⟩ : Fin 30) = Fin.castAdd 15 j :=
      Fin.ext (by simp)
    rw [hidx]
    exact Fin.append_left (encPermFive (Equiv.swap 0 1)) (encPermFive (Equiv.swap 0 1)) j
  have hblk1 : (fun j : Fin 15 =>
      (Fin.append (encPermFive (Equiv.swap 0 1)) (encPermFive (Equiv.swap 0 1)))
        ⟨(Fin.succ (0 : Fin 1)).val * 15 + j.val, by omega⟩) = encPermFive (Equiv.swap 0 1) := by
    funext j
    have hidx : (⟨(Fin.succ (0 : Fin 1)).val * 15 + j.val, by omega⟩ : Fin 30) = Fin.natAdd 15 j :=
      Fin.ext (by simp [Nat.add_comm])
    rw [hidx]
    exact Fin.append_right (encPermFive (Equiv.swap 0 1)) (encPermFive (Equiv.swap 0 1)) j
  rw [hblk0, hblk1, decodeGroupBlock_enc, Equiv.swap_mul_self]

/-- On `s5WordLanguage`, short inputs (`n = 7 < 15` and `n = 0 < 15`) are accepted via the empty
block product. -/
example : s5WordLanguage.slice 7 (fun _ => true) = true := by
  rw [s5WordLanguage_eq, slice_groupWordLanguage_eq_true_iff]
  change (List.ofFn fun i : Fin 0 => decodeGroupBlock encPermFive fun j : Fin 15 =>
    (fun _ : Fin 15 => true) ⟨i.val * 15 + j.val, by omega⟩).prod = 1
  simp

example : s5WordLanguage.slice 0 Fin.elim0 = true := by
  rw [s5WordLanguage_eq, slice_groupWordLanguage_eq_true_iff]
  simp

end CslibFrontierTests.SelfReducibilityAmplification
