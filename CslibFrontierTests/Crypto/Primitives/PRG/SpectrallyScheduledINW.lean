/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Crypto.Primitives.PRG.SpectrallyScheduledINW
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for spectrally-scheduled INW and regular transpose-energy blowup

Strict-module non-vacuity witnesses and standard-3 `#print axioms` checks for
`CslibFrontier/Crypto/Primitives/PRG/SpectrallyScheduledINW.lean`:

1. Explicit nontrivial mixing permutation ROBP family (`parityMixingROBP L` of width `2`,
   satisfying `IsPermutation`, `IsBlockMixing _ b (1 / 8)` for every `b ≥ 1`, and taking both
   `false` and `true` values), instantiated against
   `explicitMixingTower_logSeed_fools_mixingPermROBP` and `secure_explicitMixingTower` at a
   concrete regime (`c_b = 1`, `n = 16`, `R = 2`, `w = 2`).
2. Concrete width-free `S_3` (`Fin 3`) single-step permutation expander-mixing witness over
   `(shearTranslation 2).lazy`.
3. Concrete regular non-permutation shift-register witnesses at `k = 2` (`w = 4`, transpose energy
   `2`) and `k = 3` (`w = 8`, transpose energy `4`).
-/

set_option linter.privateModule false

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.Crypto.PRG.INW
  Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-! ### 1. Nontrivial mixing permutation ROBP witness & `explicitMixingTower` security -/

/-- Width-2 parity permutation ROBP: at every step, `false` acts as identity and `true` swaps
states `0` and `1`. Every nonempty contiguous block mixes `1^⊥` to exact norm `0 ≤ 1 / 8`. -/
private def parityMixingROBP (L : ℕ) : ReadOnceProgram L (Fin 2) Bool :=
  ReadOnceProgram.ofPerm 0 (fun _ b => if b then Equiv.swap 0 1 else Equiv.refl _) (fun s => s == 1)

private theorem parityMixingROBP_isPermutation (L : ℕ) : (parityMixingROBP L).IsPermutation :=
  ReadOnceProgram.isPermutation_ofPerm _ _ _

private theorem uniBitMat_parityMixingROBP_eq_half {L m t : ℕ} (hm : 1 ≤ m) (ht : t + m ≤ L)
    (s s' : Fin 2) :
    uniBitMat (parityMixingROBP L).stepAt t m s s' = (1 : ℝ) / 2 := by
  have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  rw [hm1, uniBitMat, uniSymMat]
  let e : (Fin (m - 1) → Bool) × Bool ≃ BitString ((m - 1) + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun y => (Fin.init y, y (Fin.last (m - 1)))
      left_inv := fun p => by
        refine Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
      right_inv := fun y => Fin.snoc_init_self y }
  rw [← Fintype.expect_equiv e _ _ (fun _ => rfl), Fintype.expect_prod_type]
  have hlast (pre : Fin (m - 1) → Bool) :
      𝔼 b : Bool, fnMat (fun u => (List.ofFn (Fin.snoc pre b)).foldlIdx
        (parityMixingROBP L).stepAt u t) s s' = (1 : ℝ) / 2 := by
    have hlist (b : Bool) : List.ofFn (Fin.snoc pre b) = List.ofFn pre ++ [b] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [Fin.snoc_last]
    have hlt : t + (m - 1) < L := by omega
    rw [Fintype.expect_bool]
    simp only [hlist, List.foldlIdx_append, List.length_ofFn, List.foldlIdx_cons,
      List.foldlIdx_nil, fnMat]
    generalize (List.ofFn pre).foldlIdx (parityMixingROBP L).stepAt s t = r
    simp only [ReadOnceProgram.stepAt, dite_eq_left hlt, parityMixingROBP, ReadOnceProgram.ofPerm]
    fin_cases r <;> fin_cases s' <;> norm_num
  have hconst : (𝔼 _pre : Fin (m - 1) → Bool, (1 : ℝ) / 2) = (1 : ℝ) / 2 :=
    Fintype.expect_const _
  exact (expect_congr rfl fun pre _ => hlast pre).trans hconst

private theorem parityMixingROBP_isBlockMixing {L b : ℕ} (hb : 1 ≤ b) :
    IsBlockMixing (parityMixingROBP L) b (1 / 8) := by
  intro j hj u v hu hv
  have hzero : ∑ i : Fin 2, ∑ k : Fin 2,
      u i * uniBitMat (parityMixingROBP L).stepAt (j * b) b i k * v k = 0 := by
    have hlt : j * b + b ≤ L := by nlinarith
    have hconst (i k : Fin 2) :
        uniBitMat (parityMixingROBP L).stepAt (j * b) b i k = (1 : ℝ) / 2 :=
      uniBitMat_parityMixingROBP_eq_half hb hlt i k
    simp_rw [hconst]
    have hfact : ∑ i : Fin 2, ∑ k : Fin 2, u i * ((1 : ℝ) / 2) * v k =
        ((1 : ℝ) / 2) * (∑ i : Fin 2, u i) * (∑ k : Fin 2, v k) := by
      simp only [Fin.sum_univ_two]
      ring
    rw [hfact, hu, mul_zero, zero_mul]
  rw [hzero, abs_zero]
  positivity

/-- Nontriviality of `parityMixingROBP 4`: evaluates to `false` on `0^4` and `true` on `1000`. -/
private example :
    (parityMixingROBP 4).eval (fun _ => false) = false ∧
    (parityMixingROBP 4).eval (fun i => decide (i.val = 0)) = true := by
  decide

/-- Concrete non-vacuity instantiation of `explicitMixingTower_logSeed_fools_mixingPermROBP`
and `secure_explicitMixingTower` at `c_b = 1, n = 16, R = 2, w = 2` (`L = 5`, `b = 10`,
length `2 ^ 2 * 10 = 40`), verifying that `parityMixingROBP 40` lies in `IsBlockMixingPermTest`
and is `(1 / 6)`-fooled with seed bound `≤ 196610 * 5`. -/
private example :
    let L := Nat.log 2 (16 + 1) + 1
    let T := explicitMixingTower (1 * L) L 0 2
    L = 5 ∧
    T.seedBits ≤ ((2 * 1 + 196608 : ℕ) : ℝ) * L ∧
    IsBlockMixingPermTest 2 (2 * (1 * L)) (1 / 8)
      (fun x => PMF.pure ((parityMixingROBP (2 ^ 2 * (2 * (1 * L)))).eval x)) ∧
    T.bitGenerator.Secure (IsBlockMixingPermTest 2 (2 * (1 * L)) (1 / 8)) ((1 : ℝ≥0) / 6) := by
  intro L T
  have hL : L = 5 := by decide
  have hRL : Nat.log 2 (16 + 1) + 1 ≤ 2 ^ (2 + 1) := by decide
  have hRle : 2 ≤ Nat.log 2 (16 + 1) + 1 := by decide
  have hmain := explicitMixingTower_logSeed_fools_mixingPermROBP (c_b := 1) (n := 16) (R := 2)
    (by decide) hRL hRle
  have hsec := secure_explicitMixingTower (c_b := 1) (n := 16) (R := 2) (w := 2)
    (by decide) (by decide) hRL hRle
  have htest : IsBlockMixingPermTest 2 (2 * (1 * L)) (1 / 8)
      (fun x => PMF.pure ((parityMixingROBP (2 ^ 2 * (2 * (1 * L)))).eval x)) :=
    ⟨parityMixingROBP _, parityMixingROBP_isPermutation _,
      parityMixingROBP_isBlockMixing (by omega), rfl⟩
  exact ⟨hL, hmain.1, htest, hsec⟩

/-! ### 2. Width-free `S_3` permutation expander-mixing composition witness -/

private example :
    let G := (shearTranslation 2).lazy
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let f : ZMod 2 × ZMod 2 → Fin 3 → Fin 3 := fun p => if p.1 = 0 then id else σ
    let g : ZMod 2 × ZMod 2 → Fin 3 → Fin 3 := fun p => if p.2 = 0 then Equiv.swap 0 1 else id
    BilinearBoundOnZeroSum
      (matSub (inwStepMat G (fun v => fnMat (f v)) (fun v => fnMat (g v)))
        (matMul (expectMat (fun v => fnMat (f v))) (expectMat (fun v => fnMat (g v)))))
      (1 - (1 : ℝ) / 8192) := by
  intro G σ f g
  have hf : ∀ v, Function.Bijective (f v) := fun v => by
    dsimp only [f]
    split_ifs
    · exact Function.bijective_id
    · exact σ.bijective
  have hg : ∀ v, Function.Bijective (g v) := fun v => by
    dsimp only [g]
    split_ifs
    · exact (Equiv.swap (0 : Fin 3) 1).bijective
    · exact Function.bijective_id
  exact bilinearBoundOnZeroSum_mono (spectralExpansion_lazy_shearTranslation_le 2)
    (bilinearBound_inwStepMat_sub_expectMat_perm G f g hf hg)

/-! ### 3. Regular non-permutation shift-register `w / 2` transpose-energy blowup witnesses -/

private example :
    (shiftRegisterROBP 2).IsRegular ∧
    ¬ (shiftRegisterROBP 2).IsPermutation ∧
    (∀ z : BitString 1,
      let u : Fin 4 → ℝ := fun s => (if s.val % 2 = 0 then 1 else -1) / Real.sqrt (2 ^ 2)
      (∑ s, u s = 0) ∧ (∑ s, u s ^ 2 = 1) ∧
      (∑ t, (∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP 2).stepAt r 0) s t *
        u s) ^ 2 = 2)) ∧
    (∀ z : BitString 2,
      let u : Fin 8 → ℝ := fun s => (if s.val % 2 = 0 then 1 else -1) / Real.sqrt (2 ^ 3)
      (∑ s, u s = 0) ∧ (∑ s, u s ^ 2 = 1) ∧
      (∑ t, (∑ s, fnMat (fun r => (List.ofFn z).foldlIdx (shiftRegisterROBP 3).stepAt r 0) s t *
        u s) ^ 2 = 4)) := by
  refine ⟨shiftRegisterROBP_isRegular (by decide), ?_, fun z => ?_, fun z => ?_⟩
  · intro hperm
    have hinj := (hperm ⟨0, by decide⟩ false).1
    have heq : (0 : Fin 4) = 2 := hinj (by decide)
    exact absurd heq (by decide)
  · have h := shiftRegisterROBP_transpose_energy_eq (k := 2) (by decide) z
    refine ⟨h.1, h.2.1, ?_⟩
    simpa [show ((2 : ℝ) ^ 2) / 2 = 2 by norm_num] using h.2.2
  · have h := shiftRegisterROBP_transpose_energy_eq (k := 3) (by decide) z
    refine ⟨h.1, h.2.1, ?_⟩
    simpa [show ((2 : ℝ) ^ 3) / 2 = 4 by norm_num] using h.2.2

/-! ### 4. Standard-3 axiom audits -/

/--
info: 'Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_expectMat_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_expectMat_perm

/--
info: 'Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_target_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.bilinearBound_inwStepMat_sub_target_perm

/--
info: 'Cslib.Crypto.PRG.INW.abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.abs_dens_eval_blocksEquiv_sub_le_one_sixth_of_isBlockMixing

/--
info: 'Cslib.Crypto.PRG.INW.seedBits_explicitMixingTower_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.seedBits_explicitMixingTower_le

/--
info: 'Cslib.Crypto.PRG.INW.explicitMixingTower_logSeed_fools_mixingPermROBP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.explicitMixingTower_logSeed_fools_mixingPermROBP

/--
info: 'Cslib.Crypto.PRG.INW.secure_explicitMixingTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.secure_explicitMixingTower

/--
info: 'Cslib.Crypto.PRG.INW.expect_normSq_fnMat_mulVec_of_isRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.expect_normSq_fnMat_mulVec_of_isRegular

/--
info: 'Cslib.Crypto.PRG.INW.shiftRegisterROBP_transpose_energy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PRG.INW.shiftRegisterROBP_transpose_energy_eq
