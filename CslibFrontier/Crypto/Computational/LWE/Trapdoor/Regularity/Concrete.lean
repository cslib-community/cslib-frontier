/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Foundations.Data.Matrix.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete finite-control trapdoor regularity bounds, recovery, and refutations

Packages the Micciancio–Peikert leftover-hash trapdoor regularity bounds of
`CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity` into canonical word ensembles,
unbounded and finite-control (`WithinDistinguisherControl`) `Game.IndistinguishableWithin` security
bounds, uniform strict-PPT `ComputationallyIndistinguishable` recovery, and sharp parameter/noise
refutation witnesses (`#4088`, `#5285`).

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.trapdoorPublicWord`: canonical row-major `Cslib.Matrix.toBinary`
  encoding of a partitioned `[Abar | B]` matrix over `ZMod (2 ^ w)`.
* `Cslib.Crypto.LWE.Trapdoor.mulTrapdoorLaw`,
  `Cslib.Crypto.LWE.Trapdoor.mulTrapdoorWordLaw`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapPublicWordLaw`: pair and binary-word ensembles for
  `(Abar, Abar * R)` and the public matrix of `genTrap`.
* `Cslib.Crypto.LWE.Trapdoor.genTrapRightBlockDist`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapTagOneWordDist`,
  `Cslib.Crypto.LWE.Trapdoor.binaryTrapdoorRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.binaryTrapdoorFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.genTrapFixedRangeDist`: explicit tag/right-block, column-range, and
  uniform strict-PPT small-`mbar` refutation distinguishers.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.length_trapdoorPublicWord`,
  `Cslib.Crypto.LWE.Trapdoor.map_trapdoorPublicWord_uniform`: length and uniform-bitstring
  bijection for `trapdoorPublicWord`.
* `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulBinaryTrapdoor`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulSampleTrapdoorMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_genTrap`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulBinaryTrapdoorWord_control`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_mulSampleTrapdoorWord_control`,
  `Cslib.Crypto.LWE.Trapdoor.indistinguishableWithin_genTrapWord_control`: concrete statistical and
  finite-control `lhlBound` indistinguishability bounds.
* `Cslib.Crypto.LWE.Trapdoor.computationallyIndistinguishable_mulBinaryTrapdoorWord`,
  `Cslib.Crypto.LWE.Trapdoor.computationallyIndistinguishable_mulSampleTrapdoorWord`,
  `Cslib.Crypto.LWE.Trapdoor.computationallyIndistinguishable_genTrapWord`: uniform strict-PPT
  pseudorandomness recovery from finite-control regularity bounds and `negligible_lhlBound`.
* `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapRightBlockDist`,
  `Cslib.Crypto.LWE.Trapdoor.not_genTrap_indistinguishableWithin_of_zero`: `η = 0 ∨ mbar = 0`
  full right-block recovery break.
* `Cslib.Crypto.LWE.Trapdoor.isPPT_genTrapTagOneWordDist`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapTagOneWordDist`,
  `Cslib.Crypto.LWE.Trapdoor.exists_controlProfile_not_genTrap_controlWithin_of_zero`,
  `Cslib.Crypto.LWE.Trapdoor.not_computationallyIndistinguishable_genTrapWord_of_zero`: uniform
  strict-PPT break against `genTrap ... 1` whenever `η = 0` or `mbar = 0`.
* `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_binaryTrapdoorRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.not_mulBinaryTrapdoor_indistinguishableWithin_range`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.not_genTrap_indistinguishableWithin_range`: parameterized column-range
  sharpness breaks for `mbar < w * n` and `(2 * η + 1) ^ mbar < 2 ^ (w * n)`.
* `Cslib.Crypto.LWE.Trapdoor.isPPT_binaryTrapdoorFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_binaryTrapdoorFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.exists_controlProfile_not_binaryTrapdoor_controlWithin_oneCol`,
  `Cslib.Crypto.LWE.Trapdoor.not_computationallyIndistinguishable_binaryTrapdoorWord_oneCol`,
  `Cslib.Crypto.LWE.Trapdoor.isPPT_genTrapFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.one_sub_le_advantage_genTrapFixedRangeDist`,
  `Cslib.Crypto.LWE.Trapdoor.exists_controlProfile_not_genTrap_controlWithin_oneCol`,
  `Cslib.Crypto.LWE.Trapdoor.not_computationallyIndistinguishable_genTrapWord_oneCol`: computable
  uniform strict-PPT small-`mbar` (`mbar = 1`) refutations for binary and centered-binomial
  trapdoors.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 5.2 (Algorithm 1 and Theorem 5.1; numbering following
  IACR ePrint 2011/501).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString
open Cslib.Probability.ControlTime Turing.MultiTapeTM Filter
open scoped NNReal ENNReal _root_.Matrix

/-! ### Canonical trapdoor matrix words and ensembles -/

section Encodings

private def trapdoorMatrixEquiv (n mbar w : ℕ) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ≃
      _root_.Matrix (Fin n) (Fin (mbar + n * w)) (ZMod (2 ^ w)) where
  toFun A i k :=
    (finSumFinEquiv.symm k).elim (fun j => A i (Sum.inl j))
      (fun q => A i (Sum.inr (finProdFinEquiv.symm q)))
  invFun M i x :=
    M i (finSumFinEquiv (match x with
      | Sum.inl j => Sum.inl j
      | Sum.inr p => Sum.inr (finProdFinEquiv p)))
  left_inv A := by
    ext i x
    rcases x with j | ⟨r, c⟩
    · simp
    · simp only [Sum.elim_inr, Equiv.symm_apply_apply]
  right_inv M := by
    ext i k
    rcases hk : finSumFinEquiv.symm k with j | q
    · have hk' : k = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq _).mp hk
      subst hk'
      simp
    · have hk' : k = finSumFinEquiv (Sum.inr q) := (Equiv.symm_apply_eq _).mp hk
      subst hk'
      simp only [Sum.elim_inr, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private def fromColsEquiv (n mbar w : ℕ) :
    (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) ≃
      _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) where
  toFun pair := _root_.Matrix.fromCols pair.1 pair.2
  invFun A := (A.toCols₁, A.toCols₂)
  left_inv := fun ⟨_, _⟩ => by ext <;> simp
  right_inv _ := by simp

private def matrixBitsEquiv (rows cols w : ℕ) :
    _root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)) ≃ (Fin (rows * cols * w) → Bool) where
  toFun M k := (Cslib.Matrix.toBinary M)[k.val]'(by simp)
  invFun b := Cslib.Matrix.ofBinary rows cols w (List.ofFn b)
  left_inv M := by
    have h : List.ofFn (fun k : Fin (rows * cols * w) =>
        (Cslib.Matrix.toBinary M)[k.val]'(by simp)) = Cslib.Matrix.toBinary M :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    dsimp only
    rw [h, Cslib.Matrix.ofBinary_toBinary]
  right_inv b := by
    have hlen : (List.ofFn b).length = rows * cols * w := by simp
    have h : Cslib.Matrix.toBinary (Cslib.Matrix.ofBinary rows cols w (List.ofFn b)) =
        List.ofFn b :=
      Cslib.Matrix.toBinary_ofBinary hlen
    funext k
    simp [h]

private theorem map_toBinary_matrix_uniform (rows cols w : ℕ) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)))).map
        Cslib.Matrix.toBinary =
      BitString.uniformList (rows * cols * w) := by
  unfold BitString.uniformList
  relabel_uniform (matrixBitsEquiv rows cols w) with M
  exact (List.ext_getElem (by simp) fun i _ _ => by simp [matrixBitsEquiv]).symm

/-- Canonical row-major `Cslib.Matrix.toBinary` encoding of a partitioned trapdoor matrix
`[Abar | B] : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))`. -/
@[expose] def trapdoorPublicWord {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) : List Bool :=
  Cslib.Matrix.toBinary fun (i : Fin n) (k : Fin (mbar + n * w)) =>
    (finSumFinEquiv.symm k).elim (fun j => A i (Sum.inl j))
      (fun q => A i (Sum.inr (finProdFinEquiv.symm q)))

/-- Exact bit length of `trapdoorPublicWord A`. -/
@[simp] theorem length_trapdoorPublicWord {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) :
    (trapdoorPublicWord A).length = n * (mbar + n * w) * w :=
  Cslib.Matrix.length_toBinary _

/-- Serializing a uniform `Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))` via
`trapdoorPublicWord` yields `BitString.uniformList (n * (mbar + n * w) * w)`. -/
theorem map_trapdoorPublicWord_uniform (n mbar w : ℕ) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))).map
        trapdoorPublicWord =
      BitString.uniformList (n * (mbar + n * w) * w) := by
  rw [← map_toBinary_matrix_uniform]
  relabel_uniform (trapdoorMatrixEquiv n mbar w)

private theorem map_fromCols_trapdoorPublicWord_uniform (n mbar w : ℕ) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).map
        (fun pair => trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2)) =
      BitString.uniformList (n * (mbar + n * w) * w) := by
  rw [← map_trapdoorPublicWord_uniform]
  relabel_uniform (fromColsEquiv n mbar w)

private theorem binaryEntry_trapdoorPublicWord_inl {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (i : Fin n) (j : Fin mbar) :
    (Cslib.Matrix.binaryEntry (mbar + n * w) w (trapdoorPublicWord A) i.val j.val :
        ZMod (2 ^ w)) =
      A i (Sum.inl j) := by
  have hword : trapdoorPublicWord A = Cslib.Matrix.toBinary (trapdoorMatrixEquiv n mbar w A) :=
    rfl
  rw [hword]
  have h := Cslib.Matrix.binaryEntry_toBinary (trapdoorMatrixEquiv n mbar w A) i
    (Fin.castAdd (n * w) j)
  have heq : (finSumFinEquiv.symm (Fin.castAdd (n * w) j) : Fin mbar ⊕ Fin (n * w)) =
      Sum.inl j := (Equiv.symm_apply_eq _).mpr rfl
  have hrhs : trapdoorMatrixEquiv n mbar w A i (Fin.castAdd (n * w) j) = A i (Sum.inl j) := by
    change (finSumFinEquiv.symm (Fin.castAdd (n * w) j)).elim _ _ = _
    rw [heq]
    rfl
  simpa [Fin.val_castAdd, hrhs] using h

private theorem binaryEntry_trapdoorPublicWord_inr {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (i : Fin n) (r : Fin n) (c : Fin w) :
    (Cslib.Matrix.binaryEntry (mbar + n * w) w (trapdoorPublicWord A) i.val
        (mbar + (c.val + w * r.val)) : ZMod (2 ^ w)) =
      A i (Sum.inr (r, c)) := by
  have hword : trapdoorPublicWord A = Cslib.Matrix.toBinary (trapdoorMatrixEquiv n mbar w A) :=
    rfl
  rw [hword]
  have h := Cslib.Matrix.binaryEntry_toBinary (trapdoorMatrixEquiv n mbar w A) i
    (Fin.natAdd mbar (finProdFinEquiv (r, c)))
  have heq : (finSumFinEquiv.symm (Fin.natAdd mbar (finProdFinEquiv (r, c))) :
      Fin mbar ⊕ Fin (n * w)) = Sum.inr (finProdFinEquiv (r, c)) :=
    (Equiv.symm_apply_eq _).mpr rfl
  have hrhs : trapdoorMatrixEquiv n mbar w A i (Fin.natAdd mbar (finProdFinEquiv (r, c))) =
      A i (Sum.inr (r, c)) := by
    change (finSumFinEquiv.symm (Fin.natAdd mbar (finProdFinEquiv (r, c)))).elim _ _ = _
    rw [heq, Sum.elim_inr, Equiv.symm_apply_apply]
  rw [hrhs] at h
  simpa [Fin.val_natAdd, finProdFinEquiv] using h

/-- Joint pair law `(Abar, Abar * R)` for uniform `Abar` and trapdoor sampler `trapS`. -/
@[expose] noncomputable def mulTrapdoorLaw (n mbar w : ℕ)
    (trapS : ProbComp (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)) :
    PMF (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
    (ProbComp.eval trapS).map fun R => (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)))

/-- Canonical word law for `(Abar, Abar * R)` serialized as `[Abar | Abar * R]`. -/
@[expose] noncomputable def mulTrapdoorWordLaw (n mbar w : ℕ)
    (trapS : ProbComp (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)) : PMF (List Bool) :=
  (mulTrapdoorLaw n mbar w trapS).map fun pair =>
    trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2)

/-- Canonical public-matrix word law for `genTrap n mbar w η H`. -/
@[expose] noncomputable def genTrapPublicWordLaw (n mbar w η : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) : PMF (List Bool) :=
  (ProbComp.eval (genTrap n mbar w η H)).map fun out => trapdoorPublicWord out.1

end Encodings

/-! ### Statistical, finite-control, and asymptotic regularity bounds -/

section ConcreteBounds

private theorem indistinguishableWithin_of_closeTo_family {Adversary : Type*}
    {α : ℕ → Type} {real ideal : ∀ κ, PMF (α κ)}
    {evalGame : Adversary → ∀ κ, α κ → Game} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (real κ) (ideal κ) (ε κ)) :
    Game.IndistinguishableWithin
      (fun D κ => (real κ).bind (evalGame D κ))
      (fun D κ => (ideal κ).bind (evalGame D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => ε κ) := fun κ _ D _ =>
  Game.advantage_bind_le_of_closeTo (hclose κ) (evalGame D κ)

private theorem indistinguishableWithin_word_of_closeTo {n mbar w : ℕ → ℕ}
    {real : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (real κ) (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
      (ε κ)) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ => distinguishingGame (real κ) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => ε κ) := fun κ _ D _ =>
  Game.advantage_bind_le_of_closeTo (hclose κ) fun word => ProbComp.eval (D κ word)

private theorem computationallyIndistinguishable_of_eventually_closeTo_lhl
    {n mbar w η : ℕ → ℕ} {real : ℕ → PMF (List Bool)}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hη : ∀ᶠ κ in atTop, 1 ≤ η κ)
    (hclose : ∀ κ, 1 ≤ η κ →
      CloseTo (real κ) (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
        (lhlBound (n κ) (mbar κ) (w κ))) :
    ComputationallyIndistinguishable real
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) := by
  refine indistinguishable_of_controlWithin (ε := fun κ _ =>
      if 1 ≤ η κ then lhlBound (n κ) (mbar κ) (w κ) else 1) (fun κ _ D _ => ?_) (fun _ _ => ?_)
  · dsimp only
    split_ifs with h
    · exact Game.advantage_bind_le_of_closeTo (hclose κ h) _
    · exact Game.advantage_le_one _ _
  · exact negligible_of_eventually_le (negligible_lhlBound hcount hmargin)
      (hη.mono fun κ h => by simp [h])

private theorem closeTo_mulBinaryTrapdoorWord (n mbar w : ℕ) :
    CloseTo (mulTrapdoorWordLaw n mbar w (sampleBinaryTrapdoor mbar n w))
      (BitString.uniformList (n * (mbar + n * w) * w)) (lhlBound n mbar w) := by
  simpa only [mulTrapdoorWordLaw, mulTrapdoorLaw, map_fromCols_trapdoorPublicWord_uniform] using
    (closeTo_mul_binaryTrapdoor_uniform n mbar w).map
      (fun pair => trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2))

private theorem closeTo_mulSampleTrapdoorWord (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η) :
    CloseTo (mulTrapdoorWordLaw n mbar w (sampleTrapdoorMatrix mbar n w η))
      (BitString.uniformList (n * (mbar + n * w) * w)) (lhlBound n mbar w) := by
  simpa only [mulTrapdoorWordLaw, mulTrapdoorLaw, map_fromCols_trapdoorPublicWord_uniform] using
    (closeTo_mul_sampleTrapdoorMatrix_uniform n mbar w hη).map
      (fun pair => trapdoorPublicWord (_root_.Matrix.fromCols pair.1 pair.2))

private theorem closeTo_genTrapWord (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo (genTrapPublicWordLaw n mbar w η H)
      (BitString.uniformList (n * (mbar + n * w) * w)) (lhlBound n mbar w) := by
  simpa only [genTrapPublicWordLaw, PMF.map_comp, Function.comp_def,
    map_trapdoorPublicWord_uniform] using
    (closeTo_genTrap_fst_uniform n mbar w hη H).map trapdoorPublicWord

/-- Unbounded concrete leftover-hash regularity bound for `(Abar, Abar * R)` with binary
trapdoors `sampleBinaryTrapdoor`. -/
theorem indistinguishableWithin_mulBinaryTrapdoor (n mbar w : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (_root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)) ×
            _root_.Matrix (Fin (n κ)) (Fin (n κ) × Fin (w κ)) (ZMod (2 ^ w κ))) → Game) κ =>
        (mulTrapdoorLaw (n κ) (mbar κ) (w κ)
          (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ))).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_of_closeTo_family fun κ =>
    closeTo_mul_binaryTrapdoor_uniform (n κ) (mbar κ) (w κ)

/-- Unbounded concrete leftover-hash regularity bound for `(Abar, Abar * R)` with centered-binomial
trapdoors `sampleTrapdoorMatrix` (`1 ≤ η κ`). -/
theorem indistinguishableWithin_mulSampleTrapdoorMatrix (n mbar w η : ℕ → ℕ)
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, (_root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)) ×
            _root_.Matrix (Fin (n κ)) (Fin (n κ) × Fin (w κ)) (ZMod (2 ^ w κ))) → Game) κ =>
        (mulTrapdoorLaw (n κ) (mbar κ) (w κ)
          (sampleTrapdoorMatrix (mbar κ) (n κ) (w κ) (η κ))).bind (D κ))
      (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_of_closeTo_family fun κ =>
    closeTo_mul_sampleTrapdoorMatrix_uniform (n κ) (mbar κ) (w κ) (hη κ)

/-- Unbounded concrete regularity bound comparing the public matrix of `genTrap` against
`genTrapIdeal` whenever `∀ κ, 1 ≤ η κ`. -/
theorem indistinguishableWithin_genTrap (n mbar w η : ℕ → ℕ)
    (H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (mbar κ) ⊕ (Fin (n κ) × Fin (w κ)))
            (ZMod (2 ^ w κ)) → Game) κ =>
        ((ProbComp.eval (genTrap (n κ) (mbar κ) (w κ) (η κ) (H κ))).map Prod.fst).bind (D κ))
      (fun D κ => (ProbComp.eval (genTrapIdeal (n κ) (mbar κ) (w κ) (H κ))).bind (D κ))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_of_closeTo_family fun κ =>
    closeTo_genTrap_fst_genTrapIdeal (n κ) (mbar κ) (w κ) (hη κ) (H κ)

/-- Finite-control (`WithinDistinguisherControl`) word-level regularity bound for `(Abar, Abar * R)`
with binary trapdoors `sampleBinaryTrapdoor`. -/
theorem indistinguishableWithin_mulBinaryTrapdoorWord_control (n mbar w : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw (n κ) (mbar κ) (w κ)
            (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ))) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_word_of_closeTo fun κ =>
    closeTo_mulBinaryTrapdoorWord (n κ) (mbar κ) (w κ)

/-- Finite-control (`WithinDistinguisherControl`) word-level regularity bound for `(Abar, Abar * R)`
with centered-binomial trapdoors `sampleTrapdoorMatrix` (`1 ≤ η κ`). -/
theorem indistinguishableWithin_mulSampleTrapdoorWord_control (n mbar w η : ℕ → ℕ)
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame
          (mulTrapdoorWordLaw (n κ) (mbar κ) (w κ)
            (sampleTrapdoorMatrix (mbar κ) (n κ) (w κ) (η κ))) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_word_of_closeTo fun κ =>
    closeTo_mulSampleTrapdoorWord (n κ) (mbar κ) (w κ) (hη κ)

/-- Finite-control (`WithinDistinguisherControl`) word-level regularity bound for the public
matrix of `genTrap` whenever `∀ κ, 1 ≤ η κ`. -/
theorem indistinguishableWithin_genTrapWord_control (n mbar w η : ℕ → ℕ)
    (H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hη : ∀ κ, 1 ≤ η κ) :
    Game.IndistinguishableWithin
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) (H κ)) (D κ))
      (fun (D : Cslib.Crypto.Distinguisher) κ =>
        distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) (D κ))
      WithinDistinguisherControl (fun κ _ => lhlBound (n κ) (mbar κ) (w κ)) :=
  indistinguishableWithin_word_of_closeTo fun κ =>
    closeTo_genTrapWord (n κ) (mbar κ) (w κ) (hη κ) (H κ)

/-- Asymptotic uniform strict-PPT pseudorandomness recovery for `(Abar, Abar * R)` with binary
trapdoors from finite-control regularity bounds and `negligible_lhlBound`. -/
theorem computationallyIndistinguishable_mulBinaryTrapdoorWord {n mbar w : ℕ → ℕ}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ) :
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw (n κ) (mbar κ) (w κ) (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ)))
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  indistinguishable_of_controlWithin
    (indistinguishableWithin_mulBinaryTrapdoorWord_control n mbar w)
    fun _ _ => negligible_lhlBound hcount hmargin

/-- Asymptotic uniform strict-PPT pseudorandomness recovery for `(Abar, Abar * R)` with
centered-binomial trapdoors whenever `1 ≤ η κ` holds eventually and `w κ * n κ + 2 * κ ≤ mbar κ`
eventually. -/
theorem computationallyIndistinguishable_mulSampleTrapdoorWord {n mbar w η : ℕ → ℕ}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hη : ∀ᶠ κ in atTop, 1 ≤ η κ) :
    ComputationallyIndistinguishable
      (fun κ =>
        mulTrapdoorWordLaw (n κ) (mbar κ) (w κ)
          (sampleTrapdoorMatrix (mbar κ) (n κ) (w κ) (η κ)))
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  computationallyIndistinguishable_of_eventually_closeTo_lhl hcount hmargin hη fun κ h =>
    closeTo_mulSampleTrapdoorWord (n κ) (mbar κ) (w κ) h

/-- Asymptotic uniform strict-PPT pseudorandomness recovery for `genTrap` public matrices
([MicciancioPeikert2012], Theorem 5.1 statistical instantiation) whenever `n κ * w κ` is
polynomially bounded, `w κ * n κ + 2 * κ ≤ mbar κ` eventually, and `1 ≤ η κ` eventually. -/
theorem computationallyIndistinguishable_genTrapWord {n mbar w η : ℕ → ℕ}
    (H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hη : ∀ᶠ κ in atTop, 1 ≤ η κ) :
    ComputationallyIndistinguishable
      (fun κ => genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) (H κ))
      (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  computationallyIndistinguishable_of_eventually_closeTo_lhl hcount hmargin hη fun κ h =>
    closeTo_genTrapWord (n κ) (mbar κ) (w κ) h (H κ)

end ConcreteBounds

/-! ### Concrete sharpness and boundary refutation witnesses -/

section Refutations

private theorem not_negligible_of_frequently_le {ε : ℕ → ℝ≥0} {c : ℝ≥0} (hc : 0 < c)
    (hfreq : ∃ᶠ κ in atTop, c ≤ ε κ) : ¬ Negligible ε := by
  intro hneg
  obtain ⟨m, hm⟩ := (negligible_iff ε).mp hneg 0 c hc
  obtain ⟨κ, hκm, hκc⟩ := hfreq.forall_exists_of_atTop m
  exact not_lt_of_ge hκc (by simpa using hm κ hκm)

private theorem mem_genTrap_support {n mbar w η : ℕ}
    {H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))}
    {out : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hout : out ∈ (ProbComp.eval (genTrap n mbar w η H)).support) :
    ∃ Abar R, (∀ j p, (R j p).natAbs ≤ η) ∧ out = (taggedMatrix w Abar R H, R) := by
  rcases out with ⟨A, R⟩
  supp_cases hout [genTrap, eval_sampleMatrix, mem_support_sampleTrapdoorMatrix_iff] with
    ⟨Abar, R, hR, rfl, rfl⟩
  exact ⟨Abar, R, hR, rfl⟩

private theorem genTrap_zero_mul_eq {n mbar w η : ℕ}
    (hzero : η = 0 ∨ mbar = 0)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ η) :
    Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)) = 0 := by
  ext i p
  rcases hzero with rfl | rfl
  · have h0 : R = 0 := by
      ext j q
      exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hR j q))
    subst h0
    simp
  · simp

private theorem coe_succProbability_bind_decide_eq_toOuterMeasure {α : Type*} (μ : PMF α)
    (p : α → Bool) :
    ((Game.succProbability (μ.bind fun a => PMF.pure (p a)) : ℝ≥0) : ℝ≥0∞) =
      μ.toOuterMeasure {a | p a = true} := by
  rw [Game.coe_succProbability_ennreal, PMF.toOuterMeasure_apply]
  simp only [PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero, eq_comm (a := true)]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = true <;> simp [ha]

private theorem not_computationallyIndistinguishable_of_one_sub_div_two_pow
    {w : ℕ → ℕ} {real ideal : ℕ → PMF (List Bool)}
    {D : Cslib.Crypto.Distinguisher} (hD : IsPPT encBool D)
    {q k : ℕ} {b : ℝ≥0} (hb0 : 0 < b) (hb1 : b < 1)
    (hpow : (q : ℝ≥0) / b ≤ (2 : ℝ≥0) ^ k)
    (hfreq : ∃ᶠ κ in atTop,
      k ≤ w κ ∧
        (1 : ℝ≥0) - (q : ℝ≥0) / (2 : ℝ≥0) ^ w κ ≤
          Game.advantage (distinguishingGame (real κ) (D κ)) (distinguishingGame (ideal κ) (D κ))) :
    ¬ ComputationallyIndistinguishable real ideal := by
  intro hind
  have hc : 0 < (1 : ℝ≥0) - b := tsub_pos_of_lt hb1
  refine not_negligible_of_frequently_le hc (hfreq.mono fun κ ⟨hwk, hadv⟩ => ?_) (hind D hD)
  dsimp only
  have hle : (q : ℝ≥0) / (2 : ℝ≥0) ^ w κ ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hb0] at hpow
    have h2pow : (2 : ℝ≥0) ^ k ≤ (2 : ℝ≥0) ^ w κ :=
      pow_le_pow_right₀ (by norm_num) hwk
    calc (q : ℝ≥0) ≤ (2 : ℝ≥0) ^ k * b := hpow
      _ ≤ (2 : ℝ≥0) ^ w κ * b := mul_le_mul_of_nonneg_right h2pow hb0.le
      _ = b * (2 : ℝ≥0) ^ w κ := mul_comm _ _
  exact (tsub_le_tsub_left hle 1).trans hadv

/-! #### 1. Zero-noise (`η = 0`) and zero-width (`mbar = 0`) collapse -/

/-- Typed right-block distinguisher testing `A.toCols₂ = H * gadgetMatrix w`. -/
@[expose] noncomputable def genTrapRightBlockDist (n mbar w : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) → Game :=
  fun A => PMF.pure (decide (A.toCols₂ = H * gadgetMatrix w))

/-- Exact `1 - 2 ^ (-(w * (n * (n * w))))` advantage lower bound for `genTrapRightBlockDist`
whenever `η = 0` or `mbar = 0`. -/
theorem one_sub_le_advantage_genTrapRightBlockDist {n mbar w η : ℕ}
    (hzero : η = 0 ∨ mbar = 0)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (1 : ℝ≥0) - ((2 : ℝ≥0) ^ (w * (n * (n * w))))⁻¹ ≤
      Game.advantage
        (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
          (genTrapRightBlockDist n mbar w H))
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRightBlockDist n mbar w H)) := by
  classical
  have hreal :
      Game.succProbability
          (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
            (genTrapRightBlockDist n mbar w H)) = 1 := by
    have hpmf :
        ((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
            (genTrapRightBlockDist n mbar w H) =
          PMF.pure true := by
      refine PMF.bind_eq_pure_of_forall_mem_support fun A hA => ?_
      rw [PMF.mem_support_map_iff] at hA
      rcases hA with ⟨out, hout, rfl⟩
      obtain ⟨Abar, R, hR, hEq⟩ := mem_genTrap_support hout
      rw [hEq]
      have hmul := genTrap_zero_mul_eq hzero Abar R hR
      simp [genTrapRightBlockDist, taggedMatrix, taggedRightBlock, hmul]
    rw [hpmf, Game.succProbability]
    simp
  have hideal :
      Game.succProbability
          ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRightBlockDist n mbar w H)) ≤
        ((2 : ℝ≥0) ^ (w * (n * (n * w))))⁻¹ := by
    have hidealEq :
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind (genTrapRightBlockDist n mbar w H)) =
          (PMF.uniformOfFintype
              (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
                _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
            (fun pair =>
              genTrapRightBlockDist n mbar w H (fromColsEquiv n mbar w pair)) := by
      rw [eval_genTrapIdeal_eq_uniform]
      relabel_uniform ← (fromColsEquiv n mbar w)
    have hsub :
        ((PMF.uniformOfFintype
            (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
              _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
          fun pair =>
            genTrapRightBlockDist n mbar w H (fromColsEquiv n mbar w pair)) =
          (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
            fun B => PMF.pure (decide (B = H * gadgetMatrix w)) := by
      rw [← PMF.uniformOfFintype_prod_map_snd
          (α := _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
          (β := _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))),
        PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun pair => ?_)
      simp only [Function.comp_def, genTrapRightBlockDist, fromColsEquiv, Equiv.coe_fn_mk]
      congr 2
    rw [← ENNReal.coe_le_coe, hidealEq, hsub, coe_succProbability_bind_decide_eq_toOuterMeasure]
    have hcard :
        Fintype.card (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) =
          2 ^ (w * (n * (n * w))) := by
      change Fintype.card (Fin n → Fin n × Fin w → ZMod (2 ^ w)) = _
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, ← pow_mul]
      ring
    rw [PMF.toOuterMeasure_uniformOfFintype, hcard]
    have hfilt : (Finset.univ.filter (· ∈ {B : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))
        | decide (B = H * gadgetMatrix w) = true})).card = 1 := by
      have h : (Finset.univ.filter (· ∈ {B : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))
          | decide (B = H * gadgetMatrix w) = true})) = {H * gadgetMatrix w} := by
        ext B
        simp
      rw [h, Finset.card_singleton]
    rw [hfilt, Nat.cast_one, one_mul]
    push_cast
    exact le_rfl
  exact Game.tsub_le_advantage_of_le hreal.ge hideal

/-- Any unbounded `Game.IndistinguishableWithin` claim comparing `genTrap` and `genTrapIdeal`
below `1 - 2 ^ (-(w κ * (n κ * (n κ * w κ))))` is refuted when `η κ = 0 ∨ mbar κ = 0`. -/
theorem not_genTrap_indistinguishableWithin_of_zero {n mbar w η : ℕ → ℕ}
    {H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ))}
    {ε : ℕ → Unit → ℝ≥0} (κ : ℕ) (hzero : η κ = 0 ∨ mbar κ = 0)
    (hlt : ε κ () < 1 - ((2 : ℝ≥0) ^ (w κ * (n κ * (n κ * w κ))))⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (mbar κ) ⊕ (Fin (n κ) × Fin (w κ)))
              (ZMod (2 ^ w κ)) → Game) κ =>
          ((ProbComp.eval (genTrap (n κ) (mbar κ) (w κ) (η κ) (H κ))).map Prod.fst).bind (D κ))
        (fun D κ => (ProbComp.eval (genTrapIdeal (n κ) (mbar κ) (w κ) (H κ))).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) ε :=
  fun hind =>
    not_le_of_gt
      (lt_of_lt_of_le hlt (one_sub_le_advantage_genTrapRightBlockDist hzero (H κ)))
      (hind κ () (fun k => genTrapRightBlockDist (n k) (mbar k) (w k) (H k)) trivial)

/-- Computable uniform strict-PPT word distinguisher for `genTrap ... 1`: tests whether entry
`(0, mbar κ)` (`(H * G - Abar * R) 0 (0, 0)`) equals `1` modulo `2 ^ w κ`. -/
@[expose] def genTrapTagOneWordDist (n mbar w : ℕ → ℕ) : Cslib.Crypto.Distinguisher :=
  fun κ word =>
    pure (decide (Cslib.Matrix.binaryEntry (mbar κ + n κ * w κ) (w κ) word 0 (mbar κ) == 1))

/-- `genTrapTagOneWordDist` is uniform strict PPT whenever `n`, `mbar`, and `w` are unary
polynomial-time computable. -/
theorem isPPT_genTrapTagOneWordDist {n mbar w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (genTrapTagOneWordDist n mbar w) := by
  have : ComputableInPolyTime (fun p : ℕ × List Bool =>
      Cslib.Matrix.binaryEntry (mbar p.1 + n p.1 * w p.1) (w p.1) p.2 0 (mbar p.1))
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.matrixBinaryEntry (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  realize_ppt [genTrapTagOneWordDist]

/-- Exact `1 - (2 ^ w κ)⁻¹` distinguishing advantage lower bound for `genTrapTagOneWordDist`
against `genTrap (n κ) (mbar κ) (w κ) (η κ) 1` when `η κ = 0 ∨ mbar κ = 0`, `1 ≤ n κ`, and
`1 ≤ w κ`. -/
theorem one_sub_le_advantage_genTrapTagOneWordDist {n mbar w η : ℕ → ℕ} (κ : ℕ)
    (hn : 1 ≤ n κ) (hw : 1 ≤ w κ) (hzero : η κ = 0 ∨ mbar κ = 0) :
    (1 : ℝ≥0) - ((2 : ℝ≥0) ^ w κ)⁻¹ ≤
      Game.advantage
        (distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
          (genTrapTagOneWordDist n mbar w κ))
        (distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
          (genTrapTagOneWordDist n mbar w κ)) := by
  have hn0 : 0 < n κ := hn
  have hw0 : 0 < w κ := hw
  have hlt1 : 1 < 2 ^ w κ := one_lt_pow₀ (by norm_num) (by omega)
  have : Fact (1 < 2 ^ w κ) := ⟨hlt1⟩
  have hreal :
      Game.succProbability
          (distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
            (genTrapTagOneWordDist n mbar w κ)) = 1 := by
    have hpmf :
        distinguishingGame (genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
            (genTrapTagOneWordDist n mbar w κ) =
          PMF.pure true := by
      rw [distinguishingGame_eq_bind]
      refine PMF.bind_eq_pure_of_forall_mem_support fun word hword => ?_
      rw [genTrapPublicWordLaw, PMF.mem_support_map_iff] at hword
      rcases hword with ⟨out, hout, rfl⟩
      obtain ⟨Abar, R, hR, hEq⟩ := mem_genTrap_support hout
      rw [hEq]
      have hmul := genTrap_zero_mul_eq hzero Abar R hR
      have hentry := binaryEntry_trapdoorPublicWord_inr
        (taggedMatrix (w κ) Abar R 1) ⟨0, hn0⟩ ⟨0, hn0⟩ ⟨0, hw0⟩
      have htag : taggedMatrix (w κ) Abar R 1 ⟨0, hn0⟩ (Sum.inr (⟨0, hn0⟩, ⟨0, hw0⟩)) = 1 := by
        simp [taggedMatrix, taggedRightBlock, hmul]
      simp only [mul_zero, add_zero] at hentry
      rw [htag] at hentry
      have hval : Cslib.Matrix.binaryEntry (mbar κ + n κ * w κ) (w κ)
          (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)) 0 (mbar κ) = 1 := by
        have hlt := Cslib.Matrix.binaryEntry_lt (mbar κ + n κ * w κ) (w κ)
          (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)) 0 (mbar κ)
        have hv := congrArg ZMod.val hentry
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one] using hv
      simp [genTrapTagOneWordDist, hval]
    rw [hpmf, Game.succProbability]
    simp
  have hrand :
      Game.succProbability
          (distinguishingGame (BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ))
            (genTrapTagOneWordDist n mbar w κ)) ≤
        ((2 : ℝ≥0) ^ w κ)⁻¹ := by
    rw [← ENNReal.coe_le_coe, distinguishingGame_eq_bind]
    change ((Game.succProbability
        ((BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)).bind fun word =>
          ProbComp.eval (genTrapTagOneWordDist n mbar w κ word)) : ℝ≥0) : ℝ≥0∞) ≤ _
    rw [← map_toBinary_matrix_uniform, PMF.bind_map]
    simp only [Function.comp_def, genTrapTagOneWordDist, ProbComp.eval_pure,
      coe_succProbability_bind_decide_eq_toOuterMeasure]
    let i0 : Fin (n κ) := ⟨0, hn0⟩
    let j0 : Fin (mbar κ + n κ * w κ) := ⟨mbar κ, by
      have : 0 < n κ * w κ := Nat.mul_pos hn0 hw0
      omega⟩
    have hm :
        (PMF.uniformOfFintype
            (_root_.Matrix (Fin (n κ)) (Fin (mbar κ + n κ * w κ)) (ZMod (2 ^ w κ)))).map
            (fun M => M i0 j0) =
          PMF.uniformOfFintype (ZMod (2 ^ w κ)) := by
      have hrow :
          (PMF.uniformOfFintype
              (_root_.Matrix (Fin (n κ)) (Fin (mbar κ + n κ * w κ)) (ZMod (2 ^ w κ)))).map
              (fun M => M i0) =
            PMF.uniformOfFintype (Fin (mbar κ + n κ * w κ) → ZMod (2 ^ w κ)) :=
        PMF.uniformOfFintype_pi_map_eval (ι := Fin (n κ))
          (π := fun _ => Fin (mbar κ + n κ * w κ) → ZMod (2 ^ w κ)) i0
      have hcol := PMF.uniformOfFintype_pi_map_eval (ι := Fin (mbar κ + n κ * w κ))
        (π := fun _ => ZMod (2 ^ w κ)) j0
      rw [show (fun M : _root_.Matrix (Fin (n κ)) (Fin (mbar κ + n κ * w κ)) (ZMod (2 ^ w κ)) =>
            M i0 j0) = (fun row : Fin (mbar κ + n κ * w κ) → ZMod (2 ^ w κ) => row j0) ∘
          (fun M => M i0) from rfl, ← PMF.map_comp, hrow]
      exact hcol
    have hpre :
        {M : _root_.Matrix (Fin (n κ)) (Fin (mbar κ + n κ * w κ)) (ZMod (2 ^ w κ)) |
            decide (Cslib.Matrix.binaryEntry (mbar κ + n κ * w κ) (w κ)
              (Cslib.Matrix.toBinary M) 0 (mbar κ) == 1) = true} =
          (fun M => M i0 j0) ⁻¹' {(1 : ZMod (2 ^ w κ))} := by
      ext M
      have hbin := Cslib.Matrix.binaryEntry_toBinary M i0 j0
      have hlt := Cslib.Matrix.binaryEntry_lt (mbar κ + n κ * w κ) (w κ)
        (Cslib.Matrix.toBinary M) 0 (mbar κ)
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, beq_iff_eq, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h
        rw [← hbin]
        simp [i0, j0, h]
      · intro h
        have hv := congrArg ZMod.val (hbin.trans h)
        simpa only [i0, j0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one] using hv
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hm, PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
    simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Nat.cast_one, one_mul]
    push_cast
    exact le_rfl
  exact Game.tsub_le_advantage_of_le hreal.ge hrand

/-- Concrete finite-control (`WithinDistinguisherControl`) refutation against `genTrap ... 1`:
there exists a single polynomially bounded `ControlProfile` `B` refuting any concrete bound
strictly below `1 - (2 ^ w κ)⁻¹` at any `κ` where `1 ≤ n κ`, `1 ≤ w κ`, and `η κ = 0 ∨ mbar κ = 0`
(even when `w κ * n κ + 2 * κ ≤ mbar κ` holds). -/
theorem exists_controlProfile_not_genTrap_controlWithin_of_zero {n mbar w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ),
        1 ≤ n κ → 1 ≤ w κ → (η κ = 0 ∨ mbar κ = 0) → ε κ B < 1 - ((2 : ℝ≥0) ^ w κ)⁻¹ →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw (n k) (mbar k) (w k) (η k) 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (n k * (mbar k + n k * w k) * w k))
                (D k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_genTrapTagOneWordDist hn hmbar hw)
  exact ⟨B, hBpoly, fun κ hnk hwk hzero hlt => Game.IndistinguishableWithin.not_of_lt κ B _
    (hB κ) (lt_of_lt_of_le hlt (one_sub_le_advantage_genTrapTagOneWordDist κ hnk hwk hzero))⟩

/-- Asymptotic uniform strict-PPT refutation of `genTrap ... 1` pseudorandomness whenever
`η κ = 0 ∨ mbar κ = 0` holds infinitely often alongside `1 ≤ n κ` and `1 ≤ w κ`. -/
theorem not_computationallyIndistinguishable_genTrapWord_of_zero {n mbar w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ κ in atTop, 1 ≤ n κ ∧ 1 ≤ w κ ∧ (η κ = 0 ∨ mbar κ = 0)) :
    ¬ ComputationallyIndistinguishable
        (fun κ => genTrapPublicWordLaw (n κ) (mbar κ) (w κ) (η κ) 1)
        (fun κ => BitString.uniformList (n κ * (mbar κ + n κ * w κ) * w κ)) :=
  not_computationallyIndistinguishable_of_one_sub_div_two_pow
    (isPPT_genTrapTagOneWordDist hn hmbar hw) (q := 1) (k := 1) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (hfreq.mono fun κ ⟨hnk, hwk, hzero⟩ => ⟨hwk, by
      simpa only [Nat.cast_one, one_div] using
        one_sub_le_advantage_genTrapTagOneWordDist κ hnk hwk hzero⟩)

/-! #### 2. Parameterized column-range sharpness breaks (`mbar < w * n` and small-`mbar`) -/

/-- Column-`0` range distinguisher for `(Abar, Abar * R)` with binary trapdoors: checks whether
column `(0, 0)` of the right block lies in `{ Abar *ᵥ b | b : Fin mbar → Bool }`. -/
@[expose] noncomputable def binaryTrapdoorRangeDist (n mbar w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) → Game :=
  fun pair => PMF.pure (decide (∃ b : Fin mbar → Bool,
    (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) =
      pair.1 *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w))))

private theorem succProbability_uniform_prod_col_image_le {α : Type*} [Fintype α]
    (n mbar w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (img : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) → α →
      (Fin n → ZMod (2 ^ w))) :
    Game.succProbability
        ((PMF.uniformOfFintype
            (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
              _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind fun pair =>
          PMF.pure (decide (∃ a : α,
            (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) = img pair.1 a))) ≤
      (Fintype.card α : ℝ≥0) / (2 : ℝ≥0) ^ (w * n) := by
  classical
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  let p0 : Fin n × Fin w := (⟨0, hn⟩, ⟨0, hw⟩)
  let colMap (B : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :
      Fin n → ZMod (2 ^ w) := fun i => B i p0
  have hcolMap :
      (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).map colMap =
        PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)) := by
    let split : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)) ≃
        ((Fin n → ZMod (2 ^ w)) × (Fin n → {p : Fin n × Fin w // p ≠ p0} → ZMod (2 ^ w))) :=
      { toFun := fun B => (fun i => B i p0, fun i q => B i q.val)
        invFun := fun pair i p => if h : p = p0 then pair.1 i else pair.2 i ⟨p, h⟩
        left_inv := fun B => by
          ext i p
          by_cases hp : p = p0 <;> simp [hp]
        right_inv := fun pair => by
          ext i p
          · simp
          · simp [p.property] }
    have hsplit : colMap = Prod.fst ∘ split := rfl
    rw [hsplit, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv split,
      PMF.uniformOfFintype_prod_map_fst]
  have hinner (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) :
      Game.succProbability
          ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
            fun B => PMF.pure (decide (∃ a : α, colMap B = img Abar a))) ≤
        (Fintype.card α : ℝ≥0) / (2 : ℝ≥0) ^ (w * n) := by
    have hsub :
        ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
            fun B => PMF.pure (decide (∃ a : α, colMap B = img Abar a))) =
          ((PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind
            fun v => PMF.pure (decide (∃ a : α, v = img Abar a))) := by
      rw [← hcolMap, PMF.bind_map]
      rfl
    rw [← ENNReal.coe_le_coe, hsub, coe_succProbability_bind_decide_eq_toOuterMeasure]
    let S : Finset (Fin n → ZMod (2 ^ w)) := Finset.univ.image (img Abar)
    have hset :
        {v : Fin n → ZMod (2 ^ w) | decide (∃ a : α, v = img Abar a) = true} = (S : Set _) := by
      ext v
      simp [S, eq_comm]
    have hS : S.card ≤ Fintype.card α := Finset.card_image_le.trans_eq Finset.card_univ
    have hdom : Fintype.card (Fin n → ZMod (2 ^ w)) = 2 ^ (w * n) := by
      simp [ZMod.card, pow_mul]
    rw [hset, PMF.toOuterMeasure_uniformOfFintype, hdom, ENNReal.coe_div (by positivity)]
    have hfilt : (Finset.univ.filter (· ∈ (S : Set (Fin n → ZMod (2 ^ w))))).card = S.card := by
      simp
    rw [← div_eq_mul_inv, hfilt]
    push_cast
    exact ENNReal.div_le_div_right (by exact_mod_cast hS) _
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, PMF.bind_apply]
  calc ∑' Abar, (PMF.uniformOfFintype _) Abar *
          ((PMF.uniformOfFintype _).bind fun B =>
            PMF.pure (decide (∃ a : α, colMap B = img Abar a))) true
      ≤ ∑' Abar, (PMF.uniformOfFintype _) Abar *
          (((Fintype.card α : ℝ≥0) / (2 : ℝ≥0) ^ (w * n) : ℝ≥0) : ℝ≥0∞) := by
        refine tsum_le_tsum fun Abar => ?_
        gcongr
        simpa only [← Game.coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr (hinner Abar)
    _ = (((Fintype.card α : ℝ≥0) / (2 : ℝ≥0) ^ (w * n) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact `1 - 2 ^ mbar / 2 ^ (w * n)` advantage lower bound for `binaryTrapdoorRangeDist` on
`(Abar, Abar * R)` with `sampleBinaryTrapdoor`. -/
theorem one_sub_le_advantage_binaryTrapdoorRangeDist (n mbar w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (1 : ℝ≥0) - (2 : ℝ≥0) ^ mbar / (2 : ℝ≥0) ^ (w * n) ≤
      Game.advantage
        ((mulTrapdoorLaw n mbar w (sampleBinaryTrapdoor mbar n w)).bind
          (binaryTrapdoorRangeDist n mbar w hn hw))
        ((PMF.uniformOfFintype _).bind (binaryTrapdoorRangeDist n mbar w hn hw)) := by
  have hreal :
      Game.succProbability
          ((mulTrapdoorLaw n mbar w (sampleBinaryTrapdoor mbar n w)).bind
            (binaryTrapdoorRangeDist n mbar w hn hw)) = 1 := by
    have hpmf :
        (mulTrapdoorLaw n mbar w (sampleBinaryTrapdoor mbar n w)).bind
            (binaryTrapdoorRangeDist n mbar w hn hw) =
          PMF.pure true := by
      refine PMF.bind_eq_pure_of_forall_mem_support fun pair hpair => ?_
      supp_cases hpair [mulTrapdoorLaw] with ⟨Abar, R, hR, rfl⟩
      have hbin := (mem_support_sampleBinaryTrapdoor_iff mbar n w R).mp hR
      let p0 : Fin n × Fin w := (⟨0, hn⟩, ⟨0, hw⟩)
      let b : Fin mbar → Bool := fun j => decide (R j p0 = 1)
      have hb : (fun i => (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))) i p0) =
          Abar *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w)) := by
        ext i
        simp only [_root_.Matrix.mul_apply, _root_.Matrix.map_apply, _root_.Matrix.mulVec,
          dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hbin j p0 with hj | hj <;> simp [b, hj]
      exact congrArg PMF.pure (decide_eq_true ⟨b, hb⟩)
    rw [hpmf, Game.succProbability]
    simp
  have hrand :
      Game.succProbability
          ((PMF.uniformOfFintype _).bind (binaryTrapdoorRangeDist n mbar w hn hw)) ≤
        (2 : ℝ≥0) ^ mbar / (2 : ℝ≥0) ^ (w * n) := by
    have hc := succProbability_uniform_prod_col_image_le n mbar w hn hw
      (fun (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (b : Fin mbar → Bool) =>
        Abar *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w)))
    have hdef : binaryTrapdoorRangeDist n mbar w hn hw = fun pair =>
        PMF.pure (decide (∃ b : Fin mbar → Bool,
          (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) =
            pair.1 *ᵥ fun j => ((b j).toNat : ZMod (2 ^ w)))) := rfl
    rw [hdef]
    simpa [Fintype.card_bool] using hc
  exact Game.tsub_le_advantage_of_le hreal.ge hrand

/-- Whenever `1 ≤ n κ`, `1 ≤ w κ`, and `ε κ () < 1 - 2 ^ mbar κ / 2 ^ (w κ * n κ)` (for instance
when `mbar κ < w κ * n κ` and `ε κ () < 1 / 2`), binary trapdoor regularity is refuted against
unbounded distinguishers. -/
theorem not_mulBinaryTrapdoor_indistinguishableWithin_range {n mbar w : ℕ → ℕ}
    {ε : ℕ → Unit → ℝ≥0} (κ : ℕ) (hn : 0 < n κ) (hw : 0 < w κ)
    (hlt : ε κ () < 1 - (2 : ℝ≥0) ^ mbar κ / (2 : ℝ≥0) ^ (w κ * n κ)) :
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ κ, (_root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)) ×
              _root_.Matrix (Fin (n κ)) (Fin (n κ) × Fin (w κ)) (ZMod (2 ^ w κ))) → Game) κ =>
          (mulTrapdoorLaw (n κ) (mbar κ) (w κ)
            (sampleBinaryTrapdoor (mbar κ) (n κ) (w κ))).bind (D κ))
        (fun D κ => (PMF.uniformOfFintype _).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) ε := by
  intro hind
  let D : ∀ k, (_root_.Matrix (Fin (n k)) (Fin (mbar k)) (ZMod (2 ^ w k)) ×
      _root_.Matrix (Fin (n k)) (Fin (n k) × Fin (w k)) (ZMod (2 ^ w k))) → Game :=
    fun k =>
      if h : 0 < n k ∧ 0 < w k then binaryTrapdoorRangeDist (n k) (mbar k) (w k) h.1 h.2
      else fun _ => PMF.pure false
  have hD : D κ = binaryTrapdoorRangeDist (n κ) (mbar κ) (w κ) hn hw := by simp [D, hn, hw]
  have hadv := one_sub_le_advantage_binaryTrapdoorRangeDist (n κ) (mbar κ) (w κ) hn hw
  rw [← hD] at hadv
  exact not_le_of_gt (lt_of_lt_of_le hlt hadv) (hind κ () D trivial)

/-- Column-`(0, 0)` range distinguisher for `genTrap`: checks whether the first right-block
column lies in `{ (H * G)_0 - Abar *ᵥ r | r ∈ [-η, η]^mbar }`. -/
@[expose] noncomputable def genTrapRangeDist (n mbar w η : ℕ) (hn : 0 < n) (hw : 0 < w)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) → Game :=
  fun A => PMF.pure (decide (∃ v : Fin mbar → Fin (2 * η + 1),
    (fun i => A i (Sum.inr (⟨0, hn⟩, ⟨0, hw⟩))) =
      (fun i => (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
        i (⟨0, hn⟩, ⟨0, hw⟩)) -
        A.toCols₁ *ᵥ fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w))))

/-- Exact `1 - (2 * η + 1) ^ mbar / 2 ^ (w * n)` advantage lower bound for `genTrapRangeDist`
against `genTrap` vs `genTrapIdeal` (for every `η` and tag `H`, whenever `0 < n` and `0 < w`). -/
theorem one_sub_le_advantage_genTrapRangeDist (n mbar w η : ℕ) (hn : 0 < n) (hw : 0 < w)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (1 : ℝ≥0) - ((2 * η + 1 : ℝ≥0) ^ mbar) / (2 : ℝ≥0) ^ (w * n) ≤
      Game.advantage
        (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
          (genTrapRangeDist n mbar w η hn hw H))
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind
          (genTrapRangeDist n mbar w η hn hw H)) := by
  have hreal :
      Game.succProbability
          (((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
            (genTrapRangeDist n mbar w η hn hw H)) = 1 := by
    have hpmf :
        ((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst).bind
            (genTrapRangeDist n mbar w η hn hw H) =
          PMF.pure true := by
      refine PMF.bind_eq_pure_of_forall_mem_support fun A hA => ?_
      rw [PMF.mem_support_map_iff] at hA
      rcases hA with ⟨out, hout, rfl⟩
      obtain ⟨Abar, R, hbd, hEq⟩ := mem_genTrap_support hout
      rw [hEq]
      let p0 : Fin n × Fin w := (⟨0, hn⟩, ⟨0, hw⟩)
      let v : Fin mbar → Fin (2 * η + 1) := fun j =>
        ⟨(R j p0 + (η : ℤ)).toNat, by
          have hj := hbd j p0
          omega⟩
      have hv : (fun i => taggedMatrix w Abar R H i (Sum.inr p0)) =
          (fun i =>
            (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))) i p0) -
            (taggedMatrix w Abar R H).toCols₁ *ᵥ
              fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w)) := by
        ext i
        have hcol : (taggedMatrix w Abar R H).toCols₁ = Abar := by
          ext i' j'
          simp [taggedMatrix]
        rw [hcol]
        simp only [taggedMatrix, _root_.Matrix.fromCols_apply_inr, taggedRightBlock,
          Pi.sub_apply, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply,
          _root_.Matrix.map_apply, _root_.Matrix.mulVec, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := hbd j p0
        have hcast : ((v j).val : ℤ) - (η : ℤ) = R j p0 := by
          dsimp only [v]
          omega
        rw [← hcast]
        push_cast
        rfl
      exact congrArg PMF.pure (decide_eq_true ⟨v, hv⟩)
    rw [hpmf, Game.succProbability]
    simp
  have hideal :
      Game.succProbability
          ((ProbComp.eval (genTrapIdeal n mbar w H)).bind
            (genTrapRangeDist n mbar w η hn hw H)) ≤
        ((2 * η + 1 : ℝ≥0) ^ mbar) / (2 : ℝ≥0) ^ (w * n) := by
    have hidealEq :
        ((ProbComp.eval (genTrapIdeal n mbar w H)).bind
            (genTrapRangeDist n mbar w η hn hw H)) =
          (PMF.uniformOfFintype
              (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
                _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w)))).bind
            (genTrapRangeDist n mbar w η hn hw H ∘ fromColsEquiv n mbar w) := by
      rw [eval_genTrapIdeal_eq_uniform]
      relabel_uniform ← (fromColsEquiv n mbar w)
    have hc := succProbability_uniform_prod_col_image_le n mbar w hn hw
      (fun (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
        (v : Fin mbar → Fin (2 * η + 1)) =>
        (fun i =>
          (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
            i (⟨0, hn⟩, ⟨0, hw⟩)) -
          Abar *ᵥ fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w)))
    have hdef :
        (genTrapRangeDist n mbar w η hn hw H ∘ fromColsEquiv n mbar w) = fun pair =>
          PMF.pure (decide (∃ v : Fin mbar → Fin (2 * η + 1),
            (fun i => pair.2 i (⟨0, hn⟩, ⟨0, hw⟩)) =
              (fun i =>
                (H * (gadgetMatrix w : _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
                  i (⟨0, hn⟩, ⟨0, hw⟩)) -
                pair.1 *ᵥ fun j => (((v j).val : ℤ) - (η : ℤ) : ZMod (2 ^ w)))) := by
      funext pair
      simp only [Function.comp_def, genTrapRangeDist, fromColsEquiv, Equiv.coe_fn_mk,
        _root_.Matrix.fromCols_apply_inr]
      have hcol : (_root_.Matrix.fromCols pair.1 pair.2).toCols₁ = pair.1 := by
        ext i j
        simp
      refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
      rw [hcol]
    rw [hidealEq, hdef]
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_mul] using hc
  exact Game.tsub_le_advantage_of_le hreal.ge hideal

/-- Refutes unbounded `Game.IndistinguishableWithin` between `genTrap` and `genTrapIdeal`
whenever `0 < n κ`, `0 < w κ`, and `ε κ () < 1 - (2 * η κ + 1) ^ mbar κ / 2 ^ (w κ * n κ)`. -/
theorem not_genTrap_indistinguishableWithin_range {n mbar w η : ℕ → ℕ}
    {H : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (2 ^ w κ))}
    {ε : ℕ → Unit → ℝ≥0} (κ : ℕ) (hn : 0 < n κ) (hw : 0 < w κ)
    (hlt : ε κ () < 1 - ((2 * η κ + 1 : ℝ≥0) ^ mbar κ) / (2 : ℝ≥0) ^ (w κ * n κ)) :
    ¬ Game.IndistinguishableWithin
        (fun (D : ∀ κ, _root_.Matrix (Fin (n κ)) (Fin (mbar κ) ⊕ (Fin (n κ) × Fin (w κ)))
              (ZMod (2 ^ w κ)) → Game) κ =>
          ((ProbComp.eval (genTrap (n κ) (mbar κ) (w κ) (η κ) (H κ))).map Prod.fst).bind (D κ))
        (fun D κ => (ProbComp.eval (genTrapIdeal (n κ) (mbar κ) (w κ) (H κ))).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) ε := by
  intro hind
  let D : ∀ k, _root_.Matrix (Fin (n k)) (Fin (mbar k) ⊕ (Fin (n k) × Fin (w k)))
      (ZMod (2 ^ w k)) → Game :=
    fun k =>
      if h : 0 < n k ∧ 0 < w k then genTrapRangeDist (n k) (mbar k) (w k) (η k) h.1 h.2 (H k)
      else fun _ => PMF.pure false
  have hD : D κ = genTrapRangeDist (n κ) (mbar κ) (w κ) (η κ) hn hw (H κ) := by simp [D, hn, hw]
  have hadv := one_sub_le_advantage_genTrapRangeDist (n κ) (mbar κ) (w κ) (η κ) hn hw (H κ)
  rw [← hD] at hadv
  exact not_le_of_gt (lt_of_lt_of_le hlt hadv) (hind κ () D trivial)

/-! #### 3. Uniform strict-PPT small-`mbar` (`mbar = 1`, `n = 1`) refutations -/

private theorem computableInPolyTime_twoColEntry {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) (col : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => Cslib.Matrix.binaryEntry (1 + w p.1) (w p.1) p.2 0 col)
      (encProd encUnary encBits) encNat :=
  ComputableInPolyTime.matrixBinaryEntry (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

/-- Computable uniform strict-PPT word distinguisher for binary trapdoors with `n = 1, mbar = 1`
(`1 ≤ w κ`): tests whether entry `(0, 1)` equals `0` or entry `(0, 0)` modulo `2 ^ w κ`. -/
@[expose] def binaryTrapdoorFixedRangeDist (w : ℕ → ℕ) : Cslib.Crypto.Distinguisher :=
  fun κ word =>
    let a := Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 0
    let u := Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 1
    pure (decide (u = 0 ∨ u = a))

/-- `binaryTrapdoorFixedRangeDist w` is uniform strict PPT whenever `w` is unary polynomial-time
computable. -/
theorem isPPT_binaryTrapdoorFixedRangeDist {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (binaryTrapdoorFixedRangeDist w) := by
  have h0 := computableInPolyTime_twoColEntry hw 0
  have h1 := computableInPolyTime_twoColEntry hw 1
  realize_ppt [binaryTrapdoorFixedRangeDist]

private theorem succProbability_uniformList_twoEntry_le (w k : ℕ) (hw : 1 ≤ w)
    (P : ZMod (2 ^ w) → ZMod (2 ^ w) → Bool)
    (hcard : ∀ a : ZMod (2 ^ w),
      (Finset.univ.filter fun u : ZMod (2 ^ w) => P a u = true).card ≤ k) :
    Game.succProbability
        ((BitString.uniformList (1 * (1 + 1 * w) * w)).bind fun word =>
          PMF.pure (P
            (Cslib.Matrix.binaryEntry (1 + w) w word 0 0 : ZMod (2 ^ w))
            (Cslib.Matrix.binaryEntry (1 + w) w word 0 1 : ZMod (2 ^ w)))) ≤
      (k : ℝ≥0) / (2 : ℝ≥0) ^ w := by
  rw [show 1 * (1 + 1 * w) * w = 1 * (1 + w) * w by ring, ← map_toBinary_matrix_uniform,
    PMF.bind_map]
  simp only [Function.comp_def]
  have hbin :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 1) (Fin (1 + w)) (ZMod (2 ^ w)))).bind
          fun M =>
            PMF.pure (P
              (Cslib.Matrix.binaryEntry (1 + w) w (Cslib.Matrix.toBinary M) 0 0 : ZMod (2 ^ w))
              (Cslib.Matrix.binaryEntry (1 + w) w (Cslib.Matrix.toBinary M) 0 1 :
                ZMod (2 ^ w)))) =
        (PMF.uniformOfFintype (Fin (1 + w) → ZMod (2 ^ w))).bind fun row =>
          PMF.pure (P (row 0) (row ⟨1, by omega⟩)) := by
    let rowEquiv : _root_.Matrix (Fin 1) (Fin (1 + w)) (ZMod (2 ^ w)) ≃
        (Fin (1 + w) → ZMod (2 ^ w)) :=
      { toFun := fun M => M 0
        invFun := fun row _ => row
        left_inv := fun M => by
          ext i j
          rw [Fin.eq_zero i]
        right_inv := fun _ => rfl }
    relabel_uniform rowEquiv with M
    have h0 := Cslib.Matrix.binaryEntry_toBinary M (0 : Fin 1) 0
    have h1 := Cslib.Matrix.binaryEntry_toBinary M (0 : Fin 1) ⟨1, by omega⟩
    simp only [Fin.val_zero] at h0 h1
    dsimp only [rowEquiv]
    rw [h0, h1]
    rfl
  rw [← ENNReal.coe_le_coe, hbin, coe_succProbability_bind_decide_eq_toOuterMeasure]
  refine PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update
    (ι := Fin (1 + w)) (π := fun _ => ZMod (2 ^ w)) ⟨1, by omega⟩
    {row | P (row 0) (row ⟨1, by omega⟩) = true}
    (q := ((k : ℝ≥0) / (2 : ℝ≥0) ^ w : ℝ≥0)) fun row => ?_
  have hsub :
      {s : ZMod (2 ^ w) |
          P (Function.update row ⟨1, by omega⟩ s 0)
            (Function.update row ⟨1, by omega⟩ s ⟨1, by omega⟩) = true} =
        {s : ZMod (2 ^ w) | P (row 0) s = true} := by
    ext s
    have hne : (0 : Fin (1 + w)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [hne]
  change (PMF.uniformOfFintype (ZMod (2 ^ w))).toOuterMeasure
    {s | P (Function.update row ⟨1, by omega⟩ s 0)
      (Function.update row ⟨1, by omega⟩ s ⟨1, by omega⟩) = true} ≤ _
  rw [hsub, PMF.toOuterMeasure_uniformOfFintype, ZMod.card, ENNReal.coe_div (by positivity)]
  have hfilt : (Finset.univ.filter (· ∈ {s : ZMod (2 ^ w) | P (row 0) s = true})).card ≤ k := by
    simpa only [Finset.mem_filter, Set.mem_ofPred_eq] using hcard (row 0)
  rw [← div_eq_mul_inv]
  push_cast
  exact ENNReal.div_le_div_right (by exact_mod_cast hfilt) _

/-- Exact `1 - 2 / 2 ^ w κ` distinguishing advantage lower bound for
`binaryTrapdoorFixedRangeDist w` at `(n, mbar) = (1, 1)` whenever `1 ≤ w κ`. -/
theorem one_sub_le_advantage_binaryTrapdoorFixedRangeDist {w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ) :
    (1 : ℝ≥0) - 2 / (2 : ℝ≥0) ^ w κ ≤
      Game.advantage
        (distinguishingGame
          (mulTrapdoorWordLaw 1 1 (w κ) (sampleBinaryTrapdoor 1 1 (w κ)))
          (binaryTrapdoorFixedRangeDist w κ))
        (distinguishingGame (BitString.uniformList (1 * (1 + 1 * w κ) * w κ))
          (binaryTrapdoorFixedRangeDist w κ)) := by
  have hreal :
      Game.succProbability
          (distinguishingGame
            (mulTrapdoorWordLaw 1 1 (w κ) (sampleBinaryTrapdoor 1 1 (w κ)))
            (binaryTrapdoorFixedRangeDist w κ)) = 1 := by
    have hpmf :
        distinguishingGame (mulTrapdoorWordLaw 1 1 (w κ) (sampleBinaryTrapdoor 1 1 (w κ)))
            (binaryTrapdoorFixedRangeDist w κ) =
          PMF.pure true := by
      rw [distinguishingGame_eq_bind]
      refine PMF.bind_eq_pure_of_forall_mem_support fun word hword => ?_
      rw [mulTrapdoorWordLaw, PMF.mem_support_map_iff] at hword
      rcases hword with ⟨pair, hpair, rfl⟩
      rw [mulTrapdoorLaw, PMF.mem_support_bind_iff] at hpair
      rcases hpair with ⟨Abar, -, hR⟩
      rw [PMF.mem_support_map_iff] at hR
      rcases hR with ⟨R, hR, rfl⟩
      have h0 := binaryEntry_trapdoorPublicWord_inl
        (_root_.Matrix.fromCols Abar (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w κ)))) 0 0
      have h1 := binaryEntry_trapdoorPublicWord_inr
        (_root_.Matrix.fromCols Abar (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w κ))))
        0 0 ⟨0, hw⟩
      simp only [Nat.one_mul, Fin.val_zero, mul_zero, add_zero,
        _root_.Matrix.fromCols_apply_inl, _root_.Matrix.fromCols_apply_inr,
        _root_.Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, _root_.Matrix.map_apply] at h0 h1
      have hbin := (mem_support_sampleBinaryTrapdoor_iff 1 1 (w κ) R).mp hR 0 (0, ⟨0, hw⟩)
      have ha_lt := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ)
        (trapdoorPublicWord
          (_root_.Matrix.fromCols Abar (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w κ))))) 0 0
      have hu_lt := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ)
        (trapdoorPublicWord
          (_root_.Matrix.fromCols Abar (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w κ))))) 0 1
      have h0v : (Cslib.Matrix.binaryEntry (1 + w κ) (w κ)
          (trapdoorPublicWord
            (_root_.Matrix.fromCols Abar (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w κ))))) 0 0 :
            ℕ) =
          (Abar 0 0).val := by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt] using congrArg ZMod.val h0
      have h1v : (Cslib.Matrix.binaryEntry (1 + w κ) (w κ)
          (trapdoorPublicWord
            (_root_.Matrix.fromCols Abar (Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w κ))))) 0 1 :
            ℕ) =
          (Abar 0 0 * (R 0 (0, ⟨0, hw⟩) : ZMod (2 ^ w κ))).val := by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt] using congrArg ZMod.val h1
      dsimp only [binaryTrapdoorFixedRangeDist, ProbComp.eval_pure]
      rw [h0v, h1v]
      rcases hbin with hr | hr <;> simp [hr, ZMod.val_zero]
    rw [hpmf, Game.succProbability]
    simp
  have hrand :
      Game.succProbability
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * w κ) * w κ))
            (binaryTrapdoorFixedRangeDist w κ)) ≤
        2 / (2 : ℝ≥0) ^ w κ := by
    rw [distinguishingGame_eq_bind]
    have h := succProbability_uniformList_twoEntry_le (w κ) 2 hw
      (fun a u => decide (u = 0 ∨ u = a)) (fun a => by
        refine le_trans (Finset.card_le_card (t := ({0, a} : Finset (ZMod (2 ^ w κ)))) ?_)
          Finset.card_le_two
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        exact hu)
    refine le_trans (le_of_eq (congrArg
      (fun fn => Game.succProbability ((BitString.uniformList _).bind fn))
      (funext fun word => ?_))) h
    dsimp only [binaryTrapdoorFixedRangeDist, ProbComp.eval_pure]
    refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
    have hlt0 := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ) word 0 0
    have hlt1 := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ) word 0 1
    constructor
    · rintro (h | h)
      · left; simpa using congrArg (Nat.cast : ℕ → ZMod (2 ^ w κ)) h
      · right; exact congrArg (Nat.cast : ℕ → ZMod (2 ^ w κ)) h
    · rintro (h | h)
      · left
        have hv := congrArg ZMod.val h
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_zero] using hv
      · right
        have hv := congrArg ZMod.val h
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1] using hv
  exact Game.tsub_le_advantage_of_le hreal.ge hrand

/-- Concrete finite-control (`WithinDistinguisherControl`) refutation of binary trapdoor
regularity at `(n, mbar) = (1, 1)` whenever `1 ≤ w κ` and `ε κ B < 1 - 2 / 2 ^ w κ`
(in particular `2 ≤ w κ` and `ε κ B < 1 / 2`). -/
theorem exists_controlProfile_not_binaryTrapdoor_controlWithin_oneCol {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 1 ≤ w κ →
        ε κ B < 1 - 2 / (2 : ℝ≥0) ^ w κ →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (mulTrapdoorWordLaw 1 1 (w k) (sampleBinaryTrapdoor 1 1 (w k)))
                (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * w k) * w k)) (D k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_binaryTrapdoorFixedRangeDist hw)
  exact ⟨B, hBpoly, fun κ hwk hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hB κ)
    (lt_of_lt_of_le hlt (one_sub_le_advantage_binaryTrapdoorFixedRangeDist κ hwk))⟩

/-- Asymptotic uniform strict-PPT refutation of binary trapdoor regularity at
`(n, mbar) = (1, 1)` whenever `2 ≤ w κ` holds infinitely often (witnessing tightness of
`w * n < mbar` even when `n ≤ mbar`). -/
theorem not_computationallyIndistinguishable_binaryTrapdoorWord_oneCol {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ κ in atTop, 2 ≤ w κ) :
    ¬ ComputationallyIndistinguishable
        (fun κ => mulTrapdoorWordLaw 1 1 (w κ) (sampleBinaryTrapdoor 1 1 (w κ)))
        (fun κ => BitString.uniformList (1 * (1 + 1 * w κ) * w κ)) :=
  not_computationallyIndistinguishable_of_one_sub_div_two_pow
    (isPPT_binaryTrapdoorFixedRangeDist hw) (q := 2) (k := 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (hfreq.mono fun κ hwk => ⟨hwk, one_sub_le_advantage_binaryTrapdoorFixedRangeDist κ (by omega)⟩)

/-- Computable uniform strict-PPT word distinguisher for `genTrap 1 1 (w κ) 1 1`: tests whether
entry `(0, 1)` modulo `2 ^ w κ` lies in `{1 - a, 1, 1 + a}` where `a` is entry `(0, 0)`. -/
@[expose] def genTrapFixedRangeDist (w : ℕ → ℕ) : Cslib.Crypto.Distinguisher := fun κ word =>
  let q := 2 ^ w κ
  let a := Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 0
  let u := Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 1
  pure (decide ((u + a) % q = 1 ∨ u = 1 ∨ u = (1 + a) % q))

/-- `genTrapFixedRangeDist w` is uniform strict PPT whenever `w` is unary polynomial-time
computable. -/
theorem isPPT_genTrapFixedRangeDist {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPT encBool (genTrapFixedRangeDist w) := by
  have hq : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ w p.1)
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (hw.comp (by fun_prop))
  have h0 := computableInPolyTime_twoColEntry hw 0
  have h1 := computableInPolyTime_twoColEntry hw 1
  realize_ppt [genTrapFixedRangeDist]

/-- Exact `1 - 3 / 2 ^ w κ` distinguishing advantage lower bound for `genTrapFixedRangeDist w`
against `genTrap 1 1 (w κ) 1 1` whenever `1 ≤ w κ`. -/
theorem one_sub_le_advantage_genTrapFixedRangeDist {w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ) :
    (1 : ℝ≥0) - 3 / (2 : ℝ≥0) ^ w κ ≤
      Game.advantage
        (distinguishingGame (genTrapPublicWordLaw 1 1 (w κ) 1 1) (genTrapFixedRangeDist w κ))
        (distinguishingGame (BitString.uniformList (1 * (1 + 1 * w κ) * w κ))
          (genTrapFixedRangeDist w κ)) := by
  have hlt1 : 1 < 2 ^ w κ := one_lt_pow₀ (by norm_num) (by omega)
  have : Fact (1 < 2 ^ w κ) := ⟨hlt1⟩
  have hreal :
      Game.succProbability
          (distinguishingGame (genTrapPublicWordLaw 1 1 (w κ) 1 1) (genTrapFixedRangeDist w κ)) =
        1 := by
    have hpmf :
        distinguishingGame (genTrapPublicWordLaw 1 1 (w κ) 1 1) (genTrapFixedRangeDist w κ) =
          PMF.pure true := by
      rw [distinguishingGame_eq_bind]
      refine PMF.bind_eq_pure_of_forall_mem_support fun word hword => ?_
      rw [genTrapPublicWordLaw, PMF.mem_support_map_iff] at hword
      rcases hword with ⟨out, hout, rfl⟩
      obtain ⟨Abar, R, hbd, hEq⟩ := mem_genTrap_support hout
      rw [hEq]
      have h0 := binaryEntry_trapdoorPublicWord_inl (taggedMatrix (w κ) Abar R 1) 0 0
      have h1 := binaryEntry_trapdoorPublicWord_inr (taggedMatrix (w κ) Abar R 1) 0 0 ⟨0, hw⟩
      have ha_val : taggedMatrix (w κ) Abar R 1 0 (Sum.inl 0) = Abar 0 0 := by
        simp [taggedMatrix]
      have h1_val : taggedMatrix (w κ) Abar R 1 0 (Sum.inr (0, ⟨0, hw⟩)) =
          1 - Abar 0 0 * (R 0 (0, ⟨0, hw⟩) : ZMod (2 ^ w κ)) := by
        simp [taggedMatrix, taggedRightBlock, gadgetMatrix, _root_.Matrix.mul_apply,
          _root_.Matrix.map_apply]
      simp only [Nat.one_mul, Fin.val_zero, mul_zero, add_zero] at h0 h1
      rw [ha_val] at h0
      rw [h1_val] at h1
      have hbd0 := hbd 0 (0, ⟨0, hw⟩)
      have hcast (a u : ℕ) (hu : u < 2 ^ w κ)
          (hz : (u : ZMod (2 ^ w κ)) = 1 - (a : ZMod (2 ^ w κ)) * (R 0 (0, ⟨0, hw⟩) : ℤ)) :
          (u + a) % 2 ^ w κ = 1 ∨ u = 1 ∨ u = (1 + a) % 2 ^ w κ := by
        have hr : R 0 (0, ⟨0, hw⟩) = -1 ∨ R 0 (0, ⟨0, hw⟩) = 0 ∨ R 0 (0, ⟨0, hw⟩) = 1 := by
          omega
        rcases hr with hr | hr | hr
        · right; right
          have hz' : (u : ZMod (2 ^ w κ)) = ((1 + a : ℕ) : ZMod (2 ^ w κ)) := by
            push_cast [hr] at hz ⊢
            simpa [sub_neg_eq_add] using hz
          have hv := congrArg ZMod.val hz'
          simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hu] using hv
        · right; left
          have hz' : (u : ZMod (2 ^ w κ)) = 1 := by simpa [hr] using hz
          have hv := congrArg ZMod.val hz'
          simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hu, ZMod.val_one] using hv
        · left
          have hz' : ((u + a : ℕ) : ZMod (2 ^ w κ)) = 1 := by
            push_cast [hr] at hz ⊢
            rw [hz]
            ring
          have hv := congrArg ZMod.val hz'
          simpa only [ZMod.val_natCast, ZMod.val_one] using hv
      have hu_lt := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ)
        (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)) 0 1
      have hz : ((Cslib.Matrix.binaryEntry (1 + w κ) (w κ)
            (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)) 0 1 : ℕ) : ZMod (2 ^ w κ)) =
          1 - ((Cslib.Matrix.binaryEntry (1 + w κ) (w κ)
            (trapdoorPublicWord (taggedMatrix (w κ) Abar R 1)) 0 0 : ℕ) : ZMod (2 ^ w κ)) *
            (R 0 (0, ⟨0, hw⟩) : ℤ) := by
        rw [h1, h0]
      dsimp only [genTrapFixedRangeDist, ProbComp.eval_pure]
      exact congrArg PMF.pure (decide_eq_true (hcast _ _ hu_lt hz))
    rw [hpmf, Game.succProbability]
    simp
  have hrand :
      Game.succProbability
          (distinguishingGame (BitString.uniformList (1 * (1 + 1 * w κ) * w κ))
            (genTrapFixedRangeDist w κ)) ≤
        3 / (2 : ℝ≥0) ^ w κ := by
    rw [distinguishingGame_eq_bind]
    have h := succProbability_uniformList_twoEntry_le (w κ) 3 hw
      (fun a u => decide (u = 1 - a ∨ u = 1 ∨ u = 1 + a)) (fun a => by
        refine le_trans (Finset.card_le_card (t := ({1 - a, 1, 1 + a} : Finset (ZMod (2 ^ w κ))))
          ?_) Finset.card_le_three
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        exact hu)
    refine le_trans (le_of_eq (congrArg
      (fun fn => Game.succProbability ((BitString.uniformList _).bind fn))
      (funext fun word => ?_))) h
    dsimp only [genTrapFixedRangeDist, ProbComp.eval_pure]
    refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
    have hu_lt := Cslib.Matrix.binaryEntry_lt (1 + w κ) (w κ) word 0 1
    constructor
    · rintro (h | h | h)
      · left
        have hz : ((Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 1 +
            Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 0 : ℕ) : ZMod (2 ^ w κ)) = 1 := by
          rw [← ZMod.natCast_zmod_val ((_ : ℕ) : ZMod (2 ^ w κ)), ZMod.val_natCast, h,
            Nat.cast_one]
        push_cast at hz
        exact eq_sub_of_add_eq hz
      · right; left; simp [h]
      · right; right
        have hz : (Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 1 : ZMod (2 ^ w κ)) =
            ((1 + Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 0 : ℕ) : ZMod (2 ^ w κ)) := by
          rw [← ZMod.natCast_zmod_val (Cslib.Matrix.binaryEntry _ _ _ _ _ : ZMod (2 ^ w κ)),
            ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt, h, ZMod.natCast_mod]
        simpa [Nat.cast_add, Nat.cast_one] using hz
    · rintro (h | h | h)
      · left
        have hz : ((Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 1 +
            Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 0 : ℕ) : ZMod (2 ^ w κ)) = 1 := by
          push_cast
          exact add_eq_of_eq_sub h
        have hv := congrArg ZMod.val hz
        simpa only [ZMod.val_natCast, ZMod.val_one] using hv
      · right; left
        have hv := congrArg ZMod.val h
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt, ZMod.val_one] using hv
      · right; right
        have hz : (Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 1 : ZMod (2 ^ w κ)) =
            ((1 + Cslib.Matrix.binaryEntry (1 + w κ) (w κ) word 0 0 : ℕ) : ZMod (2 ^ w κ)) := by
          push_cast
          exact h
        have hv := congrArg ZMod.val hz
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt] using hv
  exact Game.tsub_le_advantage_of_le hreal.ge hrand

/-- Concrete finite-control (`WithinDistinguisherControl`) refutation of `genTrap` regularity at
`(n, mbar, η, H) = (1, 1, 1, 1)` whenever `1 ≤ w κ` and `ε κ B < 1 - 3 / 2 ^ w κ`
(in particular `2 ≤ w κ` and `ε κ B < 1 / 4`, or `3 ≤ w κ` and `ε κ B < 5 / 8`). -/
theorem exists_controlProfile_not_genTrap_controlWithin_oneCol {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), 1 ≤ w κ →
        ε κ B < 1 - 3 / (2 : ℝ≥0) ^ w κ →
        ¬ Game.IndistinguishableWithin
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (genTrapPublicWordLaw 1 1 (w k) 1 1) (D k))
            (fun (D : Cslib.Crypto.Distinguisher) k =>
              distinguishingGame (BitString.uniformList (1 * (1 + 1 * w k) * w k)) (D k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_genTrapFixedRangeDist hw)
  exact ⟨B, hBpoly, fun κ hwk hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hB κ)
    (lt_of_lt_of_le hlt (one_sub_le_advantage_genTrapFixedRangeDist κ hwk))⟩

/-- Asymptotic uniform strict-PPT refutation of `genTrap` pseudorandomness at
`(n, mbar, η, H) = (1, 1, 1, 1)` whenever `2 ≤ w κ` holds infinitely often. -/
theorem not_computationallyIndistinguishable_genTrapWord_oneCol {w : ℕ → ℕ}
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ κ in atTop, 2 ≤ w κ) :
    ¬ ComputationallyIndistinguishable
        (fun κ => genTrapPublicWordLaw 1 1 (w κ) 1 1)
        (fun κ => BitString.uniformList (1 * (1 + 1 * w κ) * w κ)) :=
  not_computationallyIndistinguishable_of_one_sub_div_two_pow
    (isPPT_genTrapFixedRangeDist hw) (q := 3) (k := 2) (b := 3 / 4)
    (by norm_num) (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
    (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
    (hfreq.mono fun κ hwk => ⟨hwk, one_sub_le_advantage_genTrapFixedRangeDist κ (by omega)⟩)

end Refutations

end Cslib.Crypto.LWE.Trapdoor
