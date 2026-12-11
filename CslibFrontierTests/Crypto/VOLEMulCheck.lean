/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.VOLE.AdaptiveMulCheck
import CslibFrontier.Crypto.Protocols.VOLE.BatchMulCheck
import CslibFrontier.Crypto.Protocols.VOLE.MaskedMulCheck
import CslibFrontier.Crypto.Protocols.VOLE.MulCheck
import CslibFrontier.Crypto.Protocols.VOLE.ScalarMulCheck
import CslibFrontier.Probability.PMF.Uniform

/-!
# VOLE multiplication check tests
-/

/-!
## VOLE multiplication soundness examples

The false gate `0 * 0 = -1`, zero masks and affine claim `delta` accept precisely at `0, 1`.
This attains the two-root bound over `ZMod 5` and accepts every key over `ZMod 2`.
-/

namespace CslibFrontierTests.Crypto.VOLEMulCheck

open Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- A false claim has exactly two accepting keys; the bound is not merely an upper estimate.
example : (0 : ZMod 5) * 0 ≠ -1 := by decide

example : (Finset.univ.filter fun delta : ZMod 5 =>
    (0 * delta + 0) * (0 * delta + 0) - ((-1) * delta + 0) * delta =
      1 * delta + 0) = {0, 1} := by decide

example : (PMF.uniformOfFintype (ZMod 5)).toOuterMeasure
    {delta | (0 * delta + 0) * (0 * delta + 0) - ((-1) * delta + 0) * delta =
      1 * delta + 0} = 2 / (5 : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter fun delta : ZMod 5 =>
      (0 * delta + 0) * (0 * delta + 0) - ((-1) * delta + 0) * delta =
        1 * delta + 0).card = 2 := by decide
  simp only [Set.mem_ofPred_eq, hcard, ZMod.card, Nat.cast_ofNat, div_eq_mul_inv]

-- The theorem intentionally permits a probability-one false claim over the smallest field.
example : (0 : ZMod 2) * 0 ≠ -1 := by decide

example (delta : ZMod 2) :
    (0 * delta + 0) * (0 * delta + 0) - ((-1) * delta + 0) * delta =
      1 * delta + 0 := by
  fin_cases delta <;> decide

-- Honest coefficients pass at every key, including zero, with nonzero values and masks.
example (delta : ZMod 5) :
    (2 * delta + 1) * (3 * delta + 2) - (1 * delta + 4) * delta =
      voleMulCrossTerm 2 1 3 2 4 * delta + voleMulConstTerm 1 2 := by
  exact voleMulCheck rfl rfl rfl (by decide)

-- A randomized claim can correlate its coefficients with all its private state; the key
-- remains independent. Here the sender chooses the affine slope uniformly in the field.
example : (do
    let slope ← PMF.uniformOfFintype (ZMod 5)
    let delta ← PMF.uniformOfFintype (ZMod 5)
    return (slope, delta)).toOuterMeasure
    {r | (0 : ZMod 5) * 0 ≠ -1 ∧
      (0 * r.2 + 0) * (0 * r.2 + 0) - ((-1) * r.2 + 0) * r.2 =
        r.1 * r.2 + 0} ≤ 2 / (5 : ℝ≥0∞) := by
  simpa only [ZMod.card, Nat.cast_ofNat, id_eq] using
    toOuterMeasure_voleMulCheck_bind_le (PMF.uniformOfFintype (ZMod 5))
      (fun _ => 0) (fun _ => 0) (fun _ => -1) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) id (fun _ => 0)

-- If the sender could adapt its constant term to the key, a false gate would always pass.
-- This lies outside the theorem's experiment and checks the significance of its sampling order.
example (delta : ZMod 5) :
    (0 * delta + 0) * (0 * delta + 0) - ((-1) * delta + 0) * delta =
      0 * delta + delta ^ 2 := by ring

end CslibFrontierTests.Crypto.VOLEMulCheck

/-!
## Scalar-challenge QuickSilver multiplication-check examples

The two-gate examples expose the one-based weights `(chi, chi ^ 2)`, exercise the source-order
masked check with a fresh VOLE coordinate, and show a false batch cancelling at a nonzero scalar
challenge. The final example covers the empty batch.
-/

namespace CslibFrontierTests.Crypto.VOLEScalarMulCheck

open Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped BigOperators ENNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def x5 : Fin 2 → ZMod 5 := ![2, 1]
private def y5 : Fin 2 → ZMod 5 := ![3, 4]
private def z5 : Fin 2 → ZMod 5 := ![1, 4]
private def vx5 : Fin 2 → ZMod 5 := ![1, 2]
private def vy5 : Fin 2 → ZMod 5 := ![2, 3]
private def vz5 : Fin 2 → ZMod 5 := ![4, 0]

-- The source indices are one and two, not zero and one.
example : (fun i : Fin 2 => quickSilverWeight (2 : ZMod 5) i) = ![2, 4] := by decide

private def mask5 : VOLECorrelation (ZMod 5) 1 :=
  voleSample ![3] ![1] 4

-- A nontrivial true batch satisfies the source equation `W = U + V * delta` after masking.
example :
    quickSilverMaskedValue x5 y5 z5 vx5 vy5 vz5 2 mask5.delta (mask5.w 0) =
      (quickSilverMaskedReply x5 y5 vx5 vy5 vz5 2 (mask5.u 0) (mask5.v 0)).1 +
        (quickSilverMaskedReply x5 y5 vx5 vy5 vz5 2 (mask5.u 0) (mask5.v 0)).2 *
          mask5.delta := by
  exact quickSilverMaskedReply_correct x5 y5 z5 vx5 vy5 vz5 2 mask5
    (valid_voleSample _ _ _) (by decide)

private def falseOutput5 : Fin 2 → ZMod 5 := ![-1, 1]

-- Both multiplication claims are false.
example : ∀ i : Fin 2, (0 : ZMod 5) * 0 ≠ falseOutput5 i := by decide

-- Residuals `1, -1` cancel at the nonzero scalar challenge `chi = 1`.
example : ∑ i : Fin 2, quickSilverWeight (1 : ZMod 5) i *
    ((0 : ZMod 5) * 0 - falseOutput5 i) = 0 := by decide

example : (PMF.uniformOfFintype (ZMod 5)).toOuterMeasure
    {chi | ∑ i : Fin 2, quickSilverWeight chi i *
      ((0 : ZMod 5) * 0 - falseOutput5 i) = 0} ≤ 2 / (5 : ℝ≥0∞) := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    toOuterMeasure_quickSilverWeight_sum_eq_zero_le
      (fun i : Fin 2 => (0 : ZMod 5) * 0 - falseOutput5 i) ⟨0, by decide⟩

-- The sequential source-order reply experiment retains both failure contributions.
example (reply : ZMod 5 → PMF (ZMod 5 × ZMod 5)) :
    (do
      let chi ← PMF.uniformOfFintype (ZMod 5)
      let uv ← reply chi
      let delta ← PMF.uniformOfFintype (ZMod 5)
      return decide (quickSilverMulCheckValue (fun _ : Fin 2 => 0) (fun _ => 0)
        falseOutput5 (fun _ => 0) (fun _ => 0) (fun _ => 0) chi delta =
          uv.1 + uv.2 * delta)).toOuterMeasure {true} ≤ 4 / (5 : ℝ≥0∞) := by
  simpa only [ZMod.card, Nat.reduceAdd, Nat.cast_ofNat] using
    toOuterMeasure_quickSilverMulCheck_le (fun _ : Fin 2 => (0 : ZMod 5)) (fun _ => 0)
      falseOutput5 (fun _ => 0) (fun _ => 0) (fun _ => 0) reply ⟨0, by decide⟩

-- The empty batch has zero verifier value and zero reply for every challenge and key.
example (chi delta : ZMod 5) :
    quickSilverMulCheckValue (fun _ : Fin 0 => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) chi delta = 0 ∧
      quickSilverMulCheckReply (fun _ : Fin 0 => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) chi = (0, 0) := by
  simp [quickSilverMulCheckValue, quickSilverMulCheckReply]

-- An empty batch cannot contain a false multiplication, whatever source-order reply is used.
example (reply : ZMod 5 → PMF (ZMod 5 × ZMod 5)) :
    (do
      let chi ← PMF.uniformOfFintype (ZMod 5)
      let uv ← reply chi
      let delta ← PMF.uniformOfFintype (ZMod 5)
      return decide ((∃ _ : Fin 0, (0 : ZMod 5) * 0 ≠ 0) ∧
        quickSilverMulCheckValue (fun _ : Fin 0 => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) chi delta =
            uv.1 + uv.2 * delta)).toOuterMeasure {true} = 0 := by
  simp

end CslibFrontierTests.Crypto.VOLEScalarMulCheck

/-!
## Full-view simulation clients and negative examples

The single wire is reused in every gate position: `w * w = w`. Zero and one are different
satisfying witnesses. Over F3, two is a false witness and its real view can fail verification.
Without the extra masking correlation, even the two true witnesses give different full views.
-/

namespace CslibFrontierTests.Crypto.VOLEMaskedMulCheck

open Cslib Cslib.Probability Cslib.Interactive Cslib.Interactive.Spec
  Cslib.Crypto.Protocols.VOLE

private def wire : Fin 1 → Fin 1 := fun _ => 0

-- Distinct true witnesses, with all three gate positions sharing the same wire.
example : maskedMulCheckView (F := ZMod 3) wire wire wire (fun _ => 0) =
    maskedMulCheckView wire wire wire (fun _ => 1) := by
  rw [maskedMulCheckView_eq_simulate wire wire wire _ (by decide),
    maskedMulCheckView_eq_simulate wire wire wire _ (by decide)]

example : (maskedMulCheck (F := ZMod 2) wire wire wire).Complete
    (voleWorld (ZMod 2) 2) (fun _ w => ∀ i, w (wire i) * w (wire i) = w (wire i))
    Accept 0 := maskedMulCheck_complete wire wire wire

example : maskedMulCheckView (F := ZMod 2) wire wire wire (fun _ => 1) =
    ProbComp.eval (maskedMulCheckSimulate wire wire wire) :=
  maskedMulCheckView_eq_simulate wire wire wire _ (by decide)

-- Honest privacy needs no field hypothesis; ZMod4 has zero divisors.
example : maskedMulCheckView (F := ZMod 4) wire wire wire (fun _ => 1) =
    ProbComp.eval (maskedMulCheckSimulate wire wire wire) :=
  maskedMulCheckView_eq_simulate wire wire wire _ (by decide)

-- No wires and no gates still consume exactly one fresh masking coordinate.
example : maskedMulCheckView (F := ZMod 3) (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 Fin.elim0
    Fin.elim0 = ProbComp.eval (maskedMulCheckSimulate Fin.elim0 Fin.elim0 Fin.elim0) :=
  maskedMulCheckView_eq_simulate _ _ _ _ (fun i => Fin.elim0 i)

-- Zero key is permitted. No inversion of the receiver key appears in the simulator.
example (r : Fin 1 → ZMod 3) :
    maskedMulCheckValue wire wire wire 0 ![1, 2]
        (voleCommitWitness (fun _ => 1) (Fin.init ![2, 1])) r =
      (maskedMulCheckReply wire wire wire (fun _ => 1) ![2, 1] ![1, 2] r).1 * 0 +
        (maskedMulCheckReply wire wire wire (fun _ => 1) ![2, 1] ![1, 2] r).2 := by
  exact maskedMulCheckReply_correct wire wire wire (fun _ => 1)
    (voleSample ![2, 1] ![1, 2] 0) (valid_voleSample _ _ _) r (by decide)

-- The receiver share is stable even when a sender query occurs between receiver reads.
example : (voleWorld (ZMod 2) 2).eval (do
    let first ← ProbOracleComp.query (.inr ())
    let _ ← ProbOracleComp.query (.inl ())
    let second ← ProbOracleComp.query (.inr ())
    return decide (first = second)) = PMF.pure true := by
  simp [World.eval, voleWorld, PMF.map_bind, PMF.bind_bind, PMF.bind_const]

private def falseView :
    ((ZMod 3) × (Fin 2 → ZMod 3)) × Transcript (maskedMulCheckSpec (ZMod 3) (Fin 1) 1) :=
  ((1, fun _ => 0), ((fun _ => 2), ((fun _ => 1), ((0, 0), ()))))

private theorem falseView_real : falseView ∈
    (maskedMulCheckView wire wire wire (fun _ => (2 : ZMod 3))).support := by
  rw [maskedMulCheckView_eq]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨voleSample (fun _ => 0) (fun _ => 0) 1,
    (mem_support_voleIdealDist_iff _).mpr (valid_voleSample _ _ _),
    (fun _ => 1), PMF.mem_support_uniformOfFintype _, ?_⟩
  decide

-- The satisfying-witness hypothesis cannot be dropped from the distribution equality.
example : maskedMulCheckView wire wire wire (fun _ => (2 : ZMod 3)) ≠
    ProbComp.eval (maskedMulCheckSimulate wire wire wire) := by
  intro heq
  have hv := falseView_real
  rw [heq] at hv
  have hcheck := maskedMulCheckSimulate_accepts wire wire wire hv
  have hfalse : ¬ MaskedMulCheckAccepts wire wire wire falseView.1 falseView.2 := by decide
  exact hfalse hcheck

/-- An intentionally unblinded one-gate view, retaining the private share and public correction. -/
private noncomputable def unblinded (w : ZMod 3) : PMF
    (((ZMod 3) × (Fin 1 → ZMod 3)) × (Fin 1 → ZMod 3) × (ZMod 3 × ZMod 3)) :=
  (voleIdealDist (ZMod 3) 1).map fun c =>
    (c.receiverView, voleCommitWitness (fun _ => w) c.u,
      (voleMulCrossTerm w (c.v 0) w (c.v 0) (c.v 0), voleMulConstTerm (c.v 0) (c.v 0)))

private def leakedView :
    (((ZMod 3) × (Fin 1 → ZMod 3)) × (Fin 1 → ZMod 3) × (ZMod 3 × ZMod 3)) :=
  ((1, fun _ => 0), (fun _ => 0), (0, 0))

-- A concrete full-view event separates two valid witnesses when masking is omitted.
example : leakedView ∈ (unblinded 0).support ∧ leakedView ∉ (unblinded 1).support := by
  constructor
  · simp only [unblinded, PMF.mem_support_map_iff]
    refine ⟨voleSample (fun _ => 0) (fun _ => 0) 1,
      (mem_support_voleIdealDist_iff _).mpr (valid_voleSample _ _ _), ?_⟩
    decide
  · simp only [unblinded, PMF.mem_support_map_iff, mem_support_voleIdealDist_iff]
    decide

end CslibFrontierTests.Crypto.VOLEMaskedMulCheck

/-!
## Batched VOLE multiplication examples

Two false gates with residuals `1, -1` cancel under deterministic equal weights. Uniform weights
with the adaptive reply `(r 0 - r 1, 0)` attain the mixture bound `13 / 25` over `ZMod 5`.
The same reply always passes over `ZMod 2`. The empty-batch bad event has probability zero.
-/

namespace CslibFrontierTests.Crypto.VOLEBatchMulCheck

open Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped BigOperators ENNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Both constraints are false, despite their residuals adding to zero.
example : ∀ i : Fin 2, (0 : ZMod 5) * 0 ≠ (![-1, 1] : Fin 2 → ZMod 5) i := by decide

example (delta : ZMod 5) :
    ∑ i : Fin 2, (1 : ZMod 5) *
      ((0 * delta + 0) * (0 * delta + 0) - ((![-1, 1] : Fin 2 → ZMod 5) i * delta + 0) *
        delta) = 0 * delta + 0 := by
  simp [Fin.sum_univ_two]

/-- The sender sees the public weights before choosing its affine slope. -/
noncomputable def adaptiveBatch5 : PMF Bool := do
  let r ← PMF.uniformOfFintype (Fin 2 → ZMod 5)
  let ab ← PMF.pure (r 0 - r 1, (0 : ZMod 5))
  let delta ← PMF.uniformOfFintype (ZMod 5)
  return decide (∑ i : Fin 2, r i *
    ((0 * delta + 0) * (0 * delta + 0) - ((![-1, 1] : Fin 2 → ZMod 5) i * delta + 0) *
      delta) = ab.1 * delta + ab.2)

private theorem adaptiveBatch5_eq : adaptiveBatch5 =
    (PMF.uniformOfFintype ((Fin 2 → ZMod 5) × ZMod 5)).map
      (fun p => decide (∑ i : Fin 2, p.1 i *
        ((0 * p.2 + 0) * (0 * p.2 + 0) - ((![-1, 1] : Fin 2 → ZMod 5) i * p.2 + 0) *
          p.2) = (p.1 0 - p.1 1) * p.2 + 0)) := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [adaptiveBatch5, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.map_comp, Function.comp_def]
  rfl

-- Exact sharpness for the actual public-weights / adaptive-reply / independent-key sampler.
example : adaptiveBatch5.toOuterMeasure {true} = 13 / (25 : ℝ≥0∞) := by
  classical
  rw [adaptiveBatch5_eq, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  have hcard : (Finset.univ.filter fun p : (Fin 2 → ZMod 5) × ZMod 5 =>
      ∑ i : Fin 2, p.1 i *
        ((0 * p.2 + 0) * (0 * p.2 + 0) - ((![-1, 1] : Fin 2 → ZMod 5) i * p.2 + 0) *
          p.2) = (p.1 0 - p.1 1) * p.2 + 0).card = 65 := by decide
  rw [hcard]
  norm_num only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [← div_eq_mul_inv, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

example : adaptiveBatch5.toOuterMeasure {true} ≤
    (5 : ℝ≥0∞)⁻¹ + (1 - (5 : ℝ≥0∞)⁻¹) * (2 / (5 : ℝ≥0∞)) := by
  simpa only [adaptiveBatch5, ZMod.card, Nat.cast_ofNat] using
    toOuterMeasure_voleMulCheck_batch_le (fun _ : Fin 2 => (0 : ZMod 5)) (fun _ => 0)
      ![-1, 1] (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun r => PMF.pure (r 0 - r 1, 0)) ⟨0, by decide⟩

-- The sharp mixture is one over F2, where this false batch can always pass.
example (r : Fin 2 → ZMod 2) (delta : ZMod 2) :
    ∑ i : Fin 2, r i *
      ((0 * delta + 0) * (0 * delta + 0) - ((![-1, 1] : Fin 2 → ZMod 2) i * delta + 0) *
        delta) = (r 0 - r 1) * delta + 0 := by
  revert r delta
  decide

example : (2 : ℝ≥0∞)⁻¹ + (1 - (2 : ℝ≥0∞)⁻¹) * (2 / (2 : ℝ≥0∞)) = 1 := by
  rw [ENNReal.div_self (by norm_num) (by norm_num)]
  simp only [mul_one]
  simpa using ENNReal.inv_two_add_inv_two

-- Honest nonzero wires and masks accept every public weight vector and key.
example (r : Fin 2 → ZMod 5) (delta : ZMod 5) :
    ∑ i, r i * ((2 * delta + 1) * (3 * delta + 2) - (1 * delta + 4) * delta) =
      (∑ i, r i * voleMulCrossTerm 2 1 3 2 4) * delta +
        ∑ i, r i * voleMulConstTerm 1 2 := by
  exact voleMulCheck_sum r (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) delta (fun _ => by decide)

-- A nontrivial randomized sender fixes wires and masks before seeing the public weights;
-- fresh reply randomness may depend on both that state and those weights.
example : (do
    let s ← PMF.uniformOfFintype (ZMod 5)
    let r ← PMF.uniformOfFintype (Fin 2 → ZMod 5)
    let ab ← (PMF.uniformOfFintype (ZMod 5 × ZMod 5)).map
      (fun seed : ZMod 5 × ZMod 5 => (seed.1 + s + r 0, seed.2))
    let delta ← PMF.uniformOfFintype (ZMod 5)
    return decide ((∃ i : Fin 2, s * s ≠ s * s + (![-1, 1] : Fin 2 → ZMod 5) i) ∧
      ∑ i, r i * ((s * delta + s) * (s * delta + s) -
        ((s * s + (![-1, 1] : Fin 2 → ZMod 5) i) * delta + s) * delta) =
          ab.1 * delta + ab.2)).toOuterMeasure {true} ≤ 3 / (5 : ℝ≥0∞) := by
  have hfalse (s : ZMod 5) : ∃ i : Fin 2, s * s ≠ s * s + (![-1, 1] : Fin 2 → ZMod 5) i := by
    refine ⟨0, ?_⟩
    simp
  simpa only [ZMod.card, Nat.cast_ofNat, hfalse, true_and] using
    toOuterMeasure_voleMulCheck_batch_bind_le_three_div (ι := Fin 2)
      (PMF.uniformOfFintype (ZMod 5))
      (fun s _ => s) (fun s _ => s) (fun s i => s * s + (![-1, 1] : Fin 2 → ZMod 5) i)
      (fun s _ => s) (fun s _ => s) (fun s _ => s)
      (fun s r => (PMF.uniformOfFintype (ZMod 5 × ZMod 5)).map
        (fun seed : ZMod 5 × ZMod 5 => (seed.1 + s + r 0, seed.2)))

-- An empty batch cannot contain a false multiplication, for any reply distribution.
example (reply : (Fin 0 → ZMod 5) → PMF (ZMod 5 × ZMod 5)) :
    (do
      let r ← PMF.uniformOfFintype (Fin 0 → ZMod 5)
      let ab ← reply r
      let delta ← PMF.uniformOfFintype (ZMod 5)
      return decide ((∃ _ : Fin 0, (0 : ZMod 5) * 0 ≠ 0) ∧
        ∑ i, r i * ((0 * delta + 0) * (0 * delta + 0) - (0 * delta + 0) * delta) =
          ab.1 * delta + ab.2)).toOuterMeasure {true} = 0 := by
  simp

end CslibFrontierTests.Crypto.VOLEBatchMulCheck

/-!
## Adaptive receiver clients

The receiver's weights depend on its private key/tags and the correction. A second receiver
retains a private coin, branches between zero and adaptive weights, and reads the setup again
both after the reply and during its terminal computation. Earlier false-witness and unmasked
full-view separation tests remain imported above.
-/

namespace CslibFrontierTests.Crypto.VOLEAdaptiveMulCheck

open Cslib Cslib.Probability Cslib.Interactive Cslib.Interactive.Spec
  Cslib.Crypto.Protocols.VOLE

private def wire : Fin 1 → Fin 1 := fun _ => 0

abbrev Share (F : Type) := F × (Fin 2 → F)
abbrev Protocol (F : Type) := maskedMulCheckSpec F (Fin 1) 1
abbrev ReceiverM (F : Type) := ProbOracleComp (voleReceiverSpec F 2)

def adaptiveWeight {F : Type} [Add F] (share : Share F) (d : Fin 1 → F) (z : F) : F :=
  share.1 + share.2 0 + d 0 + z

def adaptiveReceiver {F : Type} [Add F] (z : F) :
    ReceiverM F (VerifierStrategy (ReceiverM F) (Protocol F) (Share F × F × (F × F))) := do
  let share ← ProbOracleComp.query ()
  return fun d => do
    let r : Fin 1 → F := fun _ => adaptiveWeight share d z
    return (show ReceiverM F ((Fin 1 → F) ×
      VerifierStrategy (ReceiverM F) [.prover (F × F) (OracleInterface.full (F × F))]
        (Share F × F × (F × F))) from pure (r, fun reply => do
          let again ← ProbOracleComp.query ()
          return (show ReceiverM F (Share F × F × (F × F)) from
            pure (again, r 0, reply))))

-- Key, raw tags and corrections each genuinely affect the chosen challenge.
example : adaptiveWeight ((1 : ZMod 3), 0) 0 0 ≠ adaptiveWeight (0, 0) 0 0 ∧
    adaptiveWeight (0, ![1, 0]) 0 0 ≠ adaptiveWeight (0, 0) 0 0 ∧
    adaptiveWeight (0, 0) ![1] 0 ≠ adaptiveWeight (0, 0) 0 0 := by decide

example (z : ZMod 3) :
    maskedMulCheckReceiverView wire wire wire adaptiveReceiver (fun _ => 0) z =
      maskedMulCheckReceiverView wire wire wire adaptiveReceiver (fun _ => 1) z := by
  rw [maskedMulCheckReceiverView_eq_simulate wire wire wire _ _ _ (by decide),
    maskedMulCheckReceiverView_eq_simulate wire wire wire _ _ _ (by decide)]

abbrev CoinView (F : Type) := Bool × Share F × Share F × F × F

noncomputable def coinReceiver {F : Type} [CommRing F] (z : F) :
    ReceiverM F (VerifierStrategy (ReceiverM F) (Protocol F) (CoinView F)) := do
  let share ← ProbOracleComp.query ()
  return fun d => do
    let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
    let r : Fin 1 → F := fun _ => if coin then adaptiveWeight share d z else 0
    return (show ReceiverM F ((Fin 1 → F) ×
      VerifierStrategy (ReceiverM F) [.prover (F × F) (OracleInterface.full (F × F))]
        (CoinView F)) from pure (r, fun reply => do
          let afterReply ← ProbOracleComp.query ()
          return (show ReceiverM F (CoinView F) from do
            let terminal ← ProbOracleComp.query ()
            return (coin, afterReply, terminal, r 0, reply.1 + reply.2))))

example (z : ZMod 2) :
    maskedMulCheckReceiverView wire wire wire coinReceiver (fun _ => 1) z =
      ProbComp.eval (maskedMulCheckReceiverSimulate wire wire wire coinReceiver z) :=
  maskedMulCheckReceiverView_eq_simulate _ _ _ _ _ _ (by decide)

-- Privacy also covers rings with zero divisors.
example (z : ZMod 4) :
    maskedMulCheckReceiverView wire wire wire coinReceiver (fun _ => 1) z =
      ProbComp.eval (maskedMulCheckReceiverSimulate wire wire wire coinReceiver z) :=
  maskedMulCheckReceiverView_eq_simulate _ _ _ _ _ _ (by decide)

-- The empty wire/gate boundary still permits a receiver to retain and reread its mask share.
def emptyReceiver (z : Unit) : ProbOracleComp (voleReceiverSpec (ZMod 2) 1)
    (VerifierStrategy (ProbOracleComp (voleReceiverSpec (ZMod 2) 1))
      (maskedMulCheckSpec (ZMod 2) (Fin 0) 0) (ZMod 2)) := do
  let share ← ProbOracleComp.query z
  return fun _ => pure (show ProbOracleComp (voleReceiverSpec (ZMod 2) 1)
    ((Fin 0 → ZMod 2) × VerifierStrategy (ProbOracleComp (voleReceiverSpec (ZMod 2) 1))
      [.prover (ZMod 2 × ZMod 2) (OracleInterface.full (ZMod 2 × ZMod 2))] (ZMod 2)) from
    pure (Fin.elim0, fun reply => do
      let again ← ProbOracleComp.query ()
      return (show ProbOracleComp (voleReceiverSpec (ZMod 2) 1) (ZMod 2) from
        pure (share.1 + again.2 0 + reply.1))))

example : maskedMulCheckReceiverView (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 Fin.elim0
    emptyReceiver Fin.elim0 () =
      ProbComp.eval
        (maskedMulCheckReceiverSimulate Fin.elim0 Fin.elim0 Fin.elim0 emptyReceiver ()) :=
  maskedMulCheckReceiverView_eq_simulate _ _ _ _ _ _ (fun i => Fin.elim0 i)

def constantReceiver (_ : Unit) : ReceiverM (ZMod 3)
    (VerifierStrategy (ReceiverM (ZMod 3)) (Protocol (ZMod 3)) Unit) :=
  pure fun _ => pure (show ReceiverM (ZMod 3) ((Fin 1 → ZMod 3) ×
    VerifierStrategy (ReceiverM (ZMod 3))
      [.prover (ZMod 3 × ZMod 3) (OracleInterface.full (ZMod 3 × ZMod 3))] Unit) from
    pure ((fun _ => 1), fun _ => pure (show ReceiverM (ZMod 3) Unit from pure ())))

private def falseView : Share (ZMod 3) × Transcript (Protocol (ZMod 3)) × Unit :=
  ((1, fun _ => 0), ((fun _ => 2), (fun _ => 1), (0, 0), ()), ())

private theorem falseView_real : falseView ∈
    (maskedMulCheckReceiverView wire wire wire constantReceiver
      (fun _ => (2 : ZMod 3)) ()).support := by
  have hrun : maskedMulCheckReceiverView wire wire wire constantReceiver
      (fun _ => (2 : ZMod 3)) () = (voleIdealDist (ZMod 3) 2).map (fun c =>
        (c.receiverView, (voleCommitWitness (fun _ => 2) (Fin.init c.u), (fun _ => 1),
          maskedMulCheckReply wire wire wire (fun _ => 2) c.u c.v (fun _ => 1), ()), ())) := by
    rw [maskedMulCheckReceiverView_eq_run, voleWorld_eval]
    simp [constantReceiver, maskedMulCheck, qsMaskedCheck, liftProver, liftVerifier,
      runAgainst, ProverStrategy.hoist, VerifierStrategy.hoist, maskedMulCheckSpec,
      qsMaskedCheckSpec, threeMoveSpec, ProbOracleComp.query, OracleComp.sumHandler,
      VOLECorrelation.senderView, maskedMulCheckReply_eq_qsMaskedCheckReply, PMF.map,
      Function.comp_def]
    rfl
  rw [hrun]
  simp only [PMF.mem_support_map_iff]
  refine ⟨voleSample (fun _ => 0) (fun _ => 0) 1,
    (mem_support_voleIdealDist_iff _).mpr (valid_voleSample _ _ _), ?_⟩
  decide

-- A false witness has an actual rejecting transcript, excluded from every simulator output.
example : maskedMulCheckReceiverView wire wire wire constantReceiver
    (fun _ => (2 : ZMod 3)) () ≠
      ProbComp.eval (maskedMulCheckReceiverSimulate wire wire wire constantReceiver ()) := by
  intro heq
  have hv := falseView_real
  rw [heq] at hv
  have hcheck := maskedMulCheckReceiverSimulate_accepts wire wire wire constantReceiver () hv
  have hfalse : ¬ MaskedMulCheckAccepts wire wire wire falseView.1 falseView.2.1 := by decide
  exact hfalse hcheck

end CslibFrontierTests.Crypto.VOLEAdaptiveMulCheck
