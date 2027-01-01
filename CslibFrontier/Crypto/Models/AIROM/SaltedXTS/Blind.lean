/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
public import CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blind Simulation and Slice-Planting Helpers for Salted XTS

Shared internal infrastructure for `CslibFrontier.Crypto.Models.AIROM.SaltedXTS.{Curry,Security}`:
* `blindSectorLoop` and `idealSectorProbLoop`: curried blind simulation and ideal uniform-sector
  experiment, with exact zero-error `cylinderAcc` agreement (`blindSector_avg_eq_ideal`,
  `blindSector_avg_uncurried_eq_ideal`).
* `bfrom_slice_lr_avg_le`: left-vs-right slice-planting bound keeping `P / (|Salt| * |K|)`
  undoubled.
* `hitLoop` and `sum_hitLoop_le`: unified key-hit latch and `(r + 1) * T` union bound shared by
  both uncurried and curried `BF-ROM` proofs.
-/

namespace Cslib.Crypto.AIROM.SaltedXTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Shared Blind Simulation on a Curried Sector Slice -/

section BlindSector

variable {Tweak Req State : Type} {L m : ℕ}

/-- Blind sector loop querying a curried slice `f : Tweak -> XTSSector L m`. -/
@[expose] public noncomputable def blindSectorLoop [DecidableEq Tweak] (sel : Req → XTSSector L m)
    (evalB : Option (State × Option (XTSSector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) →
      ProbOracleComp (fun _ : Tweak => XTSSector L m) Bool
  | 0, _, st => do
    match ← ProbOracleComp.sample (evalB st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← ProbOracleComp.sample (evalB st) with
    | .inr b => pure b
    | .inl (tw, req, st') =>
      if tw ∈ used then
        blindSectorLoop sel evalB r' used (some (st', none))
      else do
        let pad ← ProbOracleComp.query tw
        blindSectorLoop sel evalB r' (insert tw used)
          (some (st', some (fun i => sel req i + pad i)))

/-- Ideal uniform-sector loop parameterized by a pure `ProbComp` adversary evaluation. -/
@[expose] public noncomputable def idealSectorProbLoop [DecidableEq Tweak]
    (evalB : Option (State × Option (XTSSector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) → ProbComp Bool
  | 0, _, st => do
    match ← evalB st with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← evalB st with
    | .inr b => pure b
    | .inl (tw, _, st') =>
      if tw ∈ used then
        idealSectorProbLoop evalB r' used (some (st', none))
      else do
        let cs ← $ᵗ XTSSector L m
        idealSectorProbLoop evalB r' (insert tw used) (some (st', some cs))

private def sectorXorEquiv (v : XTSSector L m) : XTSSector L m ≃ XTSSector L m where
  toFun u i := v i + u i
  invFun u i := v i + u i
  left_inv u := funext fun i => BitString.add_cancel_left (v i) (u i)
  right_inv u := funext fun i => BitString.add_cancel_left (v i) (u i)

private theorem abs_cylinderAcc_query_sector_le [Fintype Tweak] [DecidableEq Tweak]
    (v : XTSSector L m) (J : Finset Tweak) (z : Tweak → XTSSector L m) {tw : Tweak}
    (htw : tw ∉ J)
    (p : XTSSector L m → ProbOracleComp (fun _ : Tweak => XTSSector L m) Bool)
    (q : XTSSector L m → ProbComp Bool)
    (h : ∀ u, |cylinderAcc (uniformOracle Tweak (XTSSector L m)) (insert tw J)
        (Function.update z tw u) (p u) -
        (1 / (Fintype.card (XTSSector L m) : ℝ) ^ (J.card + 1)) *
          Pr[q (sectorXorEquiv v u)]| ≤ 0) :
    |cylinderAcc (uniformOracle Tweak (XTSSector L m)) J z
        (ProbOracleComp.query tw >>= p) -
      (1 / (Fintype.card (XTSSector L m) : ℝ) ^ J.card) * Pr[($ᵗ XTSSector L m) >>= q]| ≤ 0 := by
  set R := Fintype.card (XTSSector L m)
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast Fintype.card_pos (α := XTSSector L m)
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr tw) >>= p) - _| ≤ 0
  rw [cylinderAcc_split_coord _ z htw, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    ← Equiv.sum_comp (sectorXorEquiv v) (fun c => Pr[q c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (R : ℝ) ^ J.card) * (Pr[q (sectorXorEquiv v u)] / (R : ℝ)) =
      ∑ u, (1 / (R : ℝ) ^ (J.card + 1)) * Pr[q (sectorXorEquiv v u)] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun u _ => h u).trans_eq (by simp only [Finset.sum_const_zero]))

private theorem abs_cylinderAcc_blindSector_sub_ideal_le [Fintype Tweak] [DecidableEq Tweak]
    (sel : Req → XTSSector L m)
    (evalB : Option (State × Option (XTSSector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m)))
      (z : Tweak → XTSSector L m),
      |cylinderAcc (uniformOracle Tweak (XTSSector L m)) used z
          (blindSectorLoop sel evalB r used st) -
        (1 / (Fintype.card (XTSSector L m) : ℝ) ^ used.card) *
          Pr[idealSectorProbLoop evalB r used st]| ≤ 0
  | 0, used, st, z => by
    rw [blindSectorLoop, idealSectorProbLoop]
    refine abs_cylinderAcc_sample_sub_le _ used z _ _ _ fun resp => ?_
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b =>
      cases b
      · simp [cylinderAcc_pure_false]
      · simp only [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, ProbComp.eval_pure,
          PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one, sub_self, abs_zero, le_rfl]
  | r' + 1, used, st, z => by
    rw [blindSectorLoop, idealSectorProbLoop]
    refine abs_cylinderAcc_sample_sub_le _ used z _ _ _ fun resp => ?_
    cases resp with
    | inr b =>
      cases b
      · simp [cylinderAcc_pure_false]
      · simp only [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, ProbComp.eval_pure,
          PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one, sub_self, abs_zero, le_rfl]
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact abs_cylinderAcc_blindSector_sub_ideal_le sel evalB r' used _ z
      · simp only [hmem, ↓reduceIte]
        refine abs_cylinderAcc_query_sector_le (sel req) used z hmem _ _ fun u => ?_
        have hstep := abs_cylinderAcc_blindSector_sub_ideal_le sel evalB r' (insert tw used)
          (some (st', some (sectorXorEquiv (sel req) u))) (Function.update z tw u)
        rw [Finset.card_insert_of_notMem hmem] at hstep
        exact hstep

/-- Exact agreement between averaged blind curried simulation and `idealSectorProbLoop`. -/
public theorem blindSector_avg_eq_ideal [Fintype Tweak] [DecidableEq Tweak]
    (sel : Req → XTSSector L m)
    (evalB : Option (State × Option (XTSSector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool))
    (q : ℕ) :
    ∑ f : Tweak → XTSSector L m, (uniformOracle Tweak (XTSSector L m) f).toReal *
        Pr[(blindSectorLoop sel evalB q ∅ none).run fun x => pure (f x)] =
      Pr[idealSectorProbLoop evalB q ∅ none] := by
  have h := abs_cylinderAcc_blindSector_sub_ideal_le sel evalB q ∅ none (fun _ _ _ => false)
  rw [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.card_empty,
    pow_zero, div_one, one_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Exact agreement between averaged uncurried blind simulation and `idealSectorProbLoop`. -/
public theorem blindSector_avg_uncurried_eq_ideal [Fintype Tweak] [DecidableEq Tweak]
    (sel : Req → XTSSector L m)
    (evalB : Option (State × Option (XTSSector L m)) → ProbComp ((Tweak × Req × State) ⊕ Bool))
    (q : ℕ) :
    ∑ f : Tweak × Fin L → BitString m, (uniformOracle (Tweak × Fin L) (BitString m) f).toReal *
        Pr[(blindSectorLoop sel evalB q ∅ none).run fun tw => pure (fun i => f (tw, i))] =
      Pr[idealSectorProbLoop evalB q ∅ none] := by
  let e : (Tweak × Fin L → BitString m) ≃ (Tweak → XTSSector L m) := Equiv.curry Tweak (Fin L) _
  have hmap : (uniformOracle (Tweak × Fin L) (BitString m)).map e =
      uniformOracle Tweak (XTSSector L m) :=
    Probability.PMF.uniformOfFintype_map_equiv e
  have hsum := Probability.PMF.sum_map_mul (uniformOracle (Tweak × Fin L) (BitString m)) e
    (fun g => Pr[(blindSectorLoop sel evalB q ∅ none).run fun tw => pure (g tw)])
  rw [hmap] at hsum
  exact hsum.symm.trans (blindSector_avg_eq_ideal sel evalB q)

end BlindSector

/-! ### Generic Left-vs-Right Slice-Planting Engine -/

section GenericSlice

variable {Salt K X R : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]

omit [Nonempty Salt] [Nonempty K] in
private theorem abs_planted_side_le {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (a : Salt) (k : K) (hfree : ∀ x : X, (a, k, x) ∉ O.fixed)
    (realS : (Salt × K × X → R) → ℝ) (blindS hitS : (Salt × K × X → R) → (X → R) → ℝ)
    (idealVal : (Salt × K × X → R) → ℝ)
    (hstepS : ∀ H f, |realS (plantOracle a k H f) - blindS H f| ≤ hitS H f)
    (hblindS : ∀ H, (∑ f, (uniformOracle X R f).toReal * blindS H f) = idealVal H) :
    |∑ H, (O.toPMF H).toReal * (realS H - idealVal H)| ≤
      ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hitS H f := by
  have heq : ∑ H, (O.toPMF H).toReal * (realS H - idealVal H) =
      ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal *
        (realS (plantOracle a k H f) - blindS H f) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sum_toReal_plantOracle_eq O a k hfree realS]
    simp_rw [hblindS, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun f _ => ?_)) ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hstepS H f) ENNReal.toReal_nonneg

omit [Nonempty Salt] [Nonempty K] in
private theorem bfrom_slice_lr_term_le {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (realL realR : Salt → K → (Salt × K × X → R) → ℝ)
    (blindL blindR : Salt → (Salt × K × X → R) → (X → R) → ℝ)
    (hitL hitR : Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (idealRun : Salt → (Salt × K × X → R) → ℝ)
    (hrealL : ∀ a k H, 0 ≤ realL a k H ∧ realL a k H ≤ 1)
    (hrealR : ∀ a k H, 0 ≤ realR a k H ∧ realR a k H ≤ 1)
    (hstepL : ∀ a k H f, |realL a k (plantOracle a k H f) - blindL a H f| ≤ hitL a k H f)
    (hstepR : ∀ a k H f, |realR a k (plantOracle a k H f) - blindR a H f| ≤ hitR a k H f)
    (hblindL : ∀ a H, (∑ f, (uniformOracle X R f).toReal * blindL a H f) = idealRun a H)
    (hblindR : ∀ a H, (∑ f, (uniformOracle X R f).toReal * blindR a H f) = idealRun a H)
    (a : Salt) (k : K) :
    |∑ H, (O.toPMF H).toReal * (realL a k H - realR a k H)| ≤
      (if k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        (∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hitL a k H f) +
        (∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hitR a k H f) := by
  by_cases hk : k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hk]
    have h1 : |∑ H, (O.toPMF H).toReal * (realL a k H - realR a k H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (abs_sub_le_iff.mpr ⟨by linarith [(hrealL a k H).2, (hrealR a k H).1],
            by linarith [(hrealL a k H).1, (hrealR a k H).2]⟩)).trans_eq
        (Probability.PMF.sum_toReal O.toPMF)
    have hnn (hit : (Salt × K × X → R) → (X → R) → ℝ) (h : ∀ H f, 0 ≤ hit H f) :
        0 ≤ ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hit H f :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun f _ => mul_nonneg ENNReal.toReal_nonneg (h H f))
    linarith [hnn (hitL a k) (fun H f => (abs_nonneg _).trans (hstepL a k H f)),
      hnn (hitR a k) (fun H f => (abs_nonneg _).trans (hstepR a k H f))]
  · rw [ite_eq_right hk, zero_add]
    have hfree : ∀ x : X, (a, k, x) ∉ O.fixed := fun x hx =>
      hk (Finset.mem_image.mpr ⟨(a, k, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)
    have hsplit : ∑ H, (O.toPMF H).toReal * (realL a k H - realR a k H) =
        (∑ H, (O.toPMF H).toReal * (realL a k H - idealRun a H)) -
          (∑ H, (O.toPMF H).toReal * (realR a k H - idealRun a H)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add
      (abs_planted_side_le O a k hfree (realL a k) (blindL a) (hitL a k) (idealRun a)
        (hstepL a k) (hblindL a))
      (abs_planted_side_le O a k hfree (realR a k) (blindR a) (hitR a k) (idealRun a)
        (hstepR a k) (hblindR a)))

/-- Average left-vs-right `BF-ROM` bound keeping `P / (|Salt| * |K|)` undoubled. -/
public theorem bfrom_slice_lr_avg_le {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (realL realR : Salt → K → (Salt × K × X → R) → ℝ)
    (blindL blindR : Salt → (Salt × K × X → R) → (X → R) → ℝ)
    (hitL hitR : Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (idealRun : Salt → (Salt × K × X → R) → ℝ)
    (hrealL : ∀ a k H, 0 ≤ realL a k H ∧ realL a k H ≤ 1)
    (hrealR : ∀ a k H, 0 ≤ realR a k H ∧ realR a k H ≤ 1) {budget : ℝ}
    (hstepL : ∀ a k H f, |realL a k (plantOracle a k H f) - blindL a H f| ≤ hitL a k H f)
    (hstepR : ∀ a k H f, |realR a k (plantOracle a k H f) - blindR a H f| ≤ hitR a k H f)
    (hhitL : ∀ a H f, ∑ k : K, hitL a k H f ≤ budget)
    (hhitR : ∀ a H f, ∑ k : K, hitR a k H f ≤ budget)
    (hblindL : ∀ a H, (∑ f, (uniformOracle X R f).toReal * blindL a H f) = idealRun a H)
    (hblindR : ∀ a H, (∑ f, (uniformOracle X R f).toReal * blindR a H f) = idealRun a H) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realL a k H - realR a k H)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * budget / (Fintype.card K : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hsum_hit (hit : Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
      (hhit : ∀ a H f, ∑ k : K, hit a k H f ≤ budget) (a : Salt) :
      ∑ k : K, ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * hit a k H f ≤
        budget := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun H _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun f _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle X R), one_mul]))
      ENNReal.toReal_nonneg
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hhit a H f) ENNReal.toReal_nonneg
  have havg (a : Salt) :
      |(Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realL a k H - realR a k H)| ≤
        (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) /
          (Fintype.card K : ℝ) + 2 * budget / (Fintype.card K : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => bfrom_slice_lr_term_le O realL realR blindL blindR hitL hitR
        idealRun hrealL hrealR hstepL hstepR hblindL hblindR a k)) (by positivity)).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_add, inv_mul_eq_div]
    rw [add_assoc, ← add_div]
    gcongr
    linarith [hsum_hit hitL hhitL a, hsum_hit hitR hhitR a]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => havg a)) (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hSalt.ne', mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

end GenericSlice

/-! ### Unified Key-Hit Latching -/

section KeyHit

variable {Salt K Tweak X R Req State : Type} {L m : ℕ}

/-- Key-hit latching probability program shared by uncurried and curried `BF-ROM` proofs. -/
@[expose] public noncomputable def hitLoop [DecidableEq Salt] [DecidableEq K] [DecidableEq Tweak]
    (sel : Req → XTSSector L m) (H : Salt × K × X → R)
    (getSector : (X → R) → Tweak → XTSSector L m) (a : Salt) (k : K) (f : X → R)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) → ProbComp Bool
  | 0, _, st => evalFlag H a k false (B (a, st)) fun _ => pure false
  | r' + 1, used, st => evalFlag H a k false (B (a, st)) fun resp =>
    match resp with
    | .inr _ => pure false
    | .inl (tw, req, st') =>
      if tw ∈ used then
        hitLoop sel H getSector a k f B r' used (some (st', none))
      else
        hitLoop sel H getSector a k f B r' (insert tw used)
          (some (st', some (fun i => sel req i + getSector f tw i)))

/-- Sum over keys `k` of `hitLoop` is bounded by `(r + 1) * T`, independent of `L`. -/
public theorem sum_hitLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] [DecidableEq Tweak]
    {T : ℕ} (sel : Req → XTSSector L m) (H : Salt × K × X → R)
    (getSector : (X → R) → Tweak → XTSSector L m) (a : Salt) (f : X → R)
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : Salt × K × X => R) ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      ∑ k : K, Pr[hitLoop sel H getSector a k f B r used st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, _, st => by
    simpa only [hitLoop, zero_add, one_mul] using
      sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, used, st => by
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (tw, req, st') =>
          if tw ∈ used then hitLoop sel H getSector a k f B r' used (some (st', none))
          else hitLoop sel H getSector a k f B r' (insert tw used)
            (some (st', some (fun i => sel req i + getSector f tw i))))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact sum_hitLoop_le sel H getSector a f hB r' used _
      · simp only [hmem, ↓reduceIte]
        exact sum_hitLoop_le sel H getSector a f hB r' (insert tw used) _

end KeyHit

end Cslib.Crypto.AIROM.SaltedXTS
