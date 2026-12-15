/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete.Smudging
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Crypto.Game.CloseTo.UniformNat
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Decryption Margin, Finite-Control Transfers, and PPT Breaks for Threshold RLWE FHE

Complements `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete.Smudging` with:

1. **Decryption margin predicates and exact margin boundary breaks**: defines
   `bfvThresholdMarginOK`, `bgvThresholdMarginOK`, and probabilistic decryption-error games
   (`bfvThresholdDecodeErrorGame`, `bgvThresholdDecodeErrorGame`) with `< 1` union-bound
   correctness and exact boundary breaks (`bfvThreshold_halfStep_decrypt_ne_zero`,
   `bgvThreshold_halfStep_decrypt_ne_zero`, `not_bfvThresholdDecodeError_succWithin`).
2. **Word encodings, finite-control `(t, ε)` transfers, and asymptotic recovery**: lifts
   statistical simulation and rank-1 `ModuleLWE` hardness into concrete `WithinDistinguisherControl`
   bounds (`additive_controlWithin`, `multiAdditive_controlWithin`,
   `corruptShareCt_controlWithin_of_moduleLWE`), recovering `ComputationallyIndistinguishable`.
3. **Concrete PPT break witnesses (`advantage = 1`)**: constructs polynomial-time TM word
   distinguishers refuting every `< 1` `WithinDistinguisherControl` bound and asymptotic
   indistinguishability under zero smudging (`not_multiAdditive_controlWithin_zeroSmudging`),
   full corruption (`not_corruptShareCt_controlWithin_fullCorrupt`,
   `bfv_fullCorrupt_advantage_eq_one`, `bgv_fullCorrupt_advantage_eq_one`), and authorized
   corruption (`bfv_authorizedCorrupt_advantage_eq_one`).
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 2: Decryption Margin Predicates, Error Games (`< 1`), and `= 1` Boundary Breaks -/

/-- Decidable noise-margin predicate for 1-round threshold BFV decryption over a coalition of size
`cardS`: `2 * (t * (B_e + cardS * B_sm) + (q % t) * (t - 1)) < q`. -/
@[expose] def bfvThresholdMarginOK (t q cardS B_e B_sm : ℕ) : Prop :=
  2 * (t * (B_e + cardS * B_sm) + (q % t) * (t - 1)) < q

/-- Decidable noise-margin predicate for 1-round threshold BGV decryption over a coalition of size
`cardS` with lifted phase bound `B_v`: `2 * (B_v + cardS * t * B_sm) < q`. -/
@[expose] def bgvThresholdMarginOK (t q cardS B_v B_sm : ℕ) : Prop :=
  2 * (B_v + cardS * t * B_sm) < q

/-- Probabilistic 1-round threshold BFV decoding-error game: draws ciphertext noise `e ← errLaw`
and smudging polynomials `e_sm ← piFintype (polyUniformPMF d B_sm)` over coalition `S`, returning
`true` iff `bfvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def bfvThresholdDecodeErrorGame {d t q : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (a : Negacyclic (ZMod q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    (piFintype fun _ : S => polyUniformPMF d B_sm).map fun e_sm =>
      decide (bfvDecrypt t S (BFV.encrypt t s a e m)
        (fun i => bfvPartial (BFV.encrypt t s a e m) (s_share i)
          (if h : i ∈ S then e_sm ⟨i, h⟩ else 0)) ≠ m)

/-- Probabilistic 1-round threshold BGV decoding-error game: draws ciphertext noise `e ← errLaw`
and smudging polynomials `e_sm ← piFintype (polyUniformPMF d B_sm)` over coalition `S`, returning
`true` iff `bgvDecrypt` fails to recover `m`. -/
@[expose] noncomputable def bgvThresholdDecodeErrorGame {d t q : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (a : Negacyclic (ZMod q) d)
    (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  errLaw.bind fun e =>
    (piFintype fun _ : S => polyUniformPMF d B_sm).map fun e_sm =>
      decide (bgvDecrypt t S (BGV.encrypt t s a e m)
        (fun i => bgvPartial t (BGV.encrypt t s a e m) (s_share i)
          (if h : i ∈ S then e_sm ⟨i, h⟩ else 0)) ≠ m)

private theorem mem_support_piFintype_coord {E α : Type*} [Fintype E] {μ : E → PMF α}
    {w : E → α} (hw : w ∈ (piFintype μ).support) (x : E) : w x ∈ (μ x).support := by
  rw [PMF.mem_support_iff, piFintype_apply, Finset.prod_ne_zero_iff] at hw
  exact (PMF.mem_support_iff _ _).mpr (hw x (Finset.mem_univ x))

private theorem succProbability_thresholdDecode_le_of_clean {d B_e B_sm : ℕ} {E : Type*}
    [Fintype E] {errLaw : PMF (Negacyclic ℤ d)}
    (fail : Negacyclic ℤ d → (E → Negacyclic ℤ d) → Bool)
    (hclean : ∀ e : Negacyclic ℤ d, (∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)) →
      ∀ e_sm : E → Negacyclic ℤ d,
        (∀ i : E, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ)) →
        fail e e_sm = false)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    Game.succProbability (errLaw.bind fun e =>
      (piFintype fun _ : E => polyUniformPMF d B_sm).map fun e_sm => fail e e_sm) ≤ δ_e := by
  have houter : (errLaw.bind fun e =>
      (piFintype fun _ : E => polyUniformPMF d B_sm).map fun e_sm =>
        fail e e_sm).toOuterMeasure {true} ≤ (δ_e : ℝ≥0∞) := by
    refine (PMF.toOuterMeasure_bind_le_add errLaw _ {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)}
      {true} 0 fun e _ he => ?_).trans (by simpa only [add_zero] using htail)
    have hfalse : ((piFintype fun _ : E => polyUniformPMF d B_sm).map fun e_sm =>
        fail e e_sm) = PMF.pure false := by
      rw [← PMF.bind_pure_comp]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_sm hsm => ?_
      have hsm' : ∀ i : E, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ) := fun i k =>
        (mem_support_polyUniformPMF d B_sm _).mp (mem_support_piFintype_coord hsm i) k
      simp [hclean e (not_not.mp he) e_sm hsm']
    rw [hfalse]
    simp
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  ennreal_to_nnreal [Game.succProbability] using houter

/-- Tail-probability upper bound for `bfvThresholdDecodeErrorGame`: whenever `bfvThresholdMarginOK`
holds and `Pr[‖e‖_∞ > B_e] ≤ δ_e`, decoding failure probability is at most `δ_e`. -/
theorem succProbability_bfvThresholdDecodeErrorGame_le {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod q) d) (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hmargin : bfvThresholdMarginOK t q S.card B_e B_sm)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    (bfvThresholdDecodeErrorGame S B_sm s s_share a errLaw m).succProbability ≤ δ_e := by
  unfold bfvThresholdDecodeErrorGame
  refine succProbability_thresholdDecode_le_of_clean (E := S) _ (fun e he' e_sm hsm' => ?_) htail
  have hdec := bfv_decrypt_correct_of_sum S s s_share hs (BFV.encrypt t s a e m) m e
    (fun i => if h : i ∈ S then e_sm ⟨i, h⟩ else 0) (BFV.phase_encrypt t s a e m)
    he' (fun i hi k => by simp only [hi, ↓reduceDIte]; exact hsm' ⟨i, hi⟩ k) hmargin
  simp [hdec]

/-- Strict `< 1` regime criterion for `bfvThresholdDecodeErrorGame`. -/
theorem succProbability_bfvThresholdDecodeErrorGame_lt_one {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod q) d) (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hmargin : bfvThresholdMarginOK t q S.card B_e B_sm)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (hlt : δ_e < 1) :
    (bfvThresholdDecodeErrorGame S B_sm s s_share a errLaw m).succProbability < 1 :=
  (succProbability_bfvThresholdDecodeErrorGame_le S s s_share hs a errLaw m hmargin htail).trans_lt
    hlt

/-- Tail-probability upper bound for `bgvThresholdDecodeErrorGame`: whenever
`bgvThresholdMarginOK t q S.card (t / 2 + t * B_e) B_sm` holds and `Pr[‖e‖_∞ > B_e] ≤ δ_e`,
decoding failure probability is at most `δ_e`. -/
theorem succProbability_bgvThresholdDecodeErrorGame_le {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod q) d) (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hmargin : bgvThresholdMarginOK t q S.card (t / 2 + t * B_e) B_sm)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    (bgvThresholdDecodeErrorGame S B_sm s s_share a errLaw m).succProbability ≤ δ_e := by
  unfold bgvThresholdDecodeErrorGame
  refine succProbability_thresholdDecode_le_of_clean (E := S) _ (fun e he' e_sm hsm' => ?_) htail
  have hv : ∀ k : Fin d, |(centerLiftPoly m + (t : ℤ) • e).coeffs k| ≤
      ((t / 2 + t * B_e : ℕ) : ℤ) := fun k => by
    have hm := abs_centerLiftPoly_le m k
    have htri : |(centerLiftPoly m + (t : ℤ) • e).coeffs k| ≤
        |(centerLiftPoly m).coeffs k| + (t : ℤ) * |e.coeffs k| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] using
        abs_add_le ((centerLiftPoly m).coeffs k) ((t : ℤ) * e.coeffs k)
    have hmul := mul_le_mul_of_nonneg_left (he' k) (Int.natCast_nonneg t)
    rw [Nat.cast_add, Nat.cast_mul]; linarith
  have hmod : castPoly (q := t) (centerLiftPoly m + (t : ℤ) • e) = m := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hdec := bgv_decrypt_correct_of_sum S s s_share hs (BGV.encrypt t s a e m)
    (centerLiftPoly m + (t : ℤ) • e) m (fun i => if h : i ∈ S then e_sm ⟨i, h⟩ else 0)
    (BGV.phase_encrypt t s a e m) hmod hv
    (fun i hi k => by simp only [hi, ↓reduceDIte]; exact hsm' ⟨i, hi⟩ k) hmargin
  simp [hdec]

/-- Strict `< 1` regime criterion for `bgvThresholdDecodeErrorGame`. -/
theorem succProbability_bgvThresholdDecodeErrorGame_lt_one {d t q B_e B_sm : ℕ} [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod q) d) (errLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hmargin : bgvThresholdMarginOK t q S.card (t / 2 + t * B_e) B_sm)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e)
    (hlt : δ_e < 1) :
    (bgvThresholdDecodeErrorGame S B_sm s s_share a errLaw m).succProbability < 1 :=
  (succProbability_bgvThresholdDecodeErrorGame_le S s s_share hs a errLaw m hmargin htail).trans_lt
    hlt

/-- Exact boundary sharpness of `bfvThresholdMarginOK`: at `q = 2 * t * (B_e + S.card * B_sm)`
(`q % t = 0`, where the strict inequality becomes equality), worst-case noise `e = B_e` and
smudging `e_sm = -B_sm` cause `bfvDecrypt` to fail on `m = 0`. -/
theorem bfvThreshold_halfStep_decrypt_ne_zero {d t B_e B_sm : ℕ} [NeZero d]
    {ι : Type*} (S : Finset ι) (ht : 1 < t) (hM : 0 < B_e + S.card * B_sm)
    (s : Negacyclic (ZMod (2 * t * (B_e + S.card * B_sm))) d)
    (s_share : ι → Negacyclic (ZMod (2 * t * (B_e + S.card * B_sm))) d)
    (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod (2 * t * (B_e + S.card * B_sm))) d) :
    let e : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let e_sm : ι → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs fun _ => -(B_sm : ℤ)
    bfvDecrypt t S (BFV.encrypt t s a e (0 : Negacyclic (ZMod t) d))
      (fun i => bfvPartial (BFV.encrypt t s a e (0 : Negacyclic (ZMod t) d))
        (s_share i) (e_sm i)) ≠ 0 := by
  intro e e_sm
  let q := 2 * t * (B_e + S.card * B_sm)
  let M := B_e + S.card * B_sm
  have hq_pos : 0 < q := by positivity
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero t := ⟨by omega⟩
  have hcomb : combine S (BFV.encrypt t s a e 0)
      (fun i => bfvPartial (BFV.encrypt t s a e 0) (s_share i) (e_sm i)) =
      castPoly (e - ∑ i ∈ S, e_sm i) := by
    have hc := combine_scaled_eq S 1 s s_share hs (BFV.encrypt t s a e 0) e_sm
    have hplain : BFV.plainLift (0 : Negacyclic (ZMod t) d) = 0 := by
      ext i; simp [BFV.plainLift]
    have hps : (fun i => partialScaled 1 (BFV.encrypt t s a e 0) (s_share i) (e_sm i)) =
        (fun i => bfvPartial (BFV.encrypt t s a e 0) (s_share i) (e_sm i)) :=
      funext fun i => by simp [partialScaled, bfvPartial]
    rw [← hps, hc, BFV.phase_encrypt, hplain, smul_zero, zero_add, one_smul, ← map_sub]
  have hcoeff0 : (combine S (BFV.encrypt t s a e 0)
      (fun i => bfvPartial (BFV.encrypt t s a e 0) (s_share i) (e_sm i))).coeffs ⟨0, NeZero.pos d⟩ =
      ((M : ℕ) : ZMod q) := by
    rw [hcomb, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub, Pi.sub_apply,
      Negacyclic.coeffs_sum, Finset.sum_apply]
    simp only [e, e_sm, Finset.sum_const, nsmul_eq_mul, mul_neg, sub_neg_eq_add, M]
    push_cast
    rfl
  intro hzero
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) hzero
  simp only [bfvDecrypt, BFV.decrypt, Ciphertext.phase, mul_zero, sub_zero,
    Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_zero, Pi.zero_apply, hcoeff0] at h0
  have hle : M ≤ q / 2 := by
    change M ≤ (2 * t * M) / 2
    rw [Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    exact Nat.le_mul_of_pos_left M (by omega)
  have hval : ((M : ℕ) : ZMod q).valMinAbs = M :=
    (ZMod.valMinAbs_natCast_eq_self (n := q) (a := M)).mpr hle
  have hdiv : round ((t : ℚ) / q * (((M : ℕ) : ZMod q).valMinAbs : ℤ)) = 1 := by
    rw [hval, ZMod.round_scale_eq_div hq_pos]
    have hnum : 2 * (t : ℤ) * M + q = 2 * q := by dsimp only [q, M]; push_cast; ring
    rw [hnum, Int.ediv_self (by positivity)]
  change ((round ((t : ℚ) / q * (((M : ℕ) : ZMod q).valMinAbs : ℤ)) : ℤ) : ZMod t) = 0 at h0
  rw [hdiv] at h0
  simp [ZMod.one_eq_zero_iff, ht.ne'] at h0

/-- Exact boundary sharpness of `bgvThresholdMarginOK`: at `q = 2 * (B_v + S.card * t * B_sm)` with
`¬ t ∣ q` (automatic when `1 < t` and `Nat.Coprime t q`), boundary phase `v = -B_v` and smudging
`e_sm = +B_sm` cause `bgvDecrypt` to fail. -/
theorem bgvThreshold_halfStep_decrypt_ne_zero {d t B_v B_sm : ℕ} [NeZero d]
    {ι : Type*} (S : Finset ι) (hM : 0 < B_v + S.card * t * B_sm)
    (hdvd : ¬ t ∣ 2 * (B_v + S.card * t * B_sm))
    (s : Negacyclic (ZMod (2 * (B_v + S.card * t * B_sm))) d)
    (s_share : ι → Negacyclic (ZMod (2 * (B_v + S.card * t * B_sm))) d)
    (hs : ∑ i ∈ S, s_share i = s)
    (a : Negacyclic (ZMod (2 * (B_v + S.card * t * B_sm))) d) :
    let q := 2 * (B_v + S.card * t * B_sm)
    let v : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => -(B_v : ℤ)
    let ct : Ciphertext d q := ⟨a, a * s + castPoly v⟩
    let e_sm : ι → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs fun _ => (B_sm : ℤ)
    bgvDecrypt t S ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) ≠ castPoly (q := t) v := by
  intro q v ct e_sm
  let M := B_v + S.card * t * B_sm
  have hq_pos : 0 < q := by positivity
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcomb : combine S ct (fun i => bgvPartial t ct (s_share i) (e_sm i)) =
      castPoly (v - (t : ℤ) • ∑ i ∈ S, e_sm i) := by
    have hph : ct.phase s = castPoly v := by simp [Ciphertext.phase, ct]
    have hps : (fun i => partialScaled (t : ℤ) ct (s_share i) (e_sm i)) =
        (fun i => bgvPartial t ct (s_share i) (e_sm i)) := rfl
    have hc := combine_scaled_eq S (t : ℤ) s s_share hs ct e_sm
    rw [hps] at hc
    rw [hc, hph, ← map_sub]
  have hcoeff0 : (combine S ct (fun i => bgvPartial t ct (s_share i) (e_sm i))).coeffs
      ⟨0, NeZero.pos d⟩ = ((M : ℕ) : ZMod q) := by
    rw [hcomb, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub, Pi.sub_apply,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sum, Finset.sum_apply]
    simp only [v, e_sm, Finset.sum_const, nsmul_eq_mul]
    have hneg : ((-(B_v : ℤ) - (t : ℤ) * ((S.card : ℤ) * (B_sm : ℤ)) : ℤ) : ZMod q) =
        -((M : ℕ) : ZMod q) := by
      simp only [M]
      push_cast
      ring
    rw [hneg]
    have h2m : ((M : ℕ) : ZMod q) + ((M : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, ← two_mul, show 2 * M = q from rfl, ZMod.natCast_self]
    exact (eq_neg_of_add_eq_zero_left h2m).symm
  intro heq
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) heq
  simp only [bgvDecrypt, BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly, hcoeff0] at h0
  have hval : ((M : ℕ) : ZMod q).valMinAbs = M :=
    (ZMod.valMinAbs_natCast_eq_self (n := q) (a := M)).mpr (by change M ≤ (2 * M) / 2; omega)
  rw [hval] at h0
  have hv0 : (v.coeffs ⟨0, NeZero.pos d⟩ : ZMod t) = -((M : ℕ) : ZMod t) := by
    simp only [v, M]
    push_cast
    simp
  rw [hv0] at h0
  have hzero : ((2 * M : ℕ) : ZMod t) = 0 := by
    push_cast at h0 ⊢
    linear_combination h0
  exact hdvd ((ZMod.natCast_eq_zero_iff (2 * M) t).mp hzero)

/-- Exact `= 1` threshold BFV decoding failure under single-step plaintext overflow
`e = Δ • 1`: when `t ∣ q`, `1 < t`, `0 < d`, and `bfvThresholdMarginOK t q S.card 0 B_sm` holds,
`bfvThresholdDecodeErrorGame` outputs failure with probability `1`. -/
theorem succProbability_bfvThresholdDecodeErrorGame_shift_eq_one {d t q B_sm : ℕ}
    [NeZero d] [NeZero t] {ι : Type*} [DecidableEq ι] (S : Finset ι) (ht : 1 < t) (htq : t ∣ q)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hmargin : bfvThresholdMarginOK t q S.card 0 B_sm) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)
    (bfvThresholdDecodeErrorGame S B_sm s s_share a (PMF.pure e_shift) m).succProbability = 1 := by
  intro e_shift
  have hfail : bfvThresholdDecodeErrorGame S B_sm s s_share a (PMF.pure e_shift) m =
      PMF.pure true := by
    unfold bfvThresholdDecodeErrorGame
    rw [PMF.pure_bind, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_sm hsm => ?_
    let oneT : Negacyclic (ZMod t) d := Negacyclic.ofCoeffs fun _ => (1 : ZMod t)
    have hphase : (BFV.encrypt t s a e_shift m).phase s =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m + oneT) + (0 : Negacyclic ℤ d)) := by
      rw [BFV.phase_encrypt, add_zero]
      ext k
      simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
        BFV.coeffs_plainLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_shift, oneT, mul_one]
      have hqt : (BFV.delta q t : ZMod q) * (t : ZMod q) = 0 := by
        rw [← Nat.cast_mul, BFV.delta, Nat.div_mul_cancel htq, ZMod.natCast_self]
      have hval : ((m.coeffs k + 1 : ZMod t).val : ZMod q) * (BFV.delta q t : ZMod q) =
          (((m.coeffs k).val : ZMod q) + 1) * (BFV.delta q t : ZMod q) := by
        have : Fact (1 < t) := ⟨ht⟩
        have hmod := Nat.div_add_mod ((m.coeffs k).val + 1) t
        have hzval : (m.coeffs k + 1 : ZMod t).val = ((m.coeffs k).val + 1) % t := by
          rw [ZMod.val_add, ZMod.val_one]
        rw [hzval]
        have heq : ((((m.coeffs k).val + 1) % t : ℕ) : ZMod q) =
            ((m.coeffs k).val : ZMod q) + 1 - (t : ZMod q) * (((m.coeffs k).val + 1) / t : ℕ) := by
          have hnat : ((m.coeffs k).val + 1) % t + t * (((m.coeffs k).val + 1) / t) =
              (m.coeffs k).val + 1 := by omega
          have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hnat
          push_cast at hcast
          linear_combination hcast
        rw [heq]
        linear_combination -((((m.coeffs k).val + 1) / t : ℕ) : ZMod q) * hqt
      simp only [BFV.delta] at hqt hval ⊢
      push_cast
      simp only [← Int.natCast_ediv, Int.cast_natCast]
      linear_combination -hval
    have hsm' : ∀ i ∈ S, ∀ k : Fin d,
        |(if h : i ∈ S then e_sm ⟨i, h⟩ else 0).coeffs k| ≤ (B_sm : ℤ) := fun i hi k => by
      simp only [hi, ↓reduceDIte]
      exact (mem_support_polyUniformPMF d B_sm _).mp (mem_support_piFintype_coord hsm ⟨i, hi⟩) k
    have hdec := bfv_decrypt_correct_of_sum S s s_share hs (BFV.encrypt t s a e_shift m)
      (m + oneT) 0 (fun i => if h : i ∈ S then e_sm ⟨i, h⟩ else 0) hphase (fun _ => by simp)
      hsm' hmargin
    have hne : m + oneT ≠ m := by
      intro h
      have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h
      simp only [Negacyclic.coeffs_add, Pi.add_apply, oneT, add_eq_left,
        ZMod.one_eq_zero_iff] at h0
      exact ht.ne' h0
    simp [hdec, hne]
  rw [hfail]
  simp [Game.succProbability]

/-- No `Game.SuccWithin` bound strictly below `1` can hold for `bfvThresholdDecodeErrorGame` under
a single-step plaintext overflow `e = Δ • 1`. -/
theorem not_bfvThresholdDecodeError_succWithin {d t q B_sm : ℕ} [NeZero d] [NeZero t]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (ht : 1 < t) (htq : t ∣ q)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hmargin : bfvThresholdMarginOK t q S.card 0 B_sm) {ε : ℝ≥0} (hε : ε < 1) :
    let e_shift : Negacyclic ℤ d := (BFV.delta q t : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) =>
        bfvThresholdDecodeErrorGame S B_sm s s_share a (PMF.pure e_shift) m)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro e_shift
  refine Game.SuccWithin.not_of_lt 0 () () trivial ?_
  rw [succProbability_bfvThresholdDecodeErrorGame_shift_eq_one S ht htq s s_share hs a m hmargin]
  exact hε

/-! ### Section 3: Canonical Word Encodings, Finite-Control `(t, ε)` Transfers, and Recovery -/

/-- Canonical flat residue index equivalence `Fin (C.card * d) ≃ C × Fin d` ordered by
`C.orderEmbOfFin rfl`. -/
@[expose] def coalitionResidueEquiv {n d : ℕ} (C : Finset (Fin n)) :
    Fin (C.card * d) ≃ C × Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr
    { toFun := fun i => ⟨C.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem C rfl i⟩
      invFun := fun i => (C.orderIsoOfFin rfl).symm i
      left_inv := fun i => (C.orderIsoOfFin rfl).symm_apply_apply i
      right_inv := fun i => (C.orderIsoOfFin rfl).apply_symm_apply i }
    (Equiv.refl (Fin d)))

/-- Flat residue-vector equivalence identifying `((i : C) → Negacyclic (ZMod q) d)` with
`Fin (C.card * d) → ZMod q`. -/
@[expose] def coalitionSharesEquiv {n d q : ℕ} (C : Finset (Fin n)) :
    ((i : C) → Negacyclic (ZMod q) d) ≃ (Fin (C.card * d) → ZMod q) where
  toFun sh idx := (sh (coalitionResidueEquiv C idx).1).coeffs (coalitionResidueEquiv C idx).2
  invFun v i := Negacyclic.ofCoeffs fun k => v ((coalitionResidueEquiv C).symm (i, k))
  left_inv sh := by
    funext i
    ext k
    simp
  right_inv v := by
    funext idx
    simp

/-- Canonical residue list of a coalition share tuple `sh : (i : C) → Negacyclic (ZMod q) d` of
exact length `C.card * d`. -/
@[expose] def encCoalitionResidues {n d q : ℕ} (C : Finset (Fin n))
    (sh : (i : C) → Negacyclic (ZMod q) d) : List ℕ :=
  List.ofFn fun idx : Fin (C.card * d) => (coalitionSharesEquiv C sh idx).val

/-- `encCoalitionResidues C` is injective whenever `q ≠ 0`. -/
theorem encCoalitionResidues_injective {n d q : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (encCoalitionResidues (d := d) (q := q) C) := by
  intro sh₁ sh₂ h
  have hfn := List.ofFn_injective h
  exact (coalitionSharesEquiv C).injective (funext fun idx =>
    ZMod.val_injective q (congrFun hfn idx))

/-- Canonical word encoding of `AdditiveView d q C` via
`encProd (encList encNat) (encList encNat)` as flat residue lists
`(corruptShares, honestPartials)`. -/
@[expose] def encodeAdditiveView {d q n : ℕ} (C : Finset (Fin n)) (v : AdditiveView d q C) :
    List Bool :=
  encProd (encList encNat) (encList encNat)
    (encCoalitionResidues C v.1, encCoalitionResidues (Finset.univ \ C) v.2)

/-- `encodeAdditiveView C` is injective whenever `q ≠ 0`. -/
theorem encodeAdditiveView_injective {d q n : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (encodeAdditiveView (d := d) (q := q) C) := by
  intro v₁ v₂ h
  have hp := (encProd (encList encNat) (encList encNat)).injective h
  exact Prod.ext (encCoalitionResidues_injective C (congrArg Prod.fst hp))
    (encCoalitionResidues_injective (Finset.univ \ C) (congrArg Prod.snd hp))

/-- Canonical word encoding of `MultiAdditiveView d q Q C` as corrupt share residues paired with
the list of `Q` honest partial-decryption residue lists. -/
@[expose] def encodeMultiAdditiveView {d q n Q : ℕ} (C : Finset (Fin n))
    (v : MultiAdditiveView d q Q C) : List Bool :=
  encProd (encList encNat) (encList (encList encNat))
    (encCoalitionResidues C v.1,
      List.ofFn fun k : Fin Q => encCoalitionResidues (Finset.univ \ C) (v.2 k))

/-- `encodeMultiAdditiveView C` is injective whenever `q ≠ 0`. -/
theorem encodeMultiAdditiveView_injective {d q n Q : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (encodeMultiAdditiveView (d := d) (q := q) (Q := Q) C) := by
  intro v₁ v₂ h
  have hp := (encProd (encList encNat) (encList (encList encNat))).injective h
  refine Prod.ext (encCoalitionResidues_injective C (congrArg Prod.fst hp)) (funext fun k => ?_)
  exact encCoalitionResidues_injective (Finset.univ \ C)
    (congrFun (List.ofFn_injective (congrArg Prod.snd hp)) k)

/-- Encoded word ensemble for real single-ciphertext additive `n`-of-`n` threshold decryption. -/
@[expose] noncomputable def additiveRealEnsemble (d q n B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (ct : (κ : ℕ) → Ciphertext (d κ) (q κ)) (C : (κ : ℕ) → Finset (Fin (n κ))) (κ : ℕ) :
    PMF (List Bool) :=
  (additiveReal (scale κ) (B_sm κ) (s κ) (ct κ) (C κ)).map (encodeAdditiveView (C κ))

/-- Encoded word ensemble for simulated single-ciphertext additive `n`-of-`n` threshold
decryption. -/
@[expose] noncomputable def additiveSimEnsemble (d q n B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (ct : (κ : ℕ) → Ciphertext (d κ) (q κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) (κ : ℕ) :
    PMF (List Bool) :=
  (additiveSim (scale κ) (B_sm κ) (ct κ) (target_pub κ) (C κ) (hC κ)).map (encodeAdditiveView (C κ))

/-- Encoded word ensemble for real `Q`-ciphertext shared-key additive `n`-of-`n` threshold
decryption. -/
@[expose] noncomputable def multiAdditiveRealEnsemble (d q n Q B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (κ : ℕ) : PMF (List Bool) :=
  (multiAdditiveReal (scale κ) (B_sm κ) (s κ) (cts κ) (C κ)).map (encodeMultiAdditiveView (C κ))

/-- Encoded word ensemble for simulated `Q`-ciphertext shared-key additive `n`-of-`n` threshold
decryption. -/
@[expose] noncomputable def multiAdditiveSimEnsemble (d q n Q B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) (κ : ℕ) : PMF (List Bool) :=
  (multiAdditiveSim (scale κ) (B_sm κ) (cts κ) (targets κ) (C κ) (hC κ)).map
    (encodeMultiAdditiveView (C κ))

/-- Unconditional finite-control (`WithinDistinguisherControl`) simulation bound for
single-ciphertext additive threshold decryption word ensembles. -/
theorem additive_controlWithin (d q n B_e B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (ct : (κ : ℕ) → Ciphertext (d κ) (q κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ, (ct κ).phase (s κ) = target_pub κ + castPoly (scale κ • e κ))
    (he : ∀ κ, ∀ k : Fin (d κ), |(e κ).coeffs k| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) :
    Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (additiveRealEnsemble d q n B_sm scale s ct C κ) (W κ))
      (fun W κ => distinguishingGame
        (additiveSimEnsemble d q n B_sm scale ct target_pub C hC κ) (W κ))
      WithinDistinguisherControl (fun κ _ => smudgingError (d κ) (B_e κ) (B_sm κ)) := by
  intro κ _ W _
  exact Game.advantage_bind_le_of_closeTo
    ((additive_closeTo (scale κ) (s κ) (ct κ) (target_pub κ) (e κ) (hphase κ) (he κ)
      (C κ) (hC κ)).map (encodeAdditiveView (C κ))) _

/-- Asymptotic recovery: negligible smudging error yields `ComputationallyIndistinguishable`
between real and simulated additive threshold decryption transcripts. -/
theorem additive_indistinguishable_of_negligible_smudging (d q n B_e B_sm : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (ct : (κ : ℕ) → Ciphertext (d κ) (q κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ, (ct κ).phase (s κ) = target_pub κ + castPoly (scale κ • e κ))
    (he : ∀ κ, ∀ k : Fin (d κ), |(e κ).coeffs k| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hneg : Negligible fun κ => smudgingError (d κ) (B_e κ) (B_sm κ)) :
    ComputationallyIndistinguishable
      (additiveRealEnsemble d q n B_sm scale s ct C)
      (additiveSimEnsemble d q n B_sm scale ct target_pub C hC) :=
  indistinguishable_of_controlWithin
    (additive_controlWithin d q n B_e B_sm scale s ct target_pub e hphase he C hC)
    (fun _ _ => hneg)

/-- Unconditional finite-control (`WithinDistinguisherControl`) simulation bound for
`Q`-ciphertext shared-key additive threshold decryption word ensembles. -/
theorem multiAdditive_controlWithin (d q n Q B_e B_sm : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (errs : (κ : ℕ) → Fin (Q κ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ (k : Fin (Q κ)),
      (cts κ k).phase (s κ) = targets κ k + castPoly (scale κ • errs κ k))
    (he : ∀ κ (k : Fin (Q κ)) (j : Fin (d κ)), |(errs κ k).coeffs j| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) :
    Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (multiAdditiveRealEnsemble d q n Q B_sm scale s cts C κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble d q n Q B_sm scale cts targets C hC κ) (W κ))
      WithinDistinguisherControl
      (fun κ _ => (Q κ : ℝ≥0) * smudgingError (d κ) (B_e κ) (B_sm κ)) := by
  intro κ _ W _
  exact Game.advantage_bind_le_of_closeTo
    ((multiAdditive_closeTo (scale κ) (s κ) (cts κ) (targets κ) (errs κ) (hphase κ) (he κ)
      (C κ) (hC κ)).map (encodeMultiAdditiveView (C κ))) _

/-- Asymptotic recovery for `Q`-ciphertext shared-key additive threshold decryption: polynomially
bounded query count `Q` and negligible smudging error yield `ComputationallyIndistinguishable`. -/
theorem multiAdditive_indistinguishable_of_negligible_smudging (d q n Q B_e B_sm : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (cts : (κ : ℕ) → Fin (Q κ) → Ciphertext (d κ) (q κ))
    (targets : (κ : ℕ) → Fin (Q κ) → Negacyclic (ZMod (q κ)) (d κ))
    (errs : (κ : ℕ) → Fin (Q κ) → Negacyclic ℤ (d κ))
    (hphase : ∀ κ (k : Fin (Q κ)),
      (cts κ k).phase (s κ) = targets κ k + castPoly (scale κ • errs κ k))
    (he : ∀ κ (k : Fin (Q κ)) (j : Fin (d κ)), |(errs κ k).coeffs j| ≤ (B_e κ : ℤ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    (hQ : PolynomiallyBounded Q)
    (hneg : Negligible fun κ => smudgingError (d κ) (B_e κ) (B_sm κ)) :
    ComputationallyIndistinguishable
      (multiAdditiveRealEnsemble d q n Q B_sm scale s cts C)
      (multiAdditiveSimEnsemble d q n Q B_sm scale cts targets C hC) :=
  indistinguishable_of_controlWithin
    (multiAdditive_controlWithin d q n Q B_e B_sm scale s cts targets errs hphase he C hC)
    (fun _ _ => by negligible)

/-! #### Corrupt-Share Ciphertext Confidentiality: Exact Independence & Finite-Control MLWE -/

/-- Joint distribution of additive `n`-of-`n` corrupt shares `(s_i)_{i ∈ C}` paired with a rank-1
RLWE ciphertext encrypting modular plaintext `m_q` under secret `s`. -/
@[expose] noncomputable def corruptShareCtLaw {d q n : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset (Fin n)) :
    PMF (((i : C) → Negacyclic (ZMod q) d) × Ciphertext d q) := do
  let s ← secretLaw
  let shares ← ProbComp.eval (ProbComp.sampleAdditiveShares n s)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return (fun i : C => shares i.val, ⟨a, a * s + e + m_q⟩)

/-- Joint distribution of replicated-SS corrupt shares `(share_i)_{i ∈ C}` paired with a rank-1
RLWE ciphertext encrypting modular plaintext `m_q` under secret `s`. -/
@[expose] noncomputable def replicatedCorruptShareCtLaw {Party : Type} [Fintype Party]
    [DecidableEq Party] {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset Party) :
    PMF (((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) × Ciphertext d q) := do
  let s ← secretLaw
  let r ← PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val,
    ⟨a, a * s + e + m_q⟩)

/-- Exact statistical independence of proper additive corrupt shares from the RLWE ciphertext:
for `C ≠ Finset.univ`, `corruptShareCtLaw` factors as uniform corrupt shares times `shiftCtLaw`. -/
theorem corruptShareCtLaw_eq_prod {d q n : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    corruptShareCtLaw secretLaw errorLaw m_q C =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (shiftCtLaw secretLaw errorLaw m_q).map (s_C, ·) := by
  have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
  unfold corruptShareCtLaw shiftCtLaw
  have hsub (s : Negacyclic (ZMod q) d) :
      ((ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure
            (fun i : C => shares i.val, (⟨a, a * s + e + m_q⟩ : Ciphertext d q))) =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure (s_C, (⟨a, a * s + e + m_q⟩ : Ciphertext d q)) := by
    rw [← ProbComp.eval_restrict_sampleAdditiveShares C hC s, PMF.bind_map]
    rfl
  simp only [pmf_norm]
  simp_rw [hsub]
  pmf_swap

/-- Exact statistical independence of unauthorized replicated-SS corrupt shares from the RLWE
ciphertext: for `¬ A.authorized C`, `replicatedCorruptShareCtLaw` factors as the secret-independent
corrupt-view law times `shiftCtLaw`. -/
theorem replicatedCorruptShareCtLaw_eq_prod {Party : Type} [Fintype Party] [DecidableEq Party]
    {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedCorruptShareCtLaw A hempty secretLaw errorLaw m_q C =
      ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
          (replicateView A C)).bind fun s_C =>
        (shiftCtLaw secretLaw errorLaw m_q).map (s_C, ·) := by
  unfold replicatedCorruptShareCtLaw shiftCtLaw
  have hsub (s : Negacyclic (ZMod q) d) :
      ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure
            (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val,
              (⟨a, a * s + e + m_q⟩ : Ciphertext d q))) =
      ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
          (replicateView A C)).bind fun s_C =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
          errorLaw.bind fun e => PMF.pure (s_C, (⟨a, a * s + e + m_q⟩ : Ciphertext d q)) := by
    have hdist :
        (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).map
            (fun r (i : C) =>
              (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val) =
          (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
            (replicateView A C) :=
      replicatedUniform_viewDist_eq A (Negacyclic (ZMod q) d) hempty hC s
    have hbind :
        ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errorLaw.bind fun e => PMF.pure
              (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s
                i.val, (⟨a, a * s + e + m_q⟩ : Ciphertext d q))) =
        ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).map
            (fun r (i : C) =>
              (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val)).bind
          fun s_C => (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
            errorLaw.bind fun e => PMF.pure (s_C, (⟨a, a * s + e + m_q⟩ : Ciphertext d q)) := by
      simp only [PMF.bind_map, Function.comp_def]
    rw [hbind, hdist, PMF.bind_map]
  simp only [pmf_norm]
  simp_rw [hsub]
  pmf_swap

/-- Single-parameter concrete advantage bound for additive threshold ciphertext confidentiality
against any proper corrupt coalition `C ≠ Finset.univ`, reducing to two rank-1 `ModuleLWE` calls. -/
theorem corruptShareCt_oneTime_advantage_le {d q n : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q))
    (m₀ m₁ : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (D : (((i : C) → Negacyclic (ZMod q) d) × Ciphertext d q) → ProbComp Bool) :
    let D_red : Ciphertext d q → ProbComp Bool := fun ct => do
      let s_C ← ProbComp.uniform ((i : C) → Negacyclic (ZMod q) d)
      D (s_C, ct)
    Game.advantage
        ((corruptShareCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀ C).bind fun p =>
          ProbComp.eval (D p))
        ((corruptShareCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁ C).bind fun p =>
          ProbComp.eval (D p)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D_red (shiftCt m₀ (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D_red (shiftCt m₁ (pairToCtEquiv d q (A, b)))) := by
  intro D_red
  have hlaw (m_q : Negacyclic (ZMod q) d) :
      (corruptShareCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m_q C).bind
          (fun p => ProbComp.eval (D p)) =
        (shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m_q).bind
          (fun ct => ProbComp.eval (D_red ct)) := by
    rw [corruptShareCtLaw_eq_prod _ _ m_q C hC]
    simp only [D_red, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  rw [hlaw m₀, hlaw m₁]
  exact shiftCt_oneTime_advantage_le secretLaw errorLaw m₀ m₁ D_red

/-- Single-parameter concrete advantage bound for replicated-SS threshold ciphertext confidentiality
against any unauthorized coalition `¬ A.authorized C`, reducing to two rank-1 `ModuleLWE` calls. -/
theorem replicatedCorruptShareCt_oneTime_advantage_le {Party : Type} [Fintype Party]
    [DecidableEq Party] {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q))
    (m₀ m₁ : Negacyclic (ZMod q) d) (C : Finset Party) (hC : ¬ A.authorized C)
    (D : (((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) × Ciphertext d q) →
      ProbComp Bool) :
    let D_red : Ciphertext d q → ProbComp Bool := fun ct => do
      let vis ← ProbComp.uniform ((T : visibleShares A C) → Negacyclic (ZMod q) d)
      D (replicateView A C vis, ct)
    Game.advantage
        ((replicatedCorruptShareCtLaw A hempty (polyLaw secretLaw) (polyLaw errorLaw) m₀ C).bind
          fun p => ProbComp.eval (D p))
        ((replicatedCorruptShareCtLaw A hempty (polyLaw secretLaw) (polyLaw errorLaw) m₁ C).bind
          fun p => ProbComp.eval (D p)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A_mat b =>
        D_red (shiftCt m₀ (pairToCtEquiv d q (A_mat, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A_mat b =>
        D_red (shiftCt m₁ (pairToCtEquiv d q (A_mat, b)))) := by
  intro D_red
  have hlaw (m_q : Negacyclic (ZMod q) d) :
      (replicatedCorruptShareCtLaw A hempty (polyLaw secretLaw) (polyLaw errorLaw) m_q C).bind
          (fun p => ProbComp.eval (D p)) =
        (shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m_q).bind
          (fun ct => ProbComp.eval (D_red ct)) := by
    rw [replicatedCorruptShareCtLaw_eq_prod A hempty _ _ m_q C hC]
    simp only [D_red, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  rw [hlaw m₀, hlaw m₁]
  exact shiftCt_oneTime_advantage_le secretLaw errorLaw m₀ m₁ D_red

/-- Canonical word encoding of `(corruptShares, ct)` pairing `encCoalitionResidues C s_C` with
`encodeCiphertext ct`. -/
@[expose] def encodeCorruptShareAndCt {d q n : ℕ} (C : Finset (Fin n))
    (s_C : (i : C) → Negacyclic (ZMod q) d) (ct : Ciphertext d q) : List Bool :=
  encProd (encList encNat) encBits (encCoalitionResidues C s_C, encodeCiphertext ct)

/-- `encodeCorruptShareAndCt C` is injective whenever `q ≠ 0`. -/
theorem encodeCorruptShareAndCt_injective {d q n : ℕ} [NeZero q] (C : Finset (Fin n)) :
    Function.Injective (fun p : ((i : C) → Negacyclic (ZMod q) d) × Ciphertext d q =>
      encodeCorruptShareAndCt C p.1 p.2) := by
  intro ⟨s₁, ct₁⟩ ⟨s₂, ct₂⟩ h
  have hp := (encProd (encList encNat) encBits).injective h
  have hs := encCoalitionResidues_injective C (congrArg Prod.fst hp)
  have hct : encodeCiphertext ct₁ = encodeCiphertext ct₂ := congrArg Prod.snd hp
  have hpair := ModuleLWE.encodeSample_injective hct
  exact Prod.ext hs ((pairToCtEquiv d q).symm.injective hpair)

/-- Encoded word ensemble of additive corrupt shares paired with an RLWE encryption of `m_q`. -/
@[expose] noncomputable def corruptShareCtEnsemble (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m_q : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (C : (κ : ℕ) → Finset (Fin (n κ))) (κ : ℕ) : PMF (List Bool) :=
  (corruptShareCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m_q κ) (C κ)).map fun p =>
    encodeCorruptShareAndCt (C κ) p.1 p.2

/-- Finite-precision PPT residue-list sampler drawing `count` independent residues modulo `q` via
`ProbComp.sampleModNat (q.size + prec) q`. -/
@[expose] noncomputable def sampleApproxResidues (count q prec : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate count (ProbComp.sampleModNat (q.size + prec) q)

/-- `sampleApproxResidues` is uniformly strict PPT whenever `count`, `prec` (in unary) and `q`
(in binary) are polynomial-time computable. -/
theorem isPPTOn_sampleApproxResidues {count q prec : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn encUnary (encList encNat)
      (fun κ => sampleApproxResidues (count κ) (q κ) (prec κ)) := by
  have hqsize : ComputableInPolyTime (fun κ => (q κ).size) encUnary encUnary := by
    simpa only [Function.comp_def, Encoding.encNat_apply, Nat.size_eq_bits_len] using
      ComputableInPolyTime.length_bits.comp hq.encoding_comp
  have hwidth : ComputableInPolyTime (fun κ => (q κ).size + prec κ) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (hqsize.prod hprec)
  exact (isPPTOn_sampleModNat hwidth hq).replicate hcount

/-- Statistical distance between `count` exact uniform `ZMod q` residues and
`sampleApproxResidues count q prec` is at most `count * (1 / 2) ^ prec`. -/
theorem closeTo_uniformResidues_sampleApprox (count q prec : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (Fin count → ZMod q)).map fun v => List.ofFn fun i => (v i).val)
      (ProbComp.eval (sampleApproxResidues count q prec))
      (((count : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  have hcoord : CloseTo ((PMF.uniformOfFintype (ZMod q)).map ZMod.val)
      (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)) ((1 : ℝ≥0∞) / 2 ^ prec) := by
    have hcast : (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map
        (fun r : ℕ => (r : ZMod q).val) =
        ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q) := by
      rw [← ProbComp.eval_map]
      congr 1
      simp only [ProbComp.sampleModNat, Functor.map_map, ZMod.val_natCast, Nat.mod_mod]
    simpa only [PMF.map_comp, Function.comp_def, hcast] using
      (closeTo_uniform_sampleModNat_residue q prec).map ZMod.val
  have h1 := CloseTo.piFin (k := count) fun _ => hcoord
  have hunif : (PMF.piFin fun _ : Fin count => (PMF.uniformOfFintype (ZMod q)).map ZMod.val) =
      (PMF.uniformOfFintype (Fin count → ZMod q)).map fun v i => (v i).val := by
    rw [← ProbComp.eval_uniform (ZMod q)]
    simp_rw [← ProbComp.eval_map]
    rw [← ProbComp.eval_pi_eq_piFin, ProbComp.eval_pi_map,
      ProbComp.eval_pi_uniform (m := count) (α := fun _ => ZMod q)]
  rw [hunif, ← ProbComp.eval_pi_eq_piFin, ← OracleComp.replicateFin_eq_pi] at h1
  have h2 := h1.map (List.ofFn : (Fin count → ℕ) → List ℕ)
  rw [PMF.map_comp, ← ProbComp.eval_map, OracleComp.map_ofFn_replicateFin] at h2
  refine h2.mono (le_of_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat, one_div, one_div,
    ENNReal.inv_pow]

/-- Word-level `Distinguisher` reduction sampling approximate corrupt-share residues via
`sampleApproxResidues`, shifting the RLWE sample word by `mCoeffs κ`, and invoking `W κ`. -/
@[expose] noncomputable def corruptShareShiftDistinguisher (count q prec : ℕ → ℕ)
    (mCoeffs : ℕ → List ℕ) (W : Distinguisher) : Distinguisher :=
  fun κ sampleWord => do
    let res ← sampleApproxResidues (count κ) (q κ) (prec κ)
    W κ (encProd (encList encNat) encBits (res, shiftWord (q κ) (mCoeffs κ) sampleWord))

/-- Explicit finite-control overhead transfer for `corruptShareShiftDistinguisher`: fixed
`(kGlue, sGlue, c, d)` independent of `B`, `W`, and `κ` lift `WithinDistinguisherControl κ B W`
via `ControlTime.exists_withinControlProfile_samplePrepare`. -/
theorem exists_withinDistinguisherControl_corruptShareShift {count q prec : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (κ : ℕ) (B : ControlTime.ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ
          (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)
          (corruptShareShiftDistinguisher count q prec mCoeffs W) := by
  have hs : IsPPTOn (encProd encUnary encBits) (encList encNat)
      (fun x => sampleApproxResidues (count x.1) (q x.1) (prec x.1)) :=
    (isPPTOn_sampleApproxResidues hcount hq hprec).preprocess (by polytime)
  have hsh := computableInPolyTime_shiftWord hq hm
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ =>
        (p.1.1, encProd (encList encNat) encBits
          (p.2, shiftWord (q p.1.1) (mCoeffs p.1.1) p.1.2)))
      (encProd (encProd encUnary encBits) (encList encNat)) (encProd encUnary encBits) := by
    polytime
  obtain ⟨k, s, c, d, hc, hd, hwrap⟩ :=
    ControlTime.exists_withinControlProfile_samplePrepare hs hprep
  exact ⟨k, s, c, d, hc, hd, fun κ B W hW => hwrap κ B (fun x => W x.1 x.2) hW⟩

private theorem corruptShareCt_real_vs_uniform_hop {d q n prec : ℕ} [NeZero q]
    (secret error : PMF (Fin 1 → Fin d → ZMod q))
    (m_q : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (W : List Bool → ProbComp Bool) :
    let Pair := Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)
    let approxView : PMF (List Bool) :=
      (ProbComp.eval (sampleApproxResidues (C.card * d) q prec)).bind fun res =>
        (PMF.uniformOfFintype Pair).map fun p =>
          encProd (encList encNat) encBits (res, ModuleLWE.encodeSample p)
    let W_red : List Bool → ProbComp Bool := fun sampleWord => do
      let res ← sampleApproxResidues (C.card * d) q prec
      W (encProd (encList encNat) encBits (res, shiftWord q (coeffResidues m_q) sampleWord))
    Game.advantage
        (distinguishingGame
          ((corruptShareCtLaw (polyLaw secret) (polyLaw error) m_q C).map fun p =>
            encodeCorruptShareAndCt C p.1 p.2) W)
        (distinguishingGame approxView W) ≤
      Game.advantage
        (distinguishingGame ((ModuleLWE.sampleLaw secret error).map ModuleLWE.encodeSample) W_red)
        (distinguishingGame ((PMF.uniformOfFintype Pair).map ModuleLWE.encodeSample) W_red) +
      ((C.card * d : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec := by
  intro Pair approxView W_red
  let approxReal : PMF (List Bool) :=
    (ProbComp.eval (sampleApproxResidues (C.card * d) q prec)).bind fun res =>
      (shiftCtLaw (polyLaw secret) (polyLaw error) m_q).map fun ct =>
        encProd (encList encNat) encBits (res, encodeCiphertext ct)
  have hreal_eq :
      (corruptShareCtLaw (polyLaw secret) (polyLaw error) m_q C).map
          (fun p => encodeCorruptShareAndCt C p.1 p.2) =
        ((PMF.uniformOfFintype (Fin (C.card * d) → ZMod q)).map fun v =>
          List.ofFn fun i => (v i).val).bind fun res =>
            (shiftCtLaw (polyLaw secret) (polyLaw error) m_q).map fun ct =>
              encProd (encList encNat) encBits (res, encodeCiphertext ct) := by
    rw [corruptShareCtLaw_eq_prod _ _ m_q C hC, PMF.map_bind]
    relabel_uniform (coalitionSharesEquiv C) with v
  have hhop1 : Game.advantage
      (distinguishingGame
        ((corruptShareCtLaw (polyLaw secret) (polyLaw error) m_q C).map fun p =>
          encodeCorruptShareAndCt C p.1 p.2) W)
      (distinguishingGame approxReal W) ≤
      ((C.card * d : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec := by
    rw [hreal_eq]
    exact Game.advantage_bind_le_of_closeTo
      ((closeTo_uniformResidues_sampleApprox (C.card * d) q prec).bind_left _) _
  have hreal_red : distinguishingGame approxReal W =
      distinguishingGame ((ModuleLWE.sampleLaw secret error).map ModuleLWE.encodeSample) W_red := by
    unfold distinguishingGame Game.withSetup approxReal W_red
    rw [shiftCtLaw_eq_moduleLWE_map]
    simp only [pmf_norm, PMF.bind_map, Function.comp_def]
    pmf_swap
    rw [shiftWord_encodeSample m_q _]
    rfl
  have hunif_red : distinguishingGame approxView W =
      distinguishingGame ((PMF.uniformOfFintype Pair).map ModuleLWE.encodeSample) W_red := by
    unfold distinguishingGame Game.withSetup approxView W_red
    conv_lhs =>
      arg 1; arg 2; ext res
      rw [← uniform_map_shiftSample m_q]
    simp only [pmf_norm, PMF.bind_map, Function.comp_def]
    pmf_swap
    rw [shiftWord_encodeSample m_q _]
  have hhop2 : Game.advantage (distinguishingGame approxReal W) (distinguishingGame approxView W) ≤
      Game.advantage
        (distinguishingGame ((ModuleLWE.sampleLaw secret error).map ModuleLWE.encodeSample) W_red)
        (distinguishingGame ((PMF.uniformOfFintype Pair).map ModuleLWE.encodeSample) W_red) := by
    rw [hreal_red, hunif_red]
  rw [add_comm]
  game_trans [distinguishingGame approxReal W] using [hhop1, hhop2]

/-- **Concrete finite-control `(t, ε)` threshold confidentiality transfer from rank-1 `ModuleLWE`**:
for any proper corrupt coalition family `C κ ≠ Finset.univ`, finite-control `ModuleLWE` hardness
`ε` (with ZERO constructed-reduction premises) implies concrete `WithinDistinguisherControl`
indistinguishability of `(corruptShares, ct(m₀))` vs `(corruptShares, ct(m₁))` with explicit
`ControlTime.samplePrepareControlProfile` overhead and `sampleModNat` key-precision error
`2 * ((C κ).card * d κ) * (1 / 2) ^ prec κ`. -/
theorem corruptShareCt_controlWithin_of_moduleLWE (d q n prec : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)}
    {C : (κ : ℕ) → Finset (Fin (n κ))} (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (m₁ κ)) encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (corruptShareCtEnsemble d q n secret error m₀ C κ) (W κ))
        (fun W κ => distinguishingGame (corruptShareCtEnsemble d q n secret error m₁ C κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
          ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
          2 * (((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hctrl₀⟩ :=
    exists_withinDistinguisherControl_corruptShareShift hcount hq hprec hm₀
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hctrl₁⟩ :=
    exists_withinDistinguisherControl_corruptShareShift hcount hq hprec hm₁
  let kGlue := max k₀ k₁
  let sGlue := max s₀ s₁
  let c := max c₀ c₁
  let dGlue := max d₀ d₁
  refine ⟨kGlue, sGlue, c, dGlue, le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _),
    fun κ B W hW => ?_⟩
  have hmono (k' s' c' d' : ℕ) (hk : k' ≤ kGlue) (hs : s' ≤ sGlue) (hc : c' ≤ c) (hd : d' ≤ dGlue)
      {W' : Distinguisher}
      (h : WithinDistinguisherControl κ
        (ControlTime.samplePrepareControlProfile k' s' c' d' B) W') :
      WithinDistinguisherControl κ
        (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) W' := by
    refine h.mono (Nat.add_le_add_left hk _) (Nat.add_le_add_left hs _) fun x => ?_
    dsimp only [ControlTime.samplePrepareControlProfile, ControlTime.samplePrepareSteps]
    refine ControlTime.seqTime_le (fun m => Nat.mul_le_mul_left 2
        (ControlTime.gluePoly_mono hc hd le_rfl))
      (fun m => by
        have hg := ControlTime.gluePoly_mono hc hd (le_refl m)
        have he := ControlTime.stepEnvelope_mono B.profile hg
        simp only [ControlTime.prepareSteps]
        omega)
      (ControlTime.prepareSteps_mono c dGlue B.profile) _
  have hB₀ := hLWE κ _ _ (hmono k₀ s₀ c₀ d₀ (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (hctrl₀ κ B W hW))
  have hB₁ := hLWE κ _ _ (hmono k₁ s₁ c₁ d₁ (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (hctrl₁ κ B W hW))
  have h0 := (corruptShareCt_real_vs_uniform_hop (prec := prec κ) (secret κ) (error κ) (m₀ κ)
    (C κ) (hC κ) (W κ)).trans (add_le_add hB₀ le_rfl)
  have h1 := (corruptShareCt_real_vs_uniform_hop (prec := prec κ) (secret κ) (error κ) (m₁ κ)
    (C κ) (hC κ) (W κ)).trans (add_le_add hB₁ le_rfl)
  have htri : Game.advantage
      (distinguishingGame (corruptShareCtEnsemble d q n secret error m₀ C κ) (W κ))
      (distinguishingGame (corruptShareCtEnsemble d q n secret error m₁ C κ) (W κ)) ≤
      (ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
        (((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) +
      (ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
        (((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) := by
    unfold corruptShareCtEnsemble
    game_trans using [h0, h1]
  exact htri.trans_eq (by ring)

/-- Asymptotic recovery: negligible finite-control rank-1 `ModuleLWE` bounds and negligible
`sampleModNat` precision error imply `ComputationallyIndistinguishable` for `(corruptShares, ct)`
under any proper corrupt coalition `C κ ≠ Finset.univ`. -/
theorem corruptShareCt_indistinguishable_of_controlWithin (d q n prec : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)}
    {C : (κ : ℕ) → Finset (Fin (n κ))} (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (m₁ κ)) encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B)
    (hnegPrec : Negligible fun κ =>
      (((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) :
    ComputationallyIndistinguishable
      (corruptShareCtEnsemble d q n secret error m₀ C)
      (corruptShareCtEnsemble d q n secret error m₁ C) := by
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hconc⟩ :=
    corruptShareCt_controlWithin_of_moduleLWE d q n prec hC hcount hq hprec hm₀ hm₁ hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hB' : PolynomiallyBounded
      (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B).profile :=
    ControlTime.polynomiallyBounded_samplePrepareSteps hB
  have h1 := hnegLWE (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) hB'
  have h2 : Negligible fun κ =>
      2 * ((((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) := by negligible
  have h3 : Negligible fun κ =>
      ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
        ε κ (ControlTime.samplePrepareControlProfile kGlue sGlue c dGlue B) +
        2 * ((((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) := by negligible
  simpa only [mul_assoc] using h3

/-- Threshold BFV specialization of `corruptShareCt_indistinguishable_of_controlWithin` for two
plaintext families `m₀, m₁ : Negacyclic (ZMod (t κ)) (d κ)`. -/
theorem bfvCorruptShareCt_indistinguishable_of_controlWithin (d t q n prec : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)}
    {C : (κ : ℕ) → Finset (Fin (n κ))} (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ)
        ((BFV.delta (q κ) (t κ) : ℤ) • BFV.plainLift (m₀ κ)))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ)
        ((BFV.delta (q κ) (t κ) : ℤ) • BFV.plainLift (m₁ κ)))) encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B)
    (hnegPrec : Negligible fun κ =>
      (((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) :
    ComputationallyIndistinguishable
      (corruptShareCtEnsemble d q n secret error
        (fun κ => castPoly ((BFV.delta (q κ) (t κ) : ℤ) • BFV.plainLift (m₀ κ))) C)
      (corruptShareCtEnsemble d q n secret error
        (fun κ => castPoly ((BFV.delta (q κ) (t κ) : ℤ) • BFV.plainLift (m₁ κ))) C) :=
  corruptShareCt_indistinguishable_of_controlWithin d q n prec hC hcount hq hprec hm₀ hm₁ hLWE
    hnegLWE hnegPrec

/-- Threshold BGV specialization of `corruptShareCt_indistinguishable_of_controlWithin` for two
plaintext families `m₀, m₁ : Negacyclic (ZMod (t κ)) (d κ)`. -/
theorem bgvCorruptShareCt_indistinguishable_of_controlWithin (d t q n prec : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)}
    {C : (κ : ℕ) → Finset (Fin (n κ))} (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hcount : ComputableInPolyTime (fun κ => (C κ).card * d κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      WithinDistinguisherControl ε)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B)
    (hnegPrec : Negligible fun κ =>
      (((C κ).card * d κ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ prec κ) :
    ComputationallyIndistinguishable
      (corruptShareCtEnsemble d q n secret error
        (fun κ => castPoly (centerLiftPoly (m₀ κ))) C)
      (corruptShareCtEnsemble d q n secret error
        (fun κ => castPoly (centerLiftPoly (m₁ κ))) C) :=
  corruptShareCt_indistinguishable_of_controlWithin d q n prec hC hcount hq hprec hm₀ hm₁ hLWE
    hnegLWE hnegPrec


/-! ### Section 4: Concrete PPT Break Witnesses (`advantage = 1`) -/

/-- Concrete word-level PPT distinguisher for the zero-smudging break on `encodeMultiAdditiveView`:
decodes `(corrupt, honestRows)` and returns `true` iff every residue in the first honest
partial-decryption row is `0`. -/
@[expose] def zeroSmudgingWordDistinguisher : Distinguisher :=
  fun _ word =>
    let pair := (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.list (Decoder.list Decoder.nat))).decode word
    pure ((pair.2.getD 0 []).all fun x => decide (x = 0))

/-- `zeroSmudgingWordDistinguisher` is uniform strict PPT. -/
theorem isPPT_zeroSmudgingWordDistinguisher : IsPPT encBool zeroSmudgingWordDistinguisher := by
  have hdec := (Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
  have hrow : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (((Decoder.pair (Decoder.list Decoder.nat)
          (Decoder.list (Decoder.list Decoder.nat))).decode p.2).2).getD 0 [])
      (encProd encUnary encBits) (encList encNat) := by
    polytime
  have htest : ComputableInPolyTime (fun p : Unit × ℕ => decide (p.2 = 0))
      (encProd encUnit encNat) encBool := by
    polytime
  have hdet : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((((Decoder.pair (Decoder.list Decoder.nat)
          (Decoder.list (Decoder.list Decoder.nat))).decode p.2).2).getD 0 []).all
            fun x => decide (x = 0))
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.allWith htest (ComputableInPolyTime.const ()) hrow
  exact hdet.isPPTOn

/-- `zeroSmudgingWordDistinguisher` satisfies `WithinDistinguisherControl` for a polynomially
bounded `ControlProfile`. -/
theorem exists_withinDistinguisherControl_zeroSmudgingWordDistinguisher :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B zeroSmudgingWordDistinguisher :=
  ControlTime.exists_withinControlProfile_of_isPPTOn isPPT_zeroSmudgingWordDistinguisher

/-- Exact `Game.advantage = 1` of `zeroSmudgingWordDistinguisher` at `Q = 1, B_sm = 0`,
`ct = ⟨0, target_pub + castPoly (scale • e)⟩` whenever `castPoly (scale • e) ≠ 0`, for ANY
party count `n κ`, ANY proper corrupt coalition `C κ ≠ Finset.univ`, and ANY secret `s κ`. -/
theorem advantage_zeroSmudgingWordDistinguisher_eq_one (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hne : ∀ κ, castPoly (q := q κ) (scale κ • e κ) ≠ 0)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) (κ : ℕ) :
    let cts : (j : ℕ) → Fin 1 → Ciphertext (d j) (q j) :=
      fun j _ => ⟨0, target_pub j + castPoly (scale j • e j)⟩
    Game.advantage
        (distinguishingGame
          (multiAdditiveRealEnsemble d q n (fun _ => 1) (fun _ => 0) scale s cts C κ)
          (zeroSmudgingWordDistinguisher κ))
        (distinguishingGame
          (multiAdditiveSimEnsemble d q n (fun _ => 1) (fun _ => 0) scale cts
            (fun j _ => target_pub j) C hC κ)
          (zeroSmudgingWordDistinguisher κ)) = 1 := by
  intro cts
  let pred : MultiAdditiveView (d κ) (q κ) 1 (C κ) → Bool := fun v =>
    decide (∀ i : ↥(Finset.univ \ C κ), ∀ k : Fin (d κ), (v.2 0 i).coeffs k = 0)
  have hdist (D : PMF (MultiAdditiveView (d κ) (q κ) 1 (C κ))) :
      distinguishingGame (D.map (encodeMultiAdditiveView (C κ)))
          (zeroSmudgingWordDistinguisher κ) =
        D.map pred := by
    unfold distinguishingGame Game.withSetup
    rw [PMF.bind_map]
    refine congrArg (D.bind ·) (funext fun v => ?_)
    simp only [zeroSmudgingWordDistinguisher, ProbComp.eval_pure, encodeMultiAdditiveView,
      Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one,
      ↓reduceDIte, Option.getD_some, Function.comp_apply]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    rw [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall i k
      have hmem : ((coalitionSharesEquiv (Finset.univ \ C κ) (v.2 0))
          ((coalitionResidueEquiv (Finset.univ \ C κ)).symm (i, k))).val ∈
          encCoalitionResidues (Finset.univ \ C κ) (v.2 0) :=
        List.mem_ofFn.mpr ⟨_, rfl⟩
      have h0 := decide_eq_true_eq.mp (hall _ hmem)
      simp only [coalitionSharesEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h0
      exact (ZMod.val_eq_zero _).mp h0
    · intro hall x hx
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hx
      simp [coalitionSharesEquiv, hall]
  obtain ⟨hreal, hsim⟩ := multiAdditive_zeroSmudging_firstRowAllZero_eq_pure
    (scale κ) (s κ) (target_pub κ) (e κ) (hne κ) (C κ) (hC κ)
  dsimp only [multiAdditiveRealEnsemble, multiAdditiveSimEnsemble]
  rw [hdist, hdist, hreal, hsim]
  simp [Game.advantage, Game.succProbability]

/-- Zero smudging (`B_sm = 0`) refutes asymptotic `ComputationallyIndistinguishable` for
`multiAdditiveRealEnsemble` vs `multiAdditiveSimEnsemble`. -/
theorem not_multiAdditive_indistinguishable_zeroSmudging (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hne : ∀ κ, castPoly (q := q κ) (scale κ • e κ) ≠ 0)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ) :
    let cts : (j : ℕ) → Fin 1 → Ciphertext (d j) (q j) :=
      fun j _ => ⟨0, target_pub j + castPoly (scale j • e j)⟩
    ¬ ComputationallyIndistinguishable
      (multiAdditiveRealEnsemble d q n (fun _ => 1) (fun _ => 0) scale s cts C)
      (multiAdditiveSimEnsemble d q n (fun _ => 1) (fun _ => 0) scale cts
        (fun j _ => target_pub j) C hC) := by
  intro cts hind
  have hneg := hind zeroSmudgingWordDistinguisher isPPT_zeroSmudgingWordDistinguisher
  refine not_negligible_const one_ne_zero (negligible_of_le hneg fun κ => ?_)
  rw [advantage_zeroSmudgingWordDistinguisher_eq_one d q n scale s target_pub e hne C hC κ]

/-- Zero smudging (`B_sm = 0`) refutes every `< 1` finite-control `WithinDistinguisherControl`
simulation bound on `multiAdditiveRealEnsemble` vs `multiAdditiveSimEnsemble`. -/
theorem not_multiAdditive_controlWithin_zeroSmudging (d q n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (scale : ℕ → ℤ) (s : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (target_pub : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (e : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hne : ∀ κ, castPoly (q := q κ) (scale κ • e κ) ≠ 0)
    (C : (κ : ℕ) → Finset (Fin (n κ))) (hC : ∀ κ, C κ ≠ Finset.univ)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    let cts : (j : ℕ) → Fin 1 → Ciphertext (d j) (q j) :=
      fun j _ => ⟨0, target_pub j + castPoly (scale j • e j)⟩
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (multiAdditiveRealEnsemble d q n (fun _ => 1) (fun _ => 0) scale s cts C κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble d q n (fun _ => 1) (fun _ => 0) scale cts
          (fun j _ => target_pub j) C hC κ) (W κ))
      WithinDistinguisherControl ε := by
  intro cts
  obtain ⟨B, hB, hctrl⟩ := exists_withinDistinguisherControl_zeroSmudgingWordDistinguisher
  obtain ⟨κ, hlt⟩ := hε B hB
  refine Game.IndistinguishableWithin.not_of_lt κ B zeroSmudgingWordDistinguisher (hctrl κ) ?_
  rw [advantage_zeroSmudgingWordDistinguisher_eq_one d q n scale s target_pub e hne C hC κ]
  exact hlt

/-! #### Full-Corruption and Authorized-Coalition Breaks (`advantage = 1`) -/

private theorem bfv_decrypt_shift_eq {d t q B_e : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)) (hmargin : bfvThresholdMarginOK t q 0 B_e 0) :
    BFV.decrypt t s
      ⟨a, a * s + castPoly e + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)⟩ = m := by
  have hph : (⟨a, a * s + castPoly e +
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)⟩ : Ciphertext d q).phase s =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e) := by
    simp only [Ciphertext.phase, map_add]
    ring
  have hq' : 2 * (t * B_e + (q % t) * (t - 1)) < q := by
    simpa only [bfvThresholdMarginOK, zero_mul, add_zero] using hmargin
  exact BFV.decrypt_correct_of_nat_bound s _ m e hph he hq'

/-- Typed full-corruption break (`C = Finset.univ`) for threshold BFV: holding all `n` additive
shares reconstructs `s = ∑ i, s_i` and distinguishes `m₀ ≠ m₁` with exact `Game.advantage = 1`. -/
theorem bfv_fullCorrupt_advantage_eq_one {d t q n B_e : ℕ} [NeZero t] [NeZero q] [NeZero n]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errLaw.support, ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hmargin : bfvThresholdMarginOK t q 0 B_e 0)
    {m₀ m₁ : Negacyclic (ZMod t) d} (hne : m₀ ≠ m₁) :
    let test : (((i : (Finset.univ : Finset (Fin n))) → Negacyclic (ZMod q) d) ×
        Ciphertext d q) → Bool := fun p =>
      decide (BFV.decrypt t (∑ i : (Finset.univ : Finset (Fin n)), p.1 i) p.2 = m₁)
    Game.advantage
        ((corruptShareCtLaw secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₀)) Finset.univ).map test)
        ((corruptShareCtLaw secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁)) Finset.univ).map test) = 1 := by
  intro test
  have heval (m : Negacyclic (ZMod t) d) :
      (corruptShareCtLaw secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) Finset.univ).map test =
        PMF.pure (decide (m = m₁)) := by
    unfold corruptShareCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hsum : ∑ i : (Finset.univ : Finset (Fin n)), shares i.val = s := by
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin n)) shares]
      exact ProbComp.sum_sampleAdditiveShares s hsh
    dsimp only [test]
    simp only [Finset.sum_coe_sort] at hsum ⊢
    rw [hsum, bfv_decrypt_shift_eq s a m e (herr e he) hmargin]
  rw [heval m₀, heval m₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Typed full-corruption break (`C = Finset.univ`) for threshold BGV: holding all `n` additive
shares reconstructs `s = ∑ i, s_i` and distinguishes `m₀ ≠ m₁` with exact `Game.advantage = 1`. -/
theorem bgv_fullCorrupt_advantage_eq_one {d t q n B_e : ℕ} [NeZero t] [NeZero q] [NeZero n]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errLaw.support, ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hmargin : bgvThresholdMarginOK t q 0 (t / 2 + t * B_e) 0)
    {m₀ m₁ : Negacyclic (ZMod t) d} (hne : m₀ ≠ m₁) :
    let test : (((i : (Finset.univ : Finset (Fin n))) → Negacyclic (ZMod q) d) ×
        Ciphertext d q) → Bool := fun p =>
      decide (BGV.decrypt t (∑ i : (Finset.univ : Finset (Fin n)), p.1 i) p.2 = m₁)
    Game.advantage
        ((corruptShareCtLaw secretLaw (errLaw.map fun e => castPoly (q := q) ((t : ℤ) • e))
          (castPoly (centerLiftPoly m₀)) Finset.univ).map test)
        ((corruptShareCtLaw secretLaw (errLaw.map fun e => castPoly (q := q) ((t : ℤ) • e))
          (castPoly (centerLiftPoly m₁)) Finset.univ).map test) = 1 := by
  intro test
  have heval (m : Negacyclic (ZMod t) d) :
      (corruptShareCtLaw secretLaw (errLaw.map fun e => castPoly (q := q) ((t : ℤ) • e))
          (castPoly (centerLiftPoly m)) Finset.univ).map test =
        PMF.pure (decide (m = m₁)) := by
    unfold corruptShareCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hsum : ∑ i : Fin n, shares i = s := ProbComp.sum_sampleAdditiveShares s hsh
    have hct : (⟨a, a * s + castPoly ((t : ℤ) • e) + castPoly (centerLiftPoly m)⟩ :
        Ciphertext d q) = BGV.encrypt t s a e m := by
      simp only [BGV.encrypt, BGV.encryptMod, BGV.castPoly_smul_nat]
    have hq' : 2 * (t / 2 + t * B_e) < q := by
      simpa only [bgvThresholdMarginOK, zero_mul, add_zero] using hmargin
    dsimp only [test]
    simp only [Finset.sum_coe_sort]
    rw [hsum, hct, BGV.decrypt_encrypt s a e m (herr e he) hq']
  rw [heval m₀, heval m₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Typed authorized-coalition break (`A.authorized C`) for general monotone access structures:
any authorized corrupt coalition reconstructs `s` via `replicatedEffectiveShare` and breaks BFV
ciphertext confidentiality with exact `Game.advantage = 1`. -/
theorem bfv_authorizedCorrupt_advantage_eq_one {Party : Type} [Fintype Party] [DecidableEq Party]
    {d t q B_e : ℕ} [NeZero t] [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (C : Finset Party) (hC : A.authorized C)
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF (Negacyclic ℤ d))
    (herr : ∀ e ∈ errLaw.support, ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hmargin : bfvThresholdMarginOK t q 0 B_e 0)
    {m₀ m₁ : Negacyclic (ZMod t) d} (hne : m₀ ≠ m₁) :
    let test : (((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) ×
        Ciphertext d q) → Bool := fun p =>
      decide (BFV.decrypt t (∑ i : C, replicatedEffectiveShare A C hC i.val (p.1 i)) p.2 = m₁)
    Game.advantage
        ((replicatedCorruptShareCtLaw A hempty secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₀)) C).map test)
        ((replicatedCorruptShareCtLaw A hempty secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁)) C).map test) = 1 := by
  intro test
  have heval (m : Negacyclic (ZMod t) d) :
      (replicatedCorruptShareCtLaw A hempty secretLaw (errLaw.map (castPoly (q := q)))
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) C).map test =
        PMF.pure (decide (m = m₁)) := by
    unfold replicatedCorruptShareCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he => ?_
    have hsum : ∑ i : C, replicatedEffectiveShare A C hC i.val
        ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val) = s := by
      rw [Finset.sum_coe_sort C (fun i => replicatedEffectiveShare A C hC i
        ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i))]
      exact sum_replicatedEffectiveShare A hempty C hC r s
    dsimp only [test]
    rw [hsum, bfv_decrypt_shift_eq s a m e (herr e he) hmargin]
  rw [heval m₀, heval m₁]
  simp [Game.advantage, Game.succProbability, hne]

/-- Concrete word-level PPT distinguisher for full corruption (`n = 1, d = 1, C = Finset.univ`) at
zero error: decodes the corrupt secret share `s`, mask `a`, and body `b`, and returns
`decide (b ≠ (a * s) % q κ)`. -/
@[expose] def fullCorruptWordDistinguisher (q : ℕ → ℕ) : Distinguisher :=
  fun κ word =>
    let outer := (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits).decode word
    let ctPair := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode outer.2
    let aRows := (Decoder.list (Decoder.list Decoder.nat)).decode ctPair.1
    let sVal := outer.1.getD 0 0
    let aVal := (aRows.getD 0 []).getD 0 0
    let bVal := ctPair.2.getD 0 0
    pure (decide (bVal ≠ (aVal * sVal) % q κ))

/-- `fullCorruptWordDistinguisher q` is uniform strict PPT whenever `q` is polynomial-time
computable in binary. -/
theorem isPPT_fullCorruptWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPT encBool (fullCorruptWordDistinguisher q) := by
  have hdec1 := (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits).computableInPolyTime
  have hdec2 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hdec3 := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have hdet : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let outer := (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits).decode p.2
        let ctPair := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode outer.2
        let aRows := (Decoder.list (Decoder.list Decoder.nat)).decode ctPair.1
        decide (ctPair.2.getD 0 0 ≠ ((aRows.getD 0 []).getD 0 0 * outer.1.getD 0 0) % q p.1))
      (encProd encUnary encBits) encBool := by
    polytime
  exact hdet.isPPTOn

/-- `fullCorruptWordDistinguisher q` satisfies `WithinDistinguisherControl` for a polynomially
bounded `ControlProfile`. -/
theorem exists_withinDistinguisherControl_fullCorruptWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B (fullCorruptWordDistinguisher q) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_fullCorruptWordDistinguisher hq)

private theorem encodeCiphertext_one_mask_body {q : ℕ} (ct : Ciphertext 1 q) :
    ((((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
          (encodeCiphertext ct)).1 |>
        (Decoder.list (Decoder.list Decoder.nat)).decode |>.getD 0 []).getD 0 0 =
      (ct.mask.coeffs 0).val) ∧
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (encodeCiphertext ct)).2.getD 0 0 = (ct.body.coeffs 0).val := by
  simp only [encodeCiphertext, ModuleLWE.encodeSample, ModuleSIS.encodeMatrix, SIS.encodeMatrix,
    Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one, mul_one,
    ↓reduceDIte, Option.getD_some]
  refine ⟨?_, ?_⟩
  · change (expandModuleMatrix ((pairToCtEquiv 1 q).symm ct).1
      (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0))).val = (ct.mask.coeffs 0).val
    rw [expandModuleMatrix_apply]
    simp [pairToCtEquiv, matPolyEquiv, rotMatrix]
  · change (flattenPolyVec ((pairToCtEquiv 1 q).symm ct).2
      (finProdFinEquiv (0, 0))).val = (ct.body.coeffs 0).val
    simp [flattenPolyVec, pairToCtEquiv]

/-- Exact `Game.advantage = 1` of `fullCorruptWordDistinguisher q` under full corruption
(`n = 1, d = 1, C = Finset.univ`) at zero error between `m₀ = 0` and any `m₁ ≠ 0`, for arbitrary
secret distributions `secret`. -/
theorem advantage_fullCorruptWordDistinguisher_eq_one (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q κ)))
    (m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1) (hm₁ : ∀ κ, m₁ κ ≠ 0) (κ : ℕ) :
    let zeroErr : (j : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q j)) := fun _ => PMF.pure 0
    Game.advantage
        (distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr (fun _ => 0)
            (fun _ => Finset.univ) κ)
          (fullCorruptWordDistinguisher q κ))
        (distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr m₁
            (fun _ => Finset.univ) κ)
          (fullCorruptWordDistinguisher q κ)) = 1 := by
  intro zeroErr
  have heval (m : Negacyclic (ZMod (q κ)) 1) :
      distinguishingGame
          ((corruptShareCtLaw (polyLaw (secret κ)) (polyLaw (zeroErr κ)) m
              (Finset.univ : Finset (Fin 1))).map
            fun p => encodeCorruptShareAndCt (Finset.univ : Finset (Fin 1)) p.1 p.2)
          (fullCorruptWordDistinguisher q κ) =
        PMF.pure (decide (m ≠ 0)) := by
    unfold distinguishingGame Game.withSetup corruptShareCtLaw polyLaw
    simp only [zeroErr, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    have hs0 : shares 0 = Negacyclic.ofCoeffs (s 0) := by
      simpa only [Fin.sum_univ_one] using
        ProbComp.sum_sampleAdditiveShares (Negacyclic.ofCoeffs (s 0)) hsh
    have hmul0 : (a * Negacyclic.ofCoeffs (s 0)).coeffs 0 = a.coeffs 0 * s 0 0 := by
      rw [Negacyclic.coeffs_mul, negacyclicMul]; simp [rotMatrix, Matrix.mulVec, dotProduct]
    have hsVal : (encCoalitionResidues (Finset.univ : Finset (Fin 1))
        (fun i => shares i.val)).getD 0 0 = (s 0 0).val := by
      have hs' : (fun i : ↥(Finset.univ : Finset (Fin 1)) => shares i.val) =
          fun _ => Negacyclic.ofCoeffs (s 0) := funext fun i => by rw [Fin.eq_zero i.val, hs0]
      have h1 : 0 < (Finset.univ : Finset (Fin 1)).card * 1 := by simp
      rw [hs']
      simp only [encCoalitionResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1,
        ↓reduceDIte, Option.getD_some, coalitionSharesEquiv, Equiv.coe_fn_mk]
      exact congrArg ZMod.val (congrArg (s 0) (Fin.eq_zero _))
    have hct := encodeCiphertext_one_mask_body
      (⟨a, a * Negacyclic.ofCoeffs (s 0) +
        { coeffs := (0 : Fin 1 → Fin 1 → ZMod (q κ)) 0 } + m⟩ : Ciphertext 1 (q κ))
    have hbody0 : (a * Negacyclic.ofCoeffs (s 0) +
        { coeffs := (0 : Fin 1 → Fin 1 → ZMod (q κ)) 0 } + m).coeffs 0 =
        a.coeffs 0 * s 0 0 + m.coeffs 0 := by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, hmul0, Pi.zero_apply, add_zero]
    simp only [fullCorruptWordDistinguisher, ProbComp.eval_pure, encodeCorruptShareAndCt,
      Decoder.decode_enc]
    rw [hsVal, hct.1, hct.2, hbody0, ← ZMod.val_mul]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [decide_eq_true_eq]
    refine ⟨fun hneq hm0 => hneq (by simp [hm0]), fun hmneq heq => hmneq ?_⟩
    ext i; rw [Fin.eq_zero i]
    have h0 : m.coeffs 0 = 0 := by linear_combination ZMod.val_injective (q κ) heq
    simpa using h0
  unfold corruptShareCtEnsemble
  rw [heval 0, heval (m₁ κ)]
  simp [Game.advantage, Game.succProbability, hm₁ κ]

/-- Full corruption (`C = Finset.univ`) refutes asymptotic `ComputationallyIndistinguishable` for
`(corruptShares, ct)`. -/
theorem not_corruptShareCt_indistinguishable_fullCorrupt (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q κ)))
    (m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1) (hm₁ : ∀ κ, m₁ κ ≠ 0) :
    let zeroErr : (j : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q j)) := fun _ => PMF.pure 0
    ¬ ComputationallyIndistinguishable
      (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr (fun _ => 0)
        (fun _ => Finset.univ))
      (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr m₁
        (fun _ => Finset.univ)) := by
  intro zeroErr hind
  have hneg := hind (fullCorruptWordDistinguisher q) (isPPT_fullCorruptWordDistinguisher hq)
  refine not_negligible_const one_ne_zero (negligible_of_le hneg fun κ => ?_)
  rw [advantage_fullCorruptWordDistinguisher_eq_one q secret m₁ hm₁ κ]

/-- Full corruption (`C = Finset.univ`) refutes every `< 1` finite-control
`WithinDistinguisherControl` bound on `(corruptShares, ct)`. -/
theorem not_corruptShareCt_controlWithin_fullCorrupt (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat)
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q κ)))
    (m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1) (hm₁ : ∀ κ, m₁ κ ≠ 0)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile → ∃ κ, ε κ B < 1) :
    let zeroErr : (j : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (q j)) := fun _ => PMF.pure 0
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr (fun _ => 0)
          (fun _ => Finset.univ) κ) (W κ))
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) q (fun _ => 1) secret zeroErr m₁
          (fun _ => Finset.univ) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro zeroErr
  obtain ⟨B, hB, hctrl⟩ := exists_withinDistinguisherControl_fullCorruptWordDistinguisher hq
  obtain ⟨κ, hlt⟩ := hε B hB
  refine Game.IndistinguishableWithin.not_of_lt κ B (fullCorruptWordDistinguisher q) (hctrl κ) ?_
  rw [advantage_fullCorruptWordDistinguisher_eq_one q secret m₁ hm₁ κ]
  exact hlt

end Cslib.Crypto.RLWE.ThresholdFHE
