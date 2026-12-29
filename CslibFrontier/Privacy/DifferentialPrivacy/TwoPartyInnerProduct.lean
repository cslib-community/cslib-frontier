/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Multiparty
public import Mathlib.Analysis.Complex.Exponential

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Anticoncentration
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Party Differential Privacy for the Inner Product

This module formalizes two-party differential privacy for the normalized inner product function
`IP(x, y) = ⟨x, y⟩ / m` on `{0, 1}^m × {0, 1}^m` (where each of the two parties holds `m = n / 2`
rows of an `n`-row Boolean dataset), following [Vadhan2016, §9.3, Theorem 9.4, printed pp. 75–76]:

* **Upper bound ([Vadhan2016, §9.3, Theorem 9.4(1), pp. 75–76]):**
  `twoPartyInnerProductProtocol m hε` is a 2-round two-party broadcast protocol in which party `0`
  (Alice) broadcasts bit-wise randomized response `x̂` at coin bias
  `p_ε = exp ε / (exp ε + 1)` (`localRandomizedResponseProb ε`), and party `1` (Bob) broadcasts
  noisy counts `(⟨x̂, y⟩ + Z₁, |y| + Z₂)` with independent `discreteLaplace (2 / ε)` noise, from
  which the debiased inner-product estimate is computed. It satisfies exact `(ε, 0)`-multiparty
  differential privacy under `HammingAdjacent`
  (`multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol`), exact non-asymptotic
  exponential-tail accuracy for all `ε > 0`, `m ≠ 0`, `β > 0`
  (`twoPartyInnerProductProtocol_outputLaw_error_gt_le`), and explicit
  `8 * √(log (8 / β) / m) / ε = O(1 / (ε √m))` high-probability accuracy on `0 < ε ≤ 1` whenever
  `16 * log (8 / β) / ε ^ 2 ≤ m`
  (`twoPartyInnerProductProtocol_outputLaw_error_gt_le_sqrt`).
* **Lower bound ([Vadhan2016, §9.3, Theorem 9.4(2), pp. 75–76]):**
  For any `r`-round interactive two-party `(ε, 0)`-multiparty differentially private protocol `P`
  under `HammingAdjacent`, under a uniform prior on `(X, Y) ∈ Bool^m × Bool^m` and conditioned on
  any observable transcript `t ∈ Supp(T)`, the parties' inputs `X` and `Y` remain independent
  (`BroadcastProtocol.conditionalSnd_twoPartyUniformJoint_eq_pi`) and each posterior law satisfies
  the 1-bit likelihood-ratio bound `HammingRatioBounded ε`
  (`MultipartyDifferentiallyPrivate.twoPartyPosterior_hammingRatioBounded`), which implies
  full-conditional single-bit biases lie in `[1 / (exp ε + 1), exp ε / (exp ε + 1)]` (and
  `(1 / 4, 3 / 4)` at `ε = 1`). By an inductive `L²` contraction on the characteristic function of
  `⟨X, Y⟩` for independent `HammingRatioBounded ε` sources (`innerProduct_charFun_sq_le`), we
  obtain:
  1. Modulo-`k` extraction (`innerProduct_mod_dist_le`): for every `k > 0`, each residue
     `⟨X, Y⟩ mod k` deviates from `1 / k` by at most
     `exp (-4 * m * (exp ε / (exp ε + 1) ^ 3) / k ^ 2)`, matching [Vadhan2016, p. 76]'s extractor
     property at `k = Õ(√m)`.
  2. Log-free point-mass and interval anticoncentration (`innerProduct_eq_le`,
     `innerProduct_abs_sub_le`): every integer value has probability at most
     `2 * √((exp ε + 1) ^ 3 / (exp ε * m))` and every interval of radius `r ≥ 0` has probability at
     most `(2 * r + 1) * (2 * √((exp ε + 1) ^ 3 / (exp ε * m)))`.
  3. Averaging over transcripts yields the general-`ε` worst-case lower bound
     (`MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_le`) and the literal
     `(1, 0)`-DP high-probability `Ω(1 / √m)` lower bound
     `Pr[β / (32 * √(2 * m)) < |out - IP(x, y)|] ≥ 1 - β` whenever `0 < β` and `512 / β ^ 2 ≤ m`
     (`MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_gt_one`), sharpening
     [Vadhan2016, Theorem 9.4(2)]'s `Ω̃(1 / √n)` by removing logarithmic factors.

## Scope notes relative to [Vadhan2016, §9.3]

* Protocols are synchronous fixed-round interactive broadcast protocols
  (`BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r`) with independent discrete `PMF`
  randomness rather than data-dependent stopping times (any bounded-round protocol embeds by
  padding after termination).
* Each party holds `m` Boolean coordinates (so total dataset size is `n = 2 m`), matching
  [Vadhan2016, §9.3, p. 75]'s `IP : {0, 1}^{n/2} × {0, 1}^{n/2} → [0, 1]`. Normalized theorems
  explicitly require `m ≠ 0` (or `512 / β ^ 2 ≤ m`) to exclude degenerate `0 / 0` division.
* For the upper bound (Theorem 9.4(1)), party `1` adds two independent `discreteLaplace (2 / ε)`
  noises on `ℤ` to the integer statistics `⟨x̂, y⟩` and `|y|` (both of sensitivity `1` in `y`)
  rather than continuous `Lap(O(1 / (ε² n)))` noise on `ℝ`; this stays within `PMF` semantics,
  achieves exact `(ε, 0)`-multiparty DP for all `ε > 0`, and yields the `O(1 / (ε √m))` high-
  probability bound on `0 < ε ≤ 1` once `16 * log (8 / β) / ε ^ 2 ≤ m` (in addition to the
  unconditional two-term bound for all `ε > 0, m ≠ 0, β > 0`).
* For the lower bound (Theorem 9.4(2)), the characteristic-function contraction yields both
  `⟨X, Y⟩ mod k` uniformity at `k = Õ(√m)` and a log-free `Ω(1 / √m)` high-probability lower bound
  for `(1, 0)`-multiparty DP (as well as the general-`ε` bound for arbitrary `ε`).
* [Vadhan2016] attributes Theorem 9.4 to McGregor–Mironov–Pitassi–Reingold–Talwar–Vadhan (2010)
  and the mod-2 Santha–Vazirani extractor to Vazirani (1987); only [Vadhan2016] was inspected
  directly here.

## Main definitions

* `Cslib.Privacy.boolInnerProduct`, `Cslib.Privacy.normalizedInnerProduct`: unnormalized and
  normalized inner product of two `m`-bit strings.
* `Cslib.Privacy.twoPartyInput`: pack two per-party inputs into `Fin 2 → In`.
* `Cslib.Privacy.twoPartyInnerProductProtocol`: 2-round `(ε, 0)`-multiparty DP protocol for
  `normalizedInnerProduct` [Vadhan2016, Theorem 9.4(1)].
* `Cslib.Privacy.HammingRatioBounded`: 1-bit `exp ε` likelihood-ratio bound on `PMF (Fin m → Bool)`.
* `Cslib.Privacy.BroadcastProtocol.twoPartyUniformJoint`,
  `Cslib.Privacy.BroadcastProtocol.twoPartyPosterior`: uniform joint `(transcript, input)` law and
  per-party posterior distributions for 2-party protocols.

## Main results

* `Cslib.Privacy.multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol`,
  `Cslib.Privacy.twoPartyInnerProductProtocol_outputLaw_error_gt_le`,
  `Cslib.Privacy.twoPartyInnerProductProtocol_outputLaw_error_gt_le_sqrt`:
  [Vadhan2016, §9.3, Theorem 9.4(1)].
* `Cslib.Privacy.innerProduct_charFun_sq_le`, `Cslib.Privacy.innerProduct_mod_dist_le`,
  `Cslib.Privacy.innerProduct_eq_le`, `Cslib.Privacy.innerProduct_abs_sub_le`:
  characteristic-function contraction, modulo-`k` extraction, and log-free anticoncentration for
  independent `HammingRatioBounded` sources.
* `Cslib.Privacy.BroadcastProtocol.conditionalSnd_twoPartyUniformJoint_eq_pi`,
  `Cslib.Privacy.MultipartyDifferentiallyPrivate.twoPartyPosterior_hammingRatioBounded`,
  `Cslib.Privacy.MultipartyDifferentiallyPrivate.twoPartyUniformJoint_innerProduct_error_le`,
  `Cslib.Privacy.MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_le`,
  `Cslib.Privacy.MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_gt_one`:
  [Vadhan2016, §9.3, Theorem 9.4(2)].

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §9.3, Theorem 9.4
  (August 9, 2016 tutorial manuscript, printed pp. 75–76 / PDF pp. 76–77).
-/

open scoped ENNReal BigOperators unitInterval

public section

namespace Cslib.Privacy

/-! ### Inner product definitions -/

/-- Unnormalized inner product `⟨x, y⟩ = ∑ i, x_i y_i` of two `m`-bit strings. -/
@[expose] def boolInnerProduct {m : ℕ} (x y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card

/-- Normalized inner product `IP(x, y) = ⟨x, y⟩ / m` [Vadhan2016, §9.3, p. 75]. Uses total
division and has statistical meaning for `m ≠ 0`. -/
@[expose] noncomputable def normalizedInnerProduct {m : ℕ} (x y : Fin m → Bool) : ℝ :=
  (boolInnerProduct x y : ℝ) / m

/-- Pack party `0`'s input `x` and party `1`'s input `y` into a 2-party input tuple `Fin 2 → In`. -/
@[expose] def twoPartyInput {In : Type*} (x y : In) : Fin 2 → In :=
  fun k => if k = 0 then x else y

private theorem twoPartyInput_zero {In : Type*} (x y : In) : twoPartyInput x y 0 = x := rfl

private theorem twoPartyInput_one {In : Type*} (x y : In) : twoPartyInput x y 1 = y := rfl

private theorem boolInnerProduct_le {m : ℕ} (x y : Fin m → Bool) :
    boolInnerProduct x y ≤ m := by
  unfold boolInnerProduct
  simpa only [Finset.card_fin] using
    Finset.card_filter_le Finset.univ (fun i : Fin m => x i = true ∧ y i = true)

private theorem sensitivity_count_bool (m : ℕ) :
    Sensitivity (HammingAdjacent (ι := Fin m) (X := Bool))
      (fun y => (((Finset.univ.filter fun i : Fin m => y i = true).card : ℤ) : ℝ)) 1 := by
  intro y y' hyy'
  dsimp only
  by_cases heq : y = y'
  · simp [heq]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heq
    have hsum (z : Fin m → Bool) :
        (((Finset.univ.filter fun i : Fin m => z i = true).card : ℤ) : ℝ) =
          ∑ i : Fin m, if z i = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hsum y, hsum y', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀
        (fun j _ hj => by rw [hyy'.eq_of_ne hi₀ hj, sub_self])
        (fun h => absurd (Finset.mem_univ i₀) h)]
    cases y i₀ <;> cases y' i₀ <;> norm_num

private theorem sensitivity_boolInnerProduct {m : ℕ} (xhat : Fin m → Bool) :
    Sensitivity (HammingAdjacent (ι := Fin m) (X := Bool))
      (fun y => ((boolInnerProduct xhat y : ℤ) : ℝ)) 1 := by
  intro y y' hyy'
  dsimp only
  by_cases heq : y = y'
  · simp [heq]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heq
    have hsum (z : Fin m → Bool) :
        ((boolInnerProduct xhat z : ℤ) : ℝ) =
          ∑ i : Fin m, if xhat i = true ∧ z i = true then (1 : ℝ) else 0 := by
      simp [boolInnerProduct, Finset.sum_boole]
    rw [hsum y, hsum y', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀
        (fun j _ hj => by rw [hyy'.eq_of_ne hi₀ hj, sub_self])
        (fun h => absurd (Finset.mem_univ i₀) h)]
    cases xhat i₀ <;> cases y i₀ <;> cases y' i₀ <;> norm_num

/-! ### Theorem 9.4(1): Two-party `(ε, 0)`-DP protocol for inner product -/

/-- A 2-round two-party `(ε, 0)`-differentially private broadcast protocol for estimating
`normalizedInnerProduct` [Vadhan2016, §9.3, Theorem 9.4(1), pp. 75–76]. In round `0`, party `0`
(Alice) broadcasts bit-wise randomized response `x̂` at coin bias
`p_ε = exp ε / (exp ε + 1)`. In round `1`, party `1` (Bob) broadcasts noisy integer counts
`(⟨x̂, y⟩ + Z₁, |y| + Z₂)` with independent `discreteLaplace (2 / ε)` noise. The output debiasing
`((c₁ - (1 - p_ε) c₂) / (m (2 p_ε - 1)))` estimates `IP(x, y)`. -/
@[expose] noncomputable def twoPartyInnerProductProtocol (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    BroadcastProtocol (Fin 2) (Fin m → Bool) ((Fin m → Bool) ⊕ (ℤ × ℤ))
      ((Fin m → Bool) ⊕ (ℤ × ℤ)) ℝ 2 where
  randLaw k :=
    if k = 0 then
      (Probability.PMF.iid (Probability.PMF.coin (localRandomizedResponseProb ε)) m).map Sum.inl
    else
      ((discreteLaplace (2 / ε) (by positivity)).bind fun z₁ =>
        (discreteLaplace (2 / ε) (by positivity)).map (z₁, ·)).map Sum.inr
  send t k x_k ρ_k hist :=
    if ht : t = 0 then
      if k = 0 then
        Sum.inl fun i => if Sum.elim id (fun _ _ => false) ρ_k i then x_k i else !(x_k i)
      else Sum.inr (0, 0)
    else
      if k = 0 then Sum.inl fun _ => false
      else
        let xhat := Sum.elim id (fun _ _ => false)
          (hist ⟨0, Nat.pos_of_ne_zero (Fin.val_ne_of_ne ht)⟩ 0)
        let z := Sum.elim (fun _ => (0, 0)) id ρ_k
        Sum.inr ((boolInnerProduct xhat x_k : ℤ) + z.1,
          ((Finset.univ.filter fun i : Fin m => x_k i = true).card : ℤ) + z.2)
  output tr :=
    let c := Sum.elim (fun _ => (0, 0)) id (tr 1 1)
    ((c.1 : ℝ) - (1 - (localRandomizedResponseProb ε : ℝ)) * (c.2 : ℝ)) /
      (m * (2 * (localRandomizedResponseProb ε : ℝ) - 1))

private theorem twoPartyInnerProductProtocol_transcript_eq {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin 2 → Fin m → Bool) (ρ : Fin 2 → (Fin m → Bool) ⊕ (ℤ × ℤ)) :
    let xhat : Fin m → Bool := fun i =>
      if Sum.elim id (fun _ _ => false) (ρ 0) i then x 0 i else !(x 0 i)
    let z := Sum.elim (fun _ => (0, 0)) id (ρ 1)
    (twoPartyInnerProductProtocol m hε).transcript x ρ 0 0 = Sum.inl xhat ∧
    (twoPartyInnerProductProtocol m hε).transcript x ρ 1 0 = Sum.inl (fun _ => false) ∧
    (twoPartyInnerProductProtocol m hε).transcript x ρ 0 1 = Sum.inr (0, 0) ∧
    (twoPartyInnerProductProtocol m hε).transcript x ρ 1 1 =
      Sum.inr ((boolInnerProduct xhat (x 1) : ℤ) + z.1,
        ((Finset.univ.filter fun i : Fin m => x 1 i = true).card : ℤ) + z.2) := by
  intro xhat z
  set P := twoPartyInnerProductProtocol m hε
  have hcons := (P.transcript_eq_iff x ρ _).mp rfl
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have h00 : P.transcript x ρ 0 0 = Sum.inl xhat := by
    simpa only [P, twoPartyInnerProductProtocol, ↓reduceDIte, ↓reduceIte] using (hcons 0 0).symm
  have h10 : P.transcript x ρ 1 0 = Sum.inl (fun _ => false) := by
    simpa only [P, twoPartyInnerProductProtocol, h1ne0, ↓reduceDIte, ↓reduceIte] using
      (hcons 0 1).symm
  have h01 : P.transcript x ρ 0 1 = Sum.inr (0, 0) := by
    simpa only [P, twoPartyInnerProductProtocol, ↓reduceDIte, h1ne0, ↓reduceIte] using
      (hcons 1 0).symm
  have h11 : P.transcript x ρ 1 1 =
      Sum.inr ((boolInnerProduct xhat (x 1) : ℤ) + z.1,
        ((Finset.univ.filter fun i : Fin m => x 1 i = true).card : ℤ) + z.2) := by
    have h := (hcons 1 1).symm
    change P.transcript x ρ 1 1 = _ at h
    dsimp only [P, twoPartyInnerProductProtocol] at h
    rw [dite_eq_right h1ne0, ite_eq_right h1ne0] at h
    have hcast :
        (⟨0, Nat.pos_of_ne_zero (Fin.val_ne_of_ne h1ne0)⟩ : Fin (1 : Fin 2)).castLT
          (Nat.lt_trans (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h1ne0)) (1 : Fin 2).isLt) = 0 :=
      Fin.ext rfl
    change P.transcript x ρ 1 1 =
      Sum.inr ((boolInnerProduct
          (Sum.elim id (fun _ _ => false)
            (P.transcript x ρ ((⟨0, _⟩ : Fin (1 : Fin 2)).castLT _) 0))
          (x 1) : ℤ) + z.1,
        ((Finset.univ.filter fun i : Fin m => x 1 i = true).card : ℤ) + z.2) at h
    rw [hcast, h00, Sum.elim_inl, id_eq] at h
    exact h
  exact ⟨h00, h10, h01, h11⟩

private theorem piFintype_fin2_eq_bind {α : Type*} (p : Fin 2 → PMF α) :
    Probability.PMF.piFintype p =
      (p 0).bind fun a₀ => (p 1).map fun a₁ => twoPartyInput a₀ a₁ := by
  ext f
  rw [Probability.PMF.piFintype_apply, Fin.prod_univ_two, PMF.bind_apply]
  rw [tsum_eq_single (f 0)]
  · rw [PMF.map_apply, tsum_eq_single (f 1)]
    · have hf : f = twoPartyInput (f 0) (f 1) := by
        funext k
        fin_cases k <;> rfl
      simp [← hf]
    · intro a₁ ha₁
      refine ite_eq_right fun h => ha₁ ?_
      have h1 := (congrFun h 1).symm
      rwa [twoPartyInput_one] at h1
  · intro a₀ ha₀
    have h0 : ((p 1).map fun a₁ => twoPartyInput a₀ a₁) f = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro a₁
      refine ite_eq_right fun h => ha₀ ?_
      have h0' := (congrFun h 0).symm
      rwa [twoPartyInput_zero] at h0'
    rw [h0, mul_zero]

private theorem randomizedResponseSurveyLaw_eq_pi {m : ℕ} (p : I) (x : Fin m → Bool) :
    randomizedResponseSurveyLaw p x =
      Probability.PMF.pi fun i => randomizedResponseLaw p (x i) := by
  ext answers
  rw [randomizedResponseSurveyLaw_apply, Probability.PMF.pi_apply]

private theorem iid_coin_map_rr_eq {m : ℕ} (p : I) (x : Fin m → Bool) :
    (Probability.PMF.iid (Probability.PMF.coin p) m).map
        (fun coins i => if coins i then x i else !(x i)) =
      randomizedResponseSurveyLaw p x := by
  rw [Probability.PMF.iid_eq_pi,
    ← Probability.PMF.pi_map (fun _ : Fin m => Probability.PMF.coin p)
      (fun i b => if b then x i else !(x i)),
    randomizedResponseSurveyLaw_eq_pi]
  refine congrArg Probability.PMF.pi (funext fun i => ?_)
  ext ans
  rw [randomizedResponseLaw_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Probability.PMF.coin_apply, Probability.PMF.coin_apply]
  cases x i <;> cases ans <;> simp

private theorem differentiallyPrivate_bind_left {D A R : Type*} {Adj : D → D → Prop}
    {μ : PMF A} {M : A → D → PMF R} {ε : ℝ}
    (hM : ∀ a, DifferentiallyPrivate Adj (M a) ε 0) :
    DifferentiallyPrivate Adj (fun x => μ.bind fun a => M a x) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun x y hxy r => ?_
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (DifferentiallyPrivate.iff_apply_le.mp (hM a) hxy r) (μ a)

private theorem localRandomizedResponseProb_dp {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    DifferentiallyPrivate HammingAdjacent
      (randomizedResponseSurveyLaw (localRandomizedResponseProb ε) (n := m)) ε 0 := by
  have hp0 : 0 < (localRandomizedResponseProb ε : ℝ) := div_pos (Real.exp_pos ε) (by positivity)
  have hp1 : (localRandomizedResponseProb ε : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hdp := differentiallyPrivate_randomizedResponseSurveyLaw hp0 hp1 m
  have hratio : (localRandomizedResponseProb ε : ℝ) / (1 - (localRandomizedResponseProb ε : ℝ)) =
      Real.exp ε := by
    have hden : Real.exp ε + 1 ≠ 0 := by positivity
    simp only [localRandomizedResponseProb, Subtype.coe_mk]
    field_simp [hden]
    ring
  rwa [hratio, Real.log_exp, abs_of_pos hε] at hdp

private theorem twoPartyInnerProductProtocol_dp_party0 (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate (PartyAdjacent HammingAdjacent 0)
      ((twoPartyInnerProductProtocol m hε).partyMsgsViewLaw 0) ε 0 := by
  set P := twoPartyInnerProductProtocol m hε
  intro x x' hxx' S
  let K : (Fin m → Bool) → PMF (PartyMsgsView (Fin 2) (Fin m → Bool)
      ((Fin m → Bool) ⊕ (ℤ × ℤ)) ((Fin m → Bool) ⊕ (ℤ × ℤ)) 2 0) := fun xhat =>
    (P.randLaw 1).map fun ρ₁ =>
      ⟨fun j => x j.val, fun _ => ρ₁,
        fun t => if t = 0 then Sum.inl xhat else Sum.inl (fun _ => false)⟩
  have hfac (y : Fin 2 → Fin m → Bool) (hy : y 1 = x 1) :
      P.partyMsgsViewLaw 0 y =
        (randomizedResponseSurveyLaw (localRandomizedResponseProb ε) (y 0)).bind K := by
    rw [BroadcastProtocol.partyMsgsViewLaw, piFintype_fin2_eq_bind, PMF.map_bind,
      ← iid_coin_map_rr_eq]
    have hrand0 : P.randLaw 0 =
        (Probability.PMF.iid (Probability.PMF.coin (localRandomizedResponseProb ε)) m).map
          Sum.inl := by simp [P, twoPartyInnerProductProtocol]
    rw [hrand0, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun coins => ?_)
    simp only [PMF.map_comp, Function.comp_def, K]
    refine congrArg (PMF.map · (P.randLaw 1)) (funext fun ρ₁ => ?_)
    have htr := twoPartyInnerProductProtocol_transcript_eq hε y (twoPartyInput (Sum.inl coins) ρ₁)
    refine PartyMsgsView.ext (funext fun ⟨j, hj⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_)
      (funext fun t => ?_)
    · fin_cases j
      · exact absurd rfl hj
      · exact hy
    · fin_cases j
      · exact absurd rfl hj
      · exact twoPartyInput_one (Sum.inl coins) ρ₁
    · fin_cases t
      · change P.transcript y (twoPartyInput (Sum.inl coins) ρ₁) 0 0 =
          if (0 : Fin 2) = 0 then Sum.inl (fun i => if coins i then y 0 i else !(y 0 i))
          else Sum.inl (fun _ => false)
        simp only [↓reduceIte]
        refine htr.1.trans ?_
        simp only [twoPartyInput_zero, Sum.elim_inl, id_eq]
        congr 1
      · change P.transcript y (twoPartyInput (Sum.inl coins) ρ₁) 1 0 =
          if (1 : Fin 2) = 0 then Sum.inl (fun i => if coins i then y 0 i else !(y 0 i))
          else Sum.inl (fun _ => false)
        have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h1ne0, ↓reduceIte]
        exact htr.2.1
  rw [hfac x rfl, hfac x' (hxx'.2 1 (by decide)).symm]
  exact (localRandomizedResponseProb_dp hε m).bind K hxx'.1 S

private theorem twoPartyInnerProductProtocol_dp_party1 (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate (PartyAdjacent HammingAdjacent 1)
      ((twoPartyInnerProductProtocol m hε).partyMsgsViewLaw 1) ε 0 := by
  set P := twoPartyInnerProductProtocol m hε
  intro x x' hxx' S
  let dlap := discreteLaplace (2 / ε) (by positivity)
  let xhat (ρ₀ : (Fin m → Bool) ⊕ (ℤ × ℤ)) : Fin m → Bool := fun i =>
    if Sum.elim id (fun _ _ => false) ρ₀ i then x 0 i else !(x 0 i)
  let M (ρ₀ : (Fin m → Bool) ⊕ (ℤ × ℤ)) (y : Fin m → Bool) : PMF (ℤ × ℤ) := do
    let c₁ ← addNoise (fun y => (boolInnerProduct (xhat ρ₀) y : ℤ)) dlap y
    let c₂ ← addNoise (fun y => ((Finset.univ.filter fun i : Fin m => y i = true).card : ℤ))
      dlap y
    return (c₁, c₂)
  have hM_dp (ρ₀) : DifferentiallyPrivate HammingAdjacent (M ρ₀) ε 0 := by
    have hdl : discreteLaplace (1 / (ε / 2)) (by positivity) = dlap := by
      simp only [dlap, show (1 : ℝ) / (ε / 2) = 2 / ε by ring]
    have h1 := differentiallyPrivate_addNoise_discreteLaplace one_pos
      (sensitivity_boolInnerProduct (xhat ρ₀)) (half_pos hε)
    have h2 := differentiallyPrivate_addNoise_discreteLaplace one_pos
      (sensitivity_count_bool m) (half_pos hε)
    simpa only [M, hdl, add_halves, add_zero] using h1.prod h2
  let post (ρ₀ : (Fin m → Bool) ⊕ (ℤ × ℤ)) (c : ℤ × ℤ) :
      PartyMsgsView (Fin 2) (Fin m → Bool)
        ((Fin m → Bool) ⊕ (ℤ × ℤ)) ((Fin m → Bool) ⊕ (ℤ × ℤ)) 2 1 :=
    ⟨fun _ => x 0, fun _ => ρ₀, fun t => if t = 0 then Sum.inr (0, 0) else Sum.inr c⟩
  have hfac (y : Fin 2 → Fin m → Bool) (hy : y 0 = x 0) :
      P.partyMsgsViewLaw 1 y = (P.randLaw 0).bind fun ρ₀ => (M ρ₀ (y 1)).map (post ρ₀) := by
    rw [BroadcastProtocol.partyMsgsViewLaw, piFintype_fin2_eq_bind, PMF.map_bind]
    refine congrArg _ (funext fun ρ₀ => ?_)
    have hrand1 : P.randLaw 1 = (dlap.bind fun z₁ => dlap.map (z₁, ·)).map Sum.inr := by
      simp [P, twoPartyInnerProductProtocol, dlap]
    rw [hrand1, PMF.map_comp, PMF.map_bind]
    have hmp (c : ℤ × ℤ) : (PMF.pure c).map (post ρ₀) = PMF.pure (post ρ₀ c) := PMF.pure_bind _ _
    simp only [M, addNoise_eq_map, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, hmp]
    refine congrArg (dlap.bind ·) (funext fun z₁ => ?_)
    change dlap.map _ = dlap.map _
    refine congrArg (PMF.map · dlap) (funext fun z₂ => ?_)
    have htr := twoPartyInnerProductProtocol_transcript_eq hε y
      (twoPartyInput ρ₀ (Sum.inr (z₁, z₂)))
    refine PartyMsgsView.ext (funext fun ⟨j, hj⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_)
      (funext fun t => ?_)
    · fin_cases j
      · exact hy
      · exact absurd rfl hj
    · fin_cases j
      · exact twoPartyInput_zero ρ₀ (Sum.inr (z₁, z₂))
      · exact absurd rfl hj
    · fin_cases t
      · change P.transcript y (twoPartyInput ρ₀ (Sum.inr (z₁, z₂))) 0 1 = (post ρ₀ _).partyMsgs 0
        simpa only [post, ↓reduceIte] using htr.2.2.1
      · change P.transcript y (twoPartyInput ρ₀ (Sum.inr (z₁, z₂))) 1 1 = (post ρ₀ _).partyMsgs 1
        have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
        simpa only [post, xhat, h1ne0, ↓reduceIte, twoPartyInput_zero, twoPartyInput_one, hy,
          Sum.elim_inr, id_eq] using htr.2.2.2
  rw [hfac x rfl, hfac x' (hxx'.2 0 (by decide)).symm]
  exact (differentiallyPrivate_bind_left fun ρ₀ => (hM_dp ρ₀).map (post ρ₀)) hxx'.1 S

/-- **Privacy of the two-party inner product protocol** ([Vadhan2016, §9.3, Theorem 9.4(1),
pp. 75–76]): for every `m : ℕ` and `0 < ε`, `twoPartyInnerProductProtocol m hε` is
`(ε, 0)`-multiparty differentially private under `HammingAdjacent`. -/
theorem multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    MultipartyDifferentiallyPrivate HammingAdjacent (twoPartyInnerProductProtocol m hε) ε 0 := by
  rw [multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw]
  intro k
  fin_cases k
  · exact twoPartyInnerProductProtocol_dp_party0 m hε
  · exact twoPartyInnerProductProtocol_dp_party1 m hε

/-- Pushforward expression for the output distribution of `twoPartyInnerProductProtocol`. -/
theorem twoPartyInnerProductProtocol_outputLaw {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : Fin m → Bool) :
    (twoPartyInnerProductProtocol m hε).outputLaw (twoPartyInput x y) =
      (randomizedResponseSurveyLaw (localRandomizedResponseProb ε) x).bind fun xhat =>
        (discreteLaplace (2 / ε) (by positivity)).bind fun z₁ =>
          (discreteLaplace (2 / ε) (by positivity)).map fun z₂ =>
            ((((boolInnerProduct xhat y : ℤ) + z₁ : ℤ) : ℝ) -
              (1 - (localRandomizedResponseProb ε : ℝ)) *
                ((((Finset.univ.filter fun i : Fin m => y i = true).card : ℤ) + z₂ : ℤ) : ℝ)) /
              (m * (2 * (localRandomizedResponseProb ε : ℝ) - 1)) := by
  set P := twoPartyInnerProductProtocol m hε
  set dlap := discreteLaplace (2 / ε) (by positivity)
  rw [BroadcastProtocol.outputLaw, BroadcastProtocol.transcriptLaw, PMF.map_comp,
    piFintype_fin2_eq_bind, PMF.map_bind]
  have hrand0 : P.randLaw 0 =
      (Probability.PMF.iid (Probability.PMF.coin (localRandomizedResponseProb ε)) m).map
        Sum.inl := by simp [P, twoPartyInnerProductProtocol]
  have hrand1 : P.randLaw 1 = (dlap.bind fun z₁ => dlap.map (z₁, ·)).map Sum.inr := by
    simp [P, twoPartyInnerProductProtocol, dlap]
  rw [hrand0, PMF.bind_map, ← iid_coin_map_rr_eq, PMF.bind_map]
  refine congrArg _ (funext fun coins => ?_)
  dsimp only [Function.comp_def]
  rw [hrand1, PMF.map_comp, PMF.map_comp, PMF.map_bind]
  refine congrArg (dlap.bind ·) (funext fun z₁ => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.map · dlap) (funext fun z₂ => ?_)
  have htr := twoPartyInnerProductProtocol_transcript_eq hε (twoPartyInput x y)
    (twoPartyInput (Sum.inl coins) (Sum.inr (z₁, z₂)))
  change (((Sum.elim (fun _ => (0, 0)) id
      (P.transcript (twoPartyInput x y) (twoPartyInput (Sum.inl coins) (Sum.inr (z₁, z₂))) 1 1)).1 :
        ℝ) -
      (1 - (localRandomizedResponseProb ε : ℝ)) *
        ((Sum.elim (fun _ => (0, 0)) id
          (P.transcript (twoPartyInput x y) (twoPartyInput (Sum.inl coins) (Sum.inr (z₁, z₂)))
            1 1)).2 : ℝ)) /
      (m * (2 * (localRandomizedResponseProb ε : ℝ) - 1)) = _
  rw [htr.2.2.2]
  simp only [twoPartyInput_zero, twoPartyInput_one, Sum.elim_inl, Sum.elim_inr, id_eq]
  rfl

private theorem rr_innerProduct_hoeffding {m : ℕ} (hm : m ≠ 0) {p : I} (hp : 1 / 2 < (p : ℝ))
    (x y : Fin m → Bool) {α : ℝ} (hα : 0 ≤ α) :
    ((randomizedResponseSurveyLaw p x).toOuterMeasure
        {xhat | α ≤ |((boolInnerProduct xhat y : ℝ) -
            (1 - (p : ℝ)) * (Finset.univ.filter fun i : Fin m => y i = true).card) /
            (m * (2 * (p : ℝ) - 1)) - normalizedInnerProduct x y|}).toReal ≤
      2 * Real.exp (-2 * m * (2 * (p : ℝ) - 1) ^ 2 * α ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hbias : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
  let score : Fin m → Bool → ℝ := fun i b => if y i = true ∧ b = true then 1 else 0
  have hmean : ∑ i : Fin m, ∑ b : Bool, (randomizedResponseLaw p (x i) b).toReal * score i b =
      (1 - (p : ℝ)) * (Finset.univ.filter fun i : Fin m => y i = true).card +
        (2 * (p : ℝ) - 1) * (boolInnerProduct x y : ℝ) := by
    have hpt (i : Fin m) :
        ∑ b : Bool, (randomizedResponseLaw p (x i) b).toReal * score i b =
          (1 - (p : ℝ)) * (if y i = true then 1 else 0) +
            (2 * (p : ℝ) - 1) * (if x i = true ∧ y i = true then 1 else 0) := by
      cases hyi : y i
      · simp only [score, hyi, Bool.false_eq_true, false_and, and_false, ↓reduceIte, mul_zero,
          Finset.sum_const_zero, add_zero]
      · cases hxi : x i
        · simp only [score, Fintype.sum_bool, randomizedResponseLaw_apply, hyi,
            Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_false, and_true,
            mul_zero, mul_one, add_zero, ENNReal.toReal_ofReal p.property.1,
            ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
        · simp only [score, Fintype.sum_bool, randomizedResponseLaw_apply, hyi,
            Bool.false_eq_true, ↓reduceIte, and_false, and_true,
            mul_zero, mul_one, add_zero, ENNReal.toReal_ofReal p.property.1,
            ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
          ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, boolInnerProduct]
  have hevent :
      {xhat : Fin m → Bool | α ≤ |((boolInnerProduct xhat y : ℝ) -
          (1 - (p : ℝ)) * (Finset.univ.filter fun i : Fin m => y i = true).card) /
          (m * (2 * (p : ℝ) - 1)) - normalizedInnerProduct x y|} =
      {xhat : Fin m → Bool | (Fintype.card (Fin m) : ℝ) * (α * (2 * (p : ℝ) - 1)) ≤
        |(∑ i : Fin m, score i (xhat i)) -
          ∑ i : Fin m, ∑ b : Bool, (randomizedResponseLaw p (x i) b).toReal * score i b|} := by
    ext xhat
    have hsum : ∑ i : Fin m, score i (xhat i) = (boolInnerProduct xhat y : ℝ) := by
      simp only [score, Finset.sum_boole, boolInnerProduct, and_comm]
    have hdiff : (boolInnerProduct xhat y : ℝ) -
        ((1 - (p : ℝ)) * (Finset.univ.filter fun i : Fin m => y i = true).card +
          (2 * (p : ℝ) - 1) * (boolInnerProduct x y : ℝ)) =
        (m * (2 * (p : ℝ) - 1)) * (((boolInnerProduct xhat y : ℝ) -
          (1 - (p : ℝ)) * (Finset.univ.filter fun i : Fin m => y i = true).card) /
          (m * (2 * (p : ℝ) - 1)) - normalizedInnerProduct x y) := by
      rw [mul_sub, mul_div_cancel₀ _ (mul_ne_zero hm'.ne' hbias.ne'), normalizedInnerProduct,
        mul_comm (m : ℝ), mul_assoc, mul_div_cancel₀ _ hm'.ne']
      ring
    simp only [Set.mem_ofPred_eq, hsum, hmean, hdiff, Fintype.card_fin, abs_mul,
      abs_of_pos (mul_pos hm' hbias)]
    rw [show (m : ℝ) * (α * (2 * (p : ℝ) - 1)) = (m : ℝ) * (2 * (p : ℝ) - 1) * α by ring]
    exact (mul_le_mul_iff_right₀ (mul_pos hm' hbias)).symm
  rw [hevent, randomizedResponseSurveyLaw_eq_pi]
  refine (Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun i => randomizedResponseLaw p (x i)) score
    (fun i b _ => by simp only [score]; split_ifs <;> simp)
    (mul_nonneg hα hbias.le)).trans_eq ?_
  simp only [Fintype.card_fin]
  ring_nf

private theorem tsum_ite_le_add_tail {α : Type*} (μ : PMF α) (E : Set α) (c : ℝ≥0∞)
    [DecidablePred (· ∈ E)] :
    (∑' a, μ a * if a ∈ E then (1 : ℝ≥0∞) else c) ≤ μ.toOuterMeasure E + c := by
  have h1 : (∑' a, μ a * if a ∈ E then (1 : ℝ≥0∞) else c) ≤
      (∑' a, if a ∈ E then μ a else 0) + ∑' a, μ a * c := by
    rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ E <;> simp [ha]
  refine h1.trans (add_le_add ?_ ?_)
  · simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, le_refl]
  · rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem dlap_pair_noise_tail {ε β a : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hdl : (discreteLaplace (2 / ε) (by positivity)).toOuterMeasure {z : ℤ | a < |(z : ℝ)|} ≤
      ENNReal.ofReal (β / 4))
    (f : ℤ → ℤ → ℝ) (T : Set ℝ)
    (hsub : ∀ z₁ z₂ : ℤ, f z₁ z₂ ∈ T → a < |(z₁ : ℝ)| ∨ a < |(z₂ : ℝ)|) :
    ((discreteLaplace (2 / ε) (by positivity)).bind fun z₁ =>
      (discreteLaplace (2 / ε) (by positivity)).map fun z₂ => f z₁ z₂).toOuterMeasure T ≤
      ENNReal.ofReal (β / 2) := by
  classical
  set dlap := discreteLaplace (2 / ε) (by positivity)
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' z₁ : ℤ, dlap z₁ * (dlap.map fun z₂ => f z₁ z₂).toOuterMeasure T
      ≤ ∑' z₁ : ℤ, dlap z₁ *
          if z₁ ∈ {z : ℤ | a < |(z : ℝ)|} then (1 : ℝ≥0∞) else ENNReal.ofReal (β / 4) := by
        refine tsum_le_tsum fun z₁ => mul_le_mul_right ?_ _
        by_cases hz₁ : z₁ ∈ {z : ℤ | a < |(z : ℝ)|}
        · rw [ite_eq_left hz₁]
          exact Probability.PMF.toOuterMeasure_le_one _ _
        · rw [ite_eq_right hz₁, PMF.toOuterMeasure_map_apply]
          exact (MeasureTheory.measure_mono fun z₂ hz₂ =>
            (hsub z₁ z₂ hz₂).resolve_left hz₁).trans hdl
    _ ≤ dlap.toOuterMeasure {z : ℤ | a < |(z : ℝ)|} + ENNReal.ofReal (β / 4) :=
        tsum_ite_le_add_tail dlap {z : ℤ | a < |(z : ℝ)|} (ENNReal.ofReal (β / 4))
    _ ≤ ENNReal.ofReal (β / 4) + ENNReal.ofReal (β / 4) := add_le_add hdl le_rfl
    _ = ENNReal.ofReal (β / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Non-asymptotic accuracy of the two-party inner product protocol** ([Vadhan2016, §9.3,
Theorem 9.4(1), pp. 75–76]): for all `0 < ε`, `m ≠ 0`, `x, y : Fin m → Bool`, and `0 < β`, the
output of `twoPartyInnerProductProtocol m hε` deviates from `normalizedInnerProduct x y` by more
than `((exp ε + 1) / (exp ε - 1)) * (√(log (4 / β) / (2 * m)) + 4 * log (8 / β) / (ε * m))` with
probability at most `β`. -/
theorem twoPartyInnerProductProtocol_outputLaw_error_gt_le {m : ℕ} (hm : m ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (x y : Fin m → Bool) {β : ℝ} (hβ : 0 < β) :
    ((twoPartyInnerProductProtocol m hε).outputLaw (twoPartyInput x y)).toOuterMeasure
        {v | (Real.exp ε + 1) / (Real.exp ε - 1) *
            (Real.sqrt (Real.log (4 / β) / (2 * m)) + 4 * Real.log (8 / β) / (ε * m)) <
          |v - normalizedInnerProduct x y|} ≤
      ENNReal.ofReal β := by
  classical
  by_cases hβ1 : 1 ≤ β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1)
  have hβ_lt : β < 1 := not_le.mp hβ1
  set p := localRandomizedResponseProb ε
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hbias_eq : 2 * (p : ℝ) - 1 = (Real.exp ε - 1) / (Real.exp ε + 1) := by
    simp only [p, localRandomizedResponseProb, Subtype.coe_mk]
    field_simp [(by positivity : Real.exp ε + 1 ≠ 0)]
    ring
  have hbias_pos : 0 < 2 * (p : ℝ) - 1 := hbias_eq ▸ div_pos (by linarith) (by positivity)
  have hlog4 : 0 ≤ Real.log (4 / β) := Real.log_nonneg ((one_le_div hβ).mpr (by linarith))
  have hlog8 : 0 ≤ Real.log (8 / β) := Real.log_nonneg ((one_le_div hβ).mpr (by linarith))
  set α₁ : ℝ := (Real.exp ε + 1) / (Real.exp ε - 1) * Real.sqrt (Real.log (4 / β) / (2 * m))
  set a : ℝ := (2 / ε) * Real.log (8 / β)
  set cY : ℝ := ((Finset.univ.filter fun i : Fin m => y i = true).card : ℝ)
  set E_rr : Set (Fin m → Bool) := {xhat | α₁ ≤
    |((boolInnerProduct xhat y : ℝ) - (1 - (p : ℝ)) * cY) / (m * (2 * (p : ℝ) - 1)) -
      normalizedInnerProduct x y|}
  have hrr : (randomizedResponseSurveyLaw p x).toOuterMeasure E_rr ≤ ENNReal.ofReal (β / 2) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)]
    refine (rr_innerProduct_hoeffding hm (by linarith) x y (by positivity)).trans_eq ?_
    rw [show -2 * (m : ℝ) * (2 * (p : ℝ) - 1) ^ 2 * α₁ ^ 2 = -Real.log (4 / β) by
        simp only [α₁, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.log (4 / β) / (2 * m)),
          hbias_eq]
        field_simp [hm'.ne', (show Real.exp ε - 1 ≠ 0 by linarith),
          (show Real.exp ε + 1 ≠ 0 by positivity)],
      Real.exp_neg, Real.exp_log (div_pos (by norm_num) hβ)]
    field_simp [hβ.ne']
    ring
  have hdl : (discreteLaplace (2 / ε) (by positivity)).toOuterMeasure {z : ℤ | a < |(z : ℝ)|} ≤
      ENNReal.ofReal (β / 4) := by
    refine (discreteLaplace_toOuterMeasure_lt_abs_le (2 / ε) (by positivity)
      (by positivity : 0 ≤ a)).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [show -a / (2 / ε) = -Real.log (8 / β) by
        simp only [a]
        field_simp [hε.ne'],
      Real.exp_neg, Real.exp_log (div_pos (by norm_num) hβ)]
    field_simp [hβ.ne']
    ring
  rw [twoPartyInnerProductProtocol_outputLaw, PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum
      (g := fun xhat => randomizedResponseSurveyLaw p x xhat *
        if xhat ∈ E_rr then (1 : ℝ≥0∞) else ENNReal.ofReal (β / 2))
      fun xhat => mul_le_mul_right ?_ _).trans
    ((tsum_ite_le_add_tail _ E_rr (ENNReal.ofReal (β / 2))).trans
      ((add_le_add hrr le_rfl).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])))
  by_cases hx : xhat ∈ E_rr
  · exact (ite_eq_left hx).symm ▸ Probability.PMF.toOuterMeasure_le_one _ _
  · rw [ite_eq_right hx]
    refine dlap_pair_noise_tail hε hβ hdl _ _ fun z₁ z₂ hgt => ?_
    by_contra hnot
    push Not at hnot
    have hnum : |(z₁ : ℝ) - (1 - (p : ℝ)) * (z₂ : ℝ)| ≤ 2 * a := by
      have h1 := (abs_sub (z₁ : ℝ) ((1 - (p : ℝ)) * (z₂ : ℝ))).trans_eq
        (by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p.property.2)])
      nlinarith [p.property.1, abs_nonneg (z₂ : ℝ)]
    have hnoise : |((z₁ : ℝ) - (1 - (p : ℝ)) * (z₂ : ℝ)) / (m * (2 * (p : ℝ) - 1))| ≤
        (Real.exp ε + 1) / (Real.exp ε - 1) * (4 * Real.log (8 / β) / (ε * m)) := by
      rw [abs_div, abs_of_pos (mul_pos hm' hbias_pos)]
      refine (div_le_div_of_nonneg_right hnum (mul_pos hm' hbias_pos).le).trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, hbias_eq, inv_div]
      simp only [a]
      ring
    have htri := (abs_add_le _ _).trans (add_le_add (not_le.mp hx).le hnoise)
    rw [show (((boolInnerProduct xhat y : ℝ) - (1 - (p : ℝ)) * cY) / (m * (2 * (p : ℝ) - 1)) -
          normalizedInnerProduct x y) +
          ((z₁ : ℝ) - (1 - (p : ℝ)) * (z₂ : ℝ)) / (m * (2 * (p : ℝ) - 1)) =
        ((((boolInnerProduct xhat y : ℤ) + z₁ : ℤ) : ℝ) -
          (1 - (p : ℝ)) * ((((Finset.univ.filter fun i : Fin m => y i = true).card : ℤ) +
            z₂ : ℤ) : ℝ)) / (m * (2 * (p : ℝ) - 1)) - normalizedInnerProduct x y by
      simp only [cY]
      push_cast
      ring] at htri
    linarith [Set.mem_ofPred_eq.mp hgt, show (Real.exp ε + 1) / (Real.exp ε - 1) *
        (Real.sqrt (Real.log (4 / β) / (2 * m)) + 4 * Real.log (8 / β) / (ε * m)) =
        α₁ + (Real.exp ε + 1) / (Real.exp ε - 1) * (4 * Real.log (8 / β) / (ε * m)) by
      simp only [α₁]
      ring]

/-- **Explicit `O(1 / (ε √m))` high-probability accuracy of the two-party inner product protocol**
([Vadhan2016, §9.3, Theorem 9.4(1), pp. 75–76]): for `0 < ε ≤ 1`, `0 < β`, and
`16 * log (8 / β) / ε ^ 2 ≤ m`, `twoPartyInnerProductProtocol m hε0` estimates
`normalizedInnerProduct x y` within additive error `8 * √(log (8 / β) / m) / ε` with probability at
least `1 - β`. -/
theorem twoPartyInnerProductProtocol_outputLaw_error_gt_le_sqrt {m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x y : Fin m → Bool) {β : ℝ} (hβ : 0 < β)
    (hmβ : 16 * Real.log (8 / β) / ε ^ 2 ≤ m) :
    ((twoPartyInnerProductProtocol m hε0).outputLaw (twoPartyInput x y)).toOuterMeasure
        {v | 8 / ε * Real.sqrt (Real.log (8 / β) / m) < |v - normalizedInnerProduct x y|} ≤
      ENNReal.ofReal β := by
  by_cases hβ1 : 1 ≤ β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1)
  have hβ_lt : β < 1 := not_le.mp hβ1
  have hlog8_pos : 0 < Real.log (8 / β) := Real.log_pos ((one_lt_div hβ).mpr (by linarith))
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmβ
  have hm : m ≠ 0 := Nat.cast_ne_zero.mp hm_pos.ne'
  have hexp_le : Real.exp ε ≤ 3 :=
    (Real.exp_le_exp.mpr hε1).trans (by linarith [Real.exp_one_lt_d9])
  have hsub_ge : ε ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  have hcoef : (Real.exp ε + 1) / (Real.exp ε - 1) ≤ 4 / ε := by
    rw [div_le_div_iff₀ (by linarith) hε0]
    nlinarith
  have hterm1 : Real.sqrt (Real.log (4 / β) / (2 * m)) ≤ Real.sqrt (Real.log (8 / β) / m) := by
    refine Real.sqrt_le_sqrt ?_
    have hlog_le : Real.log (4 / β) ≤ Real.log (8 / β) :=
      Real.log_le_log (div_pos (by norm_num) hβ) (div_le_div_of_nonneg_right (by norm_num) hβ.le)
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [hlog8_pos]
  have hterm2 : 4 * Real.log (8 / β) / (ε * m) ≤ Real.sqrt (Real.log (8 / β) / m) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : 16 * Real.log (8 / β) ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hmβ
    rw [div_pow, div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith [mul_le_mul_of_nonneg_left h1 hlog8_pos.le]
  refine (MeasureTheory.measure_mono fun v hv => ?_).trans
    (twoPartyInnerProductProtocol_outputLaw_error_gt_le hm hε0 x y hβ)
  have hbound : (Real.exp ε + 1) / (Real.exp ε - 1) *
      (Real.sqrt (Real.log (4 / β) / (2 * m)) + 4 * Real.log (8 / β) / (ε * m)) ≤
      8 / ε * Real.sqrt (Real.log (8 / β) / m) := by
    calc (Real.exp ε + 1) / (Real.exp ε - 1) *
            (Real.sqrt (Real.log (4 / β) / (2 * m)) + 4 * Real.log (8 / β) / (ε * m))
        ≤ (4 / ε) * (Real.sqrt (Real.log (8 / β) / m) + Real.sqrt (Real.log (8 / β) / m)) :=
          mul_le_mul hcoef (add_le_add hterm1 hterm2) (by positivity) (by positivity)
      _ = 8 / ε * Real.sqrt (Real.log (8 / β) / m) := by ring
  exact lt_of_le_of_lt hbound hv

/-! ### Ratio-bounded sources and inner-product anticoncentration -/

/-- A distribution `μ` on `Fin m → Bool` is `ε`-Hamming-ratio-bounded when flipping any single bit
changes its probability mass by at most a factor of `exp ε` [Vadhan2016, §9.3, p. 76]. -/
@[expose] def HammingRatioBounded (ε : ℝ) {m : ℕ} (μ : PMF (Fin m → Bool)) : Prop :=
  ∀ ⦃x x' : Fin m → Bool⦄, HammingAdjacent x x' → μ x ≤ ENNReal.ofReal (Real.exp ε) * μ x'

private theorem hammingRatioBounded_eps_nonneg {m : ℕ} {ε : ℝ} {μ : PMF (Fin m → Bool)}
    (hμ : HammingRatioBounded ε μ) : 0 ≤ ε := by
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  have h := hμ (HammingAdjacent.refl x₀)
  have h1 : (1 : ℝ) ≤ Real.exp ε := by
    have hpos : (0 : ℝ) < (μ x₀).toReal := ENNReal.toReal_pos hx₀ (μ.apply_ne_top x₀)
    have hr : (μ x₀).toReal ≤ Real.exp ε * (μ x₀).toReal := by ennreal_to_real using h
    nlinarith
  exact Real.one_le_exp_iff.mp h1

private theorem hammingRatioBounded_apply_ne_zero {m : ℕ} {ε : ℝ} {μ : PMF (Fin m → Bool)}
    (hμ : HammingRatioBounded ε μ) (x : Fin m → Bool) : μ x ≠ 0 := by
  have hstep : ∀ (k : ℕ) (u v : Fin m → Bool), hammingDist u v ≤ k → μ u ≠ 0 → μ v ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro u v hle hu
      rwa [← hammingDist_eq_zero.mp (Nat.le_zero.mp hle)]
    | succ k ih =>
      intro u v hle hu
      by_cases huv : u = v
      · rwa [← huv]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
        let w := Function.update u i (v i)
        have hwu : HammingAdjacent u w := hammingAdjacent_update u i (v i)
        have hw0 : μ w ≠ 0 := fun hw => by
          have h := hμ hwu
          rw [hw, mul_zero] at h
          exact hu (le_antisymm h zero_le)
        have hdist : hammingDist w v < hammingDist u v := by
          refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hji : j = i
            · subst hji
              simp [w] at hj
            · simpa only [w, Function.update_of_ne hji] using hj
          · intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j => w j ≠ v j) :=
              hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            simp [w] at hi_mem
        exact ih w v (by omega) hw0
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  exact hstep (hammingDist x₀ x) x₀ x le_rfl hx₀

private theorem hammingAdjacent_cons_tail {m : ℕ} (b : Bool) {x x' : Fin m → Bool}
    (h : HammingAdjacent x x') :
    HammingAdjacent (Fin.cons (α := fun _ => Bool) b x) (Fin.cons (α := fun _ => Bool) b x') := by
  rw [hammingAdjacent_iff_hammingDist_le_one] at h ⊢
  have hcard : hammingDist (Fin.cons (α := fun _ => Bool) b x)
      (Fin.cons (α := fun _ => Bool) b x') = hammingDist x x' := by
    simp only [hammingDist, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.card_filter,
      ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  exact hcard.le.trans h

private theorem hammingAdjacent_cons_head {m : ℕ} (b b' : Bool) (x : Fin m → Bool) :
    HammingAdjacent (Fin.cons (α := fun _ => Bool) b x)
      (Fin.cons (α := fun _ => Bool) b' x) := by
  rw [hammingAdjacent_iff_hammingDist_le_one]
  simp only [hammingDist, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.card_filter,
    ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
  split_ifs <;> omega

private theorem ratio_to_bias_mem_Icc {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ Real.exp ε * b) (hba : b ≤ Real.exp ε * a) :
    1 / (Real.exp ε + 1) ≤ a / (a + b) ∧ a / (a + b) ≤ Real.exp ε / (Real.exp ε + 1) := by
  have hsum : 0 < a + b := add_pos ha hb
  rw [div_le_div_iff₀ (by positivity) hsum, div_le_div_iff₀ hsum (by positivity)]
  constructor <;> nlinarith [Real.exp_pos ε]

private theorem norm_add_exp_neg_I_le {q₀ q₁ a θ : ℝ} (hq : q₀ + q₁ = 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hq0 : a ≤ q₀) (hq1 : q₀ ≤ 1 - a) :
    ‖(q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))‖ ≤
      1 - a * (1 - a) * (1 - Real.cos θ) := by
  set d := a * (1 - a) * (1 - Real.cos θ)
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hd0 : 0 ≤ d := mul_nonneg (mul_nonneg ha0 (by linarith)) (by linarith)
  have hd_le : d ≤ 1 / 2 := by
    have ha_prod : a * (1 - a) ≤ 1 / 4 := by nlinarith
    have h1c : 1 - Real.cos θ ≤ 2 := by linarith
    nlinarith
  have hnorm_sq : ‖(q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))‖ ^ 2 =
      1 - 2 * q₀ * q₁ * (1 - Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) =
        Complex.cos θ - Complex.sin θ * Complex.I := by
      rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg]
    rw [hexp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, sub_zero,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_im, mul_one, zero_sub, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    have h1 : q₀ ^ 2 + q₁ ^ 2 + 2 * q₀ * q₁ = 1 := by nlinarith [hq]
    nlinarith
  have hq_prod : a * (1 - a) ≤ q₀ * q₁ := by
    have hq1_eq : q₁ = 1 - q₀ := by linarith
    rw [hq1_eq]
    nlinarith
  have hsq_le : ‖(q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))‖ ^ 2 ≤ (1 - d) ^ 2 := by
    rw [hnorm_sq]
    have h2 : 2 * d ≤ 2 * q₀ * q₁ * (1 - Real.cos θ) := by
      dsimp only [d]
      nlinarith
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hsq_le

private theorem norm_sq_add_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]

private theorem two_point_char_step {p₀ p₁ q₀ q₁ a θ : ℝ} (hp : p₀ + p₁ = 1) (hq : q₀ + q₁ = 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hp0 : a ≤ p₀) (hp1 : p₀ ≤ 1 - a) (hq0 : a ≤ q₀)
    (hq1 : q₀ ≤ 1 - a) (z₀ z₁ : ℂ) :
    q₀ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * z₁‖ ^ 2 +
        q₁ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * Complex.exp (Complex.I * θ) * z₁‖ ^ 2 ≤
      (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) * (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) := by
  have hp0_nn : 0 ≤ p₀ := le_trans ha0 hp0
  have hp1_ge : a ≤ p₁ := by linarith
  have hp1_nn : 0 ≤ p₁ := le_trans ha0 hp1_ge
  have hnorm (w : ℂ) (hw : ‖w‖ = 1) :
      ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * w * z₁‖ ^ 2 = p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
        2 * p₀ * p₁ * (starRingEnd ℂ w * (z₀ * starRingEnd ℂ z₁)).re := by
    rw [norm_sq_add_complex, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp0_nn, Real.norm_of_nonneg hp1_nn, hw, mul_one, mul_pow, mul_pow]
    simp only [map_mul, Complex.conj_ofReal]
    have heq : (p₀ : ℂ) * z₀ * ((p₁ : ℂ) * starRingEnd ℂ w * starRingEnd ℂ z₁) =
        ((p₀ * p₁ : ℝ) : ℂ) * (starRingEnd ℂ w * (z₀ * starRingEnd ℂ z₁)) := by
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul]
    ring
  have h1 := hnorm 1 norm_one
  simp only [mul_one, map_one, one_mul] at h1
  have h2 := hnorm (Complex.exp (Complex.I * θ)) (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_conj]
    simp [mul_comm]
  rw [hconj_exp] at h2
  have havg : q₀ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * z₁‖ ^ 2 +
      q₁ * ‖(p₀ : ℂ) * z₀ + (p₁ : ℂ) * Complex.exp (Complex.I * θ) * z₁‖ ^ 2 =
      p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
        2 * p₀ * p₁ * (((q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))) *
          (z₀ * starRingEnd ℂ z₁)).re := by
    rw [h1, h2, add_mul, Complex.add_re, Complex.re_ofReal_mul, mul_assoc (q₁ : ℂ),
      Complex.re_ofReal_mul]
    linear_combination (p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2) * hq
  set d := a * (1 - a) * (1 - Real.cos θ)
  have hd0 : 0 ≤ d := mul_nonneg (mul_nonneg ha0 (by linarith)) (sub_nonneg.mpr (Real.cos_le_one θ))
  have hd_le : d ≤ 1 / 2 := by
    have ha_prod : a * (1 - a) ≤ 1 / 4 := by nlinarith
    have h1c : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    nlinarith [Real.cos_le_one θ]
  have hcross : (((q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))) *
      (z₀ * starRingEnd ℂ z₁)).re ≤ (1 - d) * ((‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) / 2) := by
    refine ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj])).trans
      (mul_le_mul (norm_add_exp_neg_I_le (θ := θ) hq ha0 ha1 hq0 hq1)
        (by nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖)]) (by positivity) (by linarith))
  rw [havg]
  calc p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
          2 * p₀ * p₁ * (((q₀ : ℂ) + (q₁ : ℂ) * Complex.exp (-(Complex.I * θ))) *
            (z₀ * starRingEnd ℂ z₁)).re
      ≤ p₀ ^ 2 * ‖z₀‖ ^ 2 + p₁ ^ 2 * ‖z₁‖ ^ 2 +
          2 * p₀ * p₁ * ((1 - d) * ((‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) / 2)) := by gcongr
    _ = p₀ * (1 - p₁ * d) * ‖z₀‖ ^ 2 + p₁ * (1 - p₀ * d) * ‖z₁‖ ^ 2 := by
        linear_combination (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) * hp
    _ ≤ (1 - a * d) * (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) := by
        have h1' : 1 - p₁ * d ≤ 1 - a * d := by nlinarith
        have h2' : 1 - p₀ * d ≤ 1 - a * d := by nlinarith
        nlinarith [mul_nonneg hp0_nn (sq_nonneg ‖z₀‖), mul_nonneg hp1_nn (sq_nonneg ‖z₁‖)]
    _ = (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) * (p₀ * ‖z₀‖ ^ 2 + p₁ * ‖z₁‖ ^ 2) := by
        dsimp only [d]
        ring

private theorem boolInnerProduct_cons {m : ℕ} (b c : Bool) (x y : Fin m → Bool) :
    boolInnerProduct (Fin.cons (α := fun _ => Bool) b x) (Fin.cons (α := fun _ => Bool) c y) =
      (if b = true ∧ c = true then 1 else 0) + boolInnerProduct x y := by
  simp only [boolInnerProduct, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_fin_succ_bool {m : ℕ} {β : Type*} [AddCommMonoid β]
    (f : (Fin (m + 1) → Bool) → β) :
    ∑ x : Fin (m + 1) → Bool, f x =
      (∑ x' : Fin m → Bool, f (Fin.cons (α := fun _ => Bool) false x')) +
        ∑ x' : Fin m → Bool, f (Fin.cons (α := fun _ => Bool) true x') := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

private theorem sum_pmf_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, μ x = 1 := by
  simpa only [tsum_fintype] using μ.tsum_coe

private theorem one_sub_inv_exp_add_one (ε : ℝ) :
    1 - 1 / (Real.exp ε + 1) = Real.exp ε / (Real.exp ε + 1) := by
  have hden : Real.exp ε + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Tail marginal of a `HammingRatioBounded ε` distribution on `Fin (m + 1) → Bool` after
integrating out coordinate `0`. -/
private noncomputable def tailMarginal {m : ℕ} (ν : PMF (Fin (m + 1) → Bool)) :
    PMF (Fin m → Bool) :=
  PMF.ofFintype
    (fun y' => ν (Fin.cons (α := fun _ => Bool) false y') +
      ν (Fin.cons (α := fun _ => Bool) true y'))
    (by rw [Finset.sum_add_distrib, ← sum_fin_succ_bool (fun y => ν y), sum_pmf_eq_one])

private theorem hammingRatioBounded_tailMarginal {m : ℕ} {ε : ℝ} {ν : PMF (Fin (m + 1) → Bool)}
    (hν : HammingRatioBounded ε ν) : HammingRatioBounded ε (tailMarginal ν) := fun _ _ hy => by
  simp only [tailMarginal, PMF.ofFintype_apply, mul_add]
  exact add_le_add (hν (hammingAdjacent_cons_tail false hy))
    (hν (hammingAdjacent_cons_tail true hy))

private noncomputable def headMass {m : ℕ} (μ : PMF (Fin (m + 1) → Bool)) (b : Bool) : ℝ≥0∞ :=
  ∑ x' : Fin m → Bool, μ (Fin.cons (α := fun _ => Bool) b x')

private theorem headMass_ne_zero {m : ℕ} {ε : ℝ} {μ : PMF (Fin (m + 1) → Bool)}
    (hμ : HammingRatioBounded ε μ) (b : Bool) : headMass μ b ≠ 0 := fun h0 =>
  hammingRatioBounded_apply_ne_zero hμ _
    ((Finset.sum_eq_zero_iff.mp h0) (fun _ => false) (Finset.mem_univ _))

private theorem headMass_ne_top {m : ℕ} (μ : PMF (Fin (m + 1) → Bool)) (b : Bool) :
    headMass μ b ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => μ.apply_ne_top _

private noncomputable def headCond {m : ℕ} {ε : ℝ} {μ : PMF (Fin (m + 1) → Bool)}
    (hμ : HammingRatioBounded ε μ) (b : Bool) : PMF (Fin m → Bool) :=
  PMF.ofFintype (fun x' => μ (Fin.cons (α := fun _ => Bool) b x') / headMass μ b) (by
    rw [← ENNReal.sum_div]
    exact ENNReal.div_self (headMass_ne_zero hμ b) (headMass_ne_top μ b))

private theorem hammingRatioBounded_headCond {m : ℕ} {ε : ℝ} {μ : PMF (Fin (m + 1) → Bool)}
    (hμ : HammingRatioBounded ε μ) (b : Bool) : HammingRatioBounded ε (headCond hμ b) :=
  fun _ _ hx => by
    simp only [headCond, PMF.ofFintype_apply, div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_left (hμ (hammingAdjacent_cons_tail b hx)) _

private theorem headMass_toReal_sum {m : ℕ} (μ : PMF (Fin (m + 1) → Bool)) :
    (headMass μ false).toReal + (headMass μ true).toReal = 1 := by
  rw [← ENNReal.toReal_add (headMass_ne_top μ false) (headMass_ne_top μ true), headMass, headMass,
    ← sum_fin_succ_bool (fun x => μ x), sum_pmf_eq_one, ENNReal.toReal_one]

private theorem headMass_toReal_mem_Icc {m : ℕ} {ε : ℝ} {μ : PMF (Fin (m + 1) → Bool)}
    (hμ : HammingRatioBounded ε μ) :
    1 / (Real.exp ε + 1) ≤ (headMass μ false).toReal ∧
      (headMass μ false).toReal ≤ 1 - 1 / (Real.exp ε + 1) := by
  have hnt (b : Bool) : headMass μ b ≠ ⊤ := headMass_ne_top μ b
  have hrat (b : Bool) : headMass μ b ≤ ENNReal.ofReal (Real.exp ε) * headMass μ (!b) :=
    (Finset.sum_le_sum fun x' _ => hμ (hammingAdjacent_cons_head b (!b) x')).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hb := ratio_to_bias_mem_Icc
    (ENNReal.toReal_pos (headMass_ne_zero hμ false) (hnt false))
    (ENNReal.toReal_pos (headMass_ne_zero hμ true) (hnt true))
    (by ennreal_to_real using hrat false) (by ennreal_to_real using hrat true)
  rwa [headMass_toReal_sum, div_one, ← one_sub_inv_exp_add_one] at hb

private theorem innerProduct_charFun_sq_step {m : ℕ} {ε : ℝ} {μ ν : PMF (Fin (m + 1) → Bool)}
    (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν) (θ : ℝ)
    (ih : ∀ {μ' ν' : PMF (Fin m → Bool)}, HammingRatioBounded ε μ' → HammingRatioBounded ε ν' →
      ∑ y : Fin m → Bool, (ν' y).toReal *
          ‖∑ x : Fin m → Bool, ((μ' x).toReal : ℂ) *
            Complex.exp (Complex.I * θ * (boolInnerProduct x y : ℂ))‖ ^ 2 ≤
        (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ m) :
    ∑ y : Fin (m + 1) → Bool, (ν y).toReal *
        ‖∑ x : Fin (m + 1) → Bool, ((μ x).toReal : ℂ) *
          Complex.exp (Complex.I * θ * (boolInnerProduct x y : ℂ))‖ ^ 2 ≤
      (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ (m + 1) := by
  have hε : 0 ≤ ε := hammingRatioBounded_eps_nonneg hμ
  set a : ℝ := 1 / (Real.exp ε + 1)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Real.one_le_exp hε])
  have ha_coef : a ^ 2 * (1 - a) = Real.exp ε / (Real.exp ε + 1) ^ 3 := by
    rw [one_sub_inv_exp_add_one]
    dsimp only [a]
    field_simp [(by positivity : Real.exp ε + 1 ≠ 0)]
  have hp_b := headMass_toReal_mem_Icc hμ
  let f (b : Bool) (y' : Fin m → Bool) : ℂ := ∑ x' : Fin m → Bool,
    ((headCond hμ b x').toReal : ℂ) * Complex.exp (Complex.I * θ * (boolInnerProduct x' y' : ℂ))
  have hμ_fac (b : Bool) (x' : Fin m → Bool) :
      (μ (Fin.cons (α := fun _ => Bool) b x')).toReal =
        (headMass μ b).toReal * (headCond hμ b x').toReal := by
    simp only [headCond, PMF.ofFintype_apply, ENNReal.toReal_div]
    rw [mul_div_cancel₀ _ (ENNReal.toReal_pos (headMass_ne_zero hμ b) (headMass_ne_top μ b)).ne']
  have hT (c : Bool) (y' : Fin m → Bool) :
      ∑ x : Fin (m + 1) → Bool, ((μ x).toReal : ℂ) *
          Complex.exp (Complex.I * θ *
            (boolInnerProduct x (Fin.cons (α := fun _ => Bool) c y') : ℂ)) =
        ((headMass μ false).toReal : ℂ) * f false y' +
          ((headMass μ true).toReal : ℂ) *
            (if c then Complex.exp (Complex.I * θ) else 1) * f true y' := by
    rw [sum_fin_succ_bool]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun x' _ => ?_
    · simp only [hμ_fac, boolInnerProduct_cons, Bool.false_eq_true, false_and, ↓reduceIte,
        zero_add, Complex.ofReal_mul, mul_assoc]
    · cases c <;> simp only [hμ_fac, boolInnerProduct_cons, Bool.false_eq_true, and_false, and_self,
        ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Complex.exp_add,
        Complex.ofReal_mul] <;> ring
  have hpt (y' : Fin m → Bool) :
      (ν (Fin.cons (α := fun _ => Bool) false y')).toReal *
          ‖((headMass μ false).toReal : ℂ) * f false y' +
            ((headMass μ true).toReal : ℂ) * f true y'‖ ^ 2 +
        (ν (Fin.cons (α := fun _ => Bool) true y')).toReal *
          ‖((headMass μ false).toReal : ℂ) * f false y' +
            ((headMass μ true).toReal : ℂ) * Complex.exp (Complex.I * θ) * f true y'‖ ^ 2 ≤
        (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) * (tailMarginal ν y').toReal *
          ((headMass μ false).toReal * ‖f false y'‖ ^ 2 +
            (headMass μ true).toReal * ‖f true y'‖ ^ 2) := by
    have hw0 := ENNReal.toReal_pos (hammingRatioBounded_apply_ne_zero hν
      (Fin.cons (α := fun _ => Bool) false y')) (ν.apply_ne_top _)
    have hw1 := ENNReal.toReal_pos (hammingRatioBounded_apply_ne_zero hν
      (Fin.cons (α := fun _ => Bool) true y')) (ν.apply_ne_top _)
    have hw_eq : (tailMarginal ν y').toReal =
        (ν (Fin.cons (α := fun _ => Bool) false y')).toReal +
          (ν (Fin.cons (α := fun _ => Bool) true y')).toReal := by
      simp only [tailMarginal, PMF.ofFintype_apply,
        ENNReal.toReal_add (ν.apply_ne_top _) (ν.apply_ne_top _)]
    have hw_pos : 0 < (tailMarginal ν y').toReal := by linarith
    have hq_b := ratio_to_bias_mem_Icc hw0 hw1
      (by ennreal_to_real using hν (hammingAdjacent_cons_head false true y'))
      (by ennreal_to_real using hν (hammingAdjacent_cons_head true false y'))
    rw [← hw_eq, ← one_sub_inv_exp_add_one] at hq_b
    have hstep := mul_le_mul_of_nonneg_left (two_point_char_step (θ := θ) (headMass_toReal_sum μ)
      (by rw [← add_div, ← hw_eq, div_self hw_pos.ne'])
      ha0 ha1 hp_b.1 hp_b.2 hq_b.1 hq_b.2 (f false y') (f true y')) hw_pos.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hw_pos.ne', ← mul_assoc,
      mul_div_cancel₀ _ hw_pos.ne'] at hstep
    linarith
  rw [sum_fin_succ_bool, ← Finset.sum_add_distrib]
  have hfac_nn : 0 ≤ 1 - a ^ 2 * (1 - a) * (1 - Real.cos θ) := by
    have : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    have : a ^ 2 * (1 - a) ≤ 1 / 4 := by nlinarith
    nlinarith [Real.cos_le_one θ]
  calc ∑ y' : Fin m → Bool, _
      ≤ (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) *
          ((headMass μ false).toReal * (∑ y', (tailMarginal ν y').toReal * ‖f false y'‖ ^ 2) +
            (headMass μ true).toReal * (∑ y', (tailMarginal ν y').toReal * ‖f true y'‖ ^ 2)) :=
        (Finset.sum_le_sum fun y' _ => by
          simpa only [hT false y', hT true y', Bool.false_eq_true, ↓reduceIte, mul_one] using
            hpt y').trans_eq (by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring)
    _ ≤ (1 - a ^ 2 * (1 - a) * (1 - Real.cos θ)) *
          ((headMass μ false).toReal *
              (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ m +
            (headMass μ true).toReal *
              (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (ih (hammingRatioBounded_headCond hμ false)
            (hammingRatioBounded_tailMarginal hν)) ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_left (ih (hammingRatioBounded_headCond hμ true)
            (hammingRatioBounded_tailMarginal hν)) ENNReal.toReal_nonneg)) hfac_nn
    _ = (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ (m + 1) := by
        rw [ha_coef, ← add_mul, headMass_toReal_sum, one_mul, ← pow_succ']

/-- **Inductive `L²` characteristic-function contraction for independent `HammingRatioBounded`
sources:** if `μ` and `ν` are independent `ε`-Hamming-ratio-bounded distributions on
`Fin m → Bool`, then for every real frequency `θ`,
`𝔼_{Y ~ ν} |𝔼_{X ~ μ} [exp (i θ ⟨X, Y⟩)]|² ≤ (1 - (exp ε / (exp ε + 1)³) (1 - cos θ)) ^ m`. -/
theorem innerProduct_charFun_sq_le {m : ℕ} {ε : ℝ} {μ ν : PMF (Fin m → Bool)}
    (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν) (θ : ℝ) :
    ∑ y : Fin m → Bool, (ν y).toReal *
        ‖∑ x : Fin m → Bool, ((μ x).toReal : ℂ) *
          Complex.exp (Complex.I * θ * (boolInnerProduct x y : ℂ))‖ ^ 2 ≤
      (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ m := by
  induction m with
  | zero =>
    have h0 (x y : Fin 0 → Bool) : boolInnerProduct x y = 0 := by simp [boolInnerProduct]
    simp only [h0, Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one, pow_zero]
    rw [← Complex.ofReal_sum, Probability.PMF.sum_toReal, Complex.ofReal_one, norm_one, one_pow,
      Finset.sum_congr rfl fun _ _ => mul_one _, Probability.PMF.sum_toReal]
  | succ m ih => exact innerProduct_charFun_sq_step hμ hν θ ih

private theorem norm_innerProduct_charFun_le {m : ℕ} {ε : ℝ} {μ ν : PMF (Fin m → Bool)}
    (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν) (θ : ℝ) :
    ‖∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
        Complex.exp (Complex.I * θ * (boolInnerProduct x y : ℂ))‖ ≤
      Real.exp (-(m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) * (1 - Real.cos θ) / 2) := by
  let g (y : Fin m → Bool) : ℂ :=
    ∑ x : Fin m → Bool, ((μ x).toReal : ℂ) *
      Complex.exp (Complex.I * θ * (boolInnerProduct x y : ℂ))
  have hrew : (∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
      Complex.exp (Complex.I * θ * (boolInnerProduct x y : ℂ))) =
      ∑ y : Fin m → Bool, ((ν y).toReal : ℂ) * g y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have htri : ‖∑ y : Fin m → Bool, ((ν y).toReal : ℂ) * g y‖ ≤
      ∑ y : Fin m → Bool, (ν y).toReal * ‖g y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hcs : (∑ y : Fin m → Bool, (ν y).toReal * ‖g y‖) ^ 2 ≤
      ∑ y : Fin m → Bool, (ν y).toReal * ‖g y‖ ^ 2 := by
    simpa only [Probability.PMF.expect] using
      Probability.PMF.sq_expect_le_expect_sq ν (fun y => ‖g y‖)
  have h1sub : 1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ) ≤
      Real.exp (-(Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ))) := by
    linarith [Real.add_one_le_exp (-(Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)))]
  have hnn : 0 ≤ 1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ) := by
    have hε : 0 ≤ ε := hammingRatioBounded_eps_nonneg hμ
    have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hsq : 4 * Real.exp ε ≤ (Real.exp ε + 1) ^ 2 := by nlinarith [sq_nonneg (Real.exp ε - 1)]
    have hcube : (Real.exp ε + 1) ^ 2 ≤ (Real.exp ε + 1) ^ 3 := by nlinarith
    have hfrac : Real.exp ε / (Real.exp ε + 1) ^ 3 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hcos : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    have hcos_nn : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hprod : Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ) ≤ (1 / 4) * 2 :=
      mul_le_mul hfrac hcos hcos_nn (by norm_num)
    linarith
  have hsq : ‖∑ y : Fin m → Bool, ((ν y).toReal : ℂ) * g y‖ ^ 2 ≤
      Real.exp (-(m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) * (1 - Real.cos θ) / 2) ^ 2 := by
    calc ‖∑ y : Fin m → Bool, ((ν y).toReal : ℂ) * g y‖ ^ 2
        ≤ (∑ y : Fin m → Bool, (ν y).toReal * ‖g y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ ∑ y : Fin m → Bool, (ν y).toReal * ‖g y‖ ^ 2 := hcs
      _ ≤ (1 - Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ)) ^ m :=
          innerProduct_charFun_sq_le hμ hν θ
      _ ≤ Real.exp (-(Real.exp ε / (Real.exp ε + 1) ^ 3 * (1 - Real.cos θ))) ^ m :=
          pow_le_pow_left₀ hnn h1sub m
      _ = Real.exp (-(m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) * (1 - Real.cos θ) / 2) ^ 2 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
  rw [hrew]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq

private theorem sum_exp_mod_eq {k : ℕ} (hk : 0 < k) (n s : ℕ) :
    (∑ r : Fin k,
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((n : ℂ) - s) / k)) =
      if n % k = s % k then (k : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - s) / k)
  have hpow (r : Fin k) :
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((n : ℂ) - s) / k) = ζ ^ r.val := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun r => ζ ^ r)]
  have hζk : ζ ^ k = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I * ((n : ℂ) - s) / k) =
        (((n : ℤ) - (s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      push_cast
      field_simp [hkC]
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - (s : ℤ))
  by_cases hmod : n % k = s % k
  · rw [ite_eq_left hmod]
    have hdvd : (k : ℤ) ∣ (n : ℤ) - (s : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact_mod_cast hmod
    obtain ⟨q, hq⟩ := hdvd
    have hζ1 : ζ = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((n : ℂ) - s) / k =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hqC : (n : ℂ) - (s : ℂ) = (k : ℂ) * (q : ℂ) := by exact_mod_cast hq
        rw [hqC]
        field_simp [hkC]
      rw [show ζ = Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) from by simp only [ζ, harg]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · rw [ite_eq_right hmod]
    have hζne1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hq' : ((n : ℤ) - (s : ℤ) : ℂ) = ((q * (k : ℤ) : ℤ) : ℂ) := by
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        have hmul := congrArg (· * (k : ℂ)) hq
        rw [div_mul_cancel₀ _ hkC] at hmul
        have hcancel : (n : ℂ) - (s : ℂ) = (q : ℂ) * (k : ℂ) :=
          mul_left_cancel₀ h2pi (by linear_combination hmul)
        push_cast
        exact hcancel
      have hqZ : (n : ℤ) - (s : ℤ) = q * (k : ℤ) := by exact_mod_cast hq'
      have hmod' : (n : ℤ) % (k : ℤ) = (s : ℤ) % (k : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        exact ⟨q, by linarith⟩
      exact hmod (by exact_mod_cast hmod')
    rw [geom_sum_eq hζne1, hζk, sub_self, zero_div]

private theorem one_sub_cos_two_pi_div_ge {k r : ℕ} (hk : 0 < k) (hr2 : r < k) :
    8 * (((min r (k - r) : ℕ) : ℝ) / k) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * r / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcos_eq : 1 - Real.cos (2 * Real.pi * r / k) =
      2 * Real.sin (Real.pi * r / k) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi * r / k)
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * r / k)
    rw [show 2 * Real.pi * r / k = 2 * (Real.pi * r / k) by ring, h]
    linarith
  rw [hcos_eq]
  set u : ℕ := min r (k - r)
  have hu_le : (u : ℝ) ≤ (k : ℝ) / 2 := by
    have : 2 * u ≤ k := by omega
    cast_linarith
  have hsin_eq : Real.sin (Real.pi * r / k) = Real.sin (Real.pi * u / k) := by
    by_cases hle : r ≤ k - r
    · simp only [u, Nat.min_eq_left hle]
    · simp only [u, Nat.min_eq_right (le_of_not_ge hle), Nat.cast_sub hr2.le]
      rw [show Real.pi * ((k : ℝ) - r) / k = Real.pi - Real.pi * r / k by field_simp [hk'.ne'],
        Real.sin_pi_sub]
  rw [hsin_eq]
  have harg_nn : 0 ≤ Real.pi * u / k := by positivity
  have harg_le : Real.pi * u / k ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hk' two_pos]
    nlinarith [Real.pi_pos]
  have hjord := Real.mul_le_sin harg_nn harg_le
  have hsimp : 2 / Real.pi * (Real.pi * u / k) = 2 * ((u : ℝ) / k) := by
    field_simp [Real.pi_ne_zero, hk'.ne']
  rw [hsimp] at hjord
  have hsq_le := pow_le_pow_left₀ (by positivity) hjord 2
  nlinarith

private theorem mod_prob_fourier_eq {m k : ℕ} (hk : 0 < k) (μ ν : PMF (Fin m → Bool)) (s : ℕ) :
    (((μ.bind fun x => ν.map fun y => boolInnerProduct x y % k).toOuterMeasure
        {r | r = s % k}).toReal : ℂ) =
      (1 / (k : ℂ)) * ∑ r : Fin k,
        Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (s : ℂ) / k)) *
          ∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * r.val / k : ℝ) : ℂ) *
              (boolInnerProduct x y : ℂ)) := by
  rw [Probability.PMF.toOuterMeasure_bind_toReal]
  simp only [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_apply_toReal,
    Set.mem_preimage, Set.mem_ofPred_eq]
  have hlhs : ∑ x : Fin m → Bool, (μ x).toReal *
        (∑ y : Fin m → Bool, if boolInnerProduct x y % k = s % k then (ν y).toReal else 0) =
      ∑ y : Fin m → Bool, ∑ x : Fin m → Bool,
        (ν y).toReal * (μ x).toReal * (if boolInnerProduct x y % k = s % k then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hlhs, Complex.ofReal_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hswap : (1 / (k : ℂ)) * ∑ r : Fin k,
        Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (s : ℂ) / k)) *
          ∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * r.val / k : ℝ) : ℂ) *
              (boolInnerProduct x y : ℂ)) =
      ∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
        ((1 / (k : ℂ)) * ∑ r : Fin k,
          Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) *
            ((boolInnerProduct x y : ℂ) - s) / k)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (s : ℂ) / k)) *
        Complex.exp (Complex.I * ((2 * Real.pi * r.val / k : ℝ) : ℂ) *
          (boolInnerProduct x y : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) *
          ((boolInnerProduct x y : ℂ) - s) / k) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (1 / (k : ℂ)) * ((ν y).toReal : ℂ) * ((μ x).toReal : ℂ) * hexp
  rw [hswap]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [sum_exp_mod_eq hk]
  split_ifs
  · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp [hkC]
  · simp

private theorem mod_prob_sub_inv_le_sum {m k : ℕ} [NeZero k] {ε : ℝ}
    {μ ν : PMF (Fin m → Bool)} (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν)
    (s : ℕ) :
    |((μ.bind fun x => ν.map fun y => boolInnerProduct x y % k).toOuterMeasure
          {r | r = s % k}).toReal - 1 / (k : ℝ)| ≤
      (1 / (k : ℝ)) * ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
        Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) *
          (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) := by
  have hk : 0 < k := NeZero.pos k
  have hzero_term :
      Complex.exp (-(2 * Real.pi * Complex.I * ((0 : Fin k).val : ℂ) * (s : ℂ) / k)) *
        ∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (0 : Fin k).val / k : ℝ) : ℂ) *
            (boolInnerProduct x y : ℂ)) = 1 := by
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one]
    rw [← Finset.sum_mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      Probability.PMF.sum_toReal, Probability.PMF.sum_toReal, Complex.ofReal_one, mul_one]
  have hdiff : ((((μ.bind fun x => ν.map fun y => boolInnerProduct x y % k).toOuterMeasure
        {r | r = s % k}).toReal - 1 / (k : ℝ) : ℝ) : ℂ) =
      (1 / (k : ℂ)) * ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
        Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (s : ℂ) / k)) *
          ∑ y : Fin m → Bool, ∑ x : Fin m → Bool, ((ν y).toReal * (μ x).toReal : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * r.val / k : ℝ) : ℂ) *
              (boolInnerProduct x y : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      mod_prob_fourier_eq hk μ ν s, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k)),
      hzero_term, mul_add, mul_one, add_sub_cancel_left]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, one_div, norm_inv,
    Complex.norm_natCast, ← one_div]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_))
    (by positivity)
  have hphase : ‖Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (s : ℂ) / k))‖ = 1 := by
    have harg : -(2 * Real.pi * Complex.I * (r.val : ℂ) * (s : ℂ) / k) =
        ((-(2 * Real.pi * r.val * s / k) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hphase, one_mul]
  refine (norm_innerProduct_charFun_le hμ hν (2 * Real.pi * r.val / k)).trans
    (Real.exp_le_exp.mpr ?_)
  have hcos := one_sub_cos_two_pi_div_ge hk r.isLt
  have hc_nn : 0 ≤ (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) := by positivity
  nlinarith

/-- **Modulo-`k` inner-product extractor for independent `HammingRatioBounded` sources**
([Vadhan2016, §9.3, Theorem 9.4 proof sketch, p. 76]): for every `m : ℕ`, `0 < k`, `ε : ℝ`,
independent `ε`-Hamming-ratio-bounded sources `μ, ν` on `Fin m → Bool`, and every residue
`s : Fin k`, the probability that `⟨X, Y⟩ mod k = s` deviates from `1 / k` by at most
`exp (-4 * m * (exp ε / (exp ε + 1) ^ 3) / k ^ 2)`. -/
theorem innerProduct_mod_dist_le {m k : ℕ} (hk : 0 < k) {ε : ℝ}
    {μ ν : PMF (Fin m → Bool)} (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν)
    (s : Fin k) :
    |((μ.bind fun x => ν.map fun y => boolInnerProduct x y % k).toOuterMeasure
          {r | r = s.val}).toReal - 1 / (k : ℝ)| ≤
      Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) / (k : ℝ) ^ 2) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbase := mod_prob_sub_inv_le_sum (k := k) hμ hν s.val
  rw [Nat.mod_eq_of_lt s.isLt] at hbase
  refine hbase.trans ?_
  have hterm (r : Fin k) (hr : r ∈ (Finset.univ : Finset (Fin k)).erase 0) :
      Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) *
        (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) ≤
      Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) / (k : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hr1 : 1 ≤ min r.val (k - r.val) := by
      have hne : r.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hr).1
      omega
    have hmin_ge : (1 : ℝ) ≤ ((min r.val (k - r.val) : ℕ) : ℝ) := by exact_mod_cast hr1
    have hsq : 1 / (k : ℝ) ^ 2 ≤ (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hc_nn : 0 ≤ 4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) := by positivity
    rw [show -4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) / (k : ℝ) ^ 2 =
        -(4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) * (1 / (k : ℝ) ^ 2)) by ring]
    nlinarith
  calc (1 / (k : ℝ)) * ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
          Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) *
            (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2)
      ≤ (1 / (k : ℝ)) * ∑ _r ∈ (Finset.univ : Finset (Fin k)).erase 0,
          Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (((Finset.univ : Finset (Fin k)).erase 0).card : ℝ) / k *
          Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) / (k : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 1 * Real.exp (-4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3) / (k : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ((div_le_one hk').mpr ?_) (Real.exp_pos _).le
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    _ = _ := one_mul _

private theorem sum_erase_zero_le_two_mul_Icc (c : ℝ) (k : ℕ) [NeZero k] :
    ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
        Real.exp (-c * (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) ≤
      2 * ∑ u ∈ Finset.Icc 1 (k / 2), Real.exp (-c * ((u : ℝ) / k) ^ 2) := by
  let S₁ : Finset (Fin k) :=
    ((Finset.univ : Finset (Fin k)).erase 0).filter fun r => r.val ≤ k - r.val
  let S₂ : Finset (Fin k) :=
    ((Finset.univ : Finset (Fin k)).erase 0).filter fun r => ¬ r.val ≤ k - r.val
  have hsplit : ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
      Real.exp (-c * (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) =
      (∑ r ∈ S₁, Real.exp (-c * ((r.val : ℝ) / k) ^ 2)) +
      ∑ r ∈ S₂, Real.exp (-c * (((k - r.val : ℕ) : ℝ) / k) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin k => r.val ≤ k - r.val)]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.min_eq_left (Finset.mem_filter.mp hr).2]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.min_eq_right (le_of_not_ge (Finset.mem_filter.mp hr).2)]
  rw [hsplit, two_mul]
  refine add_le_add ?_ ?_
  · have himg : ∑ r ∈ S₁, Real.exp (-c * ((r.val : ℝ) / k) ^ 2) =
        ∑ u ∈ S₁.image Fin.val, Real.exp (-c * ((u : ℝ) / k) ^ 2) :=
      (Finset.sum_image (f := fun u : ℕ => Real.exp (-c * ((u : ℝ) / k) ^ 2))
        fun _ _ _ _ h => Fin.ext h).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ => (Real.exp_pos _).le)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hne : r.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1
    have hle := (Finset.mem_filter.mp hr).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have himg : ∑ r ∈ S₂, Real.exp (-c * (((k - r.val : ℕ) : ℝ) / k) ^ 2) =
        ∑ u ∈ S₂.image (fun r : Fin k => k - r.val), Real.exp (-c * ((u : ℝ) / k) ^ 2) :=
      (Finset.sum_image (f := fun u : ℕ => Real.exp (-c * ((u : ℝ) / k) ^ 2))
        fun (a : Fin k) _ (b : Fin k) _ h => Fin.ext (by
          have ha := a.isLt
          have hb := b.isLt
          omega)).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ => (Real.exp_pos _).le)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hgt := not_le.mp (Finset.mem_filter.mp hr).2
    have hlt := r.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem sum_inv_sub_inv_Icc_le (L N : ℕ) :
    ∑ u ∈ Finset.Icc (L + 1) N, (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) ≤ 1 / (L : ℝ) := by
  by_cases hLN : L + 1 ≤ N
  · have hbij : ∑ u ∈ Finset.Icc (L + 1) N, (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) =
        ∑ i ∈ Finset.range (N - L), (1 / ((L + i : ℕ) : ℝ) - 1 / ((L + (i + 1) : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun u _ => u - (L + 1)) (fun u hu => ?_) (fun u hu v hv h => ?_)
        (fun i hi => ⟨L + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by
          have hi' := Finset.mem_range.mp hi
          omega⟩, by omega⟩) (fun u hu => ?_)
      · have := Finset.mem_Icc.mp hu
        exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_Icc.mp hu
        have := Finset.mem_Icc.mp hv
        omega
      · have := Finset.mem_Icc.mp hu
        have h1 : u - 1 = L + (u - (L + 1)) := by omega
        have h2 : u = L + (u - (L + 1) + 1) := by omega
        exact congrArg₂ (fun (a b : ℕ) => (1 : ℝ) / (a : ℝ) - 1 / (b : ℝ)) h1 h2
    rw [hbij, Finset.sum_range_sub' (fun i => 1 / ((L + i : ℕ) : ℝ))]
    simp only [add_zero]
    linarith [show (0 : ℝ) ≤ 1 / ((L + (N - L) : ℕ) : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty hLN, Finset.sum_empty]
    positivity

private theorem sum_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (k : ℕ) [NeZero k] :
    (1 / (k : ℝ)) * ∑ r ∈ (Finset.univ : Finset (Fin k)).erase 0,
        Real.exp (-c * (((min r.val (k - r.val) : ℕ) : ℝ) / k) ^ 2) ≤
      4 / Real.sqrt c + 2 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set L : ℕ := Nat.ceil ((k : ℝ) / Real.sqrt c)
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have htail (u : ℕ) (hu : 2 ≤ u) :
      Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤
        ((k : ℝ) ^ 2 / c) * (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) := by
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have hinv : Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤ 1 / (c * ((u : ℝ) / k) ^ 2) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * ((u : ℝ) / k) ^ 2)])
    have hsub : 1 / ((u : ℝ) ^ 2) ≤ 1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ) := by
      have hu1 : (0 : ℝ) < (u : ℝ) - 1 := by cast_linarith
      rw [Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one,
        div_sub_div _ _ hu1.ne' hu_pos.ne', one_mul, mul_one,
        show (u : ℝ) - ((u : ℝ) - 1) = 1 by ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact (hinv.trans_eq (by field_simp [hc.ne', hk'.ne', hu_pos.ne'])).trans
      (mul_le_mul_of_nonneg_left hsub (by positivity))
  have hsum_Icc : ∑ u ∈ Finset.Icc 1 (k / 2), Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤
      2 * (k : ℝ) / Real.sqrt c + 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (k / 2)) (· ≤ L)]
    have hhead : ∑ u ∈ (Finset.Icc 1 (k / 2)).filter (· ≤ L),
        Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤ (L : ℝ) :=
      (Finset.sum_le_sum fun u _ => Real.exp_le_one_iff.mpr (by
        have : 0 ≤ c * ((u : ℝ) / k) ^ 2 := by positivity
        linarith)).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card
            (s := (Finset.Icc 1 (k / 2)).filter (· ≤ L)) (t := Finset.Icc 1 L)
            fun u hu => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1,
              (Finset.mem_filter.mp hu).2⟩)
    have htail_sum : ∑ u ∈ (Finset.Icc 1 (k / 2)).filter (fun u => ¬ u ≤ L),
        Real.exp (-c * ((u : ℝ) / k) ^ 2) ≤ (k : ℝ) / Real.sqrt c := by
      calc _ ≤ ∑ u ∈ Finset.Icc (L + 1) (k / 2), Real.exp (-c * ((u : ℝ) / k) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
              omega) fun _ _ _ => (Real.exp_pos _).le
        _ ≤ ((k : ℝ) ^ 2 / c) *
              ∑ u ∈ Finset.Icc (L + 1) (k / 2), (1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun u hu => htail u (by
              have := (Finset.mem_Icc.mp hu).1
              omega)
        _ ≤ ((k : ℝ) ^ 2 / c) * (Real.sqrt c / k) :=
            mul_le_mul_of_nonneg_left ((sum_inv_sub_inv_Icc_le L (k / 2)).trans <| by
              rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < L by omega)) hk']
              linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hc)).mp
                (Nat.le_ceil ((k : ℝ) / Real.sqrt c))]) (by positivity)
        _ = (k : ℝ) / Real.sqrt c := by
            have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
            field_simp [hc.ne', hk'.ne', (Real.sqrt_pos.mpr hc).ne']
            nlinarith
    linarith [hhead, htail_sum, Nat.ceil_lt_add_one (a := (k : ℝ) / Real.sqrt c) (by positivity),
      show 2 * (k : ℝ) / Real.sqrt c = (k : ℝ) / Real.sqrt c + (k : ℝ) / Real.sqrt c by ring]
  exact (mul_le_mul_of_nonneg_left ((sum_erase_zero_le_two_mul_Icc c k).trans
    (mul_le_mul_of_nonneg_left hsum_Icc zero_le_two)) (by positivity)).trans_eq (by
      field_simp [hk'.ne']
      ring)

/-- **Log-free point-mass anticoncentration for inner products of independent
`HammingRatioBounded` sources:** for every `m ≠ 0`, `ε : ℝ`, independent
`ε`-Hamming-ratio-bounded sources `μ, ν` on `Fin m → Bool`, and every `s : ℕ`,
`Pr[⟨X, Y⟩ = s] ≤ 2 * √((exp ε + 1) ^ 3 / (exp ε * m))`. -/
theorem innerProduct_eq_le {m : ℕ} (hm : m ≠ 0) {ε : ℝ} {μ ν : PMF (Fin m → Bool)}
    (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν) (s : ℕ) :
    ((μ.bind fun x => ν.map fun y => boolInnerProduct x y).toOuterMeasure {r | r = s}).toReal ≤
      2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m)) := by
  by_cases hs : m < s
  · have hzero : (μ.bind fun x => ν.map fun y => boolInnerProduct x y).toOuterMeasure
        {r | r = s} = 0 := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]
      intro x
      rw [PMF.toOuterMeasure_map_apply, show (fun y => boolInnerProduct x y) ⁻¹' {r | r = s} = ∅ by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact (Nat.lt_of_le_of_lt (boolInnerProduct_le x y) hs).ne,
        MeasureTheory.measure_empty, mul_zero]
    rw [hzero, ENNReal.toReal_zero]
    positivity
  have hsm : s ≤ m := not_lt.mp hs
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  set c : ℝ := 4 * (m : ℝ) * (Real.exp ε / (Real.exp ε + 1) ^ 3)
  have hc : 0 < c := by positivity
  have hsqrt_eq : 4 / Real.sqrt c = 2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m)) := by
    rw [show c = 4 * (Real.exp ε * m / (Real.exp ε + 1) ^ 3) by
          dsimp only [c]
          ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < Real.exp ε * m)).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (Real.exp ε + 1) ^ 3)).ne']
    ring
  rw [← hsqrt_eq]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let k : ℕ := max (m + 1) (Nat.ceil (3 / δ))
  have hk_gt : m < k := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le m) hk_gt
  have : NeZero k := ⟨hk_pos.ne'⟩
  have h3k : 3 / (k : ℝ) ≤ δ := by
    have hk_ge : 3 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (m + 1) (Nat.ceil (3 / δ)))
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
    linarith [(div_le_iff₀ hδ).mp hk_ge]
  have hmod_eq :
      (μ.bind fun x => ν.map fun y => boolInnerProduct x y).toOuterMeasure {r | r = s} =
      (μ.bind fun x => ν.map fun y => boolInnerProduct x y % k).toOuterMeasure {r | r = s % k} := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun x => congrArg (μ x * ·) ?_
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine congrArg ν.toOuterMeasure (Set.ext fun y => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (boolInnerProduct_le x y) hk_gt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt hsm hk_gt)]
  have hbound :
      ((μ.bind fun x => ν.map fun y => boolInnerProduct x y % k).toOuterMeasure
          {r | r = s % k}).toReal - 1 / (k : ℝ) ≤
        4 / Real.sqrt c + 2 / (k : ℝ) := by
    refine ((abs_le.mp (mod_prob_sub_inv_le_sum (k := k) hμ hν s)).2.trans_eq ?_).trans
      (sum_exp_neg_sq_le hc k)
    congr 1
    refine Finset.sum_congr rfl fun r _ => by
      congr 1
      dsimp only [c]
      ring
  rw [hmod_eq]
  linarith [show 1 / (k : ℝ) + 2 / (k : ℝ) = 3 / (k : ℝ) by ring]

/-- **Log-free interval anticoncentration for inner products of independent `HammingRatioBounded`
sources:** for every `m ≠ 0`, `ε : ℝ`, independent `ε`-Hamming-ratio-bounded sources `μ, ν` on
`Fin m → Bool`, center `c : ℝ`, and radius `0 ≤ r`,
`Pr[|⟨X, Y⟩ - c| ≤ r] ≤ (2 * r + 1) * (2 * √((exp ε + 1) ^ 3 / (exp ε * m)))`. -/
theorem innerProduct_abs_sub_le {m : ℕ} (hm : m ≠ 0) {ε : ℝ} {μ ν : PMF (Fin m → Bool)}
    (hμ : HammingRatioBounded ε μ) (hν : HammingRatioBounded ε ν) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((μ.bind fun x => ν.map fun y => boolInnerProduct x y).toOuterMeasure
        {k | |(k : ℝ) - c| ≤ r}).toReal ≤
      (2 * r + 1) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m))) := by
  classical
  set P := μ.bind fun x => ν.map fun y => boolInnerProduct x y
  set K : Finset ℕ := (Finset.range (m + 1)).filter fun k => |(k : ℝ) - c| ≤ r
  have hKcard : (K.card : ℝ) ≤ 2 * r + 1 := by
    rcases K.eq_empty_or_nonempty with hE | hNE
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      linarith
    · let lo := K.min' hNE
      let hi := K.max' hNE
      have hle : lo ≤ hi := Finset.min'_le K hi (Finset.max'_mem K hNE)
      have hcard : K.card ≤ hi - lo + 1 := by
        have h1 := Finset.card_le_card (s := K) (t := Finset.Icc lo hi) fun k hk =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
        rw [Nat.card_Icc] at h1
        omega
      have hlo_ge : c - r ≤ (lo : ℝ) := by
        linarith [(abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem K hNE)).2).1]
      have hhi_le : (hi : ℝ) ≤ c + r := by
        linarith [(abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem K hNE)).2).2]
      have hcardR : (K.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      rw [Nat.cast_sub hle] at hcardR
      linarith
  have hP_le : (P.toOuterMeasure {k | |(k : ℝ) - c| ≤ r}).toReal ≤
      ∑ k ∈ K, (P.toOuterMeasure {j | j = k}).toReal := by
    have hsub : P.toOuterMeasure {k | |(k : ℝ) - c| ≤ r} ≤
        ∑ k ∈ K, P.toOuterMeasure {j | j = k} := by
      have h1 : P.toOuterMeasure {k | |(k : ℝ) - c| ≤ r} =
          P.toOuterMeasure (⋃ k ∈ K, {j : ℕ | j = k}) := by
        rw [Probability.PMF.toOuterMeasure_congr_on_support P]
        intro k hk
        rw [PMF.mem_support_bind_iff] at hk
        obtain ⟨x, _, hkx⟩ := hk
        rw [PMF.mem_support_map_iff] at hkx
        obtain ⟨y, _, rfl⟩ := hkx
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, K, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => ⟨boolInnerProduct x y,
            ⟨Nat.lt_succ_of_le (boolInnerProduct_le x y), h⟩, rfl⟩,
          fun ⟨j, hj, hjeq⟩ => hjeq ▸ hj.2⟩
      rw [h1]
      exact MeasureTheory.measure_biUnion_finset_le K _
    ennreal_to_real using hsub
  calc (P.toOuterMeasure {k | |(k : ℝ) - c| ≤ r}).toReal
      ≤ ∑ k ∈ K, (P.toOuterMeasure {j | j = k}).toReal := hP_le
    _ ≤ ∑ _k ∈ K, (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m))) :=
        Finset.sum_le_sum fun k _ => innerProduct_eq_le hm hμ hν k
    _ = (K.card : ℝ) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * r + 1) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m))) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)

/-! ### Theorem 9.4(2): Two-party `(ε, 0)`-DP lower bound for inner product -/

namespace BroadcastProtocol

variable {Rand Msg Out : Type*} {m r : ℕ}

/-- Joint `(transcript, input)` law for a 2-party protocol under a uniform independent prior on
`Fin 2 → Fin m → Bool` [Vadhan2016, §9.3, Theorem 9.4(2) proof, p. 76]. -/
@[expose] noncomputable def twoPartyUniformJoint
    (P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r) :
    PMF ((Fin r → Fin 2 → Msg) × (Fin 2 → Fin m → Bool)) :=
  (Probability.PMF.uniformOfFintype (Fin 2 → Fin m → Bool)).bind fun x =>
    (P.transcriptLaw x).map (·, x)

/-- Per-party consistency mass `q_k(u) = Pr_{ρ_k}[Consistent t k u ρ_k]` for a 2-party protocol
on `Fin m → Bool`. -/
@[expose] noncomputable def twoPartyConsistencyMass
    (P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r)
    (t : Fin r → Fin 2 → Msg) (k : Fin 2) (u : Fin m → Bool) : ℝ≥0∞ :=
  (P.randLaw k).toOuterMeasure {ρ_k | P.Consistent t k u ρ_k}

private theorem twoPartyUniformJoint_map_fst
    (P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r) :
    P.twoPartyUniformJoint.map Prod.fst =
      (Probability.PMF.uniformOfFintype (Fin 2 → Fin m → Bool)).bind P.transcriptLaw := by
  simp only [twoPartyUniformJoint, PMF.map_bind, PMF.map_comp]
  exact congrArg _ (funext fun x => PMF.map_id (P.transcriptLaw x))

private theorem sum_twoPartyConsistencyMass_ne_zero
    (P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r)
    {t : Fin r → Fin 2 → Msg}
    (ht : t ∈ (P.twoPartyUniformJoint.map Prod.fst).support) (k : Fin 2) :
    ∑ u : Fin m → Bool, P.twoPartyConsistencyMass t k u ≠ 0 := by
  have hm : (P.twoPartyUniformJoint.map Prod.fst) t ≠ 0 := ht
  rw [P.twoPartyUniformJoint_map_fst, PMF.bind_apply, tsum_fintype] at hm
  intro hzero
  have hu0 : ∀ u, P.twoPartyConsistencyMass t k u = 0 := fun u =>
    Finset.sum_eq_zero_iff.mp hzero u (Finset.mem_univ u)
  apply hm
  refine Finset.sum_eq_zero fun x _ => ?_
  have hprod0 : ∏ j : Fin 2, P.twoPartyConsistencyMass t j (x j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (hu0 (x k))
  rw [BroadcastProtocol.transcriptLaw_apply_eq_prod]
  change (Probability.PMF.uniformOfFintype (Fin 2 → Fin m → Bool) x) *
      (∏ j : Fin 2, P.twoPartyConsistencyMass t j (x j)) = 0
  rw [hprod0, mul_zero]

/-- Conditional marginal distribution of party `k`'s `m`-bit input given an observable transcript
`t ∈ Supp(T)` under a uniform prior [Vadhan2016, §9.3, Theorem 9.4(2), Item 1]. -/
@[expose] noncomputable def twoPartyPosterior
    (P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r)
    (t : Fin r → Fin 2 → Msg)
    (ht : t ∈ (P.twoPartyUniformJoint.map Prod.fst).support) (k : Fin 2) :
    PMF (Fin m → Bool) :=
  PMF.ofFintype
    (fun u => P.twoPartyConsistencyMass t k u /
      ∑ v : Fin m → Bool, P.twoPartyConsistencyMass t k v)
    (by
      have hne0 := P.sum_twoPartyConsistencyMass_ne_zero ht k
      have hneT : ∑ v : Fin m → Bool, P.twoPartyConsistencyMass t k v ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.sum_div, ENNReal.div_self hne0 hneT])

/-- **Item 1 of Vadhan Theorem 9.4(2) (conditional independence of `X` and `Y` given `T = t`):**
for any `r`-round interactive 2-party protocol `P` on uniform inputs `(X, Y) ∈ Bool^m × Bool^m` and
any observable transcript `t ∈ Supp(T)`, the conditional law `(X, Y) | T = t` is the independent
product `PMF.pi (P.twoPartyPosterior t ht)` [Vadhan2016, §9.3, p. 76]. -/
theorem conditionalSnd_twoPartyUniformJoint_eq_pi
    (P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r)
    {t : Fin r → Fin 2 → Msg}
    (ht : t ∈ (P.twoPartyUniformJoint.map Prod.fst).support) :
    Probability.PMF.conditionalSnd P.twoPartyUniformJoint t =
      Probability.PMF.pi (P.twoPartyPosterior t ht) := by
  have hmarg : (P.twoPartyUniformJoint.map Prod.fst) t =
      (Fintype.card (Fin 2 → Fin m → Bool) : ℝ≥0∞)⁻¹ *
        ∏ k : Fin 2, ∑ u : Fin m → Bool, P.twoPartyConsistencyMass t k u := by
    rw [P.twoPartyUniformJoint_map_fst, PMF.bind_apply, tsum_fintype]
    simp only [Probability.PMF.uniformOfFintype_apply, ← Finset.mul_sum,
      BroadcastProtocol.transcriptLaw_apply_eq_prod]
    congr 1
    exact (Fintype.prod_sum fun k u => P.twoPartyConsistencyMass t k u).symm
  ext x
  rw [Probability.PMF.conditionalSnd_apply _ t ht, Probability.PMF.pi_apply]
  have hjoint : P.twoPartyUniformJoint (t, x) =
      (Fintype.card (Fin 2 → Fin m → Bool) : ℝ≥0∞)⁻¹ *
        ∏ k : Fin 2, P.twoPartyConsistencyMass t k (x k) := by
    rw [twoPartyUniformJoint, PMF.bind_apply, tsum_eq_single x fun y hy => by
      simp [PMF.map_apply, Ne.symm hy]]
    simp only [Probability.PMF.uniformOfFintype_apply, PMF.map_apply]
    rw [tsum_eq_single t fun u hu => ite_eq_right fun h => hu (congrArg Prod.fst h).symm]
    simp only [↓reduceIte, BroadcastProtocol.transcriptLaw_apply_eq_prod]
    rfl
  rw [hjoint, hmarg]
  have hc0 : (Fintype.card (Fin 2 → Fin m → Bool) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hcT : (Fintype.card (Fin 2 → Fin m → Bool) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [ENNReal.mul_div_mul_left _ _ hc0 hcT]
  have hprod : ∏ k : Fin 2, P.twoPartyPosterior t ht k (x k) =
      (∏ k : Fin 2, P.twoPartyConsistencyMass t k (x k)) /
        ∏ k : Fin 2, ∑ u : Fin m → Bool, P.twoPartyConsistencyMass t k u := by
    simp only [twoPartyPosterior, PMF.ofFintype_apply, div_eq_mul_inv, Finset.prod_mul_distrib]
    congr 1
    exact (ENNReal.prod_inv_distrib fun k _ _ _ _ =>
      Or.inr (ENNReal.sum_ne_top.mpr fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _)).symm
  exact hprod.symm

end BroadcastProtocol

/-- **Item 2 of Vadhan Theorem 9.4(2) (posterior Hamming-ratio bound / Santha–Vazirani property):**
under pure `(ε, 0)`-multiparty DP for `HammingAdjacent`, for every observable transcript
`t ∈ Supp(T)` and each party `k : Fin 2`, the posterior `P.twoPartyPosterior t ht k` satisfies
`HammingRatioBounded ε` [Vadhan2016, §9.3, p. 76]. -/
theorem MultipartyDifferentiallyPrivate.twoPartyPosterior_hammingRatioBounded
    {Rand Msg Out : Type*} {m r : ℕ}
    {P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg Out r} {ε : ℝ}
    (hP : MultipartyDifferentiallyPrivate HammingAdjacent P ε 0)
    {t : Fin r → Fin 2 → Msg}
    (ht : t ∈ (P.twoPartyUniformJoint.map Prod.fst).support) (k : Fin 2) :
    HammingRatioBounded ε (P.twoPartyPosterior t ht k) := by
  have htdp : DifferentiallyPrivate (PartyAdjacent HammingAdjacent k) P.transcriptLaw ε 0 := by
    have hmap := (hP k).map PartyComplView.transcript
    simpa only [← BroadcastProtocol.transcriptLaw_eq_map_viewLaw] using hmap
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 2 → Fin m → Bool, P.transcriptLaw x₀ t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hm : (P.twoPartyUniformJoint.map Prod.fst) t = 0 := by
      rw [P.twoPartyUniformJoint_map_fst, PMF.bind_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun x _ => by rw [hall x, mul_zero]
    exact ht hm
  rw [BroadcastProtocol.transcriptLaw_apply_eq_prod] at hx₀
  set C : ℝ≥0∞ := ∏ j ∈ Finset.univ.erase k, P.twoPartyConsistencyMass t j (x₀ j)
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    Finset.prod_ne_zero_iff.mp hx₀ j (Finset.mem_univ j)
  have hCT : C ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => Probability.PMF.toOuterMeasure_ne_top _ _
  intro u u' huu'
  have hupd (v : Fin m → Bool) :
      P.transcriptLaw (Function.update x₀ k v) t = P.twoPartyConsistencyMass t k v * C := by
    rw [BroadcastProtocol.transcriptLaw_apply_eq_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rfl
  have hadj : PartyAdjacent HammingAdjacent k (Function.update x₀ k u) (Function.update x₀ k u') :=
    ⟨by simpa only [Function.update_self] using huu',
      fun j hj => by simp only [Function.update_of_ne hj]⟩
  have h1 := DifferentiallyPrivate.iff_apply_le.mp htdp hadj t
  rw [hupd u, hupd u', ← mul_assoc] at h1
  have hq := (ENNReal.mul_le_mul_iff_left hC0 hCT).mp h1
  simp only [BroadcastProtocol.twoPartyPosterior, PMF.ofFintype_apply, div_eq_mul_inv]
  rw [← mul_assoc]
  exact mul_le_mul_left hq _

/-- **Distributional two-party DP lower bound on uniform Boolean inputs** ([Vadhan2016, §9.3,
Theorem 9.4(2) proof, p. 76]): for every `m ≠ 0`, `r`-round interactive `(ε, 0)`-multiparty DP
protocol `P` under `HammingAdjacent`, and `0 ≤ α`, the joint probability (over independent uniform
`X, Y ∈ Bool^m` and protocol randomness) that `P`'s output lies within `α` of
`normalizedInnerProduct X Y` is at most
`(2 * α * m + 1) * (2 * √((exp ε + 1) ^ 3 / (exp ε * m)))`. -/
theorem MultipartyDifferentiallyPrivate.twoPartyUniformJoint_innerProduct_error_le
    {Rand Msg : Type*} {m r : ℕ} (hm : m ≠ 0)
    {P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg ℝ r} {ε : ℝ}
    (hP : MultipartyDifferentiallyPrivate HammingAdjacent P ε 0) {α : ℝ} (hα : 0 ≤ α) :
    (P.twoPartyUniformJoint.toOuterMeasure
        {p | |P.output p.fst - normalizedInnerProduct (p.snd 0) (p.snd 1)| ≤ α}).toReal ≤
      (2 * α * m + 1) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  set B : ℝ := (2 * α * m + 1) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m)))
  have hB_nn : 0 ≤ B := by positivity
  rw [← ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hB_nn,
    ← Probability.PMF.bind_conditionalSnd P.twoPartyUniformJoint, PMF.toOuterMeasure_bind_apply]
  calc ∑' t, (P.twoPartyUniformJoint.map Prod.fst) t *
          ((Probability.PMF.conditionalSnd P.twoPartyUniformJoint t).map (t, ·)).toOuterMeasure
            {p | |P.output p.fst - normalizedInnerProduct (p.snd 0) (p.snd 1)| ≤ α}
      ≤ ∑' t, (P.twoPartyUniformJoint.map Prod.fst) t * ENNReal.ofReal B := by
        refine tsum_le_tsum fun t => ?_
        by_cases ht : (P.twoPartyUniformJoint.map Prod.fst) t = 0
        · simp [ht]
        · refine mul_le_mul_right ?_ _
          rw [PMF.toOuterMeasure_map_apply,
            ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hB_nn]
          have hsupp : t ∈ (P.twoPartyUniformJoint.map Prod.fst).support :=
            (PMF.mem_support_iff _ _).mpr ht
          rw [P.conditionalSnd_twoPartyUniformJoint_eq_pi hsupp]
          have hpi_eq : Probability.PMF.pi (P.twoPartyPosterior t hsupp) =
              (P.twoPartyPosterior t hsupp 0).bind fun x =>
                (P.twoPartyPosterior t hsupp 1).map fun y => twoPartyInput x y := by
            have h2 : Probability.PMF.pi (P.twoPartyPosterior t hsupp) =
                Probability.PMF.piFintype (P.twoPartyPosterior t hsupp) := by
              ext z
              simp only [Probability.PMF.pi_apply, Probability.PMF.piFintype_apply]
            exact h2.trans (piFintype_fin2_eq_bind (P.twoPartyPosterior t hsupp))
          rw [hpi_eq]
          have hmap :
              ((P.twoPartyPosterior t hsupp 0).bind fun x =>
                (P.twoPartyPosterior t hsupp 1).map fun y => twoPartyInput x y).toOuterMeasure
                ((t, ·) ⁻¹' {p | |P.output p.fst -
                  normalizedInnerProduct (p.snd 0) (p.snd 1)| ≤ α}) =
              ((P.twoPartyPosterior t hsupp 0).bind fun x =>
                (P.twoPartyPosterior t hsupp 1).map fun y =>
                  boolInnerProduct x y).toOuterMeasure
                {k | |(k : ℝ) - m * P.output t| ≤ α * m} := by
            rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
            refine tsum_congr fun x => congrArg (_ * ·) ?_
            rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
            refine congrArg (P.twoPartyPosterior t hsupp 1).toOuterMeasure (Set.ext fun y => ?_)
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, twoPartyInput_zero, twoPartyInput_one,
              normalizedInnerProduct]
            rw [abs_sub_comm, ← mul_le_mul_iff_right₀ hm',
              show (m : ℝ) * |(boolInnerProduct x y : ℝ) / m - P.output t| =
                |(boolInnerProduct x y : ℝ) - m * P.output t| by
                rw [← abs_of_pos hm', ← abs_mul, abs_of_pos hm', mul_sub,
                  mul_div_cancel₀ _ hm'.ne'],
              mul_comm (m : ℝ) α]
          rw [hmap]
          refine (innerProduct_abs_sub_le hm (hP.twoPartyPosterior_hammingRatioBounded hsupp 0)
            (hP.twoPartyPosterior_hammingRatioBounded hsupp 1) (m * P.output t)
            (mul_nonneg hα hm'.le)).trans_eq ?_
          dsimp only [B]
          ring
    _ = ENNReal.ofReal B := by
        rw [ENNReal.tsum_mul_right, (P.twoPartyUniformJoint.map Prod.fst).tsum_coe, one_mul]

/-- **Non-asymptotic two-party DP inner-product lower bound (general `ε`)** ([Vadhan2016, §9.3,
Theorem 9.4(2), pp. 75–76]): for every `m ≠ 0`, `r`-round interactive `(ε, 0)`-multiparty DP
protocol `P` under `HammingAdjacent`, and `0 ≤ α`, there exist inputs `x, y : Fin m → Bool` on
which `P` achieves additive error at most `α` with probability at most
`(2 * α * m + 1) * (2 * √((exp ε + 1) ^ 3 / (exp ε * m)))`. -/
theorem MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_le
    {Rand Msg : Type*} {m r : ℕ} (hm : m ≠ 0)
    {P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg ℝ r} {ε : ℝ}
    (hP : MultipartyDifferentiallyPrivate HammingAdjacent P ε 0) {α : ℝ} (hα : 0 ≤ α) :
    ∃ x y : Fin m → Bool,
      ((P.outputLaw (twoPartyInput x y)).toOuterMeasure
        {v | |v - normalizedInnerProduct x y| ≤ α}).toReal ≤
        (2 * α * m + 1) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m))) := by
  set B : ℝ := (2 * α * m + 1) * (2 * Real.sqrt ((Real.exp ε + 1) ^ 3 / (Real.exp ε * m)))
  have havg :
      (∑ z : Fin 2 → Fin m → Bool,
        ((P.outputLaw z).toOuterMeasure
          {v | |v - normalizedInnerProduct (z 0) (z 1)| ≤ α}).toReal) /
        (Fintype.card (Fin 2 → Fin m → Bool) : ℝ) ≤ B := by
    have h1 := hP.twoPartyUniformJoint_innerProduct_error_le hm hα
    rw [BroadcastProtocol.twoPartyUniformJoint, Probability.PMF.toOuterMeasure_bind_toReal] at h1
    simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div] at h1
    refine (le_of_eq ?_).trans h1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ =>
      congrArg (· / (Fintype.card (Fin 2 → Fin m → Bool) : ℝ)) ?_
    simp only [BroadcastProtocol.outputLaw, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq]
  by_contra hall
  push Not at hall
  have hstrict : ∀ z : Fin 2 → Fin m → Bool,
      B < ((P.outputLaw z).toOuterMeasure
        {v | |v - normalizedInnerProduct (z 0) (z 1)| ≤ α}).toReal := by
    intro z
    have hz : twoPartyInput (z 0) (z 1) = z := by
      funext k
      fin_cases k <;> rfl
    simpa only [hz] using hall (z 0) (z 1)
  have hsum_gt : (Fintype.card (Fin 2 → Fin m → Bool) : ℝ) * B <
      ∑ z : Fin 2 → Fin m → Bool, ((P.outputLaw z).toOuterMeasure
        {v | |v - normalizedInnerProduct (z 0) (z 1)| ≤ α}).toReal := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun z _ => hstrict z
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin 2 → Fin m → Bool) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact not_lt.mpr ((div_le_iff₀ hcard_pos).mp havg) (by linarith)

/-- **Two-party `(1, 0)`-DP `Ω(1 / √m)` inner-product lower bound** ([Vadhan2016, §9.3,
Theorem 9.4(2), pp. 75–76]): for every `0 < β`, every `m` with `512 / β ^ 2 ≤ m`, and every
`r`-round interactive `(1, 0)`-multiparty DP protocol `P` under `HammingAdjacent`, there exist
inputs `x, y : Fin m → Bool` on which `P` incurs additive error strictly greater than
`β / (32 * √(2 * m))` with probability at least `1 - β`. -/
theorem MultipartyDifferentiallyPrivate.exists_twoParty_innerProduct_error_gt_one
    {Rand Msg : Type*} {m r : ℕ}
    {P : BroadcastProtocol (Fin 2) (Fin m → Bool) Rand Msg ℝ r}
    (hP : MultipartyDifferentiallyPrivate HammingAdjacent P 1 0)
    {β : ℝ} (hβ : 0 < β) (hmβ : 512 / β ^ 2 ≤ m) :
    ∃ x y : Fin m → Bool,
      1 - β ≤ ((P.outputLaw (twoPartyInput x y)).toOuterMeasure
        {v | β / (32 * Real.sqrt (2 * m)) < |v - normalizedInnerProduct x y|}).toReal := by
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmβ
  have hm : m ≠ 0 := Nat.cast_ne_zero.mp hm_pos.ne'
  set α : ℝ := β / (32 * Real.sqrt (2 * m))
  obtain ⟨x, y, hxy⟩ := hP.exists_twoParty_innerProduct_error_le hm (α := α) (by positivity)
  refine ⟨x, y, ?_⟩
  have hexp_lt : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_ge : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt_le :
      2 * Real.sqrt ((Real.exp 1 + 1) ^ 3 / (Real.exp 1 * m)) ≤ 8 * Real.sqrt (2 / (m : ℝ)) := by
    have hfrac : (Real.exp 1 + 1) ^ 3 / (Real.exp 1 * m) ≤ 16 * (2 / (m : ℝ)) := by
      rw [show (16 : ℝ) * (2 / (m : ℝ)) = 32 / (m : ℝ) by ring,
        div_le_div_iff₀ (by positivity) hm_pos]
      have hcube : (Real.exp 1 + 1) ^ 3 ≤ 64 := by
        simpa only [show (4 : ℝ) ^ 3 = 64 by norm_num] using
          pow_le_pow_left₀ (by positivity) (by linarith : Real.exp 1 + 1 ≤ 4) 3
      nlinarith
    calc 2 * Real.sqrt ((Real.exp 1 + 1) ^ 3 / (Real.exp 1 * m))
        ≤ 2 * Real.sqrt (16 * (2 / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac) zero_le_two
      _ = 8 * Real.sqrt (2 / (m : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 16 = 4 by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
  have hterm1 : 2 * α * m * (8 * Real.sqrt (2 / (m : ℝ))) = β / 2 := by
    simp only [α]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [hm_pos.ne', (Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
    rw [Real.sq_sqrt hm_pos.le]
    ring
  have hterm2 : 8 * Real.sqrt (2 / (m : ℝ)) ≤ β / 2 := by
    have h1 : 2 / (m : ℝ) ≤ (β / 16) ^ 2 := by
      rw [div_le_iff₀ hm_pos]
      have h2 := (div_le_iff₀ (sq_pos_of_pos hβ)).mp hmβ
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    linarith
  have hle_beta :
      ((P.outputLaw (twoPartyInput x y)).toOuterMeasure
        {v | |v - normalizedInnerProduct x y| ≤ α}).toReal ≤ β := by
    calc ((P.outputLaw (twoPartyInput x y)).toOuterMeasure
            {v | |v - normalizedInnerProduct x y| ≤ α}).toReal
        ≤ (2 * α * m + 1) * (2 * Real.sqrt ((Real.exp 1 + 1) ^ 3 / (Real.exp 1 * m))) := hxy
      _ ≤ (2 * α * m + 1) * (8 * Real.sqrt (2 / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 2 * α * m * (8 * Real.sqrt (2 / (m : ℝ))) + 8 * Real.sqrt (2 / (m : ℝ)) := by ring
      _ ≤ β := by linarith
  have hcompl := Probability.PMF.toOuterMeasure_toReal_add_compl (P.outputLaw (twoPartyInput x y))
    {v : ℝ | |v - normalizedInnerProduct x y| ≤ α}
  have hset : ({v : ℝ | |v - normalizedInnerProduct x y| ≤ α})ᶜ =
      {v : ℝ | α < |v - normalizedInnerProduct x y|} := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hset] at hcompl
  linarith

/-! ### Non-vacuous concrete witnesses -/

private example :
    MultipartyDifferentiallyPrivate HammingAdjacent
      (twoPartyInnerProductProtocol 4 (ε := 1) one_pos) 1 0 :=
  multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol 4 one_pos

private example (x y : Fin 1024 → Bool) :
    ((twoPartyInnerProductProtocol 1024 (ε := 1) one_pos).outputLaw
        (twoPartyInput x y)).toOuterMeasure
        {v | 8 / 1 * Real.sqrt (Real.log (8 / (1 / 2)) / 1024) <
          |v - normalizedInnerProduct x y|} ≤
      ENNReal.ofReal (1 / 2) := by
  refine twoPartyInnerProductProtocol_outputLaw_error_gt_le_sqrt one_pos le_rfl x y
    (by norm_num) ?_
  have hlog : Real.log (8 / (1 / 2 : ℝ)) ≤ 16 := by
    have h1 : (8 / (1 / 2 : ℝ)) = 16 := by norm_num
    rw [h1]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  norm_num at hlog ⊢
  linarith

private example :
    ∃ x y : Fin 2048 → Bool,
      1 - (1 / 2 : ℝ) ≤
        (((twoPartyInnerProductProtocol 2048 (ε := 1) one_pos).outputLaw
          (twoPartyInput x y)).toOuterMeasure
          {v | (1 / 2 : ℝ) / (32 * Real.sqrt (2 * (2048 : ℕ))) <
            |v - normalizedInnerProduct x y|}).toReal :=
  (multipartyDifferentiallyPrivate_twoPartyInnerProductProtocol 2048
    one_pos).exists_twoParty_innerProduct_error_gt_one (β := 1 / 2) (by norm_num) (by norm_num)

private example :
    |(((Probability.PMF.uniformOfFintype (Fin 4 → Bool)).bind fun x =>
          (Probability.PMF.uniformOfFintype (Fin 4 → Bool)).map fun y =>
            boolInnerProduct x y % 2).toOuterMeasure {r | r = (0 : Fin 2).val}).toReal -
        1 / (2 : ℝ)| ≤
      Real.exp (-4 * (4 : ℝ) * (Real.exp 0 / (Real.exp 0 + 1) ^ 3) / (2 : ℝ) ^ 2) :=
  innerProduct_mod_dist_le (m := 4) (k := 2) two_pos (ε := 0)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) ⟨0, two_pos⟩

end Cslib.Privacy
