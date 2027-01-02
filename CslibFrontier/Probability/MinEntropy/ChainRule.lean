/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Positivity

/-!
# Min-entropy conditioning chain rule and uniform-lifting

This module provides general min-entropy conditioning and smoothing lemmas used in randomness
extractor constructions (such as correlation breakers and sumset extractors):

* **Pointwise min-entropy chain rule** (`minEntropy_map_conditionalSnd_ge_of_apply_ge`):
  conditioning a joint distribution `J : PMF (L × α)` on an observation `ℓ : L` of probability at
  least `δ / |L|` reduces the min-entropy of any marginal `(J.map Prod.snd).map f` by at most
  `log₂ |L| + log₂ (1 / δ)` (compare [DodisOstrovskyReyzinSmith2008], arXiv:cs/0602007v4, §2.4,
  Lemma 2.2, pp. 9-10 / PDF pp. 10-11; proof in Appendix A, pp. 38-39 / PDF pp. 39-40).
* **Low-probability observation bound** (`toOuterMeasure_badLeak_le`): observations with probability
  strictly below `δ / |L|` have total probability at most `δ`.
* **Conditioned distance averaging** (`dist_bind_pair_le_of_compl_le`, `dist_bind_le_of_compl_le`):
  bounding the statistical distance of two mixtures when the conditional distance is at most `ε`
  outside an event of probability at most `δ`.
* **Support-injective min-entropy preservation** (`le_minEntropy_map_of_injOn`): a map injective on
  a distribution's support never decreases min-entropy.
* **Exact uniform-lifting** (`exists_dist_le_and_le_minEntropy_map_of_dist_uniform`): if `A.map f`
  is `γ`-close to uniform on a finite nonempty type `β` (`γ < 1`), there is a distribution `A'`
  within statistical distance `γ` of `A` itself such that `A'.map f` has exact min-entropy at least
  `log₂ |β| + log₂ (1 - γ)`.

## Main results

* `Cslib.Probability.PMF.le_minEntropy_map_of_injOn`: maps injective on the support preserve
  min-entropy lower bounds.
* `Cslib.Probability.PMF.minEntropy_map_conditionalSnd_ge_of_apply_ge`: pointwise min-entropy chain
  rule for `conditionalSnd`.
* `Cslib.Probability.PMF.toOuterMeasure_badLeak_le`: union bound on low-probability observations.
* `Cslib.Probability.PMF.dist_bind_pair_le_of_compl_le`,
  `Cslib.Probability.PMF.dist_bind_le_of_compl_le`: good/bad split averaging for statistical
  distance.
* `Cslib.Probability.PMF.exists_dist_le_and_le_minEntropy_map_of_dist_uniform`: exact lifting of
  closeness to uniform on a marginal back to the ambient distribution.
* `Cslib.Probability.PMF.logb_card_prod`, `Cslib.Probability.PMF.logb_card_fin_fun`,
  `Cslib.Probability.PMF.logb_card_fin_bitString`: base-2 log-cardinality helpers for leakage
  spaces.
* `Cslib.Probability.PMF.CondState`: conditioned product-state engine tracking a transcript
  distribution `μ`, conditionally independent marginals `PX τ`, `PY τ`, and a high-probability
  good transcript event `good`, with deterministic conditioning (`CondState.condY`,
  `CondState.condX`), min-entropy retention (`CondState.condY_minEntropy_Y`,
  `CondState.condX_minEntropy_X`), seed-error preservation (`CondState.condX_seedErrY_le`,
  `CondState.condY_seedErrX_le_of_dist`), and joint statistical-distance readout
  (`CondState.realJoint_readout_le`, `CondState.readoutY_dist_le`,
  `CondState.readout_dist_le_of_dist`).

## References

* [Y. Dodis, R. Ostrovsky, L. Reyzin, A. Smith, *Fuzzy Extractors: How to Generate Strong Keys from
  Biometrics and Other Noisy Data*][DodisOstrovskyReyzinSmith2008], arXiv:cs/0602007v4, §2.4,
  Lemma 2.2 (pp. 9-10 / PDF pp. 10-11; min-entropy chain rule; proof in Appendix A, pp. 38-39 /
  PDF pp. 39-40)
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6, §6.3, Lemma 6.30, p. 192
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped ENNReal

variable {α β L : Type*}

/-- A map that is injective on the support of `p` preserves min-entropy lower bounds. -/
theorem le_minEntropy_map_of_injOn (p : PMF α) {f : α → β} (hf : Set.InjOn f p.support)
    {k : ℝ} (hk : k ≤ minEntropy p) : k ≤ minEntropy (p.map f) := by
  classical
  rw [le_minEntropy_iff] at hk ⊢
  intro b
  by_cases hb : b ∈ (p.map f).support
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    rw [PMF.map_apply, tsum_eq_single a fun a' ha' => ite_eq_right_iff.mpr fun heq =>
      (p.apply_eq_zero_iff a').mpr fun hs => ha' (hf hs ha heq.symm), ite_eq_left rfl]
    exact hk a
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hb, ENNReal.toReal_zero]
    positivity

/-- **Pointwise min-entropy chain rule** for `conditionalSnd`: conditioning a joint law
`J : PMF (L × α)` on an observation `ℓ : L` whose marginal probability is at least `δ / |L|`
reduces the min-entropy of `(J.map Prod.snd).map f` by at most `log₂ |L| + log₂ (1 / δ)`. -/
theorem minEntropy_map_conditionalSnd_ge_of_apply_ge [Fintype L] (J : PMF (L × α))
    (f : α → β) {k δ : ℝ} (hδ : 0 < δ)
    (hk : k ≤ minEntropy ((J.map Prod.snd).map f))
    {ℓ : L} (hℓ : δ / Fintype.card L ≤ ((J.map Prod.fst) ℓ).toReal) :
    k - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ ≤
      minEntropy ((conditionalSnd J ℓ).map f) := by
  classical
  have : Nonempty L := ⟨ℓ⟩
  have hL_pos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hmarg_pos : 0 < ((J.map Prod.fst) ℓ).toReal :=
    lt_of_lt_of_le (div_pos hδ hL_pos) hℓ
  rw [le_minEntropy_iff] at hk ⊢
  intro y
  have henn : (J.map Prod.fst) ℓ * (conditionalSnd J ℓ).map f y ≤
      ((J.map Prod.snd).map f) y := by
    rw [PMF.map_apply f (conditionalSnd J ℓ) y, ← ENNReal.tsum_mul_left, PMF.map_comp,
      PMF.map_apply (f ∘ Prod.snd) J y, tsum_prod']
    refine (tsum_congr fun a => ?_).trans_le
      (le_tsum (f := fun l : L => ∑' a : α, if y = f a then J (l, a) else 0) ℓ)
    split_ifs <;> simp only [marginal_mul_conditionalSnd, mul_zero]
  ennreal_to_real at henn
  have hdiv : (((conditionalSnd J ℓ).map f) y).toReal ≤
      2 ^ (-k) / (δ / Fintype.card L) := by
    calc (((conditionalSnd J ℓ).map f) y).toReal
        ≤ (((J.map Prod.snd).map f) y).toReal / ((J.map Prod.fst) ℓ).toReal :=
          (le_div_iff₀ hmarg_pos).mpr (by linarith)
      _ ≤ 2 ^ (-k) / (δ / Fintype.card L) :=
          div_le_div₀ (by positivity) (hk y) (div_pos hδ hL_pos) hℓ
  have hexp : -(k - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹) =
      (-k) + Real.logb 2 (Fintype.card L) + Real.logb 2 δ⁻¹ := by ring
  refine hdiv.trans_eq ?_
  rw [hexp, Real.rpow_add two_pos, Real.rpow_add two_pos,
    Real.rpow_logb two_pos (by norm_num) hL_pos,
    Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hδ)]
  field_simp

/-- Observations with probability strictly below `δ / |L|` have total probability at most `δ`. -/
theorem toOuterMeasure_badLeak_le [Fintype L] (μ : PMF L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (μ.toOuterMeasure {ℓ | (μ ℓ).toReal < δ / Fintype.card L}).toReal ≤ δ := by
  obtain ⟨ℓ₀, _⟩ := μ.support_nonempty
  have : Nonempty L := ⟨ℓ₀⟩
  have hL_pos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  rw [toOuterMeasure_apply_toReal]
  calc ∑ ℓ, (if ℓ ∈ {ℓ | (μ ℓ).toReal < δ / Fintype.card L} then (μ ℓ).toReal else 0)
      ≤ ∑ _ℓ : L, δ / Fintype.card L := Finset.sum_le_sum fun ℓ _ => by
          split_ifs with h
          exacts [h.le, div_nonneg hδ hL_pos.le]
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hL_pos.ne']

/-- **Good/bad split averaging for paired mixtures**: if two kernels `p, q : L → PMF β` have
distance at most `ε` on every supported outcome in `G`, and `Gᶜ` has probability at most `δ` under
`μ`, then the paired mixtures have statistical distance at most `δ + ε`. -/
theorem dist_bind_pair_le_of_compl_le [Fintype L] [Fintype β] (μ : PMF L) (p q : L → PMF β)
    (G : Set L) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hbad : (μ.toOuterMeasure Gᶜ).toReal ≤ δ)
    (hgood : ∀ ℓ ∈ G, ℓ ∈ μ.support → dist (p ℓ) (q ℓ) ≤ ε) :
    dist (μ.bind fun ℓ => (p ℓ).map (ℓ, ·)) (μ.bind fun ℓ => (q ℓ).map (ℓ, ·)) ≤ δ + ε := by
  classical
  rw [dist_bind_pair]
  calc ∑ ℓ, (μ ℓ).toReal * dist (p ℓ) (q ℓ)
      ≤ ∑ ℓ, (μ ℓ).toReal * ((if ℓ ∈ Gᶜ then 1 else 0) + ε) := by
        refine sum_toReal_mul_mono_support μ fun ℓ hsupp => ?_
        by_cases hG : ℓ ∈ G
        · simpa only [ite_eq_right (Set.notMem_compl_iff.mpr hG), zero_add] using hgood ℓ hG hsupp
        · rw [ite_eq_left (Set.mem_compl hG)]
          linarith [dist_le_one (p ℓ) (q ℓ)]
    _ = (μ.toOuterMeasure Gᶜ).toReal + ε := by
        simp_rw [mul_add, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
          toOuterMeasure_apply_toReal]
        exact congrArg (· + ε) (Finset.sum_congr rfl fun ℓ _ => by by_cases h : ℓ ∈ Gᶜ <;> simp [h])
    _ ≤ δ + ε := by linarith

/-- **Good/bad split averaging for mixtures**: discarding the revealed observation from
`dist_bind_pair_le_of_compl_le` gives `dist (μ.bind p) (μ.bind q) ≤ δ + ε`. -/
theorem dist_bind_le_of_compl_le [Finite L] [Fintype β] (μ : PMF L) (p q : L → PMF β)
    (G : Set L) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hbad : (μ.toOuterMeasure Gᶜ).toReal ≤ δ)
    (hgood : ∀ ℓ ∈ G, ℓ ∈ μ.support → dist (p ℓ) (q ℓ) ≤ ε) :
    dist (μ.bind p) (μ.bind q) ≤ δ + ε := by
  let _ := Fintype.ofFinite L
  exact (dist_bind_right_le_pair μ p q).trans
    (dist_bind_pair_le_of_compl_le μ p q G hε hbad hgood)

/-- **Exact uniform-lifting on a marginal**: if `A.map f` is within statistical distance `γ < 1` of
the uniform distribution on a finite nonempty type `β`, then there exists a distribution `A'`
within statistical distance `γ` of `A` itself whose pushforward `A'.map f` has exact min-entropy
at least `log₂ |β| + log₂ (1 - γ)`. In particular, for `γ ≤ 1 / 2`, `A'.map f` has min-entropy at
least `log₂ |β| - 1`. -/
theorem exists_dist_le_and_le_minEntropy_map_of_dist_uniform [Fintype α] [Fintype β] [Nonempty β]
    (A : PMF α) (f : α → β) {γ : ℝ} (hγ1 : γ < 1)
    (hdist : dist (A.map f) (PMF.uniformOfFintype β) ≤ γ) :
    ∃ A' : PMF α, dist A A' ≤ γ ∧
      Real.logb 2 (Fintype.card β) + Real.logb 2 (1 - γ) ≤ minEntropy (A'.map f) := by
  classical
  set d := dist (A.map f) (PMF.uniformOfFintype β)
  have hd0 : 0 ≤ d := dist_nonneg
  have hd1 : 0 < 1 - d := by linarith
  have hγ_pos : 0 < 1 - γ := by linarith
  have hcard_pos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  set u : ℝ := (Fintype.card β : ℝ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hcard_pos
  -- Rescale each fiber `f⁻¹(y)` by `min 1 (u / (A.map f y).toReal)` so its total mass is
  -- `min ((A.map f y).toReal) u`.
  let w : α → ℝ := fun a =>
    if ((A.map f) (f a)).toReal = 0 then 0
    else (A a).toReal * min 1 (u / ((A.map f) (f a)).toReal)
  have hw_nonneg (a : α) : 0 ≤ w a := by
    dsimp only [w]
    split_ifs <;> positivity
  have hw_le (a : α) : w a ≤ (A a).toReal := by
    dsimp only [w]
    split_ifs
    exacts [ENNReal.toReal_nonneg,
      mul_le_of_le_one_right ENNReal.toReal_nonneg (min_le_left _ _)]
  have hfiber (y : β) :
      (∑ a, if y = f a then w a else 0) = min (((A.map f) y).toReal) u := by
    by_cases hy : ((A.map f) y).toReal = 0
    · rw [hy, min_eq_left hu_pos.le]
      exact Finset.sum_eq_zero fun a _ =>
        ite_eq_right_iff.mpr fun h => by simp only [w, ← h, hy, ↓reduceIte]
    · have hy_pos : 0 < ((A.map f) y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)
      have hterm (a : α) : (if y = f a then w a else 0) =
          (if y = f a then (A a).toReal else 0) * min 1 (u / ((A.map f) y).toReal) := by
        simp +contextual only [eq_comm (a := y) (b := f a), w, hy, ↓reduceIte, ite_mul, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← map_apply_toReal A f y, mul_min_of_nonneg _ _ hy_pos.le,
        mul_one, mul_div_cancel₀ _ hy]
  have hw_sum : ∑ a, w a = 1 - d := by
    calc ∑ a, w a
        = ∑ a, ∑ y : β, if y = f a then w a else 0 := Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ y : β, ∑ a, if y = f a then w a else 0 := Finset.sum_comm
      _ = ∑ y : β, min (((A.map f) y).toReal) u := Finset.sum_congr rfl fun y _ => hfiber y
      _ = ∑ y : β, min (((A.map f) y).toReal) ((PMF.uniformOfFintype β) y).toReal := by
          simp only [PMF.uniformOfFintype_apply_toReal, u]
      _ = 1 - d := sum_min_toReal (A.map f) (PMF.uniformOfFintype β)
  let A' : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (w a / (1 - d))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (hw_nonneg a) hd1.le,
      ← Finset.sum_div, hw_sum, div_self hd1.ne', ENNReal.ofReal_one])
  have hA'_toReal (a : α) : (A' a).toReal = w a / (1 - d) := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hw_nonneg a) hd1.le)]
  refine ⟨A', ?_, ?_⟩
  · rw [dist_eq]
    have hpt (a : α) : |(A a).toReal - (A' a).toReal| ≤
        ((A a).toReal - w a) + (w a / (1 - d) - w a) := by
      have h2 : w a ≤ w a / (1 - d) :=
        (le_div_iff₀ hd1).mpr (mul_le_of_le_one_right (hw_nonneg a) (by linarith only [hd0]))
      rw [hA'_toReal, abs_le]
      constructor <;> linarith only [h2, hw_le a]
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, sum_toReal A, hw_sum, div_self hd1.ne'] at hsum
    linarith
  · rw [le_minEntropy_iff]
    intro y
    have hmap_y : ((A'.map f) y).toReal = min (((A.map f) y).toReal) u / (1 - d) := by
      rw [map_apply_toReal, ← hfiber y, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [hA'_toReal]
    rw [hmap_y]
    calc min (((A.map f) y).toReal) u / (1 - d)
        ≤ u / (1 - d) := div_le_div_of_nonneg_right (min_le_right _ _) hd1.le
      _ ≤ u / (1 - γ) := div_le_div_of_nonneg_left hu_pos.le hγ_pos (by linarith)
      _ = 2 ^ (-(Real.logb 2 (Fintype.card β) + Real.logb 2 (1 - γ))) := by
          rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two,
            Real.rpow_logb two_pos (by norm_num) hcard_pos,
            Real.rpow_logb two_pos (by norm_num) hγ_pos]
          simp only [u, div_eq_mul_inv]

/-! ### Base-2 log-cardinality helpers for leakage spaces -/

/-- `log₂ |A × B| = log₂ |A| + log₂ |B|` for finite nonempty types. -/
theorem logb_card_prod (A B : Type*) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    Real.logb 2 (Fintype.card (A × B)) =
      Real.logb 2 (Fintype.card A) + Real.logb 2 (Fintype.card B) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul
    (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]

/-- `log₂ |Fin r → A| = r * log₂ |A|` for any finite type `A`. -/
theorem logb_card_fin_fun (r : ℕ) (A : Type*) [Fintype A] :
    Real.logb 2 (Fintype.card (Fin r → A)) = (r : ℝ) * Real.logb 2 (Fintype.card A) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]

/-- `log₂ |Fin r → BitString q| = r * q`. -/
theorem logb_card_fin_bitString (r q : ℕ) :
    Real.logb 2 (Fintype.card (Fin r → BitString q)) = (r : ℝ) * q := by
  rw [logb_card_fin_fun, BitString.logb_card]

/-! ### Conditioned product-state engine (`CondState`) -/

/-- A conditioned product state `(μ, PX, PY)` over a transcript type `T`, together with a
high-probability good transcript set `good` whose complement has probability at most `bad`. -/
structure CondState (α β T : Type) where
  -- mono-type: fixed to Type to match PMF/Fintype universe
  /-- Transcript distribution. -/
  μ : PMF T
  /-- Conditional `X`-side distribution given the transcript. -/
  PX : T → PMF α
  /-- Conditional `Y`-side distribution given the transcript. -/
  PY : T → PMF β
  /-- Set of good transcripts on which conditioning invariants hold. -/
  good : Set T
  /-- Upper bound on the probability of the bad-transcript complement `goodᶜ`. -/
  bad : ℝ
  /-- Proof that `μ(goodᶜ) ≤ bad`. -/
  hbad : (μ.toOuterMeasure goodᶜ).toReal ≤ bad

namespace CondState

/-- Joint distribution `(τ, (x, y))` of a conditioned product state. -/
@[expose] noncomputable def joint {α β T : Type} (S : CondState α β T) : PMF (T × (α × β)) :=
  S.μ.bind fun τ => (S.PX τ).bind fun x => (S.PY τ).map fun y => (τ, (x, y))

/-- Membership in the support of `S.joint` yields support membership of `τ`, `x`, and `y`. -/
theorem support_of_mem_joint {α β T : Type} (S : CondState α β T)
    {τ : T} {x : α} {y : β} (hmem : (τ, (x, y)) ∈ S.joint.support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support := by
  dsimp only [joint] at hmem
  supp_cases hmem
  exact ⟨‹_›, ‹_›, ‹_›⟩

/-- Joint distribution `(obs x y, (x, y))` of independent `PX₀` and `PY₀`. -/
@[expose] noncomputable def realJoint {α β T : Type} (PX₀ : PMF α) (PY₀ : PMF β)
    (obs : α → β → T) : PMF (T × (α × β)) :=
  PX₀.bind fun x => PY₀.map fun y => (obs x y, (x, y))

open Classical in
/-- Average distance from uniform of a `Y`-measurable seed over good transcripts. -/
@[expose] noncomputable def seedErrY {α β T Seed : Type} [Fintype T] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (seed : T → β → Seed) : ℝ :=
  ∑ τ, if τ ∈ S.good then
    (S.μ τ).toReal * dist ((S.PY τ).map (seed τ)) (PMF.uniformOfFintype Seed)
  else 0

/-- Swap the roles of `X` and `Y`. -/
@[expose] noncomputable def swap {α β T : Type} (S : CondState α β T) : CondState β α T where
  μ := S.μ
  PX := S.PY
  PY := S.PX
  good := S.good
  bad := S.bad
  hbad := S.hbad

/-- Average distance from uniform of an `X`-measurable seed over good transcripts. -/
@[expose] noncomputable def seedErrX {α β T Seed : Type} [Fintype T] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (seed : T → α → Seed) : ℝ :=
  S.swap.seedErrY seed

/-- Swapping `X` and `Y` swaps the second pair component of `S.joint`. -/
theorem swap_joint {α β T : Type} (S : CondState α β T) :
    S.swap.joint = S.joint.map fun ⟨τ, x, y⟩ => (τ, (y, x)) := by
  dsimp only [swap, joint]
  pmf_swap

/-- Initial unconditioned state on `Unit`. -/
@[expose] noncomputable def init {α β : Type} (PX₀ : PMF α) (PY₀ : PMF β) : CondState α β Unit where
  μ := PMF.pure ()
  PX _ := PX₀
  PY _ := PY₀
  good := Set.univ
  bad := 0
  hbad := by simp

/-- The joint distribution of `init PX₀ PY₀` equals `realJoint PX₀ PY₀ (fun _ _ => ())`. -/
theorem init_joint {α β : Type} (PX₀ : PMF α) (PY₀ : PMF β) :
    (init PX₀ PY₀).joint = realJoint PX₀ PY₀ (fun _ _ => ()) := by
  simp only [init, joint, realJoint, PMF.pure_bind]

open Classical in
/-- Condition the `Y`-side on a deterministic leakage `leak : T → β → L`. -/
@[expose] noncomputable def condY {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    CondState α β (T × L) where
  μ := S.μ.bind fun τ => ((S.PY τ).map (leak τ)).map (τ, ·)
  PX p := S.PX p.1
  PY p := conditionalSnd ((S.PY p.1).map fun y => (leak p.1 y, y)) p.2
  good := {p | p.1 ∈ S.good ∧ δ / Fintype.card L ≤ ((S.PY p.1).map (leak p.1) p.2).toReal}
  bad := S.bad + δ
  hbad := by
    refine (toOuterMeasure_bind_failure_toReal_le S.μ
      (fun τ => ((S.PY τ).map (leak τ)).map (τ, ·)) S.good _ (error := δ) hδ
      fun τ _ hG => ?_).trans (add_le_add S.hbad le_rfl)
    rw [PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_compl, Set.preimage_ofPred_eq, hG, true_and, Set.compl_ofPred,
      not_le] using toOuterMeasure_badLeak_le ((S.PY τ).map (leak τ)) hδ

/-- Conditioning the `Y`-side on `leak` appends `leak τ y` to the transcript of `S.joint`. -/
theorem condY_joint {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (S.condY leak hδ).joint = S.joint.map fun ⟨τ, x, y⟩ => ((τ, leak τ y), (x, y)) := by
  simp only [condY, joint, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  refine congrArg (S.μ.bind ·) (funext fun τ => ?_)
  have h1 := map_fst_map_prodMk (S.PY τ) (leak τ) ▸
    bind_conditionalSnd ((S.PY τ).map fun y => (leak τ y, y))
  calc _ = (S.PX τ).bind fun x => (((S.PY τ).map (leak τ)).bind fun ℓ =>
        (conditionalSnd ((S.PY τ).map fun y => (leak τ y, y)) ℓ).map (ℓ, ·)).map
          fun ⟨ℓ, y⟩ => ((τ, ℓ), (x, y)) := by pmf_swap
    _ = _ := by
        rw [h1]
        pmf_swap

/-- Support membership for `S.condY leak hδ` projects to `S.μ.support`. -/
theorem condY_fst_mem_support {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ)
    {p : T × L} (hp : p ∈ (S.condY leak hδ).μ.support) : p.1 ∈ S.μ.support := by
  simp only [condY, PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hp
  exact hp.1

/-- Support characterization for `S.condY leak hδ`: the transcript matches `leak τ y = ℓ`. -/
theorem condY_support {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ)
    {τ : T} {ℓ : L} (hp : (τ, ℓ) ∈ (S.condY leak hδ).μ.support)
    {x : α} (hx : x ∈ ((S.condY leak hδ).PX (τ, ℓ)).support)
    {y : β} (hy : y ∈ ((S.condY leak hδ).PY (τ, ℓ)).support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support ∧ leak τ y = ℓ := by
  simp only [condY, PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hp
  exact ⟨hp.1, hx, (mem_support_conditionalSnd_map_iff (S.PY τ) (leak τ) hp.2 y).mp hy⟩

/-- Min-entropy retention on the `Y`-side after `condY` on a good, supported transcript. -/
theorem condY_minEntropy_Y {α β T L γ : Type} [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ k : ℝ} (hδ : 0 < δ) (f : β → γ)
    (hY : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PY τ).map f))
    {p : T × L} (hpG : p ∈ (S.condY leak hδ.le).good)
    (hpS : p ∈ (S.condY leak hδ.le).μ.support) :
    k - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ ≤
      minEntropy (((S.condY leak hδ.le).PY p).map f) :=
  minEntropy_map_conditionalSnd_ge_of_apply_ge
    ((S.PY p.1).map fun y => (leak p.1 y, y)) f hδ
    (by simpa only [PMF.map_comp, Function.comp_def] using
      hY p.1 hpG.1 (S.condY_fst_mem_support leak hδ.le hpS))
    (by simpa only [map_fst_map_prodMk] using hpG.2)

/-- Min-entropy preservation on the `X`-side after `condY`. -/
theorem condY_minEntropy_X {α β T L γ : Type} [Fintype L]
    (S : CondState α β T) (leak : T → β → L) {δ k : ℝ} (hδ : 0 ≤ δ) (f : α → γ)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map f))
    {p : T × L} (hpG : p ∈ (S.condY leak hδ).good)
    (hpS : p ∈ (S.condY leak hδ).μ.support) :
    k ≤ minEntropy (((S.condY leak hδ).PX p).map f) :=
  hX p.1 hpG.1 (S.condY_fst_mem_support leak hδ hpS)

/-- Condition the `X`-side on a deterministic leakage `leak : T → α → L`. -/
@[expose] noncomputable def condX {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    CondState α β (T × L) :=
  (S.swap.condY leak hδ).swap

/-- Conditioning the `X`-side on `leak` appends `leak τ x` to the transcript of `S.joint`. -/
theorem condX_joint {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ) :
    (S.condX leak hδ).joint = S.joint.map fun ⟨τ, x, y⟩ => ((τ, leak τ x), (x, y)) := by
  rw [condX, swap_joint, condY_joint, swap_joint, PMF.map_comp, PMF.map_comp]
  rfl

/-- Support characterization for `S.condX leak hδ`: the transcript matches `leak τ x = ℓ`. -/
theorem condX_support {α β T L : Type} [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ)
    {τ : T} {ℓ : L} (hp : (τ, ℓ) ∈ (S.condX leak hδ).μ.support)
    {x : α} (hx : x ∈ ((S.condX leak hδ).PX (τ, ℓ)).support)
    {y : β} (hy : y ∈ ((S.condX leak hδ).PY (τ, ℓ)).support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support ∧ leak τ x = ℓ :=
  let ⟨hτ, hy', hx', hle⟩ := condY_support S.swap leak hδ hp hy hx
  ⟨hτ, hx', hy', hle⟩

/-- Combined support characterization for `condY` followed by `condX`. -/
theorem condYX_support {α β T LY LX : Type} [Fintype LY] [Fintype LX]
    (S : CondState α β T) (leakY : T → β → LY) (leakX : T × LY → α → LX)
    {δY δX : ℝ} (hδY : 0 ≤ δY) (hδX : 0 ≤ δX) {τ : T} {ℓY : LY} {ℓX : LX} {x : α} {y : β}
    (hp : ((τ, ℓY), ℓX) ∈ ((S.condY leakY hδY).condX leakX hδX).μ.support)
    (hx : x ∈ (((S.condY leakY hδY).condX leakX hδX).PX ((τ, ℓY), ℓX)).support)
    (hy : y ∈ (((S.condY leakY hδY).condX leakX hδX).PY ((τ, ℓY), ℓX)).support) :
    τ ∈ S.μ.support ∧ x ∈ (S.PX τ).support ∧ y ∈ (S.PY τ).support ∧
      leakY τ y = ℓY ∧ leakX (τ, ℓY) x = ℓX :=
  let ⟨h1, hx1, hy1, hX⟩ := (S.condY leakY hδY).condX_support leakX hδX hp hx hy
  let ⟨h0, hx0, hy0, hY⟩ := S.condY_support leakY hδY h1 hx1 hy1
  ⟨h0, hx0, hy0, hY, hX⟩

/-- Min-entropy retention on the `X`-side after `condX` on a good, supported transcript. -/
theorem condX_minEntropy_X {α β T L γ : Type} [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ k : ℝ} (hδ : 0 < δ) (f : α → γ)
    (hX : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PX τ).map f))
    {p : T × L} (hpG : p ∈ (S.condX leak hδ.le).good)
    (hpS : p ∈ (S.condX leak hδ.le).μ.support) :
    k - Real.logb 2 (Fintype.card L) - Real.logb 2 δ⁻¹ ≤
      minEntropy (((S.condX leak hδ.le).PX p).map f) :=
  condY_minEntropy_Y S.swap leak hδ f hX hpG hpS

/-- Min-entropy preservation on the `Y`-side after `condX`. -/
theorem condX_minEntropy_Y {α β T L γ : Type} [Fintype L]
    (S : CondState α β T) (leak : T → α → L) {δ k : ℝ} (hδ : 0 ≤ δ) (f : β → γ)
    (hY : ∀ τ ∈ S.good, τ ∈ S.μ.support → k ≤ minEntropy ((S.PY τ).map f))
    {p : T × L} (hpG : p ∈ (S.condX leak hδ).good)
    (hpS : p ∈ (S.condX leak hδ).μ.support) :
    k ≤ minEntropy (((S.condX leak hδ).PY p).map f) :=
  condY_minEntropy_X S.swap leak hδ f hY hpG hpS

/-- Conditioning the `Y`-side preserves `seedErrX` for any `X`-measurable seed depending only on
the old transcript. -/
theorem condY_seedErrX_le {α β T L Seed : Type}
    [Fintype T] [Fintype L] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (leak : T → β → L) {δ : ℝ} (hδ : 0 ≤ δ) (seed : T → α → Seed) :
    (S.condY leak hδ).seedErrX (fun p => seed p.1) ≤ S.seedErrX seed := by
  classical
  simp only [seedErrX, seedErrY, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hG : τ ∈ S.good
  · refine (Finset.sum_le_sum (g := fun ℓ => (S.μ τ).toReal * (((S.PY τ).map (leak τ) ℓ).toReal *
        dist ((S.PX τ).map (seed τ)) (PMF.uniformOfFintype Seed))) fun ℓ _ => ?_).trans_eq (by
      simp only [hG, ↓reduceIte, swap, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal, one_mul])
    split_ifs
    · simp only [condY, swap, bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc, le_rfl]
    · positivity
  · simp only [hG, ↓reduceIte, condY, swap, Set.mem_ofPred_eq, false_and,
      Finset.sum_const_zero, le_rfl]

/-- Conditioning the `X`-side preserves `seedErrY` for any `Y`-measurable seed depending only on
the old transcript. -/
theorem condX_seedErrY_le {α β T L Seed : Type}
    [Fintype T] [Fintype L] [Fintype Seed] [Nonempty Seed]
    (S : CondState α β T) (leak : T → α → L) {δ : ℝ} (hδ : 0 ≤ δ) (seed : T → β → Seed) :
    (S.condX leak hδ).seedErrY (fun p => seed p.1) ≤ S.seedErrY seed :=
  condY_seedErrX_le S.swap leak hδ seed

open Classical in
/-- Splitting a transcript-averaged statistical distance into `S.bad` plus the average restricted
to `S.good`. -/
theorem sum_good_dist_le {α β T γ : Type} [Fintype T] [Fintype γ]
    (S : CondState α β T) (P Q : T → PMF γ) :
    ∑ τ, (S.μ τ).toReal * dist (P τ) (Q τ) ≤
      S.bad + ∑ τ, if τ ∈ S.good then (S.μ τ).toReal * dist (P τ) (Q τ) else 0 := by
  refine le_trans ?_ (add_le_add S.hbad le_rfl)
  rw [toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hG : τ ∈ S.good
  · simp [hG]
  · simpa [hG] using mul_le_of_le_one_right ENNReal.toReal_nonneg (dist_le_one _ _)

/-- Conditioning the initial state on a `Y`-side leak `leak` yields `seedErrY ≤ η0` whenever
`seed` is `η0`-close to uniform jointly with `leak`. -/
theorem init_condY_seedErrY_le {α β L Seed : Type} [Fintype L] [Fintype Seed]
    [Nonempty Seed] (PX₀ : PMF α) (PY₀ : PMF β) (leak : β → L) (seed : β → Seed)
    {δ η0 : ℝ} (hδ : 0 ≤ δ)
    (hη0 : dist (PY₀.map fun y => (leak y, seed y))
      ((PY₀.map leak).bind fun s' => (PMF.uniformOfFintype Seed).map (s', ·)) ≤ η0) :
    ((init PX₀ PY₀).condY (fun _ => leak) hδ).seedErrY (fun _ => seed) ≤ η0 := by
  classical
  refine le_trans ?_ hη0
  let J := PY₀.map fun y => (leak y, y)
  have hL : (PY₀.map fun y => (leak y, seed y)) =
      (J.map Prod.fst).bind fun s' => ((conditionalSnd J s').map seed).map (s', ·) := by
    simpa only [J, PMF.map_bind, PMF.map_comp, Function.comp_def] using
      (congrArg (PMF.map fun ⟨s', y⟩ => (s', seed y)) (bind_conditionalSnd J)).symm
  rw [hL, map_fst_map_prodMk PY₀ leak, dist_bind_pair]
  simp only [seedErrY, condY, init, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_le_sum fun s' _ => ?_
  simp only [bind_map_prodMk_apply, PMF.pure_apply, ↓reduceIte, one_mul, J]
  split_ifs
  · exact le_rfl
  · positivity

open Classical in
/-- **Generic `X`-side extraction followed by `condY`**: if for every good, supported transcript
`τ`, `(Y, out (τ, leak τ Y) (pX τ X))` is within `f τ + c` of `(Y, U_Out)`, then after conditioning
on `leak`, `seedErrX` of `fun p x => out p (pX p.1 x)` is at most
`(∑ τ ∈ S.good, μ(τ) * f τ) + c`. -/
theorem condY_seedErrX_le_of_dist {α β T L γ Out : Type}
    [Fintype T] [Fintype β] [Fintype L] [Fintype Out] [Nonempty Out]
    (S : CondState α β T) (pX : T → α → γ) (leak : T → β → L) (out : T × L → γ → Out)
    {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) {f : T → ℝ}
    (hpt : ∀ τ ∈ S.good, τ ∈ S.μ.support →
      dist ((S.PY τ).bind fun y => ((S.PX τ).map (pX τ)).map fun z => (y, out (τ, leak τ y) z))
        ((S.PY τ).bind fun y => (PMF.uniformOfFintype Out).map (y, ·)) ≤ f τ + c) :
    (S.condY leak hδ).seedErrX (fun p x => out p (pX p.1 x)) ≤
      (∑ τ : T, if τ ∈ S.good then (S.μ τ).toReal * f τ else 0) + c := by
  simp only [seedErrX, seedErrY, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun τ =>
    (if τ ∈ S.good then (S.μ τ).toReal * f τ else 0) + (S.μ τ).toReal * c) fun τ _ => ?_).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul])
  by_cases hG : τ ∈ S.good
  · simp only [hG, ↓reduceIte]
    by_cases hS : τ ∈ S.μ.support
    · let ν : PMF L := (S.PY τ).map (leak τ)
      let fℓ (ℓ : L) := (S.PX τ).map fun x => out (τ, ℓ) (pX τ x)
      have hinner : ∑ ℓ : L, (ν ℓ).toReal * dist (fℓ ℓ) (PMF.uniformOfFintype Out) ≤ f τ + c := by
        rw [← dist_bind_pair ν fℓ (fun _ => PMF.uniformOfFintype Out)]
        refine (le_of_eq (congrArg₂ dist ?_ ?_)).trans
          ((dist_map_le ((S.PY τ).bind fun y =>
              ((S.PX τ).map (pX τ)).map fun z => (y, out (τ, leak τ y) z))
            ((S.PY τ).bind fun y => (PMF.uniformOfFintype Out).map (y, ·))
            fun ⟨y, z⟩ => (leak τ y, z)).trans (hpt τ hG hS))
        all_goals simp only [ν, fℓ, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      refine le_trans (Finset.sum_le_sum (g := fun ℓ => (S.μ τ).toReal * ((ν ℓ).toReal *
          dist (fℓ ℓ) (PMF.uniformOfFintype Out))) fun ℓ _ => ?_) ?_
      · split_ifs
        · simp only [swap, condY, ν, fℓ, bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc,
            le_rfl]
        · positivity
      · rw [← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left hinner (ENNReal.toReal_nonneg (a := S.μ τ))]
    · simp only [swap, condY, bind_map_prodMk_apply, (S.μ.apply_eq_zero_iff τ).mpr hS, zero_mul,
        ENNReal.toReal_zero, ite_self, Finset.sum_const_zero, add_zero, le_rfl]
  · simp only [hG, ↓reduceIte, swap, condY, Set.mem_ofPred_eq, false_and, Finset.sum_const_zero,
      zero_add]
    exact mul_nonneg ENNReal.toReal_nonneg hc

/-- Transport a joint readout statistical-distance bound on `S.joint` back to the original
independent distribution `PX₀ × PY₀` via `hjoint : S.joint = realJoint PX₀ PY₀ obs`. -/
theorem realJoint_readout_le {α β T Obs Out : Type} [Fintype Obs] [Fintype Out] [Nonempty Out]
    {PX₀ : PMF α} {PY₀ : PMF β} {obs : α → β → T}
    (S : CondState α β T) (hjoint : S.joint = realJoint PX₀ PY₀ obs)
    (fS : T × (α × β) → Obs × Out) (g : α → β → Obs × Out) {B : ℝ}
    (hEq : ∀ τ ∈ S.μ.support, ∀ x ∈ (S.PX τ).support, ∀ y ∈ (S.PY τ).support,
      fS (τ, (x, y)) = g x y)
    (hDist : dist (S.joint.map fS) ((S.joint.map (Prod.fst ∘ fS)).bind fun o =>
      (PMF.uniformOfFintype Out).map (o, ·)) ≤ B) :
    dist (PX₀.bind fun x => PY₀.map fun y => g x y)
      ((PX₀.bind fun x => PY₀.map fun y => (g x y).1).bind fun o =>
        (PMF.uniformOfFintype Out).map (o, ·)) ≤ B := by
  have hMap : S.joint.map fS = S.joint.map fun ⟨_, x, y⟩ => g x y := by
    refine PMF.bind_congr_on_support S.joint _ _ fun ⟨τ, x, y⟩ hmem => ?_
    have ⟨hτ, hx, hy⟩ := S.support_of_mem_joint hmem
    exact congrArg PMF.pure (hEq τ hτ x hx y hy)
  have hMap1 : S.joint.map (Prod.fst ∘ fS) = S.joint.map fun ⟨_, x, y⟩ => (g x y).1 := by
    simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) hMap
  rw [hMap, hMap1, hjoint] at hDist
  simpa only [realJoint, PMF.map_bind, PMF.map_comp, Function.comp_def] using hDist

/-- Readout statistical-distance bound for a `Y`-measurable output `Q` alongside any
transcript-determined observation `obsOut`. -/
theorem readoutY_dist_le {α β T Out Obs : Type}
    [Fintype T] [Fintype Out] [Nonempty Out] [Fintype Obs]
    (S : CondState α β T) (Q : T → β → Out) (obsOut : T → Obs) :
    dist (S.joint.map fun ⟨τ, _, y⟩ => (obsOut τ, Q τ y))
      ((S.joint.map fun ⟨τ, _, _⟩ => obsOut τ).bind fun o =>
        (PMF.uniformOfFintype Out).map (o, ·)) ≤ S.bad + S.seedErrY Q := by
  refine (le_of_eq (congrArg₂ dist ?_ ?_)).trans
    ((dist_map_le (S.μ.bind fun τ => ((S.PY τ).map (Q τ)).map (τ, ·))
      (S.μ.bind fun τ => (PMF.uniformOfFintype Out).map (τ, ·))
      fun ⟨τ, z⟩ => (obsOut τ, z)).trans ((dist_bind_pair _ _ _).trans_le (sum_good_dist_le S _ _)))
  all_goals
    dsimp only [joint]
    pmf_swap

open Classical in
/-- **Generic final readout from good-transcript bounds**: converts a pointwise good-transcript
closeness bound for `(Y, out τ (pX τ X) Y)` into a joint statistical-distance bound against an
independent uniform string alongside any `(τ, y)`-measurable observation `obsOut`. -/
theorem readout_dist_le_of_dist {α β T γ Out Obs : Type}
    [Fintype T] [Fintype β] [Fintype Out] [Nonempty Out] [Fintype Obs]
    (S : CondState α β T) (pX : T → α → γ) (out : T → γ → β → Out) (obsOut : T → β → Obs)
    {c : ℝ} (hc : 0 ≤ c) {f : T → ℝ}
    (hpt : ∀ τ ∈ S.good, τ ∈ S.μ.support →
      dist ((S.PY τ).bind fun y => ((S.PX τ).map (pX τ)).map fun z => (y, out τ z y))
        ((S.PY τ).bind fun y => (PMF.uniformOfFintype Out).map (y, ·)) ≤ f τ + c) :
    dist (S.joint.map fun ⟨τ, x, y⟩ => (obsOut τ y, out τ (pX τ x) y))
      ((S.joint.map fun ⟨τ, _, y⟩ => obsOut τ y).bind fun o =>
        (PMF.uniformOfFintype Out).map (o, ·)) ≤
      S.bad + (∑ τ : T, if τ ∈ S.good then (S.μ τ).toReal * f τ else 0) + c := by
  dsimp only [joint]
  refine (le_of_eq (congrArg₂ dist (by pmf_swap) (by pmf_swap))).trans
    ((dist_map_le (S.μ.bind fun τ => ((S.PY τ).bind fun y => ((S.PX τ).map (pX τ)).map fun z =>
          (y, out τ z y)).map (τ, ·)) (S.μ.bind fun τ => ((S.PY τ).bind fun y =>
          (PMF.uniformOfFintype Out).map (y, ·)).map (τ, ·))
        fun ⟨τ, y, z⟩ => (obsOut τ y, z)).trans
      ((dist_bind_pair _ _ _).trans_le ((sum_good_dist_le S _ _).trans ?_)))
  rw [add_assoc, ← one_mul c, ← sum_toReal S.μ, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun τ _ => ?_)
  by_cases hG : τ ∈ S.good <;> by_cases hS : τ ∈ S.μ.support
  · simpa [hG, ← mul_add] using mul_le_mul_of_nonneg_left (hpt τ hG hS) ENNReal.toReal_nonneg
  · simp [(S.μ.apply_eq_zero_iff τ).mpr hS]
  all_goals simp [hG, mul_nonneg ENNReal.toReal_nonneg hc]

end CondState

end Cslib.Probability.PMF
