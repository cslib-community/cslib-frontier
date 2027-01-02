/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.PowerExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal Unconditional `patchH2` Bound for Hashed-Output Salted Key-Homomorphic PRFs

Internal helper lemmas used by `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound`
to bound the distinguishing advantage between `patchH2 α h₁ h₂ f` and `h₂` (averaged over uniform
`α : ZMod q` and `h₁ : X → G`) unconditionally by `(m + 1) * T / |G| + (m + 1) * T / q`.

1. **Zero-hash event (`h₁ x = 0`):** resamples `h₁` via `maskZero g h₁'` where `g : X → G` is
   uniform and `h₁' : X → {u : G // u ≠ 0}` is uniform (`uniform_bind_maskZero`), applies
   `identicalUntilBad_latchHandler.bad_eq` to move the run onto the nonzero oracle `h₁'`, and
   bounds the hitting probability of `g x = 0` via
   `toOuterMeasure_uniformOfFintype_pi_exists_mem_le` (`avg_hitZeroProb_le`).
2. **Nonzero-hash event (`h₁ x ≠ 0` and query `some (α • h₁ x)`):** holds `h₁` fixed and averages
   over `α : ZMod q`, using injectivity of `α ↦ α • y` for `y ≠ 0` over prime-order `ZMod q`
   (`avg_hitAlpha_le`).
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

open Cslib.OracleComp Cslib.Probability Cslib.ProbOracleComp

section Helpers

variable {Salt X G : Type}

private def hitZeroPred [DecidableEq Salt] [DecidableEq G] [Zero G]
    (a : Salt) (h₁ : X → G) : SaltedKhPrfHashedDomain Salt X G → Bool
  | (a', x, _) => decide (a' = a ∧ h₁ x = 0)

private def hitAlphaPred {q : ℕ} [DecidableEq Salt] [DecidableEq G] [SMul (ZMod q) G]
    (a : Salt) (h₁ : X → G) (α : ZMod q) : SaltedKhPrfHashedDomain Salt X G → Bool
  | (a', x, opt) => decide (a' = a ∧ opt = some (α • h₁ x))

private def hitAlphaNZPred {q : ℕ} [DecidableEq Salt] [DecidableEq G] [Zero G] [SMul (ZMod q) G]
    (a : Salt) (h₁ : X → G) (α : ZMod q) : SaltedKhPrfHashedDomain Salt X G → Bool
  | (a', x, opt) => decide (a' = a ∧ h₁ x ≠ 0 ∧ opt = some (α • h₁ x))

private theorem card_nonzero_pos [Fintype G] [DecidableEq G] [Zero G] (hG : 1 < Fintype.card G) :
    0 < Fintype.card {u : G // u ≠ 0} := by
  have h1 : Fintype.card {u : G // u = 0} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, h1]
  omega

private theorem latch_eq_sum_log {D R : Type} (H : D → R) (bad : D → R → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    ((ProbOracleComp.runWith (latchHandler (fun d => PMF.pure (H d)) bad) p
      false).toOuterMeasure {z | z.2 = true}).toReal =
    ∑' z, (ProbComp.eval (p.runLog fun d => pure (H d)) z).toReal *
      if z.2.any (fun e => bad e.1 e.2) then (1 : ℝ) else 0 := by
  let μ := ProbComp.eval (p.runLog fun d => pure (H d))
  have hr := runWith_latchHandler_eq_eval_runLog (fun d => pure (H d)) bad p
  simp only [ProbComp.eval_pure] at hr
  rw [hr, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun z => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Set.indicator_le_self _ _ z).trans (μ.coe_le_one z))]
  refine tsum_congr fun z => ?_
  by_cases hb : z.2.any (fun e => bad e.1 e.2) = true
  · rw [Set.indicator_of_mem hb, ite_eq_left hb, mul_one]
  · rw [Set.indicator_of_notMem hb, ENNReal.toReal_zero, ite_eq_right hb, mul_zero]

private theorem avg_predHitProb_le_of_log {D R ι : Type} [Fintype ι] [Nonempty ι]
    (H : D → R) (pr : ι → D → Bool) {Q : ℕ}
    (p : ProbOracleComp (fun _ : D => R) Bool) (hp : p.IsQueryBounded Q) (c : ℝ)
    (hlog : ∀ log : List (D × R), log.length ≤ Q →
      ∑ i : ι, (PMF.uniformOfFintype ι i).toReal *
        (if log.any (fun e => pr i e.1) = true then (1 : ℝ) else 0) ≤ c) :
    ∑ i : ι, (PMF.uniformOfFintype ι i).toReal * predHitProb H (pr i) p ≤ c := by
  let μ := ProbComp.eval (p.runLog fun d => pure (H d))
  have hs (i : ι) : Summable fun z => (μ z).toReal *
      if z.2.any (fun e => pr i e.1) = true then (1 : ℝ) else 0 :=
    Probability.PMF.summable_toReal_mul_unit μ (fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ => by split_ifs <;> norm_num)
  simp_rw [predHitProb, latch_eq_sum_log]
  rw [Finset.sum_congr rfl fun i _ => (tsum_mul_left (a := (PMF.uniformOfFintype ι i).toReal)).symm,
    ← Summable.tsum_finsetSum fun i _ => (hs i).mul_left _]
  refine (Summable.tsum_le_tsum (fun z => ?_)
    (summable_sum fun i _ => (hs i).mul_left _)
    ((Probability.PMF.summable_toReal μ).mul_right c)).trans_eq ?_
  · by_cases hz : z ∈ μ.support
    · calc ∑ i : ι, (PMF.uniformOfFintype ι i).toReal * ((μ z).toReal * _)
          = (μ z).toReal * ∑ i : ι, (PMF.uniformOfFintype ι i).toReal * _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (μ z).toReal * c :=
            mul_le_mul_of_nonneg_left (hlog z.2 (hp.length_runLog_le _ z hz)) ENNReal.toReal_nonneg
    · rw [(μ.apply_eq_zero_iff z).mpr hz]
      simp
  · rw [tsum_mul_right, Probability.PMF.tsum_toReal μ, one_mul]

/-- Replaces values of `h₁'` at points where `g x = 0` with `0`. -/
private def maskZero [DecidableEq G] [Zero G] (g : X → G) (h₁' : X → {u : G // u ≠ 0}) : X → G :=
  fun x => if g x = 0 then 0 else (h₁' x).val

private theorem card_maskZero_fiber [Fintype G] [DecidableEq G] [Zero G] (y : G) :
    (Finset.univ.filter fun p : G × {u : G // u ≠ 0} =>
      (if p.1 = 0 then (0 : G) else p.2.val) = y).card = Fintype.card {u : G // u ≠ 0} := by
  by_cases hy : y = 0
  · subst hy
    refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _)
      (fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv => Prod.ext (by
        have h1 : u₁ = 0 := by_contra fun c =>
          v₁.property (by simpa [c] using (Finset.mem_filter.mp h₁).2)
        have h2 : u₂ = 0 := by_contra fun c =>
          v₂.property (by simpa [c] using (Finset.mem_filter.mp h₂).2)
        exact h1.trans h2.symm) hv)
      (fun v _ => ⟨(0, v), by simp, rfl⟩)
  · refine Finset.card_bij (fun p hp =>
      ⟨p.1, fun h0 => hy (by simpa [h0] using (Finset.mem_filter.mp hp).2.symm)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hu => by
        have h1 : u₁ ≠ 0 := fun h0 => hy (by simpa [h0] using (Finset.mem_filter.mp h₁).2.symm)
        have h2 : u₂ ≠ 0 := fun h0 => hy (by simpa [h0] using (Finset.mem_filter.mp h₂).2.symm)
        exact Prod.ext (congrArg Subtype.val hu) (Subtype.ext (by
          have hv1 : v₁.val = y := by simpa [h1] using (Finset.mem_filter.mp h₁).2
          have hv2 : v₂.val = y := by simpa [h2] using (Finset.mem_filter.mp h₂).2
          exact hv1.trans hv2.symm)))
      (fun ⟨u, hu⟩ _ => ⟨(u, ⟨y, hy⟩), by simp [hu], rfl⟩)

/-- Resampling a uniform function `X → G` by masking zeros against a uniform nonzero function
`X → {u : G // u ≠ 0}` preserves the uniform distribution. -/
theorem uniform_bind_maskZero [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    [Zero G] (hG : 1 < Fintype.card G) (F : (X → G) → PMF Bool) :
    haveI : Nonempty G := ⟨0⟩
    haveI : Nonempty {u : G // u ≠ 0} := Fintype.card_pos_iff.mp (card_nonzero_pos hG)
    ((uniformOracle X G).bind fun g =>
      (uniformOracle X {u : G // u ≠ 0}).bind fun h₁' => F (maskZero g h₁')) =
    (uniformOracle X G).bind F := by
  have : Nonempty G := ⟨0⟩
  have hnzPos : 0 < Fintype.card {u : G // u ≠ 0} := card_nonzero_pos hG
  have : Nonempty {u : G // u ≠ 0} := Fintype.card_pos_iff.mp hnzPos
  let Φ : (X → G × {u : G // u ≠ 0}) → (X → G) :=
    fun fp x => if (fp x).1 = 0 then 0 else (fp x).2.val
  have hmap : (PMF.uniformOfFintype (X → G × {u : G // u ≠ 0})).map Φ =
      PMF.uniformOfFintype (X → G) := by
    ext h
    rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    simp_rw [PMF.uniformOfFintype_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show Finset.univ.filter (fun fp => h = Φ fp) =
        Fintype.piFinset fun x => Finset.univ.filter fun p : G × {u : G // u ≠ 0} =>
          (if p.1 = 0 then (0 : G) else p.2.val) = h x by
        ext fp
        simp [Fintype.mem_piFinset, funext_iff, Φ, eq_comm],
      Fintype.card_piFinset]
    simp_rw [card_maskZero_fiber, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card (X → G × {u : G // u ≠ 0}) =
        Fintype.card (X → G) * Fintype.card {u : G // u ≠ 0} ^ Fintype.card X := by
      simp [Fintype.card_prod, mul_pow]
    rw [hcard, Nat.cast_mul, Nat.cast_pow, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm (Fintype.card (X → G) : ENNReal)⁻¹,
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity)
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul]
  let splitEquiv : (X → G × {u : G // u ≠ 0}) ≃ (X → G) × (X → {u : G // u ≠ 0}) :=
    { toFun := fun fp => (Prod.fst ∘ fp, Prod.snd ∘ fp)
      invFun := fun (g, h₁') x => (g x, h₁' x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold uniformOracle
  calc _ = (PMF.uniformOfFintype ((X → G) × (X → {u : G // u ≠ 0}))).bind
          (fun p => F (maskZero p.1 p.2)) := by
        rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
        simp_rw [PMF.bind_map, Function.comp_def]
    _ = (PMF.uniformOfFintype (X → G × {u : G // u ≠ 0})).bind (F ∘ Φ) := by
        rw [← Probability.PMF.uniformOfFintype_map_equiv splitEquiv, PMF.bind_map]
        rfl
    _ = (PMF.uniformOfFintype (X → G)).bind F := by rw [← PMF.bind_map, hmap]

/-- For any log of length at most `Q`, the probability over uniform `g : X → G` that `g x = 0`
for some queried input `x` on salt `a` is at most `Q / |G|`. -/
theorem uniform_hitZero_log_le [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [Zero G] {Q : ℕ} (a : Salt)
    (log : List (SaltedKhPrfHashedDomain Salt X G × G)) (hlen : log.length ≤ Q) :
    haveI : Nonempty G := ⟨0⟩
    ∑ g : X → G, (PMF.uniformOfFintype (X → G) g).toReal *
      (if log.any (fun e => hitZeroPred a g e.1) = true then (1 : ℝ) else 0) ≤
      (Q : ℝ) / (Fintype.card G : ℝ) := by
  have : Nonempty G := ⟨0⟩
  let proj : SaltedKhPrfHashedDomain Salt X G × G → Option X
    | ((a', x, _), _) => if a' = a then some x else none
  let K : Finset X := (log.filterMap proj).toFinset
  let targets : X → List G := fun x => if x ∈ K then [0] else []
  have hiff (g : X → G) :
      log.any (fun e => hitZeroPred a g e.1) = true ↔ ∃ x : X, g x ∈ targets x := by
    refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨⟨⟨a', x, opt⟩, r⟩, hm, hc⟩ := List.any_eq_true.mp h
      obtain ⟨rfl, hg0⟩ := decide_eq_true_eq.mp hc
      have hxK : x ∈ K := List.mem_toFinset.mpr
        (List.mem_filterMap.mpr ⟨((a', x, opt), r), hm, by simp [proj]⟩)
      exact ⟨x, by simp [targets, hxK, hg0]⟩
    · have hxK : x ∈ K := by
        by_contra hn
        simp [targets, hn] at hx
      have hg0 : g x = 0 := by simpa [targets, hxK] using hx
      obtain ⟨⟨⟨a', x', opt⟩, r⟩, hm, hp'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hxK)
      by_cases ha' : a' = a
      · subst ha'
        obtain rfl : x' = x := by simpa [proj] using hp'
        exact List.any_eq_true.mpr ⟨((a', x', opt), r), hm, by simp [hitZeroPred, hg0]⟩
      · simp [proj, ha'] at hp'
  have hprob : ∑ g : X → G, (PMF.uniformOfFintype (X → G) g).toReal *
      (if log.any (fun e => hitZeroPred a g e.1) = true then (1 : ℝ) else 0) =
      ((PMF.uniformOfFintype (X → G)).toOuterMeasure
        {g | ∃ x : X, g x ∈ targets x}).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((Set.indicator_le_self _ _ _).trans (PMF.coe_le_one _ _))]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : ∃ x : X, g x ∈ targets x
    · rw [ite_eq_left ((hiff g).mpr h), mul_one, Set.indicator_of_mem h]
    · rw [ite_eq_right (mt (hiff g).mp h), mul_zero, Set.indicator_of_notMem h, ENNReal.toReal_zero]
  have hub := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Probability.PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le targets)
  rw [ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ENNReal.natCast_ne_top _,
    ENNReal.toReal_natCast] at hub
  have hsum_t : (∑ x : X, ((targets x).length : ℝ)) = (K.card : ℝ) := by
    simp_rw [targets, apply_ite List.length, List.length_singleton, List.length_nil]
    simp
  have hKc : K.card ≤ Q :=
    (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans hlen)
  exact hprob.trans_le (hub.trans (by
    simp_rw [ENNReal.toReal_natCast]
    rw [hsum_t]
    gcongr))

/-- Averaging the zero-hash hitting probability `h₁ x = 0` on salt `a` over uniform `h₁ : X → G`
is bounded by `Q / |G|` for any `Q`-query-bounded program `p`. -/
theorem avg_hitZeroProb_le [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [Zero G] (hG : 1 < Fintype.card G) {Q : ℕ}
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G)
    {p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool}
    (hp : p.IsQueryBounded Q) :
    haveI : Nonempty G := ⟨0⟩
    ∑ h₁ : X → G, (uniformOracle X G h₁).toReal *
      predHitProb (mkHashedOracle a H0 h₁ h₂) (hitZeroPred a h₁) p ≤
      (Q : ℝ) / (Fintype.card G : ℝ) := by
  have : Nonempty G := ⟨0⟩
  have : Nonempty {u : G // u ≠ 0} := Fintype.card_pos_iff.mp (card_nonzero_pos hG)
  have hpt (g : X → G) (h₁' : X → {u : G // u ≠ 0}) :
      predHitProb (mkHashedOracle a H0 (maskZero g h₁') h₂) (hitZeroPred a (maskZero g h₁')) p =
      predHitProb (mkHashedOracle a H0 (fun x => (h₁' x).val) h₂) (hitZeroPred a g) p := by
    have hpred : hitZeroPred a (maskZero g h₁') = hitZeroPred a g := funext fun ⟨_, x, _⟩ => by
      by_cases hg : g x = 0 <;> simp [hitZeroPred, maskZero, hg, (h₁' x).property]
    rw [hpred]
    exact congrArg ENNReal.toReal ((identicalUntilBad_latchHandler
      (fun d => PMF.pure (mkHashedOracle a H0 (maskZero g h₁') h₂ d))
      (fun d => PMF.pure (mkHashedOracle a H0 (fun x => (h₁' x).val) h₂ d))
      (fun d _ => hitZeroPred a g d) fun ⟨a', x, opt⟩ _ hbad => by
        cases opt with
        | none =>
          by_cases ha' : a' = a
          · have hgn : g x ≠ 0 := fun hg => by simp [hitZeroPred, ha', hg] at hbad
            simp [mkHashedOracle, maskZero, ha', hgn]
          · simp [mkHashedOracle, ha']
        | some _ => simp [mkHashedOracle]).bad_eq p false)
  have hsum := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (uniform_bind_maskZero (X := X) hG fun h₁ =>
      (runWith (latchHandler (fun d => PMF.pure (mkHashedOracle a H0 h₁ h₂ d))
        (fun d _ => hitZeroPred a h₁ d)) p false).map Prod.snd)
  have hterm (H : SaltedKhPrfHashedDomain Salt X G → G) (pr : _ → Bool) :
      ((runWith (latchHandler (fun d => PMF.pure (H d)) (fun d _ => pr d)) p false).map
        Prod.snd true).toReal = predHitProb H pr p := by
    rw [predHitProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  simp only [Probability.PMF.bind_apply_toReal, hterm] at hsum
  rw [← hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hre : ∀ h₁' : X → {u : G // u ≠ 0},
      ∑ g : X → G, (uniformOracle X G g).toReal * ((uniformOracle X {u : G // u ≠ 0} h₁').toReal *
        predHitProb (mkHashedOracle a H0 (maskZero g h₁') h₂) (hitZeroPred a (maskZero g h₁')) p) =
      (uniformOracle X {u : G // u ≠ 0} h₁').toReal * ∑ g : X → G,
        (PMF.uniformOfFintype (X → G) g).toReal *
          predHitProb (mkHashedOracle a H0 (fun x => (h₁' x).val) h₂) (hitZeroPred a g) p :=
    fun h₁' => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by
        rw [hpt g h₁', uniformOracle]
        ring
  simp_rw [hre]
  exact (Finset.sum_le_sum fun h₁' _ => mul_le_mul_of_nonneg_left
    (avg_predHitProb_le_of_log _ (hitZeroPred a) p hp _ (uniform_hitZero_log_le a))
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem card_alpha_hit_le {q : ℕ} [Fact q.Prime] [DecidableEq Salt] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G] (a : Salt) (h₁ : X → G) :
    ∀ (log : List (SaltedKhPrfHashedDomain Salt X G × G)),
      (Finset.univ.filter fun α : ZMod q =>
        log.any (fun e => hitAlphaNZPred a h₁ α e.1) = true).card ≤ log.length
  | [] => by simp
  | ((a', x, opt), _) :: rest => by
    let p₁ (α : ZMod q) : Bool := hitAlphaNZPred a h₁ α (a', x, opt)
    let p₂ (α : ZMod q) : Bool := rest.any fun e => hitAlphaNZPred a h₁ α e.1
    have hsub : (Finset.univ.filter fun α : ZMod q => (p₁ α || p₂ α) = true) ⊆
        (Finset.univ.filter fun α => p₁ α = true) ∪ (Finset.univ.filter fun α => p₂ α = true) := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
        Finset.mem_union] at hα ⊢
      exact hα
    have hhead : (Finset.univ.filter fun α : ZMod q => p₁ α = true).card ≤ 1 :=
      Finset.card_le_one.mpr fun α₁ h₁m α₂ h₂m => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, hitAlphaNZPred,
          decide_eq_true_eq] at h₁m h₂m
        have heq : α₁ • h₁ x = α₂ • h₁ x := Option.some.inj (h₁m.2.2.symm.trans h₂m.2.2)
        by_contra hne
        have hsub0 : (α₁ - α₂) • h₁ x = 0 := by rw [sub_smul, heq, sub_self]
        exact h₁m.2.1 (by
          simpa [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
            congrArg (fun v => (α₁ - α₂)⁻¹ • v) hsub0)
    calc (Finset.univ.filter fun α : ZMod q => (p₁ α || p₂ α) = true).card
        ≤ (Finset.univ.filter fun α => p₁ α = true).card +
          (Finset.univ.filter fun α => p₂ α = true).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ 1 + rest.length := add_le_add hhead (card_alpha_hit_le a h₁ rest)
      _ = rest.length + 1 := Nat.add_comm _ _

/-- For fixed `h₁ : X → G`, averaging the nonzero-hash key-hit probability `some (α • h₁ x)`
over uniform `α : ZMod q` is bounded by `Q / q`. -/
theorem avg_hitAlpha_le {q : ℕ} [Fact q.Prime] [DecidableEq Salt] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G] {Q : ℕ}
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    {p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool}
    (hp : p.IsQueryBounded Q) :
    ∑ α : ZMod q, (PMF.uniformOfFintype (ZMod q) α).toReal *
      predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaNZPred a h₁ α) p ≤
      (Q : ℝ) / (q : ℝ) :=
  avg_predHitProb_le_of_log _ (hitAlphaNZPred a h₁) p hp _ fun log hlen => by
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ZMod.card q, ← Finset.mul_sum,
      Finset.sum_boole, inv_mul_eq_div]
    have hle : ((Finset.univ.filter fun α : ZMod q =>
        log.any (fun e => hitAlphaNZPred a h₁ α e.1) = true).card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (card_alpha_hit_le a h₁ log).trans hlen
    gcongr

/-- Pointwise split of the `α`-hit event into the zero-hash event and the nonzero-hash hit event. -/
theorem predHitProb_split_zero {q : ℕ} [DecidableEq Salt] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    (α : ZMod q) (p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool) :
    predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaPred a h₁ α) p ≤
    predHitProb (mkHashedOracle a H0 h₁ h₂) (hitZeroPred a h₁) p +
    predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaNZPred a h₁ α) p := by
  let μ := ProbComp.eval (p.runLog fun d => pure (mkHashedOracle a H0 h₁ h₂ d))
  have hs (pr : SaltedKhPrfHashedDomain Salt X G → Bool) :
      Summable fun z => (μ z).toReal * if z.2.any (fun e => pr e.1) = true then (1 : ℝ) else 0 :=
    Probability.PMF.summable_toReal_mul_unit μ (fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ => by split_ifs <;> norm_num)
  simp_rw [predHitProb, latch_eq_sum_log]
  rw [← (hs (hitZeroPred a h₁)).tsum_add (hs (hitAlphaNZPred a h₁ α))]
  refine Summable.tsum_le_tsum (fun z => ?_) (hs (hitAlphaPred a h₁ α))
    ((hs (hitZeroPred a h₁)).add (hs (hitAlphaNZPred a h₁ α)))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h : z.2.any (fun e => hitAlphaPred a h₁ α e.1) = true
  · obtain ⟨⟨⟨a', x, opt⟩, r⟩, hm, hc⟩ := List.any_eq_true.mp h
    obtain ⟨rfl, hopt⟩ := decide_eq_true_eq.mp hc
    rw [ite_eq_left h]
    by_cases hx : h₁ x = 0
    · rw [ite_eq_left (List.any_eq_true.mpr ⟨((a', x, opt), r), hm, by simp [hitZeroPred, hx]⟩)]
      linarith [show (0 : ℝ) ≤ if z.2.any (fun e => hitAlphaNZPred a' h₁ α e.1) = true then 1 else 0
        by split_ifs <;> norm_num]
    · have hnz : z.2.any (fun e => hitAlphaNZPred a' h₁ α e.1) = true :=
        List.any_eq_true.mpr ⟨((a', x, opt), r), hm, by simp [hitAlphaNZPred, hx, hopt]⟩
      rw [add_comm, ite_eq_left hnz]
      linarith [show (0 : ℝ) ≤ if z.2.any (fun e => hitZeroPred a' h₁ e.1) = true then 1 else 0
        by split_ifs <;> norm_num]
  · rw [ite_eq_right h]
    exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

/-- Unconditional `patchH2` distinguishing bound averaged over uniform `α : ZMod q` and
`h₁ : X → G`: bounded by `(m + 1) * T / |G| + (m + 1) * T / q`. -/
public theorem hashed_patchH2_adv_le {q : ℕ} {State : Type} [Fact q.Prime]
    [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G]
    {m T : ℕ} (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G)
    (h₂ : X × G → G) (f : X → G)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    haveI : Nonempty G := ⟨0⟩
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (uniformOracle X G).bind fun h₁ =>
          ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
            fun p => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) p)))
      ((uniformOracle X G).bind fun h₁ =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
          fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) : ℝ) ≤
    (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) +
      (((m + 1) * T : ℕ) : ℝ) / (q : ℝ) := by
  have : Nonempty G := ⟨0⟩
  let p := saltedKhPrfHashedTableLoop a f B m none
  have hp : p.IsQueryBounded ((m + 1) * T) := isQueryBounded_hashedTableLoop a f hB m none
  by_cases hG : 1 < Fintype.card G
  · have htri := coe_advantage_bind_le_sum (PMF.uniformOfFintype (ZMod q))
      (fun α => (uniformOracle X G).bind fun h₁ =>
        ProbComp.eval (p.run fun d => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) d)))
      (fun _ => (uniformOracle X G).bind fun h₁ =>
        ProbComp.eval (p.run fun d => pure (mkHashedOracle a H0 h₁ h₂ d)))
      (fun α => ∑ h₁ : X → G, (uniformOracle X G h₁).toReal *
        predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaPred a h₁ α) p)
      (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      fun α => coe_advantage_bind_le_sum (uniformOracle X G) _ _ _
        (fun _ => ENNReal.toReal_nonneg) fun h₁ => by
          rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
          refine abs_run_agree_sub_le _ _ _ (fun ⟨a', x, opt⟩ hd => ?_) _
          cases opt <;> by_cases h : a' = a <;>
            simp_all [hitAlphaPred, mkHashedOracle, patchH2]
    rw [PMF.bind_const] at htri
    refine htri.trans ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun h₁ => (uniformOracle X G h₁).toReal *
        (predHitProb (mkHashedOracle a H0 h₁ h₂) (hitZeroPred a h₁) p +
          ∑ α : ZMod q, (PMF.uniformOfFintype (ZMod q) α).toReal *
            predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaNZPred a h₁ α) p))
      fun h₁ _ => ?_).trans ?_
    · rw [show ∑ x : ZMod q, (PMF.uniformOfFintype (ZMod q) x).toReal *
          ((uniformOracle X G h₁).toReal *
            predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaPred a h₁ x) p) =
          (uniformOracle X G h₁).toReal * ∑ α : ZMod q,
            (PMF.uniformOfFintype (ZMod q) α).toReal *
              predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaPred a h₁ α) p by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun α _ =>
        mul_le_mul_of_nonneg_left (predHitProb_split_zero a H0 h₂ h₁ α p)
          ENNReal.toReal_nonneg).trans_eq ?_) ENNReal.toReal_nonneg
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Probability.PMF.sum_toReal, one_mul]
    · simp_rw [mul_add, Finset.sum_add_distrib]
      refine add_le_add (avg_hitZeroProb_le hG a H0 h₂ hp)
        ((Finset.sum_le_sum fun h₁ _ => mul_le_mul_of_nonneg_left
          (avg_hitAlpha_le a H0 h₂ h₁ hp) ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]))
  · have hcard1 : Fintype.card G = 1 := by
      have := Fintype.card_pos (α := G)
      omega
    by_cases hT0 : (m + 1) * T = 0
    · have heq (α : ZMod q) (h₁ : X → G) := eval_run_eq_of_isQueryBounded_zero (hT0 ▸ hp)
        (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f)) (mkHashedOracle a H0 h₁ h₂)
      simp_rw [p] at heq
      simp_rw [heq, PMF.bind_const, Game.advantage_self, NNReal.coe_zero]
      positivity
    · have hge1 : (1 : ℝ) ≤ (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
        rw [hcard1, Nat.cast_one, div_one]
        exact_mod_cast Nat.pos_of_ne_zero hT0
      exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans
        (le_add_of_le_of_nonneg hge1 (by positivity))

end Helpers

end Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
