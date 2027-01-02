/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Ring

/-!
# Cross-channel collision bounds for two independent lazy random oracles (`memoizeSum`)

Bounds the probability that an adaptive randomized oracle program making at most `q₁` queries to the
left channel and at most `q₂` queries to the right channel of two independent uniform random oracles
implemented via `Cslib.RandomOracle.memoizeSum` observes a shared output value across the two caches
(`HasCrossCollision`), together with `ProbOracleComp.runWith` representation lemmas for
`memoizeSum`.

## Main definitions

* `Cslib.RandomOracle.HasCrossCollision`: existence of an output value shared between the left and
  right association-list caches.

## Main results

* `Cslib.RandomOracle.runWith_memoizeSum_map_cache`,
  `Cslib.RandomOracle.map_fst_runWith_memoizeSum_nil`: `ProbOracleComp.runWith` lazy representation
  of `memoizeSum` against `RandomOracle.answer (OracleComp.sumHandler dist₁ dist₂)`.
* `Cslib.RandomOracle.crossCollision_memoizeSum_le`: cross-channel collision bound
  `q₁ * q₂ / Fintype.card V` for `ProbOracleComp.runWith (memoizeSum ...)`.
-/

public section

namespace Cslib.RandomOracle

open Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-- Two association-list caches share a common output value. -/
@[expose] def HasCrossCollision {Q₁ Q₂ V : Type} (c : List (Q₁ × V) × List (Q₂ × V)) : Prop :=
  ∃ a ∈ c.1, ∃ b ∈ c.2, a.2 = b.2

/-- `memoizeSum dist₁ dist₂` implements `answer (sumHandler dist₁ dist₂)` on the joined cache of its
two lists for randomized adaptive `ProbOracleComp` programs. -/
theorem runWith_memoizeSum_map_cache {ι₁ ι₂ R₁ R₂ β : Type}
    [BEq ι₁] [BEq ι₂] [LawfulBEq ι₁] [LawfulBEq ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (dist₁ : ι₁ → PMF R₁) (dist₂ : ι₂ → PMF R₂)
    (prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) β)
    (st : List (ι₁ × R₁) × List (ι₂ × R₂)) :
    (ProbOracleComp.runWith (memoizeSum dist₁ dist₂) prog st).map
        (fun (res, st') => (res, Cache.sum (ofList st'.1) (ofList st'.2))) =
      ProbOracleComp.runWith
        (answer (sumHandler (spec₁ := fun _ : ι₁ => R₁) (spec₂ := fun _ : ι₂ => R₂) dist₁ dist₂))
        prog (Cache.sum (ofList st.1) (ofList st.2)) :=
  ProbOracleComp.runWith_map_state _ _ (fun st => Cache.sum (ofList st.1) (ofList st.2))
    (fun q ⟨_, _⟩ => by
      rcases q with q | q <;>
        simp only [memoizeSum_inl, memoizeSum_inr, answer_sum_inl, answer_sum_inr,
          ← memoize_map_ofList, PMF.map_comp, Function.comp_def]) prog st

/-- From two empty lists, `ProbOracleComp.runWith (memoizeSum dist₁ dist₂)` has the same output
distribution as `ProbOracleComp.runWith (answer (sumHandler dist₁ dist₂))` from the empty cache. -/
theorem map_fst_runWith_memoizeSum_nil {ι₁ ι₂ R₁ R₂ β : Type}
    [BEq ι₁] [BEq ι₂] [LawfulBEq ι₁] [LawfulBEq ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (dist₁ : ι₁ → PMF R₁) (dist₂ : ι₂ → PMF R₂)
    (prog : ProbOracleComp ((fun _ : ι₁ => R₁) ⊕ₒ (fun _ : ι₂ => R₂)) β) :
    (ProbOracleComp.runWith (memoizeSum dist₁ dist₂) prog ([], [])).map Prod.fst =
      (ProbOracleComp.runWith
        (answer (sumHandler (spec₁ := fun _ : ι₁ => R₁) (spec₂ := fun _ : ι₂ => R₂) dist₁ dist₂))
        prog (fun _ => none)).map Prod.fst := by
  have hnil : Cache.sum (ofList ([] : List (ι₁ × R₁))) (ofList ([] : List (ι₂ × R₂))) =
      fun _ => none := funext fun | .inl _ => rfl | .inr _ => rfl
  simpa only [PMF.map_comp, Function.comp_def, hnil] using
    congrArg (PMF.map Prod.fst) (runWith_memoizeSum_map_cache dist₁ dist₂ prog ([], []))

private lemma crossColl_fresh_step_le {V : Type} [Fintype V] [Nonempty V]
    (L : List V) (f : V → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : ∀ v, v ∉ L → f v ≤ B) (hf1 : ∀ v, f v ≤ 1) :
    (∑' v : V, PMF.uniformOfFintype V v * f v) ≤
      (L.length : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ + B := by
  have hmemLe : (PMF.uniformOfFintype V).toOuterMeasure {v | v ∈ L} ≤
      (L.length : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
    Cslib.Probability.PMF.toOuterMeasure_mem_list_le (PMF.uniformOfFintype V) id (fun v => by
      rw [show {a : V | id a = v} = {v} from rfl, PMF.toOuterMeasure_apply_singleton,
        PMF.uniformOfFintype_apply]) L
  calc (∑' v, PMF.uniformOfFintype V v * f v)
      ≤ (∑' v, Set.indicator {v : V | v ∈ L} (PMF.uniformOfFintype V) v) +
          ∑' v, PMF.uniformOfFintype V v * B := by
        rw [← tsum_add]
        refine tsum_le_tsum fun v => by
          by_cases hv : v ∈ L
          · simpa [hv] using (mul_le_of_le_one_right zero_le (hf1 v)).trans le_self_add
          · simpa [hv] using mul_le_mul_of_nonneg_left (hf v hv) zero_le
    _ = (PMF.uniformOfFintype V).toOuterMeasure {v | v ∈ L} + B := by
          rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := add_le_add hmemLe le_rfl

private lemma crossColl_step_nat {a b n m : ℕ} (hn : 1 ≤ n) :
    b + ((a + 1 + (n - 1)) * (b + m) - (a + 1) * b) = (a + n) * (b + m) - a * b := by
  have hge : (a + 1) * b ≤ (a + n) * (b + m) := Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have hmul : (a + 1) * b = a * b + b := by ring
  rw [show a + 1 + (n - 1) = a + n by omega]
  omega

/-- Cross-channel collision bound for `ProbOracleComp.runWith (memoizeSum ...)`: an adaptive
program making at most `q₁` left queries and `q₂` right queries to two independent uniform random
oracles observes a shared output value across the two caches with probability at most
`q₁ * q₂ / Fintype.card V`. -/
theorem crossCollision_memoizeSum_le {Q₁ Q₂ V α : Type} [BEq Q₁] [BEq Q₂]
    [Fintype V] [Nonempty V]
    (prog : ProbOracleComp ((fun _ : Q₁ => V) ⊕ₒ (fun _ : Q₂ => V)) α) {q₁ q₂ : ℕ}
    (hq₁ : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ : Q₁ => 1) (fun _ : Q₂ => 0)))
      prog q₁)
    (hq₂ : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ : Q₁ => 0) (fun _ : Q₂ => 1)))
      prog q₂) :
    (ProbOracleComp.runWith
      (memoizeSum (fun _ : Q₁ => PMF.uniformOfFintype V) (fun _ : Q₂ => PMF.uniformOfFintype V))
      prog ([], [])).toOuterMeasure {x | HasCrossCollision x.2} ≤
        ((q₁ * q₂ : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  let hStep :=
    memoizeSum (fun _ : Q₁ => PMF.uniformOfFintype V) (fun _ : Q₂ => PMF.uniformOfFintype V)
  have hMemo : ∀ {Q Q' β : Type} [BEq Q] (q : Q) (c : List (Q × V)) (other : List (Q' × V))
      (n m : ℕ) (hn : 1 ≤ n) (g : V × List (Q × V) → PMF β) (S : Set β),
      (∀ v, (g (v, c)).toOuterMeasure S ≤
        (((c.length + (n - 1)) * (other.length + m) - c.length * other.length : ℕ) : ℝ≥0∞) *
          (Fintype.card V : ℝ≥0∞)⁻¹) →
      (∀ v, v ∉ other.map Prod.snd → (g (v, (q, v) :: c)).toOuterMeasure S ≤
        (((c.length + 1 + (n - 1)) * (other.length + m) - (c.length + 1) * other.length : ℕ) :
          ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹) →
      ((memoize (fun _ : Q => PMF.uniformOfFintype V) q c).bind g).toOuterMeasure S ≤
        (((c.length + n) * (other.length + m) - c.length * other.length : ℕ) : ℝ≥0∞) *
          (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro Q Q' β _ q c other n m hn g S hHit hMiss
    dsimp only [memoize]
    cases c.lookup q with
    | some v =>
      simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]
      exact (hHit v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) _)) zero_le)
    | none =>
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.toOuterMeasure_bind_apply]
      refine (crossColl_fresh_step_le (other.map Prod.snd) _ _ hMiss fun _ =>
        Probability.PMF.toOuterMeasure_le_one _ _).trans_eq ?_
      simp only [List.length_map, ← add_mul, ← Nat.cast_add, crossColl_step_nat hn]
  have hgen : ∀ (p : ProbOracleComp ((fun _ : Q₁ => V) ⊕ₒ (fun _ : Q₂ => V)) α) (n₁ n₂ : ℕ)
      (c₁ : List (Q₁ × V)) (c₂ : List (Q₂ × V)),
      IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ : Q₁ => 1) (fun _ : Q₂ => 0))) p n₁ →
      IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ : Q₁ => 0) (fun _ : Q₂ => 1))) p n₂ →
      ¬ HasCrossCollision (c₁, c₂) →
      (ProbOracleComp.runWith hStep p (c₁, c₂)).toOuterMeasure {x | HasCrossCollision x.2} ≤
        (((c₁.length + n₁) * (c₂.length + n₂) - c₁.length * c₂.length : ℕ) : ℝ≥0∞) *
          (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro p
    induction p with
    | pure a =>
      intro n₁ n₂ c₁ c₂ _ _ hnc
      simp [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply, hnc]
    | liftBind op cont ih =>
      intro n₁ n₂ c₁ c₂ h1 h2 hnc
      rw [IsCostBounded.liftBind_iff] at h1 h2
      rcases op with k | q
      · simp only [Sum.elim_inl] at h1 h2
        rw [show PFunctor.FreeM.liftBind (Sum.inl k) cont =
              ProbOracleComp.sample (ProbComp.unifFin k) >>= cont from rfl,
          ProbOracleComp.runWith_sample_bind, PMF.toOuterMeasure_bind_apply]
        exact Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun x =>
          ih x n₁ n₂ c₁ c₂ (by simpa using h1.2 x) (by simpa using h2.2 x) hnc
      · simp only [Sum.elim_inr] at h1 h2
        rw [show PFunctor.FreeM.liftBind (Sum.inr q) cont =
              ProbOracleComp.query q >>= cont from rfl,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        rcases q with q₁ | q₂
        · simp only [hStep, memoizeSum_inl, PMF.bind_map] at h1 h2 ⊢
          exact hMemo q₁ c₁ c₂ n₁ n₂ h1.1
            (fun x => ProbOracleComp.runWith hStep (cont x.1) (x.2, c₂)) _
            (fun v => ih v (n₁ - 1) n₂ c₁ c₂ (h1.2 v) (by simpa using h2.2 v) hnc)
            fun v hv => by
              have hnc' : ¬ HasCrossCollision ((q₁, v) :: c₁, c₂) := fun ⟨a, ha, b, hb, hab⟩ =>
                (List.mem_cons.mp ha).elim
                  (fun heq => hv (List.mem_map.mpr ⟨b, hb, by rw [← hab, heq]⟩))
                  fun htl => hnc ⟨a, htl, b, hb, hab⟩
              simpa [List.length_cons] using
                ih v (n₁ - 1) n₂ ((q₁, v) :: c₁) c₂ (h1.2 v) (by simpa using h2.2 v) hnc'
        · simp only [hStep, memoizeSum_inr, PMF.bind_map] at h1 h2 ⊢
          refine (hMemo q₂ c₂ c₁ n₂ n₁ h2.1
            (fun x => ProbOracleComp.runWith hStep (cont x.1) (c₁, x.2)) _
            (fun v => by
              simpa only [Nat.mul_comm] using
                ih v n₁ (n₂ - 1) c₁ c₂ (by simpa using h1.2 v) (h2.2 v) hnc)
            fun v hv => by
              have hnc' : ¬ HasCrossCollision (c₁, (q₂, v) :: c₂) := fun ⟨a, ha, b, hb, hab⟩ =>
                (List.mem_cons.mp hb).elim
                  (fun heq => hv (List.mem_map.mpr ⟨a, ha, by rw [hab, heq]⟩))
                  fun htl => hnc ⟨a, ha, b, htl, hab⟩
              simpa only [List.length_cons, Nat.mul_comm] using
                ih v n₁ (n₂ - 1) c₁ ((q₂, v) :: c₂) (by simpa using h1.2 v) (h2.2 v) hnc').trans_eq
            (by rw [Nat.mul_comm, Nat.mul_comm c₂.length])
  simpa using hgen prog q₁ q₂ [] [] hq₁ hq₂ fun ⟨_, h, _⟩ => nomatch h

end Cslib.RandomOracle
