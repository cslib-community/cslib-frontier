/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AggregateMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Aggregate MAC Games, Base-MAC Reductions, and Exponent-Two Cancellation Attacks

Packages `Cslib.Crypto.Primitives.AggregateMAC` into resource-indexed `Game.SuccWithin` security
bounds, concrete reductions, and exact `= 1` structural attacks over arbitrary resource predicates
`Within`:

1. **Exact `(Fintype.card (T n) : ℝ≥0)⁻¹` ideal random-oracle bounds (`aggMacStaticRO_succWithin`,
   `aggMacCondRO_succWithin`):** packages `eval_aggVerify_randomOracle_eq` and
   `eval_aggVerify_cond_randomOracle_eq` into `Game.SuccWithin` over arbitrary `{Within}`.
2. **Batch completeness (`aggMacValidSum_succWithin`):** `0`-error `Game.SuccWithin` check that
   aggregating individually valid tags passes `aggVerify` via `aggVerify_sum_of_valid`.
3. **Concrete reduction step to base-MAC EUF-CMA (`succWithin_aggMacFreshForge_of_baseMac`):** any
   chosen-message aggregate adversary producing a forged batch with one unqueried index `iStar`
   among queried entries transfers (`Game.SuccWithin.of_reduction`, loss `1`, error `0`) to a base
   MAC adversary `aggToBaseMacForger` recovering the individual tag of `entries iStar`, conditioned
   on `WithinBase` admission `hwithin`.
4. **Exact `= 1` exponent-two cancellation breaks:**
   - `aggMacDupROAttacker`: in a group with `∀ x : T n, x + x = 0`, an adversary making zero
     queries forges `[e, e]` with tag `0` in the random-oracle model with probability `1` when the
     coprime-multiplicity check is omitted (`eval_aggVerify_dup_eq_one`).
   - `aggMacCancelMiddleAttacker`: querying `lhs ++ shared` and `shared ++ rhs` lets an adversary
     forge `lhs ++ rhs` with tag `τ₁ + τ₂` (`aggVerify_cancel_middle`) with probability `1` when
     overlapping-batch cancellation is unguarded.

## Main definitions

* `Cslib.Crypto.Primitives.AggregateMAC.StaticROAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacStaticROGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.CondROAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCondROGame`: ideal random-oracle games.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMacValidSumGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.baseMacForgeGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacFreshForgeGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggToBaseMacForger`: completeness and base-MAC reduction.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMacROUnconstrainedGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacDupROAttacker`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCancelMiddleGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCancelMiddleAttacker`: exponent-two attack games.

## Main results

* `Cslib.Crypto.Primitives.AggregateMAC.aggMacStaticRO_succWithin`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCondRO_succWithin`: exact `(card T)⁻¹` RO bounds.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMacValidSum_succWithin`: `0`-error batch completeness.
* `Cslib.Crypto.Primitives.AggregateMAC.succWithin_aggMacFreshForge_of_baseMac`: conditional
  concrete base-MAC EUF-CMA reduction step.
* `Cslib.Crypto.Primitives.AggregateMAC.not_aggMacROUnconstrained_succWithin_of_admits`,
  `Cslib.Crypto.Primitives.AggregateMAC.not_aggMacCancelMiddle_succWithin_of_admits`: exact `= 1`
  exponent-two cancellation refutations over arbitrary admitting `{Within}`.

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, in *Topics in
  Cryptology – CT-RSA 2008*, LNCS vol. 4964, Springer, 2008.
-/

@[expose] public section

namespace Cslib.Crypto.Primitives.AggregateMAC

open Cslib.Probability
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open scoped NNReal ENNReal

/-! ### Private probability helpers -/

private theorem succProbability_bind_pure_false {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure false) :
    Game.succProbability (d.bind f) = 0 := by
  rw [PMF.bind_eq_pure_of_forall_mem_support hf]
  simp [Game.succProbability]

private theorem succProbability_bind_pure_true {α : Type*} (d : PMF α) (f : α → PMF Bool)
    (hf : ∀ a ∈ d.support, f a = PMF.pure true) :
    Game.succProbability (d.bind f) = 1 := by
  rw [PMF.bind_eq_pure_of_forall_mem_support hf]
  simp [Game.succProbability]

private theorem eval_bind_pure_const {α : Type} (c : ProbComp α) (p : α → Bool) (b : Bool)
    (hp : ∀ a ∈ (ProbComp.eval c).support, p a = b) :
    ProbComp.eval (do let a ← c; return p a) = PMF.pure b := by
  rw [ProbComp.eval_bind]
  exact PMF.bind_eq_pure_of_forall_mem_support fun a ha => by rw [ProbComp.eval_pure, hp a ha]

private theorem toNNReal_inv_fintype_card (T : Type*) [Fintype T] :
    ((Fintype.card T : ℝ≥0∞)⁻¹).toNNReal = (Fintype.card T : ℝ≥0)⁻¹ := by
  rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-! ### Ideal random-oracle concrete `Game.SuccWithin` bounds -/

/-- Static-query deterministic aggregate-MAC adversary picking a forgery attempt together with an
unqueried coprime-multiplicity witness entry. -/
structure StaticROAdversary (K M T : ℕ → Type) (queries : ∀ n, Finset (Entry (K n) (M n))) where
  /-- Forgery output as a function of the oracle transcript on `queries n`. -/
  forge : ∀ n, ((q : queries n) → T n) → Forgery (K n) (M n) (T n)
  /-- Witness entry inside the forged batch. -/
  pickFresh : ∀ n, ((q : queries n) → T n) → Entry (K n) (M n)

/-- Static-query random-oracle aggregate-MAC game: draws a uniform random function `f : Entry → T`
and checks freshness, coprime multiplicity, and `aggVerify`. -/
noncomputable def aggMacStaticROGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ) : Game :=
  (uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
    let v := (queries n).restrict f
    let attempt := A.forge n v
    let eStar := A.pickFresh n v
    decide (eStar ∉ queries n ∧
      Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n)) ∧
      aggVerify f attempt.entries attempt.tag)

/-- Exact `(Fintype.card (T n) : ℝ≥0)⁻¹` random-oracle `Game.SuccWithin` security for static
adversaries preserving unqueried coprime witnesses, over arbitrary `{Within}`. -/
theorem aggMacStaticRO_succWithin (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    {Resource : Type*} (Within : ℕ → Resource → StaticROAdversary K M T queries → Prop)
    (hvalid : ∀ n r A, Within n r A →
      (∀ v, A.pickFresh n v ∉ queries n) ∧
      (∀ v, Nat.Coprime (entryCount (A.forge n v).entries (A.pickFresh n v))
        (Fintype.card (T n)))) :
    Game.SuccWithin (aggMacStaticROGame K M T queries) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  intro n r A hA
  obtain ⟨hfresh, hcop⟩ := hvalid n r A hA
  have hmeas : (aggMacStaticROGame K M T queries A n) true ≤
      (uniformOfFintype (Entry (K n) (M n) → T n)).toOuterMeasure
        {f | aggVerify f (A.forge n ((queries n).restrict f)).entries
          (A.forge n ((queries n).restrict f)).tag} := by
    rw [aggMacStaticROGame, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun f => ?_
    by_cases hf : aggVerify f (A.forge n ((queries n).restrict f)).entries
        (A.forge n ((queries n).restrict f)).tag
    · simp only [Set.mem_ofPred_eq, hf, Set.indicator_of_mem]
      split_ifs <;> simp
    · simp [hf]
  have heq := eval_aggVerify_randomOracle_eq (queries n) (A.forge n) (A.pickFresh n) hfresh hcop
  have hle : (aggMacStaticROGame K M T queries A n) true ≤ (Fintype.card (T n) : ℝ≥0∞)⁻¹ :=
    hmeas.trans heq.le
  dsimp only
  rw [Game.succProbability, ← toNNReal_inv_fintype_card (T n)]
  exact ENNReal.toNNReal_mono (by simp) hle

/-- Fixed-transcript forgery attempt paired with an unqueried witness entry. -/
structure CondROAdversary (K M T : ℕ → Type) where
  /-- Attempted batch and candidate tag. -/
  attempt : ∀ n, Forgery (K n) (M n) (T n)
  /-- Witness entry outside the static query set. -/
  eStar : ∀ n, Entry (K n) (M n)

/-- Transcript-conditioned aggregate-MAC random-oracle game over `consistentFuns (S n) (v n)`. -/
noncomputable def aggMacCondROGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (S : ∀ n, Finset (Entry (K n) (M n))) (v : ∀ n, (q : S n) → T n)
    (A : CondROAdversary K M T) (n : ℕ) : Game :=
  (uniformOfFinset (consistentFuns (S n) (v n)) (consistentFuns_nonempty (S n) (v n))).map
    fun f => decide (aggVerify f (A.attempt n).entries (A.attempt n).tag)

/-- Exact `(Fintype.card (T n) : ℝ≥0)⁻¹` transcript-conditioned `Game.SuccWithin` security over
arbitrary `{Within}` whenever `A.eStar n ∉ S n` and its multiplicity is coprime to `card (T n)`. -/
theorem aggMacCondRO_succWithin (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (S : ∀ n, Finset (Entry (K n) (M n))) (v : ∀ n, (q : S n) → T n)
    {Resource : Type*} (Within : ℕ → Resource → CondROAdversary K M T → Prop)
    (hvalid : ∀ n r A, Within n r A →
      A.eStar n ∉ S n ∧
      Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (T n))) :
    Game.SuccWithin (aggMacCondROGame K M T S v) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  intro n r A hA
  obtain ⟨heStar, hcop⟩ := hvalid n r A hA
  have heq := eval_aggVerify_cond_randomOracle_eq (S n) (v n) (A.attempt n) (A.eStar n) heStar hcop
  have hmeas : (aggMacCondROGame K M T S v A n) true =
      (uniformOfFinset (consistentFuns (S n) (v n))
        (consistentFuns_nonempty (S n) (v n))).toOuterMeasure
        {f | aggVerify f (A.attempt n).entries (A.attempt n).tag} := by
    rw [aggMacCondROGame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
  rw [Game.succProbability, hmeas, heq, toNNReal_inv_fintype_card (T n)]

/-! ### Batch completeness via `aggVerify_sum_of_valid` (`Game.SuccWithin` with `ε = 0`) -/

/-- Completeness adversary proposing batch entries given oracle evaluations. -/
abbrev ValidSumAdversary (K M T : ℕ → Type) : Type :=
  ∀ n, (Entry (K n) (M n) → T n) → ProbComp (Σ size : ℕ, Fin size → Entry (K n) (M n))

/-- Concrete completeness-failure game: adversary wins iff summing valid individual tags fails
`aggVerify`. -/
noncomputable def aggMacValidSumGame (K M T : ℕ → Type)
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
    (evalDist : ∀ n, PMF (Entry (K n) (M n) → T n))
    (A : ValidSumAdversary K M T) (n : ℕ) : Game :=
  (evalDist n).bind fun eval =>
    ProbComp.eval do
      let batch ← A n eval
      let tags : Fin batch.1 → T n := fun i => eval (batch.2 i)
      return decide (¬ aggVerify eval batch.2 (∑ i : Fin batch.1, tags i))

/-- Exact `0`-error aggregate completeness (`Game.SuccWithin`) over arbitrary `{Within}`. -/
theorem aggMacValidSum_succWithin (K M T : ℕ → Type)
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
    (evalDist : ∀ n, PMF (Entry (K n) (M n) → T n))
    {Resource : Type*} (Within : ℕ → Resource → ValidSumAdversary K M T → Prop) :
    Game.SuccWithin (aggMacValidSumGame K M T evalDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (succProbability_bind_pure_false (evalDist n) _ fun eval _ => ?_).le
  refine eval_bind_pure_const _ _ false fun batch _ => ?_
  rw [decide_eq_false_iff_not, not_not]
  exact aggVerify_sum_of_valid eval batch.2 (fun i => eval (batch.2 i)) fun _ => rfl

/-! ### Concrete reduction to underlying base-MAC EUF-CMA (`Game.SuccWithin.of_reduction`) -/

/-- Chosen-message base-MAC forger querying a list of entries before outputting `(eStar, tStar)`. -/
structure BaseMacForger (K M T : ℕ → Type) where
  /-- Private adversary state passed from query selection to forgery output. -/
  State : ℕ → Type
  /-- First stage: choose entries to query from the base MAC. -/
  queries : ∀ n, ProbComp (List (Entry (K n) (M n)) × State n)
  /-- Second stage: output forged `(entry, tag)` given oracle responses. -/
  finish : ∀ n, State n → List (T n) → ProbComp (Entry (K n) (M n) × T n)

/-- Concrete chosen-message base-MAC EUF-CMA game for a key-indexed MAC family `mac`. -/
noncomputable def baseMacForgeGame (K M T Key : ℕ → Type)
    [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    (keyDist : ∀ n, PMF (Key n)) (mac : ∀ n, Key n → Entry (K n) (M n) → T n)
    (B : BaseMacForger K M T) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    ProbComp.eval do
      let (qs, st) ← B.queries n
      let tags := qs.map (mac n sk)
      let (eStar, tStar) ← B.finish n st tags
      return decide (eStar ∉ qs ∧ tStar = mac n sk eStar)

/-- Chosen-message aggregate-MAC adversary querying individual entries and outputting `(forgery,
iStar)` identifying an unqueried batch index `iStar`. -/
structure AggMacFreshForger (K M T : ℕ → Type) where
  /-- Private adversary state. -/
  State : ℕ → Type
  /-- First stage: choose entries to query. -/
  queries : ∀ n, ProbComp (List (Entry (K n) (M n)) × State n)
  /-- Second stage: output an aggregate forgery and fresh-entry index `iStar`. -/
  finish : ∀ n, State n → List (T n) → ProbComp (Σ f : Forgery (K n) (M n) (T n), Fin f.size)

/-- Concrete single-fresh-entry aggregate-MAC EUF-CMA game: adversary wins iff `(entries iStar)`
is unqueried, all other batch indices `j ≠ iStar` were queried, and `aggVerify (mac sk)` accepts. -/
noncomputable def aggMacFreshForgeGame (K M T Key : ℕ → Type)
    [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, DecidableEq (T n)]
    (keyDist : ∀ n, PMF (Key n)) (mac : ∀ n, Key n → Entry (K n) (M n) → T n)
    (A : AggMacFreshForger K M T) (n : ℕ) : Game :=
  (keyDist n).bind fun sk =>
    ProbComp.eval do
      let (qs, st) ← A.queries n
      let tags := qs.map (mac n sk)
      let ⟨f, iStar⟩ ← A.finish n st tags
      return decide (f.entries iStar ∉ qs ∧
        (∀ j : Fin f.size, j ≠ iStar → f.entries j ∈ qs) ∧
        aggVerify (mac n sk) f.entries f.tag)

private theorem find_zip_map_eq {α T : Type*} [DecidableEq α] [Zero T]
    (f : α → T) (qs : List α) {x : α} (hx : x ∈ qs) :
    ((qs.zip (qs.map f)).find? (fun p => decide (p.1 = x))).elim 0 Prod.snd = f x := by
  have hmem_of : ∀ (l : List α), x ∈ l → (x, f x) ∈ l.zip (l.map f) := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a tl ih =>
      simp only [List.mem_cons] at hl
      rcases hl with rfl | htl
      · simp [List.zip_cons_cons]
      · exact List.mem_cons_of_mem _ (ih htl)
  have hfind : (qs.zip (qs.map f)).find? (fun p => decide (p.1 = x)) ≠ none := by
    intro hnone
    have hf := List.find?_eq_none.mp hnone (x, f x) (hmem_of qs hx)
    simp at hf
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hfind
  have hp_mem := List.mem_of_find?_eq_some hp
  have hp_pred : p.1 = x := by
    have := List.find?_some hp
    simpa only [decide_eq_true_eq] using this
  have hpair_of : ∀ (l : List α), p ∈ l.zip (l.map f) → p.2 = f p.1 := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a tl ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hl
      rcases hl with rfl | htl
      · rfl
      · exact ih htl
  simp only [hp, Option.elim_some]
  rw [hpair_of qs hp_mem, hp_pred]

/-- Explicit reduction from `AggMacFreshForger` to `BaseMacForger`: subtracts the queried tags
for all indices `j ≠ iStar` from `f.tag` to isolate `mac sk (f.entries iStar)`. -/
def aggToBaseMacForger (K M T : ℕ → Type)
    [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)] [∀ n, AddCommGroup (T n)]
    (A : AggMacFreshForger K M T) : BaseMacForger K M T where
  State := fun n => A.State n × List (Entry (K n) (M n))
  queries := fun n => do
    let (qs, st) ← A.queries n
    return (qs, (st, qs))
  finish := fun n st tags => do
    let ⟨f, iStar⟩ ← A.finish n st.1 tags
    let knownSum := ∑ j ∈ Finset.univ.erase iStar,
      ((st.2.zip tags).find? (fun p => decide (p.1 = f.entries j))).elim 0 Prod.snd
    return (f.entries iStar, f.tag - knownSum)

private theorem succProbability_aggMacFreshForgeGame_le (K M T Key : ℕ → Type)
    [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, DecidableEq (T n)]
    (keyDist : ∀ n, PMF (Key n)) (mac : ∀ n, Key n → Entry (K n) (M n) → T n)
    (A : AggMacFreshForger K M T) (n : ℕ) :
    Game.succProbability (aggMacFreshForgeGame K M T Key keyDist mac A n) ≤
      Game.succProbability
        (baseMacForgeGame K M T Key keyDist mac (aggToBaseMacForger K M T A) n) := by
  have himp (sk : Key n) :
      (ProbComp.eval do
        let (qs, st) ← A.queries n
        let tags := qs.map (mac n sk)
        let ⟨f, iStar⟩ ← A.finish n st tags
        return decide (f.entries iStar ∉ qs ∧
          (∀ j : Fin f.size, j ≠ iStar → f.entries j ∈ qs) ∧
          aggVerify (mac n sk) f.entries f.tag)) true ≤
      (ProbComp.eval do
        let (qs, st) ← (aggToBaseMacForger K M T A).queries n
        let tags := qs.map (mac n sk)
        let (eStar, tStar) ← (aggToBaseMacForger K M T A).finish n st tags
        return decide (eStar ∉ qs ∧ tStar = mac n sk eStar)) true := by
    simp only [aggToBaseMacForger, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply,
      PMF.pure_apply, mul_ite, mul_one, mul_zero, PMF.bind_bind, PMF.pure_bind]
    refine tsum_le_tsum fun ⟨qs, st⟩ => ?_
    refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun ⟨f, iStar⟩ => ?_) zero_le
    dsimp only
    by_cases hwin : f.entries iStar ∉ qs ∧
        (∀ j : Fin f.size, j ≠ iStar → f.entries j ∈ qs) ∧
        aggVerify (mac n sk) f.entries f.tag
    · obtain ⟨hfresh, hrest, hagg⟩ := hwin
      have hknown : (∑ j ∈ Finset.univ.erase iStar,
          ((qs.zip (qs.map (mac n sk))).find?
            (fun p => decide (p.1 = f.entries j))).elim 0 Prod.snd) =
          ∑ j ∈ Finset.univ.erase iStar, mac n sk (f.entries j) :=
        Finset.sum_congr rfl fun j hj =>
          find_zip_map_eq (mac n sk) qs (hrest j (Finset.mem_erase.mp hj).1)
      have hsplit : aggMac (mac n sk) f.entries =
          mac n sk (f.entries iStar) + ∑ j ∈ Finset.univ.erase iStar, mac n sk (f.entries j) := by
        rw [aggMac, ← Finset.add_sum_erase Finset.univ (fun j => mac n sk (f.entries j))
          (Finset.mem_univ iStar)]
      have htag : f.tag - (∑ j ∈ Finset.univ.erase iStar,
          ((qs.zip (qs.map (mac n sk))).find?
            (fun p => decide (p.1 = f.entries j))).elim 0 Prod.snd) =
          mac n sk (f.entries iStar) := by
        have hf : aggMac (mac n sk) f.entries = f.tag := hagg
        rw [hknown, ← hf, hsplit, add_sub_cancel_right]
      rw [decide_eq_true ⟨hfresh, hrest, hagg⟩, decide_eq_true ⟨hfresh, htag⟩]
    · rw [decide_eq_false_iff_not.mpr hwin]
      simp only [Bool.true_eq_false, ↓reduceIte, zero_le]
  have hle : aggMacFreshForgeGame K M T Key keyDist mac A n true ≤
      baseMacForgeGame K M T Key keyDist mac (aggToBaseMacForger K M T A) n true := by
    rw [aggMacFreshForgeGame, baseMacForgeGame, PMF.bind_apply, PMF.bind_apply]
    exact tsum_le_tsum fun sk => mul_le_mul_of_nonneg_left (himp sk) zero_le
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- Conditional concrete `Game.SuccWithin` transfer step: any base-MAC unforgeability bound `ε`
transfers with loss `1` and error `0` to `aggMacFreshForgeGame` via `Game.SuccWithin.of_reduction`
once the caller supplies the resource-admission map `hwithin` for `aggToBaseMacForger`
(#5285, #11120). -/
theorem succWithin_aggMacFreshForge_of_baseMac (K M T Key : ℕ → Type)
    [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, DecidableEq (T n)]
    (keyDist : ∀ n, PMF (Key n)) (mac : ∀ n, Key n → Entry (K n) (M n) → T n)
    {ResAgg ResBase : Type*}
    {WithinAgg : ℕ → ResAgg → AggMacFreshForger K M T → Prop}
    {WithinBase : ℕ → ResBase → BaseMacForger K M T → Prop}
    {ε : ℕ → ResBase → ℝ≥0}
    (hBase : Game.SuccWithin (baseMacForgeGame K M T Key keyDist mac) WithinBase ε)
    (mapRes : ℕ → ResAgg → ResBase)
    (hwithin : ∀ n r A, WithinAgg n r A →
      WithinBase n (mapRes n r) (aggToBaseMacForger K M T A)) :
    Game.SuccWithin (aggMacFreshForgeGame K M T Key keyDist mac) WithinAgg
      (fun n r => ε n (mapRes n r)) := by
  have hred := Game.SuccWithin.of_reduction hBase (aggToBaseMacForger K M T) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ A _ => by
      simpa only [one_mul, add_zero] using
        succProbability_aggMacFreshForgeGame_le K M T Key keyDist mac A n
  exact hred.mono fun _ _ => by simp

/-! ### Exact `= 1` exponent-two duplicate & middle-cancellation attacks -/

/-- Unconstrained static-query random-oracle game (omitting the coprime-multiplicity guard):
adversary wins whenever `aggVerify` accepts, even if `eStar` has non-coprime multiplicity. -/
noncomputable def aggMacROUnconstrainedGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ) : Game :=
  (uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
    let v := (queries n).restrict f
    let attempt := A.forge n v
    let eStar := A.pickFresh n v
    decide (eStar ∉ queries n ∧ aggVerify f attempt.entries attempt.tag)

/-- Zero-query duplicate-entry attacker `[e, e]` with tag `0` for groups of exponent two. -/
def aggMacDupROAttacker (K M T : ℕ → Type)
    [∀ n, Zero (T n)] (queries : ∀ n, Finset (Entry (K n) (M n)))
    (eChoice : ∀ n, Entry (K n) (M n)) : StaticROAdversary K M T queries where
  forge := fun n _ => ⟨2, fun _ : Fin 2 => eChoice n, 0⟩
  pickFresh := fun n _ => eChoice n

/-- In any group with `∀ x : T n, x + x = 0`, `aggMacDupROAttacker` (with `eChoice n ∉ queries n`)
wins `aggMacROUnconstrainedGame` with exact probability `1`, refuting sub-`1` `Game.SuccWithin`
over arbitrary admitting `{Within}` when coprime multiplicity is omitted. -/
theorem not_aggMacROUnconstrained_succWithin_of_admits (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (eChoice : ∀ n, Entry (K n) (M n))
    {Resource : Type*} (Within : ℕ → Resource → StaticROAdversary K M T queries → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (htwo : ∀ x : T n, x + x = 0)
    (hfresh : eChoice n ∉ queries n)
    (hA : Within n r (aggMacDupROAttacker K M T queries eChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (aggMacROUnconstrainedGame K M T queries) Within ε := by
  intro hsucc
  have htrue : aggMacROUnconstrainedGame K M T queries
      (aggMacDupROAttacker K M T queries eChoice) n true = 1 := by
    rw [aggMacROUnconstrainedGame, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_one_iff]
    intro f hfmem
    have hdup := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp
      (eval_aggVerify_dup_eq_one htwo (eChoice n)) hfmem
    exact decide_eq_true ⟨hfresh, hdup⟩
  have heq : Game.succProbability (aggMacROUnconstrainedGame K M T queries
      (aggMacDupROAttacker K M T queries eChoice) n) = 1 := by
    rw [Game.succProbability, htrue, ENNReal.toNNReal_one]
  have hle := hsucc n r (aggMacDupROAttacker K M T queries eChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Adversary type for overlapping-batch aggregate MAC forgery: given valid tags `τ₁` for
`lhs ++ shared` and `τ₂` for `shared ++ rhs`, outputs a forged aggregate tag for `lhs ++ rhs`. -/
abbrev BatchCancelAdversary (K M T : ℕ → Type) (m k r : ℕ → ℕ) : Type :=
  ∀ n, (Fin (m n) → Entry (K n) (M n)) → (Fin (k n) → Entry (K n) (M n)) →
    (Fin (r n) → Entry (K n) (M n)) → T n → T n → ProbComp (T n)

/-- Concrete overlapping-batch cancellation game: given valid tags `τ₁` for `lhs ++ shared` and
`τ₂` for `shared ++ rhs`, adversary outputs `τStar` and wins iff `aggVerify eval (Fin.addCases lhs
rhs) τStar`. -/
noncomputable def aggMacCancelMiddleGame (K M T : ℕ → Type) (m k r : ℕ → ℕ)
    [∀ n, AddCommGroup (T n)] [∀ n, DecidableEq (T n)]
    (instDist : ∀ n, PMF ((Entry (K n) (M n) → T n) × (Fin (m n) → Entry (K n) (M n)) ×
      (Fin (k n) → Entry (K n) (M n)) × (Fin (r n) → Entry (K n) (M n))))
    (A : BatchCancelAdversary K M T m k r) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let (eval, lhs, shared, rhs) := inst
    let τ₁ := aggMac eval (Fin.addCases lhs shared)
    let τ₂ := aggMac eval (Fin.addCases shared rhs)
    ProbComp.eval do
      let τStar ← A n lhs shared rhs τ₁ τ₂
      return decide (aggVerify eval (Fin.addCases lhs rhs) τStar)

/-- Explicit exponent-two middle-cancellation attacker returning `τ₁ + τ₂`. -/
def aggMacCancelMiddleAttacker (K M T : ℕ → Type) (m k r : ℕ → ℕ) [∀ n, Add (T n)] :
    BatchCancelAdversary K M T m k r :=
  fun _ _ _ _ τ₁ τ₂ => pure (τ₁ + τ₂)

/-- In any group with `∀ x : T n, x + x = 0`, `aggMacCancelMiddleAttacker` wins
`aggMacCancelMiddleGame` with exact probability `1` via `aggVerify_cancel_middle`, refuting
sub-`1` `Game.SuccWithin` over arbitrary admitting `{Within}`. -/
theorem not_aggMacCancelMiddle_succWithin_of_admits (K M T : ℕ → Type) (m k r : ℕ → ℕ)
    [∀ n, AddCommGroup (T n)] [∀ n, DecidableEq (T n)]
    (instDist : ∀ n, PMF ((Entry (K n) (M n) → T n) × (Fin (m n) → Entry (K n) (M n)) ×
      (Fin (k n) → Entry (K n) (M n)) × (Fin (r n) → Entry (K n) (M n))))
    {Resource : Type*} (Within : ℕ → Resource → BatchCancelAdversary K M T m k r → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (htwo : ∀ x : T n, x + x = 0)
    (hA : Within n res (aggMacCancelMiddleAttacker K M T m k r)) (hlt : ε n res < 1) :
    ¬ Game.SuccWithin (aggMacCancelMiddleGame K M T m k r instDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability (aggMacCancelMiddleGame K M T m k r instDist
      (aggMacCancelMiddleAttacker K M T m k r) n) = 1 := by
    refine succProbability_bind_pure_true (instDist n) _ fun inst _ => ?_
    refine eval_bind_pure_const _ _ true fun τStar hres => ?_
    simp only [aggMacCancelMiddleAttacker, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    exact decide_eq_true (aggVerify_cancel_middle htwo inst.1 inst.2.1 inst.2.2.1 inst.2.2.2
      (rfl : aggVerify inst.1 (Fin.addCases inst.2.1 inst.2.2.1) _)
      (rfl : aggVerify inst.1 (Fin.addCases inst.2.2.1 inst.2.2.2) _))
  have hle := hsucc n res (aggMacCancelMiddleAttacker K M T m k r) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.Primitives.AggregateMAC
