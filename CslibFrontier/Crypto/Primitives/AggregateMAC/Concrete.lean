/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AggregateMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Aggregate MAC Games, Base-MAC Transfer, and Exponent-Two Attacks

Packages `Cslib.Crypto.Primitives.AggregateMAC` into resource-indexed `Game.SuccWithin` security
bounds, a conditional non-adaptive single-key base-MAC reduction step, and exponent-two
cancellation refutations over arbitrary resource predicates `{Within}`:

1. **Random-oracle `(Fintype.card (T n) : ℝ≥0)⁻¹` upper bounds (`aggMacStaticRO_succWithin`,
   `aggMacCondRO_succWithin`):** enforce unqueried witness freshness and coprime multiplicity inside
   `aggMacStaticROGame` and `aggMacCondROGame`, giving `(Fintype.card (T n) : ℝ≥0)⁻¹`
   `Game.SuccWithin` upper bounds over arbitrary `{Within}` via `eval_aggVerify_randomOracle_eq`
   and `eval_aggVerify_cond_randomOracle_eq`.
2. **Non-adaptive deterministic base-MAC transfer (`succProbability_aggMacFreshForgeGame_le`,
   `succWithin_aggMacFreshForge_of_reduction_within`):** `BaseMacForger` and `AggMacFreshForger`
   commit to all queries in one batch before observing tags from a single secret key `mac n sk`,
   and the aggregate adversary must produce a unique multiplicity-1 fresh entry `entries iStar` with
   `∀ j ≠ iStar, entries j ∈ qs`. `aggToBaseMacForger` subtracts the queried tags to recover
   `mac n sk (entries iStar)` (`succProbability_aggMacFreshForgeGame_le`);
   `succWithin_aggMacFreshForge_of_reduction_within` is a conditional algebraic transfer step
   taking `hwithin` (not Theorem 1 of Katz–Lindell 2008, which handles arbitrary non-empty fresh
   subsets via adaptive post-forgery base-MAC queries, and carrying no `#5285` description-size or
   running-time certificate).
3. **Exponent-two cancellation refutations:**
   - `aggMacDupROAttacker`: in a monoid with `∀ x : T n, x + x = 0`, an adversary making zero
     queries forges `[e, e]` with tag `0` in `aggMacROUnconstrainedGame` (which requires unqueried
     in-batch membership `0 < entryCount attempt.entries eStar` without coprime multiplicity) with
     probability `1` (`eval_aggVerify_dup_eq_one`).
   - `aggMacCancelMiddleAttacker`: querying `lhs ++ shared` and `shared ++ rhs` lets an adversary
     forge `lhs ++ rhs` with tag `τ₁ + τ₂` in `aggMacCancelMiddleGame` with probability `1`
     (`aggVerify_cancel_middle`) when shared-sub-batch cancellation is unguarded.

## Main definitions

* `Cslib.Crypto.Primitives.AggregateMAC.StaticROAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacStaticROGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.CondROAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCondROGame`: ideal random-oracle games.
* `Cslib.Crypto.Primitives.AggregateMAC.BaseMacForger`,
  `Cslib.Crypto.Primitives.AggregateMAC.baseMacForgeGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.AggMacFreshForger`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacFreshForgeGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggToBaseMacForger`: non-adaptive single-key batch
  forgery games and tag-subtraction reduction.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMacROUnconstrainedGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacDupROAttacker`,
  `Cslib.Crypto.Primitives.AggregateMAC.CancelMiddleInstance`,
  `Cslib.Crypto.Primitives.AggregateMAC.BatchCancelAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCancelMiddleGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCancelMiddleAttacker`: exponent-two attack games.

## Main results

* `Cslib.Crypto.Primitives.AggregateMAC.aggMacStaticRO_succWithin`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCondRO_succWithin`: `(card T)⁻¹` RO `SuccWithin`
  upper bounds over arbitrary `{Within}`.
* `Cslib.Crypto.Primitives.AggregateMAC.succProbability_aggMacFreshForgeGame_le`: unconditional
  pointwise success-probability bound reducing `aggMacFreshForgeGame` to `baseMacForgeGame`.
* `Cslib.Crypto.Primitives.AggregateMAC.succWithin_aggMacFreshForge_of_reduction_within`:
  conditional non-adaptive deterministic single-key `Game.SuccWithin` transfer step (not
  Katz–Lindell 2008 Theorem 1).
* `Cslib.Crypto.Primitives.AggregateMAC.not_aggMacROUnconstrained_succWithin_of_admits`,
  `Cslib.Crypto.Primitives.AggregateMAC.succProbability_aggMacROUnconstrainedGame_eq_zero`,
  `Cslib.Crypto.Primitives.AggregateMAC.not_aggMacCancelMiddle_succWithin_of_admits`:
  probability-`1` exponent-two refutations over admitting `{Within}` and witness-failure boundary.

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, in *Topics in
  Cryptology – CT-RSA 2008*, LNCS vol. 4964, Springer, 2008.
-/

public section

namespace Cslib.Crypto.Primitives.AggregateMAC

open Cslib.Probability
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open scoped NNReal ENNReal

/-! ### Ideal random-oracle concrete `Game.SuccWithin` bounds -/

/-- Static-query deterministic aggregate-MAC adversary picking a forgery attempt together with a
candidate witness entry. -/
structure StaticROAdversary (K M T : ℕ → Type) (queries : ∀ n, Finset (Entry (K n) (M n))) where
  /-- Forgery output as a function of the oracle transcript on `queries n`. -/
  forge : ∀ n, ((q : queries n) → T n) → Forgery (K n) (M n) (T n)
  /-- Candidate unqueried witness entry; `aggMacStaticROGame` checks `eStar ∉ queries n` and
  `Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n))` (which forces batch
  membership whenever `2 ≤ Fintype.card (T n)`). -/
  pickFresh : ∀ n, ((q : queries n) → T n) → Entry (K n) (M n)

/-- Static-query random-oracle aggregate-MAC game: draws a uniform random function `f : Entry → T`
and checks freshness, coprime multiplicity, and `aggVerify`. -/
noncomputable def aggMacStaticROGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ) : Game :=
  (uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
    let v := (queries n).restrict f
    let attempt := A.forge n v
    let eStar := A.pickFresh n v
    decide (eStar ∉ queries n ∧
      Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n)) ∧
      aggVerify f attempt.entries attempt.tag)

/-- Random-oracle `(Fintype.card (T n) : ℝ≥0)⁻¹` `Game.SuccWithin` upper bound for static
adversaries over arbitrary `{Within}`; unqueried coprime freshness is enforced inside
`aggMacStaticROGame`. -/
theorem aggMacStaticRO_succWithin (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    {Resource : Type*} (Within : ℕ → Resource → StaticROAdversary K M T queries → Prop) :
    Game.SuccWithin (aggMacStaticROGame K M T queries) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  by_cases hne : ∃ e₀, e₀ ∉ queries n
  · obtain ⟨e₀, he₀⟩ := hne
    let good : ((q : queries n) → T n) → Prop := fun v =>
      A.pickFresh n v ∉ queries n ∧
        Nat.Coprime (entryCount (A.forge n v).entries (A.pickFresh n v)) (Fintype.card (T n))
    let forge' : ((q : queries n) → T n) → Forgery (K n) (M n) (T n) := fun v =>
      if good v then A.forge n v else ⟨1, fun _ => e₀, 0⟩
    let pickFresh' : ((q : queries n) → T n) → Entry (K n) (M n) := fun v =>
      if good v then A.pickFresh n v else e₀
    have hfresh' : ∀ v, pickFresh' v ∉ queries n := fun v => by
      by_cases hv : good v
      · simp [pickFresh', hv, hv.1]
      · simp [pickFresh', hv, he₀]
    have hcop' : ∀ v, Nat.Coprime (entryCount (forge' v).entries (pickFresh' v))
        (Fintype.card (T n)) := fun v => by
      by_cases hv : good v
      · have hfg : forge' v = A.forge n v := by simp [forge', hv]
        have hpf : pickFresh' v = A.pickFresh n v := by simp [pickFresh', hv]
        rw [hfg, hpf]
        exact hv.2
      · have hfg : forge' v = ⟨1, fun _ => e₀, 0⟩ := by simp [forge', hv]
        have hpf : pickFresh' v = e₀ := by simp [pickFresh', hv]
        rw [hfg, hpf]
        simp [entryCount]
    have hmono : (aggMacStaticROGame K M T queries A n) true ≤
        ((uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
          decide (aggVerify f (forge' ((queries n).restrict f)).entries
            (forge' ((queries n).restrict f)).tag)) true := by
      refine Cslib.Probability.PMF.map_true_mono _ fun f _ hf => ?_
      rw [decide_eq_true_eq] at hf ⊢
      rcases hf with ⟨hf1, hf2, hf3⟩
      have hv : good ((queries n).restrict f) := ⟨hf1, hf2⟩
      have hfg : forge' ((queries n).restrict f) = A.forge n ((queries n).restrict f) := by
        simp [forge', hv]
      rw [hfg]
      exact hf3
    have heq : ((uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
          decide (aggVerify f (forge' ((queries n).restrict f)).entries
            (forge' ((queries n).restrict f)).tag)) true =
        (Fintype.card (T n) : ℝ≥0∞)⁻¹ := by
      rw [PMF.map, Function.comp_def, Cslib.Probability.PMF.bind_pure_decide_apply_true]
      exact eval_aggVerify_randomOracle_eq (queries n) forge' pickFresh' hfresh' hcop'
    simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
      ENNReal.toNNReal_mono (by simp) (hmono.trans_eq heq)
  · have hmem : ∀ e, e ∈ queries n := fun e => Classical.byContradiction fun hn => hne ⟨e, hn⟩
    have hpure : aggMacStaticROGame K M T queries A n = PMF.pure false := by
      refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun f _ => ?_
      exact decide_eq_false fun h => absurd (hmem (A.pickFresh n ((queries n).restrict f))) h.1
    simp [Game.succProbability, hpure]

/-- Fixed-transcript forgery attempt paired with a candidate witness entry. -/
structure CondROAdversary (K M T : ℕ → Type) where
  /-- Attempted batch and candidate tag. -/
  attempt : ∀ n, Forgery (K n) (M n) (T n)
  /-- Candidate witness entry outside `S n`; `aggMacCondROGame` checks `eStar ∉ S n` and
  `Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n))` (which forces batch
  membership whenever `2 ≤ Fintype.card (T n)`). -/
  eStar : ∀ n, Entry (K n) (M n)

/-- Transcript-conditioned aggregate-MAC random-oracle game over `consistentFuns (S n) (v n)`
enforcing witness freshness `eStar ∉ S n`, coprime multiplicity, and `aggVerify`. -/
noncomputable def aggMacCondROGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (S : ∀ n, Finset (Entry (K n) (M n))) (v : ∀ n, (q : S n) → T n)
    (A : CondROAdversary K M T) (n : ℕ) : Game :=
  (uniformOfFinset (consistentFuns (S n) (v n)) (consistentFuns_nonempty (S n) (v n))).map
    fun f =>
      let attempt := A.attempt n
      let eStar := A.eStar n
      decide (eStar ∉ S n ∧
        Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n)) ∧
        aggVerify f attempt.entries attempt.tag)

/-- Transcript-conditioned `(Fintype.card (T n) : ℝ≥0)⁻¹` `Game.SuccWithin` upper bound over
arbitrary `{Within}`; freshness and coprime multiplicity are enforced inside
`aggMacCondROGame`. -/
theorem aggMacCondRO_succWithin (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (S : ∀ n, Finset (Entry (K n) (M n))) (v : ∀ n, (q : S n) → T n)
    {Resource : Type*} (Within : ℕ → Resource → CondROAdversary K M T → Prop) :
    Game.SuccWithin (aggMacCondROGame K M T S v) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  by_cases hok : A.eStar n ∉ S n ∧
      Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (T n))
  · have hpred : ∀ f : Entry (K n) (M n) → T n,
        decide (A.eStar n ∉ S n ∧
          Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (T n)) ∧
          aggVerify f (A.attempt n).entries (A.attempt n).tag) =
        decide (aggVerify f (A.attempt n).entries (A.attempt n).tag) := fun f => by
      rw [decide_eq_decide]
      exact ⟨fun h => h.2.2, fun h => ⟨hok.1, hok.2, h⟩⟩
    have htrue : aggMacCondROGame K M T S v A n true = (Fintype.card (T n) : ℝ≥0∞)⁻¹ := by
      rw [aggMacCondROGame, PMF.map, Function.comp_def]
      dsimp only
      simp_rw [hpred]
      rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
      exact eval_aggVerify_cond_randomOracle_eq (S n) (v n) (A.attempt n) (A.eStar n)
        hok.1 hok.2
    simpa only [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
      using le_rfl
  · have hpure : aggMacCondROGame K M T S v A n = PMF.pure false := by
      refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun f _ => ?_
      exact decide_eq_false fun h => hok ⟨h.1, h.2.1⟩
    simp [Game.succProbability, hpure]

/-! ### Non-adaptive deterministic single-key base-MAC reduction -/

/-- Non-adaptive (one-shot batch) base-MAC forger committing to a query list `qs` before seeing
responses from a deterministic single-key MAC, then outputting `(eStar, tStar)`. -/
structure BaseMacForger (K M T : ℕ → Type) where
  /-- Private adversary state passed from query selection to forgery output. -/
  State : ℕ → Type
  /-- First stage: non-adaptively commit to entries to query from the base MAC. -/
  queries : ∀ n, ProbComp (List (Entry (K n) (M n)) × State n)
  /-- Second stage: output forged `(entry, tag)` given the responses for `qs`. -/
  finish : ∀ n, State n → List (T n) → ProbComp (Entry (K n) (M n) × T n)

/-- Concrete non-adaptive chosen-message game for a deterministic single-key MAC family `mac`. -/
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

/-- Non-adaptive (one-shot batch) aggregate-MAC adversary querying individual entries before seeing
tags, then outputting `(forgery, iStar)` identifying a unique multiplicity-1 unqueried index
`iStar`. -/
structure AggMacFreshForger (K M T : ℕ → Type) where
  /-- Private adversary state. -/
  State : ℕ → Type
  /-- First stage: non-adaptively commit to entries to query. -/
  queries : ∀ n, ProbComp (List (Entry (K n) (M n)) × State n)
  /-- Second stage: output an aggregate forgery and fresh-entry index `iStar`. -/
  finish : ∀ n, State n → List (T n) → ProbComp (Σ f : Forgery (K n) (M n) (T n), Fin f.size)

/-- Concrete single-fresh-entry non-adaptive aggregate-MAC game under a deterministic single-key
MAC `mac`: adversary wins iff `f.entries iStar` is unqueried, all other indices `j ≠ iStar` were
queried (`∀ j ≠ iStar, f.entries j ∈ qs`), and `aggVerify (mac n sk)` accepts. Unlike adaptive
EUF-CMA (`Katz–Lindell 2008`, Theorem 1), non-adaptive batches with multiple fresh entries are not
admitted. -/
noncomputable def aggMacFreshForgeGame (K M T Key : ℕ → Type)
    [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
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
  induction qs with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases hax : a = x
    · simp [hax]
    · have htl : x ∈ tl := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp [hax, ih htl]

/-- Explicit non-adaptive reduction from `AggMacFreshForger` to `BaseMacForger`: subtracts the
queried tags for all indices `j ≠ iStar` from `f.tag` to isolate `mac n sk (f.entries iStar)`. -/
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

/-- Unconditional pointwise bound reducing the non-adaptive deterministic single-key unique-fresh
aggregate forgery game `aggMacFreshForgeGame` to `baseMacForgeGame` via `aggToBaseMacForger`. -/
theorem succProbability_aggMacFreshForgeGame_le (K M T Key : ℕ → Type)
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

/-- Conditional algebraic reduction step for `aggMacFreshForgeGame`, parameterized by `hwithin` over
`{WithinAgg}` and `{WithinBase}` for the non-adaptive deterministic single-key base-MAC transfer
`aggToBaseMacForger`. This helper is not the cited Katz–Lindell (2008) Theorem 1 endpoint (which
requires adaptive post-forgery base-MAC queries for multiple fresh entries) and carries no encoded
TM/Word-RAM running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`,
`#11120`); instantiating `{WithinAgg}`/`{WithinBase}` with unbounded-description computational
classes does not resolve asymptotic satisfiability. -/
theorem succWithin_aggMacFreshForge_of_reduction_within (K M T Key : ℕ → Type)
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

/-! ### Exponent-two duplicate & middle-cancellation attacks (`succProbability = 1`) -/

/-- Unconstrained static-query random-oracle game (omitting coprime multiplicity while requiring
unqueried batch membership `0 < entryCount attempt.entries eStar`): rejects empty batches and
queried replays paired with an unqueried witness, while permitting even-multiplicity cancellation
in exponent-two monoids. -/
noncomputable def aggMacROUnconstrainedGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ) : Game :=
  (uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
    let v := (queries n).restrict f
    let attempt := A.forge n v
    let eStar := A.pickFresh n v
    decide (eStar ∉ queries n ∧ 0 < entryCount attempt.entries eStar ∧
      aggVerify f attempt.entries attempt.tag)

/-- If every oracle transcript causes `A.pickFresh n v` to be queried or to have multiplicity `0` in
`(A.forge n v).entries`, then `aggMacROUnconstrainedGame` rejects with probability `0`. -/
theorem succProbability_aggMacROUnconstrainedGame_eq_zero (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ)
    (hfail : ∀ v, A.pickFresh n v ∈ queries n ∨
      entryCount (A.forge n v).entries (A.pickFresh n v) = 0) :
    Game.succProbability (aggMacROUnconstrainedGame K M T queries A n) = 0 := by
  have hpure : aggMacROUnconstrainedGame K M T queries A n = PMF.pure false := by
    refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun f _ => ?_
    refine decide_eq_false fun ⟨hf1, hf2, _⟩ => ?_
    rcases hfail ((queries n).restrict f) with hmem | hzero
    · exact hf1 hmem
    · exact absurd hzero hf2.ne'
  simp [Game.succProbability, hpure]

/-- Zero-query duplicate-entry attacker `[e, e]` with tag `0` for monoids of exponent two. -/
def aggMacDupROAttacker (K M T : ℕ → Type)
    [∀ n, Zero (T n)] (queries : ∀ n, Finset (Entry (K n) (M n)))
    (eChoice : ∀ n, Entry (K n) (M n)) : StaticROAdversary K M T queries where
  forge := fun n _ => ⟨2, fun _ : Fin 2 => eChoice n, 0⟩
  pickFresh := fun n _ => eChoice n

/-- In any additive commutative monoid with `∀ x : T n, x + x = 0`, `aggMacDupROAttacker` (with
`eChoice n ∉ queries n`) wins `aggMacROUnconstrainedGame` with probability `1`, refuting sub-`1`
`Game.SuccWithin` over arbitrary admitting `{Within}` when coprime multiplicity is omitted. -/
theorem not_aggMacROUnconstrained_succWithin_of_admits (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (eChoice : ∀ n, Entry (K n) (M n))
    {Resource : Type*} (Within : ℕ → Resource → StaticROAdversary K M T queries → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (htwo : ∀ x : T n, x + x = 0)
    (hfresh : eChoice n ∉ queries n)
    (hA : Within n r (aggMacDupROAttacker K M T queries eChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (aggMacROUnconstrainedGame K M T queries) Within ε := by
  intro hsucc
  have hcount : 0 < entryCount (fun _ : Fin 2 => eChoice n) (eChoice n) := by
    simp [entryCount]
  have hpure : aggMacROUnconstrainedGame K M T queries
      (aggMacDupROAttacker K M T queries eChoice) n = PMF.pure true := by
    refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun f hfmem => ?_
    have hdup := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp
      (eval_aggVerify_dup_eq_one htwo (eChoice n)) hfmem
    exact decide_eq_true ⟨hfresh, hcount, hdup⟩
  have heq : Game.succProbability (aggMacROUnconstrainedGame K M T queries
      (aggMacDupROAttacker K M T queries eChoice) n) = 1 := by
    simp [Game.succProbability, hpure]
  have hle := hsucc n r (aggMacDupROAttacker K M T queries eChoice) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

/-- Instance sampled by `aggMacCancelMiddleGame`: a tag evaluation map together with left, shared
middle, and right sub-batches of lengths `m`, `k`, and `r`. -/
structure CancelMiddleInstance (K M T : Type) (m k r : ℕ) where
  /-- Underlying tag-evaluation function. -/
  eval : Entry K M → T
  /-- Left non-shared sub-batch. -/
  lhs : Fin m → Entry K M
  /-- Shared middle sub-batch canceled by addition in exponent-two monoids. -/
  shared : Fin k → Entry K M
  /-- Right non-shared sub-batch. -/
  rhs : Fin r → Entry K M

/-- Adversary type for overlapping-batch aggregate MAC forgery: given valid tags `τ₁` for
`lhs ++ shared` and `τ₂` for `shared ++ rhs`, outputs a forged aggregate tag for `lhs ++ rhs`. -/
abbrev BatchCancelAdversary (K M T : ℕ → Type) (m k r : ℕ → ℕ) : Type :=
  ∀ n, (Fin (m n) → Entry (K n) (M n)) → (Fin (k n) → Entry (K n) (M n)) →
    (Fin (r n) → Entry (K n) (M n)) → T n → T n → ProbComp (T n)

/-- Concrete overlapping-batch cancellation game: given valid tags `τ₁` for `lhs ++ shared` and
`τ₂` for `shared ++ rhs`, adversary outputs `τStar` and wins iff `aggVerify eval (Fin.addCases lhs
rhs) τStar`. Enforces no freshness or `0 < k n` constraint on `(lhs, shared, rhs)` (when `k n = 0`,
`τ₁ + τ₂` verifies in every additive commutative monoid). -/
noncomputable def aggMacCancelMiddleGame (K M T : ℕ → Type) (m k r : ℕ → ℕ)
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
    (instDist : ∀ n, PMF (CancelMiddleInstance (K n) (M n) (T n) (m n) (k n) (r n)))
    (A : BatchCancelAdversary K M T m k r) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let τ₁ := aggMac inst.eval (Fin.addCases inst.lhs inst.shared)
    let τ₂ := aggMac inst.eval (Fin.addCases inst.shared inst.rhs)
    ProbComp.eval do
      let τStar ← A n inst.lhs inst.shared inst.rhs τ₁ τ₂
      return decide (aggVerify inst.eval (Fin.addCases inst.lhs inst.rhs) τStar)

/-- Explicit exponent-two middle-cancellation attacker returning `τ₁ + τ₂`. -/
def aggMacCancelMiddleAttacker (K M T : ℕ → Type) (m k r : ℕ → ℕ) [∀ n, Add (T n)] :
    BatchCancelAdversary K M T m k r :=
  fun _ _ _ _ τ₁ τ₂ => pure (τ₁ + τ₂)

/-- In any additive commutative monoid with `∀ x : T n, x + x = 0`, `aggMacCancelMiddleAttacker`
wins `aggMacCancelMiddleGame` with probability `1` via `aggVerify_cancel_middle`, refuting sub-`1`
`Game.SuccWithin` over arbitrary admitting `{Within}`. -/
theorem not_aggMacCancelMiddle_succWithin_of_admits (K M T : ℕ → Type) (m k r : ℕ → ℕ)
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
    (instDist : ∀ n, PMF (CancelMiddleInstance (K n) (M n) (T n) (m n) (k n) (r n)))
    {Resource : Type*} (Within : ℕ → Resource → BatchCancelAdversary K M T m k r → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (htwo : ∀ x : T n, x + x = 0)
    (hA : Within n res (aggMacCancelMiddleAttacker K M T m k r)) (hlt : ε n res < 1) :
    ¬ Game.SuccWithin (aggMacCancelMiddleGame K M T m k r instDist) Within ε := by
  intro hsucc
  have heq : Game.succProbability (aggMacCancelMiddleGame K M T m k r instDist
      (aggMacCancelMiddleAttacker K M T m k r) n) = 1 := by
    have hpure : aggMacCancelMiddleGame K M T m k r instDist
        (aggMacCancelMiddleAttacker K M T m k r) n = PMF.pure true := by
      refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun inst _ => ?_
      simp only [aggMacCancelMiddleAttacker, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      exact congrArg PMF.pure (decide_eq_true
        (aggVerify_cancel_middle htwo inst.eval inst.lhs inst.shared inst.rhs rfl rfl))
    simp [Game.succProbability, hpure]
  have hle := hsucc n res (aggMacCancelMiddleAttacker K M T m k r) hA
  rw [heq] at hle
  exact absurd hle hlt.not_ge

end Cslib.Crypto.Primitives.AggregateMAC
