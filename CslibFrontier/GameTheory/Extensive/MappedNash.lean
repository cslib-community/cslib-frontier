/-
Copyright (c) 2026 Richard Dodson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.SequenceForm
import CslibFrontier.GameTheory.Strategic.Payoff
import Mathlib.Analysis.Convex.Combination

/-!
# Equilibria in the range of a strategy map

`exists_isBehaviorNash_map` applies in a game with perfect recall for every player, finitely
many players and finite nonempty action types. Let `R` send each player's behavior strategies
to behavior strategies. Suppose that `R` preserves finite mixtures, meaning that if `σ` has the
realization probabilities of the mixture of strategies `a s` with weights `w`
(`ExtensiveTree.RealizesMixture`), then `R σ` has those of the mixture of the strategies
`R (a s)` with the same weights. Suppose also that, against opponents in the range of `R`, `R σ`
earns the deviating player at least what a deviation `σ` earns. Then some profile in the range
of `R` is a behavioral Nash equilibrium of the whole game.

`R` need not be idempotent, and the context types need not be finite. With `R` the identity
this is the existence of a behavioral Nash equilibrium under perfect recall, and
`exists_isBehaviorNash` in `SequenceFormLP` is proved that way.

`BehaviorStrategy` and `ExtensiveTree.IsBehaviorNash` are defined in this file because
`SequenceFormLP` and `BehaviorGame` both use them.

## The proof

Only finitely many contexts of a player occur on terminal paths. The pure strategies on those
contexts, each followed by `R`, are the strategies of a finite game, which has a mixed
equilibrium. By perfect recall each mixture is realized by a behavior strategy
(`ExtensiveTree.RealizesMixture`), `R` carries it to a realization of the mixed equilibrium,
and the payoff condition turns any deviation into one inside the range of `R`.
-/

public section

namespace Cslib.GameTheory.Extensive

open Finset

noncomputable section

universe u v

section

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

/-- A behavior strategy of player `i`, bundled: weights `β : ∀ h : H i, Act i h → ℝ` with
`IsBehaviorStrategy β`. -/
abbrev BehaviorStrategy (H : ι → Type*) (Act : ∀ i, H i → Type) [∀ i h, Fintype (Act i h)]
    (i : ι) : Type _ :=
  {β : ∀ h : H i, Act i h → ℝ // IsBehaviorStrategy β}

/-- A behavioral strategy profile `β` is a **behavioral Nash equilibrium** if every player plays
a valid behavior strategy and no unilateral deviation to another behavior strategy strictly
increases expected payoff. -/
@[expose] def ExtensiveTree.IsBehaviorNash [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    (T : ExtensiveTree ι H Act) (β : ∀ i, ∀ h : H i, Act i h → ℝ) : Prop :=
  (∀ i, IsBehaviorStrategy (β i)) ∧
    ∀ i (β' : ∀ h : H i, Act i h → ℝ), IsBehaviorStrategy β' →
      T.evalBehavior (Function.update β i β') i ≤ T.evalBehavior β i

end

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}
  [DecidableEq ι] [∀ i h, Fintype (Act i h)] {j : ι} {T : ExtensiveTree ι H Act}
  [∀ i h, Nonempty (Act i h)]

/-- `T.RealizesMixture σ w a` says that for every sequence `e` of player `j`'s choices that is
a prefix of the player's sequence on some terminal path of `T`, the realization probability of
`e` under `σ` is `∑ s, w s *` its realization probability under `a s`. When `w` is a mixed
strategy, against fixed opponents `σ` gives every terminal path the same probability as the
mixture of the strategies `a s` with weights `w`. The definition itself puts no condition on
`w`. -/
@[expose] def ExtensiveTree.RealizesMixture {S : Type*} [Fintype S] (T : ExtensiveTree ι H Act)
    (σ : BehaviorStrategy H Act j) (w : S → ℝ) (a : S → BehaviorStrategy H Act j) : Prop :=
  ∀ e : Seq H Act j, (∃ z : Terminal T, e <+: z.seq j) →
    realizationProbBehavior σ.val e = ∑ s, w s * realizationProbBehavior (a s).val e

private theorem mixture {S : Type v} [Fintype S] (hp : T.PerfectRecall j)
    (a : S → BehaviorStrategy H Act j) {w : S → ℝ} (hw : IsMixedStrategy w) :
    ∃ σ, T.RealizesMixture σ w a := by
  let x := fun s => T.behaviorToRealizationPlan j (a s).val
  have hx : T.IsRealizationPlan j (∑ s, w s • x s) :=
    (convex_isRealizationPlan T j).sum_mem (fun s _ => hw.nonneg s) hw.sum_eq_one
      (fun s _ => isRealizationPlan_behaviorToRealizationPlan hp (a s).property)
  refine ⟨⟨_, isBehaviorStrategy_realizationPlanToBehavior hp hx⟩, fun e he => ?_⟩
  have heq := congrFun (behaviorToRealizationPlan_realizationPlanToBehavior hp hx) ⟨e, he⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x,
    ExtensiveTree.behaviorToRealizationPlan_apply] using heq

private theorem generates (hp : T.PerfectRecall j) :
    ∃ (S : Type v) (_ : Fintype S) (_ : Nonempty S) (a : S → BehaviorStrategy H Act j),
      ∀ σ : BehaviorStrategy H Act j, ∃ w : S → ℝ, IsMixedStrategy w ∧ T.RealizesMixture σ w a := by
  classical
  let D := univ.biUnion (fun z : Terminal T => ((z.seq j).map Sigma.fst).toFinset)
  let B := fun _ : ι => ↥D
  let A := fun (i : ι) (h : B i) => Act j h.val
  let S := PureStrategy B A j
  let fill (s : S) : PureStrategy H (Act) j :=
    fun h => if hh : h ∈ D then s ⟨h, hh⟩ else Classical.arbitrary _
  let a (s : S) : BehaviorStrategy H Act j :=
    ⟨pureToBehavior (fill s), isBehaviorStrategy_pureToBehavior _⟩
  refine ⟨S, inferInstance, inferInstance, a, fun σ => ?_⟩
  let b : ∀ h : B j, A j h → ℝ := fun h => σ.val h.val
  have hb : IsBehaviorStrategy (H := B) (Act := A) (i := j) b := fun h => σ.property h.val
  refine ⟨behaviorToMixed b, isMixedStrategy_behaviorToMixed hb, ?_⟩
  rintro e ⟨z, hz⟩
  have hm (p) (h : p ∈ e) : p.1 ∈ D :=
    mem_biUnion.mpr ⟨z, mem_univ _, List.mem_toFinset.mpr
      (List.mem_map_of_mem (f := Sigma.fst) (hz.subset h))⟩
  let l : Seq B A j := e.attach.map fun p => ⟨⟨p.val.1, hm p.val p.property⟩, p.val.2⟩
  have hnd : (l.map Sigma.fst).Nodup := by
    apply List.Nodup.of_map Subtype.val
    simpa [l, List.map_map, Function.comp_def] using
      (hz.map Sigma.fst).nodup (hp.noRepeatedInfoSet z)
  let forget (p : Choice B A j) : Choice H (Act) j :=
    ⟨p.1.val, p.2⟩
  have hl : l.map forget = e := by simp [l, forget, List.map_map, Function.comp_def]
  have agree (ρ : BehaviorStrategy H Act j) (c : ∀ h : B j, A j h → ℝ)
      (hc : ∀ h, ρ.val h.val = c h) :
      realizationProbBehavior ρ.val e =
        realizationProbBehavior (H := B) (Act := A) (i := j) c l := by
    rw [← hl]
    clear hl hnd
    generalize l = t
    induction t with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, realizationProbBehavior_cons, forget, hc] at ih ⊢
      rw [ih]
  rw [agree σ b (fun _ => rfl), ← realizationProbMixed_behaviorToMixed hb hnd,
    realizationProbMixed_def]
  refine sum_congr rfl fun s _ => ?_
  have he (h : B j) : (a s).val h.val =
      pureToBehavior (H := B) (Act := A) (i := j) s h := by
    funext y
    simp only [a, pureToBehavior_apply, fill, h.property, dite_true]
    rfl
  rw [agree (a s) _ he, realizationProbBehavior_pureToBehavior_eq]
  split <;> simp

section

omit [∀ i h, Nonempty (Act i h)]

variable {S : ι → Type v} [∀ i, Fintype (S i)]

private def rewardGame (T : ExtensiveTree ι H Act)
    (a : ∀ i, S i → BehaviorStrategy H Act i) : PayoffGame ι S :=
  ⟨fun j s => T.evalBehavior (fun i => (a i (s i)).val) j⟩

private theorem reward_mix [Fintype ι] (a : ∀ i, S i → BehaviorStrategy H Act i)
    (w : ∀ i, S i → ℝ) (β : ∀ i, BehaviorStrategy H Act i)
    (hb : ∀ i, T.RealizesMixture (β i) (w i) (a i)) (j : ι) :
    (rewardGame T a).toCostGame.expectedCost w j =
      -T.evalBehavior (fun i => (β i).val) j := by
  rw [CostGame.expectedCost_def]
  simp only [PayoffGame.toCostGame_cost, rewardGame, ExtensiveTree.evalBehavior_eq_sum_terminal,
    mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have h (i : ι) := hb i (z.seq i) ⟨z, List.prefix_refl _⟩
  simp only [terminalProbBehavior_eq, productWeight_def]
  have hprod := Fintype.prod_sum
    (fun i (s : S i) => w i s * realizationProbBehavior (a i s).val (z.seq i))
  simp only [← h, prod_mul_distrib] at hprod
  rw [hprod, mul_sum, sum_mul]
  exact sum_congr rfl fun s _ => by ring

end

/-- Let `T` have perfect recall for every player, finitely many players and finite nonempty
action types, and let `R j` send behavior strategies of player `j` to behavior strategies. If
`R` preserves finite mixtures (`hm`) and, against opponents in the range of `R`, `R j σ` earns
player `j` at least what `σ` earns (`he`), then there is a profile `β` for which
`fun i => R i (β i)` is a behavioral Nash equilibrium of `T`. The context types `H i` may be
infinite and `R` need not be idempotent. -/
theorem exists_isBehaviorNash_map [Finite ι]
    (hp : ∀ j, T.PerfectRecall j)
    (R : ∀ j : ι, BehaviorStrategy H Act j → BehaviorStrategy H Act j)
    (hm : ∀ (j : ι) (U : Type v) [Fintype U] (σ : BehaviorStrategy H Act j)
      (w : U → ℝ) (a : U → BehaviorStrategy H Act j), IsMixedStrategy w →
      T.RealizesMixture σ w a → T.RealizesMixture (R j σ) w (fun s => R j (a s)))
    (he : ∀ (β : ∀ j, BehaviorStrategy H Act j) (j : ι) (σ : BehaviorStrategy H Act j),
      T.evalBehavior (Function.update (fun i => (R i (β i)).val) j σ.val) j ≤
        T.evalBehavior (Function.update (fun i => (R i (β i)).val) j (R j σ).val) j) :
    ∃ β : ∀ j, BehaviorStrategy H Act j, T.IsBehaviorNash (fun i => (R i (β i)).val) := by
  classical
  let := Fintype.ofFinite ι
  choose S hS hne a ha using fun i => generates (hp i)
  let b := fun i s => R i (a i s)
  obtain ⟨w, hw⟩ := CostGame.exists_isMixedNash (G := (rewardGame T b).toCostGame)
  choose β hb using fun i => mixture (hp i) (a i) (hw.1 i)
  have hβ (i : ι) : T.RealizesMixture (R i (β i)) (w i) (b i) := hm i _ _ _ _ (hw.1 i) (hb i)
  refine ⟨β, fun i => (R i (β i)).property, fun j σ hσ => ?_⟩
  let τ : BehaviorStrategy H Act j := ⟨σ, hσ⟩
  obtain ⟨v, hv, ht⟩ := ha j τ
  have hd (i : ι) : T.RealizesMixture (Function.update (fun i => R i (β i)) j (R j τ) i)
      (Function.update w j v i) (b i) := by
    by_cases hi : i = j
    · subst i
      simpa only [Function.update_self] using hm j _ _ _ _ hv ht
    · simpa only [Function.update_of_ne hi] using hβ i
  have hcost := hw.expectedCost_le_update j hv
  have hup : (fun i => (Function.update (fun i => R i (β i)) j (R j τ) i).val) =
      Function.update (fun i => (R i (β i)).val) j (R j τ).val :=
    funext fun i => Function.apply_update (fun _ x => x.val) (fun i => R i (β i)) j (R j τ) i
  rw [reward_mix b _ _ hβ, reward_mix b _ _ hd, hup, neg_le_neg_iff] at hcost
  exact (he β j τ).trans hcost

end

end Cslib.GameTheory.Extensive
