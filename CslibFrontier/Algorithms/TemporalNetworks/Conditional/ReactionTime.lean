/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Checker
public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Game
public import Mathlib.Algebra.Order.Floor.Defs
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Squeeze
import Mathlib.Order.Prod.Lex.Basic
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Horizon
import CslibFrontier.Foundations.Data.Finset.Rank
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional temporal networks with a reaction time

Suppose that whoever executes a conditional network can only use an observation some time after it
is made. Then a strategy is *dynamic with the reaction time `ε`* if every decision only depends on
what has been observed at least `ε` earlier. This is no harder to decide than dynamic consistency.
Replace every observation by a time-point that comes exactly `ε` after it, and assume that these
can be used at once. The new network is dynamically consistent exactly if the old one has a strategy
with the reaction time `ε`.

If all bounds are integers, an arbitrarily short reaction time is also a fixed one: there is a
strategy that only uses an observation later exactly if there is one with a reaction time of
`1 / (2 ^ k * n)`, for `n` time-points and `k` propositions.

## Proof

From left to right, the time-points of the old network keep their times. For the converse, the new
observations get the times they have to have. Those at one time also need an order, and any fixed
one works: two scenarios that agree on everything observed before a new observation agree on what
was observed `ε` before the old one, so all old observations made by then have the same times in
both.

For integer bounds, every time keeps its integer part, and the fractional parts of the finitely many
times are spread evenly. This keeps their order, and with it all constraints.

## Relation to the source

The reduction is Definition 7, Theorem 14 and Theorem 24 of
[HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon]. The source leaves out the proof of
Theorem 24. The last result is Theorem 2 of [CairoCominRizzi2016][CairoCominRizzi2016], which quotes
it from earlier work. They differ as follows.

* As in `CSTN`, there is one bound for two time-points and a label, no time is before that of
  `zero`, and a strategy ends within some horizon. The new network can need a horizon that is `ε`
  later.
* Times lie in any linearly ordered commutative group, and in Theorem 2 in any ordered field with
  integer parts. Both sources have real numbers.
* Several propositions can share an observation.
* `delay` has the constraints for the new observations under every label, instead of under the empty
  one. That is the same.
* Where an observation is used strictly later, "the same history" is written as "the scenarios
  agree on what the first one has observed" (`OnlyUsesPast`). For finitely many time-points this is
  equivalent.
* [CairoCominRizzi2016][CairoCominRizzi2016] defines the reaction time by an inequality for every
  two scenarios (Definition 13), and has labels on time-points. Here the definition is that of
  [HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon], Definition 16. For finite networks
  without such labels they are equivalent.
* In Theorem 2, `zero` is one of the `n` time-points. The source has no time-point that is fixed at
  `0` and comes first, so a network without one needs another time-point here, which counts in `n`.
* Theorem 27 of [HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon], on rules for a
  network with a reaction time, is not here. The rules are applied to the new network instead.

## Main definitions

* `CSTN.IsDelayedDynamic`, `CSTN.IsDelayedConsistent`: strategies with a reaction time.
* `CSTN.delay`: the network with later observations.
* `CSTN.isConsistentWithDelay`: a program that decides whether there is a strategy.

## Main results

* `CSTN.delay_iff`: a reaction time can be replaced by later observations.
* `CSTN.delay_onlyUsesPast_iff`: the same for a reaction time of more than `ε`.
* `CSTN.exists_isDelayedConsistent_iff`: the rules of `Conditional.Propagation` decide whether there
  is a strategy.
* `CSTN.isConsistentWithDelay_iff_scale`: the program is correct.
* `CSTN.exists_onlyUsesPast_iff`: with integer bounds, arbitrarily short reaction times are no
  better than a certain fixed one.
* `CSTN.IsDelayedConsistent.mono`: a shorter reaction time does no harm.

## References

* [Hunsberger and Posenato, *Reducing ε-DC Checking for Conditional Simple Temporal Networks to DC
  Checking*][HunsbergerPosenato2018Epsilon]
* [Cairo, Comin and Rizzi, *Instantaneous Reaction-Time in Dynamic-Consistency Checking of
  Conditional Simple Temporal Networks*][CairoCominRizzi2016], Theorem 2
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {V P G : Type*}

/-- What has been observed at least `ε` before the time `t`. -/
@[expose] def delayedHistory [Add G] [LE G] (N : CSTN V P G) (ε : G) (σ : Strategy V P G) (t : G)
    (s : P → Bool) : Set (P × Bool) :=
  {q | q.2 = s q.1 ∧ σ.time s (N.obs q.1) + ε ≤ t}

/-- The strategy needs the time `ε` to react: if another scenario has the same observations at least
`ε` before `x` is executed, `x` is executed there at the same time. The order of the observations
plays no role. This is meant for `0 < ε`: otherwise the time of an observation could depend on its
own result. -/
@[expose] def IsDelayedDynamic [Add G] [LE G] (N : CSTN V P G) (ε : G) (σ : Strategy V P G) :
    Prop :=
  ∀ s₁ s₂ x, N.delayedHistory ε σ (σ.time s₁ x) s₁ = N.delayedHistory ε σ (σ.time s₁ x) s₂ →
    σ.time s₂ x = σ.time s₁ x

/-- There is a viable strategy that needs the time `ε` to react. -/
@[expose] def IsDelayedConsistent [Zero G] [Add G] [LE G] (N : CSTN V P G) (ε h : G) : Prop :=
  ∃ σ, N.IsViable h σ ∧ N.IsDelayedDynamic ε σ

/-- Every observation is replaced by a new one, which comes exactly `ε` later. -/
@[expose] def delay [DecidableEq V] [Neg G] (N : CSTN V P G) (ε : G) : CSTN (V ⊕ P) P G where
  zero := .inl N.zero
  obs := .inr
  con x y l := match x, y with
    | .inl i, .inl j => N.con i j l
    | .inl i, .inr p => if i = N.obs p then ε else ⊤
    | .inr p, .inl i => if i = N.obs p then ((-ε : G) : WithTop G) else ⊤
    | .inr _, .inr _ => ⊤

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {N : CSTN V P G}
  {σ : Strategy V P G} {ε h : G}

/-- With a positive reaction time, scenarios that agree on what the first one observes at least `ε`
before `t` have the same history there. -/
theorem IsDelayedDynamic.history_eq [Finite V] (hε : 0 < ε) (hσ : N.IsDelayedDynamic ε σ)
    (s₁ s₂ : P → Bool) (t : G) (hs : ∀ p, σ.time s₁ (N.obs p) + ε ≤ t → s₂ p = s₁ p) :
    N.delayedHistory ε σ t s₁ = N.delayedHistory ε σ t s₂ := by
  have lt : ∀ {a : G}, a + ε ≤ t → a < t := (lt_add_of_pos_right _ hε).trans_le
  have h₁ : ∀ p, σ.time s₁ (N.obs p) + ε ≤ t → σ.time s₂ (N.obs p) = σ.time s₁ (N.obs p) :=
    fun p hp => hσ s₁ s₂ _ (history_eq hε hσ s₁ s₂ _ fun q hq => hs q (hq.trans (lt hp).le))
  have h₂ : ∀ p, σ.time s₂ (N.obs p) + ε ≤ t → σ.time s₁ (N.obs p) = σ.time s₂ (N.obs p) :=
    fun p hp => hσ s₂ s₁ _ (history_eq hε hσ s₁ s₂ _ fun q hq => hs q (hq.trans (lt hp).le)).symm
  ext ⟨p, b⟩
  constructor
  · rintro ⟨hb, hp⟩
    exact ⟨hb.trans (hs p hp).symm, (h₁ p hp).symm ▸ hp⟩
  · rintro ⟨hb, hp⟩
    have hp' : σ.time s₁ (N.obs p) + ε ≤ t := (h₂ p hp).symm ▸ hp
    exact ⟨hb.trans (hs p hp'), hp'⟩
termination_by ((Set.finite_range (σ.time s₁)).toFinset.filter (· < t)).card +
  ((Set.finite_range (σ.time s₂)).toFinset.filter (· < t)).card
decreasing_by
  · exact Nat.add_lt_add_of_lt_of_le
      (card_filter_lt_lt_card_filter_lt ((Set.finite_range _).mem_toFinset.mpr ⟨_, rfl⟩) (lt hp))
      (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ha => ha.trans (lt hp)))
  · exact Nat.add_lt_add_of_le_of_lt
      (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ha => ha.trans (lt hp)))
      (card_filter_lt_lt_card_filter_lt ((Set.finite_range _).mem_toFinset.mpr ⟨_, rfl⟩) (lt hp))

/-- Such scenarios execute the same up to `t`. -/
theorem IsDelayedDynamic.time_eq [Finite V] (hε : 0 < ε) (hσ : N.IsDelayedDynamic ε σ)
    {s₁ s₂ : P → Bool} {t : G} (hs : ∀ p, σ.time s₁ (N.obs p) + ε ≤ t → s₂ p = s₁ p) {x : V}
    (hx : σ.time s₁ x ≤ t ∨ σ.time s₂ x ≤ t) : σ.time s₂ x = σ.time s₁ x := by
  have key : ∀ a ≤ t, N.delayedHistory ε σ a s₁ = N.delayedHistory ε σ a s₂ := fun a ha =>
    hσ.history_eq hε s₁ s₂ a fun p hp => hs p (hp.trans ha)
  exact hx.elim (fun h => hσ s₁ s₂ x (key _ h)) fun h => (hσ s₂ s₁ x (key _ h).symm).symm

section Delay
variable [DecidableEq V]

/-- The new observations come exactly `ε` after the old ones, and otherwise nothing changes. -/
private theorem delay_meets_iff {s : P → Bool} {t : V ⊕ P → G} :
    (∀ x y l, Sat s l → (t y : WithTop G) ≤ t x + (N.delay ε).con x y l) ↔
      (∀ i j l, Sat s l → (t (.inl j) : WithTop G) ≤ t (.inl i) + N.con i j l) ∧
      ∀ p, t (.inr p) = t (.inl (N.obs p)) + ε := by
  constructor
  · refine fun H => ⟨fun i j l => H (.inl i) (.inl j) l, fun p => le_antisymm ?_ ?_⟩
    · have := H (.inl (N.obs p)) (.inr p) (fun _ => none) nofun
      simpa [delay, ← WithTop.coe_add] using this
    · have := H (.inr p) (.inl (N.obs p)) (fun _ => none) nofun
      simp only [delay, ite_true, ← WithTop.coe_add, WithTop.coe_le_coe] at this
      rwa [← sub_eq_add_neg, le_sub_iff_add_le] at this
  · rintro ⟨H, hp⟩ (i | p) (j | q) l hl
    · exact H i j l hl
    · by_cases h : i = N.obs q <;> simp [delay, h, hp]
    · by_cases h : j = N.obs p
      · simp only [delay, h, ite_true, hp, ← WithTop.coe_add, add_neg_cancel_right, le_refl]
      · simp [delay, h]
    · simp [delay]

omit [LinearOrder G] [IsOrderedAddMonoid G] in
theorem delay_obs_injective : Function.Injective (N.delay ε).obs := Sum.inr_injective

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem pos_inl (τ : Strategy (V ⊕ P) P G) (s : P → Bool) (x : V) :
    (N.delay ε).pos τ s (.inl x) = ⊤ := by
  simp [pos, delay]

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem pos_inr (τ : Strategy (V ⊕ P) P G) (s : P → Bool) (p : P) :
    (N.delay ε).pos τ s (.inr p) = τ.order s p :=
  pos_obs (N := N.delay ε) delay_obs_injective s p

private theorem IsViable.delay (hε : 0 ≤ ε) (hv : N.IsViable h σ) (o : (P → Bool) → P → ℕ) :
    (N.delay ε).IsViable (h + ε)
      ⟨fun s => Sum.elim (σ.time s) fun p => σ.time s (N.obs p) + ε, o⟩ := by
  refine ⟨hv.zero, ?_, ?_, fun s => delay_meets_iff.mpr ⟨hv.meets s, fun _ => rfl⟩⟩
  · rintro s (x | p)
    exacts [hv.nonneg s x, add_nonneg (hv.nonneg s _) hε]
  · rintro s (x | p)
    exacts [(hv.le s x).trans (le_add_of_nonneg_right hε), add_le_add_left (hv.le s _) ε]

private theorem IsViable.of_delay {τ : Strategy (V ⊕ P) P G} (hv : (N.delay ε).IsViable h τ) :
    N.IsViable h ⟨fun s x => τ.time s (.inl x), τ.order⟩ :=
  ⟨hv.zero, fun s _ => hv.nonneg s _, fun s _ => hv.le s _,
    fun s => (delay_meets_iff.mp (hv.meets s)).1⟩

/-- A strategy for the new network gives one for the old network. -/
theorem IsDynamicallyConsistent.of_delay (hc : (N.delay ε).IsDynamicallyConsistent h) :
    N.IsDelayedConsistent ε h := by
  obtain ⟨τ, hv, hd⟩ := hc
  have hm := fun s => delay_meets_iff.mp (hv.meets s)
  refine ⟨_, hv.of_delay, fun s₁ s₂ x hx => (hd.dynamic s₁ s₂ (.inl x) ?_).1⟩
  have hist : ∀ s t, (N.delay ε).history τ t ⊤ s =
      N.delayedHistory ε ⟨fun s x => τ.time s (.inl x), τ.order⟩ t s := fun s t => by
    ext q
    simp [history, Before, delayedHistory, ← (hm s).2, delay]
  rw [pos_inl, hist, hist]
  exact hx

/-- A strategy for the old network gives one for the new network. Simultaneous observations are
taken in a fixed order. -/
theorem IsDelayedConsistent.delay [Finite V] [Finite P] (hε : 0 < ε)
    (hc : N.IsDelayedConsistent ε h) : (N.delay ε).IsDynamicallyConsistent (h + ε) := by
  classical
  obtain ⟨σ, hv, hd⟩ := hc
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have := Fintype.ofFinite P
  let κ : (P → Bool) → P → G ×ₗ Fin m := fun s p => toLex (σ.time s (N.obs p), e p)
  let ρ : (P → Bool) → P → ℕ := fun s p => (Finset.univ.filter fun q => κ s q < κ s p).card
  have hρ : ∀ s p q, κ s p < κ s q → ρ s p < ρ s q := fun s p q h => Finset.card_lt_card <|
    Finset.ssubset_iff_of_subset (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.trans h) |>.mpr ⟨p, by simp [h], by simp⟩
  have hlt : ∀ s p q, σ.time s (N.obs p) < σ.time s (N.obs q) → ρ s p < ρ s q := fun s p q h =>
    hρ s p q (Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  let τ : Strategy (V ⊕ P) P G := ⟨fun s => Sum.elim (σ.time s) fun p => σ.time s (N.obs p) + ε, ρ⟩
  refine ⟨τ, hv.delay hε.le ρ, ⟨fun s p q hpq => ?_, fun s p q hpq =>
    hlt s p q (by simpa [τ, CSTN.delay] using hpq),
    fun s₁ s₂ x he => ?_⟩⟩
  · rcases lt_trichotomy (κ s p) (κ s q) with h | h | h
    · exact absurd hpq (hρ s p q h).ne
    · exact e.injective (congrArg (fun a => (ofLex a).2) h)
    · exact absurd hpq (hρ s q p h).ne'
  · rcases x with x | r
    · rw [pos_inl, pos_inl]
      refine ⟨hd.time_eq hε (fun p hp => ?_) (.inl le_rfl), rfl⟩
      rw [pos_inl] at he
      exact ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, hp, ENat.natCast_lt_top _⟩).1.symm
    · rw [pos_inr] at he
      -- what is observed at least `ε` before the old observation comes before the new one
      have key := fun y => hd.time_eq hε (s₁ := s₁) (s₂ := s₂) (t := σ.time s₁ (N.obs r))
        (fun p hp => by
          have hp' := (lt_add_of_pos_right _ hε).trans_le hp
          exact ((Set.ext_iff.mp he (p, s₁ p)).mp
            ⟨rfl, add_le_add_left hp'.le ε, by exact_mod_cast hlt s₁ p r hp'⟩).1.symm) (x := y)
      have hr := key (N.obs r) (.inl le_rfl)
      refine ⟨congrArg (· + ε) hr, ?_⟩
      rw [pos_inr, pos_inr]
      refine congrArg (Nat.cast : ℕ → ℕ∞) (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))
      have hu : ∀ {s}, κ s u < κ s r → σ.time s (N.obs u) ≤ σ.time s (N.obs r) := fun h =>
        Prod.Lex.monotone_fst _ _ h.le
      have cong : σ.time s₂ (N.obs u) = σ.time s₁ (N.obs u) → (κ s₂ u < κ s₂ r ↔ κ s₁ u < κ s₁ r) :=
        fun h => by simp only [κ, h, hr]
      exact ⟨fun h => (cong (key _ (.inr ((hu h).trans_eq hr)))).mp h,
        fun h => (cong (key _ (.inl (hu h)))).mpr h⟩

/-- **A reaction time can be replaced by instantaneous reaction to later observations.** -/
theorem delay_iff [Finite V] [Finite P] (hε : 0 < ε) :
    (∃ h, (N.delay ε).IsDynamicallyConsistent h) ↔ ∃ h, N.IsDelayedConsistent ε h :=
  ⟨fun ⟨h, hc⟩ => ⟨h, hc.of_delay⟩, fun ⟨_, hc⟩ => ⟨_, hc.delay hε⟩⟩

/-- The same if an observation can only be used after *more* than `ε`. In the new network it can
then only be used later. -/
theorem delay_onlyUsesPast_iff (hε : 0 ≤ ε) :
    (∃ h σ, (N.delay ε).IsViable h σ ∧ OnlyUsesPast (N.delay ε).obs σ.time) ↔
      ∃ h σ, N.IsViable h σ ∧ ∀ s s' x,
        (∀ p, σ.time s (N.obs p) + ε < σ.time s x → s' p = s p) → σ.time s' x = σ.time s x := by
  constructor
  · rintro ⟨h, τ, hv, hτ⟩
    refine ⟨h, _, hv.of_delay, fun s s' x hs => hτ s s' (.inl x) fun p hp => hs p ?_⟩
    exact ((delay_meets_iff.mp (hv.meets s)).2 p).symm.trans_lt hp
  · rintro ⟨h, σ, hv, hσ⟩
    refine ⟨_, _, hv.delay hε σ.order, ?_⟩
    rintro s s' (x | r) hs
    · exact hσ s s' x hs
    · exact congrArg (· + ε) (hσ s s' (N.obs r) fun p hp =>
        hs p (add_lt_add_left ((le_add_of_nonneg_right hε).trans_lt hp) ε))

/-- **The rules decide whether there is a strategy with a reaction time**: there is one exactly if
the rules of `Conditional.Propagation` give no contradiction for the new network. The times have to
be Archimedean and the horizon `H` long enough. -/
theorem exists_isDelayedConsistent_iff [Archimedean G] [Finite V] [Finite P] [DecidableEq P]
    {M H : G} (hε : 0 < ε) (hεM : ε ≤ M) (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l)
    (hH : (Nat.card V + Nat.card P - 1) • M ≤ H) :
    (∃ h, N.IsDelayedConsistent ε h) ↔ ¬ (N.delay ε).HasContradiction H := by
  rw [← delay_iff hε]
  refine exists_isDynamicallyConsistent_iff delay_obs_injective (hε.le.trans hεM) ?_
    (by rwa [Nat.card_sum])
  rintro (i | p) (j | q) l <;> simp only [delay]
  · exact hw i j l
  · split_ifs
    · exact WithTop.coe_le_coe.mpr ((neg_nonpos.mpr (hε.le.trans hεM)).trans hε.le)
    · exact le_top
  · split_ifs
    · exact WithTop.coe_le_coe.mpr (neg_le_neg hεM)
    · exact le_top
  · exact le_top

end Delay

/-! ### A checker -/

section Checker
variable {n k : ℕ}

/-- Does a network with whole numbers as bounds have a viable strategy that needs the time `e` to
react? -/
def isConsistentWithDelay (N : CSTN (Fin n) (Fin k) ℤ) (e : ℤ) : Bool :=
  ((N.delay e).relabel finSumFinEquiv (.refl _)).isConsistent

omit [IsOrderedAddMonoid G] [LinearOrder G] in
private theorem delay_scale [DecidableEq V] (N : CSTN V P ℤ) (e : ℤ) (g : G) :
    (N.delay e).scale g = (N.scale g).delay (e • g) := by
  simp only [delay, scale, CSTN.mk.injEq, true_and]
  funext x y l
  rcases x with i | p <;> rcases y with j | q <;>
    simp only [apply_ite (WithTop.map fun z : ℤ => z • g), WithTop.map_coe, WithTop.map_top,
      neg_zsmul] <;>
    congr!

/-- **The program is correct** for times in any linearly ordered commutative group, if the bounds
and the reaction time are multiples of one positive `g`. -/
theorem isConsistentWithDelay_iff_scale {N : CSTN (Fin n) (Fin k) ℤ} {e : ℤ} {g : G} (he : 0 < e)
    (hg : 0 < g) :
    N.isConsistentWithDelay e = true ↔ ∃ h, (N.scale g).IsDelayedConsistent (e • g) h := by
  rw [isConsistentWithDelay, isConsistent_iff_scale
    (finSumFinEquiv.injective.comp delay_obs_injective) hg, ← delay_iff (zsmul_pos hg he),
    ← delay_scale]
  exact exists_congr fun h => isDynamicallyConsistent_relabel_iff (N := (N.delay e).scale g)

end Checker

/-! ### Arbitrarily short reaction times -/

/-- With a positive reaction time, an observation is only used later. -/
theorem IsDelayedDynamic.onlyUsesPast [Finite V] (hε : 0 < ε) (hσ : N.IsDelayedDynamic ε σ) :
    OnlyUsesPast N.obs σ.time := fun _ _ _ hs =>
  hσ.time_eq hε (fun p hp => hs p ((lt_add_of_pos_right _ hε).trans_le hp)) (.inl le_rfl)

/-- A strategy with a long reaction time is also one with a shorter one. -/
theorem IsDelayedConsistent.mono [Finite V] {δ : G} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hc : N.IsDelayedConsistent ε h) : N.IsDelayedConsistent δ h := by
  obtain ⟨σ, hv, hσ⟩ := hc
  exact ⟨σ, hv, fun s₁ _ _ he => hσ.time_eq hε (fun p hp => ((Set.ext_iff.mp he (p, s₁ p)).mp
    ⟨rfl, (add_le_add_right hδ _).trans hp⟩).1.symm) (.inl le_rfl)⟩

section Spread
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] (T : Finset K)

/-- The time `t` with its fractional part replaced by a multiple of `1 / T.card`. The order of the
fractional parts of the times in `T` stays the same. -/
private noncomputable def spread (t : K) : K :=
  ⌊t⌋ + ((T.image Int.fract).orderedRank (Int.fract t) : K) / T.card

variable {T}

private theorem spread_add_intCast (t : K) (n : ℤ) : spread T (t + n) = spread T t + n := by
  simp only [spread, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

/-- Different times in `T` get times that differ by at least `1 / T.card`. -/
private theorem spread_add_le {a b : K} (ha : a ∈ T) (h : a < b) :
    spread T a + 1 / T.card ≤ spread T b := by
  have hT : (0 : K) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
  have ha' := Finset.mem_image_of_mem Int.fract ha
  unfold spread
  rw [add_assoc, ← add_div]
  rcases (Int.floor_le_floor h.le).eq_or_lt with hf | hf
  · have : Int.fract a < Int.fract b := by
      rw [Int.fract, Int.fract, hf]
      exact sub_lt_sub_right h _
    rw [hf]
    gcongr
    exact_mod_cast card_filter_lt_lt_card_filter_lt ha' this
  · have h₁ : (((T.image Int.fract).orderedRank (Int.fract a) : K) + 1) / T.card ≤ 1 :=
      (div_le_one hT).mpr <| by
        exact_mod_cast (Finset.card_lt_card (Finset.filter_ssubset (p := (· < Int.fract a)).mpr
          ⟨_, ha', lt_irrefl (Int.fract a)⟩)).trans_le Finset.card_image_le
    have h₂ : (⌊a⌋ : K) + 1 ≤ ⌊b⌋ := by exact_mod_cast hf
    have h₃ : (0 : K) ≤ ((T.image Int.fract).orderedRank (Int.fract b) : K) / T.card := by
      positivity
    linarith

private theorem spread_le_spread {a b : K} (ha : a ∈ T) (h : a ≤ b) : spread T a ≤ spread T b := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · exact (le_add_of_nonneg_right (by positivity)).trans (spread_add_le ha h)

private theorem spread_zero : spread T 0 = 0 := by
  simp [spread, Finset.orderedRank, Finset.filter_eq_empty_iff, Int.fract_nonneg]

/-- **With integers as bounds, an arbitrarily short reaction time is no better than a certain fixed
one.** There is a strategy that only uses an observation later exactly if there is one that needs
the time `1 / (2 ^ k * n)` to react, for `n` time-points and `k` propositions. -/
theorem exists_onlyUsesPast_iff [Fintype V] [Fintype P] {N : CSTN V P ℤ} :
    (∃ h σ, (N.scale (1 : K)).IsViable h σ ∧ OnlyUsesPast N.obs σ.time) ↔
      ∃ h, (N.scale (1 : K)).IsDelayedConsistent
        (1 / (2 ^ Fintype.card P * Fintype.card V : K)) h := by
  classical
  have : Nonempty V := ⟨N.zero⟩
  have hV : (0 : K) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨h, σ, hv, hσ⟩
    let T : Finset K := Finset.univ.image fun i : (P → Bool) × V => σ.time i.1 i.2
    have hT : ∀ s x, σ.time s x ∈ T := fun s x =>
      Finset.mem_image_of_mem (fun i : (P → Bool) × V => σ.time i.1 i.2) (Finset.mem_univ (s, x))
    have hc : (1 / (2 ^ Fintype.card P * Fintype.card V) : K) ≤ 1 / T.card := by
      refine one_div_le_one_div_of_le
        (by exact_mod_cast Finset.card_pos.mpr ⟨_, hT (fun _ => true) N.zero⟩) ?_
      have : T.card ≤ 2 ^ Fintype.card P * Fintype.card V :=
        Finset.card_image_le.trans (by simp)
      exact_mod_cast this
    refine ⟨spread T h, ⟨fun s x => spread T (σ.time s x), σ.order⟩, ⟨fun s => ?_, fun s x => ?_,
      fun s x => spread_le_spread (hT s x) (hv.le s x), fun s x y l hl => ?_⟩, fun s₁ s₂ x he => ?_⟩
    · exact (congrArg _ (hv.zero s)).trans spread_zero
    · have := spread_le_spread (hT s N.zero) ((hv.zero s).trans_le (hv.nonneg s x))
      rwa [show σ.time s N.zero = 0 from hv.zero s, spread_zero] at this
    · have := hv.meets s x y l hl
      revert this
      cases h : N.con x y l with
      | top => simp [scale, h]
      | coe w =>
        simp only [scale, h, WithTop.map_coe, zsmul_eq_mul, mul_one, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        exact fun this => (spread_le_spread (hT s y) this).trans_eq (spread_add_intCast _ _)
    · refine congrArg (spread T) (hσ s₁ s₂ x fun p hp =>
        ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, ?_⟩).1.symm)
      exact (add_le_add_right hc _).trans (spread_add_le (hT s₁ _) hp)
  · rintro ⟨h, σ, hv, hσ⟩
    exact ⟨h, σ, hv, hσ.onlyUsesPast (by positivity)⟩

end Spread

/-! ### Examples -/

/-- `some ()` is the observation. The other time-point, `none`, comes at least `2` later if the
result is `true`, and at most `1` later otherwise. -/
private def react : CSTN (Option Unit) Unit ℤ where
  zero := some ()
  obs := some
  con x y l := match x, y, l () with
    | none, some _, some true => ((-2 : ℤ) : WithTop ℤ)
    | some _, none, some false => ((1 : ℤ) : WithTop ℤ)
    | _, _, _ => ⊤

/-- The time `1` is enough to react. -/
private example : react.IsDelayedConsistent 1 2 := by
  refine ⟨⟨fun s x => x.elim (if s () then 2 else 1) fun _ => 0, fun _ _ => 0⟩,
    ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩
  · rintro s (_ | _) <;> cases h : s () <;> simp [h]
  · rintro s (_ | _) <;> cases h : s () <;> simp [h]
  · intro s x y l hl
    have := hl ()
    rcases x with _ | _ <;> rcases y with _ | _ <;> rcases h : l () with _ | _ | _ <;>
      simp_all [react]
  · rintro s₁ s₂ (_ | _) hx
    · have := (Set.ext_iff.mp hx ((), s₁ ())).mp ⟨rfl, by
        cases h : s₁ () <;> simp [react, h]⟩
      simp [show s₁ () = s₂ () from this.1]
    · rfl

/-- The time `2` is not. -/
private example : ¬ ∃ h, react.IsDelayedConsistent 2 h := by
  rintro ⟨h, σ, hv, hσ⟩
  have h₀ : ∀ s, σ.time s (some ()) = 0 := hv.zero
  have h₁ : σ.time (fun _ => false) none ≤ 1 := by
    have := hv.meets (fun _ => false) (some ()) none (fun _ => some false) (by simp [Sat])
    rw [h₀, show react.con (some ()) none (fun _ => some false) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, WithTop.coe_le_coe] at this
    omega
  have h₂ : 2 ≤ σ.time (fun _ => true) none := by
    have := hv.meets (fun _ => true) none (some ()) (fun _ => some true) (by simp [Sat])
    rw [h₀, show react.con none (some ()) (fun _ => some true) = ((-2 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, WithTop.coe_le_coe] at this
    omega
  have := hσ.time_eq (s₂ := fun _ => true) (by norm_num) (fun p hp => by
    have := (add_le_add_left (h₀ _).ge 2).trans (hp.trans h₁)
    norm_num at this) (.inl le_rfl)
  omega

end Cslib.Algorithms.TemporalNetworks.CSTN
