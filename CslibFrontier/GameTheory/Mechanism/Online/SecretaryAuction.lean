/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Online.Basic
public import CslibFrontier.Probability.OptimalStopping.Secretary
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive limited-supply online secretary auction (`Auction 3`)

In the single-unit limited-supply online auction environment ([Parkes2007], §16.3.3, pp. 424–427),
one indivisible non-expiring item is allocated to at most one of
`N` dynamically arriving and departing agents with single-valued types `θᵢ = (aᵢ, dᵢ, vᵢ)`, under
*no early-arrival* and *arbitrary departure* misreports (`AgentType.NoEarlyArrival`).

A naive secretary auction (`naiveSecretaryMechanism k`) observes the first `k` bids, sets the
maximum observed bid `p` as a posted price, and never sells at the transition; [Parkes2007],
Example 16.20 (p. 426) shows that a patient early high-value bidder can profitably delay its arrival
into the accepting phase (`naiveSecretary_not_isDSIC`).

`Auction 3` (`secretaryMechanism k`, [Parkes2007], §16.3.3, p. 426) fixes this by checking at the
transition period `τ` (the earliest period by which at least `k` bids have arrived) whether the
highest-value bidder `w*` among those `S = {j | aⱼ ≤ τ}` (ties broken by smallest index,
independently of departures) is still present (`τ ≤ d_{w*}`):
* **Transition**: if `τ ≤ d_{w*}`, allocate to `w*` at period `τ` for price
  `q = max_{j ∈ S \ {w*}} vⱼ` (or `0` if `S = {w*}`).
* **Accepting**: otherwise, allocate to the earliest arriving agent strictly after `τ` (ties broken
  by smallest index) with value at least `p = v_{w*}`, at its arrival period for price `p`.

## Main definitions

* `naiveSecretaryPolicy`, `naiveSecretaryMechanism`: straw-man fixed-cutoff secretary auction
  ([Parkes2007], §16.3.3, pp. 425–426).
* `secretaryPolicy`, `secretaryMechanism`, `auction3Cutoff`: adaptive limited-supply secretary
  auction `Auction 3` with learning cutoff `k` and standard `⌊N / e⌋` cutoff
  ([Parkes2007], §16.3.3, p. 426).
* `randomOrderProfile`, `expectedWelfare`, `expectedRevenue`: random-ordering adversarial model
  matching `N` values with `N` arrival–departure windows uniformly over `Equiv.Perm (Fin N)`
  ([Parkes2007], §16.3.3, p. 425).
* `binomialExpectedWelfare`, `binomialExpectedRevenue`: randomized `Binomial(N, 1/2)` sample-split
  variant of `Auction 3` (inspired by [HajiaghayiKleinbergParkes2004]; primary PDF not inspected
  locally, so no internal theorem or page locator is claimed).

## Main results

* `naiveSecretary_not_isDSIC`: [Parkes2007], Example 16.20 (p. 426) — the naive `⌊6/e⌋ = 2` cutoff
  secretary auction fails DSIC via delayed arrival.
* `secretaryPolicy_isCausal`, `secretaryPolicy_atMostOne`, `secretaryPolicy_isMonotone`:
  causality, single-unit feasibility, and online monotonicity of `Auction 3`.
* `secretaryMechanism_transition_outcome`, `secretaryMechanism_accepting_outcome`: exact
  Transition and Accepting phase allocation and payment characterizations of `Auction 3`.
* `secretaryMechanism_payment_eq_criticalPayment`, `secretaryMechanism_isIR`,
  `secretaryMechanism_isNPT`, `secretaryMechanism_isLoserZero`,
  `secretaryMechanism_isDSICNoEarlyArrival`: **Theorem 16.21** of [Parkes2007] (p. 426) —
  `Auction 3` is strongly truthful under no early-arrival and arbitrary departure misreports, with
  payments equal to online critical values.
* `expectedWelfare_ge`, `expectedRevenue_ge`: exact finite-`N` random-ordering efficiency and VCG
  revenue lower bounds for cutoffs `k`, reusing
  `Cslib.Probability.OptimalStopping.Secretary.cutoffValue`.
* `expectedWelfare_floor_ge`, `expectedRevenue_floor_ge`, `tendsto_revenueRatio_floor`:
  **Theorem 16.23** of [Parkes2007] (p. 427) — with `k = ⌊N/e⌋`, `Auction 3` achieves expected
  efficiency at least `(1/e - 1/N) · v_max` (`e + o(1)`-competitive) and expected revenue at least
  `(⌊N/e⌋ (⌊N/e⌋ - 1) / (N (N - 1))) · v_second` (`e² + o(1)`-competitive as `N → ∞`).
* `binomialExpectedWelfare_ge`, `binomialExpectedRevenue_ge`: self-contained finite-`N` proofs of
  `4`-competitive efficiency and `8`-competitive VCG revenue for every `N ≥ 2` under
  `Binomial(N, 1/2)` cutoffs (inspired by [HajiaghayiKleinbergParkes2004]; locator not verified
  against primary PDF).

## References

* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
* [M. T. Hajiaghayi, R. Kleinberg, and D. C. Parkes, *Adaptive Limited-Supply Online
  Auctions*][HajiaghayiKleinbergParkes2004]
-/

open scoped BigOperators ENNReal
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Secretary

public section

namespace Cslib.GameTheory.OnlineMechanism

/-! ### Common Learning-Phase Helpers -/

section PriorityHelpers

variable {ι : Type*} [LinearOrder ι] {T : ℕ}

/-- Strict lexicographic priority on `ι` by key `f : ι → β`, breaking ties by smaller index. -/
private def LexLt {β : Type*} [LT β] (f : ι → β) (i j : ι) : Prop :=
  f i < f j ∨ (f i = f j ∧ i < j)

private theorem lexLt_irrefl {β : Type*} [Preorder β] (f : ι → β) (i : ι) : ¬ LexLt f i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem lexLt_trans {β : Type*} [Preorder β] {f : ι → β} {i j k : ι}
    (h1 : LexLt f i j) (h2 : LexLt f j k) : LexLt f i k := by
  rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩

private theorem lexLt_unique {β : Type*} [Preorder β] (f : ι → β) {S : Finset ι} {w₁ w₂ : ι}
    (hw₁ : w₁ ∈ S) (h1 : ∀ j ∈ S, j ≠ w₁ → LexLt f w₁ j)
    (hw₂ : w₂ ∈ S) (h2 : ∀ j ∈ S, j ≠ w₂ → LexLt f w₂ j) : w₁ = w₂ := by
  by_contra hne
  exact lexLt_irrefl f w₁ (lexLt_trans (h1 w₂ hw₂ (Ne.symm hne)) (h2 w₁ hw₁ hne))

/-- Lexicographic minimizer on a nonempty finset `S` with key `f : ι → β`, breaking ties by
smallest index `i : ι`. -/
private theorem exists_lex_min {β : Type*} [LinearOrder β] (f : ι → β) {S : Finset ι}
    (hS : S.Nonempty) : ∃ w ∈ S, ∀ j ∈ S, j ≠ w → LexLt f w j := by
  classical
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image S f hS
  set M := S.filter fun j => f j = f m
  have hM : M.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, rfl⟩⟩
  set w := M.min' hM
  obtain ⟨hwS, hwf⟩ := Finset.mem_filter.mp (Finset.min'_mem M hM)
  refine ⟨w, hwS, fun j hj hne => ?_⟩
  rcases lt_or_eq_of_le (hwf ▸ hm_min j hj) with hlt | heq
  · exact Or.inl hlt
  · have hjM : j ∈ M := Finset.mem_filter.mpr ⟨hj, heq.symm.trans hwf⟩
    exact Or.inr ⟨heq, lt_of_le_of_ne (Finset.min'_le M j hjM) (Ne.symm hne)⟩

/-- Unique `LexLt`-minimum of a nonempty finset `S` with key `f`. -/
private noncomputable def lexMin {β : Type*} [LinearOrder β] (f : ι → β) {S : Finset ι}
    (hS : S.Nonempty) : ι :=
  Classical.choose (exists_lex_min f hS)

private theorem lexMin_mem {β : Type*} [LinearOrder β] (f : ι → β) {S : Finset ι}
    (hS : S.Nonempty) : lexMin f hS ∈ S :=
  (Classical.choose_spec (exists_lex_min f hS)).1

private theorem lexMin_lt {β : Type*} [LinearOrder β] (f : ι → β) {S : Finset ι}
    (hS : S.Nonempty) {j : ι} (hj : j ∈ S) (hne : j ≠ lexMin f hS) :
    LexLt f (lexMin f hS) j :=
  (Classical.choose_spec (exists_lex_min f hS)).2 j hj hne

private theorem lexMin_eq_of_lt {β : Type*} [LinearOrder β] (f : ι → β) {S : Finset ι}
    (hS : S.Nonempty) {w : ι} (hw : w ∈ S) (hb : ∀ j ∈ S, j ≠ w → LexLt f w j) :
    lexMin f hS = w :=
  lexLt_unique f (lexMin_mem f hS) (fun _ hj hne => lexMin_lt f hS hj hne) hw hb

/-- Strict value-priority relation: higher value wins, ties broken by smaller agent index. -/
private abbrev ValBeats (θ : ι → AgentType (Fin T)) (i j : ι) : Prop :=
  (θ j).value < (θ i).value ∨ ((θ j).value = (θ i).value ∧ i < j)

/-- Unique `ValBeats`-maximum of a nonempty finset `S`. -/
private noncomputable abbrev topVal (θ : ι → AgentType (Fin T)) {S : Finset ι}
    (hS : S.Nonempty) : ι :=
  lexMin (fun j => -(θ j).value) hS

private theorem topVal_mem (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty) :
    topVal θ hS ∈ S :=
  lexMin_mem _ hS

private theorem topVal_beats (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) (hne : j ≠ topVal θ hS) : ValBeats θ (topVal θ hS) j :=
  (lexMin_lt (fun x => -(θ x).value) hS hj hne).imp neg_lt_neg_iff.mp
    (And.imp (fun h => (neg_inj.mp h).symm) id)

private theorem topVal_eq_of_beats (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty)
    {w : ι} (hw : w ∈ S) (hb : ∀ j ∈ S, j ≠ w → ValBeats θ w j) : topVal θ hS = w :=
  lexMin_eq_of_lt (fun x => -(θ x).value) hS hw fun j hj hne =>
    (hb j hj hne).imp neg_lt_neg (And.imp (fun h => (congrArg Neg.neg h).symm) id)

private theorem value_le_topVal (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty)
    {j : ι} (hj : j ∈ S) : (θ j).value ≤ (θ (topVal θ hS)).value := by
  rcases eq_or_ne j (topVal θ hS) with rfl | hne
  · exact le_rfl
  · rcases topVal_beats θ hS hj hne with h | ⟨h, _⟩ <;> exact h.le

/-- Strict earliest-arrival relation: earlier arrival wins, ties broken by smaller index. -/
private abbrev ArrBefore (θ : ι → AgentType (Fin T)) (i j : ι) : Prop :=
  LexLt (fun x => (θ x).arrival) i j

private noncomputable abbrev firstArr (θ : ι → AgentType (Fin T)) {Q : Finset ι}
    (hQ : Q.Nonempty) : ι :=
  lexMin (fun j => (θ j).arrival) hQ

private theorem firstArr_mem (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty) :
    firstArr θ hQ ∈ Q :=
  lexMin_mem _ hQ

private theorem firstArr_before (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty)
    {j : ι} (hj : j ∈ Q) (hne : j ≠ firstArr θ hQ) : ArrBefore θ (firstArr θ hQ) j :=
  lexMin_lt _ hQ hj hne

private theorem firstArr_eq_of_before (θ : ι → AgentType (Fin T)) {Q : Finset ι} (hQ : Q.Nonempty)
    {w : ι} (hw : w ∈ Q) (hb : ∀ j ∈ Q, j ≠ w → ArrBefore θ w j) : firstArr θ hQ = w :=
  lexMin_eq_of_lt _ hQ hw hb

/-- Maximum value among agents in `S` other than `w`, or `0` if `S.erase w` is empty. -/
private noncomputable def maxOtherVal (θ : ι → AgentType (Fin T)) (S : Finset ι) (w : ι) : ℝ :=
  open Classical in
  if h : (S.erase w).Nonempty then (S.erase w).sup' h fun j => (θ j).value else 0

private theorem maxOtherVal_nonneg (θ : ι → AgentType (Fin T)) (S : Finset ι) (w : ι) :
    0 ≤ maxOtherVal θ S w := by
  classical
  unfold maxOtherVal
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (θ j).value_nonneg.trans (Finset.le_sup' (f := fun j => (θ j).value) hj)
  · exact le_rfl

private theorem value_le_maxOtherVal {θ : ι → AgentType (Fin T)} {S : Finset ι} {w j : ι}
    (hj : j ∈ S) (hne : j ≠ w) : (θ j).value ≤ maxOtherVal θ S w := by
  classical
  have hmem : j ∈ S.erase w := Finset.mem_erase.mpr ⟨hne, hj⟩
  unfold maxOtherVal
  rw [dite_eq_left ⟨j, hmem⟩]
  exact Finset.le_sup' (f := fun x => (θ x).value) hmem

private theorem maxOtherVal_le_iff {θ : ι → AgentType (Fin T)} {S : Finset ι} {w : ι} {c : ℝ}
    (hc : 0 ≤ c) :
    maxOtherVal θ S w ≤ c ↔ ∀ j ∈ S, j ≠ w → (θ j).value ≤ c := by
  classical
  unfold maxOtherVal
  split_ifs with h
  · simp only [Finset.sup'_le_iff, Finset.mem_erase, and_imp]
    exact ⟨fun hle j hj hne => hle j hne hj, fun hle j hne hj => hle j hj hne⟩
  · exact ⟨fun _ j hj hne => absurd ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩ h, fun _ => hc⟩

private theorem maxOtherVal_le_topVal (θ : ι → AgentType (Fin T)) {S : Finset ι} (hS : S.Nonempty) :
    maxOtherVal θ S (topVal θ hS) ≤ (θ (topVal θ hS)).value := by
  rw [maxOtherVal_le_iff (θ (topVal θ hS)).value_nonneg]
  intro j hj _
  exact value_le_topVal θ hS hj

end PriorityHelpers

section ArrivalHelpers

variable {ι : Type*} [Fintype ι] {T : ℕ}

/-- The set of agents whose reported arrival is at most `t`. -/
private noncomputable def arrivedBy (θ : ι → AgentType (Fin T)) (t : Fin T) : Finset ι :=
  open Classical in Finset.univ.filter fun j => (θ j).arrival ≤ t

/-- The set of periods by which at least `k` agents have arrived. -/
private noncomputable def transitionSet (k : ℕ) (θ : ι → AgentType (Fin T)) : Finset (Fin T) :=
  open Classical in Finset.univ.filter fun t => k ≤ (arrivedBy θ t).card

private theorem arrivedBy_nonempty_of_transition {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty) :
    (arrivedBy θ ((transitionSet k θ).min' htr)).Nonempty :=
  Finset.card_pos.mp (by have := (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2; omega)

private theorem arrivedBy_eq_of_agree {θ θ' : ι → AgentType (Fin T)} {t s : Fin T} (hst : s ≤ t)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    arrivedBy θ s = arrivedBy θ' s := by
  classical
  ext j
  simp only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (hagree j (.inl (h.trans hst))) ▸ h,
    fun h => (hagree j (.inr (h.trans hst))).symm ▸ h⟩

end ArrivalHelpers

/-! ### Naive Fixed-Cutoff Secretary Auction & Example 16.20 -/

section NaiveSecretary

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

open Classical in
/-- Straw-man fixed-cutoff secretary allocation policy ([Parkes2007], §16.3.3, pp. 425–426):
observe all bids arriving by the transition period `τ` (when `k ≥ 1` bids have arrived), set
`p = max_{j ∈ arrivedBy θ τ} vⱼ`, and allocate at arrival to the earliest agent arriving strictly
after `τ` with value strictly greater than `p` (breaking ties by smallest index). -/
noncomputable def naiveSecretaryPolicy (k : ℕ) : Policy ι (Fin T) where
  alloc θ i :=
    if hk : 1 ≤ k then
      if htr : (transitionSet k θ).Nonempty then
        let τ := (transitionSet k θ).min' htr
        let p := (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value
        let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p < (θ j).value
        if hQ : Q.Nonempty then
          if i = firstArr θ hQ then some (θ i).arrival else none
        else none
      else none
    else none
  alloc_in_window θ i t ht := by
    dsimp only at ht
    split_ifs at ht
    · have hteq := Option.some.inj ht
      rw [← hteq]
      exact ⟨le_rfl, (θ i).arrival_le_departure⟩

open Classical in
/-- Straw-man fixed-cutoff secretary auction ([Parkes2007], §16.3.3, pp. 425–426): pairs
`naiveSecretaryPolicy k` with charging the winner the learning-phase maximum `p`. -/
noncomputable def naiveSecretaryMechanism (k : ℕ) : Mechanism ι (Fin T) where
  policy := naiveSecretaryPolicy k
  payment θ i :=
    if hk : 1 ≤ k then
      if htr : (transitionSet k θ).Nonempty then
        let τ := (transitionSet k θ).min' htr
        let p := (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value
        let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p < (θ j).value
        if hQ : Q.Nonempty then
          if i = firstArr θ hQ then p else 0
        else 0
      else 0
    else 0

/-- Helper for Example 16.20: if `arrivedBy θ t` has size `≥ 2` and every period `< t` has at most
one arrival (`arrivedBy θ m ⊆ {a}`), then the transition period for `k = 2` is `t`. -/
private theorem transition_min_eq_of_singleton_before {θ : Fin 6 → AgentType (Fin 10)}
    {t : Fin 10} {a : Fin 6}
    (ht : 2 ≤ (arrivedBy θ t).card)
    (hbefore : ∀ m : Fin 10, m < t → arrivedBy θ m ⊆ {a}) :
    ∃ htr : (transitionSet 2 θ).Nonempty, (transitionSet 2 θ).min' htr = t := by
  classical
  have hmem : t ∈ transitionSet 2 θ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  refine ⟨⟨t, hmem⟩, le_antisymm (Finset.min'_le _ t hmem) ?_⟩
  by_contra hlt
  push Not at hlt
  have hge := (Finset.mem_filter.mp (Finset.min'_mem _ ⟨t, hmem⟩)).2
  have hle : (arrivedBy θ ((transitionSet 2 θ).min' ⟨t, hmem⟩)).card ≤ 1 :=
    (Finset.card_le_card (hbefore _ hlt)).trans (by simp)
  omega

/-- Shared evaluation of `naiveSecretaryPolicy` and `naiveSecretaryMechanism` from fixed cutoff
period `τ`, top bidder `wStar`, and earliest post-cutoff qualifying bidder `w`. -/
private theorem naiveSecretary_eval_eq {k : ℕ} (hk : 1 ≤ k) {θ : ι → AgentType (Fin T)}
    {τ : Fin T} (htr : (transitionSet k θ).Nonempty) (hτ : (transitionSet k θ).min' htr = τ)
    {wStar : ι} (htop : ∀ hS : (arrivedBy θ τ).Nonempty, topVal θ hS = wStar)
    {p : ℝ} (hp : (θ wStar).value = p) {Q : Finset ι}
    (hQ_eq : (Finset.univ.filter fun j => τ < (θ j).arrival ∧ p < (θ j).value) = Q)
    (hQ : Q.Nonempty) {w : ι} (hfa : ∀ hQ' : Q.Nonempty, firstArr θ hQ' = w) (i : ι) :
    (naiveSecretaryPolicy k).alloc θ i = (if i = w then some (θ i).arrival else none) ∧
    (naiveSecretaryMechanism k).payment θ i = (if i = w then p else 0) := by
  classical
  subst hτ
  have hval : (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value = p := by
    rw [htop, hp]
  have hfa' : firstArr θ (hQ_eq ▸ hQ) = w := by
    subst hQ_eq
    exact hfa hQ
  refine ⟨?_, ?_⟩
  · simp only [naiveSecretaryPolicy, dite_eq_left hk, dite_eq_left htr]
    rw [show (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value = p from hval,
      dite_eq_left (hQ_eq ▸ hQ), hfa']
  · simp only [naiveSecretaryMechanism, dite_eq_left hk, dite_eq_left htr, hval]
    rw [dite_eq_left (hQ_eq ▸ hQ), hfa']

/-- **Example 16.20** of [Parkes2007] (p. 426): with `N = 6` agents and cutoff `⌊6 / e⌋ = 2`,
the naive fixed-cutoff secretary auction is not DSIC even under no early-arrival and no
late-departure misreports. On types `(1, 7, 6), (3, 7, 2), (4, 8, 4), (6, 7, 8)` (plus two later
agents), agent `0` loses truthfully (utility `0`, while agent `3` wins at `6` for price `6`),
whereas delaying arrival to `(5, 7, 6)` lets agent `0` win at period `5` for price `4`
(utility `2 > 0`). -/
theorem naiveSecretary_not_isDSIC :
    ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 ∧
    ¬ (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSIC := by
  classical
  have hfloor : ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 := by
    have hlo := Real.exp_one_gt_d9
    have hhi := Real.exp_one_lt_d9
    have hepos := Real.exp_pos 1
    exact (Nat.floor_eq_iff (by positivity)).mpr
      ⟨(le_div_iff₀ hepos).mpr (by norm_num; linarith),
       (div_lt_iff₀ hepos).mpr (by norm_num; linarith)⟩
  refine ⟨hfloor, fun hdsic => ?_⟩
  let θ_true : Fin 6 → AgentType (Fin 10) :=
    ![⟨1, 7, 6, by decide, by norm_num⟩, ⟨3, 7, 2, by decide, by norm_num⟩,
      ⟨4, 8, 4, by decide, by norm_num⟩, ⟨6, 7, 8, by decide, by norm_num⟩,
      ⟨8, 9, 1, by decide, by norm_num⟩, ⟨9, 9, 1, by decide, by norm_num⟩]
  let θ_delay : Fin 6 → AgentType (Fin 10) :=
    Function.update θ_true 0 ⟨5, 7, 6, by decide, by norm_num⟩
  have hS_true : arrivedBy θ_true 3 = {0, 1} := by
    ext j; fin_cases j <;> simp [arrivedBy, θ_true]
  obtain ⟨htr_true, hτ_true⟩ :=
    transition_min_eq_of_singleton_before (θ := θ_true) (t := 3) (a := 0)
    (by rw [hS_true]; decide) fun m hm j hj => by
      have hm' : m.val < 3 := hm
      have hja : (θ_true j).arrival.val ≤ m.val := (Finset.mem_filter.mp hj).2
      fin_cases j
      · exact Finset.mem_singleton_self 0
      all_goals (dsimp [θ_true] at hja; omega)
  have hQ_true : (Finset.univ.filter fun j : Fin 6 =>
      (3 : Fin 10) < (θ_true j).arrival ∧ (6 : ℝ) < (θ_true j).value) = {3} := by
    ext j; fin_cases j <;> simp [θ_true] <;> norm_num
  obtain ⟨halloc_true_0, hpay_true_0⟩ :=
    naiveSecretary_eval_eq (k := 2) (by decide) htr_true hτ_true (wStar := 0) (w := 3)
      (fun hS => topVal_eq_of_beats θ_true hS (by rw [hS_true]; simp) fun j hj hne => by
        rcases Finset.mem_insert.mp (hS_true ▸ hj) with rfl | hj1
        · exact absurd rfl hne
        · rw [Finset.mem_singleton] at hj1
          subst hj1
          exact Or.inl (by simp [θ_true]; norm_num))
      (by simp [θ_true]) hQ_true ⟨3, Finset.mem_singleton_self 3⟩
      (fun hQ => firstArr_eq_of_before θ_true hQ (Finset.mem_singleton_self 3) fun j hj hne =>
        absurd (Finset.mem_singleton.mp hj) hne) 0
  have hS_del : arrivedBy θ_delay 4 = {1, 2} := by
    ext j; fin_cases j <;> simp [arrivedBy, θ_delay, θ_true]
  obtain ⟨htr_del, hτ_del⟩ := transition_min_eq_of_singleton_before (θ := θ_delay) (t := 4) (a := 1)
    (by rw [hS_del]; decide) fun m hm j hj => by
      have hm' : m.val < 4 := hm
      have hja : (θ_delay j).arrival.val ≤ m.val := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp [θ_delay] at hja; omega
      · exact Finset.mem_singleton_self 1
      all_goals (simp [θ_delay, θ_true] at hja; omega)
  have hQ_del : (Finset.univ.filter fun j : Fin 6 =>
      (4 : Fin 10) < (θ_delay j).arrival ∧ (4 : ℝ) < (θ_delay j).value) = {0, 3} := by
    ext j; fin_cases j <;> simp [θ_delay, θ_true] <;> norm_num
  obtain ⟨halloc_del_0, hpay_del_0⟩ :=
    naiveSecretary_eval_eq (k := 2) (by decide) htr_del hτ_del (wStar := 2) (w := 0)
      (fun hS => topVal_eq_of_beats θ_delay hS (by rw [hS_del]; simp) fun j hj hne => by
        rcases Finset.mem_insert.mp (hS_del ▸ hj) with rfl | hj2
        · exact Or.inl (by simp [θ_delay, θ_true]; norm_num)
        · rw [Finset.mem_singleton] at hj2
          subst hj2
          exact absurd rfl hne)
      (by simp [θ_delay, θ_true]) hQ_del ⟨0, by simp⟩
      (fun hQ => firstArr_eq_of_before θ_delay hQ (by simp) fun j hj hne => by
        rcases Finset.mem_insert.mp hj with rfl | hj3
        · exact absurd rfl hne
        · rw [Finset.mem_singleton] at hj3
          subst hj3
          exact Or.inl (by simp [θ_delay, θ_true])) 0
  have hle := hdsic 0 θ_delay (θ_true 0) (by simp [θ_true, θ_delay, AgentType.IsValidMisreport])
  rw [show Function.update θ_delay 0 (θ_true 0) = θ_true by simp [θ_delay]] at hle
  have hpol : (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).policy =
      naiveSecretaryPolicy 2 := rfl
  have hu_true : (naiveSecretaryMechanism 2).utility 0 (θ_true 0) θ_true = 0 := by
    simp [Mechanism.utility, hpol, halloc_true_0, hpay_true_0, AgentType.realizedValue_none]
  have hu_del : (naiveSecretaryMechanism 2).utility 0 (θ_true 0) θ_delay = 2 := by
    simp only [Mechanism.utility, hpol, halloc_del_0, hpay_del_0, ↓reduceIte, θ_delay,
      Function.update_self]
    rw [AgentType.realizedValue_some_of_inWindow (by simp [θ_true, AgentType.InWindow])]
    simp only [θ_true, Matrix.cons_val_zero]; norm_num
  linarith

end NaiveSecretary

/-! ### Adaptive Limited-Supply Secretary Auction (`Auction 3`, Theorem 16.21) -/

section Auction3

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

/-- Outcome of `Auction 3` with learning cutoff `k` on profile `θ`: returns `some (w, t, pay)`
when agent `w` wins at period `t` for payment `pay`, or `none` when no agent wins. For `k = 0`,
no agent is allocated. -/
private noncomputable def auction3Outcome (k : ℕ) (θ : ι → AgentType (Fin T)) :
    Option (ι × Fin T × ℝ) :=
  open Classical in
  if hk : 1 ≤ k then
    if htr : (transitionSet k θ).Nonempty then
      let τ := (transitionSet k θ).min' htr
      let S := arrivedBy θ τ
      let hS : S.Nonempty := arrivedBy_nonempty_of_transition hk htr
      let wStar := topVal θ hS
      if τ ≤ (θ wStar).departure then
        some (wStar, τ, maxOtherVal θ S wStar)
      else
        let p := (θ wStar).value
        let Q := Finset.univ.filter fun j => τ < (θ j).arrival ∧ p ≤ (θ j).value
        if hQ : Q.Nonempty then
          let w := firstArr θ hQ
          some (w, (θ w).arrival, p)
        else none
    else none
  else none

/-- Destructuring lemma for `auction3Outcome k θ = some (w, t, pay)`. -/
private theorem auction3Outcome_eq_some_cases {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    ∃ (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty),
      let τ := (transitionSet k θ).min' htr
      let hS := arrivedBy_nonempty_of_transition hk htr
      let wStar := topVal θ hS
      (w = wStar ∧ t = τ ∧ τ ≤ (θ wStar).departure ∧
          pay = maxOtherVal θ (arrivedBy θ τ) wStar) ∨
      (¬ τ ≤ (θ wStar).departure ∧
        ∃ hQ : (Finset.univ.filter fun j =>
            τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty,
          w = firstArr θ hQ ∧ t = (θ w).arrival ∧ pay = (θ wStar).value) := by
  classical
  unfold auction3Outcome at ho
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk] at ho
    by_cases htr : (transitionSet k θ).Nonempty
    · rw [dite_eq_left htr] at ho
      dsimp only at ho
      refine ⟨hk, htr, ?_⟩
      set τ := (transitionSet k θ).min' htr
      set hS := arrivedBy_nonempty_of_transition hk htr
      set wStar := topVal θ hS
      by_cases hpres : τ ≤ (θ wStar).departure
      · rw [ite_eq_left hpres] at ho
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        exact Or.inl ⟨rfl, rfl, hpres, rfl⟩
      · rw [ite_eq_right hpres] at ho
        by_cases hQ : (Finset.univ.filter fun j =>
            τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty
        · rw [dite_eq_left hQ] at ho
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
          exact Or.inr ⟨hpres, hQ, rfl, rfl, rfl⟩
        · rw [dite_eq_right hQ] at ho; cases ho
    · rw [dite_eq_right htr] at ho; cases ho
  · rw [dite_eq_right hk] at ho; cases ho

/-- Transition-win characterization of `auction3Outcome`. -/
private theorem auction3Outcome_eq_some_transition {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    {τ : Fin T} (hτ : (transitionSet k θ).min' htr = τ)
    {wStar : ι} (hS : (arrivedBy θ τ).Nonempty) (hw : topVal θ hS = wStar)
    (hpres : τ ≤ (θ wStar).departure) :
    auction3Outcome k θ = some (wStar, τ, maxOtherVal θ (arrivedBy θ τ) wStar) := by
  classical
  unfold auction3Outcome
  rw [dite_eq_left hk, dite_eq_left htr]
  subst hτ
  simp only [hw, hpres, ↓reduceIte]

/-- Accepting-phase characterization of `auction3Outcome`. -/
private theorem auction3Outcome_eq_some_accepting {k : ℕ} {θ : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    {τ : Fin T} (hτ : (transitionSet k θ).min' htr = τ)
    {wStar : ι} (hS : (arrivedBy θ τ).Nonempty) (hw : topVal θ hS = wStar)
    (habs : ¬ τ ≤ (θ wStar).departure)
    (hQ : (Finset.univ.filter fun j => τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty)
    {w : ι} (hfa : firstArr θ hQ = w) :
    auction3Outcome k θ = some (w, (θ w).arrival, (θ wStar).value) := by
  classical
  unfold auction3Outcome
  rw [dite_eq_left hk, dite_eq_left htr]
  subst hτ
  simp only [hw, habs, ↓reduceIte, dite_eq_left hQ, hfa]

/-- The allocation policy of **Auction 3** ([Parkes2007], §16.3.3, p. 426) with learning cutoff `k`:
at transition period `τ` (earliest period with `≥ k` arrived bids), if the top bidder `w*` among
`arrivedBy θ τ` (ties broken by smallest index) is still present (`τ ≤ d_{w*}`), allocate to `w*`
at `τ`; otherwise allocate to the earliest arriving agent strictly after `τ` (ties broken by
smallest index) with value at least `(θ w*).value`, at its arrival period. For `k = 0`, no agent is
allocated. -/
noncomputable def secretaryPolicy (k : ℕ) : Policy ι (Fin T) where
  alloc θ i :=
    match auction3Outcome k θ with
    | some (w, t, _) => if i = w then some t else none
    | none => none
  alloc_in_window θ i t ht := by
    cases ho : auction3Outcome k θ with
    | none => simp [ho] at ht
    | some val =>
      rcases val with ⟨w, s, pay⟩
      simp only [ho] at ht
      split_ifs at ht with hi
      subst hi
      have hst : s = t := Option.some.inj ht
      subst hst
      obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
      rcases hcase with ⟨rfl, rfl, hpres, _⟩ | ⟨_, _, _, rfl, _⟩
      · exact ⟨(Finset.mem_filter.mp (topVal_mem θ
          (arrivedBy_nonempty_of_transition hk htr))).2, hpres⟩
      · exact ⟨le_rfl, (θ _).arrival_le_departure⟩

/-- **Auction 3** ([Parkes2007], §16.3.3, p. 426) with learning cutoff `k`: pairs
`secretaryPolicy k` with payment `q = max_{j ∈ S \ {w*}} vⱼ` on a transition win and payment
`p = v_{w*}` on an accepting-phase win. -/
noncomputable def secretaryMechanism (k : ℕ) : Mechanism ι (Fin T) where
  policy := secretaryPolicy k
  payment θ i :=
    match auction3Outcome k θ with
    | some (w, _, pay) => if i = w then pay else 0
    | none => 0

/-- Standard `⌊N / e⌋` learning cutoff for `Auction 3` ([Parkes2007], §16.3.3, p. 426). -/
@[expose] noncomputable def auction3Cutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / Real.exp 1⌋₊

private theorem secretaryPolicy_alloc_eq_some {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    (secretaryPolicy k).alloc θ w = some t := by
  simp [secretaryPolicy, ho]

private theorem secretaryMechanism_payment_eq {k : ℕ} {θ : ι → AgentType (Fin T)}
    {w : ι} {t : Fin T} {pay : ℝ} (ho : auction3Outcome k θ = some (w, t, pay)) :
    (secretaryMechanism k).payment θ w = pay := by
  simp [secretaryMechanism, ho]

/-- At most one agent is allocated under `secretaryPolicy k`. -/
theorem secretaryPolicy_atMostOne (k : ℕ) (θ : ι → AgentType (Fin T))
    {i j : ι} {t₁ t₂ : Fin T}
    (hi : (secretaryPolicy k).alloc θ i = some t₁)
    (hj : (secretaryPolicy k).alloc θ j = some t₂) : i = j := by
  simp only [secretaryPolicy] at hi hj
  cases h : auction3Outcome k θ with
  | none => simp [h] at hi
  | some val =>
    rcases val with ⟨w, t, pay⟩
    simp only [h] at hi hj
    split_ifs at hi with h1
    split_ifs at hj with h2
    exact h1.trans h2.symm

/-- Shared private setup pinning the transition period `τ` and top learning-phase bidder `wStar`
from explicit specification hypotheses. -/
private theorem transition_topVal_of_spec {k : ℕ}
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar : ι}
    (hτ_ge : k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card)
    (hτ_min : ∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j)) :
    ∃ (htr : (transitionSet k θ).Nonempty) (hS : (arrivedBy θ τ).Nonempty),
      (transitionSet k θ).min' htr = τ ∧ topVal θ hS = wStar := by
  classical
  have htr_mem : τ ∈ transitionSet k θ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcard : (arrivedBy θ τ).card =
        (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card := by
      unfold arrivedBy; congr 1
    exact hcard.symm ▸ hτ_ge
  have htr : (transitionSet k θ).Nonempty := ⟨τ, htr_mem⟩
  have hτ_eq : (transitionSet k θ).min' htr = τ := by
    refine le_antisymm (Finset.min'_le _ _ htr_mem) ?_
    by_contra hlt
    push Not at hlt
    have hge : k ≤ (arrivedBy θ ((transitionSet k θ).min' htr)).card :=
      (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2
    have hlt' := hτ_min _ hlt
    have hcard_eq : (arrivedBy θ ((transitionSet k θ).min' htr)).card =
        (Finset.univ.filter fun j => (θ j).arrival ≤ (transitionSet k θ).min' htr).card := by
      unfold arrivedBy; congr 1
    omega
  have hS : (arrivedBy θ τ).Nonempty :=
    ⟨wStar, by simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hw_arr⟩
  have htop : topVal θ hS = wStar := by
    refine topVal_eq_of_beats θ hS
      (by simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hw_arr) ?_
    intro j hj hne
    have hj_arr : (θ j).arrival ≤ τ := by
      simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    rcases hw_top j hj_arr hne with hlt | ⟨heq, hidx⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hidx⟩
  exact ⟨htr, hS, hτ_eq, htop⟩

/-- Transition-phase outcome characterization for `Auction 3` ([Parkes2007], §16.3.3, p. 426):
if `τ` is the earliest period by which at least `k ≥ 1` bids have arrived, `wStar` achieves the
highest value among `{j | (θ j).arrival ≤ τ}` (ties broken by smallest index) and is still present
at `τ`, and `q ≥ 0` is the maximum value among the remaining arrived bidders (or `0` if `wStar` is
the only arrived bidder), then `Auction 3` allocates to `wStar` at `τ` for payment `q` and gives
every other agent `none` and `0`. -/
theorem secretaryMechanism_transition_outcome {k : ℕ} (hk : 1 ≤ k)
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar : ι} {q : ℝ}
    (hτ_ge : k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card)
    (hτ_min : ∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j))
    (hpres : τ ≤ (θ wStar).departure)
    (hq_nonneg : 0 ≤ q)
    (hq_ub : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar → (θ j).value ≤ q)
    (hq_lb : (∃ j, (θ j).arrival ≤ τ ∧ j ≠ wStar ∧ (θ j).value = q) ∨ q = 0) :
    (secretaryPolicy k).alloc θ wStar = some τ ∧
    (secretaryMechanism k).payment θ wStar = q ∧
    (∀ i, i ≠ wStar → (secretaryPolicy k).alloc θ i = none ∧
      (secretaryMechanism k).payment θ i = 0) := by
  classical
  obtain ⟨htr, hS, hτ_eq, htop⟩ := transition_topVal_of_spec hτ_ge hτ_min hw_arr hw_top
  have hq_eq : maxOtherVal θ (arrivedBy θ τ) wStar = q := by
    apply le_antisymm
    · rw [maxOtherVal_le_iff hq_nonneg]
      intro j hj hne
      have hj_arr : (θ j).arrival ≤ τ := by
        simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      exact hq_ub j hj_arr hne
    · rcases hq_lb with ⟨j, hj, hne, rfl⟩ | rfl
      · exact value_le_maxOtherVal
          (by simpa only [arrivedBy, Finset.mem_filter, Finset.mem_univ, true_and] using hj) hne
      · exact maxOtherVal_nonneg _ _ _
  have hout := auction3Outcome_eq_some_transition hk htr hτ_eq hS htop hpres
  rw [hq_eq] at hout
  refine ⟨secretaryPolicy_alloc_eq_some hout, secretaryMechanism_payment_eq hout, fun i hi => ?_⟩
  simp [secretaryPolicy, secretaryMechanism, hout, hi]

/-- Accepting-phase outcome characterization for `Auction 3` ([Parkes2007], §16.3.3, p. 426):
if `τ` is the transition period, the top arrived bidder `wStar` has already departed before `τ`,
and `w` is the earliest-arriving agent strictly after `τ` (ties broken by smallest index) with
value at least `(θ wStar).value`, then `Auction 3` allocates to `w` at `(θ w).arrival` for payment
`(θ wStar).value` and gives every other agent `none` and `0`. -/
theorem secretaryMechanism_accepting_outcome {k : ℕ} (hk : 1 ≤ k)
    {θ : ι → AgentType (Fin T)} {τ : Fin T} {wStar w : ι}
    (hτ_ge : k ≤ (Finset.univ.filter fun j => (θ j).arrival ≤ τ).card)
    (hτ_min : ∀ t < τ, (Finset.univ.filter fun j => (θ j).arrival ≤ t).card < k)
    (hw_arr : (θ wStar).arrival ≤ τ)
    (hw_top : ∀ j, (θ j).arrival ≤ τ → j ≠ wStar →
      (θ j).value < (θ wStar).value ∨ ((θ j).value = (θ wStar).value ∧ wStar < j))
    (habs : ¬ τ ≤ (θ wStar).departure)
    (hw_after : τ < (θ w).arrival)
    (hw_val : (θ wStar).value ≤ (θ w).value)
    (hw_first : ∀ j, τ < (θ j).arrival → (θ wStar).value ≤ (θ j).value → j ≠ w →
      (θ w).arrival < (θ j).arrival ∨ ((θ w).arrival = (θ j).arrival ∧ w < j)) :
    (secretaryPolicy k).alloc θ w = some (θ w).arrival ∧
    (secretaryMechanism k).payment θ w = (θ wStar).value ∧
    (∀ i, i ≠ w → (secretaryPolicy k).alloc θ i = none ∧
      (secretaryMechanism k).payment θ i = 0) := by
  classical
  obtain ⟨htr, hS, hτ_eq, htop⟩ := transition_topVal_of_spec hτ_ge hτ_min hw_arr hw_top
  have hwQ : w ∈ Finset.univ.filter fun j =>
      τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_after, hw_val⟩
  have hQ : (Finset.univ.filter fun j =>
      τ < (θ j).arrival ∧ (θ wStar).value ≤ (θ j).value).Nonempty := ⟨w, hwQ⟩
  have hfa : firstArr θ hQ = w := by
    refine firstArr_eq_of_before θ hQ hwQ ?_
    intro j hj hne
    obtain ⟨hj_after, hj_val⟩ := (Finset.mem_filter.mp hj).2
    exact hw_first j hj_after hj_val hne
  have hout := auction3Outcome_eq_some_accepting hk htr hτ_eq hS htop habs hQ hfa
  refine ⟨secretaryPolicy_alloc_eq_some hout, secretaryMechanism_payment_eq hout, fun i hi => ?_⟩
  simp [secretaryPolicy, secretaryMechanism, hout, hi]

/-- Helper: if `θ` and `θ'` agree on all bids arrived by `t`, and transition `τ ≤ t` occurs for `θ`,
then `θ'` has the exact same transition period `τ`, learning set, and top bidder `wStar`. -/
private theorem transition_invariance_of_agree {k : ℕ} {t : Fin T} {θ θ' : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    (hτt : (transitionSet k θ).min' htr ≤ t)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    let τ := (transitionSet k θ).min' htr
    let hS := arrivedBy_nonempty_of_transition hk htr
    let wStar := topVal θ hS
    ∃ (htr' : (transitionSet k θ').Nonempty) (hS' : (arrivedBy θ' τ).Nonempty),
      (transitionSet k θ').min' htr' = τ ∧
      arrivedBy θ' τ = arrivedBy θ τ ∧
      topVal θ' hS' = wStar ∧
      θ wStar = θ' wStar := by
  classical
  intro τ hS wStar
  have hSeq : arrivedBy θ' τ = arrivedBy θ τ := (arrivedBy_eq_of_agree hτt hagree).symm
  have htr' : (transitionSet k θ').Nonempty :=
    ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hSeq.symm ▸ (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2⟩⟩
  have hτ' : (transitionSet k θ').min' htr' = τ := by
    apply le_antisymm
    · exact Finset.min'_le _ τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hSeq.symm ▸ (Finset.mem_filter.mp (Finset.min'_mem _ htr)).2⟩)
    · by_contra hlt
      push Not at hlt
      set s := (transitionSet k θ').min' htr'
      have hs := (Finset.mem_filter.mp (Finset.min'_mem _ htr')).2
      rw [← arrivedBy_eq_of_agree (hlt.le.trans hτt) hagree] at hs
      exact not_le_of_gt hlt (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  have hS' : (arrivedBy θ' τ).Nonempty := hSeq.symm ▸ hS
  have hwEq : θ wStar = θ' wStar :=
    hagree wStar (.inl ((Finset.mem_filter.mp (topVal_mem θ hS)).2.trans hτt))
  have htop' : topVal θ' hS' = wStar := by
    apply topVal_eq_of_beats θ' hS' (hSeq.symm ▸ topVal_mem θ hS)
    intro j hj hne
    have hjS : j ∈ arrivedBy θ τ := hSeq ▸ hj
    have hjeq := hagree j (.inl ((Finset.mem_filter.mp hjS).2.trans hτt))
    have hb := topVal_beats θ hS hjS hne
    simpa only [ValBeats, hjeq, hwEq, wStar] using hb
  exact ⟨htr', hS', hτ', hSeq, htop', hwEq⟩

/-- Shared accepting-phase outcome transfer across profiles agreeing through transition `τ`: if
`w` arrives strictly after `τ`, meets `(θ wStar).value` in `θ'`, and precedes every other
qualifying bidder in `θ'`, then `auction3Outcome k θ' = some (w, (θ' w).arrival, (θ wStar).value)`.
-/
private theorem auction3Outcome_accepting_of_agree {k : ℕ} {θ θ' : ι → AgentType (Fin T)}
    (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty)
    (habs : ¬ (transitionSet k θ).min' htr ≤
      (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).departure)
    (hagree : ∀ j, (θ j).arrival ≤ (transitionSet k θ).min' htr ∨
        (θ' j).arrival ≤ (transitionSet k θ).min' htr → θ j = θ' j)
    {w : ι} (hτw : (transitionSet k θ).min' htr < (θ' w).arrival)
    (hvw : (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ' w).value)
    (hbefore : ∀ j, (transitionSet k θ).min' htr < (θ' j).arrival →
      (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ' j).value →
      j ≠ w → ArrBefore θ' w j) :
    auction3Outcome k θ' =
      some (w, (θ' w).arrival, (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value) := by
  obtain ⟨htr', hS', hτ', _, htop', hwEq⟩ := transition_invariance_of_agree hk htr le_rfl hagree
  have hwQ' : w ∈ Finset.univ.filter fun j =>
      (transitionSet k θ).min' htr < (θ' j).arrival ∧
        (θ' (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ' j).value :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτw, hwEq ▸ hvw⟩
  have hfa' : firstArr θ' ⟨w, hwQ'⟩ = w :=
    firstArr_eq_of_before θ' ⟨w, hwQ'⟩ hwQ' fun j hj hne => by
      obtain ⟨hja, hjv⟩ := (Finset.mem_filter.mp hj).2
      exact hbefore j hja (hwEq ▸ hjv) hne
  simpa only [← hwEq] using auction3Outcome_eq_some_accepting hk htr' hτ' hS' htop'
    (hwEq ▸ habs) ⟨w, hwQ'⟩ hfa'

/-- Helper for causality: if `secretaryPolicy k` allocates to `i` at period `t` under `θ`, then
any profile `θ'` agreeing with `θ` on arrivals `≤ t` also allocates to `i` at period `t`. -/
private theorem secretaryPolicy_alloc_of_agree {k : ℕ} {t : Fin T} {θ θ' : ι → AgentType (Fin T)}
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) {i : ι}
    (h : (secretaryPolicy k).alloc θ i = some t) :
    (secretaryPolicy k).alloc θ' i = some t := by
  classical
  have hout : ∃ pay, auction3Outcome k θ = some (i, t, pay) := by
    simp only [secretaryPolicy] at h
    cases ho : auction3Outcome k θ with
    | none => simp [ho] at h
    | some val =>
      rcases val with ⟨w, s, pay⟩
      simp only [ho] at h
      split_ifs at h with hi
      subst hi
      rcases Option.some.inj h with rfl
      exact ⟨pay, rfl⟩
  obtain ⟨pay, hout⟩ := hout
  obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases hout
  rcases hcase with ⟨rfl, rfl, hpres, _⟩ | ⟨habs, hQ, rfl, ht_eq, _⟩
  · obtain ⟨htr', hS', hτ', _, htop', hwEq⟩ := transition_invariance_of_agree hk htr le_rfl hagree
    exact secretaryPolicy_alloc_eq_some
      (auction3Outcome_eq_some_transition hk htr' hτ' hS' htop' (hwEq ▸ hpres))
  · have hiQ := Finset.mem_filter.mp (firstArr_mem θ hQ)
    have hτlt : (transitionSet k θ).min' htr < t := ht_eq ▸ hiQ.2.1
    have hieq : θ (firstArr θ hQ) = θ' (firstArr θ hQ) := hagree _ (.inl ht_eq.symm.le)
    have hout' := auction3Outcome_accepting_of_agree hk htr habs
      (fun j hj => hagree j (hj.elim (fun h => .inl (h.trans hτlt.le))
        (fun h => .inr (h.trans hτlt.le))))
      (hieq ▸ hiQ.2.1) (hieq ▸ hiQ.2.2) fun j hja hjv hne => by
        rcases lt_or_ge t (θ' j).arrival with hgt | hle
        · exact Or.inl (show (θ' (firstArr θ hQ)).arrival < (θ' j).arrival from hieq ▸ ht_eq ▸ hgt)
        · have hjeq := hagree j (.inr hle)
          have hjQ : j ∈ Finset.univ.filter fun x =>
              (transitionSet k θ).min' htr < (θ x).arrival ∧
                (θ (topVal θ (arrivedBy_nonempty_of_transition hk htr))).value ≤ (θ x).value :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq ▸ hja, hjeq ▸ hjv⟩
          simpa only [ArrBefore, LexLt, hieq, hjeq] using firstArr_before θ hQ hjQ hne
    have hres := secretaryPolicy_alloc_eq_some hout'
    rwa [← hieq, ← ht_eq] at hres

/-- `Auction 3` is online-causal: allocations at period `t` depend only on bids arrived by `t`. -/
theorem secretaryPolicy_isCausal (k : ℕ) : (secretaryPolicy (ι := ι) (T := T) k).IsCausal :=
  fun _ _ _ hagree _ =>
    ⟨secretaryPolicy_alloc_of_agree hagree,
      secretaryPolicy_alloc_of_agree fun j hj => (hagree j hj.symm).symm⟩

/-- `Auction 3` has no positive transfers (`0 ≤ payment`). -/
theorem secretaryMechanism_isNPT (k : ℕ) : (secretaryMechanism (ι := ι) (T := T) k).IsNPT := by
  intro i θ
  simp only [secretaryMechanism]
  cases ho : auction3Outcome k θ with
  | none => exact le_rfl
  | some val =>
    rcases val with ⟨w, t, pay⟩
    dsimp only
    split_ifs with hi
    · obtain ⟨_, _, hcase⟩ := auction3Outcome_eq_some_cases ho
      rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact maxOtherVal_nonneg _ _ _
      · exact (θ _).value_nonneg
    · exact le_rfl

/-- `Auction 3` charges unallocated agents `0`. -/
theorem secretaryMechanism_isLoserZero (k : ℕ) :
    (secretaryMechanism (ι := ι) (T := T) k).IsLoserZero := by
  intro i θ hnone
  simp only [secretaryMechanism, secretaryPolicy] at hnone ⊢
  cases ho : auction3Outcome k θ with
  | none => rfl
  | some val =>
    rcases val with ⟨w, t, pay⟩
    simp only [ho] at hnone ⊢
    by_cases hi : i = w <;> simp [hi] at hnone ⊢

/-- `Auction 3` is ex-post individually rational. -/
theorem secretaryMechanism_isIR (k : ℕ) : (secretaryMechanism (ι := ι) (T := T) k).IsIR := by
  intro i θ
  simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy]
  cases ho : auction3Outcome k θ with
  | none => simp
  | some val =>
    rcases val with ⟨w, t, pay⟩
    dsimp only
    split_ifs with hi
    · subst hi
      obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
      rcases hcase with ⟨rfl, rfl, hpres, rfl⟩ | ⟨_, hQ, rfl, rfl, rfl⟩
      · rw [AgentType.realizedValue_some_of_inWindow
          ⟨(Finset.mem_filter.mp (topVal_mem θ (arrivedBy_nonempty_of_transition hk htr))).2,
            hpres⟩]
        linarith [maxOtherVal_le_topVal θ (arrivedBy_nonempty_of_transition hk htr)]
      · rw [AgentType.realizedValue_some_of_inWindow ⟨le_rfl, (θ _).arrival_le_departure⟩]
        linarith [(Finset.mem_filter.mp (firstArr_mem θ hQ)).2.2]
    · simp

/-- Updating agent `i`'s arrival to an earlier (or equal) time moves the transition period weakly
earlier. -/
private theorem transition_le_of_arrival_le {k : ℕ} {θ : ι → AgentType (Fin T)} {i : ι}
    {θ_new : AgentType (Fin T)} (ha : θ_new.arrival ≤ (θ i).arrival)
    (htr : (transitionSet k θ).Nonempty) :
    ∃ htr' : (transitionSet k (Function.update θ i θ_new)).Nonempty,
      (transitionSet k (Function.update θ i θ_new)).min' htr' ≤ (transitionSet k θ).min' htr := by
  classical
  set τ := (transitionSet k θ).min' htr
  have hsub : arrivedBy θ τ ⊆ arrivedBy (Function.update θ i θ_new) τ := by
    intro j hj
    have hja := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simpa only [Function.update_self] using ha.trans hja
    · simpa only [Function.update_of_ne hne] using hja
  have hmem : τ ∈ transitionSet k (Function.update θ i θ_new) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp (Finset.min'_mem _ htr)).2).trans (Finset.card_le_card hsub)⟩
  exact ⟨⟨τ, hmem⟩, Finset.min'_le _ τ hmem⟩

/-- When `θ_new.arrival ≤ τ_old`, the new transition period cannot occur strictly before
`θ_new.arrival`. -/
private theorem arrival_le_transition_of_le {k : ℕ} {θ : ι → AgentType (Fin T)} {i : ι}
    {θ_new : AgentType (Fin T)}
    (htr : (transitionSet k θ).Nonempty)
    (hnew_le : θ_new.arrival ≤ (transitionSet k θ).min' htr)
    (htr' : (transitionSet k (Function.update θ i θ_new)).Nonempty) :
    θ_new.arrival ≤ (transitionSet k (Function.update θ i θ_new)).min' htr' := by
  classical
  by_contra hlt
  push Not at hlt
  set τ' := (transitionSet k (Function.update θ i θ_new)).min' htr'
  have hsub : arrivedBy (Function.update θ i θ_new) τ' ⊆ arrivedBy θ τ' := by
    intro j hj
    have hja := (Finset.mem_filter.mp hj).2
    rcases eq_or_ne j i with rfl | hne
    · simp only [Function.update_self] at hja
      exact absurd hja (not_le_of_gt hlt)
    · simp only [Function.update_of_ne hne] at hja
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja⟩
  have hmem : τ' ∈ transitionSet k θ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp (Finset.min'_mem _ htr')).2).trans (Finset.card_le_card hsub)⟩
  have hle : (transitionSet k θ).min' htr ≤ τ' := Finset.min'_le _ τ' hmem
  exact not_le_of_gt (hle.trans_lt hlt) hnew_le

/-- **Theorem 16.21** of [Parkes2007] (p. 426): for every cutoff `k`, `Auction 3` is strongly
truthful under *no early-arrival* and *arbitrary departure* misreports (`IsDSICNoEarlyArrival`). -/
theorem secretaryMechanism_isDSICNoEarlyArrival (k : ℕ) :
    (secretaryMechanism (ι := ι) (T := T) k).IsDSICNoEarlyArrival := by
  classical
  intro i θ θ_true ha
  set θ_t := Function.update θ i θ_true
  have hir_true : 0 ≤ (secretaryMechanism k).utility i θ_true θ_t := by
    simpa only [θ_t, Function.update_self] using secretaryMechanism_isIR (ι := ι) (T := T) k i θ_t
  have hwin_at_trans : ∀ (hk : 1 ≤ k) (htr : (transitionSet k θ).Nonempty) (pay_rep : ℝ),
      θ_true.arrival ≤ (transitionSet k θ).min' htr →
      (transitionSet k θ).min' htr ≤ θ_true.departure →
      (∀ j ∈ arrivedBy θ ((transitionSet k θ).min' htr), j ≠ i → (θ j).value ≤ pay_rep) →
      0 ≤ pay_rep → θ_true.value - pay_rep ≤ (secretaryMechanism k).utility i θ_true θ_t := by
    intro hk htr pay_rep ha_le_τ hτ_le_d hbound hpay_nonneg
    obtain ⟨htr', hτ'_le⟩ := transition_le_of_arrival_le (k := k) (θ := θ) (i := i) ha htr
    set τ' := (transitionSet k θ_t).min' htr'
    have hq_le : maxOtherVal θ_t (arrivedBy θ_t τ') i ≤ pay_rep :=
      (maxOtherVal_le_iff hpay_nonneg).mpr fun j hj hne => by
        simpa only [θ_t, Function.update_of_ne hne] using hbound j (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa only [θ_t, Function.update_of_ne hne] using
            (Finset.mem_filter.mp hj).2.trans hτ'_le⟩) hne
    rcases le_or_gt θ_true.value (maxOtherVal θ_t (arrivedBy θ_t τ') i) with _ | hv_gt
    · linarith
    · have ha_le_τ' := arrival_le_transition_of_le htr ha_le_τ htr'
      have htop' : topVal θ_t (arrivedBy_nonempty_of_transition hk htr') = i :=
        topVal_eq_of_beats θ_t _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [θ_t, Function.update_self]⟩) fun j hj hne => Or.inl
            (by simpa only [θ_t, Function.update_self] using
              (value_le_maxOtherVal hj hne).trans_lt hv_gt)
      have hout' := auction3Outcome_eq_some_transition hk htr' rfl
        (arrivedBy_nonempty_of_transition hk htr') htop'
        (by simpa only [θ_t, Function.update_self] using hτ'_le.trans hτ_le_d)
      rw [Mechanism.utility, show (secretaryMechanism k).policy = secretaryPolicy k from rfl,
        secretaryPolicy_alloc_eq_some hout', secretaryMechanism_payment_eq hout',
        AgentType.realizedValue_some_of_inWindow ⟨ha_le_τ', hτ'_le.trans hτ_le_d⟩]
      linarith
  cases ho : auction3Outcome k θ with
  | none =>
    simpa only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho,
      AgentType.realizedValue_none, sub_self] using hir_true
  | some val =>
    rcases val with ⟨w, t_rep, pay_rep⟩
    by_cases hiw : i = w
    swap
    · simpa only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho, hiw, ↓reduceIte,
        AgentType.realizedValue_none, sub_self] using hir_true
    subst hiw
    by_cases hin : θ_true.InWindow t_rep
    swap
    · have hpay_nonneg : 0 ≤ pay_rep := by
        simpa only [secretaryMechanism, ho, ↓reduceIte] using secretaryMechanism_isNPT k i θ
      conv_lhs =>
        simp only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho, ↓reduceIte,
          AgentType.realizedValue_some_of_not_inWindow hin, zero_sub]
      linarith
    suffices hgoal : θ_true.value - pay_rep ≤ (secretaryMechanism k).utility i θ_true θ_t by
      simpa only [Mechanism.utility, secretaryMechanism, secretaryPolicy, ho, ↓reduceIte,
        AgentType.realizedValue_some_of_inWindow hin] using hgoal
    obtain ⟨hk, htr, hcase⟩ := auction3Outcome_eq_some_cases ho
    set τ := (transitionSet k θ).min' htr
    set hS := arrivedBy_nonempty_of_transition hk htr
    set wStar := topVal θ hS
    rcases hcase with ⟨rfl, rfl, _, rfl⟩ | ⟨habs, hQ, rfl, ht_eq, rfl⟩
    · exact hwin_at_trans hk htr _ (ha.trans (Finset.mem_filter.mp (topVal_mem θ hS)).2) hin.2
        (fun _ hj hne => value_le_maxOtherVal hj hne) (maxOtherVal_nonneg _ _ _)
    · have hτ_lt_a : τ < (θ (firstArr θ hQ)).arrival :=
        (Finset.mem_filter.mp (firstArr_mem θ hQ)).2.1
      rcases le_or_gt θ_true.arrival τ with ha_le_τ | hτ_lt_true
      · exact hwin_at_trans hk htr _ ha_le_τ (hτ_lt_a.le.trans (ht_eq ▸ hin.2))
          (fun _ hj _ => value_le_topVal θ hS hj) (θ wStar).value_nonneg
      · rcases lt_or_ge θ_true.value (θ wStar).value with _ | hv_ge
        · linarith
        · have hagree : ∀ j, (θ j).arrival ≤ τ ∨ (θ_t j).arrival ≤ τ → θ j = θ_t j :=
            fun j hj => by
              rcases eq_or_ne j (firstArr θ hQ) with rfl | hne
              · exact absurd (hj.elim (not_le_of_gt hτ_lt_a)
                  (by simpa only [θ_t, Function.update_self] using not_le_of_gt hτ_lt_true)) id
              · simp [θ_t, Function.update_of_ne hne]
          have hout' := auction3Outcome_accepting_of_agree hk htr habs hagree (w := firstArr θ hQ)
            (by simpa only [θ_t, Function.update_self] using hτ_lt_true)
            (by simpa only [θ_t, Function.update_self] using hv_ge) fun j hja hjv hne => by
              have hjQ : j ∈ Finset.univ.filter fun x =>
                  τ < (θ x).arrival ∧ (θ wStar).value ≤ (θ x).value :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa only [θ_t, Function.update_of_ne hne] using And.intro hja hjv⟩
              simp only [ArrBefore, LexLt, θ_t, Function.update_self, Function.update_of_ne hne]
              rcases firstArr_before θ hQ hjQ hne with hlt | ⟨heq, hji⟩
              · exact Or.inl (lt_of_le_of_lt ha hlt)
              · exact ha.lt_or_eq.elim
                  (fun hlt => Or.inl (by
                    dsimp only at heq
                    rwa [← heq]))
                  fun heqa => Or.inr ⟨heqa.trans heq, hji⟩
          rw [Mechanism.utility, show (secretaryMechanism k).policy = secretaryPolicy k from rfl,
            secretaryPolicy_alloc_eq_some hout', secretaryMechanism_payment_eq hout']
          simp only [θ_t, Function.update_self,
            AgentType.realizedValue_some_of_inWindow ⟨le_rfl, θ_true.arrival_le_departure⟩, le_rfl]

/-- `Auction 3` is online-monotone (`Policy.IsMonotone`). -/
theorem secretaryPolicy_isMonotone (k : ℕ) : (secretaryPolicy (ι := ι) (T := T) k).IsMonotone :=
  ((secretaryMechanism_isDSICNoEarlyArrival (ι := ι) (T := T) k).isDSIC).isMonotone
    (secretaryMechanism_isIR k) (secretaryMechanism_isLoserZero k)

/-- The payment rule of `Auction 3` coincides identically with online critical-value payments
(`Policy.criticalPayment`) on every profile. -/
theorem secretaryMechanism_payment_eq_criticalPayment (k : ℕ) (θ : ι → AgentType (Fin T)) (i : ι) :
    (secretaryMechanism k).payment θ i = (secretaryPolicy k).criticalPayment θ i :=
  ((secretaryMechanism_isDSICNoEarlyArrival (ι := ι) (T := T) k).isDSIC).payment_eq_criticalPayment
    (secretaryMechanism_isIR k) (secretaryMechanism_isNPT k)
    (secretaryMechanism_isLoserZero k) θ i

end Auction3

/-! ### Random-Ordering Competitive Analysis (Theorem 16.23 & Binomial Bounds) -/

section RandomOrdering

/-- Random-ordering agent profile ([Parkes2007], §16.3.3, p. 425): matches `N` arrival–departure
windows `(a i, d i)` with `N` values `v` via permutation `σ : Equiv.Perm (Fin N)`. -/
@[expose] def randomOrderProfile {N T : ℕ} (a d : Fin N → Fin T) (had : ∀ i, a i ≤ d i)
    (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N)) :
    Fin N → AgentType (Fin T) :=
  fun i => ⟨a i, d i, v (σ i), had i, hv (σ i)⟩

/-- Expected welfare of `Auction 3` with cutoff `k` under uniformly random value-to-window matching
`σ : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def expectedWelfare {N T : ℕ} (k : ℕ) (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N),
      welfare (randomOrderProfile a d had v hv σ)
        ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ))) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Expected revenue of `Auction 3` with cutoff `k` under uniformly random value-to-window matching
`σ : Equiv.Perm (Fin N)`. -/
@[expose] noncomputable def expectedRevenue {N T : ℕ} (k : ℕ) (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N),
      revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ)) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Expected welfare of the `Binomial(N, 1/2)` sample-split variant of `Auction 3`
(inspired by [HajiaghayiKleinbergParkes2004]; locator not verified against primary PDF): draws
learning cutoff `K ~ Binomial(N, 1/2)` independently of bids and runs `secretaryMechanism K`. -/
@[expose] noncomputable def binomialExpectedWelfare {N T : ℕ} (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedWelfare k a d had v hv

/-- Expected revenue of the `Binomial(N, 1/2)` sample-split variant of `Auction 3`
(inspired by [HajiaghayiKleinbergParkes2004]; locator not verified against primary PDF). -/
@[expose] noncomputable def binomialExpectedRevenue {N T : ℕ} (a d : Fin N → Fin T)
    (had : ∀ i, a i ≤ d i) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedRevenue k a d had v hv

/-- Learning-phase prefix `{j : Fin N | j.val < k}` and its cardinality/partition laws. -/
private abbrev prefixFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => j.val < k

private theorem card_prefixFinset {N k : ℕ} (hkN : k ≤ N) :
    (prefixFinset N k).card = k :=
  Fin.card_filter_val_lt.trans (min_eq_right hkN)

private theorem card_present_add_departed {N T k : ℕ} (hkN : k ≤ N)
    (d : Fin N → Fin T) (τ : Fin T) :
    ((prefixFinset N k).filter fun j => τ ≤ d j).card +
      ((prefixFinset N k).filter fun j => ¬ τ ≤ d j).card = k := by
  classical
  rw [Finset.card_filter_add_card_filter_not, card_prefixFinset hkN]

/-- For strictly increasing arrival times `a` and `1 ≤ k ≤ N`, the transition period is `a (k - 1)`
and the learning set `arrivedBy` is `{j | j.val < k}`. -/
private theorem transition_of_strictMono {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N)) :
    let θ := randomOrderProfile a d had v hv σ
    let kIdx : Fin N := ⟨k - 1, by omega⟩
    ∃ htr : (transitionSet k θ).Nonempty,
      (transitionSet k θ).min' htr = a kIdx ∧
      arrivedBy θ (a kIdx) = prefixFinset N k := by
  classical
  intro θ kIdx
  have hS_eq : arrivedBy θ (a kIdx) = prefixFinset N k := by
    ext j
    simp only [arrivedBy, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, θ,
      randomOrderProfile, ha.le_iff_le, Fin.le_def, kIdx]
    omega
  have hS_card : (arrivedBy θ (a kIdx)).card = k := hS_eq ▸ card_prefixFinset hkN
  have hmem : a kIdx ∈ transitionSet k θ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card.ge⟩
  refine ⟨⟨a kIdx, hmem⟩, le_antisymm (Finset.min'_le _ _ hmem) ?_, hS_eq⟩
  by_contra hlt
  push Not at hlt
  set τ := (transitionSet k θ).min' ⟨a kIdx, hmem⟩
  have hsub : arrivedBy θ τ ⊆ prefixFinset N (k - 1) := by
    intro j hj
    have hja : a j ≤ τ := (Finset.mem_filter.mp hj).2
    have hjl : j < kIdx := ha.lt_iff_lt.mp (hja.trans_lt hlt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩
  have hcard_lt : (arrivedBy θ τ).card ≤ k - 1 :=
    (Finset.card_le_card hsub).trans (card_prefixFinset (by omega)).le
  have hge : k ≤ (arrivedBy θ τ).card := (Finset.mem_filter.mp (Finset.min'_mem _ ⟨a kIdx, hmem⟩)).2
  omega

/-- In a random-order profile, a member of the learning set holding the best value position under
`σ` is that set's top bidder. -/
private theorem topVal_randomOrderProfile {N T : ℕ} {a d : Fin N → Fin T} {had : ∀ i, a i ≤ d i}
    {v : Fin N → ℝ} (hv_mono : StrictMono v) {hv : ∀ j, 0 ≤ v j} {σ : Equiv.Perm (Fin N)}
    {t : Fin T} {w : Fin N} (hS : (arrivedBy (randomOrderProfile a d had v hv σ) t).Nonempty)
    (hw : w ∈ arrivedBy (randomOrderProfile a d had v hv σ) t)
    (hmax : ∀ j ∈ arrivedBy (randomOrderProfile a d had v hv σ) t, σ j ≤ σ w) :
    topVal (randomOrderProfile a d had v hv σ) hS = w :=
  topVal_eq_of_beats _ hS hw fun j hj hne =>
    Or.inl (hv_mono (lt_of_le_of_ne (hmax j hj) fun he => hne (σ.injective he)))

/-- Number of permutations mapping a fixed domain element into a subset `P` of `Fin N` is
`P.card * (N - 1)!`, via `Equiv.Perm.card_filter_forall_eq_of_injOn`. -/
private theorem card_perm_symm_mem {N : ℕ} (x : Fin N) (P : Finset (Fin N)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x ∈ P).card =
      P.card * Nat.factorial (N - 1) := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := Equiv.Perm.card_filter_forall_eq_of_injOn ({p} : Finset (Fin N)) (fun _ => x)
    (by simp [Set.InjOn])
  rw [Fintype.card_fin, Finset.card_singleton] at h
  rw [← h]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq,
    Equiv.symm_apply_eq]
  exact eq_comm

/-- Number of permutations mapping distinct `x₁ ≠ x₂` into disjoint sets `A` and `B` is
`A.card * B.card * (N - 2)!`, via `Equiv.Perm.card_filter_forall_eq_of_injOn`. -/
private theorem card_perm_symm_pair {N : ℕ} {x₁ x₂ : Fin N} (hx : x₁ ≠ x₂)
    (A B : Finset (Fin N)) (hdisj : Disjoint A B) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm x₁ ∈ A ∧ σ.symm x₂ ∈ B).card =
      A.card * B.card * Nat.factorial (N - 2) := by
  classical
  calc _ = ∑ p ∈ A ×ˢ B,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => (σ.symm x₁, σ.symm x₂) = p).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        simp only [Finset.mem_product]
    _ = ∑ _p ∈ A ×ˢ B, Nat.factorial (N - 2) := Finset.sum_congr rfl fun ⟨a, b⟩ hp => ?_
    _ = _ := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  let f : Fin N → Fin N := fun u => if u = a then x₁ else x₂
  have h := Equiv.Perm.card_filter_forall_eq_of_injOn {a, b} f
    (by simp [f, hab.symm, hx])
  rw [Fintype.card_fin, Finset.card_pair hab] at h
  rw [← h]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, f, ↓reduceIte, hab.symm, Equiv.symm_apply_eq]
  exact and_congr eq_comm eq_comm

/-- Characterization of `Secretary.Wins (cutoffRule (k + 1)) σ`: the global maximum lands at index
`i* ≥ k` and every earlier post-cutoff index `k ≤ j < i*` is strictly dominated by some prefix
index `l < k`. -/
private theorem wins_cutoffRule_succ_iff {N k : ℕ} (σ : Equiv.Perm (Fin N)) :
    Wins (cutoffRule (k + 1)) σ ↔
      ∃ i : Fin N, k ≤ i.val ∧ (∀ j : Fin N, σ j ≤ σ i) ∧
        ∀ j : Fin N, k ≤ j.val → j < i → ∃ l : Fin N, l.val < k ∧ σ j < σ l := by
  have hstop : ∀ (xs : List ℕ) (past : List ℕ) (m : ℕ),
      stopIndex (cutoffRule (k + 1)) past xs = some m ↔
        ∃ hm : m < xs.length,
          k ≤ past.length + m ∧ xs[m] = 0 ∧
          ∀ j : ℕ, (hj : j < m) → ¬ (k ≤ past.length + j ∧ xs[j]'(hj.trans hm) = 0) := by
    intro xs
    induction xs with
    | nil =>
      intro past m
      simp [stopIndex]
    | cons x rest ih =>
      intro past m
      simp only [stopIndex, cutoffRule, List.length_cons, List.head?_cons, Option.some.injEq]
      by_cases hnow : k + 1 ≤ past.length + 1 ∧ x = 0
      · simp only [hnow, and_self, decide_true, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Nat.zero_lt_succ _, by omega, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        · rintro ⟨_, _, _, hprev⟩
          by_contra hm0
          exact hprev 0 (Nat.pos_of_ne_zero (Ne.symm hm0)) ⟨by omega, rfl⟩
      · simp only [hnow, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases m with
        | zero =>
          simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff]
          rintro ⟨_, hk0, hx0, _⟩
          exact hnow ⟨by omega, hx0⟩
        | succ m' =>
          simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right, ih, List.length_cons,
            List.getElem_cons_succ, Nat.succ_lt_succ_iff]
          exact ⟨fun ⟨hm', hkm', hxm', hprev⟩ => ⟨hm', by omega, hxm', fun j hj => by
            cases j with
            | zero => exact fun h => hnow ⟨by omega, h.2⟩
            | succ j' => simpa only [show past.length + (j' + 1) = past.length + 1 + j' by omega,
                List.getElem_cons_succ] using hprev j' (Nat.lt_of_succ_lt_succ hj)⟩,
            fun ⟨hm', hkm', hxm', hprev⟩ => ⟨hm', by omega, hxm', fun j hj => by
              simpa only [show past.length + 1 + j = past.length + (j + 1) by omega,
                List.getElem_cons_succ] using hprev (j + 1) (Nat.succ_lt_succ hj)⟩⟩
  simp only [Wins, hstop, List.length_nil, zero_add, relRanks, List.length_ofFn,
    List.getElem_ofFn]
  constructor
  · rintro ⟨i, ⟨_, hki, hri0, hprev⟩, hmax⟩
    refine ⟨i, hki, hmax, fun j hkj hji => ?_⟩
    have hrj : relRank σ j ≠ 0 := fun h0 => hprev j.val hji ⟨hkj, h0⟩
    have hex : ∃ l : Fin N, l < j ∧ σ j < σ l := by
      by_contra hnone
      push Not at hnone
      exact hrj ((relRank_eq_zero_iff σ j).mpr fun l hl =>
        lt_of_le_of_ne (hnone l hl) fun he => hl.ne (σ.injective he))
    have hlt_ne : (Finset.univ.filter fun l : Fin N => l < j).Nonempty :=
      let ⟨l, hl, _⟩ := hex; ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image _ (fun x => σ x) hlt_ne
    have hlj : l < j := (Finset.mem_filter.mp hl_mem).2
    have hσjl : σ j < σ l := by
      obtain ⟨l₀, hl₀j, hσl₀⟩ := hex
      exact hσl₀.trans_le (hl_max l₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀j⟩))
    have hlk : l.val < k := by
      by_contra hkl
      push Not at hkl
      have hrl0 : relRank σ l = 0 := (relRank_eq_zero_iff σ l).mpr fun x hx =>
        lt_of_le_of_ne (hl_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans hlj⟩))
          fun he => hx.ne (σ.injective he)
      exact hprev l.val (hlj.trans hji) ⟨hkl, hrl0⟩
    exact ⟨l, hlk, hσjl⟩
  · rintro ⟨i, hki, hmax, hdom⟩
    refine ⟨i, ⟨i.isLt, hki, (relRank_eq_zero_iff σ i).mpr fun j hj =>
        lt_of_le_of_ne (hmax j) fun he => hj.ne (σ.injective he), fun j hji ⟨hkj, hrj0⟩ => ?_⟩,
      hmax⟩
    have hjN : j < N := hji.trans i.isLt
    obtain ⟨l, hlk, hσjl⟩ := hdom ⟨j, hjN⟩ hkj hji
    have hlj : l < ⟨j, hjN⟩ := Fin.mk_lt_mk.mpr (hlk.trans_le hkj)
    exact not_lt_of_ge ((relRank_eq_zero_iff σ ⟨j, hjN⟩).mp hrj0 l hlj).le hσjl

/-- Rearranging the learning phase, i.e. precomposing the arrival order with a permutation that
fixes every position `≥ k`, does not change whether `cutoffRule (k + 1)` wins. -/
private theorem wins_cutoffRule_mul_of_fix {N k : ℕ} {π : Equiv.Perm (Fin N)}
    (hπ : ∀ j : Fin N, k ≤ j.val → π j = j) (σ : Equiv.Perm (Fin N)) :
    Wins (cutoffRule (k + 1)) (σ * π) ↔ Wins (cutoffRule (k + 1)) σ := by
  have key : ∀ {π : Equiv.Perm (Fin N)}, (∀ j : Fin N, k ≤ j.val → π j = j) →
      ∀ σ, Wins (cutoffRule (k + 1)) σ → Wins (cutoffRule (k + 1)) (σ * π) := by
    intro π hπ σ h
    obtain ⟨i, hki, hmax, hdom⟩ := (wins_cutoffRule_succ_iff σ).mp h
    refine (wins_cutoffRule_succ_iff _).mpr ⟨i, hki, fun j => ?_, fun j hkj hji => ?_⟩
    · simpa only [Equiv.Perm.mul_apply, hπ i hki] using hmax (π j)
    · obtain ⟨l, hlk, hlt⟩ := hdom j hkj hji
      refine ⟨π.symm l, ?_, by simpa only [Equiv.Perm.mul_apply, hπ j hkj,
        Equiv.apply_symm_apply] using hlt⟩
      by_contra hl
      have := hπ _ (not_lt.mp hl)
      rw [Equiv.apply_symm_apply] at this
      exact hl (this ▸ hlk)
  refine ⟨fun h => ?_, key hπ σ⟩
  simpa only [mul_inv_cancel_right] using
    key (fun j hj => Equiv.Perm.inv_eq_iff_eq.mpr (hπ j hj).symm) _ h

open Classical in
/-- The arrival orders on which `cutoffRule (k + 1)` hires the best candidate number
`N! * cutoffValue N k`. -/
private theorem card_wins_cutoffRule_succ (N k : ℕ) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => Wins (cutoffRule (k + 1)) σ).card : ℝ) =
      N.factorial * cutoffValue N k := by
  have h := successProb_cutoffRule_succ k N
  rw [successProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Fintype.card_perm, Fintype.card_fin] at h
  rw [← h, mul_div_cancel₀ _ (by positivity)]
  rfl

/-- Averaging over uniformly random arrival orders: if `f ≥ 0` and `f ≥ c` on the event `E`, the
average of `f` is at least `(#E / N!) * c`. -/
private theorem card_div_mul_le_avg {N : ℕ} (E : Finset (Equiv.Perm (Fin N)))
    {f : Equiv.Perm (Fin N) → ℝ} {c : ℝ} (hf : ∀ σ, 0 ≤ f σ) (hE : ∀ σ ∈ E, c ≤ f σ) :
    (E.card : ℝ) / (N.factorial : ℝ) * c ≤
      (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin, div_mul_eq_mul_div]
  gcongr
  classical
  simpa using Finset.card_filter_mul_le_sum Finset.univ (· ∈ E) f (fun σ _ => hf σ)
    fun σ _ => hE σ

/-- Shared transition-phase outcome for `randomOrderProfile` when `wStar` is the best-valued agent
in `prefixFinset N k` and remains present at transition `a (k - 1)`. -/
private theorem randomOrder_transition_outcome {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N))
    {wStar : Fin N} (hwStar : wStar ∈ prefixFinset N k)
    (hmax : ∀ j ∈ prefixFinset N k, σ j ≤ σ wStar)
    (hpres : a ⟨k - 1, by omega⟩ ≤ d wStar) :
    auction3Outcome k (randomOrderProfile a d had v hv σ) =
      some (wStar, a ⟨k - 1, by omega⟩,
        maxOtherVal (randomOrderProfile a d had v hv σ) (prefixFinset N k) wStar) := by
  obtain ⟨htr, hτ_eq, hSeq⟩ := transition_of_strictMono hk1 hkN ha had hv σ
  have hSθ : (arrivedBy (randomOrderProfile a d had v hv σ) (a ⟨k - 1, by omega⟩)).Nonempty :=
    hSeq.symm ▸ ⟨wStar, hwStar⟩
  have htop := topVal_randomOrderProfile hv_mono hSθ (hSeq.symm ▸ hwStar) fun j hj =>
    hmax j (hSeq ▸ hj)
  have hout := auction3Outcome_eq_some_transition hk1 htr hτ_eq hSθ htop hpres
  rwa [hSeq] at hout

/-- Shared accepting-phase outcome for `randomOrderProfile` when the best learning-phase bidder
`wStar` has departed by `a (k - 1)` and some post-cutoff agent beats `wStar`. -/
private theorem randomOrder_accepting_outcome {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) (σ : Equiv.Perm (Fin N))
    {wStar : Fin N} (hwStar : wStar ∈ prefixFinset N k)
    (hmax : ∀ j ∈ prefixFinset N k, σ j ≤ σ wStar)
    (habs : ¬ a ⟨k - 1, by omega⟩ ≤ d wStar)
    {x : Fin N} (hxk : k ≤ x.val) (hxval : σ wStar ≤ σ x) :
    ∃ (hQ : (Finset.univ.filter fun j =>
        a ⟨k - 1, by omega⟩ < (randomOrderProfile a d had v hv σ j).arrival ∧
          (randomOrderProfile a d had v hv σ wStar).value ≤
            (randomOrderProfile a d had v hv σ j).value).Nonempty),
      x ∈ Finset.univ.filter (fun j =>
        a ⟨k - 1, by omega⟩ < (randomOrderProfile a d had v hv σ j).arrival ∧
          (randomOrderProfile a d had v hv σ wStar).value ≤
            (randomOrderProfile a d had v hv σ j).value) ∧
      auction3Outcome k (randomOrderProfile a d had v hv σ) =
        some (firstArr (randomOrderProfile a d had v hv σ) hQ,
          (randomOrderProfile a d had v hv σ
            (firstArr (randomOrderProfile a d had v hv σ) hQ)).arrival, v (σ wStar)) := by
  obtain ⟨htr, hτ_eq, hSeq⟩ := transition_of_strictMono hk1 hkN ha had hv σ
  have hSθ : (arrivedBy (randomOrderProfile a d had v hv σ) (a ⟨k - 1, by omega⟩)).Nonempty :=
    hSeq.symm ▸ ⟨wStar, hwStar⟩
  have htop := topVal_randomOrderProfile hv_mono hSθ (hSeq.symm ▸ hwStar) fun j hj =>
    hmax j (hSeq ▸ hj)
  have hxQ : x ∈ Finset.univ.filter fun j =>
      a ⟨k - 1, by omega⟩ < (randomOrderProfile a d had v hv σ j).arrival ∧
        (randomOrderProfile a d had v hv σ wStar).value ≤
          (randomOrderProfile a d had v hv σ j).value :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ha (Fin.lt_def.mpr (by change k - 1 < _; omega)), hv_mono.monotone hxval⟩
  exact ⟨⟨x, hxQ⟩, hxQ, auction3Outcome_eq_some_accepting hk1 htr hτ_eq hSθ htop habs ⟨x, hxQ⟩ rfl⟩

/-- Exact finite-`N` random-ordering efficiency bound for `Auction 3` with cutoff `1 ≤ k < N`
([Parkes2007], §16.3.3, Theorem 16.23): for any `N` distinct nonnegative values (`StrictMono v`)
and `N` strictly ordered arrival windows, expected welfare is at least
`min (k / N) (cutoffValue N k) * v_max`. -/
theorem expectedWelfare_ge {N T k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    min ((k : ℝ) / N) (cutoffValue N k) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare k a d had v hv := by
  classical
  set top : Fin N := ⟨N - 1, by omega⟩
  have hle_top : ∀ x : Fin N, x ≤ top := fun x => Fin.le_def.mpr (Nat.le_sub_one_of_lt x.isLt)
  set τ : Fin T := a ⟨k - 1, by omega⟩
  set S : Finset (Fin N) := prefixFinset N k
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [card_prefixFinset hkN.le]; omega)
  set P : Finset (Fin N) := S.filter fun j => τ ≤ d j
  set Q : Finset (Fin N) := S.filter fun j => ¬ τ ≤ d j
  let prefMax (σ : Equiv.Perm (Fin N)) : Fin N :=
    (Finset.exists_max_image S (fun x => σ x) hS_ne).choose
  have hpm_spec : ∀ σ, prefMax σ ∈ S ∧ ∀ j ∈ S, σ j ≤ σ (prefMax σ) :=
    fun σ => (Finset.exists_max_image S (fun x => σ x) hS_ne).choose_spec
  let EvW := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => Wins (cutoffRule (k + 1)) σ
  let EvA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm top ∈ P
  let EvB := EvW.filter fun σ => prefMax σ ∈ Q
  have hwins : ∀ σ ∈ EvW, k ≤ (σ.symm top).val ∧ ∀ j : Fin N, k ≤ j.val → j < σ.symm top →
      ∃ l : Fin N, l.val < k ∧ σ j < σ l := fun σ hσ => by
    obtain ⟨i, hki, hmax, hdom⟩ := (wins_cutoffRule_succ_iff σ).mp (Finset.mem_filter.mp hσ).2
    obtain rfl : i = σ.symm top := σ.eq_symm_apply.mpr
      (le_antisymm (hle_top _) (by simpa only [Equiv.apply_symm_apply] using hmax (σ.symm top)))
    exact ⟨hki, hdom⟩
  have hdisj : Disjoint EvA EvB := Finset.disjoint_left.mpr fun σ hA hB => by
    have := (hwins σ (Finset.mem_filter.mp hB).1).1
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2).1).2
    omega
  have hwin_ge : ∀ σ ∈ EvA ∪ EvB, v top ≤ welfare (randomOrderProfile a d had v hv σ)
      ((secretaryPolicy k).alloc (randomOrderProfile a d had v hv σ)) := fun σ hσ => by
    set θ := randomOrderProfile a d had v hv σ
    have hwel : ∀ {t pay}, auction3Outcome k θ = some (σ.symm top, t, pay) →
        v top ≤ welfare θ ((secretaryPolicy k).alloc θ) := fun hout => by
      have ha_eq := secretaryPolicy_alloc_eq_some hout
      have hval : (θ (σ.symm top)).realizedValue ((secretaryPolicy k).alloc θ (σ.symm top)) =
          v top := by
        rw [ha_eq, AgentType.realizedValue_some_of_inWindow
          ((secretaryPolicy k).alloc_in_window θ _ _ ha_eq)]
        simp [θ, randomOrderProfile]
      exact hval ▸
        Finset.single_le_sum (fun j _ => (θ j).realizedValue_nonneg _) (Finset.mem_univ _)
    rcases Finset.mem_union.mp hσ with hA | hB
    · have hiP : σ.symm top ∈ P := (Finset.mem_filter.mp hA).2
      exact hwel (randomOrder_transition_outcome hk1 hkN.le ha had hv_mono hv σ
        (Finset.mem_filter.mp hiP).1 (fun j _ => by
          simpa only [Equiv.apply_symm_apply] using hle_top (σ j)) (Finset.mem_filter.mp hiP).2)
    · obtain ⟨hWins, hpmQ⟩ := Finset.mem_filter.mp hB
      obtain ⟨hki, hdom⟩ := hwins σ hWins
      obtain ⟨hQ_ne, hiQ_mem, hout⟩ := randomOrder_accepting_outcome hk1 hkN.le ha had hv_mono hv σ
        (hpm_spec σ).1 (hpm_spec σ).2 (Finset.mem_filter.mp hpmQ).2 hki
        (by simpa only [Equiv.apply_symm_apply] using hle_top (σ (prefMax σ)))
      have hfa : firstArr θ hQ_ne = σ.symm top := firstArr_eq_of_before θ hQ_ne hiQ_mem
        fun j hj hne => (lt_or_gt_of_ne hne).elim (fun hji => by
          obtain ⟨l, hlk, hσjl⟩ := hdom j (by
            have := ha.lt_iff_lt.mp (Finset.mem_filter.mp hj).2.1
            change k - 1 < j.val at this
            omega) hji
          exact absurd (hv_mono (hσjl.trans_le ((hpm_spec σ).2 l
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk⟩))))
            (not_lt_of_ge (Finset.mem_filter.mp hj).2.2)) fun hij => Or.inl (ha hij)
      exact hwel (hfa ▸ hout)
  have hcardB : k * EvB.card = Q.card * EvW.card := by
    have hF : ∀ q ∈ S, k * (EvW.filter fun σ => prefMax σ = q).card = EvW.card := fun q hq => by
      have hswap : ∀ q' ∈ S, (EvW.filter fun σ => prefMax σ = q').card =
          (EvW.filter fun σ => prefMax σ = q).card := fun q' hq' => by
        refine Finset.card_equiv (Equiv.mulRight (Equiv.swap q' q)) fun σ => ?_
        have hS : ∀ j ∈ S, Equiv.swap q' q j ∈ S := fun j hj => by
          rw [Equiv.swap_apply_def]; split_ifs <;> assumption
        have hfix : ∀ j : Fin N, k ≤ j.val → Equiv.swap q' q j = j := fun j hj => by
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · rintro rfl
            have := (Finset.mem_filter.mp hq').2
            omega
          · rintro rfl
            have := (Finset.mem_filter.mp hq).2
            omega
        have hpm : prefMax (σ * Equiv.swap q' q) = Equiv.swap q' q (prefMax σ) :=
          (σ * Equiv.swap q' q).injective (le_antisymm
            (by simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] using
              (hpm_spec σ).2 _ (hS _ (hpm_spec (σ * Equiv.swap q' q)).1))
            ((hpm_spec (σ * Equiv.swap q' q)).2 _ (hS _ (hpm_spec σ).1)))
        simp only [EvW, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight, hpm,
          wins_cutoffRule_mul_of_fix hfix, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      calc k * (EvW.filter fun σ => prefMax σ = q).card
          = ∑ q' ∈ S, (EvW.filter fun σ => prefMax σ = q').card := by
            rw [Finset.sum_congr rfl hswap, Finset.sum_const, card_prefixFinset hkN.le, smul_eq_mul]
        _ = EvW.card := by
            rw [Finset.sum_card_fiberwise_eq_card_filter,
              Finset.filter_true_of_mem fun σ _ => (hpm_spec σ).1]
    dsimp only [EvB]
    rw [← Finset.sum_card_fiberwise_eq_card_filter, Finset.mul_sum,
      Finset.sum_congr rfl fun q hq => hF q (Finset.mem_filter.mp hq).1, Finset.sum_const,
      smul_eq_mul]
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hPQ : (P.card : ℝ) + Q.card = k := by exact_mod_cast card_present_add_departed hkN.le d τ
  have hA : (EvA.card : ℝ) / N.factorial = P.card / N := by
    have hcardA : (EvA.card : ℝ) = P.card * (N - 1).factorial := by
      exact_mod_cast card_perm_symm_mem top P
    have hfac : (N.factorial : ℝ) = N * (N - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    rw [hcardA, hfac]
    field_simp
  have hB : (EvB.card : ℝ) / N.factorial = Q.card / k * cutoffValue N k := by
    have hkB : (k : ℝ) * EvB.card = Q.card * (N.factorial * cutoffValue N k) := by
      rw [← card_wins_cutoffRule_succ]
      exact_mod_cast hcardB
    field_simp
    linarith
  set m := min ((k : ℝ) / N) (cutoffValue N k)
  calc m * v top
      = (P.card / k * m + Q.card / k * m) * v top := by
        rw [← add_mul, ← add_div, hPQ, div_self hk.ne', one_mul]
    _ ≤ (P.card / k * (k / N) + Q.card / k * cutoffValue N k) * v top := by
        refine mul_le_mul_of_nonneg_right ?_ (hv _)
        gcongr
        exacts [min_le_left _ _, min_le_right _ _]
    _ = ((EvA ∪ EvB).card : ℝ) / N.factorial * v top := by
        rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div, hA, hB]
        field_simp
    _ ≤ expectedWelfare k a d had v hv :=
        card_div_mul_le_avg _ (fun σ => welfare_nonneg _ _) hwin_ge

/-- Piecewise lower-bound coefficient for expected VCG revenue of `Auction 3` with cutoff `k`. -/
private noncomputable def piecewiseRevenueCoeff (N k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k < N then
    (min ((k * (k - 1) : ℕ) : ℝ) (((k - 1) * (N - k + 1) : ℕ) : ℝ)) /
      ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
  else 1 / (N : ℝ)

private theorem piecewiseRevenueCoeff_nonneg (N k : ℕ) : 0 ≤ piecewiseRevenueCoeff N k := by
  unfold piecewiseRevenueCoeff
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  · positivity

/-- Piecewise finite-`N` random-ordering VCG revenue bound for `Auction 3` with `1 ≤ k ≤ N`
and `N ≥ 2`. -/
private theorem expectedRevenue_ge_piecewise {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    piecewiseRevenueCoeff N k * v ⟨N - 2, by omega⟩ ≤ expectedRevenue k a d had v hv := by
  classical
  set i1 : Fin N := ⟨N - 1, by omega⟩
  set i2 : Fin N := ⟨N - 2, by omega⟩
  have hi12 : i1 ≠ i2 := Fin.ne_of_val_ne (by dsimp [i1, i2]; omega)
  have hle_i1 : ∀ x : Fin N, x ≤ i1 := fun x => Fin.le_def.mpr (Nat.le_sub_one_of_lt x.isLt)
  have hle_i2 : ∀ x : Fin N, x ≠ i1 → x ≤ i2 := fun x hx => Fin.le_def.mpr (by
    have := x.isLt
    have : x.val ≠ N - 1 := fun h => hx (Fin.ext h)
    dsimp only [i2]
    omega)
  set τ : Fin T := a ⟨k - 1, by omega⟩
  set S : Finset (Fin N) := prefixFinset N k
  set P : Finset (Fin N) := S.filter fun j => τ ≤ d j
  set Q : Finset (Fin N) := S.filter fun j => ¬ τ ≤ d j
  have hSc_card : Sᶜ.card = N - k := by
    rw [Finset.card_compl, Fintype.card_fin, card_prefixFinset hkN]
  let EvA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm i1 ∈ P ∧ σ.symm i2 ∈ S
  let EvB := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm i1 ∈ Sᶜ ∧ σ.symm i2 ∈ Q
  have hdisjAB : Disjoint EvA EvB := Finset.disjoint_left.mpr fun σ hA hB =>
    Finset.mem_compl.mp (Finset.mem_filter.mp hB).2.1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2.1).1
  have hrev_ge : ∀ σ ∈ EvA ∪ EvB,
      v i2 ≤ revenue (secretaryMechanism k) (randomOrderProfile a d had v hv σ) := fun σ hσ => by
    set θ := randomOrderProfile a d had v hv σ
    rcases Finset.mem_union.mp hσ with hA | hB
    · obtain ⟨h1P, h2S⟩ := (Finset.mem_filter.mp hA).2
      have hout := randomOrder_transition_outcome hk1 hkN ha had hv_mono hv σ
        (Finset.mem_filter.mp h1P).1
        (fun j _ => by simpa only [Equiv.apply_symm_apply] using hle_i1 (σ j))
        (Finset.mem_filter.mp h1P).2
      have hq_ge : v i2 ≤ maxOtherVal θ S (σ.symm i1) := by
        simpa only [θ, randomOrderProfile, Equiv.apply_symm_apply] using
          value_le_maxOtherVal (θ := θ) h2S fun h => hi12 (σ.symm.injective h).symm
      exact (hq_ge.trans_eq (secretaryMechanism_payment_eq hout).symm).trans
        (Finset.single_le_sum (fun j _ => secretaryMechanism_isNPT k j θ) (Finset.mem_univ _))
    · obtain ⟨h1Sc, h2Q⟩ := (Finset.mem_filter.mp hB).2
      have hmax2 : ∀ j ∈ S, σ j ≤ σ (σ.symm i2) := fun j hj => by
        rw [Equiv.apply_symm_apply]
        exact hle_i2 _ fun he => Finset.mem_compl.mp h1Sc (σ.eq_symm_apply.mpr he ▸ hj)
      obtain ⟨hQ_ne, _, hout⟩ := randomOrder_accepting_outcome hk1 hkN ha had hv_mono hv σ
        (Finset.mem_filter.mp h2Q).1 hmax2 (Finset.mem_filter.mp h2Q).2
        (by simpa [S] using h1Sc) (by simpa only [Equiv.apply_symm_apply] using hle_i1 i2)
      have hpay : (secretaryMechanism k).payment θ (firstArr θ hQ_ne) = v i2 := by
        rw [secretaryMechanism_payment_eq hout]
        simp
      exact hpay ▸ Finset.single_le_sum (fun j _ => secretaryMechanism_isNPT k j θ)
        (Finset.mem_univ _)
  have hcardA : EvA.card = P.card * (k - 1) * Nat.factorial (N - 2) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun σ : Equiv.Perm (Fin N) => σ.symm i1 ∈ P) fun σ => σ.symm i2 ∈ S
    have hPSc : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
        σ.symm i1 ∈ P ∧ ¬ σ.symm i2 ∈ S).card = P.card * (N - k) * Nat.factorial (N - 2) := by
      rw [← hSc_card, ← card_perm_symm_pair hi12 P Sᶜ
        (disjoint_compl_right.mono_left (Finset.filter_subset _ _))]
      simp only [Finset.mem_compl]
    rw [Finset.filter_filter, Finset.filter_filter, card_perm_symm_mem, hPSc,
      show Nat.factorial (N - 1) = (k - 1 + (N - k)) * Nat.factorial (N - 2) by
        rw [show k - 1 + (N - k) = N - 1 by omega, show N - 2 = N - 1 - 1 by omega,
          Nat.mul_factorial_pred (by omega)]] at hsplit
    change EvA.card + _ = _ at hsplit
    linarith
  have hcardB : EvB.card = (N - k) * Q.card * Nat.factorial (N - 2) := by
    rw [card_perm_symm_pair hi12 Sᶜ Q (disjoint_compl_left.mono_right (Finset.filter_subset _ _)),
      hSc_card]
  have hcoeff_le : piecewiseRevenueCoeff N k ≤ ((EvA ∪ EvB).card : ℝ) / (Nat.factorial N : ℝ) := by
    have hfac2 : (Nat.factorial N : ℝ) =
        (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (Nat.factorial (N - 2) : ℝ) := by
      rw [← Nat.mul_factorial_pred (by omega), show N - 1 = (N - 2) + 1 by omega,
        Nat.factorial_succ]
      push_cast
      ring
    have hP_pos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨⟨k - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, had _⟩⟩
    have hP1 : (1 : ℤ) ≤ P.card := by exact_mod_cast hP_pos
    have hdiv : ((P.card * (k - 1) + (N - k) * Q.card : ℕ) : ℝ) * (Nat.factorial (N - 2) : ℝ) /
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * (Nat.factorial (N - 2) : ℝ)) =
        ((P.card * (k - 1) + (N - k) * Q.card : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
      field_simp
    rw [Finset.card_union_of_disjoint hdisjAB, hcardA, hcardB, ← Nat.add_mul, Nat.cast_mul, hfac2,
      hdiv]
    simp only [piecewiseRevenueCoeff, show k ≠ 0 by omega, ↓reduceIte]
    split_ifs with hlt
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hPQ : (P.card : ℤ) + Q.card = k := by exact_mod_cast card_present_add_departed hkN d τ
      rcases le_or_gt (k - 1) (N - k) with hle | hgt
      · refine (min_le_left _ _).trans (Nat.cast_le.mpr ?_)
        zify [hk1, hkN] at hle ⊢
        nlinarith
      · refine (min_le_right _ _).trans (Nat.cast_le.mpr ?_)
        zify [hk1, hkN] at hgt ⊢
        nlinarith
    · have hnum : N - 1 ≤ P.card * (k - 1) + (N - k) * Q.card := by
        rw [show k = N by omega]
        exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hP_pos)
      have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
      calc 1 / (N : ℝ) = ((N - 1 : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
  exact (mul_le_mul_of_nonneg_right hcoeff_le (hv i2)).trans
    (card_div_mul_le_avg _ (fun σ => revenue_nonneg (secretaryMechanism_isNPT k) _) hrev_ge)

/-- Exact finite-`N` random-ordering VCG revenue bound for `Auction 3` when `2 * k ≤ N + 1`
(in particular for `k = ⌊N / e⌋`): expected revenue is at least
`(k * (k - 1) / (N * (N - 1))) * v (N - 2)`. -/
theorem expectedRevenue_ge {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N + 1)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((k * (k - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 2, by omega⟩ ≤
      expectedRevenue k a d had v hv := by
  have hkN : k < N := by omega
  have h := expectedRevenue_ge_piecewise hN2 hk1 hkN.le ha had hv_mono hv
  simp only [piecewiseRevenueCoeff, show k ≠ 0 by omega, ↓reduceIte, hkN] at h
  have hmin_nat : k * (k - 1) ≤ (k - 1) * (N - k + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (k - 1) (by omega)
  have hmin : ((k * (k - 1) : ℕ) : ℝ) ≤ (((k - 1) * (N - k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hmin_nat
  rwa [min_eq_left hmin] at h

/-- Floor bound `1 / e - 1 / N ≤ ⌊N / e⌋ / N` for every `N ≥ 1`. -/
private theorem exp_neg_one_sub_le_cutoff_div {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-1) - 1 / (N : ℝ) ≤ (auction3Cutoff N : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : (N : ℝ) / Real.exp 1 - 1 < (auction3Cutoff N : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) / Real.exp 1)
    unfold auction3Cutoff; linarith
  have hexp : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  rw [hexp, le_div_iff₀ hNpos]
  have : (1 / Real.exp 1 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / Real.exp 1 - 1 := by field_simp
  linarith

/-- Learning cutoff lower bound `1 ≤ ⌊N / e⌋` for `N ≥ 3`. -/
private theorem one_le_auction3Cutoff {N : ℕ} (hN3 : 3 ≤ N) : 1 ≤ auction3Cutoff N := by
  unfold auction3Cutoff
  rw [Nat.one_le_floor_iff, le_div_iff₀ (Real.exp_pos 1)]
  calc
    1 * Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    _ ≤ (N : ℝ) := by exact_mod_cast hN3

/-- **Theorem 16.23 (Efficiency)** of [Parkes2007] (p. 427): with learning cutoff
`k = auction3Cutoff N = ⌊N / e⌋`, for every `N ≥ 3` and every adversary choice of `N` distinct
nonnegative values (`StrictMono v`) and `N` strictly ordered arrival windows, `Auction 3` achieves
expected social welfare at least `(1 / e - 1 / N) * v_max` (hence `e + o(1)`-competitive as
`N → ∞`). -/
theorem expectedWelfare_floor_ge {N T : ℕ} (hN3 : 3 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (Real.exp (-1) - 1 / (N : ℝ)) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare (auction3Cutoff N) a d had v hv := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hkN : auction3Cutoff N < N := by
    unfold auction3Cutoff
    have hle : ((⌊(N : ℝ) / Real.exp 1⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / Real.exp 1 :=
      Nat.floor_le (by positivity)
    have hlt : (N : ℝ) / Real.exp 1 < (N : ℝ) := by
      rw [div_lt_iff₀ he_pos]
      nlinarith
    exact_mod_cast hle.trans_lt hlt
  exact (mul_le_mul_of_nonneg_right (le_min (exp_neg_one_sub_le_cutoff_div (by omega))
    (exp_neg_one_sub_le_cutoffValue_floor (by omega))) (hv _)).trans
      (expectedWelfare_ge (one_le_auction3Cutoff hN3) hkN ha had hv_mono hv)

/-- **Theorem 16.23 (VCG Revenue)** of [Parkes2007] (p. 427): with learning cutoff
`k = auction3Cutoff N = ⌊N / e⌋`, for every `N ≥ 3` and every adversary choice of `N` distinct
nonnegative values (`StrictMono v`) and `N` strictly ordered arrival windows, `Auction 3` achieves
expected revenue at least `(⌊N / e⌋ * (⌊N / e⌋ - 1) / (N * (N - 1))) * v (N - 2)` (hence
`e² + o(1)`-competitive against offline VCG revenue as `N → ∞`). -/
theorem expectedRevenue_floor_ge {N T : ℕ} (hN3 : 3 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((auction3Cutoff N * (auction3Cutoff N - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) *
        v ⟨N - 2, by omega⟩ ≤
      expectedRevenue (auction3Cutoff N) a d had v hv := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2k : 2 * auction3Cutoff N ≤ N + 1 := by
    have hle : ((auction3Cutoff N : ℕ) : ℝ) ≤ (N : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
    have h2le : (2 : ℝ) * (auction3Cutoff N : ℝ) ≤ (N : ℝ) := by
      have : (2 : ℝ) * ((N : ℝ) / Real.exp 1) ≤ (N : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ he_pos]; nlinarith
      linarith
    exact Nat.le_succ_of_le (by exact_mod_cast h2le)
  exact expectedRevenue_ge (by omega) (one_le_auction3Cutoff hN3) h2k ha had hv_mono hv

/-- Asymptotic VCG revenue guarantee of `Auction 3` ([Parkes2007], Theorem 16.23, p. 427):
the finite-`N` VCG revenue guarantee `⌊N / e⌋ * (⌊N / e⌋ - 1) / (N * (N - 1))` tends to
`1 / e² = exp (-2)` as `N → ∞`. -/
theorem tendsto_revenueRatio_floor :
    Filter.Tendsto
      (fun N : ℕ =>
        ((auction3Cutoff N * (auction3Cutoff N - 1) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.exp (-2))) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hfloor_div :
      Filter.Tendsto (fun N : ℕ => (auction3Cutoff N : ℝ) / (N : ℝ)) Filter.atTop
        (nhds (Real.exp (-1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => Real.exp (-1) - 1 / (N : ℝ))
      (h := fun _ : ℕ => Real.exp (-1))
      (by
        simpa using
          (tendsto_const_nhds (x := Real.exp (-1))).sub tendsto_one_div_atTop_nhds_zero_nat)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact exp_neg_one_sub_le_cutoff_div hN
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hle : (auction3Cutoff N : ℝ) ≤ (N : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
      have hexp : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      rw [hexp, div_le_iff₀ hNpos]
      have : (1 / Real.exp 1) * (N : ℝ) = (N : ℝ) / Real.exp 1 := by ring
      linarith
  have hfloor_sub :
      Filter.Tendsto (fun N : ℕ => ((auction3Cutoff N - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))
        Filter.atTop (nhds (Real.exp (-1))) := by
    have hshift :
        Filter.Tendsto (fun N : ℕ => ((N : ℝ) / ((N - 1 : ℕ) : ℝ))) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + 1 / ((N - 1 : ℕ) : ℝ)) Filter.atTop
          (nhds (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_sub_atTop_nat 1))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      field_simp
      ring
    have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N - 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_sub_atTop_nat 1)
    have hprod := (hfloor_div.mul hshift).sub h0
    have hlim : Real.exp (-1) * 1 - 0 = Real.exp (-1) := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
    rw [Nat.cast_sub (one_le_auction3Cutoff hN), Nat.cast_one]
    field_simp
  have hmul := hfloor_div.mul hfloor_sub
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  rw [hexp2] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N _
  push_cast
  ring

/-- Combinatorial identity: `∑_{k=0}^N C(N, k) * k * (N - k) = N * (N - 1) * 2^(N - 2)` for `N ≥ 2`.
-/
private theorem sum_choose_mul_sub {N : ℕ} (hN2 : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose N k * (k * (N - k)) = N * (N - 1) * 2 ^ (N - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hterm : ∀ k ∈ Finset.range (m + 2 + 1),
      Nat.choose (m + 2) k * (k * (m + 2 - k)) =
        if 1 ≤ k ∧ k ≤ m + 1 then (m + 2) * (m + 1) * Nat.choose m (k - 1) else 0 := by
    intro k hk
    have hk_le : k ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hjm : j ≤ m := by omega
      have h1 : (j + 1) * Nat.choose (m + 2) (j + 1) = (m + 2) * Nat.choose (m + 1) j := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (m + 1) j]
      have h2 : (m + 1 - j) * Nat.choose (m + 1) j = (m + 1) * Nat.choose m j := by
        rw [Nat.mul_comm, ← Nat.choose_mul_succ_eq m j, Nat.mul_comm]
      have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
      have hsub2 : j + 1 - 1 = j := by omega
      rw [hsub, hsub2]
      calc Nat.choose (m + 2) (j + 1) * ((j + 1) * (m + 1 - j))
          = ((j + 1) * Nat.choose (m + 2) (j + 1)) * (m + 1 - j) := by ring
        _ = (m + 2) * ((m + 1 - j) * Nat.choose (m + 1) j) := by rw [h1]; ring
        _ = (m + 2) * (m + 1) * Nat.choose m j := by rw [h2]; ring
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hkeq : k = m + 2 := by omega
        subst hkeq; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (m + 2 + 1)).filter (fun k => 1 ≤ k ∧ k ≤ m + 1) =
      (Finset.range (m + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨k - 1, by omega, by change (k - 1).succ = k; omega⟩,
      fun ⟨j, hj, hjk⟩ => by
        have hjk' : j + 1 = k := hjk
        omega⟩
  rw [hfilt, Finset.sum_map]
  have hsum_eq : ∑ x ∈ Finset.range (m + 1),
      (m + 2) * (m + 1) * Nat.choose m ((x + 1) - 1) =
      (m + 2) * (m + 1) * 2 ^ m := by
    simp only [Nat.add_sub_cancel, ← Finset.mul_sum, Nat.sum_range_choose]
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  exact hsum_eq

/-- Helper: `expectedWelfare k` for `1 ≤ k < N` is at least `(k * (N - k) / (N * (N - 1))) * v_max`.
-/
private theorem expectedWelfare_ge_quad {N T k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * v ⟨N - 1, by omega⟩ ≤
      expectedWelfare k a d had v hv := by
  have hge := expectedWelfare_ge hk1 hkN ha had hv_mono hv
  refine (mul_le_mul_of_nonneg_right ?_ (hv _)).trans hge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  refine le_min ?_ ?_
  · rw [Nat.cast_mul, mul_div_mul_comm]
    calc (k : ℝ) / (N : ℝ) * (((N - k : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ))
        ≤ (k : ℝ) / (N : ℝ) * 1 := by
          gcongr
          rw [div_le_one hN1_pos]
          exact_mod_cast (show N - k ≤ N - 1 by omega)
      _ = (k : ℝ) / (N : ℝ) := mul_one _
  · rw [← successProb_cutoffRule_succ k N, successProb_cutoffRule (by omega : 2 ≤ k + 1)]
    push_cast
    rw [add_sub_cancel_right, mul_div_mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard : (Finset.Icc (k + 1) N).card = N - k := by rw [Nat.card_Icc]; omega
    have hlb : ∀ i ∈ Finset.Icc (k + 1) N,
        (1 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((i : ℝ) - 1) := by
      intro i hi
      have hi1 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      have hpos : (0 : ℝ) < (i : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
        linarith
      have hle : (i : ℝ) - 1 ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
        linarith
      exact one_div_le_one_div_of_le hpos hle
    calc ((N - k : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
        = (Finset.Icc (k + 1) N).card • ((1 : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
          rw [hcard, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ i ∈ Finset.Icc (k + 1) N, (1 : ℝ) / ((i : ℝ) - 1) :=
          Finset.card_nsmul_le_sum _ _ _ hlb

/-- Binomial expectation identity: `E_{K ~ Bin(N, 1/2)}[K(N - K) / (N(N - 1))] = 1 / 4` for `N ≥ 2`.
-/
private theorem sum_binomial_quad_eq_quarter {N : ℕ} (hN2 : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
          (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) = (1 / 4 : ℝ) := by
  have hre :
      ∑ k ∈ Finset.range (N + 1),
          ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
            (((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) =
        ((∑ k ∈ Finset.range (N + 1), Nat.choose N k * (k * (N - k)) : ℕ) : ℝ) /
          ((2 : ℝ) ^ N * ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [hre, sum_choose_mul_sub hN2]
  have hpow : (2 : ℝ) ^ N = 4 * (2 : ℝ) ^ (N - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    simp [pow_add]; ring
  push_cast
  rw [hpow]
  have h2m : (2 : ℝ) ^ (N - 2) ≠ 0 := by positivity
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  field_simp

/-- **Binomial(`N, 1/2`) `Auction 3` is `4`-competitive for efficiency** for every `N ≥ 2`
(self-contained finite-`N` derivation inspired by [HajiaghayiKleinbergParkes2004]; locator not
verified against primary PDF): drawing cutoff `K ~ Binomial(N, 1/2)` independently of bids
preserves strong truthfulness for every realization (`secretaryMechanism_isDSICNoEarlyArrival`) and
guarantees expected welfare at least `(1 / 4) * v_max`. -/
theorem binomialExpectedWelfare_ge {N T : ℕ} (hN2 : 2 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (1 / 4 : ℝ) * v ⟨N - 1, by omega⟩ ≤ binomialExpectedWelfare a d had v hv := by
  set vmax : ℝ := v ⟨N - 1, by omega⟩
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
        ((((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * vmax) ≤
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedWelfare k a d had v hv := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_mul, Nat.cast_zero, zero_div, expectedWelfare]
      exact div_nonneg (Finset.sum_nonneg fun σ _ =>
        welfare_nonneg (randomOrderProfile a d had v hv σ) _) (Nat.cast_nonneg _)
    · by_cases hkeq : k = N
      · subst hkeq
        simp only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, zero_mul, expectedWelfare]
        exact div_nonneg (Finset.sum_nonneg fun σ _ =>
          welfare_nonneg (randomOrderProfile a d had v hv σ) _) (Nat.cast_nonneg _)
      · exact expectedWelfare_ge_quad hN2 (by omega) (by omega) ha had hv_mono hv
  have hsum := Finset.sum_le_sum hterm
  have hlhs :
      ∑ k ∈ Finset.range (N + 1),
          ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) *
            ((((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * vmax) =
        (1 / 4 : ℝ) * vmax := by
    rw [← sum_binomial_quad_eq_quarter hN2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact hlhs.symm.trans_le hsum

/-- **Binomial(`N, 1/2`) `Auction 3` is `8`-competitive for VCG revenue** for every `N ≥ 2`
(self-contained finite-`N` derivation inspired by [HajiaghayiKleinbergParkes2004]; locator not
verified against primary PDF): guarantees expected revenue at least `(1 / 8) * v (N - 2)`. -/
theorem binomialExpectedRevenue_ge {N T : ℕ} (hN2 : 2 ≤ N)
    {a d : Fin N → Fin T} (ha : StrictMono a) (had : ∀ i, a i ≤ d i)
    {v : Fin N → ℝ} (hv_mono : StrictMono v) (hv : ∀ j, 0 ≤ v j) :
    (1 / 8 : ℝ) * v ⟨N - 2, by omega⟩ ≤ binomialExpectedRevenue a d had v hv := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * (piecewiseRevenueCoeff N k * v ⟨N - 2, by omega⟩) ≤
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * expectedRevenue k a d had v hv := fun k hk => by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [piecewiseRevenueCoeff, ↓reduceIte, zero_mul]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => revenue_nonneg (secretaryMechanism_isNPT 0) _)
        (Nat.cast_nonneg _)
    · exact expectedRevenue_ge_piecewise hN2 hkpos hkN ha had hv_mono hv
  suffices hcoeff : (1 / 8 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1),
      ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * piecewiseRevenueCoeff N k by
    unfold binomialExpectedRevenue
    have hmul := mul_le_mul_of_nonneg_right hcoeff (hv ⟨N - 2, by omega⟩)
    rw [Finset.sum_mul] at hmul
    exact hmul.trans (by simpa only [mul_assoc] using Finset.sum_le_sum hterm)
  rcases (show N = 2 ∨ N = 3 ∨ 4 ≤ N by omega) with rfl | rfl | hN4
  · simp [Finset.sum_range_succ, piecewiseRevenueCoeff]; norm_num
  · simp [Finset.sum_range_succ, piecewiseRevenueCoeff]; norm_num
  · have hpair : ∀ k ∈ Finset.range (N + 1),
        ((k * (N - k) : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤
          piecewiseRevenueCoeff N k + piecewiseRevenueCoeff N (N - k) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hden_pos : (0 : ℝ) < (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        have : 0 < N - 1 := by omega
        positivity
      wlog hkm : k ≤ N - k generalizing k
      · have hsym := this (N - k) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
        rw [show N - (N - k) = k by omega, Nat.mul_comm, add_comm] at hsym
        exact hsym
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [zero_mul, Nat.cast_zero, zero_div]
        exact add_nonneg (piecewiseRevenueCoeff_nonneg N 0) (piecewiseRevenueCoeff_nonneg N N)
      · set m := N - k
        have hm1 : 1 ≤ m := by omega
        have hr_eq : ∀ {j}, 1 ≤ j → j < N → piecewiseRevenueCoeff N j =
            (min ((j * (j - 1) : ℕ) : ℝ) (((j - 1) * (N - j + 1) : ℕ) : ℝ)) /
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := fun {j} hj1 hjN => by
          simp [piecewiseRevenueCoeff, show j ≠ 0 by omega, hjN]
        by_cases hgap : k + 2 ≤ m
        · have hrm_ge : ((k * m : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤
              piecewiseRevenueCoeff N m := by
            rw [hr_eq hm1 (by omega)]
            refine div_le_div_of_nonneg_right (le_min ?_ ?_) hden_pos.le
            · refine Nat.cast_le (α := ℝ).mpr ?_
              rw [Nat.mul_comm]
              exact Nat.mul_le_mul_left m (by omega)
            · refine Nat.cast_le (α := ℝ).mpr ?_
              have hkm1 : k * m ≤ (m - 1) * (k + 1) := by
                zify [hm1]
                nlinarith
              rwa [show N - m + 1 = k + 1 by omega]
          linarith [piecewiseRevenueCoeff_nonneg N k]
        · have hk2 : 2 ≤ k := by omega
          rw [hr_eq hkpos (by omega), hr_eq hm1 (by omega), min_eq_left, min_eq_left, ← add_div]
          · refine div_le_div_of_nonneg_right ?_ hden_pos.le
            have hnat : k * m ≤ k * (k - 1) + m * (m - 1) := by
              zify [hkpos, hm1]
              nlinarith
            exact_mod_cast hnat
          · refine Nat.cast_le (α := ℝ).mpr ?_
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_left (m - 1) (by omega)
          · refine Nat.cast_le (α := ℝ).mpr ?_
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_left (k - 1) (by omega)
    have hsum_pair : (1 / 4 : ℝ) ≤ 2 * ∑ k ∈ Finset.range (N + 1),
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * piecewiseRevenueCoeff N k := by
      rw [two_mul]
      conv_rhs => rhs; rw [← Finset.sum_range_reflect (fun k =>
        ((Nat.choose N k : ℝ) / (2 : ℝ) ^ N) * piecewiseRevenueCoeff N k) (N + 1)]
      rw [← Finset.sum_add_distrib, ← sum_binomial_quad_eq_quarter hN2]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show N + 1 - 1 - k = N - k by omega, Nat.choose_symm hkN, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hpair k hk) (by positivity)
    linarith

end RandomOrdering

end Cslib.GameTheory.OnlineMechanism
