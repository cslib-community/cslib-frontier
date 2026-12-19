/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distribution
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stronger-Oracle Outcomes, Dangerous Sets, and Safe Likelihood Bounds (`arXiv:2511.04558`)

This module formalizes Sections 3.4–3.5 and 4.1 of Chen, Chen, Cui, Pires, and Stockwell
[ChenChenCuiPiresStockwell2025]:

1. **Stronger-oracle outcomes and product consistency (Section 3.4, Facts 11–12):**
   Every query `x` produces a stopping record `StopInfo` along its unique activation path in `M`
   (`stopInfo`), assigning per-edge positive/negative memberships `pointPos` / `pointNeg` and an
   aggregated `QueryOutcome` (`outcomeOf`). Product consistency (`outcomeOf_eq_iff_consistent`,
   Fact 11) characterizes all `(M, H)` producing a given outcome as independent per-edge and
   per-leaf constraints, while `posSet_child_subset_parent`, `sum_card_posSet_children_le`,
   `sum_card_posSet_root_le`, and `card_nonempty_posSet_le` formalize Fact 12.
2. **Good outcomes imply small total dangerous set (Section 4.1, Claims 21–22, Corollaries 24–25,
   Smoothing Lemma 26, Lemma 19):**
   Using the unified opposite-parity common-coordinate bound (`card_commonCoords_not_ge`), the
   subtree dangerous-set minimum bound (`card_subtreeDangerousSet_le_min`), and the Smoothing
   Lemma (`smoothing_lemma`), any good outcome (`IsGoodOutcome`) on a middle-band query set `Q`
   has total dangerous set of size at most
   `4 ^ (2 * ℓ - 1) * (4 * K') * (2 * |Q|) ^ (1 + 1 / (2 * ℓ))`
   (`card_totalDangerousSet_le_of_good`).
3. **Safe-outcome likelihood ratio (Section 3.5, Lemma 15):**
   For any outcome whose recorded leaf values are constant on each leaf's `posSet`, avoiding the
   total dangerous set makes YES and NO leaf-bit likelihoods match (`(1 / 2) ^ m`), giving
   `Pr_yes[O] - Pr_no[O] ≤ (|D(O)| / n) * Pr_yes[O]` (`yes_sub_no_consistent_le`).

## Main definitions

* `Cslib.BitString.NearSqrtMono.StopInfo`, `stopInfo`: stronger-oracle trace for a single query.
* `Cslib.BitString.NearSqrtMono.QueryOutcome`, `outcomeOf`, `outcomeConsistent`: aggregated
  stronger-oracle outcome and its product consistency predicate.
* `Cslib.BitString.NearSqrtMono.commonCoords`, `dangerousSet`, `totalDangerousSet`,
  `subtreeDangerousSet`, `IsGoodOutcome`: coordinate agreement sets, dangerous sets, and good
  outcomes.

## Main results

* `Cslib.BitString.NearSqrtMono.outcomeOf_eq_iff_consistent`: Fact 11 product characterization.
* `Cslib.BitString.NearSqrtMono.smoothing_lemma`: Lemma 26 Smoothing Lemma.
* `Cslib.BitString.NearSqrtMono.card_totalDangerousSet_le_of_good`: Lemma 19 dangerous-set bound.
* `Cslib.BitString.NearSqrtMono.yes_sub_no_consistent_le`: Lemma 15 safe-outcome likelihood bound.

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function
open scoped BigOperators

/-! ### Part 1: Stronger-oracle trace, `QueryOutcome`, and Facts 11–12 -/

/-- The length-`m` prefix of a length-`k` node path (`m ≤ k`). -/
@[expose] def prefixOf {N k : ℕ} (u : NodeId N k) (m : ℕ) (hm : m ≤ k) : NodeId N m :=
  fun i => u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

/-- Coordinate lookup in `prefixOf u m hm`. -/
@[simp, scoped grind =]
theorem prefixOf_apply {N k : ℕ} (u : NodeId N k) (m : ℕ) (hm : m ≤ k) (i : Fin m) :
    prefixOf u m hm i = u ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ :=
  rfl

/-- Prefix of `Fin.snoc u a` of length `k` recovers `u`. -/
@[simp, scoped grind =]
theorem prefixOf_snoc_self {N k : ℕ} (u : NodeId N k) (a : Fin N) :
    prefixOf (Fin.snoc u a) k (Nat.le_succ k) = u :=
  funext fun i => Fin.snoc_castSucc (α := fun _ => Fin N) a u i

/-- Prefix of `Fin.snoc u a` of length `m ≤ k` equals `prefixOf u m`. -/
@[simp, scoped grind =]
theorem prefixOf_snoc_le {N k : ℕ} (u : NodeId N k) (a : Fin N) {m : ℕ} (hm : m ≤ k) :
    prefixOf (Fin.snoc u a) m (Nat.le_trans hm (Nat.le_succ k)) = prefixOf u m hm :=
  funext fun i => by
    have hlt : i.val < k := Nat.lt_of_lt_of_le i.isLt hm
    simpa [prefixOf] using Fin.snoc_castSucc (α := fun _ => Fin N) a u ⟨i.val, hlt⟩

/-- Extending `prefixOf w k` by `w ⟨k, h⟩` produces `prefixOf w (k + 1)`. -/
@[simp, scoped grind =]
theorem snoc_prefixOf {N m : ℕ} (w : NodeId N m) {k : ℕ} (hk : k < m) :
    Fin.snoc (prefixOf w k hk.le) (w ⟨k, hk⟩) = prefixOf w (k + 1) hk :=
  funext fun i => Fin.lastCases (by simp [prefixOf]) (fun t => by simp [prefixOf]) i

/-- The tree edge entering a non-root node `(k, v)` (`1 ≤ k ≤ 2 * ℓ`). -/
@[expose] def nodeEdge {N ℓ : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * ℓ)
    (v : NodeId N k) : EdgeId N ℓ :=
  ⟨⟨k - 1, by omega⟩,
    fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by change (k - 1) + 1 ≤ k; omega)⟩⟩

/-- `nodeEdge` of `Fin.snoc v a` at level `k + 1` equals `⟨⟨k, hk⟩, Fin.snoc v a⟩`. -/
@[simp, scoped grind =]
theorem nodeEdge_snoc {N ℓ : ℕ} {k : ℕ} (hk : k < 2 * ℓ) (v : NodeId N k) (a : Fin N) :
    nodeEdge (Nat.succ_le_succ (Nat.zero_le k)) hk (Fin.snoc v a) =
      (⟨⟨k, hk⟩, Fin.snoc v a⟩ : EdgeId N ℓ) := by
  ext
  · simp [nodeEdge]
  · exact heq_of_eq (funext fun i => rfl)

/-- Bottom-level tree edge entering leaf `u` (for `1 ≤ ℓ`). -/
@[expose] def leafEdge {N ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : LeafId N ℓ) : EdgeId N ℓ :=
  nodeEdge (by omega) le_rfl u

/-- `leafEdge` is injective on leaves `u : LeafId N ℓ`. -/
theorem leafEdge_injective {N ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (leafEdge (N := N) hℓ) := fun u v h => by
  have h2 : (fun i : Fin ((2 * ℓ - 1) + 1) =>
        u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) =
      (fun i : Fin ((2 * ℓ - 1) + 1) =>
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) :=
    eq_of_heq (Sigma.mk.inj_iff.1 h).2
  funext i
  exact congrFun h2 ⟨i.val, by omega⟩

/-- Stronger-oracle stopping information along a single query's unique activation path
([Chen et al., Section 3.4][ChenChenCuiPiresStockwell2025]). -/
inductive StopInfo (N ℓ : ℕ) where
  /-- Case 1: full unique activation path reaches leaf `u`. -/
  | leaf (u : LeafId N ℓ)
  /-- Case 2: unique activation stops at internal node `(j, u)` with `0` activated children. -/
  | zero (j : Fin (2 * ℓ)) (u : NodeId N j.val)
  /-- Case 3: unique activation stops at internal node `(j, u)` with `≥ 2` activated children,
  recording the two smallest activated child indices `a₁ < a₂`. -/
  | multi (j : Fin (2 * ℓ)) (u : NodeId N j.val) (a₁ a₂ : Fin N)

/-- Recursive stronger-oracle walk from level-`k` node `u` with `rem` levels remaining
(`k + rem = 2 * ℓ`). -/
@[expose] def stopWalk {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    ∀ (rem k : ℕ), k + rem = 2 * ℓ → NodeId (2 ^ r) k → StopInfo (2 ^ r) ℓ
  | 0, k, hk, u => .leaf (u ∘ Fin.cast hk.symm)
  | rem + 1, k, hk, u =>
    let act := activatedChildren M ⟨k, by omega⟩ u x
    if h0 : #act = 0 then
      .zero ⟨k, by omega⟩ u
    else if h1 : #act = 1 then
      stopWalk M x rem (k + 1) (by omega)
        (Fin.snoc u (act.min' (Finset.card_pos.1 (by omega))))
    else
      let a₁ := act.min' (Finset.card_pos.1 (by omega))
      let h2 : (act.erase a₁).Nonempty := Finset.card_pos.1 (by
        rw [card_erase_of_mem (Finset.min'_mem _ _)]
        omega)
      .multi ⟨k, by omega⟩ u a₁ ((act.erase a₁).min' h2)

/-- Stronger-oracle stopping information `stopInfo M x` of query `x` in tree `M`. -/
@[expose] def stopInfo {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    StopInfo (2 ^ r) ℓ :=
  stopWalk M x (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0

/-- The multiplexer outcome determined purely by `StopInfo`. -/
@[expose] def outcomeOfStop {N ℓ : ℕ} : StopInfo N ℓ → MultiplexerOutcome N ℓ
  | .leaf u => .leaf u
  | .zero j _ => if targetBit j.val then .zeroStar else .oneStar
  | .multi j _ _ _ => if targetBit j.val then .oneStar else .zeroStar

private theorem outcomeOfStop_stopWalk {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ) (u : NodeId (2 ^ r) k),
      outcomeOfStop (stopWalk M x rem k hk u) = multiplexerWalk M x rem k hk u
  | 0, k, hk, u => rfl
  | rem + 1, k, hk, u => by
    simp only [stopWalk, multiplexerWalk]
    set act := activatedChildren M ⟨k, by omega⟩ u x
    by_cases h0 : #act = 0
    · rw [dite_eq_left h0, dite_eq_left h0]; rfl
    · rw [dite_eq_right h0, dite_eq_right h0]
      by_cases h1 : #act = 1
      · rw [dite_eq_left h1, dite_eq_left h1]
        exact outcomeOfStop_stopWalk M x rem (k + 1) (by omega) _
      · rw [dite_eq_right h1, dite_eq_right h1]; rfl

/-- `stopInfo M x` determines `multiplexerMap M x` via `outcomeOfStop`. -/
@[simp, scoped grind =]
theorem outcomeOfStop_stopInfo {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    outcomeOfStop (stopInfo M x) = multiplexerMap M x :=
  outcomeOfStop_stopWalk M x (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0

/-- Whether edge `e` receives `x` in its positive set `P_e` given stopping record `s`. -/
@[expose] def pointPosOfStop {N ℓ : ℕ} (s : StopInfo N ℓ) (e : EdgeId N ℓ) : Prop :=
  match s with
  | .leaf u => e.2 = nodePrefix u (e.1.val + 1) e.1.isLt
  | .zero j₀ u => ∃ h : e.1.val < j₀.val, e.2 = prefixOf u (e.1.val + 1) h
  | .multi j₀ u a₁ a₂ =>
    (∃ h : e.1.val < j₀.val, e.2 = prefixOf u (e.1.val + 1) h) ∨
      ∃ heq : e.1 = j₀, (e.2 = (Fin.snoc u a₁) ∘ Fin.cast (by rw [heq]) ∨
        e.2 = (Fin.snoc u a₂) ∘ Fin.cast (by rw [heq]))

/-- Whether edge `e` receives `x` in its negative set `R_e` given stopping record `s`. -/
@[expose] def pointNegOfStop {N ℓ : ℕ} (s : StopInfo N ℓ) (e : EdgeId N ℓ) : Prop :=
  match s with
  | .leaf u =>
    Fin.init e.2 = nodePrefix u e.1.val e.1.isLt.le ∧ e.2 (Fin.last e.1.val) ≠ u e.1
  | .zero j₀ u =>
    (∃ h : e.1.val < j₀.val,
      Fin.init e.2 = prefixOf u e.1.val h.le ∧ e.2 (Fin.last e.1.val) ≠ u ⟨e.1.val, h⟩) ∨
    (∃ heq : e.1 = j₀, Fin.init e.2 = u ∘ Fin.cast (by rw [heq]))
  | .multi j₀ u a₁ a₂ =>
    (∃ h : e.1.val < j₀.val,
      Fin.init e.2 = prefixOf u e.1.val h.le ∧ e.2 (Fin.last e.1.val) ≠ u ⟨e.1.val, h⟩) ∨
    (∃ heq : e.1 = j₀, Fin.init e.2 = u ∘ Fin.cast (by rw [heq]) ∧
      e.2 (Fin.last e.1.val) < a₂ ∧ e.2 (Fin.last e.1.val) ≠ a₁)

/-- `pointPos M x e` holds when query `x` is placed into `P_e` by the stronger oracle on `M`. -/
@[expose] def pointPos {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n)
    (e : EdgeId (2 ^ r) ℓ) : Prop :=
  pointPosOfStop (stopInfo M x) e

/-- `pointNeg M x e` holds when query `x` is placed into `R_e` by the stronger oracle on `M`. -/
@[expose] def pointNeg {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n)
    (e : EdgeId (2 ^ r) ℓ) : Prop :=
  pointNegOfStop (stopInfo M x) e

/-- Prefix uniqueness invariant for `stopWalk`: every ancestor level `j < k` uniquely activates
`u ⟨j, hj⟩`, yielding activation for prefix edges and non-activation for off-path siblings. -/
theorem edgeActivated_of_unique_prefix {n r ℓ k : ℕ} {M : MultiplexerTree n r ℓ} {x : BitString n}
    {u : NodeId (2 ^ r) k}
    (huniq : ∀ (j : Fin (2 * ℓ)) (hj : j.val < k),
      activatedChildren M j (prefixOf u j.val hj.le) x = {u ⟨j.val, hj⟩}) :
    (∀ (j : Fin (2 * ℓ)) (hj : j.val < k) (v : NodeId (2 ^ r) (j.val + 1)),
      v = prefixOf u (j.val + 1) hj → edgeActivated M ⟨j, v⟩ x) ∧
    (∀ (j : Fin (2 * ℓ)) (hj : j.val < k) (v : NodeId (2 ^ r) (j.val + 1)),
      Fin.init v = prefixOf u j.val hj.le → v (Fin.last j.val) ≠ u ⟨j.val, hj⟩ →
        ¬ edgeActivated M ⟨j, v⟩ x) := by
  refine ⟨fun j hj v hv => ?_, fun j hj v hinit hne hact => ?_⟩
  · have hmem : u ⟨j.val, hj⟩ ∈ activatedChildren M j (prefixOf u j.val hj.le) x := by
      rw [huniq j hj]; exact mem_singleton_self _
    have heq : Fin.snoc (prefixOf u j.val hj.le) (u ⟨j.val, hj⟩) = v := by
      rw [hv, snoc_prefixOf]
    simpa [heq] using mem_activatedChildren.1 hmem
  · have hsnoc : Fin.snoc (prefixOf u j.val hj.le) (v (Fin.last j.val)) = v := by
      rw [← hinit, Fin.snoc_init_self]
    have hmem : v (Fin.last j.val) ∈ activatedChildren M j (prefixOf u j.val hj.le) x :=
      mem_activatedChildren.2 (by rwa [hsnoc])
    rw [huniq j hj, mem_singleton] at hmem
    exact hne hmem

/-- Soundness invariant of `stopWalk`: given unique activation along prefix `u`, every edge in
`pointPosOfStop` is activated and every edge in `pointNegOfStop` is not activated. -/
theorem stopWalk_sound {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ) (u : NodeId (2 ^ r) k),
      (∀ (j : Fin (2 * ℓ)) (hj : j.val < k),
        activatedChildren M j (prefixOf u j.val hj.le) x = {u ⟨j.val, hj⟩}) →
      (∀ e, pointPosOfStop (stopWalk M x rem k hk u) e → edgeActivated M e x) ∧
      (∀ e, pointNegOfStop (stopWalk M x rem k hk u) e → ¬ edgeActivated M e x)
  | 0, k, hk, u, huniq => by
    have hk2 : k = 2 * ℓ := by omega
    subst hk2
    have ⟨hpos, hneg⟩ := edgeActivated_of_unique_prefix huniq
    refine ⟨fun ⟨j, v⟩ hp => ?_, fun ⟨j, v⟩ hn => ?_⟩
    · simp only [stopWalk, pointPosOfStop] at hp
      exact hpos j j.isLt v (hp.trans rfl)
    · simp only [stopWalk, pointNegOfStop] at hn
      exact hneg j j.isLt v (funext fun i => congrFun hn.1 i) hn.2
  | rem + 1, k, hk, u, huniq => by
    rw [stopWalk]
    set j₀ : Fin (2 * ℓ) := ⟨k, by omega⟩
    set act := activatedChildren M j₀ u x
    have ⟨hprev_pos, hprev_neg⟩ := edgeActivated_of_unique_prefix huniq
    by_cases h0 : #act = 0
    · rw [dite_eq_left h0]
      have hempty : act = ∅ := card_eq_zero.1 h0
      refine ⟨fun ⟨j, v⟩ hp => ?_, fun ⟨j, v⟩ hn => ?_⟩
      · simp only [pointPosOfStop] at hp
        exact hprev_pos j hp.1 v hp.2
      · simp only [pointNegOfStop] at hn
        rcases hn with ⟨hj, hinit, hne⟩ | ⟨heq, hinit⟩
        · exact hprev_neg j hj v hinit hne
        · subst heq; intro hact
          have hsnoc : Fin.snoc u (v (Fin.last j₀.val)) = v := by
            have hi : Fin.init v = u := hinit; rw [← hi, Fin.snoc_init_self]
          have hmem : v (Fin.last j₀.val) ∈ act := mem_activatedChildren.2 (by rwa [hsnoc])
          exact notMem_empty _ (hempty ▸ hmem)
    · rw [dite_eq_right h0]
      by_cases h1 : #act = 1
      · rw [dite_eq_left h1]
        set a := act.min' (Finset.card_pos.1 (by omega))
        have hact_eq : act = {a} := by
          obtain ⟨b, hb⟩ := card_eq_one.1 h1
          have hab : a = b :=
            mem_singleton.1 (hb ▸ Finset.min'_mem act (Finset.card_pos.1 (by omega)))
          rw [hb, hab]
        refine stopWalk_sound M x rem (k + 1) (by omega) (Fin.snoc u a) fun j hj => ?_
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjk | hjk
        · have hjeq : j = j₀ := Fin.ext hjk
          subst hjeq
          have hlast : Fin.snoc (α := fun _ => Fin (2 ^ r)) u a ⟨k, hj⟩ = a :=
            Fin.snoc_last (α := fun _ => Fin (2 ^ r)) a u
          change activatedChildren M j₀ (prefixOf (Fin.snoc u a) k hj.le) x =
            {Fin.snoc (α := fun _ => Fin (2 ^ r)) u a ⟨k, hj⟩}
          rw [prefixOf_snoc_self, hlast]
          exact hact_eq
        · have hval : Fin.snoc (α := fun _ => Fin (2 ^ r)) u a ⟨j.val, hj⟩ = u ⟨j.val, hjk⟩ :=
            Fin.snoc_castSucc (α := fun _ => Fin (2 ^ r)) a u ⟨j.val, hjk⟩
          rw [prefixOf_snoc_le u a hjk.le, hval]
          exact huniq j hjk
      · rw [dite_eq_right h1]
        dsimp only
        let a₁ := act.min' (Finset.card_pos.1 (by omega))
        have ha₁ : a₁ ∈ act := Finset.min'_mem _ _
        have h2pos : (act.erase a₁).Nonempty :=
          Finset.card_pos.1 (by rw [card_erase_of_mem ha₁]; omega)
        let a₂ := (act.erase a₁).min' h2pos
        have ha₂ : a₂ ∈ act := mem_of_mem_erase (Finset.min'_mem _ _)
        change (∀ e, pointPosOfStop (.multi j₀ u a₁ a₂) e → edgeActivated M e x) ∧
          (∀ e, pointNegOfStop (.multi j₀ u a₁ a₂) e → ¬ edgeActivated M e x)
        refine ⟨fun ⟨j, v⟩ hp => ?_, fun ⟨j, v⟩ hn => ?_⟩
        · simp only [pointPosOfStop] at hp
          rcases hp with ⟨hj, hv⟩ | ⟨heq, hv | hv⟩
          · exact hprev_pos j hj v hv
          · subst heq; simpa [hv] using mem_activatedChildren.1 ha₁
          · subst heq; simpa [hv] using mem_activatedChildren.1 ha₂
        · simp only [pointNegOfStop] at hn
          rcases hn with ⟨hj, hinit, hne⟩ | ⟨heq, hinit, hlt2, hne1⟩
          · exact hprev_neg j hj v hinit hne
          · subst heq; intro hact
            have hsnoc : Fin.snoc u (v (Fin.last j₀.val)) = v := by
              have hi : Fin.init v = u := hinit; rw [← hi, Fin.snoc_init_self]
            have hmem : v (Fin.last j₀.val) ∈ act.erase a₁ :=
              mem_erase.2 ⟨hne1, mem_activatedChildren.2 (by rwa [hsnoc])⟩
            exact not_le_of_gt hlt2 (Finset.min'_le _ _ hmem)

/-- Every edge placed into `pointPos M x` is activated by `x`, and every edge in `pointNeg M x` is
not activated by `x`. -/
theorem pointPos_neg_sound {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    (∀ e, pointPos M x e → edgeActivated M e x) ∧
      (∀ e, pointNeg M x e → ¬ edgeActivated M e x) :=
  stopWalk_sound M x (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0 fun _ hj => absurd hj (by omega)

/-- Stepping `stopWalk` when `act` has a unique element `a`. -/
theorem stopWalk_unique_step {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n)
    {rem k : ℕ} (hk : k + (rem + 1) = 2 * ℓ) (u : NodeId (2 ^ r) k) (a : Fin (2 ^ r))
    (hact : activatedChildren M ⟨k, by omega⟩ u x = {a}) :
    stopWalk M x (rem + 1) k hk u = stopWalk M x rem (k + 1) (by omega) (Fin.snoc u a) := by
  rw [stopWalk]
  set act := activatedChildren M ⟨k, by omega⟩ u x
  have h1 : #act = 1 := by rw [hact, card_singleton]
  rw [dite_eq_right (by omega : #act ≠ 0), dite_eq_left h1]
  have hmin : act.min' (Finset.card_pos.1 (by omega)) = a :=
    mem_singleton.1 (hact ▸ Finset.min'_mem _ _)
  rw [hmin]

/-- Stepping `stopWalk` when `a₁ < a₂` are the two smallest activated children of `u`: the walk
terminates immediately with `.multi ⟨k, _⟩ u a₁ a₂`. -/
theorem stopWalk_multi_step {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n)
    {rem k : ℕ} (hk : k + (rem + 1) = 2 * ℓ) (u : NodeId (2 ^ r) k) {a₁ a₂ : Fin (2 ^ r)}
    (ha12 : a₁ < a₂)
    (ha₁ : a₁ ∈ activatedChildren M ⟨k, by omega⟩ u x)
    (ha₂ : a₂ ∈ activatedChildren M ⟨k, by omega⟩ u x)
    (hnot_lt : ∀ a, a < a₂ → a ≠ a₁ → a ∉ activatedChildren M ⟨k, by omega⟩ u x) :
    stopWalk M x (rem + 1) k hk u = .multi ⟨k, by omega⟩ u a₁ a₂ := by
  rw [stopWalk]
  set act := activatedChildren M ⟨k, by omega⟩ u x
  have hge2 : 2 ≤ #act := one_lt_card.2 ⟨a₁, ha₁, a₂, ha₂, ha12.ne⟩
  have hmin1 : act.min' (Finset.card_pos.1 (by omega)) = a₁ := by
    refine le_antisymm (Finset.min'_le _ _ ha₁) ?_
    by_contra hlt1
    have hlt1' := lt_of_not_ge hlt1
    exact hnot_lt _ (hlt1'.trans ha12) hlt1'.ne (Finset.min'_mem _ _)
  have h2pos : (act.erase (act.min' (Finset.card_pos.1 (by omega)))).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [card_erase_of_mem (Finset.min'_mem _ _)]
    omega
  have hmin2 : (act.erase (act.min' (Finset.card_pos.1 (by omega)))).min' h2pos = a₂ := by
    have ha₂e : a₂ ∈ act.erase (act.min' (Finset.card_pos.1 (by omega))) := by
      refine mem_erase.2 ⟨?_, ha₂⟩
      rw [hmin1]
      exact ha12.ne'
    refine le_antisymm (Finset.min'_le _ _ ha₂e) ?_
    by_contra hlt2
    have hm := mem_erase.1
      (Finset.min'_mem (act.erase (act.min' (Finset.card_pos.1 (by omega)))) h2pos)
    exact hnot_lt _ (lt_of_not_ge hlt2) (fun h => hm.1 (h.trans hmin1.symm)) hm.2
  rw [dite_eq_right (by omega : #act ≠ 0), dite_eq_right (by omega : #act ≠ 1)]
  dsimp only
  rw [hmin2, hmin1]

/-- Shared step lemma: if `M` activates `Fin.snoc u a` and deactivates every other sibling of `u`,
then `activatedChildren M j u x = {a}`. -/
theorem activatedChildren_eq_singleton_of_sound {n r ℓ : ℕ} {M : MultiplexerTree n r ℓ}
    {x : BitString n} {j : Fin (2 * ℓ)} {u : NodeId (2 ^ r) j.val} {a : Fin (2 ^ r)}
    (hpos : edgeActivated M ⟨j, Fin.snoc u a⟩ x)
    (hneg : ∀ b, b ≠ a → ¬ edgeActivated M ⟨j, Fin.snoc u b⟩ x) :
    activatedChildren M j u x = {a} := by
  ext b
  simp only [mem_activatedChildren, mem_singleton]
  exact ⟨fun hb => by_contra fun hne => hneg b hne hb, fun h => h ▸ hpos⟩

/-- Completeness invariant of `stopWalk`: any tree `M` satisfying the positive/negative edge
constraints of a valid stopping record `s` reproduces `s`. -/
theorem stopWalk_eq_of_consistent {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (x : BitString n) (s : StopInfo (2 ^ r) ℓ)
    (hpos : ∀ e, pointPosOfStop s e → edgeActivated M e x)
    (hneg : ∀ e, pointNegOfStop s e → ¬ edgeActivated M e x)
    (hord : ∀ j u a₁ a₂, s = .multi j u a₁ a₂ → a₁ < a₂) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ) (u : NodeId (2 ^ r) k),
      (match s with
        | .leaf w => u = nodePrefix w k (by omega)
        | .zero j₀ w => ∃ h : k ≤ j₀.val, u = prefixOf w k h
        | .multi j₀ w _ _ => ∃ h : k ≤ j₀.val, u = prefixOf w k h) →
      stopWalk M x rem k hk u = s
  | 0, k, hk, u, hpre => by
    have hk2 : k = 2 * ℓ := by omega
    subst hk2
    cases s with
    | leaf w =>
      simp only [stopWalk, StopInfo.leaf.injEq]
      funext i
      simpa [nodePrefix] using congrFun hpre i
    | zero j₀ w =>
      obtain ⟨h, _⟩ := hpre
      omega
    | multi j₀ w _ _ =>
      obtain ⟨h, _⟩ := hpre
      omega
  | rem + 1, k, hk, u, hpre => by
    have hlt : k < 2 * ℓ := by omega
    set j : Fin (2 * ℓ) := ⟨k, hlt⟩
    cases s with
    | leaf w =>
      have hsnoc : Fin.snoc u (w j) = nodePrefix w (k + 1) hlt := by
        dsimp only [j]
        rw [hpre]
        exact snoc_nodePrefix w k hlt
      have hact : activatedChildren M j u x = {w j} :=
        activatedChildren_eq_singleton_of_sound
          (hpos ⟨j, Fin.snoc u (w j)⟩ hsnoc)
          (fun b hne => hneg ⟨j, Fin.snoc u b⟩
            ⟨funext fun i => by simp [hpre, Fin.init], by simpa using hne⟩)
      rw [stopWalk_unique_step M x hk u (w j) hact]
      exact stopWalk_eq_of_consistent M x (.leaf w) hpos hneg hord rem (k + 1) (by omega)
        (Fin.snoc u (w j)) hsnoc
    | zero j₀ w =>
      obtain ⟨hle, hu⟩ := hpre
      rcases eq_or_lt_of_le hle with hjk | hjk
      · have hjeq : j = j₀ := Fin.ext hjk
        subst hjeq
        have hu' : u = w := funext fun i => by simpa [prefixOf] using congrFun hu i
        subst hu'
        rw [stopWalk]
        set act := activatedChildren M ⟨k, hlt⟩ u x
        have h0 : #act = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro a ha
          exact hneg ⟨j, Fin.snoc u a⟩ (Or.inr ⟨rfl, funext fun i => by simp [Fin.init]⟩)
            (mem_activatedChildren.1 ha)
        rw [dite_eq_left h0]
      · have hact : activatedChildren M j u x = {w ⟨k, hjk⟩} :=
          activatedChildren_eq_singleton_of_sound
            (hpos ⟨j, Fin.snoc u (w ⟨k, hjk⟩)⟩ ⟨hjk, by rw [hu, snoc_prefixOf]⟩)
            (fun b hne => hneg ⟨j, Fin.snoc u b⟩
              (Or.inl ⟨hjk, funext fun i => by simp [hu, Fin.init], by simpa using hne⟩))
        rw [stopWalk_unique_step M x hk u (w ⟨k, hjk⟩) hact]
        exact stopWalk_eq_of_consistent M x (.zero j₀ w) hpos hneg hord rem (k + 1) (by omega)
          (Fin.snoc u (w ⟨k, hjk⟩)) ⟨hjk, by rw [hu, snoc_prefixOf]⟩
    | multi j₀ w a₁ a₂ =>
      obtain ⟨hle, hu⟩ := hpre
      have ha12 : a₁ < a₂ := hord j₀ w a₁ a₂ rfl
      rcases eq_or_lt_of_le hle with hjk | hjk
      · have hjeq : j = j₀ := Fin.ext hjk
        subst hjeq
        have hu' : u = w := funext fun i => by simpa [prefixOf] using congrFun hu i
        subst hu'
        exact stopWalk_multi_step M x hk u ha12
          (mem_activatedChildren.2 (hpos ⟨j, Fin.snoc u a₁⟩ (Or.inr ⟨rfl, Or.inl rfl⟩)))
          (mem_activatedChildren.2 (hpos ⟨j, Fin.snoc u a₂⟩ (Or.inr ⟨rfl, Or.inr rfl⟩)))
          fun a hlt2 hne1 ha =>
            hneg ⟨j, Fin.snoc u a⟩ (Or.inr ⟨rfl, funext fun i => by simp [Fin.init],
              by simpa using hlt2, by simpa using hne1⟩) (mem_activatedChildren.1 ha)
      · have hact : activatedChildren M j u x = {w ⟨k, hjk⟩} :=
          activatedChildren_eq_singleton_of_sound
            (hpos ⟨j, Fin.snoc u (w ⟨k, hjk⟩)⟩ (Or.inl ⟨hjk, by rw [hu, snoc_prefixOf]⟩))
            (fun b hne => hneg ⟨j, Fin.snoc u b⟩
              (Or.inl ⟨hjk, funext fun i => by simp [hu, Fin.init], by simpa using hne⟩))
        rw [stopWalk_unique_step M x hk u (w ⟨k, hjk⟩) hact]
        exact stopWalk_eq_of_consistent M x (.multi j₀ w a₁ a₂) hpos hneg hord rem (k + 1)
          (by omega) (Fin.snoc u (w ⟨k, hjk⟩)) ⟨hjk, by rw [hu, snoc_prefixOf]⟩

private theorem stopWalk_multi_lt {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ) (x : BitString n) :
    ∀ (rem k : ℕ) (hk : k + rem = 2 * ℓ) (u : NodeId (2 ^ r) k) (j : Fin (2 * ℓ))
      (w : NodeId (2 ^ r) j.val) (a₁ a₂ : Fin (2 ^ r)),
      stopWalk M x rem k hk u = .multi j w a₁ a₂ → a₁ < a₂
  | 0, k, hk, u, _, _, _, _, h => by simp [stopWalk] at h
  | rem + 1, k, hk, u, j, w, a₁, a₂, h => by
    rw [stopWalk] at h
    set act := activatedChildren M ⟨k, by omega⟩ u x
    by_cases h0 : #act = 0
    · rw [dite_eq_left h0] at h; cases h
    · rw [dite_eq_right h0] at h
      by_cases h1 : #act = 1
      · rw [dite_eq_left h1] at h
        exact stopWalk_multi_lt M x rem (k + 1) (by omega) _ j w a₁ a₂ h
      · rw [dite_eq_right h1] at h
        set m₁ := act.min' (Finset.card_pos.1 (by omega))
        have h2pos : (act.erase m₁).Nonempty := Finset.card_pos.1 (by
          rw [card_erase_of_mem (Finset.min'_mem _ _)]; omega)
        cases h
        have hmem := mem_erase.1 (Finset.min'_mem (act.erase m₁) h2pos)
        exact lt_of_le_of_ne (Finset.min'_le _ _ hmem.2) hmem.1.symm

/-- Single-point characterization of `stopInfo`: `M` produces the exact same `stopInfo` on `x`
as `M₀` iff `M` activates every edge in `pointPos M₀ x` and deactivates every edge in
`pointNeg M₀ x`. -/
theorem stopInfo_eq_iff {n r ℓ : ℕ} (M M₀ : MultiplexerTree n r ℓ) (x : BitString n) :
    stopInfo M x = stopInfo M₀ x ↔
      (∀ e, pointPos M₀ x e → edgeActivated M e x) ∧
      (∀ e, pointNeg M₀ x e → ¬ edgeActivated M e x) := by
  constructor
  · intro heq
    have hs := pointPos_neg_sound M x
    simpa [pointPos, pointNeg, heq] using hs
  · rintro ⟨hpos, hneg⟩
    refine stopWalk_eq_of_consistent M x (stopInfo M₀ x) hpos hneg
      (fun j w a₁ a₂ hm => stopWalk_multi_lt M₀ x (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0 j w a₁ a₂ hm)
      (2 * ℓ) 0 (Nat.zero_add _) Fin.elim0 ?_
    cases stopInfo M₀ x with
    | leaf w => exact (nodePrefix_zero w).symm
    | zero j₀ w => exact ⟨Nat.zero_le _, funext fun i => Fin.elim0 i⟩
    | multi j₀ w _ _ => exact ⟨Nat.zero_le _, funext fun i => Fin.elim0 i⟩

/-- Stronger-oracle outcome `O = (Q, P, R, ρ)` collected over a query set `Q`
([Chen et al., Section 3.4][ChenChenCuiPiresStockwell2025]). -/
@[ext]
structure QueryOutcome (n r ℓ : ℕ) where
  /-- Queried hypercube points. -/
  queries : Finset (BitString n)
  /-- Positive query set `P_e ⊆ Q` for each tree edge `e`. -/
  posSet : EdgeId (2 ^ r) ℓ → Finset (BitString n)
  /-- Negative query set `R_e ⊆ Q` for each tree edge `e`. -/
  negSet : EdgeId (2 ^ r) ℓ → Finset (BitString n)
  /-- Recorded leaf values `ρ_u(x)` for `x ∈ P_u` (`false` outside `P_u`). -/
  leafVal : LeafId (2 ^ r) ℓ → BitString n → Bool

open scoped Classical in
/-- The stronger-oracle outcome of `(M, H)` on query set `Q` (`1 ≤ ℓ`). -/
@[expose] noncomputable def outcomeOf {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (Q : Finset (BitString n)) :
    QueryOutcome n r ℓ where
  queries := Q
  posSet e := Q.filter fun x => pointPos M x e
  negSet e := Q.filter fun x => pointNeg M x e
  leafVal u x := if x ∈ Q ∧ pointPos M x (leafEdge hℓ u) then H u x else false

/-- Per-edge consistency of a raw edge label `v : Fin r → Fin n` with outcome `O` at edge `e`. -/
@[expose] def edgeLabelConsistent {n r ℓ : ℕ} (e : EdgeId (2 ^ r) ℓ) (v : Fin r → Fin n)
    (O : QueryOutcome n r ℓ) : Prop :=
  (∀ x ∈ O.posSet e, ∀ m : Fin r, x (v m) = targetBit e.1.val) ∧
    (∀ x ∈ O.negSet e, ¬ ∀ m : Fin r, x (v m) = targetBit e.1.val)

/-- Leaf-function consistency of `H` with outcome `O` (`1 ≤ ℓ`). -/
@[expose] def leafConsistent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (O : QueryOutcome n r ℓ) : Prop :=
  ∀ u : LeafId (2 ^ r) ℓ, ∀ x ∈ O.posSet (leafEdge hℓ u), H u x = O.leafVal u x

/-- Full product consistency of `(M, H)` with outcome `O`
([Chen et al., Section 3.4, Fact 11][ChenChenCuiPiresStockwell2025]). -/
@[expose] def outcomeConsistent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (O : QueryOutcome n r ℓ) : Prop :=
  (∀ e : EdgeId (2 ^ r) ℓ, edgeLabelConsistent e (M.label e) O) ∧ leafConsistent hℓ H O

/-- **Fact 11** ([Chen et al., Section 3.4][ChenChenCuiPiresStockwell2025]): `(M, H)` yields the
same stronger-oracle outcome on `Q` as `(M₀, H₀)` iff `(M, H)` satisfies the independent per-edge
and per-leaf consistency constraints of `O = outcomeOf hℓ M₀ H₀ Q`. -/
theorem outcomeOf_eq_iff_consistent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (M M₀ : MultiplexerTree n r ℓ) (H H₀ : LeafId (2 ^ r) ℓ → BitString n → Bool)
    (Q : Finset (BitString n)) :
    outcomeOf hℓ M H Q = outcomeOf hℓ M₀ H₀ Q ↔
      outcomeConsistent hℓ M H (outcomeOf hℓ M₀ H₀ Q) := by
  classical
  constructor
  · intro heq
    have hpos_eq : ∀ e, (outcomeOf hℓ M H Q).posSet e = (outcomeOf hℓ M₀ H₀ Q).posSet e :=
      fun e => congrFun (congrArg QueryOutcome.posSet heq) e
    have hneg_eq : ∀ e, (outcomeOf hℓ M H Q).negSet e = (outcomeOf hℓ M₀ H₀ Q).negSet e :=
      fun e => congrFun (congrArg QueryOutcome.negSet heq) e
    have hl_eq : ∀ u x, (outcomeOf hℓ M H Q).leafVal u x = (outcomeOf hℓ M₀ H₀ Q).leafVal u x :=
      fun u x => congrFun (congrFun (congrArg QueryOutcome.leafVal heq) u) x
    refine ⟨fun e => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun u x hx => ?_⟩
    · rw [← hpos_eq e] at hx
      exact (pointPos_neg_sound M x).1 e (mem_filter.1 hx).2
    · rw [← hneg_eq e] at hx
      exact (pointPos_neg_sound M x).2 e (mem_filter.1 hx).2
    · rw [← hpos_eq] at hx
      have hx' := mem_filter.1 hx
      rw [← hl_eq u x]
      simp [outcomeOf, hx'.1, hx'.2]
  · rintro ⟨hedge, hleaf⟩
    have hstop : ∀ x ∈ Q, stopInfo M x = stopInfo M₀ x := fun x hx =>
      (stopInfo_eq_iff M M₀ x).2
        ⟨fun e hp => (hedge e).1 x (mem_filter.2 ⟨hx, hp⟩),
         fun e hn => (hedge e).2 x (mem_filter.2 ⟨hx, hn⟩)⟩
    apply QueryOutcome.ext
    · rfl
    · funext e
      ext x
      simp only [outcomeOf, mem_filter]
      exact and_congr_right fun hx => by simp [pointPos, hstop x hx]
    · funext e
      ext x
      simp only [outcomeOf, mem_filter]
      exact and_congr_right fun hx => by simp [pointNeg, hstop x hx]
    · funext u x
      simp only [outcomeOf]
      by_cases hx : x ∈ Q ∧ pointPos M₀ x (leafEdge hℓ u)
      · have hxM : x ∈ Q ∧ pointPos M x (leafEdge hℓ u) :=
          ⟨hx.1, by simpa [pointPos, hstop x hx.1] using hx.2⟩
        rw [ite_eq_left hxM, ite_eq_left hx]
        have hl := hleaf u x (mem_filter.2 hx)
        simpa [outcomeOf, hx] using hl
      · have hxM : ¬ (x ∈ Q ∧ pointPos M x (leafEdge hℓ u)) := fun h =>
          hx ⟨h.1, by simpa [pointPos, hstop x h.1] using h.2⟩
        rw [ite_eq_right hxM, ite_eq_right hx]

/-- Any `(M, H)` consistent with `outcomeOf hℓ M₀ H₀ Q` agrees with `multilevelTalagrand M₀ H₀` at
every query `x ∈ Q`. -/
theorem multilevelTalagrand_eq_of_outcomeConsistent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {M M₀ : MultiplexerTree n r ℓ} {H H₀ : LeafId (2 ^ r) ℓ → BitString n → Bool}
    {Q : Finset (BitString n)} (hcon : outcomeConsistent hℓ M H (outcomeOf hℓ M₀ H₀ Q))
    {x : BitString n} (hx : x ∈ Q) :
    multilevelTalagrand M H x = multilevelTalagrand M₀ H₀ x := by
  classical
  have hstop : stopInfo M x = stopInfo M₀ x := (stopInfo_eq_iff M M₀ x).2
    ⟨fun e hp => (hcon.1 e).1 x (mem_filter.2 ⟨hx, hp⟩),
     fun e hn => (hcon.1 e).2 x (mem_filter.2 ⟨hx, hn⟩)⟩
  have hmap : multiplexerMap M x = multiplexerMap M₀ x := by
    rw [← outcomeOfStop_stopInfo, ← outcomeOfStop_stopInfo, hstop]
  unfold multilevelTalagrand
  rw [hmap]
  split_ifs
  · rfl
  · rfl
  · cases hmx : multiplexerMap M₀ x with
    | zeroStar => rfl
    | oneStar => rfl
    | leaf u =>
      have hs0 : stopInfo M₀ x = .leaf u := by
        cases hst : stopInfo M₀ x with
        | leaf w =>
          have hmw : multiplexerMap M₀ x = .leaf w := by
            rw [← outcomeOfStop_stopInfo, hst]
            rfl
          rw [hmx] at hmw
          cases hmw
          rfl
        | zero j _ =>
          have hmw : multiplexerMap M₀ x = if targetBit j.val then .zeroStar else .oneStar := by
            rw [← outcomeOfStop_stopInfo, hst]
            rfl
          rw [hmx] at hmw
          cases htb : targetBit j.val <;> simp [htb] at hmw
        | multi j _ _ _ =>
          have hmw : multiplexerMap M₀ x = if targetBit j.val then .oneStar else .zeroStar := by
            rw [← outcomeOfStop_stopInfo, hst]
            rfl
          rw [hmx] at hmw
          cases htb : targetBit j.val <;> simp [htb] at hmw
      have hpos : pointPos M₀ x (leafEdge hℓ u) := by
        simp only [pointPos, hs0, pointPosOfStop, leafEdge, nodeEdge]
        funext i
        rfl
      have hl := hcon.2 u x (mem_filter.2 ⟨hx, hpos⟩)
      simpa [outcomeOf, hx, hpos] using hl

/-! ### Fact 12: Nesting and cardinality bounds on `posSet` -/

private theorem pointPosOfStop_parent {N ℓ : ℕ} (s : StopInfo N ℓ) {j : ℕ} (hj : j + 1 < 2 * ℓ)
    (v : NodeId N (j + 1)) (a : Fin N)
    (h : pointPosOfStop s ⟨⟨j + 1, hj⟩, Fin.snoc v a⟩) :
    pointPosOfStop s ⟨⟨j, by omega⟩, v⟩ := by
  cases s with
  | leaf u =>
    simp only [pointPosOfStop] at h ⊢
    funext i
    simpa [Fin.snoc_castSucc, nodePrefix] using congrFun h i.castSucc
  | zero j₀ u =>
    simp only [pointPosOfStop] at h ⊢
    obtain ⟨hlt, heq⟩ := h
    refine ⟨by omega, funext fun i => ?_⟩
    simpa [Fin.snoc_castSucc, prefixOf] using congrFun heq i.castSucc
  | multi j₀ u a₁ a₂ =>
    simp only [pointPosOfStop] at h ⊢
    rcases h with ⟨hlt, heq⟩ | ⟨heqJ, heq | heq⟩
    · refine Or.inl ⟨by omega, funext fun i => ?_⟩
      simpa [Fin.snoc_castSucc, prefixOf] using congrFun heq i.castSucc
    · have hj0 : j + 1 = j₀.val := congrArg Fin.val heqJ
      refine Or.inl ⟨by omega, funext fun i => ?_⟩
      have hi := congrFun heq i.castSucc
      have hv : v i = Fin.snoc (α := fun _ => Fin N) u a₁
          (⟨i.val, by omega⟩ : Fin j₀.val).castSucc := by
        simpa [Fin.snoc_castSucc, Fin.cast] using hi
      rw [hv, Fin.snoc_castSucc]; rfl
    · have hj0 : j + 1 = j₀.val := congrArg Fin.val heqJ
      refine Or.inl ⟨by omega, funext fun i => ?_⟩
      have hi := congrFun heq i.castSucc
      have hv : v i = Fin.snoc (α := fun _ => Fin N) u a₂
          (⟨i.val, by omega⟩ : Fin j₀.val).castSucc := by
        simpa [Fin.snoc_castSucc, Fin.cast] using hi
      rw [hv, Fin.snoc_castSucc]; rfl

open scoped Classical in
private theorem card_filter_pointPosOfStop_children_le_two {N ℓ : ℕ} (s : StopInfo N ℓ)
    (j : Fin (2 * ℓ)) (v : NodeId N j.val) :
    #{a : Fin N | pointPosOfStop s ⟨j, Fin.snoc v a⟩} ≤ 2 := by
  cases s with
  | leaf u =>
    refine (card_le_card (t := {u j}) fun a ha => ?_).trans (by simp)
    have hp := (mem_filter.1 ha).2
    simp only [pointPosOfStop] at hp
    have hl := congrFun hp (Fin.last j.val)
    simp only [Fin.snoc_last, nodePrefix_apply] at hl
    exact mem_singleton.2 hl
  | zero j₀ u =>
    by_cases hlt : j.val < j₀.val
    · refine (card_le_card (t := {u ⟨j.val, hlt⟩}) fun a ha => ?_).trans (by simp)
      obtain ⟨_, hp⟩ := (mem_filter.1 ha).2
      have hl := congrFun hp (Fin.last j.val)
      simp only [Fin.snoc_last, prefixOf_apply] at hl
      exact mem_singleton.2 hl
    · have hempty : (univ.filter fun a : Fin N =>
          pointPosOfStop (.zero j₀ u) ⟨j, Fin.snoc v a⟩) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro a ha; obtain ⟨h, _⟩ := (mem_filter.1 ha).2; exact hlt h
      rw [hempty, card_empty]; omega
  | multi j₀ u a₁ a₂ =>
    by_cases hlt : j.val < j₀.val
    · refine (card_le_card (t := {u ⟨j.val, hlt⟩}) fun a ha => ?_).trans (by simp)
      have hp := (mem_filter.1 ha).2
      simp only [pointPosOfStop] at hp
      rcases hp with ⟨_, hp⟩ | ⟨heq, _⟩
      · have hl := congrFun hp (Fin.last j.val)
        simp only [Fin.snoc_last, prefixOf_apply] at hl
        exact mem_singleton.2 hl
      · exact absurd (congrArg Fin.val heq) (by omega)
    · by_cases heq : j = j₀
      · subst heq
        refine (card_le_card (t := {a₁, a₂}) fun a ha => ?_).trans card_le_two
        rcases (mem_filter.1 ha).2 with ⟨h, _⟩ | ⟨_, hp | hp⟩
        · exact absurd h hlt
        · have hl := congrFun hp (Fin.last j.val)
          simp only [Fin.snoc_last, Function.comp_apply, Fin.cast_refl, id_eq] at hl; simp [hl]
        · have hl := congrFun hp (Fin.last j.val)
          simp only [Fin.snoc_last, Function.comp_apply, Fin.cast_refl, id_eq] at hl; simp [hl]
      · have hempty : (univ.filter fun a : Fin N =>
            pointPosOfStop (.multi j₀ u a₁ a₂) ⟨j, Fin.snoc v a⟩) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro a ha
          rcases (mem_filter.1 ha).2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hlt h
          · exact heq h
        rw [hempty, card_empty]; omega

open scoped Classical in
/-- Each single query's stopping record `s` puts positive constraints on at most `2 * ℓ + 1` edges
(at most one edge per level, plus one extra witness edge at a `.multi` stopping level). -/
theorem card_filter_pointPosOfStop_le {N ℓ : ℕ} (s : StopInfo N ℓ) :
    #{e : EdgeId N ℓ | pointPosOfStop s e} ≤ 2 * ℓ + 1 := by
  have hsplit : #{e : EdgeId N ℓ | pointPosOfStop s e} =
      ∑ j : Fin (2 * ℓ), #{v : NodeId N (j.val + 1) | pointPosOfStop s ⟨j, v⟩} := by
    simp only [card_filter, Fintype.sum_sigma]
  rw [hsplit]
  cases s with
  | leaf u =>
    have hle : ∀ j : Fin (2 * ℓ), #{v : NodeId N (j.val + 1) |
        pointPosOfStop (.leaf u) ⟨j, v⟩} ≤ 1 := fun j =>
      (card_le_card (t := {nodePrefix u (j.val + 1) j.isLt}) fun v hv => by
        have hp : pointPosOfStop (.leaf u) ⟨j, v⟩ := (mem_filter.1 hv).2
        exact mem_singleton.2 hp).trans (by simp)
    exact (Finset.sum_le_sum fun j _ => hle j).trans (by simp)
  | zero j₀ u =>
    have hle : ∀ j : Fin (2 * ℓ), #{v : NodeId N (j.val + 1) |
        pointPosOfStop (.zero j₀ u) ⟨j, v⟩} ≤ 1 := fun j => by
      by_cases hlt : j.val < j₀.val
      · exact (card_le_card (t := {prefixOf u (j.val + 1) hlt}) fun v hv => by
          obtain ⟨_, hp⟩ := (mem_filter.1 hv).2
          exact mem_singleton.2 hp).trans (by simp)
      · have he : (univ.filter fun v : NodeId N (j.val + 1) =>
            pointPosOfStop (.zero j₀ u) ⟨j, v⟩) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨h, _⟩ := (mem_filter.1 hv).2
          exact hlt h
        rw [he, card_empty]
        omega
    exact (Finset.sum_le_sum fun j _ => hle j).trans (by simp)
  | multi j₀ u a₁ a₂ =>
    have hle : ∀ j : Fin (2 * ℓ), #{v : NodeId N (j.val + 1) |
        pointPosOfStop (.multi j₀ u a₁ a₂) ⟨j, v⟩} ≤ if j = j₀ then 2 else 1 := fun j => by
      by_cases heq : j = j₀
      · subst heq
        rw [ite_eq_left rfl]
        refine (card_le_card (t := {Fin.snoc u a₁, Fin.snoc u a₂}) fun v hv => ?_).trans card_le_two
        have hp := (mem_filter.1 hv).2
        simp only [pointPosOfStop] at hp
        rcases hp with ⟨h, _⟩ | ⟨_, hp | hp⟩
        · omega
        · simp [hp]
        · simp [hp]
      · rw [ite_eq_right heq]
        by_cases hlt : j.val < j₀.val
        · refine (card_le_card (t := {prefixOf u (j.val + 1) hlt}) fun v hv => ?_).trans (by simp)
          rcases (mem_filter.1 hv).2 with ⟨_, hp⟩ | ⟨h, _⟩
          · exact mem_singleton.2 hp
          · exact absurd h heq
        · have he : (univ.filter fun v : NodeId N (j.val + 1) =>
              pointPosOfStop (.multi j₀ u a₁ a₂) ⟨j, v⟩) = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro v hv
            rcases (mem_filter.1 hv).2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hlt h
            · exact heq h
          rw [he, card_empty]
          omega
    refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
    have hrewrite : ∀ j : Fin (2 * ℓ),
        (if j = j₀ then (2 : ℕ) else 1) = 1 + if j = j₀ then 1 else 0 := fun j => by
      split_ifs <;> rfl
    simp_rw [hrewrite, Finset.sum_add_distrib]
    simp

/-- **Fact 12(1)**: child `posSet` is always a subset of its parent edge's `posSet`. -/
theorem posSet_child_subset_parent {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (Q : Finset (BitString n))
    {j : ℕ} (hj : j + 1 < 2 * ℓ) (v : NodeId (2 ^ r) (j + 1)) (a : Fin (2 ^ r)) :
    (outcomeOf hℓ M H Q).posSet ⟨⟨j + 1, hj⟩, Fin.snoc v a⟩ ⊆
      (outcomeOf hℓ M H Q).posSet ⟨⟨j, by omega⟩, v⟩ := fun x hx => by
  classical
  obtain ⟨hxQ, hp⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hxQ, pointPosOfStop_parent (stopInfo M x) hj v a hp⟩

/-- Every leaf `u` in the subtree rooted at `(k + 1, v)` has its leaf-edge `posSet` contained in
the `posSet` of the edge entering `(k + 1, v)`. -/
theorem posSet_leafEdge_subset_of_nodePrefix {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool)
    (Q : Finset (BitString n)) {k : ℕ} (hk : k < 2 * ℓ) (v : NodeId (2 ^ r) (k + 1))
    {u : LeafId (2 ^ r) ℓ} (hu : nodePrefix u (k + 1) hk = v) :
    (outcomeOf hℓ M H Q).posSet (leafEdge hℓ u) ⊆
      (outcomeOf hℓ M H Q).posSet ⟨⟨k, hk⟩, v⟩ := by
  suffices ∀ (d m : ℕ) (hml : m < 2 * ℓ) (hdm : k + d = m),
      (outcomeOf hℓ M H Q).posSet ⟨⟨m, hml⟩, nodePrefix u (m + 1) hml⟩ ⊆
        (outcomeOf hℓ M H Q).posSet ⟨⟨k, hk⟩, v⟩ by
    have h0 := this (2 * ℓ - 1 - k) (2 * ℓ - 1) (by omega) (by omega)
    have heq_leaf : leafEdge hℓ u =
        ⟨⟨2 * ℓ - 1, by omega⟩, nodePrefix u ((2 * ℓ - 1) + 1) (by omega)⟩ := by
      ext
      · rfl
      · exact heq_of_eq (funext fun i => rfl)
    rwa [heq_leaf]
  intro d
  induction d with
  | zero =>
    intro m hml hdm
    have hmk : m = k := by omega
    subst hmk
    have hveq : (⟨⟨m, hml⟩, nodePrefix u (m + 1) hml⟩ : EdgeId (2 ^ r) ℓ) = ⟨⟨m, hk⟩, v⟩ := by
      ext
      · rfl
      · exact heq_of_eq hu
    rw [hveq]
  | succ d ih =>
    intro m hml hdm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨k + d, by omega⟩
    have hstep := posSet_child_subset_parent hℓ M H Q hml
      (nodePrefix u (m' + 1) (by omega)) (u ⟨m' + 1, hml⟩)
    rw [snoc_nodePrefix u (m' + 1) hml] at hstep
    exact hstep.trans (ih m' (by omega) (by omega))

/-- **Fact 12(2)** (internal node): child `posSet` sizes sum to at most twice the parent's size. -/
theorem sum_card_posSet_children_le {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (Q : Finset (BitString n))
    {j : ℕ} (hj : j + 1 < 2 * ℓ) (v : NodeId (2 ^ r) (j + 1)) :
    ∑ a : Fin (2 ^ r), #((outcomeOf hℓ M H Q).posSet ⟨⟨j + 1, hj⟩, Fin.snoc v a⟩) ≤
      2 * #((outcomeOf hℓ M H Q).posSet ⟨⟨j, by omega⟩, v⟩) := by
  classical
  set P := (outcomeOf hℓ M H Q).posSet ⟨⟨j, by omega⟩, v⟩
  have hsub : ∀ a : Fin (2 ^ r), (outcomeOf hℓ M H Q).posSet ⟨⟨j + 1, hj⟩, Fin.snoc v a⟩ =
      P.filter fun x => pointPos M x ⟨⟨j + 1, hj⟩, Fin.snoc v a⟩ := fun a => by
    ext x
    simp only [mem_filter, outcomeOf, P]
    exact ⟨fun ⟨hxQ, hp⟩ => ⟨⟨hxQ, pointPosOfStop_parent (stopInfo M x) hj v a hp⟩, hp⟩,
      fun ⟨⟨hxQ, _⟩, hp⟩ => ⟨hxQ, hp⟩⟩
  simp_rw [hsub, card_filter]
  rw [Finset.sum_comm]
  calc ∑ x ∈ P, ∑ a : Fin (2 ^ r), (if pointPos M x ⟨⟨j + 1, hj⟩, Fin.snoc v a⟩ then 1 else 0)
      ≤ ∑ _x ∈ P, 2 := Finset.sum_le_sum fun x _ => by
        rw [← card_filter]
        exact card_filter_pointPosOfStop_children_le_two (stopInfo M x) ⟨j + 1, hj⟩ v
    _ = 2 * #P := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `nodeEdge`-indexed form of `sum_card_posSet_children_le` for any `1 ≤ k < 2 * ℓ`. -/
theorem sum_card_posSet_children_nodeEdge_le {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool)
    (Q : Finset (BitString n)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * ℓ) (v : NodeId (2 ^ r) k) :
    ∑ a : Fin (2 ^ r), #((outcomeOf hℓ M H Q).posSet ⟨⟨k, hk2⟩, Fin.snoc v a⟩) ≤
      2 * #((outcomeOf hℓ M H Q).posSet (nodeEdge hk1 hk2.le v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have heq : nodeEdge hk1 hk2.le v = (⟨⟨m, by omega⟩, v⟩ : EdgeId (2 ^ r) ℓ) := by
    ext
    · simp [nodeEdge]
    · exact heq_of_eq (funext fun i => rfl)
  rw [heq]
  exact sum_card_posSet_children_le hℓ M H Q hk2 v

/-- **Fact 12(2)** (root): level-0 `posSet` sizes sum to at most `2 * #Q`. -/
theorem sum_card_posSet_root_le {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (Q : Finset (BitString n)) :
    ∑ a : Fin (2 ^ r), #((outcomeOf hℓ M H Q).posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) ≤
      2 * #Q := by
  classical
  simp_rw [outcomeOf, card_filter]
  rw [Finset.sum_comm]
  calc ∑ x ∈ Q, ∑ a : Fin (2 ^ r),
        (if pointPos M x ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩ then 1 else 0)
      ≤ ∑ _x ∈ Q, 2 := Finset.sum_le_sum fun x _ => by
        rw [← card_filter]
        exact card_filter_pointPosOfStop_children_le_two (stopInfo M x) ⟨0, by omega⟩ Fin.elim0
    _ = 2 * #Q := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Fact 12(3)**: at most `(2 * ℓ + 1) * #Q` tree edges have nonempty `posSet`. -/
theorem card_nonempty_posSet_le {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (M : MultiplexerTree n r ℓ)
    (H : LeafId (2 ^ r) ℓ → BitString n → Bool) (Q : Finset (BitString n)) :
    #{e : EdgeId (2 ^ r) ℓ | ((outcomeOf hℓ M H Q).posSet e).Nonempty} ≤ (2 * ℓ + 1) * #Q := by
  classical
  calc #{e : EdgeId (2 ^ r) ℓ | ((outcomeOf hℓ M H Q).posSet e).Nonempty}
      = ∑ _e ∈ univ.filter
          (fun e : EdgeId (2 ^ r) ℓ => ((outcomeOf hℓ M H Q).posSet e).Nonempty), 1 := by simp
    _ ≤ ∑ e : EdgeId (2 ^ r) ℓ, #((outcomeOf hℓ M H Q).posSet e) :=
        (Finset.sum_le_sum fun e he => Nat.succ_le_of_lt (card_pos.2 (mem_filter.1 he).2)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    _ = ∑ x ∈ Q, #{e : EdgeId (2 ^ r) ℓ | pointPos M x e} := by
        simp_rw [outcomeOf, card_filter]
        rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ Q, (2 * ℓ + 1) :=
        Finset.sum_le_sum fun x _ => card_filter_pointPosOfStop_le (stopInfo M x)
    _ = (2 * ℓ + 1) * #Q := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 2: Common coordinates, dangerous sets, Smoothing Lemma, and Lemma 19 -/

/-- Coordinates agreed upon with bit `b` by every string in `S` (`A_{u, b}`). -/
@[expose] def commonCoords {n : ℕ} (S : Finset (BitString n)) (b : Bool) : Finset (Fin n) :=
  univ.filter fun i => ∀ x ∈ S, x i = b

/-- Coordinates where two strings in `S` disagree (`D_u`; empty when `#S ≤ 1`). -/
@[expose] def dangerousSet {n : ℕ} (S : Finset (BitString n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i

/-- Union of leaf dangerous sets `D_u` over all leaves `u` (`B_ε`). -/
@[expose] def totalDangerousSet {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (O : QueryOutcome n r ℓ) :
    Finset (Fin n) :=
  univ.biUnion fun u : LeafId (2 ^ r) ℓ => dangerousSet (O.posSet (leafEdge hℓ u))

/-- Union of leaf dangerous sets `D_w` over all leaves `w` in the subtree rooted at `(k, v)`. -/
@[expose] def subtreeDangerousSet {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (O : QueryOutcome n r ℓ)
    (k : ℕ) (hk : k ≤ 2 * ℓ) (v : NodeId (2 ^ r) k) : Finset (Fin n) :=
  (univ.filter fun u : LeafId (2 ^ r) ℓ => nodePrefix u k hk = v).biUnion fun u =>
    dangerousSet (O.posSet (leafEdge hℓ u))

/-- **Good outcome** ([Chen et al., Section 4, Definition 18][ChenChenCuiPiresStockwell2025]):
every nonempty edge `e` retains at least `n / 2 - |P_e| * K'` common `targetBit e.1` coordinates,
and every leaf's recorded `leafVal` is constant on its `posSet`. -/
@[expose] def IsGoodOutcome {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (K' : ℕ) (O : QueryOutcome n r ℓ) : Prop :=
  (∀ e : EdgeId (2 ^ r) ℓ, (O.posSet e).Nonempty →
    n / 2 ≤ #(commonCoords (O.posSet e) (targetBit e.1.val)) + #(O.posSet e) * K') ∧
  (∀ u : LeafId (2 ^ r) ℓ, ∀ x ∈ O.posSet (leafEdge hℓ u), ∀ y ∈ O.posSet (leafEdge hℓ u),
    O.leafVal u x = O.leafVal u y)

/-- Unified **Claims 21–22** ([Chen et al., Section 4.1][ChenChenCuiPiresStockwell2025]): on any
nonempty middle-band query set `S`, a lower bound on `commonCoords S b` yields a quadratic lower
bound on the opposite parity `commonCoords S (!b)`. -/
theorem card_commonCoords_not_ge {n r K' : ℕ} {S : Finset (BitString n)} (hS : S.Nonempty)
    (hmid : ∀ x ∈ S, inMiddleBand n r x) (hK : r + 1 ≤ K') (b : Bool)
    (hb : n / 2 ≤ #(commonCoords S b) + #S * K') :
    n / 2 ≤ #(commonCoords S (!b)) + #S ^ 2 * (2 * K') := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hcount : ∀ (z : BitString n), inMiddleBand n r z →
      n / 2 - r ≤ #{i : Fin n | z i = !b} ∧ #{i : Fin n | z i = b} ≤ n / 2 + r + 1 := fun z hz => by
    have hwt : #{i : Fin n | z i = true} = weight z := rfl
    have hw1 := hz.1; have hw2 := hz.2
    cases b
    · simp only [Bool.not_false, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, hwt]
      exact ⟨hw1, by omega⟩
    · simp only [Bool.not_true, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, hwt]
      exact ⟨by omega, by omega⟩
  have hdiff_le : ∀ y ∈ S, #{i : Fin n | x₀ i = !b ∧ y i = b} ≤ #S * K' + r + 1 := fun y hy => by
    have hdisj :
        Disjoint (univ.filter fun i : Fin n => x₀ i = !b ∧ y i = b) (commonCoords S b) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (mem_filter.1 hi1).2.1
      have h2 := (mem_filter.1 hi2).2 x₀ hx₀
      cases b <;> simp [h1] at h2
    have hsub : (univ.filter fun i : Fin n => x₀ i = !b ∧ y i = b) ∪ commonCoords S b ⊆
        univ.filter fun i : Fin n => y i = b := fun i hi => by
      rcases mem_union.1 hi with h1 | h2
      · exact mem_filter.2 ⟨mem_univ i, (mem_filter.1 h1).2.2⟩
      · exact mem_filter.2 ⟨mem_univ i, (mem_filter.1 h2).2 y hy⟩
    have hcard : #{i : Fin n | x₀ i = !b ∧ y i = b} + #(commonCoords S b) ≤
        #{i : Fin n | y i = b} := by
      finset_card [univ.filter fun i : Fin n => x₀ i = !b ∧ y i = b, commonCoords S b,
        univ.filter fun i : Fin n => y i = b]
    have hcy := (hcount y (hmid y hy)).2
    omega
  have hcov : (univ.filter fun i : Fin n => x₀ i = !b) ⊆
      commonCoords S (!b) ∪ (S.erase x₀).biUnion fun y =>
        univ.filter fun i : Fin n => x₀ i = !b ∧ y i = b := fun i hi => by
    have hxi : x₀ i = !b := (mem_filter.1 hi).2
    by_cases hall : ∀ y ∈ S, y i = !b
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ i, hall⟩)
    · push Not at hall
      obtain ⟨y, hyS, hyne⟩ := hall
      have hyb : y i = b := by cases b <;> cases h : y i <;> simp_all
      have hyx : y ≠ x₀ := fun h => by subst h; cases b <;> simp [hxi] at hyb
      exact mem_union_right _ (mem_biUnion.2 ⟨y, mem_erase.2 ⟨hyx, hyS⟩,
        mem_filter.2 ⟨mem_univ i, hxi, hyb⟩⟩)
  have hcard_cov : #{i : Fin n | x₀ i = !b} ≤
      #(commonCoords S (!b)) + (#S - 1) * (#S * K' + r + 1) := by
    calc #{i : Fin n | x₀ i = !b}
        ≤ #(commonCoords S (!b)) +
            #((S.erase x₀).biUnion fun y => univ.filter fun i : Fin n => x₀ i = !b ∧ y i = b) :=
          (card_le_card hcov).trans (card_union_le _ _)
      _ ≤ #(commonCoords S (!b)) + ∑ y ∈ S.erase x₀, #{i : Fin n | x₀ i = !b ∧ y i = b} :=
          Nat.add_le_add_left card_biUnion_le _
      _ ≤ #(commonCoords S (!b)) + ∑ _y ∈ S.erase x₀, (#S * K' + r + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun y hy => hdiff_le y (mem_of_mem_erase hy)) _
      _ = #(commonCoords S (!b)) + (#S - 1) * (#S * K' + r + 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_erase_of_mem hx₀]
  have hx0_lo := (hcount x₀ (hmid x₀ hx₀)).1
  have hS1 : 1 ≤ #S := card_pos.2 ⟨x₀, hx₀⟩
  have hquad : r + (#S - 1) * (#S * K' + r + 1) ≤ #S ^ 2 * (2 * K') := by
    have hstep1 : (#S - 1) * (#S * K' + r + 1) ≤ (#S - 1) * (#S * K' + K') :=
      Nat.mul_le_mul_left _ (by omega)
    have hstep2 : r + (#S - 1) * (#S * K' + K') ≤ #S * (#S * K' + K') := by
      have : r ≤ #S * K' + K' := by nlinarith
      have hmul : 1 * (#S * K' + K') + (#S - 1) * (#S * K' + K') = #S * (#S * K' + K') := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hS1]
      linarith
    have hstep3 : #S * (#S * K' + K') ≤ #S ^ 2 * (2 * K') := by
      have hS_sq : #S ≤ #S ^ 2 := by nlinarith
      calc #S * (#S * K' + K') = #S ^ 2 * K' + #S * K' := by ring
        _ ≤ #S ^ 2 * K' + #S ^ 2 * K' := Nat.add_le_add_left (Nat.mul_le_mul_right K' hS_sq) _
        _ = #S ^ 2 * (2 * K') := by ring
    omega
  omega

/-- Unified **Corollaries 24–25** ([Chen et al., Section 4.1][ChenChenCuiPiresStockwell2025]):
for any node `(k + 1, v)` at level `k + 1 ≥ 2` (edge `e` with parent edge `ePar`),
`|B_v| ≤ min (|P_e| ^ 2) |P_{ePar}| * (4 * K')`. -/
theorem card_subtreeDangerousSet_le_min {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ)
    (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool)
    {Q : Finset (BitString n)} (hmid : ∀ x ∈ Q, inMiddleBand n r x) (hK : r + 1 ≤ K')
    (hgood : IsGoodOutcome hℓ K' (outcomeOf hℓ M H Q))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * ℓ) (v : NodeId (2 ^ r) (k + 1)) :
    let O := outcomeOf hℓ M H Q
    let e : EdgeId (2 ^ r) ℓ := ⟨⟨k, hk2⟩, v⟩
    let ePar : EdgeId (2 ^ r) ℓ := nodeEdge hk1 hk2.le (Fin.init v)
    #(subtreeDangerousSet hℓ O (k + 1) hk2 v) ≤
      min (#(O.posSet e) ^ 2) (#(O.posSet ePar)) * (4 * K') := by
  classical
  dsimp only
  set O := outcomeOf hℓ M H Q
  set e : EdgeId (2 ^ r) ℓ := ⟨⟨k, hk2⟩, v⟩
  set ePar : EdgeId (2 ^ r) ℓ := nodeEdge hk1 hk2.le (Fin.init v)
  have hsub_par : O.posSet e ⊆ O.posSet ePar := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hePar : ePar = (⟨⟨m, by omega⟩, Fin.init v⟩ : EdgeId (2 ^ r) ℓ) := by
      ext
      · simp [ePar, nodeEdge]
      · exact heq_of_eq (funext fun i => rfl)
    have he : e = ⟨⟨m + 1, hk2⟩, Fin.snoc (Fin.init v) (v (Fin.last (m + 1)))⟩ := by
      ext
      · rfl
      · exact heq_of_eq (Fin.snoc_init_self v).symm
    rw [hePar, he]
    exact posSet_child_subset_parent hℓ M H Q hk2 (Fin.init v) (v (Fin.last (m + 1)))
  have hleaf_sub : ∀ u : LeafId (2 ^ r) ℓ, nodePrefix u (k + 1) hk2 = v →
      O.posSet (leafEdge hℓ u) ⊆ O.posSet e := fun u hu =>
    posSet_leafEdge_subset_of_nodePrefix hℓ M H Q hk2 v hu
  by_cases hPe : (O.posSet e).Nonempty
  · have hPpar : (O.posSet ePar).Nonempty := hPe.mono hsub_par
    have hsub_compl : subtreeDangerousSet hℓ O (k + 1) hk2 v ⊆
        (commonCoords (O.posSet e) (targetBit k) ∪ commonCoords (O.posSet e) (!targetBit k))ᶜ := by
      intro i hi
      obtain ⟨u, hu, hiD⟩ := mem_biUnion.1 hi
      obtain ⟨x, hx, y, hy, hxy⟩ := (mem_filter.1 hiD).2
      have hsubu := hleaf_sub u (mem_filter.1 hu).2
      rw [mem_compl, mem_union]
      rintro (h1 | h2)
      · exact hxy (((mem_filter.1 h1).2 x (hsubu hx)).trans ((mem_filter.1 h1).2 y (hsubu hy)).symm)
      · exact hxy (((mem_filter.1 h2).2 x (hsubu hx)).trans ((mem_filter.1 h2).2 y (hsubu hy)).symm)
    have hdisj : Disjoint (commonCoords (O.posSet e) (targetBit k))
        (commonCoords (O.posSet e) (!targetBit k)) := by
      obtain ⟨x₀, hx₀⟩ := hPe
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := ((mem_filter.1 h1).2 x₀ hx₀).symm.trans ((mem_filter.1 h2).2 x₀ hx₀)
      cases targetBit k <;> simp at this
    have hcard_le : #(subtreeDangerousSet hℓ O (k + 1) hk2 v) ≤
        n - #(commonCoords (O.posSet e) (targetBit k)) -
          #(commonCoords (O.posSet e) (!targetBit k)) := by
      finset_card [subtreeDangerousSet hℓ O (k + 1) hk2 v,
        commonCoords (O.posSet e) (targetBit k),
        commonCoords (O.posSet e) (!targetBit k)]
    have hgood_e : n / 2 ≤ #(commonCoords (O.posSet e) (targetBit k)) + #(O.posSet e) * K' :=
      hgood.1 e hPe
    have hgood_par :
        n / 2 ≤ #(commonCoords (O.posSet e) (!targetBit k)) + #(O.posSet ePar) * K' := by
      have hgp :
          n / 2 ≤ #(commonCoords (O.posSet ePar) (targetBit (k - 1))) + #(O.posSet ePar) * K' :=
        hgood.1 ePar hPpar
      have htb : targetBit (k - 1) = !targetBit k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, targetBit_succ]
        simp
      have hmono : commonCoords (O.posSet ePar) (targetBit (k - 1)) ⊆
          commonCoords (O.posSet e) (!targetBit k) := fun i hi =>
        mem_filter.2 ⟨mem_univ i, fun x hx => by
          rw [← htb]; exact (mem_filter.1 hi).2 x (hsub_par hx)⟩
      have hc := card_le_card hmono
      omega
    have hquad_e := card_commonCoords_not_ge hPe
      (fun x hx => hmid x (mem_filter.1 hx).1) hK (targetBit k) hgood_e
    set Mmin := min (#(O.posSet e) ^ 2) (#(O.posSet ePar))
    have hcard_e_pos : 1 ≤ #(O.posSet e) := card_pos.2 hPe
    have hmin_ge_e : #(O.posSet e) ≤ Mmin :=
      le_min (by nlinarith) (card_le_card hsub_par)
    have hopp : n / 2 ≤ #(commonCoords (O.posSet e) (!targetBit k)) + Mmin * (2 * K') := by
      rcases le_total (#(O.posSet e) ^ 2) (#(O.posSet ePar)) with hle | hle
      · simpa [Mmin, min_eq_left hle] using hquad_e
      · have h2 : #(O.posSet ePar) * K' ≤ #(O.posSet ePar) * (2 * K') :=
          Nat.mul_le_mul_left _ (by omega)
        simpa [Mmin, min_eq_right hle] using hgood_par.trans (Nat.add_le_add_left h2 _)
    have h1_le_K : 1 ≤ Mmin * K' := by
      have : 1 ≤ Mmin := le_trans hcard_e_pos hmin_ge_e
      nlinarith
    have hmul_e : #(O.posSet e) * K' ≤ Mmin * K' := Nat.mul_le_mul_right K' hmin_ge_e
    have h4K : Mmin * K' + Mmin * (2 * K') + 1 ≤ Mmin * (4 * K') := by nlinarith
    omega
  · rw [not_nonempty_iff_eq_empty] at hPe
    have hempty : subtreeDangerousSet hℓ O (k + 1) hk2 v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨u, hu, hiD⟩ := mem_biUnion.1 hi
      obtain ⟨x, hx, _⟩ := (mem_filter.1 hiD).2
      exact notMem_empty _ (hPe ▸ hleaf_sub u (mem_filter.1 hu).2 hx)
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- **Smoothing Lemma** ([Chen et al., Section 4.1, Lemma 26][ChenChenCuiPiresStockwell2025]):
for `α, β ≥ 0` and nonnegative `(p_j)_{j ∈ s}` with `∑_{j ∈ s} p_j ≤ 2 * β`,
`∑_{j ∈ s} min β (p_j ^ (1 + α)) ≤ 4 * β ^ (1 + α / (1 + α))`. -/
theorem smoothing_lemma {ι : Type*} (s : Finset ι) (p : ι → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : ∀ j ∈ s, 0 ≤ p j) (hsum : ∑ j ∈ s, p j ≤ 2 * β) :
    ∑ j ∈ s, min β (p j ^ (1 + α)) ≤ 4 * β ^ (1 + α / (1 + α)) := by
  classical
  rcases hβ.eq_or_lt with rfl | hβpos
  · have h0 : ∀ j ∈ s, min (0 : ℝ) (p j ^ (1 + α)) = 0 := fun j hj =>
      min_eq_left (Real.rpow_nonneg (hp j hj) _)
    rw [Finset.sum_eq_zero h0]
    positivity
  · have h1α : 0 < 1 + α := by linarith
    let J₁ := s.filter fun j => p j ^ (1 + α) ≤ β
    let J₂ := s.filter fun j => ¬ p j ^ (1 + α) ≤ β
    have hsplit : ∑ j ∈ s, min β (p j ^ (1 + α)) =
        (∑ j ∈ J₁, p j ^ (1 + α)) + ∑ j ∈ J₂, β := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => p j ^ (1 + α) ≤ β)]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => min_eq_right (mem_filter.1 hj).2
      · exact Finset.sum_congr rfl fun j hj => min_eq_left (le_of_not_ge (mem_filter.1 hj).2)
    have hinv_mul : (1 + α) * (1 / (1 + α)) = 1 := by field_simp
    have hJ₂_card : (#J₂ : ℝ) * β ^ (1 / (1 + α)) ≤ 2 * β := by
      calc (#J₂ : ℝ) * β ^ (1 / (1 + α))
          = ∑ _j ∈ J₂, β ^ (1 / (1 + α)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J₂, p j := Finset.sum_le_sum fun j hj => by
            have hj' := mem_filter.1 hj
            have hlt : β ≤ p j ^ (1 + α) := le_of_not_ge hj'.2
            have hr := Real.rpow_le_rpow hβpos.le hlt (by positivity : 0 ≤ 1 / (1 + α))
            rw [← Real.rpow_mul (hp j hj'.1), hinv_mul, Real.rpow_one] at hr
            exact hr
        _ ≤ ∑ j ∈ s, p j :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hp j hj
        _ ≤ 2 * β := hsum
    have hJ₂_sum : ∑ j ∈ J₂, β ≤ 2 * β ^ (1 + α / (1 + α)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_eq : β = β ^ (1 / (1 + α)) * β ^ (α / (1 + α)) := by
        rw [← Real.rpow_add hβpos, show 1 / (1 + α) + α / (1 + α) = 1 by field_simp, Real.rpow_one]
      have hpow2 : β ^ (1 + α / (1 + α)) = β * β ^ (α / (1 + α)) := by
        rw [Real.rpow_add hβpos, Real.rpow_one]
      rw [hpow2]
      calc (#J₂ : ℝ) * β
          = (#J₂ : ℝ) * β ^ (1 / (1 + α)) * β ^ (α / (1 + α)) := by rw [mul_assoc, ← hpow_eq]
        _ ≤ (2 * β) * β ^ (α / (1 + α)) := mul_le_mul_of_nonneg_right hJ₂_card (by positivity)
        _ = 2 * (β * β ^ (α / (1 + α))) := by ring
    have hJ₁_sum : ∑ j ∈ J₁, p j ^ (1 + α) ≤ 2 * β ^ (1 + α / (1 + α)) := by
      have hterm : ∀ j ∈ J₁, p j ^ (1 + α) ≤ p j * β ^ (α / (1 + α)) := fun j hj => by
        have hj' := mem_filter.1 hj
        have hle : p j ≤ β ^ (1 / (1 + α)) := by
          have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hp j hj'.1) _) hj'.2
            (by positivity : 0 ≤ 1 / (1 + α))
          rw [← Real.rpow_mul (hp j hj'.1), hinv_mul, Real.rpow_one] at hr
          exact hr
        have hpa : p j ^ α ≤ β ^ (α / (1 + α)) := by
          have hr := Real.rpow_le_rpow (hp j hj'.1) hle hα
          rw [← Real.rpow_mul hβpos.le, show (1 / (1 + α)) * α = α / (1 + α) by ring] at hr
          exact hr
        rw [Real.rpow_add' (hp j hj'.1) h1α.ne', Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hpa (hp j hj'.1)
      calc ∑ j ∈ J₁, p j ^ (1 + α)
          ≤ ∑ j ∈ J₁, p j * β ^ (α / (1 + α)) := Finset.sum_le_sum hterm
        _ = (∑ j ∈ J₁, p j) * β ^ (α / (1 + α)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * β) * β ^ (α / (1 + α)) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun j hj _ => hp j hj).trans hsum)
            (by positivity)
        _ = 2 * β ^ (1 + α / (1 + α)) := by rw [Real.rpow_add hβpos, Real.rpow_one]; ring
    linarith

/-- Recursive decomposition of `subtreeDangerousSet` across the `2 ^ r` children of `(k, v)`. -/
theorem card_subtreeDangerousSet_le_sum_children {n r ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (O : QueryOutcome n r ℓ) {k : ℕ} (hk : k < 2 * ℓ) (v : NodeId (2 ^ r) k) :
    #(subtreeDangerousSet hℓ O k hk.le v) ≤
      ∑ a : Fin (2 ^ r), #(subtreeDangerousSet hℓ O (k + 1) hk (Fin.snoc v a)) := by
  have hsub : subtreeDangerousSet hℓ O k hk.le v ⊆
      univ.biUnion fun a : Fin (2 ^ r) => subtreeDangerousSet hℓ O (k + 1) hk (Fin.snoc v a) := by
    intro i hi
    obtain ⟨u, hu, hiD⟩ := mem_biUnion.1 hi
    have hpre := (mem_filter.1 hu).2
    refine mem_biUnion.2
      ⟨u ⟨k, hk⟩, mem_univ _, mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ u, ?_⟩, hiD⟩⟩
    rw [← hpre]; exact (snoc_nodePrefix u k hk).symm
  exact (card_le_card hsub).trans card_biUnion_le

/-- Base case (`k = 2 * ℓ - 1`) of the inductive subtree dangerous-set bound (Section 4.1). -/
theorem card_subtreeDangerousSet_bottom {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ)
    (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool)
    {Q : Finset (BitString n)} (hmid : ∀ x ∈ Q, inMiddleBand n r x) (hK : r + 1 ≤ K')
    (hgood : IsGoodOutcome hℓ K' (outcomeOf hℓ M H Q)) (v : NodeId (2 ^ r) (2 * ℓ - 1)) :
    let O := outcomeOf hℓ M H Q
    let e := nodeEdge (by omega : 1 ≤ 2 * ℓ - 1) (by omega) v
    (#(subtreeDangerousSet hℓ O (2 * ℓ - 1) (by omega) v) : ℝ) ≤
      4 * ((#(O.posSet e) : ℝ) ^ (1 + 1 / (2 : ℝ))) * ((4 * K' : ℕ) : ℝ) := by
  dsimp only
  set O := outcomeOf hℓ M H Q
  have hk1 : 1 ≤ 2 * ℓ - 1 := by omega
  have hk2 : 2 * ℓ - 1 < 2 * ℓ := by omega
  set e := nodeEdge hk1 hk2.le v
  have hK_nn : (0 : ℝ) ≤ ((4 * K' : ℕ) : ℝ) := by positivity
  have hstep : (#(subtreeDangerousSet hℓ O (2 * ℓ - 1) hk2.le v) : ℝ) ≤
      (∑ a : Fin (2 ^ r), min (#(O.posSet e) : ℝ)
        ((#(O.posSet ⟨⟨2 * ℓ - 1, hk2⟩, Fin.snoc v a⟩) : ℝ) ^ (1 + (1 : ℝ)))) *
        ((4 * K' : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    have h1 : (#(subtreeDangerousSet hℓ O (2 * ℓ - 1) hk2.le v) : ℝ) ≤
        ∑ a : Fin (2 ^ r),
          (#(subtreeDangerousSet hℓ O ((2 * ℓ - 1) + 1) hk2 (Fin.snoc v a)) : ℝ) := by
      exact_mod_cast card_subtreeDangerousSet_le_sum_children hℓ O hk2 v
    refine h1.trans (Finset.sum_le_sum fun a _ => ?_)
    have hmin := card_subtreeDangerousSet_le_min hℓ M H hmid hK hgood hk1 hk2 (Fin.snoc v a)
    have hinit : Fin.init (Fin.snoc (α := fun _ => Fin (2 ^ r)) v a) = v :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => Fin (2 ^ r)) a v i
    rw [hinit] at hmin
    have hc : (#(subtreeDangerousSet hℓ O ((2 * ℓ - 1) + 1) hk2 (Fin.snoc v a)) : ℝ) ≤
        min ((#(O.posSet ⟨⟨2 * ℓ - 1, hk2⟩, Fin.snoc v a⟩) : ℝ) ^ 2) (#(O.posSet e) : ℝ) *
          ((4 * K' : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hmin
      simpa [Nat.cast_mul, Nat.cast_min, Nat.cast_pow] using this
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ hK_nn)
    rw [min_comm, show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsum : ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨2 * ℓ - 1, hk2⟩, Fin.snoc v a⟩) : ℝ) ≤
      2 * (#(O.posSet e) : ℝ) := by
    exact_mod_cast sum_card_posSet_children_nodeEdge_le hℓ M H Q hk1 hk2 v
  have hsm := smoothing_lemma univ (fun a : Fin (2 ^ r) =>
      (#(O.posSet ⟨⟨2 * ℓ - 1, hk2⟩, Fin.snoc v a⟩) : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) hsum
  calc _ ≤ (4 * (#(O.posSet e) : ℝ) ^ (1 + 1 / (1 + 1))) * ((4 * K' : ℕ) : ℝ) :=
        hstep.trans (mul_le_mul_of_nonneg_right hsm hK_nn)
    _ = 4 * (#(O.posSet e) : ℝ) ^ (1 + 1 / (2 : ℝ)) * ((4 * K' : ℕ) : ℝ) := by norm_num

/-- Inductive subtree bound (eq. (2) of Section 4.1) from level `k = 2 * ℓ - 1` down to `1`. -/
theorem card_subtreeDangerousSet_ind {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ)
    (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool)
    {Q : Finset (BitString n)} (hmid : ∀ x ∈ Q, inMiddleBand n r x) (hK : r + 1 ≤ K')
    (hgood : IsGoodOutcome hℓ K' (outcomeOf hℓ M H Q)) :
    ∀ (d k : ℕ), 2 * ℓ - 1 - k = d → ∀ (hk1 : 1 ≤ k) (hk2 : k < 2 * ℓ) (v : NodeId (2 ^ r) k),
      let O := outcomeOf hℓ M H Q
      let e := nodeEdge hk1 hk2.le v
      (#(subtreeDangerousSet hℓ O k hk2.le v) : ℝ) ≤
        (4 : ℝ) ^ (2 * ℓ - k) * ((#(O.posSet e) : ℝ) ^ (1 + 1 / ((2 * ℓ - k + 1 : ℕ) : ℝ))) *
          ((4 * K' : ℕ) : ℝ)
  | 0, k, hd, hk1, hk2, v => by
    dsimp only
    have hk_eq : k = 2 * ℓ - 1 := by omega
    subst hk_eq
    have hpow_eq : (2 * ℓ - (2 * ℓ - 1) : ℕ) = 1 := by omega
    rw [hpow_eq, pow_one]
    simpa [Nat.cast_add, Nat.cast_one] using
      card_subtreeDangerousSet_bottom hℓ M H hmid hK hgood v
  | d + 1, k, _hd, hk1, hk2, v => by
    dsimp only
    set O := outcomeOf hℓ M H Q
    set e := nodeEdge hk1 hk2.le v
    have hK_nn : (0 : ℝ) ≤ ((4 * K' : ℕ) : ℝ) := by positivity
    set α : ℝ := 1 / ((2 * ℓ - (k + 1) + 1 : ℕ) : ℝ)
    have hchild : ∀ a : Fin (2 ^ r),
        (#(subtreeDangerousSet hℓ O (k + 1) hk2 (Fin.snoc v a)) : ℝ) ≤
          (4 : ℝ) ^ (2 * ℓ - (k + 1)) *
            min (#(O.posSet e) : ℝ) ((#(O.posSet ⟨⟨k, hk2⟩, Fin.snoc v a⟩) : ℝ) ^ (1 + α)) *
            ((4 * K' : ℕ) : ℝ) := fun a => by
      have hih := card_subtreeDangerousSet_ind hℓ M H hmid hK hgood d (k + 1) (by omega)
        (by omega) (by omega) (Fin.snoc v a)
      rw [nodeEdge_snoc] at hih
      have hmin := card_subtreeDangerousSet_le_min hℓ M H hmid hK hgood hk1 hk2 (Fin.snoc v a)
      have hinit : Fin.init (Fin.snoc (α := fun _ => Fin (2 ^ r)) v a) = v :=
        funext fun i => Fin.snoc_castSucc (α := fun _ => Fin (2 ^ r)) a v i
      rw [hinit] at hmin
      have hpar_r : (#(subtreeDangerousSet hℓ O (k + 1) hk2 (Fin.snoc v a)) : ℝ) ≤
          (#(O.posSet e) : ℝ) * ((4 * K' : ℕ) : ℝ) := by
        exact_mod_cast hmin.trans (Nat.mul_le_mul_right _ (min_le_right _ _))
      have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * ℓ - (k + 1)) := one_le_pow₀ (by norm_num)
      rw [mul_min_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ hK_nn]
      exact le_min (hpar_r.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (Nat.cast_nonneg _) h4ge) hK_nn)) hih
    have hsum_c : ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨k, hk2⟩, Fin.snoc v a⟩) : ℝ) ≤
        2 * (#(O.posSet e) : ℝ) := by
      exact_mod_cast sum_card_posSet_children_nodeEdge_le hℓ M H Q hk1 hk2 v
    have hsm := smoothing_lemma univ (fun a : Fin (2 ^ r) =>
        (#(O.posSet ⟨⟨k, hk2⟩, Fin.snoc v a⟩) : ℝ)) (by positivity : 0 ≤ α) (Nat.cast_nonneg _)
      (fun _ _ => Nat.cast_nonneg _) hsum_c
    have hα_next : α / (1 + α) = 1 / ((2 * ℓ - k + 1 : ℕ) : ℝ) := by
      dsimp only [α]
      have hpos : (0 : ℝ) < ((2 * ℓ - (k + 1) + 1 : ℕ) : ℝ) := by
        have : 0 < 2 * ℓ - (k + 1) + 1 := by omega
        exact_mod_cast this
      have hsucc : ((2 * ℓ - k + 1 : ℕ) : ℝ) = ((2 * ℓ - (k + 1) + 1 : ℕ) : ℝ) + 1 := by
        have : 2 * ℓ - k + 1 = (2 * ℓ - (k + 1) + 1) + 1 := by omega
        exact_mod_cast this
      rw [hsucc]; field_simp
    have h4pow : (4 : ℝ) ^ (2 * ℓ - (k + 1)) * 4 = (4 : ℝ) ^ (2 * ℓ - k) := by
      rw [← pow_succ]; congr 1; omega
    have h1 : (#(subtreeDangerousSet hℓ O k hk2.le v) : ℝ) ≤
        ∑ a : Fin (2 ^ r), (#(subtreeDangerousSet hℓ O (k + 1) hk2 (Fin.snoc v a)) : ℝ) := by
      exact_mod_cast card_subtreeDangerousSet_le_sum_children hℓ O hk2 v
    calc (#(subtreeDangerousSet hℓ O k hk2.le v) : ℝ)
        ≤ ∑ a : Fin (2 ^ r), (4 : ℝ) ^ (2 * ℓ - (k + 1)) *
            min (#(O.posSet e) : ℝ) ((#(O.posSet ⟨⟨k, hk2⟩, Fin.snoc v a⟩) : ℝ) ^ (1 + α)) *
            ((4 * K' : ℕ) : ℝ) := h1.trans (Finset.sum_le_sum fun a _ => hchild a)
      _ = (4 : ℝ) ^ (2 * ℓ - (k + 1)) *
            (∑ a : Fin (2 ^ r), min (#(O.posSet e) : ℝ)
              ((#(O.posSet ⟨⟨k, hk2⟩, Fin.snoc v a⟩) : ℝ) ^ (1 + α))) * ((4 * K' : ℕ) : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (4 : ℝ) ^ (2 * ℓ - (k + 1)) * (4 * (#(O.posSet e) : ℝ) ^ (1 + α / (1 + α))) *
            ((4 * K' : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm (by positivity)) hK_nn
      _ = (4 : ℝ) ^ (2 * ℓ - k) * ((#(O.posSet e) : ℝ) ^ (1 + 1 / ((2 * ℓ - k + 1 : ℕ) : ℝ))) *
            ((4 * K' : ℕ) : ℝ) := by
            rw [hα_next, ← h4pow]; ring

/-- **Lemma 19** ([Chen et al., Section 4.1][ChenChenCuiPiresStockwell2025]): every good outcome on
a middle-band query set `Q` has total dangerous set of size at most
`4 ^ (2 * ℓ - 1) * (4 * K') * (2 * |Q|) ^ (1 + 1 / (2 * ℓ))`. -/
theorem card_totalDangerousSet_le_of_good {n r ℓ K' : ℕ} (hℓ : 1 ≤ ℓ)
    (M : MultiplexerTree n r ℓ) (H : LeafId (2 ^ r) ℓ → BitString n → Bool)
    {Q : Finset (BitString n)} (hmid : ∀ x ∈ Q, inMiddleBand n r x) (hK : r + 1 ≤ K')
    (hgood : IsGoodOutcome hℓ K' (outcomeOf hℓ M H Q)) :
    (#(totalDangerousSet hℓ (outcomeOf hℓ M H Q)) : ℝ) ≤
      (4 : ℝ) ^ (2 * ℓ - 1) * ((4 * K' : ℕ) : ℝ) *
        (2 * (#Q : ℝ)) ^ (1 + 1 / (2 * (ℓ : ℝ))) := by
  set O := outcomeOf hℓ M H Q
  have hroot : totalDangerousSet hℓ O = subtreeDangerousSet hℓ O 0 (Nat.zero_le _) Fin.elim0 := by
    unfold totalDangerousSet subtreeDangerousSet
    congr 1; ext u; simp
  have h1 : (#(totalDangerousSet hℓ O) : ℝ) ≤
      ∑ a : Fin (2 ^ r), (#(subtreeDangerousSet hℓ O 1 (by omega) (Fin.snoc Fin.elim0 a)) : ℝ) := by
    rw [hroot]
    exact_mod_cast card_subtreeDangerousSet_le_sum_children hℓ O (by omega : 0 < 2 * ℓ) Fin.elim0
  set α : ℝ := 1 / (2 * (ℓ : ℝ))
  have h2ℓ_cast : ((2 * ℓ - 1 + 1 : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by
    have : 2 * ℓ - 1 + 1 = 2 * ℓ := by omega
    rw [this]; push_cast; ring
  have hterm : ∀ a : Fin (2 ^ r),
      (#(subtreeDangerousSet hℓ O 1 (by omega) (Fin.snoc Fin.elim0 a)) : ℝ) ≤
        (4 : ℝ) ^ (2 * ℓ - 1) *
          ((#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ^ (1 + α)) *
          ((4 * K' : ℕ) : ℝ) := fun a => by
    have h := card_subtreeDangerousSet_ind hℓ M H hmid hK hgood (2 * ℓ - 2) 1 (by omega) le_rfl
      (by omega) (Fin.snoc Fin.elim0 a)
    rw [nodeEdge_snoc, h2ℓ_cast] at h
    exact h
  have hsum_root : ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ≤
      2 * (#Q : ℝ) := by
    exact_mod_cast sum_card_posSet_root_le hℓ M H Q
  have hpow_sum :
      ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ^ (1 + α) ≤
        (2 * (#Q : ℝ)) ^ (1 + α) := by
    have h1α : (1 + α) ≠ 0 := by positivity
    calc ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ^ (1 + α)
        ≤ ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) *
            (2 * (#Q : ℝ)) ^ α := Finset.sum_le_sum fun a _ => by
          have ha_le : (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ≤ 2 * (#Q : ℝ) :=
            (single_le_sum (f := fun b : Fin (2 ^ r) =>
              (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 b⟩) : ℝ))
              (fun _ _ => Nat.cast_nonneg _) (mem_univ a)).trans hsum_root
          rw [Real.rpow_add' (Nat.cast_nonneg _) h1α, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_le (by positivity)) (Nat.cast_nonneg _)
      _ = (∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ)) *
            (2 * (#Q : ℝ)) ^ α := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (#Q : ℝ)) * (2 * (#Q : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_right hsum_root (by positivity)
      _ = (2 * (#Q : ℝ)) ^ (1 + α) := by rw [Real.rpow_add' (by positivity) h1α, Real.rpow_one]
  calc (#(totalDangerousSet hℓ O) : ℝ)
      ≤ ∑ a : Fin (2 ^ r), (4 : ℝ) ^ (2 * ℓ - 1) *
          ((#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ^ (1 + α)) *
          ((4 * K' : ℕ) : ℝ) :=
        h1.trans (Finset.sum_le_sum fun a _ => hterm a)
    _ = (4 : ℝ) ^ (2 * ℓ - 1) * ((4 * K' : ℕ) : ℝ) *
          ∑ a : Fin (2 ^ r), (#(O.posSet ⟨⟨0, by omega⟩, Fin.snoc Fin.elim0 a⟩) : ℝ) ^ (1 + α) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (4 : ℝ) ^ (2 * ℓ - 1) * ((4 * K' : ℕ) : ℝ) * (2 * (#Q : ℝ)) ^ (1 + α) :=
        mul_le_mul_of_nonneg_left hpow_sum (by positivity)

/-! ### Part 3: Safe-outcome likelihood bound (Section 3.5, Lemma 15) -/

/-- Exact probability that uniformly random leaf bits `c : LeafBits N ℓ` match `val` on `S`. -/
theorem expect_leafBits_agree_eq {N ℓ : ℕ} (S : Finset (LeafId N ℓ))
    (val : LeafId N ℓ → Bool) :
    (𝔼 c : LeafBits N ℓ, if ∀ u ∈ S, c u = val u then (1 : ℝ) else 0) = (1 / 2 : ℝ) ^ #S := by
  have hind : ∀ c : LeafBits N ℓ,
      (if ∀ u ∈ S, c u = val u then (1 : ℝ) else 0) =
        ∏ u : LeafId N ℓ, if u ∈ S then (if c u = val u then (1 : ℝ) else 0) else 1 := fun c => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_boole]
    convert rfl
  rw [Finset.expect_congr rfl fun c _ => hind c,
    ← Fintype.prod_expect (fun u b => if u ∈ S then (if b = val u then (1 : ℝ) else 0) else 1)]
  have hval : ∀ u : LeafId N ℓ,
      (𝔼 b : Bool, if u ∈ S then (if b = val u then (1 : ℝ) else 0) else 1) =
        if u ∈ S then (1 / 2 : ℝ) else 1 := fun u => by
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte, Fintype.expect_bool]
      cases val u <;> norm_num
    · simp [hu]
  simp_rw [hval]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  exact congrArg ((1 / 2 : ℝ) ^ ·) (congrArg Finset.card (by ext u; simp))

open scoped Classical in
/-- Exact leaf-bit likelihood under `yesLeafFn` and lower bound under `noLeafFn` when `O.leafVal`
is constant on each leaf's `posSet`. -/
theorem expect_leafConsistent_yes_no {n r ℓ : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ)
    (O : QueryOutcome n r ℓ)
    (hconst : ∀ u : LeafId (2 ^ r) ℓ, ∀ x ∈ O.posSet (leafEdge hℓ u),
      ∀ y ∈ O.posSet (leafEdge hℓ u), O.leafVal u x = O.leafVal u y) :
    let S := univ.filter fun u : LeafId (2 ^ r) ℓ => (O.posSet (leafEdge hℓ u)).Nonempty
    (𝔼 c : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ #S ∧
    (1 - (#(totalDangerousSet hℓ O) : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ #S ≤
      𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if leafConsistent hℓ (noLeafFn s b) O then (1 : ℝ) else 0 := by
  dsimp only
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Finset (LeafId (2 ^ r) ℓ) := univ.filter fun u => (O.posSet (leafEdge hℓ u)).Nonempty
  let rep : LeafId (2 ^ r) ℓ → BitString n := fun u =>
    if h : (O.posSet (leafEdge hℓ u)).Nonempty then h.choose else fun _ => false
  have hrep_mem : ∀ u ∈ S, rep u ∈ O.posSet (leafEdge hℓ u) := fun u hu => by
    have hne : (O.posSet (leafEdge hℓ u)).Nonempty := (mem_filter.1 hu).2
    simpa [rep, hne] using hne.choose_spec
  have hyes : (𝔼 c : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (yesLeafFn c) O then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ #S := by
    have hiff : ∀ c : LeafBits (2 ^ r) ℓ,
        leafConsistent hℓ (yesLeafFn c) O ↔ ∀ u ∈ S, c u = O.leafVal u (rep u) := fun c =>
      ⟨fun hc u hu => hc u (rep u) (hrep_mem u hu), fun hc u x hx => by
        have huS : u ∈ S := mem_filter.2 ⟨mem_univ u, ⟨x, hx⟩⟩
        exact (hc u huS).trans (hconst u (rep u) (hrep_mem u huS) x hx)⟩
    simp_rw [hiff]
    exact expect_leafBits_agree_eq S fun u => O.leafVal u (rep u)
  refine ⟨hyes, ?_⟩
  have hno_good : ∀ s : Fin n, s ∉ totalDangerousSet hℓ O →
      (𝔼 b : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (noLeafFn s b) O then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) ^ #S := fun s hs => by
    have hsame : ∀ u ∈ S, ∀ x ∈ O.posSet (leafEdge hℓ u), x s = rep u s := fun u hu x hx =>
      by_contra fun hne => hs (mem_biUnion.2 ⟨u, mem_univ u,
        mem_filter.2 ⟨mem_univ s, x, hx, rep u, hrep_mem u hu, hne⟩⟩)
    have hiff : ∀ b : LeafBits (2 ^ r) ℓ,
        leafConsistent hℓ (noLeafFn s b) O ↔
          ∀ u ∈ S, b u = xor (rep u s) (O.leafVal u (rep u)) := fun b => by
      constructor
      · intro hb u hu
        have h1 := hb u (rep u) (hrep_mem u hu)
        simp only [noLeafFn_apply] at h1
        revert h1; cases rep u s <;> cases b u <;> cases O.leafVal u (rep u) <;> decide
      · intro hb u x hx
        have huS : u ∈ S := mem_filter.2 ⟨mem_univ u, ⟨x, hx⟩⟩
        rw [noLeafFn_apply, hsame u huS x hx, hb u huS, hconst u x hx (rep u) (hrep_mem u huS)]
        cases rep u s <;> cases O.leafVal u (rep u) <;> rfl
    simp_rw [hiff]
    exact expect_leafBits_agree_eq S fun u => xor (rep u s) (O.leafVal u (rep u))
  have hpt : ∀ s : Fin n,
      (if s ∉ totalDangerousSet hℓ O then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ #S ≤
        𝔼 b : LeafBits (2 ^ r) ℓ, if leafConsistent hℓ (noLeafFn s b) O then (1 : ℝ) else 0 := by
    intro s
    by_cases hs : s ∉ totalDangerousSet hℓ O
    · rw [ite_eq_left hs, one_mul, hno_good s hs]
    · rw [ite_eq_right hs, zero_mul]
      exact Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (1 - (#(totalDangerousSet hℓ O) : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ #S
      = (𝔼 s : Fin n, if s ∉ totalDangerousSet hℓ O then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ #S := by
        congr 1
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin]
        have hcard : #{s : Fin n | s ∉ totalDangerousSet hℓ O} = n - #(totalDangerousSet hℓ O) := by
          have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (fun s => s ∈ totalDangerousSet hℓ O)
          simp only [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at this
          omega
        have hle : #(totalDangerousSet hℓ O) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
        rw [hcard, Nat.cast_sub hle, sub_div, div_self (by positivity)]
    _ = 𝔼 s : Fin n, (if s ∉ totalDangerousSet hℓ O then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ #S := by
        rw [Finset.expect_mul]
    _ ≤ 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
          if leafConsistent hℓ (noLeafFn s b) O then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun s _ => hpt s

open scoped Classical in
/-- **Lemma 15** ([Chen et al., Section 3.5][ChenChenCuiPiresStockwell2025]): for any outcome `O`
whose recorded leaf values are constant on each leaf's `posSet`,
`Pr_yes[O] - Pr_no[O] ≤ (|totalDangerousSet O| / n) * Pr_yes[O]`. -/
theorem yes_sub_no_consistent_le {n r ℓ : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ)
    (O : QueryOutcome n r ℓ)
    (hconst : ∀ u : LeafId (2 ^ r) ℓ, ∀ x ∈ O.posSet (leafEdge hℓ u),
      ∀ y ∈ O.posSet (leafEdge hℓ u), O.leafVal u x = O.leafVal u y) :
    (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) -
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0) ≤
      ((#(totalDangerousSet hℓ O) : ℝ) / (n : ℝ)) *
        (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) := by
  have ⟨hyes_leaf, hno_leaf⟩ := expect_leafConsistent_yes_no hn hℓ O hconst
  set S : Finset (LeafId (2 ^ r) ℓ) := univ.filter fun u => (O.posSet (leafEdge hℓ u)).Nonempty
  have hyes_eq :
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 c : LeafBits (2 ^ r) ℓ,
          if outcomeConsistent hℓ M (yesLeafFn c) O then (1 : ℝ) else 0) =
        (𝔼 M : MultiplexerTree n r ℓ,
            if ∀ e, edgeLabelConsistent e (M.label e) O then (1 : ℝ) else 0) *
          (1 / 2 : ℝ) ^ #S := by
    rw [Finset.expect_mul]
    refine Finset.expect_congr rfl fun M _ => ?_
    by_cases hMe : ∀ e, edgeLabelConsistent e (M.label e) O
    · rw [ite_eq_left hMe, one_mul, ← hyes_leaf]
      exact Finset.expect_congr rfl fun c _ => by simp [outcomeConsistent, hMe]
    · rw [ite_eq_right hMe, zero_mul]
      exact Finset.expect_eq_zero fun c _ => by simp [outcomeConsistent, hMe]
  have hno_ge :
      (𝔼 M : MultiplexerTree n r ℓ,
          if ∀ e, edgeLabelConsistent e (M.label e) O then (1 : ℝ) else 0) *
        ((1 - (#(totalDangerousSet hℓ O) : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ #S) ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if outcomeConsistent hℓ M (noLeafFn s b) O then (1 : ℝ) else 0 := by
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun M _ => ?_
    by_cases hMe : ∀ e, edgeLabelConsistent e (M.label e) O
    · rw [ite_eq_left hMe, one_mul]
      refine hno_leaf.trans_eq
        (Finset.expect_congr rfl fun s _ => Finset.expect_congr rfl fun b _ => ?_)
      simp [outcomeConsistent, hMe]
    · rw [ite_eq_right hMe, zero_mul]
      exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by
        split_ifs <;> norm_num
  rw [hyes_eq]
  linarith

end Cslib.BitString.NearSqrtMono
