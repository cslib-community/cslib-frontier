/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.StopPhase

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody Stop-on-Red Multi-Round Eavesdropper (`bmHeavyQueryEve`)

This module implements the stop-on-red heavy-query eavesdropper `bmHeavyQueryEve P δ` for
arbitrary-round ROM key-agreement protocols toward the roadmap tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735:

1. **Stop-on-Red Multi-Round State**: `bmStop`, `bmPick`, `bmPrefixState`, `bmHeavyQueryEve`,
   validity characterization (`bmPrefixState_eq_iff`), fiber partition
   (`bmPrefix_fiber_partition`), monotonicity (`bmPrefixState_dom_mono`, `bmPrefixState_ab_mono`),
   and post-round non-heaviness (`bmPrefixState_not_ab_no_heavy`).
2. **Expected Query Bound (`bmHeavyQueryEve_expected_queries_le`)**: every query asked while not
   red has conditional real probability `≥ δ / 2`, yielding
   `E[|(bmHeavyQueryEve P δ H T).1|] ≤ 2 * P.totalBudget / δ`.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Stop-on-Red Multi-Round Eavesdropper (`bmHeavyQueryEve`) -/

/-- Stop predicate ("red view") after turn `r`: `GViews` mass drops below `1 / 2` of fiber mass. -/
@[expose] noncomputable def bmStop (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest) : Bool :=
  open scoped Classical in
  decide (bmPrefixGoodProb P (r.val + 1) r.isLt E T_r <
    (1 / 2 : ℝ) * realPrefixCacheProb P (r.val + 1) r.isLt E T_r)

/-- Heavy-query picker with respect to `GViews` after turn `r`. -/
@[expose] noncomputable def bmPick (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest) :
    Option Query :=
  open scoped Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * bmPrefixGoodProb P (r.val + 1) r.isLt E T_r ≤
        bmPrefixGoodQueryProb P (r.val + 1) r.isLt E T_r q then
    some (Classical.choose h)
  else none

/-- State `(E_k, ab_k)` of Barak–Mahmoody's stop-on-red heavy-query Eve after `k` turns. -/
@[expose] noncomputable def bmPrefixState (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest × Bool
  | 0, _ => (fun _ => none, false)
  | k + 1, hk =>
      let prev := bmPrefixState P δ H T k (Nat.le_of_succ_le hk)
      if prev.2 then (prev.1, true)
      else eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) prev.1

/-- Final `(E_final, ab_final)` produced by Barak–Mahmoody's eavesdropper after all rounds. -/
@[expose] noncomputable def bmHeavyQueryEve (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest × Bool :=
  bmPrefixState P δ H T P.rounds le_rfl

/-- Oracle-independent validity predicate for `bmPrefixState`. -/
@[expose] def bmValid (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) :
    (k : ℕ) → k ≤ P.rounds → ROCache Query Digest → Bool → Prop
  | 0, _, E, ab => E = (fun _ => none) ∧ ab = false
  | k + 1, hk, E, ab =>
      ∃ E_prev ab_prev, bmValid P δ T k (Nat.le_of_succ_le hk) E_prev ab_prev ∧
        ((ab_prev = true ∧ E = E_prev ∧ ab = true) ∨
          (ab_prev = false ∧
            eveStopPhaseValid (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
              (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) (Fintype.card Query) E_prev E ab))

/-- `bmPrefixState` agrees with `H` on its entire cache. -/
theorem bmPrefixState_roAgreesCache (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds) :
    roAgreesCache H (bmPrefixState P δ H T k hk).1 := by
  induction k with
  | zero =>
    intro _ _ h
    simp [bmPrefixState] at h
  | succ k ih =>
    simp only [bmPrefixState]
    split_ifs with hab
    · exact ih (Nat.le_of_succ_le hk)
    · exact ((eveStopPhaseLoop_eq_iff _ _ H _ _ _ _ (ih (Nat.le_of_succ_le hk))).mp rfl).2

/-- Cache entries only grow across rounds of `bmPrefixState`. -/
theorem bmPrefixState_extends_step (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    ∀ x d, (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1 x = some d →
      (bmPrefixState P δ H T (k + 1) hk).1 x = some d := by
  intro x d hx
  simp only [bmPrefixState]
  split_ifs
  · exact hx
  · exact eveStopPhaseLoop_extends _ _ H _ _ x d hx

/-- Cache domains only grow across rounds of `bmPrefixState`. -/
theorem bmPrefixState_dom_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.rounds) :
    roCacheDom (bmPrefixState P δ H T k₁ (le_trans h12 hk₂)).1 ⊆
      roCacheDom (bmPrefixState P δ H T k₂ hk₂).1 := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact Finset.Subset.refl _
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Finset.Subset.refl _
    · refine (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂)).trans ?_
      intro x hx
      simp only [roCacheDom, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at hx ⊢
      rcases hx with ⟨d, hd⟩
      exact ⟨d, bmPrefixState_extends_step P δ H T k₂ hk₂ x d hd⟩

/-- Abort flag is monotone: once `ab_k = true`, `ab_{k'} = true` for all `k' ≥ k`. -/
theorem bmPrefixState_ab_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.rounds)
    (hab : (bmPrefixState P δ H T k₁ (le_trans h12 hk₂)).2 = true) :
    (bmPrefixState P δ H T k₂ hk₂).2 = true := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.le_zero.mp h12
    exact hab
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact hab
    · have hprev := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hk₂) hab
      simp [bmPrefixState, hprev]

/-- Exact characterization `bmPrefixState = (E, ab) ↔ bmValid ∧ roAgreesCache H E`. -/
theorem bmPrefixState_eq_iff (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    (k : ℕ) (hk : k ≤ P.rounds) (E : ROCache Query Digest) (ab : Bool) :
    bmPrefixState P δ H T k hk = (E, ab) ↔ bmValid P δ T k hk E ab ∧ roAgreesCache H E := by
  induction k generalizing E ab with
  | zero =>
    simp only [bmPrefixState, bmValid, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, fun _ _ h => by simp [← h1] at h⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
  | succ k ih =>
    have hprevAg := bmPrefixState_roAgreesCache P δ H T k (Nat.le_of_succ_le hk)
    constructor
    · intro heq
      obtain ⟨hvPrev, _⟩ := (ih (Nat.le_of_succ_le hk)
        (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1
        (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2).mp rfl
      simp only [bmPrefixState] at heq
      by_cases habp : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = true
      · simp only [habp, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨_, _, hvPrev, Or.inl ⟨habp, rfl, rfl⟩⟩, hprevAg⟩
      · have hbf : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false :=
          Bool.eq_false_iff.mpr habp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at heq
        obtain ⟨hvStep, hAg⟩ := (eveStopPhaseLoop_eq_iff _ _ H _ _ _ _ hprevAg).mp heq
        exact ⟨⟨_, _, hvPrev, Or.inr ⟨hbf, hvStep⟩⟩, hAg⟩
    · rintro ⟨⟨E_prev, ab_prev, hvPrev, hcase⟩, hAg⟩
      have hAgPrev : roAgreesCache H E_prev := by
        rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hvStep⟩
        · exact hAg
        · exact fun x d hx => hAg x d (eveStopPhaseValid_extends _ _ _ _ _ _ hvStep x d hx)
      have hPrevEq := (ih (Nat.le_of_succ_le hk) E_prev ab_prev).mpr ⟨hvPrev, hAgPrev⟩
      simp only [bmPrefixState, hPrevEq]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hvStep⟩
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (eveStopPhaseLoop_eq_iff _ _ H _ _ _ _ hAgPrev).mpr ⟨hvStep, hAg⟩

/-- `bmPrefixState` at prefix `k` depends only on `truncateTranscript hk T`. -/
theorem bmPrefixState_congr_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T₁ T₂ : Fin P.rounds → Msg)
    (k : ℕ) (hk : k ≤ P.rounds)
    (hT : truncateTranscript hk T₁ = truncateTranscript hk T₂) :
    bmPrefixState P δ H T₁ k hk = bmPrefixState P δ H T₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hTprev : truncateTranscript (Nat.le_of_succ_le hk) T₁ =
        truncateTranscript (Nat.le_of_succ_le hk) T₂ :=
      funext fun i => by
        simpa [truncateTranscript] using congrFun hT ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp only [bmPrefixState, ih (Nat.le_of_succ_le hk) hTprev, hT]

/-- `bmValid` at prefix `k` depends only on `truncateTranscript hk T`. -/
theorem bmValid_congr_prefix (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T₁ T₂ : Fin P.rounds → Msg) (k : ℕ) (hk : k ≤ P.rounds)
    (E : ROCache Query Digest) (ab : Bool)
    (hT : truncateTranscript hk T₁ = truncateTranscript hk T₂) :
    bmValid P δ T₁ k hk E ab ↔ bmValid P δ T₂ k hk E ab := by
  let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
  have hAg : roAgreesCache H0 E := fun q d hq => by simp [H0, hq]
  have h1 := bmPrefixState_eq_iff P δ H0 T₁ k hk E ab
  have h2 := bmPrefixState_eq_iff P δ H0 T₂ k hk E ab
  rw [bmPrefixState_congr_prefix P δ H0 T₁ T₂ k hk hT] at h1
  exact ⟨fun hv => (h2.mp (h1.mpr ⟨hv, hAg⟩)).1, fun hv => (h1.mp (h2.mpr ⟨hv, hAg⟩)).1⟩

/-- Pointwise fiber indicator decomposition for `bmPrefix_fiber_partition`. -/
private theorem bmPrefix_fiber_pointwise (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds)
    (f : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest → Bool →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ)
    (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl) :
    open scoped Classical in
    (fullPrefixLaw P P.rounds le_rfl x).toReal *
      f x.1 x.2.1 (bmPrefixState P δ x.1 x.2.1 k hk).1
        (bmPrefixState P δ x.1 x.2.1 k hk).2 x.2.2.1 x.2.2.2 =
    ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
          (fullPrefixLaw P P.rounds le_rfl x).toReal * f x.1 x.2.1 E ab x.2.2.1 x.2.2.2 else 0
      else 0 := by
  classical
  rw [Finset.sum_eq_single (truncateTranscript hk x.2.1)]
  · rw [Finset.sum_eq_single (bmPrefixState P δ x.1 x.2.1 k hk).1]
    · rw [Finset.sum_eq_single (bmPrefixState P δ x.1 x.2.1 k hk).2]
      · obtain ⟨hv, hAg⟩ := (bmPrefixState_eq_iff P δ x.1 x.2.1 k hk _ _).mp rfl
        have hex : ∃ T, truncateTranscript hk T = truncateTranscript hk x.2.1 ∧
            bmValid P δ T k hk (bmPrefixState P δ x.1 x.2.1 k hk).1
              (bmPrefixState P δ x.1 x.2.1 k hk).2 := ⟨x.2.1, rfl, hv⟩
        simp [hex, hAg]
      · intro ab _ hne
        split_ifs with hex hcond
        · rcases hex with ⟨T, hT, hv⟩
          have hv' := (bmValid_congr_prefix P δ T x.2.1 k hk _ ab hT).mp hv
          have heq := (bmPrefixState_eq_iff P δ x.1 x.2.1 k hk _ ab).mpr ⟨hv', hcond.1⟩
          exact absurd (congrArg Prod.snd heq).symm hne
        · rfl
        · rfl
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro E _ hne
      exact Finset.sum_eq_zero fun ab _ => by
        split_ifs with hex hcond
        · rcases hex with ⟨T, hT, hv⟩
          have hv' := (bmValid_congr_prefix P δ T x.2.1 k hk E ab hT).mp hv
          have heq := (bmPrefixState_eq_iff P δ x.1 x.2.1 k hk E ab).mpr ⟨hv', hcond.1⟩
          exact absurd (congrArg Prod.fst heq).symm hne
        · rfl
        · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro T_k _ hne
    exact Finset.sum_eq_zero fun E _ => Finset.sum_eq_zero fun ab _ => by
      split_ifs with hex hcond
      · exact absurd hcond.2.symm hne
      · rfl
      · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Fiber partition of `fullPrefixLaw` by `(T_k, E_k, ab_k)` of `bmPrefixState`. -/
theorem bmPrefix_fiber_partition (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (k : ℕ) (hk : k ≤ P.rounds)
    (f : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest → Bool →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, let (H, T, vA, vB) := x
      (μ x).toReal * f H T (bmPrefixState P δ H T k hk).1
        (bmPrefixState P δ H T k hk).2 vA vB) =
    ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
      if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
        ∑ x, let (H, T, vA, vB) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k then
            (μ x).toReal * f H T E ab vA vB else 0
      else 0 := by
  classical
  intro μ
  dsimp only [μ]
  have hL : (∑ x, let (H, T, vA, vB) := x
        (μ x).toReal * f H T (bmPrefixState P δ H T k hk).1
          (bmPrefixState P δ H T k hk).2 vA vB) =
      ∑ x, ∑ T_k : Fin k → Msg, ∑ E : ROCache Query Digest, ∑ ab : Bool,
        if ∃ T, truncateTranscript hk T = T_k ∧ bmValid P δ T k hk E ab then
          if roAgreesCache x.1 E ∧ truncateTranscript hk x.2.1 = T_k then
            (μ x).toReal * f x.1 x.2.1 E ab x.2.2.1 x.2.2.2 else 0
        else 0 :=
    Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => by
      dsimp only
      exact bmPrefix_fiber_pointwise P δ k hk f (H, T, vA, vB)
  rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T_k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => rfl
  · simp

/-- When `bmPrefixState` finishes a nonempty prefix `k > 0` with `ab = false`, `stop` is `false`
and no uncached query is `δ`-heavy for `GViews`. -/
theorem bmPrefixState_not_ab_no_heavy (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg)
    (k : ℕ) (hk0 : 0 < k) (hk : k ≤ P.rounds)
    (hnotAb : (bmPrefixState P δ H T k hk).2 = false) :
    let E := (bmPrefixState P δ H T k hk).1
    (1 / 2 : ℝ) * realPrefixCacheProb P k hk E (truncateTranscript hk T) ≤
      bmPrefixGoodProb P k hk E (truncateTranscript hk T) ∧
    ∀ q ∉ roCacheDom E,
      bmPrefixGoodQueryProb P k hk E (truncateTranscript hk T) q ≤
        δ * bmPrefixGoodProb P k hk E (truncateTranscript hk T) := by
  classical
  cases k with
  | zero => omega
  | succ m =>
    intro E
    have hprevNotAb : (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).2 = false := by
      by_contra h
      have htr : (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).2 = true :=
        Bool.eq_true_of_not_eq_false h
      have := bmPrefixState_ab_mono P δ H T (Nat.le_succ m) hk htr
      rw [hnotAb] at this
      cases this
    have hstep : bmPrefixState P δ H T (m + 1) hk =
        eveStopPhaseLoop (bmStop P ⟨m, hk⟩ (truncateTranscript hk T))
          (bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
          (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1 := by
      simp [bmPrefixState, hprevNotAb]
    have hhalted := eveStopPhaseLoop_halted (bmStop P ⟨m, hk⟩ (truncateTranscript hk T))
      (bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
      (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1 (Nat.sub_le _ _) (by rwa [← hstep])
    have hEeq : (eveStopPhaseLoop (bmStop P ⟨m, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query)
        (bmPrefixState P δ H T m (Nat.le_of_succ_le hk)).1).1 = E := congrArg Prod.fst hstep.symm
    rw [hEeq] at hhalted
    constructor
    · have hsf : bmStop P ⟨m, hk⟩ (truncateTranscript hk T) E = false := hhalted.1
      unfold bmStop at hsf
      simpa [decide_eq_false_iff_not, not_lt] using hsf
    · intro q hq
      have hnone : E q = none := by simpa [roCacheDom, Option.isSome_iff_ne_none] using hq
      by_contra hgt
      push Not at hgt
      have hex : ∃ q', E q' = none ∧
          δ * bmPrefixGoodProb P (m + 1) hk E (truncateTranscript hk T) ≤
            bmPrefixGoodQueryProb P (m + 1) hk E (truncateTranscript hk T) q' :=
        ⟨q, hnone, hgt.le⟩
      have hpick : bmPick P δ ⟨m, hk⟩ (truncateTranscript hk T) E =
          some (Classical.choose hex) := by
        unfold bmPick
        simp [hex]
      exact hhalted.2 _ hpick (Classical.choose_spec hex).1

/-! ### Expected Query Bound (`bmHeavyQueryEve_expected_queries_le`) -/

/-- Split a length-`k` fiber sum over the next transcript message `m : Msg`. -/
theorem bmPrefix_split_next_msg (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k + 1 ≤ P.rounds) (E : ROCache Query Digest) (T_k : Fin k → Msg)
    (f : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x, let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E ∧ truncateTranscript (Nat.le_of_succ_le hk) T = T_k then
        f x else 0) =
    ∑ m : Msg, ∑ x, let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E ∧ truncateTranscript hk T = Fin.snoc T_k m then
        f x else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  rw [Finset.sum_eq_single (T ⟨k, hk⟩)]
  · have hiff : truncateTranscript hk T = Fin.snoc T_k (T ⟨k, hk⟩) ↔
        truncateTranscript (Nat.le_of_succ_le hk) T = T_k := by
      constructor
      · intro h
        ext i
        simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h i.castSucc
      · intro h
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [truncateTranscript, Fin.snoc_last]
        · simpa [truncateTranscript, Fin.snoc_castSucc] using congrFun h j
    simp only [hiff]
  · intro m _ hne
    have hnot : truncateTranscript hk T ≠ Fin.snoc T_k m := fun h =>
      hne (by simpa [truncateTranscript, Fin.snoc_last] using (congrFun h (Fin.last k)).symm)
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Any query picked when `bmStop` is false has conditional real weight `≥ δ / 2`. -/
private theorem bmPick_guarded_heavy_real (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : k + 1 ≤ P.rounds)
    (T_next : Fin (k + 1) → Msg) (E' : ROCache Query Digest) (q : Query)
    (hp : (if bmStop P ⟨k, hk⟩ T_next E' then none else bmPick P δ ⟨k, hk⟩ T_next E') = some q) :
    (δ / 2) * realPrefixCacheProb P (k + 1) hk E' T_next ≤
      realPrefixQueryProb P (k + 1) hk E' T_next q := by
  by_cases hs : bmStop P ⟨k, hk⟩ T_next E' = true
  · simp [hs] at hp
  · have hsf : bmStop P ⟨k, hk⟩ T_next E' = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hp
    unfold bmStop at hsf
    have hgood : (1 / 2 : ℝ) * realPrefixCacheProb P (k + 1) hk E' T_next ≤
        bmPrefixGoodProb P (k + 1) hk E' T_next := by
      simpa [decide_eq_false_iff_not, not_lt] using hsf
    unfold bmPick at hp
    split_ifs at hp with hexq
    injection hp with hq
    subst hq
    have h1 := (Classical.choose_spec hexq).2
    have h2 := bmPrefixGoodQueryProb_le_real P (k + 1) hk E' T_next (Classical.choose hexq)
    nlinarith

/-- Single-round potential submartingale for `bmPrefixState` with threshold `δ / 2`. -/
private theorem bmPrefixState_potential_step (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let Φ := fun (x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl)
        (E : ROCache Query Digest) =>
      (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩ roCacheDom E).card : ℝ) -
        (δ / 2) * ((roCacheDom E).card : ℝ)
    (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1) ≤
      (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).1) := by
  classical
  intro μ Φ
  have hpart0 := bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
    (fun H T E _ vA vB => Φ (H, T, vA, vB) E)
  have hpart1 := bmPrefix_fiber_partition P δ k (Nat.le_of_succ_le hk)
    (fun H T E ab vA vB => Φ (H, T, vA, vB)
      (if ab then E else (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk T))
        (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T)) H (Fintype.card Query) E).1))
  dsimp only at hpart0 hpart1
  have hL0 : (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1) =
      ∑ x, (μ x).toReal * Φ (x.1, x.2.1, x.2.2.1, x.2.2.2)
        (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1 :=
    Finset.sum_congr rfl fun _ _ => rfl
  have hstepEq : (∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 (k + 1) hk).1) =
      ∑ x, (μ x).toReal * Φ (x.1, x.2.1, x.2.2.1, x.2.2.2)
        (if (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).2 then
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1
        else (eveStopPhaseLoop (bmStop P ⟨k, hk⟩ (truncateTranscript hk x.2.1))
          (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1)) x.1 (Fintype.card Query)
          (bmPrefixState P δ x.1 x.2.1 k (Nat.le_of_succ_le hk)).1).1) :=
    Finset.sum_congr rfl fun _ _ => by simp only [bmPrefixState]; split_ifs <;> rfl
  rw [hL0, hstepEq, hpart0, hpart1]
  refine Finset.sum_le_sum fun T_k _ => Finset.sum_le_sum fun E _ =>
    Finset.sum_le_sum fun ab _ => ?_
  split_ifs with hex hab
  · exact le_rfl
  · have hsp (E' : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ROCache Query Digest) :
        (∑ x, if roAgreesCache x.1 E ∧ truncateTranscript (Nat.le_of_succ_le hk) x.2.1 = T_k then
          (μ x).toReal * Φ (x.1, x.2.1, x.2.2.1, x.2.2.2) (E' x) else 0) =
        ∑ m : Msg, ∑ x, if roAgreesCache x.1 E ∧
          truncateTranscript hk x.2.1 = Fin.snoc T_k m then (μ x).toReal * Φ x (E' x) else 0 :=
      (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => rfl).trans
        ((bmPrefix_split_next_msg P k hk E T_k fun x => (μ x).toReal * Φ x (E' x)).trans
          (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => rfl))
    rw [hsp fun _ => E, hsp fun x => (eveStopPhaseLoop (bmStop P ⟨k, hk⟩
      (truncateTranscript hk x.2.1)) (bmPick P δ ⟨k, hk⟩ (truncateTranscript hk x.2.1))
      x.1 (Fintype.card Query) E).1]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsub := evePhaseLoop_potential_submartingale P (k + 1) hk (Fin.snoc T_k m)
      (fun E' => if bmStop P ⟨k, hk⟩ (Fin.snoc T_k m) E' then none
        else bmPick P δ ⟨k, hk⟩ (Fin.snoc T_k m) E')
      (δ / 2) (fun E' q hp _ => bmPick_guarded_heavy_real P δ hδ k hk (Fin.snoc T_k m) E' q hp)
      (Fintype.card Query) E
    dsimp only at hsub
    refine (Finset.sum_congr rfl fun _ _ => by simp only [Φ]; rfl).le.trans
      (hsub.trans (Finset.sum_congr rfl fun x _ => ?_).le)
    split_ifs with hcond
    · simp only [Φ, hcond.2, eveStopPhaseLoop_fst_eq_evePhaseLoop]
      rfl
    · rfl
  · exact le_rfl

/-- **Expected Query Bound for `bmHeavyQueryEve`**: across arbitrary rounds,
`E[|(bmHeavyQueryEve P δ H T).1|] ≤ 2 * P.totalBudget / δ`. -/
theorem bmHeavyQueryEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (bmHeavyQueryEve P δ H T).1).card : ℝ)) ≤
      2 * (P.totalBudget : ℝ) / δ := by
  classical
  intro μ
  let Φ := fun (x : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl)
      (E : ROCache Query Digest) =>
    (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩ roCacheDom E).card : ℝ) -
      (δ / 2) * ((roCacheDom E).card : ℝ)
  have htele : ∀ k (hk : k ≤ P.rounds),
      0 ≤ ∑ x, (μ x).toReal * Φ x (bmPrefixState P δ x.1 x.2.1 k hk).1 := by
    intro k hk
    induction k with
    | zero =>
      have hdom0 : roCacheDom (fun _ : Query => (none : Option Digest)) = ∅ := by
        ext q
        simp [roCacheDom]
      simp [bmPrefixState, Φ, hdom0]
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (bmPrefixState_potential_step P δ hδ k hk)
  have hfinal := htele P.rounds le_rfl
  have hpot_le : (∑ x, (μ x).toReal *
      (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) ≤ (P.totalBudget : ℝ) := by
    calc _ ≤ ∑ x, (μ x).toReal * (P.totalBudget : ℝ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
              (card_union_queries_le x.2.2.1 x.2.2.2))) ENNReal.toReal_nonneg
      _ = (P.totalBudget : ℝ) := by
          rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
            show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe,
            ENNReal.toReal_one, one_mul]
  have hrew : (∑ x, (μ x).toReal * Φ x (bmHeavyQueryEve P δ x.1 x.2.1).1) =
      (∑ x, (μ x).toReal * (((x.2.2.1.queries ∪ x.2.2.2.queries) ∩
        roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) -
      (δ / 2) * (∑ x, (μ x).toReal *
        ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) := by
    simp only [Φ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  change 0 ≤ ∑ x, (μ x).toReal * Φ x (bmHeavyQueryEve P δ x.1 x.2.1).1 at hfinal
  rw [hrew] at hfinal
  have hmatch : (∑ x, (μ x).toReal *
        ((roCacheDom (bmHeavyQueryEve P δ x.1 x.2.1).1).card : ℝ)) =
      ∑ x, let (H, T, _, _) := x
        (μ x).toReal * ((roCacheDom (bmHeavyQueryEve P δ H T).1).card : ℝ) :=
    Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => rfl
  rw [hmatch] at hfinal
  rw [le_div_iff₀ hδ]
  linarith

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
