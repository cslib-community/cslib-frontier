/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT

/-!
# Concrete-Security (`Game.IndistinguishableWithin`) Bounds for Helper-Assisted OT

This module equips `Cslib.Crypto.Protocols.UC.HelperOT` with non-asymptotic concrete call-budget
certificates, honest-helper `Game.IndistinguishableWithin` realization and single-session
composition theorems, and corrupted-helper quantitative `1 / 2` separation bounds over arbitrary
query budgets `ℕ → ℕ` and explicit error surfaces `ℕ → ℕ → ℝ≥0`.

## Model and scope

* **Statistical, call-bounded pull-port model (#6043, #11047):** Participants have unbounded local
  computation; `Machine.IsBounded` and `ucWithinCalls` (`OracleComp.IsQueryBounded`) count external
  oracle queries and private random samples per activation (`Machine.IsBounded`) or across the full
  interaction (`ucWithinCalls`).
* **Honest-helper boundary `(2 : Fin 3) ∉ C`:** Exact `0`-error simulation (`helperOTSim`) and
  single-session composition (`UC.compose`, `UC.compSim`) require helper party `2` to remain honest
  (`ucHelperHonestWithinCalls`).
* **Helper-only corruption boundary `C = {2}`:** When helper party `2` alone is corrupted
  (sender `0` and receiver `1` honest), `corruptHelperEnv` makes `5` queries total and refutes every
  simulator with concrete error strictly below `1 / 2` against `Game.IndistinguishableWithin`,
  `EmulatesDummyWithin`, `EmulatesBlackBoxWithin`, and `RealizesWithin`. Note that
  `1 / 2 ≤ max (adv false) (adv true)` holds for arbitrary finite `[AddCommGroup M]`.
* **Originality:** All concrete call-budget certificates, honest-helper
  `Game.IndistinguishableWithin` transfers, and `5`-query corrupted-helper quantitative
  separations in this module are original library infrastructure and are not taken from a cited
  source.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HelperOT.ucHelperHonestWithinCalls`: call-bounded `ucWithinCalls`
  restricted to honest-helper corruption sets `(2 : Fin 3) ∉ test.corrupted`.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.fot_isBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim_isBounded`: constant per-activation call budgets
  `0`, `3`, and `4`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_dummy_indistinguishableWithin_of_honest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compSim_indistinguishableWithin_of_honest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compSim_indistinguishableWithin`: honest-helper
  `0`-error `Game.IndistinguishableWithin` realization and black-box simulator compilation with
  explicit budget `ucCompSimBound 4 (qA κ)`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_indistinguishableWithin`: concrete
  single-session subroutine replacement in `UC.compose` with budgets `5` and
  `ucCompSimBound 5 (qA κ)`.
* `Cslib.Crypto.Protocols.UC.HelperOT.corruptHelperEnv_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_corruptHelper_advantage_ge_half`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_indistinguishableWithin_corruptHelper`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_emulatesDummyWithin_helperOT`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_emulatesBlackBoxWithin_helperOT`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_realizesWithin_helperOT`: `5`-query corrupted-helper
  separation below `1 / 2`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Exact constant call-budget bounds (`Machine.IsBounded`) -/

/-- `fot.toProtocol` makes `0` external calls and private samples per activation. -/
theorem fot_isBounded (M : Type) (κ : ℕ) (C : Finset (Fin 3)) :
    ((fot M).toProtocol κ C).IsBounded 0 := by
  simpa only [Polynomial.eval_zero] using fot_polyBounded M κ C

/-- `helperOTProtocol` makes at most `3` external calls and private samples per activation. -/
theorem helperOTProtocol_isBounded (M : Type) [AddCommGroup M] [Fintype M]
    (κ : ℕ) (C : Finset (Fin 3)) :
    (helperOTProtocol M κ C).IsBounded 3 := by
  simpa only [Polynomial.eval_ofNat] using helperOTProtocol_polyBounded M κ C

/-- `helperOTSim` makes at most `4` external calls and private samples per activation. -/
theorem helperOTSim_isBounded (M : Type) [AddCommGroup M] [Fintype M]
    (κ : ℕ) (C : Finset (Fin 3)) :
    (helperOTSim M κ C).IsBounded 4 := by
  simpa only [Polynomial.eval_ofNat] using helperOTSim_polyBounded M κ C

/-! ### Honest-helper concrete UC realization and composition (`(2 : Fin 3) ∉ C`) -/

/-- Honest-helper specialization of `ucWithinCalls` enforcing `(2 : Fin 3) ∉ test.corrupted`. -/
@[expose] def ucHelperHonestWithinCalls {M AdvQ AdvR : Type} (κ qZ : ℕ)
    (test : UCTest 3 (OTInput M) (OTOutput M) AdvQ AdvR) : Prop :=
  ucWithinCalls κ qZ test ∧ (2 : Fin 3) ∉ test.corrupted

/-- Absorbing an adversary of budget `qA` preserves `ucHelperHonestWithinCalls` at budget
`ucAbsorbBound qZ qA`. -/
theorem ucHelperHonestWithinCalls.absorbAdversary {M AdvQ AdvR : Type}
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR}
    {κ qZ qA : ℕ} {test : UCTest 3 (OTInput M) (OTOutput M) AdvQ AdvR}
    (hA : (A κ test.corrupted).IsBounded qA) (htest : ucHelperHonestWithinCalls κ qZ test) :
    ucHelperHonestWithinCalls κ (ucAbsorbBound qZ qA)
      ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩ := by
  refine ⟨?_, htest.2⟩
  dsimp only [ucWithinCalls, absorbAdversary]
  exact (Machine.isQueryBounded_link
    (Machine.isBounded_liftRight (partySpec 3 (OTInput M) (OTOutput M)) hA) htest.1).mono le_rfl

/-- Absorbing a hybrid protocol `ρ` of budget `qρ` preserves `ucHelperHonestWithinCalls` at budget
`ucAbsorbBound qZ qρ`. -/
theorem ucHelperHonestWithinCalls.absorbHybrid {In Out NetQ NetR M AdvQ AdvR : Type}
    {ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)} {κ qZ qρ : ℕ}
    {test : UCTest 3 In Out
      (RoutedNetQ 3 In (NetQ ⊕ RoutedNetQ 3 (OTInput M) AdvQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput M) AdvR))}
    (hρ : (ρ κ test.corrupted).IsBounded qρ)
    (hZ : ucWithinCalls κ qZ test) (h2 : (2 : Fin 3) ∉ test.corrupted) :
    ucHelperHonestWithinCalls κ (ucAbsorbBound qZ qρ)
      ⟨test.corrupted, absorbHybrid test.corrupted ρ test.env, test.aux⟩ := by
  refine ⟨?_, h2⟩
  dsimp only [ucWithinCalls, absorbHybrid]
  exact (Machine.isQueryBounded_link
    (isBounded_routeCorrupt test.corrupted (isBounded_hybridWrap hρ)) hZ).mono le_rfl

/-- Exact `0`-error dummy-adversary realization over any resource predicate restricting
`test.corrupted` to honest helpers (`(2 : Fin 3) ∉ test.corrupted`). -/
theorem helperOT_dummy_indistinguishableWithin_of_honest (M : Type) [AddCommGroup M] [Fintype M]
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (RoutedNetR (OTOutput M) (HelperOTNetR M)) →
      Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (helperOTProtocol M))
      (ucGame (fot M).toProtocol (helperOTSim M)) Within (fun _ _ => 0) := by
  intro κ r test htest
  simp only [ucDummyGame, ucGame, Game.advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) test.env κ test.aux,
    Game.advantage_self, le_rfl]

/-- Concrete `0`-error dummy-adversary realization under `ucHelperHonestWithinCalls`. -/
theorem helperOT_dummy_indistinguishableWithin (M : Type) [AddCommGroup M] [Fintype M] :
    Game.IndistinguishableWithin
      (ucDummyGame (helperOTProtocol M))
      (ucGame (fot M).toProtocol (helperOTSim M))
      (ucHelperHonestWithinCalls (M := M)) (fun _ _ => 0) :=
  helperOT_dummy_indistinguishableWithin_of_honest M fun _ _ _ h => h.2

/-- Honest-helper concrete black-box simulator compilation: any adversary `A` with call budget
`qA : ℕ → ℕ` compiles via `compSim (helperOTSim M) A` with call budget `ucCompSimBound 4 (qA κ)`
and `0`-error indistinguishability over any honest-helper `Within`. -/
theorem helperOT_compSim_indistinguishableWithin_of_honest (M : Type) [AddCommGroup M] [Fintype M]
    {AdvQ AdvR : Type} {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M) AdvQ AdvR → Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim (helperOTSim M) A) κ C).IsBounded (ucCompSimBound 4 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (helperOTProtocol M) A)
        (ucGame (fot M).toProtocol (compSim (helperOTSim M) A)) Within (fun _ _ => 0) := by
  refine ⟨fun κ C => (hA κ C).comp (helperOTSim_isBounded M κ C), fun κ r test htest => ?_⟩
  change advantage (helperOTProtocol M) (fot M).toProtocol A (compSim (helperOTSim M) A)
    test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compSim, advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) _ κ test.aux]
  exact Game.advantage_self _ |>.le

/-- Honest-helper black-box simulator compilation specialized to `ucHelperHonestWithinCalls`. -/
theorem helperOT_compSim_indistinguishableWithin (M : Type) [AddCommGroup M] [Fintype M]
    {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim (helperOTSim M) A) κ C).IsBounded (ucCompSimBound 4 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (helperOTProtocol M) A)
        (ucGame (fot M).toProtocol (compSim (helperOTSim M) A))
        (ucHelperHonestWithinCalls (M := M)) (fun _ _ => 0) :=
  helperOT_compSim_indistinguishableWithin_of_honest M (fun _ _ _ h => h.2) A hA

/-- Constant per-activation call budget `5` for the composed simulator
`hybridSim (helperOTSim M)`. -/
theorem helperOT_hybridSim_isBounded {In Out NetQ NetR : Type} (M : Type) [AddCommGroup M]
    [Fintype M] (κ : ℕ) (C : Finset (Fin 3)) :
    (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (helperOTSim M) κ C).IsBounded 5 :=
  hybridSim_isBounded_at (helperOTSim_isBounded M κ) C

/-- Concrete per-activation call budget `(qρ κ + 1) * 4 + 3` for `compose ρ (helperOTProtocol M)`
whenever `ρ` has call budget `qρ : ℕ → ℕ`. -/
theorem helperOT_compose_isBounded {In Out NetQ NetR : Type} (M : Type) [AddCommGroup M]
    [Fintype M] (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M))
    {qρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (κ : ℕ) (C : Finset (Fin 3)) :
    (compose ρ (helperOTProtocol M) κ C).IsBounded ((qρ κ + 1) * 4 + 3) :=
  (isBounded_hybridWrap (hρ κ C)).comp (isBounded_routeCorrupt C (helperOTProtocol_isBounded M κ C))

/-- Concrete single-session composition for `helperOTProtocol` under dummy adversary: replacing
`helperOTProtocol M` by `(fot M).toProtocol` inside any hybrid protocol `ρ` gives
`0`-error indistinguishability with `hybridSim (helperOTSim M)` of budget `5` over any honest-helper
`Within`. -/
theorem helperOT_compose_dummy_indistinguishableWithin {In Out NetQ NetR : Type}
    (M : Type) [AddCommGroup M] [Fintype M]
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 In Out
      (RoutedNetQ 3 In (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M))) → Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted) :
    (∀ κ C, (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (helperOTSim M) κ C).IsBounded 5) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (compose ρ (helperOTProtocol M)))
        (ucGame (compose ρ (fot M).toProtocol)
          (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (helperOTSim M)))
        Within (fun _ _ => 0) := by
  refine ⟨helperOT_hybridSim_isBounded M, fun κ r test htest => ?_⟩
  change advantage (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol)
    (dummyAdversary 3 _ _) (hybridSim (helperOTSim M)) test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compose, advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) _ κ test.aux]
  exact Game.advantage_self _ |>.le

/-- Concrete single-session composition for `helperOTProtocol` and any adversary `A` with call
budget `qA : ℕ → ℕ`, giving black-box simulator `compSim (hybridSim (helperOTSim M)) A` of budget
`ucCompSimBound 5 (qA κ)` and `0`-error indistinguishability over any honest-helper `Within`. -/
theorem helperOT_compose_indistinguishableWithin {In Out NetQ NetR AdvQ AdvR : Type}
    (M : Type) [AddCommGroup M] [Fintype M]
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 In Out AdvQ AdvR → Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (A : ExecAdversary 3 In Out
      (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M)) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S := compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (helperOTSim M)) A
    (∀ κ C, (S κ C).IsBounded (ucCompSimBound 5 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (compose ρ (helperOTProtocol M)) A)
        (ucGame (compose ρ (fot M).toProtocol) S) Within (fun _ _ => 0) := by
  intro S
  refine ⟨fun κ C => (hA κ C).comp (helperOT_hybridSim_isBounded M κ C), fun κ r test htest => ?_⟩
  change advantage (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol) A S
    test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compSim, advantage_compose, advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) _ κ test.aux]
  exact Game.advantage_self _ |>.le

/-! ### Corrupted-helper quantitative `1 / 2` separation (`C = {2}`) -/

/-- Network tail `corruptHelperTail` makes at most `3` external queries. -/
theorem corruptHelperTail_isQueryBounded (M : Type) [AddCommGroup M] :
    OracleComp.IsQueryBounded (corruptHelperTail M) 3 := by
  dsimp only [corruptHelperTail, queryNet, ProbOracleComp.query]
  unfold OracleComp.IsQueryBounded
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => ?_
  rcases r with _ | (_ | _ | _ | ⟨_ | _⟩ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Distinguishing environment `corruptHelperEnv M b` makes at most `5` calls in total. -/
theorem corruptHelperEnv_isQueryBounded (M : Type) [AddCommGroup M] (b : Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptHelperEnv M b κ z) 5 := by
  dsimp only [corruptHelperEnv, queryParty, liftNet, ProbOracleComp.query]
  unfold OracleComp.IsQueryBounded
  exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ =>
      Machine.isQueryBounded_liftRightProgram _ (corruptHelperTail_isQueryBounded M)

/-- Any query budget `5 ≤ qZ` admits `corruptHelperEnv M b` under `ucWithinCalls`. -/
theorem corruptHelperEnv_ucWithinCalls (M : Type) [AddCommGroup M] (C : Finset (Fin 3))
    (b : Bool) (aux : List Bool) {κ qZ : ℕ} (hq : 5 ≤ qZ) :
    ucWithinCalls κ qZ ⟨C, corruptHelperEnv M b, aux⟩ := by
  dsimp only [ucWithinCalls]
  exact (corruptHelperEnv_isQueryBounded M b κ aux).mono hq

/-- **Quantitative `1 / 2` corrupted-helper advantage lower bound:** for every simulator `S`
(even computationally and call-unbounded) at `C = {2}`, at least one choice bit `b : Bool` gives
`corruptHelperEnv M b` advantage at least `1 / 2`. -/
theorem helperOT_corruptHelper_advantage_ge_half (M : Type) [AddCommGroup M] [Fintype M]
    (S : Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    (κ : ℕ) (z : List Bool) :
    (1 / 2 : ℝ≥0) ≤
      max (advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
            (corruptHelperEnv M false) κ z)
          (advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
            (corruptHelperEnv M true) κ z) := by
  by_contra hnot
  obtain ⟨h0, h1⟩ := max_lt_iff.mp (lt_of_not_ge hnot)
  have hsum := add_lt_add h0 h1
  rw [add_halves (1 : ℝ≥0)] at hsum
  exact not_le_of_gt hsum (helperOT_not_realizes_corruptHelper M S κ z)

private theorem corruptHelper_exists_advantage_ge_half (M : Type) [AddCommGroup M] [Fintype M]
    (S : Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    (κ : ℕ) (z : List Bool) :
    ∃ b : Bool,
      (1 / 2 : ℝ≥0) ≤
        advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
          (corruptHelperEnv M b) κ z := by
  rcases le_max_iff.mp (helperOT_corruptHelper_advantage_ge_half M S κ z) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- Concrete corrupted-helper separation over any resource predicate `Within` admitting all
`5`-call `C = {2}` tests at `(κ, r)`: no simulator achieves error `< 1 / 2`. -/
theorem not_indistinguishableWithin_corruptHelper_of_within (M : Type) [AddCommGroup M] [Fintype M]
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (RoutedNetR (OTOutput M) (HelperOTNetR M)) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (S : Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    (κ : ℕ) (r : Resource)
    (hWithin : ∀ test, test.corrupted = {2} → ucWithinCalls κ 5 test → Within κ r test)
    (hε : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (helperOTProtocol M)) (ucGame (fot M).toProtocol S) Within ε := by
  intro hInd
  obtain ⟨b, hb⟩ := corruptHelper_exists_advantage_ge_half M S κ []
  have hadm := hWithin ⟨{2}, corruptHelperEnv M b, []⟩ rfl
    (corruptHelperEnv_ucWithinCalls M {2} b [] le_rfl)
  have hadv := hInd κ r ⟨{2}, corruptHelperEnv M b, []⟩ hadm
  dsimp only [ucDummyGame, ucGame] at hadv
  rw [← advantage] at hadv
  exact not_le_of_gt hε (hb.trans hadv)

/-- Concrete `ucWithinCalls` corrupted-helper separation: at any query budget `5 ≤ qZ`, no
simulator achieves error `< 1 / 2`. -/
theorem not_indistinguishableWithin_corruptHelper (M : Type) [AddCommGroup M] [Fintype M]
    (S : Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    {ε : ℕ → ℕ → ℝ≥0} (κ qZ : ℕ) (hq : 5 ≤ qZ) (hε : ε κ qZ < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (helperOTProtocol M)) (ucGame (fot M).toProtocol S) ucWithinCalls ε :=
  not_indistinguishableWithin_corruptHelper_of_within M S κ qZ
    (fun _ _ htest => htest.mono hq) hε

/-- Concrete refutation of `EmulatesDummyWithin` whenever `ε q κ < 1 / 2` for a polynomial
environment budget `q` with `∀ κ', 5 ≤ q.eval κ'`. -/
theorem not_emulatesDummyWithin_helperOT (M : Type) [AddCommGroup M] [Fintype M]
    (pD q : Polynomial ℕ) {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hq : ∀ κ', 5 ≤ q.eval κ') (κ : ℕ) (hε : ε q κ < 1 / 2) :
    ¬ EmulatesDummyWithin (helperOTProtocol M) (fot M).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  obtain ⟨b, hb⟩ := corruptHelper_exists_advantage_ge_half M S κ []
  have hZ : (corruptHelperEnv M b).PolyBounded q := fun κ' z =>
    (corruptHelperEnv_isQueryBounded M b κ' z).mono (hq κ')
  exact not_le_of_gt hε (hb.trans (hadv {2} (corruptHelperEnv M b) q hZ κ []))

/-- Concrete refutation of `EmulatesBlackBoxWithin` whenever `ε 1 q κ < 1 / 2` for a polynomial
environment budget `q` with `∀ κ', 5 ≤ q.eval κ'`. -/
theorem not_emulatesBlackBoxWithin_helperOT (M : Type) [AddCommGroup M] [Fintype M]
    (pD q : Polynomial ℕ) {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hq : ∀ κ', 5 ≤ q.eval κ') (κ : ℕ) (hε : ε 1 q κ < 1 / 2) :
    ¬ EmulatesBlackBoxWithin (helperOTProtocol M) (fot M).toProtocol pD ε :=
  fun h => not_emulatesDummyWithin_helperOT M pD q hq κ hε h.emulatesDummyWithin

/-- Concrete refutation of `RealizesWithin` (and `EmulatesWithin`) whenever `ε 1 q κ < 1 / 2` for
a polynomial environment budget `q` with `∀ κ', 5 ≤ q.eval κ'`. -/
theorem not_realizesWithin_helperOT (M : Type) [AddCommGroup M] [Fintype M]
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hq : ∀ κ', 5 ≤ q.eval κ') (κ : ℕ) (hε : ε 1 q κ < 1 / 2) :
    ¬ RealizesWithin (helperOTProtocol M) (fot M) g ε := by
  intro h
  obtain ⟨pD, _, hdum⟩ := h.emulatesDummyWithin
  exact not_emulatesDummyWithin_helperOT M pD q hq κ hε hdum

end Cslib.Crypto.Protocols.UC.HelperOT
