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

This module equips `Cslib.Crypto.Protocols.UC.HelperOT` with honest-helper concrete
`Game.IndistinguishableWithin` realization and single-session `UC.compose` transfers, together
with corrupted-helper quantitative `1 / 2` separation bounds over arbitrary resource predicates
`Within : ℕ → Resource → UCTest ... → Prop` and explicit error surfaces `ℕ → Resource → ℝ≥0`.

## Model and scope

* **Statistical, call-bounded pull-port model (#6043, #11047):** Participants have unbounded local
  computation; `Machine.IsBounded` and `ucWithinCalls` (`OracleComp.IsQueryBounded`) count external
  oracle queries and private random samples per activation (`Machine.IsBounded`) or across the full
  interaction (`ucWithinCalls`).
* **Honest-helper boundary `(2 : Fin 3) ∉ C`:** Exact `0`-error simulation (`helperOTSim`) and
  single-session `UC.compose` replacement hold over arbitrary `{Resource : Type*}` and arbitrary
  predicates `Within` satisfying `(2 : Fin 3) ∉ test.corrupted`, with no call-budget hypothesis on
  the adversary `A` or outer hybrid `ρ`.
* **Helper-only corruption boundary `C = {2}`:** When helper party `2` alone is corrupted
  (sender `0` and receiver `1` honest), `corruptHelperEnv` makes `5` calls total
  (`corruptHelperEnv_isQueryBounded`) and refutes every simulator with concrete error `< 1 / 2`
  against any `Within` admitting both `⟨{2}, corruptHelperEnv M b, aux⟩` witnesses (`b : Bool`),
  hence against `ucWithinCalls` (`5 ≤ qZ`), `EmulatesDummyWithin`, and `RealizesWithin` (under
  the pointwise polynomial budget `5 ≤ q.eval κ`).
* **Originality:** All concrete `Game.IndistinguishableWithin` transfers and `5`-call
  corrupted-helper separations in this module are original library infrastructure and are not taken
  from a cited source.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_dummy_indistinguishableWithin_of_honest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compSim_indistinguishableWithin_of_honest`:
  unconditional honest-helper `0`-error `Game.IndistinguishableWithin` dummy-adversary realization
  and arbitrary-adversary `compSim` compilation over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_dummy_indistinguishableWithin_of_honest`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compose_indistinguishableWithin_of_honest`: concrete
  single-session subroutine replacement in `UC.compose` over arbitrary `{Resource : Type*}` and
  `Within` for dummy and arbitrary adversaries.
* `Cslib.Crypto.Protocols.UC.HelperOT.not_indistinguishableWithin_corruptHelper_of_within`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_indistinguishableWithin_corruptHelper`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_emulatesDummyWithin_helperOT`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_realizesWithin_helperOT`: `5`-call corrupted-helper
  quantitative separation below `1 / 2` over arbitrary `{Resource : Type*}`, `ucWithinCalls`,
  `EmulatesDummyWithin`, and `RealizesWithin`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Honest-helper concrete UC realization and composition (`(2 : Fin 3) ∉ C`) -/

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

/-- Honest-helper concrete black-box simulator compilation: every adversary `A` (even without a
call bound) compiles via `compSim (helperOTSim M) A` with `0`-error `Game.IndistinguishableWithin`
security over any honest-helper `Within`. -/
theorem helperOT_compSim_indistinguishableWithin_of_honest (M : Type) [AddCommGroup M]
    [Fintype M] {AdvQ AdvR : Type} {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M) AdvQ AdvR → Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (helperOTProtocol M) A)
      (ucGame (fot M).toProtocol (compSim (helperOTSim M) A)) Within (fun _ _ => 0) := by
  intro κ r test htest
  change advantage (helperOTProtocol M) (fot M).toProtocol A (compSim (helperOTSim M) A)
    test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compSim, advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) _ κ test.aux]
  exact Game.advantage_self _ |>.le

/-- Concrete single-session composition for `helperOTProtocol` under the dummy adversary: replacing
`helperOTProtocol M` by `(fot M).toProtocol` inside any hybrid protocol `ρ` yields `0`-error
indistinguishability with `hybridSim (helperOTSim M)` over any honest-helper `Within`. -/
theorem helperOT_compose_dummy_indistinguishableWithin_of_honest {In Out NetQ NetR : Type}
    (M : Type) [AddCommGroup M] [Fintype M]
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 In Out
      (RoutedNetQ 3 In (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M))) → Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (compose ρ (helperOTProtocol M)))
      (ucGame (compose ρ (fot M).toProtocol)
        (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (helperOTSim M)))
      Within (fun _ _ => 0) := by
  intro κ r test htest
  change advantage (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol)
    (dummyAdversary 3 _ _) (hybridSim (helperOTSim M)) test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compose, advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) _ κ test.aux]
  exact Game.advantage_self _ |>.le

/-- Concrete single-session composition for `helperOTProtocol` and any adversary `A`: replacing
`helperOTProtocol M` by `(fot M).toProtocol` inside any hybrid protocol `ρ` yields `0`-error
indistinguishability with `compSim (hybridSim (helperOTSim M)) A` over any honest-helper
`Within`. -/
theorem helperOT_compose_indistinguishableWithin_of_honest {In Out NetQ NetR AdvQ AdvR : Type}
    (M : Type) [AddCommGroup M] [Fintype M]
    (ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 In Out AdvQ AdvR → Prop}
    (hHonest : ∀ κ r test, Within κ r test → (2 : Fin 3) ∉ test.corrupted)
    (A : ExecAdversary 3 In Out
      (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M)) AdvQ AdvR) :
    Game.IndistinguishableWithin
      (ucGame (compose ρ (helperOTProtocol M)) A)
      (ucGame (compose ρ (fot M).toProtocol)
        (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (helperOTSim M)) A))
      Within (fun _ _ => 0) := by
  intro κ r test htest
  change advantage (compose ρ (helperOTProtocol M)) (compose ρ (fot M).toProtocol) A _
    test.corrupted test.env κ test.aux ≤ 0
  rw [advantage_compSim, advantage_compose, advantage,
    eval_exec_helperOT_dummy_eq M test.corrupted (hHonest κ r test htest) _ κ test.aux]
  exact Game.advantage_self _ |>.le

/-! ### Corrupted-helper quantitative `1 / 2` separation (`C = {2}`) -/

/-- Concrete corrupted-helper separation over any resource predicate `Within` admitting both
explicit `5`-call `C = {2}` witness tests `⟨{2}, corruptHelperEnv M b, aux⟩` at `(κ, r)`: no
simulator achieves error `< 1 / 2`. -/
theorem not_indistinguishableWithin_corruptHelper_of_within (M : Type) [AddCommGroup M]
    [Fintype M] {Resource : Type*}
    {Within : ℕ → Resource → UCTest 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)) (RoutedNetR (OTOutput M) (HelperOTNetR M)) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (S : Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    (κ : ℕ) (r : Resource) (aux : List Bool)
    (hWithin : ∀ b : Bool, Within κ r ⟨{2}, corruptHelperEnv M b, aux⟩)
    (hε : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (helperOTProtocol M)) (ucGame (fot M).toProtocol S) Within ε := by
  intro hInd
  have hadv (b : Bool) :
      advantage (helperOTProtocol M) (fot M).toProtocol (dummyAdversary 3 _ _) S {2}
        (corruptHelperEnv M b) κ aux ≤ ε κ r := by
    have h := hInd κ r ⟨{2}, corruptHelperEnv M b, aux⟩ (hWithin b)
    dsimp only [ucDummyGame, ucGame] at h
    rwa [← advantage] at h
  have hsum := add_lt_add hε hε
  rw [add_halves (1 : ℝ≥0)] at hsum
  exact not_le_of_gt hsum
    ((helperOT_not_realizes_corruptHelper M S κ aux).trans (add_le_add (hadv false) (hadv true)))

/-- Concrete `ucWithinCalls` corrupted-helper separation: at any call budget `5 ≤ qZ`, no
simulator achieves error `< 1 / 2`. -/
theorem not_indistinguishableWithin_corruptHelper (M : Type) [AddCommGroup M] [Fintype M]
    (S : Adversary 3 (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M))
      (RoutedNetQ 3 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    {ε : ℕ → ℕ → ℝ≥0} (κ qZ : ℕ) (hq : 5 ≤ qZ) (hε : ε κ qZ < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (helperOTProtocol M)) (ucGame (fot M).toProtocol S) ucWithinCalls ε :=
  not_indistinguishableWithin_corruptHelper_of_within M S κ qZ []
    (fun b => (corruptHelperEnv_isQueryBounded M b κ []).mono hq) hε

/-- Concrete refutation of `EmulatesDummyWithin` whenever `ε q κ < 1 / 2` at a security
parameter `κ` where `5 ≤ q.eval κ`. -/
theorem not_emulatesDummyWithin_helperOT (M : Type) [AddCommGroup M] [Fintype M]
    (pD q : Polynomial ℕ) {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (κ : ℕ) (hq : 5 ≤ q.eval κ) (hε : ε q κ < 1 / 2) :
    ¬ EmulatesDummyWithin (helperOTProtocol M) (fot M).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  exact not_indistinguishableWithin_corruptHelper_of_within M S κ q []
    (Within := fun κ' q' test => Environment.PolyBounded
      (fun κ'' z => if κ'' = κ' then test.env κ'' z else pure false) q')
    (ε := fun κ' q' => ε q' κ')
    (fun b κ' z => by
      by_cases hκ : κ' = κ
      · subst hκ
        simpa only [↓reduceIte] using (corruptHelperEnv_isQueryBounded M b κ' z).mono hq
      · simp only [hκ, ↓reduceIte]
        exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _))
    hε
    fun κ' q' test htest => by
      dsimp only [ucDummyGame, ucGame]
      simpa only [advantage, exec, ↓reduceIte] using
        hadv test.corrupted (fun κ'' z => if κ'' = κ' then test.env κ'' z else pure false)
          q' htest κ' test.aux

/-- Concrete refutation of `RealizesWithin` (and `EmulatesWithin`) whenever `ε 1 q κ < 1 / 2` at
a security parameter `κ` where `5 ≤ q.eval κ`. -/
theorem not_realizesWithin_helperOT (M : Type) [AddCommGroup M] [Fintype M]
    (g q : Polynomial ℕ) {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (κ : ℕ) (hq : 5 ≤ q.eval κ) (hε : ε 1 q κ < 1 / 2) :
    ¬ RealizesWithin (helperOTProtocol M) (fot M) g ε := by
  intro h
  obtain ⟨pD, _, hdum⟩ := h.emulatesDummyWithin
  exact not_emulatesDummyWithin_helperOT M pD q κ hq hε hdum

end Cslib.Crypto.Protocols.UC.HelperOT
