/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Concrete

/-!
# Concrete UC security and separation checks for `UCAuthChannel`

Concrete instantiated examples exercising protocol call budgets, dummy and arbitrary-adversary UC
security over concrete `Within` predicates, modular signature composition, honest completeness
without signature-domain hypotheses, and sharp domain/corruption boundary separations for
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAuthChannel

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

private abbrev testLenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)

private abbrev testDomains : AuthChanDomains :=
  { msg := testLenDom, key := testLenDom, sig := testLenDom }

private abbrev honestDeliverTestEnv :
    Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR :=
  authHonestDeliverEnv [true] [false] [true] false

private theorem isBounded_protocol_all_subsets :
    ∀ C : Finset (Fin 2), (authChannelProtocol testDomains 1 C).IsBounded 2 :=
  fun C => isBounded_authChannelProtocol _ 1 C

private abbrev honestDeliverTest : UCTest 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR :=
  { corrupted := ∅, env := honestDeliverTestEnv, aux := [] }

private def dummyRealAdv : ExecAdversary 2 AuthInput (List Bool)
    (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) AuthChanRealQ AuthChanRealR :=
  dummyAdversary 2 AuthChanRealQ AuthChanRealR

-- Dummy-adversary and arbitrary-adversary `0`-error indistinguishability instantiated at
-- `ucWithinCalls` (`qZ = 10`, `A = dummyAdversary`) and lifted via `authChannel_realizesWithin`.
example : ucWithinCalls 1 10 honestDeliverTest :=
  authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false 1 []

example :
    Game.advantage
        (ucDummyGame (compose (authChannelProtocol testDomains) fsig.toProtocol)
          honestDeliverTest 1)
        (ucGame (fauth testDomains.msg).toProtocol (authChannelSim testDomains)
          honestDeliverTest 1) = 0 := by
  have h := authChannel_dummy_indistinguishableWithin testDomains ucWithinCalls 1 10
    honestDeliverTest (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false 1 [])
  dsimp only [AuthChanRealQ, AuthChanRealR] at h ⊢
  exact nonpos_iff_eq_zero.mp h

example :
    Game.advantage
        (ucGame (compose (authChannelProtocol testDomains) fsig.toProtocol) dummyRealAdv
          honestDeliverTest 1)
        (ucGame (fauth testDomains.msg).toProtocol
          (compSim (authChannelSim testDomains) dummyRealAdv) honestDeliverTest 1) = 0 :=
  nonpos_iff_eq_zero.mp <| authChannel_indistinguishableWithin testDomains dummyRealAdv
    ucWithinCalls 1 10 honestDeliverTest
    (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false 1 [])

example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let A := dummyAdversary 2 AuthChanRealQ AuthChanRealR
    let env := authHonestDeliverEnv [true] [false] [true] false
    ∃ S pS, S.PolyBounded pS ∧ pS.eval 1 ≤ 11 ∧
      advantage (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
        A S ∅ env 1 [] = 0 := by
  intro lenDom D A env
  obtain ⟨S, pS, hSB, hSP, hAdv⟩ := authChannel_realizesWithin D _ _ A 1
    (dummyAdversary_polyBounded 2 AuthChanRealQ AuthChanRealR)
  have hZ : env.PolyBounded (Polynomial.C 10) := fun κ z => by
    simpa [env, ucWithinCalls] using
      authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false κ z
  have hP1 : pS.eval 1 ≤ 11 := by
    have h := hSP 1
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat] using h
  exact ⟨S, pS, hSB, hP1, nonpos_iff_eq_zero.mp (hAdv ∅ env (Polynomial.C 10) hZ 1 [])⟩

-- Budget arithmetic and modular composition check for `authChannel_compose_indistinguishableWithin`
-- instantiated on self-realizing `fsig.toProtocol` (`0 ≤ 43/100`): checks `ucCompSimBound 3 2 = 11`
-- and `ucAbsorbBound 10 2 = 43 < 100`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let S_Sig := dummyAdversary 2 (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)
    let εSig : ℕ → ℕ → ℝ≥0 := fun _ q => (q : ℝ≥0) / 100
    ucCompSimBound 3 2 = 11 ∧
      ucAbsorbBound 10 2 = 43 ∧
      εSig 1 (ucAbsorbBound 10 2) < 1 ∧
      (compSim (authChannelSim D) (hybridSim S_Sig) 1 ∅).IsBounded 11 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true] false
              aux := [] } 1).advantage
          (ucGame (fauth D.msg).toProtocol (compSim (authChannelSim D) (hybridSim S_Sig))
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true] false
              aux := [] } 1) ≤
        εSig 1 (ucAbsorbBound 10 2) := by
  intro lenDom D S_Sig εSig
  have hSSig : ∀ (κ : ℕ) (C : Finset (Fin 2)), (S_Sig κ C).IsBounded ((fun _ => 1) κ) :=
    fun κ C => by
      simpa [S_Sig] using dummyAdversary_polyBounded 2
        (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR) κ C
  have hSig :
      Game.IndistinguishableWithin (ucDummyGame fsig.toProtocol)
        (ucGame fsig.toProtocol S_Sig) ucWithinCalls εSig := by
    intro κ qZ test _
    change (ucDummyGame fsig.toProtocol test κ).advantage
        (ucDummyGame fsig.toProtocol test κ) ≤ εSig κ qZ
    rw [Game.advantage_self]
    exact zero_le
  obtain ⟨hCompB, hCompInd⟩ := authChannel_compose_indistinguishableWithin D fsig.toProtocol S_Sig
    hSSig hSig ucWithinCalls (fun _ q => q) (fun _ _ _ h => h)
  refine ⟨rfl, rfl, ?_, hCompB 1 ∅, ?_⟩
  · simp [εSig, ucAbsorbBound]
    norm_num
  · exact hCompInd 1 10
      { corrupted := ∅
        env := authHonestDeliverEnv [true] [false] [true] false
        aux := [] }
      (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true] false 1 [])

-- Honest completeness holds even when `D.sig 1 σ = false` (`σ = [true, false]`), while an
-- out-of-domain key (`pk = [true, false]`) yields `0` even with corrupted sender `{0}`/`{1}`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let dom' : ℕ → List Bool → Bool := fun _ w => decide (w.length = 0)
    let ε : ℕ → ℕ → ℝ≥0 := fun _ q => if q ≤ 10 then (3 : ℝ≥0) / 4 else 1
    D.sig 1 [true, false] = false ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := ∅
          env := authHonestDeliverEnv [true] [false] [true, false] false
          aux := [] } 1).succProbability = 1 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := {(0 : Fin 2)}
          env := authHonestDeliverEnv [true] [true, false] [true, false] false
          aux := [] } 1).succProbability = 0 ∧
      (ucGame (fauth dom').toProtocol (authChannelSim D)
        { corrupted := {(0 : Fin 2)}
          env := authHonestDeliverEnv [true] [false] [true] false
          aux := [] } 1).succProbability = 0 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true, false] false
              aux := [] } 1).advantage
          (ucGame (fauth dom').toProtocol (authChannelSim D)
            { corrupted := ∅
              env := authHonestDeliverEnv [true] [false] [true, false] false
              aux := [] } 1) = 1 ∧
      ε 1 10 < 1 ∧
      ¬Game.IndistinguishableWithin
          (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
          (ucGame (fauth dom').toProtocol (authChannelSim D)) ucWithinCalls ε := by
  intro lenDom D dom' ε
  have hOk := succProbability_authChannel_honestDeliver_eq_one D 1 ∅ (by decide) (by decide)
    [true] [false] [true, false] false (by decide) (by decide) []
  have hBadKey := succProbability_authChannel_honestDeliver_invalidKey_eq_zero D 1 {(0 : Fin 2)}
    [true] [true, false] [true, false] false (by decide) []
  have hIdeal := succProbability_fauth_honestDeliver_eq_zero dom' 1 {(0 : Fin 2)}
    (authChannelSim D) [true] [false] [true] false (by decide) []
  have hAdv := advantage_authChannel_domainMismatch_eq_one D dom' 1 ∅ (by decide) (by decide)
    (authChannelSim D) [true] [false] [true, false] false (by decide) (by decide) (by decide) []
  have hEps : ε 1 10 < 1 := by
    simp [ε]
    norm_num
  have hNot : ¬Game.IndistinguishableWithin
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
      (ucGame (fauth dom').toProtocol (authChannelSim D)) ucWithinCalls ε := by
    refine Game.IndistinguishableWithin.not_of_lt 1 10
      ⟨∅, authHonestDeliverEnv [true] [false] [true, false] false, []⟩
      (authHonestDeliverEnv_withinCalls ∅ [true] [false] [true, false] false 1 []) ?_
    simpa [hAdv] using hEps
  exact ⟨rfl, hOk, hBadKey, hIdeal, hAdv, hEps, hNot⟩

-- Corruption boundary separation via `authForgeEnv`: honest sender `0 ∉ C` gives `0` even for
-- out-of-domain `(m₀, m, pk)`, while corrupted sender `0 ∈ C` (`C = {0}`) with valid `(m, pk)`
-- gives `succProbability = 1`.
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    ucWithinCalls 1 9
      { corrupted := ∅
        env := authForgeEnv [true, false] [true, false] [true, false] [true]
        aux := [] } ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := ∅
          env := authForgeEnv [true, false] [true, false] [true, false] [true]
          aux := [] } 1).succProbability = 0 ∧
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)
        { corrupted := {(0 : Fin 2)}
          env := authForgeEnv [true] [false] [false] [true]
          aux := [] } 1).succProbability = 1 := by
  intro lenDom D
  have hCalls := authForgeEnv_withinCalls ∅ [true, false] [true, false] [true, false] [true] 1 []
  have hHonest := succProbability_authChannel_forge_honestSender_eq_zero D 1 ∅
    (by decide) (by decide) [true, false] [true, false] [true, false] [true] []
  have hCorrupt := succProbability_authChannel_forge_corruptSender_eq_one D 1 {(0 : Fin 2)}
    (by decide) (by decide) [true] [false] [false] [true] (by decide) (by decide) []
  exact ⟨hCalls, hHonest, hCorrupt⟩

end CslibFrontierTests.Crypto.ConcreteUcAuthChannel
