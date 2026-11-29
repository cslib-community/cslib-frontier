/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize

/-! # Tests for the realization of the signature functionality

The statements of `UCSignature/Realize.lean` quantify over the tests that the profile `sigSource`
accepts. The first test below exhibits an accepted test: a concrete environment that makes one
call, together with the dummy adversary, for an arbitrary signature scheme. For an unforgeable
scheme it then applies `sig_dummy_witness` and `sig_witness` to that test. The second test applies
`sig_emulatesOn` to the dummy adversary. The environment and the adversary are concrete; the
scheme is abstract, with unforgeability as its only hypothesis. -/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureRealizeTests

open Turing.MultiTapeTM Cslib.Probability

/-- An accepted test, and the two witnesses on it. The environment sends one input to party `1`,
which is corrupted, and outputs `true`. It is strict polynomial time: it makes one call and reads
the reply up to the reply bound. The router answers an input of a corrupted party with `none`,
whose encoding is the empty word, so the replies of the signature protocol fit the cap `0`
(`SigReplyFit`), and the replies of the dummy adversary are capped because it only forwards. For
an unforgeable scheme, the execution of the signature protocol is therefore close to the
execution of `fsig` with the simulator `sigSim S` (`sig_dummy_witness`), and to the one with the
simulator composed with the dummy adversary (`sig_witness`). The signer may be honest or
corrupted. -/
example (S : WordSignatureScheme) (hS : S.EUFCMA) (C : Finset (Fin 2)) (hC : (1 : Fin 2) ∈ C)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hZ : Z = fun _ _ =>
      ProbOracleComp.query (Sum.inl (1, SigInput.pollKey)) >>= fun _ => pure true) :
    Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) C Z)
        (exec fsig.toProtocol (sigSim S) C Z) ∧
      Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) C Z)
        (exec fsig.toProtocol (compSim (sigSim S) (dummyAdversary 2 _ _)) C Z) := by
  have htest : (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) C Z := by
    subst hZ
    refine ⟨?_, ?_, ?_⟩
    · -- The environment is strict polynomial time.
      have hq : IsOraclePPTOn
          (Operation := (WordInterface.exec sigPartyPort sigRealNetPort).Channel) encEnvParam
          ((WordInterface.exec sigPartyPort sigRealNetPort).reply
            (Sum.inl (1, SigInput.pollKey)))
          (fun e : EnvParam => ProbOracleComp.lowerWith
            (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound
            (ProbOracleComp.query (Sum.inl (1, SigInput.pollKey)))) :=
        (WordInterface.exec sigPartyPort sigRealNetPort).isOraclePPTOn_lowerWith_query
          (query := fun _ : EnvParam => Sum.inl (1, SigInput.pollKey))
          (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)
      refine (hq.map (ComputableInPolyTime.const (encOut := encBool) true)).congr
        fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
      simp [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
    · -- The replies of the dummy adversary to the environment are capped.
      apply Computational.ReplyCap.of_global
      simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
        (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))
    · -- The replies of the routed protocol to the environment fit the cap `0`.
      rw [absorbAdversary_dummy]
      refine ⟨fun _ => 0, ComputableInPolyTime.const 0, fun e State oracle sO s0 _ => ?_⟩
      have hrun : ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
            (((corruptRouter C (sigProtocol S e.secParam C)).handle
              (Sum.inl (1, SigInput.pollKey))).run s0)) sO = PMF.pure ((none, s0), sO) := by
        rw [corruptRouter_handle_inl_of_mem C _ hC]
        exact ProbOracleComp.runWith_pure _ _ _
      refine RepliesFitOn.query (fun x hx => ?_) (fun _ _ => .pure _ _ _)
      obtain rfl : x = ((none, s0), sO) := by
        rw [hrun] at hx
        exact (PMF.mem_support_pure_iff _ _).mp hx
      exact Nat.le_refl 0
  exact ⟨(sig_dummy_witness S hS).close C Z htest,
    (sig_witness S hS sigRealNetPort _
      ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩).close C Z htest⟩

/-- Emulation is not vacuous on the side of the adversary. The dummy adversary is eligible for
the profile of the signature protocol, so `sig_emulatesOn` gives a simulator that is eligible for
the profile of `fsig` and whose execution is close on every accepted test of the dummy
adversary. -/
example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    ∃ Sim, (sigTarget _ _).Eligible sigRealNetPort Sim ∧
      ∀ C Z, (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
          (dummyAdversary 2 _ _) C Z →
        Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) C Z)
          (exec fsig.toProtocol Sim C Z) := by
  obtain ⟨Sim, w⟩ := sig_emulatesOn S hS sigRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩
  exact ⟨Sim, w.eligible, w.close⟩

end Cslib.Crypto.Protocols.UC.SignatureRealizeTests
