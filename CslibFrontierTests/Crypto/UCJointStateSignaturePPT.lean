/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PPT

/-! # Tests for the strict polynomial-time side of joint-state signatures

The words of the ports of `JointStateSignature/Ports.lean` at two sessions, the conditions of the
class `jucSigSource` for the dummy adversary and for an adversary that is not the dummy adversary,
and a strict polynomial-time environment that runs the joint-state signature protocol in both
sessions, on which the three statements of `JointStateSignature/Realize.lean` are applied.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateSignaturePPTTests

open Turing.MultiTapeTM Cslib.Probability

/-! ### Words of the ports at two sessions -/

/-- An input to a session carries the framed unary index of the session in front of the input. -/
example : (jucIOPort 2).query ⟨0, .keyGen⟩ = [false, false] ∧
    (jucIOPort 2).query ⟨1, .pollKey⟩ = [true, true, false, true, false] := ⟨rfl, rfl⟩

/-- A party input carries the index of the party and then the index of the session. -/
example : (jucPartyPort 2).query (1, ⟨0, .sign [true]⟩) =
    [true, true, false, false, true, true, false, true] := rfl

/-- Scheduling queries: `key j` has the tag `false` and `submit i j` the tag `true`; the reply is
the empty word. -/
example : (jucTickPort 2).query (.key 1) = [false, true, true, false] ∧
    (jucTickPort 2).query (.submit 1 0) = [true, true, true, false, false] ∧
    (jucTickPort 2).reply () = [] := ⟨rfl, rfl, rfl⟩

/-- A backdoor query carries the index of the copy that it addresses. -/
example : (jucBackPort 2).query ⟨1, .pollKeyGen⟩ = [true, true, false, false] ∧
    (jucBackPort 2).query ⟨0, .deliverSign [true]⟩ = [false, true, true, true, false, true] :=
  ⟨rfl, rfl⟩

/-- Behind routing: a scheduling query of the protocol, and a backdoor query to a copy. -/
example : (jucRealNetPort 2).query (.inr (.inl (.key 1))) =
      [true, false, false, true, true, false] ∧
    (jucIdealNetPort 2).query (.inr ⟨1, .pollKeyGen⟩) = [true, true, true, false, false] :=
  ⟨rfl, rfl⟩

/-- Replies: the answer to a scheduling query, and an absent output of a corrupted party. -/
example : (jucRealNetPort 2).reply (.inr (.inl ())) = [true, false] ∧
    (jucIdealNetPort 2).reply (.inl none) = [false] := ⟨rfl, rfl⟩

/-- Words are read back: the index of the party, the index of the session and the payload. -/
example : (jucPartyPort 2).queryDecoder.decode
      [true, true, false, false, true, true, false, true] = (1, ⟨0, .sign [true]⟩) ∧
    (jucTickPort 2).queryDecoder.decode [true, true, true, false, false] = .submit 1 0 ∧
    (jucBackPort 2).queryDecoder.decode [true, true, false, false] = ⟨1, .pollKeyGen⟩ ∧
    (jucRealNetPort 2).replyDecoder.decode [true, false] = .inr (.inl ()) := ⟨rfl, rfl, rfl, rfl⟩

/-- Decoders are total. The empty word decodes to the first query of each port, and a session
index that is out of range is reduced: the unary index `3` names the session `1`. -/
example : (jucTickPort 2).queryDecoder.decode [] = .key 0 ∧
    (jucBackPort 2).queryDecoder.decode [] = ⟨0, .pollKeyGen⟩ ∧
    (jucRealNetPort 2).queryDecoder.decode [] = .inl (0, ⟨0, .keyGen⟩) ∧
    (jucIdealNetPort 2).queryDecoder.decode [] = .inl (0, ⟨0, .keyGen⟩) ∧
    (jucTickPort 2).queryDecoder.decode
      [false, true, true, true, true, true, true, false] = .key 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reply words with missing or trailing bits. -/
example : (jucRealNetPort 2).replyDecoder.decode [] = .inl none ∧
    (jucIdealNetPort 2).replyDecoder.decode [true, true, true, true] = .inr .ack := ⟨rfl, rfl⟩

/-! ### The dummy adversary -/

/-- The dummy adversary meets both conditions of the class `jucSigSource`. -/
example : (jucSigSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
    (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (jucRealNetPort 2), jucSigAdversaryAdmissible_dummy 2⟩

/-- Against the dummy adversary, every strict polynomial-time environment and every set of
corrupted parties is an accepted test, and `jucSigSim 2` simulates on it. -/
example (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
    (hZ : Z.IsPPT (jucPartyPort 2) (jucRealNetPort 2)) :
    Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C Z)
      (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) C Z) :=
  (jucSig_dummy_witness 2).close C Z ⟨hZ, trivial⟩

/-! ### An adversary that is not the dummy adversary -/

/-- A concrete adversary other than the dummy adversary meets both conditions of the class
`jucSigSource`, with no assumption. Its control port carries no information (`jucUnitPort`). On
every request it sends the scheduling query `key 0` to the network of the protocol, discards the
reply and answers `()`; it keeps no state.

Strict polynomial time is shown by a certificate built here: the state word is empty, an
activation is one lowered call, and the growth bound is `0`, which does not depend on the reply
bound. The request that the adversary sends has four bits, so the cost of an activation is `5`.
The composed simulator is then strict polynomial time (`isPPT_compSim_jucSigSim`) and simulates
the adversary on every strict polynomial-time environment (`jucSig_witness`). -/
example
    (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit)
    (hA : A = fun _ _ =>
      { State := PUnit
        init := pure PUnit.unit
        handle := fun _ => StateT.lift do
          let _ ← ProbOracleComp.query (Sum.inr (Sum.inl (JucNetQ.key 0)))
          pure () }) :
    (jucSigSource 2 jucUnitPort).Eligible jucUnitPort A ∧
      (jucSigTarget 2 Unit Unit).Eligible jucUnitPort (compSim (jucSigSim 2) A) ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit),
        Z.IsPPT (jucPartyPort 2) jucUnitPort →
          Computational.Close (exec (jucSigProtocol 2) A C Z)
            (exec (fsig.multiSession (Fin 2)).toProtocol (compSim (jucSigSim 2) A) C Z) := by
  have hadm : JucSigAdversaryAdmissible 2 jucUnitPort A := by
    subst hA
    refine ⟨⟨{ codec := fun _ _ => punitWordCodec
               init := ?_
               handle := ?_
               normalize := ComputableInPolyTime.const
                 (encIn := encPair (encPPTParam 2) encBits) (encOut := encBits) []
               growth := fun _ _ => 0
               growth_poly := PolyBounded.const 0
               preserve := ?_ }, fun _ _ _ => le_rfl⟩, 5, 0, fun κ C q s => ?_⟩
    · change IsPPTOn (encPPTParam 2) encBits (fun _ => pure [])
      exact (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    · have hcall : IsOraclePPTOn (Operation := Unit)
          (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits
          (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
            (WordInterface.net (jucRealNetPort 2)).reply (Sum.inr (Sum.inl (JucNetQ.key 0))) <$>
              ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort 2)) x.1.replyBound
                (ProbOracleComp.query (Sum.inr (Sum.inl (JucNetQ.key 0))))) := by
        refine (WordInterface.net (jucRealNetPort 2)).isOraclePPTOn_lowerWith_query
          (query := fun _ : PPTParam 2 × (Unit × List Bool) × List Bool =>
            Sum.inr (Sum.inl (JucNetQ.key 0)))
          (limit := fun x => x.1.replyBound) (.const _) (.const _) ?_
        unfold encHandlerCall
        fun_prop
      have hpair := hcall.map (ComputableInPolyTime.const (encIn := encBits)
        (encOut := encPair encBits encBits) (([], []) : List Bool × List Bool))
      refine hpair.congr fun x State oracle s => ?_
      simp only [wordHandle, punitWordCodec, StateT.run, StateT.lift, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply]
      rfl
    · intro p request s result hresult
      dsimp only [wordHandle] at hresult
      rw [OracleComp.mem_supportWith_map_iff] at hresult
      rcases hresult with ⟨x, _, rfl⟩
      exact Nat.le_refl 0
    · refine OracleComp.IsCostBounded.mono
        (OracleComp.IsCostBounded.bind
          (OracleComp.IsCostBounded.bind
            (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.key 0)))))
            fun _ => OracleComp.IsCostBounded.pure () 0)
          fun a => OracleComp.IsCostBounded.pure (a, s) 0) ?_
      rw [Nat.pow_zero]
      decide
  have helig : (jucSigSource 2 jucUnitPort).Eligible jucUnitPort A := by
    obtain ⟨a, -⟩ := hadm.steady
    exact ⟨⟨a⟩, hadm⟩
  exact ⟨helig, ⟨isPPT_compSim_jucSigSim 2 hadm, trivial⟩,
    fun C Z hZ => (jucSig_witness 2 jucUnitPort A helig).close C Z ⟨hZ, trivial⟩⟩

/-! ### A run of the protocol in two sessions -/

/-- An accepted test in which the protocol runs in both sessions, and the three statements on it.
Both parties are honest and the adversary is the dummy adversary. The environment gives the
verifier `1` a verification input in the session `0` and another in the session `1`, has the
adversary schedule the verifier in both sessions (`submit 1 0`, `submit 1 1`), which sends the two
requests, tagged by their sessions, to the shared copy of `fsig`, has the adversary deliver a
verdict to that copy, polls the verifier in the session `1`, and outputs `true` exactly when the
reply is the verdict `true`.

The environment is strict polynomial time: it makes six calls, reads each reply up to the reply
bound, and compares the last one. This is all that an accepted test of `jucSigSource` asks. The
execution of the protocol is therefore close to the execution of the multi-session functionality
with `jucSigSim 2` (`jucSig_dummy_witness`), with that simulator composed with the dummy
adversary (`jucSig_witness`), and with the simulator that `jucSig_emulatesOn` gives for the dummy
adversary, which is in the class `jucSigTarget`. -/
example
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
    (hZ : Z = fun _ _ => do
      let _ ← ProbOracleComp.query (Sum.inl (1, ⟨0, SigInput.verify [] [true] []⟩))
      let _ ← ProbOracleComp.query (Sum.inl (1, ⟨1, SigInput.verify [] [false] []⟩))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 0))))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 1))))
      let _ ← ProbOracleComp.query
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))))
      let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, ⟨1, SigInput.pollVerify⟩))
      return decide (r = some (SigOutput.verified true))) :
    (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
        (dummyAdversary 2 _ _) ∅ Z ∧
      Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ Z)
        (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ Z) ∧
      Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ Z)
        (exec (fsig.multiSession (Fin 2)).toProtocol
          (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) ∅ Z) ∧
      ∃ Sim, (jucSigTarget 2 _ _).Eligible (jucRealNetPort 2) Sim ∧
        Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ Z)
          (exec (fsig.multiSession (Fin 2)).toProtocol Sim ∅ Z) := by
  have htest : (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (dummyAdversary 2 _ _) ∅ Z := by
    subst hZ
    refine ⟨?_, trivial⟩
    let get (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2) (e : EnvParam) :=
      ProbOracleComp.lowerWith (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2))
        e.replyBound (ProbOracleComp.query q)
    have hget (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2) :
        IsOraclePPTOn
          (Operation := (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).Channel)
          encEnvParam ((WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).reply q)
          (get q) := by
      exact (WordInterface.exec (jucPartyPort 2)
        (jucRealNetPort 2)).isOraclePPTOn_lowerWith_query
        (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
        (by fun_prop)
    have hthen (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2)
        {rest : EnvParam → WordOracleComp
          (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).Channel Bool}
        (hrest : IsOraclePPTOn encEnvParam encBool rest) :
        IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
      (hget q).bind_with (second := fun e _ => rest e)
        (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
    have hpoll := (hget (Sum.inl (1, ⟨1, SigInput.pollVerify⟩))).map
      (show ComputableInPolyTime (fun r => decide (r = some (SigOutput.verified true)))
        (jucPartyPort 2).reply encBool from
        ComputableInPolyTime.id'.decide_eq' (.const (some (SigOutput.verified true))))
    refine (hthen (Sum.inl (1, ⟨0, SigInput.verify [] [true] []⟩))
      (hthen (Sum.inl (1, ⟨1, SigInput.verify [] [false] []⟩))
        (hthen (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 0))))
          (hthen (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 1))))
            (hthen (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))))
              hpoll))))).congr
      fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    simp [get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
  have hdummy : (jucSigSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 (jucRealNetPort 2), jucSigAdversaryAdmissible_dummy 2⟩
  refine ⟨htest, (jucSig_dummy_witness 2).close ∅ Z htest,
    (jucSig_witness 2 (jucRealNetPort 2) _ hdummy).close ∅ Z htest, ?_⟩
  obtain ⟨Sim, w⟩ := jucSig_emulatesOn 2 (jucRealNetPort 2) (dummyAdversary 2 _ _) hdummy
  exact ⟨Sim, w.eligible, w.close ∅ Z htest⟩

end Cslib.Crypto.Protocols.UC.JointStateSignaturePPTTests
