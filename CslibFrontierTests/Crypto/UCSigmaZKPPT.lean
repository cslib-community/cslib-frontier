/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimBounds

/-!
# Module-Mode Client Tests for Strict-PPT `SigmaZK` and Parallel Repetition

Ordinary `module` client (zero public declarations, zero linter suppressions) exercising
`Ports.lean`, `SimBounds.lean`, `Certificates.lean`, `Realize.lean`, and `Repetition.lean`:

1. Concrete wire-layout `decide` checks matching the `Ports.lean` docstrings and off-image total
   decoding on short/empty words.
2. Definitional `rfl` checks matching `sigmaZKRealNetPort` with `Computational.outerNetPort` and
   `zkPartyPort` party-index computability.
3. Pre-padded state codec checks (`encSimState` pad length and off-image pad restoration).
4. Admissibility of both `dummyAdversary` and a concrete non-dummy stateless adversary dropping
   routed party queries (`.inl _ ↦ .inl none`).
5. Non-vacuous end-to-end instantiation of `sigmaZK_emulatesOn_admissible` and
   `sigmaZKDummyWitness` (with `pollEnv`) on the non-empty equality relation `w = x` over `Bool`
   with `(κ + 1)`-bit uniform challenges (`BitString.sampleList`) over unbounded `List Bool`
   carriers.
6. Concrete toy `(ZMod 2)²` parallel-repeated `SigmaProtocol.schnorr` witness exercising
   `sigmaZK_listRepetition_emulatesOn_admissible`, `dummyAdversary` + `pollEnv` closeness,
   and concrete `listRepetitionSim` evaluations at the padding and trimming challenge-list
   boundaries.
-/

namespace CslibFrontierTests.Crypto.UCSigmaZKPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.SigmaZKInternal Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete wire-layout and off-image decoding checks -/

example :
    (zkBackPort Decoder.bool).query .query = [false, false] ∧
      (zkBackPort Decoder.bool).query .deliver = [false, true] ∧
      (zkBackPort Decoder.bool).query (.corruptProve true) = [true, true] ∧
      (zkBackPort Decoder.bool).reply none = [] ∧
      (zkBackPort Decoder.bool).reply (some false) = [true, false] := by
  decide

example :
    (valComBackPort Decoder.bool).query .query = [] ∧
      (valComBackPort Decoder.bool).query .deliverCommit = [true, false] ∧
      (valComBackPort Decoder.bool).query .deliverOpen = [true, true] ∧
      (valComBackPort Decoder.bool).reply none = [] ∧
      (valComBackPort Decoder.bool).reply (some .receipt) = [true] ∧
      (valComBackPort Decoder.bool).reply (some (.opened true)) = [true, true, true] := by
  decide

example :
    (valComInputPort Decoder.bool).query (.commit false) = [false, false] ∧
      (valComInputPort Decoder.bool).query .openCom = [true, false] ∧
      (valComInputPort Decoder.bool).query .query = [true, true] ∧
      (valComInputPort Decoder.bool).reply .receipt = [] ∧
      (valComInputPort Decoder.bool).reply (.opened true) = [true, true] := by
  decide

example :
    (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .initChallenge = [false] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .readCommit =
        [false, true, false] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .readResp =
        [false, true, true] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query (.deliverResp true) =
        [true, true, true] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).reply .ack = [] := by
  decide

example :
    (zkInputPort Decoder.bool Decoder.bool).query .query = [] ∧
      (zkInputPort Decoder.bool Decoder.bool).query (.prove true false) =
        [true, true, true, false, false] ∧
      (zkPartyPort Decoder.bool Decoder.bool).queryDecoder.decode [] = (0, ZKInput.query) ∧
      (zkBackPort Decoder.bool).replyDecoder.decode [] = none ∧
      (zkBackPort Decoder.bool).replyDecoder.decode [true] = some false := by
  decide

/-! ### 2. Definitional `outerNetPort` and `WordPort.party` layout checks -/

example {W X T E Z : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    {encT : T ↪ List Bool} {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) :
    sigmaZKRealNetPort decX decW decT decE decZ =
      Computational.outerNetPort (zkPartyPort decX decW) (sigmaZKNetPort decX decT decZ)
        (valComPartyPort decE) (valComBackPort decE) :=
  rfl

example {W X : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) :
    zkIdealNetPort decX decW = WordPort.sum (zkPartyPort decX decW) (zkBackPort decX) ∧
      ComputableInPolyTime
        (fun w => ((zkPartyPort decX decW).queryDecoder.decode w).1)
        encBits (encFinite (Fin 2)) :=
  ⟨rfl, WordPort.computable_partyIndex (zkInputPort decX decW)⟩

/-! ### 3. Pre-padded state codec: reserve pad length and off-image normalization -/

example :
    let wc := simStateWordCodec 3 2 Decoder.bool Decoder.bool Decoder.bits Decoder.bool
    let e : List Bool := [true, false]
    let s : SigmaZKSimState Bool Bool (List Bool) Bool :=
      ⟨.active e ⟨false, false, false⟩, .idle, none, false⟩
    let offImg : List Bool :=
      encPaddedRep encBool encBool encBits encBool (false, s.fcom, .idle, .inl 0)
    (wc.enc s).length = offImg.length + 12 ∧
      wc.decode offImg = s ∧
      wc.decode (wc.enc (wc.decode offImg)) = s := by
  intro wc e s offImg
  have hd : wc.decode offImg = s := by
    simp only [wc, offImg, simStateWordCodec, Decoder.decode_enc]; rfl
  exact ⟨by decide, hd, by rw [hd, wc.decode_enc]⟩

/-! ### 4. Non-dummy `SigmaZKAdversaryAdmissible` witness (drops `.inl _` party queries) -/

example :
    let realP := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool
      (Decoder.list Decoder.bool) Decoder.bool
    let dropPartyAdv : ExecAdversary 2 (ZKInput Bool Bool) (ZKOutput Bool)
        (SigmaZKFullNetQ Bool Bool (List Bool) Bool)
        (SigmaZKFullNetR Bool Bool (List Bool) Bool)
        (RoutedNetQ 2 (ZKInput Bool Bool) (SigmaZKFullNetQ Bool Bool (List Bool) Bool))
        (RoutedNetR (ZKOutput Bool) (SigmaZKFullNetR Bool Bool (List Bool) Bool)) :=
      fun _ _ => {
        State := PUnit
        init := pure .unit
        handle := fun q s => match q with
          | .inl _ => pure (.inl none, s)
          | .inr r => (fun rep => (rep, s)) <$> ProbOracleComp.query (Sum.inr r)
      }
    SigmaZKAdversaryAdmissible Decoder.bool Decoder.bool Decoder.bool
      (Decoder.list Decoder.bool) Decoder.bool realP dropPartyAdv := by
  intro realP dropPartyAdv
  let hcert : PPTCertificate dropPartyAdv (WordInterface.net realP) (WordInterface.net realP) := by
    let eH := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    have hrb : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        x.1.replyBound) eH encUnary := by unfold eH encHandlerCall; fun_prop
    have hq := realP.queryDecoder.computableInPolyTime.comp
      (by unfold eH encHandlerCall; fun_prop :
        ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
          eH encBits)
    have hfwd := ((IsOraclePPTOn.query_take () hq.encoding_comp hrb).map
      realP.replyDecoder.computableInPolyTime).map
        ((ComputableInPolyTime.id'.encoding_comp).prod
          (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)))
    have hdrop : IsOraclePPTOn (Operation := Unit) eH (encProd encBits encBits)
        (fun _ => pure (realP.reply (.inl none), [])) :=
      (ComputableInPolyTime.const (realP.reply (.inl none), [])).isOraclePPTOn
    refine {
      codec := fun _ _ => ⟨encUnit, fun _ => .unit, fun _ => rfl⟩
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
        simp [dropPartyAdv]
      normalize := .const []
      handle := (IsOraclePPTOn.cond
        ((ComputableInPolyTime.sumElim (.const true) (.const false)).comp hq) hdrop hfwd).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
          dsimp only [wordHandle, dropPartyAdv, StateT.run, ProbOracleComp.lowerWith,
            Function.comp_apply]
          have hcase (q : RoutedNetQ 2 (ZKInput Bool Bool)
              (SigmaZKFullNetQ Bool Bool (List Bool) Bool)) :
              (if Sum.elim (fun _ => true) (fun _ => false) q = true then
                pure (realP.reply (.inl none), ([] : List Bool))
              else
                (fun a => (realP.reply a, [])) <$> realP.replyDecoder.decode <$>
                  List.take x.1.replyBound <$> ProbOracleComp.query ((), realP.query q)) =
              (fun result => (realP.reply result.1, encUnit result.2)) <$>
                ProbOracleComp.simulate ((WordInterface.net realP).lowerQuery x.1.replyBound)
                  (match q with
                    | .inl _ => pure (.inl none, PUnit.unit)
                    | .inr r => (fun rep => (rep, PUnit.unit)) <$>
                        ProbOracleComp.query (Sum.inr r)) := by
            cases q <;>
              simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true,
                ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
                ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
                map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] <;> rfl
          exact hcase (realP.queryDecoder.decode x.2.1.2))
      growth := fun _ _ => 0
      growth_poly := PolyBounded.const 0
      preserve := fun _ _ _ _ hr => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr; exact le_rfl }
  refine ⟨hcert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit), ?_⟩
  obtain ⟨cq, dq, hq⟩ := realP.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine ⟨fun _ req => cq * (req.length + 1) ^ dq, by fun_prop, fun _ _ req _ => ?_⟩
  cases hdec : realP.queryDecoder.decode req with
  | inl _ => exact OracleComp.QueriesSatisfy.pure _
  | inr r =>
    have hb := hq req; rw [hdec] at hb
    refine (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query ?_)
    rcases r with (_ | _ | ⟨x, t⟩ | _ | _) | (⟨i, e | _ | _⟩ | _) <;> try trivial
    · exact ⟨(length_encX_le_sigmaZKRealNetPort_deliverCommit _ _ _ _ _ x t).trans hb,
        (length_encT_le_sigmaZKRealNetPort_deliverCommit _ _ _ _ _ x t).trans hb⟩
    · exact (length_encE_le_sigmaZKRealNetPort_commit _ _ _ _ _ i e).trans hb

/-! ### 5. Non-vacuous end-to-end witness for `sigmaZK_emulatesOn_admissible` -/

example (C : Finset (Fin 2)) :
    let decE := Decoder.bits
    let pParty := zkPartyPort Decoder.bool Decoder.bool
    let pReal := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
    let idProto : SigmaProtocol Bool Bool Bool (List Bool) Bool := {
      State := Unit
      commit := fun _ x => PMF.pure (x, ())
      respond := fun w _ _ _ => w
      verify := fun x t _ z => decide (x = t ∧ x = z)
    }
    let cfg : SigmaZKParams Bool Bool Bool (List Bool) Bool := {
      rel := fun w x => w = x
      proto := fun _ => idProto
      sampleCommit := fun _ _ x => pure (x, ())
      sampleChallenge := fun κ => BitString.sampleList (κ + 1)
    }
    let simComp : ℕ → Bool → List Bool → ProbComp (Bool × Bool) :=
      fun _ x _ => pure (x, x)
    let pollEnv : Environment 2 (ZKInput Bool Bool) (ZKOutput Bool) _ _ := fun _ _ => do
      let out ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ZKInput.query))
      return out.isSome
    (∃ w x, cfg.rel w x) ∧
      (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _).Eligible pReal
        (sigmaZKSim cfg simComp) ∧
      ∃ S,
      (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _).Eligible pReal S ∧
      (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _).Tests pParty pReal S C pollEnv ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled
          (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C pollEnv) (fun _ => pure []) κ)
        (Computational.sampled
          (exec (fzkMembership (fun w x : Bool => w = x)).toProtocol S C pollEnv)
          (fun _ => pure []) κ)) := by
  intro decE pParty pReal idProto cfg simComp pollEnv
  have hverify : SigmaProtocol.EfficientVerifier cfg.proto
      (sigmaZKEncoding encBool encBool encBits encBool) := by
    refine ⟨fun p =>
      decide (Decoder.bool.decode p.2.1 = Decoder.bool.decode p.2.2.1 ∧
        Decoder.bool.decode p.2.1 = Decoder.bool.decode p.2.2.2.2), ?_, fun _ _ _ _ _ => rfl⟩
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
          (Decoder.bool.decode p.2.1, Decoder.bool.decode p.2.2.1,
            Decoder.bool.decode p.2.2.2.2))
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
        (encProd encBool (encProd encBool encBool)) := by
      fun_prop
    exact (ComputableInPolyTime.of_finite
      (fun q : Bool × Bool × Bool => decide (q.1 = q.2.1 ∧ q.1 = q.2.2))).comp hdec
  have hsim : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encBool encBool encBits encBool) simComp := by
    refine SigmaProtocol.Simulator.IsPPT.of_word
      (program := fun p => pure (p.2.1, p.2.1)) ?_ fun _ x _ => by
        rw [ProbComp.eval_pure, PMF.pure_map, ProbComp.eval_pure]; rfl
    exact (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.2.1, p.2.1))
        (SigmaProtocol.encSimulatorWordInput encUnary) (encProd encBits encBits)).isPPTOn
  have hppt : cfg.IsPPT simComp encBool encBool encBits encBool :=
    { verify := hverify
      sampleChallenge :=
        (by fun_prop : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary).sampleList
      sim := hsim }
  have hsec : SigmaZKSecurity cfg simComp (fun _ => 0) (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    { commit_realized := fun _ _ _ => rfl
      sound := fun _ =>
        ⟨fun _ _ _ z _ _ => z, fun _ _ _ _ _ _ _ hv _ => (of_decide_eq_true hv).2.symm⟩
      hvzk := fun _ w x hR _ => by
        subst hR
        simp only [cfg, idProto, simComp, SigmaProtocol.transcript, PMF.pure_map,
          ProbComp.eval_pure, ENNReal.coe_zero]
        exact CloseTo.refl _
      challenge_atom := fun κ es => by
        simpa [cfg, BitString.eval_sampleList, ENNReal.coe_div] using
          BitString.uniformList_apply_le (κ + 1) es }
  have hα : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    negligible_of_le negligible_one_div_two_pow fun κ => by
      gcongr
      · norm_num
      · omega
  have hemul := sigmaZK_emulatesOn_admissible cfg Decoder.bool Decoder.bool Decoder.bool decE
    Decoder.bool pReal hppt hsec negligible_zero hα
  obtain ⟨S, hw⟩ := hemul (dummyAdversary 2 _ _)
    (sigmaZKSourceProfile_eligible_dummy Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    unfold encEnvParam; fun_prop
  have hpoll : pollEnv.IsPPT pParty pReal :=
    (((IsOraclePPTOn.query_take (Operation := (WordInterface.exec pParty pReal).Channel)
      (Sum.inl ()) (.const (pParty.query (1, ZKInput.query))) hlim).map
        pParty.replyDecoder.computableInPolyTime).map
          (ComputableInPolyTime.optionIsSome .id')).congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [pollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl]
        exact (bind_pure_comp (m := ProbOracleComp _) Option.isSome _).symm)
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hdw := sigmaZKDummyWitness cfg Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
    hppt hsec negligible_zero hα
  exact ⟨⟨true, true, rfl⟩, hdw.eligible, S, hw.eligible, hw.carry C pollEnv ⟨hpoll, trivial⟩,
    hw.close C pollEnv ⟨hpoll, trivial⟩ (fun _ => pure []) hdraw⟩

/-! ### 6. Toy `(ZMod 2)²` parallel-repeated Schnorr witness (end-to-end) -/

example :
    let rel (α : ZMod 2) (u : ZMod 2 × ZMod 2) : Prop := α • ((1, 1) : ZMod 2 × ZMod 2) = u
    rel 1 (1, 1) ∧ ¬ ∃ α : ZMod 2, rel α (1, 0) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨α, h⟩; fin_cases α <;> cases h

example (C : Finset (Fin 2)) :
    let z2Eq : ZMod 2 ≃ Bool := {
      toFun := fun a => decide (a = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun a => by fin_cases a <;> rfl
      right_inv := fun b => by cases b <;> decide
    }
    let encZ2 := z2Eq.toEmbedding.trans encBool
    let decZ2 : Decoder encZ2 := Decoder.bool.mapEquiv z2Eq
    let decZ2Sq := Decoder.pair decZ2 decZ2
    let rel (α : ZMod 2) (u : ZMod 2 × ZMod 2) : Prop := α • ((1, 1) : ZMod 2 × ZMod 2) = u
    let proto := SigmaProtocol.schnorr z2Eq.symm.toEmbedding ((1, 1) : ZMod 2 × ZMod 2)
    let commit (_ : ZMod 2) (_ : ZMod 2 × ZMod 2) : ProbComp ((ZMod 2 × ZMod 2) × ZMod 2) := do
      let b ← ProbComp.uniform Bool; let r := z2Eq.symm b
      return (r • ((1, 1) : ZMod 2 × ZMod 2), r)
    let sim (u : ZMod 2 × ZMod 2) (c : Bool) : ProbComp ((ZMod 2 × ZMod 2) × ZMod 2) := do
      let b ← ProbComp.uniform Bool; let z := z2Eq.symm b
      return (z • ((1, 1) : ZMod 2 × ZMod 2) - z2Eq.symm c • u, z)
    let params := listRepetitionParams rel proto commit
    let pParty := zkPartyPort decZ2Sq decZ2
    let pReal := sigmaZKRealNetPort decZ2Sq decZ2 (Decoder.list decZ2Sq)
      (Decoder.list Decoder.bool) (Decoder.list decZ2)
    let pollEnv : Environment 2 (ZKInput (ZMod 2 × ZMod 2) (ZMod 2))
        (ZKOutput (ZMod 2 × ZMod 2)) _ _ := fun _ _ => do
      let out ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ZKInput.query))
      return out.isSome
    (∃ S,
      (sigmaZKTargetProfile decZ2Sq decZ2 _ _).Eligible pReal S ∧
      (sigmaZKTargetProfile decZ2Sq decZ2 _ _).Tests pParty pReal S C pollEnv ∧
      Negligible (fun k => Game.advantage
        (Computational.sampled
          (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) C pollEnv) (fun _ => pure []) k)
        (Computational.sampled
          (exec (fzkMembership (fun (α : ZMod 2) (u : ZMod 2 × ZMod 2) =>
            α • ((1, 1) : ZMod 2 × ZMod 2) = u)).toProtocol S C pollEnv) (fun _ => pure []) k))) ∧
    (∀ tz ∈ (listRepetitionSim false sim 1 (1, 1) [true]).eval.support,
      tz.1.length = 2 ∧ tz.2.length = 1 ∧
        (tz.1.zip ([true].zip tz.2)).all
          (fun (t, e, z) => proto.verify (1, 1) t e z) = true) ∧
    (∀ tz ∈ (listRepetitionSim false sim 0 (1, 1) [true, false]).eval.support,
      tz.1.length = 1 ∧ tz.2.length = 1 ∧
        (listRepetition proto 1).verify (1, 1) tz.1 [true] tz.2 = true) := by
  intro z2Eq encZ2 decZ2 decZ2Sq rel proto commit sim params pParty pReal pollEnv
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hunif : (ProbComp.uniform Bool).eval.map z2Eq.symm = PMF.uniformOfFintype (ZMod 2) := by
    ext a
    rw [ProbComp.eval_uniform, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
      tsum_eq_single (z2Eq a)]
    · simp [Probability.PMF.uniformOfFintype_apply]
    · intro b hb; simp [show a ≠ z2Eq.symm b from fun h => hb (by rw [h, z2Eq.apply_symm_apply])]
  have hcom : proto.CommitRealizedBy commit := fun _ _ => by
    simp only [commit, proto, SigmaProtocol.schnorr, SigmaProtocol.linear, ProbComp.eval_bind,
      ProbComp.eval_pure, ← hunif, PMF.map_comp, Function.comp_def,
      LinearMap.toSpanSingleton_apply]; rfl
  have hsimEq (u : ZMod 2 × ZMod 2) (c : Bool) : (sim u c).eval =
      SigmaProtocol.linearSimulate
        (fun _ => LinearMap.toSpanSingleton (ZMod 2) (ZMod 2 × ZMod 2) (1, 1))
        id z2Eq.symm.toEmbedding u c := by
    simp only [sim, SigmaProtocol.linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ← hunif, PMF.map_comp, Function.comp_def, LinearMap.toSpanSingleton_apply, id_eq,
      Equiv.coe_toEmbedding]; rfl
  have hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => proto)
      (sigmaZKEncoding (encProd encZ2 encZ2) (encProd encZ2 encZ2) encBool encZ2) := by
    refine ⟨fun p => proto.verify (decZ2Sq.decode p.2.1) (decZ2Sq.decode p.2.2.1)
      (Decoder.bool.decode p.2.2.2.1) (decZ2.decode p.2.2.2.2), ?_, fun _ x t e z => by
      simp only [Decoder.decode_enc]⟩
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
          (decZ2Sq.decode p.2.1, decZ2Sq.decode p.2.2.1,
            Decoder.bool.decode p.2.2.2.1, decZ2.decode p.2.2.2.2))
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
        (encProd (encProd encZ2 encZ2) (encProd (encProd encZ2 encZ2) (encProd encBool encZ2))) :=
      by fun_prop
    exact (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × Bool × ZMod 2 =>
        proto.verify q.1 q.2.1 q.2.2.1 q.2.2.2)).comp hdec
  have hsimPPT : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding (encProd encZ2 encZ2) (encProd encZ2 encZ2) encBool encZ2)
      (fun _ => sim) := by
    refine SigmaProtocol.Simulator.IsPPT.of_word (program := fun p => do
      let b ← ProbComp.uniform Bool
      let z := z2Eq.symm b
      let u := decZ2Sq.decode p.2.1
      let c := Decoder.bool.decode p.2.2
      return (encProd encZ2 encZ2 (z • ((1, 1) : ZMod 2 × ZMod 2) - z2Eq.symm c • u), encZ2 z))
      ?_ fun _ x e => by
      simp only [sim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind, Decoder.decode_enc]
      rfl
    let simPair : (ℕ × List Bool × List Bool) → Bool → List Bool × List Bool := fun p b =>
      (encProd encZ2 encZ2 (z2Eq.symm b • ((1, 1) : ZMod 2 × ZMod 2) -
        z2Eq.symm (Decoder.bool.decode p.2.2) • decZ2Sq.decode p.2.1),
        encZ2 (z2Eq.symm b))
    have hdec : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × Bool =>
          (decZ2Sq.decode q.1.2.1, Decoder.bool.decode q.1.2.2, q.2))
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool)
        (encProd (encProd encZ2 encZ2) (encProd encBool encBool)) := by
      unfold SigmaProtocol.encSimulatorWordInput; fun_prop
    have hleft : ComputableInPolyTime (fun q => (simPair q.1 q.2).1)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool) encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encProd encZ2 encZ2)
        (fun r : (ZMod 2 × ZMod 2) × Bool × Bool =>
          z2Eq.symm r.2.2 • ((1, 1) : ZMod 2 × ZMod 2) -
            z2Eq.symm r.2.1 • r.1)).comp hdec).encoding_comp
    have hright : ComputableInPolyTime (fun q => (simPair q.1 q.2).2)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool) encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encZ2) (fun b : Bool => z2Eq.symm b)).comp
        (by unfold SigmaProtocol.encSimulatorWordInput; fun_prop)).encoding_comp
    have hstep : ComputableInPolyTime (fun q => simPair q.1 q.2)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool)
        (encProd encBits encBits) :=
      hleft.prod hright
    have hunifPPT : IsPPTOn (SigmaProtocol.encSimulatorWordInput encUnary) encBool
        (fun _ => ProbComp.uniform Bool) := isPPTOn_uniform_bool _
    exact (hunifPPT.map_with (f := simPair) hstep).congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]; rfl
  have hemul := sigmaZK_listRepetition_emulatesOn_admissible proto (by decide) commit sim
    decZ2Sq decZ2 decZ2Sq Decoder.bool decZ2 pReal hver
    (isPPTOn_uniform_bool encUnary) hsimPPT hcom SigmaProtocol.schnorr_specialSoundness
    SigmaProtocol.schnorr_specialHVZK hsimEq
  obtain ⟨S, hw⟩ := hemul (dummyAdversary 2 _ _)
    (sigmaZKSourceProfile_eligible_dummy decZ2Sq decZ2 _ _ _)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    unfold encEnvParam; fun_prop
  have hpoll : pollEnv.IsPPT pParty pReal :=
    (((IsOraclePPTOn.query_take (Operation := (WordInterface.exec pParty pReal).Channel)
      (Sum.inl ()) (.const (pParty.query (1, ZKInput.query))) hlim).map
        pParty.replyDecoder.computableInPolyTime).map
          (ComputableInPolyTime.optionIsSome .id')).congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [pollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl]
        exact (bind_pure_comp (m := ProbOracleComp _) Option.isSome _).symm)
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  refine ⟨⟨S, hw.eligible, hw.carry C pollEnv ⟨hpoll, trivial⟩,
      hw.close C pollEnv ⟨hpoll, trivial⟩ (fun _ => pure []) hdraw⟩, ?_, ?_⟩
  · intro tz htz
    have hpad : (([true] ++ List.replicate (1 + 1 - [true].length) false).take (1 + 1) :
        List Bool) = [true, false] := by decide
    rw [listRepetitionSim, hpad] at htz
    simp only [sim, List.length_singleton, List.mapM_cons, List.mapM_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨b0, -, b1, -, rfl⟩
    simp [proto, SigmaProtocol.schnorr, SigmaProtocol.linear]
  · intro tz htz
    have htrim : (([true, false] ++ List.replicate (0 + 1 - [true, false].length) false).take
        (0 + 1) : List Bool) = [true] := by decide
    rw [listRepetitionSim, htrim] at htz
    simp only [sim, List.length_cons, List.length_nil, List.mapM_cons, List.mapM_nil,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.take_succ_cons,
      List.map_cons, List.map_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨b0, -, rfl⟩
    simp [listRepetition, proto, SigmaProtocol.schnorr, SigmaProtocol.linear]

end CslibFrontierTests.Crypto.UCSigmaZKPPT
