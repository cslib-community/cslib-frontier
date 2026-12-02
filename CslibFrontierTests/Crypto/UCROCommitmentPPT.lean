/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.PPT

/-!
# Module-Mode Tests for Strict-PPT UC Emulation of Random-Oracle Commitment

Ordinary `module` client exercising `ROCommitment.Ports`, `ROCommitment.Certificates`, and
`ROCommitment.Realize` through public exports alone (#8377, #5293):
* concrete wire-layout `decide` checks for every constructor of `comIdealNetPort` and
  `roCommitRealNetPort` (encoding, decoding, and off-image normalization);
* `rfl` compatibility with `coinTossRealNetPort`;
* a concrete non-dummy admissible adversary on a `Unit`/`Unit` control port instantiating
  `roCommit_emulatesOn_admissible`;
* boundary witnesses showing a reply-dependent adversary fails `ROCommitAdversaryAdmissible` and
  that `roCommitSim` is not universally `Machine.IsReplyBounded`;
* default `id`-parameter instantiation of `roCommit_emulatesOn_admissible` and an interactive
  strict-PPT environment exercising `roCommit_dummy_witness` across all `C : Finset (Fin 2)`.
-/

namespace CslibFrontierTests.Crypto.UCROCommitmentPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete wire-layout checks for `comIdealNetPort` and `roCommitRealNetPort` -/

example :
    comIdealNetPort.query (.inl (0, .commit false)) = [false, false, false, false] ∧
    comIdealNetPort.query (.inl (0, .commit true)) = [false, false, false, true] ∧
    comIdealNetPort.query (.inl (1, .openCom)) = [false, true, true, false, true, false] ∧
    comIdealNetPort.query (.inl (1, .query)) = [false, true, true, false, true, true] ∧
    comIdealNetPort.query (.inr .query) = [true] ∧
    comIdealNetPort.query (.inr .deliverCommit) = [true, true, false] ∧
    comIdealNetPort.query (.inr .deliverOpen) = [true, true, true] := by
  decide

example :
    comIdealNetPort.reply (.inl none) = [false] ∧
    comIdealNetPort.reply (.inl (some .receipt)) = [false, true] ∧
    comIdealNetPort.reply (.inl (some (.opened false))) = [false, true, true, false] ∧
    comIdealNetPort.reply (.inl (some (.opened true))) = [false, true, true, true] ∧
    comIdealNetPort.reply (.inr none) = [true] ∧
    comIdealNetPort.reply (.inr (some .receipt)) = [true, true] ∧
    comIdealNetPort.reply (.inr (some (.opened false))) = [true, true, true, false] ∧
    comIdealNetPort.reply (.inr (some (.opened true))) = [true, true, true, true] := by
  decide

example :
    roCommitRealNetPort.query (.inl (0, .commit true)) = [false, false, false, true] ∧
    roCommitRealNetPort.query (.inl (0, .openCom)) = [false, false, true, false] ∧
    roCommitRealNetPort.query (.inl (1, .query)) = [false, true, true, false, true, true] ∧
    roCommitRealNetPort.query (.inr (.inl .readCommit)) = [true, false, false, false] ∧
    roCommitRealNetPort.query (.inr (.inl .readOpen)) = [true, false, false, true] ∧
    roCommitRealNetPort.query (.inr (.inl (.deliverCommit 1))) =
      [true, false, true, false, true] ∧
    roCommitRealNetPort.query (.inr (.inl (.deliverOpen (true, 1)))) =
      [true, false, true, true, true, true, false, true] ∧
    roCommitRealNetPort.query (.inr (.inr (.inl (0, (false, 1))))) =
      [true, true, false, false, true, false, false, true] ∧
    roCommitRealNetPort.query (.inr (.inr (.inl (1, (true, 0))))) =
      [true, true, false, true, true, false, true, true, false] ∧
    roCommitRealNetPort.query (.inr (.inr (.inr (true, 1)))) =
      [true, true, true, true, true, false, true] := by
  decide

example :
    roCommitRealNetPort.reply (.inl none) = [false] ∧
    roCommitRealNetPort.reply (.inl (some .receipt)) = [false, true] ∧
    roCommitRealNetPort.reply (.inl (some (.opened true))) = [false, true, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl .ack)) = [true, false] ∧
    roCommitRealNetPort.reply (.inr (.inl (.commitMsg none))) = [true, false, true, false] ∧
    roCommitRealNetPort.reply (.inr (.inl (.commitMsg (some 1)))) =
      [true, false, true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl (.openMsg none))) = [true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inl (.openMsg (some (true, 1))))) =
      [true, false, true, true, true, true, true, false, true] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inl none))) = [true, true, false] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inl (some 1)))) = [true, true, false, true, true] ∧
    roCommitRealNetPort.reply (.inr (.inr (.inr 1))) = [true, true, true, true] := by
  decide

example :
    roCommitRealNetPort.queryDecoder.decode [true, false, true, false, true, false, false] =
      .inr (.inl (.deliverCommit 1)) ∧
    roCommitRealNetPort.replyDecoder.decode [true, true, true, true, false, false] =
      .inr (.inr (.inr 1)) ∧
    comIdealNetPort.queryDecoder.decode [] = .inl (0, .commit false) := by
  decide

/-! ### `CoinTossing` port compatibility -/

example : ∃ rawPort : WordPort CoinTossNetQ CoinTossNetR,
    coinTossRealNetPort =
      Computational.outerNetPort coinTossPartyPort rawPort comPartyPort comBackPort :=
  ⟨_, rfl⟩

/-! ### Non-dummy admissible adversary on a `Unit`/`Unit` control port -/

example :
    let unitDec : Decoder encUnit :=
      { decode := fun _ => ()
        decode_enc := fun _ => rfl
        computable :=
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree }
    let unitPort : WordPort Unit Unit := ⟨encUnit, unitDec, encUnit, unitDec⟩
    let pollAdv : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
        ROCommitFullNetR Unit Unit :=
      fun _ _ =>
        { State := PUnit
          init := pure PUnit.unit
          handle := fun _ s => do
            let _ ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
              (.inr (.inl .readCommit))
            return ((), s) }
    (roCommitSource unitPort).Eligible unitPort pollAdv ∧
    ∃ S, Computational.Witness comPartyPort unitPort
      (roCommitSource unitPort) (roCommitTarget Unit Unit)
      (roCommitProtocol id id) fcom.toProtocol pollAdv S := by
  intro unitDec unitPort pollAdv
  let netI := WordInterface.net roCommitRealNetPort
  let ctrlI := WordInterface.net unitPort
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hrb : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) eX encUnary := by
    unfold eX encHandlerCall
    fun_prop
  have hq : IsOraclePPTOn eX encBits (fun x =>
      netI.reply (.inr (.inl .readCommit)) <$>
        ProbOracleComp.lowerWith netI x.1.replyBound
          (ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
            (.inr (.inl .readCommit)))) :=
    netI.isOraclePPTOn_lowerWith_query (.const _) (.const _) hrb
  have hhandle : IsOraclePPTOn eX (encProd encBits encBits) fun x =>
      wordHandle pollAdv netI ctrlI (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2 := by
    refine (hq.map (.const (encIn := encBits) (encOut := encProd encBits encBits) ([], []))).congr
      fun x _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) ?_
    simp only [wordHandle, pollAdv, punitWordCodec, ProbOracleComp.lowerWith,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  have hppt : pollAdv.IsPPT roCommitRealNetPort unitPort :=
    ⟨⟨fun _ _ => punitWordCodec,
      (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn,
      hhandle,
      ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) (encOut := encBits) [],
      fun _ _ => 0,
      (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
        (encOut := encUnary) 0).polyBounded_length.mono fun _ => by simp,
      fun _ _ _ _ hr => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
        exact Nat.zero_le _⟩⟩
  have hadm : ROCommitAdversaryAdmissible unitPort pollAdv :=
    { steady := by
        obtain ⟨c⟩ := hppt
        exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
      sends := ⟨fun _ _ => 5,
        ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
          (encOut := encUnary) 5,
        fun _ _ _ =>
          ((OracleComp.IsCostBounded.query (cost := netI.requestCost)
            (Sum.inr (.inr (.inl .readCommit)))).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by
            change (roCommitRealNetPort.query (.inr (.inl .readCommit))).length + 1 + 0 ≤ 5
            decide)⟩ }
  exact ⟨⟨hppt, hadm⟩,
    roCommit_emulatesOn_admissible roCommitParamsEfficient_id
      (Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun _ => le_rfl)
      unitPort pollAdv ⟨hppt, hadm⟩⟩

/-! ### Boundary witnesses: non-admissible adversary and off-invariant `roCommitSim` reply -/

example :
    let unitDec : Decoder encUnit :=
      { decode := fun _ => ()
        decode_enc := fun _ => rfl
        computable :=
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnit) ()).exists_degree }
    let unitPort : WordPort Unit Unit := ⟨encUnit, unitDec, encUnit, unitDec⟩
    let echoOpenAdv : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
        ROCommitFullNetR Unit Unit :=
      fun _ _ =>
        { State := PUnit
          init := pure PUnit.unit
          handle := fun _ s => do
            match ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
                (.inr (.inl .readOpen)) with
            | .inr (.inl (.openMsg (some o))) =>
                let _ ← ProbOracleComp.query (spec := netSpec ROCommitRoutedQ ROCommitRoutedR)
                  (.inr (.inr (.inr o)))
                return ((), s)
            | _ => return ((), s) }
    ¬ ROCommitAdversaryAdmissible unitPort echoOpenAdv := by
  intro unitDec unitPort echoOpenAdv
  rintro ⟨-, budget, -, hsends⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let k : ℕ := budget p []
  have hbd := hsends p [] PUnit.unit
  dsimp only [echoOpenAdv, StateT.run, ProbOracleComp.query, OracleComp.query, bind,
    PFunctor.FreeM.bind, pure] at hbd
  obtain ⟨_, hcont₁⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hbd
  have hq₂ := hcont₁ (.inr (.inl (.openMsg (some (false, 2 ^ k)))))
  obtain ⟨hcost, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq₂
  have hlen := length_encNat_two_pow k
  have hqlen := length_encNat_le_roCommitRealNetPort_roBack (false, 2 ^ k)
  dsimp only at hqlen
  change (roCommitRealNetPort.query (.inr (.inr (.inr (false, 2 ^ k))))).length + 1 ≤ _ at hcost
  omega

example : ¬ Machine.IsReplyBounded (roCommitSim id id)
    (WordInterface.net comIdealNetPort) (WordInterface.net roCommitRealNetPort) := by
  rintro ⟨bound, -, hbound⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let s : ROCommitSimState := { simCommit := some (2 ^ bound p) }
  have hle := hbound p (.inr (.inl .readCommit)) s
    ((.inr (.inl (.commitMsg (some (2 ^ bound p)))) : ROCommitRoutedR), s) (by
      simp only [p, s, roCommitSim, StateT.run, Finset.notMem_empty, ↓reduceIte,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact Set.mem_singleton _)
  have := length_encNat_two_pow (bound p)
  change (true :: false :: true :: false :: true :: encNat (2 ^ bound p)).length ≤ bound p at hle
  simp only [List.length_cons] at hle
  omega

/-! ### Default `id`-parameter instantiation and interactive strict-PPT environment -/

example {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn comPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol id id) fcom.toProtocol :=
  roCommit_emulatesOn_admissible roCommitParamsEfficient_id
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl) control

example :
    let env : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR :=
      fun _ _ => do
        let _ ← ProbOracleComp.query (spec := ROExecSpec) (.inl (0, .commit true))
        let _ ← ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inl .readCommit)))
        let out ← ProbOracleComp.query (spec := ROExecSpec) (.inl (1, .query))
        return decide (out = some .receipt)
    ∀ C : Finset (Fin 2),
      (roCommitSource roCommitRealNetPort).Eligible roCommitRealNetPort
        (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) ∧
      (roCommitSource roCommitRealNetPort).Tests comPartyPort roCommitRealNetPort
        (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) C env ∧
      Computational.Close
        (exec (roCommitProtocol id id) (dummyAdversary 2 _ _) C env)
        (exec fcom.toProtocol (roCommitSim id id) C env) := by
  intro env C
  let iE := WordInterface.exec comPartyPort roCommitRealNetPort
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  let qStep q (e : EnvParam) := iE.reply q <$> ProbOracleComp.lowerWith iE e.replyBound
    (ProbOracleComp.query (spec := ROExecSpec) q)
  have mkQ q : IsOraclePPTOn encEnvParam encBits (qStep q) :=
    iE.isOraclePPTOn_lowerWith_query (.const _) (.const _) hrb
  let f (w : List Bool) := decide (comPartyPort.replyDecoder.decode w = some .receipt)
  have hfin : ComputableInPolyTime f encBits encBool := by
    have : Finite CommitmentOutput := finite_commitmentOutput
    exact (ComputableInPolyTime.of_finite (encIn := comPartyPort.reply) (encOut := encBool)
      fun o => decide (o = some .receipt)).comp comPartyPort.replyDecoder.computableInPolyTime
  have h3 := ((mkQ (.inl (1, .query))).map hfin).preprocess
    (ComputableInPolyTime.fst encEnvParam encBits)
  have h2 := ((mkQ (.inr (.inr (.inl .readCommit)))).bind_with
    (second := fun e _ => f <$> qStep (.inl (1, .query)) e) h3).preprocess
    (ComputableInPolyTime.fst encEnvParam encBits)
  have henv : env.IsPPT comPartyPort roCommitRealNetPort := by
    refine ((mkQ (.inl (0, .commit true))).bind_with
      (second := fun e _ => qStep (.inr (.inr (.inl .readCommit))) e >>=
        fun _ => f <$> qStep (.inl (1, .query)) e) h2).congr fun e _ o t =>
      congrArg (fun p => ProbOracleComp.runWith o p t) ?_
    simp only [env, qStep, f, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    congr 1
    funext _
    congr 1
    funext _
    congr 1
    funext r
    simp [iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      comPartyPort.replyDecoder.decode_enc]
  have htests := roCommitSource_tests_dummy C henv
  exact ⟨roCommitSource_eligible_dummy, htests,
    (roCommit_dummy_witness roCommitParamsEfficient_id
      (Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun _ => le_rfl)).close C env htests⟩

end CslibFrontierTests.Crypto.UCROCommitmentPPT
