/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PPT

/-!
# End-to-end tests for plain-model joint-state UC signature composition

Ordinary `module` client using standard public imports only (zero public declarations, zero
local option overrides) exercising `JointStateSignature.Composed`:
1. Concrete `jucSigPlainNetPort` wire-port compatibility (`rfl` and `decide`).
2. Unconditional non-vacuity using a **non-cryptographic constant-output fixture** (never assumed
   EUF-CMA): uniform `SigReplyFit` via `repliesFitOn_of_inv` across all four static corruption sets,
   admission of `dummyAdversary` and a non-dummy stateless adversary dropping `.tickVerify`, and an
   interactive strict-PPT environment admitted by `jucSigPlainSource`.
3. Unconditional execution/output-law checks:
   - an honest key-generation trace returning `true` with probability `1`;
   - an observed-output comparison invoking the non-dummy adversary's suppressed `.tickVerify`
     (`false` with probability `1` vs `true` with probability `1` under `dummyAdversary`);
   - regression checks for both `.tickSign` outcomes of `jucSigPlainDummySim` (`acceptsSig = true`
     clears `pendingSign` and resets the cached length to `0`; `acceptsSig = false` leaves both
     `pendingSign` and the cached length intact).
4. Security-theorem API checks (`jucSigPlain_emulatesOn_admissible_of_eufcma` and
   `jucSigPlain_dummy_witness`) parameterized by an **abstract** `(S : WordSignatureScheme)` and
   `(hS : S.EUFCMA)`.
-/

namespace CslibFrontierTests.Crypto.UCJointStateComposed

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Wire-port compatibility -/

example :
    jucSigPlainNetPort 2 =
      Computational.outerNetPort (jucPartyPort 2) (jucTickPort 2) sigPartyPort sigTickPort :=
  rfl

example :
    ((jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickKeyGen)))).take 3 =
      [true, true, true] ∧
    (jucSigPlainNetPort 2).queryDecoder.decode
      ((jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickVerify)))) =
      .inr (.inr (.inr .tickVerify)) ∧
    (jucSigPlainNetPort 2).queryDecoder.decode
      ((jucSigPlainNetPort 2).query (.inr (.inl (.key 0)))) =
      .inr (.inl (.key 0)) ∧
    (jucSigPlainNetPort 2).replyDecoder.decode
      ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))) =
      .inr (.inr (.inr ())) := by
  decide

/-! ### 2. Abstract security-theorem API checks (no EUF-CMA assumption on any toy fixture) -/

example (m : ℕ) [NeZero m] (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigPlainSource m S control) (jucSigTarget m Q R)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol ∧
    Computational.Witness (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainSource m S (jucSigPlainNetPort m)) (jucSigTarget m _ _)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucSigPlainDummySim m S) :=
  ⟨jucSigPlain_emulatesOn_admissible_of_eufcma m S hS control,
    jucSigPlain_dummy_witness m S hS⟩

/-! ### 3. Unconditional profile non-vacuity on a non-cryptographic constant-output fixture -/

example (C : Finset (Fin 2)) :
    -- Non-cryptographic constant-output fixture (used solely for wire/bound/profile non-vacuity).
    let toyConstSig : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], [])
        sign := fun _ _ => pure []
        verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := ComputableInPolyTime.const true
        verify_sign := fun _ _ _ _ _ _ _ => rfl }
    let dropTickVerifyAdv :
        ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
          (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
          (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ =>
      { State := PUnit
        init := pure ()
        handle
          | .inr (.inr (.inr .tickVerify)) => fun s => pure (.inr (.inr (.inr ())), s)
          | q => fun s => do
            let r ← ProbOracleComp.query
              (spec := netSpec (JucPlainRoutedQ 2) JucPlainRoutedR) q
            pure (r, s) }
    let keyGenRoundEnv :
        Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
          (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr .tickKeyGen))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      pure out.isSome
    dropTickVerifyAdv ≠ dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR ∧
    (jucSigHybrid 2).IsPPT (jucPartyPort 2) (jucTickPort 2) sigPartyPort ∧
    Computational.ParentCap (jucSigHybrid 2) (jucPartyPort 2) (jucTickPort 2)
      sigPartyPort sigTickPort (dummyAdversary 2 _ _) C keyGenRoundEnv ∧
    (jucSigPlainSource 2 toyConstSig (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) ∧
    (jucSigPlainSource 2 toyConstSig (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) dropTickVerifyAdv ∧
    (jucSigPlainSource 2 toyConstSig (jucSigPlainNetPort 2)).Tests
      (jucPartyPort 2) (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C keyGenRoundEnv ∧
    (jucSigPlainSource 2 toyConstSig (jucSigPlainNetPort 2)).Tests
      (jucPartyPort 2) (jucSigPlainNetPort 2) dropTickVerifyAdv C keyGenRoundEnv := by
  intro toyConstSig dropTickVerifyAdv keyGenRoundEnv
  have hNe : dropTickVerifyAdv ≠ dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR := by
    intro h
    have hq := congrArg (fun A => ProbOracleComp.sample (A 0 ∅).init >>= fun s =>
      Prod.fst <$> ((A 0 ∅).handle (.inr (.inr (.inr .tickVerify)))).run s) h
    simp only [dropTickVerifyAdv, dummyAdversary, ProbOracleComp.sample_pure, pure_bind] at hq
    exact nomatch hq
  have hDropPPT : dropTickVerifyAdv.IsPPT (jucSigPlainNetPort 2) (jucSigPlainNetPort 2) := by
    let pc : WordCodec PUnit :=
      { enc := ⟨fun _ => [], fun _ _ _ => rfl⟩, decode := fun _ => (), decode_enc := fun _ => rfl }
    refine ⟨{
      codec := fun _ _ => pc, init := (ComputableInPolyTime.const []).isPPTOn
      normalize := ComputableInPolyTime.const [], growth := fun _ _ => 0
      growth_poly := PolyBounded.const 0, handle := ?_
      preserve := fun _ _ _ _ hx => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx; exact le_rfl }⟩
    let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    have hw : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
        E encBits := by unfold E encHandlerCall; fun_prop
    have hlim : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) E encUnary := by
      unfold E encHandlerCall; fun_prop
    have hdec := (jucSigPlainNetPort 2).queryDecoder.computableInPolyTime.comp hw
    let htv := (jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickVerify)))
    have hisTv : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
          decide ((jucSigPlainNetPort 2).query
            ((jucSigPlainNetPort 2).queryDecoder.decode x.2.1.2) = htv)) E encBool :=
      (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
        (encProd encBits encBits) encBool).comp (hdec.encoding_comp.prod (.const htv))
    have hdrop : IsOraclePPTOn (Operation := Unit) E (encProd encBits encBits) (fun _ =>
        pure ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ()))), [])) :=
      (ComputableInPolyTime.const
        ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ()))), [])).isOraclePPTOn
    have hfwd : IsOraclePPTOn (Operation := Unit) E (encProd encBits encBits) _ :=
      (IsOraclePPTOn.query_take () hdec.encoding_comp hlim).map
        (((jucSigPlainNetPort 2).replyDecoder.computableInPolyTime.encoding_comp).prod
          (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)))
    exact (IsOraclePPTOn.cond hisTv hdrop hfwd).congr fun x _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      dsimp only [wordHandle, pc, ProbOracleComp.lowerWith, htv, Function.comp_def]
      rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
      rcases hq : (jucSigPlainNetPort 2).queryDecoder.decode w with
        pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify =>
        have hdec : (WordInterface.net (jucSigPlainNetPort 2)).decodeQuery () w =
            .inr (.inr (.inr .tickVerify)) := hq
        rw [hdec]; dsimp only [dropTickVerifyAdv, StateT.run]
        simp only [ProbOracleComp.simulate_pure, decide_true, ↓reduceIte]; rfl
      all_goals
        rw [ite_eq_right_iff.mpr fun heq => by
          have := (jucSigPlainNetPort 2).query.injective (of_decide_eq_true heq); cases this]
        have hdec : (WordInterface.net (jucSigPlainNetPort 2)).decodeQuery () w = _ := hq
        rw [hdec]; dsimp only [dropTickVerifyAdv, StateT.run]
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, WordInterface.lowerQuery, WordInterface.net,
          map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        have hmb : ∀ {α β γ : Type} (f : β → γ) (p : WordOracleComp Unit α) (g : α → β),
            @bind (WordOracleComp Unit) PFunctor.FreeM.instMonad.toBind _ _ p
              (fun x => pure (f (g x))) =
            f <$> (p >>= fun x => pure (g x)) := fun f p g => by simp
        exact hmb (fun result : JucPlainRoutedR × PUnit =>
          ((jucSigPlainNetPort 2).reply result.1, pc.enc result.2)) _
          (fun x : List Bool =>
            ((jucSigPlainNetPort 2).replyDecoder.decode (List.take p.replyBound x), ()))
  have hDropAdm : JucSigPlainAdversaryAdmissible 2 (jucSigPlainNetPort 2) dropTickVerifyAdv :=
    { steady := by
        obtain ⟨a⟩ := hDropPPT
        exact a.exists_steady_of_subsingleton fun _ _ => (inferInstance : Subsingleton PUnit)
      sends := ⟨1, 1, fun κ C q s => by
        rcases q with pr | jq | (sp | (_ | _ | _))
        case inr.inr.inr.tickVerify =>
          exact (OracleComp.IsCostBounded.pure _ 0).mono (by rw [Nat.pow_one]; omega)
        all_goals
          refine (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _)
            (fun _ => OracleComp.IsCostBounded.pure _ 0)).mono ?_
          rw [Nat.pow_one]; dsimp [WordInterface.requestCost, WordInterface.net]; omega⟩ }
  have hDropCap : Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainNetPort 2) dropTickVerifyAdv C keyGenRoundEnv := by
    apply Computational.ReplyCap.of_global
    obtain ⟨B, hB, hfit⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
      (WordInterface.net (jucSigPlainNetPort 2))
    refine Machine.IsReplyBounded.liftRight (iL := WordInterface.net (jucPartyPort 2))
      ⟨fun p => B p + 3, hB.add (.const 3), fun p q s x hx => ?_⟩
    rcases q with pr | jq | (sp | (_ | _ | _))
    case inr.inr.inr.tickVerify =>
      dsimp only [dropTickVerifyAdv, StateT.run, ProbOracleComp.lowerWith] at hx
      rw [ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      have h3 : ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))).length = 3 := rfl
      change ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))).length ≤ B p + 3; omega
    all_goals
      dsimp only [dropTickVerifyAdv, StateT.run, ProbOracleComp.lowerWith] at hx
      have hx1 : x ∈ OracleComp.support
          (((WordInterface.net (jucSigPlainNetPort 2)).lowerQuery p.replyBound _) >>=
            fun r => ProbOracleComp.simulate
              ((WordInterface.net (jucSigPlainNetPort 2)).lowerQuery p.replyBound)
              (pure (r, ()))) :=
        (congrArg (fun prog => x ∈ OracleComp.support prog)
          ((ProbOracleComp.simulate_bind _ _ _).trans
            (congrArg (fun q => q >>= _) (ProbOracleComp.simulate_query _ _)))).mp hx
      obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx1
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
      exact (hfit p _ w).trans (Nat.le_add_right _ _)
  have hEnvPPT : keyGenRoundEnv.IsPPT (jucPartyPort 2) (jucSigPlainNetPort 2) := by
    let iE := WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2)
    have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
      fun_prop
    have hq : ∀ (q : Fin 2 × SubSessionInput (Fin 2) SigInput ⊕ JucPlainRoutedQ 2),
        IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
          (fun e => List.take e.replyBound <$> ProbOracleComp.query (iE.channel q, iE.request q)) :=
      fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
    have seq : ∀ {γ : Type} {encOut : γ ↪ List Bool}
        (p₁ : EnvParam → WordOracleComp iE.Channel (List Bool))
        (p₂ : EnvParam → WordOracleComp iE.Channel γ),
        IsOraclePPTOn encEnvParam encBits p₁ → IsOraclePPTOn encEnvParam encOut p₂ →
        IsOraclePPTOn encEnvParam encOut (fun e => p₁ e >>= fun _ => p₂ e) :=
      fun _ p₂ h₁ h₂ => h₁.bind_with (second := fun e _ => p₂ e) (h₂.preprocess (.fst _ _))
    have hres : ComputableInPolyTime
        (fun w => ((jucPartyPort 2).replyDecoder.decode w).isSome) encBits encBool :=
      (jucPartyPort 2).replyDecoder.computableInPolyTime.optionIsSome
    exact (seq _ _ (hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩)))
      (seq _ _ (hq (.inr (.inr (.inl (.key 0)))))
      (seq _ _ (hq (.inr (.inr (.inr (.inr .tickKeyGen)))))
      (seq _ _ (hq (.inr (.inr (.inl (.key 0)))))
      ((hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))).map hres))))).congr fun e _ o t => by
        apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
        simp only [keyGenRoundEnv, iE, ProbOracleComp.lowerWith,
          WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum, WordInterface.net,
          Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
          Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind]
        refine (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
          (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
            (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
              (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
                (Functor.map_map (f := PFunctor.FreeM _) _ _ _).trans
                  (map_eq_bind_pure_comp (PFunctor.FreeM _) _ _)))))
  have hFit : ∀ Z', SigReplyFit toyConstSig C Z' := by
    intro Z'
    refine ⟨fun _ => 16, ComputableInPolyTime.const 16, fun e _ o sO s0 hs0 => ?_⟩
    let inv : (corruptRouter C (sigProtocol toyConstSig e.secParam C)).State → Prop :=
      fun s => s.2.1 = ([], []) ∧ (s.1.sigOut = none ∨ s.1.sigOut = some [])
    have hinit : inv s0 := by
      simp only [corruptRouter, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, sigHybrid, sigResource, toyConstSig, Machine.comp,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.support_pure] at hs0
      subst hs0; exact ⟨rfl, Or.inl rfl⟩
    have hon : ∀ (slots : SigSlots) (reg : Bool),
        (slots.sigOut = none ∨ slots.sigOut = some []) → ∀ (i : Fin 2) (inp : SigInput),
        let r := slots.onInput (if reg then some ([] : List Bool) else none) i inp
        (sigPartyPort.reply r.1).length ≤ 8 ∧ (r.2.sigOut = none ∨ r.2.sigOut = some []) := by
      intro slots reg hsig i inp
      have hsi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hvo :
          (sigPartyPort.reply (Option.map SigOutput.verified slots.verifyOut)).length ≤ 8 := by
        cases slots.verifyOut with | none => decide | some b => cases b <;> decide
      rcases hsi with rfl | rfl <;> rcases inp with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        cases reg <;> rcases hsig with hs | hs <;>
        simp only [SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, hs,
          Bool.false_eq_true, ↓reduceIte]
      all_goals try split_ifs
      all_goals try dsimp only
      all_goals exact ⟨by first | exact hvo | decide, by simp [hs]⟩
    have hstep : ∀ q st x, inv st →
        x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
          (((corruptRouter C (sigProtocol toyConstSig e.secParam C)).handle q).run st)) →
        ((WordInterface.exec sigPartyPort sigRealNetPort).reply q x.1).length ≤ 16 ∧ inv x.2 := by
      rintro q ⟨slots, keys, reg⟩ x ⟨rfl, hsig⟩ hx
      have hnone : (sigPartyPort.reply none).length ≤ 16 := by decide
      have hunit : (sigRealNetPort.reply (.inr ())).length ≤ 16 := by decide
      rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | tk)
      · by_cases hc : i ∈ C
        · simp only [corruptRouter, hc, ↓reduceIte, StateT.run, ProbOracleComp.lowerWith] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hnone, rfl, hsig⟩
        · simp only [corruptRouter, hc, ↓reduceIte, sigProtocol,
            HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
            toyConstSig, Machine.comp, StateT.run, Functor.map,
            ProbOracleComp.lowerWith, Machine.runFrom_bind, Machine.runFrom_query,
            Machine.runFrom_pure, pure_bind] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
          have ⟨hl, hs'⟩ := hon slots reg hsig i inp
          exact ⟨by
            change (sigPartyPort.reply
              (slots.onInput (if reg then some [] else none) i inp).1).length ≤ 16
            omega, rfl, hs'⟩
      · by_cases hc : i ∈ C
        · simp only [corruptRouter, routeNet, hc, ↓reduceIte, sigProtocol,
            HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
            toyConstSig, Machine.comp, StateT.run, Functor.map, StateT.map,
            ProbOracleComp.lowerWith, Machine.runFrom_bind, Machine.runFrom_query,
            Machine.runFrom_pure, pure_bind] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
          have ⟨hl, hs'⟩ := hon slots reg hsig i inp
          exact ⟨by
            change (false :: sigPartyPort.reply
              (slots.onInput (if reg then some [] else none) i inp).1).length ≤ 16
            dsimp; omega, rfl, hs'⟩
        · simp only [corruptRouter, routeNet, hc, ↓reduceIte, StateT.run,
            ProbOracleComp.lowerWith] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
          exact ⟨by change (false :: sigPartyPort.reply none).length ≤ 16; decide, rfl, hsig⟩
      · cases tk with
        | tickKeyGen =>
          cases hk : slots.keyGenPending <;>
            · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
                HybridFunctionality.toMachine, sigHybrid, sigResource, toyConstSig, Machine.comp,
                StateT.run, Functor.map, StateT.map, hk, Bool.false_eq_true, ↓reduceIte,
                ProbOracleComp.lowerWith, Machine.runFrom_bind, Machine.runFrom_query,
                Machine.runFrom_pure, pure_bind] at hx
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
              exact ⟨hunit, rfl, by cases reg <;> exact hsig⟩
        | tickSign =>
          cases hp : slots.pendingSign with
          | none =>
            simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
              HybridFunctionality.toMachine, sigHybrid, sigResource, toyConstSig, Machine.comp,
              StateT.run, Functor.map, StateT.map, hp, ProbOracleComp.lowerWith,
              Machine.runFrom_pure] at hx
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hunit, rfl, hsig⟩
          | some msg =>
            cases reg <;>
              · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
                  HybridFunctionality.toMachine, sigHybrid, sigResource, toyConstSig, Machine.comp,
                  StateT.run, Functor.map, StateT.map, hp, Bool.false_eq_true, ↓reduceIte,
                  ProbOracleComp.lowerWith, Machine.runFrom_bind, Machine.runFrom_query,
                  Machine.runFrom_pure, ProbOracleComp.sample_pure, pure_bind] at hx
                obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
                refine ⟨hunit, rfl, ?_⟩
                first | exact hsig | exact Or.inr rfl
        | tickVerify =>
          cases hp : slots.pendingVerify <;>
            · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
                HybridFunctionality.toMachine, sigHybrid, sigResource, toyConstSig, Machine.comp,
                StateT.run, Functor.map, StateT.map, hp, ProbOracleComp.lowerWith,
                Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
              obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hunit, rfl, hsig⟩
    exact repliesFitOn_of_inv (corruptRouter C (sigProtocol toyConstSig e.secParam C))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
      e.replyBound 16 inv hstep o (Z' e.secParam e.aux) s0 hinit sO
  have hDumElig : (jucSigPlainSource 2 toyConstSig (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, jucSigPlainAdversaryAdmissible_dummy 2⟩
  have hDropElig : (jucSigPlainSource 2 toyConstSig (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) dropTickVerifyAdv := ⟨hDropPPT, hDropAdm⟩
  have hDumCap : Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C keyGenRoundEnv := by
    apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2))
  exact ⟨hNe, jucSigHybrid_isPPT 2, jucSigHybrid_parentCap 2 _ C keyGenRoundEnv,
    hDumElig, hDropElig,
    ⟨hEnvPPT, hDumCap, hFit _⟩, ⟨hEnvPPT, hDropCap, hFit _⟩⟩

/-! ### 4. Unconditional execution/output-law checks & `.tickSign` accept/reject regressions -/

example :
    let toyConstSig : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], [])
        sign := fun _ _ => pure []
        verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := ComputableInPolyTime.const true
        verify_sign := fun _ _ _ _ _ _ _ => rfl }
    let keyGenRoundEnv :
        Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
          (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr .tickKeyGen))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      pure out.isSome
    let dropTickVerifyAdv :
        ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
          (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
          (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ =>
      { State := PUnit
        init := pure ()
        handle
          | .inr (.inr (.inr .tickVerify)) => fun s => pure (.inr (.inr (.inr ())), s)
          | q => fun s => do
            let r ← ProbOracleComp.query
              (spec := netSpec (JucPlainRoutedQ 2) JucPlainRoutedR) q
            pure (r, s) }
    let verifyRoundEnv :
        Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
          (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.submit 1 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr .tickVerify))))
      let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))
      pure out.isSome
    let eAcc : SigState := { signerCorrupt := false, vk := some [], pendingSign := some [true] }
    let eRej : SigState :=
      { signerCorrupt := false, vk := some [], pendingSign := some [true],
        verifyTable := [(false, [], [true], [])] }
    -- (a) Honest key-generation trace produces `true` with probability 1.
    (exec (jucSigPlainProtocol 2 toyConstSig)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅
        keyGenRoundEnv 0 []).eval true = 1 ∧
    -- (b) Observed output on suppressed `.tickVerify`: `false` vs `true`.
    (exec (jucSigPlainProtocol 2 toyConstSig) dropTickVerifyAdv ∅
        verifyRoundEnv 0 []).eval false = 1 ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅
        verifyRoundEnv 0 []).eval true = 1 ∧
    -- (c) `jucSigPlainDummySim` `.tickSign` acceptance clears `pendingSign` and resets `cs` to `0`.
    ((jucSigPlainDummySim 2 toyConstSig 0 ∅).handle (.inr (.inr (.inr .tickSign)))).run
        ((eAcc, ([], [])), 2) =
      pure (.inr (.inr (.inr ())),
        ((({ signerCorrupt := false, vk := some [], pendingSign := none, sigOut := some [],
              signedPairs := [([], [true])] } : SigState), ([], [])), 0)) ∧
    -- (d) `jucSigPlainDummySim` `.tickSign` rejection preserves `pendingSign` and `cs = 2`.
    ((jucSigPlainDummySim 2 toyConstSig 0 ∅).handle (.inr (.inr (.inr .tickSign)))).run
        ((eRej, ([], [])), 2) =
      pure (.inr (.inr (.inr ())), ((eRej, ([], [])), 2)) := by
  intro toyConstSig keyGenRoundEnv dropTickVerifyAdv verifyRoundEnv eAcc eRej
  let P0 := corruptRouter (∅ : Finset (Fin 2)) (jucSigPlainProtocol 2 toyConstSig 0 ∅)
  let mkSt : JucState 2 → SigSlots → Bool → P0.State :=
    fun j sl reg => (j, sl, (([], []), reg))
  have hP0_init : P0.init = pure (mkSt {} {} false) := by
    simp [P0, mkSt, corruptRouter, jucSigPlainProtocol, compose, jucSigHybrid, sigProtocol,
      HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
      toyConstSig, Machine.comp, pure_bind]
    rfl
  have hstep : ∀ {α : Type} (q : Fin 2 × SubSessionInput (Fin 2) SigInput ⊕ JucPlainRoutedQ 2)
      (k : _ → ProbOracleComp _ α) (s : P0.State) (r) (s' : P0.State),
      (P0.handle q).run s = pure (r, s') →
      P0.runFrom (ProbOracleComp.query q >>= k) s = P0.runFrom (k r) s' :=
    fun q k s r s' h => by rw [Machine.runFrom_bind, Machine.runFrom_query, h, pure_bind]
  have hclose : ∀ {Q R : Type}
      (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
      (env : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Q R)
      (prog : ProbOracleComp _ Bool) (b : Bool) (sf : P0.State),
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (A 0 ∅)).link (env 0 []) = prog →
      P0.runFrom prog (mkSt {} {} false) = pure (b, sf) →
      (exec (jucSigPlainProtocol 2 toyConstSig) A ∅ env 0 []).eval b = 1 := by
    intro Q R A env prog b sf hA hP
    rw [exec, execMachine, Machine.run, Machine.link_comp, hA, Machine.link, hP0_init]
    change (Machine.closeProgram (ProbOracleComp.sample (pure (mkSt {} {} false)) >>= fun s =>
      Prod.fst <$> P0.runFrom prog s)).eval b = 1
    rw [ProbOracleComp.sample_pure, pure_bind, hP, map_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_apply_self]
  have hDumLink : ∀ (env : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucPlainRoutedQ 2) JucPlainRoutedR),
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR 0 ∅)).link (env 0 []) =
        env 0 [] := fun env => by
    simp [dummyAdversary, liftAdversary, Machine.liftRight_id, Machine.link_id]
  have hDropLink :
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (dropTickVerifyAdv 0 ∅)).link (verifyRoundEnv 0 []) = (do
          let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))
          let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inr (.inr (.inl (.submit 1 0))))
          let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))
          pure out.isSome) := by
    let D := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
      (dropTickVerifyAdv 0 ∅)
    let u0 : D.State := ()
    have hD1 : ∀ (q : Fin 2 × SubSessionInput (Fin 2) SigInput),
        (D.handle (Sum.inl q)).run u0 =
          (fun r => (r, u0)) <$> ProbOracleComp.query (Sum.inl q) := fun _ => rfl
    have hD2 : (D.handle (Sum.inr (.inr (.inl (.submit 1 0))))).run u0 =
        (fun r => (r, u0)) <$> ProbOracleComp.query (Sum.inr (.inr (.inl (.submit 1 0)))) := by
      dsimp only [D, u0, liftAdversary, Machine.liftRight, Machine.liftRightProgram,
        dropTickVerifyAdv, StateT.run, ProbOracleComp.query]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      simp only [OracleComp.interpret_pure]
      exact (map_eq_bind_pure_comp _ _ _).symm
    have hD3 : (D.handle (Sum.inr (.inr (.inr (.inr .tickVerify))))).run u0 =
        pure (.inr (.inr (.inr ())), u0) := by
      simp [D, u0, liftAdversary, Machine.liftRight, Machine.liftRightProgram, dropTickVerifyAdv,
        StateT.run, OracleComp.interpret_pure]
    change Prod.fst <$> (ProbOracleComp.sample (pure u0) >>= fun s =>
      D.runFrom (verifyRoundEnv 0 []) s) = _
    rw [ProbOracleComp.sample_pure, pure_bind]
    dsimp only [verifyRoundEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD1, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD2, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD3, pure_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD1, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_pure, map_pure]
  have hP0_party : ∀ (i : Fin 2) (req : SubSessionInput (Fin 2) SigInput)
      (j : JucState 2) (sl : SigSlots) (reg : Bool),
      (P0.handle (.inl (i, req))).run (mkSt j sl reg) =
        let r1 := sl.onInput (if reg then some ([] : List Bool) else none) i (sigPoll i)
        let r2 := j.onParty r1.1 i req
        pure (r2.1, mkSt r2.2 r1.2 reg) := by
    intro i req j sl reg
    simp only [P0, mkSt, corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid,
      sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
      sigResource, toyConstSig, Machine.comp, StateT.run, liftParty,
      Finset.notMem_empty, ↓reduceIte]
    rfl
  have hP0_tickKG : ∀ (j : JucState 2) (sl : SigSlots),
      sl.keyGenPending = true →
      (P0.handle (.inr (.inr (.inr (.inr .tickKeyGen))))).run (mkSt j sl false) =
        pure (.inr (.inr (.inr ())), mkSt j { sl with keyGenPending := false } true) := by
    rintro j ⟨_, ps, so, pv, vo⟩ rfl; rfl
  have hP0_tickVer : ∀ (j : JucState 2) (sl : SigSlots) (trip : List Bool × List Bool × List Bool),
      sl.pendingVerify = some trip →
      (P0.handle (.inr (.inr (.inr (.inr .tickVerify))))).run (mkSt j sl false) =
        pure (.inr (.inr (.inr ())),
          mkSt j { sl with pendingVerify := none, verifyOut := some true } false) := by
    rintro j ⟨kg, ps, so, _, vo⟩ trip rfl; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 0 ⟨0, .keyGen⟩).2
    let j1' : JucState 2 := j1.fetchKey none 0 none
    let j2 : JucState 2 := j1'.fetchKey none 0 (some [])
    let j3 : JucState 2 := (j2.onParty none 0 ⟨0, .pollKey⟩).2
    refine hclose (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) keyGenRoundEnv
      (keyGenRoundEnv 0 []) true (mkSt j3 {} true) (hDumLink keyGenRoundEnv) ?_
    have hk1 : (P0.handle (.inr (.inr (.inl (.key 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j1' { keyGenPending := true } false) := rfl
    have hk2 : (P0.handle (.inr (.inr (.inl (.key 0))))).run (mkSt j1' {} true) =
        pure (.inr (.inl ()), mkSt j2 {} true) := rfl
    have hp3 : (P0.handle (.inl (0, ⟨0, .pollKey⟩))).run (mkSt j2 {} true) =
        pure (some (.key []), mkSt j3 {} true) := rfl
    dsimp only [keyGenRoundEnv]
    rw [hstep _ _ _ _ _ (hP0_party 0 ⟨0, .keyGen⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hk1, hstep _ _ _ _ _ (hP0_tickKG j1' _ rfl),
      hstep _ _ _ _ _ hk2, hstep _ _ _ _ _ hp3]
    exact Machine.runFrom_pure _ _ _
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 1 ⟨0, .verify [] [] []⟩).2
    let j2 : JucState 2 :=
      { j1 with side := Function.update j1.side 1 { j1.side 1 with active := some 0 } }
    let sl2 : SigSlots := { pendingVerify := some ([], tagSession (0 : Fin 2) [], []) }
    let j3 : JucState 2 := (j2.onParty none 1 ⟨0, .pollVerify⟩).2
    refine hclose dropTickVerifyAdv verifyRoundEnv _ false (mkSt j3 sl2 false) hDropLink ?_
    have hs1 : (P0.handle (.inr (.inr (.inl (.submit 1 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j2 sl2 false) := rfl
    have hp2 : (P0.handle (.inl (1, ⟨0, .pollVerify⟩))).run (mkSt j2 sl2 false) =
        pure (none, mkSt j3 sl2 false) := rfl
    rw [hstep _ _ _ _ _ (hP0_party 1 ⟨0, .verify [] [] []⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hs1, hstep _ _ _ _ _ hp2]
    exact Machine.runFrom_pure _ _ _
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 1 ⟨0, .verify [] [] []⟩).2
    let j2 : JucState 2 :=
      { j1 with side := Function.update j1.side 1 { j1.side 1 with active := some 0 } }
    let sl2 : SigSlots := { pendingVerify := some ([], tagSession (0 : Fin 2) [], []) }
    let sl3 : SigSlots := { verifyOut := some true }
    let j3 : JucState 2 := (j2.onParty (some (.verified true)) 1 ⟨0, .pollVerify⟩).2
    refine hclose (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) verifyRoundEnv
      (verifyRoundEnv 0 []) true (mkSt j3 sl3 false) (hDumLink verifyRoundEnv) ?_
    have hs1 : (P0.handle (.inr (.inr (.inl (.submit 1 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j2 sl2 false) := rfl
    have hp2 : (P0.handle (.inl (1, ⟨0, .pollVerify⟩))).run (mkSt j2 sl3 false) =
        pure (some (.verified true), mkSt j3 sl3 false) := rfl
    dsimp only [verifyRoundEnv]
    rw [hstep _ _ _ _ _ (hP0_party 1 ⟨0, .verify [] [] []⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hs1, hstep _ _ _ _ _ (hP0_tickVer j2 sl2 _ rfl)]
    change P0.runFrom _ (mkSt j2 sl3 false) = _
    rw [hstep _ _ _ _ _ hp2]
    exact Machine.runFrom_pure _ _ _
  · simp [jucSigPlainDummySim, jucSigSim, toyConstSig, eAcc, StateT.run, extractSign,
      signRequest, sigRoutedNet_inr, fsigOnBackdoor, SigState.acceptsSig, lookupVerify,
      jucForward, untagSession, splitSessionTag, ProbOracleComp.sample_pure]
  · simp [jucSigPlainDummySim, jucSigSim, toyConstSig, eRej, StateT.run, extractSign,
      signRequest, sigRoutedNet_inr, fsigOnBackdoor, SigState.acceptsSig, lookupVerify,
      jucForward, ProbOracleComp.sample_pure]

end CslibFrontierTests.Crypto.UCJointStateComposed
