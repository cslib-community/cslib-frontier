/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT and Reply-Bound Certificates for the UC Symmetric AE Simulator

This module certifies strict polynomial-time execution and global reply-length bounds in this
library's word-port UC model (`Machine.IsPPTFamily`, `Machine.IsReplyBounded`, `Adversary.IsPPT`)
for the ideal symmetric AE simulator `aeSimOf E` / `aeSim E` and its black-box composition
`compSim (aeSim E) A`.

## Scope and model conventions

* **Word-port strict-PPT model (not [Canetti2020] ITM UC)**: `Machine.IsPPTFamily` and
  `Adversary.IsPPT` certify uniform strict polynomial-time execution of each lowered word
  activation plus polynomially bounded additive state growth (`PPTCertificate`), rather than
  [Canetti2020]'s cumulative-import ITM model or call-bounded `Adversary.PolyBounded` predicates
  (no implication between `IsPPT` and `PolyBounded` is claimed).
* **State-independent reply bound via `keyLenBound`**: `aeSimOf E keyBound` guards encryption and
  `getKey` replies with `k.length ≤ keyBound κ`, making `aeSim_isReplyBounded` hold uniformly over
  all state words (including unreachable off-distribution keys). This global reply bound combines
  with non-growing state (`aeSimOf_state_eq`) to give black-box strict-PPT closure
  `compSim_aeSim_isPPT` for every strict-PPT real adversary `A`, without requiring `A` to be
  globally reply-bounded.
* **Corrupted-mode `validMsg` compatibility**: when `C.Nonempty`, `aeSimOf` supplies
  `decryptChecked E κ k c` (which already filters plaintexts to length `κ`), matching the
  `m?.filter (validMsg s.secParam)` filter in `AEState.backdoor`.

## Main results

* `Cslib.Crypto.Protocols.UC.aeSim_isPPT`: strict-PPT certificate for the canonical ideal
  simulator `aeSim E`.
* `Cslib.Crypto.Protocols.UC.aeSim_isReplyBounded`: global polynomial reply-length bound for
  `aeSim E`.
* `Cslib.Crypto.Protocols.UC.compSim_aeSim_isPPT`: black-box strict-PPT closure for
  `compSim (aeSim E) A`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime (fst snd const id' ite ite_decide bool_and' optionSome
  optionElimWithInput sumInl sumInr sumElim sumElimSnd sumElimWithInput)

attribute [local fun_prop] computable_decryptChecked

private theorem computable_keyLenBound (E : SymmetricCipher) :
    ComputableInPolyTime (keyLenBound E) encUnary encUnary := by
  unfold keyLenBound; fun_prop

/-! ### Strict-PPT and reply-bound certificates for `aeSimOf E`, `aeSim E`, and `compSim` -/

private theorem aeSimOf_mOpt_state_eq (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (p : PPTParam 2) (k : List Bool) (mOpt : Option (List Bool))
    {y : RoutedNetR AEOutput AENetR × List Bool}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.simulate ((WordInterface.net aeIdealNetPort).lowerQuery p.replyBound)
        (match mOpt with
        | some m =>
          if k.length ≤ keyBound p.secParam then do
            let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
            let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
            pure (.inr (some c), k)
          else pure (.inr none, k)
        | none => pure (.inr none, k)))) :
    y.2 = k := by
  cases mOpt with
  | none =>
    simp only [ProbOracleComp.simulate_pure] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; rfl
  | some m =>
    split_ifs at hy with hk
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hy
      obtain ⟨_, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain ⟨_, _, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy''; rfl
    · simp only [ProbOracleComp.simulate_pure] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; rfl

private theorem aeSimOf_state_eq (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (p : PPTParam 2) (q : RoutedNetQ 2 AEInput AENetQ) (k : List Bool)
    {y : RoutedNetR AEOutput AENetR × List Bool}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) p.replyBound
        (((aeSimOf E keyBound p.secParam p.corrupted).handle q).run k))) :
    y.2 = k := by
  cases q with
  | inl pi =>
    dsimp only [aeSimOf, StateT.run] at hy
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hy
    obtain ⟨r, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    cases r <;>
      · simp only [ProbOracleComp.simulate_pure] at hy'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
  | inr nq => cases nq with
    | deliverSend =>
      dsimp only [aeSimOf, StateT.run] at hy
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query] at hy
      obtain ⟨r, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      cases r with
      | inl _ =>
        simp only [ProbOracleComp.simulate_pure] at hy'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
      | inr br => cases br with
        | ack =>
          simp only [ProbOracleComp.simulate_pure] at hy'
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
        | pendingSend po => cases po with
          | none =>
            simp only [ProbOracleComp.simulate_pure] at hy'
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
          | some bp => exact aeSimOf_mOpt_state_eq E keyBound p k _ hy'
    | deliverRecv _ =>
      dsimp only [aeSimOf, StateT.run] at hy
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hy
      obtain ⟨_, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
    | getKey =>
      dsimp only [aeSimOf, StateT.run] at hy
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; rfl

private abbrev SimCall : Type :=
  PPTParam 2 × ((WordInterface.net aeRealNetPort).Channel × List Bool) × List Bool

private noncomputable abbrev encSimCall : SimCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net aeRealNetPort).Channel) encBits

@[local fun_prop] private theorem fp_simCall_param :
    ComputableInPolyTime (fun x : SimCall => x.1) encSimCall (encPPTParam 2) := fst _ _
@[local fun_prop] private theorem fp_simCall_req :
    ComputableInPolyTime (fun x : SimCall => x.2.1.2) encSimCall encBits := by
  unfold encSimCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_simCall_key :
    ComputableInPolyTime (fun x : SimCall => x.2.2) encSimCall encBits := by
  unfold encSimCall encHandlerCall; polytime
@[local fun_prop] private theorem fp_corrupted_nonempty :
    ComputableInPolyTime (fun p : PPTParam 2 => decide p.corrupted.Nonempty)
      (encPPTParam 2) encBool :=
  (ComputableInPolyTime.of_finite fun C : Finset (Fin 2) => decide C.Nonempty).comp (by polytime)

@[local fun_prop] private theorem fp_idealQuery_inl :
    ComputableInPolyTime (fun pi => aeIdealNetPort.query (Sum.inl pi))
      aePartyPort.query encBits :=
  (sumInl aePartyPort.query encAEBackQ).of_enc_eq fun _ => rfl
@[local fun_prop] private theorem fp_idealQuery_deliverSend :
    ComputableInPolyTime (fun c => aeIdealNetPort.query (Sum.inr (.deliverSend c)))
      encBits encBits :=
  ((sumInr aePartyPort.query _).comp ((sumInr encUnit _).comp (sumInl encBits _))).of_enc_eq
    fun _ => rfl
@[local fun_prop] private theorem fp_idealQuery_deliverRecv :
    ComputableInPolyTime
      (fun p : List Bool × Option (List Bool) => aeIdealNetPort.query (.inr (.deliverRecv p.1 p.2)))
      (encProd encBits (encSilentOption encBits)) encBits :=
  ((sumInr aePartyPort.query _).comp ((sumInr encUnit _).comp (sumInr encBits _))).of_enc_eq
    fun _ => rfl
@[local fun_prop] private theorem fp_realReply_inl :
    ComputableInPolyTime (fun o => aeRealNetPort.reply (Sum.inl o)) aePartyPort.reply encBits :=
  (sumInl aePartyPort.reply (encSilentOption encBits)).of_enc_eq fun _ => rfl
@[local fun_prop] private theorem fp_realReply_inr :
    ComputableInPolyTime (fun r => aeRealNetPort.reply (Sum.inr r))
      (encSilentOption encBits) encBits :=
  (sumInr aePartyPort.reply (encSilentOption encBits)).of_enc_eq fun _ => rfl

private def simNetTag : RoutedNetQ 2 AEInput AENetQ → Fin 4
  | .inl _ => 0 | .inr .deliverSend => 1 | .inr (.deliverRecv _) => 2 | .inr .getKey => 3
private def simPartyArg : RoutedNetQ 2 AEInput AENetQ → Fin 2 × AEInput
  | .inl pi => pi | .inr _ => (0, .poll)
private def simRecvArg : RoutedNetQ 2 AEInput AENetQ → List Bool
  | .inr (.deliverRecv c) => c | _ => []

@[local fun_prop] private theorem fp_simNetTag :
    ComputableInPolyTime simNetTag aeRealNetPort.query (encFinite (Fin 4)) :=
  (sumElim (const (0 : Fin 4))
    ((sumElim (const (1 : Fin 4)) (sumElim (const (2 : Fin 4)) (const (3 : Fin 4)))).comp
      (show ComputableInPolyTime aeNetQEquiv encAENetQ _ from
        ComputableInPolyTime.of_eq fun _ => rfl))).of_enc_eq
    fun q => by rcases q with _ | (_ | _ | _) <;> rfl
@[local fun_prop] private theorem fp_simPartyArg :
    ComputableInPolyTime simPartyArg aeRealNetPort.query aePartyPort.query :=
  (sumElim id' (const (0, .poll))).of_enc_eq fun q => by cases q <;> rfl
@[local fun_prop] private theorem fp_simRecvArg :
    ComputableInPolyTime simRecvArg aeRealNetPort.query encBits :=
  (sumElim (const [])
    ((sumElim (const []) (sumElim id' (const []))).comp
      (show ComputableInPolyTime aeNetQEquiv encAENetQ _ from
        ComputableInPolyTime.of_eq fun _ => rfl))).of_enc_eq
    fun q => by rcases q with _ | (_ | _ | _) <;> rfl

private def extractBackPending (κ : ℕ) : AEBackPending → Option (List Bool)
  | .leakage len => if len == κ then some (List.replicate κ false) else none
  | .plaintext m => if m.length == κ then some m else none

private def simExtractPending (κ : ℕ) (w : List Bool) : Option (List Bool) :=
  match aeIdealNetPort.replyDecoder.decode w with
  | Sum.inr (.pendingSend (some bp)) => extractBackPending κ bp
  | _ => none

private theorem computable_extractBackPending :
    ComputableInPolyTime (fun p : ℕ × AEBackPending => extractBackPending p.1 p.2)
      (encProd encUnary encAEBackPending) (encSilentOption encBits) := by
  have hL : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 == p.1 then some (List.replicate p.1 false) else none)
      (encProd encUnary encUnary) (encSilentOption encBits) :=
    ite (ComputableInPolyTime.unary_beq (by polytime) (by polytime))
      ((optionSome encBits).comp ((ComputableInPolyTime.bitsReplicate false).comp (by polytime)))
      (const none)
  have hR : ComputableInPolyTime
      (fun p : ℕ × List Bool => if p.2.length == p.1 then some p.2 else none)
      (encProd encUnary encBits) (encSilentOption encBits) :=
    ite (ComputableInPolyTime.unary_beq (by polytime) (by polytime)) (by polytime) (const none)
  exact ((sumElimSnd (left := fun κ len => if len == κ then some (List.replicate κ false) else none)
      (right := fun κ m => if m.length == κ then some m else none) hL hR).comp
    ((fst _ _).prod ((show ComputableInPolyTime aeBackPendingEquiv encAEBackPending
      (encSum encUnary encBits) from ComputableInPolyTime.of_eq fun _ => rfl).comp
        (snd _ _)))).of_enc_eq fun ⟨_, bp⟩ => by
      cases bp <;> rfl

@[local fun_prop] private theorem computable_simExtractPending :
    ComputableInPolyTime (fun p : ℕ × List Bool => simExtractPending p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits) := by
  have hOpt : ComputableInPolyTime
      (fun p : ℕ × Option AEBackPending => p.2.elim none (extractBackPending p.1))
      (encProd encUnary (encSilentOption encAEBackPending)) (encSilentOption encBits) :=
    optionElimWithInput (snd _ _) (const none)
      (computable_extractBackPending.comp (by polytime : ComputableInPolyTime
        (fun q : (ℕ × Option AEBackPending) × AEBackPending => (q.1.1, q.2))
        (encProd (encProd encUnary (encSilentOption encAEBackPending)) encAEBackPending)
        (encProd encUnary encAEBackPending)))
  have hBR : ComputableInPolyTime
      (fun p : ℕ × AEBackR =>
        match p.2 with | .pendingSend po => po.elim none (extractBackPending p.1) | .ack => none)
      (encProd encUnary encAEBackR) (encSilentOption encBits) :=
    ((sumElimSnd (left := fun κ (po : Option AEBackPending) =>
        po.elim none (extractBackPending κ))
      (right := fun (_ : ℕ) (_ : Unit) => (none : Option (List Bool)))
      hOpt (const none)).comp
      ((fst _ _).prod ((show ComputableInPolyTime aeBackREquiv encAEBackR
        (encSum (encSilentOption encAEBackPending) encUnit) from
          ComputableInPolyTime.of_eq fun _ => rfl).comp (snd _ _)))).of_enc_eq fun ⟨_, br⟩ => by
        cases br <;> rfl
  exact ((sumElimSnd
      (left := fun (_ : ℕ) (_ : Option AEOutput) => (none : Option (List Bool)))
      (right := fun κ (br : AEBackR) =>
        match br with | .pendingSend po => po.elim none (extractBackPending κ) | .ack => none)
      (const none) hBR).comp
    ((fst _ _).prod (aeIdealNetPort.replyDecoder.computableInPolyTime.comp (snd _ _)))).of_enc_eq
    fun ⟨_, w⟩ => by
      dsimp only [simExtractPending, Function.comp_def]
      cases aeIdealNetPort.replyDecoder.decode w with
      | inl _ => rfl
      | inr br => cases br with
        | ack => rfl | pendingSend po => cases po <;> rfl

private def simPartyStep (x : SimCall) : WordOracleComp Unit (List Bool × List Bool) := do
  let w ← List.take x.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), aeIdealNetPort.query (.inl (simPartyArg (aeRealNetPort.queryDecoder.decode x.2.1.2))))
  pure (match aeIdealNetPort.replyDecoder.decode w with
    | Sum.inl o => (aeRealNetPort.reply (.inl o), x.2.2)
    | Sum.inr _ => (aeRealNetPort.reply (.inl none), x.2.2))

private def simDeliverSendStep (E : SymmetricCipher) (keyBound : ℕ → ℕ) (x : SimCall) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let w ← List.take x.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), aeIdealNetPort.query (Sum.inr .readPendingSend))
  (simExtractPending x.1.secParam w).elim (pure (aeRealNetPort.reply (Sum.inr none), x.2.2))
    fun m =>
      if x.2.2.length ≤ keyBound x.1.secParam then do
        let c ← ProbOracleComp.sample (E.encrypt x.1.secParam x.2.2 m)
        let _ ← List.take x.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
        pure (aeRealNetPort.reply (Sum.inr (some c)), x.2.2)
      else pure (aeRealNetPort.reply (Sum.inr none), x.2.2)

private def simDeliverRecvStep (E : SymmetricCipher) (x : SimCall) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let c := simRecvArg (aeRealNetPort.queryDecoder.decode x.2.1.2)
  let m? := if x.1.corrupted.Nonempty then decryptChecked E x.1.secParam x.2.2 c else none
  let _ ← List.take x.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), aeIdealNetPort.query (Sum.inr (.deliverRecv c m?)))
  pure (aeRealNetPort.reply (Sum.inr none), x.2.2)

private def simGetKeyStep (keyBound : ℕ → ℕ) (x : SimCall) :
    WordOracleComp Unit (List Bool × List Bool) :=
  pure (aeRealNetPort.reply
    (Sum.inr (if decide x.1.corrupted.Nonempty && decide (x.2.2.length ≤ keyBound x.1.secParam)
      then some x.2.2 else none)), x.2.2)

private theorem aeSimOf_party_isPPT :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits) simPartyStep := by
  have hDec : ComputableInPolyTime (fun z : SimCall × List Bool =>
      aeIdealNetPort.replyDecoder.decode z.2)
      (encProd encSimCall encBits) (encSum aePartyPort.reply encAEBackR) :=
    (aeIdealNetPort.replyDecoder.computableInPolyTime.comp (snd encSimCall encBits)).of_enc_eq
      fun _ => by simp [aeIdealNetPort, WordPort.sum, aeBackPort]
  have hPost : ComputableInPolyTime
      (fun z : SimCall × List Bool =>
        match aeIdealNetPort.replyDecoder.decode z.2 with
        | Sum.inl o => (aeRealNetPort.reply (.inl o), z.1.2.2)
        | Sum.inr _ => (aeRealNetPort.reply (.inl none), z.1.2.2))
      (encProd encSimCall encBits) (encProd encBits encBits) :=
    (sumElimWithInput (ed := encProd encBits encBits)
      (left := fun (z : SimCall × List Bool) (o : Option AEOutput) =>
        (aeRealNetPort.reply (.inl o), z.1.2.2))
      (right := fun (z : SimCall × List Bool) (_ : AEBackR) =>
        (aeRealNetPort.reply (.inl none), z.1.2.2))
      hDec (by polytime) (by polytime)).of_enc_eq
      fun z => by cases aeIdealNetPort.replyDecoder.decode z.2 <;> rfl
  exact ((IsOraclePPTOn.query_take ()
    (request := fun x : SimCall =>
      aeIdealNetPort.query (.inl (simPartyArg (aeRealNetPort.queryDecoder.decode x.2.1.2))))
    (limit := fun x => x.1.replyBound) (by polytime) (by polytime)).map_with
    (f := fun x w => match aeIdealNetPort.replyDecoder.decode w with
      | Sum.inl o => (aeRealNetPort.reply (.inl o), x.2.2)
      | Sum.inr _ => (aeRealNetPort.reply (.inl none), x.2.2)) hPost).congr
    fun _ _ _ _ => by simp [simPartyStep]

private theorem aeSimOf_deliverSend_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits)
      (simDeliverSendStep E keyBound) := by
  let encZ := encProd encSimCall encBits
  let encP := encProd encBits encBits
  have hDeliver : IsOraclePPTOn (Operation := Unit) encZ encP (fun xc => do
      let _ ← List.take xc.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), aeIdealNetPort.query (.inr (.deliverSend xc.2)))
      pure (aeRealNetPort.reply (.inr (some xc.2)), xc.1.2.2)) :=
    ((IsOraclePPTOn.query_take () (fp_idealQuery_deliverSend.comp (snd encSimCall encBits))
      (limit := fun xc => xc.1.1.replyBound) (by polytime)).map_with
      (f := fun xc _ => (aeRealNetPort.reply (.inr (some xc.2)), xc.1.2.2))
      (by polytime)).congr fun _ _ _ _ => by simp [bind_pure_comp]
  let encStep (x : SimCall) (m : List Bool) : WordOracleComp Unit (List Bool × List Bool) :=
    if x.2.2.length ≤ keyBound x.1.secParam then do
      let c ← ProbOracleComp.sample (E.encrypt x.1.secParam x.2.2 m)
      let _ ← List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), aeIdealNetPort.query (.inr (.deliverSend c)))
      pure (aeRealNetPort.reply (.inr (some c)), x.2.2)
    else pure (aeRealNetPort.reply (.inr none), x.2.2)
  have hEncStep : IsOraclePPTOn (Operation := Unit) encZ encP (fun xm => encStep xm.1 xm.2) :=
    IsOraclePPTOn.ite
      (ComputableInPolyTime.unary_le.comp
        ((by polytime : ComputableInPolyTime (fun xm : SimCall × List Bool => xm.1.2.2.length)
            encZ encUnary).prod (hkb.comp (by polytime))))
      ((E.isPPTOn_encrypt_comp (by polytime) (by polytime) (by polytime)).isOraclePPTOn.bind_with
        (hDeliver.preprocess (by polytime : ComputableInPolyTime
          (fun xmc : (SimCall × List Bool) × List Bool => (xmc.1.1, xmc.2))
          (encProd encZ encBits) encZ)))
      (by polytime : ComputableInPolyTime _ encZ encP).isPPTOn.isOraclePPTOn
  have hOpt := IsOraclePPTOn.optionElim (onSome := fun (z : SimCall × List Bool) m => encStep z.1 m)
    (by polytime : ComputableInPolyTime (fun z : SimCall × List Bool =>
      simExtractPending z.1.1.secParam z.2) encZ (encSilentOption encBits))
    (by polytime : ComputableInPolyTime (fun z : SimCall × List Bool =>
      (aeRealNetPort.reply (.inr none), z.1.2.2)) encZ encP).isPPTOn.isOraclePPTOn
    (hEncStep.preprocess (by polytime : ComputableInPolyTime
      (fun w : (SimCall × List Bool) × List Bool => (w.1.1, w.2))
      (encProd encZ encBits) encZ))
  exact ((IsOraclePPTOn.query_take ()
    (request := fun _ : SimCall => aeIdealNetPort.query (.inr .readPendingSend))
    (limit := fun x => x.1.replyBound)
    (const (aeIdealNetPort.query (.inr .readPendingSend))) (by polytime)).bind_with hOpt).congr
    fun _ _ _ _ => rfl

private theorem aeSimOf_deliverRecv_isPPT (E : SymmetricCipher) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits)
      (simDeliverRecvStep E) := by
  have hM : ComputableInPolyTime
      (fun x : SimCall => if x.1.corrupted.Nonempty then
        decryptChecked E x.1.secParam x.2.2 (simRecvArg (aeRealNetPort.queryDecoder.decode x.2.1.2))
        else none) encSimCall (encSilentOption encBits) :=
    ite_decide (fp_corrupted_nonempty.comp fp_simCall_param) (by polytime) (const none)
  have hReq : ComputableInPolyTime
      (fun x : SimCall => aeIdealNetPort.query (.inr (.deliverRecv
        (simRecvArg (aeRealNetPort.queryDecoder.decode x.2.1.2))
        (if x.1.corrupted.Nonempty then
          decryptChecked E x.1.secParam x.2.2
            (simRecvArg (aeRealNetPort.queryDecoder.decode x.2.1.2)) else none))))
      encSimCall encBits :=
    fp_idealQuery_deliverRecv.comp ((by polytime : ComputableInPolyTime
      (fun x : SimCall => simRecvArg (aeRealNetPort.queryDecoder.decode x.2.1.2))
      encSimCall encBits).prod hM)
  exact ((IsOraclePPTOn.query_take () hReq (limit := fun x => x.1.replyBound) (by polytime))
    |>.map_with (f := fun x _ => (aeRealNetPort.reply (.inr none), x.2.2)) (by polytime)).congr
    fun _ _ _ _ => by simp [simDeliverRecvStep]

private theorem aeSimOf_getKey_isPPT (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits)
      (simGetKeyStep keyBound) := by
  have hCond : ComputableInPolyTime (fun x : SimCall =>
      decide x.1.corrupted.Nonempty && decide (x.2.2.length ≤ keyBound x.1.secParam))
      encSimCall encBool :=
    bool_and' (fp_corrupted_nonempty.comp fp_simCall_param)
      (ComputableInPolyTime.unary_le.comp
        ((by polytime : ComputableInPolyTime (fun x : SimCall => x.2.2.length)
          encSimCall encUnary).prod (hkb.comp (by polytime))))
  exact ((fp_realReply_inr.comp
    (ite hCond (by polytime : ComputableInPolyTime (fun x : SimCall => some x.2.2)
      encSimCall (encSilentOption encBits)) (const none))).prod (by polytime)).isPPTOn.isOraclePPTOn

private theorem runWith_simDeliverSend_mOpt_eq {State : Type}
    (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s' : State)
    (p : PPTParam 2) (k : List Bool) (mOpt : Option (List Bool)) :
    ProbOracleComp.runWith oracle
      (mOpt.elim (pure (aeRealNetPort.reply (Sum.inr none), k)) fun m =>
        if k.length ≤ keyBound p.secParam then do
          let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
          let _ ← List.take p.replyBound <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
          pure (aeRealNetPort.reply (Sum.inr (some c)), k)
        else pure (aeRealNetPort.reply (Sum.inr none), k)) s' =
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate ((WordInterface.net aeIdealNetPort).lowerQuery p.replyBound)
          (match mOpt with
          | some m =>
            if k.length ≤ keyBound p.secParam then do
              let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
              let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
              pure (.inr (some c), k)
            else pure (.inr none, k)
          | none => pure (.inr none, k))) s').map
        (Prod.map (fun result => (aeRealNetPort.reply result.1, result.2)) id) := by
  cases mOpt with
  | none =>
    simp only [Option.elim_none, WordInterface.net, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
  | some m =>
    simp only [Option.elim_some]
    by_cases hk : k.length ≤ keyBound p.secParam
    · simp only [hk, ↓reduceIte, WordInterface.net, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, Prod.map, id_eq]
    · simp only [hk, ↓reduceIte, WordInterface.net, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]

private theorem runWith_simDeliverSendStep_eq {State : Type}
    (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State)
    (p : PPTParam 2) (req k : List Bool)
    (hq : aeRealNetPort.queryDecoder.decode req = .inr .deliverSend) :
    ProbOracleComp.runWith oracle (simDeliverSendStep E keyBound (p, ((), req), k)) s =
      ProbOracleComp.runWith oracle
        (wordHandle (aeSimOf E keyBound) (WordInterface.net aeIdealNetPort)
          (WordInterface.net aeRealNetPort) (fun _ _ => WordCodec.ofDecoder Decoder.bits)
          p ((), req) k) s := by
  dsimp only [wordHandle, aeSimOf, WordCodec.ofDecoder, Decoder.bits, WordInterface.net,
    StateT.run]
  rw [hq]
  simp only [simDeliverSendStep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map, Function.comp_def, Prod.map, id_eq]
  congr 1; funext ⟨w, s'⟩; dsimp only [simExtractPending, extractBackPending]
  rcases aeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with o | br
  · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
      id_eq]; rfl
  · rcases br with po | _
    · rcases po with _ | bp
      · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
          Prod.map, id_eq]; rfl
      · exact runWith_simDeliverSend_mOpt_eq E keyBound oracle s' p k _
    · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq]; rfl

private theorem aeSimOf_handler_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := (WordInterface.net aeIdealNetPort).Channel) encSimCall
      (encProd encBits encBits)
      (fun x => wordHandle (aeSimOf E keyBound) (WordInterface.net aeIdealNetPort)
        (WordInterface.net aeRealNetPort) (fun _ _ => WordCodec.ofDecoder Decoder.bits)
        x.1 x.2.1 x.2.2) := by
  let branch : Fin 4 → SimCall → WordOracleComp Unit (List Bool × List Bool)
    | 0, x => simPartyStep x
    | 1, x => simDeliverSendStep E keyBound x
    | 2, x => simDeliverRecvStep E x
    | 3, x => simGetKeyStep keyBound x
  refine (IsOraclePPTOn.finite_cases (tag := fun x : SimCall =>
      simNetTag (aeRealNetPort.queryDecoder.decode x.2.1.2))
      (branch := branch) (by polytime) fun t => by
    fin_cases t
    · exact aeSimOf_party_isPPT
    · exact aeSimOf_deliverSend_isPPT E keyBound hkb
    · exact aeSimOf_deliverRecv_isPPT E
    · exact aeSimOf_getKey_isPPT keyBound hkb).congr fun ⟨p, ⟨⟨⟩, req⟩, k⟩ _ oracle s => ?_
  cases hq : aeRealNetPort.queryDecoder.decode req with
  | inl pi =>
    dsimp only [branch, simNetTag, simPartyStep, simPartyArg, wordHandle, aeSimOf,
      WordCodec.ofDecoder, Decoder.bits, WordInterface.net, StateT.run]; rw [hq]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      PMF.bind_map, Function.comp_def, Prod.map, id_eq]
    congr 1; funext ⟨w, s'⟩
    rcases aeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with o | br <;>
      · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
          Prod.map, id_eq]; rfl
  | inr nq => cases nq with
    | deliverSend => exact runWith_simDeliverSendStep_eq E keyBound oracle s p req k hq
    | deliverRecv c =>
      dsimp only [branch, simNetTag, simDeliverRecvStep, simRecvArg, wordHandle, aeSimOf,
        WordCodec.ofDecoder, Decoder.bits, WordInterface.net, StateT.run]; rw [hq]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_bind, Functor.map_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.pure_map,
        Function.comp_def, Prod.map, id_eq]; rfl
    | getKey =>
      dsimp only [branch, simNetTag, simGetKeyStep, wordHandle, aeSimOf, WordCodec.ofDecoder,
        Decoder.bits, WordInterface.net, StateT.run]; rw [hq]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure,
        ProbOracleComp.runWith_pure, id_eq]
      by_cases h1 : p.corrupted.Nonempty <;> by_cases h2 : k.length ≤ keyBound p.secParam <;>
        · simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false, ↓reduceIte]
          rfl

private theorem aeSimOf_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    Machine.IsPPTFamily (aeSimOf E keyBound)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) := by
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (E.keyGen_ppt.preprocess (by fun_prop : ComputableInPolyTime
      (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary)).congr fun p => by
      change (E.keyGen p.secParam).eval = ProbComp.eval (encBits <$> E.keyGen p.secParam)
      rw [ProbComp.eval_map, show (⇑encBits : List Bool → List Bool) = id from funext encBits_apply,
        PMF.map_id]
    handle := aeSimOf_handler_isPPT E keyBound hkb
    normalize := ComputableInPolyTime.snd (encPPTParam 2) encBits
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := ?_ }⟩
  intro p request k result hres
  rcases request with ⟨⟨⟩, req⟩
  dsimp only [wordHandle] at hres
  rw [OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨y, hy, rfl⟩ := hres
  have hEq := aeSimOf_state_eq E keyBound p (aeRealNetPort.queryDecoder.decode req) k hy
  simp [hEq]

/-- Canonical ideal simulator `aeSim E` is strict-PPT in this library's word-port UC model. -/
theorem aeSim_isPPT (E : SymmetricCipher) :
    Machine.IsPPTFamily (aeSim E)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) :=
  aeSimOf_isPPT E (keyLenBound E) (computable_keyLenBound E)

private theorem aeSimOf_deliverSend_mOpt_reply_le (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (ce de : ℕ)
    (hce : ∀ a c, c ∈ (E.encrypt a.1 a.2.1 a.2.2).eval.support →
      (encBits c).length ≤ ce * ((encProd encUnary (encProd encBits encBits) a).length + 1) ^ de)
    (p : PPTParam 2) (k : List Bool) (B : ℕ)
    (hB : ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de + 4 ≤ B)
    (mOpt : Option (List Bool)) (hm : ∀ m, mOpt = some m → m.length = p.secParam)
    (x : RoutedNetR AEOutput AENetR × List Bool)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.simulate ((WordInterface.net aeIdealNetPort).lowerQuery p.replyBound)
        (match mOpt with
        | some m =>
          if k.length ≤ keyBound p.secParam then do
            let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
            let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
            pure (.inr (some c), k)
          else pure (.inr none, k)
        | none => pure (.inr none, k)))) :
    ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) x.1).length ≤ B := by
  have hnone : ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) (.inr none)).length ≤
      B := by
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
      encSilentOption_none, List.length_cons, List.length_nil]; omega
  cases mOpt with
  | none =>
    simp only [ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hnone
  | some m =>
    have hmlen : m.length = p.secParam := hm m rfl
    split_ifs at hx with hk
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hx
      obtain ⟨c, hc, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨_, _, hx''⟩ := OracleComp.mem_supportWith_bind_iff.mp hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx''
      change c ∈ OracleComp.support (ProbOracleComp.sample (E.encrypt p.secParam k m)) at hc
      rw [ProbOracleComp.support_sample] at hc
      have hclen := hce (p.secParam, k, m) c hc
      simp only [encBits_apply, length_encProd, encUnary_apply, List.length_replicate,
        hmlen] at hclen
      have hle : c.length ≤
          ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de :=
        hclen.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de))
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
        encSilentOption_some, encBits_apply, List.length_cons]; omega
    · simp only [ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hnone

private theorem aeSimOf_deliverSend_reply_le (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (ce de : ℕ)
    (hce : ∀ a c, c ∈ (E.encrypt a.1 a.2.1 a.2.2).eval.support →
      (encBits c).length ≤ ce * ((encProd encUnary (encProd encBits encBits) a).length + 1) ^ de)
    (p : PPTParam 2) (k : List Bool) (B : ℕ)
    (hB : ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de + 4 ≤ B)
    (x : RoutedNetR AEOutput AENetR × List Bool)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) p.replyBound
        (((aeSimOf E keyBound p.secParam p.corrupted).handle (.inr .deliverSend)).run k))) :
    ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) x.1).length ≤ B := by
  have hnone : ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) (.inr none)).length ≤
      B := by
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
      encSilentOption_none, List.length_cons, List.length_nil]; omega
  dsimp only [aeSimOf, StateT.run] at hx
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query] at hx
  obtain ⟨r, _, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  cases r with
  | inl _ =>
    simp only [ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'; exact hnone
  | inr br => cases br with
    | ack =>
      simp only [ProbOracleComp.simulate_pure] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'; exact hnone
    | pendingSend po => cases po with
      | none =>
        simp only [ProbOracleComp.simulate_pure] at hx'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'; exact hnone
      | some bp =>
        refine aeSimOf_deliverSend_mOpt_reply_le E keyBound ce de hce p k B hB _ ?_ x hx'
        intro m hm
        cases bp with
        | leakage len =>
          by_cases h : (len == p.secParam) = true
          · simp only [h, ↓reduceIte, Option.some.injEq] at hm; subst hm; simp
          · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hm
        | plaintext m' =>
          by_cases h : (m'.length == p.secParam) = true
          · simp only [h, ↓reduceIte, Option.some.injEq] at hm; subst hm; exact beq_iff_eq.mp h
          · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hm

private theorem aeSimOf_reply_le (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (bTake : PPTParam 2 → ℕ)
    (hbTake : ∀ (p : PPTParam 2) (q : RoutedNetQ 2 AEInput AEBackQ) (w : List Bool),
      ((WordInterface.net aeIdealNetPort).reply q
        ((WordInterface.net aeIdealNetPort).decodeReply q (List.take p.replyBound w))).length ≤
          bTake p)
    (ce de : ℕ)
    (hce : ∀ a c, c ∈ (E.encrypt a.1 a.2.1 a.2.2).eval.support →
      (encBits c).length ≤ ce * ((encProd encUnary (encProd encBits encBits) a).length + 1) ^ de)
    (p : PPTParam 2) (q : RoutedNetQ 2 AEInput AENetQ) (k : List Bool)
    (x : RoutedNetR AEOutput AENetR × List Bool)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) p.replyBound
        (((aeSimOf E keyBound p.secParam p.corrupted).handle q).run k))) :
    ((WordInterface.net aeRealNetPort).reply q x.1).length ≤
      bTake p + ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de +
        keyBound p.secParam + 4 := by
  cases q with
  | inl pi =>
    dsimp only [aeSimOf, StateT.run] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net] at hx
    obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨t, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    cases hr' : aeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with
    | inl o =>
      simp only [hr', ProbOracleComp.simulate_pure] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      have h1 := hbTake p (.inl pi) w
      dsimp only [WordInterface.net] at h1; rw [hr'] at h1
      simp only [WordInterface.net, aeIdealNetPort, aeRealNetPort, WordPort.sum,
        encSum_inl, List.length_cons] at h1 ⊢; omega
    | inr _ =>
      simp only [hr', ProbOracleComp.simulate_pure] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aePartyPort, WordPort.party,
        encSum_inl, encSilentOption_none, List.length_cons, List.length_nil]; omega
  | inr nq => cases nq with
    | deliverSend =>
      exact aeSimOf_deliverSend_reply_le E keyBound ce de hce p k _ (by omega) x hx
    | deliverRecv _ =>
      dsimp only [aeSimOf, StateT.run] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hx
      obtain ⟨_, _, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
        encSilentOption_none, List.length_cons, List.length_nil]; omega
    | getKey =>
      dsimp only [aeSimOf, StateT.run] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
        List.length_cons]
      split_ifs with h
      · have hk : k.length ≤ keyBound p.secParam := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
        simp only [encSilentOption_some, encBits_apply, List.length_cons]; omega
      · simp only [encSilentOption_none, List.length_nil]; omega

private theorem aeSimOf_isReplyBounded (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    Machine.IsReplyBounded (aeSimOf E keyBound)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) := by
  obtain ⟨bTake, hbTake_poly, hbTake⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net aeIdealNetPort)
  obtain ⟨ce, de, hce⟩ := E.encrypt_ppt.length_le
  have hsec : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
        (encPPTParam 2) encUnary).polyBounded_length
  have hkb_poly : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => keyBound p.secParam) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (hkb.comp (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
        (encPPTParam 2) encUnary)).polyBounded_length
  let bound : PPTParam 2 → ℕ := fun p =>
    bTake p + ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de +
      keyBound p.secParam + 4
  have hInner : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => 2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) :=
    ((((PolyBounded.const 2).mul hsec).add ((PolyBounded.const 2).mul hkb_poly)).add hsec).add
      (PolyBounded.const 4)
  exact ⟨bound,
    ((hbTake_poly.add ((PolyBounded.const ce).mul (hInner.pow de))).add hkb_poly).add
      (PolyBounded.const 4),
    fun p q k x hx => aeSimOf_reply_le E keyBound bTake hbTake ce de hce p q k x hx⟩

/-- Canonical ideal simulator `aeSim E` is globally reply-bounded. -/
theorem aeSim_isReplyBounded (E : SymmetricCipher) :
    Machine.IsReplyBounded (aeSim E)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) :=
  aeSimOf_isReplyBounded E (keyLenBound E) (computable_keyLenBound E)

/-- Black-box strict-PPT closure: composing any strict-PPT adversary `A` with `aeSim E` yields a
strict-PPT ideal simulator in this library's word-port UC model. -/
theorem compSim_aeSim_isPPT {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : A.IsPPT aeRealNetPort control) :
    (compSim (aeSim E) A).IsPPT aeIdealNetPort control := by
  rcases hA with ⟨a⟩; rcases aeSim_isPPT E with ⟨d⟩
  exact a.isPPT_comp_of_replyBounded_nongrowing d (aeSim_isReplyBounded E)
    (fun p q k y hy => by simp [aeSimOf_state_eq E (keyLenBound E) p q k hy])

end Cslib.Crypto.Protocols.UC
