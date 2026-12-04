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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.RealizePPT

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
open ComputableInPolyTime (sumInl sumInr)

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

private noncomputable abbrev encAESimCtx : (PPTParam 2 × List Bool) ↪ List Bool :=
  encProd (encPPTParam 2) encBits

private abbrev encAEOut : (RoutedNetR AEOutput AENetR × List Bool) ↪ List Bool :=
  encProd aeRealNetPort.reply encBits

private abbrev aeStep (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (x : PPTParam 2 × List Bool) (q : RoutedNetQ 2 AEInput AENetQ) :
    WordOracleComp Unit (RoutedNetR AEOutput AENetR × List Bool) :=
  ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) x.1.replyBound
    (((aeSimOf E keyBound x.1.secParam x.1.corrupted).handle q).run x.2)

private def aePendingMsg (κ : ℕ) : RoutedNetR AEOutput AEBackR → Option (List Bool)
  | .inr (.pendingSend (some (.leakage len))) =>
    if len == κ then some (List.replicate κ false) else none
  | .inr (.pendingSend (some (.plaintext m))) =>
    if m.length == κ then some m else none
  | _ => none

private theorem computable_aePendingMsg :
    ComputableInPolyTime (fun z : ℕ × RoutedNetR AEOutput AEBackR => aePendingMsg z.1 z.2)
      (encProd encUnary aeIdealNetPort.reply) (encSilentOption encBits) := by
  have hRep := ComputableInPolyTime.bitsReplicate false
  have hBackP : ComputableInPolyTime aeBackPendingEquiv encAEBackPending
      (encSum encUnary encBits) := ComputableInPolyTime.of_eq fun _ => rfl
  have hBackR : ComputableInPolyTime aeBackREquiv aeBackPort.reply
      (encSum (encSilentOption encAEBackPending) encUnit) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hBR : ComputableInPolyTime
      (fun z : ℕ × AEBackR => match aeBackREquiv z.2 with
        | .inl po => po.elim none fun bp => match aeBackPendingEquiv bp with
          | .inl len => if len == z.1 then some (List.replicate z.1 false) else none
          | .inr m => if m.length == z.1 then some m else none
        | .inr () => none)
      (encProd encUnary aeBackPort.reply) (encSilentOption encBits) := by
    realize_ppt
  have hBR' : ComputableInPolyTime (fun z : ℕ × AEBackR => aePendingMsg z.1 (.inr z.2))
      (encProd encUnary aeBackPort.reply) (encSilentOption encBits) :=
    hBR.of_enc_eq fun ⟨_, r⟩ => by rcases r with ⟨_ | (_ | _)⟩ | _ <;> rfl
  unfold aeIdealNetPort WordPort.sum
  exact (ComputableInPolyTime.sumElimSnd
    (left := fun (_ : ℕ) (_ : Option AEOutput) => (none : Option (List Bool)))
    (right := fun κ r => aePendingMsg κ (.inr r))
    (ComputableInPolyTime.const (none : Option (List Bool))) hBR').of_enc_eq
    fun ⟨_, v⟩ => by cases v <;> rfl

private theorem aeSimOf_party_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ) :
    IsOraclePPTOn (encProd encAESimCtx aePartyPort.query) encAEOut
      fun x => aeStep E keyBound x.1 (.inl x.2) := by
  refine (aeIdealNetPort.lowerWith_bind
    (WordPort.isOraclePPTOn_netCall aeIdealNetPort
      (ComputableInPolyTime.sumInl _ _ |>.comp (ComputableInPolyTime.snd _ _))
      (by realize_ppt))
    ((aeIdealNetPort.lowerWith_pure
      (lim := fun z : ((PPTParam 2 × List Bool) × (Fin 2 × AEInput)) ×
          RoutedNetR AEOutput AEBackR => z.1.1.1.replyBound)
      (f := fun z : ((PPTParam 2 × List Bool) × (Fin 2 × AEInput)) ×
          RoutedNetR AEOutput AEBackR =>
        (match z.2 with | .inl o => (.inl o : RoutedNetR AEOutput AENetR) | .inr _ => .inl none,
          z.1.1.2))
      (by unfold encAEOut aeRealNetPort WordPort.sum; realize_ppt)).of_eq
      fun z => by cases z.2 <;> rfl)).of_eq fun _ => rfl

private theorem ae_oppt_stay {α : Type} {ea : α ↪ List Bool}
    (k : α → List Bool) (hk : ComputableInPolyTime k ea encBits) (lim : α → ℕ) :
    IsOraclePPTOn ea encAEOut fun z =>
      ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) (lim z)
        (pure ((.inr none : RoutedNetR AEOutput AENetR), k z)) :=
  aeIdealNetPort.lowerWith_pure (by unfold encAEOut aeRealNetPort WordPort.sum; realize_ppt)

private noncomputable def aeDeliverSendBody (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (c : (PPTParam 2 × List Bool) × RoutedNetR AEOutput AEBackR) (m : List Bool) :
    WordOracleComp (WordInterface.net aeIdealNetPort).Channel
      (RoutedNetR AEOutput AENetR × List Bool) :=
  if c.1.2.length ≤ keyBound c.1.1.secParam then
    ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) c.1.1.replyBound (do
      let ciph ← ProbOracleComp.sample (E.encrypt c.1.1.secParam c.1.2 m)
      let _ ← queryNet (NetQ := RoutedNetQ 2 AEInput AEBackQ)
        (NetR := RoutedNetR AEOutput AEBackR) (.inr (.deliverSend ciph))
      pure ((.inr (some ciph) : RoutedNetR AEOutput AENetR), c.1.2))
  else
    ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) c.1.1.replyBound
      (pure ((.inr none : RoutedNetR AEOutput AENetR), c.1.2))

private theorem aeSimOf_deliverSend_body_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd encAESimCtx aeIdealNetPort.reply) encBits)
      encAEOut fun z => aeDeliverSendBody E keyBound z.1 z.2 := by
  have henc := E.encrypt_ppt
  have hLe : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encUnary encUnary) encBool := ComputableInPolyTime.unary_le
  have hEnc : IsOraclePPTOn (encProd (encProd encAESimCtx aeIdealNetPort.reply) encBits)
      encAEOut fun z =>
      ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) z.1.1.1.replyBound (do
        let c ← ProbOracleComp.sample (E.encrypt z.1.1.1.secParam z.1.1.2 z.2)
        let _ ← queryNet (NetQ := RoutedNetQ 2 AEInput AEBackQ)
          (NetR := RoutedNetR AEOutput AEBackR) (.inr (.deliverSend c))
        pure ((.inr (some c) : RoutedNetR AEOutput AENetR), z.1.1.2)) :=
    aeIdealNetPort.lowerWith_bind (aeIdealNetPort.lowerWith_sample (by realize_ppt))
      (aeIdealNetPort.lowerWith_queryPure (by realize_ppt)
        (by unfold aeIdealNetPort WordPort.sum aeBackPort WordPort.ofDecoder; realize_ppt)
        (by unfold encAEOut aeRealNetPort WordPort.sum; realize_ppt))
  exact IsOraclePPTOn.ite
    (by realize_ppt : ComputableInPolyTime
      (fun z : ((PPTParam 2 × List Bool) × RoutedNetR AEOutput AEBackR) × List Bool =>
        decide (z.1.1.2.length ≤ keyBound z.1.1.1.secParam))
      (encProd (encProd encAESimCtx aeIdealNetPort.reply) encBits) encBool)
    hEnc
    (ae_oppt_stay
      (fun z : ((PPTParam 2 × List Bool) × RoutedNetR AEOutput AEBackR) × List Bool => z.1.1.2)
      (by realize_ppt) (fun z => z.1.1.1.replyBound))

private theorem aeSimOf_deliverSend_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn encAESimCtx encAEOut
      fun x => aeStep E keyBound x (.inr .deliverSend) := by
  have hArg : ComputableInPolyTime
      (fun z : (PPTParam 2 × List Bool) × RoutedNetR AEOutput AEBackR =>
        (z.1.1.secParam, z.2))
      (encProd encAESimCtx aeIdealNetPort.reply)
      (encProd encUnary aeIdealNetPort.reply) := by realize_ppt
  have hMsg := computable_aePendingMsg.comp hArg
  refine ((WordPort.isOraclePPTOn_netCall aeIdealNetPort
    (q := fun _ : PPTParam 2 × List Bool => .inr .readPendingSend)
    (limit := fun z : PPTParam 2 × List Bool => z.1.replyBound)
    (ComputableInPolyTime.const _) (by realize_ppt)).bind_with
    (second := fun (z : PPTParam 2 × List Bool) (r : RoutedNetR AEOutput AEBackR) =>
      (aePendingMsg z.1.secParam r).elim
        (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) z.1.replyBound
          (pure ((.inr none : RoutedNetR AEOutput AENetR), z.2)))
        (aeDeliverSendBody E keyBound (z, r)))
    (IsOraclePPTOn.optionElim hMsg
      (ae_oppt_stay (fun z : (PPTParam 2 × List Bool) × RoutedNetR AEOutput AEBackR => z.1.2)
        (by realize_ppt) (fun z => z.1.1.replyBound))
      (aeSimOf_deliverSend_body_isPPT E keyBound hkb))).of_eq
    fun x => ?_
  simp only [aeStep, aeSimOf, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | (⟨_ | (_ | _)⟩ | _) <;> dsimp only [aePendingMsg]
  · simp only [ProbOracleComp.simulate_pure]; rfl
  · simp only [ProbOracleComp.simulate_pure]; rfl
  · rename_i len
    by_cases h1 : (len == x.1.secParam) = true
    · by_cases h2 : x.2.length ≤ keyBound x.1.secParam
      · simp only [aeDeliverSendBody, h1, h2, ↓reduceIte, Option.elim_some,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      · simp only [aeDeliverSendBody, h1, h2, ↓reduceIte, Option.elim_some,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
        ProbOracleComp.simulate_pure]
  · rename_i m
    by_cases h1 : (m.length == x.1.secParam) = true
    · by_cases h2 : x.2.length ≤ keyBound x.1.secParam
      · simp only [aeDeliverSendBody, h1, h2, ↓reduceIte, Option.elim_some,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      · simp only [aeDeliverSendBody, h1, h2, ↓reduceIte, Option.elim_some,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
        ProbOracleComp.simulate_pure]
  · simp only [ProbOracleComp.simulate_pure]; rfl

private theorem aeSimOf_deliverRecv_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ) :
    IsOraclePPTOn (encProd encAESimCtx encBits) encAEOut
      fun z => aeStep E keyBound z.1 (.inr (.deliverRecv z.2)) := by
  have hCor : ComputableInPolyTime (fun C : Finset (Fin 2) => decide C.Nonempty)
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
  have hOut : IsOraclePPTOn (encProd encAESimCtx encBits) encAEOut fun z =>
      ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) z.1.1.replyBound
        (queryNet (NetQ := RoutedNetQ 2 AEInput AEBackQ) (NetR := RoutedNetR AEOutput AEBackR)
          (.inr (.deliverRecv z.2 (if z.1.1.corrupted.Nonempty then
            decryptChecked E z.1.1.secParam z.1.2 z.2 else none))) >>= fun _ =>
          pure ((.inr none : RoutedNetR AEOutput AENetR), z.1.2)) :=
    aeIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by unfold aeIdealNetPort WordPort.sum aeBackPort WordPort.ofDecoder; realize_ppt)
      (by unfold encAEOut aeRealNetPort WordPort.sum; realize_ppt)
  exact hOut.of_eq fun _ => by
    simp only [aeStep, aeSimOf, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure]

private theorem aeSimOf_getKey_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn encAESimCtx encAEOut
      fun x => aeStep E keyBound x (.inr .getKey) := by
  have hLe : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encUnary encUnary) encBool := ComputableInPolyTime.unary_le
  have hCor : ComputableInPolyTime (fun C : Finset (Fin 2) => decide C.Nonempty)
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
  exact (aeIdealNetPort.lowerWith_pure (lim := fun x : PPTParam 2 × List Bool => x.1.replyBound)
    (f := fun x : PPTParam 2 × List Bool =>
      ((Sum.inr (if decide x.1.corrupted.Nonempty && decide (x.2.length ≤ keyBound x.1.secParam)
        then some x.2 else none) : RoutedNetR AEOutput AENetR), x.2))
    (by unfold encAEOut aeRealNetPort WordPort.sum; realize_ppt)).of_eq fun x => by
    simp only [aeStep, aeSimOf, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    rfl

private theorem aeSimOf_handler_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := (WordInterface.net aeIdealNetPort).Channel) encSimCall
      (encProd encBits encBits)
      (fun x => wordHandle (aeSimOf E keyBound) (WordInterface.net aeIdealNetPort)
        (WordInterface.net aeRealNetPort) (fun _ _ => WordCodec.ofDecoder Decoder.bits)
        x.1 x.2.1 x.2.2) := by
  have hNet : IsOraclePPTOn (encProd encAESimCtx encAENetQ) encAEOut
      fun z => aeStep E keyBound z.1 (.inr z.2) :=
    ((IsOraclePPTOn.sumElimSnd (ea := encAESimCtx)
      ((aeSimOf_deliverSend_isPPT E keyBound hkb).preprocess (ComputableInPolyTime.fst _ _))
      (IsOraclePPTOn.sumElimSnd (ea := encAESimCtx)
        (aeSimOf_deliverRecv_isPPT E keyBound)
        ((aeSimOf_getKey_isPPT E keyBound hkb).preprocess
          (ComputableInPolyTime.fst _ _)))).preprocess
      ((ComputableInPolyTime.fst encAESimCtx encAENetQ).prod
        ((ComputableInPolyTime.of_eq (fun _ => rfl) :
          ComputableInPolyTime aeNetQEquiv encAENetQ _).comp
          (ComputableInPolyTime.snd encAESimCtx encAENetQ)))).of_eq
      fun ⟨_, q⟩ => by cases q <;> rfl
  have hQ : IsOraclePPTOn (encProd encAESimCtx aeRealNetPort.query) encAEOut
      fun z => aeStep E keyBound z.1 z.2 :=
    (IsOraclePPTOn.sumElimSnd (ea := encAESimCtx)
      (aeSimOf_party_isPPT E keyBound) hNet).of_eq fun ⟨_, q⟩ => by cases q <;> rfl
  have hq := aeRealNetPort.queryDecoder.computableInPolyTime
  have harg : ComputableInPolyTime
      (fun x : SimCall => ((x.1, x.2.2), aeRealNetPort.queryDecoder.decode x.2.1.2))
      encSimCall (encProd encAESimCtx aeRealNetPort.query) := by
    realize_ppt [encSimCall]
  exact ((hQ.preprocess harg).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).congr fun _ _ _ _ => rfl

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
