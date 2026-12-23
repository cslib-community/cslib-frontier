/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Yao's protocol in the plain model: uniform strict-PPT certificate for the `prv.sim` reduction

This module proves `Yao.isPPT_kdfDDHProbEnvToPrvSim`: the `prv.sim` adversary
`Yao.kdfDDHProbEnvToPrvSim` (`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Games.lean`) is
uniform strict PPT (`TwoStage.IsPPT`) whenever the environment `Z` is PPT for
`Yao.kdfDDHProbEncoding`, `setup` is PPT, `c`, `Gs.inLen`, `Gs.ev`, `H`, and `msgLen` are
polynomial time, and `Sm`/`S₂` at `{1}` are the plain-model receiver simulators.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbEnvToPrvSim`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM

variable {Fn : Type} {Gs : Scheme Fn}

/-- **Uniform strict-PPT certificate for `Yao.kdfDDHProbEnvToPrvSim`:** when `Z` is PPT for
`Yao.kdfDDHProbEncoding`, `setup` is PPT, `c`, `Gs.inLen`, `Gs.ev`, `H`, and `msgLen` are
polynomial time, and `Sm`/`S₂` at `{1}` are the plain-model receiver simulators,
`Yao.kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z` is a uniform strict-PPT two-stage `prv.sim`
adversary. -/
theorem isPPT_kdfDDHProbEnvToPrvSim {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {setup : ℕ → ProbComp F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {c : ℕ → Params Gs}
    {Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J}
    {S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J}
    {Z : Environment (kdfDDHProbFamily Gs F H c) (fun n => ProbComp.eval (setup n)) {1}}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => Gs.ev f x) (encProd encFn encBits) encBits)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hsetup : IsPPTOn encUnary F.encDesc setup)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encComposedReductionState F.encDesc) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z) where
  choose := by
    let E := kdfDDHProbEncoding Gs F H c
    let s := fun n => ProbComp.eval (setup n)
    have hval : ComputableInPolyTime (fun p : SupportedDesc (kdfDDHProbFamily Gs F H c) s => p.val)
        (encSupportedDesc E s) (encProd encUnary F.encDesc) :=
      ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
    have hx0 : ComputableInPolyTime (fun f : (i : Fin 2) → E.input.Rep i => (f 0 : List Bool))
        (encDPi E.input.enc) encBits :=
      (ComputableInPolyTime.dpi_apply E.input.enc 0).of_enc_eq fun _ => rfl
    have hx1 : ComputableInPolyTime (fun f : (i : Fin 2) → E.input.Rep i => (f 1 : List Bool))
        (encDPi E.input.enc) encBits :=
      (ComputableInPolyTime.dpi_apply E.input.enc 1).of_enc_eq fun _ => rfl
    have hfin : ComputableInPolyTime
        (fun p : SupportedDesc (kdfDDHProbFamily Gs F H c) s ×
            (((i : Fin 2) → E.input.Rep i) × List Bool) =>
          (Query.mk (c p.fst.val.fst).fn (List.append (p.snd.fst 0) (p.snd.fst 1)),
            ComposedReductionState.mk p.fst.val.snd p.snd.snd (p.snd.fst 1)
              (Gs.ev (c p.fst.val.fst).fn (List.append (p.snd.fst 0) (p.snd.fst 1)))))
        (encProd (encSupportedDesc E s) (encProd (encDPi E.input.enc) encBits))
        (encProd (encQuery Fn encFn) (encComposedReductionState F.encDesc)) := by
      have := @encQuery_mk_polyTime
      have := @encComposedReductionState_mk_polyTime
      have := @encParams_fn_polyTime
      realize_ppt
    have hstep : IsPPTOn (encSupportedDesc E s)
        (encProd (encQuery Fn encFn) (encComposedReductionState F.encDesc))
        fun p => do
          let ch ← Z.choose p.val.fst p.val.snd p.property
          return (⟨(c p.val.fst).fn, circuitInput ch.inputs⟩,
            ⟨p.val.snd, ch.state, List.ofFn (ch.inputs 1),
              Gs.ev (c p.val.fst).fn (circuitInput ch.inputs)⟩) :=
      (hZ.choose.map_pair hfin).congr fun p => by
        simp only [circuitInput, pmf_norm]
        rfl
    exact ((isPPTOn_bind_supportedDesc (E := E) setup hsetup _ hstep
      fun n d => return (⟨(c n).fn, List.replicate (Gs.inLen (c n).fn) false⟩, ⟨d, [], [], []⟩)
      ).preprocess (input := encProd encUnary encUnit) (prepare := Prod.fst)
        (by polytime)).congr fun (n, _) => by
        simp only [kdfDDHProbEnvToPrvSim]
  guess := by
    let E := kdfDDHProbEncoding Gs F H c
    obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply E)
    exact ((Simulators.Internal.isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep hc hinLen hH
      hmsgLen).bind_pair (hW.preprocess (.snd _ _))).congr fun ⟨n, st, optV⟩ =>
      (Simulators.Internal.eval_kdfDDHProbEnvToPrvSim_guess_factor F setup H msgLen c Sm S₂ Z W
        hWeq hSm hS₂ n st optV).symm

end Cslib.Crypto.Protocols.MPC.Yao
