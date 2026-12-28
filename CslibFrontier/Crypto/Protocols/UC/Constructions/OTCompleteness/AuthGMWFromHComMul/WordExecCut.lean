/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped `Profile.execCut` Target Hardening for `AuthGMWFromHComMul.WordRealize`

Hardens `AuthGMWFromHComMul.WordRealize` (#1212 / #10521) from the uncapped target
`authGMW2Target` (`Profile.all`) and `SteadyAdversaryAdmissible` source `authGMW2Source` onto the
shared execution-capped target `authGMWExecCutTarget 2 cap control`
(`AuthGMWMultiParty.AuthGMWExecCut`) and the request-cost-bounded source `authGMW2ExecCutSource`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2ExecCutSource`: real-world `Profile.execCut` source for
  `authGMW2WordProtocol cap` over `agmwRealNetPort` and `control`, admitting every strict-PPT
  adversary with `AdversaryRequestCostBounded` and every strict-PPT environment with a
  polynomial-time per-activation `WordInterface.requestCost` budget (no
  `SteadyAdversaryAdmissible`).

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2_execCut_emulatesOn`: computational UC emulation of
  `(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocol cap` from
  `authGMW2ExecCutSource control` to `authGMWExecCutTarget 2 cap control` whenever `cap` is
  computable in polynomial time (`ComputableInPolyTime cap encUnary encNat`), without
  `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authGMW2_execCut` and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authGMW2_execCut`: closed strict-PPT output-law
  theorems for both `compSim (authGMW2SimWord cap) A` against `(fAuthGMWWord 2 cap).toProtocol`
  and `authGMW2WordProtocol cap` against `A` under `authGMW2ExecCutSource` alone.

## Scope and guarantees

All statements operate in this library's static-corruption, two-party, pull-based word-port UC
model (`Execution`, `WordInterface`, `Computational`), inheriting the synchronous-barrier
`finalizeWire`/`abort` hybrid model of `AuthGMWFromHComMul.WordState`. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

Internally, the witness wraps `authGMW2SimWord cap` with a backdoor status clamp on out-of-range
`MulSpec` entries and AND-slot indices above `6 * cap κ + 1`. Because reachable simulator states
preserve the `6 * cap κ + 1` slot bound across every protocol/backdoor step, this clamping is
unreachable on every execution (verified via `Machine.closeEval_runFrom_kernel`), while ensuring a
`κ`-dependent linear reply bound discharged via `Machine.runFrom_cost_bounds` and
`Computational.adversaryCap_compSim_of_cost` without `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Real-world `Profile.execCut` source for `authGMW2WordProtocol cap` over `agmwRealNetPort` and
control port `control`, requiring only `AdversaryRequestCostBounded` on the adversary and a
polynomial-time per-activation `WordInterface.requestCost` budget on the environment (#1212,
#10521). -/
@[expose] def authGMW2ExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R where
  network := agmwRealNetPort
  adversary A := AdversaryRequestCostBounded agmwRealNetPort control A
  tester _ _ Z :=
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))

/-! ### Clamped simulator wrapper and polynomial-time certification -/

private def clampMulOpt (c : ℕ) : Option MulSpec → Option MulSpec
  | some sp => if sp.inBounds (6 * c + 1) then some sp else none
  | none => none

private def clampMulReq (c : ℕ) (req : Fin 2 → Option MulSpec) : Fin 2 → Option MulSpec :=
  mkMulReq (clampMulOpt c (req 0)) (clampMulOpt c (req 1))

private def isQueryMul : HComMulBackdoor → Bool
  | .queryMul _ => true
  | _ => false

private def isQueryAnd : HComMulBackdoor → Bool
  | .hcomAnd (.queryAnd _ _) => true
  | _ => false

private def clampMulStatusR (c : ℕ) : HComMulBackR → HComMulBackR
  | .mulStatus req sh del ab => .mulStatus (clampMulReq c req) sh del ab
  | br => br

private def clampAndQueryR (c : ℕ) : HComMulBackR → HComMulBackR
  | .hcomAnd (some (.andVerified sender idA idB idD)) =>
    .hcomAnd (if idA < 6 * c + 1 && idB < 6 * c + 1 then
      some (.andVerified sender idA idB idD) else none)
  | br => br

private def agmwClampBackR (c : ℕ) (bq : HComMulBackdoor) (br : HComMulBackR) : HComMulBackR :=
  if isQueryMul bq then clampMulStatusR c br
  else if isQueryAnd bq then clampAndQueryR c br
  else br

private def agmwRealQueryBack? : AGMWRealQ → Option HComMulBackdoor
  | .inr (.inr (.inr bq)) => some bq
  | _ => none

private def agmwRealReplyBack? : AGMWRealR → Option HComMulBackR
  | .inr (.inr (.inr br)) => some br
  | _ => none

private def agmwClampRealR (c : ℕ) (q : AGMWRealQ) (r : AGMWRealR) : AGMWRealR :=
  match agmwRealQueryBack? q, agmwRealReplyBack? r with
  | some bq, some br => .inr (.inr (.inr (agmwClampBackR c bq br)))
  | _, _ => r

private def agmwClampedSimWord (cap : ℕ → ℕ) :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      AGMWRealQ AGMWRealR := fun κ C =>
  { State := AGMWSimWordState
    init := (authGMW2SimWord cap κ C).init
    handle := fun q sS =>
      Prod.map (agmwClampRealR (cap κ) q) id <$> ((authGMW2SimWord cap κ C).handle q).run sS }

@[local fun_prop] private theorem computable_clampMulOpt :
    ComputableInPolyTime (fun p : ℕ × Option MulSpec => clampMulOpt p.1 p.2)
      (encProd encNat (encSilentOption encMulSpec)) (encSilentOption encMulSpec) := by
  have h := ComputableInPolyTime.optionElimWithInput
    (encA := encProd encNat (encSilentOption encMulSpec))
    (encB := encMulSpec) (encC := encSilentOption encMulSpec)
    (value := fun p : ℕ × Option MulSpec => p.2)
    (fallback := fun _ => none)
    (body := fun p sp => if sp.inBounds (6 * p.1 + 1) then some sp else none)
    (by realize_ppt) (ComputableInPolyTime.const none) (by realize_ppt)
  exact h.of_enc_eq fun ⟨c, o⟩ => by cases o <;> rfl

@[local fun_prop] private theorem computable_clampMulReq :
    ComputableInPolyTime (fun p : ℕ × (Fin 2 → Option MulSpec) => clampMulReq p.1 p.2)
      (encProd encNat encMulReq) encMulReq := by
  have hpair : ComputableInPolyTime
      (fun p : ℕ × (Fin 2 → Option MulSpec) => (p.1, (p.2 0, p.2 1)))
      (encProd encNat encMulReq)
      (encProd encNat (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hmk : ComputableInPolyTime
      (fun p : Option MulSpec × Option MulSpec => mkMulReq p.1 p.2)
      (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)) encMulReq :=
    ComputableInPolyTime.of_eq fun _ => by simp [mkMulReq, encMulReq]
  exact hmk.comp ((by
    realize_ppt : ComputableInPolyTime
      (fun p : ℕ × Option MulSpec × Option MulSpec =>
        (clampMulOpt p.1 p.2.1, clampMulOpt p.1 p.2.2))
      (encProd encNat (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)))
      (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))).comp hpair)

@[local fun_prop] private theorem computable_isQueryMul :
    ComputableInPolyTime isQueryMul encHComMulBackdoor encBool := by
  have h := encHComMulBackdoor_elim_polyTime (encP := encUnit) (encE := encBool)
    (g0 := fun _ : Unit × HComAndBackdoor => false)
    (g1 := fun _ : Unit × ℕ => true)
    (g2 := fun _ : Unit × (ℕ × Bool) => false)
    (g3 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g4 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g5 := fun _ : Unit × (ℕ × Fin 2) => false)
    (.const false) (.const true) (.const false) (.const false) (.const false) (.const false)
  exact (h.comp (by realize_ppt : ComputableInPolyTime (fun x : HComMulBackdoor => ((), x))
    encHComMulBackdoor (encProd encUnit encHComMulBackdoor))).of_enc_eq fun q => by
      cases q <;> rfl

@[local fun_prop] private theorem computable_isQueryAnd :
    ComputableInPolyTime isQueryAnd encHComMulBackdoor encBool := by
  have hand : ComputableInPolyTime
      (fun q : HComAndBackdoor => match q with | .queryAnd _ _ => true | _ => false)
      encHComAndBackdoor encBool := by
    have h := encHComAndBackdoor_elim_polyTime (encP := encUnit) (encE := encBool)
      (g0 := fun _ : Unit × HCom2Backdoor => false)
      (g1 := fun _ : Unit × (Fin 2 × ℕ) => true)
      (g2 := fun _ : Unit × (Fin 2 × ℕ) => false)
      (g3 := fun _ : Unit × (Fin 2 × ℕ) => false)
      (.const false) (.const true) (.const false) (.const false)
    exact (h.comp (by realize_ppt : ComputableInPolyTime (fun x : HComAndBackdoor => ((), x))
      encHComAndBackdoor (encProd encUnit encHComAndBackdoor))).of_enc_eq fun q => by
        cases q <;> rfl
  have h := encHComMulBackdoor_elim_polyTime (encP := encUnit) (encE := encBool)
    (g0 := fun p : Unit × HComAndBackdoor =>
      match p.2 with | .queryAnd _ _ => true | _ => false)
    (g1 := fun _ : Unit × ℕ => false)
    (g2 := fun _ : Unit × (ℕ × Bool) => false)
    (g3 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g4 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g5 := fun _ : Unit × (ℕ × Fin 2) => false)
    (hand.comp (.snd _ _)) (.const false) (.const false)
    (.const false) (.const false) (.const false)
  exact (h.comp (by realize_ppt : ComputableInPolyTime (fun x : HComMulBackdoor => ((), x))
    encHComMulBackdoor (encProd encUnit encHComMulBackdoor))).of_enc_eq fun q => by
      cases q with
      | hcomAnd bq => cases bq <;> rfl
      | _ => rfl

@[local fun_prop] private theorem computable_clampMulStatusR :
    ComputableInPolyTime (fun p : ℕ × HComMulBackR => clampMulStatusR p.1 p.2)
      (encProd encNat encHComMulBackR) encHComMulBackR := by
  have h := encHComMulBackR_elim_polyTime (encP := encNat) (encE := encHComMulBackR)
    (g0 := fun p : ℕ × Option HComAndOutput => HComMulBackR.hcomAnd p.2)
    (g1 := fun p : ℕ × ((Fin 2 → Option MulSpec) × Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) =>
      HComMulBackR.mulStatus (clampMulReq p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (g2 := fun _ : ℕ × Unit => HComMulBackR.ack)
    (by realize_ppt) (by realize_ppt) (.const HComMulBackR.ack)
  exact h.of_enc_eq fun ⟨c, br⟩ => by cases br <;> rfl

@[local fun_prop] private theorem computable_clampAndQueryR :
    ComputableInPolyTime (fun p : ℕ × HComMulBackR => clampAndQueryR p.1 p.2)
      (encProd encNat encHComMulBackR) encHComMulBackR := by
  have hOut : ComputableInPolyTime (fun p : ℕ × HComAndOutput => match p.2 with
      | .andVerified s a b d =>
        if a < 6 * p.1 + 1 && b < 6 * p.1 + 1 then some (.andVerified s a b d) else none
      | o => some o) (encProd encNat encHComAndOutput) (encSilentOption encHComAndOutput) := by
    have hel := encHComAndOutput_elim_polyTime (encP := encNat)
      (encE := encSilentOption encHComAndOutput)
      (g0 := fun p : ℕ × ℕ => some (HComAndOutput.committed p.2))
      (g1 := fun p : ℕ × (List ℕ × Bool) => some (HComAndOutput.openedLin p.2.1 p.2.2))
      (g2 := fun p : ℕ × (Fin 2 × ℕ × ℕ × ℕ) =>
        if p.2.2.1 < 6 * p.1 + 1 && p.2.2.2.1 < 6 * p.1 + 1 then
          some (.andVerified p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) else none)
      (g3 := fun _ : ℕ × Unit => some HComAndOutput.aborted)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const (some HComAndOutput.aborted))
    exact hel.of_enc_eq fun ⟨c, o⟩ => by cases o <;> rfl
  have hOpt : ComputableInPolyTime
      (fun p : ℕ × Option HComAndOutput => HComMulBackR.hcomAnd (match p.2 with
        | some (.andVerified sender idA idB idD) =>
          if idA < 6 * p.1 + 1 && idB < 6 * p.1 + 1 then
            some (.andVerified sender idA idB idD)
          else none
        | o => o))
      (encProd encNat (encSilentOption encHComAndOutput)) encHComMulBackR := by
    have ho := ComputableInPolyTime.optionElimWithInput
      (encA := encProd encNat (encSilentOption encHComAndOutput)) (encB := encHComAndOutput)
      (encC := encSilentOption encHComAndOutput)
      (value := fun p : ℕ × Option HComAndOutput => p.2)
      (fallback := fun _ => none)
      (body := fun p o => match o with
        | .andVerified sender idA idB idD =>
          if idA < 6 * p.1 + 1 && idB < 6 * p.1 + 1 then
            some (HComAndOutput.andVerified sender idA idB idD)
          else none
        | o => some o)
      (by realize_ppt) (.const none) (hOut.comp (by
        realize_ppt : ComputableInPolyTime
          (fun x : (ℕ × Option HComAndOutput) × HComAndOutput => (x.1.1, x.2))
          (encProd (encProd encNat (encSilentOption encHComAndOutput)) encHComAndOutput)
          (encProd encNat encHComAndOutput)))
    exact (by realize_ppt : ComputableInPolyTime HComMulBackR.hcomAnd
      (encSilentOption encHComAndOutput) encHComMulBackR).comp
      (ho.of_enc_eq fun ⟨c, o⟩ => by cases o with | none => rfl | some val => cases val <;> rfl)
  have h := encHComMulBackR_elim_polyTime (encP := encNat) (encE := encHComMulBackR)
    (g0 := fun p : ℕ × Option HComAndOutput => HComMulBackR.hcomAnd (match p.2 with
      | some (.andVerified s a b d) =>
        if a < 6 * p.1 + 1 && b < 6 * p.1 + 1 then some (.andVerified s a b d) else none
      | o => o))
    (g1 := fun p : ℕ × ((Fin 2 → Option MulSpec) × Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) =>
      HComMulBackR.mulStatus p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (g2 := fun _ : ℕ × Unit => HComMulBackR.ack) hOpt (by realize_ppt) (.const HComMulBackR.ack)
  exact h.of_enc_eq fun ⟨c, br⟩ => congrArg encHComMulBackR (by
    cases br with
    | hcomAnd o =>
      cases o with
      | none => rfl
      | some v => cases v <;> rfl
    | _ => rfl)

@[local fun_prop] private theorem computable_agmwClampBackR :
    ComputableInPolyTime
      (fun p : ℕ × HComMulBackdoor × HComMulBackR => agmwClampBackR p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encHComMulBackdoor encHComMulBackR)) encHComMulBackR := by
  unfold agmwClampBackR
  realize_ppt

@[local fun_prop] private theorem computable_agmwRealQueryBack? :
    ComputableInPolyTime agmwRealQueryBack? agmwRealNetPort.query
      (encSilentOption encHComMulBackdoor) := by
  have h : ComputableInPolyTime
      (fun q : AGMWRealQ => ((q.getRight?).bind Sum.getRight?).bind Sum.getRight?)
      agmwRealNetPort.query (encSilentOption encHComMulBackdoor) := by
    change ComputableInPolyTime _
      (encSum (authGMWPartyPort 2).query
        (encSum agmwNetPort.query (encSum hcomMulPartyPort.query hcomMulBackPort.query)))
      (encSilentOption encHComMulBackdoor)
    realize_ppt
  exact h.of_enc_eq fun q => by
    rcases q with _ | _ | _ | bq <;> rfl

@[local fun_prop] private theorem computable_agmwRealReplyBack? :
    ComputableInPolyTime agmwRealReplyBack? agmwRealNetPort.reply
      (encSilentOption encHComMulBackR) := by
  have h : ComputableInPolyTime
      (fun r : AGMWRealR => ((r.getRight?).bind Sum.getRight?).bind Sum.getRight?)
      agmwRealNetPort.reply (encSilentOption encHComMulBackR) := by
    change ComputableInPolyTime _
      (encSum (authGMWPartyPort 2).reply
        (encSum agmwNetPort.reply (encSum hcomMulPartyPort.reply hcomMulBackPort.reply)))
      (encSilentOption encHComMulBackR)
    realize_ppt
  exact h.of_enc_eq fun r => by
    rcases r with _ | _ | _ | br <;> rfl

private theorem computable_agmwClampRealR :
    ComputableInPolyTime
      (fun p : ℕ × AGMWRealQ × AGMWRealR => agmwClampRealR p.1 p.2.1 p.2.2)
      (encProd encNat (encProd agmwRealNetPort.query agmwRealNetPort.reply))
      agmwRealNetPort.reply := by
  have hinr : ComputableInPolyTime
      (fun br : HComMulBackR => (.inr (.inr (.inr br)) : AGMWRealR))
      encHComMulBackR agmwRealNetPort.reply := by
    change ComputableInPolyTime _ encHComMulBackR
      (encSum (authGMWPartyPort 2).reply
        (encSum agmwNetPort.reply (encSum hcomMulPartyPort.reply hcomMulBackPort.reply)))
    realize_ppt
  have hbody : ComputableInPolyTime
      (fun p : ℕ × AGMWRealQ × AGMWRealR =>
        (agmwRealQueryBack? p.2.1).elim p.2.2 fun bq =>
          (agmwRealReplyBack? p.2.2).elim p.2.2 fun br =>
            (.inr (.inr (.inr (agmwClampBackR p.1 bq br))) : AGMWRealR))
      (encProd encNat (encProd agmwRealNetPort.query agmwRealNetPort.reply))
      agmwRealNetPort.reply := by
    realize_ppt
  exact hbody.of_enc_eq fun ⟨c, q, r⟩ => by
    rcases q with _ | _ | _ | bq <;> rcases r with _ | _ | _ | br <;> rfl

private theorem agmwClampedSimWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (agmwClampedSimWord cap).IsPPT (authGMWIdealNetPort 2) agmwRealNetPort := by
  obtain ⟨cert⟩ := authGMW2SimWord_isPPT hcap
  let codec' : StateCodec (agmwClampedSimWord cap) := cert.codec
  let f : (PPTParam 2 × ((WordInterface.net agmwRealNetPort).Channel × List Bool) × List Bool) →
      (List Bool × List Bool) → (List Bool × List Bool) :=
    fun x rw =>
      (agmwRealNetPort.reply (agmwClampRealR (cap x.1.secParam)
        (agmwRealNetPort.queryDecoder.decode x.2.1.2)
        (agmwRealNetPort.replyDecoder.decode rw.1)), rw.2)
  have hmap : ∀ (p : PPTParam 2)
      (req : (WordInterface.net agmwRealNetPort).Channel × List Bool) (w : List Bool),
      wordHandle (agmwClampedSimWord cap) (WordInterface.net (authGMWIdealNetPort 2))
          (WordInterface.net agmwRealNetPort) codec' p req w =
        f (p, req, w) <$> wordHandle (authGMW2SimWord cap)
          (WordInterface.net (authGMWIdealNetPort 2))
          (WordInterface.net agmwRealNetPort) cert.codec p req w := by
    intro p req w
    let iI := WordInterface.net (authGMWIdealNetPort 2)
    let iE := WordInterface.net agmwRealNetPort
    change (fun result => (iE.reply (iE.decodeQuery req.1 req.2) result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith iI p.replyBound
          (Prod.map (agmwClampRealR (cap p.secParam) (iE.decodeQuery req.1 req.2)) id <$>
            (authGMW2SimWord cap p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)
              ((cert.codec p.secParam p.corrupted).decode w)) =
      f (p, req, w) <$> ((fun result => (iE.reply (iE.decodeQuery req.1 req.2) result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith iI p.replyBound
          ((authGMW2SimWord cap p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)
            ((cert.codec p.secParam p.corrupted).decode w)))
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    congr 1
    funext y
    simp only [f, iE, WordInterface.net, Prod.map, id_eq, agmwRealNetPort.replyDecoder.decode_enc]
  have hf : ComputableInPolyTime (fun pair => f pair.1 pair.2)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encProd encBits encBits))
      (encProd encBits encBits) := by
    have _ := agmwRealNetPort.queryDecoder.computableInPolyTime
    have _ := agmwRealNetPort.replyDecoder.computableInPolyTime
    have _ := ComputableInPolyTime.encoding_comp computable_agmwClampRealR
    have _ := computable_agmwClampRealR
    unfold encHandlerCall f
    realize_ppt
  refine ⟨{
    codec := codec'
    init := cert.init
    handle := (cert.handle.map_with hf).congr fun ⟨p, req, w⟩ => by
      simp only [hmap]
      intro _ _ _
      trivial
    normalize := cert.normalize
    growth := cert.growth
    growth_poly := cert.growth_poly
    preserve := fun p req s r hr => by
      rw [hmap p req ((codec' p.secParam p.corrupted).enc s),
        OracleComp.mem_supportWith_map_iff] at hr
      rcases hr with ⟨y, hy, rfl⟩
      exact cert.preserve p req s y hy }⟩

/-! ### Clamped linear reply bound -/

private theorem length_clampMulOpt_le (c : ℕ) (o : Option MulSpec) :
    (encSilentOption encMulSpec (clampMulOpt c o)).length ≤
      8 * (encNat (6 * c + 1)).length + 12 := by
  rcases o with _ | sp
  · simp [clampMulOpt, encSilentOption]
  · simp only [clampMulOpt]
    split_ifs with h
    · simp only [MulSpec.inBounds, decide_eq_true_eq] at h
      have h1 := length_encNat_mono h.1.le
      have h2 := length_encNat_mono h.2.1.le
      have h3 := length_encNat_mono h.2.2.1.le
      have h4 := length_encNat_mono h.2.2.2.1.le
      rw [encOption_some, encMulSpec_apply]
      enc_len [encMulSpecFields, encProd_apply]
    · simp [encSilentOption]

private theorem length_clampMulStatusR_queryMul_le (c mId : ℕ)
    (req : Fin 2 → Option MulSpec) (sh : Bool) (del ab : Fin 2 → Bool) :
    (hcomMulBackPort.reply (clampMulStatusR c (.mulStatus req sh del ab))).length ≤
      32 * (hcomMulBackPort.query (.queryMul mId)).length +
        64 * (encNat (6 * c + 1)).length + 128 := by
  have h0 := length_clampMulOpt_le c (req 0)
  have h1 := length_clampMulOpt_le c (req 1)
  have hmr : (encMulReq (clampMulReq c req)).length =
      2 * (encSilentOption encMulSpec (clampMulOpt c (req 0))).length +
      (encSilentOption encMulSpec (clampMulOpt c (req 1))).length + 1 := by
    change (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)
      (clampMulOpt c (req 0), clampMulOpt c (req 1))).length = _
    rw [length_encProd]
    dsimp only
    omega
  have hb1 : (encBitString 2 del).length ≤ 4 := by simp [encBitString_apply]
  have hb2 : (encBitString 2 ab).length ≤ 4 := by simp [encBitString_apply]
  enc_len [clampMulStatusR, hcomMulBackPort, WordPort.ofDecoder, encHComMulBackR_apply,
    encHComMulBackR_toSum, encHComMulBackRPayload, encProd_apply]

private theorem length_clampAndVerified_le (c : ℕ) (sender : Fin 2) (idA idB idD : ℕ) :
    (hcomMulBackPort.reply
      (clampAndQueryR c (.hcomAnd (some (.andVerified sender idA idB idD))))).length ≤
      32 * (hcomMulBackPort.query (.hcomAnd (.queryAnd sender idD))).length +
        64 * (encNat (6 * c + 1)).length + 128 := by
  have hnone : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 128 := by decide
  dsimp only [clampAndQueryR]
  split_ifs with hlt
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    have ha := length_encNat_mono hlt.1.le
    have hb := length_encNat_mono hlt.2.le
    enc_len [hcomMulBackPort, WordPort.ofDecoder, encHComMulBackR_apply,
      encHComMulBackR_toSum, encHComMulBackRPayload, encOption_some, encHComAndOutput_apply,
      encHComAndOutput_toSum, encHComAndOutputPayload, encHComMulBackdoor_apply,
      encHComMulBackdoor_toSum, encHComMulBackdoorPayload, encHComAndBackdoor_apply,
      encHComAndBackdoor_toSum, encHComAndBackdoorPayload, encProd_apply]
  · exact le_trans hnone (Nat.le_add_left _ _)

private theorem length_reply_agmwClampHCom_le (c : ℕ) (s : HComMulWordState)
    (sender : Fin 2) (cmd : HComBackdoor) :
    (hcomMulBackPort.reply (agmwClampBackR c (.hcomAnd (.hcom ⟨sender, cmd⟩))
      (.hcomAnd (s.hcomAnd.toHComAndState.stepBackdoor (.hcom ⟨sender, cmd⟩)).1))).length ≤
      32 * (hcomMulBackPort.query (.hcomAnd (.hcom ⟨sender, cmd⟩))).length +
        64 * (encNat (6 * c + 1)).length + 128 := by
  have hab : (hcomMulBackPort.reply (.hcomAnd (some HComAndOutput.aborted))).length ≤ 128 := by
    decide
  have hnone : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 128 := by decide
  simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
    agmwClampBackR, isQueryMul, isQueryAnd, Bool.false_eq_true, ↓reduceIte]
  cases cmd with
  | queryCommit id =>
    cases hb : (s.hcomAnd.toHComAndState.hcom.bank sender).bits id <;>
      simp only [hb, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
        Option.map_some, HComOutput.toAnd]
    · split_ifs <;>
        first
        | exact le_trans hab (Nat.le_add_left _ _)
        | exact le_trans hnone (Nat.le_add_left _ _)
    · enc_len [hcomMulBackPort, WordPort.ofDecoder, encHComMulBackR_apply, encHComMulBackR_toSum,
        encHComMulBackRPayload, encOption_some, encHComAndOutput_apply, encHComAndOutput_toSum,
        encHComAndOutputPayload, encHComMulBackdoor_apply, encHComMulBackdoor_toSum,
        encHComMulBackdoorPayload, encHComAndBackdoor_apply, encHComAndBackdoor_toSum,
        encHComAndBackdoorPayload, encHCom2Backdoor_apply, encHCom2BackdoorFields,
        encHComBackdoor_apply, encHComBackdoor_toSum, encHComBackdoorPayload, encProd_apply]
  | queryOpen ids =>
    cases hop : (s.hcomAnd.toHComAndState.hcom.bank sender).opened ids with
    | none =>
      simp only [hop]
      split_ifs <;>
        first
        | exact le_trans hab (Nat.le_add_left _ _)
        | exact le_trans hnone (Nat.le_add_left _ _)
    | some v =>
      simp only [hop, Option.map_some, HComOutput.toAnd]
      enc_len [hcomMulBackPort, WordPort.ofDecoder, encHComMulBackR_apply, encHComMulBackR_toSum,
        encHComMulBackRPayload, encOption_some, encHComAndOutput_apply, encHComAndOutput_toSum,
        encHComAndOutputPayload, encHComMulBackdoor_apply, encHComMulBackdoor_toSum,
        encHComMulBackdoorPayload, encHComAndBackdoor_apply, encHComAndBackdoor_toSum,
        encHComAndBackdoorPayload, encHCom2Backdoor_apply, encHCom2BackdoorFields,
        encHComBackdoor_apply, encHComBackdoor_toSum, encHComBackdoorPayload, encProd_apply]
  | deliverCommit _ | deliverOpen _ | abort =>
    dsimp only [HComState.stepBackdoor]
    try split_ifs
    all_goals exact le_trans hnone (Nat.le_add_left _ _)

private theorem length_reply_agmwClampHComAndR_le (c : ℕ) (s : HComMulWordState)
    (bq' : HComAndBackdoor) :
    (hcomMulBackPort.reply
      (agmwClampBackR c (.hcomAnd bq') (agmwSimStepBackdoorWord (.hcomAnd bq') s).1)).length ≤
      32 * (hcomMulBackPort.query (.hcomAnd bq')).length +
        64 * (encNat (6 * c + 1)).length + 128 := by
  have hab : (hcomMulBackPort.reply (.hcomAnd (some HComAndOutput.aborted))).length ≤ 128 := by
    decide
  have hnone : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 128 := by decide
  have hst : (agmwSimStepBackdoorWord (.hcomAnd bq') s).1 =
      .hcomAnd (s.hcomAnd.toHComAndState.stepBackdoor bq').1 := by
    simpa [agmwSimStepBackdoorWord, HComMulWordState.stepBackdoorWith] using
      congrArg HComMulBackR.hcomAnd
        (congrArg Prod.fst (HComAndWordState.stepBackdoor_toHComAndState bq' s.hcomAnd))
  rw [hst]
  cases bq' with
  | hcom bq'' => exact length_reply_agmwClampHCom_le c s bq''.sender bq''.cmd
  | deliverAnd sender idD | abortAnd sender idD =>
    simp only [HComAndState.stepBackdoor, agmwClampBackR, isQueryMul, isQueryAnd,
      Bool.false_eq_true, ↓reduceIte]
    try split_ifs
    all_goals cases s.hcomAnd.toHComAndState.andSlots sender idD <;>
      exact le_trans hnone (Nat.le_add_left _ _)
  | queryAnd sender idD =>
    simp only [HComAndState.stepBackdoor, agmwClampBackR, isQueryMul, isQueryAnd,
      Bool.false_eq_true, ↓reduceIte]
    rcases s.hcomAnd.toHComAndState.andSlots sender idD with _ | ⟨idA, idB⟩ | ⟨idA, idB⟩ | _
    · split_ifs <;>
        first
        | exact le_trans hab (Nat.le_add_left _ _)
        | exact le_trans hnone (Nat.le_add_left _ _)
    · exact length_clampAndVerified_le c sender idA idB idD
    · exact length_clampAndVerified_le c sender idA idB idD
    · exact le_trans hab (Nat.le_add_left _ _)

private theorem length_reply_agmwClampBackR_le (c : ℕ) (s : HComMulWordState)
    (bq : HComMulBackdoor) :
    (hcomMulBackPort.reply (agmwClampBackR c bq (agmwSimStepBackdoorWord bq s).1)).length ≤
      32 * (hcomMulBackPort.query bq).length + 64 * (encNat (6 * c + 1)).length + 128 := by
  cases bq with
  | computeMul _ _ | commitMulOut _ _ | deliverMul _ _ | abortMul _ _ =>
    exact le_trans (by decide : (hcomMulBackPort.reply HComMulBackR.ack).length ≤ 128) (by omega)
  | queryMul mId =>
    simp only [agmwSimStepBackdoorWord, HComMulWordState.stepBackdoorWith, agmwClampBackR,
      isQueryMul, ↓reduceIte]
    split_ifs <;> exact length_clampMulStatusR_queryMul_le c mId _ _ _ _
  | hcomAnd bq' => exact length_reply_agmwClampHComAndR_le c s bq'

private theorem agmwClampedSimWord_reply_le (cap : ℕ → ℕ) (b κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWRealQ) (s : AGMWSimWordState) {y : AGMWRealR × AGMWSimWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort 2)) b
      (((agmwClampedSimWord cap κ C).handle q).run s))) :
    (agmwRealNetPort.reply y.1).length ≤
      32 * (agmwRealNetPort.query q).length + 64 * (encNat (6 * cap κ + 1)).length + 140 := by
  have hinl : (agmwRealNetPort.reply (.inl none)).length ≤ 140 := by decide
  have hack : (agmwRealNetPort.reply (.inr (.inl AGMWNetR.ack))).length ≤ 140 := by decide
  have hnoneSub : (agmwRealNetPort.reply (.inr (.inr (.inl none)))).length ≤ 140 := by decide
  rcases q with ⟨_, _⟩ | nq | ⟨i, x⟩ | bq
  · simp only [agmwClampedSimWord, authGMW2SimWord, StateT.run, ProbOracleComp.lowerWith_pure,
      map_pure] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact hinl.trans (by omega)
  · simp only [agmwClampedSimWord, authGMW2SimWord, StateT.run, ProbOracleComp.lowerWith_map,
      Functor.map_map] at hy
    supp_cases hy with ⟨_, _, rfl⟩
    exact hack.trans (by omega)
  · simp only [agmwClampedSimWord, authGMW2SimWord, StateT.run, ProbOracleComp.lowerWith_pure,
      map_pure] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    simp only [Prod.map, routedPure_inl, agmwClampRealR, agmwRealQueryBack?, agmwRealReplyBack?]
    split_ifs
    · have h := HComMulWordState.length_reply_stepInput_le i x s.hm
      enc_len [agmwRealNetPort, agmwCompNetPort, WordPort.sum, hcomMulIdealNetPort]
    · exact hnoneSub.trans (by omega)
  · simp only [agmwClampedSimWord, authGMW2SimWord, StateT.run, ProbOracleComp.lowerWith_pure,
      map_pure] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    simp only [Prod.map, routedPure_inr, agmwClampRealR, agmwRealQueryBack?, agmwRealReplyBack?]
    have h := length_reply_agmwClampBackR_le (cap κ) s.hm bq
    enc_len [agmwRealNetPort, agmwCompNetPort, WordPort.sum, hcomMulIdealNetPort]

private theorem polyBounded_clampedOffset {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PolyBounded (fun κ : ℕ => (encUnary κ).length)
      (fun κ => 64 * (encNat (6 * cap κ + 1)).length + 140) := by
  obtain ⟨bound, hpb, hbd⟩ := hcap.polyBounded_length
  obtain ⟨c, d, hcd⟩ := (PolyBounded.of_polynomiallyBounded _ hpb).exists_le
  refine PolyBounded.of_forall_le (64 * c + 500) d fun κ => ?_
  have h1 := (length_encNat_add_le (6 * cap κ) 1).trans
    (Nat.add_le_add_right (length_encNat_mul_le 6 (cap κ)) 1)
  have h6 : (encNat 6).length ≤ 3 := by decide
  have hk := (hbd κ).trans (hcd κ)
  have hpow : 1 ≤ ((encUnary κ).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

/-! ### `κ`-dependent linear-reply composition (`AdversaryRequestCostBounded` only) -/

private theorem runFrom_cost_kappa_preserve {n : ℕ} {ιI ιJ ιE : Type}
    {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    {cG dG cR : ℕ} {dR : ℕ → ℕ}
    (hG : ∀ x : PPTParam n × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam n) encBits x).length + 1) ^ dG)
    (hreply : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ cR * (iJ.request q).length + dR p.secParam)
    (p : PPTParam n) (req : iE.Channel × List Bool)
    (st : (A p.secParam p.corrupted).State × (D p.secParam p.corrupted).State) {B₀ : ℕ}
    (hsends : OracleComp.IsCostBounded iJ.requestCost
      (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run st.1) B₀)
    (r : List Bool × List Bool)
    (hr : r ∈ OracleComp.support
      (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE (a.codec.comp d.codec) p req
        ((a.codec.comp d.codec p.secParam p.corrupted).enc st))) :
    let L := cR * B₀ + dR p.secParam
    let G := cG * (2 * (encPPTParam n p).length + B₀ + 2) ^ dG
    r.2.length ≤ ((a.codec.comp d.codec p.secParam p.corrupted).enc st).length +
      2 * a.growth (p.withCap L) req.2 + G * B₀ := by
  intro L G
  set qE := iE.decodeQuery req.1 req.2
  let st' : ((fun κ C => (A κ C).comp (D κ C)) p.secParam p.corrupted).State := st
  have hdec : (a.codec.comp d.codec p.secParam p.corrupted).decode
      ((a.codec.comp d.codec p.secParam p.corrupted).enc st') = st' :=
    (a.codec.comp d.codec p.secParam p.corrupted).decode_enc st'
  have hr' : r ∈ OracleComp.support (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE
      (a.codec.comp d.codec) p req ((a.codec.comp d.codec p.secParam p.corrupted).enc st')) := hr
  dsimp only [wordHandle, Machine.comp, StateT.run] at hr'
  dsimp only [Machine.comp] at hdec
  rw [hdec, ProbOracleComp.lowerWith_map, Functor.map_map] at hr'
  supp_cases hr' with ⟨⟨⟨repA, sA'⟩, sD'⟩, hrun, rfl⟩
  have hstep : ∀ q s (y : J q × (D p.secParam p.corrupted).State),
      ((d.codec p.secParam p.corrupted).enc s).length ≤
        ((d.codec p.secParam p.corrupted).enc st.2).length + G * B₀ →
      (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧
        ((d.codec p.secParam p.corrupted).enc y.2).length ≤
          ((d.codec p.secParam p.corrupted).enc s).length + G := by
    intro q s y _ hq hy
    refine ⟨(hreply p q s y hy).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left cR (Nat.le_trans (Nat.le_succ _) hq)) _), ?_⟩
    have hwd : (iJ.reply q y.1, (d.codec p.secParam p.corrupted).enc y.2) ∈
        OracleComp.support (wordHandle D iI iJ d.codec p (iJ.channel q, iJ.request q)
          ((d.codec p.secParam p.corrupted).enc s)) := by
      rw [wordHandle, iJ.decodeQuery_request, (d.codec p.secParam p.corrupted).decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩
    have hpr := d.preserve p (iJ.channel q, iJ.request q) s _ hwd
    have hpow : (encProd (encPPTParam n) encBits (p, iJ.request q)).length + 1 ≤
        2 * (encPPTParam n p).length + B₀ + 2 := by
      enc_len [encProd_apply]
    exact hpr.trans (Nat.add_le_add_left ((hG (p, iJ.request q)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow dG))) _)
  have hrb := Machine.runFrom_cost_bounds (fun s => ((d.codec p.secParam p.corrupted).enc s).length)
    hstep (((A p.secParam p.corrupted).handle qE).run st.1) le_rfl hsends st.2 le_rfl
    ((repA, sA'), sD') hrun
  have haW : (iE.reply qE repA, (a.codec p.secParam p.corrupted).enc sA') ∈
      OracleComp.support (wordHandle A iJ iE a.codec (p.withCap L) req
        ((a.codec p.secParam p.corrupted).enc st.1)) := by
    rw [wordHandle, (a.codec p.secParam p.corrupted).decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨(repA, sA'), hrb.1, rfl⟩
  have hpa : ((a.codec p.secParam p.corrupted).enc sA').length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length + a.growth (p.withCap L) req.2 :=
    a.preserve (p.withCap L) req st.1 _ haW
  have hp2 : ((d.codec p.secParam p.corrupted).enc sD').length ≤
      ((d.codec p.secParam p.corrupted).enc st.2).length + G * B₀ := hrb.2
  change (encProd (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc (sA', sD')).length ≤
    (encProd (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc st).length +
      2 * a.growth (p.withCap L) req.2 + G * B₀
  enc_len [encProd_apply]

private theorem isPPT_compSim_of_linearReply_kappa
    {n : ℕ} {BackQ BackR NetQ NetR AdvQ AdvR : Type}
    {back : WordPort BackQ BackR} {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {S : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hAcost : AdversaryRequestCostBounded net control A)
    (hA : A.IsPPT net control) (hS : S.IsPPT back net)
    (cR : ℕ) (dR : ℕ → ℕ)
    (hdR : PolyBounded (fun κ : ℕ => (encUnary κ).length) dR)
    (hreply : ∀ (p : PPTParam n) (q : NetQ) (s : (S p.secParam p.corrupted).State)
      (y : NetR × (S p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net back) p.replyBound
        (((S p.secParam p.corrupted).handle q).run s)) →
      (net.reply y.1).length ≤ cR * (net.query q).length + dR p.secParam) :
    (compSim S A).IsPPT back control := by
  rcases hA, hS with ⟨⟨a⟩, ⟨d⟩⟩
  obtain ⟨budget, hbudget, hsends⟩ := hAcost
  obtain ⟨cB, dB, hBmaj⟩ := hbudget.exists_le
  obtain ⟨cG, dG, hGmaj⟩ := d.growth_poly.exists_le
  obtain ⟨cK, dK, hKmaj⟩ := hdR.exists_le
  obtain ⟨B, hBpt, hB⟩ : ∃ B : PPTParam n × List Bool → ℕ,
      ComputableInPolyTime B (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ x, budget x.1 x.2 + 1 ≤ B x :=
    ⟨fun x => cB * ((encProd (encPPTParam n) encBits x).length + 1) ^ dB + 1, by polytime,
      fun x => Nat.add_le_add_right (hBmaj x) 1⟩
  obtain ⟨K, hKpt, hK⟩ : ∃ K : ℕ → ℕ,
      ComputableInPolyTime K encUnary encUnary ∧ ∀ κ, dR κ ≤ K κ :=
    ⟨fun κ => cK * ((encUnary κ).length + 1) ^ dK, by polytime, hKmaj⟩
  obtain ⟨L, hLpt, hL⟩ : ∃ L : PPTParam n × List Bool → ℕ,
      ComputableInPolyTime L (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ x, L x = cR * B x + K x.1.secParam :=
    ⟨fun x => cR * B x + K x.1.secParam, by realize_ppt, fun _ => rfl⟩
  have hinner : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1.withCap (L x), x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
    realize_ppt [PPTParam.withCap]
  have haG := a.growth_poly.comp hinner.polyBounded_length
  have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  have hBpb := hBpt.polyBounded
  have hcap : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => L (x.1, x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) encUnary :=
    hLpt.comp (g := fun x : PPTParam n × (Unit × List Bool) × List Bool => (x.1, x.2.1.2))
      (by realize_ppt [encHandlerCall])
  refine ⟨PPTCertificate.compOfReachable a d (fun x => L (x.1, x.2.1.2)) hcap ?_
    (fun p w => 2 * a.growth (p.withCap (L (p, w))) w +
      cG * (2 * (encPPTParam n p).length + B (p, w) + 2) ^ dG * B (p, w))
    (by growth_poly [haG, hpL, hBpb]) fun p req st r hr => ?_⟩
  · intro ⟨p, req, stateWord⟩ σ o t
    refine repliesFitOn_of_cost (fun q s y hq hy => ?_) o _
      ((hsends p req.2 _).mono ((Nat.le_succ _).trans (hB (p, req.2)))) _ t
    change (net.query q).length + 1 ≤ B (p, req.2) at hq
    exact (hreply p q s y hy).trans (by
      rw [hL (p, req.2)]
      exact Nat.add_le_add (Nat.mul_le_mul_left cR (Nat.le_trans (Nat.le_succ _) hq))
        (hK p.secParam))
  · exact (runFrom_cost_kappa_preserve a d hGmaj (fun p' q s y hy =>
        (hreply p' q s y hy).trans (Nat.add_le_add_left (hK p'.secParam) _)) p req st
        ((hsends p req.2 st.1).mono ((Nat.le_succ _).trans (hB (p, req.2)))) r hr).trans_eq
      (by rw [hL (p, req.2), Nat.add_assoc])

/-! ### Reachable slot-bounds invariant and exact execution equivalence -/

private structure AGMWSimWordSlotsInBounds (c : ℕ) (C : Finset (Fin 2))
    (sS : AGMWSimWordState) : Prop where
  cap_eq : sS.hm.toHComMulState.cap = 6 * c + 1
  bank_cap : ∀ j : Fin 2, (sS.hm.toHComMulState.hcomAnd.hcom.bank j).cap = 6 * c + 1
  wf : sS.hm.WF
  bank_bits : ∀ j : Fin 2, ∀ id b,
    (sS.hm.toHComMulState.hcomAnd.hcom.bank j).bits id = some b → id < 6 * c + 1
  andSlots_bounds : ∀ sender : Fin 2, ∀ idD : ℕ,
    match sS.hm.toHComMulState.hcomAnd.andSlots sender idD with
    | .pending a b | .verified a b => a < 6 * c + 1 ∧ b < 6 * c + 1
    | _ => True
  req_bounds : ∀ mId : ℕ, ∀ j : Fin 2, ∀ sp : MulSpec,
    (sS.hm.toHComMulState.mulSlots mId).req j = some sp → sp.inBounds (6 * c + 1) = true
  ready_lt : ∀ i : Fin 2, i ∉ C → ∀ w ∈ (sS.parties.partyList i).ready, w < c

private theorem simInv_init (c : ℕ) (C : Finset (Fin 2)) :
    AGMWSimWordSlotsInBounds c C (AGMWSimWordState.init c C) where
  cap_eq := by
    dsimp only [AGMWSimWordState.init]
    rw [HComMulWordState.toHComMulState_init]
    rfl
  bank_cap j := by
    dsimp only [AGMWSimWordState.init]
    rw [HComMulWordState.toHComMulState_init]
    rfl
  wf := HComMulWordState.wf_init (6 * c + 1) C
  bank_bits j id b hb := by
    dsimp only [AGMWSimWordState.init] at hb
    rw [HComMulWordState.toHComMulState_init] at hb
    cases hb
  andSlots_bounds sender idD := by
    dsimp only [AGMWSimWordState.init]
    rw [HComMulWordState.toHComMulState_init]
    trivial
  req_bounds mId j sp hsp := by
    dsimp only [AGMWSimWordState.init] at hsp
    rw [HComMulWordState.toHComMulState_init] at hsp
    cases hsp
  ready_lt i _ _ h := by fin_cases i <;> cases h

private theorem simInv_of_eq {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) {hm' : HComMulWordState} (hwf : hm'.WF)
    (heq : hm'.toHComMulState = sS.hm.toHComMulState) :
    AGMWSimWordSlotsInBounds c C { sS with hm := hm' } where
  cap_eq := heq ▸ hinv.cap_eq
  bank_cap j := heq ▸ hinv.bank_cap j
  wf := hwf
  bank_bits j id b hb := hinv.bank_bits j id b (heq ▸ hb)
  andSlots_bounds sender idD := heq ▸ hinv.andSlots_bounds sender idD
  req_bounds mId j sp hsp := hinv.req_bounds mId j sp (heq ▸ hsp)
  ready_lt := hinv.ready_lt

private theorem hcomAnd_stepInput_queryAnd_snd (s : HComAndState) (i : Fin 2) (a b d : ℕ) :
    (s.stepInput i (.queryAnd a b d)).2 = s := by
  dsimp only [HComAndState.stepInput]
  split_ifs <;> cases s.andSlots (1 - i) d with
    | verified _ _ =>
      dsimp only
      split_ifs <;> rfl
    | _ => rfl

private theorem hbank_of_stepHComAnd {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (i j : Fin 2) (ax : HComAndInput) :
    ((sS.hm.toHComMulState.stepHComAnd i ax).2.hcomAnd.hcom.bank j).cap = 6 * c + 1 := by
  dsimp only [HComMulState.stepHComAnd]
  cases ax with
  | commit _ _ | openLin _ =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> fin_cases i <;> fin_cases j <;> exact hinv.bank_cap _
  | proveAnd _ _ _ =>
    dsimp only [HComAndState.stepInput]
    split_ifs <;> exact hinv.bank_cap j
  | queryAnd a b d =>
    rw [hcomAnd_stepInput_queryAnd_snd]
    exact hinv.bank_cap j
  | queryCommit _ | queryOpen _ => exact hinv.bank_cap j

private theorem simInv_of_hcomAndState_stepInput {c : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimWordState} (hinv : AGMWSimWordSlotsInBounds c C sS) {hm' : HComMulWordState}
    (hwf : hm'.WF) (i : Fin 2) (ax : HComAndInput)
    (heq : hm'.toHComMulState = (sS.hm.toHComMulState.stepHComAnd i ax).2) :
    AGMWSimWordSlotsInBounds c C { sS with hm := hm' } := by
  have hbank : ∀ j : Fin 2, (hm'.toHComMulState.hcomAnd.hcom.bank j).cap = 6 * c + 1 := fun j =>
    heq ▸ hbank_of_stepHComAnd hinv i j ax
  refine
    { cap_eq := hbank 0, bank_cap := hbank, wf := hwf
      bank_bits := fun j id b hb => ?_, andSlots_bounds := fun sender idD => ?_
      req_bounds := fun mId j sp hsp => by
        rw [heq] at hsp
        exact hinv.req_bounds mId j sp hsp
      ready_lt := hinv.ready_lt }
  · rw [heq] at hb
    dsimp only [HComMulState.stepHComAnd] at hb
    cases ax with
    | commit k _ =>
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender] at hb
      split_ifs at hb with hlt
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        fin_cases i <;> fin_cases j <;> simp only [Function.update_apply, ↓reduceIte] at hb
        all_goals try (by_cases hid : id = k <;> simp only [hid, ↓reduceIte] at hb)
        all_goals first | exact hid ▸ (hinv.bank_cap _ ▸ hlt.1) | exact hinv.bank_bits _ id b hb
      · fin_cases i <;> fin_cases j <;> exact hinv.bank_bits _ id b hb
    | openLin _ =>
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender] at hb
      split_ifs at hb <;> fin_cases i <;> fin_cases j <;> exact hinv.bank_bits _ id b hb
    | proveAnd _ _ _ =>
      dsimp only [HComAndState.stepInput] at hb
      split_ifs at hb <;> exact hinv.bank_bits j id b hb
    | queryAnd _ _ _ =>
      rw [hcomAnd_stepInput_queryAnd_snd] at hb
      exact hinv.bank_bits j id b hb
    | queryCommit _ | queryOpen _ => exact hinv.bank_bits j id b hb
  · rw [heq]
    dsimp only [HComMulState.stepHComAnd]
    cases ax with
    | proveAnd idA idB idD₀ =>
      dsimp only [HComAndState.stepInput]
      split_ifs with hok
      · simp only [Bool.and_eq_true] at hok
        obtain ⟨_, _, ha, hb, _⟩ := exists_bits_of_bitsAndHolds hok.2
        by_cases hs : sender = i <;> simp only [HComAndState.setAnd, Function.update_apply, hs,
          ↓reduceIte] <;> try split_ifs
        all_goals first
          | exact ⟨hinv.bank_bits _ idA _ ha, hinv.bank_bits _ idB _ hb⟩
          | exact hs ▸ hinv.andSlots_bounds sender idD
          | exact hinv.andSlots_bounds sender idD
      · exact hinv.andSlots_bounds sender idD
    | queryAnd a b d =>
      rw [hcomAnd_stepInput_queryAnd_snd]
      exact hinv.andSlots_bounds sender idD
    | _ => exact hinv.andSlots_bounds sender idD

private theorem simInv_stepInput {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (i : Fin 2) (x : HComMulInput) :
    AGMWSimWordSlotsInBounds c C { sS with hm := (sS.hm.stepInput i x).2 } := by
  have hwf := HComMulWordState.wf_stepInput sS.hm hinv.wf i x
  have hst := congrArg Prod.snd (HComMulWordState.stepInput_toHComMulState i x sS.hm)
  dsimp only at hst
  cases x with
  | commit id b => exact simInv_of_hcomAndState_stepInput hinv hwf i (.commit id b) hst
  | openLin ids => exact simInv_of_hcomAndState_stepInput hinv hwf i (.openLin ids) hst
  | proveAnd a b d => exact simInv_of_hcomAndState_stepInput hinv hwf i (.proveAnd a b d) hst
  | queryCommit id =>
    rw [HComMulState.stepInput] at hst
    split_ifs at hst
    · exact simInv_of_hcomAndState_stepInput hinv hwf i (.queryCommit id) hst
    · exact simInv_of_eq hinv hwf hst
  | queryOpen ids =>
    rw [HComMulState.stepInput] at hst
    split_ifs at hst
    · exact simInv_of_hcomAndState_stepInput hinv hwf i (.queryOpen ids) hst
    · exact simInv_of_eq hinv hwf hst
  | queryAnd a b d =>
    rw [HComMulState.stepInput] at hst
    split_ifs at hst
    · exact simInv_of_hcomAndState_stepInput hinv hwf i (.queryAnd a b d) hst
    · exact simInv_of_eq hinv hwf hst
  | queryMul mId =>
    rw [HComMulState.stepInput] at hst
    have hsame : (sS.hm.stepInput i (.queryMul mId)).2.toHComMulState = sS.hm.toHComMulState := by
      rw [hst]
      dsimp only
      split_ifs <;> cases (sS.hm.toHComMulState.mulSlots mId).shares <;> rfl
    exact simInv_of_eq hinv hwf hsame
  | reqMul mId sp =>
    rw [HComMulState.stepInput] at hst
    dsimp only at hst
    split_ifs at hst with hok
    · simp only [Bool.and_eq_true] at hok
      have hin : sp.inBounds (6 * c + 1) = true := hinv.cap_eq ▸ hok.1.2
      refine
        { cap_eq := hst ▸ hinv.cap_eq
          bank_cap := fun j => hst ▸ hinv.bank_cap j
          wf := hwf
          bank_bits := fun j k b hb => by
            rw [hst] at hb
            exact hinv.bank_bits j k b hb
          andSlots_bounds := fun s d => hst ▸ hinv.andSlots_bounds s d
          req_bounds := fun m j sp' hsp => ?_
          ready_lt := hinv.ready_lt }
      rw [hst] at hsp
      by_cases hm : m = mId
      · subst hm
        simp only [HComMulState.setMul, Function.update_self] at hsp
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Option.some.injEq] at hsp
          exact hsp ▸ hin
        · simp only [Function.update_of_ne hj] at hsp
          exact hinv.req_bounds m j sp' hsp
      · simp only [HComMulState.setMul, Function.update_of_ne hm] at hsp
        exact hinv.req_bounds m j sp' hsp
    · exact simInv_of_eq hinv hwf hst

private theorem simInv_setMul_meta {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) {hm' : HComMulWordState} (hwf : hm'.WF)
    {mId : ℕ} {slot : MulSlot} (hreq : slot.req = (sS.hm.toHComMulState.mulSlots mId).req)
    (hst : hm'.toHComMulState = sS.hm.toHComMulState.setMul mId slot) :
    AGMWSimWordSlotsInBounds c C { sS with hm := hm' } where
  cap_eq := hst ▸ hinv.cap_eq
  bank_cap j := hst ▸ hinv.bank_cap j
  wf := hwf
  bank_bits j id b hb := by
    rw [hst] at hb
    exact hinv.bank_bits j id b hb
  andSlots_bounds sender idD := hst ▸ hinv.andSlots_bounds sender idD
  req_bounds m j sp hsp := by
    rw [hst] at hsp
    by_cases hm : m = mId
    · subst hm
      simp only [HComMulState.setMul, Function.update_self, hreq] at hsp
      exact hinv.req_bounds m j sp hsp
    · simp only [HComMulState.setMul, Function.update_of_ne hm] at hsp
      exact hinv.req_bounds m j sp hsp
  ready_lt := hinv.ready_lt

private theorem pmf_pure_snd_eq {α β : Type} {a b : α × β} (h : PMF.pure a = PMF.pure b) :
    a.2 = b.2 :=
  congrArg Prod.snd ((PMF.mem_support_pure_iff b a).mp (h ▸ (PMF.mem_support_pure_iff a a).mpr rfl))

private theorem pmf_pure_map_snd_eq {α β γ : Type} {f : β → γ} {a : α × β} {b₁ : α} {b₂ : γ}
    (h : PMF.pure (Prod.map id f a) = PMF.pure (b₁, b₂)) : f a.2 = b₂ :=
  pmf_pure_snd_eq h

private theorem hcomAnd_stepBackdoor_queryAnd_snd (s : HComAndState) (snd : Fin 2) (d : ℕ) :
    (s.stepBackdoor (.queryAnd snd d)).2 = s := by
  dsimp only [HComAndState.stepBackdoor]
  cases s.andSlots snd d <;> rfl

private theorem hcomAnd_stepBackdoor_and_hcom (s : HComAndState) (bq : HComAndBackdoor)
    (h : match bq with | .hcom _ => False | _ => True) :
    (s.stepBackdoor bq).2.hcom = s.hcom := by
  cases bq with
  | hcom _ => exact False.elim h
  | queryAnd snd d => rw [hcomAnd_stepBackdoor_queryAnd_snd]
  | deliverAnd snd d =>
    dsimp only [HComAndState.stepBackdoor]
    split_ifs
    · cases s.andSlots snd d <;> rfl
    · rfl
  | abortAnd snd d =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots snd d <;> rfl

private theorem hbank_of_hcomAndBackdoor {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (j : Fin 2) (bq' : HComAndBackdoor) :
    ((HComAndState.stepBackdoor bq' sS.hm.toHComMulState.hcomAnd).2.hcom.bank j).cap =
      6 * c + 1 := by
  cases bq' with
  | hcom bq'' =>
    rcases bq'' with ⟨sender, cmd⟩
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
    cases cmd <;> fin_cases sender <;> fin_cases j <;>
      simp only [Function.update_apply, ↓reduceIte] <;> try split_ifs
    all_goals exact hinv.bank_cap _
  | queryAnd _ _ | deliverAnd _ _ | abortAnd _ _ =>
    rw [hcomAnd_stepBackdoor_and_hcom _ _ trivial]
    exact hinv.bank_cap j

private theorem simInv_setAnd_bounds {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (sender s : Fin 2) (idD d : ℕ) (v : AndSlotState)
    (hv : match v with
      | .pending a b | .verified a b => a < 6 * c + 1 ∧ b < 6 * c + 1
      | _ => True) :
    match (sS.hm.toHComMulState.hcomAnd.setAnd s d v).andSlots sender idD with
    | .pending a b | .verified a b => a < 6 * c + 1 ∧ b < 6 * c + 1
    | _ => True := by
  by_cases hs : sender = s
  · subst hs
    by_cases hd : idD = d
    · subst hd
      simpa [HComAndState.setAnd] using hv
    · simpa [HComAndState.setAnd, hd] using hinv.andSlots_bounds sender idD
  · simpa [HComAndState.setAnd, hs] using hinv.andSlots_bounds sender idD

private theorem simInv_hcomAndBackdoor {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (bq' : HComAndBackdoor) :
    AGMWSimWordSlotsInBounds c C
      { sS with hm := (agmwSimStepBackdoorWord (.hcomAnd bq') sS.hm).2 } := by
  have hwf := HComMulWordState.wf_stepBackdoorWith sS.hm hinv.wf false (.hcomAnd bq')
  have hev := HComMulWordState.eval_stepBackdoor_toHComMulState (.hcomAnd bq') sS.hm hinv.wf
  simp only [HComMulWordState.stepBackdoor, HComMulState.stepBackdoor, ProbComp.eval_pure,
    PMF.pure_map] at hev
  have heq : (agmwSimStepBackdoorWord (.hcomAnd bq') sS.hm).2.toHComMulState =
      { corrupt := sS.hm.toHComMulState.corrupt
        hcomAnd := (HComAndState.stepBackdoor bq' sS.hm.toHComMulState.hcomAnd).2
        mulSlots := sS.hm.toHComMulState.mulSlots } :=
    pmf_pure_snd_eq hev
  have hbank : ∀ j : Fin 2,
      ((agmwSimStepBackdoorWord (.hcomAnd bq') sS.hm).2.toHComMulState.hcomAnd.hcom.bank j).cap =
        6 * c + 1 := fun j =>
    (congrArg (fun x => (x.hcomAnd.hcom.bank j).cap) heq).trans
      (hbank_of_hcomAndBackdoor hinv j bq')
  refine
    { cap_eq := hbank 0, bank_cap := hbank, wf := hwf
      bank_bits := fun j id b hb => ?_, andSlots_bounds := fun sender idD => ?_
      req_bounds := fun mId j sp hsp => by
        rw [heq] at hsp
        exact hinv.req_bounds mId j sp hsp
      ready_lt := hinv.ready_lt }
  · rw [heq] at hb
    cases bq' with
    | hcom bq'' =>
      rcases bq'' with ⟨sender, cmd⟩
      dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor] at hb
      cases cmd <;> fin_cases sender <;> fin_cases j <;>
        simp only [Function.update_apply, ↓reduceIte] at hb <;> try split_ifs at hb
      all_goals exact hinv.bank_bits _ id b hb
    | queryAnd _ _ | deliverAnd _ _ | abortAnd _ _ =>
      rw [hcomAnd_stepBackdoor_and_hcom _ _ trivial] at hb
      exact hinv.bank_bits j id b hb
  · rw [heq]
    cases bq' with
    | hcom _ => exact hinv.andSlots_bounds sender idD
    | queryAnd _ _ =>
      rw [hcomAnd_stepBackdoor_queryAnd_snd]
      exact hinv.andSlots_bounds sender idD
    | deliverAnd s d =>
      dsimp only [HComAndState.stepBackdoor]
      split_ifs <;> try exact hinv.andSlots_bounds sender idD
      cases h : sS.hm.toHComMulState.hcomAnd.andSlots s d with
      | pending a b =>
        have hab := hinv.andSlots_bounds s d
        rw [h] at hab
        exact simInv_setAnd_bounds hinv sender s idD d (.verified a b) hab
      | _ => exact hinv.andSlots_bounds sender idD
    | abortAnd s d =>
      dsimp only [HComAndState.stepBackdoor]
      cases sS.hm.toHComMulState.hcomAnd.andSlots s d with
      | verified _ _ => exact hinv.andSlots_bounds sender idD
      | _ => exact simInv_setAnd_bounds hinv sender s idD d .aborted trivial

private theorem simInv_commitMulOut_step {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) {hm' : HComMulWordState} (hwf : hm'.WF)
    {mId : ℕ} {i : Fin 2} {sp : MulSpec} {slot' : MulSlot} {b : Bool}
    (hreq : (sS.hm.toHComMulState.mulSlots mId).req 0 = some sp)
    (hslot : slot'.req = (sS.hm.toHComMulState.mulSlots mId).req)
    (heq : hm'.toHComMulState =
      (sS.hm.toHComMulState.setMul mId slot').setBankBit i (if i = 0 then sp.idU else sp.idV) b) :
    AGMWSimWordSlotsInBounds c C { sS with hm := hm' } := by
  have hsp : sp.inBounds (6 * c + 1) = true := hinv.req_bounds mId 0 sp hreq
  have hhu : sp.idU < 6 * c + 1 := by
    simp only [MulSpec.inBounds, decide_eq_true_eq] at hsp
    omega
  have hv : sp.idV < 6 * c + 1 := by
    simp only [MulSpec.inBounds, decide_eq_true_eq] at hsp
    omega
  have hbank : ∀ j : Fin 2, (hm'.toHComMulState.hcomAnd.hcom.bank j).cap = 6 * c + 1 := fun j => by
    rw [heq]
    fin_cases i <;> fin_cases j <;>
      simp only [HComMulState.setBankBit, HComMulState.setMul, Function.update_apply,
        ↓reduceIte] <;>
      exact hinv.bank_cap _
  refine
    { cap_eq := hbank 0, bank_cap := hbank, wf := hwf
      bank_bits := fun j id v hb => ?_
      andSlots_bounds := fun s d => heq ▸ hinv.andSlots_bounds s d
      req_bounds := fun m j sp' hsp' => ?_, ready_lt := hinv.ready_lt }
  · rw [heq] at hb
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [HComMulState.setBankBit, HComMulState.setMul, Function.update_apply,
        eq_false (by decide : (1 : Fin 2) ≠ 0), eq_false (by decide : (0 : Fin 2) ≠ 1),
        ↓reduceIte] at hb <;>
      (try split_ifs at hb with hid)
    all_goals first | exact hid ▸ hhu | exact hid ▸ hv | exact hinv.bank_bits _ id v hb
  · rw [heq] at hsp'
    by_cases hm : m = mId
    · subst hm
      simp only [HComMulState.setBankBit, HComMulState.setMul, Function.update_self, hslot] at hsp'
      exact hinv.req_bounds m j sp' hsp'
    · simp only [HComMulState.setBankBit, HComMulState.setMul, Function.update_of_ne hm] at hsp'
      exact hinv.req_bounds m j sp' hsp'

private theorem simInv_computeMul_step {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (mId : ℕ) (cs : Bool) :
    AGMWSimWordSlotsInBounds c C
      { sS with hm := (agmwSimStepBackdoorWord (.computeMul mId cs) sS.hm).2 } := by
  have hadd : ∀ (uv : Bool × Bool), AGMWSimWordSlotsInBounds c C
      { sS with hm := sS.hm.addShares mId uv } := fun uv => by
    refine simInv_setMul_meta hinv (by
      dsimp only [HComMulWordState.addShares]
      exact hinv.wf) ?_ (HComMulWordState.toHComMulState_addShares sS.hm mId uv)
    rfl
  dsimp only [agmwSimStepBackdoorWord, agmwSimComputeMulWord]
  split_ifs
  all_goals try exact hinv
  all_goals rcases sS.hm.req0.lookup mId with _ | sp0 <;>
    rcases sS.hm.req1.lookup mId with _ | sp1 <;> dsimp only
  all_goals try exact hinv
  all_goals split_ifs <;> try exact hinv
  all_goals rcases sS.hm.hcomAnd.hcom.bank0.bits.lookup sp0.idA with _ | a <;>
    rcases sS.hm.hcomAnd.hcom.bank1.bits.lookup sp0.idB with _ | b <;>
    first | exact hinv | exact hadd _

private theorem simInv_stepBackdoor {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (bq : HComMulBackdoor) :
    AGMWSimWordSlotsInBounds c C
      { sS with hm := (agmwSimStepBackdoorWord bq sS.hm).2 } := by
  cases bq with
  | computeMul mId cs => exact simInv_computeMul_step hinv mId cs
  | hcomAnd bq' => exact simInv_hcomAndBackdoor hinv bq'
  | queryMul mId =>
    have hwf := HComMulWordState.wf_stepBackdoorWith sS.hm hinv.wf false (.queryMul mId)
    have hev := HComMulWordState.eval_stepBackdoor_toHComMulState (.queryMul mId) sS.hm hinv.wf
    simp only [HComMulWordState.stepBackdoor, HComMulState.stepBackdoor, ProbComp.eval_pure,
      PMF.pure_map] at hev
    split_ifs at hev <;> simp only [ProbComp.eval_pure] at hev <;>
      exact simInv_of_eq hinv hwf (pmf_pure_map_snd_eq hev)
  | deliverMul mId i =>
    have hwf := HComMulWordState.wf_stepBackdoorWith sS.hm hinv.wf false (.deliverMul mId i)
    have hev := HComMulWordState.eval_stepBackdoor_toHComMulState (.deliverMul mId i) sS.hm hinv.wf
    simp only [HComMulWordState.stepBackdoor, HComMulState.stepBackdoor, ProbComp.eval_pure,
      PMF.pure_map] at hev
    dsimp only [agmwSimStepBackdoorWord]
    split_ifs at hev
    · rcases hreq : (sS.hm.toHComMulState.mulSlots mId).req 0 with _ | sp <;>
        rcases hsh : (sS.hm.toHComMulState.mulSlots mId).shares with _ | ⟨u, v⟩ <;>
        simp only [hreq, hsh, ProbComp.eval_pure] at hev <;>
        try (split_ifs at hev <;> simp only [ProbComp.eval_pure] at hev)
      all_goals first
        | exact simInv_of_eq hinv hwf (pmf_pure_map_snd_eq hev)
        | (refine simInv_setMul_meta hinv hwf ?_ (pmf_pure_map_snd_eq hev)
           rfl)
    all_goals simp only [ProbComp.eval_pure] at hev
    all_goals exact simInv_of_eq hinv hwf (pmf_pure_map_snd_eq hev)
  | abortMul mId i =>
    have hwf := HComMulWordState.wf_stepBackdoorWith sS.hm hinv.wf false (.abortMul mId i)
    have hev := HComMulWordState.eval_stepBackdoor_toHComMulState (.abortMul mId i) sS.hm hinv.wf
    simp only [HComMulWordState.stepBackdoor, HComMulState.stepBackdoor, HComMulState.abortMulSlot,
      ProbComp.eval_pure, PMF.pure_map] at hev
    dsimp only [agmwSimStepBackdoorWord]
    split_ifs at hev <;> simp only [ProbComp.eval_pure] at hev
    · refine simInv_setMul_meta hinv hwf ?_ (pmf_pure_map_snd_eq hev)
      rfl
    all_goals exact simInv_of_eq hinv hwf (pmf_pure_map_snd_eq hev)
  | commitMulOut mId i =>
    have hwf := HComMulWordState.wf_stepBackdoorWith sS.hm hinv.wf false (.commitMulOut mId i)
    have hev :=
      HComMulWordState.eval_stepBackdoor_toHComMulState (.commitMulOut mId i) sS.hm hinv.wf
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [HComMulWordState.stepBackdoor, HComMulState.stepBackdoor, ProbComp.eval_pure,
        PMF.pure_map, eq_false (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hev <;>
      dsimp only [agmwSimStepBackdoorWord] <;> split_ifs at hev
    all_goals
      (rcases hreq : (sS.hm.toHComMulState.mulSlots mId).req 0 with _ | sp <;>
        rcases hsh : (sS.hm.toHComMulState.mulSlots mId).shares with _ | ⟨u, v⟩ <;>
        simp only [hreq, hsh, ProbComp.eval_pure] at hev <;>
        try (split_ifs at hev <;> simp only [ProbComp.eval_pure] at hev))
    all_goals first
      | exact simInv_of_eq hinv hwf (pmf_pure_map_snd_eq hev)
      | (refine simInv_commitMulOut_step (i := 0) hinv hwf hreq ?_
           (by simpa only [eq_self_iff_true, ↓reduceIte] using pmf_pure_map_snd_eq hev)
         rfl)
      | (refine simInv_commitMulOut_step (i := 1) hinv hwf hreq ?_
           (by simpa only [eq_false (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] using
             pmf_pure_map_snd_eq hev)
         rfl)

private theorem simInv_setBankOpened {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (i : Fin 2) (ids : List ℕ) (val : Bool) :
    AGMWSimWordSlotsInBounds c C { sS with hm := sS.hm.setBankOpened i ids val } :=
  have heq := HComMulWordState.toHComMulState_setBankOpened sS.hm i ids val
  { cap_eq := by
      rw [heq]
      dsimp only [HComMulState.cap]
      fin_cases i <;> simp only [Function.update_apply] <;> split_ifs <;> exact hinv.bank_cap _
    bank_cap := fun j => by
      rw [heq]
      fin_cases i <;> fin_cases j <;> simp only [Function.update_apply] <;>
        split_ifs <;> exact hinv.bank_cap _
    wf := HComMulWordState.wf_setBankOpened hinv.wf i ids val
    bank_bits := fun j id b hb => by
      rw [heq] at hb
      fin_cases i <;> fin_cases j <;> simp only [Function.update_apply] at hb <;>
        split_ifs at hb <;> exact hinv.bank_bits _ id b hb
    andSlots_bounds := fun sender idD => heq ▸ hinv.andSlots_bounds sender idD
    req_bounds := fun mId j sp hsp => by
      rw [heq] at hsp
      exact hinv.req_bounds mId j sp hsp
    ready_lt := hinv.ready_lt }

private theorem simInv_setParty_nonReady {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (i : Fin 2) (p' : AGMWPartyWordState)
    (hr : p'.ready = (sS.parties.partyList i).ready) (hm' : HComMulWordState)
    (hhm : AGMWSimWordSlotsInBounds c C { sS with hm := hm' }) :
    AGMWSimWordSlotsInBounds c C { parties := sS.parties.setParty i p', hm := hm' } :=
  { hhm with
    ready_lt := fun j hj => by
      fin_cases i <;> fin_cases j <;>
        simp only [AGMW2HybridWordState.setParty, AGMW2HybridWordState.partyList] <;>
        first | exact hr ▸ hinv.ready_lt _ hj | exact hinv.ready_lt _ hj }

private theorem simInv_simProveAnd {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (h1 : AGMWSimWordSlotsInBounds c C sS) (i : Fin 2) {idA idB idD : ℕ}
    (ha : idA < 6 * c + 1) (hb : idB < 6 * c + 1) :
    AGMWSimWordSlotsInBounds c C
      { sS with hm := HComMulWordState.simProveAnd i idA idB idD sS.hm } :=
  { cap_eq := by
      rw [HComMulWordState.toHComMulState_simProveAnd]
      split_ifs <;> exact h1.cap_eq
    bank_cap := fun j => by
      rw [HComMulWordState.toHComMulState_simProveAnd]
      split_ifs <;> exact h1.bank_cap j
    wf := HComMulWordState.wf_simProveAnd h1.wf i _ _ _
    bank_bits := fun j id b hbit => by
      rw [HComMulWordState.toHComMulState_simProveAnd] at hbit
      split_ifs at hbit <;> exact h1.bank_bits j id b hbit
    andSlots_bounds := fun sender idD' => by
      rw [HComMulWordState.toHComMulState_simProveAnd]
      split_ifs
      · by_cases hs : sender = i <;> by_cases hd : idD' = idD <;>
          simp only [HComAndState.setAnd, Function.update_apply]
        · subst hs hd
          simp [ha, hb]
        all_goals
          have h0 := h1.andSlots_bounds sender idD'
          by_cases hs' : sender = i <;> simp_all
      · exact h1.andSlots_bounds sender idD'
    req_bounds := fun m j sp hsp => by
      rw [HComMulWordState.toHComMulState_simProveAnd] at hsp
      split_ifs at hsp <;> exact h1.req_bounds m j sp hsp
    ready_lt := h1.ready_lt }

private theorem simInv_startWireBody {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2)
    (hi : i ∉ C) (hguard : agmwStartWireGuardWord c (sS.parties.partyList i) w op = true) :
    AGMWSimWordSlotsInBounds c C (agmwSimStartWireBodyWord i w op sS) := by
  simp only [agmwStartWireGuardWord, Bool.and_eq_true, decide_eq_true_eq] at hguard
  have hcom : ∀ id (s : AGMWSimWordState), AGMWSimWordSlotsInBounds c C s →
      AGMWSimWordSlotsInBounds c C { s with hm := agmwSimCommitWord i id s.hm } :=
    fun id s hs => simInv_stepInput hs i (.commit id false)
  dsimp only [agmwSimStartWireBodyWord]
  split_ifs with hand hopen
  · obtain ⟨⟨w₁, w₂⟩, hop⟩ := Option.isSome_iff_exists.mp hand
    have hop_eq : op = .gate (.and w₁ w₂) := by
      cases op with
      | input _ => simp [agmwAsAnd] at hop
      | gate g => cases g <;> simp_all [agmwAsAnd]
    subst hop_eq
    have hdeps := hguard.2
    simp only [AuthGMWWireOp.depsReady, Bool.and_eq_true, List.contains_iff_mem] at hdeps
    have hw1 : agmwSlotShare w₁ < 6 * c + 1 := by
      have := hinv.ready_lt i hi w₁ hdeps.1
      unfold agmwSlotShare
      omega
    have hw2 : agmwSlotShare w₂ < 6 * c + 1 := by
      have := hinv.ready_lt i hi w₂ hdeps.2
      unfold agmwSlotShare
      omega
    have hprove := simInv_simProveAnd (hcom (agmwSlotLocAnd w) sS hinv) i (idD := agmwSlotLocAnd w)
      hw1 hw2
    have h3 := simInv_stepInput hprove i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))
    have h4 := simInv_stepInput h3 i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))
    refine simInv_setParty_nonReady hinv i _ ?_ _ ?_
    · rfl
    · dsimp only [agmwAsAnd, Option.getD_some] at h4 ⊢
      exact h4
  · refine simInv_setParty_nonReady hinv i _ ?_ _
      (simInv_setBankOpened (hcom (agmwSlotShare w) sS hinv) _ _ _)
    rfl
  · refine simInv_setParty_nonReady hinv i _ ?_ _ (hcom (agmwSlotShare w) sS hinv)
    rfl

private theorem simInv_finalizeWire_ready {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (w : ℕ) (op : AuthGMWWireOp 2)
    (hok : agmwSimFinalizeOkWord c C w op sS = true) :
    AGMWSimWordSlotsInBounds c C { sS with parties := agmwSetReadyWord C w sS.parties } := by
  dsimp only [agmwSimFinalizeOkWord] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  refine { hinv with ready_lt := fun j hj u hu => ?_ }
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [agmwSetReadyWord, AGMW2HybridWordState.partyList,
      eq_false (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hu <;> split_ifs at hu
  · exact hinv.ready_lt 0 hj u hu
  · have hcan := hok.1.2.resolve_left (by simp [hj])
    dsimp only [agmwCanFinalizeWord] at hcan
    split_ifs at hcan with hg
    simp only [agmwFinalizeGuardWord, Bool.and_eq_true, decide_eq_true_eq] at hg
    exact (List.mem_cons.mp hu).elim (fun hw => hw ▸ hg.1.1.1.1) (hinv.ready_lt 0 hj u ·)
  · exact hinv.ready_lt 1 hj u hu
  · have hcan := hok.2.resolve_left (by simp [hj])
    dsimp only [agmwCanFinalizeWord] at hcan
    split_ifs at hcan with hg
    simp only [agmwFinalizeGuardWord, Bool.and_eq_true, decide_eq_true_eq] at hg
    exact (List.mem_cons.mp hu).elim (fun hw => hw ▸ hg.1.1.1.1) (hinv.ready_lt 1 hj u ·)

private theorem simInv_simNet {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (nq : AGMWNetQ) {sS' : AGMWSimWordState}
    (hs' : sS' ∈ OracleComp.support (agmwSimNetWord c C nq sS)) :
    AGMWSimWordSlotsInBounds c C sS' := by
  cases nq with
  | initZero i =>
    supp_cases hs' [agmwSimNetWord, agmwSimInitZeroWord]
    split_ifs
    · refine simInv_setParty_nonReady hinv i _ ?_ _
        (simInv_stepInput hinv i (.commit agmwSlotZero false))
      rfl
    · exact hinv
  | startWire i w op =>
    supp_cases hs' [agmwSimNetWord, agmwSimStartWireWord]
    · have hgd : (!decide (i ∈ C) &&
          agmwStartWireGuardWord c (sS.parties.partyList i) w op) = true := ‹_›
      simp only [Bool.and_eq_true] at hgd
      split_ifs
      · exact simInv_startWireBody hinv i w op (by simpa using hgd.1) hgd.2
      · exact hinv
    · exact hinv
  | finishAndShare i w =>
    supp_cases hs' [agmwSimNetWord, agmwSimFinishAndShareWord]
    split_ifs
    · refine simInv_setParty_nonReady hinv i _ ?_ _ (simInv_setBankOpened
        (simInv_stepInput hinv i (.commit (agmwSlotShare w) false)) i (agmwLinAnd w) false)
      rfl
    · exact hinv
  | finalizeWire w op =>
    supp_cases hs' [agmwSimNetWord, agmwSimFinalizeWireWord]
    · exact simInv_finalizeWire_ready hinv w op ‹_›
    · exact hinv
  | startOpen i w r =>
    supp_cases hs' [agmwSimNetWord, agmwSimStartOpenWord]
    · split_ifs
      · refine simInv_setParty_nonReady hinv i _ ?_ _
          (simInv_stepInput hinv i (.reqMul (agmwMulPad w r) (agmwSpecPad w r)))
        rfl
      · exact hinv
    · exact hinv
  | sendOpen w r =>
    supp_cases hs' [agmwSimNetWord, agmwSimSendOpenWord, agmwSimSendOpenStateWord] <;>
      first | exact hinv | (refine simInv_setParty_nonReady hinv (1 - r) _ ?_ _ ?_ <;>
        first | rfl | exact simInv_setBankOpened hinv (1 - r) (agmwLinOpen w r) _)
  | finalizeOpen w r =>
    supp_cases hs' [agmwSimNetWord, agmwSimFinalizeOpenWord] <;>
      first | exact hinv | (
        refine simInv_setParty_nonReady hinv r _ ?_ _ hinv
        rfl)
  | abort =>
    supp_cases hs' [agmwSimNetWord, agmwSimAbortWord] <;>
      refine { hinv with ready_lt := fun j hj u hu => hinv.ready_lt j hj u ?_ } <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [agmwSetAbortWord, AGMW2HybridWordState.partyList,
        eq_false (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hu ⊢ <;>
        (try split_ifs at hu) <;> exact hu

private theorem agmwClampBackR_eq_self {c : ℕ} {C : Finset (Fin 2)} {sS : AGMWSimWordState}
    (hinv : AGMWSimWordSlotsInBounds c C sS) (bq : HComMulBackdoor) :
    agmwClampBackR c bq (agmwSimStepBackdoorWord bq sS.hm).1 =
      (agmwSimStepBackdoorWord bq sS.hm).1 := by
  cases bq with
  | computeMul _ _ | commitMulOut _ _ | deliverMul _ _ | abortMul _ _ => rfl
  | queryMul mId =>
    simp only [agmwSimStepBackdoorWord, HComMulWordState.stepBackdoorWith, agmwClampBackR,
      isQueryMul, ↓reduceIte, clampMulStatusR, clampMulReq]
    split_ifs
    · simp only [HComMulBackR.mulStatus.injEq, and_true]
      funext i
      have hopt : ∀ o, (∀ sp, o = some sp → sp.inBounds (6 * c + 1) = true) →
          clampMulOpt c o = o := fun o ho => by
        rcases o with _ | sp
        · rfl
        · simp [clampMulOpt, ho sp rfl]
      fin_cases i
      · exact hopt _ fun sp h => hinv.req_bounds mId 0 sp h
      · exact hopt _ fun sp h => hinv.req_bounds mId 1 sp h
    · simp only [HComMulBackR.mulStatus.injEq, and_true]
      funext i
      fin_cases i <;> rfl
  | hcomAnd bq' =>
    have hfst : (agmwSimStepBackdoorWord (.hcomAnd bq') sS.hm).1 =
        .hcomAnd (sS.hm.hcomAnd.toHComAndState.stepBackdoor bq').1 := by
      simpa [agmwSimStepBackdoorWord, HComMulWordState.stepBackdoorWith] using
        congrArg HComMulBackR.hcomAnd
          (congrArg Prod.fst (HComAndWordState.stepBackdoor_toHComAndState bq' sS.hm.hcomAnd))
    rw [hfst]
    cases bq' with
    | hcom _ | deliverAnd _ _ | abortAnd _ _ => rfl
    | queryAnd sender idD =>
      simp only [HComAndState.stepBackdoor, agmwClampBackR, isQueryMul, isQueryAnd, clampAndQueryR,
        Bool.false_eq_true, ↓reduceIte]
      have hbd := hinv.andSlots_bounds sender idD
      cases h : sS.hm.hcomAnd.toHComAndState.andSlots sender idD with
      | verified a b | pending a b =>
        change match sS.hm.hcomAnd.toHComAndState.andSlots sender idD with
          | .pending a b => a < 6 * c + 1 ∧ b < 6 * c + 1
          | .verified a b => a < 6 * c + 1 ∧ b < 6 * c + 1
          | _ => True at hbd
        simp only [h] at hbd
        simp only [hbd.1, hbd.2, decide_true, Bool.and_self, ↓reduceIte]
      | idle =>
        cases (sS.hm.hcomAnd.toHComAndState.hcom.bank sender).aborted <;> rfl
      | aborted => rfl

private theorem agmwClampedSimWord_handle_eq (cap : ℕ → ℕ) {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimWordState} (hinv : AGMWSimWordSlotsInBounds (cap κ) C sS) (q : AGMWRealQ) :
    ((agmwClampedSimWord cap κ C).handle q).run sS =
      ((authGMW2SimWord cap κ C).handle q).run sS := by
  rcases q with ⟨_, _⟩ | nq | ⟨i, x⟩ | bq
  · rfl
  · simp only [agmwClampedSimWord, authGMW2SimWord, StateT.run, Functor.map_map]
    rfl
  · rfl
  · simp only [agmwClampedSimWord, authGMW2SimWord, StateT.run, map_pure, Prod.map,
      routedPure_inr]
    change pure (agmwClampRealR (cap κ) (.inr (.inr (.inr bq))) _, _) = pure _
    simp only [agmwClampRealR, agmwRealQueryBack?, agmwRealReplyBack?, agmwClampBackR_eq_self hinv]
    rfl

private theorem mem_support_closeEval_runFrom_fst {ιE : Type} {E : ιE → Type} {α : Type}
    (M : Machine OracleSpec.empty E) {P : α → Prop} {prog : ProbOracleComp E α}
    (hP : ∀ x ∈ OracleComp.support prog, P x) (s : M.State) {y : α × M.State}
    (hy : y ∈ (Machine.closeEval (M.runFrom prog s)).support) : P y.1 := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hy)
    exact hP y.1 (by
      change y.1 ∈ OracleComp.supportWith (fun _ => Set.univ) (pure y.1)
      rw [OracleComp.supportWith_pure]
      exact Set.mem_singleton y.1)
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind] at hy
    obtain ⟨⟨r, s'⟩, _, hy'⟩ := Machine.mem_support_closeEval_bind.mp hy
    exact ih r (fun x hx => hP x (by
      change x ∈ OracleComp.supportWith (fun _ => Set.univ) (OracleComp.query q >>= cont)
      rw [OracleComp.mem_supportWith_bind_iff]
      exact ⟨r, (by
        change r ∈ OracleComp.supportWith (fun _ => Set.univ) _
        simp), hx⟩)) s' hy'

private theorem mem_support_liftNet {n : ℕ} {In Out NetQ NetR α : Type}
    {prog : ProbOracleComp (netSpec NetQ NetR) α} {x : α}
    (hx : x ∈ OracleComp.support (liftNet (n := n) (In := In) (Out := Out) prog)) :
    x ∈ OracleComp.support prog := by
  induction prog using OracleComp.induction with
  | pure a => simpa [liftNet, Machine.liftRightProgram] using hx
  | query_bind q _ ih =>
    change x ∈ OracleComp.supportWith (fun _ => Set.univ) _ at hx ⊢
    simp only [PFunctor.FreeM.bind_eq_bind, liftNet, Machine.liftRightProgram,
      OracleComp.interpret_bind, OracleComp.mem_supportWith_bind_iff] at hx
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.mem_supportWith_bind_iff]
    rcases hx with ⟨r, hr, hrx⟩
    exact ⟨r, by cases q <;> simp, ih r hrx⟩

private theorem simInv_authGMW2SimWord_handle {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : AGMWSimWordState} (hinv : AGMWSimWordSlotsInBounds (cap κ) C sS) (aq : AGMWRealQ)
    (p : AGMWRealR × AGMWSimWordState)
    (hs' : p ∈ OracleComp.support (((authGMW2SimWord cap κ C).handle aq).run sS)) :
    AGMWSimWordSlotsInBounds (cap κ) C p.2 := by
  rcases aq with ⟨_, _⟩ | nq | ⟨i, x⟩ | bq
  · simp only [authGMW2SimWord, StateT.run] at hs'
    supp_cases hs'
    exact hinv
  · simp only [authGMW2SimWord, StateT.run] at hs'
    supp_cases hs' with ⟨s'', hs'', heq⟩
    exact (congrArg Prod.snd heq) ▸ simInv_simNet hinv nq hs''
  · simp only [authGMW2SimWord, StateT.run, routedPure_inl] at hs'
    supp_cases hs'
    split_ifs <;> [exact simInv_stepInput hinv i x; exact hinv]
  · simp only [authGMW2SimWord, StateT.run, routedPure_inr] at hs'
    supp_cases hs'
    exact simInv_stepBackdoor hinv bq

private theorem eval_exec_agmwClampedSimWord_eq (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 2 cap).toProtocol (compSim (agmwClampedSimWord cap) A) C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) A) C Z κ z).eval := by
  rw [exec_compSim, exec_compSim]
  let F := (fAuthGMWWord 2 cap).toProtocol
  let M₁ := execMachine F (agmwClampedSimWord cap) κ C
  let M₂ := execMachine F (authGMW2SimWord cap) κ C
  refine Machine.eval_run_eq_of_kernel M₁ M₂ (fun st => AGMWSimWordSlotsInBounds (cap κ) C st.1)
    PMF.pure ?_ ?_ (PMF.bind_pure M₂.init.eval).symm (fun st hs => ?_)
    (absorbAdversary C A Z κ z)
  · intro q st hinv
    have hact : (M₁.handle q).run st = (M₂.handle q).run st := by
      rcases q with ⟨i, x⟩ | aq
      · by_cases hi : i ∈ C
        · exact (congrArg (StateT.run · st)
              (execMachine_handle_inl_of_mem F (agmwClampedSimWord cap) κ C hi x)).trans
            (congrArg (StateT.run · st)
              (execMachine_handle_inl_of_mem F (authGMW2SimWord cap) κ C hi x)).symm
        · exact (execMachine_handle_inl_of_notMem F (agmwClampedSimWord cap) κ C hi x st).trans
            (execMachine_handle_inl_of_notMem F (authGMW2SimWord cap) κ C hi x st).symm
      · exact (execMachine_handle_inr F (agmwClampedSimWord cap) κ C aq st).trans (Eq.trans
          (congrArg (fun p => (fun (((r, sA), sP) : (AGMWRealR × AGMWSimWordState) ×
              (corruptRouter C (F κ C)).State) => (r, (sA, sP))) <$>
            (corruptRouter C (F κ C)).runFrom (liftNet p) st.2)
            (agmwClampedSimWord_handle_eq cap hinv aq))
          (execMachine_handle_inr F (authGMW2SimWord cap) κ C aq st).symm)
    have hcl : Machine.closeEval ((M₁.handle q).run st) =
        Machine.closeEval ((M₂.handle q).run st) := by
      dsimp only [M₁, M₂, execMachine] at hact ⊢
      exact congrArg Machine.closeEval hact
    have hrhs : Machine.closeEval ((M₂.handle q).run st) =
        (Machine.closeEval ((M₂.handle q).run st)).bind fun y =>
          PMF.map (fun s₁ => (y.1, s₁)) (PMF.pure y.2) := by
      dsimp only [M₁, M₂, execMachine]
      simp [PMF.pure_map, PMF.bind_pure]
    exact (PMF.pure_bind st fun s₁ => Machine.closeEval ((M₁.handle q).run s₁)).trans
      (hcl.trans hrhs)
  · intro q st hinv y hy
    dsimp only [M₂] at hy
    rcases q with ⟨i, x⟩ | aq
    · by_cases hi : i ∈ C
      · rw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure, Machine.closeEval_pure] at hy
        obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)
        exact hinv
      · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map] at hy
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        exact hinv
    · rw [execMachine_handle_inr F (authGMW2SimWord cap) κ C, Machine.closeEval_map] at hy
      obtain ⟨⟨⟨_, _⟩, _⟩, hrun, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact mem_support_closeEval_runFrom_fst (corruptRouter C (F κ C))
        (fun p hp => simInv_authGMW2SimWord_handle hinv aq p (mem_support_liftNet hp)) st.2 hrun
  · have hst1 : st.1 ∈ (PMF.pure (AGMWSimWordState.init (cap κ) C)).support :=
      (mem_support_execMachine_init hs).1
    rw [show st.1 = AGMWSimWordState.init (cap κ) C from (PMF.mem_support_pure_iff _ _).mp hst1]
    exact simInv_init (cap κ) C

/-! ### Main `Profile.execCut` emulation and closed `IsPPT` theorems -/

private theorem authGMW2_execCut_clamped_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2ExecCutSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (agmwClampedSimWord cap) A) where
  eligible := by
    dsimp only [authGMWExecCutTarget]
    rw [Computational.Profile.eligible_execCut_iff]
    exact isPPT_compSim_of_linearReply_kappa hA.2 hA.1 (agmwClampedSimWord_isPPT hcap) 32
      (fun κ => 64 * (encNat (6 * cap κ + 1)).length + 140)
      (polyBounded_clampedOffset hcap)
      (fun p q s y hy => agmwClampedSimWord_reply_le cap _ _ _ _ _ hy)
  carry C Z hZ := (tests_authGMWExecCutTarget_iff 2 cap control _ C Z).mpr
    ⟨hZ.1, Computational.adversaryCap_compSim_of_cost (authGMWPartyPort 2) agmwRealNetPort
      (authGMWIdealNetPort 2) control (agmwClampedSimWord_isPPT hcap) hA.1 hA.2 C Z hZ.2⟩
  close C Z _ _ _ := by
    have heq : ∀ κ z, (exec (authGMW2WordProtocol cap) A C Z κ z).eval =
        (exec (fAuthGMWWord 2 cap).toProtocol (compSim (agmwClampedSimWord cap) A) C Z κ z).eval :=
      fun κ z => (Game.advantage_eq_zero_iff.mp
        (advantage_authGMW2Word_compSim_eq_zero cap A C Z κ z)).trans
        (eval_exec_agmwClampedSimWord_eq cap A C Z κ z).symm
    simp only [Computational.sampled, heq, Game.advantage_self]
    exact negligible_zero

/-- Computational UC emulation of `(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocol cap`
from `authGMW2ExecCutSource control` to the execution-capped target
`authGMWExecCutTarget 2 cap control`, for every polynomial-time `cap` and without
`SteadyAdversaryAdmissible` (#1212, #10521). -/
theorem authGMW2_execCut_emulatesOn {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA => ⟨_, authGMW2_execCut_clamped_witness hcap control hA⟩

/-- Closed ideal-world strict-PPT output law for `(fAuthGMWWord 2 cap).toProtocol` paired with
`compSim (authGMW2SimWord cap) A`, without `SteadyAdversaryAdmissible` (#1212, #10521). -/
theorem isPPT_ideal_exec_authGMW2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2ExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : (authGMW2ExecCutSource control).Tests (authGMWPartyPort 2) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) A) C Z κ z) :=
  let w := authGMW2_execCut_clamped_witness hcap control hA
  have hel : (Computational.Profile.execCut (authGMWPartyPort 2) (authGMWBackPort 2) control
      (fAuthGMWWord 2 cap).toProtocol).Eligible control (compSim (agmwClampedSimWord cap) A) :=
    w.eligible
  have hS : (compSim (agmwClampedSimWord cap) A).IsPPT (authGMWIdealNetPort 2) control :=
    (Computational.Profile.eligible_execCut_iff _ _ _ _ _).mp hel
  (w.isPPT_ideal_exec rfl (fun _ => execCap_fAuthGMWWord_of_cost 2 cap hS C Z hZ.2)
    (WordPort.computable_partyIndex (authGMWInputPort 2)) (fAuthGMWWord_isPPT 2 hcap).toProtocol
    hZ).congr fun κ z => eval_exec_agmwClampedSimWord_eq cap A C Z κ z

/-- Closed real-world strict-PPT output law for `authGMW2WordProtocol cap` paired with any
`authGMW2ExecCutSource`-eligible adversary `A` and tested environment `Z`, without
`SteadyAdversaryAdmissible` (#1212, #10521). -/
theorem isPPT_real_exec_authGMW2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2ExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : (authGMW2ExecCutSource control).Tests (authGMWPartyPort 2) control A C Z) :
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocol cap) A C Z κ z) :=
  (isPPT_ideal_exec_authGMW2_execCut hcap control hA C hZ).congr fun κ z =>
    (Game.advantage_eq_zero_iff.mp (advantage_authGMW2Word_compSim_eq_zero cap A C Z κ z)).symm

end Cslib.Crypto.Protocols.UC

end
