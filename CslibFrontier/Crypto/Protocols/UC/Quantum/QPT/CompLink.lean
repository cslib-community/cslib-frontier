/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentWord
public import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.RealizePPT

/-!
# Lowering a composed activation with dependent ports

The joint execution law for a linked interpreter transfers its strict time
bound to the native composed activation. The caller runs with a cap on middle
replies. The callee retains the external cap. A final remapping places the
lent wires before the two private registers.

`DepQPTCertificate.handle_comp` certifies the composed handler. A full certificate
also requires a separate additive bound on persistent state growth.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum
open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

noncomputable section

variable {n : ℕ} {OA OB : ℕ → Type} {ιI ιJ ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LJ J : (κ : ℕ) → ιJ κ → Type}
  {LE E : (κ : ℕ) → ιE κ → Type}
  {ci : ∀ κ, ιI κ → ℕ} {cj : ∀ κ, ιJ κ → ℕ} {ce : ∀ κ, ιE κ → ℕ}
  {li : ∀ κ i, LI κ i ≃ Fin (ci κ i)} {lj : ∀ κ j, LJ κ j ≃ Fin (cj κ j)}
  {le : ∀ κ q, LE κ q ≃ Fin (ce κ q)}
  {A : (κ : ℕ) → Finset (Fin n) → QMachine (OA κ) (LJ κ) (J κ) (LE κ) (E κ)}
  {B : (κ : ℕ) → Finset (Fin n) → QMachine (OB κ) (LI κ) (I κ) (LJ κ) (J κ)}
  {iI : DepWordInterface I} {iJ : DepWordInterface J} {iE : DepWordInterface E}

open WordCodec
open PPTParam (withCap)

/-- Use the two component codecs to represent the composed state. -/
abbrev DepQStateCodec.comp (ca : DepQStateCodec A) (cb : DepQStateCodec B) :
    DepQStateCodec (fun κ C => (A κ C).comp (B κ C)) :=
  fun κ C => (ca κ C).prod (cb κ C)

/-- Decode and normalize the inner component before running the outer handler. -/
private def start (cb : DepQStateCodec B) (x : Call n iE.Channel) : List Bool :=
  let p := x.param
  let codec := cb p.secParam p.corrupted
  codec.enc (codec.decode (dropDelimited x.stateWord))

private theorem start_ppt (b : DepQPTCertificate B iI iJ li lj) :
    ComputableInPolyTime (start (iE := iE) b.codec) (callEnc (ch := iE.Channel) n) encBits := by
  have hb := b.normalize
  unfold start
  realize_ppt

/-- Interpret the outer word handler with the inner word handler. -/
private def stage (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (x : Call n iE.Channel) :
    FunctionOracleComp (DeviceOperation ⊕ iI.Channel) ((List Bool × List Bool) × List Bool) :=
  let p := x.param
  (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec p))
    (qWordHandleDep A iJ iE lj le a.own a.codec (withCap p (cap p.secParam))
      (x.request.channel, x.request.payload)
      (undelimit x.stateWord))).run (start (iE := iE) b.codec x)

/-- The word interpreter for the composed activation is strict oracle PPT. -/
private theorem stage_ppt
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPTOn (callEnc (ch := iE.Channel) n) (encProd (encProd encBits encBits) encBits)
      (stage a b cap) := by
  let enc := callEnc (ch := iE.Channel) n
  let prepare (x : Call n iE.Channel) :=
    (withCap x.param (cap x.param.secParam), (x.request.channel, x.request.payload),
      undelimit x.stateWord)
  have hp : ComputableInPolyTime prepare enc
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) := by
    unfold prepare withCap enc encHandlerCall
    realize_ppt
  let handler (x : Call n iE.Channel) :=
    qLinkHandleDepWith (List.take 1) B iI iJ li lj b.own b.codec x.param
  have hh := isOraclePPTOn_qLinkHandleDep_take_one b (input := enc)
    (param := fun x : Call n iE.Channel => x.param) (by
      unfold enc
      fun_prop)
  let growth (x : Call n iE.Channel) (w : List Bool) := b.growth x.param (callDecoder.decode w).1
  have hg : ComputableInPolyTime
      (fun x : Call n iE.Channel × List Bool => (x.1.param, (callDecoder.decode x.2).1))
      (encProd enc encBits) (encProd (encPPTParam n) encBits) := by
    have hd := callDecoder.computableInPolyTime
    unfold enc
    realize_ppt
  unfold stage
  apply IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (program := fun (p, req, sw) =>
      qWordHandleDep A iJ iE lj le a.own a.codec p req sw)
    (prepare := prepare) (initial := start (iE := iE) b.codec)
    (operationEncoding := encFinite (DeviceOperation ⊕ iJ.Channel))
    (stateEncoding := encBits) a.handle hp
    (handler := handler) hh (start_ppt (iE := iE) b)
    (fun x state => state ∈ Set.range (b.codec x.param.secParam x.param.corrupted).enc)
    (fun _ => ⟨_, rfl⟩) (growth := growth) (b.growth_poly.comp hg.polyBounded_length)
    (fun x => b.preserve_qLinkHandle x.param)

/-- Move an interleaving of the whole caller frame and the callee register
to the export frame of the composition, whose lent wires are first. -/
private def shift (L p : ℕ) : ℕ :=
  if p % 2 = 0 then outerShift L (p / 2) else L + p

private theorem shift_ppt :
    ComputableInPolyTime (fun x : ℕ × ℕ => shift x.1 x.2) (encProd encUnary encUnary) encUnary := by
  unfold shift outerShift
  realize_ppt

private def moveWires (a b l : Type) : (a ⊕ l) ⊕ b ↪ (a ⊕ b) ⊕ l :=
  (Function.Embedding.sumMap (resolve (Function.Embedding.refl l))
    (Function.Embedding.refl b)).trans
    (((Equiv.sumAssoc l a b).trans (Equiv.sumComm _ _)).toEmbedding)

private theorem shift_frame {a b l : Type} (aPos : WirePos a) (bPos : WirePos b)
    {L : ℕ} (lend : l ≃ Fin L) (v : (a ⊕ l) ⊕ b) :
    WirePos.frame (WirePos.interleave aPos bPos) L lend (moveWires a b l v) =
      shift L (WirePos.interleave (WirePos.frame aPos L lend) bPos v) := by
  rcases v with (a | l) | b
  · have ha : ¬ L + aPos a < L := by omega
    change L + 2 * aPos a = shift L (2 * (L + aPos a))
    simp only [shift, show 2 * (L + aPos a) % 2 = 0 by omega, ite_true,
      show 2 * (L + aPos a) / 2 = L + aPos a by omega, outerShift, ha, ite_false,
      Nat.add_sub_cancel_left]
  · have hl := (lend l).isLt
    change (lend l).val = shift L (2 * (lend l).val)
    simp only [shift, show 2 * (lend l).val % 2 = 0 by omega, ite_true,
      show 2 * (lend l).val / 2 = (lend l).val by omega, outerShift, hl, ite_true]
  · change L + (2 * bPos b + 1) = shift L (2 * bPos b + 1)
    simp only [shift, show ¬ (2 * bPos b + 1) % 2 = 0 by omega, ite_false]

/-- The named activation inputs expose both the request and its lent-wire count. -/
private theorem handle_comp_call
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (hcap : ComputableInPolyTime cap encUnary encUnary)
    (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap κ) :
    IsOraclePPTOn (callEnc (ch := iE.Channel) n) (encProd encBits encBits)
      (fun x : Call n iE.Channel =>
        qWordHandleDep (fun κ C => (A κ C).comp (B κ C)) iI iE li le
          (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (DepQStateCodec.comp a.codec b.codec)
          x.param (x.request.channel, x.request.payload) x.stateWord) := by
  let φ (x : Call n iE.Channel) :=
    shift (ce x.param.secParam
      (iE.decodeQuery x.param.secParam x.request.channel x.request.payload))
  have hφ : ComputableInPolyTime (fun x : Call n iE.Channel × ℕ => φ x.1 x.2)
      (encProd (callEnc (ch := iE.Channel) n) encUnary) encUnary := by
    have hp : ComputableInPolyTime (fun x : Call n iE.Channel × ℕ =>
        (x.1.param, (x.1.request.channel, x.1.request.payload)))
        (encProd (callEnc (ch := iE.Channel) n) encUnary)
        (encProd (encPPTParam n) (encProd (encFinite iE.Channel) encBits)) := by
      fun_prop
    exact shift_ppt.comp ((a.lendCard.comp hp).prod (ComputableInPolyTime.snd _ _))
  refine (IsOraclePPTOn.simulate_remapQuery ((stage_ppt a b cap hcap).map finish_poly) hφ).congr
    fun x State oracle s => ?_
  let p := x.param
  let q := iE.decodeQuery p.secParam x.request.channel x.request.payload
  let sA := (a.codec p.secParam p.corrupted).decode (undelimit x.stateWord)
  let sB := (b.codec p.secParam p.corrupted).decode (dropDelimited x.stateWord)
  let posA := WirePos.frame (a.own p.secParam) (ce p.secParam q) (le p.secParam q)
  let posB := b.own p.secParam
  let pos := WirePos.interleave posA posB
  let pos' := WirePos.frame (WirePos.interleave (a.own p.secParam) posB)
    (ce p.secParam q) (le p.secParam q)
  let prog := ((A p.secParam p.corrupted).handle q).run sA
  let linked := ((B p.secParam p.corrupted).host (OA p.secParam ⊕ LE p.secParam q)).runFrom prog sB
  let move := moveWires (OA p.secParam) (OB p.secParam) (LE p.secParam q)
  let target := fun r => ProbOracleComp.runWith oracle (remapQuery (φ x) r)
  have hstage : ProbOracleComp.runWith target (stage a b cap x) s =
      ProbOracleComp.runWith target
        ((fun ((r, sa), sb) => ((iE.reply p.secParam q r, (a.codec p.secParam p.corrupted).enc sa),
          (b.codec p.secParam p.corrupted).enc sb)) <$>
          qLowerWith (iI.atParam p.secParam) (li p.secParam) pos p.replyBound linked) s := by
    simp only [stage, qWordHandleDep, qWordHandle, OracleComp.run_interpret_map,
      ProbOracleComp.runWith_map]
    have h := runWith_qLinkHandleWith_of_repliesFit (List.take 1) (by simp) (fun _ => B p.secParam)
      (iI.atParam p.secParam) (iJ.atParam p.secParam)
      (fun _ => li p.secParam) (fun _ => lj p.secParam) (fun _ => b.own p.secParam)
      (fun _ => b.codec p.secParam) p (cap p.secParam) posA prog target sB s
      (QRepliesFitOn.of_global (B p.secParam p.corrupted) (iI.atParam p.secParam)
        (iJ.atParam p.secParam) (li p.secParam) pos p.replyBound (cap p.secParam) target
        (fun j _ _ z _ => fits p.secParam j z.1) prog sB s)
    exact (congrArg (PMF.map (Prod.map (Prod.map (fun y =>
      (iE.reply p.secParam q y.1, (a.codec p.secParam p.corrupted).enc y.2)) id) id))
        h).trans (by rw [PMF.map_comp])
  have hpos : ∀ v, pos' (move v) = φ x (pos v) := shift_frame _ _ _
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_map, hstage,
    ← ProbOracleComp.runWith_map, ← ProbOracleComp.runWith_simulate, Functor.map_map,
    ProbOracleComp.simulate_map]
  rw [simulate_remapQuery_qLowerWith (iI.atParam p.secParam) (li p.secParam) pos
      (move.trans pos') (φ x) hpos]
  unfold qWordHandleDep qWordHandle
  change _ = ProbOracleComp.runWith oracle ((fun y => (iE.reply p.secParam q y.1,
      (DepQStateCodec.comp a.codec b.codec p.secParam p.corrupted).enc y.2)) <$>
    qLowerWith (iI.atParam p.secParam) (li p.secParam) pos' p.replyBound
      (((A p.secParam p.corrupted).comp (B p.secParam p.corrupted)).handle q |>.run (sA, sB))) s
  rw [QMachine.comp_handle_run, QMachine.host_runFrom_wireMap, ProbOracleComp.simulate_map,
    simulate_wireMap_wireMap, qLowerWith_map, qLowerWith_simulate_wireMap, Functor.map_map]
  rfl

/-- Composing two certified machines preserves the strict oracle-PPT bound on the handler
when a unary polynomial-time cap bounds every typed reply of the middle port. The callee
uses the original imported limit. This result does not bound growth of the paired state. -/
theorem DepQPTCertificate.handle_comp
    (a : DepQPTCertificate A iJ iE lj le) (b : DepQPTCertificate B iI iJ li lj)
    (cap : ℕ → ℕ) (hcap : ComputableInPolyTime cap encUnary encUnary)
    (fits : ∀ κ j (r : J κ j), (iJ.reply κ j r).length ≤ cap κ) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => qWordHandleDep (fun κ C => (A κ C).comp (B κ C)) iI iE li le
        (fun κ => WirePos.interleave (a.own κ) (b.own κ)) (DepQStateCodec.comp a.codec b.codec)
        x.1 x.2.1 x.2.2) :=
  (handle_comp_call a b cap hcap fits).preprocess (callEnc_of_handler n)

end
end Cslib.Crypto.Protocols.UC.Quantum
