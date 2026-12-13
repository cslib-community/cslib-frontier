/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
-- The uniform scan needs the private status encoding, fold invariant and linear status bound.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayMachine
-- Runtime dispatch unfolds the private arity and replay tables used to implement indexedTick.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.IndexedReplay

/-!
# Replay of a runtime signed description

The signed verifier for the Hamiltonian-cycle projection reads the program from its input.
The cost of dispatch therefore includes computing transition multiplicities from that table.

## Main definitions

* `signedWordVerdict` evaluates an encoded description on a supplied indexed word.

## Main results

* `computableInPolyTime_signedWordVerdict` includes the description in the input length.
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open ComputableInPolyTime

private theorem actions_poly :
    ComputableInPolyTime (fun p : Desc × Key => actions p.1 p.2)
      (encProd eDesc eKey) (encList eAct) := by
  unfold actions
  fun_prop

private theorem arityTag_poly :
    ComputableInPolyTime (fun p : Desc × Key => arityTag p.1 p.2)
      (encProd eDesc eKey) eSym := by
  let tag (as : List Act) := if as.length = 1 then some 1 else
    if as.length = 2 then some 2 else (none : Option ℕ)
  have ht : ComputableInPolyTime tag (encList eAct) eSym := by
    dsimp [tag]
    fun_prop
  apply (ht.comp actions_poly).of_enc_eq
  intro p
  simp only [Function.comp_apply, arityTag, tag]
  rcases actions p.1 p.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp

private theorem tagEntry_poly :
    ComputableInPolyTime (fun p : Desc × (Key × Act) => tagEntry p.1 p.2)
      (encProd eDesc (encProd eKey eAct)) (encProd eKey eAct) := by
  unfold tagEntry
  have h : ComputableInPolyTime (fun p : Desc × (Key × Act) => arityTag p.1 p.2.1)
      (encProd eDesc (encProd eKey eAct)) eSym := arityTag_poly.comp
    (g := fun p : Desc × (Key × Act) => (p.1, p.2.1))
    (encIn := encProd eDesc (encProd eKey eAct)) (by fun_prop)
  let replace (p : Act × Option ℕ) : Act :=
    ⟨p.1.inputTape, p.1.workTapes, p.2, p.1.state⟩
  have hreplace : ComputableInPolyTime replace (encProd eAct eSym) eAct := by
    unfold replace
    fun_prop
  exact (fst' (snd eDesc _)).prod (hreplace.comp ((snd' (snd eDesc _)).prod h))

private theorem arityTable_poly :
    ComputableInPolyTime arityTable eDesc eDesc := by
  unfold arityTable
  have ht : ComputableInPolyTime (fun d : Desc => d.table.map (tagEntry d)) eDesc
      (encList (encProd eKey eAct)) :=
    mapWith tagEntry_poly id' (by fun_prop)
  fun_prop

private theorem replayTable_poly :
    ComputableInPolyTime (fun p : Desc × Bool => replayTable p.1 p.2)
      (encProd eDesc encBool) eDesc := by
  unfold replayTable
  fun_prop

/-- One machine executes an indexed signed transition with both the description and
the current configuration supplied at run time. -/
private theorem computableInPolyTime_indexedTick :
    ComputableInPolyTime (fun p : Desc × TickInput =>
      indexedTick p.1 p.2.input p.2.current p.2.bit)
      (encProd eDesc eTickInput) (encSum encSign eState) := by
  let enc := encProd eDesc eTickInput
  have hstep (d : Desc × TickInput → Desc) (hd : ComputableInPolyTime d enc eDesc) :
      ComputableInPolyTime (fun p => Universal.step (d p) p.2.input p.2.current.cfg)
        enc (encProd eCfg eSym) := by
    apply computableInPolyTime_step.comp (g := fun p => ((d p, p.2.input), p.2.current.cfg))
    dsimp only [enc] at *
    fun_prop
  have ht := hstep (fun p => arityTable p.1) (arityTable_poly.comp (fst _ _))
  have hr := hstep (fun p => replayTable p.1 p.2.bit)
    (replayTable_poly.comp (g := fun p : Desc × TickInput => (p.1, p.2.bit)) (by
      dsimp only [enc]; fun_prop))
  have ha := allowedIndex_degree.computableInPolyTime.comp
    (g := fun p : Desc × TickInput =>
      ((Universal.step (arityTable p.1) p.2.input p.2.current.cfg).2, p.2.bit))
    (encIn := enc) (by dsimp only [enc] at *; fun_prop)
  have hv := verdict_degree.computableInPolyTime.comp
    (g := fun p : Desc × TickInput => p.2.current.output) (encIn := enc) (by
      dsimp only [enc]; fun_prop)
  have hout : ComputableInPolyTime (fun p : Desc × TickInput => p.2.current.output)
      enc (encList encUnary) := by dsimp only [enc]; fun_prop
  have hnew := (ComputableInDegree.optionToList encUnary).computableInPolyTime.comp
    ((snd eCfg eSym).comp hr)
  have happ : ComputableInPolyTime (fun p : Desc × TickInput =>
      appliedTick (replayTable p.1 p.2.bit) p.2.input p.2.current) enc eState :=
    (((fst eCfg eSym).comp hr).prod (listAppend' hout hnew)).of_enc_eq (fun _ => rfl)
  have hhalt := (ComputableInDegree.inl encSign eState).computableInPolyTime.comp hv
  have hmove := (ComputableInDegree.inr encSign eState).computableInPolyTime.comp happ
  have htest : ComputableInPolyTime (fun p : Desc × TickInput => p.2.current.cfg.state.isSome)
      enc encBool := by dsimp only [enc]; fun_prop
  exact ite htest (ite ha hmove (const (Sum.inl SignType.zero : Sum SignType State))) hhalt

private theorem initial_poly : ComputableInPolyTime initial eDesc eState := by
  have hi := computableInPolyTime_init
  exact (hi.prod (const (encOut := encList encUnary) [])).of_enc_eq (fun _ => rfl)

private abbrev Param := Desc × List ℕ
private abbrev eParam := encProd eDesc (encList encUnary)
private abbrev eRound := encProd (encProd eParam eStatus) encBool

private theorem uniform_scanIndex :
    ComputableInPolyTime (fun p : (Param × Status) × Bool =>
      scanIndex p.1.1.1 p.1.1.2 p.1.2 p.2) eRound eStatus := by
  let tick (p : ((Param × Status) × Bool) × State) : Desc × TickInput :=
    (p.1.1.1.1, ⟨p.1.1.1.2, p.2, p.1.2⟩)
  have ht : ComputableInPolyTime tick (encProd eRound eState) (encProd eDesc eTickInput) := by
    unfold tick
    fun_prop
  apply pad_degree.computableInPolyTime.comp (g := fun p : (Param × Status) × Bool =>
    (p.1.2.elim Sum.inl (fun s => indexedTick p.1.1.1 p.1.1.2 s p.2), p.2))
  apply prod _ (snd _ _)
  apply sumElimWithInput (eg := eRound)
  · fun_prop
  · exact (sumInl encSign eState).comp (snd _ _)
  · exact computableInPolyTime_indexedTick.comp ht

private abbrev eInput := encProd eParam (encList encBool)

private theorem uniform_scanAll :
    ComputableInPolyTime (fun p : Param × List Bool => scanAll p.1.1 (p.1.2, p.2))
      eInput eStatus := by
  let N (p : Param × List Bool) := (eInput p).length
  have hinit := (sumInr encSign eState).comp
    (initial_poly.comp ((fst eDesc (encList encUnary)).comp (fst eParam (encList encBool))))
  apply foldlWith (step := fun (q : Param) s b => scanIndex q.1 q.2 s b)
    (fst _ _) (snd _ _) hinit
    uniform_scanIndex (B := fun p => 200 * (N p + 1) ^ 3)
    (PolyBounded.of_forall_le 200 3 fun _ => le_rfl)
  intro p i _
  let d := p.1.1
  let x := p.1.2
  let bs := p.2.take i
  have hz := within_fold d x bs (.inr (initial d)) 0 (within_start d x)
  have hbound := linear_status_bound d x _ _ hz
  have hlen : descLen d ≤ N p ∧ (encList encUnary x).length + bs.length ≤ N p := by
    have hb := length_le_length_encList encBool p.2
    simp only [N, eInput, eParam, length_encProd, descLen, d, x, bs, List.length_take] at *
    omega
  have hC : statusLinearFactor (descLen d) ≤ 200 * (descLen d + 1) ^ 2 := by
    dsimp only [statusLinearFactor, cfgBound, tapeBound]
    nlinarith [Nat.zero_le ((descLen d) ^ 2)]
  apply hbound.trans
  rw [Nat.zero_add, pow_succ _ 2, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (hC.trans (Nat.mul_le_mul_left 200
    (Nat.pow_le_pow_left (Nat.add_le_add_right hlen.1 1) _))) (Nat.add_le_add_right hlen.2 1)

/-- Uniform polynomial-time signed replay, including all ticks of the supplied guess word.
The table and job are both runtime inputs. -/
private theorem computableInPolyTime_replaySign :
    ComputableInPolyTime (fun p : (Desc × List ℕ) × List Bool => replaySign p.1.1 (p.1.2, p.2))
      (encProd (encProd eDesc (encList encUnary)) (encList encBool)) encSign := by
  unfold replaySign finishScan
  apply sumElimWithInput (eg := eInput) uniform_scanAll
  · exact snd _ _
  · let tick (p : (Param × List Bool) × State) : Desc × TickInput :=
      (p.1.1.1, ⟨p.1.1.2, p.2, false⟩)
    have ht : ComputableInPolyTime tick (encProd eInput eState) (encProd eDesc eTickInput) := by
      unfold tick
      fun_prop
    have h := (sumGetLeft? (computableInPolyTime_indexedTick.comp ht))
    exact (ComputableInDegree.optionGetD encSign SignType.zero).computableInPolyTime.comp h

private theorem binarySymbol_poly :
    ComputableInPolyTime binarySymbol eSym encBool := by
  have h : ComputableInPolyTime (fun a : Option ℕ =>
      decide (a = none) || decide (a = some 0) || decide (a = some 1)) eSym encBool := by
    fun_prop
  apply h.of_enc_eq
  intro a
  rcases a with _ | ⟨_ | _ | v⟩ <;> simp [binarySymbol]

private theorem valid_poly : ComputableInPolyTime valid eDesc encBool := by
  let test (p : Desc × (Key × Act)) :=
    let d := p.1
    let k := p.2.1
    let a := p.2.2
    k.work.length == d.tapes && a.workTapes.length == d.tapes && binarySymbol k.input &&
      k.work.all binarySymbol && binarySymbol a.output &&
      a.workTapes.all (fun w => w.1.all binarySymbol) && (actions d k).length ≤ 2
  have ha : ComputableInPolyTime (fun p : Desc × (Key × Act) => actions p.1 p.2.1)
      (encProd eDesc (encProd eKey eAct)) (encList eAct) :=
    actions_poly.comp (g := fun p : Desc × (Key × Act) => (p.1, p.2.1))
      (encIn := encProd eDesc (encProd eKey eAct)) (by fun_prop)
  have hb := binarySymbol_poly
  have ho : ComputableInPolyTime (fun v : Option (Option ℕ) => v.all binarySymbol)
      (encOption eSym) encBool := by
    apply (hb.comp (ComputableInDegree.optionGetD eSym none).computableInPolyTime).of_enc_eq
    intro v
    cases v <;> rfl
  have htest : ComputableInPolyTime test (encProd eDesc (encProd eKey eAct)) encBool := by
    dsimp only [test]
    fun_prop
  apply (allWith htest (id' (encIn := eDesc)) (list := Desc.table) (by fun_prop)).of_enc_eq
  intro d
  rfl

private def framedDescription (w : List Bool) := decodeDesc (undelimit w)

private theorem framedDescription_poly :
    ComputableInPolyTime framedDescription encBits eDesc :=
  computableInPolyTime_decodeDesc.comp ComputableInPolyTime.undelimit

private theorem canonicalDescription_poly :
    ComputableInPolyTime (fun w => decide (delimit (eDesc (framedDescription w)) <+: w) &&
      valid (framedDescription w)) encBits encBool := by
  have hd := framedDescription_poly
  have hf : ComputableInPolyTime (fun w => delimit (eDesc (framedDescription w))) encBits encBits :=
    (bitsFrame eDesc).comp hd
  have hv := valid_poly.comp hd
  simp only [List.prefix_iff_eq_take]
  fun_prop

/-- The verdict on one indexed guess word, with invalid program descriptions rejected. -/
@[expose] def signedWordVerdict (x bits : List Bool) : SignType :=
  match decode x with
  | none => .zero
  | some d => replaySign d (x.map eBit, bits)

/-- A uniform multitape algorithm for the two input words of the signed verifier. It
validates the framed table before replaying it on the supplied index bits. -/
theorem computableInPolyTime_signedWordVerdict :
    ComputableInPolyTime (fun p : List Bool × List Bool => signedWordVerdict p.1 p.2)
      (encProd encBits encBits) encSign := by
  have harg : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((framedDescription p.1, p.1.map eBit), p.2))
      (encProd encBits encBits) eInput :=
    ((framedDescription_poly.comp (fst _ _)).prod
      (computableInPolyTime_map_eBit.comp (fst _ _))).prod (bitsToList.comp (snd _ _))
  have h := ite (canonicalDescription_poly.comp (fst encBits encBits))
    (computableInPolyTime_replaySign.comp harg) (const SignType.zero)
  apply h.of_enc_eq
  intro p
  dsimp only [Function.comp_apply, signedWordVerdict, decode, framedDescription]
  split_ifs <;> simp_all

end Turing.MultiTapeTM.Universal.Signed
