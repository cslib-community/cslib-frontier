/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Numeric operands of a retained row output

A row-output node uses the ordinary numeric schedule. Internal operands retain their numeric
node, slot, and place. Leaves read a clamped coordinate at the selected ordinal or read the
same row's padded rank. A caller supplies the unary numeric cap and preserves the row context
across arithmetic calls. The cap can grow with the requested output place.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {e : NumExpr RowOutputInput} {K : ℕ}

/-- The arithmetic context and the retained entry selected by the score reader. -/
structure RowOutputRegisters (e : NumExpr RowOutputInput) where
  /-- The node, digit places, and unary cap supplied by the numeric schedule. -/
  numeric : e.ScheduleContext
  /-- The retained entry ordinal in the current group. -/
  ordinal : ℕ

/-- Frame the schedule context before the binary retained ordinal. -/
enc_structure encRowOutputRegisters (e : NumExpr RowOutputInput) : RowOutputRegisters e where
  numeric : (encScheduleContext e), ordinal : encNat

/-- An arithmetic operand or a leaf call to the existing shared row evaluator. -/
abbrev RowOutputRequest (e : NumExpr RowOutputInput) (K : ℕ) := Option e.OperandCall ⊕ Route K

/-- Tag a numeric operand, including its idle request, separately from a shared row route. -/
abbrev encRowOutputRequest (e : NumExpr RowOutputInput) (K : ℕ) :
    RowOutputRequest e K ↪ List Bool :=
  encSum (encScheduledRequest e) (encRoute K)

/-- Keep numeric operands on the same schedule and send leaf requests to the row evaluator. -/
@[expose] def rowOutputAsk (ordinal : ℕ) (request : Option e.OperandCall) :
    RowOutputRequest e K :=
  request.elim (.inl none) fun r =>
    r.node.val.leaf?.elim (.inl (some r)) fun i => .inr (rowOutputLeafRoute ordinal i r.place)

private theorem rowOutputAsk_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (fun x : ℕ × Option e.OperandCall => rowOutputAsk x.1 x.2)
      (encPair encNat (encScheduledRequest e)) (encRowOutputRequest e K)
      fun x => (encPair encNat (encScheduledRequest e) x).length := by
  let operand := encOperandCall e
  let out := encRowOutputRequest e K
  let req := snd encNat operand
  have digit := encOperandCall_place_budget e req
  have node := encOperandCall_node_budget e req
  have ordinal := budget_optionSome (fst encNat operand)
  have clamp (signal : Fin 2) := budget_clampedReadRoute (K := K) ordinal
    (encRowSignalRead_mk_budget (budget_const signal) digit) (currentGroup := true)
  have rank := budget_finalRankRoute (K := K) false digit
  have isLeaf := budget_finite (encC := encBool)
    (fun n : e.ScheduledNode => n.val.leaf?.isSome) node
  have isRank := budget_finite (encC := encBool)
    (fun n : e.ScheduledNode => decide (n.val.leaf? = some .rank)) node
  have isSecond := budget_finite (encC := encBool)
    (fun n : e.ScheduledNode => decide (n.val.leaf? = some .second)) node
  let arithmetic := budget_sumInl (encC := encRoute K) (budget_optionSome req)
  let leaf := budget_sumInr (encB := encScheduledRequest e)
    (budget_ite isRank rank (budget_ite isSecond (clamp 1) (clamp 0)))
  refine (optionElimSnd (budget_const (encB := out) (.inl none))
    (budget_ite isLeaf leaf arithmetic)).of_enc_eq ?_
  rintro ⟨ordinal, _ | r⟩
  · rfl
  · cases h : r.node.val.leaf? with
    | none => simp [out, encRowOutputRequest, rowOutputAsk, h]
    | some label => cases label <;> simp [out, encRowOutputRequest, rowOutputAsk,
        rowOutputLeafRoute, h]

private def decodeRowOutput (r : Reply K) : Dig := r.elim (fun _ => zeroDig) id

private theorem decodeRowOutput_space (K : ℕ) :
    ComputableInSpace (decodeRowOutput (K := K)) (encReply K) encDig
      fun r => (encReply K r).length :=
  sumElim (budget_const (encIn := encFinite (DescriptorTerminal.Reply K)) zeroDig)
    (budget_id (.refl _))

/-- Run one node of the row output. Use `ScheduleContext.root` for the first node,
then replay each internal request with `ScheduleContext.step`. -/
def rowOutputProc (K : ℕ) (node : e.ScheduledNode) :
    Proc (encRowOutputRegisters e) (encRowOutputRequest e K) (encReply K) (encReply K) :=
  let registers := encRowOutputRegisters e
  let input := budget_id (enc := registers) (.refl _)
  let args := encScheduledRequest e
  let controls := (ScheduleContext.proc node).comap RowOutputRegisters.numeric
    (encRowOutputRegisters_numeric_budget e input)
  let ask := budget_comp_linear (rowOutputAsk_space e K)
    (budget_prod (encRowOutputRegisters_ordinal_budget e (fst registers args)) (snd registers args))
  let mapped := (controls.mapAsk (fun x => rowOutputAsk x.1.ordinal x.2) ask).mapAns
    decodeRowOutput (decodeRowOutput_space K)
  mapped.map (Sum.inr ∘ Prod.snd)
    (budget_sumInr (encB := encFinite (DescriptorTerminal.Reply K)) (snd registers encDig))

/-- The shared requests give exactly the numeric interpreter's digit, including the
chosen signed representation and the state returned by the operand reads. -/
theorem run_rowOutputProc {S : Type} (node : e.ScheduledNode) (p : RowOutputRegisters e)
    (hleaf : node.val.leaf? = none) (ht : p.numeric.place ≤ p.numeric.cap)
    (ho : p.numeric.outer ≤ p.numeric.cap) (digit : RowOutputInput → ℕ → S → Dig × S)
    (oracle : RowOutputRequest e K → S → Reply K × S) (s : S)
    (hread : ∀ q live,
      oracle (rowOutputAsk p.ordinal q) live =
        (ScheduledNode.answer node p.numeric.place p.numeric.outer digit q live).map Sum.inr id) :
    ((rowOutputProc K node).script p).run oracle s =
      (NumCtx.run digit ⟨node.val, p.numeric.place, p.numeric.outer⟩ s).map Sum.inr id := by
  let read (q : RowOutputRequest e K) (live : S) := (oracle q live).map decodeRowOutput id
  simp only [rowOutputProc, Proc.script_map, Script.run_bind]
  rw [Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
  change (let result := (((ScheduleContext.proc node).script p.numeric).mapAsk
    (rowOutputAsk p.ordinal)).run read s
    ((.inr result.1 : Reply K), result.2)) = _
  have hdecode (q : Option e.OperandCall) (live : S) :
      read (rowOutputAsk p.ordinal q) live =
        ScheduledNode.answer node p.numeric.place p.numeric.outer digit q live := by
    change (oracle (rowOutputAsk p.ordinal q) live).map decodeRowOutput id = _
    rw [hread]
    rfl
  rw [Proc.run_mapAsk (rowOutputAsk p.ordinal) _ hdecode,
    ScheduleContext.run_proc node p.numeric hleaf ht ho]
  rfl

/-- A tighter cap with room for both places gives the same saved row requests. -/
theorem rowOutputProc_saves_setCap {n : e.ScheduledNode} {p : RowOutputRegisters e}
    {bound : ℕ} {z : (rowOutputProc K n).Z} {q : RowOutputRequest e K}
    (ht : p.numeric.place ≤ p.numeric.cap) (hk : p.numeric.outer ≤ p.numeric.cap)
    (ht' : p.numeric.place ≤ bound) (hk' : p.numeric.outer ≤ bound) :
    (rowOutputProc K n).Saves {p with numeric := {p.numeric with cap := bound}} z q ↔
      (rowOutputProc K n).Saves p z q := by
  change (∃ r, (ScheduleContext.proc n).Saves {p.numeric with cap := bound} z r ∧
    q = rowOutputAsk p.ordinal r) ↔
      (∃ r, (ScheduleContext.proc n).Saves p.numeric z r ∧ q = rowOutputAsk p.ordinal r)
  exact exists_congr fun r => and_congr
    (ScheduleContext.saves_setCap (n := n) (z := z) (q := r) ht hk ht' hk') Iff.rfl

/-- Each routed call retains the numeric child and its cap witness. The local encoded
frame and request cost is linear in the numeric cap and the length of the selected ordinal.
The numeric frame also retains the original clock charge for a present operand. -/
theorem rowOutputProc_saves (e : NumExpr RowOutputInput) (K : ℕ) :
    ∃ C : ℕ, ∀ {p : RowOutputRegisters e} {n : e.ScheduledNode}
      {q : RowOutputRequest e K} {z : (rowOutputProc K n).Z},
      p.numeric.Legal p.numeric.cap (gapBound e) → p.numeric.node = some n →
      (rowOutputProc K n).Saves p z q →
      ∃ source : Option e.OperandCall, q = rowOutputAsk p.ordinal source ∧
        (p.numeric.step source).Legal p.numeric.cap (gapBound e) ∧
        (p.numeric.step source).rank < p.numeric.rank ∧
        (∀ operand : e.OperandCall, source = some operand →
          let caller : NumCtx RowOutputInput := ⟨n.val, p.numeric.place, p.numeric.outer⟩
          let child := operand.context caller
          ((rowOutputProc K n).enc z).length + 64 * child.clock ≤
            n.val.slack + 64 * caller.clock ∧
            max child.place child.clock ≤ caller.clock + n.val.gap) ∧
        ((rowOutputProc K n).enc z).length + 2 * (encRowOutputRequest e K q).length + 1 ≤
          C * (p.numeric.cap + (encNat p.ordinal).length + 1) := by
  obtain ⟨B, hB⟩ := ScheduleContext.saved_call_charge e
  obtain ⟨D, hD⟩ := (rowOutputAsk_space e K).length_le
  let C₀ := 69 + B
  let C := (2 * D + 1) * C₀
  refine ⟨C, fun {p n q z} hp hn hs => ?_⟩
  change ∃ r, (ScheduleContext.proc n).Saves p.numeric z r ∧ q = rowOutputAsk p.ordinal r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  obtain ⟨hlegal, hdepth, hsize⟩ := hB hp hn hr
  let budget := p.numeric.cap + (encNat p.ordinal).length + 1
  have hroom : 66 * p.numeric.cap + B + 1 ≤ C₀ * budget := by
    have hb : 1 ≤ budget := by omega
    have hcap : p.numeric.cap ≤ budget := by dsimp [budget]; omega
    simp only [C₀, Nat.add_mul]
    have hb' := Nat.mul_le_mul_left B hb
    simp only [Nat.mul_one] at hb'
    omega
  have hencoded : (encPair encNat (encScheduledRequest e) (p.ordinal, r)).length + 1 ≤
      C₀ * budget := by
    rw [length_encPair]
    have hlen : 2 * (encNat p.ordinal).length + ((encScheduledRequest e) r).length + 2 ≤
        68 * budget + B := by
      dsimp only [budget]
      omega
    have hb : B ≤ B * budget := Nat.le_mul_of_pos_right _ (by dsimp [budget]; omega)
    simp only [C₀, Nat.add_mul]
    omega
  have hreq : (encRowOutputRequest e K (rowOutputAsk p.ordinal r)).length ≤ D * (C₀ * budget) :=
    (hD (p.ordinal, r)).trans (Nat.mul_le_mul_left D hencoded)
  refine ⟨r, rfl, hlegal, hdepth, ?_, ?_⟩
  · intro operand he
    subst r
    exact ScheduleContext.saved_call_clock hp.2.1 hp.2.2.1 hr
  change ((ScheduleContext.proc n).enc z).length +
    2 * (encRowOutputRequest e K (rowOutputAsk p.ordinal r)).length + 1 ≤ C * budget
  have hframe := (Nat.add_le_add_right hsize 1).trans hroom
  simp only [C, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Enter the expression at the requested digit place, with room for its fixed numeric
lookahead. The retained ordinal is carried separately from the arithmetic schedule. -/
def rowOutputRoot (e : NumExpr RowOutputInput) (ordinal place : ℕ) : RowOutputRegisters e :=
  ⟨ScheduleContext.root e (place + e.height * gapBound e) place, ordinal⟩

/-- The score reader can build the root from the selected ordinal and a unary place. -/
theorem budget_rowOutputRoot (e : NumExpr RowOutputInput) {α : Type} {enc : α ↪ List Bool}
    {S : α → ℕ} {ordinal place : α → ℕ}
    (hordinal : ComputableInSpace ordinal enc encNat S)
    (hplace : ComputableInSpace place enc encUnary S) :
    ComputableInSpace (fun x => rowOutputRoot e (ordinal x) (place x))
      enc (encRowOutputRegisters e) S :=
  encRowOutputRegisters_mk_budget e
    (ScheduleContext.budget_root e (ScheduleContext.budget_rootCap e hplace)
      (budget_unaryToNat hplace)) hordinal

/-- The root's unary cap includes the clock required for every scheduled level. -/
theorem rowOutputRoot_legal (e : NumExpr RowOutputInput) (ordinal place : ℕ) :
    let p := (rowOutputRoot e ordinal place).numeric
    p.Legal p.cap (gapBound e) :=
  ScheduleContext.root_legal e le_rfl

/-- At the root, restoring operands give exactly the prescribed row-output digit.
The internal operands are answered at their reconstructed contexts. Each leaf reads
its supplied clamped coordinate or padded rank at the requested digit place. -/
theorem run_rowOutputRoot {S ι : Type} (e : NumExpr RowOutputInput) (K : ℕ)
    (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (count : ℕ) (endpoint : Option ι)
    (ordinal place : ℕ)
    (hleaf : (NumNode.main e).leaf? = none)
    (oracle : RowOutputRequest e K → S → Reply K × S) (s : S) :
    let root : e.ScheduledNode := ⟨.main e, e.main_mem_nodes⟩
    let digit := x.rowOutputOperand pos K count endpoint
    (∀ q live, oracle (rowOutputAsk ordinal q) live =
      (ScheduledNode.answer root place 0 (fun i j u => (digit i j, u)) q live).map Sum.inr id) →
    ((rowOutputProc K root).script (rowOutputRoot e ordinal place)).run oracle s =
      (.inr (x.rowOutputDigits e pos K count endpoint place), s) := by
  intro root digit hread
  have h := run_rowOutputProc root (rowOutputRoot e ordinal place) hleaf
    (Nat.le_add_right ..) (Nat.zero_le _) (fun i j live => (digit i j, live)) oracle s hread
  rw [h]
  change (NumCtx.run (fun i j live => (digit i j, live)) ⟨.main e, place, 0⟩ s).map
    Sum.inr id = _
  rw [NumCtx.run_eq_dig digit (fun _ _ => rfl)]
  rfl

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack

end
