/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# PLS-completeness of CircuitFlip

An instance is a feedback-free Boolean circuit with several output bits, read as a binary
natural number. A solution is an input whose cost cannot be lowered by changing one bit.
This is the setting of FLIP in Johnson, Papadimitriou, and Yannakakis's *How Easy Is Local
Search?*, §3, pp. 86–87, Theorem 1. Here the circuit basis includes constants, the most
significant output bit comes first, and hardness is for the library's `SearchReducible`.
No equivalence with the paper's exact circuit and reduction models is claimed.

The hardness proof uses a direct variant of the paper's simulation. A selector chooses the active
register; the other register is charged for each disagreement with the active register's
designated neighbor. At an optimum the registers agree with this prescription, and toggling the
selector then rules out any strict improvement of the active register. The active cost has
coefficient `n + 1`, so a unit decrease outweighs all `n` possible disagreements.

## Main results

* `Cslib.Complexity.CircuitFlip_mem_PLS`: scanning the single-bit neighbors is polynomial time.
* `Cslib.Complexity.LocalOpt_searchReducible_CircuitFlip`: compile the two-register cost into a
  circuit and decode any local optimum to a `LocalOpt` solution.
* `Cslib.Complexity.CircuitFlip_searchComplete`: CircuitFlip is `PLS`-complete.

## References

* [D. S. Johnson, C. H. Papadimitriou, M. Yannakakis, *How easy is local
  search?*][JohnsonPapadimitriouYannakakis1988]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-- A well-formed, acyclic De Morgan circuit whose output word represents the cost. -/
structure CircuitFlipInstance where
  /-- Number of bits in each candidate solution. -/
  inputWidth : ℕ
  /-- Number of bits in the circuit's binary score. -/
  outputWidth : ℕ
  /-- Cost circuit with the indicated input and output widths. -/
  circuit : Circuit signature inputWidth outputWidth

/-- Encode both widths in unary, followed by the topological circuit code. -/
enc_structure encCircuitFlip : CircuitFlipInstance where
  inputWidth : encUnary, outputWidth : encUnary,
  circuit : (fun c : Circuit signature inputWidth outputWidth => encCode c.code)
    using (encCode.injective.comp Circuit.code_injective)

namespace CircuitFlip

/-- The score is the binary value of the output word, most significant bit first. -/
@[expose] def cost (inst : CircuitFlipInstance) (u : List Bool) : ℕ :=
  binaryValue (evalCircuitOutputs inst.circuit.code u)

/-- Toggle input bit `i` (zero-based). An out-of-bounds index leaves the word unchanged. -/
@[expose] def flipInput (u : List Bool) (i : ℕ) : List Bool :=
  u.set i (!(u.getD i false))

private theorem length_flipInput (u : List Bool) (i : ℕ) : (flipInput u i).length = u.length :=
  List.length_set

private theorem flipInput_zero (b : Bool) (u : List Bool) :
    flipInput (b :: u) 0 = (!b) :: u := by
  simp only [flipInput, List.getD_cons_zero, List.set_cons_zero]

private theorem flipInput_succ (b : Bool) (u : List Bool) (i : ℕ) :
    flipInput (b :: u) (i + 1) = b :: flipInput u i := by
  simp only [flipInput, List.getD_cons_succ, List.set_cons_succ]

private theorem computableInPolyTime_flipInput {α : Type} {enc : α ↪ List Bool}
    {u : α → List Bool} {i : α → ℕ}
    (hu : ComputableInPolyTime u enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => flipInput (u a) (i a)) enc encBits := by
  unfold flipInput
  polytime

end CircuitFlip

/-- Circuit FLIP: find a fixed-width input of a Boolean circuit whose score is no higher than
the score obtained by flipping any single input bit. -/
@[expose] def CircuitFlip (inst : CircuitFlipInstance) (u : List Bool) : Prop :=
  u.length = inst.inputWidth ∧
    ∀ i < inst.inputWidth,
      CircuitFlip.cost inst u ≤ CircuitFlip.cost inst (CircuitFlip.flipInput u i)

namespace CircuitFlip

private def improves (p : CircuitFlipInstance × List Bool) (i : ℕ) : Bool :=
  decide (cost p.1 (flipInput p.2 i) < cost p.1 p.2)

/-- Flip the first input bit whose flip strictly lowers the cost, or keep the input if there is
no such bit. Indices are scanned in increasing order. -/
def improve (p : CircuitFlipInstance × List Bool) : List Bool :=
  ((List.range p.1.inputWidth).find? (improves p)).elim p.2 (flipInput p.2)

/-- The move preserves the input word's length. -/
theorem length_improve (p : CircuitFlipInstance × List Bool) :
    (improve p).length = p.2.length := by
  unfold improve
  cases (List.range p.1.inputWidth).find? (improves p)
  · rfl
  · exact length_flipInput _ _

/-- On the input cube, the move returns the same word at a local optimum and otherwise returns
a single-bit flip of strictly lower cost. -/
theorem improve_spec (inst : CircuitFlipInstance) (u : List Bool)
    (hu : u.length = inst.inputWidth) :
    (CircuitFlip inst u ∧ improve (inst, u) = u) ∨
      ∃ i < inst.inputWidth, improve (inst, u) = flipInput u i ∧
        cost inst (flipInput u i) < cost inst u := by
  cases h : (List.range inst.inputWidth).find? (improves (inst, u)) with
  | none =>
    refine Or.inl ⟨⟨hu, fun i hi => ?_⟩, ?_⟩
    · simpa only [improves, decide_eq_true_eq, not_lt] using
        List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    · rw [improve, h]
      rfl
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hlt : cost inst (flipInput u i) < cost inst u := by
      simpa only [improves, decide_eq_true_eq] using List.find?_some h
    refine Or.inr ⟨i, hi, ?_, hlt⟩
    rw [improve, h]
    rfl

private theorem eq_localOptRel :
    CircuitFlip = localOptRel CircuitFlipInstance.inputWidth improve (fun p => cost p.1 p.2) := by
  funext inst u
  apply propext
  simp only [CircuitFlip, localOptRel]
  apply and_congr_right
  intro hu
  rcases improve_spec inst u hu with ⟨hopt, heq⟩ | ⟨i, hi, heq, hlt⟩
  · rw [heq]
    exact iff_of_true hopt.2 (le_refl _)
  · rw [heq]
    exact iff_of_false (fun hall => hlt.not_ge (hall i hi)) hlt.not_ge

private theorem instanceCode_polyTime :
    ComputableInPolyTime (fun inst => inst.circuit.code) encCircuitFlip encCode :=
  (encCircuitFlip_circuit_polyTime id').of_enc_eq (fun _ => rfl)

/-- Evaluating the native optimization cost of a runtime-supplied CircuitFlip circuit is
polynomial time. -/
theorem cost_polyTime :
    ComputableInPolyTime (fun p : CircuitFlipInstance × List Bool => cost p.1 p.2)
      (encProd encCircuitFlip encBits) encNat := by
  have hc := instanceCode_polyTime
  polytime [cost]

/-- Scanning the single-bit neighbors for a strict improvement takes polynomial time. -/
theorem improve_polyTime :
    ComputableInPolyTime improve (encProd encCircuitFlip encBits) encBits := by
  let encP := encProd encCircuitFlip encBits
  have hcost := cost_polyTime
  have hflip : ComputableInPolyTime
      (fun p : (CircuitFlipInstance × List Bool) × ℕ => flipInput p.1.2 p.2)
      (encProd encP encUnary) encBits := by
    apply computableInPolyTime_flipInput <;> polytime
  have htest : ComputableInPolyTime (fun p : (CircuitFlipInstance × List Bool) × ℕ =>
      improves p.1 p.2) (encProd encP encUnary) encBool := by
    polytime [improves]
  polytime [improve]

private def complementedMoveWord (p : CircuitFlipInstance × List Bool) : List Bool :=
  (evalCircuitOutputs p.1.circuit.code p.2).map Bool.not ++ improve p

private theorem length_costWord (inst : CircuitFlipInstance) (u : List Bool) :
    (evalCircuitOutputs inst.circuit.code u).length = inst.outputWidth := by
  simp only [evalCircuitOutputs, evalOutputs, List.length_map, Circuit.code, List.length_ofFn]

private theorem complementedMoveWord_polyTime :
    ComputableInPolyTime complementedMoveWord (encProd encCircuitFlip encBits) encBits := by
  let encP := encProd encCircuitFlip encBits
  have heval := computableInPolyTime_evalCircuitOutputs
    (instanceCode_polyTime.comp (fst encCircuitFlip encBits)) (snd encCircuitFlip encBits)
  exact bitsAppend (bitsMapWithInput (f := fun _ => Bool.not) heval
    (bool_not.comp (snd encP encBool))) improve_polyTime

private theorem length_complementedMoveWord (inst : CircuitFlipInstance) (u : List Bool) :
    (complementedMoveWord (inst, u)).length = inst.outputWidth + u.length := by
  simp only [complementedMoveWord, List.length_append, List.length_map,
    length_costWord, length_improve]

private theorem binaryValue_map_not_add (u : List Bool) :
    binaryValue (u.map Bool.not) + binaryValue u + 1 = 2 ^ u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.map_cons, binaryValue_cons, binaryValue_cons, List.length_cons, List.length_map,
      pow_succ]
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, zero_add] <;> omega

private def paddedComplementedMoveWord (scoreWidth : CircuitFlipInstance → ℕ)
    (p : CircuitFlipInstance × List Bool) : List Bool :=
  List.replicate (scoreWidth p.1 - p.1.outputWidth) true ++
    complementedMoveWord (p.1, p.2.take p.1.inputWidth) ++ p.2.drop p.1.inputWidth

private theorem paddedComplementedMoveWord_polyTime {scoreWidth : CircuitFlipInstance → ℕ}
    (hs : ComputableInPolyTime scoreWidth encCircuitFlip encUnary) :
    ComputableInPolyTime (paddedComplementedMoveWord scoreWidth)
      (encProd encCircuitFlip encBits) encBits := by
  have hi := fst encCircuitFlip encBits
  have hu := snd encCircuitFlip encBits
  have hn := encCircuitFlip_inputWidth_polyTime hi
  have hm := encCircuitFlip_outputWidth_polyTime hi
  have hpad := (bitsReplicate true).comp (unary_sub' (hs.comp hi) hm)
  have hbody := complementedMoveWord_polyTime.comp (hi.prod (bitsTakeWithInput hu hn))
  exact bitsAppend (bitsAppend hpad hbody) (bitsDropWithInput hu hn)

private theorem paddedScore_value (inst : CircuitFlipInstance) (u : List Bool) (scoreWidth : ℕ)
    (hs : inst.outputWidth ≤ scoreWidth) :
    binaryValue (List.replicate (scoreWidth - inst.outputWidth) true ++
        (evalCircuitOutputs inst.circuit.code u).map Bool.not) + cost inst u + 1 =
      2 ^ scoreWidth := by
  let w := evalCircuitOutputs inst.circuit.code u
  let padding := List.replicate (scoreWidth - inst.outputWidth) false
  have hnot : padding.map Bool.not = List.replicate (scoreWidth - inst.outputWidth) true := by
    simp only [padding, List.map_replicate, Bool.not_false]
  have hlen : (padding ++ w).length = scoreWidth := by
    simp only [padding, List.length_append, List.length_replicate, w, length_costWord]
    omega
  have h := binaryValue_map_not_add (padding ++ w)
  rw [List.map_append, hnot, hlen] at h
  simpa only [padding, binaryValue_replicate_false_append, w, cost] using h

/-- Compile a maximization score followed by the move on the native prefix. The score width must
fit the native output, and input bits beyond the native width are copied unchanged. The prefix
is a native candidate when the supplied input width is at least the native input width. -/
theorem exists_uniformPaddedComplementedMove
    {inputWidth scoreWidth : CircuitFlipInstance → ℕ}
    (hn : ComputableInPolyTime inputWidth encCircuitFlip encUnary)
    (hs : ComputableInPolyTime scoreWidth encCircuitFlip encUnary)
    (hscore : ∀ inst, inst.outputWidth ≤ scoreWidth inst) :
    ∃ circuits : (inst : CircuitFlipInstance) →
        Circuit signature (inputWidth inst) (scoreWidth inst + inputWidth inst),
      ComputableInPolyTime (fun inst => (circuits inst).code) encCircuitFlip encCode ∧
      ∀ inst u, u.length = inputWidth inst →
        let result := evalCircuitOutputs (circuits inst).code u
        result.drop (scoreWidth inst) =
          improve (inst, u.take inst.inputWidth) ++ u.drop inst.inputWidth ∧
        binaryValue (result.take (scoreWidth inst)) + cost inst (u.take inst.inputWidth) + 1 =
          2 ^ scoreWidth inst := by
  have hlen (inst : CircuitFlipInstance) (u : List Bool) (hu : u.length = inputWidth inst) :
      (paddedComplementedMoveWord scoreWidth (inst, u)).length =
        scoreWidth inst + inputWidth inst := by
    simp only [paddedComplementedMoveWord, List.length_append, List.length_replicate,
      length_complementedMoveWord, List.length_take, List.length_drop, hu]
    have := hscore inst
    omega
  obtain ⟨circuits, _, hcode, _, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    hn (unary_add' hs hn) (paddedComplementedMoveWord_polyTime hs) hlen
  refine ⟨circuits, hcode, fun inst u hu => ?_⟩
  dsimp only
  rw [heval inst u hu]
  let head := List.replicate (scoreWidth inst - inst.outputWidth) true ++
    (evalCircuitOutputs inst.circuit.code (u.take inst.inputWidth)).map Bool.not
  let move := improve (inst, u.take inst.inputWidth) ++ u.drop inst.inputWidth
  have hword : paddedComplementedMoveWord scoreWidth (inst, u) = head ++ move := by
    simp only [paddedComplementedMoveWord, complementedMoveWord, head, move, List.append_assoc]
  have hhead : head.length = scoreWidth inst := by
    simp only [head, List.length_append, List.length_replicate, List.length_map, length_costWord]
    have := hscore inst
    omega
  rw [hword, List.drop_left' hhead, List.take_left' hhead]
  exact ⟨rfl, paddedScore_value inst _ _ (hscore inst)⟩

/-- A padded move is stationary exactly when its original prefix solves CircuitFlip. -/
theorem paddedMove_fixed_iff (inst : CircuitFlipInstance) (u : List Bool)
    (hu : inst.inputWidth ≤ u.length) :
    improve (inst, u.take inst.inputWidth) ++ u.drop inst.inputWidth = u ↔
      CircuitFlip inst (u.take inst.inputWidth) := by
  let v := u.take inst.inputWidth
  have hv : v.length = inst.inputWidth := by
    rw [List.length_take, Nat.min_eq_left hu]
  have hm : (improve (inst, v)).length = inst.inputWidth := (length_improve _).trans hv
  rcases improve_spec inst v hv with ⟨hopt, heq⟩ | ⟨i, hi, heq, hlt⟩
  · exact iff_of_true (by rw [heq]; exact List.take_append_drop _ _) hopt
  · refine iff_of_false (fun h => ?_) (fun h => hlt.not_ge (h.2 i hi))
    have hmove := congrArg (List.take inst.inputWidth) h
    rw [List.take_left' hm] at hmove
    rw [← heq, hmove] at hlt
    exact (lt_irrefl _) hlt

end CircuitFlip

open CircuitFlip in
/-- The cost circuit can be evaluated on each input obtained by a single-bit flip. The first
strictly improving input, or the original input if none exists, gives the `PLS` neighbor map. -/
theorem CircuitFlip_mem_PLS : CircuitFlip ∈ PLS encCircuitFlip := by
  have hw : ComputableInPolyTime CircuitFlipInstance.inputWidth encCircuitFlip encUnary := by
    polytime
  rw [eq_localOptRel]
  exact localOptRel_mem_PLS hw improve_polyTime cost_polyTime
    (fun a u hu => (length_improve (a, u)).trans hu)

namespace CircuitFlip

private theorem isTotalSearch : IsTotalSearch CircuitFlip := by
  rw [eq_localOptRel]
  exact isTotalSearch_localOptRel fun a u hu => (length_improve (a, u)).trans hu

/-! The two-register cost on ordinary bit strings, before circuit compilation. -/

private def mismatches (u v : List Bool) : ℕ := (u.zipWith (· != ·) v).count true

private theorem mismatches_le (u v : List Bool) : mismatches u v ≤ u.length :=
  List.count_le_length.trans (by rw [List.length_zipWith]; exact min_le_left _ _)

private theorem mismatches_cons (b c : Bool) (u v : List Bool) :
    mismatches (b :: u) (c :: v) = mismatches u v + if b = c then 0 else 1 := by
  cases b <;> cases c <;> simp [mismatches]

private theorem mismatches_self (u : List Bool) : mismatches u u = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [mismatches_cons, ih]

private theorem exists_flip_lt_mismatches {u v : List Bool}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ i < u.length, mismatches (flipInput u i) v < mismatches u v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at hlen
    | cons c v =>
      by_cases hbc : b = c
      · subst c
        have huv : u.length = v.length := Nat.add_right_cancel hlen
        obtain ⟨i, hi, hlt⟩ := ih huv (fun h => hne (congrArg (b :: ·) h))
        refine ⟨i + 1, by simpa only [List.length_cons] using Nat.succ_lt_succ hi, ?_⟩
        simpa [flipInput_succ, mismatches_cons] using hlt
      · have hnot : (!b) = c := by cases b <;> cases c <;> simp_all
        exact ⟨0, Nat.zero_lt_succ _, by simp [flipInput_zero, mismatches_cons, hnot, hbc]⟩

private def readRegister (n : ℕ) (right : Bool) (w : List Bool) : List Bool :=
  if right then w.tail.drop n else w.tail.take n

private def activeRegister (n : ℕ) (w : List Bool) : List Bool :=
  readRegister n (w.headD false) w

private def registerCost (n : ℕ) (N : List Bool → List Bool) (C : List Bool → ℕ)
    (w : List Bool) : ℕ :=
  let u := activeRegister n w
  (n + 1) * C u + mismatches (readRegister n (!(w.headD false)) w) (N u)

private def pack (right : Bool) (u v : List Bool) : List Bool :=
  if right then true :: (v ++ u) else false :: (u ++ v)

private theorem readRegister_pack {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (right r : Bool) :
    readRegister n r (pack right u v) = if r = right then u else v := by
  cases right <;> cases r
  · exact List.take_left' hu
  · exact List.drop_left' hu
  · exact List.take_left' hv
  · exact List.drop_left' hv

private theorem headD_pack (right : Bool) (u v : List Bool) :
    (pack right u v).headD false = right := by cases right <;> rfl

private theorem activeRegister_pack {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (right : Bool) :
    activeRegister n (pack right u v) = u := by
  rw [activeRegister, headD_pack, readRegister_pack hu hv, ite_eq_left (rfl : right = right)]

private theorem registerCost_pack {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (right : Bool)
    (N : List Bool → List Bool) (C : List Bool → ℕ) :
    registerCost n N C (pack right u v) = (n + 1) * C u + mismatches v (N u) := by
  have hn : (!right) ≠ right := by cases right <;> decide
  simp only [registerCost, activeRegister_pack hu hv, headD_pack,
    readRegister_pack hu hv, ite_eq_right hn]

private theorem flipInput_append_left {i : ℕ} {u v : List Bool} (hi : i < u.length) :
    flipInput (u ++ v) i = flipInput u i ++ v := by
  simp only [flipInput, List.getD_append _ _ _ _ hi, List.set_append_left _ _ hi]

private theorem flipInput_append_right {i : ℕ} {u v : List Bool} (hi : u.length ≤ i) :
    flipInput (u ++ v) i = u ++ flipInput v (i - u.length) := by
  simp only [flipInput, List.getD_append_right _ _ _ _ hi, List.set_append_right _ _ hi]

private theorem flipInput_pack_control (right : Bool) (u v : List Bool) :
    flipInput (pack right u v) 0 = pack (!right) v u := by
  cases right
  · exact flipInput_zero false (u ++ v)
  · exact flipInput_zero true (v ++ u)

private theorem flipInput_pack_inactive {n i : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (hi : i < n) (right : Bool) :
    ∃ j < 2 * n + 1, flipInput (pack right u v) j = pack right u (flipInput v i) := by
  cases right
  · refine ⟨n + i + 1, by omega, ?_⟩
    simp only [pack, Bool.false_eq_true, ↓reduceIte, flipInput_succ,
      flipInput_append_right (show u.length ≤ n + i by omega), hu, Nat.add_sub_cancel_left]
  · refine ⟨i + 1, by omega, ?_⟩
    simp only [pack, ↓reduceIte, flipInput_succ, flipInput_append_left (hv ▸ hi)]

private theorem localOpt_of_pack {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (right : Bool)
    {N : List Bool → List Bool} {C : List Bool → ℕ}
    (hN : ∀ y, y.length = n → (N y).length = n)
    (hmin : ∀ i < 2 * n + 1, registerCost n N C (pack right u v) ≤
      registerCost n N C (flipInput (pack right u v) i)) :
    C u ≤ C (N u) := by
  have hagree : v = N u := by
    by_contra hne
    obtain ⟨i, hi, hlt⟩ := exists_flip_lt_mismatches (hv.trans (hN u hu).symm) hne
    obtain ⟨j, hj, heq⟩ := flipInput_pack_inactive hu hv (hi.trans_eq hv) right
    have h := hmin j hj
    rw [heq, registerCost_pack hu hv, registerCost_pack hu ((length_flipInput v i).trans hv)] at h
    omega
  by_contra hle
  have h := Nat.lt_of_not_ge hle
  have hbase := hmin 0 (by omega)
  rw [flipInput_pack_control, registerCost_pack hu hv, registerCost_pack hv hu,
    ← hagree, mismatches_self, Nat.add_zero] at hbase
  have hgap := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h)
  rw [← hagree, Nat.mul_succ] at hgap
  have hbound := (mismatches_le u (N v)).trans_eq hu
  omega

private theorem localOpt_of_registerCost {n : ℕ} {w : List Bool} (hw : w.length = 2 * n + 1)
    {N : List Bool → List Bool} {C : List Bool → ℕ}
    (hN : ∀ y, y.length = n → (N y).length = n)
    (hmin : ∀ i < 2 * n + 1, registerCost n N C w ≤ registerCost n N C (flipInput w i)) :
    (activeRegister n w).length = n ∧
      C (activeRegister n w) ≤ C (N (activeRegister n w)) := by
  cases w with
  | nil => simp at hw
  | cons b w =>
    let l := w.take n
    let r := w.drop n
    have hl : l.length = n := by
      simp only [l, List.length_take]
      simp only [List.length_cons] at hw
      omega
    have hr : r.length = n := by
      simp only [r, List.length_drop]
      simp only [List.length_cons] at hw
      omega
    have hsplit : l ++ r = w := List.take_append_drop _ _
    cases b
    · have hp : pack false l r = false :: w := congrArg (false :: ·) hsplit
      rw [← hp, activeRegister_pack hl hr]
      refine ⟨hl, localOpt_of_pack hl hr false hN ?_⟩
      simpa only [hp] using hmin
    · have hp : pack true r l = true :: w := congrArg (true :: ·) hsplit
      rw [← hp, activeRegister_pack hr hl]
      refine ⟨hr, localOpt_of_pack hr hl true hN ?_⟩
      simpa only [hp] using hmin

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
  {N : α × List Bool → List Bool} {C : α × List Bool → ℕ}

private theorem readRegister_polyTime {r : α × List Bool → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hr : ComputableInPolyTime r (encProd enc encBits) encBool) :
    ComputableInPolyTime (fun p : α × List Bool => readRegister (n p.1) (r p) p.2)
      (encProd enc encBits) encBits := by
  polytime [readRegister]

private theorem activeRegister_polyTime (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun p : α × List Bool => activeRegister (n p.1) p.2)
      (encProd enc encBits) encBits :=
  readRegister_polyTime hn (bitsHeadDWithInput (snd enc encBits) (const false))

private theorem registerCost_polyTime (hn : ComputableInPolyTime n enc encUnary)
    (hN : ComputableInPolyTime N (encProd enc encBits) encBits)
    (hC : ComputableInPolyTime C (encProd enc encBits) encNat) :
    ComputableInPolyTime (fun p : α × List Bool =>
      registerCost (n p.1) (fun u => N (p.1, u)) (fun u => C (p.1, u)) p.2)
      (encProd enc encBits) encNat := by
  have := activeRegister_polyTime hn
  have := readRegister_polyTime hn
    (r := fun p => !(p.2.headD false)) (by polytime)
  polytime [registerCost, mismatches]

end Uniform

end CircuitFlip

open CircuitFlip in
/-- The bit-flip circuit can simulate the canonical `LocalOpt` problem. Every local optimum of
the compiled circuit decodes to a witness for the source instance. -/
theorem LocalOpt_searchReducible_CircuitFlip : SearchReducible encLocalOpt encCircuitFlip
    LocalOpt CircuitFlip := by
  let n (a : ℕ × CircuitCode × CircuitCode) := a.1
  let N (p : (ℕ × CircuitCode × CircuitCode) × List Bool) :=
    evalCircuitCode p.1.1 p.1.2.1 p.2
  let C (p : (ℕ × CircuitCode × CircuitCode) × List Bool) :=
    binaryValue (evalCircuitOutputs p.1.2.2 p.2)
  have hn : ComputableInPolyTime n encLocalOpt encUnary := by polytime [n]
  have hN : ComputableInPolyTime N (encProd encLocalOpt encBits) encBits := by polytime [N]
  have hC : ComputableInPolyTime C (encProd encLocalOpt encBits) encNat := by polytime [C]
  have hwidth : ComputableInPolyTime (fun a => 2 * n a + 1) encLocalOpt encUnary := by polytime
  obtain ⟨m, circuits, hm, hcode, hsem⟩ :=
    exists_uniformCostCircuitFamily hwidth (registerCost_polyTime hn hN hC)
  have hform : ComputableInPolyTime
      (fun a => CircuitFlipInstance.mk (2 * n a + 1) (m a) (circuits a))
      encLocalOpt encCircuitFlip := by
    polytime
  apply SearchReducible.of_isTotalSearch CircuitFlip.isTotalSearch hform
    (activeRegister_polyTime hn)
  intro a w hw
  have hw' : w.length = 2 * n a + 1 := hw.1
  apply localOpt_of_registerCost hw' (N := fun u => N (a, u)) (C := fun u => C (a, u))
    (fun u _ => length_evalCircuitCode _ _ u)
  intro i hi
  have h := hw.2 i hi
  change binaryValue (evalCircuitOutputs (circuits a).code w) ≤
    binaryValue (evalCircuitOutputs (circuits a).code (flipInput w i)) at h
  rwa [hsem a w hw', hsem a _ ((length_flipInput w i).trans hw')] at h

/-- CircuitFlip for constant-enabled De Morgan circuits is `PLS`-complete under
`SearchReducible`. -/
theorem CircuitFlip_searchComplete : SearchComplete @PLS encCircuitFlip CircuitFlip :=
  ⟨CircuitFlip_mem_PLS, fun _ enc R hR =>
    (LocalOpt_searchComplete.2 enc R hR).trans LocalOpt_searchReducible_CircuitFlip⟩

end Cslib.Complexity
