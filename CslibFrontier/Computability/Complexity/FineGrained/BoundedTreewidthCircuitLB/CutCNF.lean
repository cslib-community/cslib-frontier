/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Encoding.Check
public import CslibFrontier.Computability.Circuit.TreewidthSeparator
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-binary prefix hardwiring and cut-bounded circuit CNF compiler

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB`.
Provides:
* `encFullOp2`, `partialDecoderFullOp2`, and `length_encCode_fullOp2_le`: 5-bit encoding and
  polynomial-time partial decoder for `fullSignature 2 Bool` gates.
* `hardwirePrefixB2`, `eval_hardwirePrefixB2`, and `treewidth_gateGraph_hardwirePrefixB2_le`:
  direct prefix hardwiring in `fullSignature 2 Bool` adding `2` constant gates and increasing
  gate-graph treewidth by at most `2`.
* `buildDepTable`, `circuitCutCNF`, `circuitCutCNF_width_and_vars`,
  `eval_eq_iff_exists_eval_circuitCutCNF`, and polynomial-time certificates
  `computableInPolyTime_buildDepTable` / `computableInPolyTime_circuitCutCNF`: compiling a
  cut-bounded `B₂` circuit into a `(K_chk + 1)`-CNF on `r + |cut|` variables.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.Circuits SimpleGraph

/-! ### Full-binary gate encoding and partial decoder -/

/-- `FullOp 2 Bool` is finite (`2 + 2^4 = 18` operations). -/
instance instFiniteFullOp2Bool : Finite (FullOp 2 Bool) :=
  Finite.of_equiv (Bool ⊕ ((Fin 2 → Bool) → Bool))
    { toFun := Sum.elim .con .fn
      invFun := fun
        | .con b => .inl b
        | .fn f => .inr f
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun op => by cases op <;> rfl }

private def encFullOp2Fun : (fullSignature 2 Bool).Op → List Bool
  | .con b => [false, b]
  | .fn f =>
    [true, f (fun _ => false), f (fun i => i == 1), f (fun i => i == 0), f (fun _ => true)]

private theorem encFullOp2Fun_injective : Function.Injective encFullOp2Fun := by
  intro op₁ op₂ h
  cases op₁ with
  | con b₁ =>
    cases op₂ with
    | con b₂ =>
      simp only [encFullOp2Fun, List.cons.injEq, and_true, true_and] at h
      exact congrArg FullOp.con h
    | fn _ => cases h
  | fn f₁ =>
    cases op₂ with
    | con _ => cases h
    | fn f₂ =>
      simp only [encFullOp2Fun, List.cons.injEq, true_and, and_true] at h
      obtain ⟨h00, h01, h10, h11⟩ := h
      congr 1
      funext u
      have hu : u = (match u 0, u 1 with
          | false, false => fun _ => false
          | false, true => fun i => i == 1
          | true, false => fun i => i == 0
          | true, true => fun _ => true) := by
        funext ⟨v, hv⟩
        match v, hv with
        | 0, _ => change u 0 = _; cases u 0 <;> cases u 1 <;> rfl
        | 1, _ => change u 1 = _; cases u 0 <;> cases u 1 <;> rfl
        | v + 2, hv => exact absurd hv (by omega)
      rw [hu]
      cases u 0 <;> cases u 1
      · exact h00
      · exact h01
      · exact h10
      · exact h11

/-- Canonical 5-bit injective encoding of `FullOp 2 Bool`. -/
def encFullOp2 : (fullSignature 2 Bool).Op ↪ List Bool where
  toFun := encFullOp2Fun
  inj' := encFullOp2Fun_injective

private theorem length_encFullOp2_le (op : (fullSignature 2 Bool).Op) :
    (encFullOp2 op).length ≤ 5 := by
  cases op with
  | con _ => change 2 ≤ 5; decide
  | fn _ => exact le_rfl

open Classical in
private noncomputable def fullOp2Elems : List (fullSignature 2 Bool).Op :=
  let _ : Finite (fullSignature 2 Bool).Op := instFiniteFullOp2Bool
  let _ := Fintype.ofFinite (fullSignature 2 Bool).Op
  Finset.univ.toList

open Classical in
private noncomputable def decodeFullOp2Cand (w : List Bool) :
    Option (fullSignature 2 Bool).Op :=
  fullOp2Elems.foldr (fun a rest => if encFullOp2 a = w then some a else rest) none

private theorem decodeFullOp2Cand_encFullOp2 (v : (fullSignature 2 Bool).Op) :
    decodeFullOp2Cand (encFullOp2 v) = some v := by
  classical
  have hmem : v ∈ fullOp2Elems := by
    simp only [fullOp2Elems, Finset.mem_toList, Finset.mem_univ]
  suffices ∀ l : List (fullSignature 2 Bool).Op, v ∈ l →
      l.foldr (fun a rest => if encFullOp2 a = encFullOp2 v then some a else rest) none = some v
    from this fullOp2Elems hmem
  intro l hl
  induction l with
  | nil => nomatch hl
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hav : a = v
    · subst hav; simp only [↓reduceIte]
    · have hne : encFullOp2 a ≠ encFullOp2 v := fun h => hav (encFullOp2.injective h)
      simp only [hne, ↓reduceIte]
      exact ih (List.mem_of_ne_of_mem (Ne.symm hav) hl)

private theorem computableInPolyTime_decodeFullOp2Cand :
    ComputableInPolyTime decodeFullOp2Cand encBits (encOption encFullOp2) := by
  classical
  suffices ∀ l : List (fullSignature 2 Bool).Op, ComputableInPolyTime
      (fun w => l.foldr (fun a rest => if encFullOp2 a = w then some a else rest) none)
      encBits (encOption encFullOp2) from this fullOp2Elems
  intro l
  induction l with
  | nil => exact ComputableInPolyTime.const none
  | cons a l ih =>
    simpa only [List.foldr_cons, decide_eq_true_eq] using
      ((ComputableInPolyTime.const (encFullOp2 a)).decide_eq' ComputableInPolyTime.id').ite
        (ComputableInPolyTime.const (some a)) ih

/-- Polynomial-time partial decoder for `encFullOp2`. -/
noncomputable def partialDecoderFullOp2 : PartialDecoder encFullOp2 :=
  PartialDecoder.checked decodeFullOp2Cand decodeFullOp2Cand_encFullOp2
    computableInPolyTime_decodeFullOp2Cand

/-- Encoded length bound for a `fullSignature 2 Bool` circuit code of size `≤ s` on `r` inputs. -/
theorem length_encCode_fullOp2_le {r s : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (hs : W.size ≤ s) :
    (Circuit.encCode encFullOp2 W.code).length ≤
      (s + 1) * (40 + 22 * (Nat.size (r + s) + 1)) := by
  have hwf : Program.IsCodeFrom (fullSignature 2 Bool) r 0 W.code.1 ∧ W.code.2.length = 1 ∧
      ∀ i ∈ W.code.2, i < r + W.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp only [Circuit.ofCode_code, Option.isSome_some])
  rcases hwf with ⟨hisCode, hout_len, hout_lt⟩
  have hlen_fst : W.code.1.length = W.size := Circuit.length_code_fst W
  set L_w := Nat.size (r + s)
  have hwire_len {w : ℕ} (hw : w < r + W.size) : (encNat w).length ≤ L_w := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size (by omega)
  have hgate_len (j : ℕ) (hj : j < W.code.1.length) :
      (delimit (Circuit.encGate encFullOp2 W.code.1[j])).length ≤
        2 * (11 + 2 * (2 * L_w + 1)) + 1 := by
    obtain ⟨har, hwires⟩ := hisCode.getElem j hj
    have hop_j : (encFullOp2 W.code.1[j].1).length ≤ 5 := length_encFullOp2_le _
    have har_le : W.code.1[j].2.length ≤ 2 := by
      rw [har]; cases W.code.1[j].1 <;> simp [fullSignature]
    have hw_list : (encList encNat W.code.1[j].2).length ≤ 2 * (2 * L_w + 1) := by
      rw [length_encList]
      calc (W.code.1[j].2.map fun w => 2 * (encNat w).length + 1).sum
          ≤ (W.code.1[j].2.map fun _ => 2 * L_w + 1).sum :=
            List.sum_le_sum fun w hw => by
              have := hwire_len ((hwires w hw).trans_le (by omega)); omega
        _ = W.code.1[j].2.length * (2 * L_w + 1) := by
            simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ 2 * (2 * L_w + 1) := Nat.mul_le_mul_right _ har_le
    rw [Circuit.encGate]
    enc_len
  have hgates_sum : (encList (Circuit.encGate encFullOp2) W.code.1).length ≤
      s * (2 * (11 + 2 * (2 * L_w + 1)) + 1) := by
    rw [length_encList]
    calc (W.code.1.map fun g => 2 * (Circuit.encGate encFullOp2 g).length + 1).sum
        ≤ (W.code.1.map fun _ => 2 * (11 + 2 * (2 * L_w + 1)) + 1).sum := by
          refine List.sum_le_sum fun g hg => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          simpa only [length_delimit] using hgate_len j hj
      _ = W.code.1.length * (2 * (11 + 2 * (2 * L_w + 1)) + 1) := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ s * (2 * (11 + 2 * (2 * L_w + 1)) + 1) := Nat.mul_le_mul_right _ (hlen_fst ▸ hs)
  have hout_sum : (encList encNat W.code.2).length ≤ 2 * L_w + 1 := by
    obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp hout_len
    rw [ho, encList_cons, encList_nil, List.append_nil, length_delimit]
    have := hwire_len (hlen_fst ▸ hout_lt o (by rw [ho]; exact List.mem_singleton_self o))
    omega
  rw [Circuit.encCode, length_encProd]
  nlinarith

/-! ### Direct prefix hardwiring in `fullSignature 2 Bool` -/

private def constBaseProgram (r : ℕ) : Program (fullSignature 2 Bool) r 2 :=
  Program.gate (Program.gate .empty ⟨.con false, Fin.elim0⟩) ⟨.con true, Fin.elim0⟩

private def hardwireWire (pref : List Bool) {r g : ℕ} :
    Wire (pref.length + r) g → Wire r (2 + g)
  | .input k =>
    if hk : k.val < pref.length then
      if pref[k.val] then .gate ⟨1, by omega⟩ else .gate ⟨0, by omega⟩
    else .input ⟨k.val - pref.length, by omega⟩
  | .gate j => .gate ⟨2 + j.val, by omega⟩

private theorem hardwireWire_castSucc (pref : List Bool) {r g : ℕ}
    (w : Wire (pref.length + r) g) :
    hardwireWire pref (Wire.Renaming.castSucc.apply w) =
      Wire.Renaming.castSucc.apply (hardwireWire pref w) := by
  cases w with
  | input k =>
    simp only [Wire.Renaming.castSucc, Wire.Renaming.apply, Wire.elim_input, hardwireWire]
    split_ifs <;> rfl
  | gate _ => rfl

private def hardwireProgram (pref : List Bool) {r : ℕ} :
    {g : ℕ} → Program (fullSignature 2 Bool) (pref.length + r) g →
      Program (fullSignature 2 Bool) r (2 + g)
  | _, .empty => constBaseProgram r
  | _, .gate p line => (hardwireProgram pref p).gate (line.mapWires (hardwireWire pref))

/-- Hardwire a constant prefix `pref` into the first `pref.length` inputs of a
`fullSignature 2 Bool` circuit, adding `2` constant gates and increasing treewidth by at most
`2`. -/
def hardwirePrefixB2 (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) :
    Circuit (fullSignature 2 Bool) r 1 where
  size := 2 + C.size
  program := hardwireProgram pref C.program
  outputs k := hardwireWire pref (C.outputs k)

/-- Size of `hardwirePrefixB2 pref C`. -/
theorem hardwirePrefixB2_size (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) :
    (hardwirePrefixB2 pref C).size = 2 + C.size := by rfl

private theorem trace_hardwireProgram (pref : List Bool) {r g : ℕ}
    (p : Program (fullSignature 2 Bool) (pref.length + r) g) (y : BitString r) :
    (hardwireProgram pref p).eval (fullInterpretation (k := 2)) y ⟨0, by omega⟩ = false ∧
    (hardwireProgram pref p).eval (fullInterpretation (k := 2)) y ⟨1, by omega⟩ = true ∧
    ∀ w : Wire (pref.length + r) g,
      (hardwireProgram pref p).trace (fullInterpretation (k := 2)) y (hardwireWire pref w) =
        p.trace (fullInterpretation (k := 2))
          (fun k => if hk : k.val < pref.length then pref[k.val]
            else y ⟨k.val - pref.length, by omega⟩) w := by
  induction p with
  | empty =>
    refine ⟨rfl, rfl, fun w => ?_⟩
    cases w with
    | input k =>
      simp only [hardwireWire, Program.trace_input]
      split_ifs with hk hbit
      · exact hbit.symm
      · exact (Bool.eq_false_iff.mpr hbit).symm
      · rfl
    | gate j => exact Fin.elim0 j
  | @gate g p line ih =>
    obtain ⟨h0, h1, hw⟩ := ih
    have h0' : (hardwireProgram pref (p.gate line)).eval (fullInterpretation (k := 2)) y
        ⟨0, by omega⟩ = false := by
      change (hardwireProgram pref p |>.gate _).eval _ y (Fin.castSucc ⟨0, by omega⟩) = false
      rw [Program.eval_gate_castSucc]; exact h0
    have h1' : (hardwireProgram pref (p.gate line)).eval (fullInterpretation (k := 2)) y
        ⟨1, by omega⟩ = true := by
      change (hardwireProgram pref p |>.gate _).eval _ y (Fin.castSucc ⟨1, by omega⟩) = true
      rw [Program.eval_gate_castSucc]; exact h1
    refine ⟨h0', h1', fun w => ?_⟩
    cases w with
    | input k =>
      simp only [hardwireWire, Program.trace_input]
      split_ifs with hk hbit
      · change (hardwireProgram pref (p.gate line)).eval _ y ⟨1, by omega⟩ = _; rw [h1', hbit]
      · change (hardwireProgram pref (p.gate line)).eval _ y ⟨0, by omega⟩ = _
        rw [h0', Bool.eq_false_iff.mpr hbit]
      · rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun k => ?_) j
      · change (hardwireProgram pref p |>.gate _).eval _ y (Fin.last (2 + g)) =
          (p.gate line).eval _ _ (Fin.last g)
        rw [Program.eval_gate_last, Program.eval_gate_last]
        exact Line.eval_mapWires line (hardwireWire pref) _ _ _ _ _ fun u => hw u
      · change (hardwireProgram pref p |>.gate _).eval _ y (Fin.castSucc ⟨2 + k.val, by omega⟩) =
          (p.gate line).eval _ _ (Fin.castSucc k)
        rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc]
        exact hw (.gate k)

/-- Semantic evaluation of `hardwirePrefixB2`. -/
theorem eval_hardwirePrefixB2 (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) (y : BitString r) :
    (hardwirePrefixB2 pref C).eval (fullInterpretation (k := 2)) y 0 =
      C.eval (fullInterpretation (k := 2))
        (fun k => if hk : k.val < pref.length then pref[k.val]
          else y ⟨k.val - pref.length, by omega⟩) 0 :=
  (trace_hardwireProgram pref C.program y).2.2 (C.outputs 0)

private theorem lines_hardwireProgram_ge_two (pref : List Bool) {r g : ℕ}
    (p : Program (fullSignature 2 Bool) (pref.length + r) g) (j : Fin g) :
    (hardwireProgram pref p).lines ⟨2 + j.val, by omega⟩ =
      (p.lines j).mapWires (hardwireWire pref) := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change (hardwireProgram pref p |>.gate _).lines (Fin.last (2 + g)) =
        ((p.gate line).lines (Fin.last g)).mapWires (hardwireWire pref)
      rw [Program.lines_gate_last, Program.lines_gate_last]
      exact Line.ext rfl (funext fun a => (hardwireWire_castSucc pref (line.wires a)).symm)
    · change (hardwireProgram pref p |>.gate _).lines (Fin.castSucc ⟨2 + k.val, by omega⟩) =
        ((p.gate line).lines (Fin.castSucc k)).mapWires (hardwireWire pref)
      rw [Program.lines_gate_castSucc, Program.lines_gate_castSucc, ih k]
      exact Line.ext rfl (funext fun a => (hardwireWire_castSucc pref ((p.lines k).wires a)).symm)

private theorem hardwire_adj_shift (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) (u v : Fin C.size)
    (h : ∃ a : Fin ((fullSignature 2 Bool).Arity
        ((hardwirePrefixB2 pref C).program.lines
          ⟨2 + v.val, by change 2 + v.val < 2 + C.size; omega⟩).op),
      ((hardwirePrefixB2 pref C).program.lines
        ⟨2 + v.val, by change 2 + v.val < 2 + C.size; omega⟩).wires a =
        .gate ⟨2 + u.val, by change 2 + u.val < 2 + C.size; omega⟩) :
    ∃ a : Fin ((fullSignature 2 Bool).Arity (C.program.lines v).op),
      (C.program.lines v).wires a = .gate u := by
  have hline := lines_hardwireProgram_ge_two pref C.program v
  change ∃ a, ((hardwireProgram pref C.program).lines ⟨2 + v.val, _⟩).wires a = _ at h
  rw [hline] at h
  obtain ⟨a₀, ha₀⟩ := h
  change hardwireWire pref ((C.program.lines v).wires a₀) = _ at ha₀
  cases hwa : (C.program.lines v).wires a₀ with
  | input _ =>
    rw [hwa, hardwireWire] at ha₀
    split_ifs at ha₀
    · have := congrArg Fin.val (Wire.gate.inj ha₀); dsimp at this; omega
    · have := congrArg Fin.val (Wire.gate.inj ha₀); dsimp at this; omega
  | gate u' =>
    rw [hwa, hardwireWire] at ha₀
    have hu' : u' = u := Fin.ext (by
      have := congrArg Fin.val (Wire.gate.inj ha₀); dsimp at this; omega)
    exact ⟨a₀, hu' ▸ hwa⟩

/-- Hardwiring a constant prefix increases gate-graph treewidth by at most `2`. -/
theorem treewidth_gateGraph_hardwirePrefixB2_le (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) :
    (gateGraph (hardwirePrefixB2 pref C)).treewidth ≤ (gateGraph C).treewidth + 2 := by
  classical
  obtain ⟨m, D, hD⟩ := exists_width_eq_treewidth (G := gateGraph C)
  let N := (hardwirePrefixB2 pref C).size
  let shift : Fin C.size → Fin N := fun j => ⟨2 + j.val, by change 2 + j.val < 2 + C.size; omega⟩
  have hshift_inj : Function.Injective shift := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [shift] at this; omega)
  let b0 : Fin N := ⟨0, by change 0 < 2 + C.size; omega⟩
  let b1 : Fin N := ⟨1, by change 1 < 2 + C.size; omega⟩
  let newBag : Fin m → Finset (Fin N) := fun t => insert b0 (insert b1 ((D.bag t).image shift))
  have hlt2 (t : Fin m) (v : Fin N) (hv : v.val < 2) : v ∈ newBag t := by
    simp only [newBag, Finset.mem_insert]
    rcases v with ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp only [] at hv; omega
  have hex_bag (v : Fin N) : ∃ t : Fin m, v ∈ newBag t := by
    by_cases hv : v.val < 2
    · obtain ⟨t0⟩ := D.isTree.connected.nonempty; exact ⟨t0, hlt2 t0 v hv⟩
    · have hj : v.val - 2 < C.size := by have := v.isLt; change v.val < 2 + C.size at this; omega
      obtain ⟨t, ht⟩ := D.exists_mem_bag ⟨v.val - 2, hj⟩
      exact ⟨t, by simp only [newBag, Finset.mem_insert, Finset.mem_image]
                   exact Or.inr (Or.inr ⟨⟨v.val - 2, hj⟩, ht, Fin.ext (by dsimp [shift]; omega)⟩)⟩
  let D' : (gateGraph (hardwirePrefixB2 pref C)).TreeDecomposition (Fin m) :=
    { tree := D.tree, isTree := D.isTree, bag := newBag, exists_mem_bag := hex_bag
      exists_adj_mem_bag := fun u v huv => by
        by_cases hu : u.val < 2
        · obtain ⟨t, ht⟩ := hex_bag v; exact ⟨t, hlt2 t u hu, ht⟩
        · by_cases hv : v.val < 2
          · obtain ⟨t, ht⟩ := hex_bag u; exact ⟨t, ht, hlt2 t v hv⟩
          · have hu' : u.val - 2 < C.size := by
              have := u.isLt; change u.val < 2 + C.size at this; omega
            have hv' : v.val - 2 < C.size := by
              have := v.isLt; change v.val < 2 + C.size at this; omega
            have hue : shift ⟨u.val - 2, hu'⟩ = u := Fin.ext (by dsimp [shift]; omega)
            have hve : shift ⟨v.val - 2, hv'⟩ = v := Fin.ext (by dsimp [shift]; omega)
            have hadj : (gateGraph C).Adj ⟨u.val - 2, hu'⟩ ⟨v.val - 2, hv'⟩ := by
              rw [← hue, ← hve] at huv
              exact huv.imp (hardwire_adj_shift pref C _ _) (hardwire_adj_shift pref C _ _)
            obtain ⟨t, hut, hvt⟩ := D.exists_adj_mem_bag hadj
            refine ⟨t, ?_, ?_⟩ <;> simp only [newBag, Finset.mem_insert, Finset.mem_image]
            · exact Or.inr (Or.inr ⟨⟨u.val - 2, hu'⟩, hut, hue⟩)
            · exact Or.inr (Or.inr ⟨⟨v.val - 2, hv'⟩, hvt, hve⟩)
      preconnected_bag := fun v => by
        by_cases hv : v.val < 2
        · rintro ⟨a, _⟩ ⟨b, _⟩
          obtain ⟨p⟩ := D.isTree.connected a b
          exact ⟨p.induce {t | v ∈ newBag t} fun t _ => hlt2 t v hv⟩
        · have hj : v.val - 2 < C.size := by
            have := v.isLt; change v.val < 2 + C.size at this; omega
          let j : Fin C.size := ⟨v.val - 2, hj⟩
          have hv_eq : shift j = v := Fin.ext (by dsimp [shift, j]; omega)
          have heq : {t : Fin m | v ∈ newBag t} = {t : Fin m | j ∈ D.bag t} := by
            ext t
            simp only [Set.mem_ofPred_eq, newBag, Finset.mem_insert, Finset.mem_image]
            refine ⟨?_, fun h => Or.inr (Or.inr ⟨j, h, hv_eq⟩)⟩
            rintro (rfl | rfl | ⟨j', hj', heq'⟩)
            · exact absurd (by decide : (0 : ℕ) < 2) hv
            · exact absurd (by decide : (1 : ℕ) < 2) hv
            · exact (hshift_inj (heq'.trans hv_eq.symm)) ▸ hj'
          exact heq ▸ D.preconnected_bag j }
  have hwidth : D'.width ≤ D.width + 2 := by
    rw [TreeDecomposition.width_le_iff]
    intro t
    have h2 : ((D.bag t).image shift).card ≤ (D.bag t).card := Finset.card_image_le
    have h3 : (D.bag t).card ≤ D.width + 1 := D.card_bag_le t
    change (insert b0 (insert b1 ((D.bag t).image shift))).card ≤ D.width + 2 + 1
    finset_card
  exact (treewidth_le_width D').trans (hwidth.trans (by omega))

/-- Appending a constant prefix `pref` to `List.ofFn y` equals the piecewise input vector. -/
theorem ofFn_pref_append {pref : List Bool} {r : ℕ} (y : BitString r) :
    (List.ofFn fun k : Fin (pref.length + r) =>
      if hk : k.val < pref.length then pref[k.val]
      else y ⟨k.val - pref.length, by omega⟩) = pref ++ List.ofFn y := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]) fun k hk₁ _ => ?_
  simp only [List.getElem_ofFn]
  by_cases hk : k < pref.length
  · simp only [hk, ↓reduceDIte, List.getElem_append_left hk]
  · simp only [hk, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_ofFn]

/-! ### Cut-bounded circuit CNF compiler -/

private def dedupCapStep (cap : ℕ) (acc : List ℕ) (w : ℕ) : List ℕ :=
  if w ∈ acc then acc else if acc.length ≤ cap then acc ++ [w] else acc

private def dedupCap (cap : ℕ) (l : List ℕ) : List ℕ :=
  l.foldl (dedupCapStep cap) []

private theorem dedupCapStep_subset {cap : ℕ} {acc : List ℕ} {w x : ℕ}
    (hx : x ∈ dedupCapStep cap acc w) : x ∈ acc ∨ x = w := by
  unfold dedupCapStep at hx
  split_ifs at hx
  · exact Or.inl hx
  · simpa only [List.mem_append, List.mem_singleton] using hx
  · exact Or.inl hx

private theorem dedupCapStep_length_le {cap : ℕ} {acc : List ℕ} {w : ℕ}
    (h : acc.length ≤ cap + 1) : (dedupCapStep cap acc w).length ≤ cap + 1 := by
  unfold dedupCapStep
  split_ifs
  · exact h
  · simp only [List.length_append, List.length_singleton]; omega
  · exact h

private theorem dedupCapStep_length_mono {cap : ℕ} (acc : List ℕ) (w : ℕ) :
    acc.length ≤ (dedupCapStep cap acc w).length := by
  unfold dedupCapStep; split_ifs <;> simp

private theorem mem_dedupCapStep_of_mem {cap : ℕ} {acc : List ℕ} {w x : ℕ} (hx : x ∈ acc) :
    x ∈ dedupCapStep cap acc w := by
  unfold dedupCapStep; split_ifs
  · exact hx
  · exact List.mem_append_left _ hx
  · exact hx

private theorem dedupCapStep_nodup {cap : ℕ} {acc : List ℕ} {w : ℕ} (h : acc.Nodup) :
    (dedupCapStep cap acc w).Nodup := by
  unfold dedupCapStep; split_ifs with h1
  · exact h
  · rw [List.nodup_append]
    exact ⟨h, List.nodup_singleton w, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun heq => h1 (heq ▸ ha)⟩
  · exact h

private theorem foldl_dedupCapStep_props (cap : ℕ) (l acc : List ℕ)
    (hnd : acc.Nodup) (hlen : acc.length ≤ cap + 1) :
    let res := l.foldl (dedupCapStep cap) acc
    res.Nodup ∧ res.length ≤ cap + 1 ∧ acc.length ≤ res.length ∧
    (∀ x ∈ res, x ∈ acc ∨ x ∈ l) ∧
    (res.length ≤ cap → ∀ x, x ∈ res ↔ x ∈ acc ∨ x ∈ l) ∧
    ((acc ++ l).toFinset.card ≤ cap → res.length ≤ cap) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    refine ⟨hnd, hlen, le_rfl, fun _ hx => Or.inl hx, fun _ _ => by simp, fun hc => ?_⟩
    have := (List.toFinset_card_of_nodup hnd).symm; omega
  | cons w l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (dedupCapStep cap acc w)
      (dedupCapStep_nodup hnd) (dedupCapStep_length_le hlen)
    have hsub_fin : (dedupCapStep cap acc w ++ l).toFinset ⊆ (acc ++ w :: l).toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact (dedupCapStep_subset hx).imp id fun h => Or.inl h
      · exact Or.inr (Or.inr hx)
    refine ⟨h1, h2, (dedupCapStep_length_mono acc w).trans h3, fun x hx => ?_, fun hle x => ?_,
      fun hc => h6 ((Finset.card_le_card hsub_fin).trans hc)⟩
    · rcases h4 x hx with ha | hl
      · exact (dedupCapStep_subset ha).imp id fun h => by subst h; exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem w hl)
    · have hacc_le : (dedupCapStep cap acc w).length ≤ cap := h3.trans hle
      have hmem_step : ∀ y, y ∈ dedupCapStep cap acc w ↔ y ∈ acc ∨ y = w := fun y =>
        ⟨dedupCapStep_subset, fun h => h.elim mem_dedupCapStep_of_mem fun hy => by
          subst hy; unfold dedupCapStep at hacc_le ⊢
          split_ifs at hacc_le ⊢ with hw
          · exact hw
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · omega⟩
      rw [h5 hle x, hmem_step x, List.mem_cons]; tauto

private theorem dedupCap_nodup (cap : ℕ) (l : List ℕ) : (dedupCap cap l).Nodup :=
  (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).1

private theorem dedupCap_subset (cap : ℕ) (l : List ℕ) {x : ℕ} (hx : x ∈ dedupCap cap l) :
    x ∈ l :=
  ((foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).2.2.2.1 x hx).resolve_left
    (List.not_mem_nil)

private theorem mem_dedupCap_iff_of_le (cap : ℕ) (l : List ℕ) (hle : (dedupCap cap l).length ≤ cap)
    (x : ℕ) : x ∈ dedupCap cap l ↔ x ∈ l := by
  simpa only [dedupCap, List.not_mem_nil, false_or] using
    (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).2.2.2.2.1 hle x

private theorem dedupCap_length_le_of_card_le (cap : ℕ) (l : List ℕ) (hc : l.toFinset.card ≤ cap) :
    (dedupCap cap l).length ≤ cap :=
  (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).2.2.2.2.2 (by simpa using hc)

private theorem dedupCap_card_le_of_length_le (cap K : ℕ) (hK : K ≤ cap) (l : List ℕ)
    (hlen : (dedupCap cap l).length ≤ K) : l.toFinset.card ≤ K := by
  have hsub : l.toFinset ⊆ (dedupCap cap l).toFinset := fun u hu =>
    List.mem_toFinset.mpr ((mem_dedupCap_iff_of_le cap l (hlen.trans hK) u).mpr
      (List.mem_toFinset.mp hu))
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen)

private theorem dedupCap_length_le_of_card_le_sub (cap K : ℕ) (l : List ℕ)
    (hc : l.toFinset.card ≤ K) : (dedupCap cap l).length ≤ K := by
  have hsub : (dedupCap cap l).toFinset ⊆ l.toFinset := fun u hu =>
    List.mem_toFinset.mpr (dedupCap_subset cap l (List.mem_toFinset.mp hu))
  rw [← List.toFinset_card_of_nodup (dedupCap_nodup cap l)]
  exact (Finset.card_le_card hsub).trans hc

private def depTableStep (K_dep K_chk : ℕ) (par : ℕ × List ℕ)
    (st : Bool × List (List ℕ)) (elem : ((fullSignature 2 Bool).Op × List ℕ) × ℕ) :
    Bool × List (List ℕ) :=
  let (r, cut) := par
  let (ok, tbl) := st
  let (gate, g) := elem
  let raw := (gate.2.take 2).flatMap fun w => tbl.getD w []
  let childDeps := dedupCap K_chk raw
  if g ∈ cut then
    (ok && decide (childDeps.length ≤ K_chk), tbl ++ [[r + g]])
  else
    (ok && decide (childDeps.length ≤ K_dep),
      tbl ++ [if childDeps.length ≤ K_dep then childDeps else []])

/-- Build the cut-bounded boundary dependency table for a gate list `gates` on `r` inputs with cut
gate list `cut`, checking that every non-cut wire depends on at most `K_dep` boundary wires and
every cut gate's immediate inputs depend on at most `K_chk` boundary wires. -/
def buildDepTable (K_dep K_chk : ℕ) (r : ℕ)
    (gates : List ((fullSignature 2 Bool).Op × List ℕ)) (cut : List ℕ) :
    Bool × List (List ℕ) :=
  (gates.zipIdx).foldl (depTableStep K_dep K_chk (r, cut))
    (true, (List.range r).map fun i => [i])

private def cutGateDeps (K_chk : ℕ) (gates : List ((fullSignature 2 Bool).Op × List ℕ))
    (tbl : List (List ℕ)) (g : ℕ) : List ℕ :=
  let gate := gates.getD g (.con false, [])
  dedupCap K_chk ((gate.2.take 2).flatMap fun w => tbl.getD w [])

private def depWireToNat (r : ℕ) {g : ℕ} : Fin r ⊕ Fin g → ℕ
  | .inl i => i.val
  | .inr j => r + j.val

private theorem depWireToNat_injective (r g : ℕ) :
    Function.Injective (depWireToNat r (g := g)) := by
  intro a b h
  rcases a with i | j <;> rcases b with i' | j' <;> simp only [depWireToNat] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private theorem code_getElem_eq_lines {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (j : Fin W.size) :
    W.code.1[j.val]'(by rw [Circuit.length_code_fst]; exact j.isLt) = (W.program.lines j).code := by
  have hlt : j.val < W.program.code.length := by rw [Program.length_code]; exact j.isLt
  change W.program.code[j.val]'hlt = _
  simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn, Fin.eta]

private theorem code_args_take_two {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (j : Fin W.size) :
    (W.code.1[j.val]'(by rw [Circuit.length_code_fst]; exact j.isLt)).2.take 2 =
      List.ofFn fun a : Fin ((fullSignature 2 Bool).Arity (W.program.lines j).op) =>
        ((W.program.lines j).wires a).toNat := by
  rw [code_getElem_eq_lines W j]
  have hlen : ((W.program.lines j).code).2.length ≤ 2 := by
    simp only [Line.code, List.length_ofFn]
    cases (W.program.lines j).op <;> simp [fullSignature]
  rw [List.take_of_length_le hlen]; rfl

private theorem list_getD_append_singleton {α : Type*} (l : List α) (a d : α) {w : ℕ}
    (hw : w < l.length + 1) :
    (l ++ [a]).getD w d = if w = l.length then a else l.getD w d := by
  rw [List.getD_append_singleton]
  by_cases hlt : w < l.length
  · rw [ite_eq_left hlt, ite_eq_right (by omega)]
  · rw [ite_eq_right hlt, ite_eq_left (by omega : w = l.length), ite_eq_left (by omega)]

private theorem depTable_raw_iff {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (tbl : List (List ℕ)) (j : Fin W.size)
    (hin : ∀ i : Fin r, ∀ u : ℕ, u ∈ tbl.getD i.val [] ↔ u = i.val)
    (hgt : ∀ j' : Fin W.size, j'.val < j.val → ∀ u : ℕ, u ∈ tbl.getD (r + j'.val) [] ↔
      ∃ d ∈ residualWireDep W Cut (.gate j'), depWireToNat r d = u) :
    let raw := ((W.code.1[j.val]'(by rw [Circuit.length_code_fst]; exact j.isLt)).2.take 2).flatMap
      fun w => tbl.getD w []
    (∀ u : ℕ, u ∈ raw ↔ ∃ d ∈ gateCheckWireDep W Cut j, depWireToNat r d = u) ∧
    raw.toFinset.card = (gateCheckWireDep W Cut j).card := by
  have hraw : ∀ u : ℕ,
      u ∈ ((W.code.1[j.val]'(by rw [Circuit.length_code_fst]; exact j.isLt)).2.take 2).flatMap
        (fun w => tbl.getD w []) ↔
      ∃ d ∈ gateCheckWireDep W Cut j, depWireToNat r d = u := by
    intro u
    simp only [code_args_take_two W j, List.mem_flatMap, List.mem_ofFn, gateCheckWireDep,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, hu⟩
      cases hwa : (W.program.lines j).wires a with
      | input i =>
        rw [hwa] at hu
        exact ⟨.inl i, ⟨a, by rw [hwa, residualWireDep_input]; exact Finset.mem_singleton_self _⟩,
          ((hin i u).mp hu).symm⟩
      | gate j' =>
        rw [hwa] at hu
        obtain ⟨d, hd, hdu⟩ := (hgt j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa) u).mp hu
        exact ⟨d, ⟨a, by rw [hwa]; exact hd⟩, hdu⟩
    · rintro ⟨d, ⟨a, hd⟩, rfl⟩
      refine ⟨((W.program.lines j).wires a).toNat, ⟨a, rfl⟩, ?_⟩
      cases hwa : (W.program.lines j).wires a with
      | input i =>
        rw [hwa, residualWireDep_input, Finset.mem_singleton] at hd; subst hd
        exact (hin i i.val).mpr rfl
      | gate j' =>
        rw [hwa] at hd
        exact (hgt j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa) _).mpr ⟨d, hd, rfl⟩
  refine ⟨hraw, ?_⟩
  have heq : (((W.code.1[j.val]'(by rw [Circuit.length_code_fst]; exact j.isLt)).2.take 2).flatMap
      fun w => tbl.getD w []).toFinset = (gateCheckWireDep W Cut j).image (depWireToNat r) := by
    ext u; simp only [List.mem_toFinset, Finset.mem_image, hraw]
  rw [heq, Finset.card_image_of_injective _ (depWireToNat_injective r W.size)]

private def DepTablePrefInv (K_dep K_chk : ℕ) {r : ℕ}
    (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ) (Cut : Finset (Fin W.size))
    (t : ℕ) (res : Bool × List (List ℕ)) : Prop :=
  res.2.length = r + t ∧
  (∀ w < r + t, (res.2.getD w []).length ≤ K_dep ∧
    ∀ u ∈ res.2.getD w [], u < r ∨ ∃ c ∈ cut, c < t ∧ u = r + c) ∧
  (res.1 = true ↔
    (∀ j : Fin W.size, j.val < t → j ∉ Cut → (residualWireDep W Cut (.gate j)).card ≤ K_dep) ∧
    (∀ j : Fin W.size, j.val < t → j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk)) ∧
  (res.1 = true →
    (∀ i : Fin r, ∀ u : ℕ, u ∈ res.2.getD i.val [] ↔ u = i.val) ∧
    (∀ j : Fin W.size, j.val < t → ∀ u : ℕ, u ∈ res.2.getD (r + j.val) [] ↔
      ∃ d ∈ residualWireDep W Cut (.gate j), depWireToNat r d = u))

private theorem depTablePrefInv_succ (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ) (Cut : Finset (Fin W.size))
    (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut) {t : ℕ} (ht : t < W.size)
    {prev : Bool × List (List ℕ)} (hprev : DepTablePrefInv K_dep K_chk W cut Cut t prev) :
    DepTablePrefInv K_dep K_chk W cut Cut (t + 1)
      (depTableStep K_dep K_chk (r, cut) prev
        (W.code.1[t]'(by rw [Circuit.length_code_fst]; exact ht), t)) := by
  obtain ⟨hL, hbd, hok_iff, hdom⟩ := hprev
  let j : Fin W.size := ⟨t, ht⟩
  let raw := ((W.code.1[t]'(by rw [Circuit.length_code_fst]; exact ht)).2.take 2).flatMap
    fun w => prev.2.getD w []
  let childDeps := dedupCap K_chk raw
  have hchild_sub : ∀ u ∈ childDeps, u < r ∨ ∃ c ∈ cut, c < t + 1 ∧ u = r + c := by
    intro u hu
    obtain ⟨w, _, hu_w⟩ := List.mem_flatMap.mp (dedupCap_subset K_chk raw hu)
    by_cases hwr : w < r + t
    · exact (hbd w hwr).2 u hu_w |>.imp id fun ⟨c, hc, hct, he⟩ => ⟨c, hc, by omega, he⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hu_w; exact nomatch hu_w
  have hraw_props (hp : prev.1 = true) :=
    depTable_raw_iff W Cut prev.2 j (hdom hp).1 (hdom hp).2
  dsimp only [DepTablePrefInv, depTableStep]
  by_cases hj_cut : t ∈ cut
  · have hj_Cut : j ∈ Cut := (hcut_iff j).mp hj_cut
    simp only [hj_cut, ↓reduceIte]
    refine ⟨by simp [hL]; omega, fun w hw => ?_, ?_, fun hok => ?_⟩
    · rw [list_getD_append_singleton _ _ _ (by omega), hL]
      split_ifs
      · exact ⟨by simpa using hK1, fun u hu => Or.inr ⟨t, hj_cut, by omega, by simpa using hu⟩⟩
      · exact ⟨(hbd w (by omega)).1, fun u hu =>
          ((hbd w (by omega)).2 u hu).imp id fun ⟨c, hc, _, he⟩ => ⟨c, hc, by omega, he⟩⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq, hok_iff]
      refine ⟨fun ⟨⟨h1, h2⟩, hlen⟩ => ⟨fun k hk hkn => h1 k (by
          have : k.val ≠ t := fun he => hkn ((Fin.ext he : k = j) ▸ hj_Cut); omega) hkn,
        fun k hk hkc => ?_⟩,
        fun ⟨h1, h2⟩ => ⟨⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩,
          dedupCap_length_le_of_card_le K_chk raw ((hraw_props (hok_iff.mpr
            ⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩)).2.trans_le
              (h2 j (by dsimp [j]; omega) hj_Cut))⟩⟩
      by_cases hkt : k.val = t
      · have hkj : k = j := Fin.ext hkt; subst hkj
        exact (hraw_props (hok_iff.mpr ⟨h1, h2⟩)).2.symm.trans_le
          (dedupCap_card_le_of_length_le K_chk K_chk le_rfl raw hlen)
      · exact h2 k (by omega) hkc
    · rw [Bool.and_eq_true] at hok
      refine ⟨fun i u => by rw [list_getD_append_singleton _ _ _ (by omega), hL,
          ite_eq_right (by omega)]; exact (hdom hok.1).1 i u, fun k hk u => ?_⟩
      rw [list_getD_append_singleton _ _ _ (by omega), hL]
      by_cases hkt : k.val = t
      · have hkj : k = j := Fin.ext hkt; subst hkj
        rw [ite_eq_left rfl, List.mem_singleton, residualWireDep_gate_of_mem W Cut hj_Cut]
        simp only [Finset.mem_singleton, exists_eq_left, depWireToNat, j]; exact eq_comm
      · rw [ite_eq_right (by omega)]; exact (hdom hok.1).2 k (by omega) u
  · have hj_notCut : j ∉ Cut := fun h => hj_cut ((hcut_iff j).mpr h)
    have hres_eq : residualWireDep W Cut (.gate j) = gateCheckWireDep W Cut j :=
      residualWireDep_gate_of_notMem W Cut hj_notCut
    simp only [hj_cut, ↓reduceIte]
    refine ⟨by simp [hL]; omega, fun w hw => ?_, ?_, fun hok => ?_⟩
    · rw [list_getD_append_singleton _ _ _ (by omega), hL]
      split_ifs with _ hle
      · exact ⟨hle, hchild_sub⟩
      · simp
      · exact ⟨(hbd w (by omega)).1, fun u hu =>
          ((hbd w (by omega)).2 u hu).imp id fun ⟨c, hc, _, he⟩ => ⟨c, hc, by omega, he⟩⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq, hok_iff]
      refine ⟨fun ⟨⟨h1, h2⟩, hlen⟩ => ⟨fun k hk hkn => ?_, fun k hk hkc => h2 k (by
          have : k.val ≠ t := fun he => hj_notCut ((Fin.ext he : k = j) ▸ hkc); omega) hkc⟩,
        fun ⟨h1, h2⟩ => ⟨⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩,
          dedupCap_length_le_of_card_le_sub K_chk K_dep raw ((hraw_props (hok_iff.mpr
            ⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩)).2.trans_le
              (hres_eq ▸ h1 j (by dsimp [j]; omega) hj_notCut))⟩⟩
      by_cases hkt : k.val = t
      · have hkj : k = j := Fin.ext hkt; subst hkj
        rw [hres_eq, ← (hraw_props (hok_iff.mpr ⟨h1, h2⟩)).2]
        exact dedupCap_card_le_of_length_le K_chk K_dep hK raw hlen
      · exact h1 k (by omega) hkn
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨fun i u => by rw [list_getD_append_singleton _ _ _ (by omega), hL,
          ite_eq_right (by omega)]; exact (hdom hok.1).1 i u, fun k hk u => ?_⟩
      rw [list_getD_append_singleton _ _ _ (by omega), hL]
      by_cases hkt : k.val = t
      · have hkj : k = j := Fin.ext hkt; subst hkj
        rw [ite_eq_left rfl, ite_eq_left hok.2, hres_eq,
          mem_dedupCap_iff_of_le K_chk raw (hok.2.trans hK), (hraw_props hok.1).1]
      · rw [ite_eq_right (by omega)]; exact (hdom hok.1).2 k (by omega) u

private theorem buildDepTable_spec_full (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ) (Cut : Finset (Fin W.size))
    (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut) :
    let res := buildDepTable K_dep K_chk r W.code.1 cut
    res.2.length = r + W.size ∧
    (∀ w < r + W.size, (res.2.getD w []).length ≤ K_dep ∧
      ∀ u ∈ res.2.getD w [], u < r ∨ ∃ c ∈ cut, c < W.size ∧ u = r + c) ∧
    (res.1 = true ↔
      (∀ w : Wire r W.size, (residualWireDep W Cut w).card ≤ K_dep) ∧
      (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk)) ∧
    (res.1 = true →
      (∀ w : Wire r W.size, ∀ u : ℕ, u ∈ res.2.getD w.toNat [] ↔
        ∃ d ∈ residualWireDep W Cut w, depWireToNat r d = u) ∧
      (∀ j : Fin W.size, j ∈ Cut →
        (cutGateDeps K_chk W.code.1 res.2 j.val).length ≤ K_chk ∧
        ∀ u : ℕ, u ∈ cutGateDeps K_chk W.code.1 res.2 j.val ↔
          ∃ d ∈ gateCheckWireDep W Cut j, depWireToNat r d = u)) := by
  have hlen_code : W.code.1.length = W.size := Circuit.length_code_fst W
  have hinv (t : ℕ) (ht : t ≤ W.size) : DepTablePrefInv K_dep K_chk W cut Cut t
      (((W.code.1.zipIdx).take t).foldl (depTableStep K_dep K_chk (r, cut))
        (true, (List.range r).map fun i => [i])) := by
    induction t with
    | zero =>
      refine ⟨by simp, fun w hw => ?_, ⟨fun _ => ⟨fun _ h => by omega, fun _ h => by omega⟩,
        fun _ => rfl⟩, fun _ => ⟨fun i u => by simp [List.getD_eq_getElem?_getD, i.isLt],
        fun _ h => by omega⟩⟩
      simp only [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : w < r), Option.map_some, Option.getD_some,
        List.length_singleton, List.mem_singleton]
      exact ⟨hK1, fun u hu => Or.inl (hu ▸ by omega)⟩
    | succ t ih =>
      have ht_zip : t < (W.code.1.zipIdx).length := by simp [hlen_code]; omega
      rw [List.take_succ_eq_append_getElem ht_zip, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      simpa only [List.getElem_zipIdx, zero_add] using
        depTablePrefInv_succ K_dep K_chk hK1 hK W cut Cut hcut_iff (by omega) (ih (by omega))
  have htake : (W.code.1.zipIdx).take W.size = W.code.1.zipIdx :=
    List.take_of_length_le (by simp [hlen_code])
  obtain ⟨hL, hbd, hok_iff, hdom⟩ := htake ▸ hinv W.size le_rfl
  refine ⟨hL, hbd, ?_, fun hok => ?_⟩
  · change (List.foldl (depTableStep K_dep K_chk (r, cut)) _ W.code.1.zipIdx).1 = true ↔ _
    rw [hok_iff]
    refine ⟨fun ⟨h1, h2⟩ => ⟨fun w => ?_, fun j hj => h2 j j.isLt hj⟩,
      fun ⟨h1, h2⟩ => ⟨fun j _ _ => h1 (.gate j), fun j _ hj => h2 j hj⟩⟩
    cases w with
    | input _ => rw [residualWireDep_input, Finset.card_singleton]; exact hK1
    | gate j =>
      by_cases hj : j ∈ Cut
      · rw [residualWireDep_gate_of_mem W Cut hj, Finset.card_singleton]; exact hK1
      · exact h1 j j.isLt hj
  · obtain ⟨hin, hgt⟩ := hdom hok
    have hwire : ∀ w : Wire r W.size, ∀ u : ℕ,
        u ∈ (buildDepTable K_dep K_chk r W.code.1 cut).2.getD w.toNat [] ↔
          ∃ d ∈ residualWireDep W Cut w, depWireToNat r d = u := by
      rintro (i | j) u
      · rw [Wire.toNat_input]
        dsimp only [buildDepTable]
        rw [hin i u, residualWireDep_input]
        simp only [Finset.mem_singleton, exists_eq_left, depWireToNat]; exact eq_comm
      · rw [Wire.toNat_gate]; exact hgt j j.isLt u
    refine ⟨hwire, fun j hj => ?_⟩
    have hj_code : j.val < W.code.1.length := by rw [hlen_code]; exact j.isLt
    have hgate_eq : W.code.1.getD j.val (.con false, []) = W.code.1[j.val]'hj_code :=
      List.getD_eq_getElem _ _ hj_code
    obtain ⟨hraw_j, hcard_j⟩ := depTable_raw_iff W Cut _ j hin fun j' _ => hgt j' j'.isLt
    have hlen_j : (dedupCap K_chk _).length ≤ K_chk :=
      dedupCap_length_le_of_card_le K_chk _ (hcard_j.trans_le ((hok_iff.mp hok).2 j j.isLt hj))
    simpa only [cutGateDeps, hgate_eq] using
      ⟨hlen_j, fun u => (mem_dedupCap_iff_of_le K_chk _ hlen_j u).trans (hraw_j u)⟩

/-- Acceptance criterion of `buildDepTable` against `residualWireDep` and `gateCheckWireDep`. -/
theorem buildDepTable_fst_eq_true_iff (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ) (Cut : Finset (Fin W.size))
    (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut) :
    (buildDepTable K_dep K_chk r W.code.1 cut).1 = true ↔
      (∀ w : Wire r W.size, (residualWireDep W Cut w).card ≤ K_dep) ∧
      (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk) :=
  (buildDepTable_spec_full K_dep K_chk hK1 hK W cut Cut hcut_iff).2.2.1

/-! ### Residual evaluation and cut-bounded `K_width`-CNF template -/

private def evalFullOp2 (op : (fullSignature 2 Bool).Op) (a b : Bool) : Bool :=
  match op with
  | .con v => v
  | .fn f => f (fun i => if i.val = 0 then a else b)

private def wireRank {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

private theorem wireRank_lines_lt {σ : Signature} {n g : ℕ} (p : Program σ n g) (j : Fin g)
    (a : Fin (σ.Arity (p.lines j).op)) :
    wireRank ((p.lines j).wires a) < wireRank (n := n) (.gate j) := by
  cases hw : (p.lines j).wires a with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j a j' hw)

private def residualEvalB2 {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r) :
    Wire r W.size → Bool
  | .input i => y i
  | .gate j =>
    if j ∈ Cut then z j
    else fullInterpretation (k := 2) (W.program.lines j).op
      fun a => residualEvalB2 W Cut z y ((W.program.lines j).wires a)
termination_by w => wireRank w
decreasing_by exact wireRank_lines_lt W.program j a

private def gateCheckB2 {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r) (j : Fin W.size) :
    Bool :=
  fullInterpretation (k := 2) (W.program.lines j).op
    fun a => residualEvalB2 W Cut z y ((W.program.lines j).wires a)

private theorem residualEvalB2_input {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r) (i : Fin r) :
    residualEvalB2 W Cut z y (.input i) = y i := by
  rw [residualEvalB2]

private theorem residualEvalB2_gate_of_mem {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r)
    {j : Fin W.size} (hj : j ∈ Cut) :
    residualEvalB2 W Cut z y (.gate j) = z j := by
  rw [residualEvalB2]; exact ite_eq_left hj

private theorem residualEvalB2_gate_of_notMem {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r)
    {j : Fin W.size} (hj : j ∉ Cut) :
    residualEvalB2 W Cut z y (.gate j) = gateCheckB2 W Cut z y j := by
  rw [residualEvalB2]; exact ite_eq_right hj

private theorem residualEvalB2_congr {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) {z₁ z₂ : Fin W.size → Bool}
    (hz : ∀ j ∈ Cut, z₁ j = z₂ j) (y : BitString r) (w : Wire r W.size) :
    residualEvalB2 W Cut z₁ y w = residualEvalB2 W Cut z₂ y w := by
  cases w with
  | input i => rw [residualEvalB2_input, residualEvalB2_input]
  | gate j =>
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases hj : j ∈ Cut
      · rw [residualEvalB2_gate_of_mem W Cut _ y hj, residualEvalB2_gate_of_mem W Cut _ y hj,
          hz j hj]
      · rw [residualEvalB2_gate_of_notMem W Cut _ y hj,
          residualEvalB2_gate_of_notMem W Cut _ y hj, gateCheckB2, gateCheckB2]
        refine congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun a => ?_)
        cases hwa : (W.program.lines j).wires a with
        | input _ => rw [residualEvalB2_input, residualEvalB2_input]
        | gate j' => exact ih j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa)

private theorem eval_eq_iff_exists_cutAssign {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (y : BitString r) (target : Bool) :
    W.eval (fullInterpretation (k := 2)) y 0 = target ↔
      ∃ z : Fin W.size → Bool,
        residualEvalB2 W Cut z y (W.outputs 0) = target ∧
        ∀ j ∈ Cut, gateCheckB2 W Cut z y j = z j := by
  have htrace_gate (j : Fin W.size) :
      W.program.trace (fullInterpretation (k := 2)) y (.gate j) =
        fullInterpretation (k := 2) (W.program.lines j).op
          fun a => W.program.trace (fullInterpretation (k := 2)) y ((W.program.lines j).wires a) :=
    (W.program.lines_eval (fullInterpretation (k := 2)) y j).symm
  have hres_eq (z : Fin W.size → Bool) (hcons : ∀ j ∈ Cut, gateCheckB2 W Cut z y j = z j)
      (w : Wire r W.size) :
      residualEvalB2 W Cut z y w = W.program.trace (fullInterpretation (k := 2)) y w := by
    cases w with
    | input i => exact residualEvalB2_input W Cut z y i
    | gate j =>
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        have hstep : gateCheckB2 W Cut z y j =
            W.program.trace (fullInterpretation (k := 2)) y (.gate j) := by
          rw [gateCheckB2, htrace_gate]
          refine congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun a => ?_)
          cases hwa : (W.program.lines j).wires a with
          | input i => exact residualEvalB2_input W Cut z y i
          | gate j' => exact ih j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa)
        by_cases hj : j ∈ Cut
        · rw [residualEvalB2_gate_of_mem W Cut z y hj, ← hcons j hj, hstep]
        · rw [residualEvalB2_gate_of_notMem W Cut z y hj, hstep]
  constructor
  · intro hev
    let z : Fin W.size → Bool := fun j => W.program.eval (fullInterpretation (k := 2)) y j
    have hstep_z (w : Wire r W.size) :
        residualEvalB2 W Cut z y w = W.program.trace (fullInterpretation (k := 2)) y w := by
      cases w with
      | input i => exact residualEvalB2_input W Cut z y i
      | gate j =>
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          by_cases hj : j ∈ Cut
          · rw [residualEvalB2_gate_of_mem W Cut z y hj]; rfl
          · rw [residualEvalB2_gate_of_notMem W Cut z y hj, gateCheckB2, htrace_gate]
            refine congrArg (fullInterpretation (k := 2) (W.program.lines j).op)
              (funext fun a => ?_)
            cases hwa : (W.program.lines j).wires a with
            | input i => exact residualEvalB2_input W Cut z y i
            | gate j' => exact ih j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa)
    refine ⟨z, (hstep_z (W.outputs 0)).trans hev, fun j _ => ?_⟩
    rw [gateCheckB2]
    change fullInterpretation (k := 2) (W.program.lines j).op _ =
      W.program.trace (fullInterpretation (k := 2)) y (.gate j)
    rw [htrace_gate]
    exact congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun _ => hstep_z _)
  · rintro ⟨z, hout, hcons⟩
    rw [Circuit.eval, Function.comp_apply, ← hres_eq z hcons (W.outputs 0)]
    exact hout

private def lookupEnv (env : List (ℕ × Bool)) (w : ℕ) : Bool :=
  env.foldl (fun acc p => if p.1 = w then p.2 else acc) false

private theorem lookupEnv_eq_of_forall_eq {S : List ℕ} {a : List Bool} {f : ℕ → Bool}
    (hlen : S.length = a.length)
    (hagree : ∀ i (hi : i < S.length), f S[i] = a[i]'(hlen ▸ hi))
    {w : ℕ} (hw : w ∈ S) :
    lookupEnv (S.zip a) w = f w := by
  have hgen : ∀ (l : List (ℕ × Bool)) (init : Bool),
      (∀ p ∈ l, p.2 = f p.1) → (∃ p ∈ l, p.1 = w) →
      l.foldl (fun acc p => if p.1 = w then p.2 else acc) init = f w := by
    intro l
    induction l with
    | nil => intro _ _ ⟨_, h, _⟩; exact nomatch h
    | cons p l ih =>
      intro init hall hex
      rw [List.foldl_cons]
      by_cases hrest : ∃ q ∈ l, q.1 = w
      · exact ih _ (fun q hq => hall q (List.mem_cons_of_mem p hq)) hrest
      · have hp : p.1 = w := by
          rcases hex with ⟨q, hq, hqw⟩
          rcases List.mem_cons.mp hq with rfl | hql
          · exact hqw
          · exact absurd ⟨q, hql, hqw⟩ hrest
        rw [ite_eq_left hp, hall p List.mem_cons_self, hp]
        clear ih hex hall
        induction l with
        | nil => rfl
        | cons q l ihl =>
          rw [List.foldl_cons, ite_eq_right fun h => hrest ⟨q, List.mem_cons_self, h⟩]
          exact ihl fun ⟨q', hq', heq⟩ => hrest ⟨q', List.mem_cons_of_mem q hq', heq⟩
  refine hgen (S.zip a) false ?_ ?_
  · intro p hp
    obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
    have hiS : i < S.length := by simp only [List.length_zip, hlen, min_self] at hi; omega
    have hp1 : p.1 = S[i] := by simpa [List.getElem_zip] using congrArg Prod.fst hp_eq.symm
    have hp2 : p.2 = a[i]'(hlen ▸ hiS) := by
      simpa [List.getElem_zip] using congrArg Prod.snd hp_eq.symm
    rw [hp1, hp2, hagree i hiS]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨(S[i], a[i]'(hlen ▸ hi)), List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_zip, hlen, min_self]; exact hlen ▸ hi, by simp⟩, rfl⟩

private def evalCodeCutStep (par : ℕ × List ℕ × List (ℕ × Bool))
    (vals : List Bool) (elem : ((fullSignature 2 Bool).Op × List ℕ) × ℕ) : List Bool :=
  let (r, cut, env) := par
  let (gate, g) := elem
  let v :=
    if g ∈ cut then lookupEnv env (r + g)
    else evalFullOp2 gate.1 (vals.getD (gate.2.getD 0 0) false) (vals.getD (gate.2.getD 1 0) false)
  vals ++ [v]

private def evalCodeCut (r : ℕ) (gates : List ((fullSignature 2 Bool).Op × List ℕ))
    (cut : List ℕ) (env : List (ℕ × Bool)) : List Bool :=
  (gates.zipIdx).foldl (evalCodeCutStep (r, cut, env)) ((List.range r).map (lookupEnv env))

private def gateCheckCodeCut (r : ℕ) (gates : List ((fullSignature 2 Bool).Op × List ℕ))
    (cut : List ℕ) (env : List (ℕ × Bool)) (g : ℕ) : Bool :=
  let vals := evalCodeCut r gates cut env
  let gate := gates.getD g (.con false, [])
  evalFullOp2 gate.1 (vals.getD (gate.2.getD 0 0) false) (vals.getD (gate.2.getD 1 0) false)

private theorem evalFullOp2_line_code {r g : ℕ} (line : Line (fullSignature 2 Bool) r g)
    (vals : List Bool) (f : Wire r g → Bool)
    (hvals : ∀ a : Fin ((fullSignature 2 Bool).Arity line.op),
      vals.getD (line.wires a).toNat false = f (line.wires a)) :
    evalFullOp2 line.code.1 (vals.getD (line.code.2.getD 0 0) false)
        (vals.getD (line.code.2.getD 1 0) false) =
      fullInterpretation (k := 2) line.op (fun a => f (line.wires a)) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | con _ => rfl
  | fn fn =>
    let l : Line (fullSignature 2 Bool) r g := ⟨.fn fn, wires⟩
    have h0 : 0 < (fullSignature 2 Bool).Arity (.fn fn) := by simp [fullSignature]
    have h1 : 1 < (fullSignature 2 Bool).Arity (.fn fn) := by simp [fullSignature]
    have hg0 : l.code.2.getD 0 0 = (wires ⟨0, h0⟩).toNat := by
      simp [l, Line.code, List.getD_eq_getElem?_getD, h0]
    have hg1 : l.code.2.getD 1 0 = (wires ⟨1, h1⟩).toNat := by
      simp [l, Line.code, List.getD_eq_getElem?_getD, h1]
    change evalFullOp2 (.fn fn) (vals.getD (l.code.2.getD 0 0) false)
      (vals.getD (l.code.2.getD 1 0) false) = fn (fun a => f (wires a))
    rw [hg0, hg1, hvals ⟨0, h0⟩, hvals ⟨1, h1⟩, evalFullOp2]
    congr 1
    funext ⟨k, hk⟩
    rcases k with _ | _ | k
    · rfl
    · rfl
    · omega

private theorem evalCodeCut_eq_residualEvalB2 {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (cut : List ℕ) (Cut : Finset (Fin W.size)) (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut)
    (z : Fin W.size → Bool) (y : BitString r) (env : List (ℕ × Bool)) :
    (evalCodeCut r W.code.1 cut env).length = r + W.size ∧
    (∀ w : Wire r W.size,
      (∀ d ∈ residualWireDep W Cut w,
        lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
      (evalCodeCut r W.code.1 cut env).getD w.toNat false = residualEvalB2 W Cut z y w) ∧
    (∀ j : Fin W.size,
      (∀ d ∈ gateCheckWireDep W Cut j,
        lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
      gateCheckCodeCut r W.code.1 cut env j.val = gateCheckB2 W Cut z y j) := by
  have hlen_code : W.code.1.length = W.size := Circuit.length_code_fst W
  have hpref (t : ℕ) (ht : t ≤ W.size) :
      let vals := ((W.code.1.zipIdx).take t).foldl (evalCodeCutStep (r, cut, env))
        ((List.range r).map (lookupEnv env))
      vals.length = r + t ∧
      (∀ i : Fin r, vals.getD i.val false = lookupEnv env i.val) ∧
      (∀ j : Fin W.size, j.val < t →
        (∀ d ∈ residualWireDep W Cut (.gate j),
          lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
        vals.getD (r + j.val) false = residualEvalB2 W Cut z y (.gate j)) := by
    induction t with
    | zero =>
      refine ⟨by simp, fun i => by simp [List.getD_eq_getElem?_getD, i.isLt], fun _ hj => by omega⟩
    | succ t ih =>
      have ht_lt : t < W.size := by omega
      have ht_zip : t < (W.code.1.zipIdx).length := by simp [hlen_code, ht_lt]
      obtain ⟨hL, hin, hgt⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem ht_zip, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      simp only [List.getElem_zipIdx, zero_add, evalCodeCutStep]
      refine ⟨by simp [hL]; omega, fun i => by
          rw [list_getD_append_singleton _ _ _ (by omega), hL, ite_eq_right (by omega)]
          exact hin i,
        fun k hk hag => ?_⟩
      rw [list_getD_append_singleton _ _ _ (by omega), hL]
      by_cases hkt : k.val = t
      · have hkj : k = ⟨t, ht_lt⟩ := Fin.ext hkt; subst hkj
        rw [ite_eq_left rfl]
        by_cases hcut : t ∈ cut
        · have hCut : (⟨t, ht_lt⟩ : Fin W.size) ∈ Cut := (hcut_iff ⟨t, ht_lt⟩).mp hcut
          rw [ite_eq_left hcut, residualEvalB2_gate_of_mem W Cut z y hCut]
          exact hag (.inr ⟨t, ht_lt⟩) (by rw [residualWireDep_gate_of_mem W Cut hCut]; simp)
        · have hnotCut : (⟨t, ht_lt⟩ : Fin W.size) ∉ Cut :=
            fun h => hcut ((hcut_iff ⟨t, ht_lt⟩).mpr h)
          rw [ite_eq_right hcut, residualEvalB2_gate_of_notMem W Cut z y hnotCut, gateCheckB2,
            code_getElem_eq_lines W ⟨t, ht_lt⟩]
          refine evalFullOp2_line_code (W.program.lines ⟨t, ht_lt⟩) _
            (residualEvalB2 W Cut z y) fun a => ?_
          have hsub : ∀ d ∈ residualWireDep W Cut ((W.program.lines ⟨t, ht_lt⟩).wires a),
              lookupEnv env (depWireToNat r d) = Sum.elim y z d := fun d hd =>
            hag d (residualWireDep_gate_of_notMem W Cut hnotCut ▸
              Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hd⟩)
          cases hwa : (W.program.lines ⟨t, ht_lt⟩).wires a with
          | input i =>
            rw [Wire.toNat_input, hin i, residualEvalB2_input]
            exact hsub (.inl i) (by rw [hwa, residualWireDep_input]; simp)
          | gate j' =>
            rw [Wire.toNat_gate]
            exact hgt j' (W.program.lt_of_lines_wires_eq_gate ⟨t, ht_lt⟩ a j' hwa)
              (by rwa [← hwa])
      · rw [ite_eq_right (by omega)]; exact hgt k (by omega) hag
  have htake : (W.code.1.zipIdx).take W.size = W.code.1.zipIdx :=
    List.take_of_length_le (by simp [hlen_code])
  obtain ⟨hL, hin, hgt⟩ := htake ▸ hpref W.size le_rfl
  have hwire : ∀ w : Wire r W.size,
      (∀ d ∈ residualWireDep W Cut w, lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
      (evalCodeCut r W.code.1 cut env).getD w.toNat false = residualEvalB2 W Cut z y w := by
    rintro (i | j) hag
    · rw [Wire.toNat_input, residualEvalB2_input, evalCodeCut, hin i]
      exact hag (.inl i) (by rw [residualWireDep_input]; simp)
    · exact hgt j j.isLt hag
  refine ⟨hL, hwire, fun j hag => ?_⟩
  have hj_code : j.val < W.code.1.length := by rw [hlen_code]; exact j.isLt
  have hgate_eq : W.code.1.getD j.val (.con false, []) = (W.program.lines j).code := by
    rw [List.getD_eq_getElem _ _ hj_code, code_getElem_eq_lines W j]
  rw [gateCheckCodeCut, hgate_eq, gateCheckB2]
  exact evalFullOp2_line_code (W.program.lines j) (evalCodeCut r W.code.1 cut env)
    (residualEvalB2 W Cut z y) fun a =>
      hwire _ fun d hd => hag d (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hd⟩)

private def reindexWire (r : ℕ) (cut : List ℕ) (w : ℕ) : ℕ :=
  if w < r then w else r + cut.idxOf (w - r)

/-- Build the `K_chk + 1`-CNF template encoding `W(y) = target` using `cut.length` auxiliary cut
variables `r .. r + cut.length - 1`. -/
def circuitCutCNF (K_dep K_chk : ℕ) (r : ℕ)
    (code : List ((fullSignature 2 Bool).Op × List ℕ) × List ℕ) (cut : List ℕ) (target : Bool) :
    CNF ℕ :=
  let tbl := (buildDepTable K_dep K_chk r code.1 cut).2
  let cutClauses : CNF ℕ := cut.flatMap fun c =>
    let S := cutGateDeps K_chk code.1 tbl c
    (BitString.enumList (min S.length K_chk)).map fun a =>
      let val := gateCheckCodeCut r code.1 cut (S.zip a) c
      (reindexWire r cut (r + c), val) ::
        (S.zip a).map fun p => (reindexWire r cut p.1, !p.2)
  let out := code.2.getD 0 0
  let S_out := tbl.getD out []
  let outClauses : CNF ℕ :=
    (BitString.enumList (min S_out.length K_dep)).flatMap fun a =>
      let val := (evalCodeCut r code.1 cut (S_out.zip a)).getD out false
      if val = target then []
      else [(S_out.zip a).map fun p => (reindexWire r cut p.1, !p.2)]
  cutClauses ++ outClauses

/-- Width (`≤ K_chk + 1`) and variable range (`< r + cut.length`) of `circuitCutCNF`. -/
theorem circuitCutCNF_width_and_vars (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (Cut : Finset (Fin W.size)) (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut)
    (target : Bool) :
    (∀ cl ∈ circuitCutCNF K_dep K_chk r W.code cut target, cl.length ≤ K_chk + 1) ∧
    (∀ cl ∈ circuitCutCNF K_dep K_chk r W.code cut target, ∀ lit ∈ cl, lit.1 < r + cut.length) := by
  obtain ⟨htbl_len, hbd, _, _⟩ := buildDepTable_spec_full K_dep K_chk hK1 hK W cut Cut hcut_iff
  set tbl := (buildDepTable K_dep K_chk r W.code.1 cut).2
  have hreidx_lt : ∀ w, (w < r ∨ ∃ c ∈ cut, w = r + c) → reindexWire r cut w < r + cut.length := by
    rintro w (hwr | ⟨c, hc, rfl⟩)
    · rw [reindexWire, ite_eq_left hwr]; omega
    · rw [reindexWire, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      have := List.idxOf_lt_length_of_mem hc; omega
  have hS_lt (S : List ℕ) (hS : ∀ w ∈ S, w < r ∨ ∃ c ∈ cut, w = r + c) (a : List Bool) :
      ∀ lit ∈ (S.zip a).map fun p => (reindexWire r cut p.1, !p.2), lit.1 < r + cut.length := by
    intro lit hlit
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlit
    exact hreidx_lt p.1 (hS p.1 (List.of_mem_zip hp).1)
  have htbl_mem (w u : ℕ) (hu : u ∈ tbl.getD w []) : u < r ∨ ∃ c ∈ cut, u = r + c := by
    by_cases hw : w < r + W.size
    · exact (hbd w hw).2 u hu |>.imp id fun ⟨c, hc, _, h⟩ => ⟨c, hc, h⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hu; exact nomatch hu
  have hcut_deps_mem (c u : ℕ) (hu : u ∈ cutGateDeps K_chk W.code.1 tbl c) :
      u < r ∨ ∃ c' ∈ cut, u = r + c' := by
    obtain ⟨w, _, huw⟩ := List.mem_flatMap.mp (dedupCap_subset K_chk _ hu)
    exact htbl_mem w u huw
  constructor
  · intro cl hcl
    simp only [circuitCutCNF, List.mem_append, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨c, _, a, ha, rfl⟩ | ⟨a, ha, hif⟩
    · have : ((cutGateDeps K_chk W.code.1 (buildDepTable K_dep K_chk r W.code.1 cut).2 c).zip
          a).length ≤ K_chk := by
        rw [List.length_zip, BitString.mem_enumList.mp ha]; omega
      simp only [List.length_cons, List.length_map]; omega
    · split_ifs at hif
      · exact nomatch hif
      · rw [List.mem_singleton] at hif; subst hif
        rw [List.length_map, List.length_zip, BitString.mem_enumList.mp ha]; omega
  · intro cl hcl lit hlit
    simp only [circuitCutCNF, List.mem_append, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨c, hc, a, _, rfl⟩ | ⟨a, _, hif⟩
    · rcases List.mem_cons.mp hlit with rfl | hlit'
      · exact hreidx_lt (r + c) (Or.inr ⟨c, hc, rfl⟩)
      · exact hS_lt _ (hcut_deps_mem c) a lit hlit'
    · split_ifs at hif
      · exact nomatch hif
      · rw [List.mem_singleton] at hif; subst hif
        exact hS_lt _ (htbl_mem _) a lit hlit

private theorem clause_eval_neg_zip_false (σ : ℕ → Bool) (f : ℕ → ℕ) (S : List ℕ) :
    Clause.eval σ ((S.zip (S.map (σ ∘ f))).map fun p => (f p.1, !p.2)) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨lit, hlit, hval⟩ := List.any_eq_true.mp h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlit
  obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
  have hiS : i < S.length := by
    simp only [List.length_zip, List.length_map, min_self] at hi; exact hi
  have hp1 : p.1 = S[i] := by simpa [List.getElem_zip] using congrArg Prod.fst hp_eq.symm
  have hp2 : p.2 = σ (f S[i]) := by simpa [List.getElem_zip] using congrArg Prod.snd hp_eq.symm
  simp only [Literal.eval, hp1, hp2, beq_iff_eq] at hval
  cases hσ : σ (f S[i]) <;> simp [hσ] at hval

private theorem clause_eval_neg_zip_true_of_ne (σ : ℕ → Bool) (f : ℕ → ℕ) (S : List ℕ)
    (a : List Bool) (ha : a.length = S.length) {i : ℕ} (hi : i < S.length)
    (hne : σ (f S[i]) ≠ a[i]'(ha ▸ hi)) :
    Clause.eval σ ((S.zip a).map fun p => (f p.1, !p.2)) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨(f S[i], !(a[i]'(ha ▸ hi))), List.mem_map.mpr ⟨(S[i], a[i]'(ha ▸ hi)),
    List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, ha, min_self]; exact hi, by simp⟩, rfl⟩,
    ?_⟩
  cases h1 : σ (f S[i]) <;> cases h2 : a[i]'(ha ▸ hi) <;> simp_all

/-- Shared agreement lemma: when `a` matches `σ ∘ reindexWire r cut` along `S` and `S` covers a
boundary set `D` with every `.inr k ∈ D` inside `Cut`, `lookupEnv (S.zip a)` matches
`Sum.elim y zFull`. -/
private theorem lookupEnv_cut_agree {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (cut : List ℕ) (Cut : Finset (Fin W.size))
    (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut)
    (y : BitString r) (z : Fin cut.length → Bool)
    (S : List ℕ) (a : List Bool) (ha : S.length = a.length)
    (hmatch : ∀ i (hi : i < S.length),
      (fun v => if hv : v < r then y ⟨v, hv⟩
        else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false)
          (reindexWire r cut S[i]) = a[i]'(ha ▸ hi))
    {d : Fin r ⊕ Fin W.size} (hmemS : depWireToNat r d ∈ S)
    (hdCut : match d with | .inl _ => True | .inr k => k ∈ Cut) :
    lookupEnv (S.zip a) (depWireToNat r d) =
      Sum.elim y (fun j => if hj : j.val ∈ cut then
        z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false) d := by
  rw [lookupEnv_eq_of_forall_eq (f := fun w =>
    (fun v => if hv : v < r then y ⟨v, hv⟩
      else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false) (reindexWire r cut w))
    ha hmatch hmemS]
  cases d with
  | inl i => simp only [depWireToNat, reindexWire, i.isLt, ↓reduceIte, ↓reduceDIte, Sum.elim_inl]
  | inr j =>
    have hj : j.val ∈ cut := (hcut_iff j).mpr hdCut
    have hidx : cut.idxOf j.val < cut.length := List.idxOf_lt_length_of_mem hj
    simp only [depWireToNat, reindexWire, show ¬(r + j.val < r) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, show ¬(r + cut.idxOf j.val < r) by omega, ↓reduceDIte, hidx, hj,
      Sum.elim_inr]

private theorem circuitCutCNF_cutClauses_iff (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk r W.code.1 cut).1 = true)
    (y : BitString r) (z : Fin cut.length → Bool) :
    let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
    let tbl := (buildDepTable K_dep K_chk r W.code.1 cut).2
    let σ : ℕ → Bool := fun v => if hv : v < r then y ⟨v, hv⟩
      else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false
    let zFull : Fin W.size → Bool := fun j =>
      if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false
    (∀ c ∈ cut, ∀ a : List Bool, a.length = min (cutGateDeps K_chk W.code.1 tbl c).length K_chk →
      Clause.eval σ ((reindexWire r cut (r + c),
        gateCheckCodeCut r W.code.1 cut ((cutGateDeps K_chk W.code.1 tbl c).zip a) c) ::
        ((cutGateDeps K_chk W.code.1 tbl c).zip a).map
          fun p => (reindexWire r cut p.1, !p.2)) = true) ↔
      ∀ j ∈ Cut, gateCheckB2 W Cut zFull y j = zFull j := by
  intro Cut tbl σ zFull
  have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by simp [Cut]
  obtain ⟨htbl_len, hbd, _, hdom⟩ := buildDepTable_spec_full K_dep K_chk hK1 hK W cut Cut hcut_iff
  obtain ⟨_, hchk_dom⟩ := hdom hok
  have htbl_inr (w : ℕ) (k : Fin W.size) (hmem : r + k.val ∈ tbl.getD w []) : k ∈ Cut := by
    by_cases hw : w < r + W.size
    · rcases (hbd w hw).2 (r + k.val) hmem with hlt | ⟨c', hc', _, heq⟩
      · omega
      · exact (hcut_iff k).mp (show k.val = c' by omega ▸ hc')
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp [tbl]; omega)] at hmem
      exact nomatch hmem
  have hhead_eq (j : Fin W.size) (hj : j ∈ Cut) : σ (reindexWire r cut (r + j.val)) = zFull j := by
    have hjc : j.val ∈ cut := (hcut_iff j).mpr hj
    have hidx : cut.idxOf j.val < cut.length := List.idxOf_lt_length_of_mem hjc
    simp only [reindexWire, show ¬(r + j.val < r) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      σ, show ¬(r + cut.idxOf j.val < r) by omega, ↓reduceDIte, hidx, zFull, hjc]
  refine ⟨fun hall j hj => ?_, fun hcons c hc a ha => ?_⟩
  · obtain ⟨hS_le, hS_mem⟩ := hchk_dom j hj
    set S := cutGateDeps K_chk W.code.1 tbl j.val
    have hcl := hall j.val ((hcut_iff j).mpr hj) (S.map (σ ∘ reindexWire r cut))
      (by simp only [List.length_map, S, tbl, Nat.min_eq_left hS_le])
    rw [Clause.eval_cons, Bool.or_eq_true, Literal.eval_eq_true_iff,
      clause_eval_neg_zip_false σ (reindexWire r cut) S, Bool.false_eq_true, or_false] at hcl
    have hchk_eq := (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y
      (S.zip (S.map (σ ∘ reindexWire r cut)))).2.2 j fun d hd =>
      lookupEnv_cut_agree W cut Cut hcut_iff y z S _ (by simp) (fun i hi => by simp [σ])
        ((hS_mem _).mpr ⟨d, hd, rfl⟩) (by cases d with
          | inl _ => trivial
          | inr k =>
            obtain ⟨w, _, huw⟩ := List.mem_flatMap.mp
              (dedupCap_subset K_chk _ ((hS_mem _).mpr ⟨.inr k, hd, rfl⟩))
            exact htbl_inr w k huw)
    rw [hchk_eq, hhead_eq j hj] at hcl; exact hcl.symm
  · let j : Fin W.size := ⟨c, hcut_lt c hc⟩
    have hj : j ∈ Cut := (hcut_iff j).mp hc
    obtain ⟨hS_le, hS_mem⟩ := hchk_dom j hj
    set S := cutGateDeps K_chk W.code.1 tbl c
    have ha_eq : a.length = S.length := by rwa [Nat.min_eq_left hS_le] at ha
    rw [Clause.eval_cons, Bool.or_eq_true, Literal.eval_eq_true_iff]
    by_cases hm : ∀ i (hi : i < S.length), σ (reindexWire r cut S[i]) = a[i]'(ha_eq ▸ hi)
    · left
      have hchk_eq := (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y (S.zip a)).2.2 j
        fun d hd => lookupEnv_cut_agree W cut Cut hcut_iff y z S a ha_eq.symm hm
          ((hS_mem _).mpr ⟨d, hd, rfl⟩) (by cases d with
            | inl _ => trivial
            | inr k =>
              obtain ⟨w, _, huw⟩ := List.mem_flatMap.mp
                (dedupCap_subset K_chk _ ((hS_mem _).mpr ⟨.inr k, hd, rfl⟩))
              exact htbl_inr w k huw)
      rw [hchk_eq, hhead_eq j hj, hcons j hj]
    · right; push Not at hm; obtain ⟨i, hi, hne⟩ := hm
      exact clause_eval_neg_zip_true_of_ne σ (reindexWire r cut) S a ha_eq hi hne

private theorem circuitCutCNF_outClauses_iff (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (hok : (buildDepTable K_dep K_chk r W.code.1 cut).1 = true)
    (y : BitString r) (target : Bool) (z : Fin cut.length → Bool) :
    let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
    let tbl := (buildDepTable K_dep K_chk r W.code.1 cut).2
    let σ : ℕ → Bool := fun v => if hv : v < r then y ⟨v, hv⟩
      else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false
    let zFull : Fin W.size → Bool := fun j =>
      if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false
    (∀ a : List Bool, a.length = min (tbl.getD (W.code.2.getD 0 0) []).length K_dep →
      CNF.eval σ (if (evalCodeCut r W.code.1 cut ((tbl.getD (W.code.2.getD 0 0) []).zip a)).getD
          (W.code.2.getD 0 0) false = target then []
        else [((tbl.getD (W.code.2.getD 0 0) []).zip a).map
          fun p => (reindexWire r cut p.1, !p.2)]) = true) ↔
      residualEvalB2 W Cut zFull y (W.outputs 0) = target := by
  intro Cut tbl σ zFull
  have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by simp [Cut]
  obtain ⟨htbl_len, hbd, _, hdom⟩ := buildDepTable_spec_full K_dep K_chk hK1 hK W cut Cut hcut_iff
  obtain ⟨hwire_dom, _⟩ := hdom hok
  have htbl_inr (w : ℕ) (k : Fin W.size) (hmem : r + k.val ∈ tbl.getD w []) : k ∈ Cut := by
    by_cases hw : w < r + W.size
    · rcases (hbd w hw).2 (r + k.val) hmem with hlt | ⟨c', hc', _, heq⟩
      · omega
      · exact (hcut_iff k).mp (show k.val = c' by omega ▸ hc')
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp [tbl]; omega)] at hmem
      exact nomatch hmem
  rw [show W.code.2.getD 0 0 = (W.outputs 0).toNat by simp [Circuit.code]]
  set S_out := tbl.getD (W.outputs 0).toNat []
  have hSout_le : S_out.length ≤ K_dep := (hbd _ (Wire.toNat_lt (W.outputs 0))).1
  refine ⟨fun hall => ?_, fun hres a ha => ?_⟩
  · have hcl := hall (S_out.map (σ ∘ reindexWire r cut))
      (by simp only [List.length_map, S_out, tbl, Nat.min_eq_left hSout_le])
    have hev_eq := (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y
      (S_out.zip (S_out.map (σ ∘ reindexWire r cut)))).2.1 (W.outputs 0) fun d hd =>
      lookupEnv_cut_agree W cut Cut hcut_iff y z S_out _ (by simp) (fun i hi => by simp [σ])
        ((hwire_dom (W.outputs 0) _).mpr ⟨d, hd, rfl⟩) (by cases d with
          | inl _ => trivial
          | inr k => exact htbl_inr _ k ((hwire_dom (W.outputs 0) _).mpr ⟨.inr k, hd, rfl⟩))
    rw [hev_eq] at hcl; split_ifs at hcl with heq
    · exact heq
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true,
        clause_eval_neg_zip_false σ (reindexWire r cut) S_out] at hcl
      cases hcl
  · have ha_eq : a.length = S_out.length := by rwa [Nat.min_eq_left hSout_le] at ha
    split_ifs with heq
    · rfl
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true]
      by_cases hm : ∀ i (hi : i < S_out.length), σ (reindexWire r cut S_out[i]) = a[i]'(ha_eq ▸ hi)
      · exfalso
        have hev_eq := (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y
          (S_out.zip a)).2.1 (W.outputs 0) fun d hd =>
          lookupEnv_cut_agree W cut Cut hcut_iff y z S_out a ha_eq.symm hm
            ((hwire_dom (W.outputs 0) _).mpr ⟨d, hd, rfl⟩) (by cases d with
              | inl _ => trivial
              | inr k => exact htbl_inr _ k ((hwire_dom (W.outputs 0) _).mpr ⟨.inr k, hd, rfl⟩))
        exact heq (hev_eq.trans hres)
      · push Not at hm; obtain ⟨i, hi, hne⟩ := hm
        exact clause_eval_neg_zip_true_of_ne σ (reindexWire r cut) S_out a ha_eq hi hne

private theorem circuitCutCNF_eval_iff_cutAssign (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk r W.code.1 cut).1 = true)
    (y : BitString r) (target : Bool) (z : Fin cut.length → Bool) :
    let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
    let σ : ℕ → Bool := fun v => if hv : v < r then y ⟨v, hv⟩
      else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false
    let zFull : Fin W.size → Bool := fun j =>
      if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false
    (circuitCutCNF K_dep K_chk r W.code cut target).eval σ = true ↔
      residualEvalB2 W Cut zFull y (W.outputs 0) = target ∧
      ∀ j ∈ Cut, gateCheckB2 W Cut zFull y j = zFull j := by
  intro Cut σ zFull
  simp only [circuitCutCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff, BitString.mem_enumList]
  have hcut := circuitCutCNF_cutClauses_iff K_dep K_chk hK1 hK W cut hcut_lt hok y z
  have hout := circuitCutCNF_outClauses_iff K_dep K_chk hK1 hK W cut hok y target z
  dsimp only at hcut hout
  rw [hcut, hout, and_comm]

/-- **Exact semantic equivalence of `circuitCutCNF`**: when `buildDepTable` succeeds on a valid
cut `cut`, `W.eval I₂ y 0 = target` iff there is a cut assignment `z : Fin cut.length → Bool`
satisfying `circuitCutCNF K_dep K_chk r W.code cut target` alongside `y`. -/
theorem eval_eq_iff_exists_eval_circuitCutCNF (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk r W.code.1 cut).1 = true)
    (y : BitString r) (target : Bool) :
    W.eval (fullInterpretation (k := 2)) y 0 = target ↔
      ∃ z : Fin cut.length → Bool,
        (circuitCutCNF K_dep K_chk r W.code cut target).eval
          (fun v => if hv : v < r then y ⟨v, hv⟩
            else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false) = true := by
  let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
  rw [eval_eq_iff_exists_cutAssign W Cut y target]
  constructor
  · rintro ⟨zFull, hout, hcons⟩
    let z : Fin cut.length → Bool :=
      fun i => zFull ⟨cut[i.val], hcut_lt _ (List.getElem_mem i.isLt)⟩
    refine ⟨z, (circuitCutCNF_eval_iff_cutAssign K_dep K_chk hK1 hK W cut hcut_lt hok y target
      z).mpr ?_⟩
    have hz_eq : ∀ j ∈ Cut,
        (if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false) =
          zFull j := fun j hj => by
      have hjc : j.val ∈ cut := (Finset.mem_filter.mp hj).2
      simp only [hjc, ↓reduceDIte, z]
      exact congrArg zFull (Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hjc)))
    refine ⟨(residualEvalB2_congr W Cut hz_eq y (W.outputs 0)).trans hout, fun j hj => ?_⟩
    dsimp only; rw [hz_eq j hj, gateCheckB2]
    have harg : (fun a => residualEvalB2 W Cut _ y ((W.program.lines j).wires a)) =
        (fun a => residualEvalB2 W Cut zFull y ((W.program.lines j).wires a)) :=
      funext fun _ => residualEvalB2_congr W Cut hz_eq y _
    rw [harg]; exact hcons j hj
  · rintro ⟨z, hev⟩
    exact ⟨fun j => if hj : j.val ∈ cut then
        z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false,
      (circuitCutCNF_eval_iff_cutAssign K_dep K_chk hK1 hK W cut hcut_lt hok y target z).mp hev⟩

/-! ### Polynomial-time certificates for `buildDepTable`, `evalCodeCut`, and `circuitCutCNF` -/

/-- Encoded gate type for `fullSignature 2 Bool`. -/
abbrev FullGate := (fullSignature 2 Bool).Op × List ℕ

/-- Encoded circuit type for `fullSignature 2 Bool`. -/
abbrev FullCode := List FullGate × List ℕ

/-- Canonical gate encoding over `encFullOp2`. -/
abbrev encFullGate : FullGate ↪ List Bool := Circuit.encGate encFullOp2

/-- Canonical circuit-code encoding over `encFullOp2`. -/
abbrev encFullCode : FullCode ↪ List Bool := Circuit.encCode encFullOp2

section PolyTimeCerts

attribute [local irreducible] encUnary encNat encFullOp2

private theorem computableInPolyTime_dedupCap (cap : ℕ) :
    ComputableInPolyTime (dedupCap cap) (encList encNat) (encList encNat) := by
  have hstep : ComputableInPolyTime (fun p : List ℕ × ℕ => dedupCapStep cap p.1 p.2)
      (encProd (encList encNat) encNat) (encList encNat) := by
    polytime [dedupCapStep]
  refine (ComputableInPolyTime.foldl_spec (encIn := encList encNat) (encA := encNat)
    (encB := encList encNat) (encL := encList encNat) ComputableInPolyTime.id'
    (ComputableInPolyTime.const []) hstep
    (invariant := fun l _ st => st.length ≤ cap + 1 ∧ ∀ x ∈ st, x ∈ l)
    (fun _ => ⟨Nat.zero_le _, fun _ h => nomatch h⟩)
    (fun _ _ _ _ hpre ⟨hlen, hsub⟩ => ⟨dedupCapStep_length_le hlen, fun x hx =>
      (dedupCapStep_subset hx).elim (hsub x) fun h =>
        h ▸ hpre.subset (List.mem_append_right _ (List.mem_singleton_self _))⟩)
    (size := fun l => (cap + 1) * (2 * (encList encNat l).length + 1))
    (PolyBounded.of_forall_le (2 * (cap + 1) + 1) 1 fun l => by
      have : 1 ≤ (encList encNat l).length + 1 := Nat.succ_pos _; rw [pow_one]; nlinarith)
    (fun l _ st _ ⟨hlen, hsub⟩ =>
      (length_encList_le encNat st (b := (encList encNat l).length) fun _ hx =>
        length_le_encList_of_mem encNat (hsub _ hx)).trans (Nat.mul_le_mul_right _ hlen))).1

private theorem computableInPolyTime_depTableStep (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (Bool × List (List ℕ))) × (FullGate × ℕ) =>
        depTableStep K_dep K_chk q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encUnary (encList encNat))
          (encProd encBool (encList (encList encNat))))
        (encProd encFullGate encUnary))
      (encProd encBool (encList (encList encNat))) := by
  let encQ := encProd (encProd (encProd encUnary (encList encNat))
    (encProd encBool (encList (encList encNat)))) (encProd encFullGate encUnary)
  have hraw : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (Bool × List (List ℕ))) × (FullGate × ℕ) =>
        (q.2.1.2.take 2).flatMap fun w => q.1.2.2.getD w []) encQ (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput (by polytime)
      (ComputableInPolyTime.listGetD_binary [] (by polytime) (by polytime))
  have hchild : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × (Bool × List (List ℕ))) × (FullGate × ℕ) =>
        dedupCap K_chk ((q.2.1.2.take 2).flatMap fun w => q.1.2.2.getD w []))
      encQ (encList encNat) :=
    ((computableInPolyTime_dedupCap K_chk).comp hraw).of_enc_eq fun _ => rfl
  polytime [depTableStep]

/-- Polynomial-time certificate for `buildDepTable`. -/
theorem computableInPolyTime_buildDepTable (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × List ℕ => buildDepTable K_dep K_chk p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encFullGate)) (encList encNat))
      (encProd encBool (encList (encList encNat))) := by
  let encIn := encProd (encProd encUnary (encList encFullGate)) (encList encNat)
  let encPar := encProd encUnary (encList encNat)
  let encSt := encProd encBool (encList (encList encNat))
  let encEl := encProd encFullGate encUnary
  have hpar : ComputableInPolyTime (fun p : (ℕ × List FullGate) × List ℕ => (p.1.1, p.2))
      encIn encPar := by polytime
  have hlist : ComputableInPolyTime (fun p : (ℕ × List FullGate) × List ℕ => p.1.2.zipIdx)
      encIn (encList encEl) := by polytime
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × List ℕ => (true, (List.range p.1.1).map fun i => [i]))
      encIn encSt := by polytime
  let M : ℕ := max 1 K_dep
  refine (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encP := encPar) (encB := encSt)
    (encA := encEl) (encL := encList encEl) hpar hlist hinit
    (computableInPolyTime_depTableStep K_dep K_chk)
    (invariant := fun p consumed st =>
      st.2.length = p.1.1 + consumed.length ∧
      ∀ d ∈ st.2, d.length ≤ M ∧ ∀ u ∈ d, u ≤ p.1.1 + p.1.2.length)
    (fun p => ⟨by simp, fun d hd => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      have := List.mem_range.mp hi
      exact ⟨by simp [M], fun u hu => by rw [List.mem_singleton] at hu; omega⟩⟩)
    (fun p consumed st el hpre ⟨hL, hbd⟩ => by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp
        (hpre.subset (List.mem_append_right _ (List.mem_singleton_self _)))
      rw [List.length_zipIdx] at hk
      have hel_snd : el.2 < p.1.2.length := by
        have : el.2 = k := by simpa [List.getElem_zipIdx] using congrArg Prod.snd heq.symm
        omega
      have hraw_bd : ∀ u ∈ ((el.1.2.take 2).flatMap fun w => st.2.getD w []),
          u ≤ p.1.1 + p.1.2.length := by
        intro u hu; obtain ⟨w, _, huw⟩ := List.mem_flatMap.mp hu
        by_cases hw : w < st.2.length
        · rw [List.getD_eq_getElem _ _ hw] at huw; exact (hbd _ (List.getElem_mem hw)).2 u huw
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at huw
          exact nomatch huw
      dsimp only [depTableStep]
      split_ifs with _ h2 <;> refine ⟨by simp [hL]; omega, fun d hd => ?_⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact hbd d hd
        · rw [List.mem_singleton] at hd; subst hd
          exact ⟨by simp [M], fun u hu => by rw [List.mem_singleton] at hu; omega⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact hbd d hd
        · rw [List.mem_singleton] at hd; subst hd
          exact ⟨h2.trans (le_max_right 1 K_dep),
            fun u hu => hraw_bd u (dedupCap_subset K_chk _ hu)⟩
      · rcases List.mem_append.mp hd with hd | hd
        · exact hbd d hd
        · rw [List.mem_singleton] at hd; subst hd; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩)
    (size := fun p => 3 + ((encIn p).length + 1) * (2 * (M * (2 * ((encIn p).length + 1) + 1)) + 1))
    (PolyBounded.of_forall_le (8 * M + 8) 2 fun p => by
      set N := (encIn p).length
      have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) _
      nlinarith [Nat.mul_le_mul_left (2 * M + 1) hsq])
    (fun p consumed st hpre ⟨hL, hbd⟩ => by
      have h1 : (encProd encUnary (encList encFullGate) p.1).length ≤ (encIn p).length :=
        length_le_encProd_left _ _ p
      have h2 : (encProd encUnary (encList encFullGate) p.1).length =
          2 * p.1.1 + 1 + (encList encFullGate p.1.2).length := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]
      have h3 : p.1.2.length ≤ (encList encFullGate p.1.2).length :=
        length_le_length_encList encFullGate p.1.2
      have hcons : consumed.length ≤ p.1.2.length := by
        simpa [List.length_zipIdx] using hpre.length_le
      have hlist_bd := (length_encList_le (encList encNat) st.2
        (b := M * (2 * ((encIn p).length + 1) + 1)) fun d hd =>
          (length_encList_le encNat d (b := (encIn p).length + 1) fun u hu => by
            rw [length_encNat_eq_size]
            exact (Nat.size_le_self u).trans (by have := (hbd d hd).2 u hu; omega)).trans
              (Nat.mul_le_mul_right _ (hbd d hd).1)).trans
        (Nat.mul_le_mul_right _ (by omega : st.2.length ≤ (encIn p).length + 1))
      dsimp only [encSt]; enc_len)).1

private theorem computableInPolyTime_lookupEnv :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × ℕ => lookupEnv p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNat) encBool := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Bool) × (ℕ × Bool) => if q.2.1 = q.1.1 then q.2.2 else q.1.2)
      (encProd (encProd encNat encBool) (encProd encNat encBool)) encBool := by polytime
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := encProd (encList (encProd encNat encBool)) encNat) (encP := encNat) (encB := encBool)
    (encA := encProd encNat encBool) (encL := encList (encProd encNat encBool))
    (step := fun (w : ℕ) (acc : Bool) (p : ℕ × Bool) => if p.1 = w then p.2 else acc)
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const false)
    hstep (invariant := fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (size := fun _ => 1) (PolyBounded.const 1) (fun _ _ _ _ _ => by simp [encBool_apply])).1

private theorem computableInPolyTime_evalFullOp2 :
    ComputableInPolyTime (fun p : (fullSignature 2 Bool).Op × (Bool × Bool) =>
        evalFullOp2 p.1 p.2.1 p.2.2)
      (encProd encFullOp2 (encProd encBool encBool)) encBool := by
  let _ : Finite (fullSignature 2 Bool).Op := instFiniteFullOp2Bool
  exact ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_evalCodeCut :
    ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × (List ℕ × List (ℕ × Bool)) =>
        evalCodeCut p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList encFullGate))
        (encProd (encList encNat) (encList (encProd encNat encBool))))
      (encList encBool) := by
  let encIn := encProd (encProd encUnary (encList encFullGate))
    (encProd (encList encNat) (encList (encProd encNat encBool)))
  let encPar := encProd encUnary (encProd (encList encNat) (encList (encProd encNat encBool)))
  let encEl := encProd encFullGate encUnary
  have hlk := computableInPolyTime_lookupEnv
  have hevOp := computableInPolyTime_evalFullOp2
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × (List ℕ × List (ℕ × Bool)) => (p.1.1, p.2.1, p.2.2))
      encIn encPar := by polytime
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × (List ℕ × List (ℕ × Bool)) => p.1.2.zipIdx)
      encIn (encList encEl) := by polytime
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × (List ℕ × List (ℕ × Bool)) =>
        (List.range p.1.1).map (lookupEnv p.2.2)) encIn (encList encBool) := by polytime
  let encStep := encProd (encProd encPar (encList encBool)) encEl
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ × List (ℕ × Bool)) × List Bool) × (FullGate × ℕ) =>
        evalCodeCutStep q.1.1 q.1.2 q.2) encStep (encList encBool) := by
    have ha0 : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ × List (ℕ × Bool)) × List Bool) × (FullGate × ℕ) =>
          q.1.2.getD (q.2.1.2.getD 0 0) false) encStep encBool :=
      ComputableInPolyTime.listGetD_binary false (by polytime)
        (ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime))
    have ha1 : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ × List (ℕ × Bool)) × List Bool) × (FullGate × ℕ) =>
          q.1.2.getD (q.2.1.2.getD 1 0) false) encStep encBool :=
      ComputableInPolyTime.listGetD_binary false (by polytime)
        (ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime))
    polytime [evalCodeCutStep]
  exact (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encP := encPar)
    (encB := encList encBool) (encA := encEl) (encL := encList encEl) hpar hlist hinit hstep
    (invariant := fun p consumed vals => vals.length = p.1.1 + consumed.length)
    (fun _ => by simp) (fun _ _ _ _ _ hL => by simp [evalCodeCutStep, hL]; omega)
    (size := fun p => 3 * ((encIn p).length + 1))
    (PolyBounded.of_forall_le 3 1 fun _ => by rw [pow_one])
    (fun p consumed vals hpre hL => by
      have h1 : (encProd encUnary (encList encFullGate) p.1).length ≤ (encIn p).length :=
        length_le_encProd_left _ _ p
      have h2 : (encProd encUnary (encList encFullGate) p.1).length =
          2 * p.1.1 + 1 + (encList encFullGate p.1.2).length := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]
      have h3 : p.1.2.length ≤ (encList encFullGate p.1.2).length :=
        length_le_length_encList encFullGate p.1.2
      have h4 : consumed.length ≤ p.1.2.length := by simpa [List.length_zipIdx] using hpre.length_le
      have hbd := length_encList_le encBool vals (b := 1) fun _ _ => by simp [encBool_apply]
      omega)).1

private theorem computableInPolyTime_enumList_min {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) (K : ℕ) :
    ComputableInPolyTime (fun a => BitString.enumList (min (f a) K)) encIn (encList encBits) := by
  have hmin : ComputableInPolyTime (fun a => min (f a) K) encIn encUnary :=
    ((ComputableInPolyTime.unary_le' hf (ComputableInPolyTime.const K)).ite hf
      (ComputableInPolyTime.const K)).of_enc_eq fun a =>
      congrArg encUnary (by simp only [decide_eq_true_eq]; split_ifs <;> omega)
  exact ComputableInPolyTime.bitsEnumList_of_polyBounded hmin
    (PolyBounded.of_forall_le (2 ^ K) 0 fun _ => by
      rw [pow_zero, mul_one]; exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.min_le_right _ _))

private theorem computableInPolyTime_cutGateDeps (K_chk : ℕ) :
    ComputableInPolyTime
      (fun q : (List FullGate × List (List ℕ)) × ℕ => cutGateDeps K_chk q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encFullGate) (encList (encList encNat))) encNat)
      (encList encNat) := by
  let encQ := encProd (encProd (encList encFullGate) (encList (encList encNat))) encNat
  have hgate : ComputableInPolyTime
      (fun q : (List FullGate × List (List ℕ)) × ℕ => q.1.1.getD q.2 (FullOp.con false, []))
      encQ encFullGate :=
    ComputableInPolyTime.listGetD_binary (encA := encFullGate) (FullOp.con false, [])
      (by polytime) (by polytime)
  have hargs : ComputableInPolyTime
      (fun q : (List FullGate × List (List ℕ)) × ℕ =>
        (q.1.1.getD q.2 (FullOp.con false, [])).2.take 2)
      encQ (encList encNat) := by
    have hgate' : ComputableInPolyTime
        (fun q : (List FullGate × List (List ℕ)) × ℕ => q.1.1.getD q.2 (FullOp.con false, []))
        encQ (encProd encFullOp2 (encList encNat)) := hgate
    polytime
  have hraw : ComputableInPolyTime
      (fun q : (List FullGate × List (List ℕ)) × ℕ =>
        ((q.1.1.getD q.2 (FullOp.con false, [])).2.take 2).flatMap fun w => q.1.2.getD w [])
      encQ (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hargs
      (ComputableInPolyTime.listGetD_binary [] (by polytime) (by polytime))
  exact ((computableInPolyTime_dedupCap K_chk).comp hraw).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_gateCheckCodeCut :
    ComputableInPolyTime
      (fun q : ((ℕ × List FullGate) × (List ℕ × List (ℕ × Bool))) × ℕ =>
        gateCheckCodeCut q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encProd encUnary (encList encFullGate))
          (encProd (encList encNat) (encList (encProd encNat encBool)))) encNat) encBool := by
  let Q := ((ℕ × List FullGate) × (List ℕ × List (ℕ × Bool))) × ℕ
  let encQ := encProd (encProd (encProd encUnary (encList encFullGate))
    (encProd (encList encNat) (encList (encProd encNat encBool)))) encNat
  have hevCut := computableInPolyTime_evalCodeCut
  have hevOp := computableInPolyTime_evalFullOp2
  have hvals : ComputableInPolyTime
      (fun q : Q => evalCodeCut q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) encQ (encList encBool) := by
    polytime
  have hgate : ComputableInPolyTime
      (fun q : Q => q.1.1.2.getD q.2 (FullOp.con false, []))
      encQ (encProd encFullOp2 (encList encNat)) :=
    ComputableInPolyTime.listGetD_binary (encA := encFullGate) (FullOp.con false, [])
      (by polytime) (by polytime)
  have hargs : ComputableInPolyTime
      (fun q : Q => (q.1.1.2.getD q.2 (FullOp.con false, [])).2) encQ (encList encNat) := by
    polytime
  have ha0 : ComputableInPolyTime
      (fun q : Q =>
        (evalCodeCut q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).getD
          ((q.1.1.2.getD q.2 (FullOp.con false, [])).2.getD 0 0) false) encQ encBool :=
    ComputableInPolyTime.listGetD_binary false hvals
      (ComputableInPolyTime.listGetD_binary (i := fun _ : Q => 0) 0 hargs (by polytime))
  have ha1 : ComputableInPolyTime
      (fun q : Q =>
        (evalCodeCut q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).getD
          ((q.1.1.2.getD q.2 (FullOp.con false, [])).2.getD 1 0) false) encQ encBool :=
    ComputableInPolyTime.listGetD_binary false hvals
      (ComputableInPolyTime.listGetD_binary (i := fun _ : Q => 1) 0 hargs (by polytime))
  polytime [gateCheckCodeCut]

private theorem computableInPolyTime_reindexWire :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => reindexWire q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) encNat) encNat := by
  polytime [reindexWire]

private theorem computableInPolyTime_buildDepTable_snd (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List FullGate × List ℕ)) × (List ℕ × Bool) =>
        (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2)
      (encProd (encProd encUnary (encProd (encList encFullGate) (encList encNat)))
        (encProd (encList encNat) encBool))
      (encList (encList encNat)) := by
  let In := (ℕ × (List FullGate × List ℕ)) × (List ℕ × Bool)
  let encIn := encProd (encProd encUnary (encProd (encList encFullGate) (encList encNat)))
    (encProd (encList encNat) encBool)
  have harg : ComputableInPolyTime (fun p : In => ((p.1.1, p.1.2.1), p.2.1))
      encIn (encProd (encProd encUnary (encList encFullGate)) (encList encNat)) := by polytime
  exact ((ComputableInPolyTime.snd encBool _).comp
    ((computableInPolyTime_buildDepTable K_dep K_chk).comp harg)).of_enc_eq fun _ => rfl

attribute [local irreducible] buildDepTable cutGateDeps evalCodeCut gateCheckCodeCut reindexWire

private theorem computableInPolyTime_circuitCutCNF_cut (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List FullGate × List ℕ)) × (List ℕ × Bool) =>
        p.2.1.flatMap fun c =>
          let S := cutGateDeps K_chk p.1.2.1 (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2 c
          (BitString.enumList (min S.length K_chk)).map fun a =>
            let val := gateCheckCodeCut p.1.1 p.1.2.1 p.2.1 (S.zip a) c
            (reindexWire p.1.1 p.2.1 (p.1.1 + c), val) ::
              (S.zip a).map fun u => (reindexWire p.1.1 p.2.1 u.1, !u.2))
      (encProd (encProd encUnary (encProd (encList encFullGate) (encList encNat)))
        (encProd (encList encNat) encBool)) encCNF := by
  let In := (ℕ × (List FullGate × List ℕ)) × (List ℕ × Bool)
  let encIn := encProd (encProd encUnary (encProd (encList encFullGate) (encList encNat)))
    (encProd (encList encNat) encBool)
  let P1 := In × ℕ; let encP1 := encProd encIn encNat
  let P2 := P1 × List Bool; let encP2 := encProd encP1 encBits
  have hn_In : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ _)
  have hcut_In : ComputableInPolyTime (fun p : In => p.2.1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encBool).comp (ComputableInPolyTime.snd _ _)
  have hIn_P2 : ComputableInPolyTime (fun q : P2 => q.1.1) encP2 encIn :=
    (ComputableInPolyTime.fst encIn encNat).comp (ComputableInPolyTime.fst encP1 encBits)
  have htbl := computableInPolyTime_buildDepTable_snd K_dep K_chk
  have hS_arg : ComputableInPolyTime
      (fun q : P1 => ((q.1.1.2.1, (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2), q.2))
      encP1 (encProd (encProd (encList encFullGate) (encList (encList encNat))) encNat) := by
    clear hn_In hcut_In hIn_P2; polytime
  have hS : ComputableInPolyTime
      (fun q : P1 => cutGateDeps K_chk q.1.1.2.1
        (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2 q.2)
      encP1 (encList encNat) :=
    ((computableInPolyTime_cutGateDeps K_chk).comp hS_arg).of_enc_eq fun _ => rfl
  have henum : ComputableInPolyTime
      (fun q : P1 => BitString.enumList
        (min (cutGateDeps K_chk q.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2 q.2).length K_chk))
      encP1 (encList encBits) :=
    computableInPolyTime_enumList_min ((ComputableInPolyTime.length encNat).comp hS) K_chk
  have hzip : ComputableInPolyTime
      (fun q : P2 =>
        (cutGateDeps K_chk q.1.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1).2 q.1.2).zip q.2)
      encP2 (encList (encProd encNat encBool)) :=
    ((ComputableInPolyTime.zip encNat encBool).comp
      ((hS.comp (ComputableInPolyTime.fst encP1 encBits)).prod
        (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd encP1 encBits)))).of_enc_eq
      fun _ => rfl
  have hchk_arg : ComputableInPolyTime
      (fun q : P2 => (((q.1.1.1.1, q.1.1.1.2.1), (q.1.1.2.1,
        (cutGateDeps K_chk q.1.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1).2 q.1.2).zip q.2)), q.1.2))
      encP2 (encProd (encProd (encProd encUnary (encList encFullGate))
        (encProd (encList encNat) (encList (encProd encNat encBool)))) encNat) := by
    clear hn_In hcut_In hIn_P2 htbl hS_arg hS henum; polytime
  have hchk : ComputableInPolyTime
      (fun q : P2 => gateCheckCodeCut q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1
        ((cutGateDeps K_chk q.1.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1).2 q.1.2).zip q.2) q.1.2)
      encP2 encBool :=
    (computableInPolyTime_gateCheckCodeCut.comp hchk_arg).of_enc_eq fun _ => rfl
  have hhead_arg : ComputableInPolyTime
      (fun q : P2 => ((q.1.1.1.1, q.1.1.2.1), q.1.1.1.1 + q.1.2))
      encP2 (encProd (encProd encUnary (encList encNat)) encNat) := by
    clear hn_In hcut_In hIn_P2 htbl hS_arg hS henum hzip hchk_arg hchk; polytime
  have hhead : ComputableInPolyTime
      (fun q : P2 => reindexWire q.1.1.1.1 q.1.1.2.1 (q.1.1.1.1 + q.1.2)) encP2 encNat :=
    (computableInPolyTime_reindexWire.comp hhead_arg).of_enc_eq fun _ => rfl
  have htail_arg : ComputableInPolyTime
      (fun q : P2 × (ℕ × Bool) => ((q.1.1.1.1.1, q.1.1.1.2.1), q.2.1))
      (encProd encP2 (encProd encNat encBool))
      (encProd (encProd encUnary (encList encNat)) encNat) :=
    ((((hn_In.comp hIn_P2).prod (hcut_In.comp hIn_P2)).comp
        (ComputableInPolyTime.fst encP2 (encProd encNat encBool))).prod
      ((ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.snd encP2 (encProd encNat encBool)))).of_enc_eq fun _ => rfl
  have hnot_b : ComputableInPolyTime (fun u : ℕ × Bool => !u.2)
      (encProd encNat encBool) encBool := by
    clear hn_In hcut_In hIn_P2 htbl hS_arg hS henum hzip hchk_arg hchk hhead_arg hhead htail_arg
    polytime
  have htail : ComputableInPolyTime
      (fun q : P2 =>
        ((cutGateDeps K_chk q.1.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1).2 q.1.2).zip q.2).map
          fun u => (reindexWire q.1.1.1.1 q.1.1.2.1 u.1, !u.2))
      encP2 (encList (encProd encNat encBool)) :=
    ComputableInPolyTime.mapWithInput hzip
      ((computableInPolyTime_reindexWire.comp htail_arg).prod
        (hnot_b.comp (ComputableInPolyTime.snd encP2 (encProd encNat encBool))))
  exact (ComputableInPolyTime.flatMapWithInput hcut_In
    (ComputableInPolyTime.mapWithInput henum
      ((hhead.prod hchk).cons' htail))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_circuitCutCNF_out (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List FullGate × List ℕ)) × (List ℕ × Bool) =>
        let out := p.1.2.2.getD 0 0
        let S_out := (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2.getD out []
        (BitString.enumList (min S_out.length K_dep)).flatMap fun a =>
          let val := (evalCodeCut p.1.1 p.1.2.1 p.2.1 (S_out.zip a)).getD out false
          if val = p.2.2 then []
          else [(S_out.zip a).map fun u => (reindexWire p.1.1 p.2.1 u.1, !u.2)])
      (encProd (encProd encUnary (encProd (encList encFullGate) (encList encNat)))
        (encProd (encList encNat) encBool)) encCNF := by
  let In := (ℕ × (List FullGate × List ℕ)) × (List ℕ × Bool)
  let encIn := encProd (encProd encUnary (encProd (encList encFullGate) (encList encNat)))
    (encProd (encList encNat) encBool)
  let P3 := In × List Bool; let encP3 := encProd encIn encBits
  have hn_In : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ _)
  have hcut_In : ComputableInPolyTime (fun p : In => p.2.1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encBool).comp (ComputableInPolyTime.snd _ _)
  have htarget_P3 : ComputableInPolyTime (fun q : P3 => q.1.2.2) encP3 encBool :=
    ((ComputableInPolyTime.snd (encList encNat) encBool).comp (ComputableInPolyTime.snd _ _)).comp
      (ComputableInPolyTime.fst encIn encBits)
  have htbl := computableInPolyTime_buildDepTable_snd K_dep K_chk
  have hout : ComputableInPolyTime (fun p : In => p.1.2.2.getD 0 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary (i := fun _ : In => 0) 0
      ((ComputableInPolyTime.snd (encList encFullGate) (encList encNat)).comp
        ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.const 0)
  have hSout : ComputableInPolyTime
      (fun p : In => (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2.getD (p.1.2.2.getD 0 0) [])
      encIn (encList encNat) :=
    ComputableInPolyTime.listGetD_binary [] htbl hout
  have henum : ComputableInPolyTime
      (fun p : In => BitString.enumList
        (min ((buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2.getD
          (p.1.2.2.getD 0 0) []).length K_dep))
      encIn (encList encBits) :=
    computableInPolyTime_enumList_min ((ComputableInPolyTime.length encNat).comp hSout) K_dep
  have hzip : ComputableInPolyTime
      (fun q : P3 =>
        ((buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD
          (q.1.1.2.2.getD 0 0) []).zip q.2)
      encP3 (encList (encProd encNat encBool)) :=
    ((ComputableInPolyTime.zip encNat encBool).comp
      ((hSout.comp (ComputableInPolyTime.fst encIn encBits)).prod
        (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd encIn encBits)))).of_enc_eq
      fun _ => rfl
  have hev_arg : ComputableInPolyTime
      (fun q : P3 => ((q.1.1.1, q.1.1.2.1), (q.1.2.1,
        ((buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD
          (q.1.1.2.2.getD 0 0) []).zip q.2)))
      encP3 (encProd (encProd encUnary (encList encFullGate))
        (encProd (encList encNat) (encList (encProd encNat encBool)))) := by
    clear hn_In hcut_In htarget_P3 htbl hout hSout henum; polytime
  have hev : ComputableInPolyTime
      (fun q : P3 =>
        evalCodeCut q.1.1.1 q.1.1.2.1 q.1.2.1
          (((buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD
            (q.1.1.2.2.getD 0 0) []).zip q.2))
      encP3 (encList encBool) :=
    (computableInPolyTime_evalCodeCut.comp hev_arg).of_enc_eq fun _ => rfl
  have hval : ComputableInPolyTime
      (fun q : P3 =>
        (evalCodeCut q.1.1.1 q.1.1.2.1 q.1.2.1
          (((buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD
            (q.1.1.2.2.getD 0 0) []).zip q.2)).getD (q.1.1.2.2.getD 0 0) false)
      encP3 encBool :=
    ComputableInPolyTime.listGetD_binary false hev
      (hout.comp (ComputableInPolyTime.fst encIn encBits))
  have htail_arg : ComputableInPolyTime
      (fun q : P3 × (ℕ × Bool) => ((q.1.1.1.1, q.1.1.2.1), q.2.1))
      (encProd encP3 (encProd encNat encBool))
      (encProd (encProd encUnary (encList encNat)) encNat) :=
    ((((hn_In.prod hcut_In).comp (ComputableInPolyTime.fst encIn encBits)).comp
        (ComputableInPolyTime.fst encP3 (encProd encNat encBool))).prod
      ((ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.snd encP3 (encProd encNat encBool)))).of_enc_eq fun _ => rfl
  have hnot_b : ComputableInPolyTime (fun u : ℕ × Bool => !u.2)
      (encProd encNat encBool) encBool := by
    clear hn_In hcut_In htarget_P3 htbl hout hSout henum hzip hev_arg hev hval htail_arg
    polytime
  have htail : ComputableInPolyTime
      (fun q : P3 =>
        (((buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD
          (q.1.1.2.2.getD 0 0) []).zip q.2).map fun u => (reindexWire q.1.1.1 q.1.2.1 u.1, !u.2))
      encP3 (encList (encProd encNat encBool)) :=
    ComputableInPolyTime.mapWithInput hzip
      ((computableInPolyTime_reindexWire.comp htail_arg).prod
        (hnot_b.comp (ComputableInPolyTime.snd encP3 (encProd encNat encBool))))
  have hbeq : ComputableInPolyTime (fun b : Bool × Bool => decide (b.1 = b.2))
      (encProd encBool encBool) encBool := by
    clear hn_In hcut_In htarget_P3 htbl hout hSout henum hzip hev_arg hev hval htail_arg hnot_b
    clear htail
    polytime
  have hbody : ComputableInPolyTime
      (fun q : P3 =>
        let out := q.1.1.2.2.getD 0 0
        let S_out := (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD out []
        if (evalCodeCut q.1.1.1 q.1.1.2.1 q.1.2.1 (S_out.zip q.2)).getD out false = q.1.2.2
        then [] else [(S_out.zip q.2).map fun u => (reindexWire q.1.1.1 q.1.2.1 u.1, !u.2)])
      encP3 encCNF :=
    ((hbeq.comp (hval.prod htarget_P3)).ite (ComputableInPolyTime.const ([] : CNF ℕ))
      (htail.cons' (ComputableInPolyTime.const ([] : CNF ℕ)))).of_enc_eq fun _ =>
      congrArg encCNF (by simp only [Function.comp_apply, decide_eq_true_eq])
  exact (ComputableInPolyTime.flatMapWithInput henum hbody).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `circuitCutCNF`. -/
theorem computableInPolyTime_circuitCutCNF (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × FullCode) × (List ℕ × Bool) =>
        circuitCutCNF K_dep K_chk p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encFullCode) (encProd (encList encNat) encBool)) encCNF :=
  (ComputableInPolyTime.listAppend'
    (computableInPolyTime_circuitCutCNF_cut K_dep K_chk)
    (computableInPolyTime_circuitCutCNF_out K_dep K_chk)).of_enc_eq fun _ => rfl

end PolyTimeCerts

end Cslib.Complexity.BoundedTreewidthCircuitLB
