/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.HornSAT
public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Layout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD

/-!
# Logspace `P`-completeness of `HornSAT` and `DualHornSAT`

This module establishes the logspace `P`-completeness of Horn satisfiability (`HornSAT`) and dual
Horn satisfiability (`DualHornSAT`) via direct reduction from `MonotoneCircuitValueᶜ`
[Papadimitriou, Chapter 8][Papadimitriou94], [Goldschlager1977]:

* **Direct logspace reduction from `MonotoneCircuitValueᶜ` to `HornSAT`**
  (`Cslib.Complexity.HornSAT.mcvToHornCNF`): each wire `w` of a monotone circuit becomes a
  propositional variable, inputs and constants become unit clauses, each `and` gate `w = a ∧ b`
  becomes `¬a ∨ ¬b ∨ w`, each `or` gate `w = a ∨ b` becomes `¬a ∨ w` and `¬b ∨ w`, and the output
  wire is denied by `¬out`. Every clause has at most one positive literal (`IsHorn`), and the
  formula is satisfiable iff the circuit outputs `false`
  (`Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff`). A single-pass streaming query machine
  emits the gate clauses in logarithmic space
  (`Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF`).
* **Logspace `P`-completeness and `DualHornSAT` transfer**: since `P` is closed under complement
  and `MonotoneCircuitValue` is `P`-complete under logspace reductions, `HornSAT` is `P`-complete
  under logspace reductions (`Cslib.Complexity.HornSAT.logSpaceComplete`). Polarity flipping
  (`CNF.flip`) is realized by a 14-state zero-workspace finite-state transducer
  (`Cslib.Complexity.DualHornSAT.computableInLogSpace_flip`), transferring logspace `P`-completeness
  to `DualHornSAT` (`Cslib.Complexity.DualHornSAT.logSpaceComplete`).
* **Logspace collapse consequences**: `HornSAT ∈ L ↔ P = L` and `DualHornSAT ∈ L ↔ P = L`.

## Main definitions

* `Cslib.Complexity.HornSAT.mcvToHornCNF`: Horn CNF encoding of a monotone circuit instance with
  denied output.

## Main results

* `Cslib.Complexity.HornSAT.isHorn_mcvToHornCNF`,
  `Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff`,
  `Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF`,
  `Cslib.Complexity.HornSAT.logSpaceReducible_compl_monotoneCircuitValue`: correctness and logspace
  computability of the reduction.
* `Cslib.Complexity.HornSAT.logSpaceHard`, `Cslib.Complexity.HornSAT.logSpaceComplete`,
  `Cslib.Complexity.HornSAT.mem_L_iff_forall_P_eq_L`: logspace `P`-completeness of `HornSAT`.
* `Cslib.Complexity.DualHornSAT.computableInLogSpace_flip`,
  `Cslib.Complexity.DualHornSAT.logSpaceReducible_from_hornSAT`,
  `Cslib.Complexity.DualHornSAT.logSpaceReducible_hornSAT`,
  `Cslib.Complexity.DualHornSAT.logSpaceHard`, `Cslib.Complexity.DualHornSAT.logSpaceComplete`,
  `Cslib.Complexity.DualHornSAT.mem_L_iff_forall_P_eq_L`: logspace `P`-completeness of
  `DualHornSAT`.

## References

* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
* [L. M. Goldschlager, *The Monotone and Planar Circuit Value Problems Are Log Space Complete for
  P*][Goldschlager1977]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Auxiliary space helpers for CNF clauses -/

private theorem undelimit_inSpace :
    ComputableInSpace undelimit encBits encBits fun w => (encBits w).length :=
  ComputableInSpace.of_inO Internal.DecoderWords.undelimit_degree.inO_one

private theorem dropDelimited_inSpace :
    ComputableInSpace dropDelimited encBits encBits fun w => (encBits w).length :=
  ComputableInSpace.of_inO Internal.DecoderWords.dropDelimited_degree.inO_one

private theorem bitsToNat_inSpace :
    ComputableInSpace ofBits encBits encNat fun w => (encBits w).length :=
  ComputableInSpace.of_inO ComputableInO.bitsToNat

private theorem bitsLength_inSpace :
    ComputableInSpace (fun w : List Bool => w.length) encBits encNat fun w => (encBits w).length :=
  ComputableInSpace.of_inO ComputableInO.lengthNat

private theorem bitsSnoc_inSpace :
    ComputableInSpace (fun p : List Bool × Bool => p.1 ++ [p.2])
      (encProd encBits encBool) encBits fun p => (encProd encBits encBool p).length :=
  ((ComputableInSpace.fst encBits encBool).append
    ((ComputableInSpace.snd encBits encBool).of_enc_eq (encC := encBits)
      (g := fun p : List Bool × Bool => [p.2]) fun _ => rfl) fun _ => rfl).weaken
    (.add (.refl _) (.refl _))

private theorem encLit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {v : α → ℕ} {b : α → Bool}
    (hv : ComputableInSpace v encIn encNat Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => delimit (encProd encNat encBool (v x, b x))) encIn encBits Bs :=
  ComputableInSpace.budget_comp_linear (g := fun p => delimit (encProd encNat encBool p))
    (ComputableInSpace.delimit (encProd encNat encBool))
    (ComputableInSpace.budget_prod hv hb)

private theorem encUnitClause_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {v : α → ℕ} {b : α → Bool}
    (hv : ComputableInSpace v encIn encNat Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => encCNF [[(v x, b x)]]) encIn encBits Bs := by
  refine (ComputableInSpace.budget_comp_linear (ComputableInSpace.delimit encBits)
    (encLit_inSpace hv hb)).of_enc_eq fun x => ?_
  simp only [encCNF, encList_cons, encList_nil, List.append_nil, encBits_apply]

private theorem encLitPair_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} {pa pb : α → Bool}
    (ha : ComputableInSpace a encIn encNat Bs) (hpa : ComputableInSpace pa encIn encBool Bs)
    (hb : ComputableInSpace b encIn encNat Bs) (hpb : ComputableInSpace pb encIn encBool Bs) :
    ComputableInSpace
      (fun x => delimit (encProd encNat encBool (a x, pa x)) ++
        delimit (encProd encNat encBool (b x, pb x))) encIn encBits Bs :=
  ((encLit_inSpace ha hpa).append (encLit_inSpace hb hpb) fun _ => rfl).weaken
    (.add (.refl _) (.refl _))

private theorem encBinaryClause_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} {pa pb : α → Bool}
    (ha : ComputableInSpace a encIn encNat Bs) (hpa : ComputableInSpace pa encIn encBool Bs)
    (hb : ComputableInSpace b encIn encNat Bs) (hpb : ComputableInSpace pb encIn encBool Bs) :
    ComputableInSpace (fun x => encCNF [[(a x, pa x), (b x, pb x)]]) encIn encBits Bs := by
  refine (ComputableInSpace.budget_comp_linear (ComputableInSpace.delimit encBits)
    (encLitPair_inSpace ha hpa hb hpb)).of_enc_eq fun x => ?_
  simp only [encCNF, encList_cons, encList_nil, List.append_nil, encBits_apply]

private theorem encTernaryClause_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b c : α → ℕ} {pa pb pc : α → Bool}
    (ha : ComputableInSpace a encIn encNat Bs) (hpa : ComputableInSpace pa encIn encBool Bs)
    (hb : ComputableInSpace b encIn encNat Bs) (hpb : ComputableInSpace pb encIn encBool Bs)
    (hc : ComputableInSpace c encIn encNat Bs) (hpc : ComputableInSpace pc encIn encBool Bs) :
    ComputableInSpace (fun x => encCNF [[(a x, pa x), (b x, pb x), (c x, pc x)]])
      encIn encBits Bs := by
  have happ : ComputableInSpace
      (fun x => (delimit (encProd encNat encBool (a x, pa x)) ++
        delimit (encProd encNat encBool (b x, pb x))) ++
        delimit (encProd encNat encBool (c x, pc x))) encIn encBits Bs :=
    ((encLitPair_inSpace ha hpa hb hpb).append (encLit_inSpace hc hpc) fun _ => rfl).weaken
      (.add (.refl _) (.refl _))
  refine (ComputableInSpace.budget_comp_linear (ComputableInSpace.delimit encBits) happ).of_enc_eq
    fun x => ?_
  simp only [encCNF, encList_cons, encList_nil, List.append_nil, List.append_assoc, encBits_apply]

/-! ### Direct reduction from `MonotoneCircuitValueᶜ` to `HornSAT` -/

namespace HornSAT

/-- Clauses encoding one monotone gate (read in the De Morgan basis) at output wire `w`. -/
private def gateClausesOf (w : ℕ) (g : Boolean.Op × List ℕ) : CNF ℕ :=
  match g.1 with
  | .const b => [[(w, b)]]
  | .and => [[(g.2.getD 0 0, false), (g.2.getD 1 0, false), (w, true)]]
  | .or => [[(g.2.getD 0 0, false), (w, true)], [(g.2.getD 1 0, false), (w, true)]]
  | .not => []

/-- Gate clauses for a gate list starting at wire `n` (`gate j` has wire number `n + j`). -/
private def gateClauses (n : ℕ) (gates : List (Boolean.Op × List ℕ)) : CNF ℕ :=
  (gates.zipIdx n).flatMap fun p => gateClausesOf p.2 p.1

/-- Input unit clauses `[(i, bits[i])]` for `i < bits.length`. -/
private def inputClauses (bits : List Bool) : CNF ℕ :=
  bits.zipIdx.map fun p => [(p.2, p.1)]

/-- Deterministic logspace transformation mapping a `MonotoneCircuitValueInstance` to a Horn CNF
formula `mcvToHornCNF x` that is satisfiable **iff** `x ∉ MonotoneCircuitValue`.

Wire `i < x.arity` carries input `x.input i` via the unit clause `[(i, x.input i)]`, gate `j`
at wire `w = x.arity + j` is encoded by `[(w, b)]` for `.const b`, `[(a, false), (b, false),
(w, true)]` for `.and a b`, and `[(a, false), (w, true)]`, `[(b, false), (w, true)]` for `.or a b`,
and the output wire is denied by `[(out, false)]`. -/
@[expose] def mcvToHornCNF (x : MonotoneCircuitValueInstance) : CNF ℕ :=
  (((x.circuit.mapOp Monotone.toDeMorgan).code.1.zipIdx x.arity).flatMap fun
      | ((.const b, _), w) => [[(w, b)]]
      | ((.and, args), w) => [[(args.getD 0 0, false), (args.getD 1 0, false), (w, true)]]
      | ((.or, args), w) =>
          [[(args.getD 0 0, false), (w, true)], [(args.getD 1 0, false), (w, true)]]
      | ((.not, _), _) => []) ++
    [[((x.circuit.outputs 0).toNat, false)]] ++
    ((List.ofFn x.input).zipIdx.map fun (b, i) => [(i, b)])

private theorem mcvToHornCNF_eq_parts (x : MonotoneCircuitValueInstance) :
    mcvToHornCNF x =
      gateClauses x.arity (x.circuit.mapOp Monotone.toDeMorgan).code.1 ++
        [[((x.circuit.outputs 0).toNat, false)]] ++
        inputClauses (List.ofFn x.input) := by
  unfold mcvToHornCNF gateClauses inputClauses
  congr 2
  refine List.flatMap_congr fun p _ => ?_
  rcases p with ⟨⟨op, args⟩, w⟩
  cases op <;> rfl

private theorem isHorn_gateClausesOf (w : ℕ) (g : Boolean.Op × List ℕ) :
    (gateClausesOf w g).IsHorn := by
  rcases g with ⟨(_ | _) | _ | _ | _, args⟩ <;>
    intro c hc <;>
    simp only [gateClausesOf, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl <;>
    simp [Clause.IsHorn]

private theorem isHorn_gateClauses (n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (gateClauses n gates).IsHorn := by
  intro c hc
  obtain ⟨p, -, hcp⟩ := List.mem_flatMap.mp hc
  exact isHorn_gateClausesOf p.2 p.1 c hcp

private theorem isHorn_inputClauses (bits : List Bool) : (inputClauses bits).IsHorn := by
  intro c hc
  obtain ⟨⟨b, i⟩, -, rfl⟩ := List.mem_map.mp hc
  cases b <;> simp [Clause.IsHorn]

/-- Every formula produced by `mcvToHornCNF` is syntactically Horn. -/
theorem isHorn_mcvToHornCNF (x : MonotoneCircuitValueInstance) :
    (mcvToHornCNF x).IsHorn := by
  rw [mcvToHornCNF_eq_parts]
  intro c hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with (hc | rfl) | hc
  · exact isHorn_gateClauses _ _ c hc
  · simp [Clause.IsHorn]
  · exact isHorn_inputClauses _ c hc

private theorem monotone_gate_ne_not {n : ℕ} (c : Circuit Monotone.signature n 1) {j : ℕ}
    (hj : j < (c.mapOp Monotone.toDeMorgan).code.1.length) :
    ((c.mapOp Monotone.toDeMorgan).code.1[j]).1 ≠ .not := by
  have hmap : (c.mapOp Monotone.toDeMorgan).code.1 =
      c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) := by
    simp only [Circuit.code_mapOp]
  have hmem : (c.mapOp Monotone.toDeMorgan).code.1[j] ∈
      c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) :=
    hmap ▸ List.getElem_mem hj
  obtain ⟨⟨op, args⟩, -, hEq⟩ := List.mem_map.mp hmem
  have hop := congrArg Prod.fst hEq
  dsimp only at hop
  rw [← hop]
  cases op <;> simp [Monotone.toDeMorgan]

private theorem gateClauses_eval_of_evalCode {n : ℕ} {x : List Bool} (hx : x.length = n)
    {c : Circuit Monotone.signature n 1} :
    let gates := (c.mapOp Monotone.toDeMorgan).code.1
    let val : ℕ → Bool := fun w => (evalCode Boolean.interpretation false x gates).getD w false
    (gateClauses n gates).eval val = true := by
  intro gates val
  have hcode : Program.IsCodeFrom Boolean.signature x.length 0 gates :=
    hx.symm ▸ (c.mapOp Monotone.toDeMorgan).isCodeFrom_code
  refine (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_
  obtain ⟨⟨g, w⟩, hgw, hclg⟩ := List.mem_flatMap.mp hcl
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hgw
  have hj' : j < gates.length := by simpa only [List.length_zipIdx] using hj
  have hgw_eq : (g, w) = (gates[j], n + j) := by
    rw [← hget, List.getElem_zipIdx]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgw_eq
  have hval := getD_evalCode Boolean.interpretation false x hcode (List.getElem?_eq_getElem hj')
  rw [hx] at hval
  have hgt := monotone_gate_ne_not c hj'
  have harity := (hcode.getElem j hj').1
  rcases hgj : gates[j] with ⟨op, args⟩
  rw [hgj] at hval hgt harity hclg
  dsimp only at hval hgt harity
  cases op with
  | const b =>
    simp only [gateClausesOf, List.mem_singleton] at hclg
    subst hclg
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨(n + j, b), List.mem_singleton_self _, hval⟩
  | not => exact absurd rfl hgt
  | and =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp harity
    have hval_and : val (n + j) = (val a && val b) := by
      simpa only [val, Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.elim_some] using hval
    simp only [gateClausesOf, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton] at hclg
    subst hclg
    refine (Clause.eval_eq_true_iff _ _).mpr ?_
    cases ha : val a
    · exact ⟨(a, false), by simp, ha⟩
    · cases hb : val b
      · exact ⟨(b, false), by simp, hb⟩
      · exact ⟨(n + j, true), by simp, by simp [hval_and, ha, hb]⟩
  | or =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp harity
    have hval_or : val (n + j) = (val a || val b) := by
      simpa only [val, Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.elim_some] using hval
    simp only [gateClausesOf, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
      List.not_mem_nil, or_false] at hclg
    rcases hclg with rfl | rfl
    · refine (Clause.eval_eq_true_iff _ _).mpr ?_
      cases ha : val a
      · exact ⟨(a, false), by simp, ha⟩
      · exact ⟨(n + j, true), by simp, by simp [hval_or, ha]⟩
    · refine (Clause.eval_eq_true_iff _ _).mpr ?_
      cases hb : val b
      · exact ⟨(b, false), by simp, hb⟩
      · exact ⟨(n + j, true), by simp, by simp [hval_or, hb]⟩

private theorem eval_le_of_gateClauses_eval {n : ℕ} {x : List Bool} (hx : x.length = n)
    {c : Circuit Monotone.signature n 1} {σ : ℕ → Bool}
    (hgates : (gateClauses n (c.mapOp Monotone.toDeMorgan).code.1).eval σ = true)
    (hinp : ∀ i < n, x.getD i false = true → σ i = true) :
    ∀ w < n + c.size,
      (evalCode Boolean.interpretation false x (c.mapOp Monotone.toDeMorgan).code.1).getD w false =
        true → σ w = true := by
  set gates := (c.mapOp Monotone.toDeMorgan).code.1
  set val : ℕ → Bool := fun w => (evalCode Boolean.interpretation false x gates).getD w false
  have hcode : Program.IsCodeFrom Boolean.signature x.length 0 gates :=
    hx.symm ▸ (c.mapOp Monotone.toDeMorgan).isCodeFrom_code
  have hlen_gates : gates.length = c.size := Circuit.length_code_fst (c.mapOp Monotone.toDeMorgan)
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hvw
    by_cases hlt : w < n
    · have hget : val w = x.getD w false := getD_evalCode_of_lt _ _ _ _ (hx.symm ▸ hlt)
      exact hinp w hlt (hget ▸ hvw)
    · set j := w - n
      have hw_eq : w = n + j := by omega
      have hj : j < gates.length := by omega
      have hmem : (gates[j], n + j) ∈ gates.zipIdx n := by
        have hlt' : j < (gates.zipIdx n).length := by simpa only [List.length_zipIdx] using hj
        exact (by simp : (gates.zipIdx n)[j] = (gates[j], n + j)) ▸ List.getElem_mem hlt'
      have hcl_sat (cl : Clause ℕ) (hcl : cl ∈ gateClausesOf (n + j) gates[j]) :
          ∃ l ∈ cl, σ l.1 = l.2 :=
        (Clause.eval_eq_true_iff σ cl).mp
          ((CNF.eval_eq_true_iff σ _).mp hgates cl (List.mem_flatMap.mpr ⟨_, hmem, hcl⟩))
      have hval := getD_evalCode Boolean.interpretation false x hcode (List.getElem?_eq_getElem hj)
      rw [hx] at hval
      have hgt := monotone_gate_ne_not c hj
      obtain ⟨harity, hwires⟩ := hcode.getElem j hj
      rw [hx] at hwires
      rw [hw_eq] at hvw ⊢
      rcases hgj : gates[j] with ⟨op, args⟩
      rw [hgj] at hval hgt harity hwires hcl_sat
      dsimp only at hval hgt harity hwires
      cases op with
      | const b =>
        cases b
        · exact Bool.noConfusion (hval.symm.trans hvw)
        · obtain ⟨l, hl, hlσ⟩ := hcl_sat [(n + j, true)] (by simp [gateClausesOf])
          rwa [List.mem_singleton.mp hl] at hlσ
      | not => exact absurd rfl hgt
      | and =>
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp harity
        have ha_lt : a < n + j := by simpa only [Nat.add_zero] using hwires a (by simp)
        have hb_lt : b < n + j := by simpa only [Nat.add_zero] using hwires b (by simp)
        have hval_and : val (n + j) = (val a && val b) := by
          simpa only [val, Boolean.interpretation, Fin.val_zero, Fin.val_one,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some] using hval
        have hboth : val a = true ∧ val b = true := by
          change val (n + j) = true at hvw
          simpa only [hval_and, Bool.and_eq_true] using hvw
        have hσa : σ a = true := ih a (by omega) (by omega) hboth.1
        have hσb : σ b = true := ih b (by omega) (by omega) hboth.2
        obtain ⟨l, hl, hlσ⟩ := hcl_sat [(a, false), (b, false), (n + j, true)]
          (by simp [gateClausesOf])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact Bool.noConfusion (hσa.symm.trans hlσ)
        · exact Bool.noConfusion (hσb.symm.trans hlσ)
        · exact hlσ
      | or =>
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp harity
        have hval_or : val (n + j) = (val a || val b) := by
          simpa only [val, Boolean.interpretation, Fin.val_zero, Fin.val_one,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some] using hval
        have hor : ∃ u, u < n + j ∧ val u = true ∧ [(u, false), (n + j, true)] ∈
            gateClausesOf (n + j) (.or, [a, b]) := by
          change val (n + j) = true at hvw
          rcases (by simpa only [hval_or, Bool.or_eq_true] using hvw :
              val a = true ∨ val b = true) with hva | hvb
          · exact ⟨a, by simpa only [Nat.add_zero] using hwires a (by simp), hva,
              by simp [gateClausesOf]⟩
          · exact ⟨b, by simpa only [Nat.add_zero] using hwires b (by simp), hvb,
              by simp [gateClausesOf]⟩
        obtain ⟨u, hu_lt, hvu, hu_cl⟩ := hor
        have hσu : σ u = true := ih u (by omega) (by omega) hvu
        obtain ⟨l, hl, hlσ⟩ := hcl_sat _ hu_cl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Bool.noConfusion (hσu.symm.trans hlσ)
        · exact hlσ

/-- **Correctness of `mcvToHornCNF`**: the Horn CNF formula is satisfiable iff the monotone circuit
instance evaluates to `false`. -/
theorem mcvToHornCNF_mem_HornSAT_iff (x : MonotoneCircuitValueInstance) :
    mcvToHornCNF x ∈ HornSAT ↔ x ∉ MonotoneCircuitValue := by
  change (mcvToHornCNF x).IsHorn ∧ (mcvToHornCNF x).Satisfiable ↔ _
  rw [and_iff_right (isHorn_mcvToHornCNF x), mcvToHornCNF_eq_parts]
  set gates := (x.circuit.mapOp Monotone.toDeMorgan).code.1
  set out := (x.circuit.outputs 0).toNat
  have hout_eq : x ∈ MonotoneCircuitValue ↔
      (evalCode Boolean.interpretation false (List.ofFn x.input) gates).getD out false = true := by
    rw [MonotoneCircuitValue.mem_iff_toDeMorgan_mem, mem_CircuitValue]
    simp only [MonotoneCircuitValue.toDeMorgan]
    rw [Circuit.eval_eq_evalOutput]
    rfl
  rw [hout_eq]
  constructor
  · rintro ⟨σ, hσ⟩ htrue
    simp only [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨⟨hgates, hout_cl⟩, hinp⟩ := hσ
    have hinp' : ∀ i < x.arity, (List.ofFn x.input).getD i false = true → σ i = true := by
      intro i hi hbi
      have hi' : i < (List.ofFn x.input).length := by simpa only [List.length_ofFn] using hi
      have hlt : i < (List.ofFn x.input).zipIdx.length := by
        simpa only [List.length_zipIdx] using hi'
      have hmem : [(i, (List.ofFn x.input)[i]'hi')] ∈ inputClauses (List.ofFn x.input) := by
        refine List.mem_map.mpr ⟨((List.ofFn x.input)[i]'hi', i), ?_, rfl⟩
        have hget : ((List.ofFn x.input).zipIdx)[i] = ((List.ofFn x.input)[i]'hi', i) := by
          simp only [List.getElem_zipIdx, Nat.zero_add]
        exact hget ▸ List.getElem_mem hlt
      obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp
        ((CNF.eval_eq_true_iff σ _).mp hinp _ hmem)
      rw [List.mem_singleton.mp hl] at hlσ
      rw [List.getD_eq_getElem _ _ hi'] at hbi
      exact hlσ.trans hbi
    have hσ_out : σ out = true :=
      eval_le_of_gateClauses_eval (List.length_ofFn (f := x.input)) hgates hinp' out
        (Wire.toNat_lt (x.circuit.outputs 0)) htrue
    obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp
      ((CNF.eval_eq_true_iff σ _).mp hout_cl [(out, false)] (List.mem_singleton_self _))
    rw [List.mem_singleton.mp hl] at hlσ
    exact Bool.noConfusion (hσ_out.symm.trans hlσ)
  · intro hfalse
    let val : ℕ → Bool :=
      fun w => (evalCode Boolean.interpretation false (List.ofFn x.input) gates).getD w false
    refine ⟨val, ?_⟩
    simp only [CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨gateClauses_eval_of_evalCode (List.length_ofFn (f := x.input)), ?_⟩, ?_⟩
    · refine (CNF.eval_eq_true_iff val _).mpr fun cl hcl => ?_
      rw [List.mem_singleton.mp hcl]
      exact (Clause.eval_eq_true_iff val _).mpr
        ⟨(out, false), List.mem_singleton_self _, Bool.eq_false_iff.mpr hfalse⟩
    · refine (CNF.eval_eq_true_iff val _).mpr fun cl hcl => ?_
      obtain ⟨⟨b, i⟩, hbi, rfl⟩ := List.mem_map.mp hcl
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hbi
      have hj' : j < (List.ofFn x.input).length := by simpa only [List.length_zipIdx] using hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (by rw [← hget, List.getElem_zipIdx, Nat.zero_add] : (b, i) = ((List.ofFn x.input)[j], j))
      refine (Clause.eval_eq_true_iff val _).mpr ⟨(i, (List.ofFn x.input)[i]),
        List.mem_singleton_self _, ?_⟩
      change (evalCode Boolean.interpretation false (List.ofFn x.input) gates).getD i false = _
      rw [getD_evalCode_of_lt _ _ _ _ hj', List.getD_eq_getElem _ _ hj']

/-! ### Logspace computability of `mcvToHornCNF` -/

/-- Valid `(arity, gates)` inputs for the streaming gate-clause query machine. -/
private abbrev GateClauseInput :=
  {p : ℕ × List (Boolean.Op × List ℕ) //
    ∃ c : Circuit Monotone.signature p.1 1, p.2 = (c.mapOp Monotone.toDeMorgan).code.1}

private abbrev encGateClauseInput : GateClauseInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encProd encUnary (encList encGate))

/-- State of the single-pass streaming query machine emitting `encCNF (gateClauses n gates)`. -/
private structure GateClauseState where
  pos : ℕ
  wire : ℕ
  phase : ℕ
  inData : Bool
  gateBuf : List Bool

private enc_structure encGateClauseState : GateClauseState where
  pos : encNat,
  wire : encNat,
  phase : encNat,
  inData : encBool,
  gateBuf : encBits

/-- Encoded Horn clauses for a single decoded gate `(opNat, w0, w1)` at output wire `w`. -/
private def gateClausesBits (opNat w0 w1 w : ℕ) : List Bool :=
  if opNat = 0 then encCNF [[(w, false)]]
  else if opNat = 1 then encCNF [[(w, true)]]
  else if opNat = 3 then encCNF [[(w0, false), (w1, false), (w, true)]]
  else if opNat = 4 then encCNF [[(w0, false), (w, true)], [(w1, false), (w, true)]]
  else []

private theorem gateClausesBits_decode {w : ℕ} {g : Boolean.Op × List ℕ}
    (hg : g.2.length = Boolean.signature.Arity g.1) :
    gateClausesBits (undelimit (encGate g)).length
      (ofBits (undelimit (dropDelimited (encGate g))))
      (ofBits (undelimit (dropDelimited (dropDelimited (encGate g))))) w =
    encCNF (gateClausesOf w g) := by
  rcases g with ⟨op, ws⟩
  have hun : undelimit (encGate (op, ws)) = encUnary op.toNat := by
    simp only [encGate, encProd_apply, encOp, Function.Embedding.coeFn_mk, undelimit_delimit_append]
  have hdrop : dropDelimited (encGate (op, ws)) = encList encNat ws := by
    simp only [encGate, encProd_apply, dropDelimited_delimit_append]
  have hlen : (undelimit (encGate (op, ws))).length = op.toNat := by
    rw [hun, encUnary_apply, List.length_replicate]
  have hunf (v : List Bool) : undelimit (delimit v) = v := by
    simpa only [List.append_nil] using undelimit_delimit_append v []
  rw [hlen, hdrop]
  cases op with
  | const b => cases b <;> simp [gateClausesBits, gateClausesOf, Boolean.Op.toNat]
  | not => simp [gateClausesBits, gateClausesOf, Boolean.Op.toNat, encCNF]
  | and =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hg
    simp only [gateClausesBits, gateClausesOf, Boolean.Op.toNat, encList_cons, encList_nil,
      List.append_nil, undelimit_delimit_append, dropDelimited_delimit_append, hunf, ofBits,
      encNat_apply, Nat.foldr_bit_bits, List.getD_cons_zero, List.getD_cons_succ,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
  | or =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hg
    simp only [gateClausesBits, gateClausesOf, Boolean.Op.toNat, encList_cons, encList_nil,
      List.append_nil, undelimit_delimit_append, dropDelimited_delimit_append, hunf, ofBits,
      encNat_apply, Nat.foldr_bit_bits, List.getD_cons_zero, List.getD_cons_succ,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]

private def gateClauseQM : QueryMachine GateClauseState where
  init := ⟨0, 0, 0, false, []⟩
  query s := s.pos
  next p :=
    let s := p.1
    if s.phase = 0 then
      match p.2 with
      | none => { s with phase := 2 }
      | some b =>
        if s.inData then { s with pos := s.pos + 1, wire := s.wire + 1, inData := false }
        else if b then { s with pos := s.pos + 1, inData := true }
        else { s with pos := s.pos + 1, phase := 1 }
    else if s.phase = 1 then
      match p.2 with
      | none => { s with phase := 2 }
      | some b =>
        if s.inData then
          { s with pos := s.pos + 1, inData := false, gateBuf := s.gateBuf ++ [b] }
        else if b then
          { s with pos := s.pos + 1, inData := true }
        else
          { s with pos := s.pos + 1, wire := s.wire + 1, gateBuf := [] }
    else s
  emit p :=
    let s := p.1
    if s.phase = 1 then
      match p.2 with
      | some false =>
        if s.inData then []
        else
          let opNat := (undelimit s.gateBuf).length
          let rest := dropDelimited s.gateBuf
          let w0 := ofBits (undelimit rest)
          let w1 := ofBits (undelimit (dropDelimited rest))
          gateClausesBits opNat w0 w1 s.wire
      | _ => []
    else []
  halted s := decide (s.phase = 2)
  finish _ := []

private theorem gateClauseQM_parts_inSpace :
    ComputableInSpace gateClauseQM.query encGateClauseState encNat
        (fun s => (encGateClauseState s).length) ∧
    ComputableInSpace gateClauseQM.next (QueryMachine.encStateRead encGateClauseState)
        encGateClauseState (fun p => (QueryMachine.encStateRead encGateClauseState p).length) ∧
    ComputableInSpace gateClauseQM.emit (QueryMachine.encStateRead encGateClauseState) encBits
        (fun p => (QueryMachine.encStateRead encGateClauseState p).length) ∧
    ComputableInSpace gateClauseQM.halted encGateClauseState encBool
        (fun s => (encGateClauseState s).length) ∧
    ComputableInSpace gateClauseQM.finish encGateClauseState encBits
        (fun s => (encGateClauseState s).length) := by
  open ComputableInSpace in
  have hp := fst encGateClauseState (encOption encBool)
  have hb := snd encGateClauseState (encOption encBool)
  have hpos := encGateClauseState_pos_budget hp
  have hwire := encGateClauseState_wire_budget hp
  have hph := encGateClauseState_phase_budget hp
  have hinData := encGateClauseState_inData_budget hp
  have hbuf := encGateClauseState_gateBuf_budget hp
  have hisSome := budget_optionIsSome hb
  have hbit := budget_optionGetD false hb
  have hnext : ComputableInSpace gateClauseQM.next (QueryMachine.encStateRead encGateClauseState)
      encGateClauseState (fun p => (QueryMachine.encStateRead encGateClauseState p).length) := by
    have hpos1 := budget_natSucc hpos
    have hwire1 := budget_natSucc hwire
    have h0none := encGateClauseState_mk_budget hpos hwire (budget_const 2) hinData hbuf
    have h0 := budget_ite hisSome
      (budget_ite hinData
        (encGateClauseState_mk_budget hpos1 hwire1 hph (budget_const false) hbuf)
        (budget_ite hbit
          (encGateClauseState_mk_budget hpos1 hwire hph (budget_const true) hbuf)
          (encGateClauseState_mk_budget hpos1 hwire (budget_const 1) hinData hbuf)))
      h0none
    have h1 := budget_ite hisSome
      (budget_ite hinData
        (encGateClauseState_mk_budget hpos1 hwire hph (budget_const false)
          (budget_comp_linear bitsSnoc_inSpace (budget_prod hbuf hbit)))
        (budget_ite hbit
          (encGateClauseState_mk_budget hpos1 hwire hph (budget_const true) hbuf)
          (encGateClauseState_mk_budget hpos1 hwire1 hph hinData (budget_const []))))
      h0none
    refine (budget_ite (budget_natEq hph (budget_const 0)) h0
      (budget_ite (budget_natEq hph (budget_const 1)) h1 hp)).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩ <;> simp [gateClauseQM]
  have hemit : ComputableInSpace gateClauseQM.emit (QueryMachine.encStateRead encGateClauseState)
      encBits (fun p => (QueryMachine.encStateRead encGateClauseState p).length) := by
    have hopDec := budget_comp_linear bitsLength_inSpace (budget_comp_linear undelimit_inSpace hbuf)
    have hrest := budget_comp_linear dropDelimited_inSpace hbuf
    have hw0Dec := budget_comp_linear bitsToNat_inSpace (budget_comp_linear undelimit_inSpace hrest)
    have hw1Dec := budget_comp_linear bitsToNat_inSpace
      (budget_comp_linear undelimit_inSpace (budget_comp_linear dropDelimited_inSpace hrest))
    have hc4 : ComputableInSpace
        (fun p : GateClauseState × Option Bool =>
          encCNF [[(ofBits (undelimit (dropDelimited p.1.gateBuf)), false), (p.1.wire, true)],
            [(ofBits (undelimit (dropDelimited (dropDelimited p.1.gateBuf))), false),
              (p.1.wire, true)]])
        (QueryMachine.encStateRead encGateClauseState) encBits
        (fun p => (QueryMachine.encStateRead encGateClauseState p).length) :=
      ((encBinaryClause_inSpace hw0Dec (budget_const false) hwire (budget_const true)).append
        (encBinaryClause_inSpace hw1Dec (budget_const false) hwire (budget_const true))
        fun _ => by simp only [encCNF, encList_cons, encList_nil, List.append_nil,
          encBits_apply]).weaken (.add (.refl _) (.refl _))
    have hgbits := budget_ite (budget_natEq hopDec (budget_const 0))
      (encUnitClause_inSpace hwire (budget_const false))
      (budget_ite (budget_natEq hopDec (budget_const 1))
        (encUnitClause_inSpace hwire (budget_const true))
        (budget_ite (budget_natEq hopDec (budget_const 3))
          (encTernaryClause_inSpace hw0Dec (budget_const false) hw1Dec (budget_const false)
            hwire (budget_const true))
          (budget_ite (budget_natEq hopDec (budget_const 4)) hc4 (budget_const []))))
    refine (budget_ite (budget_natEq hph (budget_const 1))
      (budget_ite hisSome (budget_ite hbit (budget_const [])
        (budget_ite hinData (budget_const []) hgbits)) (budget_const []))
      (budget_const [])).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | (_ | _)⟩ <;> simp [gateClauseQM, gateClausesBits]
  exact ⟨by space [gateClauseQM], hnext, hemit, by space [gateClauseQM], by space [gateClauseQM]⟩

private theorem length_encGate_le_of_gateClauseInput (p : GateClauseInput)
    {g : Boolean.Op × List ℕ} (hg : g ∈ p.val.2) :
    (encGate g).length ≤ 19 + 4 * Nat.log2 (encGateClauseInput p).length ∧
    g.2.length = Boolean.signature.Arity g.1 := by
  obtain ⟨c, hc⟩ := p.property
  rw [hc] at hg
  set cm := c.mapOp Monotone.toDeMorgan
  have hg' := hg
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hg'
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg'
  set line := cm.program.lines j
  have hop : (encOp line.op).length ≤ 4 := by
    cases line.op with
    | const b => cases b <;> decide
    | _ => decide
  have hlen_p : (encGateClauseInput p).length =
      2 * p.val.1 + 1 + (encList encGate p.val.2).length := by
    enc_len [encGateClauseInput, Function.Embedding.trans_apply, Function.Embedding.subtype_apply]
  have hs_le : cm.size ≤ (encGateClauseInput p).length := by
    have h1 := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) cm.code.1
    rw [Circuit.length_code_fst, ← hc] at h1
    omega
  have hwire_len (w : Wire p.val.1 cm.size) :
      (encNat w.toNat).length ≤ Nat.log2 (encGateClauseInput p).length + 2 := by
    have hw : w.toNat < 2 * (encGateClauseInput p).length := by have := Wire.toNat_lt w; omega
    have hlog := length_encNat_le_log2 hw.le
    have h2 := Nat.log2_two_mul_le (encGateClauseInput p).length
    omega
  have hargs : (encList encNat line.code.2).length ≤
      2 * (2 * (Nat.log2 (encGateClauseInput p).length + 2) + 1) := by
    have h := length_encList_le encNat line.code.2
      (b := Nat.log2 (encGateClauseInput p).length + 2) fun i hi => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
        exact hwire_len (line.wires k)
    have ha : line.code.2.length ≤ 2 := by rw [Line.length_code_snd]; cases line.op <;> simp
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  exact ⟨by omega, Line.length_code_snd line⟩

/-- Phase-0 run of `gateClauseQM`: scans `delimit (encUnary n)` in `2 * n + 1` steps, emitting
nothing and landing at `⟨2 * n + 1, n, 1, false, []⟩`. -/
private theorem gateClauseQM_run_phase0 (p : GateClauseInput) :
    let w := encGateClauseInput p
    let n := p.val.1
    (∀ t < 2 * n + 1, gateClauseQM.halted (gateClauseQM.run w t) = false) ∧
    gateClauseQM.run w (2 * n + 1) = ⟨2 * n + 1, n, 1, false, []⟩ ∧
    ((List.range (2 * n + 1)).map fun t =>
      gateClauseQM.emit
        (gateClauseQM.run w t, gateClauseQM.read w (gateClauseQM.run w t))).flatten = [] ∧
    ∀ t ≤ 2 * n + 1,
      let st := gateClauseQM.run w t
      st.pos ≤ w.length ∧ st.wire ≤ w.length ∧ st.phase ≤ 1 ∧ st.gateBuf = [] := by
  intro w n
  have hw_eq : w = delimit (encUnary n) ++ encList encGate p.val.2 := rfl
  have hscan : ∀ t ≤ 2 * n, gateClauseQM.run w t = ⟨t, t / 2, 0, decide (t % 2 = 1), []⟩ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.run_succ, ih (by omega), QueryMachine.step]
      have hhalf : t / 2 < n := by omega
      have hread : w[t]? = some true := by
        rw [hw_eq, List.getElem?_append_left (by enc_len)]
        rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
        · have ht_eq : t = 2 * (t / 2) := by omega
          rw [ht_eq]
          exact getElem?_delimit_two_mul (by simpa [encUnary_apply] using hhalf)
        · have ht_eq : t = 2 * (t / 2) + 1 := by omega
          rw [ht_eq]
          have h := getElem?_delimit_two_mul_add_one (w := encUnary n)
            (by simpa [encUnary_apply] using hhalf)
          simpa [encUnary_apply, List.getElem?_replicate, hhalf] using h
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar <;>
        simp [gateClauseQM, QueryMachine.read, hread, hpar] <;> omega
  have h2n1 : gateClauseQM.run w (2 * n + 1) = ⟨2 * n + 1, n, 1, false, []⟩ := by
    rw [QueryMachine.run_succ, hscan (2 * n) le_rfl, QueryMachine.step]
    have hr : w[2 * n]? = some false := by
      rw [hw_eq, List.getElem?_append_left (by simp [length_delimit])]
      simpa [encUnary_apply] using getElem?_delimit_two_mul_length (encUnary n)
    simp [gateClauseQM, QueryMachine.read, hr]
  have hlen_w : 2 * n + 1 ≤ w.length := by
    rw [hw_eq]; enc_len
  refine ⟨fun t ht => by rw [hscan t (by omega)]; rfl, h2n1, ?_, fun t ht => ?_⟩
  · refine List.flatten_eq_nil_iff.mpr fun l hl => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    rw [hscan t (by have := List.mem_range.mp ht; omega)]; rfl
  · by_cases hlt : t ≤ 2 * n
    · rw [hscan t hlt]
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
    · have : t = 2 * n + 1 := by omega
      subst this; rw [h2n1]; exact ⟨hlen_w, by dsimp only; omega, le_rfl, rfl⟩

/-- One gate step of `gateClauseQM` in phase 1: scans `delimit (encGate g)` in `2 * L + 1` steps,
buffering `encGate g` and emitting `encCNF (gateClausesOf wire0 g)` on the closing delimiter. -/
private theorem gateClauseQM_run_gate (p : GateClauseInput)
    (pre suf : List (Boolean.Op × List ℕ)) (g : Boolean.Op × List ℕ)
    (hsplit : p.val.2 = pre ++ g :: suf) :
    let w := encGateClauseInput p
    let pos0 := 2 * p.val.1 + 1 + (encList encGate pre).length
    let wire0 := p.val.1 + pre.length
    let L := (encGate g).length
    let s0 : GateClauseState := ⟨pos0, wire0, 1, false, []⟩
    (∀ t < 2 * L + 1, gateClauseQM.halted (gateClauseQM.runFrom w s0 t) = false) ∧
    gateClauseQM.runFrom w s0 (2 * L + 1) = ⟨pos0 + 2 * L + 1, wire0 + 1, 1, false, []⟩ ∧
    ((List.range (2 * L + 1)).map fun t =>
      gateClauseQM.emit (gateClauseQM.runFrom w s0 t,
        gateClauseQM.read w (gateClauseQM.runFrom w s0 t))).flatten =
      encCNF (gateClausesOf wire0 g) ∧
    ∀ t ≤ 2 * L + 1,
      let st := gateClauseQM.runFrom w s0 t
      st.pos ≤ w.length ∧ st.wire ≤ w.length ∧ st.phase = 1 ∧ st.gateBuf.length ≤ L := by
  intro w pos0 wire0 L s0
  obtain ⟨-, hg_arity⟩ :=
    length_encGate_le_of_gateClauseInput p (g := g) (by simp [hsplit])
  have hw_eq : w = delimit (encUnary p.val.1) ++
      (encList encGate pre ++ delimit (encGate g) ++ encList encGate suf) := by
    change encProd encUnary (encList encGate) p.val = _
    rw [encProd_apply, hsplit, encList_append, encList_cons, List.append_assoc]
  have hlen_fr : (delimit (encUnary p.val.1)).length = 2 * p.val.1 + 1 := by enc_len
  have hread (k : ℕ) (hk : k < 2 * L + 1) : w[pos0 + k]? = (delimit (encGate g))[k]? := by
    have hge1 : (delimit (encUnary p.val.1)).length ≤ pos0 + k := by
      rw [hlen_fr]
      dsimp only [pos0]
      omega
    have hsub1 : pos0 + k - (delimit (encUnary p.val.1)).length =
        (encList encGate pre).length + k := by
      rw [hlen_fr]
      dsimp only [pos0]
      omega
    rw [hw_eq, List.append_assoc, List.getElem?_append_right hge1, hsub1,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_delimit]; exact hk)]
  have hscan : ∀ t ≤ 2 * L,
      gateClauseQM.runFrom w s0 t =
        ⟨pos0 + t, wire0, 1, decide (t % 2 = 1), (encGate g).take (t / 2)⟩ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hhalf : t / 2 < L := by omega
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
      · have hr : w[pos0 + t]? = some true :=
          (hread t (by omega)).trans (show (delimit (encGate g))[t]? = some true from
            (show t = 2 * (t / 2) by omega) ▸ getElem?_delimit_two_mul hhalf)
        simp [gateClauseQM, QueryMachine.read, hr, hpar, show (t + 1) % 2 = 1 by omega,
          show (t + 1) / 2 = t / 2 by omega, Nat.add_assoc]
      · have hr : w[pos0 + t]? = some (encGate g)[t / 2] := by
          have hdel := getElem?_delimit_two_mul_add_one (w := encGate g) hhalf
          rw [show 2 * (t / 2) + 1 = t by omega, List.getElem?_eq_getElem hhalf] at hdel
          exact (hread t (by omega)).trans hdel
        simp [gateClauseQM, QueryMachine.read, hr, hpar, show (t + 1) % 2 = 0 by omega,
          show (t + 1) / 2 = t / 2 + 1 by omega, Nat.add_assoc]
  have h2L : gateClauseQM.runFrom w s0 (2 * L) = ⟨pos0 + 2 * L, wire0, 1, false, encGate g⟩ := by
    have h := hscan (2 * L) le_rfl
    simp only [Nat.mul_mod_right, Nat.zero_ne_one, decide_false,
      Nat.mul_div_right _ zero_lt_two] at h
    simpa only [L, List.take_length] using h
  have hrend : w[pos0 + 2 * L]? = some false :=
    (hread (2 * L) (by omega)).trans (getElem?_delimit_two_mul_length (encGate g))
  have h2L1 : gateClauseQM.runFrom w s0 (2 * L + 1) =
      ⟨pos0 + 2 * L + 1, wire0 + 1, 1, false, []⟩ := by
    rw [QueryMachine.runFrom_succ, h2L, QueryMachine.step]
    simp [gateClauseQM, QueryMachine.read, hrend]
  have hpos_end : pos0 + 2 * L + 1 ≤ w.length := by
    rw [hw_eq]
    enc_len [pos0, L]
  have hwire_end : wire0 + 1 ≤ w.length := by
    have hpre_le := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) pre
    rw [hw_eq]
    enc_len [wire0]
  refine ⟨fun t ht => ?_, h2L1, ?_, fun t ht => ?_⟩
  · rw [hscan t (by omega)]
    rfl
  · rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, h2L]
    have hpre_nil : ((List.range (2 * L)).map fun t =>
        gateClauseQM.emit (gateClauseQM.runFrom w s0 t,
          gateClauseQM.read w (gateClauseQM.runFrom w s0 t))).flatten = [] := by
      refine List.flatten_eq_nil_iff.mpr fun l hl => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht' : t < 2 * L := List.mem_range.mp ht
      rw [hscan t ht'.le]
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
      · have hr : w[pos0 + t]? = some true := by
          refine (hread t (by omega)).trans ?_
          rw [show t = 2 * (t / 2) by omega]
          exact getElem?_delimit_two_mul (by omega)
        simp [gateClauseQM, QueryMachine.read, hr, hpar]
      · cases h : w[pos0 + t]? with
        | none => simp [gateClauseQM, QueryMachine.read, hpar, h]
        | some b => cases b <;> simp [gateClauseQM, QueryMachine.read, hpar, h]
    rw [hpre_nil, List.nil_append]
    simp only [gateClauseQM, QueryMachine.read, ↓reduceIte, hrend, Bool.false_eq_true]
    exact gateClausesBits_decode hg_arity
  · by_cases hlt : t ≤ 2 * L
    · rw [hscan t hlt]
      refine ⟨?_, ?_, rfl, ?_⟩
      · dsimp only
        omega
      · dsimp only
        omega
      · simp only [List.length_take]
        omega
    · have ht_eq : t = 2 * L + 1 := by omega
      subst ht_eq
      rw [h2L1]
      exact ⟨hpos_end, hwire_end, rfl, by simp⟩

/-- Prefix invariant of `gateClauseQM`: after scanning `delimit (encUnary n)` and a prefix `pre` of
`gates`, the emitted word equals `encCNF (gateClauses n pre)` and the gate buffer stays within
`O(log |w|)`. -/
private theorem gateClauseQM_run_prefix (p : GateClauseInput)
    (pre suf : List (Boolean.Op × List ℕ)) (hsplit : p.val.2 = pre ++ suf) :
    let w := encGateClauseInput p
    let T := 2 * p.val.1 + 1 + (encList encGate pre).length
    (∀ t < T, gateClauseQM.halted (gateClauseQM.run w t) = false) ∧
    gateClauseQM.run w T = ⟨T, p.val.1 + pre.length, 1, false, []⟩ ∧
    ((List.range T).map fun t =>
      gateClauseQM.emit
        (gateClauseQM.run w t, gateClauseQM.read w (gateClauseQM.run w t))).flatten
        = encCNF (gateClauses p.val.1 pre) ∧
    ∀ t ≤ T,
      let st := gateClauseQM.run w t
      st.pos ≤ w.length ∧ st.wire ≤ w.length ∧ st.phase ≤ 1 ∧
      st.gateBuf.length ≤ 19 + 4 * Nat.log2 w.length := by
  induction pre using List.reverseRecOn generalizing suf with
  | nil =>
    obtain ⟨hnh, hst, hem, hbd⟩ := gateClauseQM_run_phase0 p
    refine ⟨by simpa only [encList_nil, List.length_nil, Nat.add_zero] using hnh,
      by simpa only [encList_nil, List.length_nil, Nat.add_zero] using hst,
      by simpa only [encList_nil, List.length_nil, Nat.add_zero, gateClauses, List.zipIdx_nil,
        List.flatMap_nil, encCNF] using hem,
      fun t ht => ?_⟩
    have ht' : t ≤ 2 * p.val.1 + 1 := by
      simpa only [encList_nil, List.length_nil, Nat.add_zero] using ht
    obtain ⟨h1, h2, h3, h4⟩ := hbd t ht'
    exact ⟨h1, h2, h3, by rw [h4]; exact Nat.zero_le _⟩
  | append_singleton pre g ih =>
    have hsplit' : p.val.2 = pre ++ g :: suf := by
      simpa only [List.append_assoc, List.singleton_append] using hsplit
    obtain ⟨hpre_nh, hpre_st, hpre_em, hpre_bd⟩ := ih (g :: suf) hsplit'
    obtain ⟨hg_nh, hg_st, hg_em, hg_bd⟩ := gateClauseQM_run_gate p pre suf g hsplit'
    set w := encGateClauseInput p
    set T0 := 2 * p.val.1 + 1 + (encList encGate pre).length
    set L := (encGate g).length
    have hT_eq : 2 * p.val.1 + 1 + (encList encGate (pre ++ [g])).length = T0 + (2 * L + 1) := by
      enc_len [T0, L, encList_append, encList_cons, encList_nil]
    have hL_bd : L ≤ 19 + 4 * Nat.log2 w.length :=
      (length_encGate_le_of_gateClauseInput p (by rw [hsplit']; simp)).1
    have hrun_add (k : ℕ) :
        gateClauseQM.run w (T0 + k) =
          gateClauseQM.runFrom w ⟨T0, p.val.1 + pre.length, 1, false, []⟩ k := by
      change gateClauseQM.runFrom w gateClauseQM.init (T0 + k) = _
      rw [QueryMachine.runFrom_add]
      exact congrArg (fun s => gateClauseQM.runFrom w s k) hpre_st
    refine ⟨fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [hT_eq] at ht
      by_cases hlt : t < T0
      · exact hpre_nh t hlt
      · rw [show t = T0 + (t - T0) by omega, hrun_add]; exact hg_nh (t - T0) (by omega)
    · rw [hT_eq, hrun_add, hg_st]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]
    · rw [hT_eq, List.range_add, List.map_append, List.flatten_append, hpre_em, List.map_map]
      have htail_em : ((List.range (2 * L + 1)).map fun k =>
          gateClauseQM.emit (gateClauseQM.run w (T0 + k),
            gateClauseQM.read w (gateClauseQM.run w (T0 + k)))).flatten =
          encCNF (gateClausesOf (p.val.1 + pre.length) g) := by
        rw [← hg_em]; congr 1; exact List.map_congr_left fun k _ => by rw [hrun_add]
      rw [show (List.map ((fun t => gateClauseQM.emit
          (gateClauseQM.run w t, gateClauseQM.read w (gateClauseQM.run w t))) ∘ fun k => T0 + k)
          (List.range (2 * L + 1))).flatten = _ from htail_em]
      simp only [gateClauses, List.zipIdx_append, List.zipIdx_singleton, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, encCNF, encList_append]
    · rw [hT_eq] at ht
      by_cases hlt : t ≤ T0
      · exact hpre_bd t hlt
      · rw [show t = T0 + (t - T0) by omega, hrun_add]
        obtain ⟨h1, h2, h3, h4⟩ := hg_bd (t - T0) (by omega)
        exact ⟨h1, h2, h3.le, h4.trans hL_bd⟩

private theorem computableInLogSpace_gateClauses :
    ComputableInLogSpace (fun p : GateClauseInput => gateClauses p.val.1 p.val.2)
      encGateClauseInput encCNF := by
  obtain ⟨hq, hn, he, hh, hf⟩ := gateClauseQM_parts_inSpace
  let time (p : GateClauseInput) : ℕ := (encGateClauseInput p).length + 1
  have hlen_eq (p : GateClauseInput) :
      2 * p.val.1 + 1 + (encList encGate p.val.2).length = (encGateClauseInput p).length := by
    enc_len [encGateClauseInput, Function.Embedding.trans_apply, Function.Embedding.subtype_apply]
  refine gateClauseQM.computableInLogSpace hq hn he hh hf time (fun p => ?_) (fun p t ht => ?_)
    (fun p => ?_) ⟨60, fun p t ht => ?_⟩
  · obtain ⟨-, hst, -, -⟩ := gateClauseQM_run_prefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hst
    rw [show time p = (encGateClauseInput p).length + 1 from rfl, QueryMachine.run_succ, hst,
      QueryMachine.step]
    simp [gateClauseQM, QueryMachine.read]
  · obtain ⟨hnh, hst, -, -⟩ := gateClauseQM_run_prefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hnh hst
    by_cases hlt : t < (encGateClauseInput p).length
    · exact hnh t hlt
    · have : t = (encGateClauseInput p).length := by dsimp only [time] at ht; omega
      subst this; rw [hst]; rfl
  · obtain ⟨hnh, hst, hem, -⟩ := gateClauseQM_run_prefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hnh hst hem
    have hpre_all : ∀ t < time p, gateClauseQM.halted (gateClauseQM.run (encGateClauseInput p) t) =
        false := fun t ht => by
      by_cases hlt : t < (encGateClauseInput p).length
      · exact hnh t hlt
      · have : t = (encGateClauseInput p).length := by dsimp only [time] at ht; omega
        subst this; rw [hst]; rfl
    rw [QueryMachine.output_eq_of_not_halted _ _ hpre_all]
    simp only [gateClauseQM, List.append_nil, time, List.range_succ, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton]
    change _ = ((List.range (encGateClauseInput p).length).map fun t =>
      gateClauseQM.emit (gateClauseQM.run (encGateClauseInput p) t,
        gateClauseQM.read (encGateClauseInput p)
          (gateClauseQM.run (encGateClauseInput p) t))).flatten ++
      gateClauseQM.emit (gateClauseQM.run (encGateClauseInput p) (encGateClauseInput p).length,
        gateClauseQM.read (encGateClauseInput p)
          (gateClauseQM.run (encGateClauseInput p) (encGateClauseInput p).length))
    rw [hem, hst]
    simp [gateClauseQM, QueryMachine.read]
  · obtain ⟨-, hst, -, hbd⟩ := gateClauseQM_run_prefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hst hbd
    set w := encGateClauseInput p
    have hbd_of (s : GateClauseState) (h1 : s.pos ≤ w.length) (h2 : s.wire ≤ w.length)
        (h3 : s.phase ≤ 2) (h4 : s.gateBuf.length ≤ 19 + 4 * Nat.log2 w.length) :
        (encGateClauseState s).length ≤ 60 * (Nat.log2 w.length + 1) := by
      have hlen : (encGateClauseState s).length =
          2 * (encNat s.pos).length + 1 +
          (2 * (encNat s.wire).length + 1 +
          (2 * (encNat s.phase).length + 1 + (2 * 1 + 1 + s.gateBuf.length))) := by
        enc_len [encGateClauseState_apply, encGateClauseStateFields]
      have e1 := length_encNat_le_log2 h1
      have e2 := length_encNat_le_log2 h2
      have e3 : (encNat s.phase).length ≤ 2 := (length_encNat_mono h3).trans (by decide)
      omega
    by_cases hlt : t ≤ w.length
    · obtain ⟨h1, h2, h3, h4⟩ := hbd t hlt
      exact hbd_of _ h1 h2 (by omega) h4
    · have : t = w.length + 1 := by dsimp only [time, w] at ht hlt ⊢; omega
      subst this
      rw [QueryMachine.run_succ, hst, QueryMachine.step]
      have hnone : w[w.length]? = none := List.getElem?_eq_none le_rfl
      simp only [gateClauseQM, QueryMachine.read, hnone, one_ne_zero, ↓reduceIte]
      have hw_le : p.val.1 + p.val.2.length ≤ w.length := by
        have := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) p.val.2
        have hl := hlen_eq p; dsimp only [w] at hl ⊢; omega
      exact hbd_of _ le_rfl hw_le le_rfl (by simp)

/-- State of the query machine emitting `encCNF (inputClauses bits)`. -/
private structure InputClauseState where
  idx : ℕ
  done : Bool

private enc_structure encInputClauseState : InputClauseState where
  idx : encNat,
  done : encBool

private def inputClauseQM : QueryMachine InputClauseState where
  init := ⟨0, false⟩
  query s := s.idx
  next p :=
    match p.2 with
    | some _ => ⟨p.1.idx + 1, false⟩
    | none => ⟨p.1.idx, true⟩
  emit p :=
    match p.2 with
    | some b => encCNF [[(p.1.idx, b)]]
    | none => []
  halted s := s.done
  finish _ := []

private theorem computableInLogSpace_inputClauses :
    ComputableInLogSpace inputClauses encBits encCNF := by
  open ComputableInSpace in
  have hp := fst encInputClauseState (encOption encBool)
  have hb := snd encInputClauseState (encOption encBool)
  have hidx := encInputClauseState_idx_budget hp
  have hisSome := budget_optionIsSome hb
  have hn : ComputableInSpace inputClauseQM.next (QueryMachine.encStateRead encInputClauseState)
      encInputClauseState (fun p => (QueryMachine.encStateRead encInputClauseState p).length) := by
    refine (budget_ite hisSome
      (encInputClauseState_mk_budget (budget_natSucc hidx) (budget_const false))
      (encInputClauseState_mk_budget hidx (budget_const true))).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩ <;> simp [inputClauseQM]
  have he : ComputableInSpace inputClauseQM.emit (QueryMachine.encStateRead encInputClauseState)
      encBits (fun p => (QueryMachine.encStateRead encInputClauseState p).length) := by
    refine (budget_ite hisSome (encUnitClause_inSpace hidx (budget_optionGetD false hb))
      (budget_const [])).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩ <;> simp [inputClauseQM]
  have hrun : ∀ (w : List Bool) (j : ℕ), j ≤ w.length →
      inputClauseQM.run w j = ⟨j, false⟩ := by
    intro w j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [QueryMachine.run_succ, ih (by omega), QueryMachine.step]
      simp [inputClauseQM, QueryMachine.read, List.getElem?_eq_getElem (show j < w.length by omega)]
  have hem : ∀ (w : List Bool) (j : ℕ), j ≤ w.length →
      ((List.range j).map fun t =>
        inputClauseQM.emit
          (inputClauseQM.run w t, inputClauseQM.read w (inputClauseQM.run w t))).flatten
        = encCNF (inputClauses (w.take j)) := by
    intro w j hj
    induction j with
    | zero => simp [inputClauses, encCNF]
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, ih (by omega), hrun w j (by omega)]
      have hlt : j < w.length := by omega
      simp only [inputClauseQM, QueryMachine.read, List.getElem?_eq_getElem hlt]
      rw [List.take_succ_eq_append_getElem hlt]
      simp only [inputClauses, List.zipIdx_append, List.zipIdx_singleton, List.length_take,
        Nat.min_eq_left (by omega : j ≤ w.length), Nat.zero_add, List.map_append,
        List.map_singleton, encCNF, encList_append]
  refine inputClauseQM.computableInLogSpace (by space [inputClauseQM]) hn he
    (by space [inputClauseQM]) (by space [inputClauseQM]) (fun w => w.length + 1)
    (fun w => by
      rw [encBits_apply, QueryMachine.run_succ, hrun w w.length le_rfl, QueryMachine.step]
      simp [inputClauseQM, QueryMachine.read])
    (fun w t ht => by rw [encBits_apply, hrun w t (by omega)]; rfl)
    (fun w => by
      simp only [encBits_apply]
      rw [QueryMachine.output_eq_of_not_halted _ _ (fun t ht => by rw [hrun w t (by omega)]; rfl)]
      simp only [inputClauseQM, List.append_nil, List.range_succ, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton]
      change _ = ((List.range w.length).map fun t =>
        inputClauseQM.emit (inputClauseQM.run w t,
          inputClauseQM.read w (inputClauseQM.run w t))).flatten ++
        inputClauseQM.emit (inputClauseQM.run w w.length,
          inputClauseQM.read w (inputClauseQM.run w w.length))
      rw [hem w w.length le_rfl, List.take_length, hrun w w.length le_rfl]
      simp [inputClauseQM, QueryMachine.read])
    ⟨4, fun w t ht => by
      simp only [encBits_apply]
      have hst_len (s : InputClauseState) :
          (encInputClauseState s).length = 2 * (encNat s.idx).length + 2 := by
        enc_len [encInputClauseState_apply, encInputClauseStateFields]
      by_cases hlt : t ≤ w.length
      · rw [hrun w t hlt, hst_len]; have := length_encNat_le_log2 hlt; dsimp only; omega
      · have : t = w.length + 1 := by omega
        subst this
        rw [QueryMachine.run_succ, hrun w w.length le_rfl, QueryMachine.step]
        simp only [inputClauseQM, QueryMachine.read, List.getElem?_eq_none le_rfl,
          Bool.false_eq_true, ↓reduceIte, hst_len]
        have := length_encNat_le_log2 (le_refl w.length); omega⟩

/-- **`mcvToHornCNF` is computable in deterministic logarithmic space** from
`encMonotoneCircuitValue` to `encCNF`. -/
theorem computableInLogSpace_mcvToHornCNF :
    ComputableInLogSpace mcvToHornCNF encMonotoneCircuitValue encCNF := by
  have hraw : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        ((x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code), List.ofFn x.input))
      encMonotoneCircuitValue (encProd (encProd encUnary encCode) encBits) :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hnc := (ComputableInLogSpace.fst (encProd encUnary encCode) encBits).comp hraw
  have hn := (ComputableInLogSpace.fst encUnary encCode).comp hnc
  have hcode := (ComputableInLogSpace.snd encUnary encCode).comp hnc
  have hgates := (ComputableInLogSpace.fst (encList encGate) (encList encNat)).comp hcode
  have houts := (ComputableInLogSpace.snd (encList encGate) (encList encNat)).comp hcode
  have hgcIn : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        (⟨(x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code.1), ⟨x.circuit, rfl⟩⟩ :
          GateClauseInput))
      encMonotoneCircuitValue encGateClauseInput :=
    (ComputableInLogSpace.pair hn hgates).congr fun _ => rfl
  have hgc : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        gateClauses x.arity (x.circuit.mapOp Monotone.toDeMorgan).code.1)
      encMonotoneCircuitValue encCNF :=
    computableInLogSpace_gateClauses.comp hgcIn
  have houtW : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => (x.circuit.outputs 0).toNat)
      encMonotoneCircuitValue encNat :=
    ((ComputableInLogSpace.listHeadD 0).comp houts).congr_fun fun x => by
      simp [Circuit.code]
  have hin : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => inputClauses (List.ofFn x.input))
      encMonotoneCircuitValue encCNF :=
    computableInLogSpace_inputClauses.comp
      ((ComputableInLogSpace.snd (encProd encUnary encCode) encBits).comp hraw)
  refine ComputableInLogSpace.congr_fun ?_ fun x => mcvToHornCNF_eq_parts x
  logspace

/-- **The complement of `MonotoneCircuitValue` reduces to `HornSAT` in logarithmic space.** -/
theorem logSpaceReducible_compl_monotoneCircuitValue :
    LogSpaceReducible encMonotoneCircuitValue encCNF MonotoneCircuitValueᶜ HornSAT :=
  ⟨mcvToHornCNF, computableInLogSpace_mcvToHornCNF,
    fun x => (mcvToHornCNF_mem_HornSAT_iff x).symm⟩

/-- **`HornSAT` is `P`-hard under logspace many-one reductions**
[Papadimitriou, Chapter 8][Papadimitriou94], [Goldschlager1977]. -/
theorem logSpaceHard : LogSpaceHard @P encCNF HornSAT := fun _ enc A hA => by
  have hAc : LogSpaceReducible enc encMonotoneCircuitValue Aᶜ MonotoneCircuitValue :=
    MonotoneCircuitValue.logSpaceHard enc Aᶜ (compl_mem_P hA)
  have hA_compl : LogSpaceReducible enc encMonotoneCircuitValue A MonotoneCircuitValueᶜ := by
    simpa only [compl_compl] using hAc.compl
  exact hA_compl.trans logSpaceReducible_compl_monotoneCircuitValue

/-- **`HornSAT` is `P`-complete under logspace many-one reductions**
[Papadimitriou, Chapter 8][Papadimitriou94]. -/
theorem logSpaceComplete : LogSpaceComplete @P encCNF HornSAT :=
  ⟨mem_P, logSpaceHard⟩

/-- **`HornSAT ∈ L ↔ P = L`** across all types and encodings. -/
theorem mem_L_iff_forall_P_eq_L :
    HornSAT ∈ @L _ encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), @P _ encB = @L _ encB :=
  logSpaceComplete.mem_L_iff fun _ => L_subset_P

end HornSAT

/-! ### Zero-workspace polarity-flipping transducer and `DualHornSAT` completeness -/

namespace DualHornSAT

/-- States of the 14-state zero-workspace transducer implementing `CNF.flip` on `encCNF`. -/
private inductive FlipState where
  | start | h1 | h2 | h3 | d4 | d5 | d6 | d7 | e4 | e5 | e6 | e7 | e8 | e9
  deriving DecidableEq

private instance : Fintype FlipState where
  elems := {.start, .h1, .h2, .h3, .d4, .d5, .d6, .d7, .e4, .e5, .e6, .e7, .e8, .e9}
  complete q := by cases q <;> simp

private def flipTransducer : Transducer Bool FlipState where
  q₀ := .start
  step
    | .start, false => (.start, [false])
    | .start, true => (.h1, [true])
    | .h1, b => (.h2, [b])
    | .h2, b => (.h3, [b])
    | .h3, true => (.d4, [true])
    | .h3, false => (.e4, [false])
    | .d4, b => (.d5, [b])
    | .d5, b => (.d6, [b])
    | .d6, b => (.d7, [b])
    | .d7, b => (.start, [b])
    | .e4, b => (.e5, [b])
    | .e5, b => (.e6, [b])
    | .e6, b => (.e7, [b])
    | .e7, b => (.e8, [!b])
    | .e8, b => (.e9, [b])
    | .e9, b => (.start, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> decide
  length_final_le _ := by decide

private theorem flipTransducer_run_digits (ds rest : List Bool) :
    flipTransducer.run .start ((ds.flatMap fun y => List.replicate 7 true ++ [y]) ++ rest) =
      (ds.flatMap fun y => List.replicate 7 true ++ [y]) ++ flipTransducer.run .start rest := by
  induction ds with
  | nil => rfl
  | cons y ds ih =>
    simp only [List.flatMap_cons, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append]
    change true :: true :: true :: true :: true :: true :: true :: y ::
      flipTransducer.run .start ((ds.flatMap fun y => List.replicate 7 true ++ [y]) ++ rest) = _
    rw [ih]
    rfl

private theorem flipTransducer_run_literalBits (v : ℕ) (b : Bool) (rest : List Bool) :
    flipTransducer.run .start (TwoSAT.literalBits v b ++ rest) =
      TwoSAT.literalBits v (!b) ++ flipTransducer.run .start rest := by
  simp only [TwoSAT.literalBits, List.append_assoc, flipTransducer_run_digits]
  rfl

private theorem flipTransducer_run_clauseBits (c : Clause ℕ) (rest : List Bool) :
    flipTransducer.run .start (TwoSAT.clauseBits c ++ rest) =
      TwoSAT.clauseBits c.flip ++ flipTransducer.run .start rest := by
  unfold TwoSAT.clauseBits Clause.flip
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨v, b⟩
    simp only [List.flatMap_cons, List.map_cons, Std.Sat.Literal.negate, List.append_assoc,
      flipTransducer_run_literalBits] at ih ⊢
    rw [ih]

/-- **Polarity flipping `CNF.flip` is computable in logarithmic space** (indeed by a 14-state
finite-state transducer with zero work tapes). -/
theorem computableInLogSpace_flip :
    ComputableInLogSpace (CNF.flip (V := ℕ)) encCNF encCNF := by
  refine flipTransducer.computableInLogSpace fun φ => ?_
  change encCNF φ.flip = flipTransducer.run .start (encCNF φ)
  rw [TwoSAT.encCNF_eq_flatMap, TwoSAT.encCNF_eq_flatMap]
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [CNF.flip, List.map_cons, List.flatMap_cons, flipTransducer_run_clauseBits] at ih ⊢
    rw [ih]

/-- **`HornSAT` reduces to `DualHornSAT` in logarithmic space** via `CNF.flip`. -/
theorem logSpaceReducible_from_hornSAT :
    LogSpaceReducible encCNF encCNF HornSAT DualHornSAT :=
  ⟨CNF.flip, computableInLogSpace_flip, fun φ => by
    simp only [HornSAT, DualHornSAT, CNF.IsDualHorn, CNF.flip_flip, CNF.satisfiable_flip,
      Set.mem_ofPred_eq]⟩

/-- **`DualHornSAT` reduces to `HornSAT` in logarithmic space** via `CNF.flip`. -/
theorem logSpaceReducible_hornSAT :
    LogSpaceReducible encCNF encCNF DualHornSAT HornSAT :=
  ⟨CNF.flip, computableInLogSpace_flip, fun φ => by
    simp only [HornSAT, DualHornSAT, CNF.IsDualHorn, CNF.satisfiable_flip, Set.mem_ofPred_eq]⟩

/-- **`DualHornSAT` is `P`-hard under logspace many-one reductions.** -/
theorem logSpaceHard : LogSpaceHard @P encCNF DualHornSAT :=
  HornSAT.logSpaceHard.trans logSpaceReducible_from_hornSAT

/-- **`DualHornSAT` is `P`-complete under logspace many-one reductions.** -/
theorem logSpaceComplete : LogSpaceComplete @P encCNF DualHornSAT :=
  ⟨mem_P, logSpaceHard⟩

/-- **`DualHornSAT ∈ L ↔ P = L`** across all types and encodings. -/
theorem mem_L_iff_forall_P_eq_L :
    DualHornSAT ∈ @L _ encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), @P _ encB = @L _ encB :=
  logSpaceComplete.mem_L_iff fun _ => L_subset_P

end DualHornSAT

end Cslib.Complexity
