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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD

/-!
# Logspace `P`-completeness of `HornSAT` and `DualHornSAT`

This module establishes the logspace `P`-completeness of Horn satisfiability (`HornSAT`) and dual
Horn satisfiability (`DualHornSAT`) via direct reduction from `MonotoneCircuitValueᶜ`
[Papadimitriou, Chapter 8][Papadimitriou94]:

* **Direct logspace reduction from `MonotoneCircuitValueᶜ` to `HornSAT`**
  (`Cslib.Complexity.HornSAT.mcvToHornCNF`): each wire `w` of a monotone circuit becomes a
  propositional variable, inputs and constants become unit clauses, each `and` gate `w = a ∧ b`
  becomes `¬a ∨ ¬b ∨ w`, each `or` gate `w = a ∨ b` becomes `¬a ∨ w` and `¬b ∨ w`, and the output
  wire is denied by `¬out`. Every clause has at most one positive literal (`IsHorn`), and the
  formula is satisfiable iff the circuit outputs `false`
  (`Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff`). Single-pass streaming folds
  (`streamFold_pair_sum` with `frameValueReader` for gate clauses and a single-bit `InputReader`
  for input clauses) realize the reduction in logarithmic space
  (`Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF`).
* **Logspace `P`-completeness and `DualHornSAT` transfer**: composing with the logspace
  `P`-completeness of `MonotoneCircuitValue` (`MonotoneCircuitValue.logSpaceHard`, via
  [Goldschlager1977]) and closure of `P` under complement yields logspace `P`-completeness of
  `HornSAT` (`Cslib.Complexity.HornSAT.logSpaceComplete`). Polarity flipping (`CNF.flip`) is
  realized by a 14-state zero-workspace finite-state transducer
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
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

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

/-- Every formula produced by `mcvToHornCNF` is syntactically Horn. -/
theorem isHorn_mcvToHornCNF (x : MonotoneCircuitValueInstance) :
    (mcvToHornCNF x).IsHorn := by
  rw [mcvToHornCNF_eq_parts]
  intro cl hcl
  simp only [List.mem_append, List.mem_singleton, gateClauses, inputClauses, List.mem_flatMap,
    List.mem_map] at hcl
  rcases hcl with (⟨⟨⟨op, args⟩, w⟩, -, hc⟩ | rfl) | ⟨⟨b, i⟩, -, rfl⟩
  · cases op with
    | const b =>
      rw [gateClausesOf, List.mem_singleton] at hc
      subst hc
      cases b <;> simp [Clause.IsHorn]
    | not => simp [gateClausesOf] at hc
    | and =>
      rw [gateClausesOf, List.mem_singleton] at hc
      subst hc
      simp [Clause.IsHorn]
    | or =>
      rw [gateClausesOf, List.mem_cons, List.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [Clause.IsHorn]
  · simp [Clause.IsHorn]
  · cases b <;> simp [Clause.IsHorn]

/-- Semantic gate characterization of a De Morgan-lifted monotone circuit: gate `j` is never `.not`,
its wire value equals `evalCode` applied to its operation, and all inputs lie below `n + j`. -/
private theorem monotone_gate_spec {n : ℕ} {x : List Bool} (hx : x.length = n)
    {c : Circuit Monotone.signature n 1} {j : ℕ}
    (hj : j < (c.mapOp Monotone.toDeMorgan).code.1.length) :
    let gates := (c.mapOp Monotone.toDeMorgan).code.1
    let val : ℕ → Bool := fun w => (evalCode Boolean.interpretation false x gates).getD w false
    (gates[j].1 = .const (val (n + j))) ∨
    (∃ a b, a < n + j ∧ b < n + j ∧ gates[j] = (.and, [a, b]) ∧ val (n + j) = (val a && val b)) ∨
    (∃ a b, a < n + j ∧ b < n + j ∧ gates[j] = (.or, [a, b]) ∧ val (n + j) = (val a || val b)) := by
  intro gates val
  have hcode : Program.IsCodeFrom Boolean.signature x.length 0 gates :=
    hx.symm ▸ (c.mapOp Monotone.toDeMorgan).isCodeFrom_code
  have hval := getD_evalCode Boolean.interpretation false x hcode (List.getElem?_eq_getElem hj)
  obtain ⟨harity, hwires⟩ := hcode.getElem j hj
  rw [hx] at hval hwires
  have hne : gates[j].1 ≠ .not := by
    have hm : gates[j] ∈ c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) := by
      have hfst : gates = c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) :=
        congrArg Prod.fst (Circuit.code_mapOp Monotone.toDeMorgan c)
      rw [← hfst]
      exact List.getElem_mem hj
    obtain ⟨⟨op, _⟩, -, hEq⟩ := List.mem_map.mp hm
    rw [← congrArg Prod.fst hEq]
    cases op <;> simp [Monotone.toDeMorgan]
  rcases hgj : gates[j] with ⟨op, args⟩
  rw [hgj] at hval harity hwires hne
  cases op with
  | const b => exact Or.inl (by simpa [val, Boolean.interpretation] using hval.symm)
  | not => exact absurd rfl hne
  | and =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp harity
    exact Or.inr (Or.inl ⟨a, b, by simpa using hwires a (by simp),
      by simpa using hwires b (by simp), rfl, by
        simpa [val, Boolean.interpretation] using hval⟩)
  | or =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp harity
    exact Or.inr (Or.inr ⟨a, b, by simpa using hwires a (by simp),
      by simpa using hwires b (by simp), rfl, by
        simpa [val, Boolean.interpretation] using hval⟩)

/-- **Correctness of `mcvToHornCNF`**: the Horn CNF formula is satisfiable iff the monotone circuit
instance evaluates to `false`. -/
theorem mcvToHornCNF_mem_HornSAT_iff (x : MonotoneCircuitValueInstance) :
    mcvToHornCNF x ∈ HornSAT ↔ x ∉ MonotoneCircuitValue := by
  change (mcvToHornCNF x).IsHorn ∧ (mcvToHornCNF x).Satisfiable ↔ _
  rw [and_iff_right (isHorn_mcvToHornCNF x), mcvToHornCNF_eq_parts]
  set gates := (x.circuit.mapOp Monotone.toDeMorgan).code.1
  set out := (x.circuit.outputs 0).toNat
  set xs := List.ofFn x.input
  set val : ℕ → Bool := fun w => (evalCode Boolean.interpretation false xs gates).getD w false
  have hxs : xs.length = x.arity := List.length_ofFn
  have hout_eq : x ∈ MonotoneCircuitValue ↔ val out = true := by
    rw [MonotoneCircuitValue.mem_iff_toDeMorgan_mem, mem_CircuitValue]
    simp only [MonotoneCircuitValue.toDeMorgan]
    rw [Circuit.eval_eq_evalOutput]
    rfl
  have hval_inp {w : ℕ} (hw : w < xs.length) : val w = xs[w] := by
    rw [← List.getD_eq_getElem xs false hw]
    exact getD_evalCode_of_lt Boolean.interpretation false xs gates hw
  have hgate_spec {j : ℕ} (hj : j < gates.length) :
      (gates[j].1 = .const (val (x.arity + j))) ∨
      (∃ a b, a < x.arity + j ∧ b < x.arity + j ∧
        gates[j] = (.and, [a, b]) ∧ val (x.arity + j) = (val a && val b)) ∨
      (∃ a b, a < x.arity + j ∧ b < x.arity + j ∧
        gates[j] = (.or, [a, b]) ∧ val (x.arity + j) = (val a || val b)) :=
    monotone_gate_spec hxs hj
  rw [hout_eq]
  constructor
  · rintro ⟨σ, hσ⟩ htrue
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff] at hσ
    obtain ⟨⟨hgates, hout_cl⟩, hinp⟩ := hσ
    have hmono : ∀ w < x.arity + x.circuit.size, val w = true → σ w = true := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hw hvw
        by_cases hlt : w < x.arity
        · have hw_xs : w < xs.length := hxs.symm ▸ hlt
          have hsat := hinp [(w, xs[w])] (List.mem_map.mpr ⟨(xs[w], w),
            List.mem_iff_getElem.mpr ⟨w, by simp [hw_xs], by simp⟩, rfl⟩)
          simpa [Clause.eval, Literal.eval, hval_inp hw_xs ▸ hvw] using hsat
        · set j := w - x.arity
          have hj : j < gates.length := by
            have : gates.length = x.circuit.size := Circuit.length_code_fst _
            omega
          have hw_eq : w = x.arity + j := by omega
          have hcl (cl : Clause ℕ) (hcl : cl ∈ gateClausesOf (x.arity + j) gates[j]) :
              cl.eval σ = true :=
            hgates cl (List.mem_flatMap.mpr ⟨(gates[j], x.arity + j),
              List.mem_iff_getElem.mpr ⟨j, by simp [hj], by simp⟩, hcl⟩)
          rw [hw_eq] at hvw ⊢
          rcases hgate_spec hj with hconst | ⟨a, b, ha, hb, hg, hv⟩ | ⟨a, b, ha, hb, hg, hv⟩
          · simpa [Clause.eval, Literal.eval, hvw] using
              hcl _ (by simp [gateClausesOf, hconst] :
                [(x.arity + j, val (x.arity + j))] ∈ gateClausesOf (x.arity + j) gates[j])
          · have ⟨hva, hvb⟩ : val a = true ∧ val b = true := by simpa [hv] using hvw
            simpa [Clause.eval, Literal.eval, ih a (by omega) (by omega) hva,
              ih b (by omega) (by omega) hvb] using
              hcl [(a, false), (b, false), (x.arity + j, true)] (by rw [hg]; simp [gateClausesOf])
          · rcases (by simpa [hv] using hvw : val a = true ∨ val b = true) with hva | hvb
            · simpa [Clause.eval, Literal.eval, ih a (by omega) (by omega) hva] using
                hcl [(a, false), (x.arity + j, true)] (by rw [hg]; simp [gateClausesOf])
            · simpa [Clause.eval, Literal.eval, ih b (by omega) (by omega) hvb] using
                hcl [(b, false), (x.arity + j, true)] (by rw [hg]; simp [gateClausesOf])
    have hσ_out := hmono out (Wire.toNat_lt (x.circuit.outputs 0)) htrue
    have hdeny := hout_cl [(out, false)] (List.mem_singleton_self _)
    simp [Clause.eval, Literal.eval, hσ_out] at hdeny
  · intro hfalse
    refine ⟨val, ?_⟩
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff]
    refine ⟨⟨fun cl hcl => ?_, fun cl hcl => ?_⟩, fun cl hcl => ?_⟩
    · obtain ⟨⟨g, w⟩, hgw, hclg⟩ := List.mem_flatMap.mp hcl
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hgw
      have hj' : j < gates.length := by simpa only [List.length_zipIdx] using hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (by rw [← hget, List.getElem_zipIdx] : (g, w) = (gates[j], x.arity + j))
      rcases hgate_spec hj' with hconst | ⟨a, b, _, _, hg, hv⟩ | ⟨a, b, _, _, hg, hv⟩
      · rw [gateClausesOf, hconst, List.mem_singleton] at hclg
        subst hclg
        simp [Clause.eval, Literal.eval]
      · rw [hg, gateClausesOf] at hclg
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton] at hclg
        subst hclg
        cases ha : val a <;> cases hb : val b <;> simp [Clause.eval, Literal.eval, hv, ha, hb]
      · rw [hg, gateClausesOf] at hclg
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
          List.not_mem_nil, or_false] at hclg
        rcases hclg with rfl | rfl <;>
          cases ha : val a <;> cases hb : val b <;> simp [Clause.eval, Literal.eval, hv, ha, hb]
    · rw [List.mem_singleton.mp hcl]
      simp [Clause.eval, Literal.eval, Bool.eq_false_iff.mpr hfalse]
    · obtain ⟨⟨b, i⟩, hbi, rfl⟩ := List.mem_map.mp hcl
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hbi
      have hj' : j < xs.length := by simpa only [List.length_zipIdx] using hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (by rw [← hget, List.getElem_zipIdx, Nat.zero_add] : (b, i) = (xs[j], j))
      simp [Clause.eval, Literal.eval, hval_inp hj']

/-! ### Logspace computability of `mcvToHornCNF` via single-pass streaming folds -/

private theorem streamState_add_one {α : Type*} (k : ℕ) (l : List α) {j : ℕ} (hj : j ≤ l.length) :
    streamState k (fun p : ℕ × α => p.1 + 1) l j = k + j := by
  induction j with
  | zero => simp [streamState]
  | succ j ih =>
    have hlt : j < l.length := by omega
    rw [streamState, List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hih := ih (by omega)
    simp only [streamState] at hih
    rw [hih]
    omega

private theorem streamEmit_zipIdx {α β : Type} {encB : β ↪ List Bool}
    (emit : ℕ × α → List β) (k : ℕ) (xs : List α) :
    streamEmit (fun p : ℕ × α => p.1 + 1) (fun p => encList encB (emit p)) k xs =
      encList encB ((xs.zipIdx k).flatMap fun q => emit (q.2, q.1)) := by
  induction xs generalizing k with
  | nil => simp [streamEmit]
  | cons a as ih =>
    rw [streamEmit, List.zipIdx_cons, List.flatMap_cons, ih (k + 1), encList_append]

private theorem exists_stream_zipIdx {α β : Type} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    {encB : β ↪ List Bool} {Q : Type} [Finite Q]
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (hL : ∀ l, encL l = l.flatMap tok)
    {emit : ℕ × α → List β}
    (hemit : ComputableInSpace emit (encProd encNat encA) (encList encB)
      (fun p => (encProd encNat encA p).length))
    {aMax : List α → ℕ}
    (haMax : ∀ l j (hj : j < l.length), (encA l[j]).length ≤ aMax l) :
    ∃ t C, ComputableInTimeAndSpace
      (fun p : ℕ × List α => (p.2.zipIdx p.1).flatMap fun q => emit (q.2, q.1))
      (encProd encNat encL) (encList encB) t
      (fun p => C * ((encNat (p.1 + p.2.length)).length + aMax p.2 + 1)) := by
  obtain ⟨tN, cN, hN, -⟩ : ComputableInSpace (fun p : ℕ × α => p.1 + 1)
      (encProd encNat encA) encNat (fun p => (encProd encNat encA p).length) := by space
  obtain ⟨tE, cE, hE, -⟩ := hemit
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (encIn := encNat) (encOut := encUnit) ()
  let lMax (p : ℕ × List α) : ℕ := (encNat (p.1 + p.2.length)).length + aMax p.2
  obtain ⟨c, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun p : ℕ × List α => (p.2.zipIdx p.1).flatMap fun q => emit (q.2, q.1))
    (encIn := encProd encNat encL) (encOut := encList encB) (encF := encUnit)
    r tok htok hread Prod.fst Prod.snd (fun p => by rw [encProd_apply, hL]) hN hE hF
    (fun p => by simpa [encUnit_apply] using (streamEmit_zipIdx (encB := encB) emit p.1 p.2).symm)
    (roundCost := fun p j =>
      if hj : j < p.2.length then tN (p.1 + j, p.2[j]) + tE (p.1 + j, p.2[j]) + 3 * lMax p + 1
      else 0)
    (sMax := fun p => (cN + cE) * (3 * lMax p + 2))
    (lMax := lMax)
    (fun p j hj => by
      simp only [hj, ↓reduceDIte]
      rw [streamState_add_one p.1 p.2 hj.le, streamState_add_one p.1 p.2 hj]
      have h1 : (encNat (p.1 + j)).length ≤ (encNat (p.1 + p.2.length)).length :=
        length_encNat_mono (by omega)
      have h2 : (encNat (p.1 + (j + 1))).length ≤ (encNat (p.1 + p.2.length)).length :=
        length_encNat_mono (by omega)
      have h3 := haMax p.2 j hj
      simp only [Nat.succ_eq_add_one, lMax]
      omega)
    (fun p j hj => by
      rw [streamState_add_one p.1 p.2 hj.le]
      have h1 : (encNat (p.1 + j)).length ≤ (encNat (p.1 + p.2.length)).length :=
        length_encNat_mono (by omega)
      have h3 := haMax p.2 j hj
      have hp : (encProd encNat encA (p.1 + j, p.2[j])).length + 1 ≤ 3 * lMax p + 2 := by
        rw [length_encProd]
        dsimp only [lMax]
        omega
      have := Nat.mul_le_mul_left cN hp
      have := Nat.mul_le_mul_left cE hp
      nlinarith)
    (fun p j hj => by
      rw [streamState_add_one p.1 p.2 hj]
      exact (length_encNat_mono (by omega)).trans (Nat.le_add_right _ _))
    (fun p j hj => (haMax p.2 j hj).trans (Nat.le_add_left _ _))
  refine ⟨_, c * (3 * (cN + cE) + 1), hsf.mono (fun _ => le_rfl) fun p => ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left c
  dsimp only [lMax]
  nlinarith

private theorem gateClausesOf_inSpace :
    ComputableInSpace (fun p : ℕ × (Boolean.Op × List ℕ) => gateClausesOf p.1 p.2)
      (encProd encNat encGate) encCNF (fun p => (encProd encNat encGate p).length) := by
  have h₀ (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl
  have h₁ (l : List ℕ) : l.getD 1 0 = l.tail.headD 0 := by rcases l with _ | ⟨_, _ | _⟩ <;> rfl
  have hgate (w : ℕ) (g : Boolean.Op × List ℕ) :
      gateClausesOf w g =
        if decide (g.1 = .const false) then [[(w, false)]]
        else if decide (g.1 = .const true) then [[(w, true)]]
        else if decide (g.1 = .and) then
          [[(g.2.headD 0, false), (g.2.tail.headD 0, false), (w, true)]]
        else if decide (g.1 = .or) then
          [[(g.2.headD 0, false), (w, true)], [(g.2.tail.headD 0, false), (w, true)]]
        else [] := by
    rcases g with ⟨op, args⟩
    cases op with
    | const b => cases b <;> rfl
    | not => rfl
    | and => dsimp only [gateClausesOf]; rw [h₀, h₁]; rfl
    | or => dsimp only [gateClausesOf]; rw [h₀, h₁]; rfl
  simp only [hgate, encCNF]
  space

private def maxGateLen (gates : List (Boolean.Op × List ℕ)) : ℕ :=
  gates.foldr (fun g acc => max (encGate g).length acc) 0

private theorem length_encGate_le_maxGateLen {g : Boolean.Op × List ℕ}
    {gates : List (Boolean.Op × List ℕ)} (hg : g ∈ gates) :
    (encGate g).length ≤ maxGateLen gates := by
  induction gates with
  | nil => simp at hg
  | cons hd tl ih =>
    simp only [maxGateLen, List.foldr_cons]
    rcases List.mem_cons.mp hg with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem maxGateLen_le {gates : List (Boolean.Op × List ℕ)} {B : ℕ}
    (h : ∀ g ∈ gates, (encGate g).length ≤ B) : maxGateLen gates ≤ B := by
  induction gates with
  | nil => simp [maxGateLen]
  | cons hd tl ih =>
    simp only [maxGateLen, List.foldr_cons]
    exact max_le (h hd (List.mem_cons_self ..)) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

private theorem length_encMonotoneCircuitValue_ge (x : MonotoneCircuitValueInstance) :
    2 * x.arity + 1 +
        (encList encGate (x.circuit.mapOp Monotone.toDeMorgan).code.1).length +
        (List.ofFn x.input).length ≤
      (encMonotoneCircuitValue x).length := by
  have h1 : encMonotoneCircuitValue x =
      encProd (encProd encUnary (encProd (encList encGate) (encList encNat))) encBits
        ((x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code), List.ofFn x.input) := rfl
  rw [h1]
  enc_len

private theorem maxGateLen_le_of_monotoneCircuit (x : MonotoneCircuitValueInstance) :
    maxGateLen (x.circuit.mapOp Monotone.toDeMorgan).code.1 ≤
      19 + 4 * Nat.log2 (encMonotoneCircuitValue x).length := by
  set cm := x.circuit.mapOp Monotone.toDeMorgan
  have hlen_x : 2 * x.arity + 1 + (encList encGate cm.code.1).length + (List.ofFn x.input).length ≤
      (encMonotoneCircuitValue x).length := length_encMonotoneCircuitValue_ge x
  have hs_le : cm.size ≤ (encMonotoneCircuitValue x).length := by
    have h1 := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) cm.code.1
    rw [Circuit.length_code_fst] at h1
    omega
  refine maxGateLen_le fun g hg => ?_
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
  set line := cm.program.lines j
  have hop : (encOp line.op).length ≤ 4 := by
    cases line.op with
    | const b => cases b <;> decide
    | _ => decide
  have hwire_len (w : Wire x.arity cm.size) :
      (encNat w.toNat).length ≤ Nat.log2 (encMonotoneCircuitValue x).length + 2 := by
    have hw : w.toNat < 2 * (encMonotoneCircuitValue x).length := by
      have := Wire.toNat_lt w
      omega
    have := length_encNat_le_log2 hw.le
    have := Nat.log2_two_mul_le (encMonotoneCircuitValue x).length
    omega
  have hargs : (encList encNat line.code.2).length ≤
      2 * (2 * (Nat.log2 (encMonotoneCircuitValue x).length + 2) + 1) := by
    have h := length_encList_le encNat line.code.2
      (b := Nat.log2 (encMonotoneCircuitValue x).length + 2) fun i hi => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
        exact hwire_len (line.wires k)
    have ha : line.code.2.length ≤ 2 := by rw [Line.length_code_snd]; cases line.op <;> simp
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  omega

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
  have hnBin := ComputableInLogSpace.unaryToBinary
    ((ComputableInLogSpace.fst encUnary encCode).comp hnc)
  have hcode := (ComputableInLogSpace.snd encUnary encCode).comp hnc
  have hgates := (ComputableInLogSpace.fst (encList encGate) (encList encNat)).comp hcode
  have houts := (ComputableInLogSpace.snd (encList encGate) (encList encNat)).comp hcode
  have hbits := (ComputableInLogSpace.snd (encProd encUnary encCode) encBits).comp hraw
  obtain ⟨_, Cg, hgateStream⟩ := exists_stream_zipIdx
    (encA := encGate) (encL := encList encGate) (encB := encList (encProd encNat encBool))
    frameValueReader (fun g => delimit (encGate g)) (fun g => delimit_ne_nil (encGate g))
    (fun g rest => read_frameValueReader (encGate g) rest) (fun _ => rfl)
    gateClausesOf_inSpace (fun _ _ hj => length_encGate_le_maxGateLen (List.getElem_mem hj))
  have hgc : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        gateClauses x.arity (x.circuit.mapOp Monotone.toDeMorgan).code.1)
      encMonotoneCircuitValue encCNF :=
    (ComputableInLogSpace.pair hnBin hgates).comp_of_workSpace hgateStream ⟨Cg * 25, fun x => by
      have hlen_x := length_encMonotoneCircuitValue_ge x
      have hg_le := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate)
        (x.circuit.mapOp Monotone.toDeMorgan).code.1
      have hsum_len :
          (encNat (x.arity + (x.circuit.mapOp Monotone.toDeMorgan).code.1.length)).length ≤
          Nat.log2 (encMonotoneCircuitValue x).length + 1 :=
        length_encNat_le_log2 (by omega)
      have hmax := maxGateLen_le_of_monotoneCircuit x
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left Cg
      dsimp only [Function.comp_apply]
      omega⟩
  let bitReader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  obtain ⟨_, Ci, hinpStream⟩ := exists_stream_zipIdx
    (encA := encBool) (encL := encBits) (encB := encList (encProd encNat encBool))
    bitReader (fun b => [b]) (fun _ => List.cons_ne_nil _ _)
    (fun a rest => by simp [bitReader, InputReader.read]) (fun _ => by simp)
    (emit := fun p : ℕ × Bool => [[(p.1, p.2)]]) (by space)
    (aMax := fun _ => 1) (fun _ _ _ => by simp)
  have hin : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => inputClauses (List.ofFn x.input))
      encMonotoneCircuitValue encCNF :=
    ((ComputableInLogSpace.pair (ComputableInLogSpace.const 0) hbits).comp_of_workSpace
      hinpStream ⟨Ci * 3, fun x => by
        have hlen_x := length_encMonotoneCircuitValue_ge x
        have hlen_in : (encNat (0 + (List.ofFn x.input).length)).length ≤
            Nat.log2 (encMonotoneCircuitValue x).length + 1 :=
          length_encNat_le_log2 (by omega)
        rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left Ci
        dsimp only [Function.comp_apply]
        omega⟩).congr_fun fun x => by
      dsimp only [inputClauses, Function.comp_apply]
      induction (List.ofFn x.input).zipIdx with
      | nil => rfl
      | cons a as ih => simp [ih]
  have houtW : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => (x.circuit.outputs 0).toNat)
      encMonotoneCircuitValue encNat :=
    ((ComputableInLogSpace.listHeadD 0).comp houts).congr_fun fun x => by simp [Circuit.code]
  refine ComputableInLogSpace.congr_fun ?_ fun x => mcvToHornCNF_eq_parts x
  logspace

/-- **The complement of `MonotoneCircuitValue` reduces to `HornSAT` in logarithmic space.** -/
theorem logSpaceReducible_compl_monotoneCircuitValue :
    LogSpaceReducible encMonotoneCircuitValue encCNF MonotoneCircuitValueᶜ HornSAT :=
  ⟨mcvToHornCNF, computableInLogSpace_mcvToHornCNF,
    fun x => (mcvToHornCNF_mem_HornSAT_iff x).symm⟩

/-- **`HornSAT` is `P`-hard under logspace many-one reductions**
[Papadimitriou, Chapter 8][Papadimitriou94]. -/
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
