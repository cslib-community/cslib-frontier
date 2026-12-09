/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Space.PolyLog
public import CslibFrontier.Computability.Complexity.Problems.HornSAT
public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Space
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Circuit.Monotone.DualRail
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Completeness
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.Layout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Doubled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Logspace `P`-completeness of `HornSAT` and `DualHornSAT`

This module establishes the logspace `P`-completeness of Horn satisfiability (`HornSAT`) and dual
Horn satisfiability (`DualHornSAT`) together with their structural consequences for `L`, `PolyL`,
`EXP` vs. `PSPACE`, and `L`-uniform `NC` [Papadimitriou, Chapter 8][Papadimitriou94],
[Arora and Barak, Sections 4.3 and 6.7][AroraBarak09], [Goldschlager1977]:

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
* **Logspace collapse and `PolyL` consequences**: `HornSAT ∈ L ↔ P = L` and
  `DualHornSAT ∈ L ↔ P = L`, along with the companion `TwoSAT ∈ L ↔ NL = L`. For `PolyL`,
  `HornSAT ∈ PolyL` (or `DualHornSAT ∈ PolyL`) is equivalent to `P ⊆ PolyL` and to the strict
  inclusion `P encBits ⊂ PolyL encBits` (by `P_ne_PolyL`), collapses `P` uniformly into a fixed
  `DSPACE(log₂ n ^ K)` level, and implies `EXP = PSPACE`. Unconditionally, `P encCNF ≠ PolyL encCNF`
  and neither `HornSAT` nor `DualHornSAT` can be `LogSpaceComplete` for `PolyL`.
* **Unified `L`-uniform `NC` equivalences**: via a single logspace-uniform literal-projection
  circuit rewriter (hardwiring a logspace-computable prefix and mapping suffix wires to literals
  `x_j`, `¬x_j`, or constants), `P ⊆ LUniformNC k` (and hence `P ⊆ LUniformNCAll`) is equivalent to
  membership of any of `encMonotoneCircuitValue '' MonotoneCircuitValue`, `encCNF '' HornSAT`, or
  `encCNF '' DualHornSAT`.

## Main definitions

* `Cslib.Complexity.HornSAT.mcvToHornCNF`: Horn CNF encoding of a monotone circuit instance with
  denied output.

## Main results

* `Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff`,
  `Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF`,
  `Cslib.Complexity.HornSAT.logSpaceReducible_compl_monotoneCircuitValue`: correctness and logspace
  computability of the reduction.
* `Cslib.Complexity.HornSAT.logSpaceHard`, `Cslib.Complexity.HornSAT.logSpaceComplete`,
  `Cslib.Complexity.HornSAT.mem_L_iff_forall_P_eq_L`: logspace `P`-completeness of `HornSAT`.
* `Cslib.Complexity.DualHornSAT.computableInLogSpace_flip`,
  `Cslib.Complexity.DualHornSAT.logSpaceHard`, `Cslib.Complexity.DualHornSAT.logSpaceComplete`,
  `Cslib.Complexity.DualHornSAT.mem_L_iff_forall_P_eq_L`: logspace `P`-completeness of
  `DualHornSAT`.
* `Cslib.Complexity.P_ne_PolyL_encCNF`, `Cslib.Complexity.HornSAT.not_logSpaceComplete_PolyL`,
  `Cslib.Complexity.HornSAT.mem_PolyL_iff_forall_P_subset_PolyL`,
  `Cslib.Complexity.HornSAT.mem_PolyL_iff_P_ssubset_PolyL`,
  `Cslib.Complexity.HornSAT.exists_P_subset_DSPACE_log2_pow_of_mem_PolyL`,
  `Cslib.Complexity.HornSAT.EXP_eq_PSPACE_of_mem_PolyL` (and `DualHornSAT` counterparts).
* `Cslib.Complexity.MonotoneCircuitValue.image_mem_LUniformNC_iff_P_subset`,
  `Cslib.Complexity.MonotoneCircuitValue.image_mem_LUniformNCAll_iff_P_subset`,
  `Cslib.Complexity.HornSAT.image_mem_LUniformNC_iff_P_subset`,
  `Cslib.Complexity.HornSAT.image_mem_LUniformNCAll_iff_P_subset`,
  `Cslib.Complexity.DualHornSAT.image_mem_LUniformNC_iff_P_subset`,
  `Cslib.Complexity.DualHornSAT.image_mem_LUniformNCAll_iff_P_subset`: unified `L`-uniform `NC`
  completeness equivalences.
* `Cslib.Complexity.TwoSAT.mem_L_iff_forall_NL_eq_L`: `TwoSAT ∈ L ↔ NL = L`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Sections 4.3 and
  6.7][AroraBarak09]
* [L. M. Goldschlager, *The monotone and planar circuit value problems are log space complete
  for P*][Goldschlager1977]
* [R. E. Ladner, *The circuit value problem is log space complete for P*][Ladner1975]
* [C. H. Papadimitriou, *Computational Complexity*, Chapters 8 and 16][Papadimitriou94]
* [M. Sipser, *Introduction to the Theory of Computation*, Chapter 8][Sipser2013]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Auxiliary space and bit helpers -/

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

private theorem log2_two_mul_le (n : ℕ) : Nat.log2 (2 * n) ≤ Nat.log2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, mul_comm, Nat.log_mul_base one_lt_two hn.ne']

private theorem length_encNat_succ_le_mul_log2 {m n C d : ℕ} (h : m ≤ C * (n + 1) ^ d) :
    (encNat (m + 1)).length ≤ (Nat.size (C + 1) + d) * (Nat.log2 n + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have hn : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log2 n + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self d
  have hpos : 0 < (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
  calc m + 1 ≤ (C + 1) * (n + 1) ^ d := by nlinarith
    _ < 2 ^ Nat.size (C + 1) * 2 ^ (d * (Nat.log2 n + 1)) :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hn (Nat.two_pow_pos _)
    _ = 2 ^ (Nat.size (C + 1) + d * (Nat.log2 n + 1)) := (pow_add ..).symm
    _ ≤ 2 ^ ((Nat.size (C + 1) + d) * (Nat.log2 n + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)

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

private theorem encBinaryClause_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} {pa pb : α → Bool}
    (ha : ComputableInSpace a encIn encNat Bs) (hpa : ComputableInSpace pa encIn encBool Bs)
    (hb : ComputableInSpace b encIn encNat Bs) (hpb : ComputableInSpace pb encIn encBool Bs) :
    ComputableInSpace (fun x => encCNF [[(a x, pa x), (b x, pb x)]]) encIn encBits Bs := by
  have hl₁ := encLit_inSpace ha hpa
  have hl₂ := encLit_inSpace hb hpb
  have happ : ComputableInSpace
      (fun x => delimit (encProd encNat encBool (a x, pa x)) ++
        delimit (encProd encNat encBool (b x, pb x))) encIn encBits Bs :=
    (hl₁.append hl₂ fun _ => rfl).weaken (.add (.refl _) (.refl _))
  refine (ComputableInSpace.budget_comp_linear (ComputableInSpace.delimit encBits) happ).of_enc_eq
    fun x => ?_
  simp only [encCNF, encList_cons, encList_nil, List.append_nil, encBits_apply]

private theorem encTernaryClause_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b c : α → ℕ} {pa pb pc : α → Bool}
    (ha : ComputableInSpace a encIn encNat Bs) (hpa : ComputableInSpace pa encIn encBool Bs)
    (hb : ComputableInSpace b encIn encNat Bs) (hpb : ComputableInSpace pb encIn encBool Bs)
    (hc : ComputableInSpace c encIn encNat Bs) (hpc : ComputableInSpace pc encIn encBool Bs) :
    ComputableInSpace (fun x => encCNF [[(a x, pa x), (b x, pb x), (c x, pc x)]])
      encIn encBits Bs := by
  have hl₁ := encLit_inSpace ha hpa
  have hl₂ := encLit_inSpace hb hpb
  have hl₃ := encLit_inSpace hc hpc
  have happ₁₂ : ComputableInSpace
      (fun x => delimit (encProd encNat encBool (a x, pa x)) ++
        delimit (encProd encNat encBool (b x, pb x))) encIn encBits Bs :=
    (hl₁.append hl₂ fun _ => rfl).weaken (.add (.refl _) (.refl _))
  have happ : ComputableInSpace
      (fun x => (delimit (encProd encNat encBool (a x, pa x)) ++
        delimit (encProd encNat encBool (b x, pb x))) ++
        delimit (encProd encNat encBool (c x, pc x))) encIn encBits Bs :=
    (happ₁₂.append hl₃ fun _ => rfl).weaken (.add (.refl _) (.refl _))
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
  congr 1
  congr 1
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

private theorem gateClauses_eval_of_evalCode {n : ℕ} {x : List Bool} (hx : x.length = n)
    {c : Circuit Monotone.signature n 1} :
    let gates := (c.mapOp Monotone.toDeMorgan).code.1
    let val : ℕ → Bool := fun w => (evalCode Boolean.interpretation false x gates).getD w false
    (gateClauses n gates).eval val = true := by
  intro gates val
  have hcode : Program.IsCodeFrom Boolean.signature x.length 0 gates := by
    rw [hx]
    exact (c.mapOp Monotone.toDeMorgan).isCodeFrom_code
  refine (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => ?_
  obtain ⟨⟨g, w⟩, hgw, hclg⟩ := List.mem_flatMap.mp hcl
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hgw
  have hj' : j < gates.length := by simpa only [List.length_zipIdx] using hj
  have hgw_eq : (g, w) = (gates[j], n + j) := by
    rw [← hget, List.getElem_zipIdx]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgw_eq
  have hval := getD_evalCode Boolean.interpretation false x hcode
    (List.getElem?_eq_getElem hj')
  rw [hx] at hval
  have hgt : gates[j].1 ≠ .not := by
    have hmap : gates = c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) := by
      simp only [gates, Circuit.code_mapOp]
    have hmem : gates[j] ∈ c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) :=
      hmap ▸ List.getElem_mem hj'
    obtain ⟨⟨op, args⟩, -, hEq⟩ := List.mem_map.mp hmem
    have hop := congrArg Prod.fst hEq
    dsimp only at hop
    rw [← hop]
    cases op <;> simp [Monotone.toDeMorgan]
  have harity : gates[j].2.length = Boolean.signature.Arity gates[j].1 :=
    (hcode.getElem j hj').1
  rcases hgj : gates[j] with ⟨op, args⟩
  rw [hgj] at hval hgt harity hclg
  dsimp only at hval hgt harity
  cases op with
  | const b =>
    simp only [gateClausesOf, List.mem_singleton] at hclg
    subst hclg
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨(n + j, b), List.mem_singleton_self _, ?_⟩
    exact hval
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
  set gates := (c.mapOp Monotone.toDeMorgan).code.1 with hgates_def
  set val : ℕ → Bool := fun w => (evalCode Boolean.interpretation false x gates).getD w false
  have hcode : Program.IsCodeFrom Boolean.signature x.length 0 gates := by
    rw [hx]
    exact (c.mapOp Monotone.toDeMorgan).isCodeFrom_code
  have hlen_gates : gates.length = c.size := Circuit.length_code_fst (c.mapOp Monotone.toDeMorgan)
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hvw
    by_cases hlt : w < n
    · have hget : val w = x.getD w false := getD_evalCode_of_lt _ _ _ _ (by omega)
      exact hinp w hlt (hget ▸ hvw)
    · set j := w - n
      have hw_eq : w = n + j := by omega
      have hj : j < gates.length := by omega
      have hmem : (gates[j], n + j) ∈ gates.zipIdx n := by
        have hlt' : j < (gates.zipIdx n).length := by simpa only [List.length_zipIdx] using hj
        have hget : (gates.zipIdx n)[j] = (gates[j], n + j) := by simp
        exact hget ▸ List.getElem_mem hlt'
      have hcl_sat (cl : Clause ℕ) (hcl : cl ∈ gateClausesOf (n + j) gates[j]) :
          ∃ l ∈ cl, σ l.1 = l.2 := by
        have hmem_cnf : cl ∈ gateClauses n gates :=
          List.mem_flatMap.mpr ⟨(gates[j], n + j), hmem, hcl⟩
        exact (Clause.eval_eq_true_iff σ cl).mp ((CNF.eval_eq_true_iff σ _).mp hgates cl hmem_cnf)
      have hval := getD_evalCode Boolean.interpretation false x hcode
        (List.getElem?_eq_getElem hj)
      rw [hx] at hval
      have hgt : gates[j].1 ≠ .not := by
        have hmap : gates = c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) := by
          simp only [gates, Circuit.code_mapOp]
        have hm : gates[j] ∈ c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) :=
          hmap ▸ List.getElem_mem hj
        obtain ⟨⟨op, args⟩, -, hEq⟩ := List.mem_map.mp hm
        have hop := congrArg Prod.fst hEq
        dsimp only at hop
        rw [← hop]
        cases op <;> simp [Monotone.toDeMorgan]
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
        have ha_lt : a < n + j := by
          simpa only [Nat.add_zero] using hwires a (by simp)
        have hb_lt : b < n + j := by
          simpa only [Nat.add_zero] using hwires b (by simp)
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
        have ha_lt : a < n + j := by
          simpa only [Nat.add_zero] using hwires a (by simp)
        have hb_lt : b < n + j := by
          simpa only [Nat.add_zero] using hwires b (by simp)
        have hval_or : val (n + j) = (val a || val b) := by
          simpa only [val, Boolean.interpretation, Fin.val_zero, Fin.val_one,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some] using hval
        have heither : val a = true ∨ val b = true := by
          change val (n + j) = true at hvw
          simpa only [hval_or, Bool.or_eq_true] using hvw
        rcases heither with hva | hvb
        · have hσa : σ a = true := ih a (by omega) (by omega) hva
          obtain ⟨l, hl, hlσ⟩ := hcl_sat [(a, false), (n + j, true)]
            (by simp [gateClausesOf])
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact Bool.noConfusion (hσa.symm.trans hlσ)
          · exact hlσ
        · have hσb : σ b = true := ih b (by omega) (by omega) hvb
          obtain ⟨l, hl, hlσ⟩ := hcl_sat [(b, false), (n + j, true)]
            (by simp [gateClausesOf])
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact Bool.noConfusion (hσb.symm.trans hlσ)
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
      have hlt : i < (List.ofFn x.input).zipIdx.length := by
        simp only [List.length_zipIdx, List.length_ofFn]; exact hi
      have hmem : [(i, (List.ofFn x.input)[i]'(by simpa only [List.length_ofFn] using hi))] ∈
          inputClauses (List.ofFn x.input) := by
        have hi' : i < (List.ofFn x.input).length := by simpa only [List.length_ofFn] using hi
        refine List.mem_map.mpr ⟨((List.ofFn x.input)[i]'hi', i), ?_, rfl⟩
        have hget : ((List.ofFn x.input).zipIdx)[i] = ((List.ofFn x.input)[i]'hi', i) := by
          simp only [List.getElem_zipIdx, Nat.zero_add]
        exact hget ▸ List.getElem_mem hlt
      have hsat := (CNF.eval_eq_true_iff σ _).mp hinp _ hmem
      obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp hsat
      rw [List.mem_singleton.mp hl] at hlσ
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi)] at hbi
      exact hlσ.trans hbi
    have hσ_out : σ out = true :=
      eval_le_of_gateClauses_eval (List.length_ofFn (f := x.input)) hgates hinp' out
        (Wire.toNat_lt (x.circuit.outputs 0)) htrue
    have hdeny := (CNF.eval_eq_true_iff σ _).mp hout_cl [(out, false)] (List.mem_singleton_self _)
    obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp hdeny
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
      have hpair : (b, i) = ((List.ofFn x.input)[j], j) := by
        rw [← hget, List.getElem_zipIdx, Nat.zero_add]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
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
  | const b =>
    cases b <;> simp [gateClausesBits, gateClausesOf, Boolean.Op.toNat]
  | not =>
    simp [gateClausesBits, gateClausesOf, Boolean.Op.toNat, encCNF]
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
  have hid : ComputableInSpace (fun s : GateClauseState => s) encGateClauseState encGateClauseState
      (fun s => (encGateClauseState s).length) := budget_id (.refl _)
  have hquery : ComputableInSpace gateClauseQM.query encGateClauseState encNat
      (fun s => (encGateClauseState s).length) := encGateClauseState_pos_budget hid
  have hhalted : ComputableInSpace gateClauseQM.halted encGateClauseState encBool
      (fun s => (encGateClauseState s).length) :=
    budget_natEq (encGateClauseState_phase_budget hid) (budget_const 2)
  have hfinish : ComputableInSpace gateClauseQM.finish encGateClauseState encBits
      (fun s => (encGateClauseState s).length) := budget_const []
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
    have h0data := encGateClauseState_mk_budget hpos1 hwire1 hph (budget_const false) hbuf
    have h0tagT := encGateClauseState_mk_budget hpos1 hwire hph (budget_const true) hbuf
    have h0tagF := encGateClauseState_mk_budget hpos1 hwire (budget_const 1) hinData hbuf
    have h0some := budget_ite hinData h0data (budget_ite hbit h0tagT h0tagF)
    have h0none := encGateClauseState_mk_budget hpos hwire (budget_const 2) hinData hbuf
    have h0 := budget_ite hisSome h0some h0none
    have hsnoc := budget_comp_linear bitsSnoc_inSpace (budget_prod hbuf hbit)
    have h1data := encGateClauseState_mk_budget hpos1 hwire hph (budget_const false) hsnoc
    have h1tagT := encGateClauseState_mk_budget hpos1 hwire hph (budget_const true) hbuf
    have h1tagF := encGateClauseState_mk_budget hpos1 hwire1 hph hinData (budget_const [])
    have h1some := budget_ite hinData h1data (budget_ite hbit h1tagT h1tagF)
    have h1 := budget_ite hisSome h1some h0none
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
    have hc0 := encUnitClause_inSpace hwire (budget_const false)
    have hc1 := encUnitClause_inSpace hwire (budget_const true)
    have hc3 := encTernaryClause_inSpace hw0Dec (budget_const false) hw1Dec (budget_const false)
      hwire (budget_const true)
    have hc4a := encBinaryClause_inSpace hw0Dec (budget_const false) hwire (budget_const true)
    have hc4b := encBinaryClause_inSpace hw1Dec (budget_const false) hwire (budget_const true)
    have hc4 : ComputableInSpace
        (fun p : GateClauseState × Option Bool =>
          encCNF [[(ofBits (undelimit (dropDelimited p.1.gateBuf)), false), (p.1.wire, true)],
            [(ofBits (undelimit (dropDelimited (dropDelimited p.1.gateBuf))), false),
              (p.1.wire, true)]])
        (QueryMachine.encStateRead encGateClauseState) encBits
        (fun p => (QueryMachine.encStateRead encGateClauseState p).length) :=
      (hc4a.append hc4b fun _ => by simp only [encCNF, encList_cons, encList_nil,
        List.append_nil, encBits_apply]).weaken (.add (.refl _) (.refl _))
    have hgbits := budget_ite (budget_natEq hopDec (budget_const 0)) hc0
      (budget_ite (budget_natEq hopDec (budget_const 1)) hc1
        (budget_ite (budget_natEq hopDec (budget_const 3)) hc3
          (budget_ite (budget_natEq hopDec (budget_const 4)) hc4 (budget_const []))))
    have hcond := budget_ite (budget_natEq hph (budget_const 1))
      (budget_ite hisSome (budget_ite hbit (budget_const [])
        (budget_ite hinData (budget_const []) hgbits)) (budget_const []))
      (budget_const [])
    refine hcond.of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | (_ | _)⟩ <;> simp [gateClauseQM, gateClausesBits]
  exact ⟨hquery, hnext, hemit, hhalted, hfinish⟩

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
    simp only [encGateClauseInput, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
      length_encProd, encUnary_apply, List.length_replicate]
  have hs_le : cm.size ≤ (encGateClauseInput p).length := by
    have h1 := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) cm.code.1
    rw [Circuit.length_code_fst] at h1
    rw [← hc] at h1
    omega
  have hwire (w : Wire p.val.1 cm.size) : w.toNat < 2 * (encGateClauseInput p).length := by
    have := Wire.toNat_lt w; omega
  have hwire_len (w : Wire p.val.1 cm.size) :
      (encNat w.toNat).length ≤ Nat.log2 (encGateClauseInput p).length + 2 := by
    have hlog := length_encNat_le_log2 (hwire w).le
    have h2 := log2_two_mul_le (encGateClauseInput p).length
    omega
  have hargs : (encList encNat line.code.2).length ≤
      2 * (2 * (Nat.log2 (encGateClauseInput p).length + 2) + 1) := by
    have h := length_encList_le encNat line.code.2
      (b := Nat.log2 (encGateClauseInput p).length + 2) fun i hi => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
        exact hwire_len (line.wires k)
    have ha : line.code.2.length ≤ 2 := by
      rw [Line.length_code_snd]
      cases line.op <;> simp
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  exact ⟨by omega, Line.length_code_snd line⟩

private theorem computableInLogSpace_gateClauses :
    ComputableInLogSpace (fun p : GateClauseInput => gateClauses p.val.1 p.val.2)
      encGateClauseInput encCNF := by
  obtain ⟨hq, hn, he, hh, hf⟩ := gateClauseQM_parts_inSpace
  have hphase0 : ∀ (p : GateClauseInput),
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
    intro p w n
    have hw_eq : w = delimit (encUnary n) ++ encList encGate p.val.2 := rfl
    have hscan : ∀ j ≤ n,
        gateClauseQM.run w (2 * j) = ⟨2 * j, j, 0, false, []⟩ ∧
        (∀ hj : j < n, gateClauseQM.run w (2 * j + 1) = ⟨2 * j + 1, j, 0, true, []⟩) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨rfl, fun h0 => ?_⟩
        rw [QueryMachine.run_succ, QueryMachine.run_zero, QueryMachine.step]
        have hr0 : w[0]? = some true := by
          rw [hw_eq, List.getElem?_append_left (by simp [length_delimit])]
          simpa only [Nat.mul_zero] using
            getElem?_delimit_two_mul (w := encUnary n) (by simpa [encUnary_apply] using h0)
        simp [gateClauseQM, QueryMachine.read, hr0]
      | succ j ih =>
        obtain ⟨h2j, h2j1⟩ := ih (by omega)
        have h2j1' := h2j1 (by omega)
        have hstep : gateClauseQM.run w (2 * (j + 1)) = ⟨2 * (j + 1), j + 1, 0, false, []⟩ := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QueryMachine.run_succ, h2j1',
            QueryMachine.step]
          have hr1 : w[2 * j + 1]? = some true := by
            rw [hw_eq, List.getElem?_append_left (by simp [length_delimit]; omega)]
            have h := getElem?_delimit_two_mul_add_one (w := encUnary n)
              (by simpa [encUnary_apply] using (show j < n by omega))
            simpa [encUnary_apply, List.getElem?_replicate, show j < n by omega] using h
          simp [gateClauseQM, QueryMachine.read, hr1]
        refine ⟨hstep, fun hj1 => ?_⟩
        rw [QueryMachine.run_succ, hstep, QueryMachine.step]
        have hr2 : w[2 * (j + 1)]? = some true := by
          rw [hw_eq, List.getElem?_append_left (by simp [length_delimit]; omega)]
          exact getElem?_delimit_two_mul (by simpa [encUnary_apply] using hj1)
        simp [gateClauseQM, QueryMachine.read, hr2]
    have h2n := (hscan n le_rfl).1
    have h2n1 : gateClauseQM.run w (2 * n + 1) = ⟨2 * n + 1, n, 1, false, []⟩ := by
      rw [QueryMachine.run_succ, h2n, QueryMachine.step]
      have hr : w[2 * n]? = some false := by
        rw [hw_eq, List.getElem?_append_left (by simp [length_delimit])]
        simpa [encUnary_apply] using getElem?_delimit_two_mul_length (encUnary n)
      simp [gateClauseQM, QueryMachine.read, hr]
    have hlen_w : 2 * n + 1 ≤ w.length := by
      rw [hw_eq, List.length_append, length_delimit, encUnary_apply, List.length_replicate]; omega
    refine ⟨fun t ht => ?_, h2n1, ?_, fun t ht => ?_⟩
    · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
      · rw [(hscan j (by omega)).1]; rfl
      · rw [(hscan j (by omega)).2 (by omega)]; rfl
    · refine List.flatten_eq_nil_iff.mpr fun l hl => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht' : t < 2 * n + 1 := List.mem_range.mp ht
      rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
      · rw [(hscan j (by omega)).1]; rfl
      · rw [(hscan j (by omega)).2 (by omega)]; rfl
    · by_cases hlt : t ≤ 2 * n
      · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
        · rw [(hscan j (by omega)).1]
          exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
        · rw [(hscan j (by omega)).2 (by omega)]
          exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
      · have : t = 2 * n + 1 := by omega
        subst this; rw [h2n1]
        exact ⟨hlen_w, by dsimp only; omega, le_rfl, rfl⟩
  have hscan_gate : ∀ (p : GateClauseInput) (pre suf : List (Boolean.Op × List ℕ))
      (g : Boolean.Op × List ℕ), p.val.2 = pre ++ g :: suf →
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
    intro p pre suf g hsplit w pos0 wire0 L s0
    have hg_mem : g ∈ p.val.2 := by rw [hsplit]; simp
    obtain ⟨-, hg_arity⟩ := length_encGate_le_of_gateClauseInput p hg_mem
    have hw_eq : w = delimit (encUnary p.val.1) ++
        (encList encGate pre ++ delimit (encGate g) ++ encList encGate suf) := by
      change encProd encUnary (encList encGate) p.val = _
      rw [encProd_apply, hsplit, encList_append, encList_cons, List.append_assoc]
    have hlen_fr : (delimit (encUnary p.val.1)).length = 2 * p.val.1 + 1 := by
      simp only [length_delimit, encUnary_apply, List.length_replicate]
    have hread (k : ℕ) (hk : k < 2 * L + 1) : w[pos0 + k]? = (delimit (encGate g))[k]? := by
      rw [hw_eq, List.append_assoc,
        List.getElem?_append_right (by rw [hlen_fr]; dsimp only [pos0]; omega),
        show pos0 + k - (delimit (encUnary p.val.1)).length = (encList encGate pre).length + k by
          rw [hlen_fr]; dsimp only [pos0]; omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [length_delimit]; exact hk)]
    have hscan : ∀ j ≤ L,
        gateClauseQM.runFrom w s0 (2 * j) = ⟨pos0 + 2 * j, wire0, 1, false, (encGate g).take j⟩ ∧
        (∀ hj : j < L,
          gateClauseQM.runFrom w s0 (2 * j + 1) =
            ⟨pos0 + 2 * j + 1, wire0, 1, true, (encGate g).take j⟩) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨rfl, fun h0 => ?_⟩
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step]
        have hr0 : w[pos0]? = some true := by
          simpa only [Nat.add_zero] using (hread 0 (by omega)).trans (getElem?_delimit_two_mul h0)
        simp [gateClauseQM, QueryMachine.read, s0, hr0]
      | succ j ih =>
        obtain ⟨h2j, h2j1⟩ := ih (by omega)
        have h2j1' := h2j1 (by omega)
        have hstep : gateClauseQM.runFrom w s0 (2 * (j + 1)) =
            ⟨pos0 + 2 * (j + 1), wire0, 1, false, (encGate g).take (j + 1)⟩ := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QueryMachine.runFrom_succ, h2j1',
            QueryMachine.step]
          have hjL : j < (encGate g).length := by dsimp only [L] at hj; omega
          have hr1 : w[pos0 + 2 * j + 1]? = some (encGate g)[j] := by
            have h1 := (hread (2 * j + 1) (by omega)).trans (getElem?_delimit_two_mul_add_one hjL)
            rw [← Nat.add_assoc, List.getElem?_eq_getElem hjL] at h1
            exact h1
          have htake : (encGate g).take j ++ [(encGate g)[j]] = (encGate g).take (j + 1) :=
            (List.take_succ_eq_append_getElem hjL).symm
          simp only [gateClauseQM, QueryMachine.read, one_ne_zero, ↓reduceIte, hr1, htake]
          congr 1
        refine ⟨hstep, fun hj1 => ?_⟩
        rw [QueryMachine.runFrom_succ, hstep, QueryMachine.step]
        have hr2 : w[pos0 + 2 * (j + 1)]? = some true :=
          (hread (2 * (j + 1)) (by omega)).trans (getElem?_delimit_two_mul hj1)
        simp [gateClauseQM, QueryMachine.read, hr2]
    have h2L : gateClauseQM.runFrom w s0 (2 * L) = ⟨pos0 + 2 * L, wire0, 1, false, encGate g⟩ := by
      have h := (hscan L le_rfl).1
      rwa [List.take_length] at h
    have h2L1 : gateClauseQM.runFrom w s0 (2 * L + 1) =
        ⟨pos0 + 2 * L + 1, wire0 + 1, 1, false, []⟩ := by
      rw [QueryMachine.runFrom_succ, h2L, QueryMachine.step]
      have hrend : w[pos0 + 2 * L]? = some false :=
        (hread (2 * L) (by omega)).trans (getElem?_delimit_two_mul_length (encGate g))
      simp [gateClauseQM, QueryMachine.read, hrend]
    have hpos_end : pos0 + 2 * L + 1 ≤ w.length := by
      rw [hw_eq]; simp only [List.length_append, hlen_fr, length_delimit, pos0, L]; omega
    have hwire_end : wire0 + 1 ≤ w.length := by
      have hpre_le := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) pre
      rw [hw_eq]; simp only [List.length_append, hlen_fr, length_delimit, wire0]; omega
    refine ⟨fun t ht => ?_, h2L1, ?_, fun t ht => ?_⟩
    · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
      · rw [(hscan j (by omega)).1]; rfl
      · rw [(hscan j (by omega)).2 (by omega)]; rfl
    · rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, h2L]
      have hpre_nil : ((List.range (2 * L)).map fun t =>
          gateClauseQM.emit (gateClauseQM.runFrom w s0 t,
            gateClauseQM.read w (gateClauseQM.runFrom w s0 t))).flatten = [] := by
        refine List.flatten_eq_nil_iff.mpr fun l hl => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
        have ht' : t < 2 * L := List.mem_range.mp ht
        rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
        · rw [(hscan j (by omega)).1]
          have hr : w[pos0 + 2 * j]? = some true :=
            (hread (2 * j) (by omega)).trans (getElem?_delimit_two_mul (by omega))
          simp [gateClauseQM, QueryMachine.read, hr]
        · rw [(hscan j (by omega)).2 (by omega)]
          cases gateClauseQM.read w ⟨pos0 + 2 * j + 1, wire0, 1, true, (encGate g).take j⟩ with
          | none => simp [gateClauseQM]
          | some b => cases b <;> simp [gateClauseQM]
      rw [hpre_nil, List.nil_append]
      have hrend : w[pos0 + 2 * L]? = some false :=
        (hread (2 * L) (by omega)).trans (getElem?_delimit_two_mul_length (encGate g))
      simp only [gateClauseQM, QueryMachine.read, ↓reduceIte, hrend, Bool.false_eq_true]
      exact gateClausesBits_decode hg_arity
    · by_cases hlt : t ≤ 2 * L
      · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
        · rw [(hscan j (by omega)).1]
          exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, by simp [List.length_take]; omega⟩
        · rw [(hscan j (by omega)).2 (by omega)]
          exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, by simp [List.length_take]; omega⟩
      · have : t = 2 * L + 1 := by omega
        subst this; rw [h2L1]
        exact ⟨hpos_end, hwire_end, rfl, by simp⟩
  have hprefix : ∀ (p : GateClauseInput) (pre suf : List (Boolean.Op × List ℕ)),
      p.val.2 = pre ++ suf →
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
    intro p pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro suf _
      obtain ⟨hnh, hst, hem, hbd⟩ := hphase0 p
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
      intro suf hsplit
      have hsplit' : p.val.2 = pre ++ g :: suf := by
        simpa only [List.append_assoc, List.singleton_append] using hsplit
      obtain ⟨hpre_nh, hpre_st, hpre_em, hpre_bd⟩ := ih (g :: suf) hsplit'
      obtain ⟨hg_nh, hg_st, hg_em, hg_bd⟩ := hscan_gate p pre suf g hsplit'
      set w := encGateClauseInput p
      set T0 := 2 * p.val.1 + 1 + (encList encGate pre).length
      set L := (encGate g).length
      have hT_eq : 2 * p.val.1 + 1 + (encList encGate (pre ++ [g])).length = T0 + (2 * L + 1) := by
        simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
          length_delimit, T0, L]; omega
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
        · rw [show t = T0 + (t - T0) by omega, hrun_add]
          exact hg_nh (t - T0) (by omega)
      · rw [hT_eq, hrun_add, hg_st]
        simp only [List.length_append, List.length_singleton, Nat.add_assoc]
      · rw [hT_eq, List.range_add, List.map_append, List.flatten_append, hpre_em]
        have htail_em : ((List.range (2 * L + 1)).map fun k =>
            gateClauseQM.emit (gateClauseQM.run w (T0 + k),
              gateClauseQM.read w (gateClauseQM.run w (T0 + k)))).flatten =
            encCNF (gateClausesOf (p.val.1 + pre.length) g) := by
          rw [← hg_em]
          congr 1
          refine List.map_congr_left fun k _ => ?_
          rw [hrun_add]
        have hmap_shift :
            (List.map (fun t => gateClauseQM.emit
                (gateClauseQM.run w t, gateClauseQM.read w (gateClauseQM.run w t)))
              (List.map (fun k => T0 + k) (List.range (2 * L + 1)))).flatten =
            encCNF (gateClausesOf (p.val.1 + pre.length) g) := by
          rw [List.map_map]
          exact htail_em
        rw [hmap_shift]
        simp only [gateClauses, List.zipIdx_append, List.zipIdx_singleton, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, encCNF, encList_append]
      · rw [hT_eq] at ht
        by_cases hlt : t ≤ T0
        · exact hpre_bd t hlt
        · rw [show t = T0 + (t - T0) by omega, hrun_add]
          obtain ⟨h1, h2, h3, h4⟩ := hg_bd (t - T0) (by omega)
          exact ⟨h1, h2, h3.le, h4.trans hL_bd⟩
  let time (p : GateClauseInput) : ℕ := (encGateClauseInput p).length + 1
  have hlen_eq (p : GateClauseInput) :
      2 * p.val.1 + 1 + (encList encGate p.val.2).length = (encGateClauseInput p).length := by
    simp only [encGateClauseInput, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
      length_encProd, encUnary_apply, List.length_replicate]
  refine gateClauseQM.computableInLogSpace hq hn he hh hf time (fun p => ?_) (fun p t ht => ?_)
    (fun p => ?_) ⟨60, fun p t ht => ?_⟩
  · obtain ⟨-, hst, -, -⟩ := hprefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hst
    rw [show time p = (encGateClauseInput p).length + 1 from rfl, QueryMachine.run_succ, hst,
      QueryMachine.step]
    simp [gateClauseQM, QueryMachine.read]
  · obtain ⟨hnh, hst, -, -⟩ := hprefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hnh hst
    by_cases hlt : t < (encGateClauseInput p).length
    · exact hnh t hlt
    · have : t = (encGateClauseInput p).length := by dsimp only [time] at ht; omega
      subst this; rw [hst]; rfl
  · obtain ⟨hnh, hst, hem, -⟩ := hprefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hnh hst hem
    have hpre_all : ∀ t < time p, gateClauseQM.halted (gateClauseQM.run (encGateClauseInput p) t) =
        false := by
      intro t ht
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
  · obtain ⟨-, hst, -, hbd⟩ := hprefix p p.val.2 [] (by simp)
    rw [hlen_eq] at hst hbd
    set w := encGateClauseInput p
    have hst_len (s : GateClauseState) :
        (encGateClauseState s).length =
          2 * (encNat s.pos).length + 1 +
          (2 * (encNat s.wire).length + 1 +
          (2 * (encNat s.phase).length + 1 +
          (2 * 1 + 1 + s.gateBuf.length))) := by
      simp only [encGateClauseState_apply, encGateClauseStateFields, length_encProd, encBool_apply,
        List.length_singleton, encBits_apply]
    have hbd_of (s : GateClauseState) (h1 : s.pos ≤ w.length) (h2 : s.wire ≤ w.length)
        (h3 : s.phase ≤ 2) (h4 : s.gateBuf.length ≤ 19 + 4 * Nat.log2 w.length) :
        (encGateClauseState s).length ≤ 60 * (Nat.log2 w.length + 1) := by
      rw [hst_len]
      have e1 := length_encNat_le_log2 h1
      have e2 := length_encNat_le_log2 h2
      have e3 : (encNat s.phase).length ≤ 2 := (length_encNat_mono h3).trans (by decide)
      omega
    by_cases hlt : t ≤ w.length
    · obtain ⟨h1, h2, h3, h4⟩ := hbd t hlt
      exact hbd_of _ h1 h2 (by omega) h4
    · have : t = w.length + 1 := by
        dsimp only [time] at ht
        dsimp only [w] at hlt ⊢
        omega
      subst this
      rw [QueryMachine.run_succ, hst, QueryMachine.step]
      have hnone : w[w.length]? = none := List.getElem?_eq_none le_rfl
      simp only [gateClauseQM, QueryMachine.read, hnone, one_ne_zero, ↓reduceIte]
      have hw_le : p.val.1 + p.val.2.length ≤ w.length := by
        have := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) p.val.2
        have hl := hlen_eq p
        dsimp only [w] at hl ⊢; omega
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
  have hid : ComputableInSpace (fun s : InputClauseState => s) encInputClauseState
      encInputClauseState (fun s => (encInputClauseState s).length) := budget_id (.refl _)
  have hq : ComputableInSpace inputClauseQM.query encInputClauseState encNat
      (fun s => (encInputClauseState s).length) := encInputClauseState_idx_budget hid
  have hh : ComputableInSpace inputClauseQM.halted encInputClauseState encBool
      (fun s => (encInputClauseState s).length) := encInputClauseState_done_budget hid
  have hf : ComputableInSpace inputClauseQM.finish encInputClauseState encBits
      (fun s => (encInputClauseState s).length) := budget_const []
  have hp := fst encInputClauseState (encOption encBool)
  have hb := snd encInputClauseState (encOption encBool)
  have hidx := encInputClauseState_idx_budget hp
  have hisSome := budget_optionIsSome hb
  have hbit := budget_optionGetD false hb
  have hn : ComputableInSpace inputClauseQM.next (QueryMachine.encStateRead encInputClauseState)
      encInputClauseState (fun p => (QueryMachine.encStateRead encInputClauseState p).length) := by
    refine (budget_ite hisSome
      (encInputClauseState_mk_budget (budget_natSucc hidx) (budget_const false))
      (encInputClauseState_mk_budget hidx (budget_const true))).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩ <;> simp [inputClauseQM]
  have he : ComputableInSpace inputClauseQM.emit (QueryMachine.encStateRead encInputClauseState)
      encBits (fun p => (QueryMachine.encStateRead encInputClauseState p).length) := by
    refine (budget_ite hisSome (encUnitClause_inSpace hidx hbit) (budget_const [])).of_enc_eq
      fun p => ?_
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
  refine inputClauseQM.computableInLogSpace hq hn he hh hf (fun w => w.length + 1)
    (fun w => by
      simp only [encBits_apply]
      rw [QueryMachine.run_succ, hrun w w.length le_rfl, QueryMachine.step]
      simp [inputClauseQM, QueryMachine.read])
    (fun w t ht => by
      simp only [encBits_apply]
      rw [hrun w t (by omega)]; rfl)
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
        simp only [encInputClauseState_apply, encInputClauseStateFields, length_encProd,
          encBool_apply, List.length_singleton]
      by_cases hlt : t ≤ w.length
      · rw [hrun w t hlt, hst_len]
        have hlg := length_encNat_le_log2 hlt
        dsimp only
        omega
      · have : t = w.length + 1 := by omega
        subst this
        rw [QueryMachine.run_succ, hrun w w.length le_rfl, QueryMachine.step]
        simp only [inputClauseQM, QueryMachine.read, List.getElem?_eq_none le_rfl,
          Bool.false_eq_true, ↓reduceIte, hst_len]
        have hlg := length_encNat_le_log2 (le_refl w.length)
        omega⟩

/-- The gate-clause and output-denial prefix of `mcvToHornCNF` is computable in logarithmic
space from `encMonotoneCircuitValue`. -/
private theorem computableInLogSpace_mcvPrefix :
    ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        gateClauses x.arity (x.circuit.mapOp Monotone.toDeMorgan).code.1 ++
          [[((x.circuit.outputs 0).toNat, false)]])
      encMonotoneCircuitValue encCNF := by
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
  have houtCl : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => [[((x.circuit.outputs 0).toNat, false)]])
      encMonotoneCircuitValue encCNF :=
    ComputableInLogSpace.listSingleton.comp
      (ComputableInLogSpace.listSingleton.comp
        (ComputableInLogSpace.pair houtW (ComputableInLogSpace.const false)))
  exact ComputableInLogSpace.listAppend hgc houtCl

/-- **`mcvToHornCNF` is computable in deterministic logarithmic space** from
`encMonotoneCircuitValue` to `encCNF`. -/
theorem computableInLogSpace_mcvToHornCNF :
    ComputableInLogSpace mcvToHornCNF encMonotoneCircuitValue encCNF := by
  have hraw : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance =>
        ((x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code), List.ofFn x.input))
      encMonotoneCircuitValue (encProd (encProd encUnary encCode) encBits) :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hinBits : ComputableInLogSpace
      (fun x : MonotoneCircuitValueInstance => List.ofFn x.input)
      encMonotoneCircuitValue encBits :=
    (ComputableInLogSpace.snd (encProd encUnary encCode) encBits).comp hraw
  exact (ComputableInLogSpace.listAppend computableInLogSpace_mcvPrefix
    (computableInLogSpace_inputClauses.comp hinBits)).congr_fun fun x =>
      mcvToHornCNF_eq_parts x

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

/-- The bit-string image `encCNF '' HornSAT` lies in `P encBits`. -/
theorem image_mem_P : encCNF '' HornSAT ∈ P encBits := by
  let dec (w : List Bool) : Bool :=
    decide (encCNF (cnfDecoder.decode w) = w) && HornSAT.solve (cnfDecoder.decode w)
  refine ⟨dec, ?_, fun w => ?_⟩
  · have hreenc : ComputableInPolyTime (fun w : List Bool => encCNF (cnfDecoder.decode w))
        encBits encBits :=
      (ComputableInPolyTime.of_eq (f := fun φ : CNF ℕ => encCNF φ) (encIn := encCNF)
        (encOut := encBits) fun _ => rfl).comp cnfDecoder.computableInPolyTime
    have heq := hreenc.decide_eq' ComputableInPolyTime.id'
    have hsolve := computableInPolyTime_solve.comp cnfDecoder.computableInPolyTime
    exact ComputableInPolyTime.bool_and.comp (heq.prod hsolve)
  · simp only [dec, Bool.and_eq_true, decide_eq_true_eq, solve_eq_true_iff]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [cnfDecoder.decode_enc]
      exact ⟨rfl, hφ⟩
    · rintro ⟨heq, hφ⟩
      exact ⟨cnfDecoder.decode w, hφ, heq⟩

/-- The bit-string image `encCNF '' HornSAT` is `LogSpaceComplete` for `P` on `encBits`. -/
theorem image_logSpaceComplete : LogSpaceComplete @P encBits (encCNF '' HornSAT) := by
  refine ⟨image_mem_P, fun _ enc A hA => ?_⟩
  exact (logSpaceHard enc A hA).trans
    ⟨encCNF, ComputableInLogSpace.of_eq fun _ => rfl,
      fun φ => ⟨fun h => ⟨φ, h, rfl⟩, fun ⟨ψ, hψ, h⟩ => encCNF.injective h ▸ hψ⟩⟩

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

/-- The bit-string image `encCNF '' DualHornSAT` lies in `P encBits`. -/
theorem image_mem_P : encCNF '' DualHornSAT ∈ P encBits := by
  let dec (w : List Bool) : Bool :=
    decide (encCNF (cnfDecoder.decode w) = w) && DualHornSAT.solve (cnfDecoder.decode w)
  refine ⟨dec, ?_, fun w => ?_⟩
  · have hreenc : ComputableInPolyTime (fun w : List Bool => encCNF (cnfDecoder.decode w))
        encBits encBits :=
      (ComputableInPolyTime.of_eq (f := fun φ : CNF ℕ => encCNF φ) (encIn := encCNF)
        (encOut := encBits) fun _ => rfl).comp cnfDecoder.computableInPolyTime
    have heq := hreenc.decide_eq' ComputableInPolyTime.id'
    have hsolve := computableInPolyTime_solve.comp cnfDecoder.computableInPolyTime
    exact ComputableInPolyTime.bool_and.comp (heq.prod hsolve)
  · simp only [dec, Bool.and_eq_true, decide_eq_true_eq, solve_eq_true_iff]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      rw [cnfDecoder.decode_enc]
      exact ⟨rfl, hφ⟩
    · rintro ⟨heq, hφ⟩
      exact ⟨cnfDecoder.decode w, hφ, heq⟩

/-- The bit-string image `encCNF '' DualHornSAT` is `LogSpaceComplete` for `P` on `encBits`. -/
theorem image_logSpaceComplete : LogSpaceComplete @P encBits (encCNF '' DualHornSAT) := by
  refine ⟨image_mem_P, fun _ enc A hA => ?_⟩
  exact (logSpaceHard enc A hA).trans
    ⟨encCNF, ComputableInLogSpace.of_eq fun _ => rfl,
      fun φ => ⟨fun h => ⟨φ, h, rfl⟩, fun ⟨ψ, hψ, h⟩ => encCNF.injective h ▸ hψ⟩⟩

end DualHornSAT

/-! ### `PolyL` structural consequences and unconditional `P encCNF ≠ PolyL encCNF` -/

/-- No problem under any encoding is `LogSpaceComplete` for `PolyL`, since completeness collapses
`PolyL` into a fixed level `DSPACE (log₂ n ^ K)` contradicting the space hierarchy theorem. -/
private theorem not_logSpaceComplete_PolyL_any {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    ¬ LogSpaceComplete PolyL encB B := by
  intro hComp
  obtain ⟨K, hK1, hsub⟩ := exists_subset_DSPACE_log2_pow_of_logSpaceComplete hComp hComp.1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK1
  exact (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ k).2
    ((DSPACE_log2_pow_subset_PolyL (k + 2)).trans (hsub encBits))

/-- Transducer extracting bit `7` of every 11-bit block of a word. -/
private def extractBlockBitT : Transducer Bool (Fin 11) where
  q₀ := 0
  step q b :=
    let q' : Fin 11 := ⟨(q.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
    (q', if q.val = 7 then [b] else [])
  final _ := []
  length_step_le q b := by split_ifs <;> simp
  length_final_le _ := by decide

private theorem extractBlockBitT_run_unitZero (b : Bool) (rest : List Bool) :
    extractBlockBitT.run 0 (TwoSAT.clauseBits [(0, b)] ++ rest) =
      b :: extractBlockBitT.run 0 rest := by
  change extractBlockBitT.run 0
      ([true, true, true, false, true, true, true, b, true, false, false] ++ rest) = _
  simp only [List.cons_append, List.nil_append, Transducer.run_cons, extractBlockBitT]
  rfl

/-- Encode a raw bit-string `w` as `w.map (fun b => [(0, b)]) : CNF ℕ`. -/
private def bitsToUnitCNF (w : List Bool) : CNF ℕ :=
  w.map fun b => [(0, b)]

private def bitsToUnitCNFQM : QueryMachine HornSAT.InputClauseState where
  init := ⟨0, false⟩
  query s := s.idx
  next p :=
    match p.2 with
    | some _ => ⟨p.1.idx + 1, false⟩
    | none => ⟨p.1.idx, true⟩
  emit p :=
    match p.2 with
    | some b => encCNF [[(0, b)]]
    | none => []
  halted s := s.done
  finish _ := []

private theorem computableInLogSpace_bitsToUnitCNF :
    ComputableInLogSpace bitsToUnitCNF encBits encCNF := by
  open ComputableInSpace in
  have hid : ComputableInSpace (fun s : HornSAT.InputClauseState => s) HornSAT.encInputClauseState
      HornSAT.encInputClauseState (fun s => (HornSAT.encInputClauseState s).length) :=
    budget_id (.refl _)
  have hq : ComputableInSpace bitsToUnitCNFQM.query HornSAT.encInputClauseState encNat
      (fun s => (HornSAT.encInputClauseState s).length) :=
    HornSAT.encInputClauseState_idx_budget hid
  have hh : ComputableInSpace bitsToUnitCNFQM.halted HornSAT.encInputClauseState encBool
      (fun s => (HornSAT.encInputClauseState s).length) :=
    HornSAT.encInputClauseState_done_budget hid
  have hf : ComputableInSpace bitsToUnitCNFQM.finish HornSAT.encInputClauseState encBits
      (fun s => (HornSAT.encInputClauseState s).length) := budget_const []
  have hp := fst HornSAT.encInputClauseState (encOption encBool)
  have hb := snd HornSAT.encInputClauseState (encOption encBool)
  have hidx := HornSAT.encInputClauseState_idx_budget hp
  have hisSome := budget_optionIsSome hb
  have hbit := budget_optionGetD false hb
  have hn : ComputableInSpace bitsToUnitCNFQM.next
      (QueryMachine.encStateRead HornSAT.encInputClauseState)
      HornSAT.encInputClauseState
      (fun p => (QueryMachine.encStateRead HornSAT.encInputClauseState p).length) := by
    refine (budget_ite hisSome
      (HornSAT.encInputClauseState_mk_budget (budget_natSucc hidx) (budget_const false))
      (HornSAT.encInputClauseState_mk_budget hidx (budget_const true))).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩ <;> simp [bitsToUnitCNFQM]
  have he : ComputableInSpace bitsToUnitCNFQM.emit
      (QueryMachine.encStateRead HornSAT.encInputClauseState) encBits
      (fun p => (QueryMachine.encStateRead HornSAT.encInputClauseState p).length) := by
    refine (budget_ite hisSome (encUnitClause_inSpace (budget_const 0) hbit)
      (budget_const [])).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩ <;> simp [bitsToUnitCNFQM]
  have hrun : ∀ (w : List Bool) (j : ℕ), j ≤ w.length →
      bitsToUnitCNFQM.run w j = ⟨j, false⟩ := by
    intro w j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [QueryMachine.run_succ, ih (by omega), QueryMachine.step]
      have hj' : j < w.length := by omega
      simp [bitsToUnitCNFQM, QueryMachine.read, List.getElem?_eq_getElem hj']
  have hem : ∀ (w : List Bool) (j : ℕ), j ≤ w.length →
      ((List.range j).map fun t =>
        bitsToUnitCNFQM.emit (bitsToUnitCNFQM.run w t,
          bitsToUnitCNFQM.read w (bitsToUnitCNFQM.run w t))).flatten =
        encCNF (bitsToUnitCNF (w.take j)) := by
    intro w j hj
    induction j with
    | zero => simp [bitsToUnitCNF, encCNF]
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, ih (by omega), hrun w j (by omega)]
      have hlt : j < w.length := by omega
      simp only [bitsToUnitCNFQM, QueryMachine.read, List.getElem?_eq_getElem hlt]
      rw [List.take_succ_eq_append_getElem hlt]
      simp only [bitsToUnitCNF, List.map_append, List.map_singleton, encCNF, encList_append]
  refine bitsToUnitCNFQM.computableInLogSpace hq hn he hh hf (fun w => w.length + 1)
    (fun w => by
      simp only [encBits_apply]
      rw [QueryMachine.run_succ, hrun w w.length le_rfl, QueryMachine.step]
      simp [bitsToUnitCNFQM, QueryMachine.read])
    (fun w t ht => by
      simp only [encBits_apply]
      rw [hrun w t (by omega)]; rfl)
    (fun w => by
      simp only [encBits_apply]
      rw [QueryMachine.output_eq_of_not_halted _ _ (fun t ht => by rw [hrun w t (by omega)]; rfl)]
      simp only [bitsToUnitCNFQM, List.append_nil, List.range_succ, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton]
      change _ = ((List.range w.length).map fun t =>
        bitsToUnitCNFQM.emit (bitsToUnitCNFQM.run w t,
          bitsToUnitCNFQM.read w (bitsToUnitCNFQM.run w t))).flatten ++
        bitsToUnitCNFQM.emit (bitsToUnitCNFQM.run w w.length,
          bitsToUnitCNFQM.read w (bitsToUnitCNFQM.run w w.length))
      rw [hem w w.length le_rfl, List.take_length, hrun w w.length le_rfl]
      simp [bitsToUnitCNFQM, QueryMachine.read])
    ⟨4, fun w t ht => by
      simp only [encBits_apply]
      have hst_len (s : HornSAT.InputClauseState) :
          (HornSAT.encInputClauseState s).length = 2 * (encNat s.idx).length + 2 := by
        simp only [HornSAT.encInputClauseState_apply, HornSAT.encInputClauseStateFields,
          length_encProd, encBool_apply, List.length_singleton]
      by_cases hlt : t ≤ w.length
      · rw [hrun w t hlt, hst_len]
        have hlg := length_encNat_le_log2 hlt
        dsimp only
        omega
      · have : t = w.length + 1 := by omega
        subst this
        rw [QueryMachine.run_succ, hrun w w.length le_rfl, QueryMachine.step]
        simp only [bitsToUnitCNFQM, QueryMachine.read, List.getElem?_eq_none le_rfl,
          Bool.false_eq_true, ↓reduceIte, hst_len]
        have hlg := length_encNat_le_log2 (le_refl w.length)
        omega⟩

/-- **Unconditional separation `P encCNF ≠ PolyL encCNF`**: if `P encCNF = PolyL encCNF`, then
`HornSAT ∈ PolyL encCNF` collapses `P` into a single `DSPACE (log₂ n ^ K)` level, contradicting
the space hierarchy theorem transported along the logspace retract `bitsToUnitCNF`. -/
theorem P_ne_PolyL_encCNF : P encCNF ≠ PolyL encCNF := by
  intro hEq
  have hHornPoly : HornSAT ∈ PolyL encCNF := hEq ▸ HornSAT.mem_P
  obtain ⟨K, hK1, hsub⟩ :=
    exists_subset_DSPACE_log2_pow_of_logSpaceComplete HornSAT.logSpaceComplete hHornPoly
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK1
  have hcontra :
      DSPACE encBits (fun n => Nat.log2 n ^ (k + 2)) ⊆
        DSPACE encBits (fun n => Nat.log2 n ^ (k + 1)) := by
    intro A hA
    let g : CNF ℕ → List Bool := fun φ => extractBlockBitT.run 0 (encCNF φ)
    have hg : ComputableInLogSpace g encCNF encBits :=
      extractBlockBitT.computableInLogSpace fun _ => rfl
    have hgf (w : List Bool) : g (bitsToUnitCNF w) = w := by
      change extractBlockBitT.run 0 (encCNF (bitsToUnitCNF w)) = w
      rw [TwoSAT.encCNF_eq_flatMap]
      induction w with
      | nil => rfl
      | cons b w ih =>
        simp only [bitsToUnitCNF, List.map_cons, List.flatMap_cons,
          extractBlockBitT_run_unitZero] at ih ⊢
        rw [ih]
    have hred1 : LogSpaceReducible encCNF encBits (g ⁻¹' A) A :=
      ⟨g, hg, fun _ => Iff.rfl⟩
    have hred2 : LogSpaceReducible encBits encCNF A (g ⁻¹' A) :=
      ⟨bitsToUnitCNF, computableInLogSpace_bitsToUnitCNF, fun w => by
        simp only [Set.mem_preimage, hgf]⟩
    have hgA_poly : g ⁻¹' A ∈ PolyL encCNF :=
      DSPACE_log2_pow_subset_PolyL (k + 2) (hred1.mem_DSPACE_log2_pow (by omega) hA)
    have hgA_K : g ⁻¹' A ∈ DSPACE encCNF (fun n => Nat.log2 n ^ (k + 1)) :=
      hsub encCNF (hEq.symm ▸ hgA_poly)
    exact hred2.mem_DSPACE_log2_pow (by omega) hgA_K
  exact (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ k).2 hcontra

namespace HornSAT

/-- Unconditionally, `HornSAT` is not `LogSpaceComplete` for `PolyL`. -/
theorem not_logSpaceComplete_PolyL : ¬ LogSpaceComplete PolyL encCNF HornSAT :=
  not_logSpaceComplete_PolyL_any

/-- `HornSAT ∈ PolyL` collapses `P` uniformly into a single `DSPACE (log₂ n ^ K)` level. -/
theorem exists_P_subset_DSPACE_log2_pow_of_mem_PolyL (h : HornSAT ∈ PolyL encCNF) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {β : Type} (encB : β ↪ List Bool), P encB ⊆ DSPACE encB (fun n => Nat.log2 n ^ K) :=
  exists_subset_DSPACE_log2_pow_of_logSpaceComplete logSpaceComplete h

/-- **`HornSAT ∈ PolyL ↔ ∀ enc, P enc ⊆ PolyL enc`**: membership of `HornSAT` in `PolyL` is
equivalent to containment of all of `P` in `PolyL`. -/
theorem mem_PolyL_iff_forall_P_subset_PolyL :
    HornSAT ∈ PolyL encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), P encB ⊆ PolyL encB :=
  ⟨fun h _ encB A hA => (logSpaceHard encB A hA).mem_PolyL h, fun h => h encCNF mem_P⟩

/-- **`HornSAT ∈ PolyL ↔ P encBits ⊂ PolyL encBits`**: because `P encBits ≠ PolyL encBits` holds
unconditionally (`P_ne_PolyL`), `HornSAT ∈ PolyL` is equivalent to the strict inclusion
`P ⊂ PolyL`. -/
theorem mem_PolyL_iff_P_ssubset_PolyL :
    HornSAT ∈ PolyL encCNF ↔ P encBits ⊂ PolyL encBits := by
  constructor
  · intro h
    exact (Set.ssubset_iff_subset_ne.mpr
      ⟨mem_PolyL_iff_forall_P_subset_PolyL.mp h encBits, P_ne_PolyL⟩)
  · intro h
    have hImg : encCNF '' HornSAT ∈ PolyL encBits := h.subset image_mem_P
    have hred : LogSpaceReducible encCNF encBits HornSAT (encCNF '' HornSAT) :=
      ⟨encCNF, ComputableInLogSpace.of_eq fun _ => rfl,
        fun φ => ⟨fun hφ => ⟨φ, hφ, rfl⟩, fun ⟨ψ, hψ, heq⟩ => encCNF.injective heq ▸ hψ⟩⟩
    exact hred.mem_PolyL hImg

/-- If `HornSAT ∈ PolyL`, then `EXP = PSPACE` by exponential padding
(`EXP_eq_PSPACE_of_P_subset_PolyL`). -/
theorem EXP_eq_PSPACE_of_mem_PolyL (h : HornSAT ∈ PolyL encCNF) :
    EXP encBits = PSPACE encBits :=
  EXP_eq_PSPACE_of_P_subset_PolyL (mem_PolyL_iff_forall_P_subset_PolyL.mp h encBits)

end HornSAT

namespace DualHornSAT

/-- Unconditionally, `DualHornSAT` is not `LogSpaceComplete` for `PolyL`. -/
theorem not_logSpaceComplete_PolyL : ¬ LogSpaceComplete PolyL encCNF DualHornSAT :=
  not_logSpaceComplete_PolyL_any

/-- `DualHornSAT ∈ PolyL` collapses `P` uniformly into a single `DSPACE (log₂ n ^ K)` level. -/
theorem exists_P_subset_DSPACE_log2_pow_of_mem_PolyL (h : DualHornSAT ∈ PolyL encCNF) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {β : Type} (encB : β ↪ List Bool), P encB ⊆ DSPACE encB (fun n => Nat.log2 n ^ K) :=
  exists_subset_DSPACE_log2_pow_of_logSpaceComplete logSpaceComplete h

/-- **`DualHornSAT ∈ PolyL ↔ ∀ enc, P enc ⊆ PolyL enc`**. -/
theorem mem_PolyL_iff_forall_P_subset_PolyL :
    DualHornSAT ∈ PolyL encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), P encB ⊆ PolyL encB :=
  ⟨fun h _ encB A hA => (logSpaceHard encB A hA).mem_PolyL h, fun h => h encCNF mem_P⟩

/-- **`DualHornSAT ∈ PolyL ↔ P encBits ⊂ PolyL encBits`**. -/
theorem mem_PolyL_iff_P_ssubset_PolyL :
    DualHornSAT ∈ PolyL encCNF ↔ P encBits ⊂ PolyL encBits :=
  ⟨fun h => Set.ssubset_iff_subset_ne.mpr
      ⟨mem_PolyL_iff_forall_P_subset_PolyL.mp h encBits, P_ne_PolyL⟩,
    fun h => (logSpaceReducible_hornSAT.mem_PolyL
      (HornSAT.mem_PolyL_iff_P_ssubset_PolyL.mpr h))⟩

/-- If `DualHornSAT ∈ PolyL`, then `EXP = PSPACE`. -/
theorem EXP_eq_PSPACE_of_mem_PolyL (h : DualHornSAT ∈ PolyL encCNF) :
    EXP encBits = PSPACE encBits :=
  EXP_eq_PSPACE_of_P_subset_PolyL (mem_PolyL_iff_forall_P_subset_PolyL.mp h encBits)

end DualHornSAT

/-! ### Companion `TwoSAT ∈ L ↔ NL = L` equivalence -/

/-- **`TwoSAT ∈ L ↔ NL = L`** across all types and encodings
[Papadimitriou, Theorem 16.3][Papadimitriou94]. -/
theorem TwoSAT.mem_L_iff_forall_NL_eq_L :
    TwoSAT ∈ @L _ encCNF ↔ ∀ {β : Type} (encB : β ↪ List Bool), NL encB = @L _ encB :=
  TwoSAT.logSpaceComplete.mem_L_iff fun _ => L_subset_NL

/-! ### `encMonotoneCircuitValue '' MonotoneCircuitValue ∈ P encBits` -/

namespace MonotoneCircuitValue

private abbrev encMCVRaw :
    (ℕ × (List (Op × List ℕ) × List ℕ)) × List Bool ↪ List Bool :=
  encProd (encProd encUnary encCode) encBits

private def pdecMCVRaw : PartialDecoder encMCVRaw :=
  PartialDecoder.pair
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.unary) Boolean.partialDecoderCode)
    (PartialDecoder.ofDecoder Decoder.bits)

private def isValidMonotoneCodeBool (n : ℕ) (code : List (Op × List ℕ) × List ℕ) : Bool :=
  (code.1.zipIdx.all fun gi =>
    decide (gi.1.1 ≠ .not) &&
    decide (gi.1.2.length = signature.Arity gi.1.1) &&
    gi.1.2.all fun w => decide (w < n + gi.2)) &&
  decide (code.2.length = 1) &&
  code.2.all fun o => decide (o < n + code.1.length)

private def ofDeMorganOp : Op → Monotone.Op
  | .const b => .const b
  | .and => .and
  | .or => .or
  | .not => .const false

private theorem toDeMorgan_ofDeMorganOp {op : Op} (h : op ≠ .not) :
    Monotone.toDeMorgan (ofDeMorganOp op) = op := by
  cases op with
  | const b => rfl
  | not => exact absurd rfl h
  | and => rfl
  | or => rfl

private theorem isValidMonotoneCodeBool_eq_true_iff (n : ℕ)
    (code : List (Op × List ℕ) × List ℕ) :
    isValidMonotoneCodeBool n code = true ↔
      ∃ c : Circuit Monotone.signature n 1, (c.mapOp Monotone.toDeMorgan).code = code := by
  unfold isValidMonotoneCodeBool
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hgates, houtLen⟩, houtBnd⟩
    let mgates : List (Monotone.Op × List ℕ) := code.1.map fun g => (ofDeMorganOp g.1, g.2)
    have hmap_back : mgates.map (fun g => (Monotone.toDeMorgan g.1, g.2)) = code.1 := by
      refine List.ext_getElem (by simp [mgates]) fun j hj1 hj2 => ?_
      have hmem : (code.1[j], j) ∈ code.1.zipIdx := by
        have hlt : j < code.1.zipIdx.length := by simpa only [List.length_zipIdx] using hj2
        have hget : code.1.zipIdx[j] = (code.1[j], j) := by simp
        exact hget ▸ List.getElem_mem hlt
      simp only [mgates, List.getElem_map]
      exact Prod.ext (toDeMorgan_ofDeMorganOp (hgates _ hmem).1.1) rfl
    have hdm : Program.IsCodeFrom signature n 0 code.1 := by
      refine Program.isCodeFrom_of_getElem fun j hj => ?_
      have hmem : (code.1[j], j) ∈ code.1.zipIdx := by
        have hlt : j < code.1.zipIdx.length := by simpa only [List.length_zipIdx] using hj
        have hget : code.1.zipIdx[j] = (code.1[j], j) := by simp
        exact hget ▸ List.getElem_mem hlt
      have h := hgates _ hmem
      exact ⟨h.1.2, by simpa only [Nat.add_zero] using h.2⟩
    have hm : Program.IsCodeFrom Monotone.signature n 0 mgates :=
      (Program.isCodeFrom_map_iff (φ := Monotone.toDeMorgan)).mp (hmap_back.symm ▸ hdm)
    have hsome :
        (Circuit.ofCode n 1 (mgates, code.2) : Option (Circuit Monotone.signature n 1)).isSome := by
      rw [Circuit.isSome_ofCode_iff]
      refine ⟨hm, houtLen, fun o ho => ?_⟩
      simpa only [mgates, List.length_map] using houtBnd o ho
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨c, ?_⟩
    rw [Circuit.code_mapOp, Circuit.code_of_ofCode_eq_some hc]
    exact Prod.ext hmap_back rfl
  · rintro ⟨c, rfl⟩
    have hdm : Program.IsCodeFrom signature n 0 (c.mapOp Monotone.toDeMorgan).code.1 :=
      (c.mapOp Monotone.toDeMorgan).isCodeFrom_code
    refine ⟨⟨fun gi hgi => ?_, by simp [Circuit.code]⟩, fun o ho => ?_⟩
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hgi
      have hj' : j < (c.mapOp Monotone.toDeMorgan).code.1.length := by
        simpa only [List.length_zipIdx] using hj
      have hgi_eq : gi = ((c.mapOp Monotone.toDeMorgan).code.1[j], j) := by
        rw [← hget, List.getElem_zipIdx, Nat.zero_add]
      rw [hgi_eq]
      have hne : (c.mapOp Monotone.toDeMorgan).code.1[j].1 ≠ .not := by
        have hm : (c.mapOp Monotone.toDeMorgan).code.1[j] ∈
            c.code.1.map fun g => (Monotone.toDeMorgan g.1, g.2) := by
          simpa only [Circuit.code_mapOp] using List.getElem_mem hj'
        obtain ⟨⟨op, args⟩, -, hEq⟩ := List.mem_map.mp hm
        have hop := congrArg Prod.fst hEq
        dsimp only at hop
        rw [← hop]
        cases op <;> simp [Monotone.toDeMorgan]
      obtain ⟨h1, h2⟩ := hdm.getElem j hj'
      exact ⟨⟨hne, h1⟩, by simpa only [Nat.add_zero] using h2⟩
    · simp only [Circuit.code, List.mem_ofFn] at ho
      obtain ⟨k, rfl⟩ := ho
      rw [Circuit.length_code_fst]
      exact ((c.mapOp Monotone.toDeMorgan).outputs k).toNat_lt

private theorem computableInPolyTime_isValidMonotoneCodeBool :
    ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => isValidMonotoneCodeBool p.1 p.2)
      (encProd encUnary encCode) encBool := by
  have hArity : ComputableInPolyTime (fun op : Op => signature.Arity op) encOp encUnary :=
    ComputableInPolyTime.of_finite _
  have hNeNot : ComputableInPolyTime (fun op : Op => decide (op ≠ .not)) encOp encBool :=
    ComputableInPolyTime.of_finite _
  have hGateCheck :
      ComputableInPolyTime
        (fun q : ℕ × ((Op × List ℕ) × ℕ) =>
          decide (q.2.1.1 ≠ .not) &&
          decide (q.2.1.2.length = signature.Arity q.2.1.1) &&
          q.2.1.2.all fun w => decide (w < q.1 + q.2.2))
        (encProd encUnary (encProd encGate encUnary)) encBool := by
    have hnot : ComputableInPolyTime
        (fun q : ℕ × ((Op × List ℕ) × ℕ) => decide (q.2.1.1 ≠ .not))
        (encProd encUnary (encProd encGate encUnary)) encBool :=
      hNeNot.comp (by fun_prop)
    have hlenEq : ComputableInPolyTime
        (fun q : ℕ × ((Op × List ℕ) × ℕ) => decide (q.2.1.2.length = signature.Arity q.2.1.1))
        (encProd encUnary (encProd encGate encUnary)) encBool := by
      have hl : ComputableInPolyTime
          (fun q : ℕ × ((Op × List ℕ) × ℕ) => q.2.1.2.length)
          (encProd encUnary (encProd encGate encUnary)) encUnary := by fun_prop
      have hr : ComputableInPolyTime
          (fun q : ℕ × ((Op × List ℕ) × ℕ) => signature.Arity q.2.1.1)
          (encProd encUnary (encProd encGate encUnary)) encUnary :=
        hArity.comp (by fun_prop)
      exact hl.decide_eq' hr
    have hWires : ComputableInPolyTime
        (fun q : ℕ × ((Op × List ℕ) × ℕ) => q.2.1.2.all fun w => decide (w < q.1 + q.2.2))
        (encProd encUnary (encProd encGate encUnary)) encBool := by
      have hbound : ComputableInPolyTime
          (fun q : ℕ × ((Op × List ℕ) × ℕ) => q.1 + q.2.2)
          (encProd encUnary (encProd encGate encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hlist : ComputableInPolyTime
          (fun q : ℕ × ((Op × List ℕ) × ℕ) => q.2.1.2)
          (encProd encUnary (encProd encGate encUnary)) (encList encNat) := by fun_prop
      have htest : ComputableInPolyTime
          (fun r : ℕ × ℕ => decide (r.2 < r.1)) (encProd encNat encNat) encBool :=
        ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.allWith htest hbound hlist
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hnot.prod hlenEq)).prod hWires)
  have hGatesAll :
      ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
          p.2.1.zipIdx.all fun gi =>
            decide (gi.1.1 ≠ .not) &&
            decide (gi.1.2.length = signature.Arity gi.1.1) &&
            gi.1.2.all fun w => decide (w < p.1 + gi.2))
        (encProd encUnary encCode) encBool :=
    ComputableInPolyTime.allWith hGateCheck (by fun_prop)
      ((ComputableInPolyTime.zipIdx encGate).comp (by fun_prop))
  have hOutLen : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => decide (p.2.2.length = 1))
      (encProd encUnary encCode) encBool :=
    (show ComputableInPolyTime (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.2.2.length)
      (encProd encUnary encCode) encUnary by fun_prop).decide_eq'
      (ComputableInPolyTime.const 1)
  have hOutBnd : ComputableInPolyTime
      (fun p : ℕ × (List (Op × List ℕ) × List ℕ) =>
        p.2.2.all fun o => decide (o < p.1 + p.2.1.length))
      (encProd encUnary encCode) encBool := by
    have hbound : ComputableInPolyTime
        (fun p : ℕ × (List (Op × List ℕ) × List ℕ) => p.1 + p.2.1.length)
        (encProd encUnary encCode) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have htest : ComputableInPolyTime
        (fun r : ℕ × ℕ => decide (r.2 < r.1)) (encProd encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.allWith htest hbound (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hGatesAll.prod hOutLen)).prod hOutBnd)

/-- The bit-string image `encMonotoneCircuitValue '' MonotoneCircuitValue` lies in `P encBits`. -/
theorem image_mem_P : encMonotoneCircuitValue '' MonotoneCircuitValue ∈ P encBits := by
  let evalMCVBits (w : List Bool) : Bool :=
    (pdecMCVRaw.decode w).elim false fun r =>
      decide (r.2.length = r.1.1) &&
      isValidMonotoneCodeBool r.1.1 r.1.2 &&
      evalOutput r.2 r.1.2.1 (r.1.2.2.headD 0)
  refine ⟨evalMCVBits, ?_, fun w => ?_⟩
  · have hbody : ComputableInPolyTime
        (fun q : List Bool × ((ℕ × (List (Op × List ℕ) × List ℕ)) × List Bool) =>
          decide (q.2.2.length = q.2.1.1) &&
          isValidMonotoneCodeBool q.2.1.1 q.2.1.2 &&
          evalOutput q.2.2 q.2.1.2.1 (q.2.1.2.2.headD 0))
        (encProd encBits encMCVRaw) encBool := by
      have hlen : ComputableInPolyTime
          (fun q : List Bool × ((ℕ × (List (Op × List ℕ) × List ℕ)) × List Bool) =>
            decide (q.2.2.length = q.2.1.1))
          (encProd encBits encMCVRaw) encBool :=
        (show ComputableInPolyTime
          (fun q : List Bool × ((ℕ × (List (Op × List ℕ) × List ℕ)) × List Bool) => q.2.2.length)
          (encProd encBits encMCVRaw) encUnary by fun_prop).decide_eq' (by fun_prop)
      have hval : ComputableInPolyTime
          (fun q : List Bool × ((ℕ × (List (Op × List ℕ) × List ℕ)) × List Bool) =>
            isValidMonotoneCodeBool q.2.1.1 q.2.1.2)
          (encProd encBits encMCVRaw) encBool :=
        computableInPolyTime_isValidMonotoneCodeBool.comp (by fun_prop)
      have heval : ComputableInPolyTime
          (fun q : List Bool × ((ℕ × (List (Op × List ℕ) × List ℕ)) × List Bool) =>
            evalOutput q.2.2 q.2.1.2.1 (q.2.1.2.2.headD 0))
          (encProd encBits encMCVRaw) encBool := by fun_prop
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hlen.prod hval)).prod heval)
    exact pdecMCVRaw.computable.optionElimWithInput (ComputableInPolyTime.const false) hbody
  · dsimp only [evalMCVBits]
    cases hdec : pdecMCVRaw.decode w with
    | none =>
      simp only [Option.elim_none, Bool.false_eq_true, iff_false, Set.mem_image, not_exists,
        not_and]
      intro x _ hx
      exact (pdecMCVRaw.decode_eq_none_iff w).mp hdec
        ⟨((x.arity, (x.circuit.mapOp Monotone.toDeMorgan).code), List.ofFn x.input), hx⟩
    | some r =>
      obtain ⟨⟨n, code⟩, bits⟩ := r
      have henc : encMCVRaw ((n, code), bits) = w := (pdecMCVRaw.decode_eq_some_iff w _).mp hdec
      simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq,
        isValidMonotoneCodeBool_eq_true_iff]
      constructor
      · rintro ⟨x, hmem, hx⟩
        rw [encMonotoneCircuitValue_apply, encCircuitValue_apply] at hx
        have heq := encMCVRaw.injective (henc.trans hx.symm)
        obtain ⟨hnc, hbits⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnc
        subst hbits
        refine ⟨⟨by simp, ⟨x.circuit, rfl⟩⟩, ?_⟩
        rw [MonotoneCircuitValue.mem_iff_toDeMorgan_mem, mem_CircuitValue] at hmem
        simpa only [toDeMorgan, Circuit.eval_eq_evalOutput, Circuit.code, List.ofFn_succ,
          List.ofFn_zero, List.headD_cons] using hmem
      · rintro ⟨⟨hlen, ⟨c, hcode⟩⟩, heval⟩
        let inp : BitString n := fun i => bits[i.val]'(by omega)
        have hx : List.ofFn inp = bits := by
          refine List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [inp]
        refine ⟨⟨n, c, inp⟩, ?_, ?_⟩
        · rw [MonotoneCircuitValue.mem_iff_toDeMorgan_mem, mem_CircuitValue]
          simp only [toDeMorgan]
          rw [Circuit.eval_eq_evalOutput, hx]
          change evalOutput bits (c.mapOp Monotone.toDeMorgan).code.1
            ((c.mapOp Monotone.toDeMorgan).code.2.headD 0) = true
          rw [hcode]
          exact heval
        · rw [encMonotoneCircuitValue_apply, encCircuitValue_apply]
          simp only [toDeMorgan, hcode, hx]
          exact henc

end MonotoneCircuitValue

/-! ### Unified logspace-uniform literal-projection hardwiring for `LUniformNC` -/

section LitSubNC

/-- Prologue program on `n` inputs consisting of `const false` (wire `n`), `const true`
(wire `n + 1`), and `not j` (wire `n + 2 + j`) for `j = 0, ..., k - 1`. -/
private def notPrologue (n : ℕ) : (k : ℕ) → k ≤ n → Program signature n (2 + k)
  | 0, _ =>
    (Program.empty.gate ⟨Op.const false, Fin.elim0⟩).gate ⟨Op.const true, Fin.elim0⟩
  | k + 1, hk =>
    (notPrologue n k (by omega)).gate ⟨Op.not, fun _ => Wire.input ⟨k, hk⟩⟩

private theorem code_notPrologue (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n),
    (notPrologue n k hk).code =
      [(Op.const false, []), (Op.const true, [])] ++
        (List.range k).map fun j => (Op.not, [j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [notPrologue, Program.code_gate, code_notPrologue n k (by omega), List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]
    rfl

private theorem wireDepths_notPrologue_le_one (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n)
    (w : Wire n (2 + k)), (notPrologue n k hk).wireDepths w ≤ 1
  | 0, _, w => by
    cases w with
    | input i => simp [Program.wireDepths]
    | gate g =>
      rw [Program.wireDepths, Wire.elim_gate, Program.depths_eq_depth_lines]
      fin_cases g <;>
        exact (Line.depth_le_add_one_iff _ _).mpr fun a => a.elim0
  | k + 1, hk, w => by
    cases w with
    | input i => simp [Program.wireDepths]
    | gate g =>
      refine Fin.lastCases ?_ (fun g' => ?_) g
      · change ((notPrologue n k (by omega)).gate ⟨Op.not, fun _ => Wire.input ⟨k, hk⟩⟩).depths
          (Fin.last (2 + k)) ≤ 1
        rw [Program.depths_gate_last]
        exact (Line.depth_le_add_one_iff _ _).mpr fun _ => by simp [Program.wireDepths]
      · rw [notPrologue, Program.wireDepths, Wire.elim_gate, Program.depths_gate_castSucc]
        exact wireDepths_notPrologue_le_one n k (by omega) (.gate g')

private theorem trace_notPrologue_const0 (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n) (x : BitString n),
    (notPrologue n k hk).trace interpretation x (.gate ⟨0, by omega⟩) = false
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    have h := trace_notPrologue_const0 n k (by omega) x
    change (notPrologue n (k + 1) hk).eval interpretation x
      (Fin.castSucc (⟨0, by omega⟩ : Fin (2 + k))) = false
    rw [notPrologue, Program.eval_gate_castSucc]
    exact h

private theorem trace_notPrologue_const1 (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n) (x : BitString n),
    (notPrologue n k hk).trace interpretation x (.gate ⟨1, by omega⟩) = true
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    have h := trace_notPrologue_const1 n k (by omega) x
    change (notPrologue n (k + 1) hk).eval interpretation x
      (Fin.castSucc (⟨1, by omega⟩ : Fin (2 + k))) = true
    rw [notPrologue, Program.eval_gate_castSucc]
    exact h

private theorem trace_notPrologue_not (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n) (x : BitString n)
    (j : ℕ) (hj : j < k),
    (notPrologue n k hk).trace interpretation x (.gate ⟨2 + j, by omega⟩) = !(x ⟨j, by omega⟩)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, x, j, hj => by
    by_cases hjk : j < k
    · have h := trace_notPrologue_not n k (by omega) x j hjk
      change (notPrologue n (k + 1) hk).eval interpretation x
        (Fin.castSucc (⟨2 + j, by omega⟩ : Fin (2 + k))) = _
      rw [notPrologue, Program.eval_gate_castSucc]
      exact h
    · have hjeq : j = k := by omega
      subst hjeq
      change (notPrologue n (j + 1) hk).eval interpretation x (Fin.last (2 + j)) = !(x ⟨j, hk⟩)
      simp [notPrologue, Program.eval_gate_last, Line.eval, interpretation]

/-- Evaluate a literal projection `ρ : Fin N → (Fin n × Bool) ⊕ Bool` on `x : BitString n`. -/
private def litSubEval {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool) (x : BitString n) :
    BitString N :=
  fun i =>
    match ρ i with
    | .inl (j, true) => x j
    | .inl (j, false) => !(x j)
    | .inr b => b

/-- Map each wire `i : Fin N` into the wires of `notPrologue n n le_rfl`. -/
private def litSubFeed {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool) (i : Fin N) :
    Wire n (2 + n) :=
  match ρ i with
  | .inl (j, true) => Wire.input j
  | .inl (j, false) => Wire.gate ⟨2 + j.val, by omega⟩
  | .inr false => Wire.gate ⟨0, by omega⟩
  | .inr true => Wire.gate ⟨1, by omega⟩

/-- Compose `c` after `notPrologue` via literal projection `ρ`. -/
private def litSubCircuit {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool)
    (c : Circuit signature N 1) : Circuit signature n 1 :=
  c.comp ⟨notPrologue n n le_rfl, litSubFeed ρ⟩

private theorem eval_litSubCircuit {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool)
    (c : Circuit signature N 1) (x : BitString n) :
    (litSubCircuit ρ c).eval interpretation x = c.eval interpretation (litSubEval ρ x) := by
  rw [litSubCircuit, Circuit.eval_comp]
  congr 1
  funext i
  change (notPrologue n n le_rfl).trace interpretation x (litSubFeed ρ i) = litSubEval ρ x i
  dsimp only [litSubFeed, litSubEval]
  cases h : ρ i with
  | inl jb =>
    rcases jb with ⟨j, _ | _⟩
    · exact trace_notPrologue_not n n le_rfl x j.val j.isLt
    · rfl
  | inr b =>
    cases b
    · exact trace_notPrologue_const0 n n le_rfl x
    · exact trace_notPrologue_const1 n n le_rfl x

private theorem depth_litSubCircuit_le {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool)
    (c : Circuit signature N 1) : (litSubCircuit ρ c).depth ≤ c.depth + 1 := by
  refine (Circuit.depth_comp_le c ⟨notPrologue n n le_rfl, litSubFeed ρ⟩).trans ?_
  refine Nat.add_le_add_left ?_ _
  exact (Circuit.depth_le_iff _).mpr fun i =>
    wireDepths_notPrologue_le_one n n le_rfl (litSubFeed ρ i)

/-- Wire-number rewriting corresponding to `litSubCircuit ρ c`. -/
private def litSubWire {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool) (i : ℕ) : ℕ :=
  if h : i < N then (litSubFeed ρ ⟨i, h⟩).toNat else 2 * n + 2 + (i - N)

private theorem code_litSubCircuit {n N : ℕ} (ρ : Fin N → (Fin n × Bool) ⊕ Bool)
    (c : Circuit signature N 1) :
    (litSubCircuit ρ c).code =
      ([(Op.const false, []), (Op.const true, [])] ++
        ((List.range n).map fun j => (Op.not, [j])) ++
        c.code.1.map (fun g => (g.1, g.2.map (litSubWire ρ))),
      c.code.2.map (litSubWire ρ)) := by
  have hfeed (i : ℕ) :
      Program.appendWireCode n N (2 + n) (litSubFeed ρ) i = litSubWire ρ i := by
    unfold Program.appendWireCode litSubWire
    split_ifs with hi
    · rfl
    · omega
  apply Prod.ext
  · change ((notPrologue n n le_rfl).append (litSubFeed ρ) c.program).code = _
    rw [Program.code_append, code_notPrologue n n le_rfl, funext hfeed]
    rfl
  · simp only [litSubCircuit, Circuit.comp, Circuit.code, List.map_ofFn, Function.comp_apply]
    congr 1 with j : 1
    exact (Program.appendedWire_toNat ..).trans (hfeed _)

/-- Length of the live-input suffix for the three projection modes:
- `mode = 0`: `MonotoneCircuitValue` (`2 * n` bits: `x_0, !x_0, ...`)
- `mode = 1`: `HornSAT` (`2 * n * (8 * (k + 1) + 11)` bits: fixed-width unit clauses)
- `mode = 2`: `DualHornSAT` (same length as `HornSAT`, flipped polarity bit). -/
private def sufLen (mode n k : ℕ) : ℕ :=
  if mode = 0 then 2 * n else 2 * n * (8 * (k + 1) + 11)

/-- Suffix literal projection entry at offset `d < sufLen mode n k`. -/
private def sufProj (mode _ k d : ℕ) : (ℕ × Bool) ⊕ Bool :=
  if mode = 0 then
    .inl (d / 2, decide (d % 2 = 0))
  else
    let W := 8 * (k + 1) + 11
    let m := d / W
    let rem := d % W
    if rem < 8 * (k + 1) then
      if rem % 8 < 7 then .inr true
      else
        let q := rem / 8
        if q = k then .inr true
        else .inr (m.testBit q)
    else
      let t := rem - 8 * (k + 1)
      if t = 7 then
        .inl (m / 2, if mode = 1 then decide (m % 2 = 0) else decide (m % 2 = 1))
      else if t = 3 ∨ t = 9 ∨ t = 10 then .inr false
      else .inr true

/-- Target wire number in `0 .. 2 * n + 1` for a suffix offset `d < sufLen mode n k`. -/
private def sufWire (mode n k d : ℕ) : ℕ :=
  match sufProj mode n k d with
  | .inl (j, true) => j
  | .inl (j, false) => n + 2 + j
  | .inr false => n
  | .inr true => n + 1

/-- Combined wire map for a prefix `r` of length `rLen` followed by `sufLen mode n k` suffix bits,
parameterized by the already-looked-up prefix bit `b` at index `i`. -/
private def litWireBit (mode n k rLen i : ℕ) (b : Bool) : ℕ :=
  if i < rLen then n + if b then 1 else 0
  else if i < rLen + sufLen mode n k then sufWire mode n k (i - rLen)
  else 2 * n + 2 + (i - (rLen + sufLen mode n k))

/-- Typed literal projection `Fin (r.length + sufLen mode n k) → (Fin n × Bool) ⊕ Bool`. -/
private def modeProj (mode n k : ℕ) (r : List Bool)
    (i : Fin (r.length + sufLen mode n k)) : (Fin n × Bool) ⊕ Bool :=
  if i.val < r.length then
    .inr (r.getD i.val false)
  else
    match sufProj mode n k (i.val - r.length) with
    | .inl (j, pol) =>
      if hj : j < n then .inl (⟨j, hj⟩, pol) else .inr false
    | .inr b => .inr b

private theorem sufProj_fst_lt {mode n k d : ℕ} (hd : d < sufLen mode n k) {j : ℕ} {pol : Bool}
    (h : sufProj mode n k d = .inl (j, pol)) : j < n := by
  by_cases hm : mode = 0
  · simp only [sufLen, hm, ↓reduceIte] at hd
    simp only [sufProj, hm, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at h
    omega
  · simp only [sufLen, hm, ↓reduceIte] at hd
    simp only [sufProj, hm, ↓reduceIte] at h
    by_cases h1 : d % (8 * (k + 1) + 11) < 8 * (k + 1)
    · simp only [h1, ↓reduceIte] at h
      split_ifs at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : d % (8 * (k + 1) + 11) - 8 * (k + 1) = 7
      · simp only [h2, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at h
        have hWpos : 0 < 8 * (k + 1) + 11 := by omega
        have hm_lt : d / (8 * (k + 1) + 11) < 2 * n := (Nat.div_lt_iff_lt_mul hWpos).mpr hd
        omega
      · simp only [h2, ↓reduceIte] at h
        split_ifs at h

private theorem litSubWire_modeProj (mode n k : ℕ) (r : List Bool) (i : ℕ) :
    litSubWire (modeProj mode n k r) i = litWireBit mode n k r.length i (r.getD i false) := by
  unfold litSubWire litWireBit
  by_cases hi : i < r.length + sufLen mode n k
  · rw [dite_eq_left hi]
    by_cases hr : i < r.length
    · rw [ite_eq_left hr]
      simp only [litSubFeed, modeProj, ite_eq_left hr]
      cases r.getD i false <;> rfl
    · rw [ite_eq_right hr, ite_eq_left hi]
      unfold sufWire
      have hd : i - r.length < sufLen mode n k := by omega
      cases hsp : sufProj mode n k (i - r.length) with
      | inl jb =>
        rcases jb with ⟨j, pol⟩
        have hj := sufProj_fst_lt hd hsp
        simp only [litSubFeed, modeProj, ite_eq_right hr, hsp, dite_eq_left hj]
        cases pol
        · simp only [Wire.toNat_gate]; omega
        · rfl
      | inr b =>
        simp only [litSubFeed, modeProj, ite_eq_right hr, hsp]
        cases b <;> rfl
  · rw [dite_eq_right hi, ite_eq_right (by omega), ite_eq_right hi]

private theorem testBit_eq_iterate_div2 (m q : ℕ) :
    m.testBit q = decide ((fun v => v / 2)^[q] m % 2 = 1) := by
  have hdiv : ∀ j, (fun v => v / 2)^[j] m = m / 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]
  rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]

private theorem testBit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {m q : α → ℕ}
    (hm : ComputableInSpace m encIn encNat Bs)
    (hq : ComputableInSpace q encIn encNat Bs) :
    ComputableInSpace (fun x => (m x).testBit (q x)) encIn encBool Bs := by
  open ComputableInSpace in
  have hstep : ComputableInSpace (fun v : ℕ => v / 2) encNat encNat fun v => (encNat v).length :=
    (budget_natDiv (budget_id (.refl _)) (budget_const 2))
  have hle_iter : ∀ (v j : ℕ), (fun u => u / 2)^[j] v ≤ v := by
    intro v j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.div_le_self _ _).trans ih
  have hiter : ComputableInSpace (fun x => (fun v => v / 2)^[q x] (m x)) encIn encNat Bs :=
    budget_iterate hq hm hstep (fun x j _ => length_encNat_mono (hle_iter (m x) j)) hm.length_le
  exact (budget_natEq (budget_natMod hiter (budget_const 2)) (budget_const 1)).of_enc_eq fun x => by
    rw [testBit_eq_iterate_div2]

private theorem sufLen_inSpace (mode : ℕ) {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n k : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x => sufLen mode (n x) (k x)) encIn encNat Bs := by
  open ComputableInSpace in
  unfold sufLen
  split_ifs
  · exact budget_natMul (budget_const 2) hn
  · exact budget_natMul (budget_natMul (budget_const 2) hn)
      (budget_natAdd (budget_natMul (budget_const 8) (budget_natAdd hk (budget_const 1)))
        (budget_const 11))

private theorem sufWire_inSpace (mode : ℕ) {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n k d : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x => sufWire mode (n x) (k x) (d x)) encIn encNat Bs := by
  open ComputableInSpace in
  by_cases hm0 : mode = 0
  · subst hm0
    have hdiv := budget_natDiv hd (budget_const 2)
    have hmod := budget_natMod hd (budget_const 2)
    have hres := budget_ite (budget_natEq hmod (budget_const 0)) hdiv
      (budget_natAdd (budget_natAdd hn (budget_const 2)) hdiv)
    refine hres.of_enc_eq fun x => ?_
    simp only [sufWire, sufProj, ↓reduceIte]
    cases decide (d x % 2 = 0) <;> rfl
  · have h8k := budget_natMul (budget_const 8) (budget_natAdd hk (budget_const 1))
    have hW := budget_natAdd h8k (budget_const 11)
    have hm := budget_natDiv hd hW
    have hrem := budget_natMod hd hW
    have hq := budget_natDiv hrem (budget_const 8)
    have hr8 := budget_natMod hrem (budget_const 8)
    have ht := budget_natSub hrem h8k
    have hn1 := budget_natAdd hn (budget_const 1)
    have htb := testBit_inSpace hm hq
    have hdig := budget_ite (budget_natLt hr8 (budget_const 7)) hn1
      (budget_ite (budget_natEq hq hk) hn1 (budget_ite htb hn1 hn))
    have hm2 := budget_natDiv hm (budget_const 2)
    have hm_even := budget_natEq (budget_natMod hm (budget_const 2)) (budget_const 0)
    have hposW := hm2
    have hnegW := budget_natAdd (budget_natAdd hn (budget_const 2)) hm2
    have hpol := budget_ite (budget_const (decide (mode = 1)))
      (budget_ite hm_even hposW hnegW) (budget_ite hm_even hnegW hposW)
    have hfalseT := budget_ite (budget_natEq ht (budget_const 3)) hn
      (budget_ite (budget_natEq ht (budget_const 9)) hn
        (budget_ite (budget_natEq ht (budget_const 10)) hn hn1))
    have hend := budget_ite (budget_natEq ht (budget_const 7)) hpol hfalseT
    have hall := budget_ite (budget_natLt hrem h8k) hdig hend
    refine hall.of_enc_eq fun x => ?_
    unfold sufWire sufProj
    simp only [hm0, ↓reduceIte]
    by_cases h1 : d x % (8 * (k x + 1) + 11) < 8 * (k x + 1)
    · simp only [h1, ↓reduceIte, decide_true]
      by_cases h2 : d x % (8 * (k x + 1) + 11) % 8 < 7
      · simp [h2]
      · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
        by_cases h3 : d x % (8 * (k x + 1) + 11) / 8 = k x
        · simp [h3]
        · simp only [h3, ↓reduceIte, decide_false, Bool.false_eq_true]
          cases (d x / (8 * (k x + 1) + 11)).testBit (d x % (8 * (k x + 1) + 11) / 8) <;> rfl
    · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true]
      set t := d x % (8 * (k x + 1) + 11) - 8 * (k x + 1)
      by_cases ht7 : t = 7
      · simp only [ht7, ↓reduceIte, decide_true]
        by_cases hm1 : mode = 1
        · simp only [hm1, ↓reduceIte, decide_true]
          cases decide (d x / (8 * (k x + 1) + 11) % 2 = 0) <;> rfl
        · simp only [hm1, ↓reduceIte, decide_false, Bool.false_eq_true]
          rcases Nat.mod_two_eq_zero_or_one (d x / (8 * (k x + 1) + 11)) with hmod | hmod <;>
            simp [hmod]
      · simp only [ht7, ↓reduceIte, decide_false, Bool.false_eq_true]
        by_cases ht3 : t = 3
        · simp [ht3]
        · by_cases ht9 : t = 9
          · simp [ht9]
          · by_cases ht10 : t = 10
            · simp [ht10]
            · simp [ht3, ht9, ht10]

private theorem litWireBit_inSpace (mode : ℕ) {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n k rLen i : α → ℕ} {b : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs)
    (hr : ComputableInSpace rLen encIn encNat Bs)
    (hi : ComputableInSpace i encIn encNat Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => litWireBit mode (n x) (k x) (rLen x) (i x) (b x))
      encIn encNat Bs := by
  open ComputableInSpace in
  have h1 := budget_natAdd hn (budget_ite hb (budget_const 1) (budget_const 0))
  have hsuf := sufLen_inSpace mode hn hk
  have hsum := budget_natAdd hr hsuf
  have h2 := sufWire_inSpace mode hn hk (budget_natSub hi hr)
  have h3 := budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn) (budget_const 2))
    (budget_natSub hi hsum)
  exact (budget_ite (budget_natLt hi hr) h1 (budget_ite (budget_natLt hi hsum) h2 h3)).of_enc_eq
    fun x => by unfold litWireBit; by_cases hlt : i x < rLen x <;> simp [hlt]

/-- Valid inputs `(n, k, r, gates)` for the unified literal-projection gate rewriter. -/
private abbrev LitRewriteInput (mode : ℕ) :=
  {p : (ℕ × ℕ) × List Bool × List (Op × List ℕ) //
    ∃ (N : ℕ) (c : Circuit signature N 1),
      p.2.2 = c.code.1 ∧ N = p.2.1.length + sufLen mode p.1.1 p.1.2 ∧
      p.1.2 ≤ p.2.1.length + p.1.1 + 1}

private abbrev encLitRewriteInput (mode : ℕ) : LitRewriteInput mode ↪ List Bool :=
  (Function.Embedding.subtype _).trans
    (encProd (encProd encUnary encNat) (encProd encBits (encList encGate)))

private structure LitRewriteState where
  n : ℕ
  k : ℕ
  rLen : ℕ
  offR : ℕ
  pos : ℕ
  inData : Bool
  gateBuf : List Bool
  mode : ℕ
  opNat : ℕ
  w0 : ℕ
  w1 : ℕ

private enc_structure encLitRewriteState : LitRewriteState where
  n : encNat,
  k : encNat,
  rLen : encNat,
  offR : encNat,
  pos : encNat,
  inData : encBool,
  gateBuf : encBits,
  mode : encNat,
  opNat : encNat,
  w0 : encNat,
  w1 : encNat

private def opOfNat : ℕ → Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

private def mkRewrittenGate (opNat w0 w1 : ℕ) : Op × List ℕ :=
  (opOfNat opNat,
    if opNat ≤ 1 then [] else if opNat = 2 then [w0] else [w0, w1])

private def litRewriteQM (sufMode : ℕ) : QueryMachine LitRewriteState where
  init := ⟨0, 0, 0, 0, 0, false, [], 3, 0, 0, 0⟩
  query s :=
    if s.mode = 0 then s.pos
    else if s.mode = 1 then s.offR + 2 * s.w0 + 1
    else s.offR + 2 * s.w1 + 1
  next p :=
    let s := p.1
    if s.mode = 0 then
      match p.2 with
      | none => { s with mode := 3 }
      | some b =>
        if s.inData then
          { s with pos := s.pos + 1, inData := false, gateBuf := s.gateBuf ++ [b] }
        else if b then
          { s with pos := s.pos + 1, inData := true }
        else
          let opNat := (undelimit s.gateBuf).length
          let rest := dropDelimited s.gateBuf
          let w0 := ofBits (undelimit rest)
          let w1 := ofBits (undelimit (dropDelimited rest))
          { s with pos := s.pos + 1, gateBuf := [], mode := 1, opNat := opNat, w0 := w0, w1 := w1 }
    else if s.mode = 1 then
      let w0' := litWireBit sufMode s.n s.k s.rLen s.w0 (p.2.getD false)
      { s with mode := 2, w0 := w0' }
    else if s.mode = 2 then
      { s with mode := 0 }
    else s
  emit p :=
    let s := p.1
    if s.mode = 2 then
      let w1' := litWireBit sufMode s.n s.k s.rLen s.w1 (p.2.getD false)
      doubled (delimit (encGate (mkRewrittenGate s.opNat s.w0 w1')))
    else []
  halted s := decide (s.mode = 3)
  finish _ := []

private theorem litRewriteQM_parts_inSpace (sufMode : ℕ) :
    ComputableInSpace (litRewriteQM sufMode).query encLitRewriteState encNat
        (fun s => (encLitRewriteState s).length) ∧
    ComputableInSpace (litRewriteQM sufMode).next (QueryMachine.encStateRead encLitRewriteState)
        encLitRewriteState (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) ∧
    ComputableInSpace (litRewriteQM sufMode).emit (QueryMachine.encStateRead encLitRewriteState)
        encBits (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) ∧
    ComputableInSpace (litRewriteQM sufMode).halted encLitRewriteState encBool
        (fun s => (encLitRewriteState s).length) ∧
    ComputableInSpace (litRewriteQM sufMode).finish encLitRewriteState encBits
        (fun s => (encLitRewriteState s).length) := by
  open ComputableInSpace in
  have hid : ComputableInSpace (fun s : LitRewriteState => s) encLitRewriteState encLitRewriteState
      (fun s => (encLitRewriteState s).length) := budget_id (.refl _)
  have hquery : ComputableInSpace (litRewriteQM sufMode).query encLitRewriteState encNat
      (fun s => (encLitRewriteState s).length) := by
    have hmode := encLitRewriteState_mode_budget hid
    have hpos := encLitRewriteState_pos_budget hid
    have hoff := encLitRewriteState_offR_budget hid
    have hw0 := encLitRewriteState_w0_budget hid
    have hw1 := encLitRewriteState_w1_budget hid
    have hq1 := budget_natAdd (budget_natAdd hoff (budget_natMul (budget_const 2) hw0))
      (budget_const 1)
    have hq2 := budget_natAdd (budget_natAdd hoff (budget_natMul (budget_const 2) hw1))
      (budget_const 1)
    exact (budget_ite (budget_natEq hmode (budget_const 0)) hpos
      (budget_ite (budget_natEq hmode (budget_const 1)) hq1 hq2)).of_enc_eq fun s => by
        simp [litRewriteQM]
  have hhalted : ComputableInSpace (litRewriteQM sufMode).halted encLitRewriteState encBool
      (fun s => (encLitRewriteState s).length) :=
    budget_natEq (encLitRewriteState_mode_budget hid) (budget_const 3)
  have hfinish : ComputableInSpace (litRewriteQM sufMode).finish encLitRewriteState encBits
      (fun s => (encLitRewriteState s).length) := budget_const []
  have hp := fst encLitRewriteState (encOption encBool)
  have hb := snd encLitRewriteState (encOption encBool)
  have hn := encLitRewriteState_n_budget hp
  have hk := encLitRewriteState_k_budget hp
  have hrLen := encLitRewriteState_rLen_budget hp
  have hoff := encLitRewriteState_offR_budget hp
  have hpos := encLitRewriteState_pos_budget hp
  have hinData := encLitRewriteState_inData_budget hp
  have hbuf := encLitRewriteState_gateBuf_budget hp
  have hmode := encLitRewriteState_mode_budget hp
  have hopNat := encLitRewriteState_opNat_budget hp
  have hw0 := encLitRewriteState_w0_budget hp
  have hw1 := encLitRewriteState_w1_budget hp
  have hisSome := budget_optionIsSome hb
  have hbit := budget_optionGetD false hb
  have hnext : ComputableInSpace (litRewriteQM sufMode).next
      (QueryMachine.encStateRead encLitRewriteState) encLitRewriteState
      (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) := by
    have hpos1 := budget_natSucc hpos
    have hsnoc := budget_comp_linear bitsSnoc_inSpace (budget_prod hbuf hbit)
    have hdata := encLitRewriteState_mk_budget hn hk hrLen hoff hpos1 (budget_const false) hsnoc
      hmode hopNat hw0 hw1
    have htagTrue := encLitRewriteState_mk_budget hn hk hrLen hoff hpos1 (budget_const true) hbuf
      hmode hopNat hw0 hw1
    have hopDec := budget_comp_linear bitsLength_inSpace (budget_comp_linear undelimit_inSpace hbuf)
    have hrest := budget_comp_linear dropDelimited_inSpace hbuf
    have hw0Dec := budget_comp_linear bitsToNat_inSpace (budget_comp_linear undelimit_inSpace hrest)
    have hw1Dec := budget_comp_linear bitsToNat_inSpace
      (budget_comp_linear undelimit_inSpace (budget_comp_linear dropDelimited_inSpace hrest))
    have htagEnd := encLitRewriteState_mk_budget hn hk hrLen hoff hpos1 hinData (budget_const [])
      (budget_const 1) hopDec hw0Dec hw1Dec
    have h0some := budget_ite hinData hdata (budget_ite hbit htagTrue htagEnd)
    have h0none := encLitRewriteState_mk_budget hn hk hrLen hoff hpos hinData hbuf
      (budget_const 3) hopNat hw0 hw1
    have h0 := budget_ite hisSome h0some h0none
    have hw0' := litWireBit_inSpace sufMode hn hk hrLen hw0 hbit
    have h1 := encLitRewriteState_mk_budget hn hk hrLen hoff hpos hinData hbuf
      (budget_const 2) hopNat hw0' hw1
    have h2 := encLitRewriteState_mk_budget hn hk hrLen hoff hpos hinData hbuf
      (budget_const 0) hopNat hw0 hw1
    refine (budget_ite (budget_natEq hmode (budget_const 0)) h0
      (budget_ite (budget_natEq hmode (budget_const 1)) h1
        (budget_ite (budget_natEq hmode (budget_const 2)) h2 hp))).of_enc_eq fun p => ?_
    rcases p with ⟨s, _ | b⟩
    · simp only [litRewriteQM, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.getD_none, decide_eq_true_eq]
    · simp only [litRewriteQM, Option.isSome_some, ↓reduceIte, Option.getD_some,
        decide_eq_true_eq]
  have hemit : ComputableInSpace (litRewriteQM sufMode).emit
      (QueryMachine.encStateRead encLitRewriteState) encBits
      (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) := by
    have hw1' := litWireBit_inSpace sufMode hn hk hrLen hw1 hbit
    have hfw0 := budget_comp_linear (ComputableInSpace.delimit encNat) hw0
    have hfw1 := budget_comp_linear (ComputableInSpace.delimit encNat) hw1'
    have h2w : ComputableInSpace (fun p : LitRewriteState × Option Bool =>
        delimit (encNat p.1.w0) ++
          delimit (encNat (litWireBit sufMode p.1.n p.1.k p.1.rLen p.1.w1 (p.2.getD false))))
        (QueryMachine.encStateRead encLitRewriteState) encBits
        (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) :=
      (hfw0.append hfw1 fun _ => rfl).weaken (.add (.refl _) (.refl _))
    have mkG (op : Op) {ws : LitRewriteState × Option Bool → List Bool}
        (hws : ComputableInSpace ws (QueryMachine.encStateRead encLitRewriteState) encBits
          (fun p => (QueryMachine.encStateRead encLitRewriteState p).length)) :
        ComputableInSpace (fun p => delimit (encOp op) ++ ws p)
          (QueryMachine.encStateRead encLitRewriteState) encBits
          (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) :=
      ((budget_const (encB := encBits) (delimit (encOp op))).append hws fun _ => rfl).weaken
        (.add (.refl _) (.refl _))
    have hg0 := mkG (.const false) (budget_const [])
    have hg1 := mkG (.const true) (budget_const [])
    have hg2 := mkG .not hfw0
    have hg3 := mkG .and h2w
    have hg4 := mkG .or h2w
    have hgateBits : ComputableInSpace
        (fun p : LitRewriteState × Option Bool =>
          encGate (mkRewrittenGate p.1.opNat p.1.w0
            (litWireBit sufMode p.1.n p.1.k p.1.rLen p.1.w1 (p.2.getD false))))
        (QueryMachine.encStateRead encLitRewriteState) encBits
        (fun p => (QueryMachine.encStateRead encLitRewriteState p).length) := by
      refine (budget_ite (budget_natEq hopNat (budget_const 0)) hg0
        (budget_ite (budget_natEq hopNat (budget_const 1)) hg1
          (budget_ite (budget_natEq hopNat (budget_const 2)) hg2
            (budget_ite (budget_natEq hopNat (budget_const 3)) hg3 hg4)))).of_enc_eq fun p => ?_
      rcases p with ⟨s, ob⟩
      rcases h : s.opNat with _ | _ | _ | _ | k <;>
        simp [mkRewrittenGate, opOfNat, encGate, encProd_apply,
          encList_cons, encList_nil]
    have hwrapped := budget_comp_linear doubled_inSpace
      (budget_comp_linear (ComputableInSpace.delimit encBits) hgateBits)
    refine (budget_ite (budget_natEq hmode (budget_const 2)) hwrapped (budget_const [])).of_enc_eq
      fun p => by simp [litRewriteQM]
  exact ⟨hquery, hnext, hemit, hhalted, hfinish⟩

private theorem decode_encGate_litSub {sufMode n k : ℕ} {r : List Bool} {g : Op × List ℕ}
    (hg : g.2.length = signature.Arity g.1) :
    (undelimit (encGate g)).length = g.1.toNat ∧
    mkRewrittenGate (undelimit (encGate g)).length
      (litSubWire (modeProj sufMode n k r) (ofBits (undelimit (dropDelimited (encGate g)))))
      (litSubWire (modeProj sufMode n k r)
        (ofBits (undelimit (dropDelimited (dropDelimited (encGate g)))))) =
    (g.1, g.2.map (litSubWire (modeProj sufMode n k r))) := by
  rcases g with ⟨op, ws⟩
  have hun : undelimit (encGate (op, ws)) = encUnary op.toNat := by
    simp only [encGate, encProd_apply, encOp, Function.Embedding.coeFn_mk, undelimit_delimit_append]
  have hdrop : dropDelimited (encGate (op, ws)) = encList encNat ws := by
    simp only [encGate, encProd_apply, dropDelimited_delimit_append]
  have hlen : (undelimit (encGate (op, ws))).length = op.toNat := by
    rw [hun, encUnary_apply, List.length_replicate]
  refine ⟨hlen, ?_⟩
  rw [hlen, hdrop]
  have hunf (v : List Bool) : undelimit (delimit v) = v := by
    simpa only [List.append_nil] using undelimit_delimit_append v []
  cases op with
  | const b =>
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero hg
    cases b <;> simp [mkRewrittenGate, Op.toNat, opOfNat]
  | not =>
    rcases ws with _ | ⟨a, _ | _⟩
    · simp at hg
    · simp only [mkRewrittenGate, Op.toNat, opOfNat, encList_cons, encList_nil,
        List.append_nil, hunf, ofBits, encNat_apply, Nat.foldr_bit_bits, show ¬ (2 ≤ 1) by omega,
        ↓reduceIte, List.map_cons, List.map_nil]
    · simp at hg
  | and =>
    rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hg
    · simp at hg
    · simp only [mkRewrittenGate, Op.toNat, opOfNat, encList_cons, encList_nil,
        List.append_nil, undelimit_delimit_append, dropDelimited_delimit_append, hunf, ofBits,
        encNat_apply, Nat.foldr_bit_bits, show ¬ (3 ≤ 1) by omega, show ¬ (3 = 2) by omega,
        ↓reduceIte, List.map_cons, List.map_nil]
    · simp at hg
  | or =>
    rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hg
    · simp at hg
    · simp only [mkRewrittenGate, Op.toNat, opOfNat, encList_cons, encList_nil,
        List.append_nil, undelimit_delimit_append, dropDelimited_delimit_append, hunf, ofBits,
        encNat_apply, Nat.foldr_bit_bits, show ¬ (4 ≤ 1) by omega, show ¬ (4 = 2) by omega,
        ↓reduceIte, List.map_cons, List.map_nil]
    · simp at hg

private theorem length_encGate_le_of_litRewriteInput {sufMode : ℕ} (p : LitRewriteInput sufMode)
    {g : Op × List ℕ} (hg : g ∈ p.val.2.2) :
    (encGate g).length ≤ 39 + 8 * Nat.log2 (encLitRewriteInput sufMode p).length ∧
    g.2.length = signature.Arity g.1 ∧
    ∀ w ∈ g.2, w < 30 * ((encLitRewriteInput sufMode p).length + 1) ^ 2 := by
  obtain ⟨N, c, hc, hN, hk_le⟩ := p.property
  rw [hc] at hg
  have hg' := hg
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hg'
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg'
  set line := c.program.lines j
  have hop : (encOp line.op).length ≤ 4 := by
    cases line.op with
    | const b => cases b <;> decide
    | _ => decide
  set Wlen := (encLitRewriteInput sufMode p).length
  have hlen_p : Wlen =
      2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1 +
        (2 * p.val.2.1.length + 1 + (encList encGate p.val.2.2).length) := by
    simp only [Wlen, encLitRewriteInput, Function.Embedding.trans_apply,
      Function.Embedding.subtype_apply, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply]
  have hs_le : c.size ≤ Wlen := by
    have h1 := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) c.code.1
    rw [Circuit.length_code_fst, ← hc] at h1
    omega
  have hsuf_le : sufLen sufMode p.val.1.1 p.val.1.2 ≤ 20 * (Wlen + 1) ^ 2 := by
    unfold sufLen
    split_ifs
    · nlinarith
    · have hn_le : p.val.1.1 ≤ Wlen := by omega
      have hk_w : p.val.1.2 ≤ Wlen + 1 := by omega
      nlinarith
  have hN_le : N ≤ 25 * (Wlen + 1) ^ 2 := by
    rw [hN]
    have hr_le : p.val.2.1.length ≤ Wlen := by omega
    nlinarith
  have hwire (w : Wire N c.size) : w.toNat < 30 * (Wlen + 1) ^ 2 := by
    have := Wire.toNat_lt w
    nlinarith
  have hwire_len (w : Wire N c.size) :
      (encNat w.toNat).length ≤ 2 * Nat.log2 Wlen + 7 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    have hlt2 : Wlen + 1 ≤ 2 ^ (Nat.log2 Wlen + 1) := Nat.lt_log2_self
    have hsq : (Wlen + 1) ^ 2 ≤ 2 ^ (2 * Nat.log2 Wlen + 2) := by
      calc (Wlen + 1) ^ 2 ≤ (2 ^ (Nat.log2 Wlen + 1)) ^ 2 := Nat.pow_le_pow_left hlt2 2
        _ = 2 ^ ((Nat.log2 Wlen + 1) * 2) := (pow_mul ..).symm
        _ = 2 ^ (2 * Nat.log2 Wlen + 2) := by ring_nf
    have hpow : 2 ^ (2 * Nat.log2 Wlen + 7) = 32 * 2 ^ (2 * Nat.log2 Wlen + 2) := by
      rw [show 2 * Nat.log2 Wlen + 7 = (2 * Nat.log2 Wlen + 2) + 5 by omega, pow_add]; ring
    have hpos : 0 < 2 ^ (2 * Nat.log2 Wlen + 2) := Nat.two_pow_pos _
    have hw := hwire w
    rw [hpow]
    nlinarith
  have hargs : (encList encNat line.code.2).length ≤
      2 * (2 * (2 * Nat.log2 Wlen + 7) + 1) := by
    have h := length_encList_le encNat line.code.2 (b := 2 * Nat.log2 Wlen + 7) fun i hi => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      exact hwire_len (line.wires k)
    have ha : line.code.2.length ≤ 2 := by
      rw [Line.length_code_snd]
      cases line.op <;> simp
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  refine ⟨by omega, Line.length_code_snd line, fun w hw => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
  exact hwire (line.wires k)

private theorem litRewriteQM_scan_gate {sufMode : ℕ} (p : LitRewriteInput sufMode)
    {pre suf : List (Op × List ℕ)} {g : Op × List ℕ} (hsplit : p.val.2.2 = pre ++ g :: suf)
    (opN w0Prev w1Prev : ℕ) (hopN : opN ≤ 4)
    (hw0Prev : w0Prev ≤ 35 * ((encLitRewriteInput sufMode p).length + 1) ^ 2)
    (hw1Prev : w1Prev ≤ 35 * ((encLitRewriteInput sufMode p).length + 1) ^ 2) :
    let w := encLitRewriteInput sufMode p
    let n := p.val.1.1
    let k := p.val.1.2
    let r := p.val.2.1
    let offR := 2 * (2 * n + 1 + (encNat k).length) + 1
    let pos0 := offR + (2 * r.length + 1) + (encList encGate pre).length
    let L := (encGate g).length
    let s0 : LitRewriteState := ⟨n, k, r.length, offR, pos0, false, [], 0, opN, w0Prev, w1Prev⟩
    let g' : Op × List ℕ := (g.1, g.2.map (litSubWire (modeProj sufMode n k r)))
    (∀ t < 2 * L + 3,
      (litRewriteQM sufMode).halted ((litRewriteQM sufMode).runFrom w s0 t) = false) ∧
    (litRewriteQM sufMode).runFrom w s0 (2 * L + 3) =
      ⟨n, k, r.length, offR, pos0 + 2 * L + 1, false, [], 0, g.1.toNat,
        litSubWire (modeProj sufMode n k r) (ofBits (undelimit (dropDelimited (encGate g)))),
        ofBits (undelimit (dropDelimited (dropDelimited (encGate g))))⟩ ∧
    ((List.range (2 * L + 3)).map fun t =>
      (litRewriteQM sufMode).emit
        ((litRewriteQM sufMode).runFrom w s0 t,
          (litRewriteQM sufMode).read w ((litRewriteQM sufMode).runFrom w s0 t))).flatten =
      doubled (delimit (encGate g')) ∧
    ∀ t ≤ 2 * L + 3,
      let st := (litRewriteQM sufMode).runFrom w s0 t
      st.n = n ∧ st.k = k ∧ st.rLen = r.length ∧ st.offR = offR ∧
      st.pos ≤ w.length ∧ st.gateBuf.length ≤ L ∧ st.mode ≤ 2 ∧ st.opNat ≤ 4 ∧
      st.w0 ≤ 35 * (w.length + 1) ^ 2 ∧ st.w1 ≤ 35 * (w.length + 1) ^ 2 := by
  intro w n k r offR pos0 L s0 g'
  have hg_mem : g ∈ p.val.2.2 := by rw [hsplit]; simp
  obtain ⟨_, hg_arity, hg_wires⟩ := length_encGate_le_of_litRewriteInput p hg_mem
  have hw_eq : w = delimit (encProd encUnary encNat (n, k)) ++ delimit r ++
      (encList encGate pre ++ delimit (encGate g) ++ encList encGate suf) := by
    simp only [w, n, k, r, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
      encProd_apply, encBits_apply, hsplit, encList_append, encList_cons, List.append_assoc]
  have hlen_frNK : (delimit (encProd encUnary encNat (n, k))).length = offR := by
    simp only [length_delimit, length_encProd, encUnary_apply, List.length_replicate, offR]
  have hlen_frR : (delimit r).length = 2 * r.length + 1 := length_delimit r
  have hread_gate (j : ℕ) (hj : j < 2 * L + 1) :
      w[pos0 + j]? = (delimit (encGate g))[j]? := by
    rw [hw_eq, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [hlen_frNK]; dsimp only [pos0]; omega),
      show pos0 + j - (delimit (encProd encUnary encNat (n, k))).length =
          (2 * r.length + 1) + (encList encGate pre).length + j by
        rw [hlen_frNK]; dsimp only [pos0]; omega,
      List.getElem?_append_right (by rw [hlen_frR]; omega),
      show 2 * r.length + 1 + (encList encGate pre).length + j - (delimit r).length =
        (encList encGate pre).length + j by rw [hlen_frR]; omega,
      List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_delimit]; exact hj)]
  have hread_r (i : ℕ) :
      (w[offR + 2 * i + 1]?).getD false = if i < r.length then r.getD i false else
        (w[offR + 2 * i + 1]?).getD false := by
    by_cases hi : i < r.length
    · rw [ite_eq_left hi, hw_eq, List.append_assoc,
        List.getElem?_append_right (by rw [hlen_frNK]; omega),
        show offR + 2 * i + 1 - (delimit (encProd encUnary encNat (n, k))).length = 2 * i + 1 by
          rw [hlen_frNK]; omega,
        List.getElem?_append_left (by rw [hlen_frR]; omega),
        getElem?_delimit_two_mul_add_one hi, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getD_eq_getElem _ _ hi]
    · rw [ite_eq_right hi]
  have hlw_read (i : ℕ) :
      litWireBit sufMode n k r.length i ((w[offR + 2 * i + 1]?).getD false) =
        litSubWire (modeProj sufMode n k r) i := by
    rw [litSubWire_modeProj, hread_r i]
    unfold litWireBit
    split_ifs <;> rfl
  have hscan : ∀ j ≤ L,
      (litRewriteQM sufMode).runFrom w s0 (2 * j) =
        ⟨n, k, r.length, offR, pos0 + 2 * j, false, (encGate g).take j, 0, opN, w0Prev, w1Prev⟩ ∧
      (∀ hj : j < L,
        (litRewriteQM sufMode).runFrom w s0 (2 * j + 1) =
          ⟨n, k, r.length, offR, pos0 + 2 * j + 1, true, (encGate g).take j, 0, opN, w0Prev,
            w1Prev⟩) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨rfl, fun h0 => ?_⟩
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step]
      have hr0 : w[pos0]? = some true := by
        simpa only [Nat.add_zero] using
          (hread_gate 0 (by omega)).trans (getElem?_delimit_two_mul h0)
      simp [litRewriteQM, QueryMachine.read, s0, hr0]
    | succ j ih =>
      obtain ⟨h2j, h2j1⟩ := ih (by omega)
      have h2j1' := h2j1 (by omega)
      have hstep : (litRewriteQM sufMode).runFrom w s0 (2 * (j + 1)) =
          ⟨n, k, r.length, offR, pos0 + 2 * (j + 1), false, (encGate g).take (j + 1), 0, opN,
            w0Prev, w1Prev⟩ := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QueryMachine.runFrom_succ, h2j1',
          QueryMachine.step]
        have hjL : j < (encGate g).length := by dsimp only [L] at hj; omega
        have hr1 : w[pos0 + 2 * j + 1]? = some (encGate g)[j] := by
          have h1 :=
            (hread_gate (2 * j + 1) (by omega)).trans (getElem?_delimit_two_mul_add_one hjL)
          rw [← Nat.add_assoc, List.getElem?_eq_getElem hjL] at h1
          exact h1
        have htake : (encGate g).take j ++ [(encGate g)[j]] = (encGate g).take (j + 1) :=
          (List.take_succ_eq_append_getElem hjL).symm
        simp only [litRewriteQM, QueryMachine.read, OfNat.zero_ne_ofNat, decide_false,
          Bool.false_eq_true, ↓reduceIte, hr1, htake]
        congr 1
      refine ⟨hstep, fun hj1 => ?_⟩
      rw [QueryMachine.runFrom_succ, hstep, QueryMachine.step]
      have hr2 : w[pos0 + 2 * (j + 1)]? = some true :=
        (hread_gate (2 * (j + 1)) (by omega)).trans (getElem?_delimit_two_mul hj1)
      simp [litRewriteQM, QueryMachine.read, hr2]
  have h2L : (litRewriteQM sufMode).runFrom w s0 (2 * L) =
      ⟨n, k, r.length, offR, pos0 + 2 * L, false, encGate g, 0, opN, w0Prev, w1Prev⟩ := by
    have h := (hscan L le_rfl).1
    rwa [List.take_length] at h
  set w0Raw := ofBits (undelimit (dropDelimited (encGate g)))
  set w1Raw := ofBits (undelimit (dropDelimited (dropDelimited (encGate g))))
  obtain ⟨hopEq, hmkEq⟩ := decode_encGate_litSub (sufMode := sufMode) (n := n) (k := k) (r := r)
    hg_arity
  have h2L1 : (litRewriteQM sufMode).runFrom w s0 (2 * L + 1) =
      ⟨n, k, r.length, offR, pos0 + 2 * L + 1, false, [], 1, g.1.toNat, w0Raw, w1Raw⟩ := by
    rw [QueryMachine.runFrom_succ, h2L, QueryMachine.step]
    have hrend : w[pos0 + 2 * L]? = some false :=
      (hread_gate (2 * L) (by omega)).trans (getElem?_delimit_two_mul_length (encGate g))
    simp only [litRewriteQM, QueryMachine.read, OfNat.zero_ne_ofNat, decide_false,
      Bool.false_eq_true, ↓reduceIte, hrend, hopEq]
    rfl
  have h2L2 : (litRewriteQM sufMode).runFrom w s0 (2 * L + 2) =
      ⟨n, k, r.length, offR, pos0 + 2 * L + 1, false, [], 2, g.1.toNat,
        litSubWire (modeProj sufMode n k r) w0Raw, w1Raw⟩ := by
    rw [show 2 * L + 2 = (2 * L + 1) + 1 by omega, QueryMachine.runFrom_succ, h2L1,
      QueryMachine.step]
    simp [litRewriteQM, QueryMachine.read, hlw_read]
  have h2L3 : (litRewriteQM sufMode).runFrom w s0 (2 * L + 3) =
      ⟨n, k, r.length, offR, pos0 + 2 * L + 1, false, [], 0, g.1.toNat,
        litSubWire (modeProj sufMode n k r) w0Raw, w1Raw⟩ := by
    rw [show 2 * L + 3 = (2 * L + 2) + 1 by omega, QueryMachine.runFrom_succ, h2L2,
      QueryMachine.step]
    simp [litRewriteQM]
  have hpos_end : pos0 + 2 * L + 1 ≤ w.length := by
    rw [hw_eq]
    simp only [List.length_append, hlen_frNK, hlen_frR, length_delimit, pos0, L]
    omega
  have hw_raw_le : w0Raw ≤ 30 * (w.length + 1) ^ 2 ∧ w1Raw ≤ 30 * (w.length + 1) ^ 2 := by
    have hdrop : dropDelimited (encGate g) = encList encNat g.2 := by
      simp only [encGate, encProd_apply, dropDelimited_delimit_append]
    have hunf (v : List Bool) : undelimit (delimit v) = v := by
      simpa only [List.append_nil] using undelimit_delimit_append v []
    have hdropf (v : List Bool) : dropDelimited (delimit v) = [] := by
      simpa only [List.append_nil] using dropDelimited_delimit_append v []
    rcases hlist : g.2 with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · have h0 : w0Raw = 0 := by dsimp only [w0Raw]; rw [hdrop, hlist]; rfl
      have h1 : w1Raw = 0 := by dsimp only [w1Raw]; rw [hdrop, hlist]; rfl
      omega
    · have ha : a < 30 * (w.length + 1) ^ 2 := hg_wires a (by simp [hlist])
      have hw0 : w0Raw = a := by
        dsimp only [w0Raw]; rw [hdrop, hlist]
        simp only [encList_cons, encList_nil, List.append_nil, hunf, ofBits, encNat_apply,
          Nat.foldr_bit_bits]
      have hw1 : w1Raw = 0 := by
        dsimp only [w1Raw]; rw [hdrop, hlist]
        simp only [encList_cons, encList_nil, List.append_nil, hdropf]; rfl
      omega
    · have ha : a < 30 * (w.length + 1) ^ 2 := hg_wires a (by simp [hlist])
      have hb : b < 30 * (w.length + 1) ^ 2 := hg_wires b (by simp [hlist])
      have hw0 : w0Raw = a := by
        dsimp only [w0Raw]; rw [hdrop, hlist]
        simp only [encList_cons, undelimit_delimit_append, ofBits, encNat_apply, Nat.foldr_bit_bits]
      have hw1 : w1Raw = b := by
        dsimp only [w1Raw]; rw [hdrop, hlist]
        simp only [encList_cons, dropDelimited_delimit_append, undelimit_delimit_append, ofBits,
          encNat_apply, Nat.foldr_bit_bits]
      omega
  have hlw_le : litSubWire (modeProj sufMode n k r) w0Raw ≤ 35 * (w.length + 1) ^ 2 := by
    have hn_le : n ≤ w.length := by
      rw [hw_eq, List.length_append, List.length_append, hlen_frNK]; dsimp only [offR]; omega
    unfold litSubWire
    split_ifs with hi
    · have hlt := Wire.toNat_lt (litSubFeed (modeProj sufMode n k r) ⟨w0Raw, hi⟩)
      nlinarith
    · have hsub : w0Raw - (r.length + sufLen sufMode n k) ≤ w0Raw := Nat.sub_le _ _
      nlinarith [hw_raw_le.1]
  have hop_le : g.1.toNat ≤ 4 := by
    cases g.1 with
    | const b => cases b <;> decide
    | _ => decide
  have hnot_halt : ∀ t < 2 * L + 3,
      (litRewriteQM sufMode).halted ((litRewriteQM sufMode).runFrom w s0 t) = false := by
    intro t ht
    by_cases hlt : t ≤ 2 * L
    · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
      · rw [(hscan j (by omega)).1]; rfl
      · rw [(hscan j (by omega)).2 (by omega)]; rfl
    · have hcases : t = 2 * L + 1 ∨ t = 2 * L + 2 := by omega
      rcases hcases with rfl | rfl
      · rw [h2L1]; rfl
      · rw [h2L2]; rfl
  have hemit_eq :
      ((List.range (2 * L + 3)).map fun t =>
        (litRewriteQM sufMode).emit
          ((litRewriteQM sufMode).runFrom w s0 t,
            (litRewriteQM sufMode).read w ((litRewriteQM sufMode).runFrom w s0 t))).flatten =
        doubled (delimit (encGate g')) := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, h2L2]
    have hpre_nil :
        ((List.range (2 * L + 2)).map fun t =>
          (litRewriteQM sufMode).emit
            ((litRewriteQM sufMode).runFrom w s0 t,
              (litRewriteQM sufMode).read w
                ((litRewriteQM sufMode).runFrom w s0 t))).flatten = [] := by
      refine List.flatten_eq_nil_iff.mpr fun l hl => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht' : t < 2 * L + 2 := List.mem_range.mp ht
      by_cases hlt : t ≤ 2 * L
      · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
        · rw [(hscan j (by omega)).1]; rfl
        · rw [(hscan j (by omega)).2 (by omega)]; rfl
      · have : t = 2 * L + 1 := by omega
        subst this; rw [h2L1]; rfl
    rw [hpre_nil, List.nil_append]
    simp only [litRewriteQM, QueryMachine.read, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      ↓reduceIte, hlw_read]
    rw [← hopEq, hmkEq]
  refine ⟨hnot_halt, h2L3, hemit_eq, fun t ht => ?_⟩
  by_cases hlt : t ≤ 2 * L
  · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
    · rw [(hscan j (by omega)).1]
      exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega,
        by dsimp only; simp [List.length_take]; omega,
        by dsimp only; omega, hopN, hw0Prev, hw1Prev⟩
    · rw [(hscan j (by omega)).2 (by omega)]
      exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega,
        by dsimp only; simp [List.length_take]; omega,
        by dsimp only; omega, hopN, hw0Prev, hw1Prev⟩
  · have hcases : t = 2 * L + 1 ∨ t = 2 * L + 2 ∨ t = 2 * L + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [h2L1]
      exact ⟨rfl, rfl, rfl, rfl, hpos_end, by simp, by dsimp only; omega, hop_le,
        by dsimp only; omega, by dsimp only; omega⟩
    · rw [h2L2]
      exact ⟨rfl, rfl, rfl, rfl, hpos_end, by simp, by dsimp only; omega, hop_le, hlw_le,
        by dsimp only; omega⟩
    · rw [h2L3]
      exact ⟨rfl, rfl, rfl, rfl, hpos_end, by simp, by dsimp only; omega, hop_le, hlw_le,
        by dsimp only; omega⟩

private theorem length_encNat_35_sq (N : ℕ) :
    (encNat (35 * (N + 1) ^ 2)).length ≤ 2 * Nat.log2 N + 8 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have hlt2 : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hsq : (N + 1) ^ 2 ≤ 2 ^ (2 * Nat.log2 N + 2) := by
    calc (N + 1) ^ 2 ≤ (2 ^ (Nat.log2 N + 1)) ^ 2 := Nat.pow_le_pow_left hlt2 2
      _ = 2 ^ ((Nat.log2 N + 1) * 2) := (pow_mul ..).symm
      _ = 2 ^ (2 * Nat.log2 N + 2) := by ring_nf
  have hpow : 2 ^ (2 * Nat.log2 N + 8) = 64 * 2 ^ (2 * Nat.log2 N + 2) := by
    rw [show 2 * Nat.log2 N + 8 = (2 * Nat.log2 N + 2) + 6 by omega, pow_add]; ring
  have hpos : 0 < 2 ^ (2 * Nat.log2 N + 2) := Nat.two_pow_pos _
  rw [hpow]; nlinarith

private theorem computableInLogSpace_litRewriteGatesBody (sufMode : ℕ) :
    ComputableInLogSpace
      (fun p : LitRewriteInput sufMode =>
        (p.val.2.2.map fun g =>
          doubled (delimit (encGate (g.1,
            g.2.map (litSubWire (modeProj sufMode p.val.1.1 p.val.1.2 p.val.2.1)))))).flatten)
      (encLitRewriteInput sufMode) encBits := by
  let start (p : LitRewriteInput sufMode) : LitRewriteState :=
    let offR := 2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1
    ⟨p.val.1.1, p.val.1.2, p.val.2.1.length, offR, offR + (2 * p.val.2.1.length + 1),
      false, [], 0, 0, 0, 0⟩
  have hstart : ComputableInSpace start (encLitRewriteInput sufMode) encLitRewriteState
      (fun p => Nat.log2 (encLitRewriteInput sufMode p).length + 1) := by
    have hnk : ComputableInLogSpace (fun p : LitRewriteInput sufMode => p.val.1)
        (encLitRewriteInput sufMode) (encProd encUnary encNat) :=
      (ComputableInLogSpace.fst (encProd encUnary encNat)
        (encProd encBits (encList encGate))).restrict _
    have hn_u : ComputableInLogSpace (fun p : LitRewriteInput sufMode => p.val.1.1)
        (encLitRewriteInput sufMode) encUnary :=
      (ComputableInLogSpace.fst encUnary encNat).comp hnk
    have hk_b : ComputableInLogSpace (fun p : LitRewriteInput sufMode => p.val.1.2)
        (encLitRewriteInput sufMode) encNat :=
      (ComputableInLogSpace.snd encUnary encNat).comp hnk
    have hr_bits : ComputableInLogSpace (fun p : LitRewriteInput sufMode => p.val.2.1)
        (encLitRewriteInput sufMode) encBits :=
      ((ComputableInLogSpace.fst encBits (encList encGate)).comp
        (ComputableInLogSpace.snd (encProd encUnary encNat) _)).restrict _
    have hn_le (p : LitRewriteInput sufMode) : p.val.1.1 ≤ (encLitRewriteInput sufMode p).length :=
        by
      simp only [encLitRewriteInput, Function.Embedding.trans_apply,
        Function.Embedding.subtype_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hr_le (p : LitRewriteInput sufMode) :
        p.val.2.1.length ≤ (encLitRewriteInput sufMode p).length := by
      simp only [encLitRewriteInput, Function.Embedding.trans_apply,
        Function.Embedding.subtype_apply, length_encProd, encBits_apply]
      omega
    have hnr_le (p : LitRewriteInput sufMode) :
        p.val.1.1 + p.val.2.1.length ≤ (encLitRewriteInput sufMode p).length := by
      simp only [encLitRewriteInput, Function.Embedding.trans_apply,
        Function.Embedding.subtype_apply, length_encProd, encUnary_apply, List.length_replicate,
        encBits_apply]
      omega
    have hk_len (p : LitRewriteInput sufMode) :
        (encNat p.val.1.2).length ≤ 2 * (Nat.log2 (encLitRewriteInput sufMode p).length + 1) := by
      obtain ⟨_, _, _, _, hk_le⟩ := p.property
      have h1 : p.val.1.2 ≤ (encLitRewriteInput sufMode p).length + 1 := by
        have h1nr := hnr_le p
        omega
      have h2 := length_encNat_le_log2_add_two (j := p.val.1.2)
        (N := (encLitRewriteInput sufMode p).length) h1
      omega
    have hn_sp : ComputableInSpace (fun p : LitRewriteInput sufMode => p.val.1.1)
        (encLitRewriteInput sufMode) encNat
        (fun p => Nat.log2 (encLitRewriteInput sufMode p).length + 1) :=
      ((ComputableInLogSpace.unaryToBinary hn_u).inSpace_of_length_log ⟨1, fun p => by
        rw [one_mul]; exact length_encNat_le_log2 (hn_le p)⟩).mono_le fun _ => Nat.le_succ _
    have hk_sp : ComputableInSpace (fun p : LitRewriteInput sufMode => p.val.1.2)
        (encLitRewriteInput sufMode) encNat
        (fun p => Nat.log2 (encLitRewriteInput sufMode p).length + 1) :=
      (hk_b.inSpace_of_length_log ⟨2, hk_len⟩).mono_le fun _ => Nat.le_succ _
    have hr_sp : ComputableInSpace (fun p : LitRewriteInput sufMode => p.val.2.1.length)
        (encLitRewriteInput sufMode) encNat
        (fun p => Nat.log2 (encLitRewriteInput sufMode p).length + 1) :=
      ((ComputableInLogSpace.unaryToBinary
          (ComputableInLogSpace.bitsLength.comp hr_bits)).inSpace_of_length_log
        ⟨1, fun p => by rw [one_mul]; exact length_encNat_le_log2 (hr_le p)⟩).mono_le
        fun _ => Nat.le_succ _
    open ComputableInSpace in
    have hklen_sp : ComputableInSpace (fun p : LitRewriteInput sufMode => (encNat p.val.1.2).length)
        (encLitRewriteInput sufMode) encNat
        (fun p => Nat.log2 (encLitRewriteInput sufMode p).length + 1) :=
      budget_comp_linear bitsLength_inSpace (hk_sp.of_enc_eq (encC := encBits) fun _ => rfl)
    have hoffR := budget_natAdd
      (budget_natMul (budget_const 2)
        (budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn_sp) (budget_const 1))
          hklen_sp))
      (budget_const 1)
    have hpos0 := budget_natAdd hoffR
      (budget_natAdd (budget_natMul (budget_const 2) hr_sp) (budget_const 1))
    exact encLitRewriteState_mk_budget hn_sp hk_sp hr_sp hoffR hpos0 (budget_const false)
      (budget_const []) (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
  let gateSteps (gs : List (Op × List ℕ)) : ℕ :=
    (gs.map fun g => 2 * (encGate g).length + 3).sum
  let time (p : LitRewriteInput sufMode) : ℕ := gateSteps p.val.2.2 + 1
  have hprefix : ∀ (p : LitRewriteInput sufMode) (pre suf : List (Op × List ℕ)),
      p.val.2.2 = pre ++ suf →
      let w := encLitRewriteInput sufMode p
      let n := p.val.1.1
      let k := p.val.1.2
      let r := p.val.2.1
      let offR := 2 * (2 * n + 1 + (encNat k).length) + 1
      let posEnd := offR + (2 * r.length + 1) + (encList encGate pre).length
      (∀ t < gateSteps pre,
        (litRewriteQM sufMode).halted ((litRewriteQM sufMode).runFrom w (start p) t) = false) ∧
      (∃ opN w0 w1,
        (litRewriteQM sufMode).runFrom w (start p) (gateSteps pre) =
          ⟨n, k, r.length, offR, posEnd, false, [], 0, opN, w0, w1⟩ ∧
        opN ≤ 4 ∧ w0 ≤ 35 * (w.length + 1) ^ 2 ∧ w1 ≤ 35 * (w.length + 1) ^ 2) ∧
      ((List.range (gateSteps pre)).map fun t =>
        (litRewriteQM sufMode).emit
          ((litRewriteQM sufMode).runFrom w (start p) t,
            (litRewriteQM sufMode).read w ((litRewriteQM sufMode).runFrom w (start p) t))).flatten =
        (pre.map fun g =>
          doubled (delimit (encGate
            (g.1, g.2.map (litSubWire (modeProj sufMode n k r)))))).flatten ∧
      (∀ t ≤ gateSteps pre,
        let st := (litRewriteQM sufMode).runFrom w (start p) t
        st.n = n ∧ st.k = k ∧ st.rLen = r.length ∧ st.offR = offR ∧
        st.pos ≤ w.length ∧ st.gateBuf.length ≤ 39 + 8 * Nat.log2 w.length ∧
        st.mode ≤ 2 ∧ st.opNat ≤ 4 ∧
        st.w0 ≤ 35 * (w.length + 1) ^ 2 ∧ st.w1 ≤ 35 * (w.length + 1) ^ 2) := by
    intro p pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro suf _
      have hpos_le : (start p).pos ≤ (encLitRewriteInput sufMode p).length := by
        simp only [start, encLitRewriteInput, Function.Embedding.trans_apply,
          Function.Embedding.subtype_apply, length_encProd, encUnary_apply, List.length_replicate,
          encBits_apply]
        omega
      refine ⟨fun _ h => absurd h (Nat.not_lt_zero _),
        ⟨0, 0, 0, by simp [gateSteps, start], by decide, by omega, by omega⟩,
        by simp [gateSteps], fun t ht => ?_⟩
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      simp only [QueryMachine.runFrom_zero]
      exact ⟨rfl, rfl, rfl, rfl, hpos_le, by simp [start], by dsimp only [start]; omega,
        by dsimp only [start]; omega, by dsimp only [start]; omega, by dsimp only [start]; omega⟩
    | append_singleton pre g ih =>
      intro suf hsplit
      have hsplit' : p.val.2.2 = pre ++ (g :: suf) := by
        simpa only [List.append_assoc, List.singleton_append] using hsplit
      obtain ⟨hpre_nh, ⟨opN, w0, w1, hpre_st, hopN, hw0, hw1⟩, hpre_em, hpre_bd⟩ :=
        ih (g :: suf) hsplit'
      obtain ⟨hg_nh, hg_st, hg_em, hg_bd⟩ :=
        litRewriteQM_scan_gate p hsplit' opN w0 w1 hopN hw0 hw1
      set w := encLitRewriteInput sufMode p
      set n := p.val.1.1
      set k := p.val.1.2
      set r := p.val.2.1
      set offR := 2 * (2 * n + 1 + (encNat k).length) + 1
      set pos0 := offR + (2 * r.length + 1) + (encList encGate pre).length
      set L := (encGate g).length
      have hgs_eq : gateSteps (pre ++ [g]) = gateSteps pre + (2 * L + 3) := by
        simp only [gateSteps, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, L]
      have hpos_eq :
          offR + (2 * r.length + 1) + (encList encGate (pre ++ [g])).length = pos0 + 2 * L + 1 := by
        simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
          length_delimit, pos0, L]; omega
      have hL_bd : L ≤ 39 + 8 * Nat.log2 w.length :=
        (length_encGate_le_of_litRewriteInput p (by rw [hsplit']; simp)).1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [hgs_eq] at ht
        by_cases hlt : t < gateSteps pre
        · exact hpre_nh t hlt
        · rw [show t = gateSteps pre + (t - gateSteps pre) by omega,
            QueryMachine.runFrom_add, hpre_st]
          exact hg_nh (t - gateSteps pre) (by omega)
      · rw [hgs_eq, QueryMachine.runFrom_add, hpre_st, hg_st]
        have hbd_end := hg_bd (2 * L + 3) le_rfl
        rw [hg_st] at hbd_end
        refine ⟨_, _, _, ?_, hbd_end.2.2.2.2.2.2.2.1, hbd_end.2.2.2.2.2.2.2.2.1,
          hbd_end.2.2.2.2.2.2.2.2.2⟩
        rw [hpos_eq]
      · rw [hgs_eq, List.range_add, List.map_append, List.flatten_append, hpre_em,
          List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
        congr 1
        rw [← hg_em]
        simp only [List.map_map, Function.comp_def]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        rw [QueryMachine.runFrom_add, hpre_st]
      · intro t ht
        rw [hgs_eq] at ht
        by_cases hlt : t ≤ gateSteps pre
        · exact hpre_bd t hlt
        · rw [show t = gateSteps pre + (t - gateSteps pre) by omega,
            QueryMachine.runFrom_add, hpre_st]
          have hbd := hg_bd (t - gateSteps pre) (by omega)
          exact ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.1,
            hbd.2.2.2.2.2.1.trans hL_bd, hbd.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.1,
            hbd.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨hq, hn, he, hh, hf⟩ := litRewriteQM_parts_inSpace sufMode
  have hhalt (p : LitRewriteInput sufMode) :
      (litRewriteQM sufMode).halted
        ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p) (start p) (time p)) =
        true := by
    obtain ⟨-, ⟨opN, w0, w1, hst, -⟩, -, -⟩ := hprefix p p.val.2.2 [] (by simp)
    rw [show time p = gateSteps p.val.2.2 + 1 from rfl, QueryMachine.runFrom_succ, hst,
      QueryMachine.step]
    have hpos_len :
        2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1 + (2 * p.val.2.1.length + 1) +
          (encList encGate p.val.2.2).length = (encLitRewriteInput sufMode p).length := by
      simp only [encLitRewriteInput, Function.Embedding.trans_apply,
        Function.Embedding.subtype_apply, length_encProd, encUnary_apply, List.length_replicate,
        encBits_apply]
      omega
    have hnone : (encLitRewriteInput sufMode p)[2 * (2 * p.val.1.1 + 1 +
        (encNat p.val.1.2).length) +
        1 + (2 * p.val.2.1.length + 1) + (encList encGate p.val.2.2).length]? = none :=
      List.getElem?_eq_none (by omega)
    simp only [litRewriteQM, QueryMachine.read, hnone, OfNat.zero_ne_ofNat, decide_false,
      Bool.false_eq_true, ↓reduceIte, decide_true]
  have hpre (p : LitRewriteInput sufMode) (t : ℕ) (ht : t < time p) :
      (litRewriteQM sufMode).halted
          ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p) (start p) t) = false := by
    obtain ⟨hnh, ⟨opN, w0, w1, hst, -⟩, -, -⟩ := hprefix p p.val.2.2 [] (by simp)
    by_cases hlt : t < gateSteps p.val.2.2
    · exact hnh t hlt
    · have : t = gateSteps p.val.2.2 := by dsimp only [time] at ht; omega
      subst this; rw [hst]; rfl
  have hout (p : LitRewriteInput sufMode) :
      (p.val.2.2.map fun g =>
        doubled (delimit (encGate (g.1,
          g.2.map (litSubWire (modeProj sufMode p.val.1.1 p.val.1.2 p.val.2.1)))))).flatten =
      (litRewriteQM sufMode).outputFrom (encLitRewriteInput sufMode p) (start p) (time p) := by
    obtain ⟨-, ⟨opN, w0, w1, hst, -⟩, hem, -⟩ := hprefix p p.val.2.2 [] (by simp)
    rw [QueryMachine.outputFrom, QueryMachine.output_eq_of_not_halted _ _ (hpre p)]
    simp only [litRewriteQM, List.append_nil, time, List.range_succ, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton]
    change _ = ((List.range (gateSteps p.val.2.2)).map fun t =>
      (litRewriteQM sufMode).emit
        ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p) (start p) t,
          (litRewriteQM sufMode).read (encLitRewriteInput sufMode p)
            ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p) (start p) t))).flatten ++
      (litRewriteQM sufMode).emit
        ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p) (start p)
            (gateSteps p.val.2.2),
          (litRewriteQM sufMode).read (encLitRewriteInput sufMode p)
            ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p) (start p)
              (gateSteps p.val.2.2)))
    rw [hem, hst]
    simp [litRewriteQM]
  have hsize : ∃ c, ∀ p : LitRewriteInput sufMode, ∀ t ≤ time p,
      (encLitRewriteState ((litRewriteQM sufMode).runFrom (encLitRewriteInput sufMode p)
        (start p) t)).length ≤ c * (Nat.log2 (encLitRewriteInput sufMode p).length + 1) := by
    refine ⟨200, fun p t ht => ?_⟩
    obtain ⟨-, ⟨opN, w0, w1, hst, hopN, hw0, hw1⟩, -, hbd⟩ := hprefix p p.val.2.2 [] (by simp)
    set w := encLitRewriteInput sufMode p
    have hst_len (s : LitRewriteState) :
        (encLitRewriteState s).length =
          2 * (encNat s.n).length + 1 +
          (2 * (encNat s.k).length + 1 +
          (2 * (encNat s.rLen).length + 1 +
          (2 * (encNat s.offR).length + 1 +
          (2 * (encNat s.pos).length + 1 +
          (2 * 1 + 1 +
          (2 * s.gateBuf.length + 1 +
          (2 * (encNat s.mode).length + 1 +
          (2 * (encNat s.opNat).length + 1 +
          (2 * (encNat s.w0).length + 1 + (encNat s.w1).length))))))))) := by
      simp only [encLitRewriteState_apply, encLitRewriteStateFields, length_encProd, encBool_apply,
        List.length_singleton, encBits_apply]
    have hn_le : p.val.1.1 ≤ w.length := by
      simp only [w, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
        length_encProd, encUnary_apply, List.length_replicate]; omega
    have hr_le : p.val.2.1.length ≤ w.length := by
      simp only [w, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
        length_encProd, encBits_apply]; omega
    have hoff_le : 2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1 ≤ w.length := by
      simp only [w, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
        length_encProd, encUnary_apply, List.length_replicate]; omega
    have hk_le : p.val.1.2 ≤ w.length + 1 := by
      obtain ⟨_, _, _, _, hkl⟩ := p.property
      have hnr : p.val.1.1 + p.val.2.1.length ≤ w.length := by
        simp only [w, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
          length_encProd, encUnary_apply, List.length_replicate, encBits_apply]; omega
      omega
    have h35w : (encNat (35 * (w.length + 1) ^ 2)).length ≤ 2 * Nat.log2 w.length + 8 :=
      length_encNat_35_sq w.length
    have hbd_of (s : LitRewriteState) (h1 : s.n = p.val.1.1) (h2 : s.k = p.val.1.2)
        (h3 : s.rLen = p.val.2.1.length)
        (h4 : s.offR = 2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1)
        (h5 : s.pos ≤ w.length) (h6 : s.gateBuf.length ≤ 39 + 8 * Nat.log2 w.length)
        (h7 : s.mode ≤ 3) (h8 : s.opNat ≤ 4)
        (h9 : s.w0 ≤ 35 * (w.length + 1) ^ 2) (h10 : s.w1 ≤ 35 * (w.length + 1) ^ 2) :
        (encLitRewriteState s).length ≤ 200 * (Nat.log2 w.length + 1) := by
      rw [hst_len, h1, h2, h3, h4]
      have e1 := length_encNat_le_log2 hn_le
      have e2 := length_encNat_le_log2_add_two hk_le
      have e3 := length_encNat_le_log2 hr_le
      have e4 := length_encNat_le_log2 hoff_le
      have e5 := length_encNat_le_log2 h5
      have e7 : (encNat s.mode).length ≤ 2 := (length_encNat_mono h7).trans (by decide)
      have e8 : (encNat s.opNat).length ≤ 3 := (length_encNat_mono h8).trans (by decide)
      have e9 := (length_encNat_mono h9).trans h35w
      have e10 := (length_encNat_mono h10).trans h35w
      omega
    by_cases hlt : t ≤ gateSteps p.val.2.2
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hbd t hlt
      exact hbd_of _ h1 h2 h3 h4 h5 h6 (by omega) h8 h9 h10
    · have : t = gateSteps p.val.2.2 + 1 := by dsimp only [time] at ht; omega
      subst this
      rw [QueryMachine.runFrom_succ, hst, QueryMachine.step]
      have hpos_len :
          2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1 + (2 * p.val.2.1.length + 1) +
            (encList encGate p.val.2.2).length = w.length := by
        simp only [w, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
          length_encProd, encUnary_apply, List.length_replicate, encBits_apply]; omega
      have hnone : w[2 * (2 * p.val.1.1 + 1 + (encNat p.val.1.2).length) + 1 +
          (2 * p.val.2.1.length + 1) + (encList encGate p.val.2.2).length]? = none :=
        List.getElem?_eq_none (by omega)
      simp only [litRewriteQM, QueryMachine.read, hnone, OfNat.zero_ne_ofNat, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact hbd_of _ rfl rfl rfl rfl (by dsimp only; omega) (by simp) le_rfl hopN hw0 hw1
  exact (litRewriteQM sufMode).computableInSpaceFrom hq hn he hh hf time
    (fun p => Nat.log2 (encLitRewriteInput sufMode p).length + 1) hstart hhalt hpre hout
    (fun _ => le_rfl) hsize

/-- Doubled encoding of the prologue gates `[const false, const true, not 0, ..., not (n - 1)]`. -/
private def notPrologueBits (n : ℕ) : List Bool :=
  doubled (delimit (encGate (Op.const false, []))) ++
    doubled (delimit (encGate (Op.const true, []))) ++
    ((List.range n).map fun j => doubled (delimit (encGate (Op.not, [j])))).flatten

private def notPrologueWriterSpec : CircuitValue.WriterSpec where
  countUnit := []
  countEnd :=
    doubled (delimit (encGate (Op.const false, []))) ++
      doubled (delimit (encGate (Op.const true, [])))
  numChunks n := n
  chunk _ j := doubled (delimit (encGate (Op.not, [j])))
  trailer _ := []
  copyBit _ := []

private theorem computableInLogSpace_notPrologueBits :
    ComputableInLogSpace notPrologueBits encUnary encBits := by
  open ComputableInSpace CircuitValue in
  have hin : (fun p => (WriterSpec.encStepIn p).length) ≼ fun p => wBudget p.1 :=
    .of_le_linear 2 0 fun p => by
      simp only [length_encProd, encBool_apply, wBudget]
      enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken hin
  have hn := fst' (snd' hs)
  have hi := snd' (snd' hs)
  have hchunk : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => doubled (delimit (encGate (Op.not, [p.1.2.2]))))
      WriterSpec.encStepIn encBits fun p => wBudget p.1 := by
    have hargs : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => [p.1.2.2])
        WriterSpec.encStepIn (encList encNat) fun p => wBudget p.1 :=
      (budget_comp_linear (ComputableInSpace.delimit encNat) hi).of_enc_eq fun _ => by
        simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]
    have hg := budget_prod (budget_const (encB := encOp) Op.not) hargs
    exact budget_comp_linear doubled_inSpace
      (budget_comp_linear (g := fun g => delimit (encGate g))
        (ComputableInSpace.delimit encGate) hg)
  have hraw : ComputableInLogSpace (fun w : List Bool => notPrologueBits w.length)
      (encDelimited encBits) encBits :=
    notPrologueWriterSpec.computableInLogSpace
      (fun w => by simp [notPrologueBits, notPrologueWriterSpec, WriterSpec.output])
      hn hchunk (budget_const []) PolynomiallyBounded.id
  exact (hraw.comp (computableInLogSpace_delimit encUnary)).congr_fun fun n => by
    simp only [Function.comp_apply, encUnary_apply, List.length_replicate]

private theorem encCircuit_litSubCircuit_eq (sufMode n k : ℕ) (r : List Bool)
    (c : Circuit signature (r.length + sufLen sufMode n k) 1) :
    encCircuit 1 ⟨n, litSubCircuit (modeProj sufMode n k r) c⟩ =
      ((delimit (encUnary n) ++ notPrologueBits n) ++
        (c.code.1.map fun g =>
          doubled (delimit (encGate
            (g.1, g.2.map (litSubWire (modeProj sufMode n k r)))))).flatten) ++
      ([false] ++ delimit (encNat (litSubWire (modeProj sufMode n k r) (c.code.2.headD 0)))) := by
  have houts_eq : c.code.2 = [c.code.2.headD 0] := by simp [Circuit.code]
  have hgs_eq : ∀ gs : List (Op × List ℕ),
      doubled (encList encGate (gs.map fun g =>
          (g.1, g.2.map (litSubWire (modeProj sufMode n k r))))) =
        (gs.map fun g =>
          doubled (delimit (encGate
            (g.1, g.2.map (litSubWire (modeProj sufMode n k r)))))).flatten := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [List.map_cons, encList_cons, doubled_append, List.flatten_cons, ih]
  have hnot_eq : ∀ m : ℕ,
      doubled (encList encGate ((List.range m).map fun j => (Op.not, [j]))) =
        ((List.range m).map fun j => doubled (delimit (encGate (Op.not, [j])))).flatten := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, encList_append,
        encList_cons, encList_nil, List.append_nil, doubled_append, List.flatten_append,
        List.flatten_singleton, ih]
  rw [encCircuit_apply, code_litSubCircuit, encCode, encProd_apply, encProd_apply]
  conv_lhs => rw [houts_eq]
  have hframe_gates :
      delimit (encList encGate
        (([(Op.const false, []), (Op.const true, [])] ++
          (List.range n).map fun j => (Op.not, [j])) ++
          c.code.1.map fun g => (g.1, g.2.map (litSubWire (modeProj sufMode n k r))))) =
        notPrologueBits n ++
        (c.code.1.map fun g =>
          doubled (delimit (encGate
            (g.1, g.2.map (litSubWire (modeProj sufMode n k r)))))).flatten ++
        [false] := by
    rw [delimit_eq_doubled, encList_append, encList_append, encList_cons, encList_cons, encList_nil,
      List.append_nil, doubled_append, doubled_append, doubled_append, hnot_eq, hgs_eq]
    simp only [notPrologueBits, List.append_assoc]
  rw [hframe_gates]
  simp only [List.map_cons, List.map_nil, encList_cons, encList_nil, List.append_nil,
    List.append_assoc]

private theorem litWireBit_tuple_inSpace (sufMode : ℕ) :
    ComputableInSpace
      (fun q : ℕ × ℕ × ℕ × ℕ × Bool => litWireBit sufMode q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encBool)))) encNat
      (fun q => (encProd encNat
        (encProd encNat (encProd encNat (encProd encNat encBool))) q).length) := by
  open ComputableInSpace in
  have h1 := fst encNat (encProd encNat (encProd encNat (encProd encNat encBool)))
  have hr1 := snd encNat (encProd encNat (encProd encNat (encProd encNat encBool)))
  exact litWireBit_inSpace sufMode h1 hr1.fst' hr1.snd'.fst' hr1.snd'.snd'.fst' hr1.snd'.snd'.snd'

private theorem computableInLogSpace_litSubOutWire (sufMode : ℕ)
    {r : ℕ → List Bool} (hr : ComputableInLogSpace r encUnary encBits)
    {k : ℕ → ℕ} (hk : ComputableInLogSpace k encUnary encUnary)
    (hk_le : ∀ n, k n ≤ (r n).length + n + 1)
    {U : ∀ N, Circuit signature N 1}
    (hUN : ComputableInLogSpace
      (fun n => (⟨(r n).length + sufLen sufMode n (k n),
        U ((r n).length + sufLen sufMode n (k n))⟩ : Σ N, Circuit signature N 1))
      encUnary (encCircuit 1))
    (houtW : ComputableInLogSpace
      (fun n => (U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0)
      encUnary encNat) :
    ComputableInLogSpace
      (fun n : ℕ => litSubWire (modeProj sufMode n (k n) (r n))
        ((U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0))
      encUnary encNat := by
  have hlenR : ComputableInLogSpace (fun n => (r n).length) encUnary encUnary :=
    ComputableInLogSpace.bitsLength.comp hr
  have hbit_opt : ComputableInLogSpace
      (fun n : ℕ => (r n)[(U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0]?)
      encUnary (encOption encBool) :=
    computableInLogSpace_bitsGetElem?.comp' (ComputableInLogSpace.pair hr houtW)
  have hbit : ComputableInLogSpace
      (fun n : ℕ => ((r n)[(U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0]?).getD false)
      encUnary encBool :=
    (ComputableInLogSpace.optionGetD false).comp hbit_opt
  have hn_b := ComputableInLogSpace.unaryToBinary ComputableInLogSpace.id
  have hk_b := ComputableInLogSpace.unaryToBinary hk
  have hrLen_b := ComputableInLogSpace.unaryToBinary hlenR
  have htuple := ComputableInLogSpace.pair hn_b
    (ComputableInLogSpace.pair hk_b
      (ComputableInLogSpace.pair hrLen_b (ComputableInLogSpace.pair houtW hbit)))
  obtain ⟨A, d, hlenUN⟩ := hUN.polyBounded_length.exists_le
  obtain ⟨Ar, dr, hlenR_p⟩ := hr.polyBounded_length.exists_le
  have hlen_log : ∃ C, ∀ n : ℕ,
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encBool)))
        (n, k n, (r n).length, (U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0,
          ((r n)[(U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0]?).getD false)).length ≤
      C * (Nat.log2 (encUnary n).length + 1) := by
    set K₁ := Nat.size (Ar + 1) + dr
    set K₂ := Nat.size (A + 1) + d
    set K₃ := Nat.size (Ar + 3) + (dr + 1)
    refine ⟨16 * (K₁ + K₂ + K₃ + 2) + 30, fun n => ?_⟩
    simp only [length_encProd, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate]
    have hr_bd : (r n).length ≤ Ar * (n + 1) ^ dr := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hlenR_p n
    have h1 : (encNat n).length ≤ Nat.log2 n + 1 := length_encNat_le_log2 le_rfl
    have h2 : (encNat (r n).length).length ≤ K₁ * (Nat.log2 n + 1) :=
      (length_encNat_mono (Nat.le_succ _)).trans (length_encNat_succ_le_mul_log2 hr_bd)
    have h3 : (encNat (k n)).length ≤ K₃ * (Nat.log2 n + 1) := by
      have hk_bd : k n ≤ (Ar + 2) * (n + 1) ^ (dr + 1) := by
        have hkn := hk_le n
        have hp1 : (n + 1) ^ dr ≤ (n + 1) ^ (dr + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ dr)
        have hp2 : n + 1 ≤ (n + 1) ^ (dr + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero dr) (n + 1)
        nlinarith
      exact (length_encNat_mono (Nat.le_succ _)).trans (length_encNat_succ_le_mul_log2 hk_bd)
    have h4 : (encNat ((U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0)).length ≤
        (K₂ + 1) * (Nat.log2 n + 1) := by
      have hhead : (U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0 =
          ((U ((r n).length + sufLen sufMode n (k n))).outputs 0).toNat := by simp [Circuit.code]
      rw [hhead]
      have hlt := Wire.toNat_lt ((U ((r n).length + sufLen sufMode n (k n))).outputs 0)
      have hNle := Circuit.le_length_encCircuit (σ := signature) encOp
        (⟨(r n).length + sufLen sufMode n (k n),
          U ((r n).length + sufLen sufMode n (k n))⟩ : Σ N, Circuit signature N 1)
      have hSle := Circuit.size_le_length_encCircuit (σ := signature) encOp
        (⟨(r n).length + sufLen sufMode n (k n),
          U ((r n).length + sufLen sufMode n (k n))⟩ : Σ N, Circuit signature N 1)
      have hUle : (Circuit.encCircuit (σ := signature) encOp 1
          (⟨(r n).length + sufLen sufMode n (k n),
            U ((r n).length + sufLen sufMode n (k n))⟩ : Σ N, Circuit signature N 1)).length ≤
          A * (n + 1) ^ d := by
        simpa only [encUnary_apply, List.length_replicate] using hlenUN n
      have hbound : ((U ((r n).length + sufLen sufMode n (k n))).outputs 0).toNat ≤
          2 * (A * (n + 1) ^ d) := by dsimp only at hNle hSle; omega
      have hstep := length_encNat_succ_le_mul_log2
        (m := ((U ((r n).length + sufLen sufMode n (k n))).outputs 0).toNat) (n := n)
        (C := 2 * A) (d := d) (by nlinarith)
      have hsz : Nat.size (2 * A + 1) ≤ Nat.size (A + 1) + 1 := by
        rw [Nat.size_le]; have := Nat.lt_size_self (A + 1); rw [pow_succ']; omega
      exact (length_encNat_mono (Nat.le_succ _)).trans
        (hstep.trans (Nat.mul_le_mul_right _ (by dsimp only [K₂]; omega)))
    nlinarith
  exact (comp_logSpace_of_length_log htuple hlen_log (litWireBit_tuple_inSpace sufMode)).congr_fun
    fun n => by rw [← List.getD_eq_getElem?_getD, litSubWire_modeProj]

private theorem computableInLogSpace_sufLen_unary (sufMode : ℕ)
    {k : ℕ → ℕ} (hk : ComputableInLogSpace k encUnary encUnary) :
    ComputableInLogSpace (fun n => sufLen sufMode n (k n)) encUnary encUnary := by
  unfold sufLen
  split_ifs
  · exact (ComputableInLogSpace.unaryMulConst 2 ComputableInLogSpace.id).congr_fun fun n =>
      Nat.mul_comm 2 n
  · have h2n : ComputableInLogSpace (fun n : ℕ => 2 * n) encUnary encUnary :=
      (ComputableInLogSpace.unaryMulConst 2 ComputableInLogSpace.id).congr_fun fun n =>
        Nat.mul_comm 2 n
    have h8 : ComputableInLogSpace (fun n : ℕ => 8 * (k n + 1)) encUnary encUnary :=
      (ComputableInLogSpace.unaryMulConst 8
        (ComputableInLogSpace.unaryAdd hk (ComputableInLogSpace.const 1))).congr_fun fun n =>
        Nat.mul_comm 8 (k n + 1)
    have hW := ComputableInLogSpace.unaryAdd h8 (ComputableInLogSpace.const 11)
    exact ComputableInLogSpace.unaryMul h2n hW

private theorem computableInLogSpace_litSubCircuit_family (sufMode : ℕ)
    {r : ℕ → List Bool} (hr : ComputableInLogSpace r encUnary encBits)
    {k : ℕ → ℕ} (hk : ComputableInLogSpace k encUnary encUnary)
    (hk_le : ∀ n, k n ≤ (r n).length + n + 1)
    {U : ∀ N, Circuit signature N 1}
    (hU : ComputableInLogSpace (fun N => (⟨N, U N⟩ : Σ N, Circuit signature N 1))
      encUnary (encCircuit 1)) :
    ComputableInLogSpace
      (fun n => (⟨n, litSubCircuit (modeProj sufMode n (k n) (r n))
        (U ((r n).length + sufLen sufMode n (k n)))⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hlenR : ComputableInLogSpace (fun n => (r n).length) encUnary encUnary :=
    ComputableInLogSpace.bitsLength.comp hr
  have hsuf := computableInLogSpace_sufLen_unary sufMode hk
  have hN := ComputableInLogSpace.unaryAdd hlenR hsuf
  have hUN : ComputableInLogSpace
      (fun n => (⟨(r n).length + sufLen sufMode n (k n),
        U ((r n).length + sufLen sufMode n (k n))⟩ : Σ N, Circuit signature N 1))
      encUnary (encCircuit 1) := hU.comp hN
  have hcode : ComputableInLogSpace
      (fun n => (U ((r n).length + sufLen sufMode n (k n))).code) encUnary encCode :=
    (ComputableInLogSpace.of_dropDelimited
      (f := fun c : Σ N, Circuit signature N 1 => c.2.code)
      (encIn := encCircuit 1) (encOut := encCode) fun c => by
        simp only [encCircuit_apply, encProd_apply, dropDelimited_delimit_append]).comp hUN
  have hgates := (ComputableInLogSpace.fst (encList encGate) (encList encNat)).comp hcode
  have houts := (ComputableInLogSpace.snd (encList encGate) (encList encNat)).comp hcode
  have houtW := (ComputableInLogSpace.listHeadD 0).comp houts
  have hk_b := ComputableInLogSpace.unaryToBinary hk
  have hrwIn : ComputableInLogSpace
      (fun n : ℕ =>
        (⟨((n, k n), r n, (U ((r n).length + sufLen sufMode n (k n))).code.1),
          ⟨(r n).length + sufLen sufMode n (k n),
            U ((r n).length + sufLen sufMode n (k n)), rfl, rfl, hk_le n⟩⟩ :
          LitRewriteInput sufMode))
      encUnary (encLitRewriteInput sufMode) := by
    have hp := ComputableInLogSpace.pair
      (ComputableInLogSpace.pair ComputableInLogSpace.id hk_b)
      (ComputableInLogSpace.pair hr hgates)
    exact hp.congr fun _ => rfl
  have hmid := (computableInLogSpace_litRewriteGatesBody sufMode).comp hrwIn
  have houtW_rew := computableInLogSpace_litSubOutWire sufMode hr hk hk_le hUN houtW
  have hp1 : ComputableInLogSpace (fun n : ℕ => delimit (encUnary n) ++ notPrologueBits n)
      encUnary encBits :=
    ComputableInLogSpace.bitsAppend (ComputableInLogSpace.of_delimit fun _ => rfl)
      computableInLogSpace_notPrologueBits
  have hp2 : ComputableInLogSpace
      (fun n : ℕ => [false] ++ delimit (encNat (litSubWire (modeProj sufMode n (k n) (r n))
        ((U ((r n).length + sufLen sufMode n (k n))).code.2.headD 0))))
      encUnary encBits :=
    ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const [false])
      ((ComputableInLogSpace.of_delimit (encIn := encNat) (encOut := encBits)
        (f := fun m => delimit (encNat m)) fun _ => rfl).comp houtW_rew)
  have hall := ComputableInLogSpace.bitsAppend (ComputableInLogSpace.bitsAppend hp1 hmid) hp2
  exact hall.congr fun n => by
    dsimp only [Function.comp_apply]
    rw [encBits_apply]
    exact encCircuit_litSubCircuit_eq sufMode n (k n) (r n)
      (U ((r n).length + sufLen sufMode n (k n)))

/-- **Logspace-uniform literal-projection closure of `LUniformNC d`**: if `B ∈ LUniformNC d` and
for every length `n` the slice of `A` reduces to `B` via `modeProj sufMode n (k n) (r n)` with
logspace-computable `r` and `k`, then `A ∈ LUniformNC d`. -/
private theorem mem_LUniformNC_of_modeProj {d : ℕ} (sufMode : ℕ)
    {A B : Language Bool} (hB : B ∈ LogspaceUniformNC d)
    {r : ℕ → List Bool} (hr : ComputableInLogSpace r encUnary encBits)
    {k : ℕ → ℕ} (hk : ComputableInLogSpace k encUnary encUnary)
    (hk_le : ∀ n, k n ≤ (r n).length + n + 1)
    (hred : ∀ (n : ℕ) (x : BitString n),
      List.ofFn (litSubEval (modeProj sufMode n (k n) (r n)) x) ∈ B ↔ List.ofFn x ∈ A) :
    A ∈ LogspaceUniformNC d := by
  obtain ⟨U, hUgen, c, hU⟩ := hB
  have hgen_fam : Circuit.IsLogspaceUniform Boolean.encOp fun n =>
      litSubCircuit (modeProj sufMode n (k n) (r n))
        (U ((r n).length + sufLen sufMode n (k n))) :=
    computableInLogSpace_litSubCircuit_family sufMode hr hk hk_le hUgen
  have hN_log := ComputableInLogSpace.unaryAdd
    (ComputableInLogSpace.bitsLength.comp hr)
    (computableInLogSpace_sufLen_unary sufMode hk)
  obtain ⟨AN, dN, hNLen⟩ := hN_log.polyBounded_length.exists_le
  set K := Nat.size (AN + 1) + dN
  have hlog_bound (n : ℕ) :
      Nat.log 2 ((r n).length + sufLen sufMode n (k n)) + 1 ≤ K * (Nat.log 2 n + 1) := by
    have hle : (r n).length + sufLen sufMode n (k n) ≤ AN * (n + 1) ^ dN := by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using hNLen n
    have hlen := length_encNat_succ_le_mul_log2 hle
    have hlg := log2_succ_le_length_encNat ((r n).length + sufLen sufMode n (k n))
    rw [Nat.log2_eq_log_two] at hlg hlen
    exact hlg.trans hlen
  refine ⟨fun n => litSubCircuit (modeProj sufMode n (k n) (r n))
      (U ((r n).length + sufLen sufMode n (k n))), hgen_fam, c * K ^ d + 1, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext j
    fin_cases j
    change (litSubCircuit (modeProj sufMode n (k n) (r n))
      (U ((r n).length + sufLen sufMode n (k n)))).eval interpretation x 0 = A.slice n x
    rw [eval_litSubCircuit]
    have hUs := congrFun ((hU ((r n).length + sufLen sufMode n (k n))).1
      (litSubEval (modeProj sufMode n (k n) (r n)) x)) 0
    simp only [single] at hUs
    rw [hUs, Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
    exact hred n x
  · have hd1 := depth_litSubCircuit_le (modeProj sufMode n (k n) (r n))
      (U ((r n).length + sufLen sufMode n (k n)))
    have hd2 := (hU ((r n).length + sufLen sufMode n (k n))).2
    have hpow : (Nat.log 2 ((r n).length + sufLen sufMode n (k n)) + 1) ^ d ≤
        K ^ d * (Nat.log 2 n + 1) ^ d := by
      calc (Nat.log 2 ((r n).length + sufLen sufMode n (k n)) + 1) ^ d
          ≤ (K * (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left (hlog_bound n) d
        _ = K ^ d * (Nat.log 2 n + 1) ^ d := mul_pow ..
    have h1_le : 1 ≤ (Nat.log 2 n + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have hc := Nat.mul_le_mul_left c hpow
    nlinarith

/-! ### `MonotoneCircuitValue ∈ LUniformNC ↔ P ⊆ LUniformNC` -/

private theorem ofFn_litSubEval_mode0 (n : ℕ) (r : List Bool) (x : BitString n) :
    List.ofFn (litSubEval (modeProj 0 n 0 r) x) =
      r ++ (List.ofFn x).flatMap fun b => [b, !b] := by
  have hlen_flat : ((List.ofFn x).flatMap fun b => [b, !b]).length = 2 * n := by
    have := Monotone.length_railBits (List.ofFn x)
    simp only [Monotone.railBits, List.length_cons, List.length_ofFn] at this
    omega
  refine List.ext_getElem (by simp [sufLen, hlen_flat]) fun i hi1 hi2 => ?_
  rw [List.getElem_ofFn]
  by_cases hir : i < r.length
  · rw [List.getElem_append_left hir]
    simp only [litSubEval, modeProj, ite_eq_left hir, List.getD_eq_getElem _ _ hir]
  · rw [List.getElem_append_right (by omega)]
    have hd : i - r.length < 2 * n := by
      simp only [List.length_ofFn, sufLen, ↓reduceIte] at hi1; omega
    set d := i - r.length
    have hq_lt : d / 2 < n := by omega
    have hflat_getD : ((List.ofFn x).flatMap fun b => [b, !b]).getD d false =
        if d % 2 = 0 then x ⟨d / 2, hq_lt⟩ else !(x ⟨d / 2, hq_lt⟩) := by
      have hq_len : d / 2 < (List.ofFn x).length := by simpa only [List.length_ofFn] using hq_lt
      have hrb := Monotone.getD_railBits_true (List.ofFn x) hq_len
      have hrbF := Monotone.getD_railBits_false (List.ofFn x) hq_len
      have hgetX : (List.ofFn x).getD (d / 2) false = x ⟨d / 2, hq_lt⟩ := by
        rw [List.getD_eq_getElem _ _ hq_len, List.getElem_ofFn]
      simp only [Monotone.railBits, Monotone.railWire, ↓reduceIte, Bool.false_eq_true,
        List.getD_cons_succ, hgetX] at hrb hrbF
      rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
      · rw [ite_eq_left hmod]
        conv_lhs => rw [show d = 2 * (d / 2) by omega]
        exact hrb
      · rw [ite_eq_right (by omega)]
        conv_lhs => rw [show d = 2 * (d / 2) + 1 by omega]
        exact hrbF
    rw [← List.getD_eq_getElem _ false (by omega), hflat_getD]
    have hq_lt' : (i - r.length) / 2 < n := hq_lt
    simp only [litSubEval, modeProj, ite_eq_right hir, sufProj, ↓reduceIte, dite_eq_left hq_lt']
    dsimp only [d]
    rcases Nat.mod_two_eq_zero_or_one (i - r.length) with hmod | hmod <;> simp [hmod]

/-- **`MonotoneCircuitValue ∈ LUniformNC d ↔ P ⊆ LUniformNC d`** for every depth exponent `d`. -/
theorem MonotoneCircuitValue.image_mem_LUniformNC_iff_P_subset (d : ℕ) :
    (encMonotoneCircuitValue '' MonotoneCircuitValue : Language Bool) ∈ LogspaceUniformNC d ↔
      ∀ {A : Set (List Bool)}, A ∈ @P _ encBits → (A : Language Bool) ∈ LogspaceUniformNC d := by
  constructor
  · intro hMCV A hA
    obtain ⟨f, hfpoly, hAf⟩ := hA
    obtain ⟨t, _, ht, -, kTM, State, hfin, tm, htm⟩ := hfpoly
    have := Fintype.ofFinite State
    classical
    obtain ⟨C, deg, htle⟩ := polynomiallyBounded_iff_le.mp ht
    let pref (n : ℕ) : List Bool :=
      delimit (undelimit (encMonotoneCircuitValue
        (MonotoneCircuitValue.dualTableauInstance tm C deg (encUnary n)))) ++ [true]
    have hpref : ComputableInLogSpace pref encUnary encBits := by
      have hinst : ComputableInLogSpace
          (fun n : ℕ => encMonotoneCircuitValue
            (MonotoneCircuitValue.dualTableauInstance tm C deg (encUnary n)))
          encUnary encBits :=
        ((MonotoneCircuitValue.computableInLogSpace_dualTableauInstance tm C deg).comp
          (computableInLogSpace_delimit encUnary)).congr fun _ => rfl
      have hfr := (ComputableInLogSpace.of_delimit (encIn := encBits) (encOut := encBits)
        (f := delimit) fun _ => rfl).comp
        ((ComputableInLogSpace.of_undelimit (encIn := encBits) (encOut := encBits)
          (f := undelimit) fun _ => rfl).comp hinst)
      exact ComputableInLogSpace.bitsAppend hfr (ComputableInLogSpace.const [true])
    refine mem_LUniformNC_of_modeProj 0 hMCV hpref (ComputableInLogSpace.const 0)
      (fun _ => Nat.zero_le _) fun n x => ?_
    rw [ofFn_litSubEval_mode0]
    have hword : pref n ++ (List.ofFn x).flatMap (fun b => [b, !b]) =
        encMonotoneCircuitValue
          (MonotoneCircuitValue.dualTableauInstance tm C deg (List.ofFn x)) := by
      have hlen_u : (encUnary n).length = n := by simp [encUnary_apply]
      have hlen_x : (List.ofFn x).length = n := List.length_ofFn
      have hunf (w : List Bool) :
          delimit (undelimit (encMonotoneCircuitValue
            (MonotoneCircuitValue.dualTableauInstance tm C deg w))) =
          delimit (encCircuit 1 ⟨2 * w.length + 1,
            (Monotone.dualRail (Tableau.circuit tm w.length
              (CircuitValue.timeBound C deg w.length))).mapOp Monotone.toDeMorgan⟩) := by
        rw [encMonotoneCircuitValue_apply, encCircuitValue_apply, MonotoneCircuitValue.toDeMorgan,
          encProd_apply, undelimit_delimit_append]
        rfl
      have hsig : ∀ m₁ m₂, m₁ = m₂ →
          delimit (encCircuit 1 ⟨2 * m₁ + 1,
            (Monotone.dualRail (Tableau.circuit tm m₁
              (CircuitValue.timeBound C deg m₁))).mapOp Monotone.toDeMorgan⟩) =
          delimit (encCircuit 1 ⟨2 * m₂ + 1,
            (Monotone.dualRail (Tableau.circuit tm m₂
              (CircuitValue.timeBound C deg m₂))).mapOp Monotone.toDeMorgan⟩) :=
        fun _ _ h => h ▸ rfl
      have hinput : List.ofFn
          (MonotoneCircuitValue.dualTableauInstance tm C deg (List.ofFn x)).input =
          true :: (List.ofFn x).flatMap fun b => [b, !b] := by
        change List.ofFn (Monotone.railBitString fun i : Fin (List.ofFn x).length =>
          (List.ofFn x)[i]) = _
        have hself : List.ofFn (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i]) =
            List.ofFn x := List.ofFn_getElem
        rw [Monotone.ofFn_railBitString, hself]
        rfl
      dsimp only [pref]
      rw [hunf (encUnary n), hsig _ _ (hlen_u.trans hlen_x.symm), List.append_assoc,
        List.singleton_append]
      rw [encMonotoneCircuitValue_apply, encCircuitValue_apply, MonotoneCircuitValue.toDeMorgan,
        encProd_apply, encBits_apply, hinput, encCircuit_apply]
      rfl
    change pref n ++ (List.ofFn x).flatMap (fun b => [b, !b]) ∈
        encMonotoneCircuitValue '' MonotoneCircuitValue ↔ List.ofFn x ∈ A
    rw [hword, encMonotoneCircuitValue.injective.mem_set_image,
      MonotoneCircuitValue.mem_dualTableauInstance_iff, mem_CircuitValue, hAf (List.ofFn x)]
    simp only [CircuitValue.tableauInstance]
    have hev := CircuitValue.eval_tableau_of_computesFun tm C deg htm htle (List.ofFn x)
    simp only [encBits_apply] at hev
    rw [hev]
  · intro h
    exact h MonotoneCircuitValue.image_mem_P

/-- **`MonotoneCircuitValue ∈ LUniformNCAll ↔ P ⊆ LUniformNCAll`**. -/
theorem MonotoneCircuitValue.image_mem_LUniformNCAll_iff_P_subset :
    (encMonotoneCircuitValue '' MonotoneCircuitValue : Language Bool) ∈ LogspaceUniformNCAll ↔
      ∀ {A : Set (List Bool)}, A ∈ @P _ encBits → (A : Language Bool) ∈ LogspaceUniformNCAll := by
  constructor
  · intro hMCV A hA
    obtain ⟨d, hd⟩ := mem_LogspaceUniformNCAll.mp hMCV
    exact mem_LogspaceUniformNCAll.mpr
      ⟨d, (MonotoneCircuitValue.image_mem_LUniformNC_iff_P_subset d).mp hd hA⟩
  · intro h
    exact h MonotoneCircuitValue.image_mem_P

/-! ### Fixed-width linked Horn CNF and `HornSAT` / `DualHornSAT` `LUniformNC` bridges -/

/-- Exact wire-number bound `2 * n + 1 + 2 * Tableau.numGates kTM State (timeBound C deg n)` for
the dual-rail tableau circuit on inputs of length `n`. -/
private def dualWireBound (kTM : ℕ) (State : Type) [Fintype State] (C deg n : ℕ) : ℕ :=
  2 * n + 1 + 2 * Tableau.numGates kTM State (CircuitValue.timeBound C deg n)

/-- Fixed-width bit-width parameter `k = Nat.size (dualWireBound ...)`, ensuring `2^k` exceeds
every wire of `dualTableauInstance` and `2^k + m` has exact bit-length `k + 1` for all
`m < 2 * n`. -/
private def dualShiftExp (kTM : ℕ) (State : Type) [Fintype State] (C deg n : ℕ) : ℕ :=
  Nat.size (dualWireBound kTM State C deg n)

/-- Link clauses `[(2^k + m, false), (m + 1, true)]` for `m = 0, ..., 2 * n - 1`. -/
private def linkClauses (kTM : ℕ) (State : Type) [Fintype State] (C deg n : ℕ) : CNF ℕ :=
  (List.range (2 * n)).map fun m =>
    [(2 ^ dualShiftExp kTM State C deg n + m, false), (m + 1, true)]

/-- Fixed-width input unit clauses `[(2^k + m, bit_m)]` (`pol = true` for HornSAT, `false` for
DualHornSAT via `CNF.flip`). -/
private def shiftedInputClauses (k : ℕ) (w : List Bool) : CNF ℕ :=
  (List.range (2 * w.length)).map fun m =>
    [(2 ^ k + m, if m % 2 = 0 then w.getD (m / 2) false else !(w.getD (m / 2) false))]

/-- Prefix of the fixed-width linked Horn formula, depending only on `n = |w|`. -/
private noncomputable def linkedHornPrefix {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg n : ℕ) : CNF ℕ :=
  let inst := MonotoneCircuitValue.dualTableauInstance tm C deg (encUnary n)
  HornSAT.gateClauses inst.arity (inst.circuit.mapOp Monotone.toDeMorgan).code.1 ++
    [[((inst.circuit.outputs 0).toNat, false)], [(0, true)]] ++
    linkClauses kTM State C deg n

/-- Full linked Horn formula on input `w`, equal to `linkedHornPrefix ++ shiftedInputClauses`. -/
private noncomputable def linkedHornCNF {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg : ℕ) (w : List Bool) : CNF ℕ :=
  linkedHornPrefix tm C deg w.length ++
    shiftedInputClauses (dualShiftExp kTM State C deg w.length) w

private theorem isHorn_linkedHornCNF {kTM : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM kTM Bool State) (C deg : ℕ) (w : List Bool) :
    (linkedHornCNF tm C deg w).IsHorn := by
  intro c hc
  simp only [linkedHornCNF, linkedHornPrefix, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ((hc | rfl | rfl) | hc) | hc
  · exact HornSAT.isHorn_gateClauses _ _ c hc
  · simp [Clause.IsHorn]
  · simp [Clause.IsHorn]
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hc
    simp [Clause.IsHorn]
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hc
    split_ifs <;> cases w.getD (m / 2) false <;> simp [Clause.IsHorn]

private theorem size_tableau_circuit {kTM : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM kTM Bool State) (n T : ℕ) :
    (Tableau.circuit tm n T).size = Tableau.numGates kTM State T := by
  rw [← Circuit.length_code_fst, Tableau.code_circuit, Tableau.gates]
  simp

private theorem dualTableauInstance_outputs_eq {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg : ℕ)
    {w₁ w₂ : List Bool} (h : w₁.length = w₂.length) :
    ((MonotoneCircuitValue.dualTableauInstance tm C deg w₁).circuit.outputs 0).toNat =
    ((MonotoneCircuitValue.dualTableauInstance tm C deg w₂).circuit.outputs 0).toNat :=
  congrArg (fun m => ((Monotone.dualRail (Tableau.circuit tm m
    (CircuitValue.timeBound C deg m))).outputs 0).toNat) h

private theorem dualTableauInstance_code_eq {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg : ℕ)
    {w₁ w₂ : List Bool} (h : w₁.length = w₂.length) :
    ((MonotoneCircuitValue.dualTableauInstance tm C deg w₁).circuit.mapOp
      Monotone.toDeMorgan).code =
    ((MonotoneCircuitValue.dualTableauInstance tm C deg w₂).circuit.mapOp
      Monotone.toDeMorgan).code :=
  congrArg (fun m => ((Monotone.dualRail (Tableau.circuit tm m
    (CircuitValue.timeBound C deg m))).mapOp Monotone.toDeMorgan).code) h

private theorem linkedHornCNF_sat_iff_aux (inst : MonotoneCircuitValueInstance)
    (w : List Bool) (k : ℕ) (harity : inst.arity = 2 * w.length + 1)
    (hofFn_in : List.ofFn inst.input = Monotone.railBits w)
    (hS_gt : inst.arity + inst.circuit.size < 2 ^ k) :
    (HornSAT.gateClauses inst.arity (inst.circuit.mapOp Monotone.toDeMorgan).code.1 ++
        [[((inst.circuit.outputs 0).toNat, false)], [(0, true)]] ++
        ((List.range (2 * w.length)).map fun m => [(2 ^ k + m, false), (m + 1, true)]) ++
        shiftedInputClauses k w).Satisfiable ↔
      inst ∉ MonotoneCircuitValue := by
  set n := w.length
  set S := 2 ^ k
  set gates := (inst.circuit.mapOp Monotone.toDeMorgan).code.1
  set out := (inst.circuit.outputs 0).toNat
  set val : ℕ → Bool :=
    fun v => (evalCode Boolean.interpretation false (List.ofFn inst.input) gates).getD v false
  have hmem_mcv : inst ∈ MonotoneCircuitValue ↔ val out = true := by
    rw [MonotoneCircuitValue.mem_iff_toDeMorgan_mem, mem_CircuitValue]
    simp only [MonotoneCircuitValue.toDeMorgan]
    rw [Circuit.eval_eq_evalOutput]; rfl
  have hinp_getD (m : ℕ) (hm : m < 2 * n) :
      (List.ofFn inst.input).getD (m + 1) false =
        if m % 2 = 0 then w.getD (m / 2) false else !(w.getD (m / 2) false) := by
    have hq : m / 2 < n := by omega
    have hrbT := Monotone.getD_railBits_true w hq
    have hrbF := Monotone.getD_railBits_false w hq
    rw [hofFn_in]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · rw [ite_eq_left hmod]
      simpa only [Monotone.railWire, ↓reduceIte, show 2 * (m / 2) + 1 = m + 1 by omega] using hrbT
    · rw [ite_eq_right (by omega)]
      simpa only [Monotone.railWire, Bool.false_eq_true, ↓reduceIte,
        show 2 * (m / 2) + 2 = m + 1 by omega] using hrbF
  rw [hmem_mcv]
  constructor
  · rintro ⟨σ, hσ⟩ htrue
    simp only [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨⟨⟨hgates, hdeny_zero⟩, hlinks⟩, hsuf⟩ := hσ
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hdeny_zero
    have hcl_deny : σ out = false := by
      obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp hdeny_zero.1
      rwa [List.mem_singleton.mp hl] at hlσ
    have hcl_zero : σ 0 = true := by
      obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp hdeny_zero.2
      rwa [List.mem_singleton.mp hl] at hlσ
    have hinp : ∀ i < inst.arity, (List.ofFn inst.input).getD i false = true → σ i = true := by
      intro i hi hbi
      rcases i with _ | m
      · exact hcl_zero
      · have hm : m < 2 * n := by omega
        rw [hinp_getD m hm] at hbi
        have hmem_s : [(S + m, true)] ∈ shiftedInputClauses k w := by
          refine List.mem_map.mpr ⟨m, List.mem_range.mpr hm, ?_⟩
          simp only [S, hbi]
        have hσS : σ (S + m) = true := by
          have h := (CNF.eval_eq_true_iff σ _).mp hsuf _ hmem_s
          obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp h
          rwa [List.mem_singleton.mp hl] at hlσ
        have hmem_l : [(S + m, false), (m + 1, true)] ∈
            (List.range (2 * n)).map fun m => [(S + m, false), (m + 1, true)] :=
          List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
        have h := (CNF.eval_eq_true_iff σ _).mp hlinks _ hmem_l
        obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ _).mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact Bool.noConfusion (hσS.symm.trans hlσ)
        · exact hlσ
    have hσ_out : σ out = true :=
      HornSAT.eval_le_of_gateClauses_eval (List.length_ofFn (f := inst.input)) hgates hinp out
        (Wire.toNat_lt (inst.circuit.outputs 0)) htrue
    exact Bool.noConfusion (hσ_out.symm.trans hcl_deny)
  · intro hfalse
    let σ (v : ℕ) : Bool :=
      if v < S then val v else if v - S < 2 * n then val (v - S + 1) else false
    have hσ_lt {v : ℕ} (hv : v < S) : σ v = val v := ite_eq_left hv
    have hσ_add {m : ℕ} (hm : m < 2 * n) : σ (S + m) = val (m + 1) := by
      have h1 : ¬ (S + m < S) := by omega
      simp only [σ, h1, ↓reduceIte, Nat.add_sub_cancel_left, hm]
    refine ⟨σ, ?_⟩
    simp only [CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have hge := HornSAT.gateClauses_eval_of_evalCode (c := inst.circuit)
        (List.length_ofFn (f := inst.input))
      refine (CNF.eval_eq_true_iff σ _).mpr fun cl hcl => ?_
      have hsat := (CNF.eval_eq_true_iff val _).mp hge cl hcl
      obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff val cl).mp hsat
      have hl_lt : l.1 < S := by
        obtain ⟨⟨g, wire⟩, hgw, hclg⟩ := List.mem_flatMap.mp hcl
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hgw
        have hj' : j < gates.length := by simpa only [List.length_zipIdx] using hj
        have hgw_eq : (g, wire) = (gates[j], inst.arity + j) := by
          rw [← hget, List.getElem_zipIdx]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgw_eq
        have hcode := (inst.circuit.mapOp Monotone.toDeMorgan).isCodeFrom_code
        obtain ⟨har, hwires⟩ := hcode.getElem j hj'
        have hlen_g : gates.length = inst.circuit.size :=
          Circuit.length_code_fst (inst.circuit.mapOp Monotone.toDeMorgan)
        rcases hgj : gates[j] with ⟨op, args⟩
        rw [hgj] at har hwires hclg
        dsimp only at har hwires
        cases op with
        | const b =>
          simp only [HornSAT.gateClausesOf, List.mem_singleton] at hclg
          subst hclg; rw [List.mem_singleton.mp hl]; omega
        | not => simp [HornSAT.gateClausesOf] at hclg
        | and =>
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp har
          have ha : a < inst.arity + j := by
            simpa only [Nat.add_zero] using hwires a (by simp)
          have hb : b < inst.arity + j := by
            simpa only [Nat.add_zero] using hwires b (by simp)
          simp only [HornSAT.gateClausesOf, List.getD_cons_zero, List.getD_cons_succ,
            List.mem_singleton] at hclg
          subst hclg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> omega
        | or =>
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp har
          have ha : a < inst.arity + j := by
            simpa only [Nat.add_zero] using hwires a (by simp)
          have hb : b < inst.arity + j := by
            simpa only [Nat.add_zero] using hwires b (by simp)
          simp only [HornSAT.gateClausesOf, List.getD_cons_zero, List.getD_cons_succ,
            List.mem_cons, List.not_mem_nil, or_false] at hclg
          rcases hclg with rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
             rcases hl with rfl | rfl <;> omega)
      exact (Clause.eval_eq_true_iff σ cl).mpr ⟨l, hl, (hσ_lt hl_lt).trans hlv⟩
    · refine (CNF.eval_eq_true_iff σ _).mpr fun cl hcl => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl
      · refine (Clause.eval_eq_true_iff σ _).mpr ⟨(out, false), List.mem_singleton_self _, ?_⟩
        rw [hσ_lt ((Wire.toNat_lt (inst.circuit.outputs 0)).trans hS_gt)]
        exact Bool.eq_false_iff.mpr hfalse
      · refine (Clause.eval_eq_true_iff σ _).mpr ⟨(0, true), List.mem_singleton_self _, ?_⟩
        rw [hσ_lt (by omega)]
        change (evalCode Boolean.interpretation false (List.ofFn inst.input) gates).getD 0 false =
          true
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hofFn_in, Monotone.length_railBits]; omega),
          hofFn_in]
        exact Monotone.getD_railBits_zero w
    · refine (CNF.eval_eq_true_iff σ _).mpr fun cl hcl => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcl
      have hm' : m < 2 * n := List.mem_range.mp hm
      have hm1_lt : m + 1 < S := by omega
      refine (Clause.eval_eq_true_iff σ _).mpr ?_
      cases hv : val (m + 1)
      · exact ⟨(S + m, false), by simp, (hσ_add hm').trans hv⟩
      · exact ⟨(m + 1, true), by simp, (hσ_lt hm1_lt).trans hv⟩
    · refine (CNF.eval_eq_true_iff σ _).mpr fun cl hcl => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcl
      have hm' : m < 2 * n := List.mem_range.mp hm
      refine (Clause.eval_eq_true_iff σ _).mpr ⟨(S + m, _), List.mem_singleton_self _, ?_⟩
      rw [hσ_add hm']
      change (evalCode Boolean.interpretation false
        (List.ofFn inst.input) gates).getD (m + 1) false = _
      have hm1_len : m + 1 < (List.ofFn inst.input).length := by
        rw [hofFn_in, Monotone.length_railBits]; omega
      rw [getD_evalCode_of_lt _ _ _ _ hm1_len, hinp_getD m hm']

private theorem linkedHornCNF_mem_HornSAT_iff {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg : ℕ) (w : List Bool) :
    linkedHornCNF tm C deg w ∈ HornSAT ↔
      MonotoneCircuitValue.dualTableauInstance tm C deg w ∉ MonotoneCircuitValue := by
  change (linkedHornCNF tm C deg w).IsHorn ∧ (linkedHornCNF tm C deg w).Satisfiable ↔ _
  rw [and_iff_right (isHorn_linkedHornCNF tm C deg w)]
  have hlen_u : (encUnary w.length).length = w.length := by simp [encUnary_apply]
  have hcirc_eq := congrArg Prod.fst (dualTableauInstance_code_eq tm C deg hlen_u)
  have hout_eq := dualTableauInstance_outputs_eq tm C deg hlen_u
  have harity_eq :
      (MonotoneCircuitValue.dualTableauInstance tm C deg (encUnary w.length)).arity =
      (MonotoneCircuitValue.dualTableauInstance tm C deg w).arity := by
    simp only [MonotoneCircuitValue.dualTableauInstance, hlen_u]
  have hform : linkedHornCNF tm C deg w =
      HornSAT.gateClauses (MonotoneCircuitValue.dualTableauInstance tm C deg w).arity
        ((MonotoneCircuitValue.dualTableauInstance tm C deg w).circuit.mapOp
          Monotone.toDeMorgan).code.1 ++
        [[(((MonotoneCircuitValue.dualTableauInstance tm C deg w).circuit.outputs 0).toNat, false)],
          [(0, true)]] ++
        ((List.range (2 * w.length)).map fun m =>
          [(2 ^ dualShiftExp kTM State C deg w.length + m, false), (m + 1, true)]) ++
        shiftedInputClauses (dualShiftExp kTM State C deg w.length) w := by
    unfold linkedHornCNF linkedHornPrefix linkClauses
    dsimp only
    rw [hcirc_eq, hout_eq, harity_eq]
  rw [hform]
  refine linkedHornCNF_sat_iff_aux (MonotoneCircuitValue.dualTableauInstance tm C deg w) w
    (dualShiftExp kTM State C deg w.length) rfl ?_ ?_
  · change List.ofFn (Monotone.railBitString fun i : Fin w.length => w[i]) = _
    have hself : List.ofFn (fun i : Fin w.length => w[i]) = w := List.ofFn_getElem
    rw [Monotone.ofFn_railBitString, hself]
  · have hsz : (MonotoneCircuitValue.dualTableauInstance tm C deg w).circuit.size =
        2 * Tableau.numGates kTM State (CircuitValue.timeBound C deg w.length) := by
      change (Monotone.dualRail (Tableau.circuit tm w.length
        (CircuitValue.timeBound C deg w.length))).size = _
      rw [Monotone.size_dualRail, size_tableau_circuit]
    have hlt : dualWireBound kTM State C deg w.length <
        2 ^ dualShiftExp kTM State C deg w.length := Nat.lt_size_self _
    dsimp only [dualWireBound] at hlt
    have har : (MonotoneCircuitValue.dualTableauInstance tm C deg w).arity = 2 * w.length + 1 := rfl
    omega

private theorem twoPow_size_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {v : α → ℕ} (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => 2 ^ Nat.size (v x)) encIn encNat Bs := by
  open ComputableInSpace in
  have hsz : ComputableInSpace (fun x => Nat.size (v x)) encIn encNat Bs :=
    (budget_comp_linear bitsLength_inSpace (hv.of_enc_eq (encC := encBits) fun _ => rfl)).of_enc_eq
      fun x => congrArg encNat (Nat.size_eq_bits_len (v x)).symm
  have hstep : ComputableInSpace (fun a : ℕ => 2 * a) encNat encNat fun a => (encNat a).length :=
    budget_natMul (budget_const 2) (budget_id (.refl _))
  have hiter_eq : ∀ j : ℕ, (fun a => 2 * a)^[j] 1 = 2 ^ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have hsz_pow (m : ℕ) : (encNat (2 ^ m)).length = m + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
  have hiter := budget_iterate hsz (budget_const 1) hstep (B := fun x => (encNat (v x)).length + 1)
    (fun x j hj => by
      rw [hiter_eq]
      have hpow : 2 ^ j ≤ 2 ^ Nat.size (v x) := Nat.pow_le_pow_right two_pos hj
      refine (length_encNat_mono hpow).trans ?_
      rw [hsz_pow, encNat_apply, Nat.size_eq_bits_len])
    (by
      obtain ⟨c, hc⟩ := hv.length_le
      exact ⟨c + 1, fun x => by have := hc x; simp only at this ⊢; nlinarith⟩)
  exact hiter.of_enc_eq fun x => by rw [hiter_eq]

private theorem computableInLogSpace_dualShiftExp (kTM : ℕ) (State : Type) [Fintype State]
    (C deg : ℕ) :
    ComputableInLogSpace (dualShiftExp kTM State C deg) encUnary encUnary := by
  have hpow : ComputableInLogSpace (fun n => C * (n + 1) ^ deg) encUnary encUnary :=
    (ComputableInLogSpace.unaryMulConst C
      (ComputableInLogSpace.unaryPowConst deg
        (ComputableInLogSpace.unaryAdd ComputableInLogSpace.id
          (ComputableInLogSpace.const 1)))).congr_fun fun n => Nat.mul_comm C _
  have htime : ComputableInLogSpace (fun n => CircuitValue.timeBound C deg n) encUnary encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryAdd hpow ComputableInLogSpace.id)
      (ComputableInLogSpace.const 1)
  have hnumG : ComputableInLogSpace
      (fun n => Tableau.numGates kTM State (CircuitValue.timeBound C deg n)) encUnary encUnary := by
    have h2t : ComputableInLogSpace
        (fun n => 2 * CircuitValue.timeBound C deg n) encUnary encUnary :=
      (ComputableInLogSpace.unaryMulConst 2 htime).congr_fun fun n => Nat.mul_comm 2 _
    have hnumCols : ComputableInLogSpace
        (fun n => Tableau.numCols (CircuitValue.timeBound C deg n)) encUnary encUnary :=
      ComputableInLogSpace.unaryAdd h2t (ComputableInLogSpace.const 1)
    have hglob : ComputableInLogSpace
        (fun n => Tableau.globStart kTM (CircuitValue.timeBound C deg n)) encUnary encUnary :=
      ComputableInLogSpace.unaryMulConst (Tableau.scanWidth kTM) hnumCols
    have hgf : ComputableInLogSpace
        (fun n => Tableau.gfStart kTM State (CircuitValue.timeBound C deg n)) encUnary encUnary :=
      ComputableInLogSpace.unaryAdd hglob
        (ComputableInLogSpace.const (Tableau.globWidth kTM State))
    have hcol : ComputableInLogSpace
        (fun n => Tableau.colStart kTM State (CircuitValue.timeBound C deg n)) encUnary encUnary :=
      ComputableInLogSpace.unaryAdd hgf
        (ComputableInLogSpace.const (Tableau.gfWidth State))
    have hcolMul : ComputableInLogSpace
        (fun n => Tableau.numCols (CircuitValue.timeBound C deg n) * Tableau.colWidth kTM)
        encUnary encUnary :=
      ComputableInLogSpace.unaryMulConst (Tableau.colWidth kTM) hnumCols
    have hblock : ComputableInLogSpace
        (fun n => Tableau.blockSize kTM State (CircuitValue.timeBound C deg n)) encUnary encUnary :=
      ComputableInLogSpace.unaryAdd hcol hcolMul
    exact ComputableInLogSpace.unaryAdd (ComputableInLogSpace.const 2)
      (ComputableInLogSpace.unaryMul
        (ComputableInLogSpace.unaryAdd htime (ComputableInLogSpace.const 1)) hblock)
  have h2n : ComputableInLogSpace (fun n : ℕ => 2 * n) encUnary encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 ComputableInLogSpace.id).congr_fun fun n =>
      Nat.mul_comm 2 n
  have h2g : ComputableInLogSpace
      (fun n => 2 * Tableau.numGates kTM State (CircuitValue.timeBound C deg n))
      encUnary encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hnumG).congr_fun fun n => Nat.mul_comm 2 _
  have hwb : ComputableInLogSpace (dualWireBound kTM State C deg) encUnary encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryAdd h2n (ComputableInLogSpace.const 1)) h2g
  exact ComputableInLogSpace.unarySize hwb

private theorem computableInLogSpace_linkClauses (kTM : ℕ) (State : Type) [Fintype State]
    (C deg : ℕ) :
    ComputableInLogSpace (linkClauses kTM State C deg) encUnary encCNF := by
  let S : CircuitValue.WriterSpec :=
    { countUnit := []
      countEnd := []
      numChunks n := 2 * n
      chunk n m := encCNF [[(2 ^ dualShiftExp kTM State C deg n + m, false), (m + 1, true)]]
      trailer _ := []
      copyBit _ := [] }
  open ComputableInSpace CircuitValue in
  have hin : (fun p => (WriterSpec.encStepIn p).length) ≼ fun p => wBudget p.1 :=
    .of_le_linear 2 0 fun p => by
      simp only [length_encProd, encBool_apply, wBudget]
      enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken hin
  have hn := fst' (snd' hs)
  have hm := snd' (snd' hs)
  have hwb : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => dualWireBound kTM State C deg p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    budget_natAdd
      (budget_natAdd (budget_natMul (budget_const 2) hn) (budget_const 1))
      (budget_natMul (budget_const 2)
        (numGates_inSpace (k := kTM) (State := State) (timeBound_inSpace C deg hn)))
  have h2k := twoPow_size_inSpace hwb
  have hchunk : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => S.chunk p.1.2.1 p.1.2.2)
      WriterSpec.encStepIn encBits fun p => wBudget p.1 :=
    encBinaryClause_inSpace (budget_natAdd h2k hm) (budget_const false)
      (budget_natSucc hm) (budget_const true)
  have hpoly : PolynomiallyBounded S.numChunks := by
    change PolynomiallyBounded fun n => 2 * n
    fun_prop
  have hraw : ComputableInLogSpace (fun w : List Bool => linkClauses kTM State C deg w.length)
      (encDelimited encBits) encCNF :=
    S.computableInLogSpace
      (fun w => by
        simp only [S, WriterSpec.output, List.flatten_replicate_nil, List.nil_append,
          List.append_nil, linkClauses]
        have hcp : w.flatMap (fun _ => ([] : List Bool)) = [] :=
          List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
        rw [hcp, List.append_nil]
        change (List.map (fun m => [(2 ^ dualShiftExp kTM State C deg w.length + m, false),
            (m + 1, true)]) (List.range (2 * w.length))).flatMap
            (delimit ∘ encList (encProd encNat encBool)) =
          (List.map (fun m => encCNF [[(2 ^ dualShiftExp kTM State C deg w.length + m, false),
            (m + 1, true)]]) (List.range (2 * w.length))).flatten
        rw [List.flatMap_map, List.flatten_eq_flatMap, List.flatMap_map]
        refine List.flatMap_congr fun m _ => ?_
        simp only [Function.comp_apply, id_eq, encCNF, encList_cons, encList_nil, List.append_nil])
      (budget_natMul (budget_const 2) hn) hchunk (budget_const []) hpoly
  exact (hraw.comp (computableInLogSpace_delimit encUnary)).congr_fun fun n => by
    simp only [Function.comp_apply, encUnary_apply, List.length_replicate]

private theorem computableInLogSpace_linkedHornPrefix {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg : ℕ) :
    ComputableInLogSpace (linkedHornPrefix tm C deg) encUnary encCNF := by
  have hinst : ComputableInLogSpace
      (fun n : ℕ => MonotoneCircuitValue.dualTableauInstance tm C deg (encUnary n))
      encUnary encMonotoneCircuitValue :=
    (MonotoneCircuitValue.computableInLogSpace_dualTableauInstance tm C deg).comp
      (computableInLogSpace_delimit encUnary)
  have hp1 := HornSAT.computableInLogSpace_mcvPrefix.comp hinst
  have hp2 := ComputableInLogSpace.const (encIn := encUnary) (encMid := encCNF) [[(0, true)]]
  have hp3 := computableInLogSpace_linkClauses kTM State C deg
  exact (ComputableInLogSpace.listAppend (ComputableInLogSpace.listAppend hp1 hp2) hp3).congr_fun
    fun n => by simp [linkedHornPrefix, List.append_assoc]

private theorem bits_length_two_pow_add {k m : ℕ} (hm : m < 2 ^ k) :
    (2 ^ k + m).bits.length = k + 1 := by
  rw [Nat.size_eq_bits_len]
  refine le_antisymm ?_ ?_
  · exact Nat.size_le.mpr (by rw [pow_succ']; omega)
  · exact Nat.lt_size.mpr (by omega)

private theorem clauseTail_getElem (b : Bool) (t : ℕ) (ht : t < 11) :
    ([true, true, true, false, true, true, true, b, true, false, false] : List Bool)[t] =
      if t = 7 then b else if t = 3 ∨ t = 9 ∨ t = 10 then false else true := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;> first | rfl | omega

private theorem clauseBits_shifted_getElem {k m : ℕ} (hm : m < 2 ^ k) (b : Bool)
    {rem : ℕ} (hrem : rem < 8 * (k + 1) + 11) :
    (TwoSAT.clauseBits [(2 ^ k + m, b)])[rem]'(by
      have hsz := bits_length_two_pow_add hm
      simp [TwoSAT.clauseBits, hsz, hrem]) =
    if rem < 8 * (k + 1) then
      if rem % 8 < 7 then true
      else if rem / 8 = k then true else m.testBit (rem / 8)
    else
      let t := rem - 8 * (k + 1)
      if t = 7 then b
      else if t = 3 ∨ t = 9 ∨ t = 10 then false
      else true := by
  have hsz := bits_length_two_pow_add hm
  have hbit (q : ℕ) (hq : q < k + 1) :
      (2 ^ k + m).bits[q]'(hsz.symm ▸ hq) = if q = k then true else m.testBit q := by
    have htb : (2 ^ k + m).bits[q]'(hsz.symm ▸ hq) = (2 ^ k + m).testBit q := by
      have h := Nat.testBit_eq_inth (2 ^ k + m) q
      rw [List.getI_eq_getElem _ (hsz.symm ▸ hq)] at h
      exact h.symm
    rw [htb]
    by_cases hqk : q = k
    · subst hqk
      rw [ite_eq_left rfl, Nat.testBit_eq_decide_div_mod_eq,
        show (2 ^ q + m) / 2 ^ q = 1 by
          rw [Nat.add_div_left _ (Nat.two_pow_pos q), Nat.div_eq_of_lt hm]]
      rfl
    · rw [ite_eq_right hqk]
      have hlt : q < k := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ (q + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have hdiv : (2 ^ k + m) / 2 ^ q = 2 * c + m / 2 ^ q := by
        have hpos : 0 < 2 ^ q := Nat.two_pow_pos q
        have h1 : 2 ^ k = 2 ^ q * (2 * c) := by rw [hc, pow_succ]; ring
        rw [h1, Nat.mul_add_div hpos]
      rw [hdiv]
      simp [Nat.add_mod]
  have hflat_len : ((2 ^ k + m).bits.flatMap fun y => List.replicate 7 true ++ [y]).length =
      8 * (k + 1) := by
    simp [List.length_flatMap, hsz, Nat.mul_comm]
  have hcl_eq : TwoSAT.clauseBits [(2 ^ k + m, b)] =
      ((2 ^ k + m).bits.flatMap fun y => List.replicate 7 true ++ [y]) ++
        [true, true, true, false, true, true, true, b, true, false, false] := by
    simp [TwoSAT.clauseBits, TwoSAT.literalBits, List.append_assoc]
  have hflat_get (l : List Bool) (j : ℕ) (hj : j < 8 * l.length) :
      (l.flatMap fun y => List.replicate 7 true ++ [y])[j]'(by
        have hl : (l.flatMap fun y => List.replicate 7 true ++ [y]).length = 8 * l.length := by
          simp [List.length_flatMap, Nat.mul_comm]
        omega) =
      if j % 8 < 7 then true else l[j / 8]'(by omega) := by
    induction l generalizing j with
    | nil => simp at hj
    | cons a l ih =>
      by_cases hj8 : j < 8
      · have hq0 : j / 8 = 0 := Nat.div_eq_of_lt hj8
        have hmod : j % 8 = j := Nat.mod_eq_of_lt hj8
        simp only [List.flatMap_cons]
        rw [List.getElem_append_left (by simp; omega)]
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : (List.replicate 7 true ++ [a]).length = 8 := by simp
        have hlt' : j - 8 < 8 * l.length := by simp only [List.length_cons] at hj; omega
        have h1 := ih (j - 8) hlt'
        have hmod : (j - 8) % 8 = j % 8 := by omega
        have hdiv : j / 8 = (j - 8) / 8 + 1 := by omega
        simp only [hsub, h1, hmod]
        split_ifs
        · rfl
        · have hlt_al : j / 8 < (a :: l).length := by simp only [List.length_cons] at hj ⊢; omega
          have hlt_s : (j - 8) / 8 + 1 < (a :: l).length := by
            simp only [List.length_cons] at hj ⊢; omega
          have hget_eq : (a :: l)[j / 8]'hlt_al = (a :: l)[(j - 8) / 8 + 1]'hlt_s := by congr 1
          rw [hget_eq, List.getElem_cons_succ]
  have hlen_cl_lt : rem < (TwoSAT.clauseBits [(2 ^ k + m, b)]).length := by
    simp only [TwoSAT.clauseBits, TwoSAT.literalBits, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_flatMap, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_replicate, List.length_cons, List.length_nil,
      hsz]
    omega
  have hget : (TwoSAT.clauseBits [(2 ^ k + m, b)])[rem]'hlen_cl_lt =
      (((2 ^ k + m).bits.flatMap fun y => List.replicate 7 true ++ [y]) ++
        [true, true, true, false, true, true, true, b, true, false, false])[rem]'(by
          simp only [List.length_append, hflat_len, List.length_cons, List.length_nil]
          omega) := by
    congr 1
  rw [hget]
  by_cases h1 : rem < 8 * (k + 1)
  · rw [ite_eq_left h1, List.getElem_append_left (by omega)]
    rw [hflat_get (2 ^ k + m).bits rem (by omega)]
    by_cases h2 : rem % 8 < 7
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      exact hbit (rem / 8) (by omega)
  · rw [ite_eq_right h1, List.getElem_append_right (by omega)]
    simp only [hflat_len]
    exact clauseTail_getElem b (rem - 8 * (k + 1)) (by omega)

private theorem ofFn_litSubEval_horn (sufMode : ℕ) (hmode : sufMode = 1 ∨ sufMode = 2)
    (n k : ℕ) (h2n : 2 * n < 2 ^ k) (r : List Bool) (x : BitString n) :
    List.ofFn (litSubEval (modeProj sufMode n k r) x) =
      r ++ encCNF (if sufMode = 1 then shiftedInputClauses k (List.ofFn x)
        else (shiftedInputClauses k (List.ofFn x)).flip) := by
  have hm0 : sufMode ≠ 0 := by omega
  set W := 8 * (k + 1) + 11
  set φ := if sufMode = 1 then shiftedInputClauses k (List.ofFn x)
    else (shiftedInputClauses k (List.ofFn x)).flip
  have hlen_cl (m : ℕ) (hm : m < 2 * n) (b : Bool) :
      (TwoSAT.clauseBits [(2 ^ k + m, b)]).length = W := by
    have hsz := bits_length_two_pow_add (hm.trans h2n)
    simp [TwoSAT.clauseBits, hsz, W]
  have hflat_eq : encCNF φ =
      ((List.range (2 * n)).map fun m =>
        let b0 := if m % 2 = 0 then (List.ofFn x).getD (m / 2) false
          else !((List.ofFn x).getD (m / 2) false)
        TwoSAT.clauseBits [(2 ^ k + m, if sufMode = 1 then b0 else !b0)]).flatten := by
    rw [TwoSAT.encCNF_eq_flatMap, List.flatten_eq_flatMap]
    rcases hmode with rfl | rfl
    · simp only [φ, ↓reduceIte, shiftedInputClauses, List.length_ofFn, List.flatMap_map]
      rfl
    · simp only [φ, OfNat.ofNat_ne_one, ↓reduceIte, CNF.flip, Clause.flip, Std.Sat.Literal.negate,
        shiftedInputClauses, List.length_ofFn, List.map_map, List.flatMap_map, Function.comp_def,
        List.map_cons, List.map_nil]
      rfl
  have hlen_enc : (encCNF φ).length = 2 * n * W := by
    rw [hflat_eq, List.length_flatten, List.map_map]
    let fcl (m : ℕ) : List Bool :=
      let b0 := if m % 2 = 0 then (List.ofFn x).getD (m / 2) false
        else !((List.ofFn x).getD (m / 2) false)
      TwoSAT.clauseBits [(2 ^ k + m, if sufMode = 1 then b0 else !b0)]
    have hconst : (List.range (2 * n)).map (List.length ∘ fcl) = List.replicate (2 * n) W := by
      refine List.ext_getElem (by simp) fun m hm1 hm2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Function.comp_apply]
      exact hlen_cl m (by simpa using hm1) _
    change ((List.range (2 * n)).map (List.length ∘ fcl)).sum = _
    rw [hconst, List.sum_replicate, smul_eq_mul]
  have hflatten_uniform {M : ℕ} (f : ℕ → List Bool) (hf : ∀ m < M, (f m).length = W)
      (d : ℕ) (hd : d < M * W) :
      (((List.range M).map f).flatten).getD d false = (f (d / W)).getD (d % W) false := by
    induction M generalizing d with
    | zero => simp at hd
    | succ M ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      have hpre_len : (((List.range M).map f).flatten).length = M * W := by
        rw [List.length_flatten, List.map_map]
        have hc : (List.range M).map (List.length ∘ f) = List.replicate M W :=
          List.ext_getElem (by simp) fun m hm _ => by
            simp [hf m (Nat.lt_succ_of_lt (by simpa using hm))]
        rw [hc, List.sum_replicate, smul_eq_mul]
      by_cases hlt : d < M * W
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact ih (fun m hm => hf m (Nat.lt_succ_of_lt hm)) d hlt
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        have hWpos : 0 < W := by omega
        have hdiv : d / W = M := by
          have h1 : M ≤ d / W := (Nat.le_div_iff_mul_le hWpos).mpr (by omega)
          have h2 : d / W < M + 1 := (Nat.div_lt_iff_lt_mul hWpos).mpr hd
          omega
        have hmod : d % W = d - M * W := by
          have hdm := Nat.div_add_mod d W
          rw [hdiv, Nat.mul_comm] at hdm
          omega
        rw [hpre_len, hdiv, hmod]
  refine List.ext_getElem (by simp [sufLen, hm0, hlen_enc, W]) fun i hi1 hi2 => ?_
  rw [List.getElem_ofFn]
  by_cases hir : i < r.length
  · rw [List.getElem_append_left hir]
    simp only [litSubEval, modeProj, ite_eq_left hir, List.getD_eq_getElem _ _ hir]
  · rw [List.getElem_append_right (by omega)]
    set d := i - r.length
    have hd : d < 2 * n * W := by
      simp only [List.length_ofFn, sufLen, hm0, ↓reduceIte] at hi1
      dsimp only [d, W]
      omega
    have hWpos : 0 < W := by omega
    have hm : d / W < 2 * n := (Nat.div_lt_iff_lt_mul hWpos).mpr hd
    have hrem : d % W < W := Nat.mod_lt d hWpos
    have hq_lt : d / W / 2 < n := by omega
    have hget_enc : (encCNF φ)[d]'(by omega) =
        (TwoSAT.clauseBits [(2 ^ k + d / W,
          if sufMode = 1 then
            (if d / W % 2 = 0 then x ⟨d / W / 2, hq_lt⟩ else !(x ⟨d / W / 2, hq_lt⟩))
          else
            !(if d / W % 2 = 0 then x ⟨d / W / 2, hq_lt⟩ else !(x ⟨d / W / 2, hq_lt⟩)))])[d % W]'(by
          rw [hlen_cl (d / W) hm]; exact hrem) := by
      have h1 := hflatten_uniform (M := 2 * n)
        (fun m =>
          let b0 := if m % 2 = 0 then (List.ofFn x).getD (m / 2) false
            else !((List.ofFn x).getD (m / 2) false)
          TwoSAT.clauseBits [(2 ^ k + m, if sufMode = 1 then b0 else !b0)])
        (fun m hm => hlen_cl m hm _) d hd
      have hgetX : (List.ofFn x).getD (d / W / 2) false = x ⟨d / W / 2, hq_lt⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp [hq_lt]), List.getElem_ofFn]
      rw [← List.getD_eq_getElem _ false (by omega), hflat_eq, h1]
      rw [List.getD_eq_getElem _ false (by rw [hlen_cl (d / W) hm]; exact hrem)]
      simp only [hgetX]
    rw [hget_enc, clauseBits_shifted_getElem (hm.trans h2n) _ hrem]
    simp only [litSubEval, modeProj, ite_eq_right hir, sufProj, hm0, ↓reduceIte]
    dsimp only [d, W]
    by_cases h1 : (i - r.length) % (8 * (k + 1) + 11) < 8 * (k + 1)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (i - r.length) % (8 * (k + 1) + 11) % 8 < 7
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (i - r.length) % (8 * (k + 1) + 11) / 8 = k
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      set t := (i - r.length) % (8 * (k + 1) + 11) - 8 * (k + 1)
      by_cases ht7 : t = 7
      · have hq_lt' : (i - r.length) / (8 * (k + 1) + 11) / 2 < n := hq_lt
        simp only [ht7, ↓reduceIte, dite_eq_left hq_lt']
        rcases hmode with rfl | rfl
        · simp only [↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one ((i - r.length) / (8 * (k + 1) + 11)) with hmod | hmod
          · simp only [hmod, ↓reduceIte, decide_true]
          · simp only [hmod, one_ne_zero, ↓reduceIte, decide_false]
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one ((i - r.length) / (8 * (k + 1) + 11)) with hmod | hmod
          · simp only [hmod, zero_ne_one, ↓reduceIte, decide_false]
          · simp only [hmod, one_ne_zero, ↓reduceIte, decide_true, Bool.not_not]
      · simp only [ht7, ↓reduceIte]
        by_cases h3 : t = 3 ∨ t = 9 ∨ t = 10 <;> simp [h3]

private theorem length_gateClauses_ge_size {n : ℕ} (c : Circuit Monotone.signature n 1) :
    c.size ≤ (HornSAT.gateClauses n (c.mapOp Monotone.toDeMorgan).code.1).length := by
  have hge_one : ∀ g ∈ (c.mapOp Monotone.toDeMorgan).code.1,
      ∀ w, 1 ≤ (HornSAT.gateClausesOf w g).length := by
    intro g hg w
    rw [Circuit.code_mapOp] at hg
    obtain ⟨⟨op, args⟩, -, rfl⟩ := List.mem_map.mp hg
    cases op with
    | const b =>
      change 1 ≤ (HornSAT.gateClausesOf w (Op.const b, args)).length
      simp [HornSAT.gateClausesOf]
    | and =>
      change 1 ≤ (HornSAT.gateClausesOf w (Op.and, args)).length
      simp [HornSAT.gateClausesOf]
    | or =>
      change 1 ≤ (HornSAT.gateClausesOf w (Op.or, args)).length
      simp [HornSAT.gateClausesOf]
  have haux : ∀ (gs : List (Op × List ℕ)) (w0 : ℕ),
      (∀ g ∈ gs, ∀ w, 1 ≤ (HornSAT.gateClausesOf w g).length) →
      gs.length ≤ (HornSAT.gateClauses w0 gs).length := by
    intro gs
    induction gs with
    | nil => intro _ _; simp [HornSAT.gateClauses]
    | cons g gs ih =>
      intro w0 h
      change gs.length + 1 ≤
        (HornSAT.gateClausesOf w0 g ++ HornSAT.gateClauses (w0 + 1) gs).length
      rw [List.length_append]
      have h1' := h g (List.mem_cons_self ..) w0
      have h2' := ih (w0 + 1) fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
      omega
  have hlen : (c.mapOp Monotone.toDeMorgan).code.1.length = c.size :=
    Circuit.length_code_fst (c.mapOp Monotone.toDeMorgan)
  exact hlen ▸ haux _ _ hge_one

private theorem dualShiftExp_le_length_prefix {kTM : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM kTM Bool State) (C deg n : ℕ) :
    dualShiftExp kTM State C deg n ≤ (encCNF (linkedHornPrefix tm C deg n)).length + n + 1 := by
  have h1 : dualShiftExp kTM State C deg n ≤ dualWireBound kTM State C deg n := Nat.size_le_self _
  have hsum_len : 2 * n + 2 * Tableau.numGates kTM State (CircuitValue.timeBound C deg n) ≤
      (encCNF (linkedHornPrefix tm C deg n)).length := by
    let inst := MonotoneCircuitValue.dualTableauInstance tm C deg (encUnary n)
    have hgc1 := length_gateClauses_ge_size inst.circuit
    have hgc2 := length_le_length_encList (encList (encProd encNat encBool))
      (HornSAT.gateClauses inst.arity (inst.circuit.mapOp Monotone.toDeMorgan).code.1)
    have hsz : inst.circuit.size =
        2 * Tableau.numGates kTM State (CircuitValue.timeBound C deg n) := by
      change (Monotone.dualRail (Tableau.circuit tm (encUnary n).length
        (CircuitValue.timeBound C deg (encUnary n).length))).size = _
      rw [Monotone.size_dualRail, size_tableau_circuit]
      simp only [encUnary_apply, List.length_replicate]
    have hgc : 2 * Tableau.numGates kTM State (CircuitValue.timeBound C deg n) ≤
        (encCNF (HornSAT.gateClauses inst.arity
          (inst.circuit.mapOp Monotone.toDeMorgan).code.1)).length := by
      rw [← hsz]
      exact hgc1.trans hgc2
    have hlk1 := length_le_length_encList (encList (encProd encNat encBool))
      (linkClauses kTM State C deg n)
    have hlk2 : (linkClauses kTM State C deg n).length = 2 * n := by simp [linkClauses]
    have hlk : 2 * n ≤ (encCNF (linkClauses kTM State C deg n)).length := by
      rw [← hlk2]; exact hlk1
    have hsplit : (encCNF (linkedHornPrefix tm C deg n)).length =
        (encCNF (HornSAT.gateClauses inst.arity
          (inst.circuit.mapOp Monotone.toDeMorgan).code.1)).length +
        (encCNF [[((inst.circuit.outputs 0).toNat, false)], [(0, true)]]).length +
        (encCNF (linkClauses kTM State C deg n)).length := by
      have ha1 : encCNF (linkedHornPrefix tm C deg n) =
          encCNF (HornSAT.gateClauses inst.arity
            (inst.circuit.mapOp Monotone.toDeMorgan).code.1 ++
            [[((inst.circuit.outputs 0).toNat, false)], [(0, true)]]) ++
          encCNF (linkClauses kTM State C deg n) := encList_append _ _ _
      have ha2 : encCNF (HornSAT.gateClauses inst.arity
            (inst.circuit.mapOp Monotone.toDeMorgan).code.1 ++
            [[((inst.circuit.outputs 0).toNat, false)], [(0, true)]]) =
          encCNF (HornSAT.gateClauses inst.arity
            (inst.circuit.mapOp Monotone.toDeMorgan).code.1) ++
          encCNF [[((inst.circuit.outputs 0).toNat, false)], [(0, true)]] := encList_append _ _ _
      rw [ha1, ha2, List.length_append, List.length_append]
    omega
  dsimp only [dualWireBound] at h1
  omega

private theorem length_encCNF_flip (φ : CNF ℕ) : (encCNF φ.flip).length = (encCNF φ).length := by
  rw [TwoSAT.encCNF_eq_flatMap, TwoSAT.encCNF_eq_flatMap, CNF.flip, List.flatMap_map]
  simp only [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [TwoSAT.clauseBits, Clause.flip, List.length_append, List.length_singleton,
    List.flatMap_map, List.length_flatMap]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  rcases l with ⟨v, b⟩
  simp [Std.Sat.Literal.negate]

/-- **`HornSAT ∈ LUniformNC d ↔ P ⊆ LUniformNC d`** for every depth exponent `d`. -/
theorem HornSAT.image_mem_LUniformNC_iff_P_subset (d : ℕ) :
    (encCNF '' HornSAT : Language Bool) ∈ LogspaceUniformNC d ↔
      ∀ {A : Set (List Bool)}, A ∈ @P _ encBits → (A : Language Bool) ∈ LogspaceUniformNC d := by
  constructor
  · intro hHorn A hA
    obtain ⟨f, hfpoly, hAf⟩ := compl_mem_P hA
    obtain ⟨t, _, ht, -, kTM, State, hfin, tm, htm⟩ := hfpoly
    have := Fintype.ofFinite State
    classical
    obtain ⟨C, deg, htle⟩ := polynomiallyBounded_iff_le.mp ht
    let pref (n : ℕ) : List Bool := encCNF (linkedHornPrefix tm C deg n)
    have hpref : ComputableInLogSpace pref encUnary encBits :=
      (computableInLogSpace_linkedHornPrefix tm C deg).congr fun n => by
        rw [encBits_apply]
    have hk := computableInLogSpace_dualShiftExp kTM State C deg
    refine mem_LUniformNC_of_modeProj 1 hHorn hpref hk
      (dualShiftExp_le_length_prefix tm C deg) fun n x => ?_
    have h2n : 2 * n < 2 ^ dualShiftExp kTM State C deg n := by
      have hlt : dualWireBound kTM State C deg n < 2 ^ dualShiftExp kTM State C deg n :=
        Nat.lt_size_self _
      dsimp only [dualWireBound] at hlt; omega
    rw [ofFn_litSubEval_horn 1 (.inl rfl) n _ h2n (pref n) x]
    simp only [↓reduceIte, pref]
    have hword : encCNF (linkedHornPrefix tm C deg n) ++
        encCNF (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)) =
        encCNF (linkedHornCNF tm C deg (List.ofFn x)) := by
      have h1 : encCNF (linkedHornPrefix tm C deg n) ++
          encCNF (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)) =
          encCNF (linkedHornPrefix tm C deg n ++
            shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)) :=
        (encList_append _ _ _).symm
      rw [h1]
      simp only [linkedHornCNF, List.length_ofFn]
    change encCNF (linkedHornPrefix tm C deg n) ++
        encCNF (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)) ∈
        encCNF '' HornSAT ↔ List.ofFn x ∈ A
    rw [hword, encCNF.injective.mem_set_image, linkedHornCNF_mem_HornSAT_iff,
      MonotoneCircuitValue.mem_dualTableauInstance_iff, mem_CircuitValue]
    simp only [CircuitValue.tableauInstance]
    have hev := CircuitValue.eval_tableau_of_computesFun tm C deg htm htle (List.ofFn x)
    simp only [encBits_apply] at hev
    rw [hev]
    have hc := hAf (List.ofFn x)
    simp only [Set.mem_compl_iff] at hc
    exact ⟨fun h => Classical.byContradiction fun hna => h (hc.mp hna), fun ha hf => hc.mpr hf ha⟩
  · intro h
    exact h HornSAT.image_mem_P

/-- **`HornSAT ∈ LUniformNCAll ↔ P ⊆ LUniformNCAll`**. -/
theorem HornSAT.image_mem_LUniformNCAll_iff_P_subset :
    (encCNF '' HornSAT : Language Bool) ∈ LogspaceUniformNCAll ↔
      ∀ {A : Set (List Bool)}, A ∈ @P _ encBits → (A : Language Bool) ∈ LogspaceUniformNCAll := by
  constructor
  · intro hHorn A hA
    obtain ⟨d, hd⟩ := mem_LogspaceUniformNCAll.mp hHorn
    exact mem_LogspaceUniformNCAll.mpr ⟨d, (HornSAT.image_mem_LUniformNC_iff_P_subset d).mp hd hA⟩
  · intro h
    exact h HornSAT.image_mem_P

/-- **`DualHornSAT ∈ LUniformNC d ↔ P ⊆ LUniformNC d`** for every depth exponent `d`. -/
theorem DualHornSAT.image_mem_LUniformNC_iff_P_subset (d : ℕ) :
    (encCNF '' DualHornSAT : Language Bool) ∈ LogspaceUniformNC d ↔
      ∀ {A : Set (List Bool)}, A ∈ @P _ encBits → (A : Language Bool) ∈ LogspaceUniformNC d := by
  constructor
  · intro hDual A hA
    obtain ⟨f, hfpoly, hAf⟩ := compl_mem_P hA
    obtain ⟨t, _, ht, -, kTM, State, hfin, tm, htm⟩ := hfpoly
    have := Fintype.ofFinite State
    classical
    obtain ⟨C, deg, htle⟩ := polynomiallyBounded_iff_le.mp ht
    let pref (n : ℕ) : List Bool := encCNF (linkedHornPrefix tm C deg n).flip
    have hpref : ComputableInLogSpace pref encUnary encBits :=
      (DualHornSAT.computableInLogSpace_flip.comp
        (computableInLogSpace_linkedHornPrefix tm C deg)).congr fun n => by
        dsimp only [pref, Function.comp_apply]
        rw [encBits_apply]
    have hk := computableInLogSpace_dualShiftExp kTM State C deg
    have hk_le (n : ℕ) : dualShiftExp kTM State C deg n ≤ (pref n).length + n + 1 := by
      simpa only [pref, length_encCNF_flip] using dualShiftExp_le_length_prefix tm C deg n
    refine mem_LUniformNC_of_modeProj 2 hDual hpref hk hk_le fun n x => ?_
    have h2n : 2 * n < 2 ^ dualShiftExp kTM State C deg n := by
      have hlt : dualWireBound kTM State C deg n < 2 ^ dualShiftExp kTM State C deg n :=
        Nat.lt_size_self _
      dsimp only [dualWireBound] at hlt; omega
    rw [ofFn_litSubEval_horn 2 (.inr rfl) n _ h2n (pref n) x]
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, pref]
    have hword : encCNF (linkedHornPrefix tm C deg n).flip ++
        encCNF (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)).flip =
        encCNF (linkedHornCNF tm C deg (List.ofFn x)).flip := by
      have h1 : encCNF (linkedHornPrefix tm C deg n).flip ++
          encCNF (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)).flip =
          encCNF ((linkedHornPrefix tm C deg n).flip ++
            (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)).flip) :=
        (encList_append _ _ _).symm
      rw [h1]
      simp only [linkedHornCNF, CNF.flip, List.map_append, List.length_ofFn]
    change encCNF (linkedHornPrefix tm C deg n).flip ++
        encCNF (shiftedInputClauses (dualShiftExp kTM State C deg n) (List.ofFn x)).flip ∈
        encCNF '' DualHornSAT ↔ List.ofFn x ∈ A
    rw [hword, encCNF.injective.mem_set_image]
    have hdual_iff : (linkedHornCNF tm C deg (List.ofFn x)).flip ∈ DualHornSAT ↔
        linkedHornCNF tm C deg (List.ofFn x) ∈ HornSAT := by
      simp only [DualHornSAT, HornSAT, CNF.IsDualHorn, CNF.flip_flip, CNF.satisfiable_flip,
        Set.mem_ofPred_eq]
    rw [hdual_iff, linkedHornCNF_mem_HornSAT_iff,
      MonotoneCircuitValue.mem_dualTableauInstance_iff, mem_CircuitValue]
    simp only [CircuitValue.tableauInstance]
    have hev := CircuitValue.eval_tableau_of_computesFun tm C deg htm htle (List.ofFn x)
    simp only [encBits_apply] at hev
    rw [hev]
    have hc := hAf (List.ofFn x)
    simp only [Set.mem_compl_iff] at hc
    exact ⟨fun h => Classical.byContradiction fun hna => h (hc.mp hna), fun ha hf => hc.mpr hf ha⟩
  · intro h
    exact h DualHornSAT.image_mem_P

/-- **`DualHornSAT ∈ LUniformNCAll ↔ P ⊆ LUniformNCAll`**. -/
theorem DualHornSAT.image_mem_LUniformNCAll_iff_P_subset :
    (encCNF '' DualHornSAT : Language Bool) ∈ LogspaceUniformNCAll ↔
      ∀ {A : Set (List Bool)}, A ∈ @P _ encBits → (A : Language Bool) ∈ LogspaceUniformNCAll := by
  constructor
  · intro hDual A hA
    obtain ⟨d, hd⟩ := mem_LogspaceUniformNCAll.mp hDual
    exact mem_LogspaceUniformNCAll.mpr
      ⟨d, (DualHornSAT.image_mem_LUniformNC_iff_P_subset d).mp hd hA⟩
  · intro h
    exact h DualHornSAT.image_mem_P

end LitSubNC

end Cslib.Complexity

