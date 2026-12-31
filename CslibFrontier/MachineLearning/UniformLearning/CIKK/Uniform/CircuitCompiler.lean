/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
public import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
public import CslibFrontier.Computability.Circuit.Boolean.UniformPTM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Uniform TM-to-circuit compiler and circuit exception patching

Wraps `Cslib.Circuits.Boolean.ptmCircuit` into a uniform single-output De Morgan circuit compiler
for deterministic polynomial-time predicates, together with uniform circuit patching on a finite
exception list.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.evalSingleCode`: evaluate the designated single output
  wire of a raw De Morgan circuit code.
* `Cslib.MachineLearning.UniformLearning.compileTMCircuit`,
  `Cslib.MachineLearning.UniformLearning.compileTMCode`: compile a deterministic multi-tape
  Turing machine with a hardwired prefix and time bound into a single-output De Morgan circuit
  and its raw code.
* `Cslib.MachineLearning.UniformLearning.compilePolyPredCircuit`,
  `Cslib.MachineLearning.UniformLearning.compilePolyPredCode`: compile any
  `ComputableInPolyTime` predicate `F : α × List Bool → Bool` into a uniform De Morgan circuit
  family parameterized by `(a, 1^n)`.
* `Cslib.MachineLearning.UniformLearning.patchCircuit`,
  `Cslib.MachineLearning.UniformLearning.patchCircuitCode`: flip the output of a single-output
  De Morgan circuit on a finite list of exception inputs.

## Main results

* `Cslib.MachineLearning.UniformLearning.evalSingleCode_code`,
  `Cslib.MachineLearning.UniformLearning.computableInPolyTime_evalSingleCode`: semantic bridge
  and polynomial-time evaluation for `evalSingleCode`.
* `Cslib.MachineLearning.UniformLearning.code_compileTMCircuit`,
  `Cslib.MachineLearning.UniformLearning.eval_compileTMCircuit_of_computes`,
  `Cslib.MachineLearning.UniformLearning.exists_size_compileTMCircuit_le`,
  `Cslib.MachineLearning.UniformLearning.computableInPolyTime_compileTMCode`: correctness,
  `O(T log² T)` gate count, and uniform polynomial-time code generation for `compileTMCircuit`.
* `Cslib.MachineLearning.UniformLearning.eval_compilePolyPredCircuit`,
  `Cslib.MachineLearning.UniformLearning.exists_size_compilePolyPredCircuit_le`,
  `Cslib.MachineLearning.UniformLearning.computableInPolyTime_compilePolyPredCode`: semantic
  exactness, polynomial gate count, and uniform polynomial-time code generation for
  `compilePolyPredCode`.
* `Cslib.MachineLearning.UniformLearning.eval_patchCircuit`,
  `Cslib.MachineLearning.UniformLearning.size_patchCircuit_le`,
  `Cslib.MachineLearning.UniformLearning.code_patchCircuit`,
  `Cslib.MachineLearning.UniformLearning.computableInPolyTime_patchCircuitCode`: semantics,
  size bound, code agreement, and uniform polynomial-time code generation for `patchCircuit`.

## Notation

This module defines no custom term syntax; it registers scoped `grind` rules in the namespace
`Cslib.MachineLearning.UniformLearning` for `evalSingleCode`, `compileTMCircuit`,
`compilePolyPredCircuit`, and `patchCircuit`. Activate them with
`open scoped Cslib.MachineLearning.UniformLearning`.

## References

* [N. Pippenger, M. J. Fischer, *Relations Among Complexity Measures*, JACM
  26(2):361-381][PippengerFischer1979].
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning Algorithms from Natural
  Proofs*, CCC 2016][CarmosinoImpagliazzoKabanetsKolokolova2016].
* Builds on `CslibFrontier.Computability.Circuit.Boolean.CodeTemplate` (Vincent Liew) and
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat`
  (Christian Reitwiessner).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Encoding
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Single-output raw circuit evaluation -/

/-- Evaluate the first output wire of a raw De Morgan circuit code on a bit list. -/
def evalSingleCode (code : CircuitCode) (x : List Bool) : Bool :=
  evalOutput x code.1 (code.2.getD 0 0)

/-- Unfolding lemma for `evalSingleCode` on arbitrary raw circuit codes. -/
theorem evalSingleCode_eq (code : CircuitCode) (x : List Bool) :
    evalSingleCode code x = evalOutput x code.1 (code.2.getD 0 0) := by
  simp [evalSingleCode]

/-- On the code of a single-output De Morgan circuit, `evalSingleCode` computes its output. -/
@[simp, scoped grind =]
theorem evalSingleCode_code {n : ℕ} (c : Circuit signature n 1) (x : BitString n) :
    evalSingleCode c.code (List.ofFn x) = c.eval interpretation x 0 := by
  rw [evalSingleCode, Circuit.eval_eq_evalOutput]
  simp [Circuit.code, List.getD_eq_getElem?_getD]

/-- Evaluating the single output of a runtime-supplied De Morgan circuit code is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evalSingleCode {α : Type} {encIn : α ↪ List Bool}
    {code : α → CircuitCode} {x : α → List Bool}
    (hcode : ComputableInPolyTime code encIn encCode)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => evalSingleCode (code a) (x a)) encIn encBool := by
  have hout : ComputableInPolyTime (fun a => (code a).2.getD 0 0) encIn encNat :=
    listGetD_binary (encA := encNat) 0 hcode.snd' (const 0)
  exact computableInPolyTime_evalOutput hx hcode.fst' hout

/-! ### Uniform TM-to-circuit compiler -/

private theorem code_comp_wiring_cast {n m p : ℕ} (h : n = m) (c : Circuit signature m p) :
    (c.comp (Circuit.wiring signature (Fin.cast h.symm))).code = c.code := by
  subst h
  apply Prod.ext
  · change (Program.empty.append (fun i => Wire.input i) c.program).code = c.program.code
    rw [Program.code_append, Program.code_empty, List.nil_append]
    have hw : Program.appendWireCode n n 0 (fun i : Fin n => (Wire.input i : Wire n 0)) = id := by
      funext i
      by_cases hi : i < n
      · simp [Program.appendWireCode, hi]
      · simp only [Program.appendWireCode, hi, ↓reduceDIte, id_eq]; omega
    simp [hw]
  · simp only [Circuit.code, Circuit.comp, Circuit.wiring, Function.comp_apply, Fin.cast_refl]
    congr 1 with j : 1
    rw [Program.appendedWire_toNat]
    by_cases hi : (c.outputs j).toNat < n
    · simp [Program.appendWireCode, hi]
    · simp only [Program.appendWireCode, hi, ↓reduceDIte]; omega

private def selectBit1Circuit (T' : ℕ) (h : 1 < 2 * T' + 1) :
    Circuit signature (2 * T' + 1) 1 :=
  Circuit.wiring signature (fun _ : Fin 1 => (⟨1, h⟩ : Fin (2 * T' + 1)))

private theorem code_selectBit1Circuit (T' : ℕ) (h : 1 < 2 * T' + 1) :
    (selectBit1Circuit T' h).code = ([], [1]) := rfl

/-- Compile a deterministic multi-tape Turing machine `tm`, time budget `T`, hardwired input
prefix `pre`, and live input width `n` into a single-output De Morgan circuit. -/
noncomputable def compileTMCircuit {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (T : ℕ) (pre : List Bool) (n : ℕ) :
    Circuit signature n 1 :=
  let T' := max 1 T
  let r := List.replicate T' false ++ pre
  let base := ptmCircuit (MultiTapePTM.ofDeterministic tm) T' (pre.length + n)
  let single := (selectBit1Circuit T' (by omega)).comp base
  prefixCircuit r (single.comp (Circuit.wiring signature
    (Fin.cast (show r.length + n = T' + (pre.length + n) by simp [r, Nat.add_assoc]).symm)))

/-- Raw code emitted by `compileTMCircuit`, constructed directly from `ptmCircuit` via `compCode`
and `prefixCode`. -/
noncomputable def compileTMCode {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (T : ℕ) (pre : List Bool) (n : ℕ) : CircuitCode :=
  let T' := max 1 T
  let base := (ptmCircuit (MultiTapePTM.ofDeterministic tm) T' (pre.length + n)).code
  prefixCode (List.replicate T' false ++ pre) n
    (compCode (T' + (pre.length + n)) ([], [1]) base)

/-- The serialized code of `compileTMCircuit` is `compileTMCode`. -/
@[simp, scoped grind =]
theorem code_compileTMCircuit {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (T : ℕ) (pre : List Bool) (n : ℕ) :
    (compileTMCircuit tm T pre n).code = compileTMCode tm T pre n := by
  dsimp only [compileTMCircuit, compileTMCode]
  rw [code_prefixCircuit, code_comp_wiring_cast (by simp [Nat.add_assoc]), Circuit.code_comp,
    code_selectBit1Circuit]

/-- Decoding `compileTMCode` recovers `compileTMCircuit`. -/
@[simp, scoped grind =]
theorem ofCode_compileTMCode {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (T : ℕ) (pre : List Bool) (n : ℕ) :
    Circuit.ofCode n 1 (compileTMCode tm T pre n) = some (compileTMCircuit tm T pre n) := by
  rw [← code_compileTMCircuit, Circuit.ofCode_code]

/-- Gate count of `compileTMCircuit` in terms of `ptmCircuit`. -/
@[simp, scoped grind =]
theorem size_compileTMCircuit {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (T : ℕ) (pre : List Bool) (n : ℕ) :
    (compileTMCircuit tm T pre n).size =
      2 + (ptmCircuit (MultiTapePTM.ofDeterministic tm) (max 1 T) (pre.length + n)).size := by
  simp [compileTMCircuit, selectBit1Circuit, Circuit.size_comp, Circuit.size_wiring]

/-- **`O(T log² T)` gate-count bound for `compileTMCircuit`**, independent of `pre` and `n`. -/
theorem exists_size_compileTMCircuit_le {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ∃ C : ℕ, ∀ T pre n,
      (compileTMCircuit tm T pre n).size ≤
        C * (max 1 T + 2) * (Nat.log 2 (max 1 T + 2) + 1) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_size_ptmCircuit_le (MultiTapePTM.ofDeterministic tm)
  refine ⟨C + 2, fun T pre n => ?_⟩
  rw [size_compileTMCircuit]
  have h1 := hC (max 1 T) (pre.length + n)
  have hpos : 1 ≤ (max 1 T + 2) * (Nat.log 2 (max 1 T + 2) + 1) ^ 2 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  nlinarith

private theorem ofFn_fin_cast_prefix {T' n : ℕ} (pre : List Bool) (x : BitString n)
    (h : (List.replicate T' false ++ pre).length + n = T' + (pre.length + n)) :
    Fin.append (fun i : Fin (List.replicate T' false ++ pre).length =>
        (List.replicate T' false ++ pre)[i.val]) x ∘ Fin.cast h.symm =
      Fin.append (fun _ : Fin T' => false)
        (Fin.append (fun i : Fin pre.length => pre[i.val]) x) := by
  apply List.ofFn_inj.mp
  have h1 : List.ofFn (Fin.append (fun i : Fin (List.replicate T' false ++ pre).length =>
      (List.replicate T' false ++ pre)[i.val]) x ∘ Fin.cast h.symm) =
      List.ofFn (Fin.append (fun i : Fin (List.replicate T' false ++ pre).length =>
        (List.replicate T' false ++ pre)[i.val]) x) := by
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => by simp
  rw [h1, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_getElem,
    List.ofFn_getElem, List.ofFn_const, List.append_assoc]

private theorem runFrom_output_of_computes {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {inp out : List Bool} {T s T' : ℕ}
    (h : tm.ComputesInTimeAndSpace inp out T s) (hT : T ≤ T') :
    (tm.runFrom (tm.initCfg inp) T').output = out := by
  obtain ⟨⟨u, hu, hout⟩, htime, _⟩ := h
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm inp T
  have hp : p.last.Halted := htime p le_rfl
  have hT_halt : (tm.runFrom (tm.initCfg inp) T).Halted := hp
  have heq1 : tm.runFrom (tm.initCfg inp) T' = tm.runFrom (tm.initCfg inp) T :=
    tm.runFrom_eq_of_halt (tm.initCfg inp) hT hT_halt
  have heq2 : tm.runFrom (tm.initCfg inp) T = tm.runFrom (tm.initCfg inp) u := by
    rcases le_total u T with hle | hle
    · exact tm.runFrom_eq_of_halt (tm.initCfg inp) hle hu
    · exact (tm.runFrom_eq_of_halt (tm.initCfg inp) hle hT_halt).symm
  rw [heq1, heq2, hout]

/-- **Exact evaluation of `compileTMCircuit`**: whenever `tm` computes the single bit `b` on
`pre ++ List.ofFn x` within time `T`, the compiled circuit evaluates to `b` on `x`. -/
theorem eval_compileTMCircuit_of_computes {k : ℕ} {State : Type} [Fintype State]
    {tm : MultiTapeTM k Bool State} {T s n : ℕ} {pre : List Bool} {x : BitString n} {b : Bool}
    (h : tm.ComputesInTimeAndSpace (pre ++ List.ofFn x) (encBool b) T s) :
    (compileTMCircuit tm T pre n).eval interpretation x 0 = b := by
  set T' := max 1 T
  have hT' : T ≤ T' := le_max_right 1 T
  have hsplit := ofFn_fin_cast_prefix (T' := T') pre x
    (by simp [Nat.add_assoc] : (List.replicate T' false ++ pre).length + n = T' + (pre.length + n))
  simp only [compileTMCircuit, eval_prefixCircuit, Circuit.eval_comp, Circuit.eval_wiring,
    selectBit1Circuit, Function.comp_apply]
  change (ptmCircuit (MultiTapePTM.ofDeterministic tm) T' (pre.length + n)).eval interpretation
    ((Fin.append (fun i => (List.replicate T' false ++ pre)[i.val]) x) ∘ Fin.cast _) ⟨1, _⟩ = b
  rw [show (Fin.append (fun i : Fin (List.replicate T' false ++ pre).length =>
      (List.replicate T' false ++ pre)[i.val]) x) ∘ Fin.cast _ =
    Fin.append (fun _ : Fin T' => false)
      (Fin.append (fun i : Fin pre.length => pre[i.val]) x) from hsplit]
  rw [eval_ptmCircuit, MultiTapePTM.runClosedCoins_ofDeterministic]
  have hinp : List.ofFn (Fin.append (fun i : Fin pre.length => pre[i.val]) x) =
      pre ++ List.ofFn x := by
    rw [List.ofFn_fin_append, List.ofFn_getElem]
  rw [hinp, List.length_ofFn, runFrom_output_of_computes h hT']
  rfl

/-- Raw single-output evaluation of `compileTMCode` agrees with `tm`. -/
theorem evalSingleCode_compileTMCode_of_computes {k : ℕ} {State : Type} [Fintype State]
    {tm : MultiTapeTM k Bool State} {T s n : ℕ} {pre : List Bool} {x : BitString n} {b : Bool}
    (h : tm.ComputesInTimeAndSpace (pre ++ List.ofFn x) (encBool b) T s) :
    evalSingleCode (compileTMCode tm T pre n) (List.ofFn x) = b := by
  rw [← code_compileTMCircuit, evalSingleCode_code]
  exact eval_compileTMCircuit_of_computes h

/-- **Uniform polynomial-time code generation for `compileTMCode`** from unary `(T, n)` and raw
prefix `pre`. -/
@[fun_prop]
theorem computableInPolyTime_compileTMCode {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {α : Type} {encIn : α ↪ List Bool}
    {T n : α → ℕ} {pre : α → List Bool}
    (hT : ComputableInPolyTime T encIn encUnary)
    (hpre : ComputableInPolyTime pre encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => compileTMCode tm (T a) (pre a) (n a)) encIn encCode := by
  have hT' : ComputableInPolyTime (fun a => max 1 (T a)) encIn encUnary :=
    unary_max.comp ((const 1).prod hT)
  have hpreLen : ComputableInPolyTime (fun a => (pre a).length) encIn encUnary :=
    length_bits_comp hpre
  have hEff : ComputableInPolyTime (fun a => (pre a).length + n a) encIn encUnary :=
    unary_add' hpreLen hn
  have hBase : ComputableInPolyTime
      (fun a => (ptmCircuit (MultiTapePTM.ofDeterministic tm) (max 1 (T a))
        ((pre a).length + n a)).code) encIn encCode :=
    (computableInPolyTime_code_ptmCircuit (MultiTapePTM.ofDeterministic tm)).comp (hT'.prod hEff)
  have hInB : ComputableInPolyTime (fun a => max 1 (T a) + ((pre a).length + n a)) encIn encNat :=
    unary_to_binary.comp (unary_add' hT' hEff)
  have hR : ComputableInPolyTime (fun a => List.replicate (max 1 (T a)) false ++ pre a)
      encIn encBits :=
    bitsAppend ((bitsReplicate false).comp hT') hpre
  have hNb : ComputableInPolyTime n encIn encNat := unary_to_binary.comp hn
  exact computableInPolyTime_prefixCode hR hNb
    (computableInPolyTime_compCode hInB (const ([], [1])) hBase)

/-! ### Compiling arbitrary `ComputableInPolyTime` predicates -/

private structure PolyPredSpec {α : Type} (encA : α ↪ List Bool) (F : α × List Bool → Bool) where
  k : ℕ
  State : Type
  hfin : Fintype State
  tm : MultiTapeTM k Bool State
  c : ℕ
  d : ℕ
  computes : ∀ p : α × List Bool,
    ∃ s, tm.ComputesInTimeAndSpace (encProd encA encBits p) (encBool (F p))
      (c * ((encProd encA encBits p).length + 1) ^ d) s

private noncomputable def extractPolyPredSpec {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool) :
    PolyPredSpec encA F :=
  let h1 := hF.exists_bounds
  let h2 := h1.choose_spec
  let s := h2.choose
  let h3 := h2.choose_spec
  let htb := polynomiallyBounded_iff_le.mp h3.1
  let c := htb.choose
  let htb2 := htb.choose_spec
  let d := htb2.choose
  let hcd := htb2.choose_spec
  let h4 := h3.2.2
  let k := h4.choose
  let h5 := h4.choose_spec
  let State := h5.choose
  let h6 := h5.choose_spec
  let _hfin : Finite State := h6.choose
  let h7 := h6.choose_spec
  let tm := h7.choose
  let htm := h7.choose_spec
  ⟨k, State, Fintype.ofFinite State, tm, c, d, fun p =>
    ⟨s (encProd encA encBits p).length, (htm p).mono (hcd _) le_rfl⟩⟩

private def polyPredBudget {α : Type} (encA : α ↪ List Bool) (c d : ℕ) (a : α) (n : ℕ) : ℕ :=
  c * ((delimit (encA a)).length + n + 1) ^ d

/-- Compile a polynomial-time predicate `F : α × List Bool → Bool` with fixed parameter `a : α`
and live input width `n` into a single-output De Morgan circuit. -/
noncomputable def compilePolyPredCircuit {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool)
    (a : α) (n : ℕ) : Circuit signature n 1 :=
  let spec := extractPolyPredSpec hF
  letI := spec.hfin
  compileTMCircuit spec.tm (polyPredBudget encA spec.c spec.d a n) (delimit (encA a)) n

/-- Raw code emitted by `compilePolyPredCircuit`. -/
noncomputable def compilePolyPredCode {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool)
    (a : α) (n : ℕ) : CircuitCode :=
  let spec := extractPolyPredSpec hF
  letI := spec.hfin
  compileTMCode spec.tm (polyPredBudget encA spec.c spec.d a n) (delimit (encA a)) n

/-- The serialized code of `compilePolyPredCircuit` is `compilePolyPredCode`. -/
@[simp, scoped grind =]
theorem code_compilePolyPredCircuit {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool)
    (a : α) (n : ℕ) :
    (compilePolyPredCircuit hF a n).code = compilePolyPredCode hF a n := by
  let spec := extractPolyPredSpec hF
  let _ := spec.hfin
  exact code_compileTMCircuit spec.tm _ _ _

/-- Decoding `compilePolyPredCode` recovers `compilePolyPredCircuit`. -/
@[simp, scoped grind =]
theorem ofCode_compilePolyPredCode {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool)
    (a : α) (n : ℕ) :
    Circuit.ofCode n 1 (compilePolyPredCode hF a n) = some (compilePolyPredCircuit hF a n) := by
  rw [← code_compilePolyPredCircuit, Circuit.ofCode_code]

/-- **Exact evaluation of `compilePolyPredCircuit`**: on every `x : BitString n`, the compiled
circuit outputs `F (a, List.ofFn x)`. -/
@[simp, scoped grind =]
theorem eval_compilePolyPredCircuit {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool)
    (a : α) (n : ℕ) (x : BitString n) :
    (compilePolyPredCircuit hF a n).eval interpretation x 0 = F (a, List.ofFn x) := by
  let spec := extractPolyPredSpec hF
  let _ := spec.hfin
  obtain ⟨s, hs⟩ := spec.computes (a, List.ofFn x)
  have hlen : (encProd encA encBits (a, List.ofFn x)).length =
      (delimit (encA a)).length + n := by
    simp [Turing.MultiTapeTM.encProd_apply]
  rw [hlen, Turing.MultiTapeTM.encProd_apply] at hs
  exact eval_compileTMCircuit_of_computes (tm := spec.tm) (s := s) hs

/-- Raw single-output evaluation of `compilePolyPredCode` equals `F (a, List.ofFn x)`. -/
@[simp, scoped grind =]
theorem evalSingleCode_compilePolyPredCode {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool)
    (a : α) (n : ℕ) (x : BitString n) :
    evalSingleCode (compilePolyPredCode hF a n) (List.ofFn x) = F (a, List.ofFn x) := by
  rw [← code_compilePolyPredCircuit, evalSingleCode_code, eval_compilePolyPredCircuit]

/-- **Polynomial gate-count bound for `compilePolyPredCircuit`** in `(encA a).length + n`. -/
theorem exists_size_compilePolyPredCircuit_le {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool) :
    ∃ C d : ℕ, ∀ a n, (compilePolyPredCircuit hF a n).size ≤ C * ((encA a).length + n + 2) ^ d := by
  let spec := extractPolyPredSpec hF
  let _ := spec.hfin
  obtain ⟨C₀, hC₀⟩ := exists_size_compileTMCircuit_le spec.tm
  set K := spec.c * 2 ^ spec.d + 3
  refine ⟨C₀ * K ^ 3, 3 * spec.d, fun a n => ?_⟩
  set M := (encA a).length + n + 2
  have hM : 1 ≤ M := by omega
  have hB : (delimit (encA a)).length + n + 1 ≤ 2 * M := by
    rw [length_delimit]
    omega
  have hT : polyPredBudget encA spec.c spec.d a n ≤ spec.c * 2 ^ spec.d * M ^ spec.d := by
    calc polyPredBudget encA spec.c spec.d a n
        ≤ spec.c * (2 * M) ^ spec.d := by
          unfold polyPredBudget
          gcongr
      _ = spec.c * 2 ^ spec.d * M ^ spec.d := by
          rw [mul_pow]
          ring
  have hpow : 1 ≤ M ^ spec.d := Nat.one_le_pow _ _ hM
  have hT2 : max 1 (polyPredBudget encA spec.c spec.d a n) + 2 ≤ K * M ^ spec.d := by
    have hmax : max 1 (polyPredBudget encA spec.c spec.d a n) ≤
        (spec.c * 2 ^ spec.d + 1) * M ^ spec.d := max_le (by nlinarith) (by nlinarith)
    dsimp only [K]
    nlinarith
  have hlog : Nat.log 2 (max 1 (polyPredBudget encA spec.c spec.d a n) + 2) + 1 ≤
      K * M ^ spec.d := by
    have hlt := Nat.log_lt_self 2
      (by omega : max 1 (polyPredBudget encA spec.c spec.d a n) + 2 ≠ 0)
    omega
  calc (compilePolyPredCircuit hF a n).size
      ≤ C₀ * (max 1 (polyPredBudget encA spec.c spec.d a n) + 2) *
          (Nat.log 2 (max 1 (polyPredBudget encA spec.c spec.d a n) + 2) + 1) ^ 2 :=
        hC₀ _ _ _
    _ ≤ C₀ * (K * M ^ spec.d) * (K * M ^ spec.d) ^ 2 := by gcongr
    _ = C₀ * K ^ 3 * M ^ (3 * spec.d) := by ring

/-- Lift a polynomial encoding-length bound `(encA a).length + n + 2 ≤ K * M ^ r` to a uniform
polynomial gate bound on `compilePolyPredCircuit`. -/
theorem size_compilePolyPredCircuit_le_of_poly {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} {hF : ComputableInPolyTime F (encProd encA encBits) encBool}
    {C₀ d₀ K r M : ℕ} {a : α} {n : ℕ}
    (hsize : (compilePolyPredCircuit hF a n).size ≤ C₀ * ((encA a).length + n + 2) ^ d₀)
    (hlen : (encA a).length + n + 2 ≤ K * M ^ r) :
    (compilePolyPredCircuit hF a n).size ≤ C₀ * K ^ d₀ * M ^ (r * d₀) := by
  calc (compilePolyPredCircuit hF a n).size
      ≤ C₀ * ((encA a).length + n + 2) ^ d₀ := hsize
    _ ≤ C₀ * (K * M ^ r) ^ d₀ := by gcongr
    _ = C₀ * K ^ d₀ * M ^ (r * d₀) := by
        rw [mul_pow, ← pow_mul]
        ring

/-- **Uniform polynomial-time code generation for `compilePolyPredCode`** in `(a, 1^n)`. -/
@[fun_prop]
theorem computableInPolyTime_compilePolyPredCode {α : Type} {encA : α ↪ List Bool}
    {F : α × List Bool → Bool} (hF : ComputableInPolyTime F (encProd encA encBits) encBool) :
    ComputableInPolyTime (fun p : α × ℕ => compilePolyPredCode hF p.1 p.2)
      (encProd encA encUnary) encCode := by
  let spec := extractPolyPredSpec hF
  let _ := spec.hfin
  have hpre : ComputableInPolyTime (fun p : α × ℕ => delimit (encA p.1))
      (encProd encA encUnary) encBits :=
    (bitsFrame encA).comp (fst encA encUnary)
  have hn : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd encA encUnary) encUnary :=
    snd encA encUnary
  have hsum : ComputableInPolyTime (fun p : α × ℕ => (delimit (encA p.1)).length + p.2 + 1)
      (encProd encA encUnary) encUnary :=
    unary_add' (unary_add' (length_bits_comp hpre) hn) (const 1)
  have hT : ComputableInPolyTime
      (fun p : α × ℕ => polyPredBudget encA spec.c spec.d p.1 p.2)
      (encProd encA encUnary) encUnary :=
    unary_mul' (const spec.c) ((unary_pow spec.d).comp hsum)
  exact computableInPolyTime_compileTMCode spec.tm hT hpre hn

/-! ### Circuit exception patching -/

private def xorGateCircuit : Circuit signature 2 1 :=
  (Formula.xor (Formula.input (0 : Fin 2)) (Formula.input (1 : Fin 2))).toCircuit

private theorem eval_xorGateCircuit (u : BitString 2) :
    xorGateCircuit.eval interpretation u 0 = (u 0 ^^ u 1) := by
  simp [xorGateCircuit, Formula.eval_toCircuit]

private theorem size_xorGateCircuit : xorGateCircuit.size = 5 := by
  simp [xorGateCircuit, Formula.size_toCircuit]

private theorem or_toCircuit_eq {n : ℕ} (f g : Formula signature n) :
    (f.or g).toCircuit =
      (Circuit.oneGate (σ := signature) .or id).comp (f.toCircuit.append g.toCircuit) := by
  apply Circuit.code_injective
  simp only [Formula.or, Formula.toCircuit, Circuit.code_comp, Circuit.code_append,
    Circuit.code_pi, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero]
  congr 1
  simp [Circuit.appendCodes, Circuit.appendCode, Circuit.shiftCodeWire_zero]

private theorem orList_toCircuit_eq {n : ℕ} (fs : List (Formula signature n)) :
    (Formula.orList fs).toCircuit =
      Circuit.balanced (Circuit.oneGate (σ := signature) .or id) (Formula.const false).toCircuit
        (fs.map Formula.toCircuit) := by
  unfold Formula.orList Formula.balanced Circuit.balanced
  change (fs.balancedFold Formula.or (Formula.const false) id).toCircuit = _
  rw [List.balancedFold_hom Formula.toCircuit
    (op' := fun a b => (Circuit.oneGate (σ := signature) .or id).comp (a.append b))
    or_toCircuit_eq]
  induction fs using List.balancedFold.induct with
  | case1 => simp only [List.map_nil, List.balancedFold_nil]
  | case2 f => simp only [List.map_cons, List.map_nil, List.balancedFold_singleton,
      Function.comp_apply, id_eq]
  | case3 f g fs ihl ihr =>
    rw [List.balancedFold_of_two_le (l := f :: g :: fs) (by simp),
      List.balancedFold_of_two_le (l := (f :: g :: fs).map Formula.toCircuit) (by simp)]
    simp only [List.length_map, ← List.map_take, ← List.map_drop]
    rw [ihl, ihr]

private def exceptionFormula {n : ℕ} (E : List (BitString n)) : Formula signature n :=
  Formula.orList (E.map Formula.minterm)

private theorem eval_exceptionFormula {n : ℕ} (E : List (BitString n)) (x : BitString n) :
    (exceptionFormula E).eval interpretation x = decide (x ∈ E) := by
  apply Bool.eq_iff_iff.mpr
  simp [exceptionFormula, List.any_eq_true]

private theorem size_minterm_le {n : ℕ} (z : BitString n) :
    (Formula.minterm z).size ≤ 2 * n + 1 := by
  cases n with
  | zero => simp [Formula.minterm]
  | succ m =>
    have hne : ((List.finRange (m + 1)).map (Formula.literal z)) ≠ [] := by simp
    have h1 := Formula.size_andList_add_one hne
    have hlit : ∀ i : Fin (m + 1), (Formula.literal z i).size ≤ 1 := fun i => by
      unfold Formula.literal
      split <;> simp
    have hsum : (((List.finRange (m + 1)).map (Formula.literal z)).map Formula.size).sum ≤
        m + 1 := by
      have := List.sum_le_length_nsmul
        (((List.finRange (m + 1)).map (Formula.literal z)).map Formula.size) 1 fun s hs => by
          simp only [List.mem_map, List.mem_finRange, true_and] at hs
          obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hs
          exact hlit i
      simpa using this
    change (Formula.andList ((List.finRange (m + 1)).map (Formula.literal z))).size ≤ _
    simp only [List.length_map, List.length_finRange] at h1
    omega

private theorem size_exceptionFormula_le {n : ℕ} (E : List (BitString n)) :
    (exceptionFormula E).size ≤ E.length * (2 * n + 2) + 1 := by
  cases E with
  | nil => simp [exceptionFormula]
  | cons z zs =>
    have hne : ((z :: zs).map Formula.minterm) ≠ [] := by simp
    have h1 := Formula.size_orList_add_one hne
    have hsum : (((z :: zs).map Formula.minterm).map Formula.size).sum ≤
        (z :: zs).length * (2 * n + 1) := by
      have := List.sum_le_length_nsmul
        (((z :: zs).map Formula.minterm).map Formula.size) (2 * n + 1) fun s hs => by
          simp only [List.mem_map] at hs
          obtain ⟨_, ⟨w, _, rfl⟩, rfl⟩ := hs
          exact size_minterm_le w
      simpa [smul_eq_mul] using this
    change (Formula.orList ((z :: zs).map Formula.minterm)).size ≤ _
    simp only [List.length_map] at h1
    nlinarith

/-- Patch a single-output De Morgan circuit `c₀` by XORing its output with the indicator of a
finite exception list `E`. -/
def patchCircuit {n : ℕ} (c₀ : Circuit signature n 1) (E : List (BitString n)) :
    Circuit signature n 1 :=
  xorGateCircuit.comp (c₀.append (exceptionFormula E).toCircuit)

/-- **Exact semantics of `patchCircuit`**: flips `c₀`'s output on every `x ∈ E` and leaves all
other inputs unchanged. -/
@[simp, scoped grind =]
theorem eval_patchCircuit {n : ℕ} (c₀ : Circuit signature n 1) (E : List (BitString n))
    (x : BitString n) :
    (patchCircuit c₀ E).eval interpretation x 0 =
      (c₀.eval interpretation x 0 ^^ decide (x ∈ E)) := by
  rw [patchCircuit, Circuit.eval_comp, eval_xorGateCircuit, Circuit.eval_append]
  have h0 : Fin.append (c₀.eval interpretation x)
      ((exceptionFormula E).toCircuit.eval interpretation x) (0 : Fin 2) =
      c₀.eval interpretation x 0 :=
    Fin.append_left _ _ (0 : Fin 1)
  have h1 : Fin.append (c₀.eval interpretation x)
      ((exceptionFormula E).toCircuit.eval interpretation x) (1 : Fin 2) =
      (exceptionFormula E).toCircuit.eval interpretation x 0 :=
    Fin.append_right _ _ (0 : Fin 1)
  rw [h0, h1, Formula.eval_toCircuit, eval_exceptionFormula]

/-- Gate count of `patchCircuit c₀ E`. -/
theorem size_patchCircuit_le {n : ℕ} (c₀ : Circuit signature n 1) (E : List (BitString n)) :
    (patchCircuit c₀ E).size ≤ c₀.size + E.length * (2 * n + 2) + 6 := by
  have h := size_exceptionFormula_le E
  simp only [patchCircuit, Circuit.size_comp, Circuit.size_append, size_xorGateCircuit,
    Formula.size_toCircuit]
  omega

/-- Raw circuit code of a single literal on input wire `i` of an `n`-input circuit. -/
private def literalCode (n i : ℕ) (b : Bool) : CircuitCode :=
  if b then ([], [i]) else ([(.not, [i])], [n])

/-- Raw circuit code of a balanced minterm over `n` inputs matching bit list `z`. -/
private def mintermCode (n : ℕ) (z : List Bool) : CircuitCode :=
  Circuit.balancedCode n (Circuit.oneGate (σ := signature) .and id).code
    ([(.const true, [])], [n])
    ((List.range n).map fun i => literalCode n i (z.getD i false))

/-- Raw circuit code of `exceptionFormula E` from a list of raw bit strings. -/
private def exceptionCode (n : ℕ) (E : List (List Bool)) : CircuitCode :=
  Circuit.balancedCode n (Circuit.oneGate (σ := signature) .or id).code
    ([(.const false, [])], [n])
    (E.map (mintermCode n))

/-- Raw circuit code of `patchCircuit` on a base code `code` and raw exception list `E`. -/
def patchCircuitCode (n : ℕ) (code : CircuitCode) (E : List (List Bool)) : CircuitCode :=
  compCode n xorGateCircuit.code (appendCode n code (exceptionCode n E))

private theorem code_const_toCircuit (n : ℕ) (b : Bool) :
    (Formula.const (n := n) b).toCircuit.code = ([(.const b, [])], [n]) := by
  simp [Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
    Circuit.code_oneGate, Circuit.compCode, Circuit.compCodeWire, Circuit.appendCodes]

private theorem code_literal_toCircuit {n : ℕ} (z : BitString n) (i : Fin n) :
    (Formula.literal z i).toCircuit.code = literalCode n i.val (z i) := by
  unfold Formula.literal literalCode
  cases z i
  · simp [Formula.not, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, Circuit.code_wiring, Circuit.compCode, Circuit.compCodeWire,
      Circuit.appendCodes, Circuit.appendCode, Circuit.shiftCodeWire_zero]
  · simp [Formula.toCircuit, Circuit.code_wiring]

private theorem code_minterm_toCircuit {n : ℕ} (z : BitString n) :
    (Formula.minterm z).toCircuit.code = mintermCode n (List.ofFn z) := by
  rw [Formula.minterm, andList_toCircuit_eq, Circuit.code_balanced, mintermCode,
    code_const_toCircuit]
  congr 1
  rw [List.map_map, List.map_map]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, List.getElem_range]
  rw [code_literal_toCircuit]
  have hi : i < n := by simpa using hi₂
  simp [List.getD_eq_getElem?_getD, hi]

private theorem code_exceptionFormula_toCircuit {n : ℕ} (E : List (BitString n)) :
    (exceptionFormula E).toCircuit.code = exceptionCode n (E.map List.ofFn) := by
  rw [exceptionFormula, orList_toCircuit_eq, Circuit.code_balanced, exceptionCode,
    code_const_toCircuit]
  simp [List.map_map, Function.comp_def, code_minterm_toCircuit]

/-- The serialized code of `patchCircuit c₀ E` is `patchCircuitCode n c₀.code (E.map List.ofFn)`. -/
@[simp, scoped grind =]
theorem code_patchCircuit {n : ℕ} (c₀ : Circuit signature n 1) (E : List (BitString n)) :
    (patchCircuit c₀ E).code = patchCircuitCode n c₀.code (E.map List.ofFn) := by
  rw [patchCircuit, Circuit.code_comp, Circuit.code_append, code_exceptionFormula_toCircuit]
  rfl

/-- Decoding `patchCircuitCode` recovers `patchCircuit`. -/
@[simp, scoped grind =]
theorem ofCode_patchCircuitCode {n : ℕ} (c₀ : Circuit signature n 1) (E : List (BitString n)) :
    Circuit.ofCode n 1 (patchCircuitCode n c₀.code (E.map List.ofFn)) =
      some (patchCircuit c₀ E) := by
  rw [← code_patchCircuit, Circuit.ofCode_code]

/-- Raw evaluation of `patchCircuitCode` agrees with `eval_patchCircuit`. -/
@[simp, scoped grind =]
theorem evalSingleCode_patchCircuitCode {n : ℕ} (c₀ : Circuit signature n 1)
    (E : List (BitString n)) (x : BitString n) :
    evalSingleCode (patchCircuitCode n c₀.code (E.map List.ofFn)) (List.ofFn x) =
      (c₀.eval interpretation x 0 ^^ decide (x ∈ E)) := by
  rw [← code_patchCircuit, evalSingleCode_code, eval_patchCircuit]

@[local fun_prop]
private theorem computableInPolyTime_literalCode {α : Type} {encIn : α ↪ List Bool}
    {n i : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime n encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => literalCode (n a) (i a) (b a)) encIn encCode := by
  unfold literalCode
  have hT : ComputableInPolyTime (fun a => (([], [i a]) : CircuitCode)) encIn encCode := by
    polytime
  have hF : ComputableInPolyTime (fun a => ([(Op.not, [i a])], [n a])) encIn encCode := by
    polytime
  exact ComputableInPolyTime.ite' hb hT hF

@[local fun_prop]
private theorem computableInPolyTime_mintermCode {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {z : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hz : ComputableInPolyTime z encIn encBits) :
    ComputableInPolyTime (fun a => mintermCode (n a) (z a)) encIn encCode := by
  unfold mintermCode
  have hnb : ComputableInPolyTime n encIn encNat := unary_to_binary.comp hn
  have hunit : ComputableInPolyTime (fun a => ([(Op.const true, [])], [n a])) encIn encCode := by
    polytime
  have hleaves : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun i => literalCode (n a) i ((z a).getD i false))
      encIn (encList encCode) := by
    refine mapWithInput (range.comp hn) ?_
    have h1 := fst encIn encUnary
    have h2 := snd encIn encUnary
    have hget : ComputableInPolyTime (fun p : α × ℕ => (z p.1).getD p.2 false)
        (encProd encIn encUnary) encBool :=
      (bitsGetD false).comp ((hz.comp h1).prod h2)
    exact computableInPolyTime_literalCode (hnb.comp h1) (unary_to_binary.comp h2) hget
  exact Circuit.computableInPolyTime_balancedCode hnb (const _) hunit hleaves

/-- **Uniform polynomial-time code generation for `patchCircuitCode`** from unary `n`, base code,
and raw exception list `E`. -/
@[fun_prop]
theorem computableInPolyTime_patchCircuitCode {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {code : α → CircuitCode} {E : α → List (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encCode)
    (hE : ComputableInPolyTime E encIn (encList encBits)) :
    ComputableInPolyTime (fun a => patchCircuitCode (n a) (code a) (E a)) encIn encCode := by
  unfold patchCircuitCode exceptionCode
  have hnb : ComputableInPolyTime n encIn encNat := unary_to_binary.comp hn
  have hunit : ComputableInPolyTime (fun a => ([(Op.const false, [])], [n a])) encIn encCode := by
    polytime
  have hminterms : ComputableInPolyTime (fun a => (E a).map (mintermCode (n a)))
      encIn (encList encCode) :=
    mapWithInput hE (computableInPolyTime_mintermCode (hn.comp (fst encIn encBits))
      (snd encIn encBits))
  have hex : ComputableInPolyTime (fun a => exceptionCode (n a) (E a)) encIn encCode :=
    Circuit.computableInPolyTime_balancedCode hnb (const _) hunit hminterms
  exact computableInPolyTime_compCode hnb (const xorGateCircuit.code)
    (computableInPolyTime_appendCode hnb hcode hex)

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let hF : ComputableInPolyTime (fun p : Bool × List Bool => p.1)
        (encProd encBool encBits) encBool := fst encBool encBits
    (compilePolyPredCircuit hF true 0).eval interpretation Fin.elim0 0 = true := by
  simp

private example (c₀ : Circuit signature 0 1) :
    (patchCircuit c₀ []).eval interpretation Fin.elim0 0 = c₀.eval interpretation Fin.elim0 0 := by
  simp

private example (c₀ : Circuit signature 1 1) (z : BitString 1) :
    (patchCircuit c₀ [z]).eval interpretation z 0 = !c₀.eval interpretation z 0 := by
  simp

end Cslib.MachineLearning.UniformLearning
