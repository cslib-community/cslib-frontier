/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.TwinPolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.Nat.SqrtLog
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time uniform AC⁰ with negations at the inputs

One machine must print the circuit for each length. A bound on the number of gates alone would
not even bound the length of one AND gate's list of arguments.

In the native basis a circuit can negate an intermediate result and can use gates with no
arguments. In the input convention of [Vadhan, Definition 7.26][Vadhan2012], the inputs supply
both polarities and both constants. The computation gates are AND and OR. The two conventions
give the same languages with polynomial-time generation. At lengths zero and one the forward
translation uses no gates. At larger lengths it makes two gates per original gate, not the
unchanged gate count mentioned in footnote 3.

## Main definitions

* `Cslib.Circuits.Boolean.PUniformAC0`: constant depth and a polynomial-time printer on unary
  lengths, over the native unbounded fan-in basis.

## Main results

* `Cslib.Circuits.Boolean.mem_PUniformAC0_iff_literals`: the equivalent presentation with literal
  and constant inputs, positive fan-in AND and OR gates, and size at most `n ^ c` at every length.

## References

* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012], Definition 7.26, p. 236 (PDF p. 239).
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- Languages decided by unbounded fan-in circuits of constant depth whose codes one
polynomial-time machine prints on input the length in unary. The code lists each gate with
its arguments and every output, so polynomial size follows from the printing time. -/
@[expose] def PUniformAC0 : Set (Language Bool) :=
  {L | ∃ C : (n : ℕ) → Circuit Unbounded.signature n 1,
    Circuit.ComputableCircuitCode C encUnary Unbounded.encOp ∧ ∃ d, ∀ n,
      (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧ (C n).depth ≤ d}

namespace Unbounded

variable {n g : ℕ}

/-! ### Replacing empty gates by gates that read constant inputs -/

-- The extra input after the variables is false. Its negative rail is true.
private def useConstants (n : ℕ) {g : ℕ} (l : Line signature (n + 1 + (n + 1)) g) :
    Line signature (n + 1 + (n + 1)) g :=
  if l.op = .and 0 then ⟨.and 1, fun _ => .input (Fin.natAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))⟩
  else if l.op = .or 0 then
    ⟨.or 1, fun _ => .input (Fin.castAdd (n + 1) (Fin.natAdd n (0 : Fin 1)))⟩
  else l

private def useConstantsCode (n : ℕ) (gate : Op × List ℕ) : Op × List ℕ :=
  if gate.1 = .and 0 then (.and 1, [n + 1 + n])
  else if gate.1 = .or 0 then (.or 1, [n])
  else gate

private theorem code_and_basis_useConstants (p : Program signature (n + 1 + (n + 1)) g) :
    (p.mapLines (useConstants n)).code = p.code.map (useConstantsCode n) ∧
    ∀ i, let op := ((p.mapLines (useConstants n)).lines i).op
         (op ≠ .not ∧ 0 < op.arity) ↔ (p.lines i).op ≠ .not := by
  induction p with
  | empty => simp
  | gate p l ih =>
    rcases l with ⟨_ | (_ | k) | (_ | k), w⟩ <;>
      simp [ih.1, ih.2, Fin.forall_fin_succ', useConstants, useConstantsCode, Op.arity, Line.code,
        -Fin.natAdd_eq_addNat]

private theorem eval_useConstants (D : Circuit signature (n + 1 + (n + 1)) 1) (x : BitString n) :
    let y := AltFormula.literals (Fin.append x fun _ : Fin 1 => false)
    (D.mapLines (useConstants n)).eval interpretation y = D.eval interpretation y := by
  apply Circuit.eval_mapLines_at
  rintro _ ⟨_ | (_ | _) | (_ | _), _⟩ _ <;>
    simp [useConstants, Line.eval, AltFormula.literals, -Fin.natAdd_eq_addNat]

private theorem depth_useConstants (D : Circuit signature (n + 1 + (n + 1)) 1) :
    (D.mapLines (useConstants n)).depth = D.depth :=
  congrArg (fun y : Fin 1 → ℕ => Fin.foldl 1 (fun d i => max d (y i)) 0)
    (D.eval_mapLines_at (f := useConstants n) (J := depthInterpretation fun _ => 1)
      (I := depthInterpretation fun _ => 1) (fun _ => 0)
      (by rintro _ ⟨_ | (_ | _) | (_ | _), _⟩ _ <;> rfl))

/-- Allow one extra variable, fix it to false, then make its two rails the constant inputs. -/
private def onLiterals (C : Circuit signature n 1) : Circuit signature (n + 1 + (n + 1)) 1 :=
  (twinCircuit (C.comp (Circuit.wiring signature (Fin.castAdd 1)))).mapLines (useConstants n)

/-! ### Returning to ordinary inputs -/

private def sources (n : ℕ) : Circuit signature n (n + 1 + (n + 1)) :=
  (AltFormula.literalsCircuit (n + 1)).comp
    ((Circuit.id signature n).append (Circuit.oneGate (.or 0) Fin.elim0))

open Circuit ComputableInPolyTime

private theorem print_sources : Circuit.ComputableCircuitCode sources encUnary encOp := by
  unfold sources AltFormula.literalsCircuit
  apply computableCircuitCode_of_computableInPolyTime
  refine computableInPolyTime_code_comp unary_to_binary
    (computableInPolyTime_code_append ?_ (computableInPolyTime_code_id ?_)
      (computableInPolyTime_code_pi ?_ ?_ ?_))
    (computableInPolyTime_code_append unary_to_binary (computableInPolyTime_code_id id') ?_)
  all_goals try simp only [code_oneGate, List.ofFn_succ, List.ofFn_zero, Op.arity]
  all_goals polytime

/-! ### Exact size bounds at the two short lengths -/

-- Every Boolean function of at most one variable is a constant or a literal.
private theorem short_output (n : ℕ) (hn : n < 2) :
    ∀ f : BitString n → Bool, ∃ i : Fin (n + 1 + (n + 1)), ∀ x : BitString n,
      AltFormula.literals (Fin.append x fun _ : Fin 1 => false) i = f x := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  all_goals decide +kernel

private def patch (C : (n : ℕ) → Circuit signature n 1) (i : Fin 2) (j : Fin 4) :
    (n : ℕ) → Circuit signature (n + 1 + (n + 1)) 1
  | 0 => Circuit.wiring signature fun _ => i
  | 1 => Circuit.wiring signature fun _ => j
  | n + 2 => onLiterals (C (n + 2))

private theorem code_patch (C : (n : ℕ) → Circuit signature n 1) (i : Fin 2) (j : Fin 4) :
    (patch C i j n).code =
      if n = 0 then ([], [i.val]) else if n = 1 then ([], [j.val]) else
        let t := twinCircuit ((C n).comp (Circuit.wiring signature (Fin.castAdd 1)))
        (t.code.1.map (useConstantsCode n), t.code.2) := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact Prod.ext (code_and_basis_useConstants _).1 rfl

private theorem print_patch {C : (n : ℕ) → Circuit signature n 1}
    (h : Circuit.ComputableCircuitCode C encUnary encOp) (i : Fin 2) (j : Fin 4) :
    Circuit.ComputableCircuitCode (patch C i j) encUnary encOp := by
  have hn : ComputableInPolyTime (fun n => n + 1) encUnary encNat := by polytime
  have ht := computableInPolyTime_code (computableCircuitCode_twinCircuit hn
    (computableCircuitCode_comp hn h (computableCircuitCode_wiring (sel := fun _ => Fin.castAdd 1)
      id' (computableInPolyTime_withFinUnary_val_binary id'))))
  apply computableCircuitCode_of_computableInPolyTime
  simp only [code_patch]
  polytime [useConstantsCode]

end Unbounded

open Unbounded (onLiterals print_patch patch short_output sources print_sources
  code_and_basis_useConstants op_lines_twinCircuit_ne_not depth_useConstants eval_useConstants
  eval_twinCircuit)

/-- **Polynomial-time uniform AC⁰ on literals and constants** [Vadhan, Definition 7.26][Vadhan2012].
The input bank lists the bits of `x`, false, their negations and true. Only nonempty AND and OR
gates count toward the size. Thus the depth counts edges from a source to the output.
There is one printer, independent of the data bits, and the size bound has no additive constant
or finite exceptions. This is the deterministic class, not the randomized variant. -/
theorem mem_PUniformAC0_iff_literals {L : Language Bool} :
    L ∈ PUniformAC0 ↔
      ∃ C : (n : ℕ) → Circuit Unbounded.signature (n + 1 + (n + 1)) 1,
        Circuit.ComputableCircuitCode C encUnary Unbounded.encOp ∧ ∃ c k : ℕ, ∀ n,
          (∀ i, let op := ((C n).program.lines i).op
                op ≠ .not ∧ 0 < op.arity) ∧
          (C n).size ≤ n ^ c ∧ (C n).depth ≤ k ∧
          ∀ x : BitString n, (C n).eval Unbounded.interpretation
            (AltFormula.literals (Fin.append x fun _ : Fin 1 => false)) = single (L.slice n) x := by
  constructor
  · rintro ⟨C, hp, d, hC⟩
    obtain ⟨i, hi⟩ := short_output 0 (by decide) (L.slice 0)
    obtain ⟨j, hj⟩ := short_output 1 (by decide) (L.slice 1)
    have h := print_patch hp i j
    obtain ⟨a, b, hl⟩ := h.computableInPolyTime.fst'.length_list'.polyBounded_length.exists_le
    refine ⟨patch C i j, h, a + 2 * b, d, ?_⟩
    rintro (_ | _ | n)
    · exact ⟨fun k => k.elim0, Nat.zero_le _, Nat.zero_le _, fun x => funext fun _ => hi x⟩
    · exact ⟨fun k => k.elim0, Nat.zero_le _, Nat.zero_le _, fun x => funext fun _ => hj x⟩
    · obtain ⟨he, hd⟩ := hC (n + 2)
      refine ⟨fun k => ((code_and_basis_useConstants _).2 k).2
        (op_lines_twinCircuit_ne_not _ k), ?_, ?_, fun x => ?_⟩
      · refine le_trans ?_ (Nat.mul_add_one_pow_add_le_pow (a := a) (b := 0) (d := b) (by omega))
        simpa [← Circuit.length_code_fst] using hl (n + 2)
      · circuit_bound [patch, onLiterals, depth_useConstants, Unbounded.depth_twinCircuit]
      · simpa [patch, onLiterals, eval_useConstants, eval_twinCircuit, circuit_simps,
          Function.comp_def] using he x
  · rintro ⟨C, hp, _, k, hC⟩
    refine ⟨fun n => (C n).comp (sources n),
      Circuit.computableCircuitCode_comp ComputableInPolyTime.unary_to_binary hp print_sources,
      k + 2, fun n => ?_⟩
    obtain ⟨_, _, hd, he⟩ := hC n
    refine ⟨fun x => ?_, by circuit_bound [sources, Circuit.id]⟩
    rw [Circuit.eval_comp, sources, Circuit.eval_comp, AltFormula.eval_literalsCircuit,
      Circuit.eval_append]
    exact he x

-- One OR reads all the bits. At length zero its value is false, but the source convention
-- needs no gate at all: the translated circuit returns the false input.
private example : Language.ofSlices (fun n (x : BitString n) => decide (∃ i, x i = true)) ∈
    PUniformAC0 := by
  refine ⟨fun n => Circuit.oneGate (σ := Unbounded.signature) (.or n) id, ?_, 1, fun n => ?_⟩
  · have hargs : ComputableInPolyTime (fun n : ℕ => List.ofFn fun i : Fin n => i.val)
        encUnary (encList encNat) :=
      Circuit.computableInPolyTime_ofFn_unary ComputableInPolyTime.id'
        (Circuit.computableInPolyTime_withFinUnary_val_binary ComputableInPolyTime.id')
    apply Circuit.computableCircuitCode_of_computableInPolyTime
    simp only [Circuit.code_oneGate]
    exact ((Unbounded.computableInPolyTime_or.prod hargs).cons' (.const [])).prod
      (ComputableInPolyTime.unary_to_binary.cons' (.const []))
  · rw [Language.slice_ofSlices, Circuit.depth_oneGate]
    exact ⟨fun _ => rfl, le_rfl⟩

end Cslib.Circuits.Boolean
