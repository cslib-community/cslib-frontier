/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation.Extraction
public import CslibFrontier.Logics.Propositional.Resolution.Interpolation.MonotoneExtraction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Extracting interpolants in polynomial time

The extraction of interpolant circuits from resolution refutations
(`Cslib.Logic.PL.CNF.interpolantCode`) runs in polynomial time
(`Cslib.Logic.PL.CNF.computableInPolyTime_interpolantCode`). Its input is the number `n` of
inputs of the circuit in unary, as in `Cslib.Circuits.Boolean.encCircuit`, then the two formulas
and the lines; a variable is a shared variable in binary or a private variable in any encoding with
decidable equality, and clauses and formulas are encoded as lists, as in
`CslibFrontier.Logics.Propositional.CNF.PolyTime`. Its output is the code of the circuit in the
binary encoding `Cslib.Circuits.Boolean.encCode`.

Together with `Cslib.Logic.PL.CNF.IsProof.ofCode_interpolantCode`, this is the effective form of
feasible interpolation [Krajíček, Theorem 6.1][Krajicek1997], [Pudlák, Theorem 1][Pudlak1997]:
the interpolant circuit of a refutation whose shared variables are below `n` is computed from its
lines in polynomial time. The bound is not explicit; each line is justified by scanning all pairs
of earlier lines and all literals of the first, so the running time is polynomial in the number of
lines and their widths.

The same holds for the monotone interpolant (`Cslib.Logic.PL.CNF.monotoneInterpolantCode`), from
the same input, with its output in the binary encoding of monotone circuits
`Cslib.Circuits.Monotone.encCode`
(`Cslib.Logic.PL.CNF.computableInPolyTime_monotoneInterpolantCode`), sharing the polynomial-time
line search and fixed-stride code assembly of `Cslib.Logic.PL.Interpolant.gatesOf`.
Together with `Cslib.Logic.PL.CNF.IsProof.ofCode_monotoneInterpolantCode`, this is the effective
form of monotone feasible interpolation [Pudlák, Theorem 2][Pudlak1997].

## Main results

* `Cslib.Logic.PL.CNF.computableInPolyTime_interpolantCode`: the extraction runs in polynomial
  time.
* `Cslib.Logic.PL.CNF.computableInPolyTime_monotoneInterpolantCode`: so does the extraction of the
  monotone interpolant.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

variable {Y Z : Type}

namespace Interpolant

variable {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}

/-! ### Variables and step search -/

/-- Mapping the right summand while fixing `ℕ` on the left is polynomial-time. -/
private theorem sumMap_id {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (Sum.map id f : ℕ ⊕ α → ℕ ⊕ β) (encSum encNat encA)
      (encSum encNat encB) := by
  have heq : (Sum.map id f : ℕ ⊕ α → ℕ ⊕ β) = Sum.elim Sum.inl (fun a => Sum.inr (f a)) := by
    funext x
    cases x <;> rfl
  rw [heq]
  fun_prop

/-- The embedding of the `A`-variables is polynomial-time. -/
private theorem sumMap_inl :
    ComputableInPolyTime (Sum.map id Sum.inl : ℕ ⊕ Y → ℕ ⊕ (Y ⊕ Z)) (encSum encNat encY)
      (encSum encNat (encSum encY encZ)) :=
  sumMap_id (sumInl _ _)

/-- The embedding of the `B`-variables is polynomial-time. -/
private theorem sumMap_inr :
    ComputableInPolyTime (Sum.map id Sum.inr : ℕ ⊕ Z → ℕ ⊕ (Y ⊕ Z)) (encSum encNat encZ)
      (encSum encNat (encSum encY encZ)) :=
  sumMap_id (sumInr _ _)

/-- A candidate step is encoded as the tuple of its fields, with unary positions. -/
private enc_structure encStep (V : Type) (encV : V ↪ List Bool) : Step V where
  left : (encClause encV), leftIndex : encUnary,
  right : (encClause encV), rightIndex : encUnary, pivot : encV

/-- Candidate resolution steps are listed in polynomial time. -/
@[local fun_prop]
private theorem candidates_polyTime {V : Type} {encV : V ↪ List Bool} :
    ComputableInPolyTime (candidates (V := V)) (encList (encClause encV))
      (encList (encStep V encV)) := by
  polytime [candidates]

section PolymorphicPolyTime

variable [DecidableEq Y] [DecidableEq Z]

/-- Resolvents are computed in polynomial time. -/
@[local fun_prop]
private theorem resolvent_polyTime {α : Type} {enc : α ↪ List Bool}
    {c₁ c₂ : α → Clause (ℕ ⊕ (Y ⊕ Z))} {v : α → ℕ ⊕ (Y ⊕ Z)}
    (hc₁ : ComputableInPolyTime c₁ enc (encClause (encSum encNat (encSum encY encZ))))
    (hc₂ : ComputableInPolyTime c₂ enc (encClause (encSum encNat (encSum encY encZ))))
    (hv : ComputableInPolyTime v enc (encSum encNat (encSum encY encZ))) :
    ComputableInPolyTime (fun a => (c₁ a).resolvent (c₂ a) (v a)) enc
      (encClause (encSum encNat (encSum encY encZ))) := by
  polytime [Clause.resolvent]

/-- Input bundle for a resolution-step gate builder in interpolant extraction. -/
private structure StepGateIn (Y Z : Type) where
  /-- Left-side CNF formula `A`. -/
  formulaA : CNF (ℕ ⊕ Y)
  /-- Base wire index for newly emitted gates. -/
  base : ℕ
  /-- Wire index of the first premise clause. -/
  w₁ : ℕ
  /-- Wire index of the second premise clause. -/
  w₂ : ℕ
  /-- Pivot variable resolved at this step. -/
  pivot : ℕ ⊕ (Y ⊕ Z)

/-- Private flattened right-nested `encProd` encoding of `StepGateIn Y Z` (`formulaA`, `base`,
`w₁`, `w₂`, `pivot` with binary wire indices `encNat`); purely private helper layout (no public
encoded words change). -/
private enc_structure encStepGateIn (Y : Type) (Z : Type)
    (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool) : StepGateIn Y Z where
  formulaA : (encCNFOver (encSum encNat encY)),
  base : encNat,
  w₁ : encNat,
  w₂ : encNat,
  pivot : (encSum encNat (encSum encY encZ))

/-- Input bundle for computing the fixed-stride gates of a single resolution line. -/
private structure LineGateIn (Y Z : Type) where
  /-- Number of shared input variables. -/
  numInputs : ℕ
  /-- Left-side CNF formula `A`. -/
  formulaA : CNF (ℕ ⊕ Y)
  /-- Right-side CNF formula `B`. -/
  formulaB : CNF (ℕ ⊕ Z)
  /-- Clauses derived on earlier lines of the proof. -/
  earlier : List (Clause (ℕ ⊕ (Y ⊕ Z)))
  /-- Target clause of the current resolution line. -/
  clause : Clause (ℕ ⊕ (Y ⊕ Z))

/-- Private flattened right-nested `encProd` encoding of `LineGateIn Y Z` (`numInputs` in unary
`encUnary`, `formulaA`, `formulaB`, `earlier`, `clause`); purely private helper layout (no public
encoded words change). -/
private enc_structure encLineGateIn (Y : Type) (Z : Type)
    (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool) : LineGateIn Y Z where
  numInputs : encUnary,
  formulaA : (encCNFOver (encSum encNat encY)),
  formulaB : (encCNFOver (encSum encNat encZ)),
  earlier : (encList (encClause (encSum encNat (encSum encY encZ)))),
  clause : (encClause (encSum encNat (encSum encY encZ)))

/-- Fixed-stride gates of a line are computed in polynomial time whenever the resolution-step gate
builder `step` is polynomial-time. -/
private theorem lineGatesOf_polyTime {Op : Type} {encOp : Op ↪ List Bool}
    (s : ℕ) (constOp : Bool → Op)
    {step : CNF (ℕ ⊕ Y) → ℕ → ℕ → ℕ → (ℕ ⊕ (Y ⊕ Z)) → List (Op × List ℕ)}
    (hstep : ComputableInPolyTime
      (fun r : StepGateIn Y Z => step r.formulaA r.base r.w₁ r.w₂ r.pivot)
      (encStepGateIn Y Z encY encZ)
      (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun q : LineGateIn Y Z =>
          lineGatesOf s constOp (step q.formulaA) q.numInputs q.formulaA q.formulaB
            q.earlier q.clause)
      (encLineGateIn Y Z encY encZ)
      (encList (Circuit.encGate encOp)) := by
  have _ := CNF.computableInPolyTime_relabel (sumMap_inl (encY := encY) (encZ := encZ))
  have _ := CNF.computableInPolyTime_relabel (sumMap_inr (encY := encY) (encZ := encZ))
  have _ := encLineGateIn_numInputs_polyTime Y Z encY encZ id'
  have _ := encLineGateIn_formulaA_polyTime Y Z encY encZ id'
  have _ := encLineGateIn_formulaB_polyTime Y Z encY encZ id'
  have _ := encLineGateIn_earlier_polyTime Y Z encY encZ id'
  have _ := encLineGateIn_clause_polyTime Y Z encY encZ id'
  have hfind_eq : (fun q : LineGateIn Y Z => findStep q.earlier q.clause) =
      fun x => (candidates x.earlier).find? fun t =>
        decide ((t.pivot, true) ∈ t.left ∧ (t.pivot, false) ∈ t.right ∧
          t.left.resolvent t.right t.pivot = x.clause) := by
    funext q
    unfold findStep
    refine congrArg (List.find? · (candidates q.earlier)) (funext fun t => ?_)
    exact congrArg (@decide _) (Subsingleton.elim _ _)
  have hbody : ComputableInPolyTime
      (fun p : LineGateIn Y Z × Step (ℕ ⊕ (Y ⊕ Z)) =>
        step p.1.formulaA (p.1.numInputs + s * p.1.earlier.length)
          (p.1.numInputs + s * p.2.leftIndex + (s - 1))
          (p.1.numInputs + s * p.2.rightIndex + (s - 1)) p.2.pivot)
      (encProd (encLineGateIn Y Z encY encZ)
        (encStep (ℕ ⊕ (Y ⊕ Z)) (encSum encNat (encSum encY encZ))))
      (encList (Circuit.encGate encOp)) := by
    refine hstep.comp (g := fun p : LineGateIn Y Z × Step (ℕ ⊕ (Y ⊕ Z)) =>
      ⟨p.1.formulaA, p.1.numInputs + s * p.1.earlier.length,
        p.1.numInputs + s * p.2.leftIndex + (s - 1),
        p.1.numInputs + s * p.2.rightIndex + (s - 1), p.2.pivot⟩) ?_
    exact encStepGateIn_mk_polyTime Y Z encY encZ (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime)
  unfold lineGatesOf
  simp only [show ∀ q : LineGateIn Y Z,
      findStep q.earlier q.clause = (candidates q.earlier).find? fun t =>
        decide ((t.pivot, true) ∈ t.left ∧ (t.pivot, false) ∈ t.right ∧
          t.left.resolvent t.right t.pivot = q.clause) from fun q => congrFun hfind_eq q]
  polytime

/-- Fixed-stride interpolant code extraction runs in polynomial time whenever its resolution-step
gate builder `step` does. -/
private theorem codeOf_polyTime {Op : Type} {encOp : Op ↪ List Bool}
    (s : ℕ) (constOp : Bool → Op)
    {step : CNF (ℕ ⊕ Y) → ℕ → ℕ → ℕ → (ℕ ⊕ (Y ⊕ Z)) → List (Op × List ℕ)}
    (hstep : ComputableInPolyTime
      (fun r : StepGateIn Y Z => step r.formulaA r.base r.w₁ r.w₂ r.pivot)
      (encStepGateIn Y Z encY encZ)
      (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun p : ℕ × (CNF (ℕ ⊕ Y) × CNF (ℕ ⊕ Z)) ×
        List (Clause (ℕ ⊕ (Y ⊕ Z))) =>
          (gatesOf s constOp (step p.2.1.1) p.1 p.2.1.1 p.2.1.2 p.2.2.reverse,
            [outputWireOf s p.1 p.2.2.reverse]))
      (encProd encUnary (encProd (encProd (encCNFOver (encSum encNat encY))
        (encCNFOver (encSum encNat encZ)))
        (encList (encClause (encSum encNat (encSum encY encZ))))))
      (Circuit.encCode encOp) := by
  have hline : ComputableInPolyTime
      (fun q : (ℕ × (CNF (ℕ ⊕ Y) × CNF (ℕ ⊕ Z)) × List (Clause (ℕ ⊕ (Y ⊕ Z)))) ×
          (Clause (ℕ ⊕ (Y ⊕ Z)) × ℕ) =>
        lineGatesOf s constOp (step q.1.2.1.1) q.1.1 q.1.2.1.1 q.1.2.1.2
          (q.1.2.2.reverse.take q.2.2) q.2.1)
      (encProd (encProd encUnary (encProd (encProd (encCNFOver (encSum encNat encY))
        (encCNFOver (encSum encNat encZ)))
        (encList (encClause (encSum encNat (encSum encY encZ))))))
        (encProd (encClause (encSum encNat (encSum encY encZ))) encUnary))
      (encList (Circuit.encGate encOp)) :=
    (lineGatesOf_polyTime (encY := encY) (encZ := encZ) s constOp hstep).comp
      (encLineGateIn_mk_polyTime Y Z encY encZ (by polytime) (by polytime)
        (by polytime) (by polytime) (by polytime))
  polytime [gatesOf, outputWireOf]

end PolymorphicPolyTime

/-! ### De Morgan gates -/

/-- The gates of a De Morgan resolution step are computed in polynomial time from the wires, in
binary, and the variable. -/
private theorem resolventGates_polyTime :
    ComputableInPolyTime (fun r : StepGateIn Y Z => resolventGates r.base r.w₁ r.w₂ r.pivot)
      (encStepGateIn Y Z encY encZ)
      (encList encGate) := by
  have heq : ∀ base w₁ w₂ (v : ℕ ⊕ (Y ⊕ Z)), resolventGates base w₁ w₂ v =
      v.elim
        (fun i =>
          [(.not, [i]), (.and, [base, w₁]), (.and, [i, w₂]), (.or, [base + 1, base + 2])])
        (fun yz => yz.elim
          (fun _ =>
            [(.const false, []), (.const false, []), (.const false, []), (.or, [w₁, w₂])])
          (fun _ =>
            [(.const false, []), (.const false, []), (.const false, []), (.and, [w₁, w₂])])) := by
    rintro _ _ _ (_ | _ | _) <;> rfl
  have _ := encStepGateIn_base_polyTime Y Z encY encZ id'
  have _ := encStepGateIn_w₁_polyTime Y Z encY encZ id'
  have _ := encStepGateIn_w₂_polyTime Y Z encY encZ id'
  have _ := encStepGateIn_pivot_polyTime Y Z encY encZ id'
  simp only [heq]
  polytime

end Interpolant

variable [DecidableEq Y] [DecidableEq Z]

/-- **Extracting interpolants in polynomial time.** The code of the interpolant circuit of a
resolution refutation (`Cslib.Logic.PL.CNF.interpolantCode`) is computed in polynomial time from
the number of inputs in unary, the two formulas and the lines of the refutation. Shared variables
are written in binary, private variables in any encodings `encY` and `encZ`, and the circuit code
in the binary encoding `Cslib.Circuits.Boolean.encCode`. On a refutation whose shared variables
are below the number of inputs, the code is that of a circuit computing an interpolant
(`Cslib.Logic.PL.CNF.IsProof.ofCode_interpolantCode`). -/
theorem CNF.computableInPolyTime_interpolantCode (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool) :
    ComputableInPolyTime (fun ((n, (A, B), ls) : ℕ × (CNF (ℕ ⊕ Y) × CNF (ℕ ⊕ Z)) ×
        List (Clause (ℕ ⊕ (Y ⊕ Z)))) => CNF.interpolantCode n A B ls)
      (encProd encUnary (encProd (encProd (encCNFOver (encSum encNat encY))
        (encCNFOver (encSum encNat encZ)))
        (encList (encClause (encSum encNat (encSum encY encZ))))))
      encCode := by
  unfold CNF.interpolantCode Interpolant.gates Interpolant.outputWire
  exact Interpolant.codeOf_polyTime 4 Op.const
    (step := fun _ => Interpolant.resolventGates) Interpolant.resolventGates_polyTime

/-! ### Monotone gates -/

namespace MonotoneInterpolant

variable {encY : Y ↪ List Bool} {encZ : Z ↪ List Bool}

omit [DecidableEq Y] [DecidableEq Z] in
/-- The polarity test is polynomial-time. -/
private theorem positive_polyTime :
    ComputableInPolyTime (positive (X := ℕ) (Y := Y))
      (encCNFOver (encSum encNat encY)) encBool := by
  have hr : ∀ v : ℕ ⊕ Y, v.isRight = v.elim (fun _ => false) (fun _ => true) := by
    rintro (_ | _) <;> rfl
  unfold positive
  simp only [hr]
  polytime

omit [DecidableEq Y] [DecidableEq Z] in
/-- The gates of a monotone resolution step are computed in polynomial time from the formula `A`,
the wires in binary, and the variable. -/
private theorem resolventGates_polyTime :
    ComputableInPolyTime (fun r : Interpolant.StepGateIn Y Z =>
        resolventGates (positive r.formulaA) r.base r.w₁ r.w₂ r.pivot)
      (Interpolant.encStepGateIn Y Z encY encZ)
      (encList Monotone.encGate) := by
  have heq : ∀ pos base w₁ w₂ (v : ℕ ⊕ (Y ⊕ Z)), resolventGates pos base w₁ w₂ v =
      v.elim
        (fun i => if pos then [(.or, [i, w₁]), (.and, [base, w₂])]
          else [(.and, [i, w₂]), (.or, [base, w₁])])
        (fun yz => yz.elim
          (fun _ => [(.const false, []), (.or, [w₁, w₂])])
          (fun _ => [(.const false, []), (.and, [w₁, w₂])])) := by
    rintro _ _ _ _ (_ | _ | _) <;> rfl
  have hpos := positive_polyTime (encY := encY)
  have _ := Interpolant.encStepGateIn_formulaA_polyTime Y Z encY encZ id'
  have _ := Interpolant.encStepGateIn_base_polyTime Y Z encY encZ id'
  have _ := Interpolant.encStepGateIn_w₁_polyTime Y Z encY encZ id'
  have _ := Interpolant.encStepGateIn_w₂_polyTime Y Z encY encZ id'
  have _ := Interpolant.encStepGateIn_pivot_polyTime Y Z encY encZ id'
  simp only [heq]
  polytime

end MonotoneInterpolant

/-- **Extracting monotone interpolants in polynomial time.** The code of the monotone interpolant
circuit of a resolution refutation (`Cslib.Logic.PL.CNF.monotoneInterpolantCode`) is computed in
polynomial time from the number of inputs in unary, the two formulas and the lines of the
refutation, encoded as for `Cslib.Logic.PL.CNF.computableInPolyTime_interpolantCode`; the circuit
code is written in the binary encoding `Cslib.Circuits.Monotone.encCode`. On a refutation whose
shared variables are below the number of inputs and occur only positively in `A` or only
negatively in `B`, the code is that of a monotone circuit computing an interpolant
(`Cslib.Logic.PL.CNF.IsProof.ofCode_monotoneInterpolantCode`). -/
theorem CNF.computableInPolyTime_monotoneInterpolantCode (encY : Y ↪ List Bool)
    (encZ : Z ↪ List Bool) :
    ComputableInPolyTime (fun ((n, (A, B), ls) : ℕ × (CNF (ℕ ⊕ Y) × CNF (ℕ ⊕ Z)) ×
        List (Clause (ℕ ⊕ (Y ⊕ Z)))) => CNF.monotoneInterpolantCode n A B ls)
      (encProd encUnary (encProd (encProd (encCNFOver (encSum encNat encY))
        (encCNFOver (encSum encNat encZ)))
        (encList (encClause (encSum encNat (encSum encY encZ))))))
      Monotone.encCode := by
  unfold CNF.monotoneInterpolantCode MonotoneInterpolant.gates MonotoneInterpolant.outputWire
  exact Interpolant.codeOf_polyTime 2 Monotone.Op.const
    (step := fun A => MonotoneInterpolant.resolventGates (MonotoneInterpolant.positive A))
    MonotoneInterpolant.resolventGates_polyTime

end Cslib.Logic.PL
