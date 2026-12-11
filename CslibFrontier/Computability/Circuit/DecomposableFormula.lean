/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.DecomposableGates
public import CslibFrontier.Computability.Circuit.Formula

/-!
# Decomposable formulas

The inputs read by a formula are its value in the support interpretation, which unions the
supports of the arguments of every operation. A formula *decomposes* at the operations satisfying
`product` when distinct arguments of each such node read disjoint sets of inputs
(`Cslib.Circuits.Formula.DecomposesOver`, measured by input supports `S` as for programs). Its
circuit (`Cslib.Circuits.Formula.toCircuit`) is then decomposable at the same gates
(`Cslib.Circuits.Formula.DecomposesOver.toCircuit`). For arithmetic formulas with `product` the
multiplication, this builds syntactically multilinear circuits from formulas.

## Main definitions

* `Cslib.Circuits.Formula.DecomposesOver`: a formula whose product nodes have arguments on
  disjoint inputs.

## Main results

* `Cslib.Circuits.Formula.DecomposesOver.toCircuit`: the circuit of such a formula decomposes over
  the same supports.
* `Cslib.Circuits.Formula.DecomposesOver.isDecomposableAt_toCircuit`: with singleton supports, it
  is decomposable.
-/

public section

namespace Cslib.Circuits

namespace Formula

variable {σ : Signature} {k n : ℕ}

/-- The nodes of `F` whose operation satisfies `product` are decomposable when each input `i` has
the support `S i`: distinct arguments of each such node read disjoint unions of input supports,
computed in the support interpretation. -/
@[expose] def DecomposesOver (product : σ.Op → Prop) (S : Fin k → Finset (Fin n)) :
    Formula σ k → Prop
  | input _ => True
  | gate op args =>
    (product op → Pairwise fun a b => Disjoint ((args a).eval (supportInterpretation σ n) S)
      ((args b).eval (supportInterpretation σ n) S)) ∧ ∀ a, (args a).DecomposesOver product S

/-- A leaf decomposes. -/
@[simp] theorem decomposesOver_input (product : σ.Op → Prop) (S : Fin k → Finset (Fin n))
    (i : Fin k) : (input i : Formula σ k).DecomposesOver product S :=
  trivial

/-- A node decomposes when its arguments do and, if it is a product, they read disjoint inputs. -/
@[simp] theorem decomposesOver_gate (product : σ.Op → Prop) (S : Fin k → Finset (Fin n))
    (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ k) :
    (gate op args).DecomposesOver product S ↔
      (product op → Pairwise fun a b => Disjoint ((args a).eval (supportInterpretation σ n) S)
        ((args b).eval (supportInterpretation σ n) S)) ∧
        ∀ a, (args a).DecomposesOver product S :=
  Iff.rfl

/-- **The circuit of a decomposable formula decomposes.** Each node of the formula becomes one
gate on the circuits of its arguments, which read the inputs their formulas read. -/
theorem DecomposesOver.toCircuit {product : σ.Op → Prop} {S : Fin k → Finset (Fin n)} :
    ∀ {F : Formula σ k}, F.DecomposesOver product S →
      F.toCircuit.program.DecomposesOver product S
  | input _, _ => Program.decomposesOver_empty product S
  | gate op args, ⟨hop, hargs⟩ => by
    rw [Formula.toCircuit, Circuit.decomposesOver_comp, Circuit.decomposesOver_pi]
    refine ⟨fun a => (hargs a).toCircuit, ?_⟩
    rw [Circuit.decomposesOver_oneGate]
    intro h a b hab
    have hsupp (a : Fin (σ.Arity op)) :
        ((Circuit.pi fun a => (args a).toCircuit).program.wireSupport
          ((Circuit.pi fun a => (args a).toCircuit).outputs (id a))).biUnion S =
          (args a).eval (supportInterpretation σ n) S := by
      rw [← Program.trace_supportInterpretation]
      change (Circuit.pi fun a => (args a).toCircuit).eval (supportInterpretation σ n) S a = _
      rw [Circuit.eval_pi]
      exact eval_toCircuit _ _ _ 0
    rw [hsupp, hsupp]
    exact hop h hab

/-- With singleton supports, the circuit of a decomposable formula is decomposable. -/
theorem DecomposesOver.isDecomposableAt_toCircuit {product : σ.Op → Prop} {F : Formula σ k}
    (hF : F.DecomposesOver product fun i => {i}) : F.toCircuit.program.IsDecomposableAt product :=
  (Program.isDecomposableAt_iff_decomposesOver _ _).2 hF.toCircuit

end Formula

end Cslib.Circuits
