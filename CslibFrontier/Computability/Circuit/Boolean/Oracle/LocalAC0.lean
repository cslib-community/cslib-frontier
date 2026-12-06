/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalClass
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.SimulationDepth

/-!
# Local classes of oracle AC⁰ circuits

Oracle circuits over the unbounded fan-in basis with one extra gate of every arity
(`Cslib.Circuits.Boolean.Unbounded.extSignature`), where the extra gate of `q` arguments answers
membership in an oracle language, give the local classes `[q, ℓ, a]–AC⁰_d[S]` of
[Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, Section 2.5, Definition 11, p. 13]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]: circuits of depth at most `d` with at most `S`
gates [Oliveira and Santhanam, Section 2][OliveiraSanthanam2018]. The depth counts every gate,
negations and oracle gates included, so it is at least the depth of conventions with free
negations.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.ExtOp.gateWeight`,
  `Cslib.Circuits.Boolean.Unbounded.ExtOp.gateArity`: the weight counting the extra gates and
  their fan-in.
* `Cslib.Circuits.Boolean.ac0Model`: oracle circuits of depth at most `d` as an `OracleModel`.
* `Cslib.Circuits.Boolean.LocalAC0Class`: the local classes `[q, ℓ, a]–AC⁰_d[S]`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural
  Problems*][OliveiraSanthanam2018]
-/

public section

namespace Cslib.Circuits.Boolean

/-- One for an extra gate of the extended unbounded fan-in basis, zero for its negations,
conjunctions and disjunctions. -/
@[expose] def Unbounded.ExtOp.gateWeight : Unbounded.ExtOp → ℕ
  | .ac _ => 0
  | .gate _ => 1

/-- The fan-in of an extra gate, and zero for the other operations. -/
@[expose] def Unbounded.ExtOp.gateArity : Unbounded.ExtOp → ℕ
  | .ac _ => 0
  | .gate q => q

/-- Oracle circuits of depth at most `d` over the unbounded fan-in basis, with one output, as a
model of oracle devices: the size is the number of gates, and the quantity, locality and
adaptivity of the oracle gates are their number, a bound on their fan-in, and the largest number
of them on a path to the output (paths from constants included). -/
@[expose] noncomputable def ac0Model (d : ℕ) : OracleModel where
  Device m := {c : Circuit Unbounded.extSignature m 1 // c.depth ≤ d}
  eval c O x := c.val.eval (Unbounded.extInterpretation O.slice) x 0
  size c := c.val.size
  queryCount c := c.val.program.cost Unbounded.ExtOp.gateWeight
  QueryArityAtMost c ℓ := ∀ k, (c.val.program.lines k).op.gateArity ≤ ℓ
  adaptivity c := c.val.depthWith Unbounded.ExtOp.gateWeight
  queryArityAtMost_mono h hℓ k := (h k).trans hℓ

/-- **Local AC⁰ classes** [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.5,
Definition 11, p. 13], for promise problems: one oracle language serves every length `m`, and some
circuit on `m` inputs of depth at most `d` with at most `S m` gates, at most `q m` oracle gates of
fan-in at most `ℓ m`, and at most `a m` oracle gates on any path, accepts the yes-instances and
rejects the no-instances of length `m`. This is `OracleModel.LocalClass` for `ac0Model d`. -/
abbrev LocalAC0Class (d : ℕ) (q ℓ a S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  (ac0Model d).LocalClass q ℓ a S Yes No

end Cslib.Circuits.Boolean
