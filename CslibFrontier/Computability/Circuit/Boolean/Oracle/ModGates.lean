/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Depth

/-!
# Oracle AC⁰[p] circuits with fan-in bounds level by level

The basis of AC⁰[p], that is, the unbounded fan-in basis with `MOD_p` gates (`modGate p`),
together with an *oracle gate* of every arity `q`, which answers whether the word formed by its
`q` arguments is in an oracle language `A` (`modOracleSignature`, `modOracleInterpretation p A`).
One language answers the oracle gates of all arities, as for the oracle circuits of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Definition 11, p. 70:12]. The De Morgan basis
with oracle gates is `oracleSignature`.

[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 39 (A3O), p. 70:26] bounds the
fan-in of the oracle gates level by level, and describes the level of a gate as its distance from
the inputs (p. 70:34) without saying whether negations count. So here the levels are the depths
for a cost of the operations (`Program.depthsWith cost`), for any cost which charges at least one
level for every operation with arguments other than negation (`ModOracleOp.IsLevelCost`). The
cost `1` counts every gate, so that levels are depths, and a cost which vanishes at negations
gives AC⁰ levels with negations free. Constants, the operations of no arguments, may be free too.
`OracleFanInByLevel P cost O` says that every oracle gate of `P` on level `i` has at most `O i`
arguments.

## Main definitions

* `Cslib.Circuits.Boolean.ModOracleOp`, `Cslib.Circuits.Boolean.modOracleSignature`,
  `Cslib.Circuits.Boolean.modOracleInterpretation`: the AC⁰[p] basis with oracle gates.
* `Cslib.Circuits.Boolean.ModOracleOp.IsLevelCost`: the operation costs which measure levels.
* `Cslib.Circuits.Boolean.OracleFanInByLevel`: the fan-in of the oracle gates is bounded level by
  level.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-- The operations of the AC⁰[p] basis, and an oracle gate of every arity. -/
inductive ModOracleOp where
  /-- An operation of the unbounded fan-in basis, or a modular gate. -/
  | base (op : Unbounded.ExtOp)
  /-- The oracle gate of `q` arguments. -/
  | query (q : ℕ)

/-- The arity of an operation of the AC⁰[p] basis with oracle gates. -/
abbrev ModOracleOp.arity : ModOracleOp → ℕ
  | .base op => op.arity
  | .query q => q

/-- The AC⁰[p] basis with an oracle gate of every arity. It is reducible, so that case analysis on
its operations sees their arities. -/
abbrev modOracleSignature : Signature :=
  ⟨ModOracleOp, ModOracleOp.arity⟩

/-- The meaning of the AC⁰[p] basis with oracle gates for the oracle `A`: the modular gates are
`MOD_p` gates, and the oracle gate of `q` arguments answers whether the word they form is in
`A`. -/
noncomputable def modOracleInterpretation (p : ℕ) (A : Language Bool) :
    Interpretation modOracleSignature Bool
  | .base op, x => Unbounded.extInterpretation (modGate p) op x
  | .query q, x => A.slice q x

/-- The operation costs which measure the levels of a circuit: every operation with arguments
other than negation costs at least one level. Negations, and the constants, which are the
operations of no arguments, may cost nothing. -/
def ModOracleOp.IsLevelCost (cost : ModOracleOp → ℕ) : Prop :=
  ∀ op : ModOracleOp, op ≠ .base (.ac .not) → op.arity ≠ 0 → 1 ≤ cost op

/-- Every oracle gate of the program `P` on level `i` has at most `O i` arguments, the level of a
gate being its depth for the operation costs `cost`. -/
def OracleFanInByLevel {n g : ℕ} (P : Program modOracleSignature n g) (cost : ModOracleOp → ℕ)
    (O : ℕ → ℕ) : Prop :=
  ∀ (k : Fin g) (q : ℕ), (P.lines k).op = .query q → q ≤ O (P.depthsWith cost k)

end Cslib.Circuits.Boolean
