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
import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Simulation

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

## Main results

* `Cslib.Circuits.Boolean.LocalAC0Class.mono_depth`: the depth bound can be raised.
* `Cslib.Circuits.Boolean.LocalAC0Class.preimage_map_not`: closure under negating every input bit,
  with one more level and one more gate for each input bit.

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

/-- The depth bound of a local AC⁰ class can be raised. -/
theorem LocalAC0Class.mono_depth {d d' : ℕ} {q ℓ a S : ℕ → ℕ} {Yes No : Language Bool}
    (h : LocalAC0Class d q ℓ a S Yes No) (hd : d ≤ d') : LocalAC0Class d' q ℓ a S Yes No := by
  obtain ⟨O, h⟩ := h
  refine ⟨O, fun m => ?_⟩
  obtain ⟨⟨c, hc⟩, h'⟩ := h m
  exact ⟨⟨c, hc.trans hd⟩, h'⟩

/-- The oracle gates of a program have fan-in at most `ℓ` exactly when the cost counting the larger
ones vanishes. -/
private theorem cost_gateArity_eq_zero_iff {m o ℓ : ℕ} (c : Circuit Unbounded.extSignature m o) :
    c.program.cost (fun op => if Unbounded.ExtOp.gateArity op ≤ ℓ then 0 else 1) = 0 ↔
      ∀ k, (c.program.lines k).op.gateArity ≤ ℓ := by
  rw [Program.cost_eq_sum, Finset.sum_eq_zero_iff]
  simp

/-- Local AC⁰ classes are closed under negating every input bit: if `(Yes, No)` is in
`[q, ℓ, a]–AC⁰_d[S]`, then the words whose negations are in `Yes`, and in `No`, are in
`[q, ℓ, a]–AC⁰_{d+1}[S m + m]`, with the same oracle. -/
theorem LocalAC0Class.preimage_map_not {d : ℕ} {q ℓ a S : ℕ → ℕ} {Yes No : Language Bool}
    (h : LocalAC0Class d q ℓ a S Yes No) :
    LocalAC0Class (d + 1) q ℓ a (fun m => S m + m) ({w | w.map (!·) ∈ Yes} : Set (List Bool))
      ({w | w.map (!·) ∈ No} : Set (List Bool)) := by
  obtain ⟨O, h⟩ := h
  refine ⟨O, fun m => ?_⟩
  obtain ⟨c, hS, hq, hℓ, ha, hyes, hno⟩ := h m
  let gate (i : Fin m) : Formula Unbounded.extSignature m := .gate (.ac .not) fun _ => .input i
  let neg : Circuit Unbounded.extSignature m m := Circuit.pi fun i => (gate i).toCircuit
  have hcost (w : Unbounded.ExtOp → ℕ) (hw : w (.ac .not) = 0) : neg.program.cost w = 0 := by
    refine (Circuit.cost_program_pi _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [Formula.cost_toCircuit]
    simp [gate, hw]
  have hsize : neg.size = m := by
    simp [neg, gate]
  have hdepth : neg.depth ≤ 1 :=
    Circuit.depth_pi_le _ fun i => (Formula.depth_toCircuit_le _).trans (by simp [gate])
  have hadapt : neg.depthWith Unbounded.ExtOp.gateWeight = 0 :=
    Nat.le_zero.1 (Circuit.depthWith_pi_le _ _ fun i =>
      (Formula.depthWith_toCircuit_le _ _).trans (by simp [gate, Unbounded.ExtOp.gateWeight]))
  have heval (x : Fin m → Bool) :
      (ac0Model (d + 1)).eval ⟨c.val.comp neg,
        (Circuit.depth_comp_le _ _).trans (Nat.add_le_add c.property hdepth)⟩ O x =
        (ac0Model d).eval c O fun i => !x i := by
    have hneg : neg.eval (Unbounded.extInterpretation O.slice) x = fun i => !x i := by
      funext i
      simp [neg, gate, Unbounded.extInterpretation, Unbounded.interpretation]
    simp only [ac0Model, Circuit.eval_comp, hneg]
  refine ⟨⟨c.val.comp neg,
    (Circuit.depth_comp_le _ _).trans (Nat.add_le_add c.property hdepth)⟩,
    ?_, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · change (c.val.comp neg).size ≤ S m + m
    rw [Circuit.size_comp, hsize, Nat.add_comm]
    exact Nat.add_le_add_right hS m
  · change (c.val.comp neg).program.cost Unbounded.ExtOp.gateWeight ≤ q m
    rw [Circuit.cost_program_comp, hcost _ rfl, Nat.zero_add]
    exact hq
  · refine (cost_gateArity_eq_zero_iff (c.val.comp neg)).1 ?_
    rw [Circuit.cost_program_comp, hcost _ (by simp [Unbounded.ExtOp.gateArity]), Nat.zero_add]
    exact (cost_gateArity_eq_zero_iff c.val).2 hℓ
  · change (c.val.comp neg).depthWith Unbounded.ExtOp.gateWeight ≤ a m
    refine (Circuit.depthWith_comp_le _ _ _).trans ?_
    rw [hadapt, Nat.add_zero]
    exact ha
  · change (List.ofFn x).map (!·) ∈ Yes at hx
    rw [List.map_ofFn] at hx
    exact (heval x).trans (hyes _ hx)
  · change (List.ofFn x).map (!·) ∈ No at hx
    rw [List.map_ofFn] at hx
    exact (heval x).trans (hno _ hx)

end Cslib.Circuits.Boolean
