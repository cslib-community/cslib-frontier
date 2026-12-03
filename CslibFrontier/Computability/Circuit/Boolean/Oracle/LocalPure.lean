/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Circuit.Replication
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Local classes of pure oracle circuits

The *pure* reductions of Allender and Koucký are circuits of AND and OR gates of fan-in two, NOT
gates and oracle gates; their size is the number of wires and their depth the length of a longest
path [AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]. `pureOracleModel d` is
the class of such circuits of depth at most `d` with one output, as an `OracleModel`, so that
`OracleModel.LocalClass` gives the classes `[q, ℓ, a]` of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.5, Definition 11, p. 13] for them.

It differs from `circuitModel` in two ways: the devices have bounded depth, and their size counts
wires, not gates. These are the measures of the constant-depth classes of the source, whose size
for `TC⁰` is the number of wires [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Introduction,
p. 10]. The gates are the De Morgan basis of `Cslib.Circuits.Boolean.signature` with its two
constants, which have no wires, and the oracle gates of `oracleSignature`. AND, OR and NOT are
threshold functions, so a pure oracle circuit is a special threshold oracle circuit; the library
has no threshold oracle circuits, and that inclusion is not stated.

## Main definitions

* `Cslib.Circuits.Boolean.pureOracleModel`: pure oracle circuits of depth at most `d`.
* `Cslib.Circuits.Boolean.LocalPureClass`: the local classes `[q, ℓ, a]` of pure oracle circuits
  of depth at most `d` with at most `S` wires.

## Main results

* `Cslib.Circuits.Program.queryArityAtMost_iff_cost_eq_zero`: locality as a weighted cost.
* `Cslib.Circuits.Boolean.exists_sourceCircuit`, `exists_queryCircuit`, `exists_copiesCircuit`:
  wiring inputs and constants into an oracle gate or into disjoint copies of a block circuit, with
  the cost under every weight that vanishes on the constant gates.
* `Cslib.Circuits.Boolean.cost_mapOp_toOracle_eq_zero`: De Morgan circuits in the oracle basis
  cost nothing under weights that vanish on the De Morgan operations.
* `Cslib.Circuits.Boolean.localPureClass_of_exists_circuit`: pure oracle circuits of depth
  `O(1/ε)` and `O(n)` wires with `O(n ^ (1 - ε))` oracle gates of fan-in `n ^ ε`, for every `ε`,
  put a language in the local classes.
* `Cslib.Circuits.Boolean.exists_circuit_of_forall_notMem`: such circuits at lengths without
  members.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits

open Boolean

/-- Every oracle gate has fan-in at most `ℓ` exactly when the program costs nothing under the
weight that counts the oracle gates of larger fan-in. -/
theorem Program.queryArityAtMost_iff_cost_eq_zero {n g : ℕ} (p : Program oracleSignature n g)
    (ℓ : ℕ) :
    p.QueryArityAtMost ℓ ↔ (p.cost fun op => if op.queryArity ≤ ℓ then 0 else 1) = 0 := by
  induction p with
  | empty => exact iff_of_true trivial rfl
  | gate p line ih => simp [Program.QueryArityAtMost, ih]

namespace Boolean

/-- **Pure oracle circuits** of depth at most `d` as a model of oracle devices
[AllenderKoucky2010, Section 2.1].

* The size is the number of wires: the total fan-in of the gates.
* The quantity is the number of oracle gates, the cost under `OracleOp.queryWeight`.
* The locality is `Circuit.QueryArityAtMost`, a bound on the fan-in of the oracle gates.
* The adaptivity is `Circuit.depthWith` under `OracleOp.queryWeight`, the largest number of oracle
  gates on a path to the output.

The depth bound `Circuit.depth` counts every gate on a path, including negations and paths that
start at a constant, so it is at least the length of a longest path from an input. -/
@[expose] noncomputable def pureOracleModel (d : ℕ) : OracleModel where
  Device m := {c : Circuit oracleSignature m 1 // c.depth ≤ d}
  eval c O x := c.val.eval (oracleInterpretation O) x 0
  size c := c.val.program.cost OracleOp.arity
  queryCount c := c.val.program.cost OracleOp.queryWeight
  QueryArityAtMost c ℓ := c.val.QueryArityAtMost ℓ
  adaptivity c := c.val.depthWith OracleOp.queryWeight
  queryArityAtMost_mono h hℓ := Circuit.QueryArityAtMost.mono h hℓ

/-- **Local classes of pure oracle circuits**: the promise problem with yes-instances `Yes` and
no-instances `No` is in `[q, ℓ, a]` for pure oracle circuits of depth at most `d` and at most `S`
wires. This is `OracleModel.LocalClass` for `pureOracleModel d`, whose lemmas apply. -/
abbrev LocalPureClass (d : ℕ) (q ℓ a S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  (pureOracleModel d).LocalClass q ℓ a S Yes No

/-! ### Building blocks -/

variable {n N b w k : ℕ}

/-- A De Morgan circuit in the oracle basis costs nothing under a weight that vanishes on the
De Morgan operations, such as one that counts only oracle gates. -/
theorem cost_mapOp_toOracle_eq_zero (c : Circuit signature n w) {f : OracleOp → ℕ}
    (hf : ∀ op, f (.base op) = 0) : (c.mapOp toOracle).program.cost f = 0 :=
  (Program.cost_mapOp _ _).trans <|
    (congrArg (fun g => c.program.cost g) (funext fun op => hf op)).trans <|
      (c.program.cost_const 0).trans (Nat.zero_mul _)

/-- **Sources.** Some oracle circuit of depth at most one has `N` outputs, each an input or a
constant as `ρ` says, and costs nothing under every weight that vanishes on the constant gates:
it has no wires and no oracle gates. -/
theorem exists_sourceCircuit (ρ : Fin N → Fin n ⊕ Bool) :
    ∃ c : Circuit oracleSignature n N,
      (∀ O x, c.eval (oracleInterpretation O) x = substitute ρ x) ∧ c.depth ≤ 1 ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) → c.program.cost f = 0 := by
  refine ⟨(substituteCircuit ρ).mapOp toOracle, fun O x => ?_, ?_, fun f hf => ?_⟩
  · rw [Circuit.eval_mapOp (I := interpretation), eval_substituteCircuit]
  · rw [Circuit.depth_mapOp]
    exact depth_substituteCircuit_le ρ
  · refine (Program.cost_mapOp _ _).trans ((cost_program_substituteCircuit ρ _).trans ?_)
    change f (.base (.const false)) + f (.base (.const true)) = 0
    rw [hf, hf]

/-- **One oracle gate on sources.** Some oracle circuit of depth at most two asks the oracle about
the word of `N` letters that `ρ` forms from inputs and constants. Under every weight that vanishes
on the constant gates it costs what the one oracle gate costs. -/
theorem exists_queryCircuit (ρ : Fin N → Fin n ⊕ Bool) :
    ∃ c : Circuit oracleSignature n 1,
      (∀ O x, c.eval (oracleInterpretation O) x 0 = O.slice N (substitute ρ x)) ∧ c.depth ≤ 2 ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) → c.program.cost f = f (.query N) := by
  obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit ρ
  refine ⟨(Circuit.oneGate (σ := oracleSignature) (.query N) id).comp s, fun O x => ?_, ?_,
    fun f hf => ?_⟩
  · rw [Circuit.eval_comp, hs, Circuit.eval_oneGate]
    rfl
  · exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_oneGate]; omega)
  · rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate, hsc f hf, Nat.zero_add]

/-- **Copies of a block circuit on sources.** Some oracle circuit runs `k` disjoint copies of `B`,
the `i`-th on the inputs and constants selected by `ρ i`. It is at most one level deeper than `B`
and, under every weight that vanishes on the constant gates, costs `k` times what `B` costs. -/
theorem exists_copiesCircuit (B : Circuit oracleSignature b w) (ρ : Fin k → Fin b → Fin n ⊕ Bool) :
    ∃ c : Circuit oracleSignature n (k * w),
      (∀ O x i, BitString.block (c.eval (oracleInterpretation O) x) i =
        B.eval (oracleInterpretation O) (substitute (ρ i) x)) ∧
      c.depth ≤ B.depth + 1 ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          c.program.cost f = k * B.program.cost f := by
  obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit fun t : Fin (k * b) =>
    ρ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  refine ⟨(B.replicate k).comp s, fun O x i => ?_, ?_, fun f hf => ?_⟩
  · funext j
    rw [BitString.block_apply, Circuit.eval_comp, Circuit.eval_replicate_apply, hs]
    refine congrFun (congrArg _ (funext fun t => ?_)) j
    simp [BitString.block, substitute]
  · exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add (Circuit.depth_replicate_le B k) hsd)
  · rw [Circuit.cost_program_comp, hsc f hf, Circuit.cost_program_replicate, Nat.zero_add]

/-! ### From reductions to local classes -/

/-- **Lengths without members.** At a length at which `L` has no word, a constant circuit decides
`L`: it has depth one, no wires and no oracle gates. -/
theorem exists_circuit_of_forall_notMem {O L : Language Bool} {n d : ℕ} (hd : 1 ≤ d)
    (hL : ∀ x : BitString n, List.ofFn x ∉ L) {C ε : ℝ} (hC : 0 ≤ C) :
    ∃ c : Circuit oracleSignature n 1, c.depth ≤ d ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation O) x 0 = L.slice n x := by
  obtain ⟨c, hc, hcd, hcc⟩ := exists_sourceCircuit (n := n) fun _ : Fin 1 => .inr false
  refine ⟨c, hcd.trans hd, ?_, ?_, ?_, fun x => ?_⟩
  · rw [hcc _ fun _ => rfl, Nat.cast_zero]
    positivity
  · rw [hcc _ fun _ => rfl, Nat.cast_zero]
    positivity
  · exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).2
      (hcc _ fun _ => ite_eq_left (Nat.zero_le _))
  · rw [hc]
    exact (Bool.eq_false_iff.2 fun h => hL x (Language.slice_eq_true_iff.1 h)).symm

/-- **Pure reductions give local classes.** Suppose one oracle `O` and, for each `ε` in `(0, 1)`,
a constant `C` are such that at every input length `n` a pure oracle circuit of depth at most
`⌊A / ε⌋`, with at most `C n` wires and at most `C n ^ (1 - ε)` oracle gates, each of fan-in at
most `⌊n ^ ε⌋`, decides `L` under `O`. Then, with the same `A` and, for each `β` in `(0, 1)`, some
`C`, the language `L` is in `[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at
most `A / β` with at most `C n` wires, all bounds rounded down. -/
theorem localPureClass_of_exists_circuit {O L : Language Bool} {A : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℕ, ∃ c : Circuit oracleSignature n 1,
      c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation O) x 0 = L.slice n x)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, LocalPureClass ⌊(A : ℝ) / β⌋₊
      (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
      (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊) L Lᶜ := by
  obtain ⟨C, hC⟩ := h β hβ hβ1
  refine ⟨C, O, fun n => ?_⟩
  obtain ⟨c, hdepth, hwires, hcount, harity, heval⟩ := hC n
  refine ⟨⟨c, hdepth⟩, Nat.le_floor hwires, Nat.le_floor hcount, harity,
    (c.depthWith_le_depth fun op => ?_).trans hdepth, fun x hx => ?_, fun x hx => ?_⟩
  · cases op <;> simp
  · exact (heval x).trans (Language.slice_eq_true_iff.2 hx)
  · exact (heval x).trans (Bool.eq_false_iff.2 fun hm => hx (Language.slice_eq_true_iff.1 hm))

end Boolean

end Cslib.Circuits
