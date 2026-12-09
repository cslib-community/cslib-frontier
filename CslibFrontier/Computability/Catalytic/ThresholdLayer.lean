/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-free 4-call catalytic symmetric/threshold layer algebra and stack machine

This module formalizes the self-contained algebraic and iterative stack-machine core (Slice 3A of
tracked issue `#473`) for catalytically evaluating depth-`d`, unbounded-fan-in **symmetric-gate
circuits**—covering `majority`, `threshold`, `modGate q`, `AND`, `OR`, and `NOT` simultaneously.
Each pass of the iterative stack machine `symLayerIterStep` takes
`matPowIterSteps d = 4 ^ (d + 1) - 3` transitions, adds `±bitVal (C.evalGate x g)` into the top
output bank, and restores every lower bank, accumulator, and lookup table
(`symLayerIterStep_run_level`, `symLayerIterStep_spec`). Whole-state and bit-for-bit catalytic
restoration (via forward and reverse passes) is proved for the two-pass abstract executors
`evalTopBank` and `evalTopBitTape` (`evalTopBank_eq`, `evalTopBitTape_eq`).

Informally (not formalized or verified against a Lean formalization of BCKLS14), the intended
resource profile—4 recursive child-layer calls per level, an `O(d)`-bit recursion stack (`d + 1`
frames), and polynomial catalytic memory for `d = O(log n)`—is motivated by the catalytic-space
framework of Buhrman, Cleve, Koucký, Loff, and Speelman [BuhrmanCleveKouckyLoffSpeelman2014]
without requiring prime moduli or Fermat's little theorem: instead of degree-`(p - 1)` finite
differences over `ZMod p` (which would require `≥ p` child calls per layer), each internal gate
uses an indirect-address table bump `A_g[S_g] += 1` over `ZMod N` (for any modulus `N` with `2 ≤ N`
and `maxFanIn < N`, in particular `N = 2 ^ k`), closely related in structure to
`Cslib.Catalytic.keyTest` in `CslibFrontier.Computability.Catalytic.Comparison`.

Scope: this module establishes only functional-correctness and catalytic-tape restoration identities
for the abstract executor (`evalTopBank`, `evalTopBitTape`) together with the iterative stack
machine (`symLayerIterStep`) and canonical `Circuit` conversion (`SymLayerCircuit.ofExtCircuit`).
It proves **no** `CL` / catalytic-space, time, or uniformity bound; compiling the iterative stack
machine into a native `MultiTapeTM` / `CatalyticCounterProgram` to prove `LUniformTC 1 ⊆ CL` and
`LUniformACMod q 1 ⊆ CL` is tracked downstream in `#473`.

## Main definitions

* `Cslib.Catalytic.thresholdAcceptSet`, `Cslib.Catalytic.majorityAcceptSet`,
  `Cslib.Catalytic.modAcceptSet`, `Cslib.Catalytic.andAcceptSet`, `Cslib.Catalytic.orAcceptSet`,
  `Cslib.Catalytic.notAcceptSet`, `Cslib.Catalytic.unboundedOpAcceptSet`,
  `Cslib.Catalytic.extOpAcceptSet`: canonical Hamming-weight accepting sets for unbounded Boolean,
  threshold, majority, and modular gates.
* `Cslib.Catalytic.LeafSource`, `Cslib.Catalytic.SymLayerCircuit`,
  `Cslib.Catalytic.SymLayerCircuit.evalGate`, `Cslib.Catalytic.SymLayerCircuit.ofExtCircuit`:
  depth-bounded skip-layer symmetric-gate circuits and exact conversion from canonical
  `Cslib.Circuits.Circuit Unbounded.extSignature n 1`.
* `Cslib.Catalytic.LayerBankState`, `Cslib.Catalytic.LayerOp`, `Cslib.Catalytic.layerProg`,
  `Cslib.Catalytic.layerExec`, `Cslib.Catalytic.evalTopBank`: catalytic memory banks, oblivious
  layer program schedule, recursive layer execution, and abstract restoring bank evaluator.
* `Cslib.Catalytic.bankCellCount`, `Cslib.Catalytic.flatBitCount`, `Cslib.Catalytic.bankBitAddr`,
  `Cslib.Catalytic.decodeBanks`, `Cslib.Catalytic.encodeBanks`, `Cslib.Catalytic.writeBanks`,
  `Cslib.Catalytic.evalTopBitTape`, `Cslib.Catalytic.minBitWidth`: flat binary catalytic tape
  layout over `ZMod (2 ^ k)`, bit-level round-trip, and abstract bit-tape executor.
* `Cslib.Catalytic.SymLayerFrame`, `Cslib.Catalytic.symLayerIterStep`,
  `Cslib.Catalytic.encodeSymFrame`, `Cslib.Catalytic.encodeSymStack`: `O(d)`-bit iterative stack
  machine (`Fin 9 × Bool`, 5 bits per level, reusing `matPowIterSteps` and `encodeStackBase` for
  a base-19 register `< 19 ^ (d + 1) ≤ 32 ^ (d + 1)`).

## Main results

* `Cslib.Catalytic.sum_indicator_update_add`, `Cslib.Catalytic.sum_indicator_add_single`:
  prime-free `ZMod N` indirect-address indicator identity cancelling arbitrary initial table `A`
  and arbitrary offset `σ` whenever `m < N`.
* `Cslib.Catalytic.linear_of_two_state_translation`,
  `Cslib.Catalytic.not_two_state_translation_nonadditive`: why 2-state translations over `ZMod N`
  can only compute linear functions of the child sum, motivating indirect table addressing.
* `Cslib.Catalytic.eval_threshold_eq_decide_mem`, `Cslib.Catalytic.eval_majority_eq_decide_mem`,
  `Cslib.Catalytic.eval_modGate_eq_decide_mem`, `Cslib.Catalytic.eval_unbounded_eq_decide_mem`,
  `Cslib.Catalytic.eval_extInterpretation_eq_decide_mem`,
  `Cslib.Catalytic.exists_acceptSet_of_isSymmetric`: symmetric-gate Hamming-weight
  characterizations.
* `Cslib.Catalytic.layerExec_eq`, `Cslib.Catalytic.layerExec_inv`,
  `Cslib.Catalytic.evalTopBank_eq`, `Cslib.Catalytic.evalTopBitTape_eq`: functional-correctness
  and catalytic-tape restoration identities for the abstract bank and bit-tape executors (not a
  `CL` / catalytic-space bound; machine compilation is tracked in `#473`).
* `Cslib.Catalytic.flatBitCount_minBitWidth_le`: explicit polynomial catalytic bit-budget bound.
* `Cslib.Catalytic.symLayerIterStep_run_level`, `Cslib.Catalytic.symLayerIterStep_spec`,
  `Cslib.Catalytic.symLayerIterStep_stack_le`, `Cslib.Catalytic.encodeSymStack_lt_pow`,
  `Cslib.Catalytic.encodeSymStack_lt_pow_32`: semantics-derived per-pass
  `matPowIterSteps k = 4 ^ (k + 1) - 3` iterative step count, exact equivalence with `layerExec`,
  `d + 1` stack-height bound, and `O(d)`-bit register bound for the iterative machine.
* `Cslib.Catalytic.SymLayerCircuit.evalGate_ofExtCircuit`,
  `Cslib.Catalytic.evalTopBitTape_ofExtCircuit`: semantic preservation and abstract-executor
  functional-correctness/restoration identity on canonical `Circuit Unbounded.extSignature n 1`
  circuits (not a `CL` / catalytic-space bound; tracked in `#473`).

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Section 1: Prime-free `ZMod N` indicator algebra -/

/-- For any modulus `N ≥ 2`, `1 ≠ 0` in `ZMod N`. -/
theorem one_ne_zero_zmod {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero

/-- Natural numbers `a, b ≤ m < N` represent the same residue in `ZMod N` iff `a = b`. -/
theorem zmod_natCast_eq_iff_of_le {N m a b : ℕ} (hN : m < N) (ha : a ≤ m) (hb : b ≤ m) :
    (a : ZMod N) = (b : ZMod N) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For `s, a ≤ m < N` and any offset `σ : ZMod N`, `σ + s - a = σ ↔ s = a`. -/
theorem zmod_add_sub_eq_self_iff {N m s a : ℕ} (hN : m < N) (hs : s ≤ m) (ha : a ≤ m)
    (σ : ZMod N) :
    σ + (s : ZMod N) - (a : ZMod N) = σ ↔ s = a := by
  rw [add_sub_assoc, add_eq_left, sub_eq_zero, zmod_natCast_eq_iff_of_le hN hs ha]

/-- **Prime-free indirect-address indicator lemma (`Function.update` form)**: bumping arbitrary
table `A : ZMod N → ZMod N` at arbitrary offset `σ` by `c`, then summing the difference
`A'[σ + s - a] - A[σ + s - a]` over `a ∈ F ⊆ {0, …, m}`, cancels `A` and `σ` identically and
yields `c` if `s ∈ F` and `0` otherwise whenever `m < N` and `s ≤ m`. -/
theorem sum_indicator_update_add {N m : ℕ} (hN : m < N) (F : Finset ℕ) (hF : ∀ a ∈ F, a ≤ m)
    (A : ZMod N → ZMod N) (σ c : ZMod N) {s : ℕ} (hs : s ≤ m) :
    ∑ a ∈ F, (Function.update A σ (A σ + c) (σ + (s : ZMod N) - (a : ZMod N)) -
        A (σ + (s : ZMod N) - (a : ZMod N))) =
      if s ∈ F then c else 0 := by
  have hterm :
      ∀ a ∈ F,
        Function.update A σ (A σ + c) (σ + (s : ZMod N) - (a : ZMod N)) -
            A (σ + (s : ZMod N) - (a : ZMod N)) =
          if a = s then c else 0 := by
    intro a ha
    rw [Function.update_apply]
    by_cases heq : σ + (s : ZMod N) - (a : ZMod N) = σ
    · have hsa : s = a := (zmod_add_sub_eq_self_iff hN hs (hF a ha) σ).mp heq
      rw [heq]
      simp only [hsa.symm, ↓reduceIte, add_sub_cancel_left]
    · have hne : a ≠ s := fun h =>
        heq ((zmod_add_sub_eq_self_iff hN hs (hF a ha) σ).mpr h.symm)
      simp only [heq, hne, ↓reduceIte, sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- **Prime-free indirect-address indicator lemma (`Pi.single` form)**: equivalent formulation
using `A + Pi.single σ 1`. -/
theorem sum_indicator_add_single {N m : ℕ} (hN : m < N) (F : Finset ℕ) (hF : ∀ a ∈ F, a ≤ m)
    (A : ZMod N → ZMod N) (σ : ZMod N) {s : ℕ} (hs : s ≤ m) :
    ∑ a ∈ F, ((A + Pi.single (M := fun _ => ZMod N) σ (1 : ZMod N))
        (σ + (s : ZMod N) - (a : ZMod N)) -
        A (σ + (s : ZMod N) - (a : ZMod N))) =
      if s ∈ F then (1 : ZMod N) else 0 := by
  have hupd : A + Pi.single (M := fun _ => ZMod N) σ (1 : ZMod N) =
      Function.update A σ (A σ + 1) := by
    funext y
    simp only [Pi.add_apply, Pi.single_apply, Function.update_apply]
    split_ifs with h
    · subst h; rfl
    · rw [add_zero]
  rw [hupd]
  exact sum_indicator_update_add hN F hF A σ 1 hs

/-- **Why 2-state finite differences fail (linearity obstruction)**: if a single function
`G : ZMod N → ZMod N` satisfies `G (u + s) - G u = h s` for all arbitrary offsets `u` and all
`s ≤ m`, then `h` is necessarily linear: `h s = (s : ZMod N) * h 1` for all `s ≤ m`. -/
theorem linear_of_two_state_translation {N m : ℕ} (G : ZMod N → ZMod N) (h : ℕ → ZMod N)
    (hG : ∀ (u : ZMod N) (s : ℕ), s ≤ m → G (u + (s : ZMod N)) - G u = h s) :
    ∀ s ≤ m, h s = (s : ZMod N) * h 1 := by
  intro s hs
  induction s with
  | zero =>
    have h0 := hG 0 0 (Nat.zero_le m)
    simpa using h0.symm
  | succ s ih =>
    have hstep : h (s + 1) = h s + h 1 := by
      have h1 := hG 0 (s + 1) hs
      have h2 := hG 0 s (by omega)
      have h3 := hG (s : ZMod N) 1 (by omega)
      rw [← h1, ← h2, ← h3, zero_add, zero_add, Nat.cast_add, Nat.cast_one]
      abel
    rw [hstep, ih (by omega), Nat.cast_succ]
    ring

/-- Consequently, for `2 ≤ m`, no 2-state translation `G (u + s) - G u` independent of `u` can
compute a function with `h 2 ≠ 2 * h 1` (such as `AND_2` or `OR_2` when `2 ≤ N`). -/
theorem not_two_state_translation_nonadditive {N m : ℕ} (hm : 2 ≤ m)
    (G : ZMod N → ZMod N) (h : ℕ → ZMod N)
    (hG : ∀ (u : ZMod N) (s : ℕ), s ≤ m → G (u + (s : ZMod N)) - G u = h s) :
    h 2 = (2 : ZMod N) * h 1 := by
  simpa using linear_of_two_state_translation G h hG 2 hm

/-! ### Section 2: Symmetric-gate accepting sets for `Unbounded.extSignature` -/

/-- Accepting Hamming-weight set `{a ≤ m | t ≤ a}` for `Cslib.threshold m t`. -/
@[expose] def thresholdAcceptSet (m t : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (t ≤ ·)

/-- Accepting Hamming-weight set `{a ≤ m | (m + 1) / 2 ≤ a}` for `Cslib.majority m`. -/
@[expose] def majorityAcceptSet (m : ℕ) : Finset ℕ :=
  thresholdAcceptSet m ((m + 1) / 2)

/-- Accepting Hamming-weight set `{a ≤ m | a % q ≠ 0}` for `Cslib.Circuits.Boolean.modGate q m`. -/
@[expose] def modAcceptSet (q m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun a => a % q ≠ 0)

/-- Accepting Hamming-weight set `{m}` for unbounded `AND_m`. -/
@[expose] def andAcceptSet (m : ℕ) : Finset ℕ :=
  {m}

/-- Accepting Hamming-weight set `{a ≤ m | 1 ≤ a}` for unbounded `OR_m`. -/
@[expose] def orAcceptSet (m : ℕ) : Finset ℕ :=
  thresholdAcceptSet m 1

/-- Accepting Hamming-weight set `{0}` for unary `NOT`. -/
@[expose] def notAcceptSet : Finset ℕ :=
  {0}

/-- Accepting Hamming-weight set for every operation of `Unbounded.Op`. -/
@[expose] def unboundedOpAcceptSet : Cslib.Circuits.Boolean.Unbounded.Op → Finset ℕ
  | .not => notAcceptSet
  | .and m => andAcceptSet m
  | .or m => orAcceptSet m

/-- Accepting Hamming-weight set for every operation of `Unbounded.ExtOp`, given accepting sets
`extraF m` for the extra gate `.gate m`. -/
@[expose] def extOpAcceptSet (extraF : ℕ → Finset ℕ) :
    Cslib.Circuits.Boolean.Unbounded.ExtOp → Finset ℕ
  | .ac op => unboundedOpAcceptSet op
  | .gate m => extraF m

theorem thresholdAcceptSet_le (m t : ℕ) : ∀ a ∈ thresholdAcceptSet m t, a ≤ m := by
  intro a ha
  simp only [thresholdAcceptSet, Finset.mem_filter, Finset.mem_range] at ha
  omega

theorem majorityAcceptSet_le (m : ℕ) : ∀ a ∈ majorityAcceptSet m, a ≤ m :=
  thresholdAcceptSet_le m ((m + 1) / 2)

theorem modAcceptSet_le (q m : ℕ) : ∀ a ∈ modAcceptSet q m, a ≤ m := by
  intro a ha
  simp only [modAcceptSet, Finset.mem_filter, Finset.mem_range] at ha
  omega

theorem unboundedOpAcceptSet_le (op : Cslib.Circuits.Boolean.Unbounded.Op) :
    ∀ a ∈ unboundedOpAcceptSet op, a ≤ op.arity := by
  cases op with
  | not =>
    intro a ha
    simp only [unboundedOpAcceptSet, notAcceptSet, Finset.mem_singleton] at ha
    omega
  | and m =>
    intro a ha
    simp only [unboundedOpAcceptSet, andAcceptSet, Finset.mem_singleton] at ha
    subst ha
    exact le_rfl
  | or m => exact thresholdAcceptSet_le m 1

theorem extOpAcceptSet_le {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (op : Cslib.Circuits.Boolean.Unbounded.ExtOp) :
    ∀ a ∈ extOpAcceptSet extraF op, a ≤ op.arity := by
  cases op with
  | ac op => exact unboundedOpAcceptSet_le op
  | gate m => exact hF m

theorem eval_threshold_eq_decide_mem (m t : ℕ) (v : Cslib.BitString m) :
    Cslib.threshold m t v = decide (Cslib.BitString.weight v ∈ thresholdAcceptSet m t) := by
  have hw := Cslib.BitString.weight_le_length v
  rw [Bool.eq_iff_iff, Cslib.threshold_eq_true_iff, decide_eq_true_iff]
  simp only [thresholdAcceptSet, Finset.mem_filter, Finset.mem_range]
  omega

theorem eval_majority_eq_decide_mem (m : ℕ) (v : Cslib.BitString m) :
    Cslib.majority m v = decide (Cslib.BitString.weight v ∈ majorityAcceptSet m) :=
  eval_threshold_eq_decide_mem m ((m + 1) / 2) v

theorem eval_modGate_eq_decide_mem (q m : ℕ) (v : Cslib.BitString m) :
    Cslib.Circuits.Boolean.modGate q m v =
      decide (Cslib.BitString.weight v ∈ modAcceptSet q m) := by
  have hw := Cslib.BitString.weight_le_length v
  rw [Bool.eq_iff_iff, Cslib.Circuits.Boolean.modGate, decide_eq_true_iff, decide_eq_true_iff]
  change Cslib.BitString.weight v % q ≠ 0 ↔ _
  simp only [modAcceptSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

theorem eval_unbounded_eq_decide_mem (op : Cslib.Circuits.Boolean.Unbounded.Op)
    (v : Cslib.BitString op.arity) :
    Cslib.Circuits.Boolean.Unbounded.interpretation op v =
      decide (Cslib.BitString.weight v ∈ unboundedOpAcceptSet op) := by
  cases op with
  | not =>
    rw [Cslib.Circuits.Boolean.Unbounded.interpretation_not, unboundedOpAcceptSet, notAcceptSet]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.mem_singleton, Cslib.BitString.weight,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    cases hv : v 0 with
    | false =>
      simp only [Bool.not_false, true_iff]
      intro j _
      rw [Subsingleton.elim j 0, hv]
      decide
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, Finset.mem_univ 0, by simp [hv]⟩
  | and m =>
    have hw := Cslib.BitString.weight_le_length v
    rw [Cslib.Circuits.Boolean.Unbounded.interpretation_and, ← Cslib.threshold_self,
      eval_threshold_eq_decide_mem]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    simp only [thresholdAcceptSet, unboundedOpAcceptSet, andAcceptSet, Finset.mem_filter,
      Finset.mem_range, Finset.mem_singleton]
    omega
  | or m =>
    rw [Cslib.Circuits.Boolean.Unbounded.interpretation_or, ← Cslib.threshold_one_right,
      eval_threshold_eq_decide_mem]
    rfl

theorem eval_extInterpretation_eq_decide_mem {g : ∀ m, Cslib.BooleanFunction m}
    {extraF : ℕ → Finset ℕ}
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (op : Cslib.Circuits.Boolean.Unbounded.ExtOp) (v : Cslib.BitString op.arity) :
    Cslib.Circuits.Boolean.Unbounded.extInterpretation g op v =
      decide (Cslib.BitString.weight v ∈ extOpAcceptSet extraF op) := by
  cases op with
  | ac op => exact eval_unbounded_eq_decide_mem op v
  | gate m => exact hg m v

/-- Every symmetric Boolean function `f : BooleanFunction m` admits an accepting Hamming-weight
set `F ⊆ {0, …, m}`. -/
theorem exists_acceptSet_of_isSymmetric {m : ℕ} {f : Cslib.BooleanFunction m}
    (hf : f.IsSymmetric) :
    ∃ F : Finset ℕ, (∀ a ∈ F, a ≤ m) ∧
      ∀ v : Cslib.BitString m, f v = decide (Cslib.BitString.weight v ∈ F) := by
  obtain ⟨a, ha⟩ := hf.exists_eq_comp_weight
  refine ⟨(Finset.range (m + 1)).filter (fun w => a w = true), ?_, fun v => ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    omega
  · have hw := Cslib.BitString.weight_le_length v
    rw [← ha v, Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-! ### Section 3: Depth-bounded skip-layer symmetric-gate circuits (`SymLayerCircuit`) -/

/-- Source of a depth-0 (leaf) gate in a `SymLayerCircuit`. -/
inductive LeafSource (n : ℕ) where
  /-- Read input bit `i : Fin n`. -/
  | input (i : Fin n)
  /-- Boolean constant `b`. -/
  | const (b : Bool)
  deriving DecidableEq

/-- Evaluate a leaf source on input assignment `x`. -/
@[expose] def LeafSource.eval {n : ℕ} (x : Fin n → Bool) : LeafSource n → Bool
  | .input i => x i
  | .const b => b

/-- A depth-bounded layered (with skip-layer edges permitted) circuit of unbounded-fan-in symmetric
gates. Gates with `gateDepth g = 0` are leaves reading inputs or constants; gates with
`1 ≤ gateDepth g ≤ maxDepth` compute `decide (weight(children) ∈ acceptSet g)` with child
multiplicity preserved by `children g : List (Fin numGates)`. -/
structure SymLayerCircuit where
  /-- Number of Boolean inputs. -/
  numInputs : ℕ
  /-- Total number of gates (leaves and internal gates combined). -/
  numGates : ℕ
  /-- Maximum gate depth (`∀ g, gateDepth g ≤ maxDepth`). -/
  maxDepth : ℕ
  /-- Maximum fan-in across internal gates. -/
  maxFanIn : ℕ
  /-- Depth assignment (`0` for leaves, `1 ≤ gateDepth g ≤ maxDepth` for internal gates). -/
  gateDepth : Fin numGates → ℕ
  /-- Leaf specification (consulted when `gateDepth g = 0`). -/
  leafSpec : Fin numGates → LeafSource numInputs
  /-- Ordered child list (multiplicity counts toward Hamming weight; consulted when
  `1 ≤ gateDepth g`). -/
  children : Fin numGates → List (Fin numGates)
  /-- Accepting Hamming-weight set of each internal gate. -/
  acceptSet : Fin numGates → Finset ℕ
  /-- Every gate has depth at most `maxDepth`. -/
  gateDepth_le : ∀ g, gateDepth g ≤ maxDepth
  /-- Strict DAG discipline: every child of an internal gate has strictly smaller depth
  (skip-layer edges are allowed). -/
  child_depth_lt : ∀ g, 1 ≤ gateDepth g → ∀ h ∈ children g, gateDepth h < gateDepth g
  /-- Fan-in bound for every internal gate. -/
  children_length_le : ∀ g, 1 ≤ gateDepth g → (children g).length ≤ maxFanIn
  /-- Every accepting weight of an internal gate lies in `0 .. (children g).length`. -/
  acceptSet_le : ∀ g, 1 ≤ gateDepth g → ∀ a ∈ acceptSet g, a ≤ (children g).length

namespace SymLayerCircuit

/-- Structural fuel-bounded gate evaluator (reduces cleanly without well-founded recursion
overhead). -/
@[expose] def evalGateAux (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ℕ → Fin C.numGates → Bool
  | 0, g => (C.leafSpec g).eval x
  | fuel + 1, g =>
    if C.gateDepth g = 0 then (C.leafSpec g).eval x
    else
      let s := ((C.children g).map fun h => if C.evalGateAux x fuel h then 1 else 0).sum
      decide (s ∈ C.acceptSet g)

/-- Direct Boolean semantics of gate `g` in `C` on input `x`. -/
@[expose] def evalGate (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) : Bool :=
  C.evalGateAux x C.maxDepth g

/-- Exact Hamming weight (counting multiplicity) of the children of gate `g` on input `x`. -/
def childWeight (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) : ℕ :=
  ((C.children g).map fun h => if C.evalGate x h then 1 else 0).sum

private theorem evalGateAux_eq_of_le (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ∀ (fuel₁ fuel₂ : ℕ) (g : Fin C.numGates),
      C.gateDepth g ≤ fuel₁ → C.gateDepth g ≤ fuel₂ →
      C.evalGateAux x fuel₁ g = C.evalGateAux x fuel₂ g
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, g, h1, _ => by
    have hg : C.gateDepth g = 0 := by omega
    simp [evalGateAux, hg]
  | fuel₁ + 1, 0, g, _, h2 => by
    have hg : C.gateDepth g = 0 := by omega
    simp [evalGateAux, hg]
  | fuel₁ + 1, fuel₂ + 1, g, h1, h2 => by
    simp only [evalGateAux]
    split_ifs with hg
    · rfl
    · congr 1
      have hmap :
          (C.children g).map (fun h => if C.evalGateAux x fuel₁ h then 1 else 0) =
            (C.children g).map (fun h => if C.evalGateAux x fuel₂ h then 1 else 0) := by
        refine List.map_congr_left fun h hh => ?_
        have hlt := C.child_depth_lt g (by omega) h hh
        rw [evalGateAux_eq_of_le C x fuel₁ fuel₂ h (by omega) (by omega)]
      rw [hmap]

theorem evalGate_eq_evalGateAux (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {fuel : ℕ} {g : Fin C.numGates} (hfuel : C.gateDepth g ≤ fuel) :
    C.evalGate x g = C.evalGateAux x fuel g :=
  evalGateAux_eq_of_le C x C.maxDepth fuel g (C.gateDepth_le g) hfuel

theorem evalGate_of_depth_zero (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {g : Fin C.numGates} (hg : C.gateDepth g = 0) :
    C.evalGate x g = (C.leafSpec g).eval x := by
  rw [evalGate_eq_evalGateAux C x (fuel := 0) (by omega), evalGateAux]

theorem evalGate_of_depth_pos (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {g : Fin C.numGates} (hg : 1 ≤ C.gateDepth g) :
    C.evalGate x g = decide (C.childWeight x g ∈ C.acceptSet g) := by
  have hd : C.gateDepth g = (C.gateDepth g - 1) + 1 := by omega
  rw [evalGate_eq_evalGateAux C x (fuel := C.gateDepth g) le_rfl, hd, evalGateAux]
  simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte, childWeight]
  congr 1
  have hmap :
      (C.children g).map (fun h => if C.evalGateAux x (C.gateDepth g - 1) h then 1 else 0) =
        (C.children g).map (fun h => if C.evalGate x h then 1 else 0) := by
    refine List.map_congr_left fun h hh => ?_
    have hlt := C.child_depth_lt g hg h hh
    rw [evalGate_eq_evalGateAux C x (fuel := C.gateDepth g - 1) (by omega)]
  rw [hmap]

private theorem list_sum_ite_one_zero_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.map fun a => if p a then (1 : ℕ) else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem childWeight_le_length (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) : C.childWeight x g ≤ (C.children g).length :=
  list_sum_ite_one_zero_le (C.evalGate x) (C.children g)

theorem childWeight_le_maxFanIn (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    {g : Fin C.numGates} (hg : 1 ≤ C.gateDepth g) : C.childWeight x g ≤ C.maxFanIn :=
  (C.childWeight_le_length x g).trans (C.children_length_le g hg)

theorem childWeight_natCast_eq (C : SymLayerCircuit) (N : ℕ) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) :
    ((C.childWeight x g : ℕ) : ZMod N) =
      ((C.children g).map fun h => BitString.bitVal (ZMod N) (C.evalGate x h)).sum := by
  unfold childWeight
  induction C.children g with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    cases C.evalGate x h <;> simp

end SymLayerCircuit

/-! ### Section 4: Catalytic bank state, oblivious 4-call schedule, and exact layer execution -/

/-- Catalytic memory banks for a depth-`d`, `numGates`-gate circuit over `ZMod N`.
For each level `ℓ : Fin (d + 1)` and gate `g : Fin numGates`:
* `out ℓ g` holds the output cell `O_{ℓ, g}`,
* `sum ℓ g` holds the child-sum accumulator cell `S_{ℓ, g}`,
* `tbl ℓ g` holds the indirect-address table `A_{ℓ, g} : ZMod N → ZMod N`. -/
@[ext]
structure LayerBankState (d numGates N : ℕ) where
  /-- Output cell `O_{ℓ, g}` at level `ℓ`, gate `g`. -/
  out : Fin (d + 1) → Fin numGates → ZMod N
  /-- Child-sum accumulator cell `S_{ℓ, g}` at level `ℓ`, gate `g`. -/
  sum : Fin (d + 1) → Fin numGates → ZMod N
  /-- Indirect-address lookup table `A_{ℓ, g}` indexed by `ZMod N`. -/
  tbl : Fin (d + 1) → Fin numGates → ZMod N → ZMod N

namespace LayerBankState

/-- Translate `out ℓ` by `Δ : Fin numGates → ZMod N`, leaving all other levels, all `sum`, and
all `tbl` cells unchanged. -/
@[expose] def addOut {d numGates N : ℕ} (ℓ : Fin (d + 1)) (Δ : Fin numGates → ZMod N)
    (st : LayerBankState d numGates N) : LayerBankState d numGates N where
  out := Function.update st.out ℓ (fun g => st.out ℓ g + Δ g)
  sum := st.sum
  tbl := st.tbl

theorem addOut_addOut {d numGates N : ℕ} (ℓ : Fin (d + 1))
    (Δ₁ Δ₂ : Fin numGates → ZMod N) (st : LayerBankState d numGates N) :
    (st.addOut ℓ Δ₁).addOut ℓ Δ₂ = st.addOut ℓ (fun g => Δ₁ g + Δ₂ g) := by
  ext ℓ' g y
  · simp only [addOut, Function.update_apply]
    split_ifs with h
    · subst h; dsimp only; rw [add_assoc]
    · rfl
  · rfl
  · rfl

theorem addOut_zero {d numGates N : ℕ} (ℓ : Fin (d + 1)) (st : LayerBankState d numGates N) :
    st.addOut ℓ (fun _ => 0) = st := by
  ext ℓ' g y
  · simp only [addOut, Function.update_apply, add_zero]
    split_ifs with h
    · subst h; rfl
    · rfl
  · rfl
  · rfl

end LayerBankState

/-- Atomic operations and child-layer calls in one layer body of the oblivious 4-call schedule. -/
inductive LayerOp where
  /-- Leaf update `L0`: `O_{ℓ, g} += signedOne dir * evalLeaf(g)` for depth-0 gates. -/
  | applyLeaves (dir : Bool)
  /-- Table entry bump `L1`/`L5`: `A_{ℓ, g}[S_{ℓ, g}] += signedOne inc` for active gates. -/
  | bumpTbl (inc : Bool)
  /-- Child-output shift: `S_{ℓ, g} += signedOne add * ∑_{h ∈ ch(g)} O_{ℓ-1, h}` for active
  internal gates. -/
  | addChildSums (add : Bool)
  /-- Indirect lookup accumulation `L3`/`L7`:
  `O_{ℓ, g} += signedOne sign * ∑_{a ∈ F_g} A_{ℓ, g}[S_{ℓ, g} - a]` for active internal gates. -/
  | accumLookup (sign : Bool)
  /-- Recursive call to the immediately lower layer `ℓ - 1` with direction `dir`. -/
  | callChild (dir : Bool)
  deriving DecidableEq

/-- Oblivious syntactic layer program at level `ℓ` with direction `dir`:
independent of `numGates`, `maxFanIn`, `acceptSet`, `x`, and `N`. -/
@[expose] def layerProg : ℕ → Bool → List LayerOp
  | 0, dir => [.applyLeaves dir]
  | _ + 1, dir =>
    [ .applyLeaves dir, .bumpTbl true,
      .addChildSums false, .callChild true, .addChildSums true,
      .accumLookup dir,
      .addChildSums false, .callChild false, .addChildSums true,
      .bumpTbl false,
      .addChildSums false, .callChild true, .addChildSums true,
      .accumLookup (!dir),
      .addChildSums false, .callChild false, .addChildSums true ]

/-- Leaf update `L0` at level `L`: add `signedOne dir * evalLeaf(g)` into `out L g` for every leaf
gate (`gateDepth g = 0`). -/
@[expose] def applyLeaves {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (L : Fin (C.maxDepth + 1)) (dir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N :=
  st.addOut L fun g =>
    if C.gateDepth g = 0 then
      signedOne dir * BitString.bitVal (ZMod N) ((C.leafSpec g).eval x)
    else 0

/-- Indirect table bump `L1`/`L5` at level `L`: add `signedOne inc` to `tbl L g (sum L g)` for
every active internal gate (`1 ≤ gateDepth g ≤ L.val`). -/
@[expose] def bumpTbl {N : ℕ} (C : SymLayerCircuit) (L : Fin (C.maxDepth + 1)) (inc : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N where
  out := st.out
  sum := st.sum
  tbl := Function.update st.tbl L fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      Function.update (st.tbl L g) (st.sum L g) (st.tbl L g (st.sum L g) + signedOne inc)
    else st.tbl L g

/-- Child-sum shift at level `L` reading outputs from level `Lprev`:
`sum L g += signedOne add * ∑_{h ∈ ch(g)} out Lprev h` for every active internal gate. -/
@[expose] def addChildSums {N : ℕ} (C : SymLayerCircuit) (L Lprev : Fin (C.maxDepth + 1))
    (add : Bool) (st : LayerBankState C.maxDepth C.numGates N) :
    LayerBankState C.maxDepth C.numGates N where
  out := st.out
  sum := Function.update st.sum L fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      st.sum L g + signedOne add * ((C.children g).map (st.out Lprev)).sum
    else st.sum L g
  tbl := st.tbl

/-- Indirect lookup accumulation `L3`/`L7` at level `L`:
`out L g += signedOne sign * ∑_{a ∈ F_g} tbl L g (sum L g - a)` for every active internal gate. -/
@[expose] def accumLookup {N : ℕ} (C : SymLayerCircuit) (L : Fin (C.maxDepth + 1)) (sign : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N :=
  st.addOut L fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
      signedOne sign * ∑ a ∈ C.acceptSet g, st.tbl L g (st.sum L g - (a : ZMod N))
    else 0

/-- Execute a single `LayerOp` at level `L = ⟨ℓ + 1, hℓ⟩` with child-layer callback `childCall`. -/
@[expose] def execLayerOp {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (L Lprev : Fin (C.maxDepth + 1))
    (childCall : Bool → LayerBankState C.maxDepth C.numGates N →
      LayerBankState C.maxDepth C.numGates N)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerOp →
    LayerBankState C.maxDepth C.numGates N
  | .applyLeaves dir => applyLeaves C x L dir st
  | .bumpTbl inc => bumpTbl C L inc st
  | .addChildSums add => addChildSums C L Lprev add st
  | .accumLookup sign => accumLookup C L sign st
  | .callChild cdir => childCall cdir st

/-- Recursive execution of the 4-call symmetric-gate layer program `P_ℓ^{dir}` on bank state
`st`. -/
@[expose] def layerExec {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    (ℓ : ℕ) → (hℓ : ℓ ≤ C.maxDepth) → Bool →
    LayerBankState C.maxDepth C.numGates N → LayerBankState C.maxDepth C.numGates N
  | 0, h0, dir, st =>
    applyLeaves C x ⟨0, by omega⟩ dir st
  | ℓ + 1, hℓ, dir, st =>
    let L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    let Lprev : Fin (C.maxDepth + 1) := ⟨ℓ, by omega⟩
    (layerProg (ℓ + 1) dir).foldl
      (execLayerOp C x L Lprev (layerExec C x ℓ (by omega))) st

private theorem list_map_add_sum {α R : Type*} [AddCommMonoid R] (l : List α) (f g : α → R) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private theorem list_map_mul_sum {α R : Type*} [Ring R] (l : List α) (c : R) (f : α → R) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- Net effect of one toggle block `S_g -= ∑ O_{ℓ}; P_ℓ^{cdir}; S_g += ∑ O_{ℓ}` at level `ℓ + 1`. -/
private def toggleOut {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (cdir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) : LayerBankState C.maxDepth C.numGates N where
  out := Function.update st.out ⟨ℓ, by omega⟩ fun h =>
    st.out ⟨ℓ, by omega⟩ h +
      if C.gateDepth h ≤ ℓ then signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h) else 0
  sum := Function.update st.sum ⟨ℓ + 1, by omega⟩ fun g =>
    if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1 then
      st.sum ⟨ℓ + 1, by omega⟩ g + signedOne cdir * ((C.childWeight x g : ℕ) : ZMod N)
    else st.sum ⟨ℓ + 1, by omega⟩ g
  tbl := st.tbl

private theorem toggle_step_eq {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (cdir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N)
    (hrec : ∀ s, layerExec C x ℓ (by omega) cdir s =
      s.addOut ⟨ℓ, by omega⟩ fun h =>
        if C.gateDepth h ≤ ℓ then
          signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h)
        else 0) :
    let L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    let Lprev : Fin (C.maxDepth + 1) := ⟨ℓ, by omega⟩
    addChildSums C L Lprev true
      (layerExec C x ℓ (by omega) cdir (addChildSums C L Lprev false st)) =
      toggleOut C x ℓ hℓ cdir st := by
  dsimp only
  rw [hrec]
  ext ℓ' g y
  · rfl
  · simp only [addChildSums, LayerBankState.addOut, toggleOut, Function.update_apply]
    by_cases hL : ℓ' = ⟨ℓ + 1, by omega⟩
    · subst hL
      simp only [↓reduceIte]
      by_cases hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1
      · simp only [hact, and_self, ↓reduceIte]
        have hchild :
            (C.children g).map (fun h =>
                st.out ⟨ℓ, by omega⟩ h +
                  if C.gateDepth h ≤ ℓ then
                    signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h)
                  else 0) =
              (C.children g).map (fun h =>
                st.out ⟨ℓ, by omega⟩ h +
                  signedOne cdir * BitString.bitVal (ZMod N) (C.evalGate x h)) := by
          refine List.map_congr_left fun h hh => ?_
          have hlt := C.child_depth_lt g hact.1 h hh
          simp only [show C.gateDepth h ≤ ℓ by omega, ↓reduceIte]
        rw [hchild, list_map_add_sum, list_map_mul_sum, ← C.childWeight_natCast_eq N x g]
        simp only [signedOne_false, signedOne_true, neg_mul, one_mul]
        abel
      · simp only [hact, ↓reduceIte]
    · simp only [hL, ↓reduceIte]
  · rfl

private theorem toggleOut_sum_cancel {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (s : LayerBankState C.maxDepth C.numGates N)
    (Δ : Fin C.numGates → ZMod N) :
    (toggleOut C x ℓ hℓ false ((toggleOut C x ℓ hℓ true s).addOut ⟨ℓ + 1, by omega⟩ Δ)).sum =
      s.sum := by
  ext ℓ' g
  simp only [toggleOut, LayerBankState.addOut, Function.update_apply,
    signedOne_true, signedOne_false, one_mul, neg_mul]
  by_cases hL : ℓ' = ⟨ℓ + 1, by omega⟩
  · subst hL
    simp only [↓reduceIte]
    by_cases hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1
    · simp only [hact, and_self, ↓reduceIte]; abel
    · simp only [hact, ↓reduceIte]
  · simp only [hL, ↓reduceIte]

private theorem toggleOut_out_cancel {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (ℓ : ℕ) (hℓ : ℓ + 1 ≤ C.maxDepth) (s : LayerBankState C.maxDepth C.numGates N)
    (Δ : Fin C.numGates → ZMod N) :
    (toggleOut C x ℓ hℓ false ((toggleOut C x ℓ hℓ true s).addOut ⟨ℓ + 1, by omega⟩ Δ)).out =
      (s.addOut ⟨ℓ + 1, by omega⟩ Δ).out := by
  have hLne : (⟨ℓ + 1, by omega⟩ : Fin (C.maxDepth + 1)) ≠ ⟨ℓ, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  ext ℓ' g
  simp only [toggleOut, LayerBankState.addOut, Function.update_apply]
  by_cases hp : ℓ' = ⟨ℓ, by omega⟩
  · subst hp
    simp only [↓reduceIte, hLne.symm, signedOne_true, signedOne_false, one_mul, neg_mul]
    split_ifs <;> abel
  · simp only [hp, ↓reduceIte, hLne]

/-- **Main algebraic layer theorem**: for any modulus `N` with `C.maxFanIn < N`, any level
`ℓ ≤ C.maxDepth`, any direction `dir : Bool`, any input `x`, and any arbitrary initial catalytic
bank state `st`, `layerExec C x ℓ hℓ dir st` adds
`signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)` to `st.out ⟨ℓ, _⟩ g` for every gate `g`
of depth `≤ ℓ`, and restores every other output cell, every accumulator `sum`, and every lookup
table `tbl` identically. -/
theorem layerExec_eq {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ C.maxDepth) (dir : Bool)
      (st : LayerBankState C.maxDepth C.numGates N),
      layerExec C x ℓ hℓ dir st =
        st.addOut ⟨ℓ, by omega⟩ fun g =>
          if C.gateDepth g ≤ ℓ then
            signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)
          else 0
  | 0, h0, dir, st => by
    simp only [layerExec, applyLeaves]
    congr 1
    funext g
    by_cases hg : C.gateDepth g = 0
    · simp [hg, C.evalGate_of_depth_zero x hg]
    · simp [hg, show ¬ C.gateDepth g ≤ 0 by omega]
  | ℓ + 1, hℓ, dir, st => by
    set L : Fin (C.maxDepth + 1) := ⟨ℓ + 1, by omega⟩
    have ihPlus := layerExec_eq C hN x ℓ (by omega) true
    have ihMinus := layerExec_eq C hN x ℓ (by omega) false
    simp only [layerExec, layerProg, List.foldl_cons, List.foldl_nil, execLayerOp]
    rw [toggle_step_eq C x ℓ hℓ true _ ihPlus,
        toggle_step_eq C x ℓ hℓ false _ ihMinus,
        toggle_step_eq C x ℓ hℓ true _ ihPlus,
        toggle_step_eq C x ℓ hℓ false _ ihMinus]
    set st1 := bumpTbl C L true (applyLeaves C x L dir st)
    set st2 := toggleOut C x ℓ hℓ true st1
    set Δ1 : Fin C.numGates → ZMod N := fun g =>
      if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
        signedOne dir * ∑ a ∈ C.acceptSet g, st2.tbl L g (st2.sum L g - (a : ZMod N))
      else 0
    set st3 := toggleOut C x ℓ hℓ false (st2.addOut L Δ1)
    set st3b := bumpTbl C L false st3
    set st4 := toggleOut C x ℓ hℓ true st3b
    set Δ2 : Fin C.numGates → ZMod N := fun g =>
      if 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val then
        signedOne (!dir) * ∑ a ∈ C.acceptSet g, st4.tbl L g (st4.sum L g - (a : ZMod N))
      else 0
    have hst3_sum : st3.sum = st.sum := toggleOut_sum_cancel C x ℓ hℓ st1 Δ1
    have hst3_tbl : st3.tbl = st1.tbl := rfl
    have hst3b_tbl : st3b.tbl = st.tbl := by
      ext ℓ' g y
      simp only [st3b, bumpTbl, Function.update_apply]
      rw [hst3_sum, hst3_tbl]
      simp only [st1, bumpTbl, applyLeaves, LayerBankState.addOut, Function.update_apply,
        signedOne_true, signedOne_false]
      by_cases hL : ℓ' = L
      · subst hL
        simp only [↓reduceIte]
        by_cases hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val
        · simp only [hact, and_self, ↓reduceIte, Function.update_apply]
          by_cases hy : y = st.sum L g
          · subst hy; simp only [↓reduceIte]; abel
          · simp only [hy, ↓reduceIte]
        · simp only [hact, ↓reduceIte]
      · simp only [hL, ↓reduceIte]
    have hst3b_sum : st3b.sum = st.sum := hst3_sum
    have hst3_out : st3.out = (st1.addOut L Δ1).out := toggleOut_out_cancel C x ℓ hℓ st1 Δ1
    have hst5_out : (toggleOut C x ℓ hℓ false (st4.addOut L Δ2)).out =
        (st3b.addOut L Δ2).out := toggleOut_out_cancel C x ℓ hℓ st3b Δ2
    have hst5_sum : (toggleOut C x ℓ hℓ false (st4.addOut L Δ2)).sum = st.sum := by
      rw [toggleOut_sum_cancel C x ℓ hℓ st3b Δ2, hst3b_sum]
    have hst5_tbl : (toggleOut C x ℓ hℓ false (st4.addOut L Δ2)).tbl = st.tbl := by
      change st3b.tbl = st.tbl
      exact hst3b_tbl
    refine LayerBankState.ext ?_ hst5_sum hst5_tbl
    change (toggleOut C x ℓ hℓ false (st4.addOut L Δ2)).out = _
    rw [hst5_out]
    ext ℓ' g
    have hst3b_out : st3b.out = (st1.addOut L Δ1).out := hst3_out
    simp only [LayerBankState.addOut, hst3b_out, st1, bumpTbl, applyLeaves, Function.update_apply]
    by_cases hL : ℓ' = L
    · subst hL
      simp only [↓reduceIte]
      by_cases hg0 : C.gateDepth g = 0
      · simp only [Δ1, Δ2, hg0, show ¬ (1 ≤ 0) by decide, false_and, ↓reduceIte, Nat.zero_le,
          add_zero, C.evalGate_of_depth_zero x hg0]
      · by_cases hgle : C.gateDepth g ≤ ℓ + 1
        · have hact : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val := by
            dsimp only [L]; omega
          have hact' : 1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ ℓ + 1 := by omega
          have hst2_sum_g : st2.sum L g = st.sum L g + ((C.childWeight x g : ℕ) : ZMod N) := by
            simp only [st2, toggleOut, st1, bumpTbl, applyLeaves, LayerBankState.addOut, L,
              Function.update_self, hact', and_self, ↓reduceIte, signedOne_true, one_mul]
          have hst4_sum_g : st4.sum L g = st.sum L g + ((C.childWeight x g : ℕ) : ZMod N) := by
            simp only [st4, toggleOut, hst3b_sum, L, Function.update_self, hact', and_self,
              ↓reduceIte, signedOne_true, one_mul]
          have hst2_tbl_g : st2.tbl L g =
              Function.update (st.tbl L g) (st.sum L g) (st.tbl L g (st.sum L g) + 1) := by
            simp only [st2, toggleOut, st1, bumpTbl, applyLeaves, LayerBankState.addOut,
              Function.update_self, hact, and_self, ↓reduceIte, signedOne_true]
          have hst4_tbl_g : st4.tbl L g = st.tbl L g := by
            change st3b.tbl L g = st.tbl L g
            rw [hst3b_tbl]
          simp only [Δ1, Δ2, hg0, hact, and_self, hgle, ↓reduceIte, add_zero, hst2_sum_g,
            hst4_sum_g, hst2_tbl_g, hst4_tbl_g, signedOne_not, neg_mul]
          have hdiff :
              st.out L g +
                  signedOne dir *
                    ∑ a ∈ C.acceptSet g,
                      Function.update (st.tbl L g) (st.sum L g) (st.tbl L g (st.sum L g) + 1)
                        (st.sum L g + ((C.childWeight x g : ℕ) : ZMod N) - (a : ZMod N)) +
                  -(signedOne dir *
                    ∑ a ∈ C.acceptSet g,
                      st.tbl L g
                        (st.sum L g + ((C.childWeight x g : ℕ) : ZMod N) - (a : ZMod N))) =
                st.out L g +
                  signedOne dir *
                    ∑ a ∈ C.acceptSet g,
                      (Function.update (st.tbl L g) (st.sum L g) (st.tbl L g (st.sum L g) + 1)
                          (st.sum L g + ((C.childWeight x g : ℕ) : ZMod N) - (a : ZMod N)) -
                        st.tbl L g
                          (st.sum L g + ((C.childWeight x g : ℕ) : ZMod N) - (a : ZMod N))) := by
            rw [Finset.sum_sub_distrib, mul_sub]
            abel
          rw [hdiff]
          have hF : ∀ a ∈ C.acceptSet g, a ≤ C.maxFanIn := fun a ha =>
            (C.acceptSet_le g hact.1 a ha).trans (C.children_length_le g hact.1)
          rw [sum_indicator_update_add hN (C.acceptSet g) hF (st.tbl L g) (st.sum L g) 1
            (C.childWeight_le_maxFanIn x hact.1), C.evalGate_of_depth_pos x hact.1]
          by_cases hmem : C.childWeight x g ∈ C.acceptSet g <;> simp [hmem]
        · have hnot : ¬ (1 ≤ C.gateDepth g ∧ C.gateDepth g ≤ L.val) := by
            dsimp only [L]; omega
          simp only [Δ1, Δ2, hg0, hnot, hgle, ↓reduceIte, add_zero]
    · simp only [hL, ↓reduceIte]

/-- Exact inversion: running `layerExec` with `!dir` after `dir` restores arbitrary catalytic
memory state `st` identically. -/
theorem layerExec_inv {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ C.maxDepth) (dir : Bool)
    (st : LayerBankState C.maxDepth C.numGates N) :
    layerExec C x ℓ hℓ (!dir) (layerExec C x ℓ hℓ dir st) = st := by
  rw [layerExec_eq C hN x ℓ hℓ dir st, layerExec_eq C hN x ℓ hℓ (!dir),
    LayerBankState.addOut_addOut]
  have hzero :
      (fun g =>
        (if C.gateDepth g ≤ ℓ then
          signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)
        else 0) +
        (if C.gateDepth g ≤ ℓ then
          signedOne (!dir) * BitString.bitVal (ZMod N) (C.evalGate x g)
        else 0)) =
        (fun _ => (0 : ZMod N)) := by
    funext g
    split_ifs <;> simp [signedOne_not]
  rw [hzero, LayerBankState.addOut_zero]

/-- Top-level exact catalytic evaluation on bank state `st`:
1. Save `ρ := st.out top outGate`,
2. Run forward pass `st₁ := layerExec C x C.maxDepth le_rfl true st`,
3. Read output bit `decide (st₁.out top outGate ≠ ρ)`,
4. Run backward pass `layerExec C x C.maxDepth le_rfl false st₁` to restore `st`. -/
@[expose] def evalTopBank {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) (st : LayerBankState C.maxDepth C.numGates N) :
    Bool × LayerBankState C.maxDepth C.numGates N :=
  let top : Fin (C.maxDepth + 1) := ⟨C.maxDepth, Nat.lt_succ_self _⟩
  let ρ := st.out top outGate
  let st₁ := layerExec C x C.maxDepth le_rfl true st
  (decide (st₁.out top outGate ≠ ρ), layerExec C x C.maxDepth le_rfl false st₁)

/-- Forward-pass top output cell shift equals `BitString.bitVal (ZMod N) (C.evalGate x outGate)`. -/
theorem layerExec_top_out_sub {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates)
    (st : LayerBankState C.maxDepth C.numGates N) :
    let top : Fin (C.maxDepth + 1) := ⟨C.maxDepth, Nat.lt_succ_self _⟩
    (layerExec C x C.maxDepth le_rfl true st).out top outGate - st.out top outGate =
      BitString.bitVal (ZMod N) (C.evalGate x outGate) := by
  dsimp only
  rw [layerExec_eq C hN x C.maxDepth le_rfl true st]
  simp only [LayerBankState.addOut, Function.update_self, C.gateDepth_le outGate, ↓reduceIte,
    signedOne_true, one_mul, add_sub_cancel_left]

/-- **Top-level exact read and restoration theorem**: for any `N` with `2 ≤ N` and
`C.maxFanIn < N`, any input `x`, any gate `outGate`, and arbitrary catalytic bank state `st`,
`evalTopBank C x outGate st` returns `(C.evalGate x outGate, st)`. -/
theorem evalTopBank_eq {N : ℕ} (C : SymLayerCircuit) (hN2 : 2 ≤ N) (hNm : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates)
    (st : LayerBankState C.maxDepth C.numGates N) :
    evalTopBank C x outGate st = (C.evalGate x outGate, st) := by
  unfold evalTopBank
  dsimp only
  refine Prod.ext ?_ (layerExec_inv C hNm x C.maxDepth le_rfl true st)
  rw [layerExec_eq C hNm x C.maxDepth le_rfl true st]
  simp only [LayerBankState.addOut, Function.update_self, C.gateDepth_le outGate, ↓reduceIte,
    signedOne_true, one_mul, ne_eq, add_eq_left]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases C.evalGate x outGate <;> simp [one_ne_zero_zmod hN2]

/-! ### Section 5: Flat binary catalytic tape bijection over `ZMod (2 ^ k)` and bit budgets -/

/-- Total number of `ZMod (2 ^ k)` catalytic cells allocated across all levels `0..d` and gates
`0..numGates-1` (`2 ^ k + 2` cells per `(ℓ, g)`: `out`, `sum`, and `tbl[0..2^k-1]`). -/
@[expose] def bankCellCount (d numGates k : ℕ) : ℕ :=
  (d + 1) * numGates * (2 ^ k + 2)

/-- Total catalytic tape bits allocated for `LayerBankState d numGates (2 ^ k)`. -/
@[expose] def flatBitCount (d numGates k : ℕ) : ℕ :=
  bankCellCount d numGates k * k

/-- Flat bit offset `((ℓ * numGates + g) * (2 ^ k + 2) + slot) * k + b` on a binary catalytic
tape, where `slot = 0` is `out`, `slot = 1` is `sum`, and `slot = 2 + y.val` is `tbl ... y`. -/
@[expose] def bankBitAddr (numGates k ℓ g slot b : ℕ) : ℕ :=
  ((ℓ * numGates + g) * (2 ^ k + 2) + slot) * k + b

theorem bankBitAddr_lt {d numGates k ℓ g slot b : ℕ}
    (hℓ : ℓ < d + 1) (hg : g < numGates) (hslot : slot < 2 ^ k + 2) (hb : b < k) :
    bankBitAddr numGates k ℓ g slot b < flatBitCount d numGates k := by
  unfold bankBitAddr flatBitCount bankCellCount
  have h1 : ℓ * numGates + g < (d + 1) * numGates := by nlinarith
  have h2 : (ℓ * numGates + g) * (2 ^ k + 2) + slot < (d + 1) * numGates * (2 ^ k + 2) := by
    nlinarith
  nlinarith

theorem bankBitAddr_inj {numGates k ℓ₁ g₁ slot₁ b₁ ℓ₂ g₂ slot₂ b₂ : ℕ}
    (hg₁ : g₁ < numGates) (hslot₁ : slot₁ < 2 ^ k + 2) (hb₁ : b₁ < k)
    (hg₂ : g₂ < numGates) (hslot₂ : slot₂ < 2 ^ k + 2) (hb₂ : b₂ < k)
    (h : bankBitAddr numGates k ℓ₁ g₁ slot₁ b₁ = bankBitAddr numGates k ℓ₂ g₂ slot₂ b₂) :
    ℓ₁ = ℓ₂ ∧ g₁ = g₂ ∧ slot₁ = slot₂ ∧ b₁ = b₂ := by
  unfold bankBitAddr at h
  have hk : 0 < k := by omega
  have hspos : 0 < 2 ^ k + 2 := by omega
  have hnpos : 0 < numGates := by omega
  have hq1 : (ℓ₁ * numGates + g₁) * (2 ^ k + 2) + slot₁ =
      (ℓ₂ * numGates + g₂) * (2 ^ k + 2) + slot₂ := by
    have := congrArg (· / k) h
    rw [Nat.mul_comm _ k, Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.mul_add_div hk,
      Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂] at this
    omega
  have hb : b₁ = b₂ := by rw [hq1] at h; omega
  have hq2 : ℓ₁ * numGates + g₁ = ℓ₂ * numGates + g₂ := by
    have := congrArg (· / (2 ^ k + 2)) hq1
    rw [Nat.mul_comm _ (2 ^ k + 2), Nat.mul_comm _ (2 ^ k + 2),
      Nat.mul_add_div hspos, Nat.mul_add_div hspos,
      Nat.div_eq_of_lt hslot₁, Nat.div_eq_of_lt hslot₂] at this
    omega
  have hslot : slot₁ = slot₂ := by rw [hq2] at hq1; omega
  have hℓ : ℓ₁ = ℓ₂ := by
    have := congrArg (· / numGates) hq2
    rw [Nat.mul_comm ℓ₁ numGates, Nat.mul_comm ℓ₂ numGates,
      Nat.mul_add_div hnpos, Nat.mul_add_div hnpos,
      Nat.div_eq_of_lt hg₁, Nat.div_eq_of_lt hg₂] at this
    omega
  exact ⟨hℓ, by rw [hℓ] at hq2; omega, hslot, hb⟩

/-- Decode a flat catalytic bit tape `cat : List Bool` into a `LayerBankState d numGates (2 ^ k)`
via `ofBits`. -/
@[expose] def decodeBanks (d numGates k : ℕ) (cat : List Bool) :
    LayerBankState d numGates (2 ^ k) where
  out ℓ g := ofBits fun b => cat.getD (bankBitAddr numGates k ℓ.val g.val 0 b.val) false
  sum ℓ g := ofBits fun b => cat.getD (bankBitAddr numGates k ℓ.val g.val 1 b.val) false
  tbl ℓ g y := ofBits fun b => cat.getD (bankBitAddr numGates k ℓ.val g.val (2 + y.val) b.val) false

/-- Encode a `LayerBankState d numGates (2 ^ k)` into its exact flat `flatBitCount d numGates k`-bit
list via `toBits`. -/
def encodeBanks (d numGates k : ℕ) (st : LayerBankState d numGates (2 ^ k)) :
    List Bool :=
  List.ofFn fun idx : Fin (flatBitCount d numGates k) =>
    have hlt := idx.isLt
    have hk : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      simp [flatBitCount, hk0] at hlt
    have hnum : 0 < numGates := by
      by_contra h0
      have hn0 : numGates = 0 := by omega
      simp [flatBitCount, bankCellCount, hn0] at hlt
    let b := idx.val % k
    let q1 := idx.val / k
    let slot := q1 % (2 ^ k + 2)
    let q2 := q1 / (2 ^ k + 2)
    let g := q2 % numGates
    let ℓ := q2 / numGates
    have hb : b < k := Nat.mod_lt _ hk
    have hq1 : q1 < (d + 1) * numGates * (2 ^ k + 2) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hq2 : q2 < (d + 1) * numGates :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq1)
    have hg : g < numGates := Nat.mod_lt _ hnum
    have hℓ : ℓ < d + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq2)
    let cell : ZMod (2 ^ k) :=
      if slot = 0 then st.out ⟨ℓ, hℓ⟩ ⟨g, hg⟩
      else if slot = 1 then st.sum ⟨ℓ, hℓ⟩ ⟨g, hg⟩
      else st.tbl ⟨ℓ, hℓ⟩ ⟨g, hg⟩ ((slot - 2 : ℕ) : ZMod (2 ^ k))
    toBits cell ⟨b, hb⟩

/-- Overwrite the first `flatBitCount d numGates k` bits of `cat` with `encodeBanks st`, preserving
any trailing bits `cat.drop (flatBitCount d numGates k)` verbatim. -/
def writeBanks (d numGates k : ℕ) (st : LayerBankState d numGates (2 ^ k))
    (cat : List Bool) : List Bool :=
  encodeBanks d numGates k st ++ cat.drop (flatBitCount d numGates k)

@[simp] theorem length_encodeBanks (d numGates k : ℕ)
    (st : LayerBankState d numGates (2 ^ k)) :
    (encodeBanks d numGates k st).length = flatBitCount d numGates k := by
  simp [encodeBanks]

private theorem list_getD_of_lt {α : Type*} (l : List α) {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_encodeBanks_append_bankBitAddr {d numGates k ℓ g slot b : ℕ}
    (st : LayerBankState d numGates (2 ^ k)) (tail : List Bool)
    (hℓ : ℓ < d + 1) (hg : g < numGates) (hslot : slot < 2 ^ k + 2) (hb : b < k) :
    (encodeBanks d numGates k st ++ tail).getD (bankBitAddr numGates k ℓ g slot b) false =
      toBits
        (if slot = 0 then st.out ⟨ℓ, hℓ⟩ ⟨g, hg⟩
         else if slot = 1 then st.sum ⟨ℓ, hℓ⟩ ⟨g, hg⟩
         else st.tbl ⟨ℓ, hℓ⟩ ⟨g, hg⟩ ((slot - 2 : ℕ) : ZMod (2 ^ k)))
        ⟨b, hb⟩ := by
  have hlt : bankBitAddr numGates k ℓ g slot b < flatBitCount d numGates k :=
    bankBitAddr_lt hℓ hg hslot hb
  have hltE : bankBitAddr numGates k ℓ g slot b < (encodeBanks d numGates k st).length := by
    rw [length_encodeBanks]; exact hlt
  have hk : 0 < k := by omega
  have hnum : 0 < numGates := by omega
  have hspos : 0 < 2 ^ k + 2 := by omega
  have hmod_b : bankBitAddr numGates k ℓ g slot b % k = b := by
    unfold bankBitAddr
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  have hdiv_b : bankBitAddr numGates k ℓ g slot b / k =
      (ℓ * numGates + g) * (2 ^ k + 2) + slot := by
    unfold bankBitAddr
    rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod_slot : ((ℓ * numGates + g) * (2 ^ k + 2) + slot) % (2 ^ k + 2) = slot := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hslot]
  have hdiv_slot : ((ℓ * numGates + g) * (2 ^ k + 2) + slot) / (2 ^ k + 2) = ℓ * numGates + g := by
    rw [Nat.mul_comm _ (2 ^ k + 2), Nat.mul_add_div hspos, Nat.div_eq_of_lt hslot, Nat.add_zero]
  have hmod_g : (ℓ * numGates + g) % numGates = g := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg]
  have hdiv_g : (ℓ * numGates + g) / numGates = ℓ := by
    rw [Nat.mul_comm ℓ numGates, Nat.mul_add_div hnum, Nat.div_eq_of_lt hg, Nat.add_zero]
  rw [list_getD_of_lt _ (by rw [List.length_append]; omega), List.getElem_append_left hltE]
  simp only [encodeBanks, List.getElem_ofFn,
    hmod_b, hdiv_b, hmod_slot, hdiv_slot, hmod_g, hdiv_g]

/-- Decoding `encodeBanks st ++ tail` recovers `st` identically. -/
theorem decodeBanks_encodeBanks_append (d numGates k : ℕ)
    (st : LayerBankState d numGates (2 ^ k)) (tail : List Bool) :
    decodeBanks d numGates k (encodeBanks d numGates k st ++ tail) = st := by
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  ext ℓ g y
  · change ofBits (fun b =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val 0 b.val) false) = st.out ℓ g
    have hbits : (fun b : Fin k =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val 0 b.val) false) = toBits (st.out ℓ g) := by
      funext b
      rw [getD_encodeBanks_append_bankBitAddr st tail ℓ.isLt g.isLt (by omega) b.isLt]
      simp
    rw [hbits, ofBits_toBits]
  · change ofBits (fun b =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val 1 b.val) false) = st.sum ℓ g
    have hbits : (fun b : Fin k =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val 1 b.val) false) = toBits (st.sum ℓ g) := by
      funext b
      rw [getD_encodeBanks_append_bankBitAddr st tail ℓ.isLt g.isLt (by omega) b.isLt]
      simp
    rw [hbits, ofBits_toBits]
  · change ofBits (fun b =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val (2 + y.val) b.val) false) = st.tbl ℓ g y
    have hy : y.val < 2 ^ k := ZMod.val_lt y
    have hbits : (fun b : Fin k =>
        (encodeBanks d numGates k st ++ tail).getD
          (bankBitAddr numGates k ℓ.val g.val (2 + y.val) b.val) false) =
        toBits (st.tbl ℓ g y) := by
      funext b
      rw [getD_encodeBanks_append_bankBitAddr st tail ℓ.isLt g.isLt (by omega) b.isLt]
      simp only [show 2 + y.val ≠ 0 by omega, show 2 + y.val ≠ 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]
    rw [hbits, ofBits_toBits]

/-- Writing back `decodeBanks d numGates k cat` restores any catalytic bit tape `cat` of length
`≥ flatBitCount d numGates k` **bit-for-bit**. -/
theorem writeBanks_decodeBanks (d numGates k : ℕ) (cat : List Bool)
    (hcat : flatBitCount d numGates k ≤ cat.length) :
    writeBanks d numGates k (decodeBanks d numGates k cat) cat = cat := by
  unfold writeBanks
  have hlen : (encodeBanks d numGates k (decodeBanks d numGates k cat) ++
      cat.drop (flatBitCount d numGates k)).length = cat.length := by
    simp only [List.length_append, length_encodeBanks, List.length_drop]
    omega
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  by_cases hlt : idx < flatBitCount d numGates k
  · have hlt' : idx < (encodeBanks d numGates k (decodeBanks d numGates k cat)).length := by
      rw [length_encodeBanks]; exact hlt
    rw [List.getElem_append_left hlt']
    simp only [encodeBanks, List.getElem_ofFn]
    set b := idx % k
    set q1 := idx / k
    set slot := q1 % (2 ^ k + 2)
    set q2 := q1 / (2 ^ k + 2)
    set g := q2 % numGates
    set ℓ := q2 / numGates
    have hidx : bankBitAddr numGates k ℓ g slot b = idx := by
      unfold bankBitAddr
      have hdm1 : k * q1 + b = idx := Nat.div_add_mod idx k
      have hdm2 : (2 ^ k + 2) * q2 + slot = q1 := Nat.div_add_mod q1 (2 ^ k + 2)
      have hdm3 : numGates * ℓ + g = q2 := Nat.div_add_mod q2 numGates
      calc ((ℓ * numGates + g) * (2 ^ k + 2) + slot) * k + b
          = ((numGates * ℓ + g) * (2 ^ k + 2) + slot) * k + b := by rw [Nat.mul_comm ℓ numGates]
        _ = (q2 * (2 ^ k + 2) + slot) * k + b := by rw [hdm3]
        _ = ((2 ^ k + 2) * q2 + slot) * k + b := by rw [Nat.mul_comm q2 (2 ^ k + 2)]
        _ = q1 * k + b := by rw [hdm2]
        _ = k * q1 + b := by rw [Nat.mul_comm q1 k]
        _ = idx := hdm1
    split_ifs with hs0 hs1
    · simp only [decodeBanks, toBits_ofBits]
      change cat.getD (bankBitAddr numGates k ℓ g 0 b) false = cat[idx]
      rw [← hs0, hidx, list_getD_of_lt _ h2]
    · simp only [decodeBanks, toBits_ofBits]
      change cat.getD (bankBitAddr numGates k ℓ g 1 b) false = cat[idx]
      rw [← hs1, hidx, list_getD_of_lt _ h2]
    · have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
      have hslot_lt : slot < 2 ^ k + 2 := Nat.mod_lt _ (by omega)
      have hsub_lt : slot - 2 < 2 ^ k := by omega
      have hval : ((slot - 2 : ℕ) : ZMod (2 ^ k)).val = slot - 2 := ZMod.val_natCast_of_lt hsub_lt
      simp only [decodeBanks, toBits_ofBits, hval]
      change cat.getD (bankBitAddr numGates k ℓ g (2 + (slot - 2)) b) false = cat[idx]
      rw [show 2 + (slot - 2) = slot by omega, hidx, list_getD_of_lt _ h2]
  · have hge : (encodeBanks d numGates k (decodeBanks d numGates k cat)).length ≤ idx := by
      rw [length_encodeBanks]; omega
    rw [List.getElem_append_right hge, List.getElem_drop]
    congr 1
    rw [length_encodeBanks]
    omega

/-- Abstract functional executor on a flat binary catalytic tape `cat : List Bool` over
`ZMod (2 ^ k)` (decodes `cat` into `LayerBankState`, runs `evalTopBank`, and writes back); this is
a pure Lean function, not a space-bounded machine (machine compilation is tracked in `#473`). -/
def evalTopBitTape (C : SymLayerCircuit) (k : ℕ) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) (cat : List Bool) : Bool × List Bool :=
  let res := evalTopBank (N := 2 ^ k) C x outGate (decodeBanks C.maxDepth C.numGates k cat)
  (res.1, writeBanks C.maxDepth C.numGates k res.2 cat)

/-- Functional-correctness and catalytic-tape restoration identity for the abstract executor
`evalTopBitTape`: for `k ≥ 1`, `C.maxFanIn < 2 ^ k`, arbitrary input `x`, any gate `outGate`, and
any binary catalytic tape `cat` of length `≥ flatBitCount C.maxDepth C.numGates k`,
`evalTopBitTape C k x outGate cat = (C.evalGate x outGate, cat)`. Not a `CL` / catalytic-space,
time, or uniformity bound; compilation to a space-bounded machine is tracked in `#473`. -/
theorem evalTopBitTape_eq (C : SymLayerCircuit) {k : ℕ} (hk : 1 ≤ k) (hm : C.maxFanIn < 2 ^ k)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates) (cat : List Bool)
    (hcat : flatBitCount C.maxDepth C.numGates k ≤ cat.length) :
    evalTopBitTape C k x outGate cat = (C.evalGate x outGate, cat) := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  unfold evalTopBitTape
  rw [evalTopBank_eq C h2 hm x outGate (decodeBanks C.maxDepth C.numGates k cat)]
  exact Prod.ext rfl (writeBanks_decodeBanks C.maxDepth C.numGates k cat hcat)

/-- Minimal power-of-two bit width `k = ⌊log₂ m⌋ + 1` satisfying `1 ≤ k` and `m < 2 ^ k`. -/
def minBitWidth (m : ℕ) : ℕ :=
  Nat.log 2 m + 1

theorem one_le_minBitWidth (m : ℕ) : 1 ≤ minBitWidth m :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem lt_two_pow_minBitWidth (m : ℕ) : m < 2 ^ minBitWidth m :=
  Nat.lt_pow_succ_log_self (by decide) m

theorem two_pow_minBitWidth_le (m : ℕ) : 2 ^ minBitWidth m ≤ 2 * m + 2 := by
  unfold minBitWidth
  rcases eq_or_ne m 0 with rfl | hne
  · decide
  · have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hne
    rw [pow_succ']
    omega

/-- Explicit catalytic bit-budget bound at `k = minBitWidth m`:
`flatBitCount d s (minBitWidth m) ≤ (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1)`
(polynomial in `s, m` for `d = O(log n)`). -/
theorem flatBitCount_minBitWidth_le (d s m : ℕ) :
    flatBitCount d s (minBitWidth m) ≤ (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1) := by
  unfold flatBitCount bankCellCount
  have hpow := two_pow_minBitWidth_le m
  have h1 : (d + 1) * s * (2 ^ minBitWidth m + 2) ≤ (d + 1) * s * (2 * m + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_right _ h1

/-! ### Section 6: Explicit `O(d)`-bit iterative stack machine (`SymLayerFrame`) -/

/-- One stack frame of the iterative symmetric-layer machine (`18` distinct values, fitting in
5 bits per level). -/
structure SymLayerFrame where
  /-- Layer direction: `true` adds `+val`, `false` subtracts `-val`. -/
  dir : Bool
  /-- Next phase (`0..8`) of the 4-child-call layer schedule. -/
  phase : Fin 9
  deriving DecidableEq

/-- One transition of the iterative symmetric-layer stack machine on `(stack, banks)`.
The top frame `f :: rest` operates at level `C.maxDepth - rest.length`. -/
@[expose] def symLayerIterStep {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    List SymLayerFrame × LayerBankState C.maxDepth C.numGates N →
      List SymLayerFrame × LayerBankState C.maxDepth C.numGates N
  | ([], st) => ([], st)
  | (f :: rest, st) =>
    match hk : C.maxDepth - rest.length with
    | 0 => (rest, applyLeaves C x ⟨0, Nat.zero_lt_succ _⟩ f.dir st)
    | k' + 1 =>
      let L : Fin (C.maxDepth + 1) := ⟨k' + 1, by omega⟩
      let Lprev : Fin (C.maxDepth + 1) := ⟨k', by omega⟩
      match f.phase with
      | ⟨0, _⟩ =>
        ({ f with phase := ⟨1, by decide⟩ } :: rest,
          addChildSums C L Lprev false (bumpTbl C L true (applyLeaves C x L f.dir st)))
      | ⟨1, _⟩ =>
        (⟨true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨2, by decide⟩ } :: rest, st)
      | ⟨2, _⟩ =>
        ({ f with phase := ⟨3, by decide⟩ } :: rest,
          addChildSums C L Lprev false (accumLookup C L f.dir (addChildSums C L Lprev true st)))
      | ⟨3, _⟩ =>
        (⟨false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨4, by decide⟩ } :: rest, st)
      | ⟨4, _⟩ =>
        ({ f with phase := ⟨5, by decide⟩ } :: rest,
          addChildSums C L Lprev false (bumpTbl C L false (addChildSums C L Lprev true st)))
      | ⟨5, _⟩ =>
        (⟨true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨6, by decide⟩ } :: rest, st)
      | ⟨6, _⟩ =>
        ({ f with phase := ⟨7, by decide⟩ } :: rest,
          addChildSums C L Lprev false (accumLookup C L (!f.dir) (addChildSums C L Lprev true st)))
      | ⟨7, _⟩ =>
        (⟨false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨8, by decide⟩ } :: rest, st)
      | ⟨8, _⟩ =>
        (rest, addChildSums C L Lprev true st)

private theorem symLayerIterStep_eq_zero {N : ℕ} (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (f : SymLayerFrame) (rest : List SymLayerFrame)
    (st : LayerBankState C.maxDepth C.numGates N) (hk : C.maxDepth - rest.length = 0) :
    symLayerIterStep C x (f :: rest, st) =
      (rest, applyLeaves C x ⟨0, Nat.zero_lt_succ _⟩ f.dir st) := by
  unfold symLayerIterStep; dsimp only; split
  · rfl
  · omega

private theorem symLayerIterStep_eq_succ {N : ℕ} (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (k' : ℕ) (f : SymLayerFrame) (rest : List SymLayerFrame)
    (st : LayerBankState C.maxDepth C.numGates N) (hk : C.maxDepth - rest.length = k' + 1) :
    symLayerIterStep C x (f :: rest, st) =
      let L : Fin (C.maxDepth + 1) := ⟨k' + 1, by omega⟩
      let Lprev : Fin (C.maxDepth + 1) := ⟨k', by omega⟩
      match f.phase with
      | ⟨0, _⟩ =>
        ({ f with phase := ⟨1, by decide⟩ } :: rest,
          addChildSums C L Lprev false (bumpTbl C L true (applyLeaves C x L f.dir st)))
      | ⟨1, _⟩ =>
        (⟨true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨2, by decide⟩ } :: rest, st)
      | ⟨2, _⟩ =>
        ({ f with phase := ⟨3, by decide⟩ } :: rest,
          addChildSums C L Lprev false (accumLookup C L f.dir (addChildSums C L Lprev true st)))
      | ⟨3, _⟩ =>
        (⟨false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨4, by decide⟩ } :: rest, st)
      | ⟨4, _⟩ =>
        ({ f with phase := ⟨5, by decide⟩ } :: rest,
          addChildSums C L Lprev false (bumpTbl C L false (addChildSums C L Lprev true st)))
      | ⟨5, _⟩ =>
        (⟨true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨6, by decide⟩ } :: rest, st)
      | ⟨6, _⟩ =>
        ({ f with phase := ⟨7, by decide⟩ } :: rest,
          addChildSums C L Lprev false (accumLookup C L (!f.dir) (addChildSums C L Lprev true st)))
      | ⟨7, _⟩ =>
        (⟨false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨8, by decide⟩ } :: rest, st)
      | ⟨8, _⟩ =>
        (rest, addChildSums C L Lprev true st) := by
  unfold symLayerIterStep; dsimp only; split
  · omega
  · rename_i k'' heq
    have hkeq : k'' = k' := by omega
    subst hkeq; rfl

/-- Exact step-for-step correspondence between `symLayerIterStep` and recursive `layerExec` at
every level `k ≤ C.maxDepth` (holds unconditionally for every `N : ℕ`). -/
theorem symLayerIterStep_run_level {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ∀ (k : ℕ) (hk_le : k ≤ C.maxDepth) (rest : List SymLayerFrame),
      rest.length ≤ C.maxDepth → C.maxDepth - rest.length = k →
      ∀ (dir : Bool) (st : LayerBankState C.maxDepth C.numGates N),
      (symLayerIterStep C x)^[matPowIterSteps k] (⟨dir, ⟨0, by decide⟩⟩ :: rest, st) =
        (rest, layerExec C x k hk_le dir st)
  | 0, _, rest, _, hk, dir, st => by
    rw [matPowIterSteps_zero, Function.iterate_one, symLayerIterStep_eq_zero C x _ rest st hk]
    rfl
  | k + 1, hk_le, rest, hle, hk, dir, st => by
    have hlen1 : rest.length + 1 ≤ C.maxDepth := by omega
    have hsub1 : C.maxDepth - (rest.length + 1) = k := by omega
    have hsplit : matPowIterSteps (k + 1) =
        1 + matPowIterSteps k + 1 + 1 + matPowIterSteps k +
        1 + 1 + matPowIterSteps k + 1 + 1 + matPowIterSteps k + 1 + 1 := by
      rw [matPowIterSteps_succ]; omega
    rw [hsplit]
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest st hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ (matPowIterSteps k),
      symLayerIterStep_run_level C x k (by omega)
        ({ dir := dir, phase := ⟨2, by decide⟩ } :: rest) hlen1 hsub1 true _]
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ (matPowIterSteps k),
      symLayerIterStep_run_level C x k (by omega)
        ({ dir := dir, phase := ⟨4, by decide⟩ } :: rest) hlen1 hsub1 false _]
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ (matPowIterSteps k),
      symLayerIterStep_run_level C x k (by omega)
        ({ dir := dir, phase := ⟨6, by decide⟩ } :: rest) hlen1 hsub1 true _]
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ 1, Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    dsimp only
    rw [Function.iterate_add_apply (symLayerIterStep C x) _ (matPowIterSteps k),
      symLayerIterStep_run_level C x k (by omega)
        ({ dir := dir, phase := ⟨8, by decide⟩ } :: rest) hlen1 hsub1 false _]
    rw [Function.iterate_one, symLayerIterStep_eq_succ C x k _ rest _ hk]
    rfl

/-- **Top-level specification of the iterative stack machine**: in `4 ^ (C.maxDepth + 1) - 3`
transitions, starting from `[⟨dir, 0⟩]`, `symLayerIterStep` empties the stack, adds
`signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)` into every top-level output cell
`st.out ⟨C.maxDepth, _⟩ g`, and restores all lower banks, accumulators, and lookup tables. -/
theorem symLayerIterStep_spec {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (dir : Bool) (st : LayerBankState C.maxDepth C.numGates N) :
    (symLayerIterStep C x)^[matPowIterSteps C.maxDepth] ([⟨dir, ⟨0, by decide⟩⟩], st) =
      ([], st.addOut ⟨C.maxDepth, Nat.lt_succ_self _⟩ fun g =>
        signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)) := by
  have h := symLayerIterStep_run_level C x C.maxDepth le_rfl [] (Nat.zero_le _)
    (Nat.sub_zero _) dir st
  rw [h, layerExec_eq C hN x C.maxDepth le_rfl dir st]
  congr 2
  funext g
  simp [C.gateDepth_le g]

/-- Stack height never exceeds `C.maxDepth + 1` along any prefix of the iterative run. -/
theorem symLayerIterStep_stack_le {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ∀ (t : ℕ) (stk : List SymLayerFrame), stk.length ≤ C.maxDepth + 1 →
      ∀ st : LayerBankState C.maxDepth C.numGates N,
        ((symLayerIterStep C x)^[t] (stk, st)).1.length ≤ C.maxDepth + 1
  | 0, _, hstk, _ => hstk
  | t + 1, [], _, st => by
    rw [Function.iterate_succ_apply]
    exact symLayerIterStep_stack_le C x t [] (Nat.zero_le _) st
  | t + 1, f :: rest, hstk, st => by
    rw [Function.iterate_succ_apply]
    refine symLayerIterStep_stack_le C x t _ ?_ _
    dsimp only
    split
    · dsimp only; simp only [List.length_cons] at hstk; omega
    · rcases f with ⟨dir, ⟨ph, hph⟩⟩
      interval_cases ph <;> dsimp only <;> simp only [List.length_cons] at hstk ⊢ <;> omega

/-- Integer code (`0..17`) of a `SymLayerFrame` (`dir` + `phase`). -/
@[expose] def encodeSymFrame (f : SymLayerFrame) : ℕ :=
  (if f.dir then 9 else 0) + f.phase.val

/-- Base-19 encoding of a `SymLayerFrame` stack into a single natural number (`0` for `[]`),
instantiating `encodeStackBase`. -/
abbrev encodeSymStack : List SymLayerFrame → ℕ :=
  encodeStackBase 19 encodeSymFrame

theorem encodeSymFrame_lt (f : SymLayerFrame) : encodeSymFrame f < 18 := by
  have := f.phase.isLt
  unfold encodeSymFrame
  cases f.dir <;> simp <;> omega

theorem encodeSymFrame_injective : Function.Injective encodeSymFrame := by
  rintro ⟨d₁, ⟨p₁, hp₁⟩⟩ ⟨d₂, ⟨p₂, hp₂⟩⟩ h
  unfold encodeSymFrame at h
  cases d₁ <;> cases d₂ <;>
    simp only [↓reduceIte, Bool.false_eq_true, zero_add] at h
  · have hp : p₁ = p₂ := by omega
    subst hp; rfl
  · omega
  · omega
  · have hp : p₁ = p₂ := by omega
    subst hp; rfl

theorem encodeSymStack_injective : Function.Injective encodeSymStack :=
  encodeStackBase_injective (fun f => by have := encodeSymFrame_lt f; omega)
    encodeSymFrame_injective

/-- Tight stack register bound: `encodeSymStack stk < 19 ^ stk.length`. -/
theorem encodeSymStack_lt_pow (stk : List SymLayerFrame) :
    encodeSymStack stk < 19 ^ stk.length :=
  encodeStackBase_lt_pow (fun f => by have := encodeSymFrame_lt f; omega) stk

/-- 5-bit-per-level stack register bound: `encodeSymStack stk < 32 ^ stk.length`. -/
theorem encodeSymStack_lt_pow_32 (stk : List SymLayerFrame) :
    encodeSymStack stk < 32 ^ stk.length :=
  (encodeSymStack_lt_pow stk).trans_le (Nat.pow_le_pow_left (by decide) stk.length)

/-! ### Section 7: Bridge from canonical `Cslib.Circuits.Circuit Unbounded.extSignature n 1` -/

namespace SymLayerCircuit

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Map a circuit wire `w : Wire n s` into the unified gate index `Fin (n + s)`:
inputs occupy `0..n-1` and program gates occupy `n..n+s-1`. -/
def wireToGate {n s : ℕ} : Wire n s → Fin (n + s)
  | .input i => ⟨i.val, by omega⟩
  | .gate j => ⟨n + j.val, by omega⟩

/-- Convert any canonical `Circuit Unbounded.extSignature n 1` (with symmetric extra-gate accepting
sets `extraF`) into a `SymLayerCircuit` preserving exact `C.depth`, gate count `n + C.size`, and
exact Boolean semantics on every wire of depth `≤ C.depth` (including `C.outputs 0`).
Gates deeper than `C.depth` (unreachable from `C.outputs 0`) are clamped to dummy depth-0 leaves. -/
@[expose] def ofExtCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (extraF : ℕ → Finset ℕ) (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) : SymLayerCircuit where
  numInputs := n
  numGates := n + C.size
  maxDepth := C.depth
  maxFanIn := Finset.univ.sup fun j : Fin C.size => (C.program.lines j).op.arity
  gateDepth g :=
    if h : g.val < n then 0
    else
      let d := C.program.depths ⟨g.val - n, by omega⟩
      if d ≤ C.depth then d else 0
  leafSpec g :=
    if h : g.val < n then .input ⟨g.val, h⟩ else .const false
  children g :=
    if h : g.val < n then []
    else
      let line := C.program.lines ⟨g.val - n, by omega⟩
      (List.finRange line.op.arity).map fun a => wireToGate (line.wires a)
  acceptSet g :=
    if h : g.val < n then ∅
    else extOpAcceptSet extraF (C.program.lines ⟨g.val - n, by omega⟩).op
  gateDepth_le g := by
    dsimp only
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact h2
    · exact Nat.zero_le _
  child_depth_lt g hg h hh := by
    by_cases hgn : g.val < n
    · simp only [hgn, ↓reduceDIte] at hg; omega
    · simp only [hgn, ↓reduceDIte] at hg hh ⊢
      split_ifs at hg with hle
      · rw [List.mem_map] at hh
        obtain ⟨a, _, rfl⟩ := hh
        have hlt := C.program.wireDepths_lines_lt ⟨g.val - n, by omega⟩ a
        generalize hw : (C.program.lines ⟨g.val - n, by omega⟩).wires a = w at hlt ⊢
        cases w with
        | input i =>
          have hi : (wireToGate (n := n) (s := C.size) (.input i)).val < n := i.isLt
          have hpos := C.program.depths_pos ⟨g.val - n, by omega⟩
          simp only [hi, ↓reduceDIte, hle, ↓reduceIte]
          omega
        | gate k =>
          have hkn : ¬ (wireToGate (n := n) (s := C.size) (.gate k)).val < n := by
            simp only [wireToGate]; omega
          have hsub : (wireToGate (n := n) (s := C.size) (.gate k)).val - n = k.val := by
            simp only [wireToGate]; omega
          rw [Program.wireDepths_gateWire] at hlt
          simp only [hkn, ↓reduceDIte, hsub, hle, ↓reduceIte]
          simp only [show C.program.depths k ≤ C.depth by omega, ↓reduceIte]
          exact hlt
      · omega
  children_length_le g hg := by
    dsimp only at hg ⊢
    by_cases hgn : g.val < n
    · simp only [hgn, ↓reduceDIte] at hg; omega
    · simp only [hgn, ↓reduceDIte, List.length_map, List.length_finRange]
      exact Finset.le_sup (f := fun j : Fin C.size => (C.program.lines j).op.arity)
        (Finset.mem_univ (⟨g.val - n, by omega⟩ : Fin C.size))
  acceptSet_le g hg a ha := by
    dsimp only at hg ha ⊢
    by_cases hgn : g.val < n
    · simp only [hgn, ↓reduceDIte] at hg; omega
    · simp only [hgn, ↓reduceDIte] at ha ⊢
      rw [List.length_map, List.length_finRange]
      exact extOpAcceptSet_le hF _ a ha

private theorem list_sum_bool_finRange {m : ℕ} (v : Fin m → Bool) :
    ((List.finRange m).map fun a => if v a then (1 : ℕ) else 0).sum =
      Cslib.BitString.weight v := by
  rw [← Fin.sum_univ_def, Cslib.BitString.weight, Finset.card_filter]

/-- Shared gate-evaluation step for any `SymLayerCircuit` whose positive-depth gate `G` simulates
gate `j` of an `Unbounded.extSignature` circuit `C` via child-index map `childGate`. -/
theorem evalGate_extGate_eq_trace (S : SymLayerCircuit)
    (C : Circuit Unbounded.extSignature S.numInputs 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin S.numInputs → Bool) {G : Fin S.numGates} (hpos : 1 ≤ S.gateDepth G) (j : Fin C.size)
    (childGate : Wire S.numInputs C.size → Fin S.numGates)
    (hacc : S.acceptSet G = extOpAcceptSet extraF (C.program.lines j).op)
    (hch : S.children G =
      (List.finRange (C.program.lines j).op.arity).map fun a =>
        childGate ((C.program.lines j).wires a))
    (hih : ∀ a : Fin (C.program.lines j).op.arity,
      S.evalGate x (childGate ((C.program.lines j).wires a)) =
        C.program.trace (Unbounded.extInterpretation g) x ((C.program.lines j).wires a)) :
    S.evalGate x G = C.program.trace (Unbounded.extInterpretation g) x (.gate j) := by
  rw [evalGate_of_depth_pos S x hpos, Program.trace_gateWire, Program.gateFunction_apply,
    ← Program.lines_eval]
  unfold Line.eval
  rw [eval_extInterpretation_eq_decide_mem hg, hacc]
  congr 2
  unfold childWeight
  rw [hch, List.map_map]
  calc
    ((List.finRange (C.program.lines j).op.arity).map
        ((fun h => if S.evalGate x h then (1 : ℕ) else 0) ∘
          fun a => childGate ((C.program.lines j).wires a))).sum
        = ((List.finRange (C.program.lines j).op.arity).map fun a =>
            if Wire.elim x (C.program.eval (Unbounded.extInterpretation g) x)
                ((C.program.lines j).wires a) then (1 : ℕ) else 0).sum := by
          congr 1
          refine List.map_congr_left fun a _ => ?_
          simp only [Function.comp_apply, hih a, Program.trace]
    _ = Cslib.BitString.weight
          (Wire.elim x (C.program.eval (Unbounded.extInterpretation g) x) ∘
            (C.program.lines j).wires) := list_sum_bool_finRange _

/-- Semantic preservation on every wire of depth `≤ C.depth`. -/
theorem evalGate_ofExtCircuit_wire {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) :
    ∀ (d : ℕ) (w : Wire n C.size),
      C.program.wireDepths w ≤ d → C.program.wireDepths w ≤ C.depth →
      (ofExtCircuit C extraF hF).evalGate x (wireToGate w) =
        C.program.trace (Unbounded.extInterpretation g) x w
  | _, .input i, _, _ => by
    have hdg : (ofExtCircuit C extraF hF).gateDepth (wireToGate (.input i)) = 0 := by
      simp [ofExtCircuit, wireToGate, i.isLt]
    have hev : (ofExtCircuit C extraF hF).evalGate x (wireToGate (.input i)) =
        ((ofExtCircuit C extraF hF).leafSpec (wireToGate (.input i))).eval x :=
      evalGate_of_depth_zero (ofExtCircuit C extraF hF) x hdg
    rw [hev]
    simp [ofExtCircuit, wireToGate, i.isLt, LeafSource.eval, Program.trace]
  | 0, .gate j, hd, _ => by
    have hpos := C.program.depths_pos j
    rw [Program.wireDepths_gateWire] at hd
    omega
  | d + 1, .gate j, hd, hle => by
    rw [Program.wireDepths_gateWire] at hd hle
    have hpos := C.program.depths_pos j
    have hkn : ¬ n + j.val < n := by omega
    have hdg :
        (ofExtCircuit C extraF hF).gateDepth (wireToGate (.gate j)) = C.program.depths j := by
      simp [ofExtCircuit, wireToGate, hkn, hle]
    have hacc : (ofExtCircuit C extraF hF).acceptSet (wireToGate (.gate j)) =
        extOpAcceptSet extraF (C.program.lines j).op := by
      simp [ofExtCircuit, wireToGate, hkn]
    have hch : (ofExtCircuit C extraF hF).children (wireToGate (.gate j)) =
        (List.finRange (C.program.lines j).op.arity).map fun a =>
          wireToGate ((C.program.lines j).wires a) := by
      simp only [ofExtCircuit, wireToGate, hkn, ↓reduceDIte]
      exact congrArg
        (fun k : Fin C.size =>
          (List.finRange (C.program.lines k).op.arity).map fun a =>
            wireToGate ((C.program.lines k).wires a))
        (Fin.ext (Nat.add_sub_cancel_left n j.val))
    exact evalGate_extGate_eq_trace (ofExtCircuit C extraF hF) C hg x (by omega) j wireToGate
      hacc hch fun a => by
        have hlt := C.program.wireDepths_lines_lt j a
        exact evalGate_ofExtCircuit_wire C hF hg x d ((C.program.lines j).wires a)
          (by omega) (by omega)

/-- Exact output agreement between `SymLayerCircuit.ofExtCircuit` and `Circuit.eval`. -/
theorem evalGate_ofExtCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) :
    (ofExtCircuit C extraF hF).evalGate x (wireToGate (C.outputs 0)) =
      C.eval (Unbounded.extInterpretation g) x 0 :=
  evalGate_ofExtCircuit_wire C hF hg x C.depth (C.outputs 0)
    (C.outputDepths_le_depth 0) (C.outputDepths_le_depth 0)

end SymLayerCircuit

/-- Functional-correctness and catalytic-tape restoration identity for the abstract executor
`evalTopBitTape` on canonical `Circuit Unbounded.extSignature n 1` (covering `TC`, `AC[q]`, and
`AC` gate interpretations): for `k = minBitWidth S.maxFanIn` and any binary catalytic tape `cat` of
length `≥ flatBitCount C.depth (n + C.size) k`, `evalTopBitTape` computes
`C.eval (Unbounded.extInterpretation g) x 0` and restores `cat` bit-for-bit. Not a `CL` /
catalytic-space, time, or uniformity bound; compilation to a space-bounded machine is tracked in
`#473`. For the semantics-derived iterative stack-machine per-pass step count
(`matPowIterSteps C.depth = 4 ^ (C.depth + 1) - 3`) and stack-height bound (`≤ C.depth + 1`) on
`S`, see `symLayerIterStep_run_level`, `symLayerIterStep_spec`, and `symLayerIterStep_stack_le`. -/
theorem evalTopBitTape_ofExtCircuit {n : ℕ}
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature n 1)
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) (cat : List Bool)
    (hcat : flatBitCount C.depth (n + C.size)
        (minBitWidth (SymLayerCircuit.ofExtCircuit C extraF hF).maxFanIn) ≤ cat.length) :
    let S := SymLayerCircuit.ofExtCircuit C extraF hF
    evalTopBitTape S (minBitWidth S.maxFanIn) x (SymLayerCircuit.wireToGate (C.outputs 0)) cat =
      (C.eval (Cslib.Circuits.Boolean.Unbounded.extInterpretation g) x 0, cat) := by
  intro S
  rw [evalTopBitTape_eq S (one_le_minBitWidth S.maxFanIn) (lt_two_pow_minBitWidth S.maxFanIn)
    x (SymLayerCircuit.wireToGate (C.outputs 0)) cat hcat,
    SymLayerCircuit.evalGate_ofExtCircuit C hF hg x]

end Cslib.Catalytic
