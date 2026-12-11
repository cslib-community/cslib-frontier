/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SmallWeights
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Executable Single-Prime DAG Hofmeister Weight-Reduction Compiler (`THR^d → MAJ^{d+1}`)

This module formalizes an original executable, polynomial-time
(`Turing.MultiTapeTM.ComputableInPolyTime`) single-prime DAG-shared Hofmeister weight-reduction
compiler from binary-encoded depth-`d` integer-weight threshold circuits
(`Circuit IntThreshold.signature n 1`) to unweighted depth-`(d + 1)` threshold circuits
(`Circuit Threshold.signature n 1`) and majority circuits (`Circuit Unbounded.extSignature n 1`):

1. **Faithful binary circuit encodings and basis bridges (`encThresholdOp`, `encThresholdCircuit`,
   `encIntThresholdOp`, `encIntThresholdCircuit`, `extToIntThresholdSigma`,
   `thresholdToMajoritySigma`):**
   Encodes `IntThreshold.Op` with binary signed weights and bias (`encIntBin`, zero unary weight
   promises) and `Threshold.Op` with unary arity and binary cutoff (`encOption (encProd encUnary
   encNat)`), and provides polynomial-time bridges `extToIntThresholdSigma` and
   `thresholdToMajoritySigma` preserving `extMajorityCost`-depth `≤ thresholdCost`-depth.
2. **Single-prime symmetric-truncation Hofmeister bundle (internal primitives):**
   Given an integer threshold gate `(w, bias)` of arity `k` and bit-width `B`, scales by
   `2 (k + 2)`, takes symmetric dyadic truncations `A_j(x)` with step discrepancy
   `|δ_j(x)| = |A_j(x) - 2 A_{j+1}(x)| ≤ k + 1`, and packs `(A_{j+1}(x), δ_j(x))` into the
   single-prime mixed-radix form `M_j(x) = A_j(x) + (2 k + 1) A_{j+1}(x)`. Over a Chebyshev-bounded
   prime pool `P` of size `t` above `(2 k + 5)(k + 1)`, each target `v ∈ [1, k + 1]` forms a single
   contiguous interval inside `(0, p)`, realized by `2 (k + 1)` nonnegative/negative shifted
   threshold gates of quasilinear `ℓ₁`-weight (eliminating the quadratic `t^2` prime-pair blowup).
3. **Adversarial signed-perturbation invariance and DAG layer sharing
   (`signed_perturbation_threshold_iff`, `compileIntThrDepth`, `compileIntThrDepthMajority`):**
   Computes per-layer precisions top-down via `t_{ℓ-1} = max (E + 1) (2 W_ℓ E + 1)` (growing by a
   single quasilinear factor per layer, giving `O(d)` degree in `(n, s, K, B)` instead of `Θ(2^d)`),
   shares each gate's bundle across all consumers, emits dual positive/negative gates above
   layer `0` to avoid internal negations (`thresholdCost`-depth `≤ d + 1`, raw depth `≤ d + 2`),
   and collapses skip-wires from depth `r ≤ ℓ - 2` to exact single threshold gates at depth `r + 1`.
4. **`P`-uniform inclusion and exact `+1`-depth white-box SAT / CAPP transfers
   (`PUniformIntThrDepth_subset_PUniformMajDepth_succ`, `exists_intThrDepthSAT_of_majDepthSuccSAT`,
   `exists_intThrDepthCAPP_of_majDepthSuccCAPP`,
   `exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT`,
   `exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`):**
   Proves `P`-uniform `IntThrDepth d ⊆ P`-uniform `MajDepth (d + 1)`, reduces exact white-box SAT
   and CAPP on depth-`d` binary-encoded integer threshold circuits to depth-`(d + 1)` unweighted
   majority circuits in polynomial time, and transfers constant-depth `IntThreshold`-SAT (via
   `extToIntThresholdSigma`) directly to `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰` via a self-contained
   Williams `TC⁰`-SAT wire-evaluator reduction.

## Scope, originality, and source mapping

* **Original constructions and theorems:** The faithful binary encodings (`encIntThresholdCircuit`,
  `encThresholdCircuit`), the executable single-prime symmetric-truncation mixed-radix DAG-shared
  compiler (`compileIntThrDepth`, `compileIntThrDepthMajority`), the top-down `O(d)`-degree
  layer-precision schedule (`hofDagSizeBound`, `hofDagWireBound`),
  `signed_perturbation_threshold_iff`, the `P`-uniform depth inclusions, and the exact `+1`-depth
  white-box SAT / CAPP transfers are original formalizations and proof constructions in this
  library.
* **Background literature and verified locators:**
  - Non-uniform constant-depth weight elimination (`THR^d ⊆ MAJ^{d+1}`) is due to
    [GoldmannHastadRazborov1992] (*Computational Complexity* 2(4), 1992, pp. 277–300, via
    randomized rounding), and deterministic prime-modulus simulation of exponential integer weights
    is due to [Hofmeister1996] (*COCOON 1996*, LNCS 1090, pp. 136–141). Our compiler is an original
    deterministic single-prime DAG-shared construction inspired by [Hofmeister1996], rather than a
    line-by-line transcription of a specific theorem from either paper.
  - Threshold vs. majority gate basis conventions follow [HMPST1993] (*JCSS* 46(2), 1993,
    Section 2, pp. 129–154), as formalized in `Threshold.lean` and `TC0.lean`.
  - The conditional `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰` transfers
    (`exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT`,
    `exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`) instantiate the algorithmic
    SAT-to-lower-bound framework of [Williams2014] (July 31, 2012 full version: Section 3, Fact 3.1,
    p. 8 and Lemma 3.1, pp. 9–10; Section 5, Lemma 5.1, pp. 18–19 and Theorem 5.2, p. 18) for
    binary-encoded constant-depth `IntThreshold`-SAT.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.encThresholdOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.encThresholdCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.encIntThresholdOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.encIntThresholdCircuit`: faithful circuit encodings.
* `Cslib.Circuits.Boolean.WeightedThreshold.intThresholdMaxBitWidth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.intThresholdMaxFanIn`,
  `Cslib.Circuits.Boolean.WeightedThreshold.intThresholdMaxCollision`: circuit parameter bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.extMajorityCost`,
  `Cslib.Circuits.Boolean.WeightedThreshold.extToIntThresholdSigma`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdToMajoritySigma`: polynomial-time basis
  bridges.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofDagSizeBound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.hofDagWireBound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepthMajority`: executable DAG-shared
  depth-`d` Hofmeister compilers and `O(d)`-degree resource bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.PUniformIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.PUniformMajDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.PUniformExtMajDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuitAcceptProb`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyMajDepthSATDecider`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyIntThrDepthSATDecider`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyConstDepthIntThrSATDecider`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasMajDepthCAPP`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasIntThrDepthCAPP`: uniform classes and white-box
  SAT / CAPP hypotheses.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.signed_perturbation_threshold_iff`: exact signed
  perturbation invariance over `ℤ`.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdDepth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.totalFanIn_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepthMajority`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majorityDepth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepthMajority`:
  correctness, depth, `O(d)`-degree size/wire bounds, and native `MultiTapeTM` polynomial-time
  certificates.
* `Cslib.Circuits.Boolean.WeightedThreshold.PUniformIntThrDepth_subset_PUniformMajDepth_succ`,
  `Cslib.Circuits.Boolean.WeightedThreshold.PUniformIntThrDepth_subset_PUniformExtMajDepth_succ`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_intThrDepthSAT_of_majDepthSuccSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_intThrDepthCAPP_of_majDepthSuccCAPP`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`:
  `P`-uniform inclusions and exact `+1`-depth white-box SAT / CAPP / Williams transfers.

## References

* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*,
  Computational Complexity 2(4), pp. 277–300, 1992][GoldmannHastadRazborov1992]
* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*, COCOON 1996,
  LNCS 1090, pp. 136–141][Hofmeister1996]
* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*, JCSS 46(2), Section 2, pp. 129–154, 1993][HMPST1993]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, July 31, 2012 full version, Section 3
  (Fact 3.1, p. 8; Lemma 3.1, pp. 9–10) and Section 5 (Lemma 5.1, pp. 18–19; Theorem 5.2,
  p. 18)][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Faithful circuit encodings and basis bridges -/

/-- Faithful representation of `Threshold.Op` as `Option (ℕ × ℕ)`: `none` for `.not`, and
`some (m, j)` for `.threshold m j`. -/
private def thresholdOpToOption : Threshold.Op → Option (ℕ × ℕ)
  | .not => none
  | .threshold m j => some (m, j)

/-- `thresholdOpToOption` is injective. -/
private theorem thresholdOpToOption_injective : Function.Injective thresholdOpToOption := by
  rintro (_ | ⟨m₁, j₁⟩) (_ | ⟨m₂, j₂⟩) h
  · rfl
  · simp [thresholdOpToOption] at h
  · simp [thresholdOpToOption] at h
  · simp only [thresholdOpToOption, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- Canonical operation encoding for unweighted `Threshold.Op`: unary arity `m` paired with binary
cutoff `j`, avoiding unary cutoff blowup while keeping `Threshold.Op.arity` polynomial-time in
unary. -/
def encThresholdOp : Threshold.Op ↪ List Bool :=
  (Function.Embedding.mk thresholdOpToOption thresholdOpToOption_injective).trans
    (encOption (encProd encUnary encNat))

@[simp]
theorem encThresholdOp_not :
    encThresholdOp .not = encOption (encProd encUnary encNat) none := by rfl

@[simp]
theorem encThresholdOp_threshold (m j : ℕ) :
    encThresholdOp (.threshold m j) = encOption (encProd encUnary encNat) (some (m, j)) := by rfl

/-- Canonical binary encoding of unweighted `Threshold.signature` circuits. -/
abbrev encThresholdCircuit (m : ℕ) : (Σ n, Circuit Threshold.signature n m) ↪ List Bool :=
  Circuit.encCircuit (σ := Threshold.signature) encThresholdOp m

/-- Binary-weight representation `(List.ofFn op.weight, op.bias)` of `IntThreshold.Op`. -/
private def intThresholdOpToWeightsBias (op : IntThreshold.Op) : List ℤ × ℤ :=
  (List.ofFn op.weight, op.bias)

/-- `intThresholdOpToWeightsBias` is injective. -/
private theorem intThresholdOpToWeightsBias_injective :
    Function.Injective intThresholdOpToWeightsBias := by
  intro op₁ op₂ h
  rcases op₁ with ⟨a₁, w₁, b₁⟩
  rcases op₂ with ⟨a₂, w₂, b₂⟩
  simp only [intThresholdOpToWeightsBias, Prod.mk.injEq] at h
  rcases h with ⟨hw, rfl⟩
  have ha : a₁ = a₂ := by
    have := congrArg List.length hw
    simpa only [List.length_ofFn] using this
  subst ha
  have hwf : w₁ = w₂ := by
    funext i
    have hi := congrArg (fun l : List ℤ => l[i.val]?) hw
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using hi
  subst hwf
  rfl

/-- Canonical binary-weight encoding of `IntThreshold.Op`: weights and bias in binary (`encIntBin`),
with zero unary weight-promise assumptions. -/
def encIntThresholdOp : IntThreshold.Op ↪ List Bool :=
  (Function.Embedding.mk intThresholdOpToWeightsBias intThresholdOpToWeightsBias_injective).trans
    (encProd (encList encIntBin) encIntBin)

@[simp]
theorem encIntThresholdOp_apply (op : IntThreshold.Op) :
    encIntThresholdOp op =
      encProd (encList encIntBin) encIntBin (List.ofFn op.weight, op.bias) := by
  rfl

/-- Canonical binary encoding of integer-weight threshold circuits. -/
abbrev encIntThresholdCircuit (m : ℕ) : (Σ n, Circuit IntThreshold.signature n m) ↪ List Bool :=
  Circuit.encCircuit (σ := IntThreshold.signature) encIntThresholdOp m

private theorem foldl_max_le_of_forall {l : List ℕ} {init M : ℕ} (hi : init ≤ M)
    (hl : ∀ x ∈ l, x ≤ M) : l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hi
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hi (hl a (List.mem_cons_self ..))) fun x hx =>
      hl x (List.mem_cons_of_mem a hx)

private theorem le_foldl_max_of_mem {l : List ℕ} {a init : ℕ} (h : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at h
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hr
    · have hinit : ∀ (xs : List ℕ) (z : ℕ), z ≤ xs.foldl max z := fun xs => by
        induction xs with
        | nil => intro z; exact le_rfl
        | cons y ys ihy => intro z; exact (le_max_left z y).trans (ihy _)
      exact (le_max_right init a).trans (hinit rest (max init a))
    · exact ih hr

/-- Maximum binary bit-width across `op.bias` and all `op.weight i`. -/
private def intThresholdBitWidth (op : IntThreshold.Op) : ℕ :=
  max op.bias.natAbs.size ((List.ofFn fun i => (op.weight i).natAbs.size).foldl max 0)

/-- Maximum gate bit-width across an entire `IntThreshold` circuit. -/
def intThresholdMaxBitWidth {n m : ℕ} (C : Circuit IntThreshold.signature n m) : ℕ :=
  (List.ofFn fun g : Fin C.size => intThresholdBitWidth (C.program.lines g).op).foldl max 0

/-- Every gate bias bit-width is bounded by `intThresholdMaxBitWidth C`. -/
theorem bias_size_le_intThresholdMaxBitWidth {n m : ℕ} (C : Circuit IntThreshold.signature n m)
    (g : Fin C.size) :
    (C.program.lines g).op.bias.natAbs.size ≤ intThresholdMaxBitWidth C := by
  exact (le_max_left _ _).trans <| le_foldl_max_of_mem <|
    List.mem_ofFn.mpr ⟨g, rfl⟩

/-- Every gate weight bit-width is bounded by `intThresholdMaxBitWidth C`. -/
theorem weight_size_le_intThresholdMaxBitWidth {n m : ℕ} (C : Circuit IntThreshold.signature n m)
    (g : Fin C.size) (i : Fin (C.program.lines g).op.arity) :
    ((C.program.lines g).op.weight i).natAbs.size ≤ intThresholdMaxBitWidth C := by
  have h1 : ((C.program.lines g).op.weight i).natAbs.size ≤
      intThresholdBitWidth (C.program.lines g).op := by
    dsimp only [intThresholdBitWidth]
    refine le_trans ?_ (le_max_right _ _)
    exact le_foldl_max_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
  dsimp only [intThresholdMaxBitWidth]
  exact h1.trans (le_foldl_max_of_mem (List.mem_ofFn.mpr ⟨g, rfl⟩))

/-- `intThresholdMaxBitWidth C ≤ B` whenever every gate bias and weight has bit-width `≤ B`. -/
theorem intThresholdMaxBitWidth_le {n m : ℕ} (C : Circuit IntThreshold.signature n m) {B : ℕ}
    (hb : ∀ g : Fin C.size, (C.program.lines g).op.bias.natAbs.size ≤ B)
    (hw : ∀ (g : Fin C.size) (i : Fin (C.program.lines g).op.arity),
      ((C.program.lines g).op.weight i).natAbs.size ≤ B) :
    intThresholdMaxBitWidth C ≤ B := by
  refine foldl_max_le_of_forall (Nat.zero_le B) fun x hx => ?_
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hx
  refine max_le (hb g) (foldl_max_le_of_forall (Nat.zero_le B) fun y hy => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact hw g i

/-- Maximum gate fan-in across an entire `IntThreshold` circuit. -/
@[expose] def intThresholdMaxFanIn {n m : ℕ} (C : Circuit IntThreshold.signature n m) : ℕ :=
  (List.ofFn fun g : Fin C.size => (C.program.lines g).op.arity).foldl max 0

/-- Every gate arity is bounded by `intThresholdMaxFanIn C`. -/
theorem arity_le_intThresholdMaxFanIn {n m : ℕ} (C : Circuit IntThreshold.signature n m)
    (g : Fin C.size) :
    (C.program.lines g).op.arity ≤ intThresholdMaxFanIn C :=
  le_foldl_max_of_mem (List.mem_ofFn.mpr ⟨g, rfl⟩)

/-- `intThresholdMaxFanIn C ≤ K` whenever every gate has arity `≤ K`. -/
theorem intThresholdMaxFanIn_le {n m : ℕ} (C : Circuit IntThreshold.signature n m) {K : ℕ}
    (h : ∀ g : Fin C.size, (C.program.lines g).op.arity ≤ K) :
    intThresholdMaxFanIn C ≤ K := by
  refine foldl_max_le_of_forall (Nat.zero_le K) fun x hx => ?_
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hx
  exact h g

/-- Exact gate-for-gate embedding of `Unbounded.ExtOp` (`majority`) into `IntThreshold.Op`. -/
private def extToIntThresholdOp : Unbounded.ExtOp → IntThreshold.Op
  | .ac .not => ⟨1, fun _ => -1, -1⟩
  | .ac (.and m) => ⟨m, fun _ => 1, (m : ℤ) - 1⟩
  | .ac (.or m) => ⟨m, fun _ => 1, 0⟩
  | .gate m => ⟨m, fun _ => 1, (((m + 1) / 2 : ℕ) : ℤ) - 1⟩

/-- Signature homomorphism from `Unbounded.extSignature` to `IntThreshold.signature`. -/
private def extToIntThreshold : Unbounded.extSignature.Hom IntThreshold.signature :=
  ⟨extToIntThresholdOp, fun op => by rcases op with (_ | _ | _) | _ <;> rfl⟩

/-- `extToIntThreshold` preserves Boolean semantics (`Unbounded.extInterpretation majority`). -/
private instance preserves_extToIntThreshold :
    extToIntThreshold.Preserves
      (Unbounded.extInterpretation majority) IntThreshold.interpretation := by
  refine ⟨fun op x => ?_⟩
  cases op with
  | ac op =>
    cases op with
    | not =>
      change decide ((-1 : ℤ) < ∑ i : Fin 1, (-1 : ℤ) * ((x i).toNat : ℤ)) = !x 0
      simp only [Fin.sum_univ_one]
      cases x 0 <;> decide
    | and m =>
      have hthr : Unbounded.interpretation (.and m) x = Cslib.threshold m m x :=
        (Cslib.threshold_self x).symm
      change decide (((m : ℤ) - 1) < ∑ i : Fin m, (1 : ℤ) * ((x i).toNat : ℤ)) =
        Unbounded.interpretation (.and m) x
      rw [hthr]
      simp only [threshold_apply, one_mul, ← Nat.cast_sum, ← BitString.weight_eq_sum_toNat]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
    | or m =>
      have hthr : Unbounded.interpretation (.or m) x = Cslib.threshold m 1 x :=
        (Cslib.threshold_one_right x).symm
      change decide ((0 : ℤ) < ∑ i : Fin m, (1 : ℤ) * ((x i).toNat : ℤ)) =
        Unbounded.interpretation (.or m) x
      rw [hthr]
      simp only [threshold_apply, one_mul, ← Nat.cast_sum, ← BitString.weight_eq_sum_toNat]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
  | gate m =>
    change decide (((((m + 1) / 2 : ℕ) : ℤ) - 1) < ∑ i : Fin m, (1 : ℤ) * ((x i).toNat : ℤ)) =
      majority m x
    simp only [majority, threshold_apply, one_mul, ← Nat.cast_sum,
      ← BitString.weight_eq_sum_toNat]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

/-- Map a single-output `Unbounded.extSignature` circuit into `IntThreshold.signature`, preserving
exact circuit depth and semantics. -/
def extToIntThresholdCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    Circuit IntThreshold.signature n 1 :=
  C.mapOp extToIntThreshold

/-- `extToIntThresholdCircuit` preserves Boolean evaluation (`Unbounded.extInterpretation majority`
to `IntThreshold.interpretation`). -/
theorem eval_extToIntThresholdCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdCircuit C).eval IntThreshold.interpretation =
      C.eval (Unbounded.extInterpretation majority) := by
  exact funext fun x => Circuit.eval_mapOp (φ := extToIntThreshold)
    (I := Unbounded.extInterpretation majority) (J := IntThreshold.interpretation) C x

/-- `extToIntThresholdCircuit` preserves exact circuit depth. -/
theorem depth_extToIntThresholdCircuit {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdCircuit C).depth = C.depth := by
  exact Circuit.depth_mapOp (φ := extToIntThreshold) C

/-- Map single-output `Unbounded.extSignature` circuits into `IntThreshold.signature`, preserving
exact circuit depth and semantics. -/
@[expose] def extToIntThresholdSigma (c : Σ n, Circuit Unbounded.extSignature n 1) :
    Σ n, Circuit IntThreshold.signature n 1 :=
  ⟨c.fst, extToIntThresholdCircuit c.snd⟩

/-- `extToIntThresholdSigma` preserves input arity `n`. -/
theorem extToIntThresholdSigma_fst (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdSigma c).fst = c.fst := rfl

/-- `extToIntThresholdSigma` preserves Boolean evaluation (`Unbounded.extInterpretation majority`
to `IntThreshold.interpretation`). -/
theorem eval_extToIntThresholdSigma (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdSigma c).snd.eval IntThreshold.interpretation =
      c.snd.eval (Unbounded.extInterpretation majority) :=
  funext fun x => Circuit.eval_mapOp (φ := extToIntThreshold)
    (I := Unbounded.extInterpretation majority) (J := IntThreshold.interpretation) c.snd x

/-- `extToIntThresholdSigma` preserves exact circuit depth. -/
theorem depth_extToIntThresholdSigma (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (extToIntThresholdSigma c).snd.depth = c.snd.depth :=
  Circuit.depth_mapOp (φ := extToIntThreshold) c.snd

private def extCodeToWeightsBias (code : ℕ) : List ℤ × ℤ :=
  if code = 0 then ([-1], -1)
  else if code % 3 = 1 then
    let m := (code - 1) / 3
    (List.replicate m 1, (m : ℤ) - 1)
  else if code % 3 = 2 then
    let m := (code - 2) / 3
    (List.replicate m 1, 0)
  else
    let m := (code - 3) / 3
    (List.replicate m 1, (((m + 1) / 2 : ℕ) : ℤ) - 1)

private theorem extCodeToWeightsBias_toNat (op : Unbounded.ExtOp) :
    extCodeToWeightsBias op.toNat = intThresholdOpToWeightsBias (extToIntThresholdOp op) := by
  rcases op with (_ | m | m) | m
  · simp [Unbounded.ExtOp.toNat, extCodeToWeightsBias, intThresholdOpToWeightsBias,
      extToIntThresholdOp]
  · simp only [Unbounded.ExtOp.toNat, extCodeToWeightsBias,
      show 3 * m + 1 ≠ 0 by omega, show (3 * m + 1) % 3 = 1 by omega,
      show (3 * m + 1 - 1) / 3 = m by omega, ↓reduceIte,
      intThresholdOpToWeightsBias, extToIntThresholdOp, List.ofFn_const]
  · simp only [Unbounded.ExtOp.toNat, extCodeToWeightsBias,
      show 3 * m + 2 ≠ 0 by omega, show (3 * m + 2) % 3 = 2 by omega,
      show (3 * m + 2 - 2) / 3 = m by omega, ↓reduceIte,
      intThresholdOpToWeightsBias, extToIntThresholdOp, List.ofFn_const]; rfl
  · simp only [Unbounded.ExtOp.toNat, extCodeToWeightsBias,
      show 3 * m + 3 ≠ 0 by omega, show (3 * m + 3) % 3 ≠ 1 by omega,
      show (3 * m + 3) % 3 ≠ 2 by omega, show (3 * m + 3 - 3) / 3 = m by omega, ↓reduceIte,
      intThresholdOpToWeightsBias, extToIntThresholdOp, List.ofFn_const]

private theorem computableInPolyTime_extToIntThresholdOp :
    ComputableInPolyTime extToIntThresholdOp Unbounded.encExtOp encIntThresholdOp := by
  open ComputableInPolyTime in
  have hcode : ComputableInPolyTime extCodeToWeightsBias encUnary
      (encProd (encList encIntBin) encIntBin) := by
    have hones : ComputableInPolyTime (fun m : ℕ => List.replicate m (1 : ℤ))
        encUnary (encList encIntBin) :=
      replicate id' (const 1)
    have hb1 : ComputableInPolyTime (fun code : ℕ => ((((code - 1) / 3 : ℕ) : ℤ) - 1))
        encUnary encIntBin :=
      intBin_sub' (intBin_natCast_unary.comp (by fun_prop)) (const 1)
    have hb3 : ComputableInPolyTime
        (fun code : ℕ => (((((code - 3) / 3 + 1) / 2 : ℕ) : ℤ) - 1))
        encUnary encIntBin :=
      intBin_sub' (intBin_natCast_unary.comp (by fun_prop)) (const 1)
    have hbranch1 :=
      (hones.comp (show ComputableInPolyTime (fun code : ℕ => (code - 1) / 3)
        encUnary encUnary by fun_prop)).prod hb1
    have hbranch2 :=
      (hones.comp (show ComputableInPolyTime (fun code : ℕ => (code - 2) / 3)
        encUnary encUnary by fun_prop)).prod (const (encOut := encIntBin) (0 : ℤ))
    have hbranch3 :=
      (hones.comp (show ComputableInPolyTime (fun code : ℕ => (code - 3) / 3)
        encUnary encUnary by fun_prop)).prod hb3
    have h0 : ComputableInPolyTime (fun code : ℕ => decide (code = 0)) encUnary encBool := by
      fun_prop
    have hm1 : ComputableInPolyTime (fun code : ℕ => decide (code % 3 = 1)) encUnary encBool := by
      fun_prop
    have hm2 : ComputableInPolyTime (fun code : ℕ => decide (code % 3 = 2)) encUnary encBool := by
      fun_prop
    exact (h0.ite' (const ([-1], -1)) (hm1.ite' hbranch1 (hm2.ite' hbranch2 hbranch3))).of_enc_eq
      fun code => congrArg (encProd (encList encIntBin) encIntBin) (by
        simp only [extCodeToWeightsBias, decide_eq_true_eq, Function.comp_apply])
  exact (hcode.comp Unbounded.computableInPolyTime_extOp_toNat).of_enc_eq fun op => by
    simp only [Function.comp_apply, encIntThresholdOp, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, extCodeToWeightsBias_toNat]

/-- `extToIntThresholdSigma` is polynomial-time on `Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_extToIntThresholdSigma :
    ComputableInPolyTime extToIntThresholdSigma
      (Unbounded.encExtCircuit 1) (encIntThresholdCircuit 1) := by
  open ComputableInPolyTime in
  have hac := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  have hmapGate : ComputableInPolyTime
      (fun g : Unbounded.ExtOp × List ℕ => (extToIntThresholdOp g.1, g.2))
      (Circuit.encGate Unbounded.encExtOp) (Circuit.encGate encIntThresholdOp) :=
    (computableInPolyTime_extToIntThresholdOp.comp (fst _ _)).prod (snd _ _)
  have hcode : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        (c.fst, (c.snd.code.1.map fun g => (extToIntThresholdOp g.1, g.2), c.snd.code.2)))
      (Unbounded.encExtCircuit 1)
      (encProd encUnary (Circuit.encCode encIntThresholdOp)) :=
    hac.fst'.prod (((map hmapGate).comp hac.snd'.fst').prod hac.snd'.snd')
  exact hcode.of_enc_eq fun c => by
    rw [encIntThresholdCircuit, Circuit.encCircuit_apply]
    simp only [extToIntThresholdSigma, extToIntThresholdCircuit, Circuit.code_mapOp,
      extToIntThreshold]
    rfl

/-- Weighted depth cost for simulation by a circuit family under an arbitrary cost function. -/
private theorem wireDepthsWith_simulateRenaming_le {σ τ : Signature} {n g : ℕ}
    (cost₂ : τ.Op → ℕ) (p : Program σ n g) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (w : Wire n g) :
    (p.simulateProgram impl).wireDepthsWith cost₂ (p.simulateRenaming impl w) ≤
      p.wireDepthsWith (fun op => (impl op).depthWith cost₂) w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact le_rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    dsimp only [Program.simulateProgram, Program.simulateRenaming, Program.simulate,
      Program.cost_gate] at ih ⊢
    set cost₁ : σ.Op → ℕ := fun op => (impl op).depthWith cost₂
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last]
      rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
      have hc := line.cost_le_depthWith cost₁ (q.wireDepthsWith cost₁)
      have hD (a : Fin (σ.Arity line.op)) :
          (q.simulate impl).1.wireDepthsWith cost₂ (((q.simulate impl).2 ∘ line.wires) a) ≤
            line.depthWith cost₁ (q.wireDepthsWith cost₁) - (impl line.op).depthWith cost₂ := by
        have h1 := ih (line.wires a)
        have h2 := line.wireDepth_add_le_depthWith cost₁ (q.wireDepthsWith cost₁) a
        dsimp only [Function.comp_apply, cost₁] at *
        omega
      have h := Program.wireDepthsWith_append_appendedWire_le (q.simulate impl).1
        ((q.simulate impl).2 ∘ line.wires) cost₂ hD (impl line.op).program
        ((impl line.op).outputs 0)
      have ho := (impl line.op).wireDepthsWith_outputs_le_depthWith cost₂ 0
      dsimp only [cost₁] at hc ho h ⊢
      omega
    · rw [Wire.Renaming.skipLast_castSucc, Program.wireDepthsWith_gate_castSucc]
      have hold := (Program.wireDepthsWith_append_castAdd (q.simulate impl).1
        ((q.simulate impl).2 ∘ line.wires) cost₂ (impl line.op).program
        ((q.simulate impl).2 w)).trans_le (ih w)
      cases w <;> exact hold

/-- Weighted-depth simulation bound: simulating each gate `op` by `impl op` yields `cost₂`-depth
at most the original depth under `fun op => (impl op).depthWith cost₂`. -/
private theorem depthWith_simulate_le {σ τ : Signature} {n m : ℕ}
    (cost₂ : τ.Op → ℕ) (c : Circuit σ n m) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (c.simulate impl).depthWith cost₂ ≤ c.depthWith (fun op => (impl op).depthWith cost₂) :=
  (Circuit.depthWith_le_iff cost₂ _).2 fun j =>
    (wireDepthsWith_simulateRenaming_le cost₂ c.program impl (c.outputs j)).trans
      (c.wireDepthsWith_outputs_le_depthWith _ j)

/-- Majority-gate depth cost over `Unbounded.extSignature`: negations and nullary constants
(`true = .ac (.and 0)`, `false = .ac (.or 0)`) are free (`0`), while majority gates and
non-nullary conjunctions/disjunctions cost `1`. -/
@[expose] def extMajorityCost : Unbounded.ExtOp → ℕ
  | .ac .not => 0
  | .ac (.and 0) => 0
  | .ac (.or 0) => 0
  | .ac (.and (_ + 1)) => 1
  | .ac (.or (_ + 1)) => 1
  | .gate _ => 1

private theorem depthWith_constCircuit_zero (m : ℕ) (b : Bool) :
    (Unbounded.constCircuit (n := m) Unbounded.toExt b).depthWith extMajorityCost ≤ 0 := by
  cases b <;>
  · unfold Unbounded.constCircuit
    refine (Circuit.depthWith_le_mul_depth (b := 0) _ fun k => ?_).trans_eq (Nat.zero_mul _)
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0
    rfl

/-- Lowering an unweighted `Threshold.Op` via `Threshold.majorityCircuit` preserves
`extMajorityCost`-depth `≤ Threshold.thresholdCost`. -/
private theorem depthWith_majorityCircuit_le (op : Threshold.Op) :
    (Threshold.majorityCircuit op).depthWith extMajorityCost ≤ Threshold.thresholdCost op := by
  cases op with
  | not =>
    simp only [Threshold.majorityCircuit, Circuit.depthWith_oneGate, extMajorityCost,
      Threshold.thresholdCost_not, le_refl]
  | threshold m j =>
    have hct := depthWith_constCircuit_zero m true
    have hcf := depthWith_constCircuit_zero m false
    circuit_bound [Threshold.majorityCircuit, thresholdCircuitOfMajority, padCircuit,
      extMajorityCost, Threshold.thresholdCost_threshold]

/-- Lower single-output `Threshold.signature` circuits to `Unbounded.extSignature` via
`Threshold.majorityCircuit`. -/
@[expose] def thresholdToMajoritySigma (c : Σ n, Circuit Threshold.signature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨c.fst, c.snd.simulate Threshold.majorityCircuit⟩

/-- `thresholdToMajoritySigma` preserves Boolean evaluation. -/
theorem eval_thresholdToMajoritySigma (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.eval (Unbounded.extInterpretation majority) =
      c.snd.eval Threshold.interpretation :=
  c.snd.eval_simulate Threshold.majorityCircuit Threshold.computes_majorityCircuit

/-- `thresholdToMajoritySigma` preserves `extMajorityCost`-depth `≤ thresholdCost`-depth. -/
theorem majorityDepth_thresholdToMajoritySigma_le (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.depthWith extMajorityCost ≤
      c.snd.depthWith Threshold.thresholdCost := by
  have h1 := depthWith_simulate_le extMajorityCost c.snd Threshold.majorityCircuit
  have h2 := c.snd.depthWith_mono depthWith_majorityCircuit_le
  exact h1.trans h2

/-- `thresholdToMajoritySigma` at most doubles raw circuit depth. -/
theorem depth_thresholdToMajoritySigma_le (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.depth ≤ 2 * c.snd.depth :=
  (c.snd.depth_simulate_le Threshold.majorityCircuit).trans
    (c.snd.depthWith_le_mul_depth fun _ => Threshold.depth_majorityCircuit_le _)

private def majBlockSize : Threshold.Op → ℕ
  | .not => 1
  | .threshold _ _ => 3

private theorem size_majorityCircuit_eq (op : Threshold.Op) :
    (Threshold.majorityCircuit op).size = majBlockSize op := by
  cases op <;> simp [Threshold.majorityCircuit, majBlockSize, size_thresholdCircuitOfMajority]

private theorem output_majorityCircuit_toNat (op : Threshold.Op) :
    ((Threshold.majorityCircuit op).outputs 0).toNat =
      Threshold.signature.Arity op + majBlockSize op - 1 := by
  cases op with
  | not => rfl
  | threshold m j =>
    unfold Threshold.majorityCircuit thresholdCircuitOfMajority majBlockSize
    simp only [Threshold.signature, Threshold.Op.arity, Circuit.comp, Circuit.oneGate,
      Function.comp_apply, Program.appendedWire_toNat, Wire.toNat_gate, Fin.val_zero,
      Program.appendWireCode, size_padCircuit]
    have hlt : ¬ m + (m + 2) < m + (m + 2) := Nat.lt_irrefl _
    simp only [hlt, ↓reduceDIte, Nat.sub_self, add_zero]
    omega

private theorem code_majorityCircuit_not :
    (Threshold.majorityCircuit .not).program.code = [(.ac .not, [0])] := rfl

private theorem code_majorityCircuit_threshold (m j : ℕ) :
    (Threshold.majorityCircuit (.threshold m j)).program.code =
      [(.ac (.and 0), []),
       (.ac (.or 0), []),
       (.gate (m + (m + 2)),
         List.range m ++
           (List.range (m + 2)).map fun r => if r < m + 1 - min j (m + 1) then m else m + 1)] := by
  have hc1 : (Unbounded.constCircuit (n := m) Unbounded.toExt true).code =
      ([(.ac (.and 0), [])], [m]) := by
    rw [Unbounded.constCircuit, Circuit.code_mapOp]
    rfl
  have hc2 : (Unbounded.constCircuit (n := m) Unbounded.toExt false).code =
      ([(.ac (.or 0), [])], [m]) := by
    rw [Unbounded.constCircuit, Circuit.code_mapOp]
    rfl
  have hpad_code :
      (padCircuit Unbounded.toExt m (m + 1 - min j (m + 1))).code =
        ([(.ac (.and 0), []), (.ac (.or 0), [])],
          List.range m ++
            (List.range (m + 2)).map fun r => if r < m + 1 - min j (m + 1) then m else m + 1) := by
    unfold padCircuit
    rw [Circuit.code_append, Circuit.code_comp, Circuit.code_append, hc1, hc2]
    have hId : (Circuit.id Unbounded.extSignature m).code = ([], List.range m) :=
      Circuit.code_wiring_id
    have hSel :
        (Circuit.wiring Unbounded.extSignature
          fun r : Fin (m + 2) => if r.val < m + 1 - min j (m + 1) then (0 : Fin 2) else 1).code =
        ([], (List.range (m + 2)).map fun r => if r < m + 1 - min j (m + 1) then 0 else 1) :=
      Circuit.code_wiring_eq_map fun r => by split_ifs <;> rfl
    rw [hId, hSel]
    simp only [Circuit.appendCode, Circuit.compCode, Circuit.shiftCodeWire,
      List.length_nil, List.length_cons, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.append_nil, List.map_map]
    have hnot : ¬ m < m := Nat.lt_irrefl m
    simp only [hnot, ↓reduceIte]
    refine Prod.ext rfl (congrArg (List.range m ++ ·) (List.map_congr_left fun r _ => ?_))
    simp only [Function.comp_apply]
    by_cases hlt : r < m + 1 - min j (m + 1)
    · simp only [hlt, ↓reduceIte, Circuit.compCodeWire, Circuit.shiftCodeWire, List.length_cons,
        List.length_nil, Nat.zero_lt_succ, List.getD_cons_zero, hnot, add_zero]
    · simp only [hlt, ↓reduceIte, Circuit.compCodeWire, Circuit.shiftCodeWire, List.length_cons,
        List.length_nil, show 1 < 2 by decide, List.getD_cons_succ, List.getD_cons_zero,
        show ¬ m + 1 < m by omega, add_zero]
  have hM : (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (m + (m + 2))) id).code =
      ([(.gate (m + (m + 2)), List.range (m + (m + 2)))], [m + (m + 2)]) := by
    refine Prod.ext ?_ (by simp [Circuit.code_oneGate])
    simp only [Circuit.code_oneGate, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact List.ext_getElem (by rw [List.length_ofFn, List.length_range]) fun i h₁ h₂ => by
      rw [List.getElem_ofFn, List.getElem_range]; rfl
  have hcomp :
      (Threshold.majorityCircuit (.threshold m j)).code =
        Circuit.compCode m
          (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (m + (m + 2))) id).code
          (padCircuit Unbounded.toExt m (m + 1 - min j (m + 1))).code :=
    Circuit.code_comp _ _
  have hfst := congrArg Prod.fst hcomp
  rw [hpad_code, hM] at hfst
  dsimp only [Circuit.compCode] at hfst
  change (Threshold.majorityCircuit (.threshold m j)).code.1 = _
  rw [hfst]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    Prod.mk.injEq, true_and, and_true]
  have hlen :
      (List.range m ++ (List.range (m + 2)).map fun r =>
        if r < m + 1 - min j (m + 1) then m else m + 1).length = m + (m + 2) := by
    simp
  refine List.ext_getElem
    (by simp only [List.length_map, List.length_range, List.length_append])
    fun i hi₁ hi₂ => ?_
  have hi : i < m + (m + 2) := by simpa [List.length_map, List.length_range] using hi₁
  rw [List.getElem_map, List.getElem_range]
  dsimp only [Circuit.compCodeWire]
  rw [hlen, ite_eq_left_iff.mpr (fun h => absurd hi h), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < _), Option.getD_some]

private def thrMajBlockCode (reloc : List ℕ) (base : ℕ) (g : Threshold.Op × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) :=
  match g.fst with
  | .not => [(.ac .not, [reloc.getD (g.snd.getD 0 0) 0])]
  | .threshold m j =>
    let a := m + 1 - min j (m + 1)
    [(.ac (.and 0), []),
     (.ac (.or 0), []),
     (.gate (m + (m + 2)),
       g.snd.map (fun w => reloc.getD w 0) ++
         (List.range (m + 2)).map fun r => if r < a then base else base + 1)]

private def thrMajRelocTable (n : ℕ) (gates : List (Threshold.Op × List ℕ)) : List ℕ :=
  let sizes := gates.map fun g => majBlockSize g.fst
  let bases := (sizes.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], n)).1
  List.range n ++ (bases.zip sizes).map fun p => p.1 + p.2 - 1

private def thrMajCompileCode (n : ℕ) (gates : List (Threshold.Op × List ℕ)) (outs : List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let sizes := gates.map fun g => majBlockSize g.fst
  let bases := (sizes.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], n)).1
  let reloc := List.range n ++ (bases.zip sizes).map fun p => p.1 + p.2 - 1
  ((gates.zip bases).flatMap fun p => thrMajBlockCode reloc p.2 p.1,
    outs.map fun w => reloc.getD w 0)

private theorem foldl_prefixBases_spec (sizes : List ℕ) (start : ℕ) :
    let res := sizes.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start)
    res.1.length = sizes.length ∧
      res.2 = start + sizes.sum ∧
      ∀ i < sizes.length, res.1.getD i 0 = start + (sizes.take i).sum := by
  suffices ∀ (acc : List ℕ) (cur : ℕ),
      let res := sizes.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) (acc, cur)
      res.1.length = acc.length + sizes.length ∧
        res.2 = cur + sizes.sum ∧
        (∀ i < acc.length, res.1.getD i 0 = acc.getD i 0) ∧
        (∀ i < sizes.length, res.1.getD (acc.length + i) 0 = cur + (sizes.take i).sum) by
    obtain ⟨h1, h2, _, h4⟩ := this [] start
    exact ⟨by simpa using h1, h2, fun i hi => by simpa using h4 i hi⟩
  induction sizes with
  | nil =>
    intro acc cur
    exact ⟨by simp, by simp, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons sz rest ih =>
    intro acc cur
    obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [cur]) (cur + sz)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.foldl_cons] at h1 ⊢
      rw [h1, List.length_append, List.length_singleton, List.length_cons]
      omega
    · simp only [List.foldl_cons, List.sum_cons] at h2 ⊢
      omega
    · intro i hi
      have h3i := h3 i (by simp only [List.length_append, List.length_singleton]; omega)
      simp only [List.foldl_cons]
      rw [h3i, List.getD_append _ _ _ _ hi]
    · intro i hi
      simp only [List.foldl_cons]
      cases i with
      | zero =>
        have h3i := h3 acc.length (by simp)
        simp only [List.take_zero, List.sum_nil, add_zero]
        rw [h3i, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero]
      | succ j =>
        have hj : j < rest.length := by simpa using hi
        have h4j := h4 j hj
        have hidx : (acc ++ [cur]).length + j = acc.length + (j + 1) := by simp; omega
        simp only [List.take_succ_cons, List.sum_cons]
        rw [← hidx, h4j]
        omega

private theorem program_code_simulate_majority {n g : ℕ} (p : Program Threshold.signature n g) :
    let sizes := p.code.map fun row => majBlockSize row.fst
    let bases := (sizes.foldl (fun (q : List ℕ × ℕ) sz => (q.1 ++ [q.2], q.2 + sz)) ([], n)).1
    let reloc := List.range n ++ (bases.zip sizes).map fun q => q.1 + q.2 - 1
    (p.simulateProgram Threshold.majorityCircuit).code =
      (p.code.zip bases).flatMap (fun q => thrMajBlockCode reloc q.2 q.1) ∧
    ∀ w : Wire n g,
      (p.simulateRenaming Threshold.majorityCircuit w).toNat = reloc.getD w.toNat 0 := by
  induction p with
  | empty =>
    refine ⟨rfl, fun w => ?_⟩
    cases w with
    | input i =>
      simp [Program.simulateRenaming, Program.simulate, Wire.toNat_input,
        List.getD_eq_getElem?_getD, i.isLt]
    | gate j => exact j.elim0
  | @gate g q line ih =>
    let step : List ℕ × ℕ → ℕ → List ℕ × ℕ := fun r sz => (r.1 ++ [r.2], r.2 + sz)
    set sizesQ := q.code.map fun row => majBlockSize row.fst
    set basesQ := (sizesQ.foldl step ([], n)).1
    set relocQ := List.range n ++ (basesQ.zip sizesQ).map fun r => r.1 + r.2 - 1
    set sizes := (q.gate line).code.map fun row => majBlockSize row.fst
    set bases := (sizes.foldl step ([], n)).1
    set reloc := List.range n ++ (bases.zip sizes).map fun r => r.1 + r.2 - 1
    have hsizes_eq : sizes = sizesQ ++ [majBlockSize line.op] := by
      simp [sizes, sizesQ, Program.code_gate]
    obtain ⟨hbQ_len, hbQ_sum, _⟩ := foldl_prefixBases_spec sizesQ n
    have hbases_eq : bases = basesQ ++ [n + sizesQ.sum] := by
      change (sizes.foldl step ([], n)).1 = basesQ ++ [n + sizesQ.sum]
      rw [hsizes_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact congrArg (fun k => basesQ ++ [k]) hbQ_sum
    have hreloc_eq : reloc = relocQ ++ [n + sizesQ.sum + majBlockSize line.op - 1] := by
      have h1 : bases.zip sizes =
          basesQ.zip sizesQ ++ [(n + sizesQ.sum, majBlockSize line.op)] := by
        rw [hbases_eq, hsizes_eq, List.zip_append hbQ_len, List.zip_cons_cons, List.zip_nil_right]
      simp only [reloc, relocQ, h1, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    have hcostQ : q.cost (fun op => (Threshold.majorityCircuit op).size) = sizesQ.sum := by
      rw [Program.cost_eq_sum]
      simp only [sizesQ, Program.code_eq_ofFn_lines, List.map_ofFn, Function.comp_def,
        Line.code_fst, List.sum_ofFn]
      exact Finset.sum_congr rfl fun i _ => size_majorityCircuit_eq _
    have hrelocQ_len : relocQ.length = n + g := by
      dsimp only [relocQ]
      rw [List.length_append, List.length_range, List.length_map, List.length_zip, hbQ_len,
        min_self]
      simp [sizesQ, q.length_code]
    have hreloc_prefix : ∀ i < n + g, reloc.getD i 0 = relocQ.getD i 0 := fun i hi => by
      rw [hreloc_eq, List.getD_append _ _ _ _ (by omega)]
    have hblock_congr :
        (q.code.zip basesQ).flatMap (fun r => thrMajBlockCode reloc r.2 r.1) =
          (q.code.zip basesQ).flatMap (fun r => thrMajBlockCode relocQ r.2 r.1) := by
      have hwf : Program.IsCodeFrom Threshold.signature n 0 q.code :=
        Program.isSome_ofCode_iff.mp (by rw [Program.ofCode_code]; rfl)
      refine List.flatMap_congr fun ⟨row, base⟩ hmem => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.of_mem_zip hmem).1
      have hj_lt : ∀ w ∈ q.code[j].2, w < n + g := fun w hw => by
        have := (hwf.getElem j hj).2 w hw
        have := q.length_code
        omega
      cases hop : q.code[j].1 with
      | not =>
        have h1 : q.code[j].2.length = 1 := by simpa [hop] using (hwf.getElem j hj).1
        have h0 : 0 < q.code[j].2.length := by omega
        simp only [thrMajBlockCode, hop]
        rw [show q.code[j].2.getD 0 0 = q.code[j].2[0] by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some],
          hreloc_prefix _ (hj_lt _ (List.getElem_mem h0))]
      | threshold m cutoff =>
        simp only [thrMajBlockCode, hop]
        rw [List.map_congr_left fun w hw => hreloc_prefix w (hj_lt w hw)]
    have hline_code :
        ((Threshold.majorityCircuit line.op).program.code.map fun row =>
          (row.1, row.2.map (Program.appendWireCode n (Threshold.signature.Arity line.op)
            (q.cost fun op => (Threshold.majorityCircuit op).size)
            (q.simulateRenaming Threshold.majorityCircuit ∘ line.wires)))) =
          thrMajBlockCode reloc (n + sizesQ.sum) line.code := by
      have happ_lt (a : Fin (Threshold.signature.Arity line.op)) :
          Program.appendWireCode n (Threshold.signature.Arity line.op)
            (q.cost fun op => (Threshold.majorityCircuit op).size)
            (q.simulateRenaming Threshold.majorityCircuit ∘ line.wires) a.val =
            reloc.getD (line.code.2.getD a.val 0) 0 := by
        simp only [Program.appendWireCode, a.isLt, ↓reduceDIte, Function.comp_apply, ih.2]
        rw [Line.code, List.getD_ofFn (fun a => (line.wires a).toNat) a 0]
        exact (hreloc_prefix _ (Wire.toNat_lt (line.wires a))).symm
      rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        simpa [code_majorityCircuit_not, thrMajBlockCode, Line.code_fst] using happ_lt 0
      | threshold m cutoff =>
        rw [code_majorityCircuit_threshold]
        simp only [thrMajBlockCode, Line.code_fst, List.map_cons, List.map_nil,
          List.cons.injEq, Prod.mk.injEq, true_and, and_true, List.map_append, List.map_map]
        refine congrArg₂ List.append ?_ ?_
        · have hlen2 : (Line.mk (σ := Threshold.signature) (Threshold.Op.threshold m cutoff)
              wires).code.2.length = m := Line.length_code_snd _
          refine List.ext_getElem (by simp [hlen2]) fun i hi₁ _ => ?_
          have hi : i < m := by simpa using hi₁
          simp only [List.getElem_map, List.getElem_range]
          rw [happ_lt ⟨i, hi⟩]
          congr 1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < _),
            Option.getD_some]
        · refine List.map_congr_left fun r _ => ?_
          simp only [Function.comp_apply, Program.appendWireCode, Threshold.signature,
            Threshold.Op.arity, hcostQ]
          split_ifs <;> omega
    refine ⟨?_, fun w => ?_⟩
    · change ((q.simulateProgram Threshold.majorityCircuit).append
        (q.simulateRenaming Threshold.majorityCircuit ∘ line.wires)
        (Threshold.majorityCircuit line.op).program).code =
        ((q.gate line).code.zip bases).flatMap (fun r => thrMajBlockCode reloc r.2 r.1)
      rw [Program.code_append, ih.1, Program.code_gate, hbases_eq,
        List.zip_append (by rw [Program.length_code, hbQ_len, List.length_map,
          Program.length_code]), List.zip_cons_cons, List.zip_nil_right, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hblock_congr, hline_code]
    · change ((q.gate line).simulateRenaming Threshold.majorityCircuit w).toNat =
        reloc.getD w.toNat 0
      refine Wire.lastCases ?_ (fun w' => ?_) w
      · dsimp only [Program.simulateRenaming, Program.simulate, Program.cost_gate]
        simp only [Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last,
          Program.appendedWire_toNat, output_majorityCircuit_toNat, Wire.toNat_gate, Fin.val_last,
          Program.appendWireCode, hcostQ]
        have hnot : ¬ Threshold.signature.Arity line.op + majBlockSize line.op - 1 <
            Threshold.signature.Arity line.op := by
          cases line.op <;> simp [majBlockSize]
        simp only [hnot, ↓reduceDIte]
        rw [hreloc_eq, List.getD_append_right _ _ _ _ (by omega), hrelocQ_len, Nat.sub_self,
          List.getD_cons_zero]
        cases line.op <;> simp [majBlockSize]
      · dsimp only [Program.simulateRenaming, Program.simulate, Program.cost_gate]
        rw [Wire.Renaming.skipLast_castSucc, Wire.toNat_castSucc]
        have hrw : (Wire.Renaming.mk fun j => Wire.castAdd (Threshold.majorityCircuit line.op).size
            ((q.simulate Threshold.majorityCircuit).2.gates j)) w' =
            Wire.castAdd (Threshold.majorityCircuit line.op).size
              ((q.simulate Threshold.majorityCircuit).2 w') := by
          cases w' <;> rfl
        rw [hrw, Wire.toNat_castAdd, ih.2 w', hreloc_prefix _ (Wire.toNat_lt w')]

private theorem code_thresholdToMajoritySigma (c : Σ n, Circuit Threshold.signature n 1) :
    (thresholdToMajoritySigma c).snd.code = thrMajCompileCode c.fst c.snd.code.1 c.snd.code.2 := by
  have hp := program_code_simulate_majority c.snd.program
  refine Prod.ext hp.1 ?_
  simp only [thresholdToMajoritySigma, Circuit.code, Circuit.simulate, thrMajCompileCode,
    List.map_ofFn, Function.comp_def, hp.2]

private theorem length_encPair_foldl_prefixBases_le (L : List ℕ) (start maxLen maxVal : ℕ)
    (hLlen : L.length ≤ maxLen) (hval : start + L.sum ≤ maxVal) :
    (encProd (encList encUnary) encUnary
      (L.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start))).length ≤
      2 * (maxLen * (2 * maxVal + 1)) + 1 + maxVal := by
  obtain ⟨h1, h2, h3⟩ := foldl_prefixBases_spec L start
  rw [length_encProd]
  have hlistLe : (encList encUnary (L.foldl (fun (p : List ℕ × ℕ) sz =>
      (p.1 ++ [p.2], p.2 + sz)) ([], start)).1).length ≤ maxLen * (2 * maxVal + 1) := by
    refine (length_encList_le encUnary _ (b := maxVal) fun v hv => ?_).trans ?_
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hj' : j < L.length := by omega
      have hget :
          (L.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start)).1[j] =
          (L.foldl (fun (p : List ℕ × ℕ) sz =>
            (p.1 ++ [p.2], p.2 + sz)) ([], start)).1.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hget, h3 j hj']
      simp only [encUnary_apply, List.length_replicate]
      have htake : (L.take j).sum ≤ L.sum :=
        List.Sublist.sum_le_sum (List.take_sublist j L) (fun _ _ => Nat.zero_le _)
      omega
    · rw [h1]; exact Nat.mul_le_mul_right _ hLlen
  enc_len [h2]

private theorem cpt_prefixBases_step :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => (p.1.1 ++ [p.1.2], p.1.2 + p.2))
      (encProd (encProd (encList encUnary) encUnary) encUnary)
      (encProd (encList encUnary) encUnary) := by
  polytime

/-- `thresholdToMajoritySigma` is polynomial-time from `encThresholdCircuit 1` to
`Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_thresholdToMajoritySigma :
    ComputableInPolyTime thresholdToMajoritySigma
      (encThresholdCircuit 1) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  have hac := Circuit.computableInPolyTime_arity_code (σ := Threshold.signature) encThresholdOp 1
  have hn := hac.fst'
  have hgates := hac.snd'.fst'
  have houts := hac.snd'.snd'
  have hopOpt : ComputableInPolyTime thresholdOpToOption encThresholdOp
      (encOption (encProd encUnary encNat)) :=
    ComputableInPolyTime.of_enc_eq (f := id) id' fun _ => rfl
  have hblockSzOp : ComputableInPolyTime majBlockSize encThresholdOp encUnary :=
    (optionElimWithInput (encC := encUnary) (body := fun (_ : Threshold.Op) (_ : ℕ × ℕ) => (3 : ℕ))
      hopOpt (const 1) (const 3)).of_enc_eq fun op => by cases op <;> rfl
  have hsizes := (map (hblockSzOp.comp (fst _ _))).comp hgates
  have hnPoly := hn.polyBounded
  have hsPoly := ((length (enc := Circuit.encGate encThresholdOp)).comp hgates).polyBounded
  have hbasesPair : ComputableInPolyTime
      (fun c : Σ n, Circuit Threshold.signature n 1 =>
        (c.snd.code.1.map fun g => majBlockSize g.fst).foldl
          (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], c.fst))
      (encThresholdCircuit 1) (encProd (encList encUnary) encUnary) := by
    refine foldl' hsizes ((const ([] : List ℕ)).prod hn) cpt_prefixBases_step
      (B := fun c => 2 * (c.snd.code.1.length * (2 * (c.fst + 3 * c.snd.code.1.length) + 1)) + 1 +
        (c.fst + 3 * c.snd.code.1.length))
      (by growth_poly [hnPoly, hsPoly]) fun c i _ => ?_
    set L := (c.snd.code.1.map fun g => majBlockSize g.fst).take i
    have hLlen : L.length ≤ c.snd.code.1.length := by
      simp only [L, List.length_take, List.length_map]
      exact Nat.min_le_right _ _
    have hLsum : L.sum ≤ 3 * c.snd.code.1.length := by
      calc L.sum = (L.map id).sum := by rw [List.map_id]
        _ ≤ (L.map fun _ => 3).sum := List.sum_le_sum fun x hx => by
            obtain ⟨g, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
            cases g.1 <;> simp [majBlockSize]
        _ = 3 * L.length := by simp [List.map_const', mul_comm]
        _ ≤ 3 * c.snd.code.1.length := Nat.mul_le_mul_left 3 hLlen
    exact length_encPair_foldl_prefixBases_le L c.fst c.snd.code.1.length
      (c.fst + 3 * c.snd.code.1.length) hLlen (by omega)
  have hbases := hbasesPair.fst'
  have hreloc : ComputableInPolyTime
      (fun c : Σ n, Circuit Threshold.signature n 1 => thrMajRelocTable c.fst c.snd.code.1)
      (encThresholdCircuit 1) (encList encUnary) := by
    unfold thrMajRelocTable
    exact listAppend' (range.comp hn)
      ((map (show ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 - 1)
        (encProd encUnary encUnary) encUnary by polytime)).comp
        ((zip encUnary encUnary).comp (hbases.prod hsizes)))
  have hrelocBin := reencodeList hreloc unary_to_binary
  have hgateOp : ComputableInPolyTime (fun m : ℕ => (Unbounded.ExtOp.gate m : Unbounded.ExtOp))
      encUnary Unbounded.encExtOp :=
    (show ComputableInPolyTime (fun m : ℕ => 3 * m + 3) encUnary encUnary by
      fun_prop).of_enc_eq fun _ => rfl
  have hblock : ComputableInPolyTime
      (fun p : List ℕ × ((Threshold.Op × List ℕ) × ℕ) => thrMajBlockCode p.1 p.2.2 p.2.1)
      (encProd (encList encNat) (encProd (Circuit.encGate encThresholdOp) encUnary))
      (encList (Circuit.encGate Unbounded.encExtOp)) := by
    let encP := encProd (encList encNat) (encProd (Circuit.encGate encThresholdOp) encUnary)
    have hrel := fst (encList encNat) (encProd (Circuit.encGate encThresholdOp) encUnary)
    have hg := (snd (encList encNat) (encProd (Circuit.encGate encThresholdOp) encUnary)).fst'
    have hbase := (snd (encList encNat) (encProd (Circuit.encGate encThresholdOp) encUnary)).snd'
    have hnotBranch :=
      cons' ((const (encOut := Unbounded.encExtOp) (Unbounded.ExtOp.ac .not)).prod
        (cons' (listGetD_binary (encA := encNat) 0 hrel
          (listGetD_binary (encA := encNat) 0 hg.snd' (const 0))) (const []))) (const [])
    let thrBody (p : List ℕ × ((Threshold.Op × List ℕ) × ℕ)) (mj : ℕ × ℕ) :
        List (Unbounded.ExtOp × List ℕ) :=
      [(.ac (.and 0), []), (.ac (.or 0), []),
       (.gate (mj.1 + (mj.1 + 2)),
         p.2.1.2.map (fun w => p.1.getD w 0) ++
           (List.range (mj.1 + 2)).map fun r =>
             if r < mj.1 + 1 - min (mj.1 + 1) mj.2 then p.2.2 else p.2.2 + 1)]
    have hthrBranch : ComputableInPolyTime
        (fun q : (List ℕ × ((Threshold.Op × List ℕ) × ℕ)) × (ℕ × ℕ) => thrBody q.1 q.2)
        (encProd encP (encProd encUnary encNat))
        (encList (Circuit.encGate Unbounded.encExtOp)) := by
      have hq1 := fst encP (encProd encUnary encNat)
      have hm := (snd encP (encProd encUnary encNat)).fst'
      have hj := (snd encP (encProd encUnary encNat)).snd'
      have ha := unary_sub' (unary_add' hm (const 1))
        (binary_min_unary' (unary_add' hm (const 1)) hj)
      have hmapWs := mapWith
        (listGetD_binary (encA := encNat) 0 (fst (encList encNat) encNat)
          (snd (encList encNat) encNat))
        (hrel.comp hq1) (hg.snd'.comp hq1)
      have hpadStep : ComputableInPolyTime
          (fun x : (ℕ × ℕ) × ℕ => if x.2 < x.1.1 then x.1.2 else x.1.2 + 1)
          (encProd (encProd encUnary encUnary) encUnary) encNat :=
        unary_to_binary.comp (show ComputableInPolyTime
          (fun x : (ℕ × ℕ) × ℕ => if x.2 < x.1.1 then x.1.2 else x.1.2 + 1) _ encUnary by polytime)
      have hmapPad := mapWith hpadStep (ha.prod (hbase.comp hq1))
        (range.comp (unary_add' hm (const 2)))
      have hmajGate := (hgateOp.comp (unary_add' hm (unary_add' hm (const 2)))).prod
        (listAppend' hmapWs hmapPad)
      exact cons' (const (Unbounded.ExtOp.ac (.and 0), []))
        (cons' (const (Unbounded.ExtOp.ac (.or 0), [])) (cons' hmajGate (const [])))
    exact (optionElimWithInput (body := thrBody) (hopOpt.comp hg.fst') hnotBranch
      hthrBranch).of_enc_eq fun p => by
        cases h : p.2.1.1 with
        | not => simp [thresholdOpToOption, thrMajBlockCode, h]
        | threshold m j => simp [thresholdOpToOption, thrMajBlockCode, thrBody, h, Nat.min_comm]
  have hflat := flatMapWith hblock hrelocBin
    ((zip (Circuit.encGate encThresholdOp) encUnary).comp (hgates.prod hbases))
  have houtMap := mapWith
    (listGetD_binary (encA := encNat) 0 (fst (encList encNat) encNat) (snd (encList encNat) encNat))
    hrelocBin houts
  exact (hn.prod (hflat.prod houtMap)).of_enc_eq fun c => by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, code_thresholdToMajoritySigma]
    rfl

/-! ### 2. Single-prime symmetric-truncation Hofmeister primitives and atomic bundle -/

/-- Symmetric dyadic truncation `sgn(z) * (z.natAbs / 2 ^ j)`, satisfying
`|trunc2 z j - 2 * trunc2 z (j + 1)| ≤ 1` and `trunc2 z J = 0` whenever `z.natAbs < 2 ^ J`. -/
private def trunc2 (z : ℤ) (j : ℕ) : ℤ :=
  if 0 ≤ z then ((z.natAbs / 2 ^ j : ℕ) : ℤ) else -((z.natAbs / 2 ^ j : ℕ) : ℤ)

/-- Number of dyadic shifts `J(k, B) = B + ⌊log₂(3 k + 6)⌋ + 1`. -/
private def hofShiftCount (k B : ℕ) : ℕ :=
  B + Nat.log 2 (3 * k + 6) + 1

/-- Bit-length bound `L(k, B)` on nonzero packed differences `|M_j(x) - ((2 k + 3) v + d)|`. -/
private def hofLogBound (k B : ℕ) : ℕ :=
  hofShiftCount k B + Nat.log 2 ((k + 3) ^ 2) + 1

/-- Minimum prime floor `(2 k + 5) * (k + 1)` ensuring all targets `τ(v, d)` lie strictly inside
`(0, p)`. -/
private def hofPrimeFloor (k : ℕ) : ℕ :=
  (2 * k + 5) * (k + 1)

/-- False-positive prime collision bound across all `J * (k + 1) * (k + 2)` candidate triples. -/
private def hofCollisionBound (k B : ℕ) : ℕ :=
  hofShiftCount k B * ((k + 1) * (k + 2)) *
    (hofLogBound k B / max 1 (Nat.log 2 (hofPrimeFloor k + 1)))

/-- Chebyshev upper bound guaranteeing at least `m` primes `≤ hofChebyshevBound m`. -/
private def hofChebyshevBound (m : ℕ) : ℕ :=
  (m + 1) * (2 * Nat.log 2 (m + 1) + 4)

/-- Executable deterministic prime pool of `t` distinct primes strictly above `hofPrimeFloor k`
and at most `hofChebyshevBound (hofPrimeFloor k + t)`. -/
private def hofPrimePool (k t : ℕ) : List ℕ :=
  ((List.range (hofChebyshevBound (hofPrimeFloor k + t) + 1)).filter fun p =>
    decide (hofPrimeFloor k < p) && decide p.Prime).take t

/-- `hofPrimePool k t` has no duplicates. -/
private theorem nodup_hofPrimePool (k t : ℕ) : (hofPrimePool k t).Nodup :=
  (List.nodup_range.filter _).take

/-- `hofPrimePool k t` has exact length `t`. -/
private theorem length_hofPrimePool (k t : ℕ) : (hofPrimePool k t).length = t := by
  unfold hofPrimePool
  set F := hofPrimeFloor k
  set U := hofChebyshevBound (F + t)
  set L := (List.range (U + 1)).filter fun p => decide (F < p) && decide p.Prime
  rw [List.length_take]
  refine Nat.min_eq_left ?_
  have hnodup : L.Nodup := List.nodup_range.filter _
  have hcard : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  rw [hcard]
  have hfin : L.toFinset = Nat.primesLE U \ Nat.primesLE F := by
    ext p
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpU, hFp, hpr⟩
      exact ⟨⟨by omega, hpr⟩, fun h => by omega⟩
    · rintro ⟨⟨hpU, hpr⟩, hnot⟩
      have hFp : F < p := by
        by_contra hle
        exact hnot ⟨by omega, hpr⟩
      exact ⟨by omega, hFp, hpr⟩
  rw [hfin]
  have hFU : F ≤ U := by
    dsimp only [U, hofChebyshevBound]
    have h2 : F + t + 1 ≤ (F + t + 1) * (2 * Nat.log 2 (F + t + 1) + 4) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsub : Nat.primesLE F ⊆ Nat.primesLE U := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hFU, hp.2⟩
  rw [Finset.card_sdiff_of_subset hsub]
  have hge : F + t ≤ #(Nat.primesLE U) := Nat.le_card_primesLE_mul_log (F + t)
  have hle : #(Nat.primesLE F) ≤ F := Nat.card_primesLE_le F
  omega

/-- Every `p ∈ hofPrimePool k t` is a prime in
`(hofPrimeFloor k, hofChebyshevBound (hofPrimeFloor k + t)]`. -/
private theorem mem_hofPrimePool_spec {k t p : ℕ} (hp : p ∈ hofPrimePool k t) :
    p.Prime ∧ hofPrimeFloor k < p ∧ p ≤ hofChebyshevBound (hofPrimeFloor k + t) := by
  have hmem := List.mem_of_mem_take hp
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.2.2, hmem.2.1, by omega⟩

/-- Scaled constant term `c_0 = -(k + 2) * (2 * bias + 1)`. -/
private def hofCoeff0 (k : ℕ) (bias : ℤ) : ℤ :=
  -((k + 2 : ℕ) : ℤ) * (2 * bias + 1)

/-- Scaled weight `c_i = 2 * (k + 2) * w`. -/
private def hofCoeffW (k : ℕ) (w : ℤ) : ℤ :=
  2 * ((k + 2 : ℕ) : ℤ) * w

/-- Mixed-radix truncated coefficient `trunc2 c j + (2 k + 1) * trunc2 c (j + 1)`. -/
private def hofMixedCoeff (k : ℕ) (c : ℤ) (j : ℕ) : ℤ :=
  trunc2 c j + (2 * (k : ℤ) + 1) * trunc2 c (j + 1)

/-- Lower endpoint `(2 k + 1) * v + k + 2` of the target interval for `v ∈ [1, k + 1]`. -/
private def hofIntervalLo (k v : ℕ) : ℕ :=
  (2 * k + 1) * v + k + 2

/-- Upper endpoint `(2 k + 3) * v + k + 1` of the target interval for `v ∈ [1, k + 1]`. -/
private def hofIntervalHi (k v : ℕ) : ℕ :=
  (2 * k + 3) * v + k + 1

/-- A single signed small-weight integer threshold gate on `k` Boolean inputs. -/
private structure HofAtomicGate (k : ℕ) where
  /-- Integer weight vector. -/
  weight : Fin k → ℤ
  /-- Integer threshold (`threshold ≤ ∑ i, weight i * (x i).toNat`). -/
  threshold : ℤ

/-- Inclusive integer-weight linear threshold evaluation (`θ ≤ ∑ i, w i * (x i).toNat`). -/
private def intLtfEval {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) : Bool :=
  decide (θ ≤ ∑ i : Fin k, w i * ((x i).toNat : ℤ))

/-- Evaluate a `HofAtomicGate` on `x : BitString k`. -/
private def HofAtomicGate.eval {k : ℕ} (g : HofAtomicGate k) (x : BitString k) : Bool :=
  intLtfEval g.weight g.threshold x

/-- An executable single-prime Hofmeister bundle for a `k`-input integer threshold gate. -/
private structure HofAtomicBundle (k : ℕ) where
  /-- Small-weight shifted threshold gates (`G^+` and `G^-` pairs). -/
  gates : List (HofAtomicGate k)
  /-- Constant shift `offset = t * J * (k + 1) ^ 2` subtracted from the raw gate sum. -/
  offset : ℕ
  /-- Prime pool size `t`. -/
  precision : ℕ

/-- Build the `2 (k + 1)` wrap-safe shifted threshold gates for a single `(p, j, v)` block. -/
private def hofBlockGates (op : IntThreshold.Op) (p j v : ℕ) : List (HofAtomicGate op.arity) :=
  let k := op.arity
  let r0 : ℕ := (hofMixedCoeff k (hofCoeff0 k op.bias) j % (p : ℤ)).toNat
  let rw : Fin k → ℕ := fun i => (hofMixedCoeff k (hofCoeffW k (op.weight i)) j % (p : ℤ)).toNat
  let lo := hofIntervalLo k v
  let hi := hofIntervalHi k v
  (List.range (k + 1)).flatMap fun q =>
    [⟨fun i => (rw i : ℤ), Int.ofNat (q * p + lo) - Int.ofNat r0⟩,
     ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * p + hi)⟩]

/-- Executable single-prime symmetric-truncation Hofmeister bundle for `op : IntThreshold.Op`
with bit-width bound `B` and precision `t`. -/
private def hofAtomicBundle (op : IntThreshold.Op) (B t : ℕ) : HofAtomicBundle op.arity :=
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let gates :=
    P.flatMap fun p =>
      (List.range J).flatMap fun j =>
        (List.range (k + 1)).flatMap fun idx =>
          hofBlockGates op p j (idx + 1)
  ⟨gates, t * J * (k + 1) ^ 2, t⟩

/-! #### Single-prime symmetric-truncation arithmetic helpers -/

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem trunc2_zero (z : ℤ) : trunc2 z 0 = z := by
  unfold trunc2
  simp only [pow_zero, Nat.div_one]
  split_ifs with h
  · exact Int.natAbs_of_nonneg h
  · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)
    omega

private theorem trunc2_eq_zero_of_lt {z : ℤ} {j : ℕ} (h : z.natAbs < 2 ^ j) :
    trunc2 z j = 0 := by
  unfold trunc2
  rw [Nat.div_eq_of_lt h]
  simp only [Nat.cast_zero, neg_zero, ite_self]

private theorem trunc2_natAbs (z : ℤ) (j : ℕ) : (trunc2 z j).natAbs = z.natAbs / 2 ^ j := by
  unfold trunc2
  split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

private theorem trunc2_step_natAbs_le (z : ℤ) (j : ℕ) :
    (trunc2 z j - 2 * trunc2 z (j + 1)).natAbs ≤ 1 := by
  unfold trunc2
  have hdiv : z.natAbs / 2 ^ (j + 1) = (z.natAbs / 2 ^ j) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  split_ifs with h
  · rw [hdiv]
    omega
  · rw [hdiv]
    omega

private def hofA (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  trunc2 (hofCoeff0 op.arity op.bias) j +
    ∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)

private def hofDelta (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofA op j x - 2 * hofA op (j + 1) x

private def hofM (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofA op j x + (2 * (op.arity : ℤ) + 1) * hofA op (j + 1) x

private theorem hofA_zero_eq (op : IntThreshold.Op) (x : BitString op.arity) :
    hofA op 0 x = ((op.arity + 2 : ℕ) : ℤ) *
      (2 * (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) - (2 * op.bias + 1)) := by
  unfold hofA hofCoeff0 hofCoeffW
  simp only [trunc2_zero]
  have hsum :
      (∑ i : Fin op.arity, 2 * ((op.arity + 2 : ℕ) : ℤ) * op.weight i * ((x i).toNat : ℤ)) =
        2 * ((op.arity + 2 : ℕ) : ℤ) *
          (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private theorem hofA_zero_ge_of_true (op : IntThreshold.Op) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = true) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op 0 x := by
  rw [hofA_zero_eq]
  have hlt : op.bias < ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) :=
    of_decide_eq_true (by simpa only [IntThreshold.interpretation] using hx)
  have hodd :
      1 ≤ 2 * (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) - (2 * op.bias + 1) := by
    omega
  nlinarith

private theorem hofA_zero_le_of_false (op : IntThreshold.Op) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = false) :
    hofA op 0 x ≤ -((op.arity + 2 : ℕ) : ℤ) := by
  rw [hofA_zero_eq]
  have hle : ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) ≤ op.bias := by
    have hnot : ¬ op.bias < ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) :=
      of_decide_eq_false (by simpa only [IntThreshold.interpretation] using hx)
    omega
  have hodd :
      2 * (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) - (2 * op.bias + 1) ≤ -1 := by
    omega
  nlinarith

private theorem intThresholdBitWidth_bias_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) : op.bias.natAbs < 2 ^ B := by
  have h1 : op.bias.natAbs.size ≤ B := (le_max_left _ _).trans hB
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) h1)

private theorem intThresholdBitWidth_weight_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (i : Fin op.arity) : (op.weight i).natAbs < 2 ^ B := by
  have hmem : (op.weight i).natAbs.size ∈ List.ofFn fun j => (op.weight j).natAbs.size :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have h1 : (op.weight i).natAbs.size ≤ B :=
    (le_foldl_max_of_mem hmem).trans ((le_max_right _ _).trans hB)
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) h1)

private theorem hofCoeff_mul_lt {arity B c : ℕ} (hc : c < 2 * 2 ^ B) :
    (arity + 2) * c < 2 ^ hofShiftCount arity B := by
  have hlog : 3 * arity + 6 < 2 ^ (Nat.log 2 (3 * arity + 6) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two _
  have hpow : 2 ^ hofShiftCount arity B = 2 ^ B * 2 ^ (Nat.log 2 (3 * arity + 6) + 1) := by
    unfold hofShiftCount; rw [Nat.add_assoc, pow_add]
  rw [hpow]
  calc (arity + 2) * c
      < (arity + 2) * (2 * 2 ^ B) := Nat.mul_lt_mul_of_pos_left hc (by omega)
    _ = 2 ^ B * (2 * arity + 4) := by ring
    _ < 2 ^ B * (3 * arity + 6) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ < 2 ^ B * 2 ^ (Nat.log 2 (3 * arity + 6) + 1) :=
        Nat.mul_lt_mul_of_pos_left hlog (by positivity)

private theorem hofCoeff0_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) :
    (hofCoeff0 op.arity op.bias).natAbs < 2 ^ hofShiftCount op.arity B := by
  have hb := intThresholdBitWidth_bias_lt op hB
  rw [hofCoeff0, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  exact hofCoeff_mul_lt (by omega)

private theorem hofCoeffW_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (i : Fin op.arity) :
    (hofCoeffW op.arity (op.weight i)).natAbs < 2 ^ hofShiftCount op.arity B := by
  have hw := intThresholdBitWidth_weight_lt op hB i
  rw [hofCoeffW, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  have h2abs : (2 : ℤ).natAbs = 2 := rfl
  rw [h2abs, show 2 * (op.arity + 2) * (op.weight i).natAbs =
    (op.arity + 2) * (2 * (op.weight i).natAbs) by ring]
  exact hofCoeff_mul_lt (Nat.mul_lt_mul_of_pos_left hw (by decide))

private theorem hofA_shiftCount_eq_zero (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (x : BitString op.arity) :
    hofA op (hofShiftCount op.arity B) x = 0 := by
  unfold hofA
  rw [trunc2_eq_zero_of_lt (hofCoeff0_natAbs_lt op hB), zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [trunc2_eq_zero_of_lt (hofCoeffW_natAbs_lt op hB i), zero_mul]

private theorem hofDelta_natAbs_le (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    (hofDelta op j x).natAbs ≤ op.arity + 1 := by
  have hrew : hofDelta op j x =
      (trunc2 (hofCoeff0 op.arity op.bias) j -
        2 * trunc2 (hofCoeff0 op.arity op.bias) (j + 1)) +
        ∑ i : Fin op.arity,
          (trunc2 (hofCoeffW op.arity (op.weight i)) j -
            2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ) := by
    unfold hofDelta hofA
    rw [mul_add, Finset.mul_sum]
    have hsub :
        (∑ i : Fin op.arity,
            (trunc2 (hofCoeffW op.arity (op.weight i)) j -
              2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ)) =
          (∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)) -
            (∑ i : Fin op.arity,
              2 * (trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1) * ((x i).toNat : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub]
    ring
  rw [hrew]
  have h0 := trunc2_step_natAbs_le (hofCoeff0 op.arity op.bias) j
  have hsum : (∑ i : Fin op.arity,
      (trunc2 (hofCoeffW op.arity (op.weight i)) j -
        2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ)).natAbs ≤
      op.arity := by
    calc _ ≤ ∑ i : Fin op.arity,
            ((trunc2 (hofCoeffW op.arity (op.weight i)) j -
              2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) *
                ((x i).toNat : ℤ)).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin op.arity, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have hi := trunc2_step_natAbs_le (hofCoeffW op.arity (op.weight i)) j
          cases x i
          · simp
          · simp; omega
      _ = op.arity := by simp
  have htri := Int.natAbs_add_le
    (trunc2 (hofCoeff0 op.arity op.bias) j -
      2 * trunc2 (hofCoeff0 op.arity op.bias) (j + 1))
    (∑ i : Fin op.arity,
      (trunc2 (hofCoeffW op.arity (op.weight i)) j -
        2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ))
  omega

private theorem hofA_downward_step (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity)
    (h : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op (j + 1) x) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x := by
  have hd := hofDelta_natAbs_le op j x
  have hdef : hofA op j x = 2 * hofA op (j + 1) x + hofDelta op j x := by unfold hofDelta; ring
  omega

private theorem hofA_downward (op : IntThreshold.Op) {r j : ℕ} (hrj : r ≤ j)
    (x : BitString op.arity) (h : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op r x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrj
  revert h
  induction m with
  | zero => intro h; simpa using h
  | succ m ih =>
    intro h
    have hstep : r + (m + 1) = (r + m) + 1 := by omega
    rw [hstep] at h
    exact ih (Nat.le_add_right r m) (hofA_downward_step op (r + m) x h)

private theorem hofM_eq_linear (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    hofM op j x =
      hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j +
        ∑ i : Fin op.arity,
          hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ) := by
  unfold hofM hofA hofMixedCoeff
  rw [mul_add, Finset.mul_sum]
  have hsum :
      (∑ i : Fin op.arity,
          (trunc2 (hofCoeffW op.arity (op.weight i)) j +
            (2 * (op.arity : ℤ) + 1) * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) *
            ((x i).toNat : ℤ)) =
        (∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)) +
          (∑ i : Fin op.arity,
            (2 * (op.arity : ℤ) + 1) *
              (trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1) * ((x i).toNat : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private theorem hofM_eq_packed (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    hofM op j x = (2 * (op.arity : ℤ) + 3) * hofA op (j + 1) x + hofDelta op j x := by
  unfold hofM hofDelta
  ring

private theorem hofInterval_param_iff (k v : ℕ) (t : ℕ) (_hv1 : 1 ≤ v) (_hv2 : v ≤ k + 1) :
    (hofIntervalLo k v ≤ t ∧ t ≤ hofIntervalHi k v) ↔
      ∃ d : ℤ, ((k + 2 : ℤ) - 2 * (v : ℤ) ≤ d ∧ d ≤ (k + 1 : ℤ)) ∧
        (t : ℤ) = (2 * (k : ℤ) + 3) * (v : ℤ) + d := by
  unfold hofIntervalLo hofIntervalHi
  constructor
  · rintro ⟨hlo, hhi⟩
    have hloZ : ((2 * k + 1) * v + k + 2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast hlo
    have hhiZ : (t : ℤ) ≤ ((2 * k + 3) * v + k + 1 : ℤ) := by exact_mod_cast hhi
    refine ⟨(t : ℤ) - (2 * (k : ℤ) + 3) * (v : ℤ), ⟨?_, ?_⟩, by ring⟩ <;> nlinarith
  · rintro ⟨d, ⟨hd1, hd2⟩, ht⟩
    have hloZ : ((2 * k + 1) * v + k + 2 : ℤ) ≤ (t : ℤ) := by nlinarith
    have hhiZ : (t : ℤ) ≤ ((2 * k + 3) * v + k + 1 : ℤ) := by nlinarith
    exact ⟨by exact_mod_cast hloZ, by exact_mod_cast hhiZ⟩

private theorem hofM_eq_interval_target_iff (op : IntThreshold.Op) (j : ℕ)
    (x : BitString op.arity) {v t : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ op.arity + 1)
    (ht1 : hofIntervalLo op.arity v ≤ t) (ht2 : t ≤ hofIntervalHi op.arity v) :
    hofM op j x = (t : ℤ) ↔
      hofA op (j + 1) x = (v : ℤ) ∧
        hofDelta op j x = (t : ℤ) - (2 * (op.arity : ℤ) + 3) * (v : ℤ) := by
  have hd_abs := hofDelta_natAbs_le op j x
  have hd_rng : -((op.arity + 1 : ℕ) : ℤ) ≤ hofDelta op j x ∧
      hofDelta op j x ≤ ((op.arity + 1 : ℕ) : ℤ) := by omega
  obtain ⟨d, ⟨hd1, hd2⟩, ht_eq⟩ := (hofInterval_param_iff op.arity v t hv1 hv2).mp ⟨ht1, ht2⟩
  have hd_lo : -((op.arity + 1 : ℕ) : ℤ) ≤ d := by omega
  rw [hofM_eq_packed, ht_eq]
  constructor
  · intro heq
    have hmul : (2 * (op.arity : ℤ) + 3) * (hofA op (j + 1) x - (v : ℤ)) =
        d - hofDelta op j x := by linarith
    have hdiff_lt : (d - hofDelta op j x).natAbs < 2 * op.arity + 3 := by omega
    have hzero : hofA op (j + 1) x - (v : ℤ) = 0 := by
      by_contra hne
      have h1 : 1 ≤ (hofA op (j + 1) x - (v : ℤ)).natAbs := Int.natAbs_pos.mpr hne
      have h2 : 2 * op.arity + 3 ≤
          ((2 * (op.arity : ℤ) + 3) * (hofA op (j + 1) x - (v : ℤ))).natAbs := by
        rw [Int.natAbs_mul]
        have hpos : (2 * (op.arity : ℤ) + 3).natAbs = 2 * op.arity + 3 := by omega
        rw [hpos]
        exact Nat.le_mul_of_pos_right _ h1
      rw [hmul] at h2
      omega
    exact ⟨by omega, by nlinarith⟩
  · rintro ⟨hA, hD⟩
    nlinarith

private theorem hofM_eq_interval_implies_transition (op : IntThreshold.Op) (j : ℕ)
    (x : BitString op.arity) {v t : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ op.arity + 1)
    (ht1 : hofIntervalLo op.arity v ≤ t) (ht2 : t ≤ hofIntervalHi op.arity v)
    (hM : hofM op j x = (t : ℤ)) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧
      hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) := by
  obtain ⟨hA, hD⟩ := (hofM_eq_interval_target_iff op j x hv1 hv2 ht1 ht2).mp hM
  unfold hofIntervalLo at ht1
  have ht1Z : ((2 * (op.arity : ℤ) + 1) * (v : ℤ) + (op.arity : ℤ) + 2) ≤ (t : ℤ) := by
    exact_mod_cast ht1
  have hdef : hofA op j x = 2 * hofA op (j + 1) x + hofDelta op j x := by unfold hofDelta; ring
  have hcast : ((op.arity + 2 : ℕ) : ℤ) = (op.arity : ℤ) + 2 := by push_cast; ring
  rw [hcast]
  exact ⟨by nlinarith, by omega⟩

private theorem hofTransition_exists_of_true (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = true) :
    ∃ j < hofShiftCount op.arity B,
      ∃ v, 1 ≤ v ∧ v ≤ op.arity + 1 ∧
        ∃ t, hofIntervalLo op.arity v ≤ t ∧ t ≤ hofIntervalHi op.arity v ∧
          hofM op j x = (t : ℤ) := by
  set J := hofShiftCount op.arity B
  have h0 : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op 0 x := hofA_zero_ge_of_true op x hx
  have hJ : ¬ ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op J x := by
    rw [hofA_shiftCount_eq_zero op hB x]
    omega
  have hex : ∃ j < J, ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧
      hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) := by
    suffices ∀ m, m ≤ J → ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op (J - m) x →
        ∃ j < J, ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧
          hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) by
      exact this J le_rfl (by simpa using h0)
    intro m
    induction m with
    | zero => intro _ hm; simp only [Nat.sub_zero] at hm; exact absurd hm hJ
    | succ m ih =>
      intro hm hcur
      have hlt : J - (m + 1) < J := by omega
      have hsucc : J - (m + 1) + 1 = J - m := by omega
      by_cases hnext : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op (J - m) x
      · exact ih (by omega) hnext
      · exact ⟨J - (m + 1), hlt, hcur, by rw [hsucc]; omega⟩
  obtain ⟨j, hj, hAj, hAj1⟩ := hex
  have hd_abs := hofDelta_natAbs_le op j x
  have hdef : hofA op j x = 2 * hofA op (j + 1) x + hofDelta op j x := by unfold hofDelta; ring
  have hAj1_pos : 1 ≤ hofA op (j + 1) x := by omega
  set v : ℕ := (hofA op (j + 1) x).toNat
  have hv_eq : (v : ℤ) = hofA op (j + 1) x := Int.toNat_of_nonneg (by omega)
  have hv1 : 1 ≤ v := by omega
  have hv2 : v ≤ op.arity + 1 := by omega
  have hM_nn : 0 ≤ hofM op j x := by
    rw [hofM_eq_packed]
    have hd_rng : -((op.arity + 1 : ℕ) : ℤ) ≤ hofDelta op j x := by omega
    nlinarith
  set t : ℕ := (hofM op j x).toNat
  have ht_eq : (t : ℤ) = hofM op j x := Int.toNat_of_nonneg hM_nn
  refine ⟨j, hj, v, hv1, hv2, t, ?_, ?_, ht_eq.symm⟩
  · unfold hofIntervalLo
    rw [hofM_eq_packed] at ht_eq
    have hAj' : (op.arity : ℤ) + 2 ≤ hofA op j x := by exact_mod_cast hAj
    have hloZ : ((2 * (op.arity : ℤ) + 1) * (v : ℤ) + (op.arity : ℤ) + 2) ≤ (t : ℤ) := by nlinarith
    have hloN : (((2 * op.arity + 1) * v + op.arity + 2 : ℕ) : ℤ) ≤ (t : ℤ) := by
      push_cast; linarith
    exact_mod_cast hloN
  · unfold hofIntervalHi
    rw [hofM_eq_packed] at ht_eq
    have hd_rng : hofDelta op j x ≤ (op.arity : ℤ) + 1 := by omega
    have hhiZ : (t : ℤ) ≤ ((2 * (op.arity : ℤ) + 3) * (v : ℤ) + (op.arity : ℤ) + 1) := by nlinarith
    have hhiN : (t : ℤ) ≤ (((2 * op.arity + 3) * v + op.arity + 1 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hhiN

private theorem hofTransition_unique (op : IntThreshold.Op) (x : BitString op.arity)
    {j₁ j₂ v₁ v₂ t₁ t₂ : ℕ}
    (hv₁ : 1 ≤ v₁ ∧ v₁ ≤ op.arity + 1) (hv₂ : 1 ≤ v₂ ∧ v₂ ≤ op.arity + 1)
    (ht₁ : hofIntervalLo op.arity v₁ ≤ t₁ ∧ t₁ ≤ hofIntervalHi op.arity v₁)
    (ht₂ : hofIntervalLo op.arity v₂ ≤ t₂ ∧ t₂ ≤ hofIntervalHi op.arity v₂)
    (hM₁ : hofM op j₁ x = (t₁ : ℤ)) (hM₂ : hofM op j₂ x = (t₂ : ℤ)) :
    j₁ = j₂ ∧ v₁ = v₂ ∧ t₁ = t₂ := by
  obtain ⟨h1a, h1b⟩ := hofM_eq_interval_implies_transition op j₁ x hv₁.1 hv₁.2 ht₁.1 ht₁.2 hM₁
  obtain ⟨h2a, h2b⟩ := hofM_eq_interval_implies_transition op j₂ x hv₂.1 hv₂.2 ht₂.1 ht₂.2 hM₂
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have := hofA_downward op (show j₁ + 1 ≤ j₂ by omega) x h2a
      omega
    · exact heq
    · have := hofA_downward op (show j₂ + 1 ≤ j₁ by omega) x h1a
      omega
  subst hj
  obtain ⟨hAv1, _⟩ := (hofM_eq_interval_target_iff op j₁ x hv₁.1 hv₁.2 ht₁.1 ht₁.2).mp hM₁
  obtain ⟨hAv2, _⟩ := (hofM_eq_interval_target_iff op j₁ x hv₂.1 hv₂.2 ht₂.1 ht₂.2).mp hM₂
  have hv : v₁ = v₂ := by omega
  have ht : t₁ = t₂ := by omega
  exact ⟨rfl, hv, ht⟩

private theorem hofDiff_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (j : ℕ) (x : BitString op.arity)
    {v t : ℕ} (hv2 : v ≤ op.arity + 1) (ht2 : t ≤ hofIntervalHi op.arity v) :
    (hofM op j x - (t : ℤ)).natAbs < 2 ^ hofLogBound op.arity B := by
  let J := hofShiftCount op.arity B
  have hc0 := hofCoeff0_natAbs_lt op hB
  have hcw := hofCoeffW_natAbs_lt op hB
  have hA_le : ∀ r, (hofA op r x).natAbs ≤ (op.arity + 1) * (2 ^ J / 2 ^ r) := by
    intro r
    unfold hofA
    have h0 : (trunc2 (hofCoeff0 op.arity op.bias) r).natAbs ≤ 2 ^ J / 2 ^ r := by
      rw [trunc2_natAbs]
      exact Nat.div_le_div_right hc0.le
    have hs :
        (∑ i : Fin op.arity,
            trunc2 (hofCoeffW op.arity (op.weight i)) r * ((x i).toNat : ℤ)).natAbs ≤
          op.arity * (2 ^ J / 2 ^ r) := by
      calc _ ≤ ∑ i : Fin op.arity,
              (trunc2 (hofCoeffW op.arity (op.weight i)) r * ((x i).toNat : ℤ)).natAbs :=
            Int.natAbs_sum_le _ _
        _ ≤ ∑ _i : Fin op.arity, (2 ^ J / 2 ^ r) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Int.natAbs_mul, trunc2_natAbs, Int.natAbs_natCast]
            cases x i
            · simp
            · simpa using Nat.div_le_div_right (hcw i).le
        _ = op.arity * (2 ^ J / 2 ^ r) := by simp
    have htri := Int.natAbs_add_le (trunc2 (hofCoeff0 op.arity op.bias) r)
      (∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) r * ((x i).toNat : ℤ))
    calc (trunc2 (hofCoeff0 op.arity op.bias) r +
            ∑ i : Fin op.arity,
              trunc2 (hofCoeffW op.arity (op.weight i)) r * ((x i).toNat : ℤ)).natAbs
        ≤ 2 ^ J / 2 ^ r + op.arity * (2 ^ J / 2 ^ r) := by omega
      _ = (op.arity + 1) * (2 ^ J / 2 ^ r) := by ring
  have hAj : (hofA op j x).natAbs ≤ (op.arity + 1) * 2 ^ J :=
    (hA_le j).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have hAj1_mul2 : 2 * (hofA op (j + 1) x).natAbs ≤ (op.arity + 1) * 2 ^ J := by
    have hdiv : 2 * (2 ^ J / 2 ^ (j + 1)) ≤ 2 ^ J := by
      have h1 : 2 ^ J / 2 ^ (j + 1) ≤ 2 ^ J / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (Nat.div_le_self _ _)
      omega
    calc 2 * (hofA op (j + 1) x).natAbs
        ≤ 2 * ((op.arity + 1) * (2 ^ J / 2 ^ (j + 1))) := Nat.mul_le_mul_left 2 (hA_le (j + 1))
      _ = (op.arity + 1) * (2 * (2 ^ J / 2 ^ (j + 1))) := by ring
      _ ≤ (op.arity + 1) * 2 ^ J := Nat.mul_le_mul_left _ hdiv
  have hM2 : 2 * (hofM op j x).natAbs ≤ (2 * op.arity + 3) * (op.arity + 1) * 2 ^ J := by
    have htri : (hofM op j x).natAbs ≤
        (hofA op j x).natAbs + (2 * op.arity + 1) * (hofA op (j + 1) x).natAbs := by
      unfold hofM
      have h1 := Int.natAbs_add_le (hofA op j x) ((2 * (op.arity : ℤ) + 1) * hofA op (j + 1) x)
      rw [Int.natAbs_mul] at h1
      have h2 : (2 * (op.arity : ℤ) + 1).natAbs = 2 * op.arity + 1 := by omega
      rw [h2] at h1
      exact h1
    nlinarith
  have hJ_gt : 3 * op.arity + 6 < 2 ^ J := by
    have h1 : 3 * op.arity + 6 < 2 ^ (Nat.log 2 (3 * op.arity + 6) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two _
    refine h1.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
    dsimp only [J, hofShiftCount]
    omega
  have ht_le : t ≤ (2 * op.arity + 4) * (op.arity + 1) := by
    unfold hofIntervalHi at ht2
    nlinarith
  have ht2_lt : 2 * t < 2 * (op.arity + 1) * 2 ^ J := by nlinarith
  have hdiff_lt : (hofM op j x - (t : ℤ)).natAbs < (op.arity + 3) ^ 2 * 2 ^ J := by
    have htri : (hofM op j x - (t : ℤ)).natAbs ≤ (hofM op j x).natAbs + t := by
      have h1 := Int.natAbs_sub_le (hofM op j x) (t : ℤ)
      simpa using h1
    nlinarith
  have hlog2 : (op.arity + 3) ^ 2 < 2 ^ (Nat.log 2 ((op.arity + 3) ^ 2) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two _
  calc (hofM op j x - (t : ℤ)).natAbs
      < (op.arity + 3) ^ 2 * 2 ^ J := hdiff_lt
    _ < 2 ^ (Nat.log 2 ((op.arity + 3) ^ 2) + 1) * 2 ^ J :=
        Nat.mul_lt_mul_of_pos_right hlog2 (by positivity)
    _ = 2 ^ hofLogBound op.arity B := by
        dsimp only [hofLogBound, J]
        rw [mul_comm, ← pow_add, Nat.add_assoc]

private theorem hofBlockGates_sum_eq (op : IntThreshold.Op) {p j v : ℕ}
    (hp : hofPrimeFloor op.arity < p) (hv1 : 1 ≤ v) (hv2 : v ≤ op.arity + 1)
    (x : BitString op.arity) :
    ((hofBlockGates op p j v).map fun g => (g.eval x).toNat).sum =
      (op.arity + 1) +
        (decide (hofIntervalLo op.arity v ≤ (hofM op j x % (p : ℤ)).toNat ∧
          (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi op.arity v)).toNat := by
  have hp_pos : 0 < p := by unfold hofPrimeFloor at hp; omega
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hmod_lt (z : ℤ) : (z % (p : ℤ)).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg z hpZ_pos.ne')).mpr (Int.emod_lt_of_pos z hpZ_pos)
  have hmod_eq (z : ℤ) : ((z % (p : ℤ)).toNat : ℤ) ≡ z [ZMOD (p : ℤ)] :=
    (Int.toNat_of_nonneg (Int.emod_nonneg z hpZ_pos.ne')).symm ▸ Int.mod_modEq z (p : ℤ)
  let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
  let rw : Fin op.arity → ℕ := fun i =>
    (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (p : ℤ)).toNat
  let R : ℕ := r0 + ∑ i : Fin op.arity, rw i * (x i).toNat
  have hR_lt : R < (op.arity + 1) * p := by
    calc R < p + ∑ _i : Fin op.arity, p :=
          Nat.add_lt_add_of_lt_of_le (hmod_lt _) (Finset.sum_le_sum fun i _ => by
            cases x i <;> simp [rw, (hmod_lt _).le])
      _ = (op.arity + 1) * p := by simp [add_mul, add_comm]
  have hR_mod : R % p = (hofM op j x % (p : ℤ)).toNat := by
    have hcong : (R : ℤ) ≡ hofM op j x [ZMOD (p : ℤ)] := by
      dsimp only [R]
      rw [Nat.cast_add, hofM_eq_linear]
      refine (hmod_eq _).add ?_
      rw [Nat.cast_sum]
      refine int_modEq_sum Finset.univ _ _ (p : ℤ) fun i _ => ?_
      simpa only [Nat.cast_mul] using (hmod_eq _).mul_right _
    have heqMod : (R : ℤ) % (p : ℤ) = hofM op j x % (p : ℤ) := hcong
    rw [← heqMod, ← Int.natCast_emod, Int.toNat_natCast]
  let lo := hofIntervalLo op.arity v
  let hi := hofIntervalHi op.arity v
  have hlo_le_hi : lo ≤ hi := by dsimp only [lo, hi, hofIntervalLo, hofIntervalHi]; nlinarith
  have hhi_lt_p : hi < p := by
    dsimp only [hi, hofIntervalHi]
    unfold hofPrimeFloor at hp
    nlinarith
  have hterm (q : ℕ) :
      (intLtfEval (fun i => (rw i : ℤ)) (Int.ofNat (q * p + lo) - Int.ofNat r0) x).toNat +
      (intLtfEval (fun i => -((rw i : ℤ))) (Int.ofNat r0 - Int.ofNat (q * p + hi)) x).toNat =
        1 + (decide (q * p + lo ≤ R ∧ R ≤ q * p + hi)).toNat := by
    unfold intLtfEval
    simp only [neg_mul, Finset.sum_neg_distrib, ← Nat.cast_mul, ← Nat.cast_sum]
    rw [show decide (Int.ofNat (q * p + lo) - Int.ofNat r0 ≤
          ((∑ i : Fin op.arity, rw i * (x i).toNat : ℕ) : ℤ)) = decide (q * p + lo ≤ R) from
        decide_eq_decide.mpr (by simp only [Int.ofNat_eq_natCast, R]; omega),
      show decide (Int.ofNat r0 - Int.ofNat (q * p + hi) ≤
          -((∑ i : Fin op.arity, rw i * (x i).toNat : ℕ) : ℤ)) = decide (R ≤ q * p + hi) from
        decide_eq_decide.mpr (by simp only [Int.ofNat_eq_natCast, R]; omega)]
    by_cases ha : q * p + lo ≤ R <;> by_cases hb : R ≤ q * p + hi <;> simp [ha, hb]
    omega
  have hrangeSum (f : ℕ → ℕ) :
      ((List.range (op.arity + 1)).map f).sum = ∑ q ∈ Finset.range (op.arity + 1), f q := by
    rw [Finset.sum_range, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun i h₁ h₂ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn])
  unfold hofBlockGates
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, hrangeSum]
  have hstep :
      (∑ q ∈ Finset.range (op.arity + 1),
        (List.sum ∘ fun q =>
          ([⟨fun i => (rw i : ℤ), Int.ofNat (q * p + lo) - Int.ofNat r0⟩,
            ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * p + hi)⟩].map
              fun (g : HofAtomicGate op.arity) => (g.eval x).toNat)) q) =
      (op.arity + 1) + ∑ q ∈ Finset.range (op.arity + 1),
        (decide (q * p + lo ≤ R ∧ R ≤ q * p + hi)).toNat := by
    rw [Finset.sum_congr rfl fun q _ => by
        simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, HofAtomicGate.eval]
        exact hterm q,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hstep, ← hR_mod]
  congr 1
  have hiff (q : ℕ) : (q * p + lo ≤ R ∧ R ≤ q * p + hi) ↔
      (q = R / p ∧ lo ≤ R % p ∧ R % p ≤ hi) := by
    have hdivmod := Nat.div_add_mod R p
    have hmod_lt' := Nat.mod_lt R hp_pos
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hq, h1, h2⟩ => ⟨by nlinarith, by nlinarith⟩⟩
    have hq : q = R / p := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    subst hq
    exact ⟨rfl, by nlinarith, by nlinarith⟩
  rw [Finset.sum_eq_single_of_mem (R / p)
    (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp_pos).mpr hR_lt))]
  · simp only [hiff, true_and]
    rfl
  · exact fun q _ hne => by
      rw [decide_eq_false (by rw [hiff]; rintro ⟨rfl, _⟩; exact hne rfl)]
      rfl

private theorem hofModInterval_iff_exists_dvd {k v p : ℕ} {M : ℤ}
    (hp : hofPrimeFloor k < p) (_hv1 : 1 ≤ v) (hv2 : v ≤ k + 1) :
    (hofIntervalLo k v ≤ (M % (p : ℤ)).toNat ∧ (M % (p : ℤ)).toNat ≤ hofIntervalHi k v) ↔
      ∃ t ∈ Finset.Icc (hofIntervalLo k v) (hofIntervalHi k v), (p : ℤ) ∣ M - (t : ℤ) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by unfold hofPrimeFloor at hp; omega
  have hhi_lt : hofIntervalHi k v < p := by
    unfold hofIntervalHi hofPrimeFloor at *
    nlinarith
  have hmod_nn := Int.emod_nonneg M hp_pos.ne'
  have hmod_lt := Int.emod_lt_of_pos M hp_pos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(M % (p : ℤ)).toNat, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
    rw [Int.toNat_of_nonneg hmod_nn]
    exact ⟨M / (p : ℤ), by have := Int.emod_add_mul_ediv M (p : ℤ); linarith⟩
  · rintro ⟨t, ht, hdvd⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    have hcong : M % (p : ℤ) = (t : ℤ) % (p : ℤ) :=
      (Int.modEq_iff_dvd.mpr (by simpa [dvd_sub_comm] using hdvd)).symm
    have htmod : (t : ℤ) % (p : ℤ) = (t : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hcong, htmod, Int.toNat_natCast]
    exact ⟨h1, h2⟩

/-- Single-prime Hofmeister bundle sandwich: when `intThresholdBitWidth op ≤ B`, the raw sum of
active bundle gates satisfies
`offset + t * op(x) ≤ sum ≤ offset + t * op(x) + hofCollisionBound`. -/
private theorem hitCount_hofAtomicBundle_bounds (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (t : ℕ) (x : BitString op.arity) :
    let b := hofAtomicBundle op B t
    let rawSum := (b.gates.map fun g => (g.eval x).toNat).sum
    b.offset + t * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
      rawSum ≤ b.offset + t * (IntThreshold.interpretation op x).toNat +
        hofCollisionBound op.arity B := by
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let Pfin := P.toFinset
  let I (idx : ℕ) : Finset ℕ :=
    Finset.Icc (hofIntervalLo k (idx + 1)) (hofIntervalHi k (idx + 1))
  have hP_card : Pfin.card = t :=
    (List.toFinset_card_of_nodup (nodup_hofPrimePool k t)).trans (length_hofPrimePool k t)
  let hit (p j idx : ℕ) : ℕ :=
    (decide (hofIntervalLo k (idx + 1) ≤ (hofM op j x % (p : ℤ)).toNat ∧
      (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi k (idx + 1))).toNat
  have hlistSum : ∀ {α : Type} [DecidableEq α] (l : List α) (f : α → ℕ),
      l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
    intro α _ l f hnd
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
  have hrangeSum (m : ℕ) (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    simpa [List.toFinset_range] using hlistSum (List.range m) f List.nodup_range
  have hraw : ((hofAtomicBundle op B t).gates.map fun g => (g.eval x).toNat).sum =
      (hofAtomicBundle op B t).offset +
        ∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), hit p j idx := by
    dsimp only [hofAtomicBundle]
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      hlistSum P _ (nodup_hofPrimePool k t)]
    have hstep :
        (∑ p ∈ Pfin, (List.sum ∘ fun p => (((List.range J).flatMap fun j =>
          (List.range (k + 1)).flatMap fun idx => hofBlockGates op p j (idx + 1)).map
            fun g => (g.eval x).toNat)) p) =
        ∑ p ∈ Pfin, (J * (k + 1) ^ 2 +
          ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), hit p j idx) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_gt := (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1
      simp only [Function.comp_apply]
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, hrangeSum]
      have hinner :
          (∑ j ∈ Finset.range J, (List.sum ∘ fun j => ((List.range (k + 1)).flatMap fun idx =>
            hofBlockGates op p j (idx + 1)).map fun g => (g.eval x).toNat) j) =
          ∑ j ∈ Finset.range J, ((k + 1) ^ 2 + ∑ idx ∈ Finset.range (k + 1), hit p j idx) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.comp_apply]
        rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, hrangeSum]
        have hidx : (∑ idx ∈ Finset.range (k + 1), (List.sum ∘ fun idx =>
              (hofBlockGates op p j (idx + 1)).map fun g => (g.eval x).toNat) idx) =
            ∑ idx ∈ Finset.range (k + 1), ((k + 1) + hit p j idx) :=
          Finset.sum_congr rfl fun idx hidx => by
            have hlt := Finset.mem_range.mp hidx
            exact hofBlockGates_sum_eq op hp_gt (by omega) (by omega) x
        rw [hidx, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
      rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, hP_card, smul_eq_mul, mul_assoc]
  dsimp only
  rw [hraw]
  set H := ∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), hit p j idx
  constructor
  · refine Nat.add_le_add_left ?_ _
    cases hx : IntThreshold.interpretation op x with
    | false => exact Nat.zero_le _
    | true =>
      obtain ⟨j0, hj0, v0, hv01, hv02, t0, ht01, ht02, hM0⟩ :=
        hofTransition_exists_of_true op hB x hx
      rw [Bool.toNat_true, mul_one, ← hP_card, show Pfin.card = ∑ _p ∈ Pfin, 1 by simp]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_gt := (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1
      have ht0_lt : t0 < p := by
        unfold hofIntervalHi hofPrimeFloor at *
        nlinarith
      have h1 : 1 = hit p j0 (v0 - 1) := by
        dsimp only [hit]
        rw [Nat.sub_add_cancel hv01, hM0, Int.emod_eq_of_lt (by omega) (by omega),
          Int.toNat_natCast, decide_eq_true ⟨ht01, ht02⟩]
        rfl
      exact h1.le.trans ((Finset.single_le_sum (f := fun idx => hit p j0 idx)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans
        (Finset.single_le_sum (f := fun j => ∑ idx ∈ Finset.range (k + 1), hit p j idx)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj0)))
  · rw [Nat.add_assoc]
    refine Nat.add_le_add_left ?_ _
    set perWrong := hofLogBound k B / max 1 (Nat.log 2 (hofPrimeFloor k + 1))
    have hlogPos : 1 ≤ Nat.log 2 (hofPrimeFloor k + 1) :=
      Nat.log_pos one_lt_two (by
        unfold hofPrimeFloor
        nlinarith)
    have hhit_le : ∀ p ∈ Pfin, ∀ j ∈ Finset.range J, ∀ idx ∈ Finset.range (k + 1),
        hit p j idx ≤ ∑ tv ∈ I idx, (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat := by
      intro p hp j _ idx hidx
      have hp_gt := (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1
      have hidx_lt := Finset.mem_range.mp hidx
      dsimp only [hit]
      by_cases hh : hofIntervalLo k (idx + 1) ≤ (hofM op j x % (p : ℤ)).toNat ∧
          (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi k (idx + 1)
      · obtain ⟨tv, htv, hdvd⟩ :=
          (hofModInterval_iff_exists_dvd hp_gt (by omega) (by omega)).mp hh
        simpa [hh, hdvd] using Finset.single_le_sum
          (f := fun tv : ℕ => (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat)
          (fun _ _ => Nat.zero_le _) htv
      · rw [decide_eq_false hh]
        exact Nat.zero_le _
    have hcol_le : ∀ j ∈ Finset.range J, ∀ idx ∈ Finset.range (k + 1), ∀ tv ∈ I idx,
        (∑ p ∈ Pfin, (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat) ≤
          if hofM op j x = (tv : ℤ) then t else perWrong := by
      intro j _ idx hidx tv htv
      set S := Pfin.filter fun p : ℕ => (p : ℤ) ∣ hofM op j x - (tv : ℤ)
      rw [show (∑ p ∈ Pfin, (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat) = S.card by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun p _ => by
          by_cases h : (p : ℤ) ∣ hofM op j x - (tv : ℤ) <;> simp [h]]
      split_ifs with heq
      · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hP_card
      · have hprod_le : (2 ^ Nat.log 2 (hofPrimeFloor k + 1)) ^ S.card ≤
            (hofM op j x - (tv : ℤ)).natAbs := by
          have hpow : (2 ^ Nat.log 2 (hofPrimeFloor k + 1)) ^ S.card ≤ ∏ p ∈ S, p := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod fun p hp =>
              (Nat.pow_log_le_self 2 (by omega)).trans
                (mem_hofPrimePool_spec (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).2.1
          exact hpow.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr heq))
            (Finset.prod_primes_dvd _ (fun p hp =>
              (mem_hofPrimePool_spec (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).1.prime)
              fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2))
        have hdiff := hofDiff_natAbs_lt op hB j x (v := idx + 1)
          (by
            have := Finset.mem_range.mp hidx
            omega)
          (Finset.mem_Icc.mp htv).2
        have hmul : S.card * Nat.log 2 (hofPrimeFloor k + 1) < hofLogBound k B := by
          have hpow_lt :
              2 ^ (Nat.log 2 (hofPrimeFloor k + 1) * S.card) < 2 ^ hofLogBound k B := by
            rw [pow_mul]
            exact lt_of_le_of_lt hprod_le hdiff
          have := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt
          linarith
        dsimp only [perWrong]
        rw [max_eq_right hlogPos]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul.le
    have hH_swap : H ≤ ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
        (if hofM op j x = (tv : ℤ) then t else perWrong) := by
      calc H ≤ ∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
              (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun j hj =>
              Finset.sum_le_sum fun idx hidx => hhit_le p hp j hj idx hidx
        _ = ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
              ∑ p ∈ Pfin, (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun idx _ => Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun idx hidx =>
            Finset.sum_le_sum fun tv htv => hcol_le j hj idx hidx tv htv
    have hcard_inner : (∑ idx ∈ Finset.range (k + 1), (I idx).card) = (k + 1) * (k + 2) := by
      have hstep (idx : ℕ) : (I idx).card = 2 * (idx + 1) := by
        rw [Nat.card_Icc]
        unfold hofIntervalLo hofIntervalHi
        have : ((2 * k + 3) * (idx + 1) + k + 1) + 1 =
            2 * (idx + 1) + ((2 * k + 1) * (idx + 1) + k + 2) := by ring
        omega
      have htwo : ∀ N : ℕ, (∑ idx ∈ Finset.range N, 2 * (idx + 1)) = N * (N + 1) := by
        intro N
        induction N with
        | zero => rfl
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      simpa only [hstep] using htwo (k + 1)
    have hsplit : (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
          (if hofM op j x = (tv : ℤ) then t else perWrong)) ≤
        (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
          (if hofM op j x = (tv : ℤ) then t else 0)) + J * ((k + 1) * (k + 2)) * perWrong := by
      have hper : (∑ _j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ _tv ∈ I idx,
          perWrong) = J * ((k + 1) * (k + 2)) * perWrong := by
        simp only [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, hcard_inner, Finset.card_range,
          mul_assoc]
      rw [← hper]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun idx _ =>
        Finset.sum_le_sum fun tv _ => by
          by_cases h : hofM op j x = (tv : ℤ) <;> simp [h]
    have hfirst : (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
        (if hofM op j x = (tv : ℤ) then t else 0)) ≤
        t * (IntThreshold.interpretation op x).toNat := by
      cases hx : IntThreshold.interpretation op x with
      | false =>
        simp only [Bool.toNat_false, mul_zero]
        refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun idx hidx =>
          Finset.sum_eq_zero fun tv htv => ite_eq_right fun hEq => ?_).le
        have hidx_lt := Finset.mem_range.mp hidx
        have htv_bnd := Finset.mem_Icc.mp htv
        have hA0 := hofA_downward op (Nat.zero_le j) x
          (hofM_eq_interval_implies_transition op j x (by omega) (by omega)
            htv_bnd.1 htv_bnd.2 hEq).1
        have hA0_neg := hofA_zero_le_of_false op x hx
        omega
      | true =>
        simp only [Bool.toNat_true, mul_one]
        obtain ⟨j0, hj0, v0, hv01, hv02, t0, ht01, ht02, hM0⟩ :=
          hofTransition_exists_of_true op hB x hx
        have huniq (j : ℕ) (idx : ℕ) (hidx : idx ∈ Finset.range (k + 1)) (tv : ℕ) (htv : tv ∈ I idx)
            (hEq : hofM op j x = (tv : ℤ)) : j = j0 ∧ idx = v0 - 1 ∧ tv = t0 := by
          have hidx_lt := Finset.mem_range.mp hidx
          obtain ⟨rj, rv, rt⟩ := hofTransition_unique op x ⟨by omega, by omega⟩ ⟨hv01, hv02⟩
            (Finset.mem_Icc.mp htv) ⟨ht01, ht02⟩ hEq hM0
          exact ⟨rj, by omega, rt⟩
        rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_range.mpr hj0),
          Finset.sum_eq_single_of_mem (v0 - 1) (Finset.mem_range.mpr (by omega)),
          Finset.sum_eq_single_of_mem t0
            (by
              rw [show I (v0 - 1) = Finset.Icc (hofIntervalLo k v0) (hofIntervalHi k v0) by
                simp only [I, Nat.sub_add_cancel hv01]]
              exact Finset.mem_Icc.mpr ⟨ht01, ht02⟩)]
        · simp [hM0]
        · exact fun tv htv hne => ite_eq_right fun hEq =>
            hne (huniq j0 (v0 - 1) (Finset.mem_range.mpr (by omega)) tv htv hEq).2.2
        · exact fun idx hidx hne => Finset.sum_eq_zero fun tv htv =>
            ite_eq_right fun hEq => hne (huniq j0 idx hidx tv htv hEq).2.1
        · exact fun j _ hne => Finset.sum_eq_zero fun idx hidx => Finset.sum_eq_zero fun tv htv =>
            ite_eq_right fun hEq => hne (huniq j idx hidx tv htv hEq).1
    exact (hH_swap.trans hsplit).trans (Nat.add_le_add_right hfirst _)

/-! ### 3. Adversarial signed-perturbation invariance and `O(d)`-degree precision schedule -/

/-- **Adversarial signed-perturbation invariance over `ℤ`:** if `t ≥ 2 * W * E + 1` and each
perturbed coordinate `i` satisfies `t * y_i ≤ z_i ≤ t * y_i + E` while exact coordinates satisfy
`z_i = t * y_i`, and the total `ℓ₁`-weight on perturbed coordinates is at most `W`, then shifting
the scaled threshold `t * θ` down by `W * E` preserves the exact integer threshold predicate
regardless of the signs of `α i`. -/
theorem signed_perturbation_threshold_iff {k t W E : ℕ} {α : Fin k → ℤ} {θ : ℤ}
    {y : BitString k} {z : Fin k → ℤ} {perturbed : Fin k → Bool}
    (ht : 2 * W * E + 1 ≤ t)
    (hW : (∑ i : Fin k, if perturbed i then (α i).natAbs else 0) ≤ W)
    (hz : ∀ i : Fin k,
      if perturbed i then
        (t : ℤ) * ((y i).toNat : ℤ) ≤ z i ∧ z i ≤ (t : ℤ) * ((y i).toNat : ℤ) + (E : ℤ)
      else z i = (t : ℤ) * ((y i).toNat : ℤ)) :
    ((t : ℤ) * θ - (W : ℤ) * (E : ℤ) ≤ ∑ i : Fin k, α i * z i) ↔
      (θ ≤ ∑ i : Fin k, α i * ((y i).toNat : ℤ)) := by
  let e : Fin k → ℤ := fun i => z i - (t : ℤ) * ((y i).toNat : ℤ)
  have hsum : (∑ i : Fin k, α i * z i) =
      (t : ℤ) * (∑ i : Fin k, α i * ((y i).toNat : ℤ)) + ∑ i : Fin k, α i * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [e]; ring
  have herr_bnd :
      -((W : ℤ) * (E : ℤ)) ≤ ∑ i : Fin k, α i * e i ∧
        (∑ i : Fin k, α i * e i) ≤ (W : ℤ) * (E : ℤ) := by
    have hitem : ∀ i : Fin k,
        -(((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) ≤ α i * e i ∧
          α i * e i ≤ (((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) := by
      intro i
      have hzi := hz i
      by_cases hp : perturbed i = true
      · simp only [hp, ↓reduceIte] at hzi ⊢
        have he1 : 0 ≤ e i := by dsimp only [e]; omega
        have he2 : e i ≤ (E : ℤ) := by dsimp only [e]; omega
        have ha1 : -((α i).natAbs : ℤ) ≤ α i := by omega
        have ha2 : α i ≤ ((α i).natAbs : ℤ) := by omega
        constructor <;> nlinarith
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, neg_zero] at hzi ⊢
        have he0 : e i = 0 := by dsimp only [e]; omega
        rw [he0, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
    have hWZ : ((∑ i : Fin k, if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) ≤ (W : ℤ) := by
      exact_mod_cast hW
    have hE0 : (0 : ℤ) ≤ (E : ℤ) := Nat.cast_nonneg E
    constructor
    · calc -((W : ℤ) * (E : ℤ))
          ≤ -(((∑ i : Fin k, if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) := by
            nlinarith
        _ = ∑ i : Fin k, -(((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) := by
            rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ ≤ ∑ i : Fin k, α i * e i := Finset.sum_le_sum fun i _ => (hitem i).1
    · calc ∑ i : Fin k, α i * e i
          ≤ ∑ i : Fin k, (((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) :=
            Finset.sum_le_sum fun i _ => (hitem i).2
        _ = ((∑ i : Fin k, if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ) := by
            rw [Nat.cast_sum, Finset.sum_mul]
        _ ≤ (W : ℤ) * (E : ℤ) := by nlinarith
  have htZ : 2 * (W : ℤ) * (E : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast ht
  rw [hsum]
  constructor <;> intro h <;> nlinarith

/-- Top-down layer precision schedule `t_{d - r}` indexed by distance `r` from the top layer `d`:
each step multiplies by a single quasilinear factor `O(K * E * log(...))`, giving linear `O(d)`
degree in `(K, B)` rather than `Θ(2 ^ d)`. -/
private def hofLayerPrecision (K E : ℕ) : ℕ → ℕ
  | 0 => E + 1
  | r + 1 =>
    let t := hofLayerPrecision K E r
    let W := K * hofChebyshevBound (hofPrimeFloor K + t)
    max (E + 1) (2 * W * E + 1)

/-- Maximum per-gate bottom `ℓ₁`-weight cap at distance `r` from the top layer `d`. -/
private def hofLayerWeightCap (K E r : ℕ) : ℕ :=
  K * hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E r)

/-- Maximum single-prime false-positive collision bound across all gates of an `IntThreshold`
circuit. -/
def intThresholdMaxCollision {n m : ℕ} (C : Circuit IntThreshold.signature n m) : ℕ :=
  (List.ofFn fun g : Fin C.size =>
    hofCollisionBound (C.program.lines g).op.arity (intThresholdMaxBitWidth C)).foldl max 0

/-- Explicit polynomial upper bound on `intThresholdMaxCollision C` in terms of
`K = intThresholdMaxFanIn C` and `B = intThresholdMaxBitWidth C`. -/
theorem intThresholdMaxCollision_le {n m : ℕ} (C : Circuit IntThreshold.signature n m) :
    let K := intThresholdMaxFanIn C
    let B := intThresholdMaxBitWidth C
    intThresholdMaxCollision C ≤ (B + 3 * K + 7) * ((K + 1) * (K + 2)) * (B + 5 * K + 14) := by
  intro K B
  refine foldl_max_le_of_forall (Nat.zero_le _) fun x hx => ?_
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hx
  have hk : (C.program.lines g).op.arity ≤ K := arity_le_intThresholdMaxFanIn C g
  dsimp only [hofCollisionBound, hofLogBound, hofShiftCount]
  have hlog1 : Nat.log 2 (3 * (C.program.lines g).op.arity + 6) ≤ 3 * K + 6 :=
    (Nat.log_le_self 2 _).trans (by omega)
  have hsh : B + Nat.log 2 (3 * (C.program.lines g).op.arity + 6) + 1 ≤ B + 3 * K + 7 := by omega
  have hlog2 : Nat.log 2 (((C.program.lines g).op.arity + 3) ^ 2) ≤ 2 * (K + 3) := by
    have hpow : ((C.program.lines g).op.arity + 3) ^ 2 < 2 ^ (2 * (K + 3)) := by
      have h1 : (C.program.lines g).op.arity + 3 < 2 ^ (K + 3) :=
        lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := K + 3))
      calc ((C.program.lines g).op.arity + 3) ^ 2
          < (2 ^ (K + 3)) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
        _ = 2 ^ (2 * (K + 3)) := by rw [← pow_mul, mul_comm]
    have hlt := (Nat.log_lt_of_lt_pow (by positivity) hpow)
    omega
  have hdiv : (B + Nat.log 2 (3 * (C.program.lines g).op.arity + 6) + 1 +
      Nat.log 2 (((C.program.lines g).op.arity + 3) ^ 2) + 1) /
      max 1 (Nat.log 2 (hofPrimeFloor (C.program.lines g).op.arity + 1)) ≤ B + 5 * K + 14 :=
    (Nat.div_le_self _ _).trans (by omega)
  have hkk : ((C.program.lines g).op.arity + 1) * ((C.program.lines g).op.arity + 2) ≤
      (K + 1) * (K + 2) := Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul hsh hkk) hdiv

/-- Explicit `O(d)`-degree DAG gate-count upper bound for `compileIntThrDepth d`. -/
def hofDagSizeBound (d n s K B E : ℕ) : ℕ :=
  let J := hofShiftCount K B
  let tMax := hofLayerPrecision K E d
  n + 1 + s * (2 + 4 * tMax * J * (K + 1) ^ 2)

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) upper bound for
`compileIntThrDepth d`. -/
def hofDagWireBound (d n s K B E : ℕ) : ℕ :=
  let J := hofShiftCount K B
  let tMax := hofLayerPrecision K E d
  let pMax := hofChebyshevBound (hofPrimeFloor K + tMax)
  let gateFanIn := max 1 (2 * K * pMax * tMax * J * (K + 1) ^ 2)
  n + (2 * tMax * J * (K + 1) ^ 2) +
    s * (4 * tMax * J * (K + 1) ^ 2 * (1 + gateFanIn))

private theorem nat_log_two_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hlt : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; congr 1; omega
  have := Nat.log_lt_of_lt_pow (Nat.mul_pos ha hb).ne' hlt
  omega

private theorem nat_log_two_pow_le (a e : ℕ) :
    Nat.log 2 (a ^ e) ≤ e * (Nat.log 2 a + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · cases e with
    | zero => simp
    | succ e' => simp
  have hlt : a ^ e < 2 ^ (e * (Nat.log 2 a + 1) + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    calc a ^ e ≤ (2 ^ (Nat.log 2 a + 1)) ^ e := Nat.pow_le_pow_left h1.le e
      _ = 2 ^ (e * (Nat.log 2 a + 1)) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (e * (Nat.log 2 a + 1) + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have := Nat.log_lt_of_lt_pow (Nat.pow_pos ha).ne' hlt
  omega

private theorem hofChebyshevBound_step_le {K M C e t : ℕ} (hKM : K + 2 ≤ M)
    (ht : t ≤ C * M ^ e) (he : 2 ≤ e) :
    hofChebyshevBound (hofPrimeFloor K + t) ≤ (C + 4) * (2 * C + 2 * e + 14) * M ^ (e + 1) := by
  have hM_pos : 0 < M := by omega
  have hMpow_ge : M ^ 2 ≤ M ^ e := Nat.pow_le_pow_right hM_pos he
  have hF : hofPrimeFloor K ≤ 3 * M ^ 2 := by
    dsimp only [hofPrimeFloor]
    have h1 : 2 * K + 5 ≤ 3 * M := by omega
    have h2 : K + 1 ≤ M := by omega
    calc (2 * K + 5) * (K + 1) ≤ (3 * M) * M := Nat.mul_le_mul h1 h2
      _ = 3 * M ^ 2 := by ring
  have hm_le : hofPrimeFloor K + t + 1 ≤ (C + 4) * M ^ e := by
    have h1le : 1 ≤ M ^ e := Nat.one_le_pow _ _ hM_pos
    calc hofPrimeFloor K + t + 1
        ≤ 3 * M ^ 2 + C * M ^ e + M ^ e := by omega
      _ ≤ 3 * M ^ e + C * M ^ e + M ^ e := by omega
      _ = (C + 4) * M ^ e := by ring
  have hlog_le : 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4 ≤ (2 * C + 2 * e + 14) * M := by
    have hlm := Nat.log_mono_right (b := 2) hm_le
    have hmul := nat_log_two_mul_le (C + 4) (M ^ e)
    have hpow := nat_log_two_pow_le M e
    have hlC : Nat.log 2 (C + 4) ≤ C + 4 := Nat.log_le_self 2 _
    have hlM : Nat.log 2 M + 1 ≤ M := by
      have := Nat.log_lt_self 2 (by omega : M ≠ 0)
      omega
    have hterm : e * (Nat.log 2 M + 1) ≤ e * M := Nat.mul_le_mul_left _ hlM
    have hconst : 2 * (C + 4) + 6 ≤ (2 * C + 14) * M := by nlinarith
    calc 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4
        ≤ 2 * (Nat.log 2 (C + 4) + Nat.log 2 (M ^ e) + 1) + 4 := by omega
      _ ≤ 2 * (C + 4 + e * M + 1) + 4 := by omega
      _ = (2 * (C + 4) + 6) + (2 * e) * M := by ring
      _ ≤ (2 * C + 14) * M + (2 * e) * M := by omega
      _ = (2 * C + 2 * e + 14) * M := by ring
  dsimp only [hofChebyshevBound]
  calc (hofPrimeFloor K + t + 1) * (2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4)
      ≤ ((C + 4) * M ^ e) * ((2 * C + 2 * e + 14) * M) := Nat.mul_le_mul hm_le hlog_le
    _ = (C + 4) * (2 * C + 2 * e + 14) * M ^ (e + 1) := by rw [pow_succ]; ring

/-- `hofLayerPrecision K E r` grows at most as `O((K + E + 2) ^ (3 * r + 2))` for each fixed
layer index `r`. -/
private theorem hofLayerPrecision_le_linear_deg (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ K E : ℕ, hofLayerPrecision K E r ≤ C * (K + E + 2) ^ (3 * r + 2) := by
  induction r with
  | zero =>
    refine ⟨1, le_rfl, fun K E => ?_⟩
    dsimp only [hofLayerPrecision]
    have h1 : E + 1 ≤ K + E + 2 := by omega
    have h2 : K + E + 2 ≤ (K + E + 2) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    simpa only [Nat.mul_zero, zero_add, one_mul] using h1.trans h2
  | succ r ih =>
    obtain ⟨C, _, hC⟩ := ih
    refine ⟨2 * (C + 4) * (2 * C + 6 * r + 18) + 1, by omega, fun K E => ?_⟩
    set M := K + E + 2
    have hM_pos : 0 < M := by omega
    set t := hofLayerPrecision K E r
    have hcheb : hofChebyshevBound (hofPrimeFloor K + t) ≤
        (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * r + 3) := by
      have h := hofChebyshevBound_step_le (K := K) (M := M) (C := C) (e := 3 * r + 2) (t := t)
        (by omega) (hC K E) (by omega)
      have heq : 2 * C + 2 * (3 * r + 2) + 14 = 2 * C + 6 * r + 18 := by omega
      have hpeq : (3 * r + 2) + 1 = 3 * r + 3 := by omega
      simpa only [heq, hpeq] using h
    have hstep : 2 * (K * hofChebyshevBound (hofPrimeFloor K + t)) * E + 1 ≤
        (2 * (C + 4) * (2 * C + 6 * r + 18) + 1) * M ^ (3 * (r + 1) + 2) := by
      have hK : K ≤ M := by omega
      have hE : E ≤ M := by omega
      have h1pow : 1 ≤ M ^ (3 * (r + 1) + 2) := Nat.one_le_pow _ _ hM_pos
      have hKE : K * hofChebyshevBound (hofPrimeFloor K + t) * E ≤
          M * ((C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * r + 3)) * M :=
        Nat.mul_le_mul (Nat.mul_le_mul hK hcheb) hE
      have hexp : 2 * (M * ((C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * r + 3)) * M) =
          2 * (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * (r + 1) + 2) := by
        have hpow_eq : M * M ^ (3 * r + 3) * M = M ^ (3 * (r + 1) + 2) := by
          have : 3 * (r + 1) + 2 = (3 * r + 3) + 1 + 1 := by omega
          rw [this, pow_succ, pow_succ]; ring
        calc 2 * (M * ((C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * r + 3)) * M)
            = 2 * (C + 4) * (2 * C + 6 * r + 18) * (M * M ^ (3 * r + 3) * M) := by ring
          _ = 2 * (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * (r + 1) + 2) := by rw [hpow_eq]
      calc 2 * (K * hofChebyshevBound (hofPrimeFloor K + t)) * E + 1
          = 2 * (K * hofChebyshevBound (hofPrimeFloor K + t) * E) + 1 := by ring
        _ ≤ 2 * (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * (r + 1) + 2) +
              M ^ (3 * (r + 1) + 2) := by omega
        _ = (2 * (C + 4) * (2 * C + 6 * r + 18) + 1) * M ^ (3 * (r + 1) + 2) := by ring
    dsimp only [hofLayerPrecision]
    refine max_le ?_ hstep
    have hE1 : E + 1 ≤ M := by omega
    have hMle : M ≤ M ^ (3 * (r + 1) + 2) := Nat.le_self_pow (by omega) M
    have hcoeff : 1 ≤ 2 * (C + 4) * (2 * C + 6 * r + 18) + 1 := by omega
    calc E + 1 ≤ 1 * M ^ (3 * (r + 1) + 2) := by rw [one_mul]; exact hE1.trans hMle
      _ ≤ (2 * (C + 4) * (2 * C + 6 * r + 18) + 1) * M ^ (3 * (r + 1) + 2) :=
          Nat.mul_le_mul_right _ hcoeff

private theorem hofChebyshevBound_layerPrecision_le (d : ℕ) :
    ∃ Cp : ℕ, ∀ K E : ℕ,
      hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E d) ≤
        Cp * (K + E + 2) ^ (3 * d + 3) := by
  obtain ⟨Ct, _, hCt⟩ := hofLayerPrecision_le_linear_deg d
  refine ⟨(Ct + 4) * (2 * Ct + 2 * (3 * d + 2) + 14), fun K E => ?_⟩
  exact hofChebyshevBound_step_le (by omega) (hCt K E) (by omega)

/-- Explicit `O(d)`-degree polynomial upper bound on `hofDagSizeBound d n s K B E`. -/
theorem hofDagSizeBound_le_linear_deg (d : ℕ) :
    ∃ C : ℕ, ∀ n s K B E : ℕ,
      hofDagSizeBound d n s K B E ≤ C * (n + s + K + B + E + 2) ^ (3 * d + 6) := by
  obtain ⟨Ct, _, hCt⟩ := hofLayerPrecision_le_linear_deg d
  refine ⟨16 * Ct + 4, fun n s K B E => ?_⟩
  set M := n + s + K + B + E + 2
  have hM_pos : 0 < M := by omega
  have ht : hofLayerPrecision K E d ≤ Ct * M ^ (3 * d + 2) :=
    (hCt K E).trans (Nat.mul_le_mul_left Ct (Nat.pow_le_pow_left (by omega) _))
  have hJ : hofShiftCount K B ≤ 4 * M := by
    dsimp only [hofShiftCount]
    have := Nat.log_le_self 2 (3 * K + 6)
    omega
  have hK1 : K + 1 ≤ M := by omega
  have hs : s ≤ M := by omega
  have hterm : s * (4 * hofLayerPrecision K E d * hofShiftCount K B * (K + 1) ^ 2) ≤
      16 * Ct * M ^ (3 * d + 6) := by
    have hpow : M * M ^ (3 * d + 2) * M * M ^ 2 = M ^ (3 * d + 6) := by
      have : 3 * d + 6 = (3 * d + 2) + 1 + 1 + 2 := by omega
      rw [this, pow_add, pow_succ, pow_succ]; ring
    calc s * (4 * hofLayerPrecision K E d * hofShiftCount K B * (K + 1) ^ 2)
        ≤ M * (4 * (Ct * M ^ (3 * d + 2)) * (4 * M) * M ^ 2) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hJ) (Nat.pow_le_pow_left hK1 2))
      _ = 16 * Ct * (M * M ^ (3 * d + 2) * M * M ^ 2) := by ring
      _ = 16 * Ct * M ^ (3 * d + 6) := by rw [hpow]
  have hlin : n + 1 + 2 * s ≤ 4 * M ^ (3 * d + 6) := by
    have hMle : M ≤ M ^ (3 * d + 6) := Nat.le_self_pow (by omega) M
    calc n + 1 + 2 * s ≤ 4 * M := by omega
      _ ≤ 4 * M ^ (3 * d + 6) := Nat.mul_le_mul_left 4 hMle
  dsimp only [hofDagSizeBound]
  calc n + 1 + s * (2 + 4 * hofLayerPrecision K E d * hofShiftCount K B * (K + 1) ^ 2)
      = (n + 1 + 2 * s) +
          s * (4 * hofLayerPrecision K E d * hofShiftCount K B * (K + 1) ^ 2) := by ring
    _ ≤ 4 * M ^ (3 * d + 6) + 16 * Ct * M ^ (3 * d + 6) := Nat.add_le_add hlin hterm
    _ = (16 * Ct + 4) * M ^ (3 * d + 6) := by ring

private theorem hofDagWireBound_alg {n s K t p J M Ct Cp d : ℕ}
    (hM_pos : 0 < M) (hn : n ≤ M) (hs : s ≤ M) (hK : K ≤ M) (hK1 : K + 1 ≤ M)
    (ht : t ≤ Ct * M ^ (3 * d + 2)) (hp : p ≤ Cp * M ^ (3 * d + 3)) (hJ : J ≤ 4 * M) :
    n + (2 * t * J * (K + 1) ^ 2) +
      s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2))) ≤
      (1 + 8 * Ct + 16 * Ct * (2 + 8 * Cp * Ct)) * M ^ (9 * d + 15) := by
  have hgate : max 1 (2 * K * p * t * J * (K + 1) ^ 2) ≤
      (1 + 8 * Cp * Ct) * M ^ (6 * d + 9) := by
    refine max_le ?_ ?_
    · calc 1 = 1 * 1 := rfl
        _ ≤ (1 + 8 * Cp * Ct) * M ^ (6 * d + 9) :=
            Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ hM_pos)
    · have hpow : M * M ^ (3 * d + 3) * M ^ (3 * d + 2) * M * M ^ 2 = M ^ (6 * d + 9) := by
        rw [← pow_succ', ← pow_add, ← pow_succ, ← pow_add]; congr 1; omega
      calc 2 * K * p * t * J * (K + 1) ^ 2
          ≤ 2 * M * (Cp * M ^ (3 * d + 3)) * (Ct * M ^ (3 * d + 2)) * (4 * M) * M ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left 2 hK) hp) ht) hJ) (Nat.pow_le_pow_left hK1 2)
        _ = 8 * Cp * Ct * (M * M ^ (3 * d + 3) * M ^ (3 * d + 2) * M * M ^ 2) := by ring
        _ = 8 * Cp * Ct * M ^ (6 * d + 9) := by rw [hpow]
        _ ≤ (1 + 8 * Cp * Ct) * M ^ (6 * d + 9) := Nat.mul_le_mul_right _ (by omega)
  have h1g : 1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2) ≤
      (2 + 8 * Cp * Ct) * M ^ (6 * d + 9) := by
    calc 1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2)
        ≤ M ^ (6 * d + 9) + (1 + 8 * Cp * Ct) * M ^ (6 * d + 9) :=
          Nat.add_le_add (Nat.one_le_pow _ _ hM_pos) hgate
      _ = (2 + 8 * Cp * Ct) * M ^ (6 * d + 9) := by ring
  have hmid : 2 * t * J * (K + 1) ^ 2 ≤ 8 * Ct * M ^ (9 * d + 15) := by
    have hpow : M ^ (3 * d + 2) * M * M ^ 2 ≤ M ^ (9 * d + 15) := by
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right hM_pos (by omega)
    calc 2 * t * J * (K + 1) ^ 2
        ≤ 2 * (Ct * M ^ (3 * d + 2)) * (4 * M) * M ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht) hJ)
            (Nat.pow_le_pow_left hK1 2)
      _ = 8 * Ct * (M ^ (3 * d + 2) * M * M ^ 2) := by ring
      _ ≤ 8 * Ct * M ^ (9 * d + 15) := Nat.mul_le_mul_left _ hpow
  have hbig : s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2))) ≤
      16 * Ct * (2 + 8 * Cp * Ct) * M ^ (9 * d + 15) := by
    have hpow : M * M ^ (3 * d + 2) * M * M ^ 2 * M ^ (6 * d + 9) = M ^ (9 * d + 15) := by
      rw [← pow_succ', ← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
    calc s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2)))
        ≤ M * (4 * (Ct * M ^ (3 * d + 2)) * (4 * M) * M ^ 2 *
            ((2 + 8 * Cp * Ct) * M ^ (6 * d + 9))) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hJ)
            (Nat.pow_le_pow_left hK1 2)) h1g)
      _ = 16 * Ct * (2 + 8 * Cp * Ct) *
            (M * M ^ (3 * d + 2) * M * M ^ 2 * M ^ (6 * d + 9)) := by ring
      _ = 16 * Ct * (2 + 8 * Cp * Ct) * M ^ (9 * d + 15) := by rw [hpow]
  have hn_le : n ≤ 1 * M ^ (9 * d + 15) := by
    rw [one_mul]; exact hn.trans (Nat.le_self_pow (by omega) M)
  calc n + (2 * t * J * (K + 1) ^ 2) +
        s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2)))
      ≤ 1 * M ^ (9 * d + 15) + 8 * Ct * M ^ (9 * d + 15) +
          16 * Ct * (2 + 8 * Cp * Ct) * M ^ (9 * d + 15) :=
        Nat.add_le_add (Nat.add_le_add hn_le hmid) hbig
    _ = (1 + 8 * Ct + 16 * Ct * (2 + 8 * Cp * Ct)) * M ^ (9 * d + 15) := by ring

/-- Explicit `O(d)`-degree polynomial upper bound on `hofDagWireBound d n s K B E`. -/
theorem hofDagWireBound_le_linear_deg (d : ℕ) :
    ∃ C : ℕ, ∀ n s K B E : ℕ,
      hofDagWireBound d n s K B E ≤ C * (n + s + K + B + E + 2) ^ (9 * d + 15) := by
  obtain ⟨Ct, _, hCt⟩ := hofLayerPrecision_le_linear_deg d
  obtain ⟨Cp, hCp⟩ := hofChebyshevBound_layerPrecision_le d
  refine ⟨1 + 8 * Ct + 16 * Ct * (2 + 8 * Cp * Ct), fun n s K B E => ?_⟩
  have ht : hofLayerPrecision K E d ≤ Ct * (n + s + K + B + E + 2) ^ (3 * d + 2) :=
    (hCt K E).trans (Nat.mul_le_mul_left Ct (Nat.pow_le_pow_left (by omega) _))
  have hp : hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E d) ≤
      Cp * (n + s + K + B + E + 2) ^ (3 * d + 3) :=
    (hCp K E).trans (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (by omega) _))
  have hJ : hofShiftCount K B ≤ 4 * (n + s + K + B + E + 2) := by
    dsimp only [hofShiftCount]
    have := Nat.log_le_self 2 (3 * K + 6); omega
  dsimp only [hofDagWireBound]
  exact hofDagWireBound_alg (by omega) (by omega) (by omega) (by omega) (by omega) ht hp hJ

private theorem polynomiallyBounded_hofDag_of_linear_deg {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {e : ℕ}
    (hle : ∃ C, ∀ n s K B E, f n s K B E ≤ C * (n + s + K + B + E + 2) ^ e)
    {fn fs fK fB fE : ℕ → ℕ} (hn : PolynomiallyBounded fn) (hs : PolynomiallyBounded fs)
    (hK : PolynomiallyBounded fK) (hB : PolynomiallyBounded fB) (hE : PolynomiallyBounded fE) :
    PolynomiallyBounded fun m => f (fn m) (fs m) (fK m) (fB m) (fE m) := by
  obtain ⟨C, hC⟩ := hle
  have hdom : PolynomiallyBounded fun m =>
      C * (fn m + fs m + fK m + fB m + fE m + 2) ^ e :=
    (PolynomiallyBounded.const C).mul
      (((((hn.add hs).add hK).add hB).add hE).add (PolynomiallyBounded.const 2) |>.pow _)
  exact hdom.mono_of_le fun m => hC (fn m) (fs m) (fK m) (fB m) (fE m)

/-- For every fixed depth `d`, `hofDagSizeBound d` is polynomially bounded whenever its five
circuit parameters are. -/
@[fun_prop]
theorem polynomiallyBounded_hofDagSizeBound (d : ℕ) {fn fs fK fB fE : ℕ → ℕ}
    (hn : PolynomiallyBounded fn) (hs : PolynomiallyBounded fs)
    (hK : PolynomiallyBounded fK) (hB : PolynomiallyBounded fB) (hE : PolynomiallyBounded fE) :
    PolynomiallyBounded fun m => hofDagSizeBound d (fn m) (fs m) (fK m) (fB m) (fE m) := by
  exact polynomiallyBounded_hofDag_of_linear_deg (hofDagSizeBound_le_linear_deg d) hn hs hK hB hE

/-- For every fixed depth `d`, `hofDagWireBound d` is polynomially bounded whenever its five
circuit parameters are. -/
@[fun_prop]
theorem polynomiallyBounded_hofDagWireBound (d : ℕ) {fn fs fK fB fE : ℕ → ℕ}
    (hn : PolynomiallyBounded fn) (hs : PolynomiallyBounded fs)
    (hK : PolynomiallyBounded fK) (hB : PolynomiallyBounded fB) (hE : PolynomiallyBounded fE) :
    PolynomiallyBounded fun m => hofDagWireBound d (fn m) (fs m) (fK m) (fB m) (fE m) := by
  exact polynomiallyBounded_hofDag_of_linear_deg (hofDagWireBound_le_linear_deg d) hn hs hK hB hE

/-! ### 4. Executable DAG-shared depth-`d` Hofmeister compiler -/

/-- Maximum bit-width across a raw `IntThreshold` gate list. -/
private def hofRawMaxBitWidth (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (intThresholdBitWidth g.fst)) 0

/-- Maximum arity across a raw `IntThreshold` gate list. -/
private def hofRawMaxFanIn (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc g.fst.arity) 0

/-- Maximum collision bound `hofCollisionBound g.arity B` across a raw gate list. -/
private def hofRawMaxCollision (B : ℕ) (gates : List (IntThreshold.Op × List ℕ)) : ℕ :=
  gates.foldl (fun acc g => max acc (hofCollisionBound g.fst.arity B)) 0

/-- Prefix sums starting at `start` of a list of block lengths. -/
private def hofPrefixSums (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | sz :: rest => start :: hofPrefixSums (start + sz) rest

/-- Emit a single unweighted `.threshold` gate implementing `∑ i, α_i * y_{ws[i]} ≥ θ` at layer
`ℓ ≥ 1`, reading exact literal pairs from `exactTab` for depth `≤ ℓ - 2` and precision-`tPrev`
bundles from `bundleTab` for depth `ℓ - 1`. -/
private def hofEmitSignedGate (ℓ tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (ws : List ℕ) (weights : List ℤ) (θ : ℤ) :
    Threshold.Op × List ℕ :=
  let pairs := ws.zip weights
  let allWires : List ℕ :=
    pairs.flatMap fun p =>
      let u := p.fst
      let α := p.snd
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := bundleTab.getD u (0, 0)
        let base := b.fst
        let off := b.snd
        let lane :=
          if 0 ≤ α then (List.range (2 * off)).map fun idx => base + 2 * idx
          else (List.range (2 * off)).map fun idx => base + 2 * idx + 1
        (List.replicate α.natAbs lane).flatten
      else
        let ex := exactTab.getD u (0, 0)
        let w : ℤ := (tPrev : ℤ) * α
        if 0 ≤ w then List.replicate w.natAbs ex.fst
        else List.replicate w.natAbs ex.snd
  let adj : ℤ :=
    (pairs.map fun p =>
      let u := p.fst
      let α := p.snd
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let off := (bundleTab.getD u (0, 0)).snd
        ((α.natAbs * off : ℕ) : ℤ)
      else
        let w : ℤ := (tPrev : ℤ) * α
        if 0 ≤ w then 0 else (w.natAbs : ℤ)).sum
  let M := allWires.length
  let rhs : ℤ := (tPrev : ℤ) * θ - (errMargin : ℤ) + adj
  let cutoff : ℕ :=
    if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat
  (.threshold M cutoff, allWires)

/-- Emit the `4 * t * J * (k + 1) ^ 2` dual-pair unweighted `.threshold` gates for a single
`IntThreshold` gate at layer `ℓ`. -/
private def hofEmitGateBundle (ℓ B t tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    List (Threshold.Op × List ℕ) :=
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let c0 := hofCoeff0 k op.bias
  let cw := List.ofFn fun i => hofCoeffW k (op.weight i)
  P.flatMap fun (p : ℕ) =>
    (List.range J).flatMap fun (j : ℕ) =>
      let r0 : ℕ := (hofMixedCoeff k c0 j % (p : ℤ)).toNat
      let posW : List ℤ := cw.map fun c => ((hofMixedCoeff k c j % (p : ℤ)).toNat : ℤ)
      let negW : List ℤ := posW.map fun r => -r
      (List.range (k + 1)).flatMap fun (idx : ℕ) =>
        let v : ℕ := idx + 1
        let lo : ℕ := hofIntervalLo k v
        let hi : ℕ := hofIntervalHi k v
        (List.range (k + 1)).flatMap fun (q : ℕ) =>
          let qpLo : ℕ := q * p + lo
          let qpHi : ℕ := q * p + hi
          let θPos : ℤ := (qpLo : ℤ) - (r0 : ℤ)
          let θNeg : ℤ := (r0 : ℤ) - (qpHi : ℤ)
          [hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW θPos,
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW (1 - θPos),
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws negW θNeg,
           hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws posW (1 - θNeg)]

/-- Mutable layer-by-layer compilation state across layers `0, 1, …, d`. -/
private structure HofLayerState where
  /-- Accumulated unweighted `Threshold` gates emitted so far. -/
  accGates : List (Threshold.Op × List ℕ)
  /-- Exact `(posWire, negWire)` literal pair for each original wire `u < n + s`. -/
  exactTab : List (ℕ × ℕ)
  /-- Layer-`ℓ` bundle descriptor `(baseWire, offset)` for each original wire `u < n + s`. -/
  bundleTab : List (ℕ × ℕ)

/-- Emit one parallel threshold layer `ℓ` (`1 ≤ ℓ ≤ d`): skip-wire exact collapse pairs for
depth-`(ℓ - 1)` gates (when `2 ≤ ℓ`) together with precision-`tCur` Hofmeister bundles for all
depth-`ℓ` gates. -/
private def hofEmitLayer (n B E ℓ tCur tPrev errMargin : ℕ)
    (gates : List (IntThreshold.Op × List ℕ)) (depthTab : List ℕ)
    (st : HofLayerState) : HofLayerState :=
  let s := gates.length
  let startCollapse := n + st.accGates.length
  let collapseBlocks : List (List (Threshold.Op × List ℕ)) :=
    (List.range s).map fun g =>
      let u := n + g
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := st.bundleTab.getD u (0, 0)
        let base := b.fst
        let off := b.snd
        let posWires := (List.range (2 * off)).map fun idx => base + 2 * idx
        let negWires := (List.range (2 * off)).map fun idx => base + 2 * idx + 1
        [(.threshold (2 * off) (off + E + 1), posWires),
         (.threshold (2 * off) (off - E), negWires)]
      else []
  let collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  let collapseFlat := collapseBlocks.flatten
  let exactGatesPart : List (ℕ × ℕ) :=
    (List.range s).map fun g =>
      let u := n + g
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := collapseBases.getD g 0
        (b, b + 1)
      else st.exactTab.getD u (0, 0)
  let exactTab' := st.exactTab.take n ++ exactGatesPart
  let startBundle := startCollapse + collapseFlat.length
  let bundleBlocks : List (List (Threshold.Op × List ℕ)) :=
    gates.zipIdx.map fun ((op, ws), g) =>
      if depthTab.getD (n + g) 0 = ℓ then
        hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab st.exactTab st.bundleTab op ws
      else []
  let bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  let bundleFlat := bundleBlocks.flatten
  let bundleGatesPart : List (ℕ × ℕ) :=
    gates.zipIdx.map fun ((op, _), g) =>
      if depthTab.getD (n + g) 0 = ℓ then
        let k := op.arity
        (bundleBases.getD g 0, tCur * hofShiftCount k B * (k + 1) ^ 2)
      else (0, 0)
  let bundleTab' := List.replicate n (0, 0) ++ bundleGatesPart
  ⟨st.accGates ++ collapseFlat ++ bundleFlat, exactTab', bundleTab'⟩

/-- Emit layers `1, 2, …, m` of a depth-`d` compilation (`m ≤ d`). -/
private def hofEmitLayers (d n K B E : ℕ) (gates : List (IntThreshold.Op × List ℕ))
    (depthTab : List ℕ) : ℕ → HofLayerState
  | 0 =>
    let initNot : List (Threshold.Op × List ℕ) := (List.range n).map fun i => (.not, [i])
    let initExact : List (ℕ × ℕ) :=
      (List.range n).map (fun i => (i, n + i)) ++ List.replicate gates.length (0, 0)
    let initBundle : List (ℕ × ℕ) := List.replicate (n + gates.length) (0, 0)
    ⟨initNot, initExact, initBundle⟩
  | m + 1 =>
    let prev := hofEmitLayers d n K B E gates depthTab m
    let ℓ := m + 1
    let tCur := hofLayerPrecision K E (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision K E (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap K E (d - ℓ) * E
    hofEmitLayer n B E ℓ tCur tPrev errMargin gates depthTab prev

/-- Raw circuit code emitted by the DAG-shared depth-`d` Hofmeister compiler. Falls back to the
1-gate constant `false` circuit `[(.threshold 0 1, [])]` on depth `> d`. -/
private def compileIntThrCode (d n : ℕ) (gates : List (IntThreshold.Op × List ℕ)) (outs : List ℕ) :
    List (Threshold.Op × List ℕ) × List ℕ :=
  let depthTab := Circuit.rawDepthTable (σ := IntThreshold.signature) n gates
  let outWire := outs.getD 0 0
  let outDepth := depthTab.getD outWire 0
  if d < outDepth then
    ([(.threshold 0 1, [])], [n])
  else if outDepth = 0 then
    if outWire < n then ([], [outWire]) else ([(.threshold 0 1, [])], [n])
  else
    let B := hofRawMaxBitWidth gates
    let K := hofRawMaxFanIn gates
    let E := hofRawMaxCollision B gates
    let st := hofEmitLayers d n K B E gates depthTab d
    if outDepth = d then
      let b := st.bundleTab.getD outWire (0, 0)
      let base := b.fst
      let off := b.snd
      let posWires := (List.range (2 * off)).map fun idx => base + 2 * idx
      let finalGate : Threshold.Op × List ℕ := (.threshold (2 * off) (off + E + 1), posWires)
      (st.accGates ++ [finalGate], [n + st.accGates.length])
    else
      let ex := st.exactTab.getD outWire (0, 0)
      (st.accGates, [ex.fst])

/-! #### Metadata, prefix-sum, and layer-invariant proofs for `compileIntThrDepth` -/

private theorem foldl_max_map {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => max acc (f x)) init = (l.map f).foldl max init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons, List.map_cons, ih]

private theorem hofRawMaxBitWidth_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxBitWidth c.code.1 = intThresholdMaxBitWidth c := by
  unfold hofRawMaxBitWidth intThresholdMaxBitWidth
  rw [foldl_max_map]
  change ((c.program.code.map fun g => intThresholdBitWidth g.1).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]
  rfl

private theorem hofRawMaxFanIn_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxFanIn c.code.1 = intThresholdMaxFanIn c := by
  unfold hofRawMaxFanIn intThresholdMaxFanIn
  rw [foldl_max_map]
  change ((c.program.code.map fun g => g.1.arity).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]
  rfl

private theorem hofRawMaxCollision_eq {n m : ℕ} (c : Circuit IntThreshold.signature n m) :
    hofRawMaxCollision (hofRawMaxBitWidth c.code.1) c.code.1 = intThresholdMaxCollision c := by
  unfold hofRawMaxCollision intThresholdMaxCollision
  rw [foldl_max_map, hofRawMaxBitWidth_eq c]
  change ((c.program.code.map fun g =>
    hofCollisionBound g.1.arity (intThresholdMaxBitWidth c)).foldl max 0) = _
  rw [Program.code_eq_ofFn_lines, List.map_ofFn]
  rfl

private theorem intThresholdBitWidth_le_hofRawMaxBitWidth
    {gates : List (IntThreshold.Op × List ℕ)} {g : IntThreshold.Op × List ℕ} (hg : g ∈ gates) :
    intThresholdBitWidth g.1 ≤ hofRawMaxBitWidth gates := by
  unfold hofRawMaxBitWidth
  rw [foldl_max_map]
  exact le_foldl_max_of_mem (List.mem_map_of_mem (f := fun g => intThresholdBitWidth g.1) hg)

private theorem arity_le_hofRawMaxFanIn
    {gates : List (IntThreshold.Op × List ℕ)} {g : IntThreshold.Op × List ℕ} (hg : g ∈ gates) :
    g.1.arity ≤ hofRawMaxFanIn gates := by
  unfold hofRawMaxFanIn
  rw [foldl_max_map]
  exact le_foldl_max_of_mem (List.mem_map_of_mem (f := fun g => g.1.arity) hg)

private theorem hofCollisionBound_le_hofRawMaxCollision (B : ℕ)
    {gates : List (IntThreshold.Op × List ℕ)} {op : IntThreshold.Op} {ws : List ℕ}
    (hg : (op, ws) ∈ gates) :
    hofCollisionBound op.arity B ≤ hofRawMaxCollision B gates := by
  unfold hofRawMaxCollision
  rw [foldl_max_map]
  exact le_foldl_max_of_mem (a := hofCollisionBound op.arity B)
    (List.mem_map.mpr ⟨(op, ws), hg, rfl⟩)

private theorem hofPrimeFloor_mono {a b : ℕ} (h : a ≤ b) : hofPrimeFloor a ≤ hofPrimeFloor b := by
  unfold hofPrimeFloor
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem hofChebyshevBound_mono {a b : ℕ} (h : a ≤ b) :
    hofChebyshevBound a ≤ hofChebyshevBound b := by
  unfold hofChebyshevBound
  exact Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))) 4)

private theorem hofShiftCount_mono {a b B : ℕ} (h : a ≤ b) :
    hofShiftCount a B ≤ hofShiftCount b B := by
  unfold hofShiftCount
  have := Nat.log_mono_right (b := 2) (show 3 * a + 6 ≤ 3 * b + 6 by omega)
  omega

private theorem hofLayerPrecision_ge (K E r : ℕ) : E + 1 ≤ hofLayerPrecision K E r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact le_max_left _ _

private theorem hofLayerPrecision_step_ge (K E r : ℕ) :
    2 * hofLayerWeightCap K E r * E + 1 ≤ hofLayerPrecision K E (r + 1) :=
  le_max_right _ _

private theorem hofLayerPrecision_mono_step (K E r : ℕ) :
    hofLayerPrecision K E r ≤ hofLayerPrecision K E (r + 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · induction r with
    | zero => simp [hofLayerPrecision]
    | succ r ih => simp [hofLayerPrecision]
  · rcases Nat.eq_zero_or_pos E with rfl | hE
    · induction r with
      | zero => simp [hofLayerPrecision]
      | succ r ih => simp [hofLayerPrecision]
    · set t := hofLayerPrecision K E r
      have hch : t ≤ hofChebyshevBound (hofPrimeFloor K + t) := by
        unfold hofChebyshevBound
        have h1 : 1 ≤ 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4 := by omega
        have h2 := Nat.le_mul_of_pos_right (hofPrimeFloor K + t + 1) h1
        omega
      have hW : t ≤ K * hofChebyshevBound (hofPrimeFloor K + t) :=
        hch.trans (Nat.le_mul_of_pos_left _ hK)
      have h2W : t ≤ 2 * (K * hofChebyshevBound (hofPrimeFloor K + t)) * E + 1 := by
        have hmul : K * hofChebyshevBound (hofPrimeFloor K + t) ≤
            (K * hofChebyshevBound (hofPrimeFloor K + t)) * E :=
          Nat.le_mul_of_pos_right _ hE
        have htE : t ≤ (K * hofChebyshevBound (hofPrimeFloor K + t)) * E := hW.trans hmul
        linarith
      exact h2W.trans (le_max_right _ _)

private theorem hofLayerPrecision_mono {K E r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hofLayerPrecision K E r₁ ≤ hofLayerPrecision K E r₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih => exact (ih (Nat.le_add_right r₁ m)).trans (hofLayerPrecision_mono_step K E (r₁ + m))

private theorem hofPrefixSums_length (start : ℕ) (ls : List ℕ) :
    (hofPrefixSums start ls).length = ls.length := by
  induction ls generalizing start with
  | nil => rfl
  | cons sz rest ih => simp only [hofPrefixSums, List.length_cons, ih]

private theorem hofPrefixSums_getD (start : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < ls.length) :
    (hofPrefixSums start ls).getD i 0 = start + (ls.take i).sum := by
  induction ls generalizing start i with
  | nil => simp at hi
  | cons sz rest ih =>
    cases i with
    | zero => simp [hofPrefixSums]
    | succ j =>
      simp only [hofPrefixSums, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (start + sz) (by simpa using hi)]
      omega

private theorem getElem?_flatten_block {α : Type*} (blocks : List (List α))
    {i r : ℕ} (hi : i < blocks.length) (hr : r < blocks[i].length) :
    blocks.flatten[((blocks.map List.length).take i).sum + r]? = some blocks[i][r] := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons blk rest ih =>
    cases i with
    | zero =>
      simp only [List.flatten_cons, List.map_cons, List.take_zero, List.sum_nil, zero_add,
        List.getElem_cons_zero] at hr ⊢
      rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    | succ j =>
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ] at hr ⊢
      have hle : blk.length ≤ blk.length + (((rest.map List.length).take j).sum + r) :=
        Nat.le_add_right _ _
      rw [Nat.add_assoc, List.getElem?_append_right hle, Nat.add_sub_cancel_left]
      exact ih (by simpa using hi) hr

private theorem eval_threshold_rawGate (ev : List Bool) (ws : List ℕ) (cutoff : ℕ) :
    Threshold.interpretation (.threshold ws.length cutoff)
      (fun a => ws[a.val]?.elim false (ev.getD · false)) =
      decide (cutoff ≤ (ws.map fun w => (ev.getD w false).toNat).sum) := by
  simp only [Threshold.interpretation_threshold, threshold_apply, BitString.weight_eq_sum_toNat]
  congr 2
  have hsum :
      (∑ a : Fin ws.length, (ws[a.val]?.elim false (ev.getD · false)).toNat) =
        (List.ofFn fun a : Fin ws.length => (ws[a.val]?.elim false (ev.getD · false)).toNat).sum :=
    List.sum_ofFn.symm
  rw [hsum]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < ws.length := by simpa using h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hi, Option.elim_some]

private theorem decide_cutoff_eq (M : ℕ) (rhs : ℤ) {s : ℕ} (hs : s ≤ M) :
    decide ((if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat) ≤ s) =
      decide (rhs ≤ (s : ℤ)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h1 h2
  · simp only [Nat.zero_le, true_iff]; omega
  · constructor <;> intro h <;> omega
  · have : (rhs.toNat : ℤ) = rhs := Int.toNat_of_nonneg (by omega)
    omega

private theorem sum_map_toNat_le_length (ev : List Bool) (ws : List ℕ) :
    (ws.map fun w => (ev.getD w false).toNat).sum ≤ ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases ev.getD w false
    · simp only [Bool.toNat_false, zero_add]; omega
    · simp only [Bool.toNat_true]; omega

private theorem sum_map_toNat_neg_pair (ev : List Bool) (base off : ℕ)
    (hneg : ∀ idx < 2 * off, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) :
    (((List.range (2 * off)).map fun idx => base + 2 * idx + 1).map fun w =>
        (ev.getD w false).toNat).sum +
      (((List.range (2 * off)).map fun idx => base + 2 * idx).map fun w =>
        (ev.getD w false).toNat).sum = 2 * off := by
  have haux : ∀ m,
      (∀ idx < m, ev.getD (base + 2 * idx + 1) false = !ev.getD (base + 2 * idx) false) →
      (((List.range m).map fun idx => base + 2 * idx + 1).map fun w =>
        (ev.getD w false).toNat).sum +
      (((List.range m).map fun idx => base + 2 * idx).map fun w =>
        (ev.getD w false).toNat).sum = m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append]
      have hlast := hm m (Nat.lt_succ_self m)
      have hih := ih fun idx hidx => hm idx (hidx.trans (Nat.lt_succ_self m))
      simp only [List.map_singleton, List.sum_singleton, hlast]
      cases ev.getD (base + 2 * m) false
      · simp only [Bool.not_false, Bool.toNat_true, Bool.toNat_false]; omega
      · simp only [Bool.not_true, Bool.toNat_false, Bool.toNat_true]; omega
  exact haux (2 * off) hneg

private theorem totalFanIn_eq_sum_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.totalFanIn = (c.code.1.map fun g => σ.Arity g.1).sum := by
  unfold Circuit.totalFanIn
  rw [Program.cost_eq_sum]
  change (∑ i : Fin c.size, σ.Arity (c.program.lines i).op) =
    (c.program.code.map fun g => σ.Arity g.1).sum
  rw [Program.code_eq_ofFn_lines, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem hofEmitSignedGate_props {n s K B E ℓ tPrev errMargin accLen : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {ws : List ℕ} {weights : List ℤ} {θ : ℤ} {ev orig : List Bool}
    (_hlen_ev : ev.length = n + accLen)
    (hws_len : ws.length = weights.length)
    (hws_lt : ∀ u ∈ ws, u < n + s)
    (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      let ex := exactTab.getD u (0, 0)
      ex.fst < n + accLen ∧ ex.snd < n + accLen ∧
      ev.getD ex.fst false = orig.getD u false ∧
      ev.getD ex.snd false = !orig.getD u false)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      let b := bundleTab.getD u (0, 0)
      b.fst + 4 * b.snd ≤ n + accLen ∧
      (∀ idx < 2 * b.snd, ev.getD (b.fst + 2 * idx + 1) false = !ev.getD (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * (orig.getD u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * (orig.getD u false).toNat + E) ∧
      b.snd ≤ tPrev * hofShiftCount K B * (K + 1) ^ 2) :
    let g := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws weights θ
    g.2.length = Threshold.signature.Arity g.1 ∧
    (∀ w ∈ g.2, w < n + accLen) ∧
    Threshold.thresholdCost g.1 = 1 ∧
    (∀ pMax : ℕ, (∀ α ∈ weights, α.natAbs ≤ pMax) →
      g.2.length ≤ ws.length * pMax *
        max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
    (∀ W : ℕ, (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0 ∨
        (2 ≤ ℓ ∧ errMargin = W * E ∧ 2 * W * E + 1 ≤ tPrev ∧
          (weights.map Int.natAbs).sum ≤ W)) →
      Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false)) =
        decide (θ ≤ ∑ i : Fin ws.length,
          weights.getD i.val 0 * ((orig.getD (ws.getD i.val 0) false).toNat : ℤ))) := by
  dsimp only [hofEmitSignedGate]
  set pairs := ws.zip weights
  let wireOf (p : ℕ × ℤ) : List ℕ :=
    if 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1 then
      let b := bundleTab.getD p.fst (0, 0)
      let lane := if 0 ≤ p.snd then (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx
        else (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1
      (List.replicate p.snd.natAbs lane).flatten
    else
      let ex := exactTab.getD p.fst (0, 0)
      let w : ℤ := (tPrev : ℤ) * p.snd
      if 0 ≤ w then List.replicate w.natAbs ex.fst else List.replicate w.natAbs ex.snd
  let adjOf (p : ℕ × ℤ) : ℤ :=
    if 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1 then
      ((p.snd.natAbs * (bundleTab.getD p.fst (0, 0)).snd : ℕ) : ℤ)
    else
      let w : ℤ := (tPrev : ℤ) * p.snd
      if 0 ≤ w then 0 else (w.natAbs : ℤ)
  set allWires : List ℕ := pairs.flatMap wireOf
  set adj : ℤ := (pairs.map adjOf).sum
  have hex_mem (p : ℕ × ℤ) (hp : p ∈ pairs) (hnot : ¬ (2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1)) :=
    hexact p.fst (hws_lt p.fst (List.of_mem_zip hp).1) (by
      have := hws_depth p.fst (List.of_mem_zip hp).1
      omega)
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hw
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · simp only [wireOf, hbun, and_self, ↓reduceIte, List.mem_flatten, List.mem_replicate] at hw'
      obtain ⟨_, ⟨_, rfl⟩, hwl⟩ := hw'
      have hbu := hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2
      split_ifs at hwl <;>
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hwl
        have := List.mem_range.mp hidx
        omega
    · have hex := hex_mem p hp hbun
      simp only [wireOf, hbun, ↓reduceIte] at hw'
      split_ifs at hw' <;>
      · rw [(List.mem_replicate.mp hw').2]
        first | exact hex.1 | exact hex.2.1
  · intro pMax hpMax
    rw [show allWires.length = (pairs.map fun p => (wireOf p).length).sum by
      dsimp only [allWires]
      rw [List.length_flatMap]]
    calc _ ≤ (pairs.map fun _ =>
              pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)).sum := by
          refine List.sum_le_sum fun p hp => ?_
          have hα := hpMax p.snd (List.of_mem_zip hp).2
          dsimp only [wireOf]
          by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
          · have hbu := (hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).2.2.2
            simp only [hbun, and_self, ↓reduceIte]
            split_ifs <;>
            · rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
                List.length_map, List.length_range]
              exact Nat.mul_le_mul hα
                ((show 2 * (bundleTab.getD p.fst (0, 0)).snd ≤
                  2 * tPrev * hofShiftCount K B * (K + 1) ^ 2 by nlinarith).trans
                  (le_max_right _ _))
          · simp only [hbun, ↓reduceIte]
            split_ifs <;>
            · rw [List.length_replicate, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
              exact Nat.mul_le_mul hα (le_max_left _ _)
      _ = ws.length * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2) := by
          simp [pairs, hws_len, List.map_const', mul_assoc]
  · intro W hW_cases
    rw [eval_threshold_rawGate,
      decide_cutoff_eq allWires.length _ (sum_map_toNat_le_length ev allWires)]
    let sigVal (u : ℕ) : ℤ :=
      if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
        let b := bundleTab.getD u (0, 0)
        (((List.range (2 * b.snd)).map fun idx =>
            (ev.getD (b.fst + 2 * idx) false).toNat).sum : ℤ) - (b.snd : ℤ)
      else (tPrev : ℤ) * ((orig.getD u false).toNat : ℤ)
    have hterm_eq (p : ℕ × ℤ) (hp : p ∈ pairs) :
        (((wireOf p).map fun w => (ev.getD w false).toNat).sum : ℤ) - adjOf p =
          p.snd * sigVal p.fst := by
      by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
      · have hbu := hbundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2
        simp only [wireOf, adjOf, sigVal, hbun, and_self, ↓reduceIte]
        by_cases hα : 0 ≤ p.snd
        · simp only [hα, ↓reduceIte, List.map_flatten, List.sum_flatten, List.map_replicate,
            List.sum_replicate, smul_eq_mul, Nat.cast_mul, List.map_map, Function.comp_def,
            Int.natAbs_of_nonneg hα]
          ring
        · have hnegSum := sum_map_toNat_neg_pair ev _ _ hbu.2.1
          simp only [hα, ↓reduceIte, List.map_flatten, List.sum_flatten, List.map_replicate,
            List.sum_replicate, smul_eq_mul, Nat.cast_mul,
            Int.ofNat_natAbs_of_nonpos (le_of_not_ge hα), List.map_map, Function.comp_def]
            at hnegSum ⊢
          have hnegZ : ((((List.range (2 * (bundleTab.getD p.fst (0, 0)).snd)).map fun idx =>
                (ev.getD ((bundleTab.getD p.fst (0, 0)).fst + 2 * idx + 1) false).toNat).sum : ℤ)) =
              2 * ((bundleTab.getD p.fst (0, 0)).snd : ℤ) -
                ((((List.range (2 * (bundleTab.getD p.fst (0, 0)).snd)).map fun idx =>
                  (ev.getD ((bundleTab.getD p.fst (0, 0)).fst + 2 * idx) false).toNat).sum
                    : ℤ)) := by
            omega
          rw [hnegZ]
          ring
      · have hex := hex_mem p hp hbun
        simp only [wireOf, adjOf, sigVal, hbun, ↓reduceIte]
        by_cases hw : 0 ≤ (tPrev : ℤ) * p.snd
        · simp only [hw, ↓reduceIte, List.map_replicate, List.sum_replicate, smul_eq_mul,
            sub_zero, Nat.cast_mul, hex.2.2.1, Int.natAbs_of_nonneg hw]
          ring
        · simp only [hw, ↓reduceIte, List.map_replicate, List.sum_replicate, smul_eq_mul,
            Nat.cast_mul, hex.2.2.2, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hw)]
          cases orig.getD p.fst false
          · simp
          · simp
            ring
    have htotal : ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ) - adj =
        ∑ i : Fin ws.length, weights.getD i.val 0 * sigVal (ws.getD i.val 0) := by
      have hsub : ∀ (l : List (ℕ × ℤ)) (f g h : ℕ × ℤ → ℤ),
          (∀ p ∈ l, f p - g p = h p) → (l.map f).sum - (l.map g).sum = (l.map h).sum := by
        intro l f g h hfg
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hfg a (List.mem_cons_self ..), ih fun p hp => hfg p (List.mem_cons_of_mem _ hp)]
      have hall : ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ) - adj =
          (pairs.map fun p => p.snd * sigVal p.fst).sum := by
        dsimp only [allWires, adj]
        rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Nat.cast_list_sum,
          List.map_map]
        exact hsub pairs _ _ _ hterm_eq
      rw [hall, ← List.sum_ofFn]
      refine congrArg List.sum (List.ext_getElem (by simp [pairs, hws_len]) fun i h₁ h₂ => ?_)
      have hi : i < ws.length := by simpa using h₂
      simp [pairs, List.getD_eq_getElem?_getD, hws_len ▸ hi]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      show ((tPrev : ℤ) * θ - (errMargin : ℤ) + adj ≤
          ((allWires.map fun w => (ev.getD w false).toNat).sum : ℤ)) ↔
        ((tPrev : ℤ) * θ - (errMargin : ℤ) ≤
          ∑ i : Fin ws.length, weights.getD i.val 0 * sigVal (ws.getD i.val 0)) by
        rw [← htotal]
        omega]
    rcases hW_cases with ⟨rfl, rfl, rfl⟩ | ⟨hℓ2, rfl, htPrev, hWsum⟩
    · simp only [Nat.cast_one, one_mul, Nat.cast_zero, sub_zero, sigVal,
        show ∀ u, ¬ (2 ≤ 1 ∧ depthTab.getD u 0 = 1 - 1) from fun _ => by omega, ↓reduceIte]
    · refine signed_perturbation_threshold_iff (k := ws.length) (t := tPrev) (W := W) (E := E)
        (α := fun i => weights.getD i.val 0) (θ := θ)
        (y := fun i => orig.getD (ws.getD i.val 0) false) (z := fun i => sigVal (ws.getD i.val 0))
        (perturbed := fun i => decide (2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1))
        htPrev ?_ fun i => ?_
      · refine (Finset.sum_le_sum (g := fun i : Fin ws.length => (weights.getD i.val 0).natAbs)
            fun i _ => by split_ifs <;> omega).trans ?_
        rw [← List.sum_ofFn,
          show (List.ofFn fun i : Fin ws.length => (weights.getD i.val 0).natAbs) =
            weights.map Int.natAbs from List.ext_getElem (by simp [hws_len]) fun i _ h₂ => by
              simp [List.getD_eq_getElem?_getD, show i < weights.length by simpa using h₂]]
        exact hWsum
      · have hu_mem : ws.getD i.val 0 ∈ ws := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        by_cases hp : 2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1
        · have hbu := (hbundle (ws.getD i.val 0) (hws_lt _ hu_mem) hp.1 hp.2).2.2.1
          simp only [↓reduceIte, sigVal, hp, and_self]
          exact ⟨by omega, by omega⟩
        · dsimp only [sigVal]
          rw [decide_eq_false hp]
          simp only [Bool.false_eq_true, ↓reduceIte, hp]

private theorem flatMap_four_eq_flatten_map {α β γ δ ε : Type*}
    (l1 : List α) (l2 : List β) (l3 : List γ) (l4 : List δ)
    (f : α → β → γ → δ → List ε) :
    (l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.flatMap fun d => f a b c d) =
      ((l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.map fun d =>
        (a, b, c, d)).map fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2).flatten := by
  rw [← List.flatMap_def]
  simp only [List.flatMap_assoc, List.flatMap_map]

private theorem chunk4_neg_pair {α : Type*} (d : α) (evalG : α → Bool)
    (L : List (List α))
    (hL : ∀ ch ∈ L, ∃ g0 g1 g2 g3, ch = [g0, g1, g2, g3] ∧
      evalG g1 = !evalG g0 ∧ evalG g3 = !evalG g2) :
    ∀ idx < L.flatten.length / 2,
      evalG (L.flatten.getD (2 * idx + 1) d) = !evalG (L.flatten.getD (2 * idx) d) := by
  induction L with
  | nil => intro idx hidx; simp at hidx
  | cons ch rest ih =>
    obtain ⟨g0, g1, g2, g3, rfl, h10, h32⟩ := hL ch (List.mem_cons_self ..)
    have hih := ih fun c hc => hL c (List.mem_cons_of_mem _ hc)
    intro idx hidx
    match idx with
    | 0 => exact h10
    | 1 => exact h32
    | idx + 2 =>
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.length_cons] at hidx ⊢
      have hsub1 : 2 * (idx + 2) + 1 = (2 * idx + 1) + 4 := by omega
      have hsub0 : 2 * (idx + 2) = 2 * idx + 4 := by omega
      rw [hsub1, hsub0]
      exact hih idx (by omega)

private theorem chunk4_even_sum {α β : Type*} (d : α) (evalA : α → Bool) (evalB : β → Bool)
    (L : List (List α)) (M : List (List β))
    (hLM : L.length = M.length)
    (hpair : ∀ i (hi : i < L.length),
      ∃ g0 g1 g2 g3 a0 a1,
        L[i] = [g0, g1, g2, g3] ∧
        M[i]'(by omega) = [a0, a1] ∧
        evalA g0 = evalB a0 ∧ evalA g2 = evalB a1) :
    ((List.range (L.flatten.length / 2)).map fun idx =>
      (evalA (L.flatten.getD (2 * idx) d)).toNat).sum =
      (M.flatten.map fun g => (evalB g).toNat).sum := by
  have hrange_shift : ∀ m (f : ℕ → ℕ),
      ((List.range (2 + m)).map f).sum =
        f 0 + f 1 + ((List.range m).map fun i => f (i + 2)).sum := by
    intro m f
    induction m with
    | zero => simp [List.range_succ]
    | succ m' ihm =>
      rw [show 2 + (m' + 1) = (2 + m') + 1 by omega, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, ihm, List.range_succ,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hadd : 2 + m' = m' + 2 := by omega
      rw [hadd]
      omega
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => simp
    | cons _ _ => simp at hLM
  | cons ch rest ih =>
    cases M with
    | nil => simp at hLM
    | cons mch mrest =>
      obtain ⟨g0, g1, g2, g3, a0, a1, hch, hmch, h0, h2⟩ := hpair 0 (by simp)
      simp only [List.getElem_cons_zero] at hch hmch
      subst hch; subst hmch
      have hih := ih mrest (by simpa using hLM) fun i hi => by
        obtain ⟨g0', g1', g2', g3', a0', a1', h1, h2', h3, h4⟩ := hpair (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at h1 h2'
        exact ⟨g0', g1', g2', g3', a0', a1', h1, h2', h3, h4⟩
      have hdiv : (([g0, g1, g2, g3] :: rest).flatten.length) / 2 =
          2 + rest.flatten.length / 2 := by
        simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
        omega
      rw [hdiv, hrange_shift]
      have htail :
          ((List.range (rest.flatten.length / 2)).map fun i =>
            (evalA (([g0, g1, g2, g3] :: rest).flatten.getD (2 * (i + 2)) d)).toNat).sum =
            ((List.range (rest.flatten.length / 2)).map fun idx =>
              (evalA (rest.flatten.getD (2 * idx) d)).toNat).sum := by
        congr 1
      rw [htail, hih]
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, mul_zero, mul_one]
      have hget0 : (g0 :: g1 :: g2 :: g3 :: rest.flatten).getD 0 d = g0 := rfl
      have hget2 : (g0 :: g1 :: g2 :: g3 :: rest.flatten).getD 2 d = g2 := rfl
      rw [hget0, hget2, h0, h2]
      omega

private theorem hofEmitGateBundle_props {n s K B E ℓ tCur tPrev errMargin accLen : ℕ}
    {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
    {op : IntThreshold.Op} {ws : List ℕ} {ev orig : List Bool}
    (hlen_ev : ev.length = n + accLen)
    (hws_len : ws.length = op.arity)
    (hop_K : op.arity ≤ K)
    (hop_B : intThresholdBitWidth op ≤ B)
    (hop_E : hofCollisionBound op.arity B ≤ E)
    (hws_lt : ∀ u ∈ ws, u < n + s)
    (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hexact : ∀ u < n + s, depthTab.getD u 0 = 0 ∨
        (1 ≤ depthTab.getD u 0 ∧ depthTab.getD u 0 + 1 ≤ ℓ - 1) →
      let ex := exactTab.getD u (0, 0)
      ex.fst < n + accLen ∧ ex.snd < n + accLen ∧
      ev.getD ex.fst false = orig.getD u false ∧
      ev.getD ex.snd false = !orig.getD u false)
    (hbundle : ∀ u < n + s, 2 ≤ ℓ → depthTab.getD u 0 = ℓ - 1 →
      let b := bundleTab.getD u (0, 0)
      b.fst + 4 * b.snd ≤ n + accLen ∧
      (∀ idx < 2 * b.snd, ev.getD (b.fst + 2 * idx + 1) false = !ev.getD (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          (ev.getD (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * (orig.getD u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * (orig.getD u false).toNat + E) ∧
      b.snd ≤ tPrev * hofShiftCount K B * (K + 1) ^ 2)
    (hW_cond : (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧ errMargin = K * hofChebyshevBound (hofPrimeFloor K + tCur) * E ∧
        2 * (K * hofChebyshevBound (hofPrimeFloor K + tCur)) * E + 1 ≤ tPrev)) :
    let blk := hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
    let off := tCur * hofShiftCount op.arity B * (op.arity + 1) ^ 2
    let pMax := hofChebyshevBound (hofPrimeFloor K + tCur)
    let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
    blk.length = 4 * off ∧
    (∀ g ∈ blk, g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + accLen) ∧
      Threshold.thresholdCost g.1 = 1 ∧
      g.2.length ≤ K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
    (let evalG (g : Threshold.Op × List ℕ) : Bool :=
        Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
     (∀ idx, idx < 2 * off →
       evalG (blk.getD (2 * idx + 1) (.not, [])) = !evalG (blk.getD (2 * idx) (.not, []))) ∧
     (let rawSum := ((List.range (2 * off)).map fun idx =>
         (evalG (blk.getD (2 * idx) (.not, []))).toNat).sum
      off + tCur * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
      rawSum ≤ off + tCur * (IntThreshold.interpretation op x).toNat + E)) := by
  set k := op.arity
  set J := hofShiftCount k B
  set P := hofPrimePool k tCur
  set off := tCur * J * (k + 1) ^ 2
  set pMax := hofChebyshevBound (hofPrimeFloor K + tCur)
  let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
  let evalG (g : Threshold.Op × List ℕ) : Bool :=
    Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
  let cw := List.ofFn fun i : Fin op.arity => hofCoeffW op.arity (op.weight i)
  let posW (p j : ℕ) : List ℤ := cw.map fun c => ((hofMixedCoeff op.arity c j % (p : ℤ)).toNat : ℤ)
  let negW (p j : ℕ) : List ℤ := (posW p j).map fun r => -r
  let mkG (wL : List ℤ) (θ : ℤ) :=
    hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws wL θ
  have hlen :
      (hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).length =
      4 * off := by
    unfold hofEmitGateBundle
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_range, length_hofPrimePool]
    dsimp only [off, J, k]
    ring
  have hgate (wL : List ℤ) (θ : ℤ) (hlenW : wL.length = op.arity)
      (hmemW : ∀ α ∈ wL, α.natAbs ≤ pMax) (hsumW : (wL.map Int.natAbs).sum ≤ K * pMax) :
      ((mkG wL θ).2.length = Threshold.signature.Arity (mkG wL θ).1 ∧
        (∀ w ∈ (mkG wL θ).2, w < n + accLen) ∧ Threshold.thresholdCost (mkG wL θ).1 = 1 ∧
        (mkG wL θ).2.length ≤
          K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
      evalG (mkG wL θ) =
        decide (θ ≤ ∑ i : Fin op.arity, wL.getD i.val 0 * ((x i).toNat : ℤ)) := by
    have hg := hofEmitSignedGate_props (K := K) (B := B) (E := E) (errMargin := errMargin)
      (θ := θ) hlen_ev (hws_len.trans hlenW.symm) hws_lt hws_depth hexact hbundle
    refine ⟨⟨hg.1, hg.2.1, hg.2.2.1, (hg.2.2.2.1 pMax hmemW).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hws_len ▸ hop_K)))⟩, ?_⟩
    dsimp only [evalG, mkG]
    rw [hg.2.2.2.2 (K * pMax) (hW_cond.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, hsumW⟩)]
    congr 1
    congr 1
    exact Finset.sum_equiv (Fin.castOrderIso hws_len).toEquiv (fun _ => by simp) fun _ _ => rfl
  have hquad (p : ℕ) (hp : p ∈ P) (j idx q : ℕ) :
      let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
      let lo := hofIntervalLo op.arity (idx + 1)
      let hi := hofIntervalHi op.arity (idx + 1)
      let θPos : ℤ := ((q * p + lo : ℕ) : ℤ) - (r0 : ℤ)
      let θNeg : ℤ := (r0 : ℤ) - ((q * p + hi : ℕ) : ℤ)
      let g0 := mkG (posW p j) θPos
      let g1 := mkG (negW p j) (1 - θPos)
      let g2 := mkG (negW p j) θNeg
      let g3 := mkG (posW p j) (1 - θNeg)
      let rw : Fin op.arity → ℕ := fun i =>
        (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (p : ℤ)).toNat
      (∀ g ∈ [g0, g1, g2, g3], g.2.length = Threshold.signature.Arity g.1 ∧
        (∀ w ∈ g.2, w < n + accLen) ∧ Threshold.thresholdCost g.1 = 1 ∧
        g.2.length ≤ K * pMax * max tPrev (2 * tPrev * hofShiftCount K B * (K + 1) ^ 2)) ∧
      evalG g0 = intLtfEval (fun i => (rw i : ℤ)) (Int.ofNat (q * p + lo) - Int.ofNat r0) x ∧
      evalG g1 = !evalG g0 ∧
      evalG g2 = intLtfEval (fun i => -((rw i : ℤ))) (Int.ofNat r0 - Int.ofNat (q * p + hi)) x ∧
      evalG g3 = !evalG g2 := by
    obtain ⟨hpr, _, hpU⟩ := mem_hofPrimePool_spec hp
    have hp_le : p ≤ pMax := hpU.trans (hofChebyshevBound_mono (Nat.add_le_add_right
      (hofPrimeFloor_mono hop_K) tCur))
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hpr.pos
    have hpmem : ∀ α ∈ posW p j, α.natAbs ≤ pMax := by
      rintro α hα
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hα
      have hlt := Int.emod_lt_of_pos (hofMixedCoeff op.arity c j) hpZ_pos
      have hnn := Int.emod_nonneg (hofMixedCoeff op.arity c j) hpZ_pos.ne'
      simp only [Int.natAbs_natCast]
      omega
    have hnmem : ∀ α ∈ negW p j, α.natAbs ≤ pMax := by
      rintro α hα
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα
      simpa only [Int.natAbs_neg] using hpmem r hr
    have hpsum : ((posW p j).map Int.natAbs).sum ≤ K * pMax := by
      refine (List.sum_le_sum hpmem).trans ?_
      have hlen_pos : (posW p j).length = op.arity := by simp [posW, cw]
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hlen_pos]
      exact Nat.mul_le_mul_right pMax hop_K
    have hnsum : ((negW p j).map Int.natAbs).sum ≤ K * pMax := by
      simpa [negW, List.map_map, Function.comp_def] using hpsum
    let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
    let θPos : ℤ := ((q * p + hofIntervalLo op.arity (idx + 1) : ℕ) : ℤ) - (r0 : ℤ)
    let θNeg : ℤ := (r0 : ℤ) - ((q * p + hofIntervalHi op.arity (idx + 1) : ℕ) : ℤ)
    have hg0 := hgate (posW p j) θPos (by simp [posW, cw]) hpmem hpsum
    have hg1 := hgate (negW p j) (1 - θPos) (by simp [negW, posW, cw]) hnmem hnsum
    have hg2 := hgate (negW p j) θNeg (by simp [negW, posW, cw]) hnmem hnsum
    have hg3 := hgate (posW p j) (1 - θNeg) (by simp [posW, cw]) hpmem hpsum
    have hpos_getD (i : Fin op.arity) : (posW p j).getD i.val 0 =
        ((hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (p : ℤ)).toNat : ℤ) := by
      simp [posW, cw, List.getD_eq_getElem?_getD, i.isLt]
    have hneg_getD (i : Fin op.arity) : (negW p j).getD i.val 0 = -(posW p j).getD i.val 0 := by
      simp [negW, posW, cw, List.getD_eq_getElem?_getD, i.isLt]
    have hnegSum :
        (∑ i : Fin op.arity, (negW p j).getD i.val 0 * ((x i).toNat : ℤ)) =
        -(∑ i : Fin op.arity, (posW p j).getD i.val 0 * ((x i).toNat : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hneg_getD i]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact hg0.1
      · exact hg1.1
      · exact hg2.1
      · exact hg3.1
    · rw [hg0.2]
      unfold intLtfEval
      simp only [hpos_getD, Int.ofNat_eq_natCast, θPos, r0]
    · rw [hg1.2, hg0.2, hnegSum, Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true',
        decide_eq_false_iff_not]
      omega
    · rw [hg2.2]
      unfold intLtfEval
      simp only [hneg_getD, hpos_getD, Int.ofNat_eq_natCast, θNeg, r0]
    · rw [hg3.2, hg2.2, hnegSum, Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true',
        decide_eq_false_iff_not]
      omega
  let allParams : List (ℕ × ℕ × ℕ × ℕ) :=
    P.flatMap fun p => (List.range J).flatMap fun j =>
      (List.range (k + 1)).flatMap fun idx => (List.range (k + 1)).map fun q => (p, j, idx, q)
  let mkQ : ℕ × ℕ × ℕ × ℕ → List (Threshold.Op × List ℕ) := fun ⟨pr, j, idx, q⟩ =>
    let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (pr : ℤ)).toNat
    let θPos : ℤ := ((q * pr + hofIntervalLo op.arity (idx + 1) : ℕ) : ℤ) - (r0 : ℤ)
    let θNeg : ℤ := (r0 : ℤ) - ((q * pr + hofIntervalHi op.arity (idx + 1) : ℕ) : ℤ)
    [mkG (posW pr j) θPos, mkG (negW pr j) (1 - θPos),
     mkG (negW pr j) θNeg, mkG (posW pr j) (1 - θNeg)]
  let mkA : ℕ × ℕ × ℕ × ℕ → List (HofAtomicGate op.arity) := fun ⟨pr, j, idx, q⟩ =>
    let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (pr : ℤ)).toNat
    let rw : Fin op.arity → ℕ := fun i =>
      (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (pr : ℤ)).toNat
    [⟨fun i => (rw i : ℤ), Int.ofNat (q * pr + hofIntervalLo op.arity (idx + 1)) - Int.ofNat r0⟩,
     ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * pr + hofIntervalHi op.arity (idx + 1))⟩]
  have hflatQ : hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws =
      (allParams.map mkQ).flatten := by
    unfold hofEmitGateBundle
    exact flatMap_four_eq_flatten_map P (List.range J) (List.range (k + 1)) (List.range (k + 1))
      fun pr j idx q => mkQ (pr, j, idx, q)
  have hflatA : (hofAtomicBundle op B tCur).gates = (allParams.map mkA).flatten := by
    unfold hofAtomicBundle hofBlockGates
    exact flatMap_four_eq_flatten_map P (List.range J) (List.range (k + 1)) (List.range (k + 1))
      fun pr j idx q => mkA (pr, j, idx, q)
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro g hg
    unfold hofEmitGateBundle at hg
    simp only [List.mem_flatMap, List.mem_range] at hg
    obtain ⟨p, hp, j, _, idx, _, q, _, hmem⟩ := hg
    exact (hquad p hp j idx q).1 g hmem
  · intro idx hidx
    rw [hflatQ]
    refine chunk4_neg_pair (.not, []) evalG (allParams.map mkQ) (fun ch hch => ?_) idx
      (by rw [← hflatQ, hlen]; omega)
    obtain ⟨param, hparam, rfl⟩ := List.mem_map.mp hch
    simp only [allParams, List.mem_flatMap, List.mem_map, List.mem_range] at hparam
    obtain ⟨pr, hpr, j, _, idx', _, q, _, rfl⟩ := hparam
    obtain ⟨_, _, h10, _, h32⟩ := hquad pr hpr j idx' q
    exact ⟨_, _, _, _, rfl, h10, h32⟩
  · have hsum_eq :
        ((List.range (2 * off)).map fun idx =>
          (evalG ((hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op
            ws).getD (2 * idx) (.not, []))).toNat).sum =
          ((hofAtomicBundle op B tCur).gates.map fun g => (g.eval x).toNat).sum := by
      rw [show 2 * off = (allParams.map mkQ).flatten.length / 2 by rw [← hflatQ, hlen]; omega,
        hflatQ, hflatA]
      refine chunk4_even_sum (.not, []) evalG (fun g => g.eval x)
        (allParams.map mkQ) (allParams.map mkA) (by simp) fun i hi => ?_
      have hmemP : allParams[i]'(by simpa using hi) ∈ allParams := List.getElem_mem _
      simp only [allParams, List.mem_flatMap, List.mem_map, List.mem_range] at hmemP
      obtain ⟨pr, hpr, j, _, idx', _, q, _, hpeq⟩ := hmemP
      obtain ⟨_, h0, _, h2, _⟩ := hquad pr hpr j idx' q
      have hQi : (allParams.map mkQ)[i] = mkQ (pr, j, idx', q) := by
        rw [List.getElem_map, ← hpeq]
      have hAi : (allParams.map mkA)[i]'(by simpa using hi) = mkA (pr, j, idx', q) := by
        rw [List.getElem_map, ← hpeq]
      exact ⟨_, _, _, _, _, _, hQi, hAi, h0, h2⟩
    rw [hsum_eq]
    obtain ⟨hlo, hhi⟩ := hitCount_hofAtomicBundle_bounds op hop_B tCur x
    exact ⟨hlo, hhi.trans (Nat.add_le_add_left hop_E _)⟩

private abbrev hofB {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxBitWidth C.code.1

private abbrev hofK {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxFanIn C.code.1

private abbrev hofE {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  hofRawMaxCollision (hofB C) C.code.1

private abbrev hofDT {n : ℕ} (C : Circuit IntThreshold.signature n 1) : List ℕ :=
  Circuit.rawDepthTable (σ := IntThreshold.signature) n C.code.1

private abbrev hofSt (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    HofLayerState :=
  hofEmitLayers d n (hofK C) (hofB C) (hofE C) C.code.1 (hofDT C) m

private abbrev hofSLe {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 ≤ m)

private abbrev hofSCol {n : ℕ} (C : Circuit IntThreshold.signature n 1) (m : ℕ) : ℕ :=
  (List.range C.code.1.length).countP fun g =>
    decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 ≤ m)

private structure HofLayerInv (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : Prop where
  wf : Program.IsCodeFrom Threshold.signature n 0 (hofSt d C m).accGates
  tdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) Threshold.thresholdCost) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m
  rdepth : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) 1) 0
      (List.replicate n 0) (hofSt d C m).accGates, v ≤ m + 1
  exactLen : (hofSt d C m).exactTab.length = n + C.code.1.length
  bundleLen : (hofSt d C m).bundleTab.length = n + C.code.1.length
  exactOk : ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m)) →
      ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C m).accGates.length ∧
      ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false
  bundleOk : ∀ g (hg : g < C.code.1.length), 1 ≤ m → (hofDT C).getD (n + g) 0 = m →
      ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - m) *
          hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2 ∧
      ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst +
          4 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤
        n + (hofSt d C m).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - m) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat ≤
          ((List.range (2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd)).map fun idx =>
            ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
              (((hofSt d C m).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false).toNat).sum ≤
          ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - m) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat + hofE C)
  sizeOk : (hofSt d C m).accGates.length ≤
      n + hofSCol C m * 2 +
        hofSLe C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)
  wireOk : ((hofSt d C m).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) +
        hofSLe C m * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 *
          max 1 (2 * hofK C *
            hofChebyshevBound (hofPrimeFloor (hofK C) + hofLayerPrecision (hofK C) (hofE C) d) *
            hofLayerPrecision (hofK C) (hofE C) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2))

private theorem hofDT_input {n : ℕ} (C : Circuit IntThreshold.signature n 1) {u : ℕ} (hu : u < n) :
    (hofDT C).getD u 0 = 0 :=
  Circuit.getD_rawDepthTable_input C hu

private theorem hofDT_gate_pos {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    {g : ℕ} (hg : g < C.code.1.length) : 1 ≤ (hofDT C).getD (n + g) 0 :=
  Circuit.one_le_getD_rawDepthTable_gate C hg

private theorem hofDT_wire_lt {n : ℕ} (C : Circuit IntThreshold.signature n 1)
    {g : ℕ} (hg : g < C.code.1.length) {u : ℕ} (hu : u ∈ C.code.1[g].2) :
    (hofDT C).getD u 0 + 1 ≤ (hofDT C).getD (n + g) 0 :=
  Circuit.getD_rawDepthTable_wire_lt C hg hu

private theorem countP_add_eq {α : Type*} (l : List α) (p q r : α → Bool)
    (h : ∀ a ∈ l, (r a).toNat = (p a).toNat + (q a).toNat) :
    l.countP r = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    have ha := h a (List.mem_cons_self ..)
    have hrest := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp only [hp, hq, hr, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
        ↓reduceIte] at ha ⊢ <;>
      omega

private theorem hofEmitLayers_inv_zero (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    HofLayerInv d C 0 := by
  let initNot : List (Threshold.Op × List ℕ) := (List.range n).map fun i => (.not, [i])
  have hnot_wf : Program.IsCodeFrom Threshold.signature n 0 initNot :=
    Program.isCodeFrom_of_forall fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hi' := List.mem_range.mp hi
      exact ⟨rfl, fun w hw => by rw [List.mem_singleton.mp hw]; omega⟩
  have hnot_layer : ∀ g ∈ initNot, ∀ w ∈ g.2, w < (List.replicate n 0).length := fun g hg w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [List.length_replicate, List.mem_singleton.mp hw]
    exact List.mem_range.mp hi
  refine ⟨hnot_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) Threshold.thresholdCost)
        0 (List.replicate n 0) initNot, v ≤ 0 + 0
    exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 0)
      Threshold.thresholdCost (List.replicate n 0) initNot hnot_layer
      (fun v hv => by rw [List.eq_of_mem_replicate hv])
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact le_rfl)
  · change ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) 1)
        0 (List.replicate n 0) initNot, v ≤ 0 + 1
    exact le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := 0) (c := 1)
      (1 : Threshold.Op → ℕ) (List.replicate n 0) initNot hnot_layer
      (fun v hv => by rw [List.eq_of_mem_replicate hv])
      (fun _ _ => le_rfl)
  · simp [hofSt, hofEmitLayers]
  · simp [hofSt, hofEmitLayers]
  · intro u hu hdep
    have hu_in : u < n := by
      by_contra hge
      have hg : u - n < C.code.1.length := by omega
      have hpos := hofDT_gate_pos C hg
      have heq : n + (u - n) = u := by omega
      rw [heq] at hpos
      omega
    have hex_eq : (hofSt d C 0).exactTab.getD u (0, 0) = (u, n + u) := by
      dsimp only [hofSt, hofEmitLayers]
      rw [List.getD_append _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hu_in]), Option.getD_some]
      simp
    rw [hex_eq]
    refine ⟨by simp [hofSt, hofEmitLayers]; omega, by simp [hofSt, hofEmitLayers]; omega,
      fun x => ?_⟩
    have hlayer : ∀ g ∈ initNot, ∀ w ∈ g.2, w < (List.ofFn x).length := fun g hg w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      rw [List.length_ofFn, List.mem_singleton.mp hw]
      exact List.mem_range.mp hi
    have hev_eq := evalCode_layer Threshold.interpretation false (List.ofFn x) initNot hlayer
    have horig_u :
        (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false =
        x ⟨u, hu_in⟩ := by
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp only [hu_in, ↓reduceDIte, Option.getD_some]
    rw [horig_u]
    constructor
    · rw [getD_evalCode_of_lt _ _ _ _ (by simp [hu_in]), List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp only [hu_in, ↓reduceDIte, Option.getD_some]
    · change (evalCode Threshold.interpretation false (List.ofFn x) initNot).getD (n + u) false = _
      rw [hev_eq, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [initNot, hu_in]), Option.getD_some]
      simp [initNot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu_in]
  · intro _ _ h1; omega
  · simp only [hofSt, hofEmitLayers, List.length_map, List.length_range]
    omega
  · simp only [hofSt, hofEmitLayers, List.map_map, Function.comp_def,
      Threshold.Op.arity, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      mul_one]
    omega

private theorem hofEmitLayer_bundleHyp_at {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m)
    (_hm1 : m + 1 ≤ d) (x : BitString n) :
    ∀ u < n + C.code.1.length, 2 ≤ m + 1 → (hofDT C).getD u 0 = m + 1 - 1 →
      let b := (hofSt d C m).bundleTab.getD u (0, 0)
      let tPrev := if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
      b.fst + 4 * b.snd ≤ n + (hofSt d C m).accGates.length ∧
      (∀ idx < 2 * b.snd,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
          (b.fst + 2 * idx + 1) false =
          !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (b.fst + 2 * idx) false) ∧
      (let rawSum := ((List.range (2 * b.snd)).map fun idx =>
          ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates).getD
            (b.fst + 2 * idx) false).toNat).sum
       b.snd + tPrev * ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
          u false).toNat ≤ rawSum ∧
       rawSum ≤ b.snd + tPrev * ((evalCode IntThreshold.interpretation false (List.ofFn x)
          C.code.1).getD u false).toNat + hofE C) ∧
      b.snd ≤ tPrev * hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 := by
  intro u hu hℓ2 hdu
  have hu_ge : n ≤ u := by
    by_contra hlt
    have h0 := hofDT_input C (Nat.lt_of_not_ge hlt)
    omega
  have hgu : u - n < C.code.1.length := by omega
  have heq : n + (u - n) = u := by omega
  have hm1_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hdu' : (hofDT C).getD (n + (u - n)) 0 = m := by rw [heq, hdu, hm1_eq]
  have hb := hprev.bundleOk (u - n) hgu (by omega) hdu'
  have hne : m + 1 ≠ 1 := by omega
  have htP : (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)) =
      hofLayerPrecision (hofK C) (hofE C) (d - m) := ite_eq_right hne
  rw [heq] at hb
  dsimp only
  refine ⟨hb.2.1, (hb.2.2 x).1, ?_, ?_⟩
  · rw [htP]; exact (hb.2.2 x).2
  · rw [hb.1, htP]
    have hk_le : C.code.1[u - n].1.arity ≤ hofK C := arity_le_hofRawMaxFanIn (List.getElem_mem hgu)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hofShiftCount_mono hk_le))
      (Nat.pow_le_pow_left (by omega) 2)

private theorem hofEmitLayer_step_W_cond {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hm1 : m + 1 ≤ d) :
    let ℓ := m + 1
    let tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
    let tPrev := if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
    let errMargin := if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C
    (ℓ = 1 ∧ tPrev = 1 ∧ errMargin = 0) ∨
      (2 ≤ ℓ ∧ errMargin = hofK C * hofChebyshevBound (hofPrimeFloor (hofK C) + tCur) * hofE C ∧
        2 * (hofK C * hofChebyshevBound (hofPrimeFloor (hofK C) + tCur)) * hofE C + 1 ≤ tPrev) := by
  by_cases h1 : m + 1 = 1
  · exact Or.inl ⟨h1, by simp [h1], by simp [h1]⟩
  · have h2 : 2 ≤ m + 1 := by omega
    have hsub : d - m = d - (m + 1) + 1 := by omega
    refine Or.inr ⟨h2, by simp only [h1, ↓reduceIte, hofLayerWeightCap], ?_⟩
    simp only [h1, ↓reduceIte, hsub]
    exact hofLayerPrecision_step_ge (hofK C) (hofE C) (d - (m + 1))

private abbrev hofStepCollapseBlocks (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : List (List (Threshold.Op × List ℕ)) :=
  (List.range C.code.1.length).map fun g =>
    if 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1 then
      let b := (hofSt d C m).bundleTab.getD (n + g) (0, 0)
      [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
        (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
       (.threshold (2 * b.snd) (b.snd - hofE C),
        (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)]
    else []

private abbrev hofStepBundleBlocks (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) : List (List (Threshold.Op × List ℕ)) :=
  C.code.1.zipIdx.map fun ((op, ws), g) =>
    if (hofDT C).getD (n + g) 0 = m + 1 then
      hofEmitGateBundle (m + 1) (hofB C) (hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)))
        (if m + 1 = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m))
        (if m + 1 = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - (m + 1)) * hofE C)
        (hofDT C) (hofSt d C m).exactTab (hofSt d C m).bundleTab op ws
    else []

private abbrev hofMaxGateFanIn (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) : ℕ :=
  let tMax := hofLayerPrecision (hofK C) (hofE C) d
  let pMax := hofChebyshevBound (hofPrimeFloor (hofK C) + tMax)
  max 1 (2 * hofK C * pMax * tMax * hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)

private theorem hofSt_accGates_succ (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) (m : ℕ) :
    (hofSt d C (m + 1)).accGates =
      (hofSt d C m).accGates ++
        ((hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten) := by
  simp only [hofSt, hofEmitLayers, hofEmitLayer, hofStepCollapseBlocks, hofStepBundleBlocks,
    List.append_assoc]

private theorem hof_eval_collapsed_pos {bSnd E t : ℕ} {raw : ℕ} {v : Bool}
    (h1 : bSnd + t * v.toNat ≤ raw) (h2 : raw ≤ bSnd + t * v.toNat + E) (ht : E + 1 ≤ t) :
    decide (bSnd + E + 1 ≤ raw) = v := by
  cases v
  · simp only [Bool.toNat_false, mul_zero, add_zero] at h1 h2
    exact decide_eq_false (by omega)
  · simp only [Bool.toNat_true, mul_one] at h1 h2
    exact decide_eq_true (by omega)

private theorem hofEmitLayer_step_col_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) :
    ∀ g ∈ (hofStepCollapseBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧ Threshold.thresholdCost g.1 = 1 := by
  intro gate hgate
  simp only [List.mem_flatten, List.mem_map, List.mem_range] at hgate
  obtain ⟨blk, ⟨idx, hidx, rfl⟩, hmem⟩ := hgate
  by_cases hcond : 2 ≤ m + 1 ∧ (hofDT C).getD (n + idx) 0 = m + 1 - 1
  · simp only [hcond, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hb := (hprev.bundleOk idx hidx (by omega) (by omega)).2.1
    rcases hmem with rfl | rfl <;>
    · refine ⟨by simp, ?_, rfl⟩
      intro w hw
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      omega
  · simp only [hcond, ↓reduceIte] at hmem
    cases hmem

private theorem hofEmitLayer_step_bun_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ g ∈ (hofStepBundleBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost g.1 = 1 ∧ g.2.length ≤ hofMaxGateFanIn d C := by
  dsimp only
  intro gate hgate
  simp only [List.mem_flatten, List.mem_map] at hgate
  obtain ⟨blk, ⟨⟨⟨op, ws⟩, gidx⟩, hentry, rfl⟩, hmem⟩ := hgate
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hentry
  have hj' : j < C.code.1.length := by simpa using hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
  rcases hjeq with ⟨hge, rfl⟩
  by_cases hdep : (hofDT C).getD (n + j) 0 = m + 1
  · simp only [hdep, ↓reduceIte] at hmem
    have hws_len : ws.length = op.arity := by
      have := (C.isCodeFrom_code.getElem j hj').1
      rw [hge] at this
      exact this
    have hws_lt : ∀ u ∈ ws, u < n + C.code.1.length := fun u hu => by
      have := (C.isCodeFrom_code.getElem j hj').2 u (by rw [hge]; exact hu)
      omega
    have hws_dep : ∀ u ∈ ws, (hofDT C).getD u 0 < m + 1 := fun u hu => by
      have := hofDT_wire_lt C hj' (by rw [hge]; exact hu)
      omega
    have hgm : (op, ws) ∈ C.code.1 := by
      rw [← hge]
      exact List.getElem_mem hj'
    let x0 : BitString n := fun _ => false
    have hK_op : op.arity ≤ hofK C := arity_le_hofRawMaxFanIn hgm
    have hB_op : intThresholdBitWidth op ≤ hofB C := intThresholdBitWidth_le_hofRawMaxBitWidth hgm
    have hE_op : hofCollisionBound op.arity (hofB C) ≤ hofE C :=
      hofCollisionBound_le_hofRawMaxCollision (hofB C) hgm
    have hex0 : ∀ u < n + C.code.1.length,
        (hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m + 1 - 1) →
        ((hofSt d C m).exactTab.getD u (0, 0)).fst < n + (hofSt d C m).accGates.length ∧
        ((hofSt d C m).exactTab.getD u (0, 0)).snd < n + (hofSt d C m).accGates.length ∧
        (evalCode Threshold.interpretation false (List.ofFn x0) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x0) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x0) (hofSt d C m).accGates).getD
          ((hofSt d C m).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x0) C.code.1).getD u false :=
      fun u hu hd => by
        have h := hprev.exactOk u hu (by simpa using hd)
        exact ⟨h.1, h.2.1, h.2.2 x0⟩
    have hbh := hofEmitLayer_bundleHyp_at hprev hm1 x0
    have hWc := hofEmitLayer_step_W_cond (C := C) hm1
    set K := hofK C
    set B := hofB C
    set E := hofE C
    set dt := hofDT C
    set st := hofSt d C m
    set ev0 := evalCode Threshold.interpretation false (List.ofFn x0) st.accGates
    set orig0 := evalCode IntThreshold.interpretation false (List.ofFn x0) C.code.1
    set tCur := hofLayerPrecision K E (d - (m + 1))
    set tPrev := if m + 1 = 1 then 1 else hofLayerPrecision K E (d - m)
    set errMargin := if m + 1 = 1 then 0 else hofLayerWeightCap K E (d - (m + 1)) * E
    have hprops := hofEmitGateBundle_props (n := n) (s := C.code.1.length) (K := K) (B := B)
      (E := E) (ℓ := m + 1) (tCur := tCur) (tPrev := tPrev) (errMargin := errMargin)
      (accLen := st.accGates.length) (depthTab := dt) (exactTab := st.exactTab)
      (bundleTab := st.bundleTab) (op := op) (ws := ws) (ev := ev0) (orig := orig0)
      (by rw [length_evalCode, List.length_ofFn])
      hws_len hK_op hB_op hE_op hws_lt hws_dep hex0 hbh hWc
    obtain ⟨har, hwlt, htc, hfan⟩ := hprops.2.1 gate hmem
    refine ⟨har, hwlt, htc, hfan.trans ?_⟩
    set Jmax := hofShiftCount K B
    set tMax := hofLayerPrecision K E d
    set pMax := hofChebyshevBound (hofPrimeFloor K + tMax)
    have htCur_le : tCur ≤ tMax := hofLayerPrecision_mono (Nat.sub_le d (m + 1))
    have htPrev_le : tPrev ≤ tMax := by
      dsimp only [tPrev]
      split_ifs
      · exact (by omega : 1 ≤ E + 1).trans (hofLayerPrecision_ge K E d)
      · exact hofLayerPrecision_mono (Nat.sub_le d m)
    have hp_le : hofChebyshevBound (hofPrimeFloor K + tCur) ≤ pMax :=
      hofChebyshevBound_mono (Nat.add_le_add_left htCur_le _)
    have hmax_le : max tPrev (2 * tPrev * Jmax * (K + 1) ^ 2) ≤
        2 * tMax * Jmax * (K + 1) ^ 2 := by
      have hJpos : 1 ≤ Jmax := by
        unfold Jmax hofShiftCount
        omega
      have h1 : tPrev ≤ 2 * tPrev * Jmax * (K + 1) ^ 2 := by
        have : 1 ≤ 2 * Jmax * (K + 1) ^ 2 := by nlinarith
        nlinarith
      have h2 : 2 * tPrev * Jmax * (K + 1) ^ 2 ≤ 2 * tMax * Jmax * (K + 1) ^ 2 := by gcongr
      exact max_le (h1.trans h2) h2
    calc K * hofChebyshevBound (hofPrimeFloor K + tCur) *
            max tPrev (2 * tPrev * Jmax * (K + 1) ^ 2)
        ≤ K * pMax * (2 * tMax * Jmax * (K + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp_le) hmax_le
      _ = 2 * K * pMax * tMax * Jmax * (K + 1) ^ 2 := by ring
      _ ≤ _ := le_max_right _ _
  · simp only [hdep, ↓reduceIte] at hmem
    cases hmem

private theorem hofEmitLayer_step_gate_props {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    (∀ g ∈ (hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten,
      g.2.length = Threshold.signature.Arity g.1 ∧
      (∀ w ∈ g.2, w < n + (hofSt d C m).accGates.length) ∧
      Threshold.thresholdCost g.1 = 1) ∧
    (∀ g ∈ (hofStepBundleBlocks d C m).flatten, g.2.length ≤ hofMaxGateFanIn d C) := by
  have hcol := hofEmitLayer_step_col_props hprev
  have hbun := hofEmitLayer_step_bun_props hprev hm1
  refine ⟨fun g hg => ?_, fun g hg => (hbun g hg).2.2.2⟩
  rcases List.mem_append.mp hg with h | h
  · exact hcol g h
  · have h' := hbun g h
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

private theorem hofSt_evalCode_step {d n m : ℕ} {C : Circuit IntThreshold.signature n 1}
    (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) (x : BitString n) :
    let evPrev := evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C m).accGates
    let step := (hofStepCollapseBlocks d C m).flatten ++ (hofStepBundleBlocks d C m).flatten
    evalCode Threshold.interpretation false (List.ofFn x) ((hofSt d C m).accGates ++ step) =
      evPrev ++ step.map fun gate =>
        Threshold.interpretation gate.1
          (fun a => gate.2[a.val]?.elim false (evPrev.getD · false)) := by
  intro evPrev step
  rw [evalCode_append]
  exact evalCode_layer Threshold.interpretation false evPrev step fun gate hgate w hw => by
    rw [length_evalCode, List.length_ofFn]
    exact ((hofEmitLayer_step_gate_props hprev hm1).1 gate hgate).2.1 w hw

private theorem hofEmitLayers_inv_step_exactOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ u < n + C.code.1.length,
      ((hofDT C).getD u 0 = 0 ∨ (1 ≤ (hofDT C).getD u 0 ∧ (hofDT C).getD u 0 + 1 ≤ m + 1)) →
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          ((hofSt d C (m + 1)).exactTab.getD u (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false := by
  set st := hofSt d C m
  set ℓ := m + 1
  set startCollapse := n + st.accGates.length
  set collapseBlocks := hofStepCollapseBlocks d C m
  set collapseBases := hofPrefixSums startCollapse (collapseBlocks.map List.length)
  set collapseFlat := collapseBlocks.flatten
  set bundleFlat := (hofStepBundleBlocks d C m).flatten
  have hacc_eq := hofSt_accGates_succ d C m
  have hlen_pre : (st.exactTab.take n).length = n := by
    rw [List.length_take, hprev.exactLen, Nat.min_eq_left (Nat.le_add_right _ _)]
  have hlen_ev (x : BitString n) :
      (evalCode Threshold.interpretation false (List.ofFn x) st.accGates).length =
        n + st.accGates.length := by
    rw [length_evalCode, List.length_ofFn]
  have hkeepPrev (u' : ℕ) (hu' : u' < n + C.code.1.length)
      (hdep' : (hofDT C).getD u' 0 = 0 ∨ (1 ≤ (hofDT C).getD u' 0 ∧ (hofDT C).getD u' 0 + 1 ≤ m)) :
      (st.exactTab.getD u' (0, 0)).fst < n + (hofSt d C (m + 1)).accGates.length ∧
      (st.exactTab.getD u' (0, 0)).snd < n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          (st.exactTab.getD u' (0, 0)).fst false =
          (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u' false ∧
        (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
          (st.exactTab.getD u' (0, 0)).snd false =
          !(evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u' false := by
    have hprevU := hprev.exactOk u' hu' hdep'
    rw [hacc_eq, List.length_append]
    refine ⟨by have := hprevU.1; dsimp only [st]; omega,
      by have := hprevU.2.1; dsimp only [st]; omega, fun x => ?_⟩
    rw [evalCode_append Threshold.interpretation,
      getD_evalCode_of_lt Threshold.interpretation false
        (evalCode Threshold.interpretation false (List.ofFn x) st.accGates) _
        (hlen_ev x ▸ hprevU.1),
      getD_evalCode_of_lt Threshold.interpretation false
        (evalCode Threshold.interpretation false (List.ofFn x) st.accGates) _
        (hlen_ev x ▸ hprevU.2.1)]
    exact hprevU.2.2 x
  intro u hu hdep
  by_cases hu_lt_n : u < n
  · have hex_eq : (hofSt d C (m + 1)).exactTab.getD u (0, 0) = st.exactTab.getD u (0, 0) := by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hu_lt_n, ← List.getD_eq_getElem?_getD]
    rw [hex_eq]
    exact hkeepPrev u hu (Or.inl (hofDT_input C hu_lt_n))
  · set g := u - n
    have hg_lt : g < C.code.1.length := by omega
    have hu_eq : n + g = u := by omega
    have hex_eq : (hofSt d C (m + 1)).exactTab.getD u (0, 0) =
        if 2 ≤ ℓ ∧ (hofDT C).getD u 0 = ℓ - 1 then
          (collapseBases.getD g 0, collapseBases.getD g 0 + 1)
        else st.exactTab.getD u (0, 0) := by
      change (st.exactTab.take n ++ _).getD u (0, 0) = _
      rw [List.getD_append_right _ _ _ _ (by omega), hlen_pre, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hg_lt),
        Option.getD_some]
      simp [g, hu_eq, ℓ, collapseBases, startCollapse, collapseBlocks, st]
    rw [hex_eq]
    by_cases hcol : 2 ≤ ℓ ∧ (hofDT C).getD u 0 = ℓ - 1
    · rw [ite_eq_left hcol]
      have hb := hprev.bundleOk g hg_lt (by omega) (by rw [hu_eq]; omega)
      set b := st.bundleTab.getD u (0, 0)
      have hblk_g : collapseBlocks[g]'(by simp [collapseBlocks, hg_lt]) =
          [(.threshold (2 * b.snd) (b.snd + hofE C + 1),
            (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx),
           (.threshold (2 * b.snd) (b.snd - hofE C),
            (List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1)] := by
        simp only [collapseBlocks, hofStepCollapseBlocks, List.getElem_map, List.getElem_range,
          hu_eq, hcol, and_self, ↓reduceIte, ℓ, st, b]
      have hbase_eq : collapseBases.getD g 0 =
          startCollapse + ((collapseBlocks.map List.length).take g).sum :=
        hofPrefixSums_getD startCollapse _ (by simp [collapseBlocks, hg_lt])
      have hget0 := by
        simpa [hblk_g] using getElem?_flatten_block collapseBlocks (i := g) (r := 0)
          (by simp [collapseBlocks, hg_lt]) (by rw [hblk_g]; simp)
      have hget1 := by
        simpa [hblk_g] using getElem?_flatten_block collapseBlocks (i := g) (r := 1)
          (by simp [collapseBlocks, hg_lt]) (by rw [hblk_g]; simp)
      have hidx1_lt : ((collapseBlocks.map List.length).take g).sum + 1 < collapseFlat.length :=
        (List.getElem?_eq_some_iff.mp hget1).1
      rw [hacc_eq, List.length_append, List.length_append]
      refine ⟨by
          rw [hbase_eq]
          dsimp only [startCollapse, collapseFlat, collapseBlocks, st] at hidx1_lt ⊢
          omega,
        by
          rw [hbase_eq]
          dsimp only [startCollapse, collapseFlat, collapseBlocks, st] at hidx1_lt ⊢
          omega,
        fun x => ?_⟩
      set evPrev := evalCode Threshold.interpretation false (List.ofFn x) st.accGates
      have hev_len : evPrev.length = startCollapse := hlen_ev x
      have hlookup (r : ℕ) (gate : Threshold.Op × List ℕ)
          (hgr : collapseFlat[((collapseBlocks.map List.length).take g).sum + r]? = some gate) :
          (evalCode Threshold.interpretation false (List.ofFn x)
            (st.accGates ++ (collapseFlat ++ bundleFlat))).getD
              (collapseBases.getD g 0 + r) false =
          Threshold.interpretation gate.1
            (fun a => gate.2[a.val]?.elim false (evPrev.getD · false)) := by
        have hle_ev : (evalCode Threshold.interpretation false (List.ofFn x) st.accGates).length ≤
            startCollapse + ((collapseBlocks.map List.length).take g).sum + r := by
          rw [hlen_ev x]
          dsimp only [startCollapse]
          omega
        have hsub_ev : startCollapse + ((collapseBlocks.map List.length).take g).sum + r -
            (evalCode Threshold.interpretation false (List.ofFn x) st.accGates).length =
            ((collapseBlocks.map List.length).take g).sum + r := by
          rw [hlen_ev x]
          dsimp only [startCollapse]
          omega
        rw [hofSt_evalCode_step hprev hm1 x, hbase_eq, List.getD_append_right _ _ _ _ hle_ev,
          hsub_ev, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_append_left (List.getElem?_eq_some_iff.mp hgr).1, hgr]
        rfl
      have htM_ge : hofE C + 1 ≤ hofLayerPrecision (hofK C) (hofE C) (d - m) :=
        hofLayerPrecision_ge (hofK C) (hofE C) (d - m)
      have hbm := hb.2.2 x
      rw [hu_eq] at hb hbm
      have hoff_ge : hofE C + 1 ≤ b.snd := by
        have hpos : 1 ≤ hofShiftCount C.code.1[g].1.arity (hofB C) *
            (C.code.1[g].1.arity + 1) ^ 2 :=
          Nat.mul_pos (by unfold hofShiftCount; omega) (by positivity)
        rw [hb.1, mul_assoc]
        exact htM_ge.trans (Nat.le_mul_of_pos_right _ hpos)
      rw [show collapseBases.getD g 0 = collapseBases.getD g 0 + 0 from (Nat.add_zero _).symm,
        hlookup 0 _ hget0, hlookup 1 _ hget1]
      dsimp only
      constructor
      · have hevP := eval_threshold_rawGate evPrev
          ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx) (b.snd + hofE C + 1)
        rw [show ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx).length = 2 * b.snd by
          simp] at hevP
        rw [hevP, List.map_map]
        simp only [Function.comp_def]
        exact hof_eval_collapsed_pos hbm.2.1 hbm.2.2 htM_ge
      · have hevN := eval_threshold_rawGate evPrev
          ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1) (b.snd - hofE C)
        have hpairSum := sum_map_toNat_neg_pair evPrev b.fst b.snd hbm.1
        rw [show ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx + 1).length = 2 * b.snd by
          simp] at hevN
        rw [hevN]
        simp only [List.map_map, Function.comp_def] at hpairSum ⊢
        have h1 := hbm.2.1
        have h2 := hbm.2.2
        dsimp only [evPrev, b, st] at hpairSum h1 h2 ⊢
        cases hval :
            (evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD u false
        · rw [hval] at h1 h2
          simp only [Bool.toNat_false, mul_zero, add_zero] at h1 h2
          exact decide_eq_true (by omega)
        · rw [hval] at h1 h2
          simp only [Bool.toNat_true, mul_one] at h1 h2
          exact decide_eq_false (by omega)
    · rw [ite_eq_right hcol]
      exact hkeepPrev u hu (by omega)

private theorem hofEmitLayers_inv_step_bundleOk {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    ∀ g (hg : g < C.code.1.length), 1 ≤ m + 1 → (hofDT C).getD (n + g) 0 = m + 1 →
      ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
          hofShiftCount C.code.1[g].1.arity (hofB C) * (C.code.1[g].1.arity + 1) ^ 2 ∧
      ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst +
          4 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd ≤
        n + (hofSt d C (m + 1)).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C (m + 1)).accGates).getD
            (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x)
                (hofSt d C (m + 1)).accGates).getD
              (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat ≤
          ((List.range (2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd)).map
            fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x)
                (hofSt d C (m + 1)).accGates).getD
                (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx)
                false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd)).map
            fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x)
                (hofSt d C (m + 1)).accGates).getD
                (((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).fst + 2 * idx)
                false).toNat).sum ≤
          ((hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - (m + 1)) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                (n + g) false).toNat + hofE C) := by
  set st := hofSt d C m
  set ℓ := m + 1
  set tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
  set tPrev := if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m)
  set errMargin := if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C
  set collapseFlat := (hofStepCollapseBlocks d C m).flatten
  set startBundle := n + st.accGates.length + collapseFlat.length
  set bundleBlocks := hofStepBundleBlocks d C m
  set bundleBases := hofPrefixSums startBundle (bundleBlocks.map List.length)
  set bundleFlat := bundleBlocks.flatten
  have hacc_eq := hofSt_accGates_succ d C m
  intro g hg _ hdep
  set op := C.code.1[g].1
  set ws := C.code.1[g].2
  set off := tCur * hofShiftCount op.arity (hofB C) * (op.arity + 1) ^ 2
  have hbun_entry : (hofSt d C (m + 1)).bundleTab.getD (n + g) (0, 0) =
      (bundleBases.getD g 0, off) := by
    change (List.replicate n (0, 0) ++ _).getD (n + g) (0, 0) = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hg]), Option.getD_some]
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hdep, ℓ, ↓reduceIte, off, op]
    rfl
  have hblk_g : bundleBlocks[g]'(by simp [bundleBlocks, hg]) =
      hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin (hofDT C) st.exactTab
        st.bundleTab op ws := by
    simp only [bundleBlocks, hofStepBundleBlocks, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, hdep, ↓reduceIte, ℓ, tCur, tPrev, errMargin, st, op, ws]
  have hws_len : ws.length = op.arity := (C.isCodeFrom_code.getElem g hg).1
  have hws_lt : ∀ u ∈ ws, u < n + C.code.1.length := fun u hu => by
    have := (C.isCodeFrom_code.getElem g hg).2 u hu
    omega
  have hws_dep : ∀ u ∈ ws, (hofDT C).getD u 0 < ℓ := fun u hu => by
    have := hofDT_wire_lt C hg hu
    omega
  have hblk_len : (bundleBlocks[g]'(by simp [bundleBlocks, hg])).length = 4 * off := by
    rw [hblk_g]
    unfold hofEmitGateBundle
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_range, length_hofPrimePool]
    dsimp only [off]
    ring
  have hbase_eq : bundleBases.getD g 0 =
      startBundle + ((bundleBlocks.map List.length).take g).sum :=
    hofPrefixSums_getD startBundle _ (by simp [bundleBlocks, hg])
  have hbase_bound :
      ((bundleBlocks.map List.length).take g).sum + 4 * off ≤ bundleFlat.length := by
    have hsub := List.Sublist.sum_le_sum
      (List.take_sublist (g + 1) (bundleBlocks.map List.length)) (fun _ _ => Nat.zero_le _)
    rw [List.take_succ_eq_append_getElem (by simp [bundleBlocks, hg]), List.sum_append,
      List.sum_singleton] at hsub
    rw [List.length_flatten]
    simpa [hblk_len] using hsub
  rw [hbun_entry, hacc_eq, List.length_append, List.length_append]
  refine ⟨rfl, ?_, fun x => ?_⟩
  · rw [hbase_eq]
    dsimp only [startBundle, collapseFlat, bundleFlat, bundleBlocks, st] at hbase_bound ⊢
    omega
  set evPrev := evalCode Threshold.interpretation false (List.ofFn x) st.accGates
  set orig := evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1
  have hev_len : evPrev.length = n + st.accGates.length := by
    rw [length_evalCode, List.length_ofFn]
  have hgm : (op, ws) ∈ C.code.1 := List.getElem_mem hg
  have hprops := hofEmitGateBundle_props hev_len hws_len (arity_le_hofRawMaxFanIn hgm)
    (intThresholdBitWidth_le_hofRawMaxBitWidth hgm)
    (hofCollisionBound_le_hofRawMaxCollision (hofB C) hgm) hws_lt hws_dep
    (fun u hu hd =>
      let h := hprev.exactOk u hu (by simpa [ℓ] using hd)
      ⟨h.1, h.2.1, h.2.2 x⟩)
    (hofEmitLayer_bundleHyp_at hprev hm1 x) (hofEmitLayer_step_W_cond hm1)
  have hlookup (r : ℕ) (hr : r < 4 * off) :
      (evalCode Threshold.interpretation false (List.ofFn x)
        (st.accGates ++ (collapseFlat ++ bundleFlat))).getD (bundleBases.getD g 0 + r) false =
      let gate := (hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin (hofDT C) st.exactTab
        st.bundleTab op ws).getD r (.not, [])
      Threshold.interpretation gate.1
        (fun a => gate.2[a.val]?.elim false (evPrev.getD · false)) := by
    have hidx_le :
        evPrev.length ≤ startBundle + ((bundleBlocks.map List.length).take g).sum + r := by
      dsimp only [startBundle]
      omega
    have hidx_sub : startBundle + ((bundleBlocks.map List.length).take g).sum + r - evPrev.length =
        collapseFlat.length + (((bundleBlocks.map List.length).take g).sum + r) := by
      dsimp only [startBundle]
      omega
    rw [hofSt_evalCode_step hprev hm1 x, hbase_eq, List.getD_append_right _ _ _ _ hidx_le,
      hidx_sub, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      getElem?_flatten_block bundleBlocks (by simp [bundleBlocks, hg]) (hblk_len.symm ▸ hr)]
    simp only [Option.map_some, Option.getD_some]
    have hgetr : (hofEmitGateBundle ℓ (hofB C) tCur tPrev errMargin (hofDT C) st.exactTab
        st.bundleTab op ws).getD r (.not, []) =
        (bundleBlocks[g]'(by simp [bundleBlocks, hg]))[r]'(hblk_len.symm ▸ hr) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [← hblk_g, hblk_len]; exact hr), Option.getD_some]
      simp [hblk_g]
    rw [hgetr]
  have horig_g : orig.getD (n + g) false =
      IntThreshold.interpretation op (fun a => orig.getD (ws.getD a.val 0) false) := by
    have hg_ev := getD_evalCode IntThreshold.interpretation false (List.ofFn x)
      ((List.length_ofFn (f := x)).symm ▸ C.isCodeFrom_code) (List.getElem?_eq_getElem hg)
    rw [List.length_ofFn] at hg_ev
    rw [hg_ev]
    congr 1
    funext a
    have ha : a.val < ws.length := hws_len.symm ▸ a.isLt
    rw [List.getElem?_eq_getElem ha, Option.elim_some]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  constructor
  · intro idx hidx
    rw [show bundleBases.getD g 0 + 2 * idx + 1 = bundleBases.getD g 0 + (2 * idx + 1) by omega,
      hlookup (2 * idx + 1) (by omega), hlookup (2 * idx) (by omega)]
    exact hprops.2.2.1 idx hidx
  · rw [List.map_congr_left fun idx hidx => by
      have := List.mem_range.mp hidx
      rw [hlookup (2 * idx) (by omega)], horig_g]
    exact hprops.2.2.2

private theorem hofEmitLayers_inv_step_bounds {d n m : ℕ}
    {C : Circuit IntThreshold.signature n 1} (hprev : HofLayerInv d C m) (hm1 : m + 1 ≤ d) :
    (hofSt d C (m + 1)).accGates.length ≤
      n + hofSCol C (m + 1) * 2 +
        hofSLe C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) ∧
    ((hofSt d C (m + 1)).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
      n + hofSCol C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) +
        hofSLe C (m + 1) * (4 * hofLayerPrecision (hofK C) (hofE C) d *
          hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2 *
          max 1 (2 * hofK C *
            hofChebyshevBound (hofPrimeFloor (hofK C) + hofLayerPrecision (hofK C) (hofE C) d) *
            hofLayerPrecision (hofK C) (hofE C) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2)) := by
  have hgp := hofEmitLayer_step_gate_props hprev hm1
  set st := hofSt d C m
  set ℓ := m + 1
  set tCur := hofLayerPrecision (hofK C) (hofE C) (d - ℓ)
  set Jmax := hofShiftCount (hofK C) (hofB C)
  set tMax := hofLayerPrecision (hofK C) (hofE C) d
  set gateFanIn := hofMaxGateFanIn d C
  have htCur_le : tCur ≤ tMax := hofLayerPrecision_mono (Nat.sub_le d ℓ)
  set collapseBlocks := hofStepCollapseBlocks d C m
  set collapseFlat := collapseBlocks.flatten
  set bundleBlocks := hofStepBundleBlocks d C m
  set bundleFlat := bundleBlocks.flatten
  have hacc_eq := hofSt_accGates_succ d C m
  have hsum_ite (l : List ℕ) (p : ℕ → Bool) (c : ℕ) :
      (l.map fun g => if p g then c else 0).sum = l.countP p * c := by
    induction l with
    | nil => simp
    | cons a rest ih => cases hpa : p a <;> simp [hpa, ih, Nat.add_mul, Nat.add_comm]
  have hcol_len : collapseFlat.length ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = ℓ)) * 2 := by
    rw [List.length_flatten, ← hsum_ite]
    simp only [collapseBlocks, hofStepCollapseBlocks, List.map_map]
    refine List.sum_le_sum fun g _ => ?_
    simp only [Function.comp_apply]
    by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
    · rw [ite_eq_left h, decide_eq_true (show 1 ≤ (hofDT C).getD (n + g) 0 ∧
        (hofDT C).getD (n + g) 0 + 1 = ℓ by omega)]
      simp
    · simp only [h, ↓reduceIte, List.length_nil, Nat.zero_le]
  have hbun_len : bundleFlat.length ≤
      ((List.range C.code.1.length).countP fun g =>
        decide ((hofDT C).getD (n + g) 0 = ℓ)) * (4 * tMax * Jmax * (hofK C + 1) ^ 2) := by
    rw [List.length_flatten, ← hsum_ite, show bundleBlocks.map List.length =
      (List.range C.code.1.length).map fun g =>
        if h : g < C.code.1.length then
          if (hofDT C).getD (n + g) 0 = ℓ then
            (hofEmitGateBundle ℓ (hofB C) tCur
              (if ℓ = 1 then 1 else hofLayerPrecision (hofK C) (hofE C) (d - m))
              (if ℓ = 1 then 0 else hofLayerWeightCap (hofK C) (hofE C) (d - ℓ) * hofE C)
              (hofDT C) st.exactTab st.bundleTab C.code.1[g].1 C.code.1[g].2).length
          else 0
        else 0 from List.ext_getElem (by simp [bundleBlocks]) fun i _ hi₂ => by
          have hi : i < C.code.1.length := by simpa using hi₂
          simp only [bundleBlocks, hofStepBundleBlocks, List.getElem_map, List.getElem_zipIdx,
            Nat.zero_add, List.getElem_range, hi, ↓reduceDIte, ℓ, tCur, st]
          split_ifs <;> rfl]
    refine List.sum_le_sum fun g hg => ?_
    have hg' := List.mem_range.mp hg
    simp only [hg', ↓reduceDIte]
    by_cases hdep : (hofDT C).getD (n + g) 0 = ℓ
    · simp only [hdep, ↓reduceIte, decide_true]
      unfold hofEmitGateBundle
      simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, List.length_range, length_hofPrimePool]
      have hk_le := arity_le_hofRawMaxFanIn (List.getElem_mem hg')
      calc _ = 4 * tCur * hofShiftCount C.code.1[g].1.arity (hofB C) *
              (C.code.1[g].1.arity + 1) ^ 2 := by ring
        _ ≤ 4 * tMax * Jmax * (hofK C + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 htCur_le)
              (hofShiftCount_mono hk_le)) (Nat.pow_le_pow_left (Nat.add_le_add_right hk_le 1) 2)
    · simp only [hdep, ↓reduceIte, Nat.zero_le]
  have hcol_wire : (collapseFlat.map fun g => Threshold.signature.Arity g.1).sum ≤
      ((List.range C.code.1.length).countP fun g =>
        decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = ℓ)) *
          (4 * tMax * Jmax * (hofK C + 1) ^ 2) := by
    dsimp only [collapseFlat]
    rw [List.map_flatten, List.sum_flatten, List.map_map, ← hsum_ite]
    simp only [collapseBlocks, hofStepCollapseBlocks, List.map_map]
    refine List.sum_le_sum fun g hg => ?_
    have hg' := List.mem_range.mp hg
    simp only [Function.comp_apply]
    by_cases h : 2 ≤ m + 1 ∧ (hofDT C).getD (n + g) 0 = m + 1 - 1
    · rw [ite_eq_left h, decide_eq_true (show 1 ≤ (hofDT C).getD (n + g) 0 ∧
        (hofDT C).getD (n + g) 0 + 1 = ℓ by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Threshold.Op.arity, ↓reduceIte]
      have hb := hprev.bundleOk g hg' (by omega) (by omega)
      have hk_le := arity_le_hofRawMaxFanIn (List.getElem_mem hg')
      have hoff_le : ((hofSt d C m).bundleTab.getD (n + g) (0, 0)).snd ≤
          tMax * Jmax * (hofK C + 1) ^ 2 := by
        rw [hb.1]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hofLayerPrecision_mono (Nat.sub_le d m))
          (hofShiftCount_mono hk_le)) (Nat.pow_le_pow_left (Nat.add_le_add_right hk_le 1) 2)
      nlinarith
    · simp only [h, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_le]
  have hbun_wire : (bundleFlat.map fun g => Threshold.signature.Arity g.1).sum ≤
      ((List.range C.code.1.length).countP fun g =>
        decide ((hofDT C).getD (n + g) 0 = ℓ)) *
          (4 * tMax * Jmax * (hofK C + 1) ^ 2 * gateFanIn) := by
    calc (bundleFlat.map fun g => Threshold.signature.Arity g.1).sum
        ≤ (bundleFlat.map fun _ => gateFanIn).sum :=
          List.sum_le_sum fun g hg => (hgp.1 g (List.mem_append_right _ hg)).1 ▸ hgp.2 g hg
      _ = bundleFlat.length * gateFanIn := by simp [List.map_const']
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right gateFanIn hbun_len
  have hsCol_add : hofSCol C (m + 1) = hofSCol C m + ((List.range C.code.1.length).countP fun g =>
      decide (1 ≤ (hofDT C).getD (n + g) 0 ∧ (hofDT C).getD (n + g) 0 + 1 = ℓ)) :=
    countP_add_eq _ _ _ _ fun g _ => by
      set dep := (hofDT C).getD (n + g) 0
      by_cases h1 : 1 ≤ dep ∧ dep + 1 ≤ m <;> by_cases h2 : 1 ≤ dep ∧ dep + 1 = ℓ
      · omega
      · rw [decide_eq_true (show 1 ≤ dep ∧ dep + 1 ≤ m + 1 by omega), decide_eq_true h1,
          decide_eq_false h2]
        rfl
      · rw [decide_eq_true (show 1 ≤ dep ∧ dep + 1 ≤ m + 1 by omega), decide_eq_false h1,
          decide_eq_true h2]
        rfl
      · rw [decide_eq_false (show ¬ (1 ≤ dep ∧ dep + 1 ≤ m + 1) by omega), decide_eq_false h1,
          decide_eq_false h2]
        rfl
  have hsLe_add : hofSLe C (m + 1) = hofSLe C m + ((List.range C.code.1.length).countP fun g =>
      decide ((hofDT C).getD (n + g) 0 = ℓ)) :=
    countP_add_eq _ _ _ _ fun g _ => by
      set dep := (hofDT C).getD (n + g) 0
      by_cases h1 : 1 ≤ dep ∧ dep ≤ m <;> by_cases h2 : dep = ℓ
      · omega
      · rw [decide_eq_true (show 1 ≤ dep ∧ dep ≤ m + 1 by omega), decide_eq_true h1,
          decide_eq_false h2]
        rfl
      · rw [decide_eq_true (show 1 ≤ dep ∧ dep ≤ m + 1 by omega), decide_eq_false h1,
          decide_eq_true h2]
        rfl
      · rw [decide_eq_false (show ¬ (1 ≤ dep ∧ dep ≤ m + 1) by omega), decide_eq_false h1,
          decide_eq_false h2]
        rfl
  constructor
  · rw [hacc_eq, List.length_append, List.length_append, hsCol_add, hsLe_add, Nat.add_mul,
      Nat.add_mul]
    have hprevSz := hprev.sizeOk
    dsimp only [st, collapseFlat, bundleFlat, collapseBlocks, bundleBlocks, tMax, Jmax]
      at hprevSz hcol_len hbun_len ⊢
    omega
  · rw [hacc_eq, List.map_append, List.sum_append, List.map_append, List.sum_append,
      hsCol_add, hsLe_add, Nat.add_mul, Nat.add_mul]
    have hprevWr := hprev.wireOk
    dsimp only [st, collapseFlat, bundleFlat, collapseBlocks, bundleBlocks, gateFanIn,
      hofMaxGateFanIn, tMax, Jmax] at hprevWr hcol_wire hbun_wire ⊢
    omega

private theorem hofEmitLayers_inv (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    ∀ m ≤ d, HofLayerInv d C m := by
  intro m
  induction m with
  | zero => intro _; exact hofEmitLayers_inv_zero d C
  | succ m ih =>
    intro hm1
    have hprev := ih (by omega)
    have hgp := (hofEmitLayer_step_gate_props hprev hm1).1
    have hacc_eq := hofSt_accGates_succ d C m
    obtain ⟨hsz, hwr⟩ := hofEmitLayers_inv_step_bounds hprev hm1
    refine ⟨?_, ?_, ?_, ?_, ?_, hofEmitLayers_inv_step_exactOk hprev hm1,
      hofEmitLayers_inv_step_bundleOk hprev hm1, hsz, hwr⟩
    · rw [hacc_eq, Program.isCodeFrom_append]
      exact ⟨hprev.wf, Program.isCodeFrom_of_forall fun g hg =>
        ⟨(hgp g hg).1, fun w hw => by simpa only [zero_add] using (hgp g hg).2.1 w hw⟩⟩
    · rw [hacc_eq, evalCode_append]
      refine le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m) (c := 1)
        Threshold.thresholdCost _ _
        (fun g hg w hw => by rw [length_evalCode, List.length_replicate]; exact (hgp g hg).2.1 w hw)
        hprev.tdepth (fun g hg => (hgp g hg).2.2.le)
    · rw [hacc_eq, evalCode_append]
      refine le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := m + 1) (c := 1)
        (1 : Threshold.Op → ℕ) _ _
        (fun g hg w hw => by rw [length_evalCode, List.length_replicate]; exact (hgp g hg).2.1 w hw)
        hprev.rdepth (fun _ _ => le_rfl)
    · change ((hofSt d C m).exactTab.take n ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_take, hprev.exactLen,
        Nat.min_eq_left (Nat.le_add_right _ _), List.length_map, List.length_range]
    · change (List.replicate n (0, 0) ++ _).length = n + C.code.1.length
      rw [List.length_append, List.length_replicate, List.length_map, List.length_zipIdx]

private theorem hofOutWire_eq_and_lt {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    C.code.2.getD 0 0 = (C.outputs 0).toNat ∧ C.code.2.getD 0 0 < n + C.code.1.length := by
  have heq : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    change (List.ofFn fun j : Fin 1 => (C.outputs j).toNat).getD 0 0 = _
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  exact ⟨heq, heq ▸ C.toNat_outputs_lt 0⟩

private theorem hofOutWire_bundleOk {d n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hinv : HofLayerInv d C d) (h0 : (hofDT C).getD (C.code.2.getD 0 0) 0 ≠ 0)
    (hdd : (hofDT C).getD (C.code.2.getD 0 0) 0 = d) :
    let outWire := C.code.2.getD 0 0
    ∃ hg : outWire - n < C.code.1.length,
      ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd =
        hofLayerPrecision (hofK C) (hofE C) (d - d) *
          hofShiftCount C.code.1[outWire - n].1.arity (hofB C) *
          (C.code.1[outWire - n].1.arity + 1) ^ 2 ∧
      ((hofSt d C d).bundleTab.getD outWire (0, 0)).fst +
          4 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
        n + (hofSt d C d).accGates.length ∧
      ∀ x : BitString n,
        (∀ idx < 2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd,
          (evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
            (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx + 1) false =
            !(evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
              (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false) ∧
        (((hofSt d C d).bundleTab.getD outWire (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - d) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                outWire false).toNat ≤
          ((List.range (2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd)).map fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
                (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false).toNat).sum ∧
         ((List.range (2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd)).map fun idx =>
              ((evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates).getD
                (((hofSt d C d).bundleTab.getD outWire (0, 0)).fst + 2 * idx) false).toNat).sum ≤
          ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd +
            hofLayerPrecision (hofK C) (hofE C) (d - d) *
              ((evalCode IntThreshold.interpretation false (List.ofFn x) C.code.1).getD
                outWire false).toNat + hofE C) := by
  have hout_lt := (hofOutWire_eq_and_lt C).2
  have hout_ge : n ≤ C.code.2.getD 0 0 := by
    by_contra hlt; exact h0 (hofDT_input C (by omega))
  have hg : C.code.2.getD 0 0 - n < C.code.1.length := by omega
  have heq : n + (C.code.2.getD 0 0 - n) = C.code.2.getD 0 0 := by omega
  have hb := hinv.bundleOk (C.code.2.getD 0 0 - n) hg (by omega) (by rw [heq]; exact hdd)
  rw [heq] at hb
  exact ⟨hg, hb⟩

/-- `compileIntThrCode d` always produces a well-formed single-output `Threshold.signature` code
for any well-formed `IntThreshold` circuit. -/
private theorem isSome_ofCode_compileIntThrCode (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (Circuit.ofCode (σ := Threshold.signature) c.fst 1
      (compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd)).isSome := by
  rcases c with ⟨n, C⟩
  rw [Circuit.isSome_ofCode_iff]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  have hout_lt := (hofOutWire_eq_and_lt C).2
  have hconstF : Program.IsCodeFrom Threshold.signature n 0 [((Threshold.Op.threshold 0 1), [])] ∧
      ([n] : List ℕ).length = 1 ∧ ∀ i ∈ ([n] : List ℕ), i < n + 1 :=
    ⟨⟨⟨rfl, fun _ h => by simp at h⟩, trivial⟩, rfl, fun i hi => by
      rw [List.mem_singleton.mp hi]; omega⟩
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]; exact hconstF
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        exact ⟨trivial, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩
      · rw [ite_eq_right hlt]; exact hconstF
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hd : outDepth = d
      · rw [ite_eq_left hd]
        obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hd
        refine ⟨?_, rfl, fun i hi => by rw [List.mem_singleton.mp hi, List.length_append]; simp⟩
        rw [Program.isCodeFrom_append]
        refine ⟨hinv.wf, Program.isCodeFrom_of_forall fun gate hgate => ?_⟩
        rw [List.mem_singleton.mp hgate]
        refine ⟨by simp, fun w hw => ?_⟩
        simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        have hb2 := hb.2.1
        dsimp only [outWire, hofSt, hofK, hofB, hofE, hofDT] at hb2 hidx ⊢
        omega
      · rw [ite_eq_right hd]
        have hex := hinv.exactOk outWire hout_lt (Or.inr ⟨by omega, by omega⟩)
        exact ⟨hinv.wf, rfl, fun i hi => by rw [List.mem_singleton.mp hi]; exact hex.1⟩

/-- Executable DAG-shared depth-`d` Hofmeister compiler on a fixed-arity `IntThreshold` circuit
(falling back to constant `false` on `depth > d`). -/
def compileIntThrDepthCircuit (d : ℕ) {n : ℕ} (C : Circuit IntThreshold.signature n 1) :
    Circuit Threshold.signature n 1 :=
  (Circuit.ofCode (σ := Threshold.signature) n 1
    (compileIntThrCode d n C.code.fst C.code.snd)).get
    (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)

/-- Executable DAG-shared depth-`d` Hofmeister compiler from `IntThreshold.signature` to unweighted
`Threshold.signature` (falling back to constant `false` on `depth > d`). -/
@[expose] def compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Threshold.signature n 1 :=
  ⟨c.fst, compileIntThrDepthCircuit d c.snd⟩

private theorem code_compileIntThrDepth (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.code =
      compileIntThrCode d c.fst c.snd.code.fst c.snd.code.snd :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileIntThrCode d c)).symm

/-- `compileIntThrDepth d` preserves the input arity `n`. -/
theorem compileIntThrDepth_fst (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).fst = c.fst := rfl

/-- Exact semantic correctness of `compileIntThrDepth d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepth {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepth d c).snd.eval Threshold.interpretation =
      c.snd.eval IntThreshold.interpretation := by
  rcases c with ⟨n, C⟩
  dsimp only [compileIntThrDepth, compileIntThrDepthCircuit] at *
  funext x o
  rw [Subsingleton.elim o 0]
  have hcode : ((Circuit.ofCode (σ := Threshold.signature) n 1
      (compileIntThrCode d n C.code.1 C.code.2)).get
        (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)).code =
      compileIntThrCode d n C.code.1 C.code.2 :=
    code_compileIntThrDepth d ⟨n, C⟩
  rw [Circuit.eval_eq_getD _ Threshold.interpretation false x 0,
    Circuit.eval_eq_getD C IntThreshold.interpretation false x 0]
  have houtD : (((Circuit.ofCode (σ := Threshold.signature) n 1
      (compileIntThrCode d n C.code.1 C.code.2)).get
        (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)).outputs 0).toNat =
      (compileIntThrCode d n C.code.1 C.code.2).2.getD 0 0 := by
    have h2 := congrArg Prod.snd hcode
    rw [← h2]
    change _ = (List.ofFn fun j : Fin 1 =>
      (((Circuit.ofCode (σ := Threshold.signature) n 1
        (compileIntThrCode d n C.code.1 C.code.2)).get
          (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)).outputs j).toNat).getD 0 0
    rw [List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
  have hgatesD : ((Circuit.ofCode (σ := Threshold.signature) n 1
      (compileIntThrCode d n C.code.1 C.code.2)).get
        (isSome_ofCode_compileIntThrCode d ⟨n, C⟩)).code.1 =
      (compileIntThrCode d n C.code.1 C.code.2).1 := congrArg Prod.fst hcode
  rw [houtD, hgatesD]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  obtain ⟨hout_eq, hout_lt⟩ := hofOutWire_eq_and_lt C
  have hdep_eq : outDepth = C.depth := by
    have hraw := Circuit.rawDepthCode_code_eq_depth C
    have hc2 : C.code.2 = [(C.outputs 0).toNat] := by
      simp [Circuit.code, List.ofFn_succ]
    simp only [Circuit.rawDepthCode, hc2, List.foldl_cons, List.foldl_nil, Nat.zero_max] at hraw
    simpa only [outDepth, outWire, hofDT, hc2, List.getD_cons_zero] using hraw
  have hnot_gt : ¬ d < outDepth := by omega
  rw [ite_eq_right hnot_gt]
  by_cases h0 : outDepth = 0
  · rw [ite_eq_left h0]
    have hlt : outWire < n := by
      by_contra hge
      have hg : outWire - n < C.code.1.length := by omega
      have hpos := hofDT_gate_pos C hg
      have heq : n + (outWire - n) = outWire := by omega
      rw [heq] at hpos
      omega
    rw [ite_eq_left hlt]
    dsimp only
    simp only [List.getD_cons_zero]
    rw [← hout_eq, evalCode_nil]
    exact (getD_evalCode_of_lt _ _ _ _ (by rw [List.length_ofFn]; exact hlt)).symm
  · rw [ite_eq_right h0]
    have hinv := hofEmitLayers_inv d C d le_rfl
    by_cases hdd : outDepth = d
    · rw [ite_eq_left hdd]
      simp only [List.getD_cons_zero]
      obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
      set b := (hofSt d C d).bundleTab.getD outWire (0, 0)
      set evPrev := evalCode Threshold.interpretation false (List.ofFn x) (hofSt d C d).accGates
      rw [evalCode_append_singleton,
        List.getD_append_right _ _ _ _ (by rw [length_evalCode, List.length_ofFn]),
        length_evalCode, List.length_ofFn, Nat.sub_self, List.getD_cons_zero]
      have hposLen :
          ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx).length = 2 * b.snd := by
        simp
      have hevG := eval_threshold_rawGate evPrev
        ((List.range (2 * b.snd)).map fun idx => b.fst + 2 * idx) (b.snd + hofE C + 1)
      rw [hposLen] at hevG
      rw [hevG, List.map_map, ← hout_eq]
      have hbm := hb.2.2 x
      have htD : hofLayerPrecision (hofK C) (hofE C) (d - d) = hofE C + 1 := by
        simp [hofLayerPrecision]
      rw [htD] at hbm
      have h1 := hbm.2.1
      have h2 := hbm.2.2
      dsimp only [evPrev, b, hofSt, hofK, hofB, hofE, hofDT] at h1 h2 ⊢
      simp only [Function.comp_def]
      exact hof_eval_collapsed_pos h1 h2 le_rfl
    · rw [ite_eq_right hdd]
      simp only [List.getD_cons_zero]
      have hex := hinv.exactOk outWire hout_lt (Or.inr ⟨by omega, by omega⟩)
      rw [← hout_eq]
      exact (hex.2.2 x).1

private theorem depthWith_compileIntThrDepth_le (d D : ℕ) (cost : Threshold.Op → ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1)
    (hcost : ∀ m k, cost (.threshold m k) ≤ 1)
    (haccD : HofLayerInv d c.snd d →
      ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
        (List.replicate c.fst 0) (hofSt d c.snd d).accGates, v ≤ D) :
    (compileIntThrDepth d c).snd.depthWith cost ≤ D + 1 := by
  rcases c with ⟨n, C⟩
  refine Circuit.depthWith_le_of_evalCode (σ := Threshold.signature) cost _ ?_
  rw [congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩)]
  dsimp only [compileIntThrCode]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  have hconstF : ∀ v ∈ evalCode (depthInterpretation (σ := Threshold.signature) cost) 0
      (List.replicate n 0) [(.threshold 0 1, [])], v ≤ D + 1 :=
    le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1) cost
      (List.replicate n 0) _
      (fun g hg w hw => by
        rcases List.mem_singleton.mp hg with rfl
        cases hw)
      (fun v hv => by
        rw [List.eq_of_mem_replicate hv]
        omega)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        exact hcost 0 1)
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    exact hconstF
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]
        intro v hv
        rw [List.eq_of_mem_replicate hv]
        omega
      · rw [ite_eq_right hlt]
        exact hconstF
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]
        dsimp only
        obtain ⟨_, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
        rw [evalCode_append]
        refine le_of_mem_evalCode_depth_layer (σ := Threshold.signature) (D := D) (c := 1)
          cost _ _ (fun gate hgate w hw => ?_) (haccD hinv)
          (fun gate hgate => by
            rcases List.mem_singleton.mp hgate with rfl
            exact hcost _ _)
        rcases List.mem_singleton.mp hgate with rfl
        simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        rw [length_evalCode, List.length_replicate, compileIntThrDepth_fst]
        have hb2 := hb.2.1
        dsimp only [outWire, hofSt, hofK, hofB, hofE, hofDT] at hb2 hidx ⊢
        omega
      · rw [ite_eq_right hdd]
        intro v hv
        exact (haccD hinv v hv).trans (Nat.le_succ D)

/-- Exact `+1` threshold depth bound (`thresholdCost`-depth `≤ d + 1`) for all circuits. -/
theorem thresholdDepth_compileIntThrDepth_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depthWith Threshold.thresholdCost ≤ d + 1 := by
  exact depthWith_compileIntThrDepth_le d d Threshold.thresholdCost c (fun _ _ => le_rfl)
    fun hinv => hinv.tdepth

/-- Raw circuit depth bound (`depth ≤ d + 2`, at most one negation layer on original inputs). -/
theorem depth_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.depth ≤ d + 2 := by
  rw [← Circuit.depthWith_one]
  exact depthWith_compileIntThrDepth_le d (d + 1) (1 : Threshold.Op → ℕ) c (fun _ _ => le_rfl)
    fun hinv => hinv.rdepth

/-- Exact semantic correctness of `compileIntThrDepthCircuit d` on circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepthCircuit {d n : ℕ} (C : Circuit IntThreshold.signature n 1)
    (hd : C.depth ≤ d) :
    (compileIntThrDepthCircuit d C).eval Threshold.interpretation =
      C.eval IntThreshold.interpretation :=
  eval_compileIntThrDepth ⟨n, C⟩ hd

/-- Weighted threshold depth (`thresholdCost`) of `compileIntThrDepthCircuit d C` is `≤ d + 1`. -/
theorem thresholdDepth_compileIntThrDepthCircuit_le (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthCircuit d C).depthWith Threshold.thresholdCost ≤ d + 1 :=
  thresholdDepth_compileIntThrDepth_le d ⟨n, C⟩

/-- Raw depth of `compileIntThrDepthCircuit d C` is `≤ d + 2`. -/
theorem depth_compileIntThrDepthCircuit_le (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthCircuit d C).depth ≤ d + 2 :=
  depth_compileIntThrDepth_le d ⟨n, C⟩

private theorem hofSLe_SCol_le_size {n : ℕ} (C : Circuit IntThreshold.signature n 1) (d : ℕ) :
    hofSLe C d ≤ C.size ∧ hofSCol C d ≤ C.size := by
  have hs : C.code.1.length = C.size := Circuit.length_code_fst C
  exact ⟨List.countP_le_length.trans_eq (by rw [List.length_range, hs]),
    List.countP_le_length.trans_eq (by rw [List.length_range, hs])⟩

/-- Explicit `O(d)`-degree DAG gate-count bound for `compileIntThrDepth d`. -/
theorem size_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.size ≤
      hofDagSizeBound d c.fst c.snd.size (intThresholdMaxFanIn c.snd)
        (intThresholdMaxBitWidth c.snd) (intThresholdMaxCollision c.snd) := by
  rcases c with ⟨n, C⟩
  rw [← Circuit.length_code_fst, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    ← hofRawMaxCollision_eq C, ← hofRawMaxBitWidth_eq C, ← hofRawMaxFanIn_eq C]
  dsimp only [compileIntThrCode, hofDagSizeBound]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]; simp only [List.length_singleton]; omega
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]; exact Nat.zero_le _
      · rw [ite_eq_right hlt]; simp only [List.length_singleton]; omega
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      have hsz := hinv.sizeOk
      obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
      have hle_base : (hofSt d C d).accGates.length ≤
          n + C.size * (2 + 4 * hofLayerPrecision (hofK C) (hofE C) d *
            hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := by
        have h1 : hofSCol C d * 2 ≤ C.size * 2 := Nat.mul_le_mul_right 2 hsCol
        have h2 : hofSLe C d * (4 * hofLayerPrecision (hofK C) (hofE C) d *
              hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) ≤
            C.size * (4 * hofLayerPrecision (hofK C) (hofE C) d *
              hofShiftCount (hofK C) (hofB C) * (hofK C + 1) ^ 2) := Nat.mul_le_mul_right _ hsLe
        linarith
      dsimp only [hofSt, hofK, hofB, hofE, hofDT] at hle_base
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]; dsimp only; simp only [List.length_append, List.length_singleton]
        omega
      · rw [ite_eq_right hdd]; dsimp only; omega

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) bound for
`compileIntThrDepth d`. -/
theorem totalFanIn_compileIntThrDepth_le (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepth d c).snd.totalFanIn ≤
      hofDagWireBound d c.fst c.snd.size (intThresholdMaxFanIn c.snd)
        (intThresholdMaxBitWidth c.snd) (intThresholdMaxCollision c.snd) := by
  rcases c with ⟨n, C⟩
  rw [totalFanIn_eq_sum_code, congrArg Prod.fst (code_compileIntThrDepth d ⟨n, C⟩),
    ← hofRawMaxCollision_eq C, ← hofRawMaxBitWidth_eq C, ← hofRawMaxFanIn_eq C]
  dsimp only [compileIntThrCode, hofDagWireBound]
  set outWire := C.code.2.getD 0 0
  set outDepth := (hofDT C).getD outWire 0
  by_cases hgt : d < outDepth
  · rw [ite_eq_left hgt]
    simp only [List.map_singleton, List.sum_singleton, Threshold.Op.arity, Nat.zero_le]
  · rw [ite_eq_right hgt]
    by_cases h0 : outDepth = 0
    · rw [ite_eq_left h0]
      by_cases hlt : outWire < n
      · rw [ite_eq_left hlt]; exact Nat.zero_le _
      · rw [ite_eq_right hlt]
        simp only [List.map_singleton, List.sum_singleton, Threshold.Op.arity, Nat.zero_le]
    · rw [ite_eq_right h0]
      have hinv := hofEmitLayers_inv d C d le_rfl
      have hw := hinv.wireOk
      obtain ⟨hsLe, hsCol⟩ := hofSLe_SCol_le_size C d
      set Jmax := hofShiftCount (hofK C) (hofB C)
      set tMax := hofLayerPrecision (hofK C) (hofE C) d
      set gateFanIn := hofMaxGateFanIn d C
      have hbase_le :
          ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum ≤
            n + C.size * (4 * tMax * Jmax * (hofK C + 1) ^ 2 * (1 + gateFanIn)) := by
        have h1 : hofSCol C d * (4 * tMax * Jmax * (hofK C + 1) ^ 2) ≤
            C.size * (4 * tMax * Jmax * (hofK C + 1) ^ 2) := Nat.mul_le_mul_right _ hsCol
        have h2 : hofSLe C d * (4 * tMax * Jmax * (hofK C + 1) ^ 2 * gateFanIn) ≤
            C.size * (4 * tMax * Jmax * (hofK C + 1) ^ 2 * gateFanIn) :=
          Nat.mul_le_mul_right _ hsLe
        dsimp only [gateFanIn, hofMaxGateFanIn] at h2 ⊢
        linarith
      by_cases hdd : outDepth = d
      · rw [ite_eq_left hdd]
        dsimp only
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        change ((hofSt d C d).accGates.map fun g => Threshold.signature.Arity g.1).sum +
            2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤ _
        obtain ⟨hg, hb⟩ := hofOutWire_bundleOk C hinv h0 hdd
        have hk_le : C.code.1[outWire - n].1.arity ≤ hofK C :=
          arity_le_hofRawMaxFanIn (List.getElem_mem hg)
        have htD_le : hofLayerPrecision (hofK C) (hofE C) (d - d) ≤ tMax :=
          hofLayerPrecision_mono (Nat.sub_le d d)
        have hoff_le : ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
            tMax * Jmax * (hofK C + 1) ^ 2 := by
          dsimp only [outWire] at hk_le ⊢
          rw [hb.1]
          exact Nat.mul_le_mul (Nat.mul_le_mul htD_le (hofShiftCount_mono hk_le))
            (Nat.pow_le_pow_left (by omega) 2)
        have hmul2 : 2 * ((hofSt d C d).bundleTab.getD outWire (0, 0)).snd ≤
            2 * tMax * Jmax * (hofK C + 1) ^ 2 := by nlinarith
        dsimp only [hofSt, hofK, hofB, hofE, hofDT, Jmax, tMax, gateFanIn, hofMaxGateFanIn]
          at hbase_le hmul2 ⊢
        omega
      · rw [ite_eq_right hdd]
        dsimp only [hofSt, hofK, hofB, hofE, hofDT, Jmax, tMax, gateFanIn, hofMaxGateFanIn]
          at hbase_le ⊢
        omega

/-- Explicit `O(d)`-degree DAG gate-count bound for `compileIntThrDepthCircuit d`. -/
theorem size_compileIntThrDepthCircuit_le (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthCircuit d C).size ≤
      hofDagSizeBound d n C.size (intThresholdMaxFanIn C) (intThresholdMaxBitWidth C)
        (intThresholdMaxCollision C) :=
  size_compileIntThrDepth_le d ⟨n, C⟩

/-- Explicit `O(d)`-degree DAG wire-count bound for `compileIntThrDepthCircuit d`. -/
theorem totalFanIn_compileIntThrDepthCircuit_le (d : ℕ) {n : ℕ}
    (C : Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthCircuit d C).totalFanIn ≤
      hofDagWireBound d n C.size (intThresholdMaxFanIn C) (intThresholdMaxBitWidth C)
        (intThresholdMaxCollision C) :=
  totalFanIn_compileIntThrDepth_le d ⟨n, C⟩

/-! #### Polynomial-time certificates for `compileIntThrDepth` -/

section PolyTimeCompiler

open ComputableInPolyTime

private theorem cpt_intThresholdOp_weightsBias :
    ComputableInPolyTime intThresholdOpToWeightsBias
      encIntThresholdOp (encProd (encList encIntBin) encIntBin) :=
  (id' (encIn := encIntThresholdOp)).of_enc_eq fun _ => rfl

private theorem cpt_intThresholdOp_weights :
    ComputableInPolyTime (fun op : IntThreshold.Op => List.ofFn op.weight)
      encIntThresholdOp (encList encIntBin) :=
  cpt_intThresholdOp_weightsBias.fst'

private theorem cpt_intThresholdOp_bias :
    ComputableInPolyTime IntThreshold.Op.bias encIntThresholdOp encIntBin :=
  cpt_intThresholdOp_weightsBias.snd'

private theorem cpt_intThresholdOp_arity :
    ComputableInPolyTime IntThreshold.Op.arity encIntThresholdOp encUnary :=
  ((length (enc := encIntBin)).comp cpt_intThresholdOp_weights).of_enc_eq fun op => by
    simp only [Function.comp_apply, List.length_ofFn]

private theorem cpt_mkThresholdOp :
    ComputableInPolyTime (fun p : ℕ × ℕ => Threshold.Op.threshold p.1 p.2)
      (encProd encUnary encNat) encThresholdOp :=
  (optionSome (encProd encUnary encNat)).of_enc_eq fun _ => rfl

private theorem cpt_intThresholdBitWidth :
    ComputableInPolyTime intThresholdBitWidth encIntThresholdOp encUnary := by
  have hbias := binary_size.comp (intBin_natAbs.comp cpt_intThresholdOp_bias)
  have hws := (map (binary_size.comp intBin_natAbs)).comp cpt_intThresholdOp_weights
  have hmaxWs := (unary_foldl_max 0).comp hws
  exact (unary_max.comp (hbias.prod hmaxWs)).of_enc_eq fun op => congrArg encUnary (by
    unfold intThresholdBitWidth
    simp only [Function.comp_apply, List.map_ofFn]
    rfl)

private theorem cpt_hofRawMaxBitWidth :
    ComputableInPolyTime hofRawMaxBitWidth
      (encList (Circuit.encGate encIntThresholdOp)) encUnary := by
  have hmap := map (cpt_intThresholdBitWidth.comp (fst encIntThresholdOp (encList encNat)))
  exact ((unary_foldl_max 0).comp hmap).of_enc_eq fun gates => congrArg encUnary (by
    unfold hofRawMaxBitWidth
    rw [foldl_max_map]
    rfl)

private theorem cpt_hofRawMaxFanIn :
    ComputableInPolyTime hofRawMaxFanIn
      (encList (Circuit.encGate encIntThresholdOp)) encUnary := by
  have hmap := map (cpt_intThresholdOp_arity.comp (fst encIntThresholdOp (encList encNat)))
  exact ((unary_foldl_max 0).comp hmap).of_enc_eq fun gates => congrArg encUnary (by
    unfold hofRawMaxFanIn
    rw [foldl_max_map]
    rfl)

private theorem cpt_hofShiftCount :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofShiftCount p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold hofShiftCount; fun_prop

private theorem cpt_hofLogBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofLogBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold hofLogBound hofShiftCount
  have hsq : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + 3) ^ 2)
      (encProd encUnary encUnary) encUnary :=
    (unary_mul' (unary_add' (fst encUnary encUnary) (const 3))
      (unary_add' (fst encUnary encUnary) (const 3))).of_enc_eq fun p =>
      congrArg encUnary (by ring)
  have hlog2 := unary_log_two.comp hsq
  have hshift := cpt_hofShiftCount
  exact (unary_add' (unary_add' hshift hlog2) (const 1)).of_enc_eq fun _ => rfl

private theorem cpt_hofPrimeFloor :
    ComputableInPolyTime hofPrimeFloor encUnary encUnary := by
  unfold hofPrimeFloor; fun_prop

private theorem cpt_hofCollisionBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofCollisionBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold hofCollisionBound
  have hden : ComputableInPolyTime (fun p : ℕ × ℕ => max 1 (Nat.log 2 (hofPrimeFloor p.1 + 1)))
      (encProd encUnary encUnary) encUnary :=
    unary_max.comp ((const 1).prod (unary_log_two.comp
      (unary_add' (cpt_hofPrimeFloor.comp (fst encUnary encUnary)) (const 1))))
  have hquot : ComputableInPolyTime
      (fun p : ℕ × ℕ => hofLogBound p.1 p.2 / max 1 (Nat.log 2 (hofPrimeFloor p.1 + 1)))
      (encProd encUnary encUnary) encUnary :=
    unary_div.comp (cpt_hofLogBound.prod hden)
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + 1) * (p.1 + 2))
      (encProd encUnary encUnary) encUnary := by fun_prop
  exact unary_mul' (unary_mul' cpt_hofShiftCount hpair) hquot

private theorem cpt_hofRawMaxCollision :
    ComputableInPolyTime (fun p : ℕ × List (IntThreshold.Op × List ℕ) =>
        hofRawMaxCollision p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate encIntThresholdOp))) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (IntThreshold.Op × List ℕ) => hofCollisionBound q.2.1.arity q.1)
      (encProd encUnary (Circuit.encGate encIntThresholdOp)) encUnary :=
    cpt_hofCollisionBound.comp
      ((cpt_intThresholdOp_arity.comp ((snd _ _).fst')).prod (fst _ _))
  have hmap := mapWith hstep (fst encUnary (encList (Circuit.encGate encIntThresholdOp)))
    (snd encUnary (encList (Circuit.encGate encIntThresholdOp)))
  exact ((unary_foldl_max 0).comp hmap).of_enc_eq fun p => congrArg encUnary (by
    unfold hofRawMaxCollision
    rw [foldl_max_map]
    rfl)

private theorem cpt_hofChebyshevBound :
    ComputableInPolyTime hofChebyshevBound encUnary encUnary := by
  unfold hofChebyshevBound; fun_prop

private theorem cpt_hofPrimePool :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofPrimePool p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  have hub : ComputableInPolyTime
      (fun p : ℕ × ℕ => hofChebyshevBound (hofPrimeFloor p.1 + p.2) + 1)
      (encProd encUnary encUnary) encUnary :=
    unary_add' (cpt_hofChebyshevBound.comp
      (unary_add' (cpt_hofPrimeFloor.comp (fst encUnary encUnary)) (snd encUnary encUnary)))
      (const 1)
  have htest : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => decide (hofPrimeFloor q.1.1 < q.2) && decide q.2.Prime)
      (encProd (encProd encUnary encUnary) encUnary) encBool :=
    bool_and'
      (unary_lt' (cpt_hofPrimeFloor.comp ((fst _ _).fst')) (snd _ _))
      (unary_decide_prime.comp (snd _ _))
  have hfilt := filterWithInput
    (test := fun (p : ℕ × ℕ) (x : ℕ) => decide (hofPrimeFloor p.1 < x) && decide x.Prime)
    (range.comp hub) htest
  exact listTakeWithInput hfilt (snd encUnary encUnary)

private theorem cpt_hofLayerPrecision (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofLayerPrecision p.1 p.2 r)
      (encProd encUnary encUnary) encUnary := by
  induction r with
  | zero =>
    change ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1) (encProd encUnary encUnary) encUnary
    fun_prop
  | succ r ih =>
    have hK := fst encUnary encUnary
    have hE := snd encUnary encUnary
    have hW := unary_mul' hK (cpt_hofChebyshevBound.comp
      (unary_add' (cpt_hofPrimeFloor.comp hK) ih))
    have h2WE1 := unary_add' (unary_mul' (unary_mul' (const 2) hW) hE) (const 1)
    exact (unary_max.comp ((unary_add' hE (const 1)).prod h2WE1)).of_enc_eq fun _ => rfl

private theorem cpt_hofLayerWeightCap (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => hofLayerWeightCap p.1 p.2 r)
      (encProd encUnary encUnary) encUnary := by
  have hK := fst encUnary encUnary
  exact unary_mul' hK (cpt_hofChebyshevBound.comp
    (unary_add' (cpt_hofPrimeFloor.comp hK) (cpt_hofLayerPrecision r)))

private theorem hofPrefixSums_eq_foldl (start : ℕ) (ls : List ℕ) :
    hofPrefixSums start ls =
      (ls.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start)).1 := by
  obtain ⟨h1, _, h3⟩ := foldl_prefixBases_spec ls start
  refine List.ext_getElem (by rw [hofPrefixSums_length, h1]) fun i hi₁ hi₂ => ?_
  have hi : i < ls.length := by rwa [hofPrefixSums_length] at hi₁
  have hl : (hofPrefixSums start ls)[i] = (hofPrefixSums start ls).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
  have hr : (ls.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start)).1[i] =
      (ls.foldl (fun (p : List ℕ × ℕ) sz => (p.1 ++ [p.2], p.2 + sz)) ([], start)).1.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
  rw [hl, hr, hofPrefixSums_getD start ls hi, h3 i hi]

private theorem sum_le_length_encList_unary (l : List ℕ) :
    l.sum ≤ (encList encUnary l).length := by
  rw [length_encList]
  have h : l.sum ≤ (l.map fun x => 2 * (encUnary x).length + 1).sum := by
    calc l.sum = (l.map id).sum := by rw [List.map_id]
      _ ≤ (l.map fun x => 2 * (encUnary x).length + 1).sum :=
        List.sum_le_sum fun x _ => by enc_len [id_eq]
  omega

private theorem cpt_hofPrefixSums :
    ComputableInPolyTime (fun p : ℕ × List ℕ => hofPrefixSums p.1 p.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  have hstep := cpt_prefixBases_step
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        p.2.foldl (fun (q : List ℕ × ℕ) sz => (q.1 ++ [q.2], q.2 + sz)) ([], p.1))
      (encProd encUnary (encList encUnary)) (encProd (encList encUnary) encUnary) := by
    refine foldl' (snd encUnary (encList encUnary))
      ((const []).prod (fst encUnary (encList encUnary)))
      hstep
      (B := fun p =>
        let L := (encProd encUnary (encList encUnary) p).length
        2 * (L * (2 * (2 * L) + 1)) + 1 + 2 * L)
      (by growth_poly)
      fun p i _ => ?_
    set L := p.2.take i
    set N := (encProd encUnary (encList encUnary) p).length
    have hp1 : p.1 ≤ N := by
      have := length_le_encProd_left encUnary (encList encUnary) p
      simpa only [encUnary_apply, List.length_replicate] using this
    have hp2_len : p.2.length ≤ N := by
      have h1 : p.2.length ≤ (encList encUnary p.2).length :=
        SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2
      exact h1.trans (length_le_encProd_right encUnary (encList encUnary) p)
    have hp2_sum : p.2.sum ≤ N :=
      (sum_le_length_encList_unary p.2).trans
        (length_le_encProd_right encUnary (encList encUnary) p)
    have hLlen : L.length ≤ N := by
      have h1 : L.length ≤ p.2.length := by
        simp only [L, List.length_take]; exact Nat.min_le_right _ _
      exact h1.trans hp2_len
    have hLsum : L.sum ≤ N :=
      (List.Sublist.sum_le_sum (List.take_sublist i p.2) (fun _ _ => Nat.zero_le _)).trans hp2_sum
    exact length_encPair_foldl_prefixBases_le L p.1 N (2 * N) hLlen (by omega)
  exact hfold.fst'.of_enc_eq fun p => congrArg (encList encUnary) (hofPrefixSums_eq_foldl p.1 p.2)

private theorem cpt_trunc2 :
    ComputableInPolyTime (fun p : ℤ × ℕ => trunc2 p.1 p.2)
      (encProd encIntBin encUnary) encIntBin := by
  have hsign := intBin_isNeg.comp (fst encIntBin encUnary)
  have hmag := binary_shiftRight' (intBin_natAbs.comp (fst encIntBin encUnary))
    (unary_to_binary.comp (snd encIntBin encUnary))
  exact (intBin_signMagnitude' hsign hmag).of_enc_eq fun p => congrArg encIntBin (by
    unfold trunc2
    simp only [Function.comp_apply, Nat.shiftRight_eq_div_pow]
    by_cases h : 0 ≤ p.1
    · have hnot : ¬ p.1 < 0 := by omega
      simp only [h, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hlt : p.1 < 0 := by omega
      simp only [h, hlt, decide_true, ↓reduceIte])

private theorem cpt_hofCoeff0 :
    ComputableInPolyTime (fun p : ℕ × ℤ => hofCoeff0 p.1 p.2)
      (encProd encUnary encIntBin) encIntBin := by
  have hk2 := intBin_natCast_unary.comp (unary_add' (fst encUnary encIntBin) (const 2))
  have h2b1 := intBin_add' (intBin_mul' (const (2 : ℤ)) (snd encUnary encIntBin)) (const 1)
  exact (intBin_mul' (intBin_neg.comp hk2) h2b1).of_enc_eq fun _ => rfl

private theorem cpt_hofCoeffW :
    ComputableInPolyTime (fun p : ℕ × ℤ => hofCoeffW p.1 p.2)
      (encProd encUnary encIntBin) encIntBin := by
  have hk2 := intBin_natCast_unary.comp (unary_add' (fst encUnary encIntBin) (const 2))
  exact (intBin_mul' (intBin_mul' (const (2 : ℤ)) hk2) (snd encUnary encIntBin)).of_enc_eq
    fun _ => rfl

private theorem cpt_hofMixedCoeff :
    ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => hofMixedCoeff p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntBin) encUnary) encIntBin := by
  have hk := (fst (encProd encUnary encIntBin) encUnary).fst'
  have hc := (fst (encProd encUnary encIntBin) encUnary).snd'
  have hj := snd (encProd encUnary encIntBin) encUnary
  have ht1 := cpt_trunc2.comp (hc.prod hj)
  have ht2 := cpt_trunc2.comp (hc.prod (unary_add' hj (const 1)))
  have hmul := intBin_add' (intBin_mul' (const (2 : ℤ)) (intBin_natCast_unary.comp hk)) (const 1)
  exact (intBin_add' ht1 (intBin_mul' hmul ht2)).of_enc_eq fun _ => rfl

private theorem cpt_intUnary_to_intBin :
    ComputableInPolyTime (id : ℤ → ℤ) encIntUnary encIntBin := by
  exact (intBin_signMagnitude' int_neg (unary_to_binary.comp int_natAbs)).of_enc_eq fun z =>
    congrArg encIntBin (by
      simp only [Function.comp_apply, id_eq]
      by_cases h : z < 0
      · simp only [h, decide_true, ↓reduceIte]
        have := Int.ofNat_natAbs_of_nonpos h.le
        omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (Int.natAbs_of_nonneg (not_lt.mp h)).symm)

private theorem cpt_hofPosLane {α : Type} {enc : α ↪ List Bool}
    {fBase fOff : α → ℕ} (hBase : ComputableInPolyTime fBase enc encNat)
    (hOff : ComputableInPolyTime fOff enc encUnary) :
    ComputableInPolyTime (fun a => (List.range (2 * fOff a)).map fun idx => fBase a + 2 * idx)
      enc (encList encNat) := by
  have hposStep : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2 * p.2)
      (encProd encNat encUnary) encNat :=
    binary_add' (fst encNat encUnary) (unary_to_binary.comp (unary_mul' (const 2) (snd _ _)))
  exact mapWith hposStep hBase (range.comp (unary_mul' (const 2) hOff))

private theorem cpt_hofNegLane {α : Type} {enc : α ↪ List Bool}
    {fBase fOff : α → ℕ} (hBase : ComputableInPolyTime fBase enc encNat)
    (hOff : ComputableInPolyTime fOff enc encUnary) :
    ComputableInPolyTime (fun a => (List.range (2 * fOff a)).map fun idx => fBase a + 2 * idx + 1)
      enc (encList encNat) := by
  have hnegStep : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2 * p.2 + 1)
      (encProd encNat encUnary) encNat :=
    binary_add'
      (binary_add' (fst encNat encUnary) (unary_to_binary.comp (unary_mul' (const 2) (snd _ _))))
      (const 1)
  exact mapWith hnegStep hBase (range.comp (unary_mul' (const 2) hOff))

private theorem cpt_hofPrevLayerCond {α : Type} {enc : α ↪ List Bool}
    {fℓ fdu : α → ℕ} (hℓ : ComputableInPolyTime fℓ enc encUnary)
    (hdu : ComputableInPolyTime fdu enc encUnary) :
    ComputableInPolyTime (fun a => decide (2 ≤ fℓ a ∧ fdu a = fℓ a - 1)) enc encBool :=
  (bool_and' (unary_le' (const 2) hℓ) (decide_eq' hdu (unary_sub' hℓ (const 1)))).of_enc_eq
    fun a => congrArg encBool (by simp only [Bool.decide_and])

private abbrev HofEmitGateCtx : Type :=
  ((ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) × (List ℕ × List ℤ × ℤ)

private abbrev encHofEmitGateCtx : HofEmitGateCtx ↪ List Bool :=
  encProd
    (encProd (encProd encUnary (encProd encUnary encUnary))
      (encProd (encList encUnary)
        (encProd (encList (encProd encNat encNat)) (encList (encProd encNat encUnary)))))
    (encProd (encList encNat) (encProd (encList encIntUnary) encIntBin))

private theorem cpt_hofEmitSignedGate :
    ComputableInPolyTime
      (fun ctx : HofEmitGateCtx =>
        hofEmitSignedGate ctx.1.1.1 ctx.1.1.2.1 ctx.1.1.2.2
          ctx.1.2.1 ctx.1.2.2.1 ctx.1.2.2.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2)
      encHofEmitGateCtx (Circuit.encGate encThresholdOp) := by
  have h1 := (id' (encIn := encHofEmitGateCtx)).fst'
  have h2 := (id' (encIn := encHofEmitGateCtx)).snd'
  have hℓ := h1.fst'.fst'
  have htPrev := h1.fst'.snd'.fst'
  have herr := h1.fst'.snd'.snd'
  have hdt := h1.snd'.fst'
  have hex := h1.snd'.snd'.fst'
  have hbun := h1.snd'.snd'.snd'
  have hpairs := (zip encNat encIntUnary).comp (h2.fst'.prod h2.snd'.fst')
  have hq1 := fst encHofEmitGateCtx (encProd encNat encIntUnary)
  have hu := (snd encHofEmitGateCtx (encProd encNat encIntUnary)).fst'
  have hα := (snd encHofEmitGateCtx (encProd encNat encIntUnary)).snd'
  have htPrevq := htPrev.comp hq1
  have hcond := cpt_hofPrevLayerCond (hℓ.comp hq1)
    (listGetD_binary (encA := encUnary) 0 (hdt.comp hq1) hu)
  have hbu := listGetD_binary (encA := encProd encNat encUnary) (0, 0) (hbun.comp hq1) hu
  have hw_nn := intBin_le' (const (0 : ℤ))
    (intBin_mul' (intBin_natCast_unary.comp htPrevq) (cpt_intUnary_to_intBin.comp hα))
  have hw_abs : ComputableInPolyTime
      (fun q : HofEmitGateCtx × (ℕ × ℤ) => ((q.1.1.1.2.1 : ℤ) * q.2.2).natAbs)
      (encProd encHofEmitGateCtx (encProd encNat encIntUnary)) encUnary :=
    (unary_mul' htPrevq (int_natAbs.comp hα)).of_enc_eq fun q => congrArg encUnary (by
      simp only [Function.comp_apply, Int.natAbs_mul, Int.natAbs_natCast])
  have hα_nn : ComputableInPolyTime (fun q : HofEmitGateCtx × (ℕ × ℤ) => decide (0 ≤ q.2.2))
      (encProd encHofEmitGateCtx (encProd encNat encIntUnary)) encBool :=
    (bool_not.comp (int_neg.comp hα)).of_enc_eq fun q => congrArg encBool (by
      by_cases h : q.2.2 < 0
      · simp [h]
      · simp [h]
        omega)
  have hlane := hα_nn.ite' (cpt_hofPosLane hbu.fst' hbu.snd') (cpt_hofNegLane hbu.fst' hbu.snd')
  have hbunBranch := (flatten encNat).comp (replicate (int_natAbs.comp hα) hlane)
  have hexu := listGetD_binary (encA := encProd encNat encNat) (0, 0) (hex.comp hq1) hu
  have hwireStep := hcond.ite' hbunBranch
    (hw_nn.ite' (replicate hw_abs hexu.fst') (replicate hw_abs hexu.snd'))
  have hallWires := flatMapWith hwireStep id' hpairs
  have hadjStep := hcond.ite'
    (intBin_natCast_unary.comp (unary_mul' (int_natAbs.comp hα) hbu.snd'))
    (hw_nn.ite' (const (encOut := encIntBin) (0 : ℤ)) (intBin_natCast_unary.comp hw_abs))
  have hadj := intBin_sum.comp (mapWith hadjStep id' hpairs)
  have hM := (length (enc := encNat)).comp hallWires
  have hrhs := intBin_add' (intBin_sub' (intBin_mul' (intBin_natCast_unary.comp htPrev)
    h2.snd'.snd') (intBin_natCast_unary.comp herr)) hadj
  have hcutoff := (intBin_le' hrhs (const (0 : ℤ))).ite' (const (encOut := encNat) 0)
    ((intBin_lt' (intBin_natCast_unary.comp hM) hrhs).ite'
      (unary_to_binary.comp (unary_add' hM (const 1))) (intBin_toNat.comp hrhs))
  exact ((cpt_mkThresholdOp.comp (hM.prod hcutoff)).prod hallWires).of_enc_eq fun ctx =>
    congrArg (Circuit.encGate encThresholdOp) (by
      unfold hofEmitSignedGate
      simp only [Function.comp_apply, id_eq, decide_eq_true_eq])

private abbrev HofBundleCtx : Type :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) × (IntThreshold.Op × List ℕ)

private abbrev encHofBundleCtx : HofBundleCtx ↪ List Bool :=
  encProd
    (encProd (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
      (encProd (encList encUnary)
        (encProd (encList (encProd encNat encNat)) (encList (encProd encNat encUnary)))))
    (Circuit.encGate encIntThresholdOp)

private theorem cpt_hofEmitGateBundle :
    ComputableInPolyTime
      (fun ctx : HofBundleCtx =>
        hofEmitGateBundle ctx.1.1.1 ctx.1.1.2.1 ctx.1.1.2.2.1 ctx.1.1.2.2.2.1 ctx.1.1.2.2.2.2
          ctx.1.2.1 ctx.1.2.2.1 ctx.1.2.2.2 ctx.2.1 ctx.2.2)
      encHofBundleCtx (encList (Circuit.encGate encThresholdOp)) := by
  have h1 := (id' (encIn := encHofBundleCtx)).fst'
  have h2 := (id' (encIn := encHofBundleCtx)).snd'
  have hℓ := h1.fst'.fst'
  have hB := h1.fst'.snd'.fst'
  have htCur := h1.fst'.snd'.snd'.fst'
  have htPrev := h1.fst'.snd'.snd'.snd'.fst'
  have herr := h1.fst'.snd'.snd'.snd'.snd'
  have htabs := h1.snd'
  have hop := h2.fst'
  have hk := cpt_intThresholdOp_arity.comp hop
  have hJ := cpt_hofShiftCount.comp (hk.prod hB)
  have hP := cpt_hofPrimePool.comp (hk.prod htCur)
  let encP1 := encProd encHofBundleCtx encUnary
  let encP2 := encProd encP1 encUnary
  let encP3 := encProd encP2 encUnary
  let encP4 := encProd encP3 encUnary
  have hp4_q := snd encP3 encUnary
  have hp4_idx := (fst encP3 encUnary).snd'
  have hp4_j := (fst encP3 encUnary).fst'.snd'
  have hp4_p := (fst encP3 encUnary).fst'.fst'.snd'
  have hp4_c := (fst encP3 encUnary).fst'.fst'.fst'
  have hp4_k := hk.comp hp4_c
  have hp4_c0 := cpt_hofCoeff0.comp (hp4_k.prod (cpt_intThresholdOp_bias.comp (hop.comp hp4_c)))
  have hp4_cw := mapWith cpt_hofCoeffW hp4_k (cpt_intThresholdOp_weights.comp (hop.comp hp4_c))
  have hp4_r0 := intBin_emodNat' (cpt_hofMixedCoeff.comp ((hp4_k.prod hp4_c0).prod hp4_j))
    (unary_to_binary.comp hp4_p)
  have hposElem : ComputableInPolyTime
      (fun a : ((ℕ × ℕ) × ℕ) × ℤ =>
        ((min a.1.1.2 ((hofMixedCoeff a.1.1.1 a.2 a.1.2 % (a.1.1.2 : ℤ)).toNat) : ℕ) : ℤ))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encIntBin) encIntUnary := by
    let encA := encProd (encProd (encProd encUnary encUnary) encUnary) encIntBin
    have ha1 := (id' (encIn := encA)).fst'
    exact int_natCast.comp (binary_min_unary' ha1.fst'.snd'
      (intBin_emodNat' (cpt_hofMixedCoeff.comp ((ha1.fst'.fst'.prod (snd _ _)).prod ha1.snd'))
        (unary_to_binary.comp ha1.fst'.snd')))
  have hnegElem : ComputableInPolyTime (fun z : ℤ => -z) encIntUnary encIntUnary :=
    (int_sub.comp ((const (0 : ℤ)).prod id')).of_enc_eq fun z =>
      congrArg encIntUnary (by dsimp only [Function.comp_apply]; omega)
  have hp4_posW := mapWith hposElem ((hp4_k.prod hp4_p).prod hp4_j) hp4_cw
  have hp4_negW := (map hnegElem).comp hp4_posW
  have hp4_lo : ComputableInPolyTime
      (fun s : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ =>
        hofIntervalLo s.1.1.1.1.2.1.arity (s.1.2 + 1)) encP4 encUnary := by
    unfold hofIntervalLo
    polytime
  have hp4_hi : ComputableInPolyTime
      (fun s : (((HofBundleCtx × ℕ) × ℕ) × ℕ) × ℕ =>
        hofIntervalHi s.1.1.1.1.2.1.arity (s.1.2 + 1)) encP4 encUnary := by
    unfold hofIntervalHi
    polytime
  have hp4_qp := unary_to_binary.comp (unary_mul' hp4_q hp4_p)
  have hp4_θPos := intBin_sub'
    (intBin_natCast.comp (binary_add' hp4_qp (unary_to_binary.comp hp4_lo)))
    (intBin_natCast.comp hp4_r0)
  have hp4_θNeg := intBin_sub' (intBin_natCast.comp hp4_r0)
    (intBin_natCast.comp (binary_add' hp4_qp (unary_to_binary.comp hp4_hi)))
  have hp4_base := ((hℓ.comp hp4_c).prod ((htPrev.comp hp4_c).prod (herr.comp hp4_c))).prod
    (htabs.comp hp4_c)
  have hp4_ws := h2.snd'.comp hp4_c
  have hg0 := cpt_hofEmitSignedGate.comp (hp4_base.prod (hp4_ws.prod (hp4_posW.prod hp4_θPos)))
  have hg1 := cpt_hofEmitSignedGate.comp
    (hp4_base.prod (hp4_ws.prod (hp4_negW.prod (intBin_sub' (const 1) hp4_θPos))))
  have hg2 := cpt_hofEmitSignedGate.comp (hp4_base.prod (hp4_ws.prod (hp4_negW.prod hp4_θNeg)))
  have hg3 := cpt_hofEmitSignedGate.comp
    (hp4_base.prod (hp4_ws.prod (hp4_posW.prod (intBin_sub' (const 1) hp4_θNeg))))
  have hquad4 := cons' hg0 (cons' hg1 (cons' hg2 (cons' hg3 (const []))))
  have hloopQ := flatMapWith hquad4 id'
    (range.comp (unary_add' (hk.comp ((id' (encIn := encP3)).fst'.fst'.fst')) (const 1)))
  have hloopIdx := flatMapWith hloopQ id'
    (range.comp (unary_add' (hk.comp ((id' (encIn := encP2)).fst'.fst')) (const 1)))
  have hloopJ := flatMapWith hloopIdx id' (range.comp (hJ.comp ((id' (encIn := encP1)).fst')))
  refine (flatMapWith hloopJ id' hP).of_enc_eq fun ctx =>
    congrArg (encList (Circuit.encGate encThresholdOp)) ?_
  unfold hofEmitGateBundle
  refine List.flatMap_congr fun p hp => List.flatMap_congr fun j _ => ?_
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (mem_hofPrimePool_spec hp).1.pos
  have hposEq :
      (((List.ofFn ctx.2.1.weight).map (fun a => hofCoeffW ctx.2.1.arity a)).map fun c =>
          ((min p (hofMixedCoeff ctx.2.1.arity c j % (p : ℤ)).toNat : ℕ) : ℤ)) =
      ((List.ofFn fun i => hofCoeffW ctx.2.1.arity (ctx.2.1.weight i)).map fun c =>
          ((hofMixedCoeff ctx.2.1.arity c j % (p : ℤ)).toNat : ℤ)) := by
    rw [List.map_ofFn]
    refine List.map_congr_left fun c _ => ?_
    have hlt := Int.emod_lt_of_pos (hofMixedCoeff ctx.2.1.arity c j) hpZ_pos
    have hnn := Int.emod_nonneg (hofMixedCoeff ctx.2.1.arity c j) hpZ_pos.ne'
    rw [Nat.min_eq_right (by omega)]
  exact List.flatMap_congr fun idx _ => List.flatMap_congr fun q _ => by
    simp only [Function.comp_apply, hposEq]

private abbrev encHofLayerState : HofLayerState ↪ List Bool :=
  (Function.Embedding.mk
    (fun st : HofLayerState => (st.accGates, (st.exactTab, st.bundleTab)))
    (fun s₁ s₂ h => by
      rcases s₁ with ⟨a₁, e₁, b₁⟩
      rcases s₂ with ⟨a₂, e₂, b₂⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl)).trans
    (encProd (encList (Circuit.encGate encThresholdOp))
      (encProd (encList (encProd encNat encNat)) (encList (encProd encNat encUnary))))

private abbrev HofLayerCtx : Type :=
  (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × (List (IntThreshold.Op × List ℕ) × List ℕ)) × HofLayerState

private abbrev encHofLayerCtx : HofLayerCtx ↪ List Bool :=
  encProd
    (encProd
      (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
      (encProd (encList (Circuit.encGate encIntThresholdOp)) (encList encUnary)))
    encHofLayerState

private theorem cpt_hofEmitLayer :
    ComputableInPolyTime
      (fun ctx : HofLayerCtx =>
        hofEmitLayer ctx.1.1.1.1 ctx.1.1.1.2.1 ctx.1.1.1.2.2
          ctx.1.1.2.1 ctx.1.1.2.2.1 ctx.1.1.2.2.2.1 ctx.1.1.2.2.2.2
          ctx.1.2.1 ctx.1.2.2 ctx.2)
      encHofLayerCtx encHofLayerState := by
  have h1 := (id' (encIn := encHofLayerCtx)).fst'
  have hn := h1.fst'.fst'.fst'
  have hB := h1.fst'.fst'.snd'.fst'
  have hE := h1.fst'.fst'.snd'.snd'
  have hℓ := h1.fst'.snd'.fst'
  have htCur := h1.fst'.snd'.snd'.fst'
  have htPrev := h1.fst'.snd'.snd'.snd'.fst'
  have herr := h1.fst'.snd'.snd'.snd'.snd'
  have hgates := h1.snd'.fst'
  have hdt := h1.snd'.snd'
  have hstTriple : ComputableInPolyTime
      (fun c : HofLayerCtx => (c.2.accGates, (c.2.exactTab, c.2.bundleTab)))
      encHofLayerCtx
      (encProd (encList (Circuit.encGate encThresholdOp))
        (encProd (encList (encProd encNat encNat)) (encList (encProd encNat encUnary)))) :=
    (id' (encIn := encHofLayerCtx)).snd'.of_enc_eq fun _ => rfl
  have hacc := hstTriple.fst'
  have hex := hstTriple.snd'.fst'
  have hbun := hstTriple.snd'.snd'
  have hs := (length (enc := Circuit.encGate encIntThresholdOp)).comp hgates
  have hstartCol := unary_add' hn ((length (enc := Circuit.encGate encThresholdOp)).comp hacc)
  have hcolBlkStep := by
    have hq1 := fst encHofLayerCtx encUnary
    have hu := unary_add' (hn.comp hq1) (snd encHofLayerCtx encUnary)
    have hcond := cpt_hofPrevLayerCond (hℓ.comp hq1)
      ((listGetD (encA := encUnary) (encL := encList encUnary) 0).comp ((hdt.comp hq1).prod hu))
    have hb := (listGetD (encA := encProd encNat encUnary)
      (encL := encList (encProd encNat encUnary)) (0, 0)).comp ((hbun.comp hq1).prod hu)
    have h2off := unary_mul' (const 2) hb.snd'
    have hop1 := cpt_mkThresholdOp.comp
      (h2off.prod (unary_to_binary.comp (unary_add' (unary_add' hb.snd' (hE.comp hq1)) (const 1))))
    have hop2 := cpt_mkThresholdOp.comp
      (h2off.prod (unary_to_binary.comp (unary_sub' hb.snd' (hE.comp hq1))))
    exact hcond.ite' (cons' (hop1.prod (cpt_hofPosLane hb.fst' hb.snd'))
      (cons' (hop2.prod (cpt_hofNegLane hb.fst' hb.snd')) (const []))) (const [])
  have hcolBlocks := mapWith hcolBlkStep id' (range.comp hs)
  have hcolBases := cpt_hofPrefixSums.comp
    (hstartCol.prod ((map (length (enc := Circuit.encGate encThresholdOp))).comp hcolBlocks))
  have hcolFlat := (flatten (Circuit.encGate encThresholdOp)).comp hcolBlocks
  have hexStep := by
    let encQ := encProd (encProd encHofLayerCtx (encList encUnary)) encUnary
    have hctx := (id' (encIn := encQ)).fst'.fst'
    have hg := (id' (encIn := encQ)).snd'
    have hu := unary_add' (hn.comp hctx) hg
    have hcond := cpt_hofPrevLayerCond (hℓ.comp hctx)
      ((listGetD (encA := encUnary) (encL := encList encUnary) 0).comp ((hdt.comp hctx).prod hu))
    have hb := (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((id' (encIn := encQ)).fst'.snd'.prod hg)
    have hnew := (unary_to_binary.comp hb).prod (unary_to_binary.comp (unary_add' hb (const 1)))
    have hold := (listGetD (encA := encProd encNat encNat)
      (encL := encList (encProd encNat encNat)) (0, 0)).comp ((hex.comp hctx).prod hu)
    exact hcond.ite' hnew hold
  have hex' := listAppend' (listTakeWithInput hex hn)
    (mapWith hexStep (id'.prod hcolBases) (range.comp hs))
  have hstartBun := unary_add' hstartCol
    ((length (enc := Circuit.encGate encThresholdOp)).comp hcolFlat)
  have hcurCond : ∀ {α : Type} {enc : α ↪ List Bool} {fctx : α → HofLayerCtx} {fg : α → ℕ},
      ComputableInPolyTime fctx enc encHofLayerCtx → ComputableInPolyTime fg enc encUnary →
      ComputableInPolyTime
        (fun a => decide ((fctx a).1.2.2.getD ((fctx a).1.1.1.1 + fg a) 0 = (fctx a).1.1.2.1))
        enc encBool := fun hfctx hfg =>
    decide_eq' ((listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((hdt.comp hfctx).prod (unary_add' (hn.comp hfctx) hfg))) (hℓ.comp hfctx)
  have hbunBlkStep := by
    let encQ := encProd encHofLayerCtx (encProd (Circuit.encGate encIntThresholdOp) encUnary)
    have hq1 := (id' (encIn := encQ)).fst'
    have hparams := (hℓ.comp hq1).prod ((hB.comp hq1).prod
      ((htCur.comp hq1).prod ((htPrev.comp hq1).prod (herr.comp hq1))))
    have htabs := (hdt.comp hq1).prod ((hex.comp hq1).prod (hbun.comp hq1))
    exact (hcurCond hq1 (id' (encIn := encQ)).snd'.snd').ite'
      (cpt_hofEmitGateBundle.comp ((hparams.prod htabs).prod (id' (encIn := encQ)).snd'.fst'))
      (const [])
  have hzipG := (zipIdx (Circuit.encGate encIntThresholdOp)).comp hgates
  have hbunBlocks := mapWith hbunBlkStep id' hzipG
  have hbunBases := cpt_hofPrefixSums.comp
    (hstartBun.prod ((map (length (enc := Circuit.encGate encThresholdOp))).comp hbunBlocks))
  have hbunFlat := (flatten (Circuit.encGate encThresholdOp)).comp hbunBlocks
  have hbunTabStep := by
    let encQ := encProd (encProd encHofLayerCtx (encList encUnary))
      (encProd (Circuit.encGate encIntThresholdOp) encUnary)
    have hctx := (id' (encIn := encQ)).fst'.fst'
    have hg := (id' (encIn := encQ)).snd'.snd'
    have hk := cpt_intThresholdOp_arity.comp (id' (encIn := encQ)).snd'.fst'.fst'
    have hshift := cpt_hofShiftCount.comp (hk.prod (hB.comp hctx))
    have hk1 := unary_add' hk (const 1)
    have hoff := unary_mul' (unary_mul' (htCur.comp hctx) hshift) (unary_mul' hk1 hk1)
    have hbase := unary_to_binary.comp
      ((listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
        ((id' (encIn := encQ)).fst'.snd'.prod hg))
    exact (hcurCond hctx hg).ite' (hbase.prod hoff) (const (0, 0))
  have hbun' := listAppend' (replicate hn (const (0, 0)))
    (mapWith hbunTabStep (id'.prod hbunBases) hzipG)
  have hacc' := listAppend' (listAppend' hacc hcolFlat) hbunFlat
  exact (hacc'.prod (hex'.prod hbun')).of_enc_eq fun ctx => by
    simp only [encHofLayerState, Function.Embedding.trans_apply, hofEmitLayer,
      Function.comp_apply, decide_eq_true_eq, sq]
    rfl

private abbrev HofLayersIn : Type :=
  (ℕ × ℕ × ℕ × ℕ) × (List (IntThreshold.Op × List ℕ) × List ℕ)

private abbrev encHofLayersIn : HofLayersIn ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
    (encProd (encList (Circuit.encGate encIntThresholdOp)) (encList encUnary))

private theorem cpt_hofEmitLayers (d : ℕ) : ∀ m : ℕ,
    ComputableInPolyTime
      (fun inp : HofLayersIn =>
        hofEmitLayers d inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2.1 inp.2.2 m)
      encHofLayersIn encHofLayerState := by
  have h1 := (id' (encIn := encHofLayersIn)).fst'
  have h2 := (id' (encIn := encHofLayersIn)).snd'
  have hn := h1.fst'
  have hK := h1.snd'.fst'
  have hB := h1.snd'.snd'.fst'
  have hE := h1.snd'.snd'.snd'
  have hgates := h2.fst'
  have hdt := h2.snd'
  have hs := (length (enc := Circuit.encGate encIntThresholdOp)).comp hgates
  intro m
  induction m with
  | zero =>
    have hnot : ComputableInPolyTime
        (fun inp : HofLayersIn => (List.range inp.1.1).map fun i => (Threshold.Op.not, [i]))
        encHofLayersIn (encList (Circuit.encGate encThresholdOp)) := by
      have hstep : ComputableInPolyTime (fun i : ℕ => (Threshold.Op.not, [i]))
          encUnary (Circuit.encGate encThresholdOp) :=
        (const Threshold.Op.not).prod (cons' unary_to_binary (const []))
      exact (map hstep).comp (range.comp hn)
    have hex0 : ComputableInPolyTime
        (fun inp : HofLayersIn =>
          (List.range inp.1.1).map (fun i => (i, inp.1.1 + i)) ++
            List.replicate inp.2.1.length (0, 0))
        encHofLayersIn (encList (encProd encNat encNat)) := by
      have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, p.1 + p.2))
          (encProd encUnary encUnary) (encProd encNat encNat) :=
        (unary_to_binary.comp (snd encUnary encUnary)).prod
          (unary_to_binary.comp (unary_add' (fst encUnary encUnary) (snd encUnary encUnary)))
      exact listAppend' (mapWith hstep hn (range.comp hn)) (replicate hs (const (0, 0)))
    have hbun0 : ComputableInPolyTime
        (fun inp : HofLayersIn => List.replicate (inp.1.1 + inp.2.1.length) (0, 0))
        encHofLayersIn (encList (encProd encNat encUnary)) :=
      replicate (unary_add' hn hs) (const (0, 0))
    exact (hnot.prod (hex0.prod hbun0)).of_enc_eq fun inp => by
      simp only [encHofLayerState, Function.Embedding.trans_apply, hofEmitLayers]
      rfl
  | succ m ih =>
    have htCur := (cpt_hofLayerPrecision (d - (m + 1))).comp (hK.prod hE)
    have htPrev : ComputableInPolyTime
        (fun inp : HofLayersIn =>
          if m + 1 = 1 then 1 else hofLayerPrecision inp.1.2.1 inp.1.2.2.2 (d - m))
        encHofLayersIn encUnary := by
      by_cases h1 : m + 1 = 1
      · simp only [h1, ↓reduceIte]
        exact const 1
      · simp only [h1, ↓reduceIte]
        exact (cpt_hofLayerPrecision (d - m)).comp (hK.prod hE)
    have herr : ComputableInPolyTime
        (fun inp : HofLayersIn =>
          if m + 1 = 1 then 0
          else hofLayerWeightCap inp.1.2.1 inp.1.2.2.2 (d - (m + 1)) * inp.1.2.2.2)
        encHofLayersIn encUnary := by
      by_cases h1 : m + 1 = 1
      · simp only [h1, ↓reduceIte]
        exact const 0
      · simp only [h1, ↓reduceIte]
        exact unary_mul' ((cpt_hofLayerWeightCap (d - (m + 1))).comp (hK.prod hE)) hE
    have harg := (((hn.prod (hB.prod hE)).prod
      ((const (encOut := encUnary) (m + 1)).prod
        (htCur.prod (htPrev.prod herr)))).prod (hgates.prod hdt)).prod ih
    exact (cpt_hofEmitLayer.comp harg).of_enc_eq fun _ => rfl

end PolyTimeCompiler

/-- Native `MultiTapeTM` polynomial-time white-box Hofmeister weight-reduction compiler at every
fixed constant depth `d : ℕ`. -/
theorem computableInPolyTime_compileIntThrDepth (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepth d)
      (encIntThresholdCircuit 1) (encThresholdCircuit 1) := by
  open ComputableInPolyTime in
  have hac := Circuit.computableInPolyTime_arity_code (σ := IntThreshold.signature)
    encIntThresholdOp 1
  have hn := hac.fst'
  have hgates := hac.snd'.fst'
  have houts := hac.snd'.snd'
  have hdt := (Circuit.computableInPolyTime_rawDepthTable (σ := IntThreshold.signature)
    encIntThresholdOp).comp (hn.prod hgates)
  have houtW := listGetD_binary (encA := encNat) 0 houts (const 0)
  have houtD := listGetD_binary (encA := encUnary) 0 hdt houtW
  have hB := cpt_hofRawMaxBitWidth.comp hgates
  have hK := cpt_hofRawMaxFanIn.comp hgates
  have hE := cpt_hofRawMaxCollision.comp (hB.prod hgates)
  have hst := (cpt_hofEmitLayers d d).comp
    ((hn.prod (hK.prod (hB.prod hE))).prod (hgates.prod hdt))
  have hstTriple : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        let st := hofEmitLayers d c.fst (hofRawMaxFanIn c.snd.code.1)
          (hofRawMaxBitWidth c.snd.code.1)
          (hofRawMaxCollision (hofRawMaxBitWidth c.snd.code.1) c.snd.code.1)
          c.snd.code.1 (Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1) d
        (st.accGates, (st.exactTab, st.bundleTab)))
      (encIntThresholdCircuit 1)
      (encProd (encList (Circuit.encGate encThresholdOp))
        (encProd (encList (encProd encNat encNat)) (encList (encProd encNat encUnary)))) :=
    hst.of_enc_eq fun _ => rfl
  have hacc := hstTriple.fst'
  have hex := hstTriple.snd'.fst'
  have hbun := hstTriple.snd'.snd'
  have hfallback : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        ([(Threshold.Op.threshold 0 1, [])], [c.fst]))
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    (const (encOut := encList (Circuit.encGate encThresholdOp))
      [(Threshold.Op.threshold 0 1, [])]).prod (cons' (unary_to_binary.comp hn) (const []))
  have hwire0 : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        (([] : List (Threshold.Op × List ℕ)), [c.snd.code.2.getD 0 0]))
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    (const []).prod (cons' houtW (const []))
  have hbOut := listGetD_binary (encA := encProd encNat encUnary) (0, 0) hbun houtW
  have h2off := unary_mul' (const 2) hbOut.snd'
  have hfinalGate := (cpt_mkThresholdOp.comp
    (h2off.prod (unary_to_binary.comp (unary_add' (unary_add' hbOut.snd' hE) (const 1))))).prod
    (cpt_hofPosLane hbOut.fst' hbOut.snd')
  have hbranchD : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        let B := hofRawMaxBitWidth c.snd.code.1
        let K := hofRawMaxFanIn c.snd.code.1
        let E := hofRawMaxCollision B c.snd.code.1
        let dt := Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1
        let st := hofEmitLayers d c.fst K B E c.snd.code.1 dt d
        let b := st.bundleTab.getD (c.snd.code.2.getD 0 0) (0, 0)
        (st.accGates ++ [(.threshold (2 * b.2) (b.2 + E + 1),
          (List.range (2 * b.2)).map fun idx => b.1 + 2 * idx)],
         [c.fst + st.accGates.length]))
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    (listAppend' hacc (cons' hfinalGate (const []))).prod
      (cons' (unary_to_binary.comp (unary_add' hn
        ((length (enc := Circuit.encGate encThresholdOp)).comp hacc))) (const []))
  have hexOut := listGetD_binary (encA := encProd encNat encNat) (0, 0) hex houtW
  have hbranchLt : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        let B := hofRawMaxBitWidth c.snd.code.1
        let K := hofRawMaxFanIn c.snd.code.1
        let E := hofRawMaxCollision B c.snd.code.1
        let dt := Circuit.rawDepthTable (σ := IntThreshold.signature) c.fst c.snd.code.1
        let st := hofEmitLayers d c.fst K B E c.snd.code.1 dt d
        (st.accGates, [(st.exactTab.getD (c.snd.code.2.getD 0 0) (0, 0)).1]))
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    hacc.prod (cons' hexOut.fst' (const []))
  have hcode : ComputableInPolyTime
      (fun c : Σ n, Circuit IntThreshold.signature n 1 =>
        compileIntThrCode d c.fst c.snd.code.1 c.snd.code.2)
      (encIntThresholdCircuit 1) (Circuit.encCode encThresholdOp) :=
    ((unary_lt' (const d) houtD).ite' hfallback
      ((decide_eq' houtD (const 0)).ite'
        ((binary_lt' houtW (unary_to_binary.comp hn)).ite' hwire0 hfallback)
        ((decide_eq' houtD (const d)).ite' hbranchD hbranchLt))).of_enc_eq fun c =>
      congrArg (Circuit.encCode encThresholdOp) (by
        unfold compileIntThrCode
        simp only [Function.comp_apply, decide_eq_true_eq])
  exact (hn.prod hcode).of_enc_eq fun c => by
    rw [encThresholdCircuit, Circuit.encCircuit_apply]
    exact congrArg (encProd encUnary (Circuit.encCode encThresholdOp))
      (Prod.ext (compileIntThrDepth_fst d c) (code_compileIntThrDepth d c))

/-- Lowered `Unbounded.extSignature` (`majority`) Hofmeister compiler of `extMajorityCost`-depth
`≤ d + 1`. -/
@[expose] def compileIntThrDepthMajority (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  thresholdToMajoritySigma (compileIntThrDepth d c)

/-- `compileIntThrDepthMajority d` preserves input arity `n`. -/
theorem compileIntThrDepthMajority_fst (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).fst = c.fst := rfl

/-- Exact semantic correctness of `compileIntThrDepthMajority d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepthMajority {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepthMajority d c).snd.eval (Unbounded.extInterpretation majority) =
      c.snd.eval IntThreshold.interpretation :=
  (eval_thresholdToMajoritySigma (compileIntThrDepth d c)).trans (eval_compileIntThrDepth c hd)

/-- `compileIntThrDepthMajority d` achieves `extMajorityCost`-depth at most `d + 1`. -/
theorem majorityDepth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depthWith extMajorityCost ≤ d + 1 :=
  (majorityDepth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (thresholdDepth_compileIntThrDepth_le d c)

/-- `compileIntThrDepthMajority d` achieves raw depth at most `2 * (d + 2)`. -/
theorem depth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depth ≤ 2 * (d + 2) :=
  (depth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (Nat.mul_le_mul_left 2 (depth_compileIntThrDepth_le d c))

/-- Native `MultiTapeTM` polynomial-time Hofmeister compiler directly into
`Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_compileIntThrDepthMajority (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepthMajority d)
      (encIntThresholdCircuit 1) (Unbounded.encExtCircuit 1) :=
  computableInPolyTime_thresholdToMajoritySigma.comp (computableInPolyTime_compileIntThrDepth d)

/-! ### 5. `P`-uniform depth hierarchy and exact `+1`-depth white-box SAT / CAPP transfers -/

/-- `P`-uniform depth-`d` binary-encoded integer-weight threshold circuits (`P`-uniform `THR^d`). -/
@[expose] def PUniformIntThrDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ C : ∀ n, Circuit IntThreshold.signature n 1,
    ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit IntThreshold.signature n 1))
      encUnary (encIntThresholdCircuit 1) ∧
    ∀ n, (C n).Computes IntThreshold.interpretation (single (L.slice n)) ∧ (C n).depth ≤ d}

/-- `P`-uniform depth-`d` unweighted `Threshold` circuits (`P`-uniform `MAJ^d`). -/
@[expose] def PUniformMajDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ C : ∀ n, Circuit Threshold.signature n 1,
    ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit Threshold.signature n 1))
      encUnary (encThresholdCircuit 1) ∧
    ∀ n, (C n).Computes Threshold.interpretation (single (L.slice n)) ∧
      (C n).depthWith Threshold.thresholdCost ≤ d ∧ (C n).depth ≤ d + 1}

/-- `P`-uniform majority-depth-`d` circuits over `Unbounded.extSignature` (`majority`). -/
@[expose] def PUniformExtMajDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ C : ∀ n, Circuit Unbounded.extSignature n 1,
    ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) ∧
    ∀ n, (C n).Computes (Unbounded.extInterpretation majority) (single (L.slice n)) ∧
      (C n).depthWith extMajorityCost ≤ d ∧ (C n).depth ≤ 2 * (d + 1)}

/-- **`P`-uniform `IntThrDepth d ⊆ P`-uniform `MajDepth (d + 1)`**: executable single-prime
Hofmeister compilation upgrades non-uniform `THR^d ⊆ MAJ^{d+1}` to `P`-uniformity. -/
theorem PUniformIntThrDepth_subset_PUniformMajDepth_succ (d : ℕ) :
    PUniformIntThrDepth d ⊆ PUniformMajDepth (d + 1) := by
  rintro L ⟨C, hC_poly, hC_spec⟩
  refine ⟨fun n => (compileIntThrDepth d ⟨n, C n⟩).snd,
    (computableInPolyTime_compileIntThrDepth d).comp hC_poly, fun n => ?_⟩
  refine ⟨fun x => ?_, thresholdDepth_compileIntThrDepth_le d ⟨n, C n⟩,
    depth_compileIntThrDepth_le d ⟨n, C n⟩⟩
  exact (congrFun (eval_compileIntThrDepth ⟨n, C n⟩ (hC_spec n).2) x).trans ((hC_spec n).1 x)

/-- **`P`-uniform `IntThrDepth d ⊆ P`-uniform `ExtMajDepth (d + 1)`** on
`Unbounded.encExtCircuit 1`. -/
theorem PUniformIntThrDepth_subset_PUniformExtMajDepth_succ (d : ℕ) :
    PUniformIntThrDepth d ⊆ PUniformExtMajDepth (d + 1) := by
  rintro L ⟨C, hC_poly, hC_spec⟩
  refine ⟨fun n => (compileIntThrDepthMajority d ⟨n, C n⟩).snd,
    (computableInPolyTime_compileIntThrDepthMajority d).comp hC_poly, fun n => ?_⟩
  refine ⟨fun x => ?_, majorityDepth_compileIntThrDepthMajority_le d ⟨n, C n⟩,
    depth_compileIntThrDepthMajority_le d ⟨n, C n⟩⟩
  exact (congrFun (eval_compileIntThrDepthMajority ⟨n, C n⟩ (hC_spec n).2) x).trans
    ((hC_spec n).1 x)

/-- Exact rational acceptance probability of a single-output circuit over `(σ, I)`. -/
@[expose] def circuitAcceptProb {σ : Signature} (I : Interpretation σ Bool)
    (c : Σ n, Circuit σ n 1) : ℚ :=
  ((Finset.univ.filter fun x : BitString c.fst => c.snd.eval I x 0 = true).card : ℚ) /
    ((2 ^ c.fst : ℕ) : ℚ)

/-- Superpolynomial-savings exact SAT hypothesis for unweighted `MAJ^d` circuits
(`Unbounded.encExtCircuit 1` of `extMajorityCost`-depth `≤ d` and raw depth `≤ 2 * (d + 1)`). -/
@[expose] def HasSuperpolyMajDepthSATDecider (d : ℕ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (decideSAT : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
    (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
    ComputableInO decideSAT (Unbounded.encExtCircuit 1) encBool T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depthWith extMajorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      (decideSAT c = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depthWith extMajorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- Superpolynomial-savings exact SAT hypothesis for binary-encoded depth-`d` `IntThreshold`
circuits (`encIntThresholdCircuit 1`). -/
@[expose] def HasSuperpolyIntThrDepthSATDecider (d : ℕ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (decideSAT : (Σ n, Circuit IntThreshold.signature n 1) → Bool)
    (T S : (Σ n, Circuit IntThreshold.signature n 1) → ℕ),
    ComputableInO decideSAT (encIntThresholdCircuit 1) encBool T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      (decideSAT c = true ↔ c ∈ SignatureCircuitSAT IntThreshold.interpretation)) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- Constant-depth superpolynomial-savings exact SAT hypothesis for binary-encoded `IntThreshold`
circuits across all constant depths `d : ℕ`. -/
@[expose] def HasSuperpolyConstDepthIntThrSATDecider : Prop :=
  ∀ d : ℕ, HasSuperpolyIntThrDepthSATDecider d

private theorem sq_succ_le_two_pow {q : ℕ} (hq : 6 ≤ q) : (q + 1) ^ 2 ≤ 2 ^ q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 6 + (m + 1) = (6 + m) + 1 := by omega
    rw [hstep, pow_succ]
    have hsq : (6 + m + 1 + 1) ^ 2 ≤ (6 + m + 1) ^ 2 * 2 := by nlinarith
    exact hsq.trans (Nat.mul_le_mul_right 2 (ih (by omega)))

private theorem exists_mul_pow_le_two_pow (C r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ r ≤ 2 ^ n := by
  let s := r + 1
  let M := max 6 (max C (s + 1))
  refine ⟨s * M, fun n hn => ?_⟩
  let q := n / s
  have hqM : M ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hn)
  have hq6 : 6 ≤ q := (le_max_left _ _).trans hqM
  have hC : C ≤ (q + 1) ^ 2 := by
    have h1 : C ≤ q + 1 := by omega
    nlinarith
  have hn1 : n + 1 ≤ (q + 1) ^ 2 := by
    have hlt : n < s * (q + 1) := Nat.lt_mul_div_succ n (show 0 < s by omega)
    have hs_le : s ≤ q + 1 := by omega
    nlinarith
  calc C * (n + 1) ^ r
      ≤ (q + 1) ^ 2 * ((q + 1) ^ 2) ^ r := Nat.mul_le_mul hC (Nat.pow_le_pow_left hn1 r)
    _ = ((q + 1) ^ 2) ^ s := (pow_succ' ((q + 1) ^ 2) r).symm
    _ ≤ (2 ^ q) ^ s := Nat.pow_le_pow_left (sq_succ_le_two_pow hq6) s
    _ = 2 ^ (q * s) := (pow_mul 2 q s).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (show q * s ≤ n from Nat.div_mul_le_self n s)

private theorem exists_poly_le_two_pow_div (C r k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ r ≤ 2 ^ n / (n + 1) ^ k := by
  obtain ⟨N, hN⟩ := exists_mul_pow_le_two_pow C (r + k)
  refine ⟨N, fun n hn => ?_⟩
  refine (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).mpr ?_
  calc C * (n + 1) ^ r * (n + 1) ^ k = C * (n + 1) ^ (r + k) := by rw [mul_assoc, ← pow_add]
    _ ≤ 2 ^ n := hN n hn

private theorem poly_bound_of_enc_pow {c e a : ℕ} :
    ∃ (n₁ a' : ℕ), ∀ n ≥ n₁, ∀ L ≤ (n + 1) ^ a, c * (L + 1) ^ e ≤ (n + 1) ^ a' := by
  refine ⟨max 1 c, e * (a + 1) + 1, fun n hn L hL => ?_⟩
  have hL1 : L + 1 ≤ (n + 1) ^ (a + 1) := by
    have hpos : 1 ≤ (n + 1) ^ a := Nat.one_le_pow a _ (Nat.succ_pos n)
    have h2 : 2 ≤ n + 1 := by omega
    calc L + 1 ≤ (n + 1) ^ a + (n + 1) ^ a := Nat.add_le_add hL hpos
      _ = 2 * (n + 1) ^ a := by ring
      _ ≤ (n + 1) * (n + 1) ^ a := Nat.mul_le_mul_right _ h2
      _ = (n + 1) ^ (a + 1) := (pow_succ' _ _).symm
  have hc : c ≤ n + 1 := by omega
  calc c * (L + 1) ^ e
      ≤ (n + 1) * ((n + 1) ^ (a + 1)) ^ e := Nat.mul_le_mul hc (Nat.pow_le_pow_left hL1 e)
    _ = (n + 1) ^ (e * (a + 1) + 1) := by rw [← pow_mul, mul_comm (a + 1) e, ← pow_succ']

private theorem lift_superpoly_savings_via_polytime
    {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encG : γ ↪ List Bool}
    {sizeA : α → ℕ} {sizeB : β → ℕ} {P : α → Prop} {Q : β → Prop}
    {SpecA : α → γ → Prop} {SpecB : β → γ → Prop} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) (hsz : ∀ x, sizeB (f x) = sizeA x)
    (hPQ : ∀ x, P x → Q (f x)) (hSpec : ∀ x y, P x → SpecB (f x) y → SpecA x y)
    (hTarget : ∀ a' k : ℕ, ∃ (n₀ : ℕ) (alg : β → γ) (T S : β → ℕ),
      ComputableInO alg encB encG T S ∧
      (∀ b, n₀ ≤ sizeB b → Q b → (encB b).length ≤ (sizeB b + 1) ^ a' → SpecB b (alg b)) ∧
      ∃ M : ℕ, ∀ b, n₀ ≤ sizeB b → Q b → (encB b).length ≤ (sizeB b + 1) ^ a' →
        T b ≤ M * (2 ^ sizeB b / (sizeB b + 1) ^ k) + M) :
    ∀ a k : ℕ, ∃ (n₀ : ℕ) (alg : α → γ) (T S : α → ℕ),
      ComputableInO alg encA encG T S ∧
      (∀ x, n₀ ≤ sizeA x → P x → (encA x).length ≤ (sizeA x + 1) ^ a → SpecA x (alg x)) ∧
      ∃ M : ℕ, ∀ x, n₀ ≤ sizeA x → P x → (encA x).length ≤ (sizeA x + 1) ^ a →
        T x ≤ M * (2 ^ sizeA x / (sizeA x + 1) ^ k) + M := by
  intro a k
  obtain ⟨T_c, S_c, hTc_poly, _, hcompO⟩ := hf.exists_computableInO
  obtain ⟨cL, eL, hlen⟩ := hf.polyBounded_length.exists_le
  obtain ⟨cT, eT, hTc⟩ := hTc_poly.exists_le
  obtain ⟨n₁, a', ha'⟩ := poly_bound_of_enc_pow (c := cL) (e := eL) (a := a)
  obtain ⟨n₂, rT, hrT⟩ := poly_bound_of_enc_pow (c := cT) (e := eT) (a := a)
  obtain ⟨n₃, hdom⟩ := exists_poly_le_two_pow_div 1 rT k
  obtain ⟨n₀, algB, T_b, S_b, hBO, hBSpec, M_b, hTb⟩ := hTarget a' k
  refine ⟨max n₀ (max n₁ (max n₂ n₃)), algB ∘ f,
    fun x => T_c x + T_b (f x), fun x => S_c x + S_b (f x),
    hBO.comp hcompO, ?_, M_b + 1, ?_⟩
  · intro x hn hP hlen_x
    have hlen_out : (encB (f x)).length ≤ (sizeB (f x) + 1) ^ a' := by
      rw [hsz x]; exact (hlen x).trans (ha' (sizeA x) (by omega) _ hlen_x)
    exact hSpec x (algB (f x)) hP
      (hBSpec (f x) (by rw [hsz x]; omega) (hPQ x hP) hlen_out)
  · intro x hn hP hlen_x
    have hlen_out : (encB (f x)).length ≤ (sizeB (f x) + 1) ^ a' := by
      rw [hsz x]; exact (hlen x).trans (ha' (sizeA x) (by omega) _ hlen_x)
    have hT1 : T_c x ≤ 2 ^ sizeA x / (sizeA x + 1) ^ k :=
      ((hTc x).trans (hrT (sizeA x) (by omega) _ hlen_x)).trans
        (by simpa using hdom (sizeA x) (by omega))
    have hT2 := hTb (f x) (by rw [hsz x]; omega) (hPQ x hP) hlen_out
    rw [hsz x] at hT2
    calc T_c x + T_b (f x)
        ≤ 2 ^ sizeA x / (sizeA x + 1) ^ k + (M_b * (2 ^ sizeA x / (sizeA x + 1) ^ k) + M_b) :=
          Nat.add_le_add hT1 hT2
      _ ≤ (M_b + 1) * (2 ^ sizeA x / (sizeA x + 1) ^ k) + (M_b + 1) := by
          rw [Nat.add_mul, one_mul]; omega

/-- **Exact `+1`-depth white-box SAT reduction (`IntThreshold^d ≤_poly MAJ^{d+1}`):**
superpolynomial-savings SAT on unweighted `MAJ^{d+1}` circuits yields superpolynomial-savings SAT
on arbitrary binary-encoded depth-`d` integer-weight threshold circuits. -/
theorem exists_intThrDepthSAT_of_majDepthSuccSAT (d : ℕ)
    (hMaj : HasSuperpolyMajDepthSATDecider (d + 1)) :
    HasSuperpolyIntThrDepthSATDecider d := by
  exact lift_superpoly_savings_via_polytime
    (sizeA := Sigma.fst) (sizeB := Sigma.fst)
    (P := fun c => c.snd.depth ≤ d)
    (Q := fun b => b.snd.depthWith extMajorityCost ≤ d + 1 ∧ b.snd.depth ≤ 2 * (d + 1 + 1))
    (SpecA := fun c res => res = true ↔ c ∈ SignatureCircuitSAT IntThreshold.interpretation)
    (SpecB := fun b res =>
      res = true ↔ b ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))
    (computableInPolyTime_compileIntThrDepthMajority d)
    (compileIntThrDepthMajority_fst d)
    (fun c _ => ⟨majorityDepth_compileIntThrDepthMajority_le d c,
      depth_compileIntThrDepthMajority_le d c⟩)
    (fun ⟨n, C⟩ res hd hsat => by
      simp only [hsat, mem_SignatureCircuitSAT]
      have heval := eval_compileIntThrDepthMajority ⟨n, C⟩ hd
      exact ⟨fun ⟨x, hx⟩ => ⟨x, (congrFun (congrFun heval x) 0).symm.trans hx⟩,
        fun ⟨x, hx⟩ => ⟨x, (congrFun (congrFun heval x) 0).trans hx⟩⟩)
    (fun a' k => by
      obtain ⟨n₀, dec, T, S, hO, hSp, M, hT⟩ := hMaj a' k
      exact ⟨n₀, dec, T, S, hO, fun b hn hQ hl => hSp b hn hQ.1 hQ.2 hl,
        M, fun b hn hQ hl => hT b hn hQ.1 hQ.2 hl⟩)

/-- Superpolynomial-savings deterministic white-box CAPP hypothesis for unweighted `MAJ^d`
circuits with additive error `ε n`. -/
@[expose] def HasMajDepthCAPP (d : ℕ) (ε : ℕ → ℚ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (approxCAPP : (Σ n, Circuit Unbounded.extSignature n 1) → ℚ)
    (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
    ComputableInO approxCAPP (Unbounded.encExtCircuit 1) encRat T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depthWith extMajorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      |approxCAPP c - circuitAcceptProb (Unbounded.extInterpretation majority) c| ≤ ε c.fst) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depthWith extMajorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- Superpolynomial-savings deterministic white-box CAPP hypothesis for binary-encoded depth-`d`
`IntThreshold` circuits with additive error `ε n`. -/
@[expose] def HasIntThrDepthCAPP (d : ℕ) (ε : ℕ → ℚ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (approxCAPP : (Σ n, Circuit IntThreshold.signature n 1) → ℚ)
    (T S : (Σ n, Circuit IntThreshold.signature n 1) → ℕ),
    ComputableInO approxCAPP (encIntThresholdCircuit 1) encRat T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      |approxCAPP c - circuitAcceptProb IntThreshold.interpretation c| ≤ ε c.fst) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- **Exact `+1`-depth white-box CAPP reduction (`IntThreshold^d ≤_poly MAJ^{d+1}`):**
deterministic white-box CAPP on unweighted `MAJ^{d+1}` circuits yields deterministic white-box CAPP
with identical additive error `ε` on arbitrary binary-encoded depth-`d` integer-weight threshold
circuits. -/
theorem exists_intThrDepthCAPP_of_majDepthSuccCAPP (d : ℕ) (ε : ℕ → ℚ)
    (hMaj : HasMajDepthCAPP (d + 1) ε) :
    HasIntThrDepthCAPP d ε := by
  exact lift_superpoly_savings_via_polytime
    (sizeA := Sigma.fst) (sizeB := Sigma.fst)
    (P := fun c => c.snd.depth ≤ d)
    (Q := fun b => b.snd.depthWith extMajorityCost ≤ d + 1 ∧ b.snd.depth ≤ 2 * (d + 1 + 1))
    (SpecA := fun c res => |res - circuitAcceptProb IntThreshold.interpretation c| ≤ ε c.fst)
    (SpecB := fun b res =>
      |res - circuitAcceptProb (Unbounded.extInterpretation majority) b| ≤ ε b.fst)
    (computableInPolyTime_compileIntThrDepthMajority d)
    (compileIntThrDepthMajority_fst d)
    (fun c _ => ⟨majorityDepth_compileIntThrDepthMajority_le d c,
      depth_compileIntThrDepthMajority_le d c⟩)
    (fun ⟨n, C⟩ res hd hacc => by
      have hprob :
          circuitAcceptProb (Unbounded.extInterpretation majority)
              (compileIntThrDepthMajority d ⟨n, C⟩) =
            circuitAcceptProb IntThreshold.interpretation ⟨n, C⟩ := by
        unfold circuitAcceptProb
        have heval := eval_compileIntThrDepthMajority ⟨n, C⟩ hd
        simp only [compileIntThrDepthMajority_fst] at heval ⊢
        congr 2
        exact congrArg Finset.card (Finset.filter_congr fun x _ =>
          Iff.of_eq (congrArg (· = true) (congrFun (congrFun heval x) 0)))
      simpa only [compileIntThrDepthMajority_fst, hprob] using hacc)
    (fun a' k => by
      obtain ⟨n₀, approx, T, S, hO, hSp, M, hT⟩ := hMaj a' k
      exact ⟨n₀, approx, T, S, hO, fun b hn hQ hl => hSp b hn hQ.1 hQ.2 hl,
        M, fun b hn hQ hl => hT b hn hQ.1 hQ.2 hl⟩)

section TC0SATBridge

open Cslib.Logic.PL

/-! ### Section A: Wire-bounded `TC⁰` simulation via `multCircuit` and `iteratedAddCircuit` -/

private def majCount (total count : ℕ) : Bool :=
  decide ((total + 1) / 2 ≤ count)

private theorem majority_eq_majCount (k : ℕ) (x : BitString k) :
    majority k x = majCount k (BitString.weight x) := by
  simp only [majority, threshold_apply, majCount]

private noncomputable def smallMajOp {N : ℕ} (mult : Fin N → ℕ) : IntThreshold.Op :=
  let h := SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)
  ⟨N, h.choose, h.choose_spec.choose⟩

private theorem smallMajOp_spec {N : ℕ} (mult : Fin N → ℕ) :
    (∀ i, |(smallMajOp mult).weight i| ≤ SmallWeights.weightBound N) ∧
    |(smallMajOp mult).bias| ≤ SmallWeights.weightBound N ∧
    ∀ x, ((∑ i, mult i) + 1) / 2 ≤ Unbounded.multWeight mult x ↔
      (smallMajOp mult).bias < ∑ i, (smallMajOp mult).weight i * ((x i).toNat : ℤ) :=
  (SmallWeights.exists_small_threshold mult (((∑ i, mult i) + 1) / 2)).choose_spec.choose_spec

private theorem smallMajOp_sum_add_target_lt {N : ℕ} (mult : Fin N → ℕ) :
    (∑ i, ((smallMajOp mult).weight i).natAbs) +
      ((smallMajOp mult).bias +
        ((∑ i, if (smallMajOp mult).weight i < 0 then
          ((smallMajOp mult).weight i).natAbs else 0 : ℕ) : ℤ) + 1).toNat <
      2 ^ ((N + 2) ^ 2) := by
  obtain ⟨hw, hb, -⟩ := smallMajOp_spec mult
  set op := smallMajOp mult
  set B := SmallWeights.weightBound N
  have habs (i : Fin op.arity) : (op.weight i).natAbs ≤ B := by
    have h1 := hw i
    rw [Int.abs_eq_natAbs] at h1
    exact_mod_cast h1
  have hsum : ∑ i, (op.weight i).natAbs ≤ N * B := by
    have hle := Finset.sum_le_card_nsmul (univ : Finset (Fin op.arity))
      (fun i => (op.weight i).natAbs) B fun i _ => habs i
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    exact hle
  have hneg :
      (∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0) ≤ N * B :=
    (Finset.sum_le_sum fun i _ => by split_ifs <;> simp).trans hsum
  have hb' : op.bias ≤ (B : ℤ) := (le_abs_self _).trans hb
  have htot :
      (∑ i, (op.weight i).natAbs) +
        (op.bias + ((∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0 : ℕ) : ℤ) + 1).toNat
        ≤ (2 * N + 2) * (B + 1) := by
    have hnegZ :
        ((∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0 : ℕ) : ℤ) ≤ (N * B : ℕ) := by
      exact_mod_cast hneg
    have htarget :
        (op.bias + ((∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0 : ℕ) : ℤ) + 1).toNat
          ≤ B + N * B + 1 := by omega
    nlinarith
  have hfac : B + 1 ≤ 2 ^ ((N + 1) * (N + 1) + 1) := by
    have hle1 : (N + 1).factorial ≤ (N + 1) ^ (N + 1) := Nat.factorial_le_pow _
    have hle2 : (N + 1) ^ (N + 1) ≤ 2 ^ ((N + 1) * (N + 1)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have hpos : 1 ≤ 2 ^ ((N + 1) * (N + 1)) := Nat.one_le_two_pow
    rw [pow_succ]
    change (N + 1).factorial + 1 ≤ _
    omega
  have hlin : 2 * N + 2 < 2 ^ (N + 2) := by
    have hlt : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have hprod : (2 * N + 2) * (B + 1) < 2 ^ (N + 2) * 2 ^ ((N + 1) * (N + 1) + 1) :=
    Nat.mul_lt_mul_of_lt_of_le' hlin hfac (Nat.succ_pos B)
  refine lt_of_le_of_lt htot (lt_of_lt_of_le hprod ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private def thrConstGate (n : ℕ) : Bool → Circuit Threshold.signature n 1
  | true => Circuit.oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0
  | false => Circuit.oneGate (σ := Threshold.signature) (.threshold 0 1) Fin.elim0

private theorem eval_thrConstGate (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (thrConstGate n b).eval Threshold.interpretation x o = b := by
  cases b
  · change Cslib.threshold 0 1 (x ∘ Fin.elim0) = false
    exact threshold_eq_false_of_lt (by decide) _
  · change Cslib.threshold 0 0 (x ∘ Fin.elim0) = true
    exact threshold_zero_right _

private def thrLitLayer (n : ℕ) : Circuit Threshold.signature n (2 + n + n) :=
  (((thrConstGate n false).append (thrConstGate n true)).append
    (Circuit.id Threshold.signature n)).append
    (Circuit.pi fun i : Fin n => Circuit.oneGate (σ := Threshold.signature) .not fun _ => i)

private theorem eval_thrLitLayer (n : ℕ) (x : BitString n) (idx : Fin (2 + n + n)) :
    (thrLitLayer n).eval Threshold.interpretation x idx =
      if h0 : idx.val = 0 then false
      else if h1 : idx.val = 1 then true
      else if h2 : idx.val < 2 + n then x ⟨idx.val - 2, by omega⟩
      else !x ⟨idx.val - (2 + n), by omega⟩ := by
  unfold thrLitLayer
  simp only [Circuit.eval_append, Circuit.id, Circuit.eval_wiring, Circuit.eval_pi,
    Circuit.eval_oneGate, Threshold.interpretation_not]
  rcases idx with ⟨v, hv⟩
  change Fin.append _ _ ⟨v, hv⟩ = _
  by_cases h0 : v = 0
  · subst h0
    have hidx : (⟨0, hv⟩ : Fin (2 + n + n)) = Fin.castAdd n (Fin.castAdd n (Fin.castAdd 1 0)) := rfl
    conv_lhs => rw [hidx, Fin.append_left, Fin.append_left, Fin.append_left]
    simp only [↓reduceDIte]
    exact eval_thrConstGate n false x 0
  · by_cases h1 : v = 1
    · subst h1
      have hidx : (⟨1, hv⟩ : Fin (2 + n + n)) =
          Fin.castAdd n (Fin.castAdd n (Fin.natAdd 1 (0 : Fin 1))) := by
        ext; simp [Fin.natAdd]
      conv_lhs => rw [hidx, Fin.append_left, Fin.append_left, Fin.append_right]
      simp only [h0, ↓reduceDIte]
      exact eval_thrConstGate n true x 0
    · by_cases h2 : v < 2 + n
      · have hidx :
            (⟨v, hv⟩ : Fin (2 + n + n)) = Fin.castAdd n (Fin.natAdd 2 ⟨v - 2, by omega⟩) := by
          ext; simp [Fin.natAdd]; omega
        conv_lhs => rw [hidx, Fin.append_left, Fin.append_right]
        simp only [h0, h1, h2, ↓reduceDIte, Function.comp_id]
      · have hidx : (⟨v, hv⟩ : Fin (2 + n + n)) = Fin.natAdd (2 + n) ⟨v - (2 + n), by omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        conv_lhs => rw [hidx, Fin.append_right]
        simp only [h0, h1, h2, ↓reduceDIte]

private def intThresholdIterAdd (op : IntThreshold.Op) (W : ℕ) :
    Circuit Threshold.signature op.arity 1 :=
  let negMass : ℕ := ∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0
  let target : ℤ := op.bias + (negMass : ℤ) + 1
  if target ≤ 0 then
    thrConstGate op.arity true
  else
    let offset := 2 ^ W - target.toNat
    let maskWire : Fin ((op.arity + 1) * W) → Fin (2 + op.arity + op.arity) := fun p =>
      let a := p.val / W
      let b := p.val % W
      if ha : a < op.arity then
        if (op.weight ⟨a, ha⟩).natAbs.testBit b then
          if 0 ≤ op.weight ⟨a, ha⟩ then ⟨2 + a, by omega⟩ else ⟨2 + op.arity + a, by omega⟩
        else ⟨0, by omega⟩
      else
        if offset.testBit b then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let maskCirc : Circuit Threshold.signature op.arity ((op.arity + 1) * W) :=
      (Circuit.wiring Threshold.signature maskWire).comp (thrLitLayer op.arity)
    ((Circuit.wiring Threshold.signature fun _ : Fin 1 => Fin.last W).comp
      (Threshold.iteratedAddCircuit (op.arity + 1) W (W + 1))).comp maskCirc

private theorem val_equivFin_testBit (W v : ℕ) (hv : v < 2 ^ W) :
    (BitString.equivFin W (fun b : Fin W => v.testBit b.val) : ℕ) = v := by
  have hbits : (fun b : Fin W => v.testBit b.val) = BitString.ofList W (BitString.lowBits W v) := by
    funext b
    simp [BitString.ofList, BitString.lowBits, List.getD_eq_getElem?_getD, b.isLt]
  rw [hbits, ← BitString.lsbValue_ofFn, BitString.ofFn_ofList (by simp [BitString.lowBits]),
    BitString.lsbValue_lowBits hv]

private theorem eval_intThresholdIterAdd (op : IntThreshold.Op) (W : ℕ)
    (hltW : (∑ i, (op.weight i).natAbs) +
      (op.bias + ((∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0 : ℕ) : ℤ) + 1).toNat <
        2 ^ W)
    (x : BitString op.arity) :
    (intThresholdIterAdd op W).eval Threshold.interpretation x 0 =
      IntThreshold.interpretation op x := by
  set negMass : ℕ := ∑ i, if op.weight i < 0 then (op.weight i).natAbs else 0
  set target : ℤ := op.bias + (negMass : ℤ) + 1
  set S : ℕ :=
    ∑ i : Fin op.arity, (op.weight i).natAbs * (if 0 ≤ op.weight i then x i else !x i).toNat
  have hsum_eq : ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) = (S : ℤ) - (negMass : ℤ) := by
    simp only [S, negMass, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw : 0 ≤ op.weight i
    · simp only [hw, ↓reduceIte, not_lt.mpr hw, Int.natCast_natAbs, abs_of_nonneg hw, sub_zero]
    · simp only [hw, ↓reduceIte, not_le.mp hw, Int.natCast_natAbs, abs_of_neg (not_le.mp hw)]
      cases x i <;> simp
  have hinterp : IntThreshold.interpretation op x = decide (target ≤ (S : ℤ)) := by
    rw [IntThreshold.interpretation, hsum_eq, decide_eq_decide]
    dsimp only [target]
    omega
  rw [hinterp]
  unfold intThresholdIterAdd
  dsimp only
  split_ifs with ht
  · rw [eval_thrConstGate]
    exact (decide_eq_true (by omega)).symm
  · have hS_le : S ≤ ∑ i, (op.weight i).natAbs := Finset.sum_le_sum fun i _ => by
      cases (if 0 ≤ op.weight i then x i else !x i) <;> simp
    have ht_lt : target.toNat < 2 ^ W := by omega
    have hW_pos : 0 < W := by
      by_contra h0
      rw [show W = 0 by omega, pow_zero] at ht_lt
      omega
    set offset := 2 ^ W - target.toNat
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Threshold.eval_iteratedAddCircuit, Fin.val_last]
    have hdivmod (a : ℕ) (b : Fin W) : (b.val + W * a) / W = a ∧ (b.val + W * a) % W = b.val :=
      ⟨by
        rw [Nat.mul_comm, Nat.add_mul_div_right _ _ hW_pos, Nat.div_eq_of_lt b.isLt, Nat.zero_add],
       by rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]⟩
    let inp : BitString ((op.arity + 1) * W) := fun p =>
      (thrLitLayer op.arity).eval Threshold.interpretation x
        (if ha : p.val / W < op.arity then
          if (op.weight ⟨p.val / W, ha⟩).natAbs.testBit (p.val % W) then
            if 0 ≤ op.weight ⟨p.val / W, ha⟩ then ⟨2 + p.val / W, by omega⟩
            else ⟨2 + op.arity + p.val / W, by omega⟩
          else ⟨0, by omega⟩
        else if offset.testBit (p.val % W) then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    have hval : Threshold.iteratedAddVal (op.arity + 1) W inp = S + offset := by
      rw [Threshold.iteratedAddVal, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have habs_lt : (op.weight a).natAbs < 2 ^ W :=
          lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (op.weight i).natAbs)
            (fun _ _ => Nat.zero_le _) (mem_univ a)) (by omega)
        have hblk : BitString.block inp a.castSucc = fun b : Fin W =>
            ((op.weight a).natAbs * (if 0 ≤ op.weight a then x a else !x a).toNat).testBit
              b.val := by
          funext b
          simp only [inp, BitString.block_apply, finProdFinEquiv_apply_val, Fin.val_castSucc,
            (hdivmod a.val b).1, (hdivmod a.val b).2, a.isLt, ↓reduceDIte]
          by_cases htb : (op.weight a).natAbs.testBit b.val = true
          · simp only [htb, ↓reduceIte]
            by_cases hw : 0 ≤ op.weight a <;>
            · simp only [hw, ↓reduceIte, eval_thrLitLayer]
              split_ifs <;> try omega
              cases hx : x a <;> simp [htb, hx, show 2 + a.val - 2 = a.val by omega,
                show 2 + op.arity + a.val - (2 + op.arity) = a.val by omega]
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, eval_thrLitLayer]
            cases (if 0 ≤ op.weight a then x a else !x a) <;> simp [htb]
        rw [hblk, val_equivFin_testBit]
        cases (if 0 ≤ op.weight a then x a else !x a) <;> simp [habs_lt]
      · have hblk : BitString.block inp (Fin.last op.arity) =
            fun b : Fin W => offset.testBit b.val := by
          funext b
          simp only [inp, BitString.block_apply, finProdFinEquiv_apply_val, Fin.val_last,
            (hdivmod op.arity b).1, (hdivmod op.arity b).2, lt_irrefl, ↓reduceDIte]
          cases htb : offset.testBit b.val <;> simp [eval_thrLitLayer]
        rw [hblk, val_equivFin_testBit W offset (by omega)]
    change (Threshold.iteratedAddVal (op.arity + 1) W inp).testBit W = _
    rw [hval, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsum_lt : S + offset < 2 * 2 ^ W := by omega
    have hdiv : (S + offset) / 2 ^ W = if 2 ^ W ≤ S + offset then 1 else 0 := by
      split_ifs with hle
      · have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos W)).2 (by omega : 1 * 2 ^ W ≤ S + offset)
        have := Nat.div_lt_of_lt_mul (by omega : S + offset < 2 ^ W * 2)
        omega
      · exact Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    split_ifs <;> simp <;> omega

private theorem bounds_intThresholdIterAdd (op : IntThreshold.Op) (W : ℕ) {K : ℕ}
    (hk : op.arity ≤ K) (hW : W ≤ (K + 2) ^ 2) :
    (intThresholdIterAdd op W).depth ≤ 15 ∧
    (intThresholdIterAdd op W).size ≤
      200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 ∧
    (intThresholdIterAdd op W).totalFanIn ≤
      200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100 := by
  unfold intThresholdIterAdd
  dsimp only
  split_ifs with ht
  · refine ⟨?_, ?_, ?_⟩
    · simp only [thrConstGate, Circuit.depth_oneGate]; omega
    · simp only [thrConstGate, Circuit.size_oneGate]; omega
    · rw [thrConstGate, Circuit.totalFanIn, Circuit.cost_program_oneGate]; exact Nat.zero_le _
  · have hlit_d : (thrLitLayer op.arity).depth ≤ 1 := by
      circuit_bound [thrLitLayer, thrConstGate]
    have hlit_s : (thrLitLayer op.arity).size = 2 + op.arity := by
      unfold thrLitLayer thrConstGate
      simp only [Circuit.size_append, Circuit.size_oneGate, Circuit.id, Circuit.size_wiring,
        Circuit.size_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        add_zero]
    have hlit_w : (thrLitLayer op.arity).totalFanIn = op.arity := by
      unfold thrLitLayer thrConstGate
      rw [Circuit.totalFanIn, Circuit.cost_program_append, Circuit.cost_program_append,
        Circuit.cost_program_append, Circuit.cost_program_oneGate, Circuit.cost_program_oneGate,
        Circuit.id, Circuit.cost_program_wiring, Circuit.cost_program_pi]
      simp only [Circuit.cost_program_oneGate, Threshold.signature, Threshold.Op.arity, zero_add,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hadd_d : (Threshold.iteratedAddCircuit (op.arity + 1) W (W + 1)).depth ≤ 14 :=
      Threshold.depth_iteratedAddCircuit_le (op.arity + 1) W (W + 1)
    have hadd_s := Threshold.size_iteratedAddCircuit_le (op.arity + 1) W (W + 1)
    have hadd_w := Threshold.totalFanIn_iteratedAddCircuit_le (op.arity + 1) W (W + 1)
    have hW1 : W + 2 * (op.arity + 1) + 2 ≤ (K + 2) ^ 2 + 2 * K + 4 := by omega
    have hA1 : op.arity + 1 + 1 ≤ K + 2 := by omega
    have hcube : 20 * (W + 2) ^ 3 ≤ 20 * ((K + 2) ^ 2 + 2) ^ 3 := by gcongr
    refine ⟨by circuit_bound, ?_, ?_⟩
    · simp only [Circuit.size_comp, Circuit.size_wiring, hlit_s]
      have h1 : 30 * (W + 2 * (op.arity + 1) + 2) * (op.arity + 1 + 1) ^ 2 ≤
          30 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 := by gcongr
      have h3 : 30 * (W + 1) * (op.arity + 1 + 1) ≤
          30 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 2 := by
        have hK2 : K + 2 ≤ (K + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
        nlinarith
      nlinarith
    · rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_comp,
        Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_wiring]
      change (thrLitLayer op.arity).totalFanIn + 0 +
          ((Threshold.iteratedAddCircuit (op.arity + 1) W (W + 1)).totalFanIn + 0) ≤ _
      rw [hlit_w]
      have h1 : 60 * (W + 2 * (op.arity + 1) + 2) * (op.arity + 1 + 1) ^ 4 ≤
          60 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 := by gcongr
      have hK24 : (K + 2) ^ 2 ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hK14 : K + 2 ≤ (K + 2) ^ 4 := Nat.le_self_pow (by omega) _
      have h3 : 100 * (W + 1) * (op.arity + 1 + 1) ^ 2 ≤
          100 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 := by
        have : (op.arity + 1 + 1) ^ 2 ≤ (K + 2) ^ 4 := (Nat.pow_le_pow_left hA1 2).trans hK24
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by omega)) this
      have h4 : 20 * (W + 2) * (op.arity + 1 + 1) ≤
          20 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (hA1.trans hK14)
      nlinarith

private noncomputable def multToThr : (op : Unbounded.MultOp) →
    Circuit Threshold.signature op.arity 1
  | .ac .not => Circuit.oneGate (σ := Threshold.signature) .not id
  | .ac (.and m) => Circuit.oneGate (σ := Threshold.signature) (.threshold m m) id
  | .ac (.or m) => Circuit.oneGate (σ := Threshold.signature) (.threshold m 1) id
  | .gate N mult => intThresholdIterAdd (smallMajOp mult) ((N + 2) ^ 2)

private theorem computes_multToThr (op : Unbounded.MultOp) :
    (multToThr op).Computes Threshold.interpretation
      (single (Unbounded.multInterpretation majCount op)) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  cases op with
  | ac op =>
    cases op with
    | not => rfl
    | and m => exact Cslib.threshold_self x
    | or m => exact Cslib.threshold_one_right x
  | gate N mult =>
    refine (eval_intThresholdIterAdd (smallMajOp mult) ((N + 2) ^ 2)
      (smallMajOp_sum_add_target_lt mult) x).trans ?_
    change IntThreshold.interpretation (smallMajOp mult) x =
      majCount (∑ i, mult i) (Unbounded.multWeight mult x)
    unfold IntThreshold.interpretation majCount
    exact decide_eq_decide.mpr ((smallMajOp_spec mult).2.2 x).symm

private def wireSimBound (K : ℕ) : ℕ :=
  200 * ((K + 2) ^ 2 + 2 * K + 4) * (K + 2) ^ 4 + 20 * ((K + 2) ^ 2 + 2) ^ 3 + 100

private theorem computableInPolyTime_wireSimBound :
    ComputableInPolyTime wireSimBound encUnary encUnary := by
  unfold wireSimBound
  fun_prop

private theorem totalFanIn_majorityCircuit_le (op : Threshold.Op) :
    (Threshold.majorityCircuit op).totalFanIn ≤ 2 * op.arity + 2 := by
  cases op with
  | not =>
    rw [Threshold.majorityCircuit, Circuit.totalFanIn, Circuit.cost_program_oneGate]
    decide
  | threshold m j =>
    unfold Threshold.majorityCircuit thresholdCircuitOfMajority padCircuit Unbounded.constCircuit
    rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_oneGate,
      Circuit.cost_program_append, Circuit.id, Circuit.cost_program_wiring,
      Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_append]
    change 0 + ((Program.mapOp Unbounded.toExt
        (Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0).program).cost
          Unbounded.extSignature.Arity +
      (Program.mapOp Unbounded.toExt
        (Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0).program).cost
          Unbounded.extSignature.Arity + 0) + (m + (m + 2)) ≤ 2 * m + 2
    rw [Program.cost_mapOp, Program.cost_mapOp, Circuit.cost_program_oneGate,
      Circuit.cost_program_oneGate]
    change 0 + (0 + 0 + 0) + (m + (m + 2)) ≤ 2 * m + 2
    omega

private theorem exists_extWires_of_ext {n : ℕ} (C : Circuit Unbounded.extSignature n 1) :
    ∃ D : Circuit Unbounded.extSignature n 1,
      D.eval (Unbounded.extInterpretation majority) =
        C.eval (Unbounded.extInterpretation majority) ∧
      D.depth ≤ 30 * C.depth ∧
      D.size ≤ 4 * (C.size * wireSimBound (n + C.size)) ∧
      D.totalFanIn ≤ 4 * (C.size * wireSimBound (n + C.size)) := by
  have hS_mono : Monotone wireSimBound := fun a b h => by
    dsimp only [wireSimBound]
    gcongr
  have hop_bnd (op : Unbounded.MultOp) {K : ℕ} (hK : Unbounded.multSignature.Arity op ≤ K) :
      (multToThr op).depth ≤ 15 ∧ (multToThr op).size ≤ wireSimBound K ∧
        (multToThr op).totalFanIn ≤ wireSimBound K := by
    cases op with
    | ac op =>
      cases op with
      | not =>
        refine ⟨by simp [multToThr], by dsimp only [wireSimBound]; simp [multToThr], ?_⟩
        rw [multToThr, Circuit.totalFanIn, Circuit.cost_program_oneGate]
        dsimp only [wireSimBound]
        change 1 ≤ _
        omega
      | and m | or m =>
        change m ≤ K at hK
        refine ⟨by simp [multToThr], by dsimp only [wireSimBound]; simp [multToThr], ?_⟩
        rw [multToThr, Circuit.totalFanIn, Circuit.cost_program_oneGate]
        change m ≤ wireSimBound K
        dsimp only [wireSimBound]
        have h4 : 1 ≤ (K + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
        nlinarith
    | gate N mult =>
      have hb := bounds_intThresholdIterAdd (smallMajOp mult) ((N + 2) ^ 2) hK
        (Nat.pow_le_pow_left (Nat.add_le_add_right hK 2) 2)
      refine ⟨hb.1, hb.2.1.trans ?_, hb.2.2⟩
      dsimp only [wireSimBound]
      have : (K + 2) ^ 2 ≤ (K + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
  set T : Circuit Threshold.signature n 1 := (Unbounded.multCircuit C).simulate multToThr
  have hT_eval : T.eval Threshold.interpretation =
      C.eval (Unbounded.extInterpretation majority) :=
    (Circuit.eval_simulate (Unbounded.multCircuit C) multToThr computes_multToThr).trans
      (Unbounded.eval_multCircuit (G := majCount) majority_eq_majCount C)
  have hT_depth : T.depth ≤ 15 * C.depth :=
    (Circuit.depth_simulate_le _ _).trans
      (((Unbounded.multCircuit C).depthWith_le_mul_depth fun _ => (hop_bnd _ le_rfl).1).trans
        (Nat.mul_le_mul_left 15 (Unbounded.depth_multCircuit_le C)))
  have hT_cost (f : ∀ {k}, Circuit Threshold.signature k 1 → ℕ)
      (hf : ∀ op, f (multToThr op) ≤ wireSimBound (Unbounded.multSignature.Arity op)) :
      (Unbounded.multCircuit C).program.cost (fun op => f (multToThr op)) ≤
        C.size * wireSimBound (n + C.size) := by
    rw [Program.cost_eq_sum]
    have hle : ∑ k : Fin (Unbounded.multCircuit C).size,
        f (multToThr ((Unbounded.multCircuit C).program.lines k).op) ≤
        ∑ _k : Fin (Unbounded.multCircuit C).size, wireSimBound (n + C.size) :=
      Finset.sum_le_sum fun k _ =>
        (hf _).trans (hS_mono (Unbounded.arity_lines_multCircuit_le C k))
    refine hle.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Unbounded.size_multCircuit]
  have hT_size : T.size ≤ C.size * wireSimBound (n + C.size) :=
    Circuit.size_simulate _ _ ▸ hT_cost (·.size) fun op => (hop_bnd op le_rfl).2.1
  have hT_wires : T.totalFanIn ≤ C.size * wireSimBound (n + C.size) :=
    Circuit.totalFanIn_simulate _ _ ▸ hT_cost (·.totalFanIn) fun op => (hop_bnd op le_rfl).2.2
  set D : Circuit Unbounded.extSignature n 1 := T.simulate Threshold.majorityCircuit
  refine ⟨D, (T.eval_simulate _ Threshold.computes_majorityCircuit).trans hT_eval, ?_, ?_, ?_⟩
  · have hD_dep : D.depth ≤ 2 * T.depth :=
      (T.depth_simulate_le _).trans
        (T.depthWith_le_mul_depth fun _ => Threshold.depth_majorityCircuit_le _)
    omega
  · have hD_sz : D.size ≤ 3 * T.size := by
      rw [Circuit.size_simulate, Program.cost_eq_sum]
      simpa [smul_eq_mul, mul_comm] using
        Finset.sum_le_card_nsmul (univ : Finset (Fin T.size))
          (fun k => (Threshold.majorityCircuit (T.program.lines k).op).size) 3
          fun k _ => Threshold.size_majorityCircuit_le _
    omega
  · have hD_w : D.totalFanIn ≤ 2 * T.totalFanIn + 2 * T.size := by
      rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum, Circuit.totalFanIn, Program.cost_eq_sum]
      calc ∑ k : Fin T.size, (Threshold.majorityCircuit (T.program.lines k).op).totalFanIn
          ≤ ∑ k : Fin T.size, (2 * (T.program.lines k).op.arity + 2) :=
            Finset.sum_le_sum fun k _ => totalFanIn_majorityCircuit_le _
        _ = 2 * (∑ k : Fin T.size, (T.program.lines k).op.arity) + 2 * T.size := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_comm T.size 2]
    omega

/-! ### Section B: Basis-parametric Williams Lemma 3.1 gate-consistency + UNSAT verifier -/

private def extWire3 (i : Fin 3) : Circuit Unbounded.extSignature 3 1 :=
  Circuit.wiring Unbounded.extSignature fun _ => i

private def extNot3 (i : Fin 3) : Circuit Unbounded.extSignature 3 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => i

private def extAnd2 (c₀ c₁ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 2)) id).comp (c₀.append c₁)

private def extAnd3 (c₀ c₁ c₂ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 3)) id).comp
    ((c₀.append c₁).append c₂)

private def extOr2 (c₀ c₁ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp (c₀.append c₁)

private def extOr3 (c₀ c₁ c₂ : Circuit Unbounded.extSignature 3 1) :
    Circuit Unbounded.extSignature 3 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 3)) id).comp
    ((c₀.append c₁).append c₂)

private def mismatchGadget : Boolean.Op → Circuit Unbounded.extSignature 3 1
  | .const false => extWire3 0
  | .const true => extNot3 0
  | .not => extOr2 (extAnd2 (extWire3 0) (extWire3 1)) (extAnd2 (extNot3 0) (extNot3 1))
  | .and => extOr3 (extAnd2 (extWire3 0) (extNot3 1)) (extAnd2 (extWire3 0) (extNot3 2))
      (extAnd3 (extNot3 0) (extWire3 1) (extWire3 2))
  | .or => extOr3 (extAnd2 (extNot3 0) (extWire3 1)) (extAnd2 (extNot3 0) (extWire3 2))
      (extAnd3 (extWire3 0) (extNot3 1) (extNot3 2))

private theorem eval_mismatchGadget (g : ∀ k, BooleanFunction k) (op : Boolean.Op)
    (v : BitString 3) :
    (mismatchGadget op).eval (Unbounded.extInterpretation g) v 0 =
      match op with
      | .const b => v 0 != b
      | .not => v 0 != !v 1
      | .and => v 0 != (v 1 && v 2)
      | .or => v 0 != (v 1 || v 2) := by
  have hv : ∃ z a b : Bool, v 0 = z ∧ v 1 = a ∧ v 2 = b := ⟨v 0, v 1, v 2, rfl, rfl, rfl⟩
  obtain ⟨z, a, b, h0, h1, h2⟩ := hv
  cases op with
  | const c =>
    cases c <;> cases z <;> simp [mismatchGadget, extWire3, extNot3, h0]
  | not =>
    cases z <;> cases a <;>
      simp [mismatchGadget, extOr2, extAnd2, extWire3, extNot3, Fin.exists_fin_two,
        Fin.forall_fin_two, Fin.append, Fin.addCases, h0, h1]
  | and =>
    cases z <;> cases a <;> cases b <;>
      simp [mismatchGadget, extOr3, extAnd2, extAnd3, extWire3, extNot3, Fin.exists_fin_succ,
        Fin.forall_fin_succ, Fin.append, Fin.addCases, h0, h1, h2]
  | or =>
    cases z <;> cases a <;> cases b <;>
      simp [mismatchGadget, extOr3, extAnd2, extAnd3, extWire3, extNot3, Fin.exists_fin_succ,
        Fin.forall_fin_succ, Fin.append, Fin.addCases, h0, h1, h2]

private theorem depth_mismatchGadget_le (op : Boolean.Op) : (mismatchGadget op).depth ≤ 3 := by
  rcases op with ⟨_ | _⟩ | _ | _ | _ <;>
    circuit_bound [mismatchGadget, extOr2, extOr3, extAnd2, extAnd3, extWire3, extNot3]

private def wireToFin {n s : ℕ} (w : Wire n s) : Fin (n + s) :=
  ⟨w.toNat, Wire.toNat_lt w⟩

private theorem finAppend_wireToFin {n s : ℕ} (x : BitString n) (e : BitString s) (w : Wire n s) :
    Fin.append x e (wireToFin w) = Wire.elim x e w := by
  cases w with
  | input i =>
    change Fin.append x e (Fin.castAdd s i) = x i
    exact Fin.append_left x e i
  | gate j =>
    change Fin.append x e (Fin.natAdd n j) = e j
    exact Fin.append_right x e j

private def gateMismatchExt {q m : ℕ} (Q : Circuit Boolean.signature q m) (k : Fin Q.size) :
    Circuit Unbounded.extSignature (q + Q.size) 1 :=
  let line := Q.program.lines k
  let w0 : Fin (q + Q.size) :=
    if h : 0 < Boolean.signature.Arity line.op then wireToFin (line.wires ⟨0, h⟩)
    else ⟨0, by have := k.isLt; omega⟩
  let w1 : Fin (q + Q.size) :=
    if h : 1 < Boolean.signature.Arity line.op then wireToFin (line.wires ⟨1, h⟩)
    else ⟨0, by have := k.isLt; omega⟩
  (mismatchGadget line.op).comp
    (Circuit.wiring Unbounded.extSignature fun idx : Fin 3 =>
      match idx.val with
      | 0 => ⟨q + k.val, by omega⟩
      | 1 => w0
      | _ => w1)

private theorem eval_gateMismatchExt (g : ∀ k, BooleanFunction k) {q m : ℕ}
    (Q : Circuit Boolean.signature q m) (k : Fin Q.size) (x : BitString q)
    (e : BitString Q.size) :
    (gateMismatchExt Q k).eval (Unbounded.extInterpretation g) (Fin.append x e) 0 =
      (e k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x e ((Q.program.lines k).wires a)) := by
  unfold gateMismatchExt
  rw [Circuit.eval_comp, eval_mismatchGadget]
  simp only [Circuit.eval_wiring, Function.comp_apply]
  have hzk : Fin.append x e ⟨q + k.val, by omega⟩ = e k := by
    simpa [wireToFin, Wire.toNat] using finAppend_wireToFin x e (.gate k)
  cases hline : Q.program.lines k with
  | mk op ws =>
    cases op with
    | const b =>
      simp only [Fin.val_zero, hzk]
      rfl
    | not =>
      have h0 : 0 < Boolean.signature.Arity Boolean.Op.not := by decide
      simp only [Fin.val_zero, Fin.val_one, h0, ↓reduceDIte, hzk, finAppend_wireToFin]
      rfl
    | and =>
      have h0 : 0 < Boolean.signature.Arity Boolean.Op.and := by decide
      have h1 : 1 < Boolean.signature.Arity Boolean.Op.and := by decide
      simp only [Fin.val_zero, Fin.val_one, h0, h1, ↓reduceDIte, hzk,
        finAppend_wireToFin]
      rfl
    | or =>
      have h0 : 0 < Boolean.signature.Arity Boolean.Op.or := by decide
      have h1 : 1 < Boolean.signature.Arity Boolean.Op.or := by decide
      simp only [Fin.val_zero, Fin.val_one, h0, h1, ↓reduceDIte, hzk,
        finAppend_wireToFin]
      rfl

private theorem depth_gateMismatchExt_le {q m : ℕ} (Q : Circuit Boolean.signature q m)
    (k : Fin Q.size) : (gateMismatchExt Q k).depth ≤ 3 := by
  have := depth_mismatchGadget_le (Q.program.lines k).op
  circuit_bound [gateMismatchExt]

private def verifyUnsatDeMorganExt {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    Circuit Unbounded.extSignature q 1 :=
  let allWires : Circuit Unbounded.extSignature q (q + Q.size) :=
    (Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)).append E
  let mis : Circuit Unbounded.extSignature (q + Q.size) 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
      (Circuit.pi fun k => gateMismatchExt Q k)
  let out : Circuit Unbounded.extSignature (q + Q.size) 1 :=
    Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => wireToFin (Q.outputs 0)
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp
    ((mis.append out).comp allWires)

private theorem depth_verifyUnsatDeMorganExt_le {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyUnsatDeMorganExt Q E).depth ≤ E.depth + 5 := by
  have := depth_gateMismatchExt_le Q
  circuit_bound [verifyUnsatDeMorganExt]

private theorem not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff (g : ∀ k, BooleanFunction k)
    {q : ℕ} (Q : Circuit Boolean.signature q 1) (E : Circuit Unbounded.extSignature q Q.size) :
    (⟨q, verifyUnsatDeMorganExt Q E⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation g)) ↔
      E.eval (Unbounded.extInterpretation g) = Q.program.eval Boolean.interpretation ∧
      ⟨q, Q⟩ ∉ CircuitSAT := by
  set I := Unbounded.extInterpretation g
  have heval (x : BitString q) :
      (verifyUnsatDeMorganExt Q E).eval I x 0 =
        (decide (∃ k : Fin Q.size,
          (E.eval I x k != Boolean.interpretation (Q.program.lines k).op
            fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) = true) ||
          Wire.elim x (E.eval I x) (Q.outputs 0)) := by
    simp only [verifyUnsatDeMorganExt, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_pi, Circuit.eval_wiring, Function.comp_id, id_eq, I,
      Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      eval_gateMismatchExt, Fin.exists_fin_two]
    have h0 : Fin.append
        ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).eval
          (Unbounded.extInterpretation g) fun j =>
            E.eval (Unbounded.extInterpretation g) x j !=
              Boolean.interpretation (Q.program.lines j).op
                fun a => Wire.elim x (E.eval (Unbounded.extInterpretation g) x)
                  ((Q.program.lines j).wires a))
        (Fin.append x (E.eval (Unbounded.extInterpretation g) x) ∘ fun _ : Fin 1 =>
          wireToFin (Q.outputs 0)) 0 =
        decide (∃ k : Fin Q.size,
          (E.eval (Unbounded.extInterpretation g) x k !=
            Boolean.interpretation (Q.program.lines k).op
              fun a => Wire.elim x (E.eval (Unbounded.extInterpretation g) x)
                ((Q.program.lines k).wires a)) = true) := by
      rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, Fin.append_left]
      simp only [Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        id_eq]
    have h1 : Fin.append
        ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).eval
          (Unbounded.extInterpretation g) fun j =>
            E.eval (Unbounded.extInterpretation g) x j !=
              Boolean.interpretation (Q.program.lines j).op
                fun a => Wire.elim x (E.eval (Unbounded.extInterpretation g) x)
                  ((Q.program.lines j).wires a))
        (Fin.append x (E.eval (Unbounded.extInterpretation g) x) ∘ fun _ : Fin 1 =>
          wireToFin (Q.outputs 0)) 1 =
        Wire.elim x (E.eval (Unbounded.extInterpretation g) x) (Q.outputs 0) := by
      rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_right]
      exact finAppend_wireToFin _ _ _
    rw [h0, h1]
    cases decide (∃ k : Fin Q.size,
      (E.eval (Unbounded.extInterpretation g) x k !=
        Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim x (E.eval (Unbounded.extInterpretation g) x)
            ((Q.program.lines k).wires a)) = true) <;>
      cases Wire.elim x (E.eval (Unbounded.extInterpretation g) x) (Q.outputs 0) <;> decide
  have h1 : (⟨q, verifyUnsatDeMorganExt Q E⟩ ∉ SignatureCircuitSAT I) ↔
      (∀ x : BitString q, ∀ k : Fin Q.size,
        E.eval I x k = Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) ∧
      (∀ x : BitString q, Wire.elim x (E.eval I x) (Q.outputs 0) = false) := by
    simp only [mem_SignatureCircuitSAT, not_exists, Bool.not_eq_true, heval, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, bne_iff_ne, ne_eq, not_not, forall_and]
  have h2 : (∀ x : BitString q, ∀ k : Fin Q.size,
        E.eval I x k = Boolean.interpretation (Q.program.lines k).op
          fun a => Wire.elim x (E.eval I x) ((Q.program.lines k).wires a)) ↔
      E.eval I = Q.program.eval Boolean.interpretation := by
    constructor
    · intro hall
      funext x k
      have htr := Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
        (v := Wire.elim x (E.eval I x)) (x := x) (fun _ => rfl) (hall x)
      exact congrFun htr (.gate k)
    · intro heq x k
      rw [heq]
      exact Q.program.trace_gate Boolean.interpretation x k
  rw [h1, h2]
  refine and_congr_right fun heq => ?_
  simp only [mem_CircuitSAT, not_exists, Bool.not_eq_true]
  refine forall_congr' fun x => ?_
  have htr : Wire.elim x (E.eval I x) (Q.outputs 0) = Q.eval Boolean.interpretation x 0 := by
    rw [heq]; rfl
  rw [htr]

/-! ### Raw code builder and `ComputableInPolyTime` for `verifyUnsatDeMorganExt` -/

private def gateMismatchExtCode (q s : ℕ) (g : Boolean.Op × List ℕ) (k : ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  Circuit.compCode (q + s) (mismatchGadget g.1).code
    ([], [q + k, g.2.getD 0 0, g.2.getD 1 0])

private theorem code_gateMismatchExt {q m : ℕ}
    (Q : Circuit Boolean.signature q m) (k : Fin Q.size) :
    (gateMismatchExt Q k).code = gateMismatchExtCode q Q.size (Q.program.lines k).code k.val := by
  unfold gateMismatchExt gateMismatchExtCode
  rw [Circuit.code_comp]
  congr 1
  refine Prod.ext rfl ?_
  simp only [Circuit.code, Circuit.wiring, List.ofFn_succ, List.ofFn_zero, Function.comp_apply,
    Wire.toNat_input, Fin.val_zero, Fin.val_succ, Line.code]
  have hw0 : (if h : 0 < Boolean.signature.Arity (Q.program.lines k).op then
        (wireToFin ((Q.program.lines k).wires ⟨0, h⟩)).val else 0) =
      (List.ofFn fun a => ((Q.program.lines k).wires a).toNat).getD 0 0 := by
    simp only [wireToFin, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs <;> rfl
  have hw1 : (if h : 1 < Boolean.signature.Arity (Q.program.lines k).op then
        (wireToFin ((Q.program.lines k).wires ⟨1, h⟩)).val else 0) =
      (List.ofFn fun a => ((Q.program.lines k).wires a).toNat).getD 1 0 := by
    simp only [wireToFin, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs <;> rfl
  have h1 : ((if h : 0 < Boolean.signature.Arity (Q.program.lines k).op then
      wireToFin ((Q.program.lines k).wires ⟨0, h⟩)
      else ⟨0, by have := k.isLt; omega⟩) : Fin (q + Q.size)).val =
      (List.ofFn fun a => ((Q.program.lines k).wires a).toNat).getD 0 0 := by
    rw [← hw0]; split_ifs <;> rfl
  have h2 : ((if h : 1 < Boolean.signature.Arity (Q.program.lines k).op then
      wireToFin ((Q.program.lines k).wires ⟨1, h⟩)
      else ⟨0, by have := k.isLt; omega⟩) : Fin (q + Q.size)).val =
      (List.ofFn fun a => ((Q.program.lines k).wires a).toNat).getD 1 0 := by
    rw [← hw1]; split_ifs <;> rfl
  exact congrArg (fun a => (q + k.val) :: a) (congrArg₂ List.cons h1 (congrArg (fun b => [b]) h2))

private def verifyUnsatDeMorganExtCode (q : ℕ) (Qcode : List (Boolean.Op × List ℕ) × List ℕ)
    (Ecode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let s := Qcode.1.length
  let allWires := Circuit.appendCode q ([], List.range q) Ecode
  let misBlocks := Qcode.1.zipIdx.map fun p => gateMismatchExtCode q s p.1 p.2
  let mis := Circuit.compCode (q + s) ([(.ac (.or s), List.range s)], [s])
    (Circuit.appendCodes (q + s) misBlocks)
  let out := ([], [Qcode.2.getD 0 0])
  Circuit.compCode q ([(.ac (.or 2), [0, 1])], [2])
    (Circuit.compCode q (Circuit.appendCode (q + s) mis out) allWires)

private theorem code_verifyUnsatDeMorganExt {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyUnsatDeMorganExt Q E).code = verifyUnsatDeMorganExtCode q Q.code E.code := by
  unfold verifyUnsatDeMorganExt verifyUnsatDeMorganExtCode
  have hs : Q.code.1.length = Q.size := Circuit.length_code_fst Q
  have hid : (Circuit.wiring Unbounded.extSignature (id : Fin q → Fin q)).code =
      ([], List.range q) := by
    refine Prod.ext rfl ?_
    refine List.ext_getElem (by simp [Circuit.code, Circuit.wiring]) fun i _ _ => ?_
    simp [Circuit.code, Circuit.wiring, Wire.toNat_input]
  have hor2 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).code =
      ([(.ac (.or 2), [0, 1])], [2]) := by
    rw [Circuit.code_oneGate]
    simp [List.ofFn_succ]
  have hors : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]
    refine Prod.ext (congrArg (fun l => [(Unbounded.ExtOp.ac (.or Q.size), l)]) ?_) rfl
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  have hout :
      (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => wireToFin (Q.outputs 0)).code =
      ([], [Q.code.2.getD 0 0]) := by
    simp [Circuit.code, Circuit.wiring, wireToFin, List.ofFn_succ]
  have hmisBlocks :
      (List.ofFn fun k : Fin Q.size => (gateMismatchExt Q k).code) =
        Q.code.1.zipIdx.map fun p => gateMismatchExtCode q Q.code.1.length p.1 p.2 := by
    refine List.ext_getElem (by simp [hs]) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, hs, zero_add]
    rw [code_gateMismatchExt]
    congr 1
    have hget := Q.program.getD_code ⟨i, by simpa using h₁⟩ (.const false, [])
    change _ = (Q.code.1[i]'(by simpa [hs] using h₁))
    rw [← List.getD_eq_getElem _ (.const false, _)]
    exact hget.symm
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_append, Circuit.code_append,
    Circuit.code_comp, Circuit.code_pi, hid, hor2, hors, hout, hmisBlocks, hs]

private theorem extArity_formula (op : Unbounded.ExtOp) :
    Unbounded.extSignature.Arity op = if op.toNat = 0 then 1 else (op.toNat - 1) / 3 := by
  rcases op with (_ | m | m) | m
  · rfl
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]
  · simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat]; omega
  · simp [Unbounded.ExtOp.arity, Unbounded.ExtOp.toNat]; omega

private theorem cpt_extArity :
    ComputableInPolyTime Unbounded.extSignature.Arity Unbounded.encExtOp encNat := by
  have hto : ComputableInPolyTime Unbounded.ExtOp.toNat Unbounded.encExtOp encUnary :=
    Unbounded.computableInPolyTime_extOp_toNat
  have h1 : ComputableInPolyTime (fun op : Unbounded.ExtOp =>
      if op.toNat = 0 then 1 else (op.toNat - 1) / 3) Unbounded.encExtOp encNat := by
    polytime
  exact h1.of_enc_eq fun op => congrArg encNat (extArity_formula op)

private theorem cpt_mismatchGadgetCode :
    ComputableInPolyTime (fun op : Boolean.Op => (mismatchGadget op).code)
      Boolean.encOp (Circuit.encCode Unbounded.encExtOp) := by
  have hto : ComputableInPolyTime Boolean.Op.toNat Boolean.encOp encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let c0 := (mismatchGadget (.const false)).code
  let c1 := (mismatchGadget (.const true)).code
  let c2 := (mismatchGadget .not).code
  let c3 := (mismatchGadget .and).code
  let c4 := (mismatchGadget .or).code
  let f : ℕ → List (Unbounded.ExtOp × List ℕ) × List ℕ := fun k =>
    if k = 0 then c0 else if k = 1 then c1 else if k = 2 then c2 else if k = 3 then c3 else c4
  have hf : ComputableInPolyTime f encUnary (Circuit.encCode Unbounded.encExtOp) := by
    dsimp only [f]
    polytime
  refine (hf.comp hto).of_enc_eq fun op => congrArg _ ?_
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem cpt_verifyUnsatDeMorganExtCode {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {Qcode : α → List (Boolean.Op × List ℕ) × List ℕ}
    {Ecode : α → List (Unbounded.ExtOp × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime Qcode enc Boolean.encCode)
    (hE : ComputableInPolyTime Ecode enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => verifyUnsatDeMorganExtCode (q a) (Qcode a) (Ecode a))
      enc (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  have hs := (length (enc := Boolean.encGate)).comp hQ.fst'
  have hqs_bin := unary_to_binary.comp (unary_add' hq hs)
  have hq_bin := unary_to_binary.comp hq
  have hrange_q : ComputableInPolyTime (fun a => List.range (q a)) enc (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hq)).of_enc_eq fun a => congrArg _ (List.map_id _).symm
  have hrange_s : ComputableInPolyTime (fun a => List.range (Qcode a).1.length) enc
      (encList encNat) :=
    ((map unary_to_binary).comp (range.comp hs)).of_enc_eq fun a => congrArg _ (List.map_id _).symm
  have hallWires := Circuit.computableInPolyTime_appendCode hq_bin
    ((const ([] : List (Unbounded.ExtOp × List ℕ))).prod hrange_q) hE
  have hblk_step : ComputableInPolyTime
      (fun p : α × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchExtCode (q p.1) (Qcode p.1).1.length p.2.1 p.2.2)
      (encProd enc (encProd Boolean.encGate encUnary)) (Circuit.encCode Unbounded.encExtOp) := by
    have hp1 := fst enc (encProd Boolean.encGate encUnary)
    have hp2 := snd enc (encProd Boolean.encGate encUnary)
    have hargs := hp2.fst'.snd'
    have hw_k := unary_to_binary.comp (unary_add' (hq.comp hp1) hp2.snd')
    have hwires :=
      (const (encOut := encList (Circuit.encGate Unbounded.encExtOp))
        ([] : List (Unbounded.ExtOp × List ℕ))).prod
      (hw_k.cons' ((listGetD_binary 0 hargs (const 0)).cons'
        ((listGetD_binary 0 hargs (const 1)).cons' (const []))))
    exact Circuit.computableInPolyTime_compCode (hqs_bin.comp hp1)
      (cpt_mismatchGadgetCode.comp hp2.fst'.fst') hwires
  have hmisBlocks := mapWith hblk_step id' ((zipIdx Boolean.encGate).comp hQ.fst')
  have hor_s := (((Unbounded.computableInPolyTime_extOr.comp hs).prod hrange_s).cons'
    (const [])).prod ((unary_to_binary.comp hs).cons' (const []))
  have hmis := Circuit.computableInPolyTime_compCode hqs_bin hor_s
    (Circuit.computableInPolyTime_appendCodes hqs_bin hmisBlocks)
  have hout :=
    (const (encOut := encList (Circuit.encGate Unbounded.encExtOp))
      ([] : List (Unbounded.ExtOp × List ℕ))).prod
    ((listGetD_binary (encA := encNat) 0 hQ.snd' (const 0)).cons' (const []))
  exact Circuit.computableInPolyTime_compCode hq_bin
    (const ([(Unbounded.ExtOp.ac (.or 2), [0, 1])], [2]))
    (Circuit.computableInPolyTime_compCode hq_bin
      (Circuit.computableInPolyTime_appendCode hqs_bin hmis hout) hallWires)

private def decodeExtEvaluator (dE q m : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q m) :=
  let raw := undelimit u
  let code := Unbounded.decExtCode.decode raw
  if Circuit.encCode Unbounded.encExtOp code = raw then
    match Circuit.ofCode (σ := Unbounded.extSignature) q m code with
    | some E => if E.depth ≤ dE then some E else none
    | none => none
  else none

private theorem decodeExtEvaluator_delimit_append {dE q m : ℕ}
    (E : Circuit Unbounded.extSignature q m) (hd : E.depth ≤ dE) (pad : List Bool) :
    decodeExtEvaluator dE q m (delimit (Circuit.encCode Unbounded.encExtOp E.code) ++ pad) =
      some E := by
  simp only [decodeExtEvaluator, undelimit_delimit_append, Unbounded.decExtCode.decode_enc,
    ↓reduceIte, Circuit.ofCode_code, hd]

private theorem depth_le_of_decodeExtEvaluator_eq_some {dE q m : ℕ} {u : List Bool}
    {E : Circuit Unbounded.extSignature q m} (h : decodeExtEvaluator dE q m u = some E) :
    E.depth ≤ dE := by
  unfold decodeExtEvaluator at h
  dsimp only at h
  split_ifs at h with hcan
  rcases hof : Circuit.ofCode (σ := Unbounded.extSignature) q m
      (Unbounded.decExtCode.decode (undelimit u)) with _ | E'
  · simp [hof] at h
  · simp only [hof] at h
    split_ifs at h with hd
    obtain rfl := Option.some.inj h
    exact hd

private def tc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  let wW := p.2.take (Boolean.certLength (r p.1) (s p.1))
  let wE := p.2.drop (Boolean.certLength (r p.1) (s p.1))
  let Q := SuccinctVerifier.certificateCircuit (D p.1) (s p.1) wW
  ⟨q p.1,
    match decodeExtEvaluator dE (q p.1) Q.size wE with
    | some E => verifyUnsatDeMorganExt Q E
    | none => Unbounded.constCircuit Unbounded.toExt true⟩

private theorem depth_tc0VerifyCircuit_le (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) :
    (tc0VerifyCircuit dE D s p).snd.depth ≤ dE + 5 := by
  unfold tc0VerifyCircuit
  dsimp only
  cases h : decodeExtEvaluator dE (q p.1) _ _ with
  | none => exact (Unbounded.depth_constCircuit_le true).trans (by omega)
  | some E =>
    exact (depth_verifyUnsatDeMorganExt_le _ E).trans
      (Nat.add_le_add_right (depth_le_of_decodeExtEvaluator_eq_some h) 5)

private theorem computableInPolyTime_tc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hs : ComputableInPolyTime s encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (tc0VerifyCircuit dE D s)
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let wW (p : List Bool × List Bool) := p.2.take (Boolean.certLength (r p.1) (s p.1))
  let wE (p : List Bool × List Bool) := p.2.drop (Boolean.certLength (r p.1) (s p.1))
  let Q (p : List Bool × List Bool) := SuccinctVerifier.certificateCircuit (D p.1) (s p.1) (wW p)
  let raw (p : List Bool × List Bool) := undelimit (wE p)
  let code (p : List Bool × List Bool) := Unbounded.decExtCode.decode (raw p)
  have hcertLen :
      ComputableInPolyTime (fun x => Boolean.certLength (r x) (s x)) encBits encUnary := by
    unfold Boolean.certLength
    fun_prop
  have hcl := hcertLen.comp (fst encBits encBits)
  have hwW : ComputableInPolyTime wW (encProd encBits encBits) encBits :=
    bitsTakeWithInput (snd encBits encBits) hcl
  have hwE : ComputableInPolyTime wE (encProd encBits encBits) encBits :=
    bitsDropWithInput (snd encBits encBits) hcl
  have hQcirc := (AlgorithmsToLowerBounds.computableInPolyTime_certificateQuery hq hr hs hD).comp
    ((fst encBits encBits).prod hwW)
  have hQcode : ComputableInPolyTime (fun p => (Q p).code)
      (encProd encBits encBits) Boolean.encCode :=
    (snd encUnary Boolean.encCode).comp
      (hQcirc.of_enc_eq (encD := encProd encUnary Boolean.encCode)
        (g := fun p => (q p.1, (Q p).code)) fun _ => rfl)
  have hraw : ComputableInPolyTime raw (encProd encBits encBits) encBits := undelimit.comp hwE
  have hEcode : ComputableInPolyTime code (encProd encBits encBits)
      (Circuit.encCode Unbounded.encExtOp) := Unbounded.decExtCode.computableInPolyTime.comp hraw
  have hq_p := hq.comp (fst encBits encBits)
  have hcan : ComputableInPolyTime (fun p => decide (Circuit.encCode Unbounded.encExtOp (code p) =
      raw p)) (encProd encBits encBits) encBool := by
    have _ : ComputableInPolyTime (fun p => Circuit.encCode Unbounded.encExtOp (code p))
        (encProd encBits encBits) encBits := hEcode.of_enc_eq fun _ => rfl
    polytime
  have hchk := Cslib.Circuits.computableInPolyTime_codeCheck cpt_extArity hq_p hEcode.fst'
  have hdepth := (Circuit.computableInPolyTime_rawDepthCode (σ := Unbounded.extSignature)
    Unbounded.encExtOp).comp (hq_p.prod hEcode)
  have hlen_eq : ComputableInPolyTime (fun p => decide ((code p).2.length = (Q p).code.1.length))
      (encProd encBits encBits) encBool := by
    have _ := (length (enc := encNat)).comp hEcode.snd'
    have _ := (length (enc := Boolean.encGate)).comp hQcode.fst'
    polytime
  have hall_lt : ComputableInPolyTime
      (fun p => (code p).2.all (· < q p.1 + (code p).1.length))
      (encProd encBits encBits) encBool := by
    have hsum := unary_to_binary.comp
      (unary_add' hq_p ((length (enc := Circuit.encGate Unbounded.encExtOp)).comp hEcode.fst'))
    exact allWithInput hEcode.snd' (binary_lt' (snd _ _) (hsum.comp (fst _ _)))
  have hdep_le : ComputableInPolyTime
      (fun p => decide (Circuit.rawDepthCode (σ := Unbounded.extSignature) (q p.1) (code p) ≤ dE))
      (encProd encBits encBits) encBool := by polytime
  have hvalid : ComputableInPolyTime (fun p =>
      decide (Circuit.encCode Unbounded.encExtOp (code p) = raw p) &&
      codeCheck Unbounded.extSignature (q p.1) (code p).1 &&
      decide ((code p).2.length = (Q p).code.1.length) &&
      (code p).2.all (· < q p.1 + (code p).1.length) &&
      decide (Circuit.rawDepthCode (σ := Unbounded.extSignature) (q p.1) (code p) ≤ dE))
      (encProd encBits encBits) encBool := by polytime
  have hbadCode : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (Unbounded.constCircuit (n := q p.1) Unbounded.toExt true).code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    (show ComputableInPolyTime (fun p : List Bool × List Bool =>
        ([(Unbounded.ExtOp.ac (.and 0), ([] : List ℕ))], [q p.1]))
        (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) by
      polytime).of_enc_eq fun p =>
      congrArg _ (by rw [Unbounded.constCircuit, Circuit.code_mapOp, Circuit.code_oneGate]; rfl)
  refine (hq_p.prod (hvalid.ite (cpt_verifyUnsatDeMorganExtCode hq_p hQcode hEcode)
    hbadCode)).of_enc_eq fun p => ?_
  rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
  congr 1
  refine Prod.ext rfl ?_
  dsimp only [tc0VerifyCircuit]
  have hQsz : (Q p).code.1.length = (Q p).size := Circuit.length_code_fst (Q p)
  have hdec : decodeExtEvaluator dE (q p.1) (Q p).size (wE p) =
      if Circuit.encCode Unbounded.encExtOp (code p) = raw p then
        match Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p).size (code p) with
        | some E => if E.depth ≤ dE then some E else none
        | none => none
      else none := by
    unfold decodeExtEvaluator
    dsimp only
    split_ifs
    · cases Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p).size (code p) <;> rfl
    · rfl
  rw [show decodeExtEvaluator dE (q p.1)
      (SuccinctVerifier.certificateCircuit (D p.1) (s p.1)
        (p.2.take (Boolean.certLength (r p.1) (s p.1)))).size
      (p.2.drop (Boolean.certLength (r p.1) (s p.1))) =
      decodeExtEvaluator dE (q p.1) (Q p).size (wE p) from rfl, hdec]
  by_cases hcan_eq : Circuit.encCode Unbounded.encExtOp (code p) = raw p
  · cases hof : Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p).size (code p) with
    | none =>
      have hcond : (decide (Circuit.encCode Unbounded.encExtOp (code p) = raw p) &&
          codeCheck Unbounded.extSignature (q p.1) (code p).1 &&
          decide ((code p).2.length = (Q p).code.1.length) &&
          (code p).2.all (· < q p.1 + (code p).1.length) &&
          decide (Circuit.rawDepthCode (σ := Unbounded.extSignature) (q p.1) (code p) ≤ dE)) =
          false := by
        rw [hQsz]
        by_contra hc
        have htr := Bool.eq_true_of_not_eq_false hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htr
        have hsome :
            (Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p).size (code p)).isSome :=
          Circuit.isSome_ofCode_iff.2 ⟨codeCheck_eq_true_iff.1 htr.1.1.1.2, htr.1.1.2,
            fun i hi => of_decide_eq_true (List.all_eq_true.1 htr.1.2 i hi)⟩
        simp [hof] at hsome
      rw [hcond]
      simp only [hcan_eq, Bool.false_eq_true, ↓reduceIte]
    | some E =>
      have hEcode_eq := Circuit.code_of_ofCode_eq_some hof
      obtain ⟨hcf, hlen2, hall2⟩ := Circuit.isSome_ofCode_iff.1 (by rw [hof]; rfl)
      have hchk_t := codeCheck_eq_true_iff.2 hcf
      have hall_t : (code p).2.all (· < q p.1 + (code p).1.length) = true :=
        List.all_eq_true.2 fun i hi => decide_eq_true (hall2 i hi)
      have hdep_eq :
          Circuit.rawDepthCode (σ := Unbounded.extSignature) (q p.1) (code p) = E.depth := by
        rw [← hEcode_eq, Circuit.rawDepthCode_code_eq_depth]
      by_cases hdE : E.depth ≤ dE <;>
        simp only [hcan_eq, hdE, hQsz, hchk_t, hlen2, hall_t, hdep_eq, decide_true,
          decide_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [code_verifyUnsatDeMorganExt, hEcode_eq]
      rfl
  · simp only [hcan_eq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ### Section C: Wire evaluators and `NEXP ⊄ TC⁰`, `E^NP ⊄ TC⁰` from `IntThreshold`-SAT -/

private theorem exists_wireEvaluator_and_codeLen {d cE kE : ℕ}
    (hEval : ∀ N, ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ d ∧ U.size ≤ cE * (N + 1) ^ kE)
    {q : ℕ} (Q : Circuit Boolean.signature q 1) :
    ∃ E : Circuit Unbounded.extSignature q Q.size,
      E.eval (Unbounded.extInterpretation majority) = Q.program.eval Boolean.interpretation ∧
      E.depth ≤ 30 * (d + 1) ∧
      (Circuit.encCode Unbounded.encExtOp E.code).length ≤
        let S_raw := cE * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ kE + 2
        let S_one := 4 * (S_raw * wireSimBound (q + S_raw))
        32 * (Q.size * S_one + 1) * (q + Q.size * S_one + 1) * (Q.size * S_one + Q.size + 1) := by
  set S_raw := cE * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ kE + 2
  set S_one := 4 * (S_raw * wireSimBound (q + S_raw))
  have hS_mono : Monotone wireSimBound := fun a b h => by
    dsimp only [wireSimBound]
    gcongr
  have hgate (k : Fin Q.size) :
      ∃ Ek : Circuit Unbounded.extSignature q 1,
        (∀ x, Ek.eval (Unbounded.extInterpretation majority) x 0 =
          Q.program.eval Boolean.interpretation x k) ∧
        Ek.depth ≤ 30 * (d + 1) ∧ Ek.size ≤ S_one ∧ Ek.totalFanIn ≤ S_one := by
    let Qk : Circuit Boolean.signature q 1 := ⟨Q.program, fun _ => .gate k⟩
    have hpre : (evalPrefix Qk).length + q ≤ q + 124 * (Q.size + 1) * (q + Q.size + 2) := by
      have h1 := length_evalPrefix_le_of_le (m := q) (M := q) (R := Q.size) le_rfl Qk le_rfl
      omega
    obtain ⟨U, hUc, hUd, hUs⟩ := hEval ((evalPrefix Qk).length + q)
    let Hk := hardwirePrefix Unbounded.toExt (evalPrefix Qk) U
    have hUle : cE * ((evalPrefix Qk).length + q + 1) ^ kE ≤
        cE * (q + 124 * (Q.size + 1) * (q + Q.size + 2) + 1) ^ kE := by gcongr
    have hHk_dep : Hk.depth ≤ d + 1 :=
      (depth_hardwirePrefix_le Unbounded.toExt (evalPrefix Qk) U).trans (by omega)
    have hHk_sz : Hk.size ≤ S_raw :=
      (size_hardwirePrefix Unbounded.toExt (evalPrefix Qk) U).trans_le
        (by dsimp only [S_raw]; omega)
    obtain ⟨Ek, hEk_eq, hEk_d, hEk_s, hEk_w⟩ := exists_extWires_of_ext Hk
    have hmul_le : Hk.size * wireSimBound (q + Hk.size) ≤ S_raw * wireSimBound (q + S_raw) :=
      Nat.mul_le_mul hHk_sz (hS_mono (Nat.add_le_add_left hHk_sz q))
    refine ⟨Ek, fun x => ?_, hEk_d.trans (Nat.mul_le_mul_left 30 hHk_dep),
      hEk_s.trans (Nat.mul_le_mul_left 4 hmul_le),
      hEk_w.trans (Nat.mul_le_mul_left 4 hmul_le)⟩
    have hlen_app : (evalPrefix Qk ++ List.ofFn x).length = (evalPrefix Qk).length + q := by
      simp [List.length_append, List.length_ofFn]
    have h1 := congrFun (congrFun hEk_eq x) 0
    have h2 := congrFun (eval_hardwirePrefix (φ := Unbounded.toExt)
      (I := Unbounded.extInterpretation majority) (evalPrefix Qk) U x) 0
    rw [h1, h2, congrFun (hUc _) 0]
    simp only [single_apply, Language.slice]
    classical
    rw [Bool.eq_iff_iff, decide_eq_true_eq, BitString.ofFn_ofList hlen_app,
      mem_circuitEvalLanguage_evalPrefix]
    rfl
  choose Ek hEk_eval hEk_depth hEk_size hEk_wires using hgate
  let E : Circuit Unbounded.extSignature q Q.size := Circuit.pi Ek
  have hE_size : E.size ≤ Q.size * S_one := by
    rw [Circuit.size_pi]
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).size) S_one
      fun k _ => hEk_size k
  have hE_wires : E.totalFanIn ≤ Q.size * S_one := by
    rw [Circuit.totalFanIn, Circuit.cost_program_pi]
    change ∑ k : Fin Q.size, (Ek k).totalFanIn ≤ Q.size * S_one
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ (fun k => (Ek k).totalFanIn)
      S_one fun k _ => hEk_wires k
  have harity (k : Fin E.size) :
      Unbounded.extSignature.Arity (E.program.lines k).op ≤ E.totalFanIn := by
    rw [Circuit.totalFanIn, Program.cost_eq_sum]
    exact Finset.single_le_sum (f := fun j : Fin E.size =>
      Unbounded.extSignature.Arity (E.program.lines j).op) (fun _ _ => Nat.zero_le _) (mem_univ k)
  refine ⟨E, funext fun x => funext fun k => ?_,
    Circuit.depth_pi_le Ek hEk_depth, ?_⟩
  · rw [Circuit.eval_pi]
    exact hEk_eval k x
  refine (Unbounded.length_encCode_le_of_arity_le E (fun k => (harity k).trans hE_wires)).trans ?_
  dsimp only
  gcongr

private theorem two_pow_div_quasilinear_le (c s k_t : ℕ) :
    ∃ (N₀ C : ℕ), ∀ n ≥ N₀, ∀ m : ℕ, m ≤ n + c * Nat.log 2 (n + 2) + s →
      2 ^ m / (m + 1) ^ (k_t + c) ≤ C * (2 ^ n / (n + 1) ^ k_t) + C := by
  obtain ⟨N₁, hN₁⟩ := exists_mul_pow_le_two_pow (2 ^ k_t) k_t
  refine ⟨2 * N₁, 2 ^ s * 3 ^ c * 2 ^ k_t + 1, fun n hn m hm => ?_⟩
  by_cases hhalf : m ≤ n / 2
  · have hu : N₁ ≤ n / 2 := by omega
    have hpow : (n + 1) ^ k_t ≤ 2 ^ (n / 2) := by
      have h1 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      calc (n + 1) ^ k_t ≤ (2 * (n / 2 + 1)) ^ k_t := Nat.pow_le_pow_left h1 k_t
        _ = 2 ^ k_t * (n / 2 + 1) ^ k_t := mul_pow 2 _ k_t
        _ ≤ 2 ^ (n / 2) := hN₁ (n / 2) hu
    have hle1 : 2 ^ m ≤ 2 ^ n / (n + 1) ^ k_t := by
      refine (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).2 ?_
      calc 2 ^ m * (n + 1) ^ k_t ≤ 2 ^ (n / 2) * 2 ^ (n / 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hhalf) hpow
        _ = 2 ^ (n / 2 + n / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle2 : 2 ^ m / (m + 1) ^ (k_t + c) ≤ 2 ^ m := Nat.div_le_self _ _
    have hle3 : 2 ^ n / (n + 1) ^ k_t ≤
        (2 ^ s * 3 ^ c * 2 ^ k_t + 1) * (2 ^ n / (n + 1) ^ k_t) +
          (2 ^ s * 3 ^ c * 2 ^ k_t + 1) := by
      rw [add_mul, one_mul]; omega
    exact (hle2.trans hle1).trans hle3
  · have hn1 : n + 1 ≤ 2 * (m + 1) := by omega
    have hn2 : n + 2 ≤ 3 * (m + 1) := by omega
    have hlog : 2 ^ Nat.log 2 (n + 2) ≤ 3 * (m + 1) :=
      (Nat.pow_log_le_self 2 (by omega)).trans hn2
    have h2m : 2 ^ m ≤ (2 ^ s * 3 ^ c) * (m + 1) ^ c * 2 ^ n := by
      calc 2 ^ m ≤ 2 ^ (n + c * Nat.log 2 (n + 2) + s) := Nat.pow_le_pow_right (by norm_num) hm
        _ = 2 ^ s * (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ n := by
            rw [pow_add, pow_add, pow_mul]; ring
        _ ≤ 2 ^ s * (3 * (m + 1)) ^ c * 2 ^ n := by gcongr
        _ = (2 ^ s * 3 ^ c) * (m + 1) ^ c * 2 ^ n := by rw [mul_pow]; ring
    have hstep1 : 2 ^ m / (m + 1) ^ (k_t + c) ≤
        ((2 ^ s * 3 ^ c) * 2 ^ n) / (m + 1) ^ k_t := by
      rw [pow_add, mul_comm ((m + 1) ^ k_t), ← Nat.div_div_eq_div_mul]
      refine Nat.div_le_div_right ?_
      have hpos : 0 < (m + 1) ^ c := Nat.pow_pos (Nat.succ_pos m)
      refine (Nat.div_le_iff_le_mul_add_pred hpos).2 ?_
      have h2m' : 2 ^ m ≤ (m + 1) ^ c * ((2 ^ s * 3 ^ c) * 2 ^ n) := by
        calc 2 ^ m ≤ (2 ^ s * 3 ^ c) * (m + 1) ^ c * 2 ^ n := h2m
          _ = (m + 1) ^ c * ((2 ^ s * 3 ^ c) * 2 ^ n) := by ring
      exact h2m'.trans (Nat.le_add_right _ _)
    have hdiv_le : ((2 ^ s * 3 ^ c) * 2 ^ n) / (m + 1) ^ k_t ≤
        (2 ^ s * 3 ^ c * 2 ^ k_t) * (2 ^ n / (n + 1) ^ k_t) + (2 ^ s * 3 ^ c * 2 ^ k_t) := by
      have hpos : 0 < (m + 1) ^ k_t := Nat.pow_pos (Nat.succ_pos m)
      have hposn : 0 < (n + 1) ^ k_t := Nat.pow_pos (Nat.succ_pos n)
      have hdm : 2 ^ n ≤ (n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t) + (n + 1) ^ k_t := by
        have h1 := Nat.div_add_mod (2 ^ n) ((n + 1) ^ k_t)
        have h2 := Nat.mod_lt (2 ^ n) hposn
        omega
      have hnk : (n + 1) ^ k_t ≤ 2 ^ k_t * (m + 1) ^ k_t := by
        simpa only [mul_pow] using Nat.pow_le_pow_left hn1 k_t
      have hnum : (2 ^ s * 3 ^ c) * 2 ^ n ≤
          (m + 1) ^ k_t * ((2 ^ s * 3 ^ c * 2 ^ k_t) * (2 ^ n / (n + 1) ^ k_t) +
            (2 ^ s * 3 ^ c * 2 ^ k_t)) := by
        calc (2 ^ s * 3 ^ c) * 2 ^ n
            ≤ (2 ^ s * 3 ^ c) * ((n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t) + (n + 1) ^ k_t) :=
              Nat.mul_le_mul_left _ hdm
          _ = (2 ^ s * 3 ^ c) * (n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t + 1) := by ring
          _ ≤ (2 ^ s * 3 ^ c) * (2 ^ k_t * (m + 1) ^ k_t) * (2 ^ n / (n + 1) ^ k_t + 1) := by gcongr
          _ = (m + 1) ^ k_t * ((2 ^ s * 3 ^ c * 2 ^ k_t) * (2 ^ n / (n + 1) ^ k_t) +
                (2 ^ s * 3 ^ c * 2 ^ k_t)) := by ring
      exact (Nat.div_le_iff_le_mul_add_pred hpos).2 (hnum.trans (Nat.le_add_right _ _))
    refine (hstep1.trans hdiv_le).trans ?_
    rw [add_mul, one_mul]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_succ _)

private def HasSuperpolyExtMajSAT : Prop :=
  ∀ d a k : ℕ, ∃ (n₀ : ℕ)
    (decideSAT : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
    (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
    ComputableInO decideSAT (Unbounded.encExtCircuit 1) encBool T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d → (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      (decideSAT c = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

private def padExtCircuit {q n : ℕ} (hle : q ≤ n)
    (C : Circuit Unbounded.extSignature q 1) : Circuit Unbounded.extSignature n 1 :=
  C.comp (Circuit.wiring Unbounded.extSignature (fun i : Fin q => Fin.castLE hle i))

private theorem eval_padExtCircuit {q n : ℕ} (hle : q ≤ n)
    (C : Circuit Unbounded.extSignature q 1) (x : BitString n) :
    (padExtCircuit hle C).eval (Unbounded.extInterpretation majority) x =
      C.eval (Unbounded.extInterpretation majority) (fun i => x (Fin.castLE hle i)) := by
  simp only [padExtCircuit, Circuit.eval_comp, Circuit.eval_wiring]
  rfl

private theorem sat_padExtCircuit_iff {q n : ℕ} (hle : q ≤ n)
    (C : Circuit Unbounded.extSignature q 1) :
    (⟨n, padExtCircuit hle C⟩ : Σ m, Circuit Unbounded.extSignature m 1) ∈
      SignatureCircuitSAT (Unbounded.extInterpretation majority) ↔
    (⟨q, C⟩ : Σ m, Circuit Unbounded.extSignature m 1) ∈
      SignatureCircuitSAT (Unbounded.extInterpretation majority) := by
  simp only [mem_SignatureCircuitSAT, eval_padExtCircuit]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x (Fin.castLE hle i), hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun j => if h : j.val < q then y ⟨j.val, h⟩ else false, ?_⟩
    convert hy using 2
    funext i
    simp [i.isLt]

private theorem depth_padExtCircuit_le {q n : ℕ} (hle : q ≤ n)
    (C : Circuit Unbounded.extSignature q 1) :
    (padExtCircuit hle C).depth ≤ C.depth := by
  circuit_bound [padExtCircuit]

private theorem code_padExtCircuit {q n : ℕ} (hle : q ≤ n)
    (C : Circuit Unbounded.extSignature q 1) :
    (padExtCircuit hle C).code = Circuit.compCode n C.code ([], List.range q) := by
  rw [padExtCircuit, Circuit.code_comp]
  congr 1
  refine Prod.ext rfl ?_
  refine List.ext_getElem (by simp [Circuit.code, Circuit.wiring]) fun i hi₁ _ => ?_
  simp [Circuit.code, Circuit.wiring, Wire.toNat_input]

private def padTc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨max p.1.length (q p.1),
    padExtCircuit (le_max_right p.1.length (q p.1)) (tc0VerifyCircuit dE D s p).snd⟩

private theorem computableInPolyTime_padTc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hs : ComputableInPolyTime s encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (padTc0VerifyCircuit dE D s)
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) := by
  have hbase := computableInPolyTime_tc0VerifyCircuit dE D s hq hr hs hD
  have hbaseCode : ComputableInPolyTime (fun p => (tc0VerifyCircuit dE D s p).snd.code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    (ComputableInPolyTime.snd encUnary (Circuit.encCode Unbounded.encExtOp)).comp
      (hbase.of_enc_eq (encD := encProd encUnary (Circuit.encCode Unbounded.encExtOp))
        (g := fun p => ((tc0VerifyCircuit dE D s p).fst, (tc0VerifyCircuit dE D s p).snd.code))
        fun _ => rfl)
  have hq_p : ComputableInPolyTime (fun p : List Bool × List Bool => q p.1)
      (encProd encBits encBits) encUnary :=
    hq.comp (ComputableInPolyTime.fst encBits encBits)
  have hmax : ComputableInPolyTime (fun p : List Bool × List Bool => max p.1.length (q p.1))
      (encProd encBits encBits) encUnary := by
    polytime
  have hmax_bin : ComputableInPolyTime (fun p : List Bool × List Bool => max p.1.length (q p.1))
      (encProd encBits encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmax
  have hwire : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (([] : List (Unbounded.ExtOp × List ℕ)), List.range (q p.1)))
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) := by
    have hrange : ComputableInPolyTime (fun p : List Bool × List Bool => List.range (q p.1))
        (encProd encBits encBits) (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp hq_p)).of_enc_eq fun p => congrArg _ (List.map_id _).symm
    exact (ComputableInPolyTime.const ([] : List (Unbounded.ExtOp × List ℕ))).prod hrange
  have hcode : ComputableInPolyTime
      (fun p => Circuit.compCode (max p.1.length (q p.1))
        (tc0VerifyCircuit dE D s p).snd.code ([], List.range (q p.1)))
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    Circuit.computableInPolyTime_compCode hmax_bin hbaseCode hwire
  exact (hmax.prod hcode).of_enc_eq fun p => by
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
    congr 1
    exact Prod.ext rfl (code_padExtCircuit (le_max_right p.1.length (q p.1))
      (tc0VerifyCircuit dE D s p).snd)

private theorem mem_NTIME_two_pow_div_pow_of_polyWitness
    (hSAT : HasSuperpolyExtMajSAT) (k_t : ℕ)
    (hEval_tc0 : circuitEvalLanguage ∈ TC0)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H)
    {cW kW : ℕ}
    (hW_poly : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (R.variableBits x) 1,
      W.size ≤ cW * (x.length + 1) ^ kW ∧
      (R.formula x).eval (fun v => W.eval Boolean.interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k_t) := by
  classical
  obtain ⟨dE, sE, hsE, hU_raw⟩ := ConstDepth.mem_iff.1 hEval_tc0
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  let d_ev : ℕ := 30 * (dE + 1)
  have hEval (N : ℕ) : ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ dE ∧ U.size ≤ cE * (N + 1) ^ kE :=
    let ⟨U, hUc, hUd, hUs⟩ := hU_raw N
    ⟨U, hUc, hUd, hUs.trans (hsE_le N)⟩
  obtain ⟨D, hD_pt, hD_eval⟩ := CircuitValue.exists_uniformCircuitFamily
    R.addressBits_polyTime R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  obtain ⟨cD, kD, hDsize_le⟩ :=
    (((ComputableInPolyTime.length (enc := Boolean.encGate)).comp hD_pt.fst').of_enc_eq fun x =>
      congrArg encUnary (Circuit.length_code_fst (D x)).symm).polyBounded_length.exists_le
  let s_cap : List Bool → ℕ := fun x => cW * (x.length + 1) ^ kW
  have hs_cap_pt : ComputableInPolyTime s_cap encBits encUnary := by dsimp only [s_cap]; fun_prop
  let N_q (n : ℕ) : ℕ := (6 + R.slack) * (n + 1) + 10
  let S_Q (n : ℕ) : ℕ := cD * (n + 1) ^ kD + 3 * (cW * (n + 1) ^ kW) + 17
  let S_raw (n : ℕ) : ℕ := cE * (N_q n + 124 * (S_Q n + 1) * (N_q n + S_Q n + 2) + 1) ^ kE + 2
  let S_one (n : ℕ) : ℕ := 4 * (S_raw n * wireSimBound (N_q n + S_raw n))
  let L_E (n : ℕ) : ℕ :=
    32 * (S_Q n * S_one n + 1) * (N_q n + S_Q n * S_one n + 1) * (S_Q n * S_one n + S_Q n + 1)
  let ℓ : List Bool → ℕ := fun x =>
    Boolean.certLength (R.variableBits x) (s_cap x) + (2 * L_E x.length + 1)
  have hℓ_pt : ComputableInPolyTime ℓ encBits encUnary := by
    open ComputableInPolyTime in
    have hNq : ComputableInPolyTime (fun x : List Bool => N_q x.length) encBits encUnary := by
      dsimp only [N_q]
      fun_prop
    have hSQ : ComputableInPolyTime (fun x : List Bool => S_Q x.length) encBits encUnary := by
      dsimp only [S_Q]
      fun_prop
    have hSraw : ComputableInPolyTime (fun x : List Bool => S_raw x.length) encBits encUnary :=
      unary_add' (unary_mul' (const cE) ((unary_pow kE).comp (unary_add' (unary_add' hNq
        (unary_mul' (unary_mul' (const 124) (unary_add' hSQ (const 1)))
          (unary_add' (unary_add' hNq hSQ) (const 2)))) (const 1)))) (const 2)
    have hSone : ComputableInPolyTime (fun x : List Bool => S_one x.length) encBits encUnary :=
      unary_mul' (const 4) (unary_mul' hSraw
        (computableInPolyTime_wireSimBound.comp (unary_add' hNq hSraw)))
    have hprod := unary_mul' hSQ hSone
    have hLE : ComputableInPolyTime (fun x : List Bool => L_E x.length) encBits encUnary :=
      unary_mul' (unary_mul' (unary_mul' (const 32) (unary_add' hprod (const 1)))
        (unary_add' (unary_add' hNq hprod) (const 1)))
        (unary_add' (unary_add' hprod hSQ) (const 1))
    have hcert : ComputableInPolyTime (fun x => Boolean.certLength (R.variableBits x) (s_cap x))
        encBits encUnary := by
      have _ := R.variableBits_polyTime
      dsimp only [Boolean.certLength]
      fun_prop
    exact unary_add' hcert (unary_add' (unary_mul' (const 2) hLE) (const 1))
  have hpad_pt := computableInPolyTime_padTc0VerifyCircuit d_ev D s_cap
    R.addressBits_polyTime R.variableBits_polyTime hs_cap_pt hD_pt
  obtain ⟨Tℓ, Sℓ, hTℓ_poly, -, hℓO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨TB, SB, hTB_poly, -, hBO⟩ := hpad_pt.exists_computableInO
  obtain ⟨cL, eL, hlen_out⟩ := hpad_pt.polyBounded_length.exists_le
  obtain ⟨cℓ, eℓ, hℓ_le⟩ := hℓ_pt.polyBounded_length.exists_le
  obtain ⟨cTℓ, eTℓ, hTℓ_le⟩ := hTℓ_poly.exists_le
  obtain ⟨cTB, eTB, hTB_le⟩ := hTB_poly.exists_le
  let cP : ℕ := 2 + cℓ + 2
  let eP : ℕ := eℓ + 1
  have hpair_len (x w : List Bool) (hw : w.length = ℓ x) :
      (encProd encBits encBits (x, w)).length + 1 ≤ cP * (x.length + 1) ^ eP := by
    have h1 : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 + w.length := by
      simp [encProd_apply, length_delimit]
    have hℓ0 : ℓ x ≤ cℓ * (x.length + 1) ^ eℓ := by simpa [encUnary_apply] using hℓ_le x
    have hℓn : ℓ x ≤ cℓ * (x.length + 1) ^ eP := hℓ0.trans
      (Nat.mul_le_mul_left cℓ (Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ eℓ)))
    have hpow2 : x.length + 1 ≤ (x.length + 1) ^ eP := by
      simpa [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (show 1 ≤ eP by omega)
    dsimp only [cP]
    rw [h1, hw]
    nlinarith
  let a_enc : ℕ := eL * eP + 1
  let n_enc : ℕ := max 1 (cL * cP ^ eL)
  have hlen_pad_pow (x w : List Bool) (hw : w.length = ℓ x) (hx : n_enc ≤ x.length) :
      (Unbounded.encExtCircuit 1 (padTc0VerifyCircuit d_ev D s_cap (x, w))).length ≤
        ((padTc0VerifyCircuit d_ev D s_cap (x, w)).fst + 1) ^ a_enc := by
    calc _ ≤ cL * ((encProd encBits encBits (x, w)).length + 1) ^ eL := hlen_out (x, w)
      _ ≤ cL * (cP * (x.length + 1) ^ eP) ^ eL :=
          Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (hpair_len x w hw) eL)
      _ = (cL * cP ^ eL) * (x.length + 1) ^ (eL * eP) := by
          rw [mul_pow, ← pow_mul, mul_assoc, mul_comm eP eL]
      _ ≤ (x.length + 1) * (x.length + 1) ^ (eL * eP) := Nat.mul_le_mul_right _ (by omega)
      _ = (x.length + 1) ^ a_enc := (pow_succ' _ _).symm
      _ ≤ ((padTc0VerifyCircuit d_ev D s_cap (x, w)).fst + 1) ^ a_enc :=
          Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left _ _) 1) a_enc
  obtain ⟨n_sat, decideSAT, T_sat, S_sat, hSATO, hSAT_spec, M_sat, hSAT_time⟩ :=
    hSAT (d_ev + 5) a_enc (k_t + 5)
  obtain ⟨N_ql, C_ql, hql⟩ := two_pow_div_quasilinear_le 5 R.slack k_t
  let N₀ : ℕ := max n_enc (max n_sat N_ql)
  have hshort_fin : ({x : List Bool | x ∈ H ∧ x.length < N₀}).Finite :=
    ((Set.finite_lt_nat N₀).biUnion fun m _ =>
      Set.finite_univ.image (fun v : Fin m → Bool => List.ofFn v)).subset fun x hx =>
      Set.mem_iUnion₂.2 ⟨x.length, hx.2, fun i => x[i.val], Set.mem_univ _,
        List.ext_getElem (by simp) fun _ _ _ => by simp⟩
  obtain ⟨decShort, hdecShort_pt, hdecShort_spec⟩ := hshort_fin.mem_P
  obtain ⟨Tsh, Ssh, hTsh_poly, -, hshO⟩ :=
    (hdecShort_pt.comp (ComputableInPolyTime.fst encBits encBits)).exists_computableInO
  obtain ⟨Tc, Sc, hTc_poly, -, hcO⟩ := (show ComputableInPolyTime
    (fun p : List Bool × List Bool => decide (p.1.length < N₀))
    (encProd encBits encBits) encBool by polytime).exists_computableInO
  obtain ⟨cTsh, eTsh, hTsh_le⟩ := hTsh_poly.exists_le
  obtain ⟨cTc, eTc, hTc_le⟩ := hTc_poly.exists_le
  let V : List Bool × List Bool → Bool := fun p =>
    if decide (p.1.length < N₀) then decShort p.1
    else !decideSAT (padTc0VerifyCircuit d_ev D s_cap p)
  have hVO := hcO.ite hshO (hSATO.comp hBO).not'
  let e_ov : ℕ := max 1 (max eTℓ (max (eTc * eP) (eTB * eP)))
  let C_ov : ℕ := 1 + cTℓ + cTc * cP ^ eTc + cTB * cP ^ eTB
  obtain ⟨N_ov, hNov⟩ := exists_poly_le_two_pow_div C_ov e_ov k_t
  let N_big : ℕ := max N₀ N_ov
  let B_len : ℕ := cP * (N_big + 1) ^ eP
  let B_fin : ℕ := N_big + cTℓ * (N_big + 1) ^ eTℓ + cTc * B_len ^ eTc +
    max (cTsh * B_len ^ eTsh)
      (cTB * B_len ^ eTB + M_sat * (2 ^ (N_big + 5 * Nat.log 2 (N_big + 2) + R.slack) + 1) + M_sat)
  let C_tot : ℕ := max (1 + M_sat * C_ql + 1) (B_fin + M_sat * C_ql + M_sat)
  have hmem_eq : H = {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧ V (x, w) = true} := by
    ext x
    by_cases hlt : x.length < N₀
    · simp only [Set.mem_ofPred_eq, V, decide_eq_true hlt, ↓reduceIte]
      exact ⟨fun hx => ⟨List.replicate (ℓ x) false, List.length_replicate,
        (hdecShort_spec x).1 ⟨hx, hlt⟩⟩, fun ⟨_, _, hdec⟩ => ((hdecShort_spec x).2 hdec).1⟩
    · have hge : N₀ ≤ x.length := Nat.le_of_not_lt hlt
      simp only [Set.mem_ofPred_eq, V, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
        Bool.not_eq_true']
      have hspec_w (w : List Bool) (hw : w.length = ℓ x) :
          decideSAT (padTc0VerifyCircuit d_ev D s_cap (x, w)) = false ↔
            tc0VerifyCircuit d_ev D s_cap (x, w) ∉
              SignatureCircuitSAT (Unbounded.extInterpretation majority) := by
        have hiff := hSAT_spec (padTc0VerifyCircuit d_ev D s_cap (x, w))
          ((le_max_left _ _).trans ((le_max_right _ _).trans (hge.trans (le_max_left _ _))))
          ((depth_padExtCircuit_le _ _).trans (depth_tc0VerifyCircuit_le d_ev D s_cap (x, w)))
          (hlen_pad_pow x w hw ((le_max_left _ _).trans hge))
        rw [Bool.eq_false_iff, ne_eq, hiff]
        exact not_congr (sat_padExtCircuit_iff (le_max_right x.length (R.addressBits x)) _)
      constructor
      · intro hx
        obtain ⟨W, hW_sz, hW_sat⟩ := hW_poly x hx
        let wW := Boolean.certificate (R.variableBits x) (s_cap x) W.code.1 (W.outputs 0).toNat
        have hwW_len : wW.length = Boolean.certLength (R.variableBits x) (s_cap x) :=
          Boolean.length_certificate_code W hW_sz
        set Q := SuccinctVerifier.certificateCircuit (D x) (s_cap x) wW with hQ_def
        have hQ_unsat : (⟨R.addressBits x, Q⟩ : Σ n, Circuit Boolean.signature n 1) ∉ CircuitSAT :=
          (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) wW).2
            ⟨W, by simpa using SuccinctVerifier.decodeCertificate_certificate_append W hW_sz [],
              (SuccinctVerifier.eval_toCNF_eq_true_iff (D x) _).2 <|
                (CookLevin.Quasilinear.forall_eval_decodeClause_iff R
                  (fun b => (D x).eval Boolean.interpretation b) (hD_eval x) _).2 hW_sat⟩
        have hQ_sz : Q.size ≤ S_Q x.length := by
          have := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) wW
          have : (D x).size ≤ cD * (x.length + 1) ^ kD := by
            simpa [encUnary_apply] using hDsize_le x
          rw [hQ_def]
          dsimp only [S_Q, s_cap] at *
          omega
        obtain ⟨E, hE_eval, hE_depth, hE_len⟩ := exists_wireEvaluator_and_codeLen hEval Q
        have hE_len_le : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ L_E x.length := by
          have hq_le : R.addressBits x ≤ N_q x.length := by
            have := Nat.log_le_self 2 (x.length + 2)
            have := R.addressBits_le x
            dsimp only [N_q]
            nlinarith
          refine hE_len.trans ?_
          dsimp only [L_E, S_one, S_raw, wireSimBound]
          gcongr
        let wE_core := delimit (Circuit.encCode Unbounded.encExtOp E.code)
        have hwE_core_le : wE_core.length ≤ 2 * L_E x.length + 1 := by
          enc_len [wE_core] at hE_len_le ⊢
        let pad := List.replicate (2 * L_E x.length + 1 - wE_core.length) false
        let w := wW ++ (wE_core ++ pad)
        have hw_len : w.length = ℓ x := by
          dsimp only [w, pad, ℓ]
          rw [List.length_append, List.length_append, List.length_replicate, hwW_len]
          omega
        refine ⟨w, hw_len, (hspec_w w hw_len).2 ?_⟩
        dsimp only [tc0VerifyCircuit, w]
        rw [← hwW_len, List.take_left, List.drop_left, ← hQ_def,
          decodeExtEvaluator_delimit_append E hE_depth pad]
        exact (not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority Q E).2
          ⟨hE_eval, hQ_unsat⟩
      · rintro ⟨w, hw_len, hsat_f⟩
        have hunsat := (hspec_w w hw_len).1 hsat_f
        simp only [tc0VerifyCircuit] at hunsat
        set wW := w.take (Boolean.certLength (R.variableBits x) (s_cap x))
        set Q := SuccinctVerifier.certificateCircuit (D x) (s_cap x) wW
        cases hdecE : decodeExtEvaluator d_ev (R.addressBits x) Q.size
            (w.drop (Boolean.certLength (R.variableBits x) (s_cap x))) with
        | none =>
          rw [hdecE] at hunsat
          exact False.elim (hunsat ⟨fun _ => false, by
            change (Unbounded.constCircuit (n := R.addressBits x) Unbounded.toExt true).eval
              _ _ 0 = true
            simp⟩)
        | some E =>
          rw [hdecE] at hunsat
          obtain ⟨W, -, hW_cnf⟩ := (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff
            (D x) (s_cap x) wW).1
            ((not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority Q E).1 hunsat).2
          exact (R.mem_iff x).2
            ((CookLevin.Quasilinear.satisfiable_toCNF_iff_formula R (hD_eval x)).1 ⟨_, hW_cnf⟩)
  rw [hmem_eq]
  simp only [encBits_apply] at hTℓ_le
  refine setOf_exists_mem_NTIME (C := C_tot) hℓO hVO fun x w hw => ?_
  have hpair_B := hpair_len x w hw
  have hTsat_of_ge (hge0 : N₀ ≤ x.length) :
      T_sat (padTc0VerifyCircuit d_ev D s_cap (x, w)) ≤
        M_sat * (2 ^ (padTc0VerifyCircuit d_ev D s_cap (x, w)).fst /
          ((padTc0VerifyCircuit d_ev D s_cap (x, w)).fst + 1) ^ (k_t + 5)) + M_sat :=
    hSAT_time _
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hge0.trans (le_max_left _ _))))
      ((depth_padExtCircuit_le _ _).trans (depth_tc0VerifyCircuit_le d_ev D s_cap (x, w)))
      (hlen_pad_pow x w hw ((le_max_left _ _).trans hge0))
  by_cases hltB : x.length < N_big
  · have hpair_fin : (encProd encBits encBits (x, w)).length + 1 ≤ B_len :=
      hpair_B.trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by omega) eP))
    have h1 : Tℓ x ≤ cTℓ * (N_big + 1) ^ eTℓ :=
      (hTℓ_le x).trans (Nat.mul_le_mul_left cTℓ (Nat.pow_le_pow_left (by omega) eTℓ))
    have h2 : Tc (x, w) ≤ cTc * B_len ^ eTc :=
      (hTc_le (x, w)).trans (Nat.mul_le_mul_left cTc (Nat.pow_le_pow_left hpair_fin eTc))
    by_cases hlt0 : x.length < N₀
    · simp only [encBits_apply, decide_eq_true hlt0, ↓reduceIte]
      have h3 : Tsh (x, w) ≤ cTsh * B_len ^ eTsh :=
        (hTsh_le (x, w)).trans (Nat.mul_le_mul_left cTsh (Nat.pow_le_pow_left hpair_fin eTsh))
      exact (show x.length + Tℓ x + (Tc (x, w) + Tsh (x, w)) ≤ C_tot by
        dsimp only [C_tot, B_fin]; omega).trans (Nat.le_add_left _ _)
    · simp only [encBits_apply, decide_eq_false hlt0, Bool.false_eq_true, ↓reduceIte]
      have h3 : TB (x, w) ≤ cTB * B_len ^ eTB :=
        (hTB_le (x, w)).trans (Nat.mul_le_mul_left cTB (Nat.pow_le_pow_left hpair_fin eTB))
      have hm_le : (padTc0VerifyCircuit d_ev D s_cap (x, w)).fst ≤
          N_big + 5 * Nat.log 2 (N_big + 2) + R.slack := by
        have := Nat.log_mono_right (b := 2) (show x.length + 2 ≤ N_big + 2 by omega)
        exact max_le (by dsimp only; omega) ((R.addressBits_le x).trans (by omega))
      have h4 := (hTsat_of_ge (Nat.le_of_not_lt hlt0)).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left M_sat ((Nat.div_le_self _ _).trans
          ((Nat.pow_le_pow_right (by norm_num) hm_le).trans (Nat.le_add_right _ 1)))) M_sat)
      exact (show x.length + Tℓ x + (Tc (x, w) + (TB (x, w) +
          T_sat (padTc0VerifyCircuit d_ev D s_cap (x, w)))) ≤ C_tot by
        dsimp only [C_tot, B_fin]; omega).trans (Nat.le_add_left _ _)
  · have hgeB : N_big ≤ x.length := Nat.le_of_not_lt hltB
    have hge0 : N₀ ≤ x.length := (le_max_left _ _).trans hgeB
    simp only [encBits_apply, decide_eq_false (Nat.not_lt.mpr hge0), Bool.false_eq_true, ↓reduceIte]
    have hpos : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hpoly_pair {T' : List Bool × List Bool → ℕ} {cT eT : ℕ}
        (hT : ∀ p, T' p ≤ cT * ((encProd encBits encBits p).length + 1) ^ eT)
        (he : eT * eP ≤ e_ov) : T' (x, w) ≤ (cT * cP ^ eT) * (x.length + 1) ^ e_ov := by
      calc T' (x, w) ≤ cT * (cP * (x.length + 1) ^ eP) ^ eT :=
            (hT (x, w)).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hpair_B eT))
        _ = (cT * cP ^ eT) * (x.length + 1) ^ (eT * eP) := by
            rw [mul_pow, ← pow_mul, mul_assoc, mul_comm eP eT]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos he)
    have h0 : x.length ≤ 1 * (x.length + 1) ^ e_ov :=
      (Nat.le_succ _).trans (by
        simpa [pow_one] using Nat.pow_le_pow_right hpos (le_max_left 1 _))
    have h1 : Tℓ x ≤ cTℓ * (x.length + 1) ^ e_ov :=
      (hTℓ_le x).trans (Nat.mul_le_mul_left cTℓ (Nat.pow_le_pow_right hpos
        ((le_max_left _ _).trans (le_max_right 1 _))))
    have h2 := hpoly_pair hTc_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
    have h3 := hpoly_pair hTB_le
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
    have hov : x.length + Tℓ x + (Tc (x, w) + TB (x, w)) ≤ 2 ^ x.length / (x.length + 1) ^ k_t :=
      (show x.length + Tℓ x + (Tc (x, w) + TB (x, w)) ≤ C_ov * (x.length + 1) ^ e_ov by
        dsimp only [C_ov]; nlinarith).trans (hNov x.length ((le_max_right _ _).trans hgeB))
    have hTsat_x : T_sat (padTc0VerifyCircuit d_ev D s_cap (x, w)) ≤
        (M_sat * C_ql) * (2 ^ x.length / (x.length + 1) ^ k_t) + (M_sat * C_ql + M_sat) := by
      have hm_x : (padTc0VerifyCircuit d_ev D s_cap (x, w)).fst ≤
          x.length + 5 * Nat.log 2 (x.length + 2) + R.slack :=
        max_le (by dsimp only; omega) (R.addressBits_le x)
      have hql_x := hql x.length ((le_max_right _ _).trans ((le_max_right _ _).trans hge0)) _ hm_x
      calc _ ≤ M_sat * (C_ql * (2 ^ x.length / (x.length + 1) ^ k_t) + C_ql) + M_sat :=
            (hTsat_of_ge hge0).trans (Nat.add_le_add_right (Nat.mul_le_mul_left M_sat hql_x) M_sat)
        _ = _ := by ring
    have hC1 : 1 + M_sat * C_ql ≤ C_tot := by dsimp only [C_tot]; omega
    have hC2 : M_sat * C_ql + M_sat ≤ C_tot := by dsimp only [C_tot]; omega
    calc x.length + Tℓ x +
          (Tc (x, w) + (TB (x, w) + T_sat (padTc0VerifyCircuit d_ev D s_cap (x, w))))
        = (x.length + Tℓ x + (Tc (x, w) + TB (x, w))) +
            T_sat (padTc0VerifyCircuit d_ev D s_cap (x, w)) := by ac_rfl
      _ ≤ (1 + M_sat * C_ql) * (2 ^ x.length / (x.length + 1) ^ k_t) + (M_sat * C_ql + M_sat) := by
          linarith
      _ ≤ C_tot * (2 ^ x.length / (x.length + 1) ^ k_t) + C_tot :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hC1) hC2

private theorem exists_mem_NEXP_notMem_TC0_of_extMajSAT
    (hSAT : HasSuperpolyExtMajSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 := by
  by_contra h
  push Not at h
  have hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => NC_subset_PPoly 1 (TC0_subset_NC_one (h L hL))
  have hEval_tc0 : circuitEvalLanguage ∈ TC0 :=
    h circuitEvalLanguage (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P))
  obtain ⟨k_t, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_in, hH_out⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_in
  obtain ⟨cW, hW⟩ := EasyWitness.succinctWitness_of_NEXP_subset_PPoly hPPoly R
  exact hH_out (mem_NTIME_two_pow_div_pow_of_polyWitness hSAT k_t hEval_tc0 R hW)

private theorem exists_mem_ENP_notMem_TC0_of_extMajSAT
    (hSAT : HasSuperpolyExtMajSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ TC0 := by
  classical
  by_contra h
  push Not at h
  have hEval_tc0 : circuitEvalLanguage ∈ TC0 :=
    h circuitEvalLanguage (NP_subset_ENP (P_subset_NP circuitEvalLanguage_mem_P))
  obtain ⟨k_t, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_in, hH_out⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_in
  have hW_PPoly : R.witnessLanguage ∈ PPoly :=
    NC_subset_PPoly 1 (TC0_subset_NC_one (h R.witnessLanguage R.witnessLanguage_mem_ENP))
  obtain ⟨C, p, hp, hC⟩ := mem_PPoly_iff_exists_circuits.1 hW_PPoly
  obtain ⟨cp, kp, hp_le⟩ := polynomiallyBounded_iff_le.1 hp
  let M_len : ℕ := 8 + R.slack + 12
  refine hH_out (mem_NTIME_two_pow_div_pow_of_polyWitness hSAT k_t hEval_tc0 R
    (cW := 2 + cp * M_len ^ kp) (kW := kp) fun x hx => ?_)
  let W : Circuit Boolean.signature (R.variableBits x) 1 :=
    Boolean.prefixCircuit (delimit x) (C ((delimit x).length + R.variableBits x))
  have hlen_sum : (delimit x).length + R.variableBits x + 1 ≤ M_len * (x.length + 1) := by
    have hlog : Nat.log 2 (x.length + 2) ≤ x.length + 2 := Nat.log_le_self 2 _
    have h1 := R.variableBits_le x
    rw [length_delimit]
    dsimp only [M_len]
    nlinarith
  have hW_sz : W.size ≤ (2 + cp * M_len ^ kp) * (x.length + 1) ^ kp := by
    have hpos : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc W.size = 2 + (C ((delimit x).length + R.variableBits x)).size :=
          Boolean.size_prefixCircuit _ _
      _ ≤ 2 + p ((delimit x).length + R.variableBits x) :=
          Nat.add_le_add_left (hC _).1 2
      _ ≤ 2 + cp * ((delimit x).length + R.variableBits x + 1) ^ kp :=
          Nat.add_le_add_left (hp_le _) 2
      _ ≤ 2 + cp * (M_len * (x.length + 1)) ^ kp :=
          Nat.add_le_add_left (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left hlen_sum kp)) 2
      _ = 2 + (cp * M_len ^ kp) * (x.length + 1) ^ kp := by rw [mul_pow, mul_assoc]
      _ ≤ (2 + cp * M_len ^ kp) * (x.length + 1) ^ kp := by
          rw [add_mul]; nlinarith
  refine ⟨W, hW_sz, ?_⟩
  have hsat_f : R.formula x ∈ SAT := (R.mem_iff x).1 hx
  have hwb := SAT.eval_witnessBit hsat_f
  rw [← hwb]
  refine CNF.eval_congr fun v hv => ?_
  obtain ⟨c, hc, s, hvs⟩ := CNF.mem_vars.1 hv
  rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  have hlt : v < 2 ^ R.variableBits x := R.clause_lt x i _ hvs
  set bv : BitString (R.variableBits x) :=
    BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)
  have hbv_ofFn : List.ofFn bv = Cslib.BitString.binaryWord (R.variableBits x) v :=
    BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt)
  have hW_ev : W.eval Boolean.interpretation bv 0 =
      decide (delimit x ++ List.ofFn bv ∈ R.witnessLanguage) := by
    dsimp only [W]
    rw [Boolean.eval_prefixCircuit, congrFun ((hC _).2 _) 0]
    simp only [single_apply, Language.slice]
    have happ : List.ofFn (Fin.append (fun i : Fin (delimit x).length => (delimit x)[i.val]) bv) =
        delimit x ++ List.ofFn bv := by
      rw [List.ofFn_fin_append, List.ofFn_getElem]
    rw [happ]
  rw [Bool.eq_iff_iff, hW_ev, decide_eq_true_eq,
    R.delimit_append_mem_witnessLanguage_iff x bv, hbv_ofFn,
    Cslib.BitString.binaryValue_binaryWord]


private theorem hasSuperpolyExtMajSAT_of_intThr
    (hSAT : HasSuperpolyConstDepthIntThrSATDecider) :
    HasSuperpolyExtMajSAT := by
  intro d
  exact lift_superpoly_savings_via_polytime
    (encG := encBool) (sizeA := Sigma.fst) (sizeB := Sigma.fst)
    (P := fun c : Σ n, Circuit Unbounded.extSignature n 1 => c.snd.depth ≤ d)
    (Q := fun b : Σ n, Circuit IntThreshold.signature n 1 => b.snd.depth ≤ d)
    (SpecA := fun c res =>
      res = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))
    (SpecB := fun b res => res = true ↔ b ∈ SignatureCircuitSAT IntThreshold.interpretation)
    computableInPolyTime_extToIntThresholdSigma (fun _ => rfl)
    (fun c hd => by simpa only [depth_extToIntThresholdSigma] using hd)
    (fun c res _ hiff => by
      rw [hiff]
      simp only [mem_SignatureCircuitSAT, eval_extToIntThresholdSigma]
      rfl)
    (hSAT d)

/-- Superpolynomial-savings constant-depth `IntThreshold`-SAT implies `NEXP ⊄ TC⁰`, combining
`extToIntThresholdSigma` with wire-bounded `TC⁰` simulation, the easy-witness lemma, and Williams's
wire-evaluator reduction ([Williams2014], Section 3 & Section 5). -/
theorem exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT
    (hSAT : HasSuperpolyConstDepthIntThrSATDecider) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 :=
  exists_mem_NEXP_notMem_TC0_of_extMajSAT (hasSuperpolyExtMajSAT_of_intThr hSAT)

/-- Superpolynomial-savings constant-depth `IntThreshold`-SAT implies `E^NP ⊄ TC⁰`, combining
`extToIntThresholdSigma` with wire-bounded `TC⁰` simulation, succinct `E^NP` witness circuits, and
Williams's wire-evaluator reduction ([Williams2014], Section 3 & Section 5). -/
theorem exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT
    (hSAT : HasSuperpolyConstDepthIntThrSATDecider) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ TC0 :=
  exists_mem_ENP_notMem_TC0_of_extMajSAT (hasSuperpolyExtMajSAT_of_intThr hSAT)

end TC0SATBridge

/-! ### 6. Inline boundary and non-vacuity witnesses -/

section NonVacuityAndBoundaryWitnesses

-- Boundary checks for `compileIntThrDepth` (`k = 0`, `B = 0`, exact tie `sum = bias` vs
-- `sum > bias`, and 4-bit exponential-weight binary comparison) and `encThresholdOp` /
-- `encIntThresholdOp` distinctness.
private example :
    let nullTrue : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, -1⟩ Fin.elim0⟩
    let nullFalse : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, 0⟩ Fin.elim0⟩
    let zeroWt : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 0, 0⟩ id⟩
    let tieOp : IntThreshold.Op := ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩
    let tieCirc : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature) tieOp id⟩
    let cmp4Op : IntThreshold.Op :=
      ⟨8, fun i => if i.val < 4 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ (i.val - 4)), 0⟩
    let cmp4Circ : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨8, Circuit.oneGate (σ := IntThreshold.signature) cmp4Op id⟩
    (compileIntThrDepth 1 nullTrue).snd.eval Threshold.interpretation Fin.elim0 0 = true ∧
    (compileIntThrDepth 1 nullFalse).snd.eval Threshold.interpretation Fin.elim0 0 = false ∧
    (compileIntThrDepth 1 zeroWt).snd.eval Threshold.interpretation (fun _ => true) 0 = false ∧
    (compileIntThrDepth 1 tieCirc).snd.eval Threshold.interpretation (fun _ => true) 0 = false ∧
    (compileIntThrDepth 1 tieCirc).snd.eval Threshold.interpretation (fun i => i.val = 0) 0 =
      true ∧
    (compileIntThrDepth 1 cmp4Circ).snd.eval Threshold.interpretation
        (fun i => i.val = 3 || (4 ≤ i.val && i.val < 7)) 0 = true ∧
    (compileIntThrDepth 1 cmp4Circ).snd.eval Threshold.interpretation
        (fun i => i.val < 3 || i.val = 7) 0 = false ∧
    encThresholdOp .not ≠ encThresholdOp (.threshold 0 0) ∧
    encIntThresholdOp ⟨0, Fin.elim0, -1⟩ ≠ encIntThresholdOp ⟨0, Fin.elim0, 0⟩ := by
  dsimp only
  have h1 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, -1⟩ Fin.elim0⟩
    (by decide)) Fin.elim0) 0
  have h2 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, 0⟩ Fin.elim0⟩
    (by decide)) Fin.elim0) 0
  have h3 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨2, Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 0, 0⟩ id⟩
    (by decide)) (fun _ => true)) 0
  have h4 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩
    (by decide)) (fun _ => true)) 0
  have h5 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩
    (by decide)) (fun i => i.val = 0)) 0
  have h6 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨8, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨8, fun i => if i.val < 4 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ (i.val - 4)), 0⟩ id⟩
    (by decide)) (fun i => i.val = 3 || (4 ≤ i.val && i.val < 7))) 0
  have h7 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨8, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨8, fun i => if i.val < 4 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ (i.val - 4)), 0⟩ id⟩
    (by decide)) (fun i => i.val < 3 || i.val = 7)) 0
  refine ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide, by rw [h4]; decide,
    by rw [h5]; decide, by rw [h6]; decide, by rw [h7]; decide, ?_, ?_⟩
  · intro heq
    have := encThresholdOp.injective heq
    cases this
  · intro heq
    have := congrArg IntThreshold.Op.bias (encIntThresholdOp.injective heq)
    dsimp only at this
    omega

-- Depth-2 `THR ∘ THR` with negative weights at layer 2 compiled to `MAJ^3` (both `true` and
-- `false` inputs, plus depth, size, and wire bounds) and tight `signed_perturbation_threshold_iff`
-- boundary check at `t = 2 * W * E + 1 = 9`.
private example :
    let g0 : Circuit IntThreshold.signature 2 1 :=
      Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id
    let g1 : Circuit IntThreshold.signature 2 1 :=
      Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 2, 2⟩ id
    let top : Circuit IntThreshold.signature 2 1 :=
      Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 2 else -3, 1⟩ id
    let negL2 : Σ n, Circuit IntThreshold.signature n 1 := ⟨2, top.comp (g0.append g1)⟩
    (compileIntThrDepthMajority 2 negL2).snd.eval
      (Unbounded.extInterpretation majority) (fun i => i.val = 0) 0 = true ∧
    (compileIntThrDepthMajority 2 negL2).snd.eval
      (Unbounded.extInterpretation majority) (fun _ => true) 0 = false ∧
    (compileIntThrDepthMajority 2 negL2).snd.depthWith extMajorityCost ≤ 3 ∧
    (compileIntThrDepth 2 negL2).snd.depthWith Threshold.thresholdCost ≤ 3 ∧
    (compileIntThrDepth 2 negL2).snd.depth ≤ 4 ∧
    (((9 : ℤ) * 2 - (2 : ℤ) * 2 ≤
        ∑ i : Fin 2, (if i.val = 0 then (2 : ℤ) else -3) * (if i.val = 0 then (11 : ℤ) else 0)) ↔
      (2 ≤ ∑ i : Fin 2,
        (if i.val = 0 then (2 : ℤ) else -3) * ((decide (i.val = 0)).toNat : ℤ))) := by
  dsimp only
  set g0 : Circuit IntThreshold.signature 2 1 :=
    Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id
  set g1 : Circuit IntThreshold.signature 2 1 :=
    Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 2, 2⟩ id
  set top : Circuit IntThreshold.signature 2 1 :=
    Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun i => if i.val = 0 then 2 else -3, 1⟩ id
  set negL2 : Σ n, Circuit IntThreshold.signature n 1 := ⟨2, top.comp (g0.append g1)⟩
  have hdep : negL2.snd.depth ≤ 2 := by
    dsimp only [negL2]
    have h1 := Circuit.depth_comp_le top (g0.append g1)
    have h2 := Circuit.depth_append_le g0 g1
    have hd0 : top.depth = 1 := Circuit.depth_oneGate _ _
    have hd1 : g0.depth = 1 := Circuit.depth_oneGate _ _
    have hd2 : g1.depth = 1 := Circuit.depth_oneGate _ _
    omega
  have he1 := congrFun (congrFun (eval_compileIntThrDepthMajority (d := 2) negL2 hdep)
    (fun i => i.val = 0)) 0
  have he2 := congrFun (congrFun (eval_compileIntThrDepthMajority (d := 2) negL2 hdep)
    (fun _ => true)) 0
  refine ⟨by rw [he1]; decide, by rw [he2]; decide,
    majorityDepth_compileIntThrDepthMajority_le 2 negL2,
    thresholdDepth_compileIntThrDepth_le 2 negL2,
    depth_compileIntThrDepth_le 2 negL2, ?_⟩
  exact signed_perturbation_threshold_iff (k := 2) (t := 9) (W := 2) (E := 2)
    (α := fun i => if i.val = 0 then 2 else -3) (θ := 2)
    (y := fun i => decide (i.val = 0)) (z := fun i => if i.val = 0 then 11 else 0)
    (perturbed := fun i => decide (i.val = 0)) (by decide) (by decide)
    (fun i => by fin_cases i <;> decide)

-- Non-vacuity witness for all three new admitted uniform circuit classes (`PUniformIntThrDepth`,
-- `PUniformMajDepth`, `PUniformExtMajDepth`): the input-reading language `OR_n = {w | true ∈ w}`
-- (containing `[false, true]` and excluding `[]`) lies in `PUniformIntThrDepth 1`, hence in
-- `PUniformMajDepth 2` and `PUniformExtMajDepth 2`.
private example :
    let nonEmptyOr : Language Bool := {w | true ∈ w}
    [false, true] ∈ nonEmptyOr ∧ [] ∉ nonEmptyOr ∧
    nonEmptyOr ∈ PUniformIntThrDepth 1 ∧
    nonEmptyOr ∈ PUniformMajDepth 2 ∧
    nonEmptyOr ∈ PUniformExtMajDepth 2 := by
  dsimp only
  let nonEmptyOr : Language Bool := {w | true ∈ w}
  let orExt (n : ℕ) : Circuit Unbounded.extSignature n 1 :=
    Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or n)) id
  have hcode_or (n : ℕ) : (orExt n).code = ([(.ac (.or n), List.range n)], [n]) := by
    apply Prod.ext
    · change Program.code (σ := Unbounded.extSignature)
        (Program.empty.gate ⟨Unbounded.ExtOp.ac (.or n), fun a => Wire.input a⟩) = _
      rw [Program.code_gate, Program.code_empty, List.nil_append]
      congr 1
      unfold Line.code
      refine Prod.ext rfl ?_
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [Wire.toNat_input]
    · change List.ofFn (fun _ : Fin 1 => (Wire.gate (0 : Fin 1) : Wire n 1).toNat) = [n]
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [Wire.toNat]
  have hcpt_or : ComputableInPolyTime
      (fun n : ℕ => (⟨n, orExt n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) := by
    open ComputableInPolyTime in
    have hrange : ComputableInPolyTime List.range encUnary (encList encNat) :=
      ((map unary_to_binary).comp range).of_enc_eq fun n => by simp
    have hgate : ComputableInPolyTime (fun n : ℕ => (Unbounded.ExtOp.ac (.or n), List.range n))
        encUnary (Circuit.encGate Unbounded.encExtOp) :=
      Unbounded.computableInPolyTime_extOr.prod hrange
    have hcode : ComputableInPolyTime
        (fun n : ℕ => (n, ([((Unbounded.ExtOp.ac (.or n)), List.range n)], [n])))
        encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) :=
      id'.prod ((cons' hgate (const [])).prod (cons' unary_to_binary (const [])))
    exact hcode.of_enc_eq fun n => by
      rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, hcode_or]
  have hmem : nonEmptyOr ∈ PUniformIntThrDepth 1 := by
    refine ⟨fun n => extToIntThresholdCircuit (orExt n),
      computableInPolyTime_extToIntThresholdSigma.comp hcpt_or, fun n => ⟨fun x => ?_, ?_⟩⟩
    · funext o
      rw [Subsingleton.elim o 0,
        congrFun (congrFun (eval_extToIntThresholdCircuit (orExt n)) x) 0]
      dsimp only [orExt]
      rw [Circuit.eval_oneGate]
      change decide (∃ i : Fin n, x i = true) = single (nonEmptyOr.slice n) x 0
      rw [single_apply, Bool.eq_iff_iff, decide_eq_true_eq, Language.slice_eq_true_iff]
      change (∃ i : Fin n, x i = true) ↔ true ∈ List.ofFn x
      rw [List.mem_ofFn]
    · rw [depth_extToIntThresholdCircuit]
      simp [orExt]
  exact ⟨by change true ∈ [false, true]; decide, by change ¬ (true ∈ ([] : List Bool)); decide,
    hmem, PUniformIntThrDepth_subset_PUniformMajDepth_succ 1 hmem,
    PUniformIntThrDepth_subset_PUniformExtMajDepth_succ 1 hmem⟩

private theorem polyTime_le_superpoly_div {σ : Signature} {encIn : (Σ n, Circuit σ n 1) ↪ List Bool}
    {T : (Σ n, Circuit σ n 1) → ℕ} (hT_poly : PolyBounded (fun c => (encIn c).length) T) (a k : ℕ) :
    ∃ n₀, ∀ c : Σ n, Circuit σ n 1, n₀ ≤ c.fst → (encIn c).length ≤ (c.fst + 1) ^ a →
      T c ≤ 1 * (2 ^ c.fst / (c.fst + 1) ^ k) + 1 := by
  obtain ⟨cT, eT, hTc⟩ := hT_poly.exists_le
  obtain ⟨N, hN⟩ := exists_poly_le_two_pow_div cT (eT * (a + 1)) k
  refine ⟨max 1 N, fun c hn hlen => ?_⟩
  have hL1 : (encIn c).length + 1 ≤ (c.fst + 1) ^ (a + 1) := by
    have hpos : 1 ≤ (c.fst + 1) ^ a := Nat.one_le_pow a _ (Nat.succ_pos c.fst)
    calc (encIn c).length + 1 ≤ 2 * (c.fst + 1) ^ a := by omega
      _ ≤ (c.fst + 1) * (c.fst + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (c.fst + 1) ^ (a + 1) := (pow_succ' _ _).symm
  have hstep : T c ≤ cT * (c.fst + 1) ^ (eT * (a + 1)) :=
    (hTc c).trans <| (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hL1 eT)).trans_eq
      (by rw [← pow_mul, mul_comm (a + 1) eT])
  rw [one_mul]
  exact (hstep.trans (hN c.fst (le_trans (le_max_right 1 N) hn))).trans (Nat.le_succ _)

-- Non-vacuity witnesses for `circuitAcceptProb` (strictly interior value `1 / 4`),
-- `HasMajDepthCAPP 2 (fun _ => 1 / 2)` and `HasIntThrDepthCAPP 1 (fun _ => 1 / 2)` (with strictly
-- non-trivial error bound `ε = 1 / 2 < 1`), and `HasSuperpolyIntThrDepthSATDecider 0`.
private example :
    circuitAcceptProb IntThreshold.interpretation
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩ = 1 / 4 ∧
    HasMajDepthCAPP 2 (fun _ => 1 / 2) ∧
    HasIntThrDepthCAPP 1 (fun _ => 1 / 2) ∧
    HasSuperpolyIntThrDepthSATDecider 0 := by
  have hprob : circuitAcceptProb IntThreshold.interpretation
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩ = 1 / 4 := by
    unfold circuitAcceptProb
    rw [show (Finset.univ.filter fun x : BitString 2 =>
        (Circuit.oneGate (σ := IntThreshold.signature)
          ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id).eval
          IntThreshold.interpretation x 0 = true).card = 1 by decide]
    norm_num
  have hcapp2 : HasMajDepthCAPP 2 (fun _ => 1 / 2) := fun a k => by
    obtain ⟨T, S, hT_poly, -, hO⟩ := (ComputableInPolyTime.const
      (encIn := Unbounded.encExtCircuit 1) (encOut := encRat) (1 / 2 : ℚ)).exists_computableInO
    obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
    refine ⟨n₀, fun _ => (1 / 2 : ℚ), T, S, hO, fun c _ _ _ _ => ?_, 1,
      fun c hn _ _ hlen => hdom c hn hlen⟩
    have h0 : 0 ≤ circuitAcceptProb (Unbounded.extInterpretation majority) c := by
      unfold circuitAcceptProb; positivity
    have h1 : circuitAcceptProb (Unbounded.extInterpretation majority) c ≤ 1 := by
      unfold circuitAcceptProb
      exact (div_le_one (by positivity)).mpr
        (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsat0 : HasSuperpolyIntThrDepthSATDecider 0 := fun a k => by
    obtain ⟨T, S, hT_poly, -, hO⟩ := (ComputableInPolyTime.const
      (encIn := encIntThresholdCircuit 1) (encOut := encBool) true).exists_computableInO
    obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
    refine ⟨n₀, fun _ => true, T, S, hO, fun ⟨n, C⟩ _ hdep _ => ?_, 1,
      fun c hn _ hlen => hdom c hn hlen⟩
    simp only [true_iff, mem_SignatureCircuitSAT]
    cases hout : C.outputs 0 with
    | input i =>
      refine ⟨fun _ => true, ?_⟩
      change Wire.elim (fun _ => true)
        (C.program.eval IntThreshold.interpretation _) (C.outputs 0) = true
      rw [hout]
      rfl
    | gate g =>
      have hpos : ∀ {m : ℕ} (p : Program IntThreshold.signature n m) (j : Fin m),
          0 < p.wireDepthsWith 1 (.gate j) := by
        intro m p
        induction p with
        | empty => intro j; exact Fin.elim0 j
        | gate p line ih =>
          refine Fin.lastCases ?_ fun k =>
            Program.wireDepthsWith_gate_castSucc 1 p line (.gate k) ▸ ih k
          rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (line.cost_le_depthWith 1 _)
      have hle := (C.wireDepthsWith_outputs_le_depthWith 1 0).trans_eq C.depthWith_one
      have := hpos C.program g
      dsimp only at hdep
      rw [hout] at hle
      omega
  exact ⟨hprob, hcapp2, exists_intThrDepthCAPP_of_majDepthSuccCAPP 1 (fun _ => 1 / 2) hcapp2, hsat0⟩

/-- Single step of the zero-`extMajorityCost` evaluator (negates on `.not`, emits `1` on `and 0`
and `0` on `or 0`). -/
private def zeroMajStep (p : List Bool × (Unbounded.ExtOp × List ℕ)) : List Bool :=
  let opNum := p.2.1.toNat
  p.1 ++ [if opNum = 0 then !(p.1.getD (p.2.2.getD 0 0) false) else decide (opNum = 1)]

private theorem zeroMaj_prog_spec {n g : ℕ} (p : Program Unbounded.extSignature n g)
    (w : Wire n g) (hw0 : p.wireDepthsWith extMajorityCost w = 0) :
    ((∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = false) ∨
     (∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = true) ∨
     (∃ i : Fin n, ∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = x i) ∨
     (∃ i : Fin n, ∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = !x i)) ∧
    ∀ b : Bool,
      (p.code.foldl (fun acc row => zeroMajStep (acc, row)) (List.replicate n b)).getD w.toNat
        false = Wire.elim (fun _ => b) (p.eval (Unbounded.extInterpretation majority) fun _ => b)
        w := by
  have hlen : ∀ (gs : List (Unbounded.ExtOp × List ℕ)) (init : List Bool),
      (gs.foldl (fun acc row => zeroMajStep (acc, row)) init).length = init.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro init; simp
    | cons row rest ih =>
      intro init
      rw [List.foldl_cons, ih, zeroMajStep, List.length_append, List.length_cons, List.length_nil]
      simp only [List.length_cons]
      omega
  induction p with
  | empty =>
    cases w with
    | input i =>
      exact ⟨Or.inr (Or.inr (Or.inl ⟨i, fun _ => rfl⟩)), fun b => by
        simp [Program.code_empty, Wire.toNat_input, List.getD_eq_getElem?_getD, i.isLt]⟩
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    rename_i m_g
    have htr_app (b : Bool) : (p.gate line).code.foldl (fun acc row => zeroMajStep (acc, row))
        (List.replicate n b) =
        zeroMajStep (p.code.foldl (fun acc row => zeroMajStep (acc, row)) (List.replicate n b),
          line.code) := by
      simp [Program.code_gate, List.foldl_append]
    have hlen_p (b : Bool) : (p.code.foldl (fun acc row => zeroMajStep (acc, row))
        (List.replicate n b)).length = n + m_g := by
      rw [hlen, List.length_replicate, Program.length_code]
    cases w with
    | input i =>
      have hprev := ih (.input i) (by simp [Program.wireDepthsWith])
      refine ⟨hprev.1, fun b => ?_⟩
      rw [htr_app, zeroMajStep, List.getD_append _ _ _ _ (by rw [hlen_p, Wire.toNat_input]; omega)]
      exact hprev.2 b
    | gate j =>
      revert hw0
      refine Fin.lastCases (fun hw0 => ?_) (fun k hw0 => ?_) j
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last] at hw0
        have hcost0 :=
          Nat.eq_zero_of_le_zero ((line.cost_le_depthWith extMajorityCost _).trans hw0.le)
        have harg0 (a : Fin (Unbounded.extSignature.Arity line.op)) :
            p.wireDepthsWith extMajorityCost (line.wires a) = 0 :=
          Nat.eq_zero_of_le_zero (by
            have := line.wireDepth_add_le_depthWith extMajorityCost
              (p.wireDepthsWith extMajorityCost) a
            omega)
        have hlast (b : Bool) : ((p.gate line).code.foldl (fun acc row => zeroMajStep (acc, row))
            (List.replicate n b)).getD (Wire.gate (Fin.last m_g) : Wire n (m_g + 1)).toNat false =
            if line.op.toNat = 0 then
              !((p.code.foldl (fun acc row => zeroMajStep (acc, row))
                (List.replicate n b)).getD (line.code.2.getD 0 0) false)
            else decide (line.op.toNat = 1) := by
          rw [htr_app, zeroMajStep, Wire.toNat_gate, Fin.val_last,
            List.getD_append_right _ _ _ _ (by rw [hlen_p]), hlen_p, Nat.sub_self,
            List.getD_cons_zero]
          rfl
        rcases line with ⟨(_ | k | k) | k, wires⟩
        · obtain ⟨hclass, htr⟩ := ih (wires 0) (harg0 0)
          refine ⟨?_, fun b => ?_⟩
          · rcases hclass with h | h | ⟨i, h⟩ | ⟨i, h⟩
            · exact Or.inr (Or.inl fun x => by simp [Program.eval_gate_last, Line.eval, h x])
            · exact Or.inl fun x => by simp [Program.eval_gate_last, Line.eval, h x]
            · exact Or.inr (Or.inr (Or.inr ⟨i, fun x => by
                simp [Program.eval_gate_last, Line.eval, h x]⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨i, fun x => by
                simp [Program.eval_gate_last, Line.eval, h x]⟩))
          · rw [hlast b]
            have ha0 : (Line.code (σ := Unbounded.extSignature) ⟨.ac .not, wires⟩).2.getD 0 0 =
                (wires 0).toNat := by simp [Line.code, List.getD_eq_getElem?_getD]
            simp only [Unbounded.ExtOp.toNat, ↓reduceIte, ha0, htr b]
            simp [Program.eval_gate_last, Line.eval]
        · cases k with
          | zero =>
            refine ⟨Or.inr (Or.inl fun _ => by simp [Program.eval_gate_last, Line.eval]),
              fun b => by
                rw [hlast b]
                simp [Program.eval_gate_last, Line.eval, Unbounded.ExtOp.toNat]⟩
          | succ _ => simp [extMajorityCost] at hcost0
        · cases k with
          | zero =>
            refine ⟨Or.inl fun _ => by simp [Program.eval_gate_last, Line.eval],
              fun b => by
                rw [hlast b]
                simp [Program.eval_gate_last, Line.eval, Unbounded.ExtOp.toNat]⟩
          | succ _ => simp [extMajorityCost] at hcost0
        · simp [extMajorityCost] at hcost0
      · have hprev := ih (.gate k) (by simpa [Program.wireDepthsWith, Program.depthsWith] using hw0)
        refine ⟨by simpa [Program.eval_gate_castSucc] using hprev.1, fun b => ?_⟩
        rw [htr_app, zeroMajStep, List.getD_append _ _ _ _
          (by rw [hlen_p, Wire.toNat_gate, Fin.val_castSucc]; omega)]
        simpa [Program.eval_gate_castSucc, Wire.toNat_gate] using hprev.2 b

-- Non-vacuity witness for `HasSuperpolyMajDepthSATDecider 0` via an input-reading polynomial-time
-- zero-cost evaluator (distinguishing constant-`false` UNSAT circuits from SAT ones).
private example : HasSuperpolyMajDepthSATDecider 0 := by
  open ComputableInPolyTime in
  let evalConst (b : Bool) (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
    (c.snd.code.1.foldl (fun acc row => zeroMajStep (acc, row))
      (List.replicate c.fst b)).getD (c.snd.code.2.getD 0 0) false
  let dec0 (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
    evalConst false c || evalConst true c
  have hstep_pt : ComputableInPolyTime zeroMajStep
      (encProd (encList encBool) (Circuit.encGate Unbounded.encExtOp)) (encList encBool) := by
    let encS := encProd (encList encBool) (Circuit.encGate Unbounded.encExtOp)
    have hsnd := snd (encList encBool) (Circuit.encGate Unbounded.encExtOp)
    have _ : ComputableInPolyTime (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => p.2.1.toNat)
        encS encUnary := Unbounded.computableInPolyTime_extOp_toNat.comp hsnd.fst'
    have harg0 := listGetD_binary (encA := encNat) 0 hsnd.snd' (const 0)
    have _ : ComputableInPolyTime
        (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => p.1.getD (p.2.2.getD 0 0) false)
        encS encBool := listGetD_binary (encA := encBool) false (fst _ _) harg0
    polytime [zeroMajStep]
  have hevalConst_pt (b : Bool) :
      ComputableInPolyTime (evalConst b) (Unbounded.encExtCircuit 1) encBool := by
    have hac := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
      Unbounded.encExtOp 1
    have htr : ComputableInPolyTime
        (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          c.snd.code.1.foldl (fun acc row => zeroMajStep (acc, row)) (List.replicate c.fst b))
        (Unbounded.encExtCircuit 1) (encList encBool) :=
      foldl_of_bounded_growth hac.snd'.fst' (replicate hac.fst' (const b)) hstep_pt
        (growth := 3) fun _ _ => by enc_len [zeroMajStep, encList_append]
    exact listGetD_binary (encA := encBool) false htr
      (listGetD_binary (encA := encNat) 0 hac.snd'.snd' (const 0))
  have hdec0_pt : ComputableInPolyTime dec0 (Unbounded.encExtCircuit 1) encBool := by
    have _ := hevalConst_pt false
    have _ := hevalConst_pt true
    dsimp only [dec0]
    polytime
  intro a k
  obtain ⟨T, S, hT_poly, -, hO⟩ := hdec0_pt.exists_computableInO
  obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
  refine ⟨n₀, dec0, T, S, hO, fun ⟨n, C⟩ _ hdep _ _ => ?_, 1,
    fun c hn _ _ hlen => hdom c hn hlen⟩
  obtain ⟨hclass, htr⟩ := zeroMaj_prog_spec C.program (C.outputs 0)
    (Nat.eq_zero_of_le_zero ((C.wireDepthsWith_outputs_le_depthWith extMajorityCost 0).trans hdep))
  have hev (b : Bool) : evalConst b ⟨n, C⟩ =
      C.eval (Unbounded.extInterpretation majority) (fun _ => b) 0 := by
    dsimp only [evalConst]
    rw [show C.code.2.getD 0 0 = (C.outputs 0).toNat by
      simp [Circuit.code, List.getD_eq_getElem?_getD]]
    exact htr b
  simp only [dec0, hev, Bool.or_eq_true, mem_SignatureCircuitSAT]
  refine ⟨fun h => h.elim (fun hf => ⟨fun _ => false, hf⟩) (fun ht => ⟨fun _ => true, ht⟩), ?_⟩
  rintro ⟨x, hx⟩
  rcases hclass with hf | ht | ⟨i, hi⟩ | ⟨i, hi⟩
  · simp only [Circuit.eval, Program.trace, Function.comp_apply, hf x] at hx
    exact False.elim (Bool.false_ne_true hx)
  · exact Or.inr (ht (fun _ => true))
  · exact Or.inr (hi (fun _ => true))
  · exact Or.inl (hi (fun _ => false))

end NonVacuityAndBoundaryWitnesses

end Cslib.Circuits.Boolean.WeightedThreshold
