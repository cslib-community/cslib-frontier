/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Languages.InnerProduct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Communication.Discrepancy.LinearThreshold
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential lower bounds for `MAJ ∘ MAJ`, `MAJ ∘ THR`, and `THR_∞ ∘ AND` on inner product

Unconditional exponential lower bounds and complexity separations on inner product modulo 2 for
three classical depth-two threshold circuit classes:

1. **`MAJ ∘ MAJ_W` (Hajnal–Maass–Pudlák–Szegedy–Turán 1993 [HMPST1993]):** Combining the
   unconditional signed-top discriminator lemma
   (`Cslib.sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree`) with a fiber-wise Lindsey bound
   over `2 W_X + 1` integer partial-sum fibers gives exact (`m ≥ 1`) and
   `(1 - 1 / (4 (W_top + 1)))`-agreement (`m ≥ 2`) lower bounds
   `W_top ≥ √(2 ^ m) / (4 √(2 m + 1))` and `W_top ≥ √(2 ^ m) / (8 √(2 m + 1))` for unit-weight
   bottom gates (`W ≤ m`).
2. **`MAJ ∘ THR` with unrestricted bottom real weights and gate count (Goldmann–Håstad–Razborov
   1992 [GoldmannHastadRazborov1992] / Forster 2002 [Forster2002]):** Sorting `X` via `Tuple.sort`
   turns every two-party comparison predicate `0 ≤ u x + v y` into `rk x < cut y`; reusing
   `Communication.indicator_lt_decomp` gives the dyadic-prefix Lindsey lemma
   (`abs_sum_mul_halfspace_le`, `abs_sum_signVal_dotProduct_mul_gt_le`,
   `abs_sum_signVal_dotProduct_mul_signVal_gt_le`), bounding the correlation of every real-weight
   LTF with `IP₂(m)` by `√2 * m * 2 ^ m * √(2 ^ m) + 3 * 2 ^ m`
   (`abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le`). This yields the sharp lower bounds
   `√(2 ^ m) / (2 * (m + 2)) ≤ W_top` (exact, `m ≥ 1`) and
   `√(2 ^ m) / (4 * (m + 2)) ≤ W_top` (`(1 - 1 / (4 (W_top + 1)))`-agreement, `m ≥ 2`).
3. **Complexity separations (`P ⊄ MAJ ∘ THR`, `P ⊄ THR_∞ ∘ AND`):** Canonical
   `Cslib.Language.innerProduct` lies in `Cslib.Complexity.P encBits` (`innerProduct_mem_P`),
   separating `P` from `MajOfThrClass` (hence `MajOfMajClass`) and `ThrOfAndClass`. Concrete
   positive membership witnesses (`firstBitLang_mem_majOfMajClass`,
   `firstBitLang_mem_thrOfAndClass`) confirm non-vacuity of the circuit classes on an input-reading
   language. Here the top `MAJ` gate is measured by its signed `ℓ₁`-weight (equivalently unweighted
   fan-in / top wire multiplicity) `W_top := ∑ j, (c j).natAbs`; unrestricted exponential top
   weights (`THR ∘ THR`) remain open and are kept distinct.
4. **`THR_∞ ∘ AND` (unrestricted-degree sparse real PTFs, Forster 2002 [Forster2002]):** Splitting
   each literal conjunction across `x ‖ y` shows each bottom term has communication-matrix rank at
   most `1`, so `Communication.signRank_le_of_realThreshold` gives `signRank ≤ t + 1` and Forster's
   bound gives `2 ^ m ≤ (t + 1) ^ 2` for every `m : ℕ`, yielding `P ⊄ ThrOfAndClass`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfMajGate`: depth-two signed integer-weight
  threshold circuit (`MAJ ∘ MAJ`).
* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfThrGate`: depth-two signed integer-weight top gate
  over arbitrary real-weight bottom LTFs (`MAJ ∘ THR`).
* `Cslib.Circuits.Boolean.WeightedThreshold.literalTermEval`: literal conjunction evaluator.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfAndGate`: depth-two arbitrary real-weight
  threshold gate over literal conjunctions (`THR_∞ ∘ AND`).
* `Cslib.Circuits.Boolean.WeightedThreshold.firstBitLang`: concrete input-reading language
  accepting bit strings whose first bit is `true`.
* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfMajClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.MajOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfAndClass`: non-uniform polynomial-weight /
  polynomial-term language classes.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majOfThrGate_of_depthTwo`:
  bridge from native `WeightedThreshold.depthTwo` to `MajOfThrGate`.
* `Cslib.Circuits.Boolean.WeightedThreshold.firstBitLang_mem_majOfMajClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.firstBitLang_mem_thrOfAndClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majOfMajClass_subset_majOfThrClass`:
  positive input-reading membership witnesses and class inclusion `MAJ ∘ MAJ ⊆ MAJ ∘ THR`.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_intLtfEval_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le`:
  integer-weight fiber Lindsey bounds on `BitString (m + m)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_disagree_ineq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_topWeightL1_ge`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_approx_topWeightL1_ge`:
  exact (`m ≥ 1`) and high-agreement (`m ≥ 2`) HMPST lower bounds for `MAJ ∘ MAJ_W`.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_mul_halfspace_le`:
  generic dyadic-prefix Lindsey bound for two-party halfspaces.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_gt_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_signVal_gt_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le`:
  dyadic-prefix Lindsey correlation bounds for arbitrary two-party comparison gates and real-weight
  LTFs on `IP₂`.
* `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_intLtf_gt_dotProduct_approx`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_intLtf_gt_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfThr_dotProduct_approx`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfThr_dotProduct`:
  sharp `√(2 ^ m) / (4 * (m + 2))` and `√(2 ^ m) / (2 * (m + 2))` exponential lower bounds for
  `MAJ ∘ GT` and `MAJ ∘ THR`.
* `Cslib.Circuits.Boolean.WeightedThreshold.signRank_thrOfAnd_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_thrOfAnd_dotProduct_succ_sq`:
  sign-rank upper bound and exact `2 ^ m ≤ (t + 1) ^ 2` lower bound for `THR_∞ ∘ AND`.
* `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_mem_P`,
  `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_notMem_majOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.innerProduct_notMem_thrOfAndClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.P_not_subset_majOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.P_not_subset_thrOfAndClass`:
  unconditional complexity separations from `P`.

## References

* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [M. Goldmann, J. Håstad, A. A. Razborov, *Majority gates vs. general weighted threshold
  gates*][GoldmannHastadRazborov1992]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Matrix Filter Turing.MultiTapeTM

/-! ### 1. Depth-two circuit models and language classes -/

/-- A depth-two signed integer-weight threshold circuit (`MAJ ∘ MAJ`) on `n` input bits. -/
structure MajOfMajGate (n : ℕ) where
  /-- Number of bottom integer-weight threshold gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Integer weights of each bottom threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℤ
  /-- Integer threshold of each bottom gate (ties accepted). -/
  bottomThreshold : Fin gateCount → ℤ

/-- Evaluate a `MajOfMajGate` on a `BitString n`. -/
@[expose]
def MajOfMajGate.eval {n : ℕ} (C : MajOfMajGate n) (z : BitString n) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j =>
    intLtfEval (C.bottomWeight j) (C.bottomThreshold j) z

/-- Top signed `ℓ₁`-weight (equivalently unary top fan-in) `∑ j, |c_j|`. -/
@[expose]
def MajOfMajGate.topWeightL1 {n : ℕ} (C : MajOfMajGate n) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Maximum `ℓ₁`-weight across bottom integer-weight threshold gates. -/
@[expose]
def MajOfMajGate.maxBottomWeightL1 {n : ℕ} (C : MajOfMajGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs

/-- A depth-two circuit with a signed integer-weight top gate over arbitrary real-weight bottom
linear threshold gates (`MAJ ∘ THR`) on `n` input bits. -/
structure MajOfThrGate (n : ℕ) where
  /-- Number of bottom real-weight threshold gates (unrestricted in lower bounds). -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Arbitrary real weights of each bottom threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℝ
  /-- Arbitrary real threshold of each bottom gate (ties accepted). -/
  bottomThreshold : Fin gateCount → ℝ

/-- Evaluate a `MajOfThrGate` on a `BitString n`. -/
@[expose]
noncomputable def MajOfThrGate.eval {n : ℕ} (C : MajOfThrGate n) (z : BitString n) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j =>
    ltfEval (C.bottomWeight j) (C.bottomThreshold j) z

/-- Top signed `ℓ₁`-weight (equivalently unary top fan-in) `∑ j, |c_j|`. -/
@[expose]
def MajOfThrGate.topWeightL1 {n : ℕ} (C : MajOfThrGate n) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Embed a `MajOfMajGate` into `MajOfThrGate` by casting bottom integer weights to `ℝ`. -/
@[expose]
def MajOfMajGate.toMajOfThrGate {n : ℕ} (C : MajOfMajGate n) : MajOfThrGate n where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  bottomWeight j a := (C.bottomWeight j a : ℝ)
  bottomThreshold j := (C.bottomThreshold j : ℝ)

@[simp]
theorem MajOfMajGate.eval_toMajOfThrGate {n : ℕ} (C : MajOfMajGate n) (z : BitString n) :
    C.toMajOfThrGate.eval z = C.eval z := by
  simp only [MajOfThrGate.eval, MajOfMajGate.eval, MajOfMajGate.toMajOfThrGate, ltfEval_intCast]

@[simp]
theorem MajOfMajGate.topWeightL1_toMajOfThrGate {n : ℕ} (C : MajOfMajGate n) :
    C.toMajOfThrGate.topWeightL1 = C.topWeightL1 :=
  rfl

/-- Bridge from native `WeightedThreshold.depthTwo`: any `depthTwo top bottom args` whose top
gate has integer weights and threshold evaluates identically to a `MajOfThrGate n` with top
`ℓ₁`-weight `∑ j, (c j).natAbs`. -/
theorem exists_majOfThrGate_of_depthTwo {n : ℕ} (top : Op) (bottom : Fin top.arity → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin n)
    (c : Fin top.arity → ℤ) (θ : ℤ)
    (hw : top.weight = fun j => (c j : ℝ)) (hθ : top.threshold = (θ : ℝ)) :
    ∃ C : MajOfThrGate n,
      C.topWeightL1 = ∑ j : Fin top.arity, (c j).natAbs ∧
      ∀ z : BitString n, (depthTwo top bottom args).eval interpretation z 0 = C.eval z := by
  refine ⟨{
    gateCount := top.arity
    topWeight := c
    topThreshold := θ
    bottomWeight := fun j a => ∑ b : Fin (bottom j).arity with args j b = a, (bottom j).weight b
    bottomThreshold := fun j => (bottom j).threshold
  }, rfl, fun z => ?_⟩
  rw [eval_depthTwo, interpretation_eq_ltfEval, hw, hθ, ltfEval_intCast, MajOfThrGate.eval]
  congr 1; funext j
  rw [interpretation_eq_ltfEval, ltfEval, ltfEval]
  congr 2
  exact sum_mul_comp_eq_sum_fiberwise (bottom j).weight (args j) fun a => ((z a).toNat : ℝ)

/-- Evaluate the literal conjunction `(⋀_{a ∈ P} z_a) ∧ (⋀_{a ∈ N} ¬ z_a)`. -/
@[expose]
def literalTermEval {n : ℕ} (P N : Finset (Fin n)) (z : BitString n) : Bool :=
  decide ((∀ a ∈ P, z a = true) ∧ (∀ a ∈ N, z a = false))

/-- A depth-two `THR_∞ ∘ AND` circuit (sparse unrestricted-degree real polynomial threshold
function over literals) on `n` input bits. -/
structure ThrOfAndGate (n : ℕ) where
  /-- Number of literal conjunction terms. -/
  termCount : ℕ
  /-- Arbitrary real weight of each conjunction term. -/
  weight : Fin termCount → ℝ
  /-- Arbitrary real threshold (ties accepted). -/
  threshold : ℝ
  /-- Positive literal coordinates for each term. -/
  posLits : Fin termCount → Finset (Fin n)
  /-- Negative literal coordinates for each term. -/
  negLits : Fin termCount → Finset (Fin n)

/-- Evaluate a `ThrOfAndGate` on a `BitString n`. -/
@[expose]
noncomputable def ThrOfAndGate.eval {n : ℕ} (C : ThrOfAndGate n) (z : BitString n) : Bool :=
  ltfEval C.weight C.threshold fun r => literalTermEval (C.posLits r) (C.negLits r) z

/-- Non-uniform `MAJ ∘ MAJ` language class: languages decided by `MajOfMajGate` families whose top
and maximum bottom `ℓ₁`-weights are polynomially bounded in the input length `n`. -/
@[expose]
def MajOfMajClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : MajOfMajGate n, C.topWeightL1 ≤ s n ∧ C.maxBottomWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Non-uniform `MAJ ∘ THR` language class: languages decided by `MajOfThrGate` families whose top
signed `ℓ₁`-weight is polynomially bounded in `n`, with completely unrestricted bottom real weights
and unrestricted bottom gate count. -/
@[expose]
def MajOfThrClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : MajOfThrGate n, C.topWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Non-uniform `THR_∞ ∘ AND` language class: languages decided by `ThrOfAndGate` families with
polynomially many unrestricted-degree literal conjunctions and arbitrary real weights. -/
@[expose]
def ThrOfAndClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ThrOfAndGate n, C.termCount ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Concrete input-reading language accepting bit strings whose first bit is `true`. -/
@[expose]
def firstBitLang : Set (List Bool) :=
  {w | w.headD false = true}

/-- `firstBitLang ∈ MAJ ∘ MAJ`: checked non-vacuity witness for `MajOfMajClass` (and hence
`MajOfThrClass`). -/
theorem firstBitLang_mem_majOfMajClass : firstBitLang ∈ MajOfMajClass := by
  refine ⟨fun _ => 1, by fun_prop, fun n => ?_⟩
  cases n with
  | zero =>
    refine ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, by simp [MajOfMajGate.topWeightL1],
      by simp [MajOfMajGate.maxBottomWeightL1], fun x => by
        simp [firstBitLang, MajOfMajGate.eval, intLtfEval]⟩
  | succ k =>
    refine ⟨⟨1, fun _ => 1, 1, fun _ i => if i = 0 then 1 else 0, fun _ => 1⟩,
      by simp [MajOfMajGate.topWeightL1], ?_, fun x => ?_⟩
    · simp only [MajOfMajGate.maxBottomWeightL1, Finset.sup_le_iff, mem_univ, forall_const]
      rw [Fin.sum_univ_succ]; simp [Fin.succ_ne_zero]
    · simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
        MajOfMajGate.eval, intLtfEval, one_mul, Fin.sum_univ_succ, ite_true,
        Fin.succ_ne_zero, ite_false, zero_mul, sum_const_zero, add_zero]
      cases x 0 <;> decide

/-- `firstBitLang ∈ THR_∞ ∘ AND`: checked non-vacuity witness for `ThrOfAndClass`. -/
theorem firstBitLang_mem_thrOfAndClass : firstBitLang ∈ ThrOfAndClass := by
  refine ⟨fun _ => 1, by fun_prop, fun n => ?_⟩
  cases n with
  | zero =>
    exact ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, Nat.zero_le 1,
      fun x => by simp [firstBitLang, ThrOfAndGate.eval, ltfEval]⟩
  | succ k =>
    refine ⟨⟨1, fun _ => 1, 1, fun _ => {0}, fun _ => ∅⟩, le_rfl, fun x => ?_⟩
    simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
      ThrOfAndGate.eval, ltfEval, literalTermEval, Fin.sum_univ_one, one_mul,
      mem_singleton, forall_eq, notMem_empty, false_implies, forall_const, and_true]
    cases x 0 <;> simp

/-- `MAJ ∘ MAJ ⊆ MAJ ∘ THR`. -/
theorem majOfMajClass_subset_majOfThrClass : MajOfMajClass ⊆ MajOfThrClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, htop, _, heval⟩ := hL n
  exact ⟨C.toMajOfThrGate, htop, fun x => by
    simpa only [MajOfMajGate.eval_toMajOfThrGate] using heval x⟩

/-! ### 2. Exact `IP₂` bias and shared fiber-Lindsey lemma -/

private theorem sum_signVal_dotProduct_row (m : ℕ) (x : BitString m) :
    (∑ y : BitString m, signVal (x ⬝ᵥ y)) = if x = 0 then (2 : ℝ) ^ m else 0 := by
  have h0 := BitString.sum_signVal_dotProduct_mul_signVal_dotProduct x (0 : BitString m)
  have hz (y : BitString m) : (0 : BitString m) ⬝ᵥ y = false := by
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; rfl
  simpa only [Fintype.card_fin, hz, signVal_false, mul_one] using h0

/-- Exact signed sum of the `m`-pair inner product modulo 2: `∑ x y, signVal (x ⬝ᵥ y) = 2 ^ m`. -/
theorem sum_signVal_dotProduct (m : ℕ) :
    (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y)) = (2 : ℝ) ^ m := by
  simp only [sum_signVal_dotProduct_row, sum_ite_eq', mem_univ, ite_true]

/-- Generic fiber-Lindsey bound: if `g x y = cond (τ x) y` with `τ x ∈ R`, then
`|∑ x y, signVal (x ⬝ᵥ y) * (g x y).toNat| ≤ 2 ^ m * √(#R * 2 ^ m)`. -/
private theorem abs_sum_signVal_dotProduct_mul_of_fiber {m : ℕ} {ι : Type*}
    (R : Finset ι) (τ : BitString m → ι) (hτ : ∀ x, τ x ∈ R)
    (cond : ι → BitString m → Bool) (g : BitString m → BitString m → Bool)
    (hg : ∀ x y, g x y = cond (τ x) y) :
    |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)| ≤
      (2 : ℝ) ^ m * √((R.card : ℝ) * (2 : ℝ) ^ m) := by
  classical
  let X (r : ι) : Finset (BitString m) := univ.filter fun x => τ x = r
  let Y (r : ι) : Finset (BitString m) := univ.filter fun y => cond r y = true
  have hcardB : Fintype.card (BitString m) = 2 ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hdecomp :
      (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)) =
        ∑ r ∈ R, ∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := R) (g := τ) fun x _ => hτ x]
    refine sum_congr rfl fun r _ => sum_congr rfl fun x hx => ?_
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [hg x y, (mem_filter.mp hx).2]
    cases cond r y <;> norm_num
  have hfiber (r : ι) :
      |∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y)| ≤ (2 : ℝ) ^ m * √((X r).card : ℝ) := by
    have hsq := BitString.sq_sum_signVal_dotProduct_le (X r) (Y r)
    rw [Fintype.card_fin] at hsq
    have hYcard : ((Y r).card : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (card_le_univ (Y r)).trans_eq hcardB
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [show (0 : ℝ) ≤ ((X r).card : ℝ) * (2 : ℝ) ^ m by positivity]
  have hpart : (∑ r ∈ R, ((X r).card : ℝ)) = (2 : ℝ) ^ m := by
    have hnat : (∑ r ∈ R, (X r).card) = 2 ^ m :=
      (Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := R) fun x _ => hτ x).symm.trans
        (card_univ.trans hcardB)
    exact_mod_cast hnat
  have hcs : (∑ r ∈ R, √((X r).card : ℝ)) ≤ √((R.card : ℝ) * (2 : ℝ) ^ m) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun r => √((X r).card : ℝ))
    simp_rw [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact Real.le_sqrt_of_sq_le (hpart ▸ hsq)
  calc
    |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)|
      = |∑ r ∈ R, ∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y)| := by rw [hdecomp]
    _ ≤ ∑ r ∈ R, |∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ R, (2 : ℝ) ^ m * √((X r).card : ℝ) := sum_le_sum fun r _ => hfiber r
    _ = (2 : ℝ) ^ m * ∑ r ∈ R, √((X r).card : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ m * √((R.card : ℝ) * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)

private theorem abs_sum_signVal_dotProduct_mul_signVal_le {m : ℕ}
    (g : BitString m → BitString m → Bool) :
    |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * signVal (g x y)| ≤
      (2 : ℝ) ^ m +
        2 * |∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)| := by
  have heq :
      (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * signVal (g x y)) =
        (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y)) -
          2 * ∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    cases g x y <;> simp only [signVal_true, signVal_false, Bool.toNat_true, Bool.toNat_false,
      Nat.cast_one, Nat.cast_zero] <;> ring
  rw [heq, sum_signVal_dotProduct]
  have htri := abs_sub ((2 : ℝ) ^ m)
    (2 * ∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ))
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  exact htri

/-! ### 3. Exact and high-agreement HMPST 1993 for `MAJ ∘ MAJ_W` -/

/-- **Integer-weight fiber Lindsey bound**: for `g(x, y) = intLtfEval w θ (Fin.append x y)` with
left `ℓ₁`-weight `W_X := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs`,
`|∑ x y, signVal (x ⬝ᵥ y) * (g(x, y)).toNat| ≤ 2 ^ m * √((2 W_X + 1) * 2 ^ m)`. -/
theorem abs_sum_signVal_dotProduct_mul_intLtfEval_le {m : ℕ}
    (w : Fin (m + m) → ℤ) (θ : ℤ) :
    let WX : ℕ := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * ((intLtfEval w θ (Fin.append x y)).toNat : ℝ)| ≤
      (2 : ℝ) ^ m * √(((2 * WX + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  intro WX
  let sX (x : BitString m) : ℤ := ∑ a : Fin m, w (Fin.castAdd m a) * ((x a).toNat : ℤ)
  let sY (y : BitString m) : ℤ := ∑ b : Fin m, w (Fin.natAdd m b) * ((y b).toNat : ℤ)
  let R : Finset ℤ := Finset.Icc (-(WX : ℤ)) (WX : ℤ)
  have hmem (x : BitString m) : sX x ∈ R := by
    rw [Finset.mem_Icc]
    have habs : (sX x).natAbs ≤ WX :=
      (Int.natAbs_sum_le _ _).trans <| sum_le_sum fun a _ => by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        simpa only [mul_one] using Nat.mul_le_mul_left _ (Bool.toNat_le (x a))
    omega
  have hcard : R.card = 2 * WX + 1 := by simp only [R, Int.card_Icc]; omega
  have hsplit (x y : BitString m) :
      intLtfEval w θ (Fin.append x y) = decide (θ ≤ sX x + sY y) := by
    simp only [intLtfEval, sX, sY, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  simpa only [hcard] using abs_sum_signVal_dotProduct_mul_of_fiber R sX hmem
    (fun v y => decide (θ ≤ v + sY y)) (fun x y => intLtfEval w θ (Fin.append x y)) hsplit

/-- Signed correlation bound for an integer-weight LTF on `IP₂(m + m)`. -/
theorem abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le {m : ℕ}
    (w : Fin (m + m) → ℤ) (θ : ℤ) :
    let WX : ℕ := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (intLtfEval w θ (Fin.append x y))| ≤
      (2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * √(((2 * WX + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  intro WX
  linarith [abs_sum_signVal_dotProduct_mul_signVal_le
      (fun x y : BitString m => intLtfEval w θ (Fin.append x y)),
    abs_sum_signVal_dotProduct_mul_intLtfEval_le w θ]

private theorem signed_top_discriminator_ip2 {m t : ℕ}
    (c : Fin t → ℤ) (θ : ℤ) (g : Fin t → BitString m → BitString m → Bool) (B : ℝ)
    (hg : ∀ j, |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (g j x y)| ≤ B) :
    (2 : ℝ) ^ (2 * m) -
        2 * (((∑ j, (c j).natAbs : ℕ) : ℝ) + 1) *
          (#(univ.filter fun p : BitString m × BitString m =>
            intLtfEval c θ (fun j => g j p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) -
        (((∑ j, (c j).natAbs : ℕ) : ℝ) + 1) * (2 : ℝ) ^ m ≤
      ((∑ j, (c j).natAbs : ℕ) : ℝ) * B := by
  have hdisc := sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree c θ
    (fun j (p : BitString m × BitString m) => g j p.1 p.2)
    (fun p : BitString m × BitString m => p.1 ⬝ᵥ p.2)
  have hcard : (Fintype.card (BitString m × BitString m) : ℝ) = (2 : ℝ) ^ (2 * m) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul]
  have hsum : (∑ p : BitString m × BitString m, signVal (p.1 ⬝ᵥ p.2)) = (2 : ℝ) ^ m :=
    (Fintype.sum_prod_type _).trans (sum_signVal_dotProduct m)
  rw [hcard, hsum, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hdisc
  refine hdisc.trans ?_
  calc ∑ j : Fin t, ((c j).natAbs : ℝ) *
        |∑ p : BitString m × BitString m, signVal (g j p.1 p.2) * signVal (p.1 ⬝ᵥ p.2)|
      ≤ ∑ j : Fin t, ((c j).natAbs : ℝ) * B :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
          rw [Fintype.sum_prod_type]
          simpa only [mul_comm (signVal (g j _ _))] using hg j) (Nat.cast_nonneg _)
    _ = ((∑ j, (c j).natAbs : ℕ) : ℝ) * B := by rw [← Finset.sum_mul, Nat.cast_sum]

/-- General HMPST correlation inequality for `MAJ ∘ MAJ_W` on `BitString (m + m)` for all `m : ℕ`
and arbitrary disagreement count. -/
theorem majOfMaj_dotProduct_disagree_ineq {m W : ℕ}
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ W) :
    (2 : ℝ) ^ (2 * m) -
        2 * ((C.topWeightL1 : ℝ) + 1) *
          (#(univ.filter fun p : BitString m × BitString m =>
            C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) ≤
      (2 * (C.topWeightL1 : ℝ) + 1) * (2 : ℝ) ^ m +
        2 * (C.topWeightL1 : ℝ) * (2 : ℝ) ^ m * √(((2 * W + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  have hdisc := signed_top_discriminator_ip2 C.topWeight C.topThreshold
    (fun j x y => intLtfEval (C.bottomWeight j) (C.bottomThreshold j) (Fin.append x y))
    ((2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * √(((2 * W + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m)) fun j => by
      refine (abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le _ _).trans ?_
      have hle : ((2 * (∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs) + 1 : ℕ) : ℝ) ≤
          ((2 * W + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := hW j; omega :
          2 * (∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs) + 1 ≤ 2 * W + 1)
      have hsqrt := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m))
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  change (2 : ℝ) ^ (2 * m) -
      2 * ((C.topWeightL1 : ℝ) + 1) *
        (#(univ.filter fun p : BitString m × BitString m =>
          C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) -
      ((C.topWeightL1 : ℝ) + 1) * (2 : ℝ) ^ m ≤
    (C.topWeightL1 : ℝ) *
      ((2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * √(((2 * W + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m)) at hdisc
  linarith

private theorem majOfMaj_topWeightL1_of_scaled_bound {m W : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (h2m : 2 * c ≤ (2 : ℝ) ^ m)
    (hineq : (2 : ℝ) ^ (2 * m) / c ≤
      (2 * (W : ℝ) + 1) * (2 : ℝ) ^ m +
        2 * (W : ℝ) * (2 : ℝ) ^ m * √(((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m)) :
    √((2 : ℝ) ^ m) / (4 * c * √((2 * m + 1 : ℕ) : ℝ)) ≤ (W : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have h2m2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
  have hsq2m : √((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m := Real.sq_sqrt (by positivity)
  by_cases h4c : 4 * c ≤ (2 : ℝ) ^ m
  · have hm2 : 2 ≤ m := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by linarith
      have h4n : 4 ≤ 2 ^ m := by exact_mod_cast h4
      by_contra hlt
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> norm_num at h4n
    have hsq2m_ge : (2 : ℝ) ≤ √((2 : ℝ) ^ m) := Real.le_sqrt_of_sq_le (by linarith)
    have hsqm_ge : (2 : ℝ) ≤ √((2 * m + 1 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ 2 * m + 1))
    rw [Real.sqrt_mul (by positivity)] at hineq
    rw [div_le_iff₀ (by positivity)]
    by_contra hlt; push Not at hlt
    have hterm1 : (W : ℝ) * √((2 * m + 1 : ℕ) : ℝ) * √((2 : ℝ) ^ m) < (2 : ℝ) ^ m / (4 * c) := by
      have := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < √((2 : ℝ) ^ m))
      rw [← sq, hsq2m] at this; rw [lt_div_iff₀ (by positivity)]; linarith
    have hterm2 : 2 * (W : ℝ) < (2 : ℝ) ^ m / (8 * c) := by
      have hmul_sq := mul_le_mul_of_nonneg_left hsqm_ge
        (by positivity : (0 : ℝ) ≤ (W : ℝ) * (4 * c))
      have h8c : 8 * c * (W : ℝ) < √((2 : ℝ) ^ m) := by linarith
      have hmul2 := mul_lt_mul_of_pos_right h8c (by positivity : (0 : ℝ) < √((2 : ℝ) ^ m))
      rw [← sq, hsq2m] at hmul2
      rw [lt_div_iff₀ (by positivity)]
      have hmul_2m := mul_le_mul_of_nonneg_left hsq2m_ge
        (by positivity : (0 : ℝ) ≤ 8 * c * (W : ℝ))
      linarith
    have h1c : (1 : ℝ) ≤ (2 : ℝ) ^ m / (4 * c) := (one_le_div (by positivity)).mpr h4c
    have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := by positivity
    have hlt_self : (2 : ℝ) ^ m * (2 : ℝ) ^ m / c < (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := calc
      (2 : ℝ) ^ m * (2 : ℝ) ^ m / c = (2 : ℝ) ^ (2 * m) / c := by rw [h2m2]
      _ ≤ (2 * (W : ℝ) + 1) * (2 : ℝ) ^ m +
            2 * ((W : ℝ) * √((2 * m + 1 : ℕ) : ℝ) * √((2 : ℝ) ^ m)) * (2 : ℝ) ^ m := by linarith
      _ < ((2 : ℝ) ^ m / (8 * c) + (2 : ℝ) ^ m / (4 * c)) * (2 : ℝ) ^ m +
            2 * ((2 : ℝ) ^ m / (4 * c)) * (2 : ℝ) ^ m := by nlinarith
      _ = (7 / 8 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m / c) := by field_simp [hc_pos.ne']; ring
      _ < (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := by linarith
    exact lt_irrefl _ hlt_self
  · have hWpos : 1 ≤ W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, Nat.cast_zero, h2m2] at hineq
      have hge2 : (2 : ℝ) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := by
        rw [le_div_iff₀ hc_pos]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have h1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
    refine le_trans ((div_le_one (by positivity)).mpr ?_) h1
    have hsqm1 : (1 : ℝ) ≤ √((2 * m + 1 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1))
    exact le_of_sq_le_sq (by
      rw [hsq2m, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [show (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)])
      (by positivity)

/-- **Exact HMPST 1993 lower bound for `MAJ ∘ MAJ`** [HMPST1993]: for all `m ≥ 1`, any
`MajOfMajGate (m + m)` with left bottom `ℓ₁`-weights `≤ m` computing `x ⬝ᵥ y` satisfies
`√(2 ^ m) / (4 √(2 m + 1)) ≤ C.topWeightL1`. -/
theorem majOfMaj_dotProduct_topWeightL1_ge {m : ℕ} (hm : 1 ≤ m)
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ m)
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (4 * √((2 * m + 1 : ℕ) : ℝ)) ≤ (C.topWeightL1 : ℝ) := by
  have hE0 : #(univ.filter fun p : BitString m × BitString m =>
      C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) = 0 := by
    simp only [h, ne_eq, not_true_eq_false, filter_false, card_empty]
  have hineq := majOfMaj_dotProduct_disagree_ineq C hW
  rw [hE0, Nat.cast_zero, mul_zero, sub_zero] at hineq
  have h2m : 2 * (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ≤ 2 ^ m := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hm
    cast_linarith [this]
  simpa only [mul_one] using
    majOfMaj_topWeightL1_of_scaled_bound (c := 1) le_rfl h2m (by rwa [div_one])

/-- **High-agreement HMPST 1993 lower bound for `MAJ ∘ MAJ`** [HMPST1993]: for all `m ≥ 2`, any
`MajOfMajGate (m + m)` with left bottom `ℓ₁`-weights `≤ m` disagreeing with `x ⬝ᵥ y` on at most
`2 ^ (2 * m) / (4 * (W_top + 1))` inputs satisfies `√(2 ^ m) / (8 √(2 m + 1)) ≤ C.topWeightL1`. -/
theorem majOfMaj_dotProduct_approx_topWeightL1_ge {m : ℕ} (hm : 2 ≤ m)
    (C : MajOfMajGate (m + m))
    (hW : ∀ j, ∑ a : Fin m, (C.bottomWeight j (Fin.castAdd m a)).natAbs ≤ m)
    (hE : #(univ.filter fun p : BitString m × BitString m =>
        C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (8 * √((2 * m + 1 : ℕ) : ℝ)) ≤ (C.topWeightL1 : ℝ) := by
  have hineq := majOfMaj_dotProduct_disagree_ineq C hW
  have hE_real : 2 * ((C.topWeightL1 : ℝ) + 1) *
      (#(univ.filter fun p : BitString m × BitString m =>
        C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) : ℝ) ≤ (2 : ℝ) ^ (2 * m) / 2 := by
    cast_linarith [hE]
  have h2m : 2 * (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hm
    cast_linarith [this]
  simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using
    majOfMaj_topWeightL1_of_scaled_bound (W := C.topWeightL1) (c := 2) (by norm_num) h2m
      (by linarith)

/-! ### 4. Dyadic-prefix Lindsey and exponential `MAJ ∘ THR` lower bounds -/

/-- Exactly half of `Fin (2 ^ k)` have `(a / 2 ^ j) % 2 = 0` for `j < k`. -/
private theorem card_fin_two_pow_div_mod_zero {k : ℕ} (j : Fin k) :
    #(univ.filter fun a : Fin (2 ^ k) => (a.val / 2 ^ j.val) % 2 = 0) = 2 ^ (k - 1) := by
  let flip (a : Fin (2 ^ k)) : Fin (2 ^ k) :=
    ⟨a.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow a.isLt (Nat.pow_lt_pow_right one_lt_two j.isLt)⟩
  have hbit (a : Fin (2 ^ k)) :
      ((flip a).val / 2 ^ j.val) % 2 = 0 ↔ ¬ ((a.val / 2 ^ j.val) % 2 = 0) := by
    have h := congrArg (· = false) (show (flip a).val.testBit j.val = !(a.val.testBit j.val) by
      simp only [flip, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true])
    simp only [Nat.testBit_eq_decide_div_mod_eq, Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    have hm1 : ((flip a).val / 2 ^ j.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm2 : (a.val / 2 ^ j.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    constructor
    · intro h0 h1
      have := h.mp (by omega)
      omega
    · intro h0
      have := h.mpr (by omega)
      omega
  have heq : #(univ.filter fun a : Fin (2 ^ k) => (a.val / 2 ^ j.val) % 2 = 0) =
      #(univ.filter fun a : Fin (2 ^ k) => ¬ ((a.val / 2 ^ j.val) % 2 = 0)) :=
    Finset.card_bij (fun a _ => flip a)
      (fun a ha => mem_filter.mpr ⟨mem_univ _, fun hf => (hbit a).mp hf (mem_filter.mp ha).2⟩)
      (fun a₁ _ a₂ _ h => by
        simpa [flip, Nat.xor_assoc] using congrArg (fun x : Fin (2 ^ k) => flip x) h)
      (fun b hb => ⟨flip b, mem_filter.mpr ⟨mem_univ _, (hbit b).mpr (mem_filter.mp hb).2⟩,
        Fin.ext (by simp [flip, Nat.xor_assoc])⟩)
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ k))))
    fun a => (a.val / 2 ^ j.val) % 2 = 0
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0)]
  rw [card_univ, Fintype.card_fin, h2k] at htot
  have htot' : #(univ.filter fun a : Fin (2 ^ k) => (a.val / 2 ^ j.val) % 2 = 0) +
      #(univ.filter fun a : Fin (2 ^ k) => ¬ ((a.val / 2 ^ j.val) % 2 = 0)) = 2 * 2 ^ (k - 1) := by
    convert htot
  omega

/-- Dyadic-prefix bilinear decomposition bound: given `M : Matrix X Y ℝ` with rectangle discrepancy
parameter `lam` (`|∑_{x∈A, y∈B} M x y| ≤ lam * √(#A * #B)`), any comparison predicate
`decide (0 ≤ u x + v y)` decomposes via `Communication.indicator_lt_decomp` into
`k = Nat.clog 2 |X|` dyadic bit levels plus the full-column slice
`B_full = {y | ∀ x, 0 ≤ u x + v y}`. -/
private theorem abs_sum_mul_halfspace_core {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ A : Finset X, ∀ B : Finset Y,
      |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ lam * √((A.card : ℝ) * (B.card : ℝ)))
    (u : X → ℝ) (v : Y → ℝ) {Acap : ℝ}
    (hAcap : ∀ (rk : X ≃ Fin (Fintype.card X)) (j : Fin (Nat.clog 2 (Fintype.card X))),
      (#(univ.filter fun x : X => ((rk x).val / 2 ^ j.val) % 2 = 0) : ℝ) ≤ Acap)
    (hAcap_nn : 0 ≤ Acap) :
    |∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      (Nat.clog 2 (Fintype.card X) : ℝ) * lam * √(Acap * (Fintype.card Y : ℝ)) +
        |∑ x : X, ∑ y ∈ univ.filter (fun y : Y => ∀ x : X, 0 ≤ u x + v y), M x y| := by
  classical
  set N : ℕ := Fintype.card X
  let e0 : X ≃ Fin N := Fintype.equivFin X
  let rk : X ≃ Fin N := e0.trans (Tuple.sort fun i => -u (e0.symm i)).symm
  have hanti : Antitone (u ∘ rk.symm) := fun _ _ hij => by
    simpa [rk] using Tuple.monotone_sort (fun i => -u (e0.symm i)) hij
  set k : ℕ := Nat.clog 2 N
  have hN_le : N ≤ 2 ^ k := Nat.le_pow_clog one_lt_two N
  let T (y : Y) : Finset (Fin N) := univ.filter fun i => ¬ 0 ≤ u (rk.symm i) + v y
  let cut (y : Y) : ℕ := if h : (T y).Nonempty then ((T y).min' h).val else N
  have hcut_iff (x : X) (y : Y) : 0 ≤ u x + v y ↔ (rk x).val < cut y := by
    by_cases hne : (T y).Nonempty
    · simp only [cut, hne, ↓reduceDIte]
      refine ⟨fun hge => by_contra fun hnot => ?_, fun hlt => by_contra fun hnot => ?_⟩
      · have hmin := (mem_filter.mp (min'_mem _ hne)).2
        linarith [show u x ≤ u (rk.symm ((T y).min' hne)) by
          simpa using hanti (Fin.le_def.mpr (not_lt.mp hnot))]
      · exact absurd (Fin.le_def.mp (min'_le (T y) (rk x)
          (mem_filter.mpr ⟨mem_univ _, by rwa [Equiv.symm_apply_apply]⟩))) (not_le.mpr hlt)
    · simp only [cut, hne, ↓reduceDIte, (rk x).isLt, iff_true]
      exact by_contra fun hnot =>
        hne ⟨rk x, mem_filter.mpr ⟨mem_univ _, by rwa [Equiv.symm_apply_apply]⟩⟩
  let Bfull : Finset Y := univ.filter fun y : Y => ∀ x : X, 0 ≤ u x + v y
  have hfull_iff (y : Y) : y ∈ Bfull ↔ ¬ (T y).Nonempty := by
    simp only [Bfull, T, Finset.Nonempty, mem_filter, mem_univ, true_and, not_exists, not_not]
    exact ⟨fun hall i => hall (rk.symm i), fun hall x => by simpa using hall (rk x)⟩
  let A (j : Fin k) (q : Fin (2 ^ k)) : Finset X :=
    univ.filter fun x : X => (rk x).val / 2 ^ (j.val + 1) = q.val ∧ ((rk x).val / 2 ^ j.val) % 2 = 0
  let B (j : Fin k) (q : Fin (2 ^ k)) : Finset Y :=
    univ.filter fun y : Y =>
      y ∉ Bfull ∧ cut y / 2 ^ (j.val + 1) = q.val ∧ (cut y / 2 ^ j.val) % 2 = 1
  have hdecomp :
      (∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)) =
        (∑ j : Fin k, ∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y) +
          ∑ x : X, ∑ y ∈ Bfull, M x y := by
    have hpt (x : X) (y : Y) :
        M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) =
          (∑ j : Fin k, ∑ q : Fin (2 ^ k), if x ∈ A j q ∧ y ∈ B j q then M x y else 0) +
            if y ∈ Bfull then M x y else 0 := by
      by_cases hf : y ∈ Bfull
      · simp only [(mem_filter.mp hf).2 x, decide_true, Bool.toNat_true, Nat.cast_one, mul_one,
          hf, ite_true, show ∀ j q, y ∉ B j q from fun j q hy => (mem_filter.mp hy).2.1 hf,
          and_false, ite_false, sum_const_zero, zero_add]
      · have hne : (T y).Nonempty := not_not.mp ((not_iff_not.mpr (hfull_iff y)).mp hf)
        have hcut_lt : cut y < 2 ^ k :=
          (dite_eq_left hne : cut y = _).trans_lt (((T y).min' hne).isLt.trans_le hN_le)
        rw [show ((decide (0 ≤ u x + v y)).toNat : ℝ) = if (rk x).val < cut y then 1 else 0 by
            by_cases h : 0 ≤ u x + v y
            · simp [h, (hcut_iff x y).mp h]
            · simp [h, mt (hcut_iff x y).mpr h],
          Communication.indicator_lt_decomp hcut_lt, mul_sum, ite_eq_right hf, add_zero]
        refine sum_congr rfl fun j _ => ?_
        let q₀ : Fin (2 ^ k) := ⟨(rk x).val / 2 ^ (j.val + 1),
          (Nat.div_le_self _ _).trans_lt ((rk x).isLt.trans_le hN_le)⟩
        rw [Finset.sum_eq_single q₀ (fun q _ hq => ite_eq_right fun h =>
          hq (Fin.ext (mem_filter.mp h.1).2.1.symm)) (fun h => absurd (mem_univ _) h)]
        simp only [A, B, q₀, mem_filter, mem_univ, true_and, hf, not_false_eq_true, mul_ite,
          mul_one, mul_zero]
        exact if_congr ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩ rfl rfl
    simp_rw [hpt, sum_add_distrib]
    congr 1
    · trans ∑ j : Fin k, ∑ q : Fin (2 ^ k), ∑ x : X, ∑ y : Y,
          if x ∈ A j q ∧ y ∈ B j q then M x y else 0
      · sum_ring
      · refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
        simp_rw [show ∀ x : X, (∑ y : Y, if x ∈ A j q ∧ y ∈ B j q then M x y else 0) =
            if x ∈ A j q then ∑ y ∈ B j q, M x y else 0 from
          fun x => by by_cases hx : x ∈ A j q <;> simp [hx], sum_ite_mem, univ_inter]
    · simp_rw [sum_ite_mem, univ_inter]
  have hlevel (j : Fin k) :
      |∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y| ≤
        lam * √(Acap * (Fintype.card Y : ℝ)) := by
    have hsumA : (∑ q : Fin (2 ^ k), ((A j q).card : ℝ)) ≤ Acap := by
      rw [← Nat.cast_sum]
      refine (Nat.cast_le.mpr ?_).trans (hAcap rk j)
      rw [← card_biUnion fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ =>
        hne (Fin.ext (h₁.1.symm.trans h₂.1))]
      exact card_le_card fun _ hx =>
        let ⟨_, _, hxq⟩ := mem_biUnion.mp hx
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxq).2.2⟩
    have hsumB : (∑ q : Fin (2 ^ k), ((B j q).card : ℝ)) ≤ (Fintype.card Y : ℝ) := by
      exact_mod_cast (by
        rw [← card_biUnion fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ =>
          hne (Fin.ext (h₁.2.1.symm.trans h₂.2.1))]
        exact card_le_univ _ : ∑ q : Fin (2 ^ k), (B j q).card ≤ Fintype.card Y)
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (2 ^ k)))
      (fun q => √((A j q).card : ℝ)) (fun q => √((B j q).card : ℝ))
    simp_rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    calc |∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y|
        ≤ lam * ∑ q : Fin (2 ^ k), √(((A j q).card : ℝ) * ((B j q).card : ℝ)) := by
          rw [Finset.mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => hM (A j q) (B j q))
      _ ≤ lam * √(Acap * (Fintype.card Y : ℝ)) := mul_le_mul_of_nonneg_left
          (Real.le_sqrt_of_sq_le <| hsq.trans <|
            mul_le_mul hsumA hsumB (sum_nonneg fun _ _ => Nat.cast_nonneg _) hAcap_nn) hlam
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hlevel j)).trans_eq <| by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Generic dyadic-prefix Lindsey lemma for halfspaces**: for any finite `X, Y`, matrix
`M : Matrix X Y ℝ` obeying `|∑_{x∈A, y∈B} M x y| ≤ lam * √(#A * #B)`, and arbitrary real functions
`u : X → ℝ`, `v : Y → ℝ`,
`|∑ x y, M x y * 1[0 ≤ u x + v y]| ≤ (Nat.clog 2 |X| + 1) * lam * √(|X| * |Y|)`. -/
theorem abs_sum_mul_halfspace_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ A : Finset X, ∀ B : Finset Y,
      |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ lam * √((A.card : ℝ) * (B.card : ℝ)))
    (u : X → ℝ) (v : Y → ℝ) :
    |∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      ((Nat.clog 2 (Fintype.card X) : ℝ) + 1) * lam *
        √((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hcore := abs_sum_mul_halfspace_core M hlam hM u v (Acap := (Fintype.card X : ℝ))
    (fun _ _ => by exact_mod_cast (card_filter_le _ _).trans_eq card_univ)
    (Nat.cast_nonneg _)
  have hfull :
      |∑ x : X, ∑ y ∈ univ.filter (fun y : Y => ∀ x : X, 0 ≤ u x + v y), M x y| ≤
        lam * √((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    (hM univ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| by
      rw [card_univ]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (card_filter_le _ _).trans_eq card_univ) (Nat.cast_nonneg _)) hlam)
  linarith

/-- **Dyadic-prefix Lindsey bound for a two-party comparison gate on `IP₂(m)`**:
for every `m : ℕ` and arbitrary `u, v : BitString m → ℝ`,
`|∑ x y, signVal (x ⬝ᵥ y) * 1[0 ≤ u x + v y]| ≤ (m / √2) * 2 ^ m * √(2 ^ m) + 2 ^ m`. -/
theorem abs_sum_signVal_dotProduct_mul_gt_le {m : ℕ} (u v : BitString m → ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : (univ : Finset (BitString 0)) = {Fin.elim0} := by
      ext x
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    simp only [huniv, sum_singleton, dotProduct, univ_eq_empty, sum_empty, Nat.cast_zero, zero_mul,
      zero_div, pow_zero, zero_add]
    change |signVal false * ((decide (0 ≤ u Fin.elim0 + v Fin.elim0)).toNat : ℝ)| ≤ 1
    rw [signVal_false, one_mul]
    cases decide (0 ≤ u Fin.elim0 + v Fin.elim0) <;> norm_num
  let M : Matrix (BitString m) (BitString m) ℝ := fun x y => signVal (x ⬝ᵥ y)
  have hcard : Fintype.card (BitString m) = 2 ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hclog : Nat.clog 2 (Fintype.card (BitString m)) = m := by
    rw [hcard, Nat.clog_pow 2 m one_lt_two]
  have hM (A B : Finset (BitString m)) :
      |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ √((2 : ℝ) ^ m) * √((A.card : ℝ) * (B.card : ℝ)) := by
    have hsq := BitString.sq_sum_signVal_dotProduct_le A B
    rw [Fintype.card_fin] at hsq
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  have hAcap (rk : BitString m ≃ Fin (Fintype.card (BitString m)))
      (j : Fin (Nat.clog 2 (Fintype.card (BitString m)))) :
      (#(univ.filter fun x : BitString m => ((rk x).val / 2 ^ j.val) % 2 = 0) : ℝ) ≤
        ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hbij : #(univ.filter fun x : BitString m => ((rk x).val / 2 ^ j.val) % 2 = 0) =
        #(univ.filter fun a : Fin (2 ^ m) => (a.val / 2 ^ j.val) % 2 = 0) :=
      Finset.card_bij (fun x _ => finCongr hcard (rk x))
        (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => rk.injective ((finCongr hcard).injective h))
        (fun a ha => ⟨rk.symm ((finCongr hcard).symm a),
          mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp ha).2⟩, by simp⟩)
    rw [hbij, card_fin_two_pow_div_mod_zero ⟨j.val, j.isLt.trans_eq hclog⟩]
  have hcore := abs_sum_mul_halfspace_core M (Real.sqrt_nonneg _) hM u v hAcap (Nat.cast_nonneg _)
  rw [hclog, hcard] at hcore
  have hfull :
      |∑ x : BitString m, ∑ y ∈ univ.filter (fun y : BitString m => ∀ x, 0 ≤ u x + v y),
          M x y| ≤ (2 : ℝ) ^ m := by
    rw [Finset.sum_comm, sum_congr rfl fun y _ =>
      (by simpa only [M, dotProduct_comm] using sum_signVal_dotProduct_row m y :
        (∑ x : BitString m, M x y) = if y = 0 then (2 : ℝ) ^ m else 0),
      Finset.sum_ite_eq']
    split_ifs
    · rw [abs_of_pos (by positivity)]
    · rw [abs_zero]
      positivity
  have hsqrt_eq :
      √((2 : ℝ) ^ m) * √(((2 ^ (m - 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)) =
        (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 := by
    have h2 : ((2 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ m / 2 := by
      have : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      cast_linarith
    have hsq2 : (2 : ℝ) ^ m / 2 * ((2 ^ m : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 / 2 := by
      push_cast
      ring
    rw [h2, hsq2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [mul_assoc, hsqrt_eq] at hcore
  have hassoc : (m : ℝ) * ((2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2) =
      (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 := by ring
  linarith

/-- Signed `±1` correlation bound for any two-party comparison gate on `IP₂(m)` (all `m : ℕ`). -/
theorem abs_sum_signVal_dotProduct_mul_signVal_gt_le {m : ℕ} (u v : BitString m → ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (decide (0 ≤ u x + v y))| ≤
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m := by
  have h1 := abs_sum_signVal_dotProduct_mul_signVal_le fun x y => decide (0 ≤ u x + v y)
  have h2 := abs_sum_signVal_dotProduct_mul_gt_le u v
  have hsqrt2 : (2 : ℝ) / √2 = √2 := by
    have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne']; linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2gt : 2 * ((m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m) =
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 2 * (2 : ℝ) ^ m := by
    rw [show 2 * ((m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m) =
      (2 / √2) * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 2 * (2 : ℝ) ^ m by ring, hsqrt2]
  linarith

/-- **Single arbitrary real-weight LTF correlation bound on `IP₂(m + m)`** via the dyadic-prefix
Lindsey lemma (`abs_sum_signVal_dotProduct_mul_signVal_gt_le`), holding for all `m : ℕ`. -/
theorem abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le {m : ℕ}
    (w_real : Fin (m + m) → ℝ) (θ_real : ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (ltfEval w_real θ_real (Fin.append x y))| ≤
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m := by
  let u : BitString m → ℝ := fun x =>
    ∑ a : Fin m, w_real (Fin.castAdd m a) * ((x a).toNat : ℝ)
  let v : BitString m → ℝ := fun y =>
    (∑ b : Fin m, w_real (Fin.natAdd m b) * ((y b).toNat : ℝ)) - θ_real
  have heval (x y : BitString m) :
      ltfEval w_real θ_real (Fin.append x y) = decide (0 ≤ u x + v y) := by
    simp only [ltfEval, u, v, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩
  simp_rw [heval]
  exact abs_sum_signVal_dotProduct_mul_signVal_gt_le u v

/-- Shared exact/high-agreement `MAJ ∘ GT` arithmetic lower bound on `IP₂(m)`. -/
private theorem sqrt_two_pow_le_intLtf_gt_of_scaled {m W : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (h2m : 2 * c ≤ (2 : ℝ) ^ m)
    (hdiv2m : (2 : ℝ) ^ m / c - 1 ≤ (W : ℝ) * (√2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4)) :
    √((2 : ℝ) ^ m) / (2 * c * ((m : ℝ) + 2)) ≤ (W : ℝ) := by
  have hc_pos : 0 < c := by linarith
  by_cases h4c : 4 * c ≤ (2 : ℝ) ^ m
  · have hsqrt_ge : (2 : ℝ) ≤ √((2 : ℝ) ^ m) := Real.le_sqrt_of_sq_le (by linarith)
    have hsq : √((2 : ℝ) ^ m) * √((2 : ℝ) ^ m) = (2 : ℝ) ^ m := Real.mul_self_sqrt (by positivity)
    have hsqrt2_lt : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hfac : √2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4 ≤ (3 / 2 * (m : ℝ) + 2) * √((2 : ℝ) ^ m) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrt2_lt.le (Nat.cast_nonneg m))
        (Real.sqrt_nonneg ((2 : ℝ) ^ m))
      linarith
    have hlin : (3 / (4 * c)) * (2 : ℝ) ^ m ≤ (W : ℝ) * (√2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m / (4 * c) := (one_le_div (by positivity)).mpr h4c
      have : (3 / (4 * c)) * (2 : ℝ) ^ m = (2 : ℝ) ^ m / c - (2 : ℝ) ^ m / (4 * c) := by
        field_simp [hc_pos.ne']; ring
      linarith
    have hmain : (3 / (4 * c)) * (√((2 : ℝ) ^ m) * √((2 : ℝ) ^ m)) ≤
        (W : ℝ) * ((3 / 2 * (m : ℝ) + 2) * √((2 : ℝ) ^ m)) :=
      calc (3 / (4 * c)) * (√((2 : ℝ) ^ m) * √((2 : ℝ) ^ m))
          = (3 / (4 * c)) * (2 : ℝ) ^ m := by rw [hsq]
        _ ≤ (W : ℝ) * (√2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4) := hlin
        _ ≤ (W : ℝ) * ((3 / 2 * (m : ℝ) + 2) * √((2 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) W)
    have hcancel : (3 / (4 * c)) * √((2 : ℝ) ^ m) ≤ (W : ℝ) * (3 / 2 * (m : ℝ) + 2) := by
      nlinarith [show (0 : ℝ) < √((2 : ℝ) ^ m) by positivity]
    rw [div_le_iff₀ (by positivity)]
    have h4c_mul : 3 * √((2 : ℝ) ^ m) ≤ (W : ℝ) * (4 * c * (3 / 2 * (m : ℝ) + 2)) := by
      have := mul_le_mul_of_nonneg_left hcancel (show (0 : ℝ) ≤ 4 * c by positivity)
      have h1 : 4 * c * (3 / (4 * c) * √((2 : ℝ) ^ m)) = 3 * √((2 : ℝ) ^ m) := by
        field_simp [hc_pos.ne']
      linarith
    nlinarith [show (0 : ℝ) ≤ (W : ℝ) * c * (m : ℝ) by positivity,
      show (0 : ℝ) ≤ (W : ℝ) * c by positivity]
  · have hlt4c : (2 : ℝ) ^ m < 4 * c := not_le.mp h4c
    have hWpos : 1 ≤ W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, Nat.cast_zero, zero_mul] at hdiv2m
      have : (2 : ℝ) ≤ (2 : ℝ) ^ m / c := (le_div_iff₀ hc_pos).mpr h2m
      linarith
    have h1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
    refine le_trans ((div_le_one (by positivity)).mpr ?_) h1
    exact le_of_sq_le_sq (by
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow]
      have hc2 : c ≤ c ^ 2 := by nlinarith
      have hm2 : (4 : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith) (by positivity)

/-- **High-agreement `MAJ ∘ GT` lower bound on `IP₂(m)`** (sharp `m ≥ 2`): any signed integer-weight
top threshold gate over two-party comparison gates `decide (0 ≤ u_j x + v_j y)` disagreeing with
`x ⬝ᵥ y` on at most a `1 / (4 * (W_top + 1))` fraction of inputs satisfies
`√(2 ^ m) / (4 * (m + 2)) ≤ W_top`. Sharp at `m = 2`: for `m = 1`, the constant-`false` gate
(`W_top = 0`) disagrees on `1` of `4` inputs (`1 * 4 ≤ 4`). -/
theorem sqrt_two_pow_le_intLtf_gt_dotProduct_approx {m t : ℕ} (hm : 2 ≤ m)
    (c : Fin t → ℤ) (θ : ℤ) (u v : Fin t → BitString m → ℝ)
    (hE : #(univ.filter fun p : BitString m × BitString m =>
        intLtfEval c θ (fun j => decide (0 ≤ u j p.1 + v j p.2)) ≠ p.1 ⬝ᵥ p.2) *
          (4 * ((∑ j : Fin t, (c j).natAbs) + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (4 * ((m : ℝ) + 2)) ≤ ((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) := by
  have hdisc := signed_top_discriminator_ip2 c θ (fun j x y => decide (0 ≤ u j x + v j y))
    (√2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m)
    (fun j => abs_sum_signVal_dotProduct_mul_signVal_gt_le (u j) (v j))
  have hE_half : 2 * (((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) + 1) *
      (#(univ.filter fun p : BitString m × BitString m =>
        intLtfEval c θ (fun j => decide (0 ≤ u j p.1 + v j p.2)) ≠ p.1 ⬝ᵥ p.2) : ℝ) ≤
      (2 : ℝ) ^ (2 * m) / 2 := by cast_linarith [hE]
  have h2m2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
  rw [h2m2] at hdisc hE_half
  have h2m : 2 * (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hm
    cast_linarith [this]
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    sqrt_two_pow_le_intLtf_gt_of_scaled (W := ∑ j : Fin t, (c j).natAbs) (c := 2) (by norm_num) h2m
      (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])

/-- **Exact `MAJ ∘ GT` lower bound on `IP₂(m)`** (sharp `m ≥ 1`): any signed integer-weight top
threshold gate over two-party comparison gates computing `x ⬝ᵥ y` satisfies
`√(2 ^ m) / (2 * (m + 2)) ≤ W_top`. Sharp at `m = 1`: `IP₂(0)` is constant `false` (`W_top = 0`). -/
theorem sqrt_two_pow_le_intLtf_gt_dotProduct {m t : ℕ} (hm : 1 ≤ m)
    (c : Fin t → ℤ) (θ : ℤ) (u v : Fin t → BitString m → ℝ)
    (h : ∀ x y : BitString m,
      intLtfEval c θ (fun j => decide (0 ≤ u j x + v j y)) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤ ((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) := by
  have hE0 : #(univ.filter fun p : BitString m × BitString m =>
      intLtfEval c θ (fun j => decide (0 ≤ u j p.1 + v j p.2)) ≠ p.1 ⬝ᵥ p.2) = 0 := by
    simp only [h, ne_eq, not_true_eq_false, filter_false, card_empty]
  have hdisc := signed_top_discriminator_ip2 c θ (fun j x y => decide (0 ≤ u j x + v j y))
    (√2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m)
    (fun j => abs_sum_signVal_dotProduct_mul_signVal_gt_le (u j) (v j))
  rw [hE0, Nat.cast_zero, mul_zero, sub_zero, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by
    rw [two_mul, pow_add]] at hdisc
  have h2m : 2 * (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ≤ 2 ^ m := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hm
    cast_linarith [this]
  simpa only [mul_one] using
    sqrt_two_pow_le_intLtf_gt_of_scaled (W := ∑ j : Fin t, (c j).natAbs) (c := 1) le_rfl h2m
      (by rw [div_one]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])

private theorem majOfThrGate_eval_eq_intLtf_gt {m : ℕ} (C : MajOfThrGate (m + m))
    (x y : BitString m) :
    C.eval (Fin.append x y) =
      intLtfEval C.topWeight C.topThreshold fun j =>
        decide (0 ≤ (∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ)) +
          ((∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) -
            C.bottomThreshold j)) := by
  simp only [MajOfThrGate.eval, ltfEval]
  congr 1; funext j
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  constructor <;> intro h <;> linarith

/-- **High-agreement `MAJ ∘ THR` lower bound on `IP₂(m + m)`** (sharp `m ≥ 2`):
for every `m ≥ 2` and every `MajOfThrGate (m + m)` with unrestricted bottom real weights and
gate count disagreeing with `x ⬝ᵥ y` on at most `2 ^ (2 * m) / (4 * (W_top + 1))` inputs,
`√(2 ^ m) / (4 * (m + 2)) ≤ C.topWeightL1`. -/
theorem sqrt_two_pow_le_majOfThr_dotProduct_approx {m : ℕ} (hm : 2 ≤ m)
    (C : MajOfThrGate (m + m))
    (hE : #(univ.filter fun p : BitString m × BitString m =>
        C.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (4 * ((m : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) :=
  sqrt_two_pow_le_intLtf_gt_dotProduct_approx hm C.topWeight C.topThreshold
    (fun j x => ∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ))
    (fun j y => (∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) -
      C.bottomThreshold j)
    (by simpa only [MajOfThrGate.topWeightL1, majOfThrGate_eval_eq_intLtf_gt] using hE)

/-- **Exact `MAJ ∘ THR` lower bound on `IP₂(m + m)`** (sharp `m ≥ 1`):
for every `m ≥ 1` and every `MajOfThrGate (m + m)` computing `x ⬝ᵥ y`,
`√(2 ^ m) / (2 * (m + 2)) ≤ C.topWeightL1`. -/
theorem sqrt_two_pow_le_majOfThr_dotProduct {m : ℕ} (hm : 1 ≤ m)
    (C : MajOfThrGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) :=
  sqrt_two_pow_le_intLtf_gt_dotProduct hm C.topWeight C.topThreshold
    (fun j x => ∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ))
    (fun j y => (∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) -
      C.bottomThreshold j)
    fun x y => by rw [← majOfThrGate_eval_eq_intLtf_gt, h x y]

/-! ### 5. Unconditional `2 ^ (m / 2)` lower bound for `THR_∞ ∘ AND` -/

private theorem literalTermEval_append {m : ℕ} (P N : Finset (Fin (m + m)))
    (x y : BitString m) :
    literalTermEval P N (Fin.append x y) =
      (literalTermEval (univ.filter fun a : Fin m => Fin.castAdd m a ∈ P)
          (univ.filter fun a : Fin m => Fin.castAdd m a ∈ N) x &&
       literalTermEval (univ.filter fun b : Fin m => Fin.natAdd m b ∈ P)
          (univ.filter fun b : Fin m => Fin.natAdd m b ∈ N) y) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [literalTermEval, decide_eq_true_eq, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hP, hN⟩
    exact ⟨⟨fun a ha => by simpa only [Fin.append_left] using hP (Fin.castAdd m a) ha,
        fun a ha => by simpa only [Fin.append_left] using hN (Fin.castAdd m a) ha⟩,
      ⟨fun b hb => by simpa only [Fin.append_right] using hP (Fin.natAdd m b) hb,
        fun b hb => by simpa only [Fin.append_right] using hN (Fin.natAdd m b) hb⟩⟩
  · rintro ⟨⟨hPx, hNx⟩, ⟨hPy, hNy⟩⟩
    exact ⟨fun c => Fin.addCases
        (fun a hc => by rw [Fin.append_left]; exact hPx a hc)
        (fun b hc => by rw [Fin.append_right]; exact hPy b hc) c,
      fun c => Fin.addCases
        (fun a hc => by rw [Fin.append_left]; exact hNx a hc)
        (fun b hc => by rw [Fin.append_right]; exact hNy b hc) c⟩

/-- **Sign-rank upper bound for `THR_∞ ∘ AND`**: every `t`-term `ThrOfAndGate (m + m)` has
sign-rank at most `t + 1`. -/
theorem signRank_thrOfAnd_le {m : ℕ} (C : ThrOfAndGate (m + m)) :
    Communication.signRank (fun x y : BitString m => C.eval (Fin.append x y)) ≤
      C.termCount + 1 := by
  refine (Communication.signRank_le_of_realThreshold C.weight C.threshold
    fun r x y => literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y)).trans ?_
  rw [Nat.add_comm]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ r : Fin C.termCount,
        (Communication.communicationMatrix ℝ fun x y : BitString m =>
          literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y)).rank
      ≤ ∑ _r : Fin C.termCount, 1 := sum_le_sum fun r _ => by
        have houter : Communication.communicationMatrix ℝ (fun x y : BitString m =>
            literalTermEval (C.posLits r) (C.negLits r) (Fin.append x y)) =
            Matrix.vecMulVec
              (fun x : BitString m => if literalTermEval
                (univ.filter fun a : Fin m => Fin.castAdd m a ∈ C.posLits r)
                (univ.filter fun a : Fin m => Fin.castAdd m a ∈ C.negLits r) x
                then (1 : ℝ) else 0)
              (fun y : BitString m => if literalTermEval
                (univ.filter fun b : Fin m => Fin.natAdd m b ∈ C.posLits r)
                (univ.filter fun b : Fin m => Fin.natAdd m b ∈ C.negLits r) y
                then (1 : ℝ) else 0) := by
          ext x y
          simp only [Communication.communicationMatrix_apply, Matrix.vecMulVec_apply,
            literalTermEval_append]
          cases literalTermEval (univ.filter fun a : Fin m => Fin.castAdd m a ∈ C.posLits r)
            (univ.filter fun a : Fin m => Fin.castAdd m a ∈ C.negLits r) x <;>
          cases literalTermEval (univ.filter fun b : Fin m => Fin.natAdd m b ∈ C.posLits r)
            (univ.filter fun b : Fin m => Fin.natAdd m b ∈ C.negLits r) y <;> norm_num
        exact houter ▸ Matrix.rank_vecMulVec_le _ _
    _ = C.termCount := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **Forster sign-rank lower bound for `THR_∞ ∘ AND` on `IP₂(m + m)`** [Forster2002]:
for every `m : ℕ`, any `ThrOfAndGate (m + m)` computing `x ⬝ᵥ y` obeys
`2 ^ m ≤ (C.termCount + 1) ^ 2`. -/
theorem two_pow_le_thrOfAnd_dotProduct_succ_sq {m : ℕ} (C : ThrOfAndGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ (C.termCount + 1) ^ 2 := by
  have hsr := signRank_thrOfAnd_le C
  rw [show (fun x y : BitString m => C.eval (Fin.append x y)) = fun x y => x ⬝ᵥ y from
    funext fun x => funext fun y => h x y] at hsr
  have hforster := Communication.two_pow_card_le_signRank_dotProduct_sq (ι := Fin m)
  rw [Fintype.card_fin] at hforster
  exact hforster.trans (Nat.pow_le_pow_left hsr 2)

/-! ### 6. `Cslib.Language.innerProduct ∈ P` and unconditional separations -/

private theorem countP_range_testBit_zero :
    ∀ n : ℕ, (List.range n).countP (fun i => i.testBit 0) = n / 2
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.countP_append, countP_range_testBit_zero n, List.countP_singleton,
        Nat.testBit_zero]
      split_ifs with h
      · have : n % 2 = 1 := by simpa using h
        omega
      · have : n % 2 ≠ 1 := by simpa using h
        omega

private theorem dotProduct_eq_countP_testBit_zero :
    ∀ {k : ℕ} (a b : BitString k),
      a ⬝ᵥ b = ((List.range k).countP fun i =>
        if hi : i < k then a ⟨i, hi⟩ && b ⟨i, hi⟩ else false).testBit 0
  | 0, _, _ => by
      simp only [dotProduct, univ_eq_empty, sum_empty, List.range_zero, List.countP_nil]; rfl
  | k + 1, a, b => by
      rw [dotProduct, Fin.sum_univ_castSucc, List.range_succ, List.countP_append,
        List.countP_singleton]
      have hprefix :
          (List.range k).countP (fun i =>
            if hi : i < k + 1 then a ⟨i, hi⟩ && b ⟨i, hi⟩ else false) =
          (List.range k).countP (fun i =>
            if hi : i < k then a (⟨i, hi⟩ : Fin k).castSucc && b (⟨i, hi⟩ : Fin k).castSucc
            else false) :=
        List.countP_congr fun i hi => by
          have hik : i < k := List.mem_range.mp hi
          simp only [hik, Nat.lt_succ_of_lt hik, dite_true, Fin.castSucc_mk]
      rw [hprefix, show (∑ i : Fin k, a i.castSucc * b i.castSucc) = _ from
        dotProduct_eq_countP_testBit_zero (fun i : Fin k => a i.castSucc)
          (fun i : Fin k => b i.castSucc)]
      simp only [Nat.lt_succ_self, dite_true, Fin.last, Bool.add_eq_xor, Bool.mul_eq_and,
        Nat.testBit_zero]
      set c := List.countP (fun i =>
        if hi : i < k then a (⟨i, hi⟩ : Fin k).castSucc && b (⟨i, hi⟩ : Fin k).castSucc
        else false) (List.range k)
      cases a ⟨k, Nat.lt_succ_self k⟩ <;> cases b ⟨k, Nat.lt_succ_self k⟩ <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp [hc, Nat.add_mod]

/-- **`Cslib.Language.innerProduct ∈ P encBits`**: the canonical unmarked binary inner-product
language is decidable in polynomial time on a multi-tape Turing machine. -/
theorem innerProduct_mem_P :
    (Cslib.Language.innerProduct : Set (List Bool)) ∈ Complexity.P encBits := by
  let f (w : List Bool) : Bool :=
    !(w.length.testBit 0) &&
      ((List.range (w.length / 2)).countP fun i =>
        w.getD i false && w.getD (w.length / 2 + i) false).testBit 0
  have hdiv2 : ComputableInPolyTime (fun w : List Bool => w.length / 2) encBits encUnary := by
    have h : ComputableInPolyTime
        (fun w : List Bool => (List.range w.length).countP fun i => i.testBit 0)
        encBits encUnary := by
      polytime
    simpa only [countP_range_testBit_zero] using h
  refine ⟨f, by dsimp only [f]; polytime, fun w => ?_⟩
  have heven : (!w.length.testBit 0) = true ↔ w.length % 2 = 0 := by
    rw [Nat.testBit_zero]
    by_cases h1 : w.length % 2 = 1
    · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, false_iff]; omega
    · simp only [h1, decide_false, Bool.not_false, true_iff]; omega
  by_cases hpar : w.length % 2 = 0
  · let m := w.length / 2
    let a : BitString m := fun i => w.getD i.val false
    let b : BitString m := fun i => w.getD (m + i.val) false
    have hw : w = List.ofFn a ++ List.ofFn b := by
      apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn, m]; omega
      · intro i h₁ h₂
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
          simp only [a, List.getD, List.getElem?_eq_getElem h₁, Option.getD_some]
        · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
          have hlt : m + (i - m) < w.length := by omega
          simp only [b, List.length_ofFn, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          congr 1; omega
    have hdot : a ⬝ᵥ b = ((List.range m).countP fun i =>
        w.getD i false && w.getD (m + i) false).testBit 0 := by
      rw [dotProduct_eq_countP_testBit_zero]
      congr 1
      refine List.countP_congr fun i hi => by simp [a, b, List.mem_range.mp hi]
    conv_lhs => rw [hw]
    change List.ofFn a ++ List.ofFn b ∈ Cslib.Language.innerProduct ↔ f w = true
    rw [Cslib.Language.ofFn_append_mem_innerProduct_iff, hdot]
    simp only [f, heven.mpr hpar, Bool.true_and, m]
  · have hfalse : (!w.length.testBit 0) = false := by
      cases hb : (!w.length.testBit 0)
      · rfl
      · exact absurd (heven.mp hb) hpar
    simp only [f, hfalse, Bool.false_and, Bool.false_eq_true, iff_false]
    exact fun h => hpar (show w ∈ Cslib.Language.innerProduct from h).1

/-- **`Cslib.Language.innerProduct ∉ MAJ ∘ THR`**: no polynomially bounded top `ℓ₁`-weight
`MAJ ∘ THR` family (even with unrestricted bottom real weights and gate count) decides
`Cslib.Language.innerProduct`. -/
theorem innerProduct_notMem_majOfThrClass : Cslib.Language.innerProduct ∉ MajOfThrClass := by
  rintro ⟨s, hs, hC⟩
  have hpoly : PolynomiallyBounded (fun n => (2 * (n / 2 + 2) * s n) ^ 2) := by
    have hdiv : PolynomiallyBounded (fun n => n / 2) :=
      PolynomiallyBounded.id.mono (Eventually.of_forall fun n => Nat.div_le_self n 2)
    fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpoly.eventually_lt_two_pow_div (m := 2) (by decide))
  let m := max N 1
  obtain ⟨C, hW, heval⟩ := hC (m + m)
  have hcomp (x y : BitString m) : C.eval (Fin.append x y) = x ⬝ᵥ y := by
    have hlist : List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := List.ofFn_fin_append x y
    exact Bool.eq_iff_iff.mpr ((heval (Fin.append x y)).symm.trans
      (hlist ▸ Cslib.Language.ofFn_append_mem_innerProduct_iff x y))
  have hlb := sqrt_two_pow_le_majOfThr_dotProduct (by omega : 1 ≤ m) C hcomp
  have hmul : √((2 : ℝ) ^ m) ≤ ((2 * (m + 2) * s (m + m) : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hlb
    cast_nlinarith [hW, hlb]
  have hsq : (2 : ℝ) ^ m ≤ (((2 * (m + 2) * s (m + m)) ^ 2 : ℕ) : ℝ) := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg ((2 : ℝ) ^ m)]) hmul
    rw [Real.sq_sqrt (by positivity)] at this
    simpa only [Nat.cast_pow] using this
  have hnat : 2 ^ m ≤ (2 * (m + 2) * s (m + m)) ^ 2 := by exact_mod_cast hsq
  have hub := hN (m + m) (by omega)
  rw [show (m + m) / 2 = m by omega] at hub
  omega

/-- **`Cslib.Language.innerProduct ∉ THR_∞ ∘ AND`**: no polynomially sparse unrestricted-degree
real literal PTF family decides `Cslib.Language.innerProduct`. -/
theorem innerProduct_notMem_thrOfAndClass : Cslib.Language.innerProduct ∉ ThrOfAndClass := by
  rintro ⟨s, hs, hC⟩
  have hsq : PolynomiallyBounded (fun n => (s n + 1) ^ 2) := by fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsq.eventually_lt_two_pow_div (m := 2) (by decide))
  obtain ⟨C, ht, heval⟩ := hC (N + N)
  have hcomp (x y : BitString N) : C.eval (Fin.append x y) = x ⬝ᵥ y :=
    Bool.eq_iff_iff.mpr ((heval (Fin.append x y)).symm.trans
      ((List.ofFn_fin_append x y) ▸ Cslib.Language.ofFn_append_mem_innerProduct_iff x y))
  have hlb := two_pow_le_thrOfAnd_dotProduct_succ_sq C hcomp
  have hub := hN (N + N) (by omega)
  rw [show (N + N) / 2 = N by omega] at hub
  have hmono : (C.termCount + 1) ^ 2 ≤ (s (N + N) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- **`P ⊄ MAJ ∘ THR`**. -/
theorem P_not_subset_majOfThrClass : ¬ Complexity.P encBits ⊆ MajOfThrClass :=
  fun h => innerProduct_notMem_majOfThrClass (h innerProduct_mem_P)

/-- **`P ⊄ THR_∞ ∘ AND`**. -/
theorem P_not_subset_thrOfAndClass : ¬ Complexity.P encBits ⊆ ThrOfAndClass :=
  fun h => innerProduct_notMem_thrOfAndClass (h innerProduct_mem_P)

end Cslib.Circuits.Boolean.WeightedThreshold
