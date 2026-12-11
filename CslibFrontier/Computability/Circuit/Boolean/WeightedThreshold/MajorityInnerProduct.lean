/-
Copyright (c) 2026 Swarat Chaudhuri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Computability.Languages.InnerProduct
public import Cslib.Computability.Languages.Slice
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Computability.Complexity.Classes.P.Slices
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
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

Unconditional all-`n` exponential lower bounds and complexity separations on inner product modulo 2
for three classical depth-two threshold circuit classes:

1. **`MAJ ∘ MAJ_W` (Hajnal–Maass–Pudlák–Szegedy–Turán 1993 [HMPST1993]):** Combining the
   unconditional signed-top discriminator lemma
   (`Cslib.sub_le_sum_sum_natAbs_mul_of_intThreshold_disagree`) with a fiber-wise Lindsey bound
   over `2 W_X + 1` integer partial-sum fibers gives exact (`m ≥ 1`) and
   `(1 - 1 / (4 (W_top + 1)))`-agreement (`m ≥ 2`) lower bounds
   `W_top ≥ √(2 ^ m) / (4 √(2 m + 1))` and `W_top ≥ √(2 ^ m) / (8 √(2 m + 1))` for unit-weight
   bottom gates (`W ≤ m`).
2. **`MAJ ∘ THR` with unrestricted bottom real weights and gate count (Goldmann–Håstad–Razborov
   1992 [GoldmannHastadRazborov1992] / Forster 2002 [Forster2002]):** Sorting `X` via `Tuple.sort`
   turns every two-party comparison predicate `0 ≤ u x + v y` into a Ferrers relation
   `rk x < cut y`; partitioning `{(a, b) | a < b}` by the most significant differing bit gives the
   dyadic-prefix Lindsey lemma (`abs_sum_mul_halfspace_le`, `abs_sum_signVal_dotProduct_mul_gt_le`,
   `abs_sum_signVal_dotProduct_mul_signVal_gt_le`), bounding the correlation of every real-weight
   LTF with `IP₂(m)` by `√2 * m * 2 ^ m * √(2 ^ m) + 3 * 2 ^ m`
   (`abs_sum_signVal_dotProduct_mul_signVal_ltfEval_le`). This yields the sharp lower bounds
   `√(2 ^ m) / (2 * (m + 2)) ≤ W_top` (exact, `m ≥ 1`),
   `√(2 ^ m) / (4 * (m + 2)) ≤ W_top` (`(1 - 1 / (4 (W_top + 1)))`-agreement, `m ≥ 2`), and the
   all-`n` transfer `√(2 ^ (n / 2)) / (4 * (n / 2 + 2)) ≤ W_top` (`n ≥ 4`).
3. **All-`n` complexity separations (`P ⊄ MAJ ∘ THR`, `P ⊄ THR_∞ ∘ AND`):** The padded
   inner-product language `ip2Lang := Language.ofSlices ip2Slice` lies in
   `Cslib.Complexity.P encBits`, separating `P` from `MajOfThrClass` (hence `MajOfMajClass`) and
   `ThrOfAndClass`, alongside non-membership of canonical `Cslib.Language.innerProduct`. Concrete
   positive membership witnesses (`firstBitLang_mem_majOfMajClass`,
   `firstBitLang_mem_thrOfAndClass`) confirm non-vacuity of the circuit classes on an input-reading
   language. Here the top `MAJ` gate is measured by its signed `ℓ₁`-weight (equivalently unweighted
   fan-in / top wire multiplicity) `W_top := ∑ j, (c j).natAbs`; unrestricted exponential top
   weights (`THR ∘ THR`) remain open and are kept distinct.
4. **`THR_∞ ∘ AND` (unrestricted-degree sparse real PTFs, Forster 2002 [Forster2002]):** Splitting
   each literal conjunction across `x ‖ y` and shifting by half the smallest negative margin gives
   an explicit rank-`(t + 1)` matrix factorization sign-representing the circuit, so
   `signRank ≤ t + 1` and Forster's bound gives `2 ^ m ≤ (t + 1) ^ 2` for every `m : ℕ` (and
   `2 ^ (n / 2) ≤ (t + 1) ^ 2` for `ip2Slice n`), yielding `P ⊄ ThrOfAndClass`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfMajGate`: depth-two signed integer-weight
  threshold circuit (`MAJ ∘ MAJ`).
* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfThrGate`: depth-two signed integer-weight top gate
  over arbitrary real-weight bottom LTFs (`MAJ ∘ THR`).
* `Cslib.Circuits.Boolean.WeightedThreshold.literalTermEval`: literal conjunction evaluator.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfAndGate`: depth-two arbitrary real-weight
  threshold gate over literal conjunctions (`THR_∞ ∘ AND`).
* `Cslib.Circuits.Boolean.WeightedThreshold.ip2Slice`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ip2Lang`: padded inner product modulo 2 on every input
  length `n`.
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
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_sum_signVal_dotProduct_mul_intLtfEval_le`:
  integer-weight fiber Lindsey bound on `BitString (m + m)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfMaj_dotProduct_topWeightL1_ge`,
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
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfThr_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_div_two_le_majOfThr_ip2Slice_approx`:
  sharp `√(2 ^ m) / (4 * (m + 2))` and `√(2 ^ m) / (2 * (m + 2))` exponential lower bounds for
  `MAJ ∘ GT` and `MAJ ∘ THR` (and all-`n` `ip2Slice` transfer).
* `Cslib.Circuits.Boolean.WeightedThreshold.signRank_thrOfAnd_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_thrOfAnd_dotProduct_succ_sq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_div_two_le_thrOfAnd_ip2Slice_succ_sq`:
  sign-rank upper bound and exact all-`n` `2 ^ ⌊n / 2⌋ ≤ (t + 1) ^ 2` lower bound for
  `THR_∞ ∘ AND`.
* `Cslib.Circuits.Boolean.WeightedThreshold.ip2Lang_mem_P`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ip2Lang_notMem_majOfThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ip2Lang_notMem_thrOfAndClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ofFn_mem_innerProduct_iff_ip2Slice`,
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

/-! ### 1. Depth-two circuit models and padded inner product -/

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
  congr 1
  funext j
  rw [interpretation_eq_ltfEval, ltfEval, ltfEval]
  congr 1
  have hsum :
      (∑ b : Fin (bottom j).arity, (bottom j).weight b * ((z (args j b)).toNat : ℝ)) =
        ∑ a : Fin n,
          (∑ b : Fin (bottom j).arity with args j b = a, (bottom j).weight b) *
            ((z a).toNat : ℝ) := by
    calc
      (∑ b : Fin (bottom j).arity, (bottom j).weight b * ((z (args j b)).toNat : ℝ))
        = ∑ a : Fin n, ∑ b : Fin (bottom j).arity with args j b = a,
            (bottom j).weight b * ((z (args j b)).toNat : ℝ) := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
      _ = ∑ a : Fin n, ∑ b : Fin (bottom j).arity with args j b = a,
            (bottom j).weight b * ((z a).toNat : ℝ) :=
            sum_congr rfl fun a _ => sum_congr rfl fun b hb => by
              rw [(mem_filter.mp hb).2]
      _ = _ := sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  rw [hsum]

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

/-- Padded inner product modulo 2 on `n` bits: inner product of the first `n / 2` bits with the
next `n / 2` bits (ignoring the last bit when `n` is odd). -/
@[expose]
def ip2Slice (n : ℕ) (z : BitString n) : Bool :=
  (fun i : Fin (n / 2) => z ⟨i.val, by omega⟩) ⬝ᵥ
    (fun i : Fin (n / 2) => z ⟨n / 2 + i.val, by omega⟩)

/-- The padded inner-product language on `List Bool`. -/
@[expose]
def ip2Lang : Set (List Bool) :=
  Language.ofSlices ip2Slice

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
    refine ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, ?_, ?_, fun x => ?_⟩
    · simp only [MajOfMajGate.topWeightL1, univ_eq_empty, sum_empty, Nat.zero_le]
    · simp only [MajOfMajGate.maxBottomWeightL1, univ_eq_empty, Finset.sup_empty]
      exact Nat.zero_le 1
    · simp [firstBitLang, MajOfMajGate.eval, intLtfEval]
  | succ k =>
    refine ⟨⟨1, fun _ => 1, 1, fun _ i => if i = 0 then 1 else 0, fun _ => 1⟩, ?_, ?_, fun x => ?_⟩
    · simp only [MajOfMajGate.topWeightL1, Fin.sum_univ_one, Int.natAbs_one, le_rfl]
    · simp only [MajOfMajGate.maxBottomWeightL1, Finset.sup_le_iff, mem_univ, forall_const]
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero]
    · simp only [firstBitLang, Set.mem_ofPred_eq, List.ofFn_succ, List.headD_cons,
        MajOfMajGate.eval, intLtfEval, one_mul, Fin.sum_univ_succ, ite_true,
        Fin.succ_ne_zero, ite_false, zero_mul, sum_const_zero, add_zero]
      cases x 0 <;> decide

/-- `firstBitLang ∈ THR_∞ ∘ AND`: checked non-vacuity witness for `ThrOfAndClass`. -/
theorem firstBitLang_mem_thrOfAndClass : firstBitLang ∈ ThrOfAndClass := by
  refine ⟨fun _ => 1, by fun_prop, fun n => ?_⟩
  cases n with
  | zero =>
    refine ⟨⟨0, Fin.elim0, 1, Fin.elim0, Fin.elim0⟩, Nat.zero_le 1, fun x => ?_⟩
    simp [firstBitLang, ThrOfAndGate.eval, ltfEval]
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

/-- Exact signed sum of the `m`-pair inner product modulo 2: `∑ x y, signVal (x ⬝ᵥ y) = 2 ^ m`. -/
theorem sum_signVal_dotProduct (m : ℕ) :
    (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y)) = (2 : ℝ) ^ m := by
  have hrow (x : BitString m) :
      (∑ y : BitString m, signVal (x ⬝ᵥ y)) = if x = 0 then (2 : ℝ) ^ m else 0 := by
    have h0 := BitString.sum_signVal_dotProduct_mul_signVal_dotProduct x (0 : BitString m)
    have hz (y : BitString m) : (0 : BitString m) ⬝ᵥ y = false := by
      simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; rfl
    simp only [Fintype.card_fin, hz, signVal_false, mul_one] at h0
    exact h0
  simp only [hrow, sum_ite_eq', mem_univ, ite_true]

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
  have hdecomp :
      (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y) * ((g x y).toNat : ℝ)) =
        ∑ r ∈ R, ∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (BitString m))) (t := R)
      (g := τ) (fun x _ => hτ x)]
    refine sum_congr rfl fun r _ => sum_congr rfl fun x hx => ?_
    have hrx : τ x = r := (mem_filter.mp hx).2
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [hg x y, hrx]
    cases cond r y <;> norm_num
  have hfiber (r : ι) :
      |∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y)| ≤ (2 : ℝ) ^ m * √((X r).card : ℝ) := by
    have hsq := BitString.sq_sum_signVal_dotProduct_le (X r) (Y r)
    rw [Fintype.card_fin] at hsq
    have hYcard : ((Y r).card : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : (Y r).card ≤ 2 ^ m := by
        calc
          (Y r).card ≤ (univ : Finset (BitString m)).card := card_le_card (subset_univ _)
          _ = 2 ^ m := by
            simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact_mod_cast hnat
    have hsq' :
        |∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y)| ^ 2 ≤
          ((2 : ℝ) ^ m * √((X r).card : ℝ)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc
        (∑ x ∈ X r, ∑ y ∈ Y r, signVal (x ⬝ᵥ y)) ^ 2
          ≤ ((X r).card : ℝ) * ((Y r).card : ℝ) * (2 : ℝ) ^ m := hsq
        _ ≤ ((X r).card : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hYcard (Nat.cast_nonneg _)) (by positivity)
        _ = ((2 : ℝ) ^ m) ^ 2 * ((X r).card : ℝ) := by ring
    exact le_of_sq_le_sq hsq' (by positivity)
  have hpart : (∑ r ∈ R, ((X r).card : ℝ)) = (2 : ℝ) ^ m := by
    have hnat : (∑ r ∈ R, (X r).card) = 2 ^ m := by
      calc
        (∑ r ∈ R, (X r).card) = (univ : Finset (BitString m)).card :=
          (Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := R)
            (fun x _ => hτ x)).symm
        _ = 2 ^ m := by simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hnat
  have hcs : (∑ r ∈ R, √((X r).card : ℝ)) ≤ √((R.card : ℝ) * (2 : ℝ) ^ m) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun r => √((X r).card : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hsq
    have hsum_sq : (∑ r ∈ R, √((X r).card : ℝ) ^ 2) = (2 : ℝ) ^ m := by
      calc
        (∑ r ∈ R, √((X r).card : ℝ) ^ 2) = ∑ r ∈ R, ((X r).card : ℝ) :=
          sum_congr rfl fun r _ => Real.sq_sqrt (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ m := hpart
    rw [hsum_sq] at hsq
    have hsq' : (∑ r ∈ R, √((X r).card : ℝ)) ^ 2 ≤ (√((R.card : ℝ) * (2 : ℝ) ^ m)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hsq
    exact le_of_sq_le_sq hsq' (Real.sqrt_nonneg _)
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

/-! ### 4. Theorem 3.1: Exact and high-agreement HMPST 1993 for `MAJ ∘ MAJ_W` -/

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
    have habs : (sX x).natAbs ≤ WX := by
      calc
        (sX x).natAbs ≤ ∑ a : Fin m, (w (Fin.castAdd m a) * ((x a).toNat : ℤ)).natAbs :=
          Int.natAbs_sum_le _ _
        _ ≤ ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs := sum_le_sum fun a _ => by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          simpa only [mul_one] using
            Nat.mul_le_mul_left (w (Fin.castAdd m a)).natAbs (Bool.toNat_le (x a))
    omega
  have hcard : R.card = 2 * WX + 1 := by
    simp only [R, Int.card_Icc]; omega
  have hsplit (x y : BitString m) :
      intLtfEval w θ (Fin.append x y) = decide (θ ≤ sX x + sY y) := by
    simp only [intLtfEval, sX, sY, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hb := abs_sum_signVal_dotProduct_mul_of_fiber R sX hmem
    (fun v y => decide (θ ≤ v + sY y)) (fun x y => intLtfEval w θ (Fin.append x y)) hsplit
  simpa only [hcard] using hb

/-- Signed correlation bound for an integer-weight LTF on `IP₂(m + m)`. -/
theorem abs_sum_signVal_dotProduct_mul_signVal_intLtfEval_le {m : ℕ}
    (w : Fin (m + m) → ℤ) (θ : ℤ) :
    let WX : ℕ := ∑ a : Fin m, (w (Fin.castAdd m a)).natAbs
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (intLtfEval w θ (Fin.append x y))| ≤
      (2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * √(((2 * WX + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  intro WX
  have h1 := abs_sum_signVal_dotProduct_mul_signVal_le
    (fun x y : BitString m => intLtfEval w θ (Fin.append x y))
  have h2 := abs_sum_signVal_dotProduct_mul_intLtfEval_le w θ
  linarith

private theorem ip2_pair_card (m : ℕ) :
    (Fintype.card (BitString m × BitString m) : ℝ) = (2 : ℝ) ^ (2 * m) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul]

private theorem ip2_pair_sum (m : ℕ) :
    (∑ p : BitString m × BitString m, signVal (p.1 ⬝ᵥ p.2)) = (2 : ℝ) ^ m := by
  rw [Fintype.sum_prod_type]
  exact sum_signVal_dotProduct m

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
  rw [ip2_pair_card m, ip2_pair_sum m,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hdisc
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

private theorem disagree_term_le_half {m W E : ℕ} (hE : E * (4 * (W + 1)) ≤ 2 ^ (2 * m)) :
    2 * ((W : ℝ) + 1) * (E : ℝ) ≤ (2 : ℝ) ^ (2 * m) / 2 := by
  cast_linarith [hE]

private theorem majOfMaj_topWeightL1_of_scaled_bound {m W : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (h2m : 4 * c ≤ (2 : ℝ) ^ m) (hm : 2 ≤ m)
    (hineq : (2 : ℝ) ^ (2 * m) / c ≤
      (2 * (W : ℝ) + 1) * (2 : ℝ) ^ m +
        2 * (W : ℝ) * (2 : ℝ) ^ m * √(((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m)) :
    √((2 : ℝ) ^ m) / (4 * c * √((2 * m + 1 : ℕ) : ℝ)) ≤ (W : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have h2m2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
  have hsq2m : √((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m := Real.sq_sqrt (by positivity)
  have hsq2m_ge : (2 : ℝ) ≤ √((2 : ℝ) ^ m) := by
    have : (2 : ℝ) ^ 2 ≤ √((2 : ℝ) ^ m) ^ 2 := by rw [hsq2m]; linarith
    exact le_of_sq_le_sq this (Real.sqrt_nonneg _)
  have hsqm_ge : (2 : ℝ) ≤ √((2 * m + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ^ 2 ≤ √((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast (by omega : 4 ≤ 2 * m + 1)
    exact le_of_sq_le_sq this (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (by positivity)] at hineq
  rw [div_le_iff₀ (by positivity)]
  by_contra hlt
  push Not at hlt
  have hterm1 : (W : ℝ) * √((2 * m + 1 : ℕ) : ℝ) * √((2 : ℝ) ^ m) < (2 : ℝ) ^ m / (4 * c) := by
    have : (W : ℝ) * (4 * c * √((2 * m + 1 : ℕ) : ℝ)) * √((2 : ℝ) ^ m) <
        √((2 : ℝ) ^ m) * √((2 : ℝ) ^ m) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    rw [← sq, hsq2m] at this
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hterm2 : 2 * (W : ℝ) < (2 : ℝ) ^ m / (8 * c) := by
    have h8c : 8 * c * (W : ℝ) ≤ (W : ℝ) * (4 * c * √((2 * m + 1 : ℕ) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsqm_ge (by positivity : (0 : ℝ) ≤ (W : ℝ) * (4 * c))
      linarith
    have hlt' : 8 * c * (W : ℝ) < √((2 : ℝ) ^ m) := h8c.trans_lt hlt
    rw [lt_div_iff₀ (by positivity)]
    have hmul2 := mul_lt_mul_of_pos_right hlt' (by positivity : (0 : ℝ) < √((2 : ℝ) ^ m))
    have h2ge : 2 * (8 * c * (W : ℝ)) ≤ 8 * c * (W : ℝ) * √((2 : ℝ) ^ m) := by
      have := mul_le_mul_of_nonneg_left hsq2m_ge (by positivity : (0 : ℝ) ≤ 8 * c * (W : ℝ))
      linarith
    rw [← sq, hsq2m] at hmul2
    linarith
  have h1c : (1 : ℝ) ≤ (2 : ℝ) ^ m / (4 * c) := (one_le_div (by positivity)).mpr h2m
  have : (2 : ℝ) ^ m * (2 : ℝ) ^ m / c < (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := by
    calc
      (2 : ℝ) ^ m * (2 : ℝ) ^ m / c = (2 : ℝ) ^ (2 * m) / c := by rw [h2m2]
      _ ≤ (2 * (W : ℝ) + 1) * (2 : ℝ) ^ m +
            2 * ((W : ℝ) * √((2 * m + 1 : ℕ) : ℝ) * √((2 : ℝ) ^ m)) * (2 : ℝ) ^ m := by linarith
      _ < ((2 : ℝ) ^ m / (8 * c) + (2 : ℝ) ^ m / (4 * c)) * (2 : ℝ) ^ m +
            2 * ((2 : ℝ) ^ m / (4 * c)) * (2 : ℝ) ^ m := by nlinarith
      _ = (7 / 8 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m / c) := by field_simp [hc_pos.ne']; ring
      _ < (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := by
            have : (0 : ℝ) < (2 : ℝ) ^ m * (2 : ℝ) ^ m / c := by positivity
            linarith
  exact lt_irrefl _ this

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
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _; exact not_not.mpr (h p.1 p.2)
  have hineq := majOfMaj_dotProduct_disagree_ineq C hW
  rw [hE0, Nat.cast_zero, mul_zero, sub_zero] at hineq
  by_cases hm1 : m = 1
  · subst hm1
    have hWpos : 1 ≤ C.topWeightL1 := by
      by_contra h0
      have hW0 : C.topWeightL1 = 0 := by omega
      rw [hW0, Nat.cast_zero] at hineq
      norm_num at hineq
    have h1 : (1 : ℝ) ≤ (C.topWeightL1 : ℝ) := by exact_mod_cast hWpos
    refine le_trans ?_ h1
    rw [div_le_one (by positivity)]
    have hsq : √((2 : ℝ) ^ 1) ^ 2 ≤ (4 * √((2 * 1 + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  · have hm2 : 2 ≤ m := by omega
    have h2m : 4 * (1 : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hm2
      rw [mul_one]; exact_mod_cast hnat
    simpa only [mul_one] using
      majOfMaj_topWeightL1_of_scaled_bound (c := 1) le_rfl h2m hm2 (by rwa [div_one])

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
  have hE_real := disagree_term_le_half hE
  by_cases hm2 : m = 2
  · subst hm2
    have hWpos : 1 ≤ C.topWeightL1 := by
      by_contra h0
      have hW0 : C.topWeightL1 = 0 := by omega
      rw [hW0, Nat.cast_zero] at hineq hE_real
      norm_num at hineq hE_real
      linarith
    have h1 : (1 : ℝ) ≤ (C.topWeightL1 : ℝ) := by exact_mod_cast hWpos
    refine le_trans ?_ h1
    rw [div_le_one (by positivity)]
    have hsq : √((2 : ℝ) ^ 2) ^ 2 ≤ (8 * √((2 * 2 + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  · have hm3 : 3 ≤ m := by omega
    have h2m : 4 * (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : 8 ≤ 2 ^ m := (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by decide) hm3
      cast_linarith [hnat]
    have hres := majOfMaj_topWeightL1_of_scaled_bound (W := C.topWeightL1) (c := 2)
      (by norm_num) h2m (by omega) (by linarith)
    simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using hres

/-! ### 5. Theorem 3.2: Dyadic-prefix Lindsey and exponential `MAJ ∘ THR` lower bounds -/

/-- Uniqueness of the most-significant differing bit witnessing `a < b` on `Fin k`. -/
theorem dyadic_lt_unique {k a b : ℕ} {j₁ j₂ : Fin k}
    (h₁ : a / 2 ^ (j₁.val + 1) = b / 2 ^ (j₁.val + 1) ∧
      a.testBit j₁.val = false ∧ b.testBit j₁.val = true)
    (h₂ : a / 2 ^ (j₂.val + 1) = b / 2 ^ (j₂.val + 1) ∧
      a.testBit j₂.val = false ∧ b.testBit j₂.val = true) : j₁ = j₂ := by
  by_contra hne
  have hlt : j₁.val < j₂.val ∨ j₂.val < j₁.val := Nat.lt_or_gt.mp (fun h => hne (Fin.ext h))
  have hcontra : ∀ {p q : Fin k}, p.val < q.val →
      a / 2 ^ (p.val + 1) = b / 2 ^ (p.val + 1) →
      a.testBit q.val = false → b.testBit q.val = true → False := fun {p q} hpq hdiv ha hb => by
    have hsub : q.val = p.val + 1 + (q.val - (p.val + 1)) := by omega
    have hdivq : a / 2 ^ q.val = b / 2 ^ q.val := by
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    have ht : a.testBit q.val = b.testBit q.val := by
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdivq]
    rw [ha, hb] at ht
    exact Bool.false_ne_true ht
  rcases hlt with h | h
  · exact hcontra h h₁.1 h₂.2.1 h₂.2.2
  · exact hcontra h h₂.1 h₁.2.1 h₁.2.2

/-- A matching upper binary prefix with bit `j` switching from `false` to `true` implies `a < b`. -/
theorem dyadic_lt_of_witness {a b j : ℕ}
    (hdiv : a / 2 ^ (j + 1) = b / 2 ^ (j + 1))
    (ha : a.testBit j = false) (hb : b.testBit j = true) : a < b := by
  have hpa : (a / 2 ^ j) % 2 = 0 := by
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at ha
    omega
  have hpb : (b / 2 ^ j) % 2 = 1 := by
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
    exact hb
  have hda : a / 2 ^ j / 2 = b / 2 ^ j / 2 := by
    simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using hdiv
  have hlt_div : a / 2 ^ j + 1 ≤ b / 2 ^ j := by omega
  have h2j_pos : 0 < 2 ^ j := by positivity
  have hmul : 2 ^ j * (a / 2 ^ j) + 2 ^ j ≤ 2 ^ j * (b / 2 ^ j) := by
    calc 2 ^ j * (a / 2 ^ j) + 2 ^ j = 2 ^ j * (a / 2 ^ j + 1) := by ring
      _ ≤ 2 ^ j * (b / 2 ^ j) := Nat.mul_le_mul_left _ hlt_div
  have hmod_a : a % 2 ^ j < 2 ^ j := Nat.mod_lt a h2j_pos
  have ha_eq : 2 ^ j * (a / 2 ^ j) + a % 2 ^ j = a := Nat.div_add_mod a (2 ^ j)
  have hb_eq : 2 ^ j * (b / 2 ^ j) + b % 2 ^ j = b := Nat.div_add_mod b (2 ^ j)
  omega

/-- Existence of the most-significant differing bit witnessing `a < b` for `a, b < 2 ^ k`. -/
theorem exists_dyadic_lt :
    ∀ {k a b : ℕ}, a < 2 ^ k → b < 2 ^ k → a < b →
      ∃ j : Fin k, a / 2 ^ (j.val + 1) = b / 2 ^ (j.val + 1) ∧
        a.testBit j.val = false ∧ b.testBit j.val = true
  | 0, _, _, ha, hb, hab => by simp only [pow_zero] at ha hb; omega
  | k + 1, a, b, ha, hb, hab => by
    have h2k : (0 : ℕ) < 2 ^ k := by positivity
    have ha_div : a / 2 ^ k ≤ 1 := by
      rw [pow_succ'] at ha; exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2k).mpr ha)
    have hb_div : b / 2 ^ k ≤ 1 := by
      rw [pow_succ'] at hb; exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2k).mpr hb)
    by_cases htop : a / 2 ^ k = b / 2 ^ k
    · have ha_mod : a % 2 ^ k < 2 ^ k := Nat.mod_lt a h2k
      have hb_mod : b % 2 ^ k < 2 ^ k := Nat.mod_lt b h2k
      have hlt_mod : a % 2 ^ k < b % 2 ^ k := by
        have ha_eq := Nat.div_add_mod a (2 ^ k)
        have hb_eq := Nat.div_add_mod b (2 ^ k)
        rw [htop] at ha_eq
        omega
      obtain ⟨j, hj_div, hj_a, hj_b⟩ := exists_dyadic_lt ha_mod hb_mod hlt_mod
      refine ⟨j.castSucc, ?_, ?_, ?_⟩
      · have hdvd : 2 ^ (j.val + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨c, hc⟩ := hdvd
        have hsplit (x : ℕ) :
            x / 2 ^ (j.val + 1) = (x / 2 ^ k) * c + (x % 2 ^ k) / 2 ^ (j.val + 1) := by
          have hx := (Nat.div_add_mod x (2 ^ k)).symm
          conv_lhs => rw [hx, hc]
          rw [show 2 ^ (j.val + 1) * c * (x / (2 ^ (j.val + 1) * c)) =
              2 ^ (j.val + 1) * ((x / (2 ^ (j.val + 1) * c)) * c) by ring,
            Nat.mul_add_div (by positivity), ← hc]
        simp only [Fin.val_castSucc]
        rw [hsplit a, hsplit b, htop, hj_div]
      · have hmod_bit : (a % 2 ^ k).testBit j.val = a.testBit j.val := by
          rw [Nat.testBit_mod_two_pow]; simp only [j.isLt, decide_true, Bool.true_and]
        exact hmod_bit ▸ hj_a
      · have hmod_bit : (b % 2 ^ k).testBit j.val = b.testBit j.val := by
          rw [Nat.testBit_mod_two_pow]; simp only [j.isLt, decide_true, Bool.true_and]
        exact hmod_bit ▸ hj_b
    · have hdiv_le : a / 2 ^ k ≤ b / 2 ^ k := Nat.div_le_div_right hab.le
      have ha0 : a / 2 ^ k = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_div with h0 | h1
        · exact h0
        · exfalso; exact htop (by omega)
      have hb1 : b / 2 ^ k = 1 := by omega
      refine ⟨Fin.last k, ?_, ?_, ?_⟩
      · simp only [Fin.val_last, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
      · simp only [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq, ha0]; decide
      · simp only [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq, hb1]; decide

/-- Sorting a finite type `X` in descending order of `u : X → ℝ` via `Tuple.sort`. -/
theorem exists_equivFin_antitone {X : Type*} [Fintype X] (u : X → ℝ) :
    ∃ rk : X ≃ Fin (Fintype.card X), Antitone (u ∘ rk.symm) := by
  let e0 : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let σ : Equiv.Perm (Fin (Fintype.card X)) := Tuple.sort fun i => -u (e0.symm i)
  refine ⟨e0.trans σ.symm, fun i j hij => ?_⟩
  have h := Tuple.monotone_sort (fun k => -u (e0.symm k)) hij
  simpa only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_symm, neg_le_neg_iff] using h

/-- Downward-closed subsets of `Fin N` are initial segments `{i | i.1 < #S}`. -/
theorem mem_iff_val_lt_card_of_downward {N : ℕ} (S : Finset (Fin N))
    (hdown : ∀ {i j : Fin N}, i ≤ j → j ∈ S → i ∈ S) (i : Fin N) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : univ.filter (fun j : Fin N => j.val ≤ i.val) ⊆ S := fun j hj =>
      hdown (Fin.le_def.mpr (mem_filter.mp hj).2) hi
    have hcard : #(univ.filter fun j : Fin N => j.val ≤ i.val) = i.val + 1 := by
      have hbij : #(univ.filter fun j : Fin N => j.val ≤ i.val) = #(Finset.range (i.val + 1)) :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := mem_range.mp ht; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by have := mem_range.mp ht; dsimp; omega⟩, rfl⟩)
      rw [hbij, card_range]
    have := card_le_card hsub
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ univ.filter (fun j : Fin N => j.val < i.val) := fun j hj => by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hge
      exact hi (hdown (Fin.le_def.mpr (not_lt.mp hge)) hj)
    have hcard : #(univ.filter fun j : Fin N => j.val < i.val) = i.val := by
      have hbij : #(univ.filter fun j : Fin N => j.val < i.val) = #(Finset.range i.val) :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := mem_range.mp ht; omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp ht⟩, rfl⟩)
      rw [hbij, card_range]
    have := card_le_card hsub
    omega

/-- Exactly half of `Fin (2 ^ k)` have bit `j < k` equal to `false`. -/
private theorem card_fin_two_pow_testBit_false {k : ℕ} (j : Fin k) :
    #(univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = false) = 2 ^ (k - 1) := by
  let flip (a : Fin (2 ^ k)) : Fin (2 ^ k) :=
    ⟨a.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow a.isLt (Nat.pow_lt_pow_right one_lt_two j.isLt)⟩
  have hflip_bit (a : Fin (2 ^ k)) : (flip a).val.testBit j.val = !(a.val.testBit j.val) := by
    simp only [flip, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]
  have hflip_inv (a : Fin (2 ^ k)) : flip (flip a) = a := Fin.ext (by
    simp only [flip, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
  have heq :
      #(univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = false) =
        #(univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = true) :=
    Finset.card_bij (fun a _ => flip a)
      (fun a ha => mem_filter.mpr ⟨mem_univ _, by
        rw [hflip_bit, (mem_filter.mp ha).2]; rfl⟩)
      (fun a₁ _ a₂ _ h => by simpa only [hflip_inv] using congrArg flip h)
      (fun b hb => ⟨flip b, mem_filter.mpr ⟨mem_univ _, by
        rw [hflip_bit, (mem_filter.mp hb).2]; rfl⟩, hflip_inv b⟩)
  have htot :
      #(univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = false) +
          #(univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = true) = 2 ^ k := by
    have hdisj : Disjoint (univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = false)
        (univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = true) :=
      disjoint_filter.mpr fun _ _ h₁ h₂ => by rw [h₁] at h₂; exact Bool.false_ne_true h₂
    rw [← card_union_of_disjoint hdisj]
    have hun : (univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = false) ∪
        (univ.filter fun a : Fin (2 ^ k) => a.val.testBit j.val = true) = univ := by
      ext a
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases a.val.testBit j.val <;> simp
    rw [hun, card_univ, Fintype.card_fin]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  omega

/-- Dyadic-prefix bilinear decomposition bound: given `M : Matrix X Y ℝ` with rectangle discrepancy
parameter `lam` (`|∑_{x∈A, y∈B} M x y| ≤ lam * √(#A * #B)`), any comparison predicate
`decide (0 ≤ u x + v y)` decomposes into `k = Nat.clog 2 |X|` dyadic bit levels plus the full-column
slice `B_full = {y | ∀ x, 0 ≤ u x + v y}`. -/
private theorem abs_sum_mul_halfspace_core {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hM : ∀ A : Finset X, ∀ B : Finset Y,
      |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ lam * √((A.card : ℝ) * (B.card : ℝ)))
    (u : X → ℝ) (v : Y → ℝ) {Acap : ℝ}
    (hAcap : ∀ (rk : X ≃ Fin (Fintype.card X)) (j : Fin (Nat.clog 2 (Fintype.card X))),
      (#(univ.filter fun x : X => (rk x).val.testBit j.val = false) : ℝ) ≤ Acap)
    (hAcap_nn : 0 ≤ Acap) :
    |∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)| ≤
      (Nat.clog 2 (Fintype.card X) : ℝ) * lam * √(Acap * (Fintype.card Y : ℝ)) +
        |∑ x : X, ∑ y ∈ univ.filter (fun y : Y => ∀ x : X, 0 ≤ u x + v y), M x y| := by
  classical
  set N : ℕ := Fintype.card X
  obtain ⟨rk, hrk⟩ := exists_equivFin_antitone u
  set k : ℕ := Nat.clog 2 N
  have hN_le : N ≤ 2 ^ k := Nat.le_pow_clog one_lt_two N
  let cut (y : Y) : ℕ := #(univ.filter fun i : Fin N => 0 ≤ u (rk.symm i) + v y)
  have hcut_le (y : Y) : cut y ≤ N := (card_filter_le _ _).trans (by simp)
  have hcut_iff (x : X) (y : Y) : 0 ≤ u x + v y ↔ (rk x).val < cut y := by
    have hdown : ∀ {i j : Fin N}, i ≤ j →
        j ∈ univ.filter (fun i : Fin N => 0 ≤ u (rk.symm i) + v y) →
        i ∈ univ.filter (fun i : Fin N => 0 ≤ u (rk.symm i) + v y) := fun {i j} hij hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hanti : u (rk.symm j) ≤ u (rk.symm i) := hrk hij
      linarith
    simpa only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, cut] using
      mem_iff_val_lt_card_of_downward
        (univ.filter fun i : Fin N => 0 ≤ u (rk.symm i) + v y) hdown (rk x)
  have hfull_iff (y : Y) : cut y = N ↔ ∀ x : X, 0 ≤ u x + v y := by
    refine ⟨fun heq x => (hcut_iff x y).mpr (heq ▸ (rk x).isLt), fun hall => ?_⟩
    have huniv : univ.filter (fun i : Fin N => 0 ≤ u (rk.symm i) + v y) = univ :=
      filter_eq_self.mpr fun i _ => hall (rk.symm i)
    simp only [cut, huniv, card_univ, Fintype.card_fin]
  let A (j : Fin k) (q : Fin (2 ^ k)) : Finset X :=
    univ.filter fun x : X => (rk x).val / 2 ^ (j.val + 1) = q.val ∧ (rk x).val.testBit j.val = false
  let B (j : Fin k) (q : Fin (2 ^ k)) : Finset Y :=
    univ.filter fun y : Y =>
        cut y < N ∧ cut y / 2 ^ (j.val + 1) = q.val ∧ (cut y).testBit j.val = true
  let Bfull : Finset Y := univ.filter fun y : Y => ∀ x : X, 0 ≤ u x + v y
  have hpt (x : X) (y : Y) :
      M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ) =
        (∑ j : Fin k, ∑ q : Fin (2 ^ k), if x ∈ A j q ∧ y ∈ B j q then M x y else 0) +
          (if y ∈ Bfull then M x y else 0) := by
    by_cases hfull : y ∈ Bfull
    · have hge : 0 ≤ u x + v y := (mem_filter.mp hfull).2 x
      have hcutN : cut y = N := (hfull_iff y).mpr (mem_filter.mp hfull).2
      have hBfalse (j : Fin k) (q : Fin (2 ^ k)) : y ∉ B j q := fun hy => by
        have := (mem_filter.mp hy).2.1
        omega
      simp only [hge, decide_true, Bool.toNat_true, Nat.cast_one, mul_one, hfull, ite_true,
        hBfalse, and_false, ite_false, sum_const_zero, zero_add]
    · simp only [hfull, ite_false, add_zero]
      have hcut_lt : cut y < N := lt_of_le_of_ne (hcut_le y) fun heq =>
        hfull (mem_filter.mpr ⟨mem_univ _, (hfull_iff y).mp heq⟩)
      by_cases hge : 0 ≤ u x + v y
      · rw [decide_eq_true hge, Bool.toNat_true, Nat.cast_one, mul_one]
        obtain ⟨j₀, hj₀⟩ := exists_dyadic_lt ((rk x).isLt.trans_le hN_le)
          (hcut_lt.trans_le hN_le) ((hcut_iff x y).mp hge)
        let q₀ : Fin (2 ^ k) :=
          ⟨(rk x).val / 2 ^ (j₀.val + 1),
            (Nat.div_le_self _ _).trans_lt ((rk x).isLt.trans_le hN_le)⟩
        have huniq (j : Fin k) (q : Fin (2 ^ k)) : (x ∈ A j q ∧ y ∈ B j q) ↔ j = j₀ ∧ q = q₀ := by
          constructor
          · rintro ⟨hxA, hyB⟩
            obtain ⟨hx_div, hx_bit⟩ := (mem_filter.mp hxA).2
            obtain ⟨_, hy_div, hy_bit⟩ := (mem_filter.mp hyB).2
            obtain rfl : j = j₀ :=
              dyadic_lt_unique ⟨hx_div.trans hy_div.symm, hx_bit, hy_bit⟩ hj₀
            exact ⟨rfl, Fin.ext hx_div.symm⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨mem_filter.mpr ⟨mem_univ _, rfl, hj₀.2.1⟩,
              mem_filter.mpr ⟨mem_univ _, hcut_lt, hj₀.1.symm, hj₀.2.2⟩⟩
        symm
        rw [Finset.sum_eq_single j₀, Finset.sum_eq_single q₀]
        · simp only [(huniq j₀ q₀).mpr ⟨rfl, rfl⟩, and_self, ite_true]
        · exact fun q _ hq => by simp only [huniq j₀ q, hq, and_false, ite_false]
        · exact fun h => absurd (mem_univ q₀) h
        · exact fun j _ hj => Finset.sum_eq_zero fun q _ => by
            simp only [huniq j q, hj, false_and, ite_false]
        · exact fun h => absurd (mem_univ j₀) h
      · rw [decide_eq_false hge, Bool.toNat_false, Nat.cast_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
        rw [ite_eq_right]
        rintro ⟨hxA, hyB⟩
        obtain ⟨hx_div, hx_bit⟩ := (mem_filter.mp hxA).2
        obtain ⟨_, hy_div, hy_bit⟩ := (mem_filter.mp hyB).2
        exact hge ((hcut_iff x y).mpr
          (dyadic_lt_of_witness (hx_div.trans hy_div.symm) hx_bit hy_bit))
  have hdecomp :
      (∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ)) =
        (∑ j : Fin k, ∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y) +
          ∑ x : X, ∑ y ∈ Bfull, M x y := by
    have hbox (j : Fin k) (q : Fin (2 ^ k)) :
        (∑ x : X, ∑ y : Y, if x ∈ A j q ∧ y ∈ B j q then M x y else 0) =
          ∑ x ∈ A j q, ∑ y ∈ B j q, M x y := by
      trans ∑ x : X, if x ∈ A j q then ∑ y ∈ B j q, M x y else 0
      · refine sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · simp only [hx, true_and, Finset.sum_ite_mem, Finset.univ_inter]
        · simp only [hx, false_and, ite_false, sum_const_zero]
      · simp only [Finset.sum_ite_mem, Finset.univ_inter]
    calc (∑ x : X, ∑ y : Y, M x y * ((decide (0 ≤ u x + v y)).toNat : ℝ))
        = (∑ x : X, ∑ y : Y, ∑ j : Fin k, ∑ q : Fin (2 ^ k),
              if x ∈ A j q ∧ y ∈ B j q then M x y else 0) +
            ∑ x : X, ∑ y : Y, if y ∈ Bfull then M x y else 0 := by
          simp_rw [hpt, sum_add_distrib]
      _ = (∑ j : Fin k, ∑ q : Fin (2 ^ k), ∑ x : X, ∑ y : Y,
              if x ∈ A j q ∧ y ∈ B j q then M x y else 0) +
            ∑ x : X, ∑ y ∈ Bfull, M x y := by
          congr 1
          · sum_ring
          · simp_rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by
          congr 1
          exact sum_congr rfl fun j _ => sum_congr rfl fun q _ => hbox j q
  have hlevel (j : Fin k) :
      |∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y| ≤
        lam * √(Acap * (Fintype.card Y : ℝ)) := by
    have hsumA : (∑ q : Fin (2 ^ k), ((A j q).card : ℝ)) ≤ Acap := by
      have hdisj : Pairwise fun q₁ q₂ : Fin (2 ^ k) => Disjoint (A j q₁) (A j q₂) :=
        fun _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ => hne (Fin.ext (h₁.1.symm.trans h₂.1))
      have hsub : univ.biUnion (fun q : Fin (2 ^ k) => A j q) ⊆
          univ.filter (fun x : X => (rk x).val.testBit j.val = false) := fun _ hx => by
        obtain ⟨_, _, hxq⟩ := mem_biUnion.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxq).2.2⟩
      have hnat : ∑ q : Fin (2 ^ k), (A j q).card ≤
          #(univ.filter fun x : X => (rk x).val.testBit j.val = false) := by
        rw [← card_biUnion fun _ _ _ _ hne => hdisj hne]
        exact card_le_card hsub
      exact (by exact_mod_cast hnat : (∑ q : Fin (2 ^ k), ((A j q).card : ℝ)) ≤ _).trans
        (hAcap rk j)
    have hsumB : (∑ q : Fin (2 ^ k), ((B j q).card : ℝ)) ≤ (Fintype.card Y : ℝ) := by
      have hdisj : Pairwise fun q₁ q₂ : Fin (2 ^ k) => Disjoint (B j q₁) (B j q₂) :=
        fun _ _ hne => disjoint_filter.mpr fun _ _ h₁ h₂ =>
          hne (Fin.ext (h₁.2.1.symm.trans h₂.2.1))
      have hnat : ∑ q : Fin (2 ^ k), (B j q).card ≤ Fintype.card Y := by
        rw [← card_biUnion fun _ _ _ _ hne => hdisj hne]
        exact card_le_univ _
      exact_mod_cast hnat
    have hcs :
        (∑ q : Fin (2 ^ k), √(((A j q).card : ℝ) * ((B j q).card : ℝ))) ≤
          √(Acap * (Fintype.card Y : ℝ)) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (2 ^ k)))
        (fun q => √((A j q).card : ℝ)) (fun q => √((B j q).card : ℝ))
      simp_rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
      exact Real.le_sqrt_of_sq_le <| hsq.trans <|
        mul_le_mul hsumA hsumB (sum_nonneg fun _ _ => Nat.cast_nonneg _) hAcap_nn
    calc |∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y|
        ≤ ∑ q : Fin (2 ^ k), |∑ x ∈ A j q, ∑ y ∈ B j q, M x y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin (2 ^ k), lam * √(((A j q).card : ℝ) * ((B j q).card : ℝ)) :=
          sum_le_sum fun q _ => hM (A j q) (B j q)
      _ = lam * ∑ q : Fin (2 ^ k), √(((A j q).card : ℝ) * ((B j q).card : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ lam * √(Acap * (Fintype.card Y : ℝ)) := mul_le_mul_of_nonneg_left hcs hlam
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc |∑ j : Fin k, ∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y|
      ≤ ∑ j : Fin k, |∑ q : Fin (2 ^ k), ∑ x ∈ A j q, ∑ y ∈ B j q, M x y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, lam * √(Acap * (Fintype.card Y : ℝ)) := sum_le_sum fun j _ => hlevel j
    _ = (k : ℝ) * lam * √(Acap * (Fintype.card Y : ℝ)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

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
    (fun _ _ => by exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ]))
    (Nat.cast_nonneg _)
  have hfull :
      |∑ x : X, ∑ y ∈ univ.filter (fun y : Y => ∀ x : X, 0 ≤ u x + v y), M x y| ≤
        lam * √((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    refine (hM univ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hlam)
    rw [card_univ]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ])) (Nat.cast_nonneg _)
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
    simp only [huniv, sum_singleton, dotProduct, univ_eq_empty, sum_empty,
      Nat.cast_zero, zero_mul, zero_div, pow_zero, zero_add]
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
    have hsq' : |∑ x ∈ A, ∑ y ∈ B, M x y| ^ 2 ≤
        (√((2 : ℝ) ^ m) * √((A.card : ℝ) * (B.card : ℝ))) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    exact le_of_sq_le_sq hsq' (by positivity)
  have hAcap (rk : BitString m ≃ Fin (Fintype.card (BitString m)))
      (j : Fin (Nat.clog 2 (Fintype.card (BitString m)))) :
      (#(univ.filter fun x : BitString m => (rk x).val.testBit j.val = false) : ℝ) ≤
        ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hbij : #(univ.filter fun x : BitString m => (rk x).val.testBit j.val = false) =
        #(univ.filter fun a : Fin (2 ^ m) => a.val.testBit j.val = false) := by
      refine Finset.card_bij (fun x _ => finCongr hcard (rk x))
        (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        (fun x₁ _ x₂ _ h => rk.injective ((finCongr hcard).injective h))
        (fun a ha => ⟨rk.symm ((finCongr hcard).symm a),
          mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp ha).2⟩, by simp⟩)
    have hj_lt : j.val < m := by
      have := j.isLt
      omega
    rw [hbij, card_fin_two_pow_testBit_false ⟨j.val, hj_lt⟩]
  have hcore := abs_sum_mul_halfspace_core M (Real.sqrt_nonneg _) hM u v hAcap (Nat.cast_nonneg _)
  rw [hclog, hcard] at hcore
  have hfull :
      |∑ x : BitString m, ∑ y ∈ univ.filter (fun y : BitString m => ∀ x, 0 ≤ u x + v y),
          M x y| ≤ (2 : ℝ) ^ m := by
    rw [Finset.sum_comm]
    have hcol (y : BitString m) :
        (∑ x : BitString m, signVal (x ⬝ᵥ y)) = if y = 0 then (2 : ℝ) ^ m else 0 := by
      have h0 := BitString.sum_signVal_dotProduct_mul_signVal_dotProduct y (0 : BitString m)
      have hz (x : BitString m) : (0 : BitString m) ⬝ᵥ x = false := by
        simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        rfl
      simp only [Fintype.card_fin, hz, signVal_false, mul_one] at h0
      have hcomm : (∑ x : BitString m, signVal (x ⬝ᵥ y)) =
          ∑ x : BitString m, signVal (y ⬝ᵥ x) :=
        sum_congr rfl fun x _ => by rw [dotProduct_comm]
      rw [hcomm, h0]
    simp only [hcol]
    by_cases h0 : (0 : BitString m) ∈ univ.filter (fun y : BitString m => ∀ x, 0 ≤ u x + v y)
    · rw [Finset.sum_ite_eq', ite_eq_left h0, abs_of_pos (by positivity)]
    · rw [Finset.sum_ite_eq', ite_eq_right h0, abs_zero]
      positivity
  have hsqrt_eq :
      √((2 : ℝ) ^ m) * √(((2 ^ (m - 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)) =
        (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 := by
    have h2 : ((2 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ m / 2 := by
      push_cast
      have : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      linarith
    rw [h2]
    push_cast
    rw [show (2 : ℝ) ^ m / 2 * (2 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 / 2 by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  calc |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * ((decide (0 ≤ u x + v y)).toNat : ℝ)|
      ≤ (m : ℝ) * √((2 : ℝ) ^ m) * √(((2 ^ (m - 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)) +
          |∑ x : BitString m, ∑ y ∈ univ.filter (fun y : BitString m => ∀ x, 0 ≤ u x + v y),
            M x y| := hcore
    _ = (m : ℝ) * (√((2 : ℝ) ^ m) * √(((2 ^ (m - 1) : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ))) +
          |∑ x : BitString m, ∑ y ∈ univ.filter (fun y : BitString m => ∀ x, 0 ≤ u x + v y),
            M x y| := by ring
    _ ≤ (m : ℝ) * ((2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2) + (2 : ℝ) ^ m := by
          rw [hsqrt_eq]
          linarith
    _ = (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m := by ring

/-- Signed `±1` correlation bound for any two-party comparison gate on `IP₂(m)` (all `m : ℕ`). -/
theorem abs_sum_signVal_dotProduct_mul_signVal_gt_le {m : ℕ} (u v : BitString m → ℝ) :
    |∑ x : BitString m, ∑ y : BitString m,
        signVal (x ⬝ᵥ y) * signVal (decide (0 ≤ u x + v y))| ≤
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m := by
  have heq :
      (∑ x : BitString m, ∑ y : BitString m,
          signVal (x ⬝ᵥ y) * signVal (decide (0 ≤ u x + v y))) =
        (∑ x : BitString m, ∑ y : BitString m, signVal (x ⬝ᵥ y)) -
          2 * ∑ x : BitString m, ∑ y : BitString m,
            signVal (x ⬝ᵥ y) * ((decide (0 ≤ u x + v y)).toNat : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    cases decide (0 ≤ u x + v y) <;>
      simp only [signVal_true, signVal_false, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero] <;> ring
  rw [heq, sum_signVal_dotProduct]
  have htri := abs_sub ((2 : ℝ) ^ m)
    (2 * ∑ x : BitString m, ∑ y : BitString m,
      signVal (x ⬝ᵥ y) * ((decide (0 ≤ u x + v y)).toNat : ℝ))
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  have hgt := abs_sum_signVal_dotProduct_mul_gt_le u v
  have hsqrt2 : (2 : ℝ) / √2 = √2 := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne']
    linarith
  have h2gt : 2 * ((m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m) =
      √2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 2 * (2 : ℝ) ^ m := by
    calc 2 * ((m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) / √2 + (2 : ℝ) ^ m)
        = (2 / √2) * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 2 * (2 : ℝ) ^ m := by ring
      _ = _ := by rw [hsqrt2]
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

/-- Cancel `√(2 ^ m)` from `c * 2 ^ m ≤ W * (√2 * m * √(2 ^ m) + 4)` for `m ≥ 2`. -/
private theorem sqrt_mul_le_of_gt_lin {m : ℕ} (hm : 2 ≤ m) {c W : ℝ} (hW : 0 ≤ W)
    (hlin : c * (2 : ℝ) ^ m ≤ W * (√2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4)) :
    c * √((2 : ℝ) ^ m) ≤ W * (3 / 2 * (m : ℝ) + 2) := by
  have h4_nat : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hm
  have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ m := by cast_linarith [h4_nat]
  have hsqrt_ge : (2 : ℝ) ≤ √((2 : ℝ) ^ m) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : √((2 : ℝ) ^ m) * √((2 : ℝ) ^ m) = (2 : ℝ) ^ m := Real.mul_self_sqrt (by positivity)
  have hsqrt2_lt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hfac : √2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4 ≤ (3 / 2 * (m : ℝ) + 2) * √((2 : ℝ) ^ m) := by
    have h1 : √2 * (m : ℝ) * √((2 : ℝ) ^ m) ≤ 3 / 2 * (m : ℝ) * √((2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt2_lt.le (Nat.cast_nonneg m))
        (Real.sqrt_nonneg _)
    linarith
  have hmain : c * (√((2 : ℝ) ^ m) * √((2 : ℝ) ^ m)) ≤
      W * ((3 / 2 * (m : ℝ) + 2) * √((2 : ℝ) ^ m)) := by
    rw [hsq]
    exact hlin.trans (mul_le_mul_of_nonneg_left hfac hW)
  have hsqrt_pos : (0 : ℝ) < √((2 : ℝ) ^ m) := by positivity
  nlinarith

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
  set W : ℕ := ∑ j : Fin t, (c j).natAbs
  have hdisc := signed_top_discriminator_ip2 c θ (fun j x y => decide (0 ≤ u j x + v j y))
    (√2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m)
    (fun j => abs_sum_signVal_dotProduct_mul_signVal_gt_le (u j) (v j))
  have hE_half := disagree_term_le_half hE
  have h2m2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
  have hdiv2m :
      (2 : ℝ) ^ m / 2 - 1 ≤ (W : ℝ) * (√2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [h2m2] at hdisc hE_half
    nlinarith
  by_cases hm2 : m = 2
  · subst hm2
    have hWpos : 1 ≤ W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, Nat.cast_zero, zero_mul] at hdiv2m
      norm_num at hdiv2m
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    cast_linarith [hWpos]
  · have hm3 : 3 ≤ m := by omega
    have h8_nat : 8 ≤ 2 ^ m := (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by decide) hm3
    have h8_le : (8 : ℝ) ≤ (2 : ℝ) ^ m := by cast_linarith [h8_nat]
    have hcancel := sqrt_mul_le_of_gt_lin hm (Nat.cast_nonneg W)
      (show (3 / 8 : ℝ) * (2 : ℝ) ^ m ≤ _ by linarith)
    rw [div_le_iff₀ (by positivity)]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

/-- **Exact `MAJ ∘ GT` lower bound on `IP₂(m)`** (sharp `m ≥ 1`): any signed integer-weight top
threshold gate over two-party comparison gates computing `x ⬝ᵥ y` satisfies
`√(2 ^ m) / (2 * (m + 2)) ≤ W_top`. Sharp at `m = 1`: `IP₂(0)` is constant `false` (`W_top = 0`). -/
theorem sqrt_two_pow_le_intLtf_gt_dotProduct {m t : ℕ} (hm : 1 ≤ m)
    (c : Fin t → ℤ) (θ : ℤ) (u v : Fin t → BitString m → ℝ)
    (h : ∀ x y : BitString m,
      intLtfEval c θ (fun j => decide (0 ≤ u j x + v j y)) = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤ ((∑ j : Fin t, (c j).natAbs : ℕ) : ℝ) := by
  set W : ℕ := ∑ j : Fin t, (c j).natAbs
  have hE0 : #(univ.filter fun p : BitString m × BitString m =>
      intLtfEval c θ (fun j => decide (0 ≤ u j p.1 + v j p.2)) ≠ p.1 ⬝ᵥ p.2) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _
    exact not_not.mpr (h p.1 p.2)
  have hdisc := signed_top_discriminator_ip2 c θ (fun j x y => decide (0 ≤ u j x + v j y))
    (√2 * (m : ℝ) * (2 : ℝ) ^ m * √((2 : ℝ) ^ m) + 3 * (2 : ℝ) ^ m)
    (fun j => abs_sum_signVal_dotProduct_mul_signVal_gt_le (u j) (v j))
  have h2m2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
  rw [hE0, Nat.cast_zero, mul_zero, sub_zero, h2m2] at hdisc
  have hdiv2m :
      (2 : ℝ) ^ m - 1 ≤ (W : ℝ) * (√2 * (m : ℝ) * √((2 : ℝ) ^ m) + 4) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  by_cases hm1 : m = 1
  · subst hm1
    have hWpos : 1 ≤ W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, Nat.cast_zero, zero_mul] at hdiv2m
      norm_num at hdiv2m
    have hsqrt2 : √2 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [pow_one, div_le_iff₀ (by norm_num)]
    cast_linarith [hWpos, hsqrt2]
  · have hm2 : 2 ≤ m := by omega
    have h4_nat : 4 ≤ 2 ^ m := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hm2
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ m := by cast_linarith [h4_nat]
    have hcancel := sqrt_mul_le_of_gt_lin hm2 (Nat.cast_nonneg W)
      (show (3 / 4 : ℝ) * (2 : ℝ) ^ m ≤ _ by linarith)
    rw [div_le_iff₀ (by positivity)]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

private theorem majOfThrGate_eval_eq_intLtf_gt {m : ℕ} (C : MajOfThrGate (m + m))
    (x y : BitString m) :
    C.eval (Fin.append x y) =
      intLtfEval C.topWeight C.topThreshold fun j =>
        decide (0 ≤ (∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ)) +
          ((∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) -
            C.bottomThreshold j)) := by
  simp only [MajOfThrGate.eval, ltfEval]
  congr 1
  funext j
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

/-! ### 6. Theorem 3.4: Unconditional `2 ^ (n / 4)` lower bound for `THR_∞ ∘ AND` -/

private theorem literalTermEval_append {m : ℕ} (P N : Finset (Fin (m + m)))
    (x y : BitString m) :
    ((literalTermEval P N (Fin.append x y)).toNat : ℝ) =
      ((literalTermEval (univ.filter fun a : Fin m => Fin.castAdd m a ∈ P)
          (univ.filter fun a : Fin m => Fin.castAdd m a ∈ N) x).toNat : ℝ) *
      ((literalTermEval (univ.filter fun b : Fin m => Fin.natAdd m b ∈ P)
          (univ.filter fun b : Fin m => Fin.natAdd m b ∈ N) y).toNat : ℝ) := by
  have hiff :
      ((∀ a ∈ P, Fin.append x y a = true) ∧ (∀ a ∈ N, Fin.append x y a = false)) ↔
        (((∀ a : Fin m, Fin.castAdd m a ∈ P → x a = true) ∧
          (∀ a : Fin m, Fin.castAdd m a ∈ N → x a = false)) ∧
         ((∀ b : Fin m, Fin.natAdd m b ∈ P → y b = true) ∧
          (∀ b : Fin m, Fin.natAdd m b ∈ N → y b = false))) := by
    constructor
    · rintro ⟨hP, hN⟩
      exact ⟨⟨fun a ha => by simpa only [Fin.append_left] using hP _ ha,
              fun a ha => by simpa only [Fin.append_left] using hN _ ha⟩,
             ⟨fun b hb => by simpa only [Fin.append_right] using hP _ hb,
              fun b hb => by simpa only [Fin.append_right] using hN _ hb⟩⟩
    · rintro ⟨⟨hPx, hNx⟩, ⟨hPy, hNy⟩⟩
      refine ⟨fun c => Fin.addCases (fun a hc => ?_) (fun b hc => ?_) c,
        fun c => Fin.addCases (fun a hc => ?_) (fun b hc => ?_) c⟩
      · rw [Fin.append_left]
        exact hPx a hc
      · rw [Fin.append_right]
        exact hPy b hc
      · rw [Fin.append_left]
        exact hNx a hc
      · rw [Fin.append_right]
        exact hNy b hc
  simp only [literalTermEval, mem_filter, mem_univ, true_and]
  by_cases h : (∀ a ∈ P, Fin.append x y a = true) ∧ (∀ a ∈ N, Fin.append x y a = false)
  · obtain ⟨hx, hy⟩ := hiff.mp h
    rw [decide_eq_true h, decide_eq_true hx, decide_eq_true hy]
    norm_num
  · rw [decide_eq_false h]
    by_cases hx : (∀ a : Fin m, Fin.castAdd m a ∈ P → x a = true) ∧
        (∀ a : Fin m, Fin.castAdd m a ∈ N → x a = false)
    · have hy : ¬ ((∀ b : Fin m, Fin.natAdd m b ∈ P → y b = true) ∧
          (∀ b : Fin m, Fin.natAdd m b ∈ N → y b = false)) := fun hy => h (hiff.mpr ⟨hx, hy⟩)
      rw [decide_eq_false hy]
      norm_num
    · rw [decide_eq_false hx]
      norm_num

/-- **Sign-rank upper bound for `THR_∞ ∘ AND`**: every `t`-term `ThrOfAndGate (m + m)` has
sign-rank at most `t + 1`. -/
theorem signRank_thrOfAnd_le {m : ℕ} (C : ThrOfAndGate (m + m)) :
    Communication.signRank (fun x y : BitString m => C.eval (Fin.append x y)) ≤
      C.termCount + 1 := by
  let TX (r : Fin C.termCount) (x : BitString m) : ℝ :=
    ((literalTermEval (univ.filter fun a : Fin m => Fin.castAdd m a ∈ C.posLits r)
        (univ.filter fun a : Fin m => Fin.castAdd m a ∈ C.negLits r) x).toNat : ℝ)
  let TY (r : Fin C.termCount) (y : BitString m) : ℝ :=
    ((literalTermEval (univ.filter fun b : Fin m => Fin.natAdd m b ∈ C.posLits r)
        (univ.filter fun b : Fin m => Fin.natAdd m b ∈ C.negLits r) y).toNat : ℝ)
  let s (x y : BitString m) : ℝ :=
    (∑ r : Fin C.termCount, C.weight r * (TX r x * TY r y)) - C.threshold
  let negSet : Finset (BitString m × BitString m) := univ.filter fun p => s p.1 p.2 < 0
  let δ : ℝ :=
    if hne : negSet.Nonempty then
      (negSet.image fun p => -s p.1 p.2).min' (hne.image _) / 2
    else 1
  have hδ_pos : 0 < δ := by
    simp only [δ]
    split_ifs with hne
    · have hmem := Finset.min'_mem (negSet.image fun p => -s p.1 p.2) (hne.image _)
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
      have hsp : s p.1 p.2 < 0 := (mem_filter.mp hp).2
      linarith
    · norm_num
  have hδ_neg (x y : BitString m) (hneg : s x y < 0) : 2 * δ ≤ -s x y := by
    have hmem : (x, y) ∈ negSet := mem_filter.mpr ⟨mem_univ _, hneg⟩
    have hne : negSet.Nonempty := ⟨(x, y), hmem⟩
    simp only [δ, hne, dite_true]
    have hmin := Finset.min'_le (negSet.image fun p => -s p.1 p.2) (-s x y)
      (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)
    linarith
  let U : Matrix (BitString m) (Fin (C.termCount + 1)) ℝ :=
    fun x => Fin.snoc (fun r => -C.weight r * TX r x) (C.threshold - δ)
  let V : Matrix (Fin (C.termCount + 1)) (BitString m) ℝ :=
    fun i y => Fin.snoc (α := fun _ => ℝ) (fun r => TY r y) 1 i
  have hUV (x y : BitString m) : (U * V) x y = -(s x y + δ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [U, V, Fin.snoc_castSucc, Fin.snoc_last, mul_one, s]
    have : (∑ r : Fin C.termCount, -C.weight r * TX r x * TY r y) =
        -(∑ r : Fin C.termCount, C.weight r * (TX r x * TY r y)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [this]
    ring
  have hs_eval (x y : BitString m) : C.eval (Fin.append x y) = decide (0 ≤ s x y) := by
    simp only [ThrOfAndGate.eval, ltfEval, s, TX, TY, ← literalTermEval_append, sub_nonneg]
  have hrep : Communication.SignRepresents (U * V)
      (fun x y : BitString m => C.eval (Fin.append x y)) := by
    rw [Communication.SignRepresents.iff_lt]
    intro x y
    rw [hUV x y, hs_eval x y]
    by_cases h0 : 0 ≤ s x y
    · simp only [h0, decide_true, ite_true]
      linarith
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      linarith [hδ_neg x y (not_le.mp h0)]
  simpa only [Fintype.card_fin] using Communication.signRank_le_card_of_mul hrep

/-- **Forster sign-rank lower bound for `THR_∞ ∘ AND` on `IP₂(m + m)`** [Forster2002]:
for every `m : ℕ`, any `ThrOfAndGate (m + m)` computing `x ⬝ᵥ y` obeys
`2 ^ m ≤ (C.termCount + 1) ^ 2`. -/
theorem two_pow_le_thrOfAnd_dotProduct_succ_sq {m : ℕ} (C : ThrOfAndGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ (C.termCount + 1) ^ 2 := by
  have hsr := signRank_thrOfAnd_le C
  have heq : (fun x y : BitString m => C.eval (Fin.append x y)) = fun x y => x ⬝ᵥ y :=
    funext fun x => funext fun y => h x y
  rw [heq] at hsr
  have hforster := Communication.two_pow_card_le_signRank_dotProduct_sq (ι := Fin m)
  rw [Fintype.card_fin] at hforster
  exact hforster.trans (Nat.pow_le_pow_left hsr 2)

/-- Restrict a `ThrOfAndGate n` to `m + m` bits (`m := n / 2`), fixing any trailing odd bit to
`false` without increasing `termCount`. -/
theorem two_pow_div_two_le_thrOfAnd_ip2Slice_succ_sq {n : ℕ} (C : ThrOfAndGate n)
    (h : ∀ z : BitString n, C.eval z = ip2Slice n z) :
    2 ^ (n / 2) ≤ (C.termCount + 1) ^ 2 := by
  set m : ℕ := n / 2
  let embed (w : BitString (m + m)) : BitString n :=
    fun i => if hi : i.val < m + m then w ⟨i.val, hi⟩ else false
  let C' : ThrOfAndGate (m + m) := {
    termCount := C.termCount
    weight := fun r => if ∀ a ∈ C.posLits r, a.val < m + m then C.weight r else 0
    threshold := C.threshold
    posLits := fun r => univ.filter fun j : Fin (m + m) => (⟨j.val, by omega⟩ : Fin n) ∈ C.posLits r
    negLits := fun r => univ.filter fun j : Fin (m + m) => (⟨j.val, by omega⟩ : Fin n) ∈ C.negLits r
  }
  refine two_pow_le_thrOfAnd_dotProduct_succ_sq C' fun x y => ?_
  have heq : C'.eval (Fin.append x y) = C.eval (embed (Fin.append x y)) := by
    simp only [C', ThrOfAndGate.eval, ltfEval]
    congr 2
    refine sum_congr rfl fun r _ => ?_
    split_ifs with hpos
    · congr 3
      rw [literalTermEval, literalTermEval, Bool.eq_iff_iff, decide_eq_true_iff,
        decide_eq_true_iff]
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hP, hN⟩
        exact ⟨fun a ha => by
            have hlt := hpos a ha
            simpa only [embed, hlt, dite_true] using hP ⟨a.val, hlt⟩ ha,
          fun a ha => by
            by_cases hlt : a.val < m + m
            · simpa only [embed, hlt, dite_true] using hN ⟨a.val, hlt⟩ ha
            · simp only [embed, hlt, dite_false]⟩
      · rintro ⟨hP, hN⟩
        exact ⟨fun j hj => by simpa only [embed, j.isLt, dite_true] using hP ⟨j.val, by omega⟩ hj,
          fun j hj => by simpa only [embed, j.isLt, dite_true] using hN ⟨j.val, by omega⟩ hj⟩
    · rw [zero_mul]
      push Not at hpos
      obtain ⟨a, ha, hge⟩ := hpos
      have hf : literalTermEval (C.posLits r) (C.negLits r) (embed (Fin.append x y)) = false := by
        rw [literalTermEval, decide_eq_false_iff_not]
        rintro ⟨hP, _⟩
        have hlt : ¬ a.val < m + m := by omega
        have := hP a ha
        simp only [embed, hlt, dite_false, Bool.false_eq_true] at this
      rw [hf, Bool.toNat_false, Nat.cast_zero, mul_zero]
  rw [heq, h (embed (Fin.append x y))]
  simp only [ip2Slice]
  congr 1
  · funext i
    have hlt : i.val < m + m := by omega
    change (if h : i.val < m + m then Fin.append x y ⟨i.val, h⟩ else false) = x i
    rw [dite_eq_left hlt]
    exact Fin.append_left x y i
  · funext i
    have hlt : m + i.val < m + m := by omega
    change (if h : m + i.val < m + m then Fin.append x y ⟨m + i.val, h⟩ else false) = y i
    rw [dite_eq_left hlt]
    exact Fin.append_right x y i

/-! ### 7. Theorem 3.3: `ip2Lang ∈ P` and all-`n` complexity separations -/

private theorem countP_range_testBit_zero :
    ∀ n : ℕ, (List.range n).countP (fun i => i.testBit 0) = n / 2
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.countP_append, countP_range_testBit_zero n, List.countP_singleton]
      rw [Nat.testBit_zero]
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
      simp only [dotProduct, univ_eq_empty, sum_empty, List.range_zero, List.countP_nil]
      rfl
  | k + 1, a, b => by
      rw [dotProduct, Fin.sum_univ_castSucc, List.range_succ, List.countP_append,
        List.countP_singleton]
      have hprefix :
          (List.range k).countP (fun i =>
            if hi : i < k + 1 then a ⟨i, hi⟩ && b ⟨i, hi⟩ else false) =
          (List.range k).countP (fun i =>
            if hi : i < k then a (⟨i, hi⟩ : Fin k).castSucc && b (⟨i, hi⟩ : Fin k).castSucc
            else false) := by
        refine List.countP_congr fun i hi => ?_
        have hik : i < k := List.mem_range.mp hi
        simp only [hik, Nat.lt_succ_of_lt hik, dite_true, Fin.castSucc_mk]
      rw [hprefix]
      have ih := dotProduct_eq_countP_testBit_zero (fun i : Fin k => a i.castSucc)
        (fun i : Fin k => b i.castSucc)
      change (∑ i : Fin k, a i.castSucc * b i.castSucc) = _ at ih
      rw [ih]
      simp only [Nat.lt_succ_self, dite_true, Fin.last, Bool.add_eq_xor, Bool.mul_eq_and,
        Nat.testBit_zero]
      set c := List.countP (fun i =>
        if hi : i < k then a (⟨i, hi⟩ : Fin k).castSucc && b (⟨i, hi⟩ : Fin k).castSucc
        else false) (List.range k)
      cases a ⟨k, Nat.lt_succ_self k⟩ <;> cases b ⟨k, Nat.lt_succ_self k⟩ <;>
        rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp [hc, Nat.add_mod]

private theorem ip2Slice_ofList_eq (w : List Bool) :
    ip2Slice w.length (BitString.ofList w.length w) =
      ((List.range (w.length / 2)).countP fun i =>
        w.getD i false && w.getD (w.length / 2 + i) false).testBit 0 := by
  rw [ip2Slice, dotProduct_eq_countP_testBit_zero]
  congr 1
  refine List.countP_congr fun i hi => ?_
  have hik : i < w.length / 2 := List.mem_range.mp hi
  simp only [hik, dite_true, BitString.ofList]

/-- **`ip2Lang ∈ P encBits`**: the padded inner-product language is decidable in polynomial time
on a multi-tape Turing machine. -/
theorem ip2Lang_mem_P : ip2Lang ∈ Complexity.P encBits := by
  refine Complexity.ofSlices_mem_P ?_
  have heq :
      (fun w : List Bool => ip2Slice w.length (BitString.ofList w.length w)) =
        fun w : List Bool =>
          ((List.range (w.length / 2)).countP fun i =>
            w.getD i false && w.getD (w.length / 2 + i) false).testBit 0 :=
    funext ip2Slice_ofList_eq
  rw [heq]
  have hdiv2 : ComputableInPolyTime (fun w : List Bool => w.length / 2) encBits encUnary := by
    have h : ComputableInPolyTime
        (fun w : List Bool => (List.range w.length).countP fun i => i.testBit 0)
        encBits encUnary := by
      polytime
    simpa only [countP_range_testBit_zero] using h
  polytime

/-- Hardwiring the optional trailing odd bit reduces a `MajOfThrGate n` approximating `ip2Slice n`
to a `MajOfThrGate (m + m)` (`m := n / 2`) with the same `topWeightL1` and at most the same error
rate. -/
private theorem exists_majOfThr_restrict_ip2Slice {n : ℕ} (C : MajOfThrGate n)
    (hE : #(univ.filter fun z : BitString n => C.eval z ≠ ip2Slice n z) *
        (4 * (C.topWeightL1 + 1)) ≤ 2 ^ n) :
    ∃ C' : MajOfThrGate (n / 2 + n / 2),
      C'.topWeightL1 = C.topWeightL1 ∧
      #(univ.filter fun p : BitString (n / 2) × BitString (n / 2) =>
        C'.eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2) * (4 * (C'.topWeightL1 + 1)) ≤
          2 ^ (2 * (n / 2)) := by
  set m : ℕ := n / 2
  let emb (b : Bool) (p : BitString m × BitString m) : BitString n :=
    fun i => if hi : i.val < m + m then Fin.append p.1 p.2 ⟨i.val, hi⟩ else b
  let Cb (b : Bool) : MajOfThrGate (m + m) := {
    gateCount := C.gateCount
    topWeight := C.topWeight
    topThreshold := C.topThreshold
    bottomWeight := fun j a => C.bottomWeight j ⟨a.val, by omega⟩
    bottomThreshold := fun j =>
      C.bottomThreshold j -
        ∑ i : Fin n with ¬ i.val < m + m, C.bottomWeight j i * (b.toNat : ℝ)
  }
  have hC (b : Bool) (p : BitString m × BitString m) :
      (Cb b).eval (Fin.append p.1 p.2) = C.eval (emb b p) := by
    simp only [Cb, MajOfThrGate.eval, ltfEval]
    congr 1
    funext j
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hsplit :
        (∑ i : Fin n, C.bottomWeight j i * ((emb b p i).toNat : ℝ)) =
          (∑ a : Fin (m + m),
              C.bottomWeight j ⟨a.val, by omega⟩ * ((Fin.append p.1 p.2 a).toNat : ℝ)) +
            ∑ i : Fin n with ¬ i.val < m + m, C.bottomWeight j i * (b.toNat : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n))
        (fun i : Fin n => i.val < m + m)]
      congr 1
      · refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun a _ => ⟨⟨a.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, a.isLt⟩, rfl⟩)
          (fun i hi => by simp only [emb, (mem_filter.mp hi).2, dite_true])
      · refine sum_congr rfl fun i hi => by simp only [emb, (mem_filter.mp hi).2, dite_false]
    rw [hsplit]
    constructor <;> intro h <;> linarith
  let Eb (b : Bool) := univ.filter fun p : BitString m × BitString m =>
    (Cb b).eval (Fin.append p.1 p.2) ≠ p.1 ⬝ᵥ p.2
  let E := univ.filter fun z : BitString n => C.eval z ≠ ip2Slice n z
  have hip_emb (b : Bool) (p : BitString m × BitString m) :
      ip2Slice n (emb b p) = p.1 ⬝ᵥ p.2 := by
    simp only [ip2Slice, emb, m]
    congr 1
    · funext i
      simp only [show i.val < n / 2 + n / 2 by omega, dite_true]
      exact Fin.append_left p.1 p.2 i
    · funext i
      simp only [show n / 2 + i.val < n / 2 + n / 2 by omega, dite_true]
      exact Fin.append_right p.1 p.2 i
  have hinj (b : Bool) : Function.Injective (emb b) := fun p₁ p₂ h => by
    ext i
    · have := congrFun h ⟨i.val, by omega⟩
      simp only [emb, show i.val < m + m by omega, dite_true] at this
      exact (Fin.append_left p₁.1 p₁.2 i).symm.trans (this.trans (Fin.append_left p₂.1 p₂.2 i))
    · have := congrFun h ⟨m + i.val, by omega⟩
      simp only [emb, show m + i.val < m + m by omega, dite_true] at this
      exact (Fin.append_right p₁.1 p₁.2 i).symm.trans (this.trans (Fin.append_right p₂.1 p₂.2 i))
  have hsub (b : Bool) : (Eb b).image (emb b) ⊆ E := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_filter] at hp ⊢
    exact ⟨mem_univ _, by rw [← hC b, hip_emb]; exact hp.2⟩
  by_cases heven : m + m = n
  · refine ⟨Cb false, rfl, ?_⟩
    have hcard_le : (Eb false).card ≤ E.card :=
      (Finset.card_image_of_injective _ (hinj false)).symm.trans_le (card_le_card (hsub false))
    change (Eb false).card * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)
    rw [show 2 * m = n by omega]
    exact (Nat.mul_le_mul_right _ hcard_le).trans hE
  · have hodd : n = m + m + 1 := by omega
    have hdisj : Disjoint ((Eb false).image (emb false)) ((Eb true).image (emb true)) := by
      rw [Finset.disjoint_left]
      intro z hz0 hz1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz0
      obtain ⟨_, _, h1⟩ := Finset.mem_image.mp hz1
      have := congrFun h1 ⟨m + m, by omega⟩
      simp only [emb, lt_irrefl, dite_false, Bool.true_eq_false] at this
    have hsum_card : (Eb false).card + (Eb true).card ≤ E.card := by
      calc (Eb false).card + (Eb true).card
          = ((Eb false).image (emb false)).card + ((Eb true).image (emb true)).card := by
            rw [Finset.card_image_of_injective _ (hinj false),
              Finset.card_image_of_injective _ (hinj true)]
        _ = ((Eb false).image (emb false) ∪ (Eb true).image (emb true)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ E.card := card_le_card (union_subset (hsub false) (hsub true))
    have hpow2 : 2 ^ n = 2 * 2 ^ (2 * m) := by rw [hodd, ← two_mul, pow_succ']
    by_cases hle : (Eb false).card ≤ (Eb true).card
    · refine ⟨Cb false, rfl, ?_⟩
      change (Eb false).card * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)
      nlinarith
    · refine ⟨Cb true, rfl, ?_⟩
      change (Eb true).card * (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)
      nlinarith

/-- For every `n ≥ 4` (sharp), every `MajOfThrGate n` approximating `ip2Slice n` within error
`1 / (4 * (W_top + 1))` (in particular, deciding it exactly) satisfies
`√(2 ^ (n / 2)) / (4 * (n / 2 + 2)) ≤ C.topWeightL1`. -/
theorem sqrt_two_pow_div_two_le_majOfThr_ip2Slice_approx {n : ℕ} (hn : 4 ≤ n)
    (C : MajOfThrGate n)
    (hE : #(univ.filter fun z : BitString n => C.eval z ≠ ip2Slice n z) *
        (4 * (C.topWeightL1 + 1)) ≤ 2 ^ n) :
    √((2 : ℝ) ^ (n / 2)) / (4 * (((n / 2 : ℕ) : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) := by
  obtain ⟨C', hW', hE'⟩ := exists_majOfThr_restrict_ip2Slice C hE
  simpa only [hW'] using sqrt_two_pow_le_majOfThr_dotProduct_approx (by omega : 2 ≤ n / 2) C' hE'

private theorem eventually_lt_two_pow_div {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    {c : ℕ} (hc : 0 < c) : ∀ᶠ n in atTop, s n < 2 ^ (n / c) := by
  obtain ⟨d, hd⟩ := hs
  have hg : PolynomiallyBounded (fun k : ℕ => (c * k + c) ^ d) := by fun_prop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hd
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hg.eventually_lt_two_pow
  rw [eventually_atTop]
  refine ⟨max N₁ (c * N₂), fun n hn => ?_⟩
  have h1 : s n ≤ n ^ d := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : n ≤ c * (n / c) + c := by
    have := Nat.div_add_mod n c
    have := Nat.mod_lt n hc
    omega
  have h3 : N₂ ≤ n / c := by
    have : c * N₂ ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; exact this)
  exact lt_of_le_of_lt (h1.trans (Nat.pow_le_pow_left h2 d)) (hN₂ (n / c) h3)

private theorem ip2Lang_ofFn_iff {n : ℕ} (x : BitString n) :
    List.ofFn x ∈ ip2Lang ↔ ip2Slice n x = true := by
  have hmem : List.ofFn x ∈ ip2Lang ↔
      ip2Slice (List.ofFn x).length (BitString.ofList (List.ofFn x).length (List.ofFn x)) = true :=
    Complexity.mem_ofSlices_iff ip2Slice (List.ofFn x)
  rw [hmem]
  have hslice :
      ip2Slice (List.ofFn x).length (BitString.ofList (List.ofFn x).length (List.ofFn x)) =
        ip2Slice n x := by
    rw [ip2Slice_ofList_eq, ip2Slice, dotProduct_eq_countP_testBit_zero]
    rw [List.length_ofFn]
    congr 1
    refine List.countP_congr fun i hi => ?_
    have hik : i < n / 2 := List.mem_range.mp hi
    simp only [hik, dite_true, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega : i < (List.ofFn x).length),
      List.getElem?_eq_getElem (by simp; omega : n / 2 + i < (List.ofFn x).length),
      Option.getD_some, List.getElem_ofFn]
  rw [hslice]

private theorem notMem_majOfThrClass_of_even_ip2Slice {L : Set (List Bool)}
    (hagree : ∀ n, n % 2 = 0 → ∀ z : BitString n, List.ofFn z ∈ L ↔ ip2Slice n z = true) :
    L ∉ MajOfThrClass := by
  rintro ⟨s, hs, hC⟩
  have hpoly : PolynomiallyBounded (fun n => (4 * (n / 2 + 2) * s n) ^ 2) := by
    have hdiv : PolynomiallyBounded (fun n => n / 2) :=
      PolynomiallyBounded.id.mono (Eventually.of_forall fun n => Nat.div_le_self n 2)
    fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_two_pow_div hpoly (c := 2) (by decide))
  let n := 2 * max N 2
  obtain ⟨C, hW, heval⟩ := hC n
  have hslice (z : BitString n) : C.eval z = ip2Slice n z :=
    Bool.eq_iff_iff.mpr ((heval z).symm.trans (hagree n (by omega) z))
  have hE0 : #(univ.filter fun z : BitString n => C.eval z ≠ ip2Slice n z) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro z _
    exact not_not.mpr (hslice z)
  have hlb := sqrt_two_pow_div_two_le_majOfThr_ip2Slice_approx (by omega : 4 ≤ n) C
    (by rw [hE0]; simp)
  have hmul : √((2 : ℝ) ^ (n / 2)) ≤ ((4 * (n / 2 + 2) * s n : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hlb
    cast_nlinarith [hW, hlb]
  have hsq : (2 : ℝ) ^ (n / 2) ≤ (((4 * (n / 2 + 2) * s n) ^ 2 : ℕ) : ℝ) := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg ((2 : ℝ) ^ (n / 2))]) hmul
    rw [Real.sq_sqrt (by positivity)] at this
    simpa only [Nat.cast_pow] using this
  have hnat : 2 ^ (n / 2) ≤ (4 * (n / 2 + 2) * s n) ^ 2 := by exact_mod_cast hsq
  have hub := hN n (by omega)
  omega

/-- **`ip2Lang ∉ MAJ ∘ THR`**: no polynomially bounded top `ℓ₁`-weight `MAJ ∘ THR` family (even
with unrestricted bottom real weights and gate count) decides `ip2Lang`. -/
theorem ip2Lang_notMem_majOfThrClass : ip2Lang ∉ MajOfThrClass :=
  notMem_majOfThrClass_of_even_ip2Slice fun _ _ z => ip2Lang_ofFn_iff z

/-- **`ip2Lang ∉ THR_∞ ∘ AND`**: no polynomially sparse unrestricted-degree real literal PTF
family decides `ip2Lang`. -/
theorem ip2Lang_notMem_thrOfAndClass : ip2Lang ∉ ThrOfAndClass := by
  rintro ⟨s, hs, hC⟩
  have hsq : PolynomiallyBounded (fun n => (s n + 1) ^ 2) := by fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_two_pow_div hsq (c := 2) (by decide))
  obtain ⟨C, ht, heval⟩ := hC N
  have hslice (z : BitString N) : C.eval z = ip2Slice N z :=
    Bool.eq_iff_iff.mpr ((heval z).symm.trans (ip2Lang_ofFn_iff z))
  have hlb := two_pow_div_two_le_thrOfAnd_ip2Slice_succ_sq C hslice
  have hub := hN N le_rfl
  have hmono : (C.termCount + 1) ^ 2 ≤ (s N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- On every even-length input `z : BitString n` (`n % 2 = 0`), `ip2Slice n z` agrees with
membership in the canonical unmarked inner-product language `Cslib.Language.innerProduct`. -/
theorem ofFn_mem_innerProduct_iff_ip2Slice {n : ℕ} (hn : n % 2 = 0) (z : BitString n) :
    List.ofFn z ∈ Cslib.Language.innerProduct ↔ ip2Slice n z = true := by
  let x : BitString (n / 2) := fun i => z ⟨i.val, by omega⟩
  let y : BitString (n / 2) := fun i => z ⟨n / 2 + i.val, by omega⟩
  have hlist : List.ofFn z = List.ofFn x ++ List.ofFn y := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn]
      omega
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
      by_cases hi : i < n / 2
      · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hi),
          List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),
          List.getElem_ofFn]
        simp only [List.length_ofFn, x, y]
        exact congrArg z (Fin.ext (by dsimp only; omega))
  rw [hlist, Cslib.Language.ofFn_append_mem_innerProduct_iff]
  rfl

/-- **`Cslib.Language.innerProduct ∉ MAJ ∘ THR`**: the canonical even-length inner-product language
cannot be decided by any polynomially bounded top `ℓ₁`-weight `MAJ ∘ THR` family. -/
theorem innerProduct_notMem_majOfThrClass : Cslib.Language.innerProduct ∉ MajOfThrClass :=
  notMem_majOfThrClass_of_even_ip2Slice fun _ hn z => ofFn_mem_innerProduct_iff_ip2Slice hn z

/-- **`Cslib.Language.innerProduct ∉ THR_∞ ∘ AND`**. -/
theorem innerProduct_notMem_thrOfAndClass : Cslib.Language.innerProduct ∉ ThrOfAndClass := by
  rintro ⟨s, hs, hC⟩
  have hsq : PolynomiallyBounded (fun n => (s n + 1) ^ 2) := by fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_two_pow_div hsq (c := 2) (by decide))
  let n := 2 * N
  obtain ⟨C, ht, heval⟩ := hC n
  have hslice (z : BitString n) : C.eval z = ip2Slice n z :=
    Bool.eq_iff_iff.mpr ((heval z).symm.trans
      (ofFn_mem_innerProduct_iff_ip2Slice (by omega) z))
  have hlb := two_pow_div_two_le_thrOfAnd_ip2Slice_succ_sq C hslice
  have hub := hN n (by omega)
  have hmono : (C.termCount + 1) ^ 2 ≤ (s n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- **`P ⊄ MAJ ∘ THR`**. -/
theorem P_not_subset_majOfThrClass : ¬ Complexity.P encBits ⊆ MajOfThrClass :=
  fun h => ip2Lang_notMem_majOfThrClass (h ip2Lang_mem_P)

/-- **`P ⊄ THR_∞ ∘ AND`**. -/
theorem P_not_subset_thrOfAndClass : ¬ Complexity.P encBits ⊆ ThrOfAndClass :=
  fun h => ip2Lang_notMem_thrOfAndClass (h ip2Lang_mem_P)

end Cslib.Circuits.Boolean.WeightedThreshold
