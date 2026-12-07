/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.Support
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Exact Leaf-Weighting and Direct-Sum Identities for De Morgan and Monotone Formulas

This module establishes self-contained elementary pigeonhole-restriction identities for De Morgan
and monotone Boolean formula leaf size (`Cslib.Circuits.Boolean.formulaSize` and
`Cslib.Circuits.Monotone.eformulaSize`) under variable-block AND/OR composition, disjoint-variable
direct sums, and variable-weight perturbations.

1. **Exact Substitution Leaf-Size Laws (`Formula.leafSize_bind`, `Formula.weightedLeafSize_bind`)**:
   Over any signature `σ`, substituting formulas `s : Fin n → Formula σ m` into `F : Formula σ n`
   yields the exact identity
   `(F.bind s).weightedLeafSize w = ∑ i, F.leafSizeIn {i} * (s i).weightedLeafSize w`.
2. **Exact Leaf-Weighting Composition Identity**:
   For any total Boolean function `f : BooleanFunction n` (or partial Boolean function
   `f : BitString n → Option Bool`) and positive weights `w : Fin n → ℕ` (`∀ i, 1 ≤ w i`),
   composing each variable `x_i` with an independent `w i`-way conjunction (`compAnd w f`) or
   disjunction (`compOr w f`) satisfies the exact identity
   `formulaSize (compAnd w f) = weightedFormulaSize w f` and
   `formulaSize (compOr w f) = weightedFormulaSize w f`, and identically for partial De Morgan
   formulas (`partialFormulaSize_partialCompAnd_eq_partialWeightedFormulaSize`,
   `partialFormulaSize_partialCompOr_eq_partialWeightedFormulaSize`) and monotone formulas
   (`Monotone.eformulaSize_compAnd_eq_eweightedFormulaSize`,
   `Monotone.eformulaSize_compOr_eq_eweightedFormulaSize`, extended-valued in `ℕ∞` like
   `Monotone.eformulaDepth` so non-monotone functions have value `⊤`).
   As an immediate uniform specialization for block composition (`f ⋄ g`) using
   `Cslib.threshold k k` (`AND_k`) and `Cslib.threshold k 1` (`OR_k`),
   `formulaSize (f ⋄ Cslib.threshold k k) = k * formulaSize f` and
   `formulaSize (f ⋄ Cslib.threshold k 1) = k * formulaSize f` for every `k ≥ 1`.
3. **Exact Disjoint-Variable Direct-Sum Identities**:
   For any two total (or partial) Boolean functions `f`, `g` on disjoint variable sets, whenever
   both take the value `false` (resp. `true`), the weighted and unweighted De Morgan and monotone
   formula sizes of `disjointOr f g` (resp. `disjointAnd f g`) equal the exact sum of the formula
   sizes of `f` and `g`.
4. **Exact Leaf-Multiplicity and Single-Variable Duplication (`dupAnd`)**:
   Duplicating coordinate `i` via conjunction with one fresh bit (`dupAnd i f : BooleanFunction
   (n + 1)`) satisfies `formulaSize (dupAnd i f) = weightedFormulaSize (bumpWeight i 1) f`.
   Consequently, `formulaSize (dupAnd i f) = formulaSize f ↔ ¬ EssentialAt f i`, and for any
   essential coordinate `i`, `formulaSize (dupAnd i f) = formulaSize f + 1` holds if and only if
   some minimum-size De Morgan formula for `f` reads `x_i` exactly once. More generally, for any
   `K > formulaSize f`, the quotient and remainder of `formulaSize (compAnd (lexWeight i K) f)`
   by `K` recover `formulaSize f` and `minOptimalLeafOcc f i` exactly.

## Main definitions

* `Cslib.Circuits.Formula.weightedLeafSize`: leaf count of a formula weighted by `w : Fin n → ℕ`.
* `Cslib.Circuits.Boolean.weightedFormulaSize`: least weighted leaf size of a De Morgan formula.
* `Cslib.Circuits.Boolean.FormulaAgreesWith`,
  `Cslib.Circuits.Boolean.partialWeightedFormulaSize`,
  `Cslib.Circuits.Boolean.partialFormulaSize`: partial-function agreement and least (weighted)
  De Morgan formula leaf size.
* `Cslib.Circuits.Boolean.compAnd`, `Cslib.Circuits.Boolean.compOr`,
  `Cslib.Circuits.Boolean.partialCompAnd`, `Cslib.Circuits.Boolean.partialCompOr`: variable-block
  AND/OR compositions.
* `Cslib.Circuits.Boolean.disjointOr`, `Cslib.Circuits.Boolean.disjointAnd`,
  `Cslib.Circuits.Boolean.partialDisjointOr`, `Cslib.Circuits.Boolean.partialDisjointAnd`:
  disjoint-variable disjunctions and conjunctions.
* `Cslib.Circuits.Boolean.bumpWeight`, `Cslib.Circuits.Boolean.lexWeight`,
  `Cslib.Circuits.Boolean.dupAnd`, `Cslib.Circuits.Boolean.minOptimalLeafOcc`: leaf-weight
  perturbations and minimum optimal leaf multiplicity.
* `Cslib.Circuits.Monotone.eweightedFormulaSize`, `Cslib.Circuits.Monotone.eformulaSize`: least
  (weighted) leaf size of a monotone formula in `ℕ∞`, or `⊤` when no monotone formula computes `f`.

## Main results

* `Cslib.Circuits.Formula.leafSize_bind`, `Cslib.Circuits.Formula.weightedLeafSize_bind`: exact
  weighted leaf size under formula substitution.
* `Cslib.Circuits.Boolean.formulaSize_compAnd_eq_weightedFormulaSize`,
  `Cslib.Circuits.Boolean.formulaSize_compOr_eq_weightedFormulaSize`: exact leaf-weighting
  identities for total De Morgan formulas.
* `Cslib.Circuits.Boolean.partialFormulaSize_partialCompAnd_eq_partialWeightedFormulaSize`,
  `Cslib.Circuits.Boolean.partialFormulaSize_partialCompOr_eq_partialWeightedFormulaSize`: exact
  leaf-weighting identities for partial De Morgan formulas.
* `Cslib.Circuits.Boolean.formulaSize_blockCompose_threshold_self`,
  `Cslib.Circuits.Boolean.formulaSize_blockCompose_threshold_one`: exact multiplicativity of De
  Morgan formula size under `f ⋄ Cslib.threshold k k` and `f ⋄ Cslib.threshold k 1`.
* `Cslib.Circuits.Boolean.weightedFormulaSize_disjointOr_eq_add`,
  `Cslib.Circuits.Boolean.formulaSize_disjointOr_eq_add`,
  `Cslib.Circuits.Boolean.weightedFormulaSize_disjointAnd_eq_add`,
  `Cslib.Circuits.Boolean.formulaSize_disjointAnd_eq_add`,
  `Cslib.Circuits.Boolean.partialFormulaSize_partialDisjointOr_eq_add`,
  `Cslib.Circuits.Boolean.partialFormulaSize_partialDisjointAnd_eq_add`: exact direct-sum
  identities for total and partial De Morgan formulas.
* `Cslib.Circuits.Boolean.formulaSize_dupAnd_eq`,
  `Cslib.Circuits.Boolean.formulaSize_dupAnd_eq_self_iff`,
  `Cslib.Circuits.Boolean.formulaSize_dupAnd_eq_add_one_iff_of_essentialAt`,
  `Cslib.Circuits.Boolean.weightedFormulaSize_lexWeight_eq`: exact leaf-multiplicity and
  read-once-variable recovery via leaf weighting.
* `Cslib.Circuits.Monotone.eformulaSize_ne_top_iff`,
  `Cslib.Circuits.Monotone.eformulaSize_compAnd_eq_eweightedFormulaSize`,
  `Cslib.Circuits.Monotone.eformulaSize_compOr_eq_eweightedFormulaSize`,
  `Cslib.Circuits.Monotone.eformulaSize_disjointOr_eq_add`,
  `Cslib.Circuits.Monotone.eformulaSize_disjointAnd_eq_add`: finiteness characterization and exact
  leaf-weighting and direct-sum identities for monotone formulas in `ℕ∞`.

## References

General background on Boolean formula size and composition:
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 6–7][Jukna2012]
-/

public section

namespace Cslib.Circuits

universe v

open scoped Cslib.Circuits

/-! ### Weighted leaf size and exact substitution laws -/

namespace Formula

variable {σ : Signature.{v}} {n m : ℕ}

/-- The weighted leaf size of a formula with nonnegative integer leaf weights `w : Fin n → ℕ`:
each leaf labelled `input i` contributes `w i`, and nullary operations contribute `0`. -/
@[expose] def weightedLeafSize (w : Fin n → ℕ) : Formula σ n → ℕ
  | input i => w i
  | gate _ args => ∑ j, (args j).weightedLeafSize w

@[simp] theorem weightedLeafSize_input (w : Fin n → ℕ) (i : Fin n) :
    (input i : Formula σ n).weightedLeafSize w = w i :=
  rfl

@[simp] theorem weightedLeafSize_gate (w : Fin n → ℕ) (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).weightedLeafSize w = ∑ j, (args j).weightedLeafSize w :=
  rfl

/-- Weighted leaf size equals the dot product of `w` with the per-variable leaf multiplicities. -/
theorem weightedLeafSize_eq_sum_leafSizeIn (w : Fin n → ℕ) (F : Formula σ n) :
    F.weightedLeafSize w = ∑ i : Fin n, w i * F.leafSizeIn {i} := by
  induction F with
  | input j =>
    simp only [weightedLeafSize_input, leafSizeIn_input, Finset.mem_singleton, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | gate op args ih =>
    simp only [weightedLeafSize_gate, leafSizeIn_gate, ih, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Unit weights recover `Formula.leafSize`. -/
@[simp] theorem weightedLeafSize_one (F : Formula σ n) :
    F.weightedLeafSize (fun _ => 1) = F.leafSize := by
  induction F with
  | input _ => rfl
  | gate op args ih => simp only [weightedLeafSize_gate, leafSize_gate, ih]

/-- Constant weight `k` scales `Formula.leafSize` by `k`. -/
@[simp] theorem weightedLeafSize_const_weight (k : ℕ) (F : Formula σ n) :
    F.weightedLeafSize (fun _ => k) = k * F.leafSize := by
  induction F with
  | input _ => simp
  | gate op args ih => simp only [weightedLeafSize_gate, leafSize_gate, ih, Finset.mul_sum]

/-- Monotonicity of `weightedLeafSize` in the weight vector. -/
theorem weightedLeafSize_mono {w₁ w₂ : Fin n → ℕ} (h : ∀ i, w₁ i ≤ w₂ i) (F : Formula σ n) :
    F.weightedLeafSize w₁ ≤ F.weightedLeafSize w₂ := by
  induction F with
  | input i => exact h i
  | gate op args ih => exact Finset.sum_le_sum fun j _ => ih j

/-- Positive weights (`≥ 1`) bound `leafSize` from above. -/
theorem leafSize_le_weightedLeafSize {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (F : Formula σ n) :
    F.leafSize ≤ F.weightedLeafSize w :=
  F.weightedLeafSize_one ▸ F.weightedLeafSize_mono hw

/-- Exact weighted leaf size under `Formula.bind`. -/
theorem weightedLeafSize_bind (w : Fin m → ℕ) (F : Formula σ n) (s : Fin n → Formula σ m) :
    (F.bind s).weightedLeafSize w = ∑ i : Fin n, F.leafSizeIn {i} * (s i).weightedLeafSize w := by
  induction F with
  | input j =>
    simp only [input_bind, leafSizeIn_input, Finset.mem_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | gate op args ih =>
    simp only [gate_bind, weightedLeafSize_gate, leafSizeIn_gate, ih, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Exact leaf size under `Formula.bind`. -/
theorem leafSize_bind (F : Formula σ n) (s : Fin n → Formula σ m) :
    (F.bind s).leafSize = ∑ i : Fin n, F.leafSizeIn {i} * (s i).leafSize := by
  simpa only [weightedLeafSize_one] using F.weightedLeafSize_bind (fun _ => 1) s

/-- Exact per-set leaf count under `Formula.bind`. -/
theorem leafSizeIn_bind (Y : Finset (Fin m)) (F : Formula σ n) (s : Fin n → Formula σ m) :
    (F.bind s).leafSizeIn Y = ∑ i : Fin n, F.leafSizeIn {i} * (s i).leafSizeIn Y := by
  induction F with
  | input j =>
    simp only [input_bind, leafSizeIn_input, Finset.mem_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | gate op args ih =>
    simp only [gate_bind, leafSizeIn_gate, ih, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Weighted leaf size under renaming pulls the weight vector back along `f`. -/
@[simp] theorem weightedLeafSize_rename (w : Fin m → ℕ) (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).weightedLeafSize w = F.weightedLeafSize (w ∘ f) := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [rename, gate_bind, weightedLeafSize_gate] at ih ⊢
    simp only [ih]

/-- Weighted leaf size of `Formula.const` is `0`. -/
@[simp] theorem weightedLeafSize_const (w : Fin n → ℕ) (c : Bool) :
    (const c : Formula Boolean.signature n).weightedLeafSize w = 0 :=
  rfl

/-- Negation preserves weighted leaf size. -/
@[simp] theorem weightedLeafSize_not (w : Fin n → ℕ) (F : Formula Boolean.signature n) :
    F.not.weightedLeafSize w = F.weightedLeafSize w :=
  Fin.sum_univ_one _

/-- Conjunction adds weighted leaf sizes. -/
@[simp] theorem weightedLeafSize_and (w : Fin n → ℕ) (F G : Formula Boolean.signature n) :
    (F.and G).weightedLeafSize w = F.weightedLeafSize w + G.weightedLeafSize w :=
  Fin.sum_univ_two _

/-- Disjunction adds weighted leaf sizes. -/
@[simp] theorem weightedLeafSize_or (w : Fin n → ℕ) (F G : Formula Boolean.signature n) :
    (F.or G).weightedLeafSize w = F.weightedLeafSize w + G.weightedLeafSize w :=
  Fin.sum_univ_two _

/-- Negation normal form preserves weighted leaf size. -/
@[simp] theorem weightedLeafSize_nnf (w : Fin n → ℕ) (F : Formula Boolean.signature n) (b : Bool) :
    (F.nnf b).weightedLeafSize w = F.weightedLeafSize w := by
  induction F generalizing b with
  | input i => cases b <;> simp [nnf]
  | gate op args ih =>
    cases op <;> cases b <;> simp [nnf, ih, Fin.sum_univ_two]

/-- Adding `M` to the weight of coordinate `i` adds `M * F.leafSizeIn {i}` to `F.leafSize`. -/
theorem weightedLeafSize_update_one (i : Fin n) (M : ℕ) (F : Formula σ n) :
    F.weightedLeafSize (Function.update (fun _ => 1) i (1 + M)) =
      F.leafSize + M * F.leafSizeIn {i} := by
  induction F with
  | input j =>
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  | gate op args ih =>
    simp only [weightedLeafSize_gate, leafSize_gate, leafSizeIn_gate, ih, Finset.sum_add_distrib,
      Finset.mul_sum]

/-- Lexicographic weight vector `(K, ..., K + 1, ..., K)` evaluates to
`K * F.leafSize + F.leafSizeIn {i}`. -/
theorem weightedLeafSize_update_const (i : Fin n) (K : ℕ) (F : Formula σ n) :
    F.weightedLeafSize (Function.update (fun _ => K) i (K + 1)) =
      K * F.leafSize + F.leafSizeIn {i} := by
  induction F with
  | input j =>
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  | gate op args ih =>
    simp only [weightedLeafSize_gate, leafSize_gate, leafSizeIn_gate, ih, Finset.sum_add_distrib,
      Finset.mul_sum]

/-- Block-selection substitution: keep `input i` at pivot `(i, p i)` and substitute a leaf-free
formula `c` everywhere else in block `i`. -/
private def blockSelect {w : Fin n → ℕ} (p : ∀ i : Fin n, Fin (w i)) (c : Formula σ n)
    (u : Fin (∑ k, w k)) : Formula σ n :=
  match finSigmaFinEquiv.symm u with
  | ⟨i, j⟩ => if j = p i then input i else c

private theorem blockSelect_apply {w : Fin n → ℕ} (p : ∀ i : Fin n, Fin (w i)) (c : Formula σ n)
    (i : Fin n) (j : Fin (w i)) :
    blockSelect p c (finSigmaFinEquiv ⟨i, j⟩) = if j = p i then input i else c := by
  unfold blockSelect
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- Pigeonhole selection of a minimum-occurrence coordinate in each nonempty block `Fin (w i)`. -/
private theorem exists_min_block_pivot {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (G : Formula σ (∑ k, w k)) :
    ∃ p : ∀ i : Fin n, Fin (w i),
      ∀ i : Fin n,
        w i * G.leafSizeIn {finSigmaFinEquiv ⟨i, p i⟩} ≤
          ∑ j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} := by
  have hblk (i : Fin n) :
      ∃ j₀ : Fin (w i),
        w i * G.leafSizeIn {finSigmaFinEquiv ⟨i, j₀⟩} ≤
          ∑ j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} := by
    have hne : (Finset.univ : Finset (Fin (w i))).Nonempty :=
      ⟨⟨0, hw i⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (w i)))
        (fun j => G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩}) hne
    refine ⟨j₀, ?_⟩
    calc w i * G.leafSizeIn {finSigmaFinEquiv ⟨i, j₀⟩}
        = ∑ _j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j₀⟩} := by simp
      _ ≤ ∑ j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} :=
          Finset.sum_le_sum fun j _ => hj₀ j (Finset.mem_univ j)
  choose p hp using hblk
  exact ⟨p, hp⟩

/-- Sum of per-block leaf counts over `finSigmaFinEquiv` equals the total `leafSize`. -/
private theorem sum_sum_leafSizeIn_finSigmaFinEquiv (w : Fin n → ℕ)
    (G : Formula σ (∑ k, w k)) :
    (∑ i : Fin n, ∑ j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩}) = G.leafSize := by
  rw [← Fintype.sum_sigma (f := fun q : Σ i : Fin n, Fin (w i) =>
    G.leafSizeIn {finSigmaFinEquiv q})]
  have hbij := Equiv.sum_comp finSigmaFinEquiv (fun u : Fin (∑ k, w k) => G.leafSizeIn {u})
  rw [hbij, sum_leafSizeIn_singleton, leafSizeIn_univ]

/-- Pigeonhole block-projection bound: substituting `blockSelect p c` (with `c` leaf-free and `p`
chosen by `exists_min_block_pivot`) yields weighted leaf size at most `G.leafSize`. -/
private theorem weightedLeafSize_bind_blockSelect_le {w : Fin n → ℕ}
    {p : ∀ i : Fin n, Fin (w i)} {c : Formula σ n} (hc : c.weightedLeafSize w = 0)
    (G : Formula σ (∑ k, w k))
    (hp : ∀ i : Fin n,
      w i * G.leafSizeIn {finSigmaFinEquiv ⟨i, p i⟩} ≤
        ∑ j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩}) :
    (G.bind (blockSelect p c)).weightedLeafSize w ≤ G.leafSize := by
  rw [weightedLeafSize_bind, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin (w i),
        G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} *
          (blockSelect p c (finSigmaFinEquiv ⟨i, j⟩)).weightedLeafSize w) =
      w i * G.leafSizeIn {finSigmaFinEquiv ⟨i, p i⟩} := by
    intro i
    have hterm : ∀ j : Fin (w i),
        G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} *
          (blockSelect p c (finSigmaFinEquiv ⟨i, j⟩)).weightedLeafSize w =
        if j = p i then G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} * w i else 0 := by
      intro j
      rw [blockSelect_apply]
      split_ifs <;> simp [hc]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
  simp_rw [hinner]
  calc ∑ i : Fin n, w i * G.leafSizeIn {finSigmaFinEquiv ⟨i, p i⟩}
      ≤ ∑ i : Fin n, ∑ j : Fin (w i), G.leafSizeIn {finSigmaFinEquiv ⟨i, j⟩} :=
        Finset.sum_le_sum fun i _ => hp i
    _ = G.leafSize := sum_sum_leafSizeIn_finSigmaFinEquiv w G

/-- Splitting `∑ u : Fin (n + m), ...` with `Fin.addCases` gives the exact sum of the weighted
leaf sizes of the left and right leaf-free-projected formulas. -/
private theorem weightedLeafSize_left_add_right (cL : Fin n → Formula σ m)
    (cR : Fin m → Formula σ n) (hcL : ∀ i, (cL i).leafSize = 0) (hcR : ∀ j, (cR j).leafSize = 0)
    (w₁ : Fin n → ℕ) (w₂ : Fin m → ℕ) (H : Formula σ (n + m)) :
    (H.bind (Fin.addCases (motive := fun _ => Formula σ n) input cR)).weightedLeafSize w₁ +
      (H.bind (Fin.addCases (motive := fun _ => Formula σ m) cL input)).weightedLeafSize w₂ =
      H.weightedLeafSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂) := by
  have hcLw (i : Fin n) : (cL i).weightedLeafSize w₂ = 0 := by
    rw [weightedLeafSize_eq_sum_leafSizeIn]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (cL i).leafSizeIn {j} = 0 :=
      Nat.le_zero.1 ((leafSizeIn_le_leafSize _ _).trans_eq (hcL i))
    simp [this]
  have hcRw (j : Fin m) : (cR j).weightedLeafSize w₁ = 0 := by
    rw [weightedLeafSize_eq_sum_leafSizeIn]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (cR j).leafSizeIn {i} = 0 :=
      Nat.le_zero.1 ((leafSizeIn_le_leafSize _ _).trans_eq (hcR j))
    simp [this]
  rw [weightedLeafSize_bind, weightedLeafSize_bind, weightedLeafSize_eq_sum_leafSizeIn,
    Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, weightedLeafSize_input, hcLw, hcRw, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Formula

/-! ### Weighted and partial De Morgan formula size -/

namespace Boolean

open Formula

variable {n m : ℕ}

/-- Every `n`-variable Boolean function has De Morgan formula leaf size at most `n * 2 ^ n`
(via its disjunctive normal form of minterms). -/
theorem formulaSize_le_mul_two_pow (f : BooleanFunction n) :
    formulaSize f ≤ n * 2 ^ n := by
  classical
  let T : Finset (BitString n) := Finset.univ.filter fun z => f z = true
  let F : Formula signature n := orList (T.toList.map minterm)
  have hF : F.Computes interpretation f := fun x => by
    rw [Bool.eq_iff_iff]
    simp only [F, T, eval_orList, List.any_eq_true, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hxz⟩ => by
        rw [eval_minterm, decide_eq_true_eq] at hxz; exact hxz ▸ hz,
      fun hx => ⟨minterm x, ⟨x, hx, rfl⟩, by simp⟩⟩
  have hcard : T.card ≤ 2 ^ n := by
    calc T.card ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_univ T
      _ = 2 ^ n := by simp [BitString]
  calc formulaSize f ≤ F.leafSize := formulaSize_le hF
    _ = (T.toList.map (fun z => (minterm z).leafSize)).sum := by
        simp [F, List.map_map, Function.comp_def]
    _ = T.card * n := by
        simp [leafSize_minterm, List.sum_replicate]
    _ ≤ 2 ^ n * n := Nat.mul_le_mul_right n hcard
    _ = n * 2 ^ n := Nat.mul_comm _ _

/-- The least weighted leaf size of a De Morgan formula computing `f`, with leaf weights `w`. -/
noncomputable def weightedFormulaSize (w : Fin n → ℕ) (f : BooleanFunction n) : ℕ :=
  sInf {L | ∃ F : Formula signature n, F.Computes interpretation f ∧ F.weightedLeafSize w = L}

/-- `weightedFormulaSize w f` is at most the weighted leaf size of every formula computing `f`. -/
theorem weightedFormulaSize_le {w : Fin n → ℕ} {f : BooleanFunction n} {F : Formula signature n}
    (hF : F.Computes interpretation f) :
    weightedFormulaSize w f ≤ F.weightedLeafSize w :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- Some De Morgan formula computing `f` attains `weightedFormulaSize w f`. -/
theorem exists_computes_weightedLeafSize_eq (w : Fin n → ℕ) (f : BooleanFunction n) :
    ∃ F : Formula signature n,
      F.Computes interpretation f ∧ F.weightedLeafSize w = weightedFormulaSize w f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes f
  exact Nat.sInf_mem
    (s := {L | ∃ F : Formula signature n, F.Computes interpretation f ∧ F.weightedLeafSize w = L})
    ⟨_, F, hF, rfl⟩

/-- Lower bounds on `weightedFormulaSize w f` are lower bounds on all formulas computing `f`. -/
theorem le_weightedFormulaSize_iff {w : Fin n → ℕ} {f : BooleanFunction n} {k : ℕ} :
    k ≤ weightedFormulaSize w f ↔
      ∀ F : Formula signature n, F.Computes interpretation f → k ≤ F.weightedLeafSize w :=
  ⟨fun h _ hF => h.trans (weightedFormulaSize_le hF), fun h => by
    obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq w f
    exact hL ▸ h F hF⟩

/-- Unit weights recover `formulaSize`. -/
@[simp] theorem weightedFormulaSize_one (f : BooleanFunction n) :
    weightedFormulaSize (fun _ => 1) f = formulaSize f := by
  apply le_antisymm
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    exact (weightedFormulaSize_le hF).trans_eq (by rw [weightedLeafSize_one, hL])
  · obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq (fun _ => 1) f
    exact (formulaSize_le hF).trans_eq (by rw [← weightedLeafSize_one, hL])

/-- Constant weight `k` scales `formulaSize` by `k`. -/
@[simp] theorem weightedFormulaSize_const_weight (k : ℕ) (f : BooleanFunction n) :
    weightedFormulaSize (fun _ => k) f = k * formulaSize f := by
  apply le_antisymm
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    exact (weightedFormulaSize_le hF).trans_eq (by rw [weightedLeafSize_const_weight, hL])
  · obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq (fun _ => k) f
    rw [← hL, weightedLeafSize_const_weight]
    exact Nat.mul_le_mul_left k (formulaSize_le hF)

/-- Monotonicity of `weightedFormulaSize` in the weight vector. -/
theorem weightedFormulaSize_mono {w₁ w₂ : Fin n → ℕ} (h : ∀ i, w₁ i ≤ w₂ i)
    (f : BooleanFunction n) :
    weightedFormulaSize w₁ f ≤ weightedFormulaSize w₂ f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq w₂ f
  exact (weightedFormulaSize_le hF).trans ((F.weightedLeafSize_mono h).trans_eq hL)

/-- For positive weights (`≥ 1`), `formulaSize f ≤ weightedFormulaSize w f`. -/
theorem formulaSize_le_weightedFormulaSize {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (f : BooleanFunction n) :
    formulaSize f ≤ weightedFormulaSize w f :=
  weightedFormulaSize_one f ▸ weightedFormulaSize_mono hw f

/-- Constant functions have weighted formula size `0`. -/
@[simp] theorem weightedFormulaSize_const (w : Fin n → ℕ) (b : Bool) :
    weightedFormulaSize w (fun _ : BitString n => b) = 0 :=
  Nat.le_zero.1 (weightedFormulaSize_le (F := const b) fun _ => rfl)

/-- Negating a Boolean function preserves weighted formula size. -/
@[simp] theorem weightedFormulaSize_not (w : Fin n → ℕ) (f : BooleanFunction n) :
    weightedFormulaSize w (fun x => !f x) = weightedFormulaSize w f := by
  have hle (g : BooleanFunction n) :
      weightedFormulaSize w (fun x => !g x) ≤ weightedFormulaSize w g := by
    obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq w g
    exact (weightedFormulaSize_le (F := F.not) fun x => by simp [hF x]).trans_eq
      (by rw [weightedLeafSize_not, hL])
  exact le_antisymm (hle f) (by simpa only [Bool.not_not] using hle (fun x => !f x))

/-- Formula size is invariant under reindexing coordinates by an equivalence `e : Fin m ≃ Fin n`. -/
theorem formulaSize_comp_equiv (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    formulaSize (fun x : BitString m => f (fun i => x (e.symm i))) = formulaSize f := by
  apply le_antisymm
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
    exact (formulaSize_le (F := F.rename e.symm) fun x => by
      rw [Formula.eval_rename]; exact hF (x ∘ e.symm)).trans_eq
        (by rw [Formula.leafSize_rename, hL])
  · obtain ⟨G, hG, hL⟩ :=
      exists_computes_leafSize_eq (fun x : BitString m => f (fun i => x (e.symm i)))
    refine (formulaSize_le (F := G.rename e) fun x => ?_).trans_eq
      (by rw [Formula.leafSize_rename, hL])
    rw [Formula.eval_rename]
    have h := hG (x ∘ e)
    simpa [Function.comp_def] using h

/-! ### Partial De Morgan formulas -/

/-- A De Morgan formula `F` agrees with a partial Boolean function `f : BitString n → Option Bool`
when `F` outputs `b` on every input `x` where `f x = some b`. -/
@[expose] def FormulaAgreesWith (F : Formula signature n) (f : BitString n → Option Bool) : Prop :=
  ∀ x b, f x = some b → F.eval interpretation x = b

/-- Every formula computing a total completion of `f` agrees with `f`. -/
theorem exists_formulaAgreesWith (f : BitString n → Option Bool) :
    ∃ F : Formula signature n, FormulaAgreesWith F f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (fun x => (f x).getD false)
  exact ⟨F, fun x b hx => (hF x).trans (by simp [hx])⟩

/-- The least weighted leaf size of a De Morgan formula agreeing with a partial function `f`. -/
noncomputable def partialWeightedFormulaSize (w : Fin n → ℕ) (f : BitString n → Option Bool) : ℕ :=
  sInf {L | ∃ F : Formula signature n, FormulaAgreesWith F f ∧ F.weightedLeafSize w = L}

/-- The least unweighted leaf size of a De Morgan formula agreeing with a partial function `f`. -/
noncomputable def partialFormulaSize (f : BitString n → Option Bool) : ℕ :=
  partialWeightedFormulaSize (fun _ => 1) f

theorem partialWeightedFormulaSize_le {w : Fin n → ℕ} {f : BitString n → Option Bool}
    {F : Formula signature n} (hF : FormulaAgreesWith F f) :
    partialWeightedFormulaSize w f ≤ F.weightedLeafSize w :=
  Nat.sInf_le ⟨F, hF, rfl⟩

theorem exists_agreesWith_weightedLeafSize_eq (w : Fin n → ℕ) (f : BitString n → Option Bool) :
    ∃ F : Formula signature n,
      FormulaAgreesWith F f ∧ F.weightedLeafSize w = partialWeightedFormulaSize w f := by
  obtain ⟨F, hF⟩ := exists_formulaAgreesWith f
  exact Nat.sInf_mem
    (s := {L | ∃ F : Formula signature n, FormulaAgreesWith F f ∧ F.weightedLeafSize w = L})
    ⟨_, F, hF, rfl⟩

theorem le_partialWeightedFormulaSize_iff {w : Fin n → ℕ} {f : BitString n → Option Bool} {k : ℕ} :
    k ≤ partialWeightedFormulaSize w f ↔
      ∀ F : Formula signature n, FormulaAgreesWith F f → k ≤ F.weightedLeafSize w :=
  ⟨fun h _ hF => h.trans (partialWeightedFormulaSize_le hF), fun h => by
    obtain ⟨F, hF, hL⟩ := exists_agreesWith_weightedLeafSize_eq w f
    exact hL ▸ h F hF⟩

theorem partialFormulaSize_le {f : BitString n → Option Bool} {F : Formula signature n}
    (hF : FormulaAgreesWith F f) :
    partialFormulaSize f ≤ F.leafSize := by
  simpa only [partialFormulaSize, weightedLeafSize_one] using
    partialWeightedFormulaSize_le (w := fun _ => 1) hF

theorem exists_agreesWith_leafSize_eq (f : BitString n → Option Bool) :
    ∃ F : Formula signature n,
      FormulaAgreesWith F f ∧ F.leafSize = partialFormulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_agreesWith_weightedLeafSize_eq (fun _ => 1) f
  exact ⟨F, hF, by simpa only [partialFormulaSize, weightedLeafSize_one] using hL⟩

theorem le_partialFormulaSize_iff {f : BitString n → Option Bool} {k : ℕ} :
    k ≤ partialFormulaSize f ↔
      ∀ F : Formula signature n, FormulaAgreesWith F f → k ≤ F.leafSize :=
  ⟨fun h _ hF => h.trans (partialFormulaSize_le hF), fun h => by
    obtain ⟨F, hF, hL⟩ := exists_agreesWith_leafSize_eq f
    exact hL ▸ h F hF⟩

/-- For total functions `fun x => some (f x)`, `partialWeightedFormulaSize` equals
`weightedFormulaSize`. -/
@[simp] theorem partialWeightedFormulaSize_some (w : Fin n → ℕ) (f : BooleanFunction n) :
    partialWeightedFormulaSize w (fun x => some (f x)) = weightedFormulaSize w f := by
  have hiff (F : Formula signature n) :
      FormulaAgreesWith F (fun x => some (f x)) ↔ F.Computes interpretation f :=
    ⟨fun h x => h x (f x) rfl, fun h x b hb => by cases hb; exact h x⟩
  simp only [partialWeightedFormulaSize, weightedFormulaSize, hiff]

/-- For total functions `fun x => some (f x)`, `partialFormulaSize` equals `formulaSize`. -/
@[simp] theorem partialFormulaSize_some (f : BooleanFunction n) :
    partialFormulaSize (fun x => some (f x)) = formulaSize f := by
  rw [partialFormulaSize, partialWeightedFormulaSize_some, weightedFormulaSize_one]

/-- Every partial Boolean function on `n` inputs has `partialFormulaSize f ≤ n * 2 ^ n`. -/
theorem partialFormulaSize_le_mul_two_pow (f : BitString n → Option Bool) :
    partialFormulaSize f ≤ n * 2 ^ n := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq (fun x => (f x).getD false)
  have hag : FormulaAgreesWith F f := fun x b hx => (hF x).trans (by simp [hx])
  exact (partialFormulaSize_le hag).trans (hL.le.trans (formulaSize_le_mul_two_pow _))

/-- Every partial Boolean function has an optimal formula with at most `3 * L + 1` gates. -/
theorem exists_agreesWith_size_le_three_mul_add_one (f : BitString n → Option Bool) :
    ∃ F : Formula signature n,
      FormulaAgreesWith F f ∧ F.leafSize = partialFormulaSize f ∧
        F.size ≤ 3 * partialFormulaSize f + 1 := by
  obtain ⟨F, hF, hL⟩ := exists_agreesWith_leafSize_eq f
  let G := F.restrict BitString.PartialAssignment.empty
  have hG : FormulaAgreesWith G f := fun x b hx => by
    simpa [G, BitString.PartialAssignment.fill_empty] using hF x b hx
  have hGleaf : G.leafSize = partialFormulaSize f :=
    le_antisymm
      (by simpa [G, hL, BitString.PartialAssignment.free_empty] using
        leafSize_restrict_le BitString.PartialAssignment.empty F)
      (partialFormulaSize_le hG)
  refine ⟨G, hG, hGleaf, ?_⟩
  rcases restrict_eq_const_or_isSimplified BitString.PartialAssignment.empty F with ⟨b, hb⟩ | hsimp
  · change G = const b at hb
    rw [hb, size_const]
    omega
  · have := hsimp.size_add_two_le
    change G.size + 2 ≤ 3 * G.leafSize at this
    omega

/-! ### Exact Leaf-Weighting Composition Identity (`AND` and `OR` gadgets) -/

/-- Composing a Boolean function `f : BooleanFunction n` with disjoint `w i`-way conjunctions on
`∑ i, w i` variables (indexed by `finSigmaFinEquiv`). -/
@[expose] def compAnd (w : Fin n → ℕ) (f : BooleanFunction n) : BooleanFunction (∑ i, w i) :=
  fun y => f fun i => decide (∀ j : Fin (w i), y (finSigmaFinEquiv ⟨i, j⟩) = true)

/-- Composing a Boolean function `f : BooleanFunction n` with disjoint `w i`-way disjunctions on
`∑ i, w i` variables (indexed by `finSigmaFinEquiv`). -/
@[expose] def compOr (w : Fin n → ℕ) (f : BooleanFunction n) : BooleanFunction (∑ i, w i) :=
  fun y => f fun i => decide (∃ j : Fin (w i), y (finSigmaFinEquiv ⟨i, j⟩) = true)

/-- Partial-function analogue of `compAnd`. -/
@[expose] def partialCompAnd (w : Fin n → ℕ) (f : BitString n → Option Bool) :
    BitString (∑ i, w i) → Option Bool :=
  fun y => f fun i => decide (∀ j : Fin (w i), y (finSigmaFinEquiv ⟨i, j⟩) = true)

/-- Partial-function analogue of `compOr`. -/
@[expose] def partialCompOr (w : Fin n → ℕ) (f : BitString n → Option Bool) :
    BitString (∑ i, w i) → Option Bool :=
  fun y => f fun i => decide (∃ j : Fin (w i), y (finSigmaFinEquiv ⟨i, j⟩) = true)

/-- Negating outputs of a partial Boolean function preserves weighted partial formula size. -/
private theorem partialWeightedFormulaSize_not (w : Fin n → ℕ) (f : BitString n → Option Bool) :
    partialWeightedFormulaSize w (fun x => (f x).map (!·)) = partialWeightedFormulaSize w f := by
  have hle (g : BitString n → Option Bool) :
      partialWeightedFormulaSize w (fun x => (g x).map (!·)) ≤ partialWeightedFormulaSize w g := by
    obtain ⟨F, hF, hL⟩ := exists_agreesWith_weightedLeafSize_eq w g
    have hFn : FormulaAgreesWith F.not (fun x => (g x).map (!·)) := fun x b hx => by
      cases hgx : g x with
      | none => simp [hgx] at hx
      | some c =>
        simp only [hgx, Option.map_some, Option.some.injEq] at hx
        subst hx
        simp [hF x c hgx]
    exact (partialWeightedFormulaSize_le hFn).trans_eq (by rw [weightedLeafSize_not, hL])
  refine le_antisymm (hle f) ?_
  have hinv : (fun x => ((f x).map (!·)).map (!·)) = f := by
    funext x; cases f x <;> simp
  simpa only [hinv] using hle (fun x => (f x).map (!·))

/-- Negating all inputs of a partial Boolean function preserves weighted partial formula size. -/
private theorem partialWeightedFormulaSize_flipIn (w : Fin n → ℕ)
    (f : BitString n → Option Bool) :
    partialWeightedFormulaSize w (fun x => f fun i => !x i) = partialWeightedFormulaSize w f := by
  have hle (g : BitString n → Option Bool) :
      partialWeightedFormulaSize w (fun x => g fun i => !x i) ≤ partialWeightedFormulaSize w g := by
    obtain ⟨F, hF, hL⟩ := exists_agreesWith_weightedLeafSize_eq w g
    let G : Formula signature n := F.bind fun i => (input i).not
    have hG : FormulaAgreesWith G (fun x => g fun i => !x i) := fun x b hx => by
      simpa [G, eval_bind] using hF (fun i => !x i) b hx
    refine (partialWeightedFormulaSize_le hG).trans_eq ?_
    rw [weightedLeafSize_bind, ← hL, weightedLeafSize_eq_sum_leafSizeIn]
    exact Finset.sum_congr rfl fun i _ => by simp [weightedLeafSize_not, mul_comm]
  refine le_antisymm (hle f) ?_
  have hinv : (fun x : BitString n => f fun i => !(!x i)) = f := by
    funext x; congr 1; funext i; exact Bool.not_not _
  simpa only [hinv] using hle (fun x => f fun i => !x i)

private def andBlockFormula (w : Fin n → ℕ) (i : Fin n) : Formula signature (∑ k, w k) :=
  andList ((List.finRange (w i)).map fun j => input (finSigmaFinEquiv ⟨i, j⟩))

private theorem eval_andBlockFormula (w : Fin n → ℕ) (i : Fin n) (y : BitString (∑ k, w k)) :
    (andBlockFormula w i).eval interpretation y =
      decide (∀ j : Fin (w i), y (finSigmaFinEquiv ⟨i, j⟩) = true) := by
  apply Bool.eq_iff_iff.mpr
  simp [andBlockFormula, eval_andList, List.all_eq_true]

private theorem leafSize_andBlockFormula (w : Fin n → ℕ) (i : Fin n) :
    (andBlockFormula w i).leafSize = w i := by
  simp [andBlockFormula, List.map_map, Function.comp_def]

/-- **Exact Leaf-Weighting Composition Identity (Partial De Morgan, `AND` gadget).**
For every partial Boolean function `f : BitString n → Option Bool` and positive integer weights
`w : Fin n → ℕ`, composing each variable `x_i` with an independent `w i`-way `AND` gadget has
partial De Morgan formula leaf size equal to `partialWeightedFormulaSize w f`. -/
theorem partialFormulaSize_partialCompAnd_eq_partialWeightedFormulaSize
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (f : BitString n → Option Bool) :
    partialFormulaSize (partialCompAnd w f) = partialWeightedFormulaSize w f := by
  apply le_antisymm
  · obtain ⟨F, hF, hFw⟩ := exists_agreesWith_weightedLeafSize_eq w f
    let G : Formula signature (∑ k, w k) := F.bind (andBlockFormula w)
    have hG : FormulaAgreesWith G (partialCompAnd w f) := fun y b hy => by
      simp only [G, eval_bind, eval_andBlockFormula]
      exact hF _ b hy
    refine (partialFormulaSize_le hG).trans_eq ?_
    rw [leafSize_bind, ← hFw, weightedLeafSize_eq_sum_leafSizeIn]
    exact Finset.sum_congr rfl fun i _ => by rw [leafSize_andBlockFormula, mul_comm]
  · obtain ⟨G, hG, hGL⟩ := exists_agreesWith_leafSize_eq (partialCompAnd w f)
    obtain ⟨p, hp⟩ := Formula.exists_min_block_pivot hw G
    let F : Formula signature n := G.bind (Formula.blockSelect p (const true))
    have hF : FormulaAgreesWith F f := fun x b hx => by
      have harg :
          (fun i => decide (∀ j : Fin (w i),
            (Formula.blockSelect p (const true) (finSigmaFinEquiv ⟨i, j⟩)).eval
              interpretation x = true)) = x := by
        funext i
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Formula.blockSelect_apply]
        constructor
        · intro hall
          simpa using hall (p i)
        · intro hxi j
          split_ifs <;> simp [hxi]
      rw [show F.eval interpretation x =
          G.eval interpretation (fun u => (Formula.blockSelect p (const true) u).eval
            interpretation x) from eval_bind _ _ _ _]
      exact hG _ b (by simpa [partialCompAnd, harg] using hx)
    have hFw : F.weightedLeafSize w ≤ G.leafSize :=
      Formula.weightedLeafSize_bind_blockSelect_le rfl G hp
    exact (partialWeightedFormulaSize_le hF).trans (hFw.trans_eq hGL)

/-- **Exact Leaf-Weighting Composition Identity (Partial De Morgan, `OR` gadget).**
For every partial Boolean function `f : BitString n → Option Bool` and positive integer weights
`w : Fin n → ℕ`, composing each variable `x_i` with an independent `w i`-way `OR` gadget has
partial De Morgan formula leaf size equal to `partialWeightedFormulaSize w f`. -/
theorem partialFormulaSize_partialCompOr_eq_partialWeightedFormulaSize
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (f : BitString n → Option Bool) :
    partialFormulaSize (partialCompOr w f) = partialWeightedFormulaSize w f := by
  have heq : partialCompOr w f =
      fun y => partialCompAnd w (fun x => f fun i => !x i) (fun u => !y u) := by
    funext y
    simp only [partialCompOr, partialCompAnd]
    congr 1; funext i; apply Bool.eq_iff_iff.mpr; simp
  rw [heq, partialFormulaSize, partialWeightedFormulaSize_flipIn, ← partialFormulaSize,
    partialFormulaSize_partialCompAnd_eq_partialWeightedFormulaSize hw,
    partialWeightedFormulaSize_flipIn]

/-- **Exact Leaf-Weighting Composition Identity (Total De Morgan, `AND` gadget).**
For every Boolean function `f : BooleanFunction n` and positive weights `w : Fin n → ℕ`,
`formulaSize (compAnd w f) = weightedFormulaSize w f`. -/
theorem formulaSize_compAnd_eq_weightedFormulaSize {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (f : BooleanFunction n) :
    formulaSize (compAnd w f) = weightedFormulaSize w f := by
  rw [← partialFormulaSize_some, ← partialWeightedFormulaSize_some]
  exact partialFormulaSize_partialCompAnd_eq_partialWeightedFormulaSize hw (fun x => some (f x))

/-- **Exact Leaf-Weighting Composition Identity (Total De Morgan, `OR` gadget).**
For every Boolean function `f : BooleanFunction n` and positive weights `w : Fin n → ℕ`,
`formulaSize (compOr w f) = weightedFormulaSize w f`. -/
theorem formulaSize_compOr_eq_weightedFormulaSize {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (f : BooleanFunction n) :
    formulaSize (compOr w f) = weightedFormulaSize w f := by
  rw [← partialFormulaSize_some, ← partialWeightedFormulaSize_some]
  exact partialFormulaSize_partialCompOr_eq_partialWeightedFormulaSize hw (fun x => some (f x))

/-- Equivalence identifying `Fin (n * k)` (indexed by `finProdFinEquiv`) with
`Fin (∑ _ : Fin n, k)` (indexed by `finSigmaFinEquiv`). -/
private def uniformBlockEquiv (n k : ℕ) : Fin (n * k) ≃ Fin (∑ _i : Fin n, k) :=
  finProdFinEquiv.symm.trans
    ((Equiv.sigmaEquivProd (Fin n) (Fin k)).symm.trans finSigmaFinEquiv)

private theorem uniformBlockEquiv_symm_finSigmaFinEquiv (n k : ℕ) (i : Fin n) (j : Fin k) :
    (uniformBlockEquiv n k).symm (finSigmaFinEquiv ⟨i, j⟩) = finProdFinEquiv (i, j) := by
  change finProdFinEquiv (Equiv.sigmaEquivProd (Fin n) (Fin k)
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩))) = finProdFinEquiv (i, j)
  rw [finSigmaFinEquiv.symm_apply_apply]
  rfl

private theorem formulaSize_blockCompose_of_reindex {k : ℕ} {f : BooleanFunction n}
    {g : BooleanFunction k} {h : BooleanFunction (∑ _ : Fin n, k)}
    (heq : ∀ x : BitString (n * k),
      (f ⋄ g) x = h (fun u => x ((uniformBlockEquiv n k).symm u)))
    (hsize : formulaSize h = k * formulaSize f) :
    formulaSize (f ⋄ g) = k * formulaSize f := by
  have hf : (f ⋄ g) = fun x : BitString (n * k) =>
      h (fun u => x ((uniformBlockEquiv n k).symm u)) := funext heq
  rw [hf, formulaSize_comp_equiv (uniformBlockEquiv n k), hsize]

/-- **Exact Multiplicativity of De Morgan Formula Size under `f ⋄ Cslib.threshold k k` (`AND_k`).**
For every Boolean function `f : BooleanFunction n` and every `k ≥ 1`,
`formulaSize (f ⋄ Cslib.threshold k k) = k * formulaSize f`. -/
theorem formulaSize_blockCompose_threshold_self {k : ℕ} (hk : 1 ≤ k) (f : BooleanFunction n) :
    formulaSize (f ⋄ Cslib.threshold k k) = k * formulaSize f := by
  refine formulaSize_blockCompose_of_reindex (h := compAnd (fun _ : Fin n => k) f) (fun x => ?_) ?_
  · simp only [BooleanFunction.blockCompose_apply, compAnd, uniformBlockEquiv_symm_finSigmaFinEquiv]
    congr 1
    funext i
    rw [Bool.eq_iff_iff, Cslib.threshold_eq_true_iff, decide_eq_true_eq]
    have hcard : BitString.weight (BitString.block x i) =
        (Finset.univ.filter fun j : Fin k => x (finProdFinEquiv (i, j)) = true).card := rfl
    rw [hcard]
    constructor
    · intro hle j
      have heq : (Finset.univ.filter fun j : Fin k => x (finProdFinEquiv (i, j)) = true) =
          Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by simpa [Finset.card_univ] using hle)
      have hmem : j ∈ Finset.univ.filter fun j : Fin k => x (finProdFinEquiv (i, j)) = true := by
        rw [heq]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hmem).2
    · intro hall
      have heq : (Finset.univ.filter fun j : Fin k => x (finProdFinEquiv (i, j)) = true) =
          Finset.univ := Finset.filter_true_of_mem fun j _ => hall j
      simp [heq]
  · rw [formulaSize_compAnd_eq_weightedFormulaSize (fun _ => hk), weightedFormulaSize_const_weight]

/-- **Exact Multiplicativity of De Morgan Formula Size under `f ⋄ Cslib.threshold k 1` (`OR_k`).**
For every Boolean function `f : BooleanFunction n` and every `k ≥ 1`,
`formulaSize (f ⋄ Cslib.threshold k 1) = k * formulaSize f`. -/
theorem formulaSize_blockCompose_threshold_one {k : ℕ} (hk : 1 ≤ k) (f : BooleanFunction n) :
    formulaSize (f ⋄ Cslib.threshold k 1) = k * formulaSize f := by
  refine formulaSize_blockCompose_of_reindex (h := compOr (fun _ : Fin n => k) f) (fun x => ?_) ?_
  · simp only [BooleanFunction.blockCompose_apply, compOr, uniformBlockEquiv_symm_finSigmaFinEquiv]
    congr 1
    funext i
    rw [Bool.eq_iff_iff, Cslib.threshold_eq_true_iff, decide_eq_true_eq]
    constructor
    · intro hpos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨j, hj⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  · rw [formulaSize_compOr_eq_weightedFormulaSize (fun _ => hk), weightedFormulaSize_const_weight]

/-! ### Exact Direct-Sum Identities (Total and Partial De Morgan Formulas) -/

/-- Disjoint-variable disjunction `f(x) ∨ g(y)` on `n + m` variables. -/
@[expose] def disjointOr (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n + m) :=
  fun z => f (fun i => z (Fin.castAdd m i)) || g (fun j => z (Fin.natAdd n j))

/-- Disjoint-variable conjunction `f(x) ∧ g(y)` on `n + m` variables. -/
@[expose] def disjointAnd (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n + m) :=
  fun z => f (fun i => z (Fin.castAdd m i)) && g (fun j => z (Fin.natAdd n j))

/-- Disjoint-variable partial disjunction of `f` and `g` on `n + m` variables: `some false` when
both are `some false`, `some true` when either is `some true`, and `none` otherwise. -/
@[expose] def partialDisjointOr (f : BitString n → Option Bool) (g : BitString m → Option Bool) :
    BitString (n + m) → Option Bool :=
  fun z =>
    match f (fun i => z (Fin.castAdd m i)), g (fun j => z (Fin.natAdd n j)) with
    | some false, some false => some false
    | some true, _ => some true
    | _, some true => some true
    | _, _ => none

/-- Disjoint-variable partial conjunction of `f` and `g` on `n + m` variables: `some true` when
both are `some true`, `some false` when either is `some false`, and `none` otherwise. -/
@[expose] def partialDisjointAnd (f : BitString n → Option Bool) (g : BitString m → Option Bool) :
    BitString (n + m) → Option Bool :=
  fun z =>
    match f (fun i => z (Fin.castAdd m i)), g (fun j => z (Fin.natAdd n j)) with
    | some true, some true => some true
    | some false, _ => some false
    | _, some false => some false
    | _, _ => none

private theorem formulaAgreesWith_or_partialDisjointOr
    {f : BitString n → Option Bool} {g : BitString m → Option Bool}
    {F : Formula signature n} {G : Formula signature m}
    (hF : FormulaAgreesWith F f) (hG : FormulaAgreesWith G g) :
    FormulaAgreesWith ((F.rename (Fin.castAdd m)).or (G.rename (Fin.natAdd n)))
      (partialDisjointOr f g) := by
  intro z b hz
  simp only [eval_or, eval_rename]
  dsimp only [partialDisjointOr] at hz
  cases hfx : f (fun i => z (Fin.castAdd m i)) with
  | some b₁ =>
    rw [hfx] at hz
    cases b₁ with
    | true =>
      obtain rfl : b = true := by simpa using hz.symm
      simp [hF (z ∘ Fin.castAdd m) true hfx]
    | false =>
      cases hgx : g (fun j => z (Fin.natAdd n j)) with
      | none =>
        rw [hgx] at hz
        simp at hz
      | some b₂ =>
        rw [hgx] at hz
        cases b₂ with
        | false =>
          obtain rfl : b = false := by simpa using hz.symm
          simp [hF (z ∘ Fin.castAdd m) false hfx, hG (z ∘ Fin.natAdd n) false hgx]
        | true =>
          obtain rfl : b = true := by simpa using hz.symm
          simp [hG (z ∘ Fin.natAdd n) true hgx]
  | none =>
    rw [hfx] at hz
    cases hgx : g (fun j => z (Fin.natAdd n j)) with
    | none =>
      rw [hgx] at hz
      simp at hz
    | some b₂ =>
      rw [hgx] at hz
      cases b₂ with
      | false => simp at hz
      | true =>
        obtain rfl : b = true := by simpa using hz.symm
        simp [hG (z ∘ Fin.natAdd n) true hgx]

/-- **Exact Weighted Direct-Sum Identity (Partial De Morgan, `OR`).**
When both `f` and `g` have a `some false` witness, the weighted partial De Morgan formula size of
`partialDisjointOr f g` equals
`partialWeightedFormulaSize w₁ f + partialWeightedFormulaSize w₂ g`. -/
theorem partialWeightedFormulaSize_partialDisjointOr_eq_add
    {w₁ : Fin n → ℕ} {w₂ : Fin m → ℕ}
    {f : BitString n → Option Bool} {g : BitString m → Option Bool}
    (hf : ∃ a₀ : BitString n, f a₀ = some false)
    (hg : ∃ b₀ : BitString m, g b₀ = some false) :
    partialWeightedFormulaSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂)
      (partialDisjointOr f g) =
      partialWeightedFormulaSize w₁ f + partialWeightedFormulaSize w₂ g := by
  apply le_antisymm
  · obtain ⟨F, hF, hFw⟩ := exists_agreesWith_weightedLeafSize_eq w₁ f
    obtain ⟨G, hG, hGw⟩ := exists_agreesWith_weightedLeafSize_eq w₂ g
    refine (partialWeightedFormulaSize_le
      (formulaAgreesWith_or_partialDisjointOr hF hG)).trans_eq ?_
    simp only [weightedLeafSize_or, weightedLeafSize_rename]
    have hL : (Fin.addCases (motive := fun _ => ℕ) w₁ w₂) ∘ Fin.castAdd m = w₁ :=
      funext Fin.addCases_left
    have hR : (Fin.addCases (motive := fun _ => ℕ) w₁ w₂) ∘ Fin.natAdd n = w₂ :=
      funext Fin.addCases_right
    rw [hL, hR, hFw, hGw]
  · obtain ⟨a₀, ha₀⟩ := hf
    obtain ⟨b₀, hb₀⟩ := hg
    obtain ⟨H, hH, hHw⟩ :=
      exists_agreesWith_weightedLeafSize_eq (Fin.addCases (motive := fun _ => ℕ) w₁ w₂)
        (partialDisjointOr f g)
    let HL : Formula signature n :=
      H.bind (Fin.addCases (motive := fun _ => Formula signature n) input (fun j => const (b₀ j)))
    let HR : Formula signature m :=
      H.bind (Fin.addCases (motive := fun _ => Formula signature m) (fun i => const (a₀ i)) input)
    have hHL : FormulaAgreesWith HL f := fun x b hx => by
      rw [show HL.eval interpretation x = H.eval interpretation
        (fun u => (Fin.addCases (motive := fun _ => Formula signature n)
          input (fun j => const (b₀ j)) u).eval interpretation x) from eval_bind _ _ _ _]
      refine hH _ b ?_
      dsimp only [partialDisjointOr]
      have h1 : (fun i : Fin n => (Fin.addCases (motive := fun _ => Formula signature n)
          input (fun j => const (b₀ j)) (Fin.castAdd m i)).eval interpretation x) = x := by
        funext i
        simp
      have h2 : (fun j : Fin m => (Fin.addCases (motive := fun _ => Formula signature n)
          input (fun j => const (b₀ j)) (Fin.natAdd n j)).eval interpretation x) = b₀ := by
        funext j
        simp
      rw [h1, h2, hx, hb₀]
      cases b <;> rfl
    have hHR : FormulaAgreesWith HR g := fun y b hy => by
      rw [show HR.eval interpretation y = H.eval interpretation
        (fun u => (Fin.addCases (motive := fun _ => Formula signature m)
          (fun i => const (a₀ i)) input u).eval interpretation y) from eval_bind _ _ _ _]
      refine hH _ b ?_
      dsimp only [partialDisjointOr]
      have h1 : (fun i : Fin n => (Fin.addCases (motive := fun _ => Formula signature m)
          (fun i => const (a₀ i)) input (Fin.castAdd m i)).eval interpretation y) = a₀ := by
        funext i
        simp
      have h2 : (fun j : Fin m => (Fin.addCases (motive := fun _ => Formula signature m)
          (fun i => const (a₀ i)) input (Fin.natAdd n j)).eval interpretation y) = y := by
        funext j
        simp
      rw [h1, h2, ha₀, hy]
      cases b <;> rfl
    calc partialWeightedFormulaSize w₁ f + partialWeightedFormulaSize w₂ g
        ≤ HL.weightedLeafSize w₁ + HR.weightedLeafSize w₂ :=
          Nat.add_le_add (partialWeightedFormulaSize_le hHL) (partialWeightedFormulaSize_le hHR)
      _ = H.weightedLeafSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂) :=
          Formula.weightedLeafSize_left_add_right (fun i => const (a₀ i)) (fun j => const (b₀ j))
            (fun _ => rfl) (fun _ => rfl) w₁ w₂ H
      _ = partialWeightedFormulaSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂)
            (partialDisjointOr f g) := hHw

private theorem fin_addCases_const_one (n m : ℕ) :
    Fin.addCases (motive := fun _ => ℕ) (fun _ : Fin n => 1) (fun _ : Fin m => 1) = fun _ => 1 := by
  funext u; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) u <;> simp

/-- **Exact Direct-Sum Identity (Partial De Morgan, `OR`).** -/
theorem partialFormulaSize_partialDisjointOr_eq_add
    {f : BitString n → Option Bool} {g : BitString m → Option Bool}
    (hf : ∃ a₀ : BitString n, f a₀ = some false)
    (hg : ∃ b₀ : BitString m, g b₀ = some false) :
    partialFormulaSize (partialDisjointOr f g) = partialFormulaSize f + partialFormulaSize g := by
  simpa only [partialFormulaSize, fin_addCases_const_one] using
    partialWeightedFormulaSize_partialDisjointOr_eq_add (w₁ := fun _ => 1) (w₂ := fun _ => 1) hf hg

/-- **Exact Weighted Direct-Sum Identity (Partial De Morgan, `AND`).**
When both `f` and `g` have a `some true` witness, the weighted partial De Morgan formula size of
`partialDisjointAnd f g` equals `partialWeightedFormulaSize w₁ f + partialWeightedFormulaSize w₂ g`.
-/
theorem partialWeightedFormulaSize_partialDisjointAnd_eq_add
    {w₁ : Fin n → ℕ} {w₂ : Fin m → ℕ}
    {f : BitString n → Option Bool} {g : BitString m → Option Bool}
    (hf : ∃ a₁ : BitString n, f a₁ = some true)
    (hg : ∃ b₁ : BitString m, g b₁ = some true) :
    partialWeightedFormulaSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂)
      (partialDisjointAnd f g) =
      partialWeightedFormulaSize w₁ f + partialWeightedFormulaSize w₂ g := by
  have heq : partialDisjointAnd f g =
      fun z => (partialDisjointOr (fun x => (f x).map (!·))
        (fun y => (g y).map (!·)) z).map (!·) := by
    funext z
    dsimp only [partialDisjointAnd, partialDisjointOr]
    cases f (fun i => z (Fin.castAdd m i)) with
    | none =>
      cases g (fun j => z (Fin.natAdd n j)) with
      | none => rfl
      | some b₂ => cases b₂ <;> rfl
    | some b₁ =>
      cases b₁ <;> cases g (fun j => z (Fin.natAdd n j)) with
      | none => rfl
      | some b₂ => cases b₂ <;> rfl
  rw [heq, partialWeightedFormulaSize_not,
    partialWeightedFormulaSize_partialDisjointOr_eq_add
      (hf.imp fun a ha => by simp [ha]) (hg.imp fun b hb => by simp [hb]),
    partialWeightedFormulaSize_not, partialWeightedFormulaSize_not]

/-- **Exact Direct-Sum Identity (Partial De Morgan, `AND`).** -/
theorem partialFormulaSize_partialDisjointAnd_eq_add
    {f : BitString n → Option Bool} {g : BitString m → Option Bool}
    (hf : ∃ a₁ : BitString n, f a₁ = some true)
    (hg : ∃ b₁ : BitString m, g b₁ = some true) :
    partialFormulaSize (partialDisjointAnd f g) = partialFormulaSize f + partialFormulaSize g := by
  simpa only [partialFormulaSize, fin_addCases_const_one] using
    partialWeightedFormulaSize_partialDisjointAnd_eq_add (w₁ := fun _ => 1) (w₂ := fun _ => 1) hf hg

/-- **Exact Weighted Direct-Sum Identity (Total De Morgan, `OR`).** -/
theorem weightedFormulaSize_disjointOr_eq_add
    {w₁ : Fin n → ℕ} {w₂ : Fin m → ℕ}
    {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₀ : BitString n, f a₀ = false)
    (hg : ∃ b₀ : BitString m, g b₀ = false) :
    weightedFormulaSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂) (disjointOr f g) =
      weightedFormulaSize w₁ f + weightedFormulaSize w₂ g := by
  rw [← partialWeightedFormulaSize_some, ← partialWeightedFormulaSize_some,
    ← partialWeightedFormulaSize_some]
  have heq : (fun z => some (disjointOr f g z)) =
      partialDisjointOr (fun x => some (f x)) (fun y => some (g y)) := by
    funext z
    dsimp only [disjointOr, partialDisjointOr]
    cases f (fun i => z (Fin.castAdd m i)) <;> cases g (fun j => z (Fin.natAdd n j)) <;> rfl
  rw [heq]
  exact partialWeightedFormulaSize_partialDisjointOr_eq_add
    (hf.imp fun a ha => congrArg some ha) (hg.imp fun b hb => congrArg some hb)

/-- **Exact Direct-Sum Identity (Total De Morgan, `OR`).** -/
theorem formulaSize_disjointOr_eq_add
    {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₀ : BitString n, f a₀ = false)
    (hg : ∃ b₀ : BitString m, g b₀ = false) :
    formulaSize (disjointOr f g) = formulaSize f + formulaSize g := by
  simpa only [weightedFormulaSize_one, fin_addCases_const_one] using
    weightedFormulaSize_disjointOr_eq_add (w₁ := fun _ => 1) (w₂ := fun _ => 1) hf hg

/-- **Exact Weighted Direct-Sum Identity (Total De Morgan, `AND`).** -/
theorem weightedFormulaSize_disjointAnd_eq_add
    {w₁ : Fin n → ℕ} {w₂ : Fin m → ℕ}
    {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₁ : BitString n, f a₁ = true)
    (hg : ∃ b₁ : BitString m, g b₁ = true) :
    weightedFormulaSize (Fin.addCases (motive := fun _ => ℕ) w₁ w₂) (disjointAnd f g) =
      weightedFormulaSize w₁ f + weightedFormulaSize w₂ g := by
  have hdual : disjointAnd f g = fun z => !(disjointOr (fun x => !f x) (fun y => !g y) z) := by
    funext z
    simp [disjointAnd, disjointOr, Bool.not_or]
  rw [hdual, weightedFormulaSize_not,
    weightedFormulaSize_disjointOr_eq_add
      (hf.imp fun a ha => by simp [ha]) (hg.imp fun b hb => by simp [hb]),
    weightedFormulaSize_not, weightedFormulaSize_not]

/-- **Exact Direct-Sum Identity (Total De Morgan, `AND`).** -/
theorem formulaSize_disjointAnd_eq_add
    {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₁ : BitString n, f a₁ = true)
    (hg : ∃ b₁ : BitString m, g b₁ = true) :
    formulaSize (disjointAnd f g) = formulaSize f + formulaSize g := by
  simpa only [weightedFormulaSize_one, fin_addCases_const_one] using
    weightedFormulaSize_disjointAnd_eq_add (w₁ := fun _ => 1) (w₂ := fun _ => 1) hf hg

/-! ### Exact Leaf-Multiplicity and Single-Variable Duplication (`dupAnd`) -/

/-- The unit weight vector bumped by `M` on coordinate `i`. -/
@[expose] def bumpWeight (i : Fin n) (M : ℕ) : Fin n → ℕ :=
  Function.update (fun _ => 1) i (1 + M)

/-- The lexicographic weight vector assigning `K + 1` to coordinate `i` and `K` to all others. -/
@[expose] def lexWeight (i : Fin n) (K : ℕ) : Fin n → ℕ :=
  Function.update (fun _ => K) i (K + 1)

/-- Duplicating coordinate `i` via conjunction with one fresh bit at `Fin.last n`:
`dupAnd i f y = f (Function.update (y ∘ Fin.castSucc) i (y i.castSucc && y (Fin.last n)))`. -/
@[expose] def dupAnd (i : Fin n) (f : BooleanFunction n) : BooleanFunction (n + 1) :=
  fun y => f (Function.update (fun j : Fin n => y j.castSucc) i (y i.castSucc && y (Fin.last n)))

/-- Equivalence between `Fin (n + 1)` and `Fin (∑ j : Fin n, bumpWeight i 1 j)` placing
`Fin.last n` at `(i, 1)` and `j.castSucc` at `(j, 0)`. -/
private noncomputable def dupAndEquiv (i : Fin n) :
    Fin (n + 1) ≃ Fin (∑ j : Fin n, bumpWeight i 1 j) :=
  Equiv.ofBijective
    (fun u : Fin (n + 1) =>
      finSigmaFinEquiv (Fin.lastCases
        (motive := fun _ => Σ j : Fin n, Fin (bumpWeight i 1 j))
        ⟨i, ⟨1, by simp [bumpWeight]⟩⟩
        (fun j => ⟨j, ⟨0, by by_cases h : j = i <;> simp [bumpWeight, h]⟩⟩) u))
    ⟨by
      intro u₁ u₂ h
      have hsig := finSigmaFinEquiv.injective h
      revert hsig
      refine Fin.lastCases ?_ (fun j₁ => ?_) u₁ <;> refine Fin.lastCases ?_ (fun j₂ => ?_) u₂
      · intro _
        rfl
      · intro h'
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Sigma.mk.inj_iff] at h'
        obtain ⟨rfl, h2⟩ := h'
        have hval := congrArg (fun x : Fin (bumpWeight i 1 i) => x.val) (eq_of_heq h2)
        simp at hval
      · intro h'
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Sigma.mk.inj_iff] at h'
        obtain ⟨rfl, h2⟩ := h'
        have hval := congrArg (fun x : Fin (bumpWeight j₁ 1 j₁) => x.val) (eq_of_heq h2)
        simp at hval
      · intro h'
        simp only [Fin.lastCases_castSucc, Sigma.mk.inj_iff] at h'
        exact congrArg Fin.castSucc h'.1,
     by
      intro v
      obtain ⟨⟨j, ⟨r, hr⟩⟩, rfl⟩ := finSigmaFinEquiv.surjective v
      by_cases hji : j = i
      · subst hji
        simp only [bumpWeight, Function.update_self] at hr
        have hr2 : r = 0 ∨ r = 1 := by omega
        rcases hr2 with rfl | rfl
        · exact ⟨j.castSucc, by simp⟩
        · exact ⟨Fin.last n, by simp⟩
      · simp only [bumpWeight, Function.update_of_ne hji] at hr
        have hr0 : r = 0 := by omega
        subst hr0
        exact ⟨j.castSucc, by simp⟩⟩

/-- **Single-Variable Duplication Identity.**
Composing variable `i` with `AND₂` on one fresh variable has exact De Morgan formula size
`weightedFormulaSize (bumpWeight i 1) f`. -/
theorem formulaSize_dupAnd_eq (i : Fin n) (f : BooleanFunction n) :
    formulaSize (dupAnd i f) = weightedFormulaSize (bumpWeight i 1) f := by
  have hbw : ∀ j : Fin n, 1 ≤ bumpWeight i 1 j := fun j => by
    by_cases h : j = i <;> simp [bumpWeight, h]
  have heq : dupAnd i f =
      fun y : BitString (n + 1) => compAnd (bumpWeight i 1) f
        (fun u => y ((dupAndEquiv i).symm u)) := by
    funext y
    simp only [dupAnd, compAnd]
    congr 1
    funext j
    have h0 : (dupAndEquiv i).symm
        (finSigmaFinEquiv ⟨j, ⟨0, hbw j⟩⟩) = j.castSucc := by
      apply (dupAndEquiv i).injective
      rw [Equiv.apply_symm_apply]
      change finSigmaFinEquiv ⟨j, ⟨0, hbw j⟩⟩ =
        finSigmaFinEquiv (Fin.lastCases _ _ j.castSucc)
      simp
    by_cases hji : j = i
    · subst hji
      have h1 : (dupAndEquiv j).symm
          (finSigmaFinEquiv ⟨j, ⟨1, by simp [bumpWeight]⟩⟩) = Fin.last n := by
        apply (dupAndEquiv j).injective
        rw [Equiv.apply_symm_apply]
        change finSigmaFinEquiv ⟨j, ⟨1, by simp [bumpWeight]⟩⟩ =
          finSigmaFinEquiv (Fin.lastCases _ _ (Fin.last n))
        simp
      rw [Function.update_self]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hleft, hright⟩ ⟨r, hr⟩
        simp only [bumpWeight, Function.update_self] at hr
        have hr2 : r = 0 ∨ r = 1 := by omega
        rcases hr2 with rfl | rfl
        · simpa [h0] using hleft
        · simpa [h1] using hright
      · intro hall
        exact ⟨by simpa [h0] using hall ⟨0, hbw j⟩,
          by simpa [h1] using hall ⟨1, by simp [bumpWeight]⟩⟩
    · rw [Function.update_of_ne hji]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hj ⟨r, hr⟩
        simp only [bumpWeight, Function.update_of_ne hji] at hr
        have hr0 : r = 0 := by omega
        subst hr0
        simpa [h0] using hj
      · intro hall
        simpa [h0] using hall ⟨0, hbw j⟩
  rw [heq, formulaSize_comp_equiv (dupAndEquiv i),
    formulaSize_compAnd_eq_weightedFormulaSize hbw]

/-- An essential variable appears at least once in every De Morgan formula computing `f`. -/
theorem one_le_leafSizeIn_of_essentialAt {f : BooleanFunction n} {i : Fin n}
    (hess : EssentialAt f i) {F : Formula signature n} (hF : F.Computes interpretation f) :
    1 ≤ F.leafSizeIn {i} := by
  by_contra h0
  have hzero : F.leafSizeIn {i} = 0 := by omega
  have hdep := Formula.dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation
  rw [Formula.computes_iff.1 hF] at hdep
  exact (essentialAt_iff_not_dependsOn.1 hess) (by simpa using hdep)

/-- **Exact Essentiality Characterization via Leaf Weighting.**
`formulaSize (dupAnd i f) = formulaSize f` if and only if coordinate `i` is inessential for `f`. -/
theorem formulaSize_dupAnd_eq_self_iff (i : Fin n) (f : BooleanFunction n) :
    formulaSize (dupAnd i f) = formulaSize f ↔ ¬ EssentialAt f i := by
  rw [formulaSize_dupAnd_eq]
  constructor
  · intro heq hess
    obtain ⟨F, hF, hFw⟩ := exists_computes_weightedLeafSize_eq (bumpWeight i 1) f
    rw [heq, bumpWeight, Formula.weightedLeafSize_update_one, one_mul] at hFw
    have h1 := one_le_leafSizeIn_of_essentialAt hess hF
    have h2 := formulaSize_le hF
    omega
  · intro hnot
    have hdep : DependsOn f ({i}ᶜ : Finset (Fin n)) := by
      simpa using (essentialAt_iff_not_dependsOn.not.1 hnot)
    obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
    have hcompl := leafSizeIn_eq_leafSize_of_dependsOn hdep hF hFL
    have hadd := Formula.leafSizeIn_add_leafSizeIn_compl ({i} : Finset (Fin n)) F
    have hzero : F.leafSizeIn {i} = 0 := by omega
    have hbw : ∀ j : Fin n, 1 ≤ bumpWeight i 1 j := fun j => by
      by_cases h : j = i <;> simp [bumpWeight, h]
    apply le_antisymm
    · calc weightedFormulaSize (bumpWeight i 1) f
          ≤ F.weightedLeafSize (bumpWeight i 1) := weightedFormulaSize_le hF
        _ = F.leafSize + 1 * F.leafSizeIn {i} := Formula.weightedLeafSize_update_one i 1 F
        _ = formulaSize f := by rw [hzero, hFL]; omega
    · exact formulaSize_le_weightedFormulaSize hbw f

/-- **Exact Read-Once-in-Optimal Characterization via Leaf Weighting.**
When coordinate `i` is essential for `f`, `formulaSize (dupAnd i f) = formulaSize f + 1` holds if
and only if some minimum-size De Morgan formula computing `f` contains exactly one leaf reading
`x_i`. -/
theorem formulaSize_dupAnd_eq_add_one_iff_of_essentialAt {f : BooleanFunction n} {i : Fin n}
    (hess : EssentialAt f i) :
    formulaSize (dupAnd i f) = formulaSize f + 1 ↔
      ∃ F : Formula signature n,
        F.Computes interpretation f ∧ F.leafSize = formulaSize f ∧ F.leafSizeIn {i} = 1 := by
  rw [formulaSize_dupAnd_eq]
  constructor
  · intro heq
    obtain ⟨F, hF, hFw⟩ := exists_computes_weightedLeafSize_eq (bumpWeight i 1) f
    rw [heq, bumpWeight, Formula.weightedLeafSize_update_one, one_mul] at hFw
    have h1 := one_le_leafSizeIn_of_essentialAt hess hF
    have h2 := formulaSize_le hF
    exact ⟨F, hF, by omega, by omega⟩
  · rintro ⟨F, hF, hFL, hocc⟩
    apply le_antisymm
    · calc weightedFormulaSize (bumpWeight i 1) f
          ≤ F.weightedLeafSize (bumpWeight i 1) := weightedFormulaSize_le hF
        _ = F.leafSize + 1 * F.leafSizeIn {i} := Formula.weightedLeafSize_update_one i 1 F
        _ = formulaSize f + 1 := by rw [hFL, hocc, one_mul]
    · rw [le_weightedFormulaSize_iff]
      intro G hG
      rw [bumpWeight, Formula.weightedLeafSize_update_one, one_mul]
      have h1 := one_le_leafSizeIn_of_essentialAt hess hG
      have h2 := formulaSize_le hG
      omega

/-- The minimum number of leaves labelled `i` among all minimum-size De Morgan formulas computing
`f`. -/
noncomputable def minOptimalLeafOcc (f : BooleanFunction n) (i : Fin n) : ℕ :=
  sInf {c | ∃ F : Formula signature n,
    F.Computes interpretation f ∧ F.leafSize = formulaSize f ∧ F.leafSizeIn {i} = c}

/-- Some minimum-size De Morgan formula computing `f` attains `minOptimalLeafOcc f i`. -/
theorem exists_optimal_leafSizeIn_eq_minOptimalLeafOcc (f : BooleanFunction n) (i : Fin n) :
    ∃ F : Formula signature n,
      F.Computes interpretation f ∧ F.leafSize = formulaSize f ∧
        F.leafSizeIn {i} = minOptimalLeafOcc f i := by
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  exact Nat.sInf_mem
    (s := {c | ∃ F : Formula signature n,
      F.Computes interpretation f ∧ F.leafSize = formulaSize f ∧ F.leafSizeIn {i} = c})
    ⟨_, F, hF, hFL, rfl⟩

/-- Every minimum-size De Morgan formula computing `f` has at least `minOptimalLeafOcc f i`
leaves labelled `i`. -/
theorem minOptimalLeafOcc_le {f : BooleanFunction n} {i : Fin n} {F : Formula signature n}
    (hF : F.Computes interpretation f) (hFL : F.leafSize = formulaSize f) :
    minOptimalLeafOcc f i ≤ F.leafSizeIn {i} :=
  Nat.sInf_le ⟨F, hF, hFL, rfl⟩

/-- `minOptimalLeafOcc f i ≤ formulaSize f`. -/
theorem minOptimalLeafOcc_le_formulaSize (f : BooleanFunction n) (i : Fin n) :
    minOptimalLeafOcc f i ≤ formulaSize f := by
  obtain ⟨F, hF, hFL, hocc⟩ := exists_optimal_leafSizeIn_eq_minOptimalLeafOcc f i
  exact hocc ▸ (Formula.leafSizeIn_le_leafSize {i} F).trans_eq hFL

/-- **Exact Lexicographic Recovery of `formulaSize f` and `minOptimalLeafOcc f i`.**
For any `K > formulaSize f`, `weightedFormulaSize (lexWeight i K) f` equals
`K * formulaSize f + minOptimalLeafOcc f i`. -/
theorem weightedFormulaSize_lexWeight_eq {f : BooleanFunction n} {i : Fin n} {K : ℕ}
    (hK : formulaSize f < K) :
    weightedFormulaSize (lexWeight i K) f = K * formulaSize f + minOptimalLeafOcc f i := by
  apply le_antisymm
  · obtain ⟨F, hF, hFL, hocc⟩ := exists_optimal_leafSizeIn_eq_minOptimalLeafOcc f i
    calc weightedFormulaSize (lexWeight i K) f
        ≤ F.weightedLeafSize (lexWeight i K) := weightedFormulaSize_le hF
      _ = K * F.leafSize + F.leafSizeIn {i} := Formula.weightedLeafSize_update_const i K F
      _ = K * formulaSize f + minOptimalLeafOcc f i := by rw [hFL, hocc]
  · rw [le_weightedFormulaSize_iff]
    intro G hG
    rw [lexWeight, Formula.weightedLeafSize_update_const]
    have hGe := formulaSize_le hG
    rcases eq_or_lt_of_le hGe with heq | hlt
    · rw [← heq]
      exact Nat.add_le_add_left (minOptimalLeafOcc_le hG heq.symm) _
    · have hocc_le := minOptimalLeafOcc_le_formulaSize f i
      have hmul : K * (formulaSize f + 1) ≤ K * G.leafSize :=
        Nat.mul_le_mul_left K hlt
      rw [Nat.mul_succ] at hmul
      omega

/-- Exact recovery of `formulaSize f` and `minOptimalLeafOcc f i` via `compAnd (lexWeight i K) f`
for any `K > formulaSize f`. -/
theorem formulaSize_compAnd_lexWeight_eq {f : BooleanFunction n} {i : Fin n} {K : ℕ}
    (hK : formulaSize f < K) :
    formulaSize (compAnd (lexWeight i K) f) = K * formulaSize f + minOptimalLeafOcc f i := by
  have hw : ∀ j : Fin n, 1 ≤ lexWeight i K j := fun j => by
    by_cases h : j = i
    · subst h; simp [lexWeight]
    · simp only [lexWeight, Function.update_of_ne h]; omega
  rw [formulaSize_compAnd_eq_weightedFormulaSize hw, weightedFormulaSize_lexWeight_eq hK]

theorem formulaSize_compAnd_lexWeight_div {f : BooleanFunction n} {i : Fin n} {K : ℕ}
    (hK : formulaSize f < K) :
    formulaSize (compAnd (lexWeight i K) f) / K = formulaSize f := by
  rw [formulaSize_compAnd_lexWeight_eq hK, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt ((minOptimalLeafOcc_le_formulaSize f i).trans_lt hK), add_zero]

theorem formulaSize_compAnd_lexWeight_mod {f : BooleanFunction n} {i : Fin n} {K : ℕ}
    (hK : formulaSize f < K) :
    formulaSize (compAnd (lexWeight i K) f) % K = minOptimalLeafOcc f i := by
  rw [formulaSize_compAnd_lexWeight_eq hK, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ((minOptimalLeafOcc_le_formulaSize f i).trans_lt hK)]

end Boolean

/-! ### Exact Leaf-Weighting and Direct-Sum Identities for Monotone Formulas -/

namespace Monotone

open Formula Boolean

variable {n m : ℕ}

/-- The least weighted leaf size of a monotone formula computing `f`, or `⊤` if no monotone
formula computes `f` (matching `Monotone.eformulaDepth` in `ℕ∞` so non-monotone functions do not
collapse to `0`). -/
noncomputable def eweightedFormulaSize (w : Fin n → ℕ) (f : BooleanFunction n) : ℕ∞ :=
  ⨅ F : {F : Formula Monotone.signature n // F.Computes Monotone.interpretation f},
    (F.val.weightedLeafSize w : ℕ∞)

/-- The least unweighted leaf size of a monotone formula computing `f`, or `⊤` if no monotone
formula computes `f`. -/
noncomputable abbrev eformulaSize (f : BooleanFunction n) : ℕ∞ :=
  eweightedFormulaSize (fun _ => 1) f

theorem eweightedFormulaSize_le {w : Fin n → ℕ} {f : BooleanFunction n}
    {F : Formula Monotone.signature n} (hF : F.Computes Monotone.interpretation f) :
    eweightedFormulaSize w f ≤ F.weightedLeafSize w :=
  iInf_le_of_le ⟨F, hF⟩ le_rfl

/-- Monotone weighted formula size is finite exactly when the function is monotone. -/
theorem eweightedFormulaSize_ne_top_iff {w : Fin n → ℕ} {f : BooleanFunction n} :
    eweightedFormulaSize w f ≠ ⊤ ↔ Monotone f := by
  rw [eweightedFormulaSize, ENat.iInf_natCast_ne_top, nonempty_subtype,
    exists_computes_iff_monotone]

/-- Monotone formula size is finite exactly when the function is monotone. -/
theorem eformulaSize_ne_top_iff {f : BooleanFunction n} :
    eformulaSize f ≠ ⊤ ↔ Monotone f :=
  eweightedFormulaSize_ne_top_iff

theorem exists_computes_weightedLeafSize_eq (w : Fin n → ℕ) {f : BooleanFunction n}
    (hf : Monotone f) :
    ∃ F : Formula Monotone.signature n,
      F.Computes Monotone.interpretation f ∧
        (F.weightedLeafSize w : ℕ∞) = eweightedFormulaSize w f := by
  have : Nonempty {F : Formula Monotone.signature n // F.Computes Monotone.interpretation f} :=
    nonempty_subtype.2 (exists_computes_of_monotone hf)
  obtain ⟨⟨F, hF⟩, hmin⟩ := ENat.exists_eq_iInf
    fun F : {F : Formula Monotone.signature n // F.Computes Monotone.interpretation f} =>
      (F.val.weightedLeafSize w : ℕ∞)
  exact ⟨F, hF, hmin⟩

theorem eformulaSize_le {f : BooleanFunction n} {F : Formula Monotone.signature n}
    (hF : F.Computes Monotone.interpretation f) :
    eformulaSize f ≤ F.leafSize := by
  simpa only [eformulaSize, weightedLeafSize_one] using eweightedFormulaSize_le (w := fun _ => 1) hF

theorem exists_computes_leafSize_eq {f : BooleanFunction n} (hf : Monotone f) :
    ∃ F : Formula Monotone.signature n,
      F.Computes Monotone.interpretation f ∧ (F.leafSize : ℕ∞) = eformulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq (fun _ => 1) hf
  exact ⟨F, hF, by simpa only [eformulaSize, weightedLeafSize_one] using hL⟩

@[simp] theorem eweightedFormulaSize_const_weight (k : ℕ) {f : BooleanFunction n}
    (hf : Monotone f) :
    eweightedFormulaSize (fun _ => k) f = (k : ℕ∞) * eformulaSize f := by
  apply le_antisymm
  · obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq hf
    calc eweightedFormulaSize (fun _ => k) f
        ≤ (F.weightedLeafSize (fun _ => k) : ℕ∞) := eweightedFormulaSize_le hF
      _ = (k : ℕ∞) * (F.leafSize : ℕ∞) := by
          rw [weightedLeafSize_const_weight, Nat.cast_mul]
      _ = (k : ℕ∞) * eformulaSize f := by rw [hL]
  · obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq (fun _ => k) hf
    rw [← hL, weightedLeafSize_const_weight, Nat.cast_mul]
    gcongr
    exact eformulaSize_le hF

private def dual : Formula Monotone.signature n → Formula Monotone.signature n
  | .input i => .input i
  | .gate (.const b) _ => Monotone.const (!b)
  | .gate .and args => Monotone.or (dual (args 0)) (dual (args 1))
  | .gate .or args => Monotone.and (dual (args 0)) (dual (args 1))

private theorem eval_dual (F : Formula Monotone.signature n) (x : BitString n) :
    (dual F).eval Monotone.interpretation x = !(F.eval Monotone.interpretation fun i => !x i) := by
  induction F with
  | input i => simp [dual]
  | gate op args ih =>
    cases op with
    | const b => simp [dual, Monotone.const]
    | and => simp [dual, Monotone.eval_or, ih 0, ih 1, Bool.not_and]
    | or => simp [dual, Monotone.eval_and, ih 0, ih 1, Bool.not_or]

private theorem weightedLeafSize_dual (w : Fin n → ℕ) (F : Formula Monotone.signature n) :
    (dual F).weightedLeafSize w = F.weightedLeafSize w := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => simp [dual, Monotone.const]
    | and => simp [dual, Monotone.or, Fin.sum_univ_two, ih 0, ih 1]
    | or => simp [dual, Monotone.and, Fin.sum_univ_two, ih 0, ih 1]

private theorem eweightedFormulaSize_boolDual (w : Fin n → ℕ) (f : BooleanFunction n) :
    eweightedFormulaSize w (fun x => !(f fun i => !x i)) = eweightedFormulaSize w f := by
  have hle (g : BooleanFunction n) :
      eweightedFormulaSize w (fun x => !(g fun i => !x i)) ≤ eweightedFormulaSize w g := by
    by_cases hg : Monotone g
    · obtain ⟨F, hF, hL⟩ := exists_computes_weightedLeafSize_eq w hg
      exact (eweightedFormulaSize_le (F := dual F) fun x => by rw [eval_dual, hF]).trans_eq
        (by rw [weightedLeafSize_dual, hL])
    · rw [not_ne_iff.mp (mt eweightedFormulaSize_ne_top_iff.mp hg)]
      exact le_top
  refine le_antisymm (hle f) ?_
  have hinv : (fun x : BitString n => !(!(f fun i => !(!x i)))) = f := by
    funext x; simp [Bool.not_not]
  simpa only [hinv] using hle (fun x => !(f fun i => !x i))

private theorem eformulaSize_boolDual (f : BooleanFunction n) :
    eformulaSize (fun x => !(f fun i => !x i)) = eformulaSize f :=
  eweightedFormulaSize_boolDual (fun _ => 1) f

private def andListM (l : List (Formula Monotone.signature n)) : Formula Monotone.signature n :=
  balanced .and rfl (Monotone.const true) l

private theorem eval_andListM (l : List (Formula Monotone.signature n)) (x : BitString n) :
    (andListM l).eval Monotone.interpretation x =
      l.all fun F => F.eval Monotone.interpretation x := by
  rw [andListM, eval_balanced]
  change l.balancedFold (· && ·) true _ = _
  rw [List.balancedFold_eq_foldr]
  induction l <;> simp_all

private theorem leafSize_andListM (l : List (Formula Monotone.signature n)) :
    (andListM l).leafSize = (l.map Formula.leafSize).sum := by
  by_cases h : l = []
  · subst h; simp [andListM, Monotone.const]
  · exact leafSize_balanced _ h

private theorem monotone_compAnd_iff {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (f : BooleanFunction n) :
    Monotone (compAnd w f) ↔ Monotone f := by
  constructor
  · intro hc x y hxy
    let lift (z : BitString n) : BitString (∑ k, w k) := fun u => z (finSigmaFinEquiv.symm u).1
    have hl : lift x ≤ lift y := fun u => hxy _
    have hev (z : BitString n) : compAnd w f (lift z) = f z := by
      simp only [compAnd, lift]
      congr 1
      funext i
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun hall => by simpa [finSigmaFinEquiv.symm_apply_apply] using hall ⟨0, hw i⟩,
        fun hz j => by simpa [finSigmaFinEquiv.symm_apply_apply] using hz⟩
    simpa only [hev] using hc hl
  · intro hf x y hxy
    refine hf fun i => ?_
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    intro hx j
    exact Bool.eq_true_of_true_le (hx j ▸ hxy _)

/-- **Exact Leaf-Weighting Composition Identity (Monotone Formulas, `AND` gadget).**
Holds in `ℕ∞` for all `f : BooleanFunction n` (both sides equal `⊤` when `¬ Monotone f`). -/
theorem eformulaSize_compAnd_eq_eweightedFormulaSize {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (f : BooleanFunction n) :
    eformulaSize (compAnd w f) = eweightedFormulaSize w f := by
  by_cases hf : Monotone f
  · apply le_antisymm
    · obtain ⟨F, hF, hFw⟩ := exists_computes_weightedLeafSize_eq w hf
      let s : Fin n → Formula Monotone.signature (∑ k, w k) := fun i =>
        andListM ((List.finRange (w i)).map fun j => input (finSigmaFinEquiv ⟨i, j⟩))
      have hs_eval (i : Fin n) (y : BitString (∑ k, w k)) :
          (s i).eval Monotone.interpretation y =
            decide (∀ j : Fin (w i), y (finSigmaFinEquiv ⟨i, j⟩) = true) := by
        apply Bool.eq_iff_iff.mpr
        simp [s, eval_andListM, List.all_eq_true]
      have hs_leaf (i : Fin n) : (s i).leafSize = w i := by
        simp [s, leafSize_andListM, List.map_map, Function.comp_def]
      refine (eformulaSize_le (F := F.bind s) fun y => ?_).trans_eq ?_
      · simp only [eval_bind, hs_eval]; exact hF _
      · rw [← hFw, leafSize_bind, weightedLeafSize_eq_sum_leafSizeIn]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hs_leaf, mul_comm]
    · obtain ⟨G, hG, hGL⟩ := exists_computes_leafSize_eq ((monotone_compAnd_iff hw f).2 hf)
      obtain ⟨p, hp⟩ := Formula.exists_min_block_pivot hw G
      let F : Formula Monotone.signature n := G.bind (Formula.blockSelect p (Monotone.const true))
      have hF : F.Computes Monotone.interpretation f := fun x => by
        have harg :
            (fun i => decide (∀ j : Fin (w i),
              (Formula.blockSelect p (Monotone.const true) (finSigmaFinEquiv ⟨i, j⟩)).eval
                Monotone.interpretation x = true)) = x := by
          funext i
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Formula.blockSelect_apply]
          constructor
          · intro hall; simpa using hall (p i)
          · intro hxi j; split_ifs <;> simp [hxi]
        simpa [F, eval_bind, compAnd, harg] using
          hG (fun u => (Formula.blockSelect p (Monotone.const true) u).eval
            Monotone.interpretation x)
      have hFw : (F.weightedLeafSize w : ℕ∞) ≤ (G.leafSize : ℕ∞) := by
        exact_mod_cast Formula.weightedLeafSize_bind_blockSelect_le rfl G hp
      exact (eweightedFormulaSize_le hF).trans (hFw.trans_eq hGL)
  · have hc : ¬ Monotone (compAnd w f) := fun h => hf ((monotone_compAnd_iff hw f).1 h)
    rw [not_ne_iff.mp (mt eformulaSize_ne_top_iff.mp hc),
      not_ne_iff.mp (mt eweightedFormulaSize_ne_top_iff.mp hf)]

/-- **Exact Leaf-Weighting Composition Identity (Monotone Formulas, `OR` gadget).**
Holds in `ℕ∞` for all `f : BooleanFunction n` (both sides equal `⊤` when `¬ Monotone f`). -/
theorem eformulaSize_compOr_eq_eweightedFormulaSize {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (f : BooleanFunction n) :
    eformulaSize (compOr w f) = eweightedFormulaSize w f := by
  have heq : compOr w f =
      fun y => !(compAnd w (fun x => !(f fun i => !x i)) fun u => !y u) := by
    funext y
    simp only [compOr, compAnd, Bool.not_not]
    congr 1; funext i; apply Bool.eq_iff_iff.mpr; simp
  rw [heq, eformulaSize_boolDual, eformulaSize_compAnd_eq_eweightedFormulaSize hw,
    eweightedFormulaSize_boolDual]

private theorem monotone_disjointOr_iff {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₀ : BitString n, f a₀ = false) (hg : ∃ b₀ : BitString m, g b₀ = false) :
    Monotone (disjointOr f g) ↔ Monotone f ∧ Monotone g := by
  constructor
  · intro hfg
    obtain ⟨a₀, ha₀⟩ := hf
    obtain ⟨b₀, hb₀⟩ := hg
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · have hle : Fin.addCases (motive := fun _ => Bool) x b₀ ≤
          Fin.addCases (motive := fun _ => Bool) y b₀ := fun u =>
        Fin.addCases (fun i => by simpa using hxy i) (fun j => by simp) u
      simpa [disjointOr, hb₀] using hfg hle
    · have hle : Fin.addCases (motive := fun _ => Bool) a₀ x ≤
          Fin.addCases (motive := fun _ => Bool) a₀ y := fun u =>
        Fin.addCases (fun i => by simp) (fun j => by simpa using hxy j) u
      simpa [disjointOr, ha₀] using hfg hle
  · rintro ⟨hfm, hgm⟩ x y hxy
    unfold disjointOr
    have h1 := hfm fun i => hxy (Fin.castAdd m i)
    have h2 := hgm fun j => hxy (Fin.natAdd n j)
    exact Bool.or_le (fun h => Bool.left_le_or _ _ (h1 h)) (fun h => Bool.right_le_or _ _ (h2 h))

/-- **Exact Direct-Sum Identity (Monotone Formulas, `OR`).**
Holds in `ℕ∞` for all `f`, `g` having `false` witnesses (both sides equal `⊤` if either function
is non-monotone). -/
theorem eformulaSize_disjointOr_eq_add
    {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₀ : BitString n, f a₀ = false)
    (hg : ∃ b₀ : BitString m, g b₀ = false) :
    eformulaSize (disjointOr f g) = eformulaSize f + eformulaSize g := by
  by_cases hmono : Monotone f ∧ Monotone g
  · obtain ⟨hfm, hgm⟩ := hmono
    apply le_antisymm
    · obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq hfm
      obtain ⟨G, hG, hGL⟩ := exists_computes_leafSize_eq hgm
      let H : Formula Monotone.signature (n + m) :=
        Monotone.or (F.rename (Fin.castAdd m)) (G.rename (Fin.natAdd n))
      refine (eformulaSize_le (F := H) fun z => ?_).trans_eq ?_
      · simp only [H, Monotone.eval_or, eval_rename, disjointOr]; rw [hF, hG]; rfl
      · have hleaf : H.leafSize = F.leafSize + G.leafSize := by
          simp [H, Monotone.or, Fin.sum_univ_two]
        rw [hleaf, Nat.cast_add, hFL, hGL]
    · obtain ⟨a₀, ha₀⟩ := hf
      obtain ⟨b₀, hb₀⟩ := hg
      obtain ⟨H, hH, hHleaf⟩ := exists_computes_leafSize_eq
        ((monotone_disjointOr_iff ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).2 ⟨hfm, hgm⟩)
      have hHL : (H.bind (Fin.addCases (motive := fun _ => Formula Monotone.signature n)
          input (fun j => Monotone.const (b₀ j)))).Computes Monotone.interpretation f := fun x => by
        simpa [eval_bind, disjointOr, hb₀] using hH (fun u =>
          (Fin.addCases (motive := fun _ => Formula Monotone.signature n)
            input (fun j => Monotone.const (b₀ j)) u).eval Monotone.interpretation x)
      have hHR : (H.bind (Fin.addCases (motive := fun _ => Formula Monotone.signature m)
          (fun i => Monotone.const (a₀ i)) input)).Computes Monotone.interpretation g := fun y => by
        simpa [eval_bind, disjointOr, ha₀] using hH (fun u =>
          (Fin.addCases (motive := fun _ => Formula Monotone.signature m)
            (fun i => Monotone.const (a₀ i)) input u).eval Monotone.interpretation y)
      have hsum := Formula.weightedLeafSize_left_add_right
        (fun i => Monotone.const (a₀ i)) (fun j => Monotone.const (b₀ j))
        (fun _ => rfl) (fun _ => rfl) (fun _ => 1) (fun _ => 1) H
      simp only [weightedLeafSize_one, Boolean.fin_addCases_const_one] at hsum
      calc eformulaSize f + eformulaSize g
          ≤ _ := add_le_add (eformulaSize_le hHL) (eformulaSize_le hHR)
        _ = (H.leafSize : ℕ∞) := by rw [← Nat.cast_add, hsum]
        _ = eformulaSize (disjointOr f g) := hHleaf
  · have hnot : ¬ Monotone (disjointOr f g) := mt (monotone_disjointOr_iff hf hg).1 hmono
    rw [not_ne_iff.mp (mt eformulaSize_ne_top_iff.mp hnot)]
    rcases not_and_or.mp hmono with hnf | hng
    · rw [not_ne_iff.mp (mt eformulaSize_ne_top_iff.mp hnf), top_add]
    · rw [not_ne_iff.mp (mt eformulaSize_ne_top_iff.mp hng), add_top]

/-- **Exact Direct-Sum Identity (Monotone Formulas, `AND`).**
Holds in `ℕ∞` for all `f`, `g` having `true` witnesses (both sides equal `⊤` if either function
is non-monotone). -/
theorem eformulaSize_disjointAnd_eq_add
    {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ∃ a₁ : BitString n, f a₁ = true)
    (hg : ∃ b₁ : BitString m, g b₁ = true) :
    eformulaSize (disjointAnd f g) = eformulaSize f + eformulaSize g := by
  let fd : BooleanFunction n := fun x => !(f fun i => !x i)
  let gd : BooleanFunction m := fun y => !(g fun j => !y j)
  have heq : disjointAnd f g = fun z => !(disjointOr fd gd fun u => !z u) := by
    funext z; simp [disjointAnd, disjointOr, fd, gd, Bool.not_or]
  obtain ⟨a₁, ha₁⟩ := hf
  obtain ⟨b₁, hb₁⟩ := hg
  rw [heq, eformulaSize_boolDual,
    eformulaSize_disjointOr_eq_add
      ⟨fun i => !a₁ i, by simp [fd, ha₁]⟩ ⟨fun j => !b₁ j, by simp [gd, hb₁]⟩,
    eformulaSize_boolDual, eformulaSize_boolDual]

end Monotone

end Cslib.Circuits
