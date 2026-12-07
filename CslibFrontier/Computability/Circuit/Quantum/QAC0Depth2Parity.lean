/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-2 `QAC⁰` impossibility for `Parity_n` and `Fanout_n`

This module formalizes the exact depth-2 `QAC⁰` lower bound of Padé–Fenner–Grier–Thierauf (2020)
directly on `Cslib.Quantum` unitaries and `Cslib.parity` (see [deWolf2019] for the standard
quantum circuit model and [Shi2003] for controlled-gate primitives):

1. **Multi-qubit `CZ` gates, disjoint `QAC` layers, and depth-2 `QAC⁰` circuits:**
   `multiCZ k : Gate k` and `czOn S : unitaryGroup (Fin N → Bool) ℂ` implement unbounded-fanin
   controlled-`Z` gates (`place_multiCZ_eq_czOn`), `singleLayer W` applies arbitrary single-qubit
   unitaries across all wires as a `Cslib.Quantum.Circuit N`, and `Depth2QAC N` represents
   `W₃ · L₂ · W₂ · L₁ · W₁` with two disjoint-`CZ` layers and arbitrary finite clean ancillas `a`.
2. **Moore's `Parity_n ↔ Fanout_n` equivalence (`cleanlyComputesParity_iff_fanout`):**
   Conjugating the `n + 1` active qubits by `Gate.hadamard` converts unitary clean `Parity_n` into
   unitary clean `Fanout_n` at depth `2` with the same ancilla count `a`.
3. **Exact sharpness at `n = 2` (`exists_depth2QAC_clean_parity_two`):**
   A `0`-ancilla depth-2 `QAC⁰` circuit `H_t · CZ_{1,t} · CZ_{0,t} · H_t` cleanly implements
   `Parity_2` (3 active qubits).
4. **Impossibility for all `n ≥ 3` and arbitrary finite clean ancillas `a`
   (`no_depth2QAC_clean_fanout`, `no_depth2QAC_clean_parity`):**
   No depth-2 `QAC⁰` circuit with arbitrary finite clean ancillas cleanly implements `Parity_n` or
   `Fanout_n` for `n ≥ 3` (`n + 1 ≥ 4` active qubits). The proof uses the rank-2 factorization
   dichotomy for `czOn`, proves at most one target lies outside the control's `L₁`-block, rules out
   split `L₂`-blocks via reduced-state overlap, and rules out the unified `T ∪ {c} ⊆ S₁ ∩ D_c`
   case via an elementary `2 × 2` variational projector bound
   `1 - 2^(1-n) - 2·4^(-n) > 2·√(2^(-n)·(1 - 2^(-n)))` for all `n ≥ 3`.

Its scope is exact unitary clean depth-2 `QAC⁰` computation of `Parity_n` and `Fanout_n`; it does
not formalize depth `d ≥ 3` Pauli-spectrum truncation or approximate `QAC⁰` circuits.

## Main definitions

* `Cslib.Quantum.multiCZ`, `Cslib.Quantum.czOn`, `Cslib.Quantum.singleLayer`: multi-qubit `CZ`
  gates and parallel single-qubit layers.
* `Cslib.Quantum.QACLayer`, `Cslib.Quantum.Depth2QAC`: disjoint multi-qubit `CZ` layers and
  depth-2 `QAC⁰` circuits.
* `Cslib.Quantum.parityInput`, `Cslib.Quantum.CleanlyComputesParity`,
  `Cslib.Quantum.CleanlyComputesFanout`: clean unitary `Parity_n` and `Fanout_n` specifications.

## Main results

* `Cslib.Quantum.place_multiCZ_eq_czOn`: placing `multiCZ k` along an embedding `e` equals
  `czOn (Finset.univ.image e)`.
* `Cslib.Quantum.cleanlyComputesParity_iff_fanout`: Moore's exact equivalence at depth 2.
* `Cslib.Quantum.exists_depth2QAC_clean_parity_two`: `Parity_2` is cleanly computable in depth-2
  `QAC⁰` with `0` ancillas.
* `Cslib.Quantum.no_depth2QAC_clean_fanout`, `Cslib.Quantum.no_depth2QAC_clean_parity`:
  impossibility of clean depth-2 `QAC⁰` for `Fanout_n` and `Parity_n` for all `n ≥ 3` and all
  finite ancilla counts `a`.

## References

* [C. Moore, *Quantum Circuits: Fanout, Parity, and Counting*][Moore1999]
* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum

open Matrix Finset

/-! ### 1. Multi-qubit `CZ` gates, single-qubit layers, and depth-2 `QAC⁰` circuits -/

private def wire1 {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

@[simp] private lemma wire1_apply {N : ℕ} (q : Fin N) (i : Fin 1) : wire1 q i = q := rfl

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ : ℂ) ^ 2) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma unitaryEquiv_ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (w z : ι) :
    (unitaryEquiv U (ket w)).ofLp z = (U : Matrix ι ι ℂ) z w := by
  simp [unitaryEquiv_apply, mulVec, dotProduct]

private def cInner {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℂ :=
  ∑ i, star (v i) * w i

private noncomputable def cNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

private lemma cInner_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    cInner v v = (cNormSq v : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum, Complex.ofReal_pow, star_mul_self_eq_norm_sq]

private lemma star_cInner {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    star (cInner v w) = cInner w v := by
  simp only [cInner, star_sum, star_mul', star_star, mul_comm]

private lemma cInner_linComb {ι : Type*} [Fintype ι] (a₀ a₁ b₀ b₁ : ℂ) (v₀ v₁ : ι → ℂ) :
    cInner (fun i => a₀ * v₀ i + a₁ * v₁ i) (fun i => b₀ * v₀ i + b₁ * v₁ i) =
      star a₀ * b₀ * cInner v₀ v₀ + star a₀ * b₁ * cInner v₀ v₁ +
      star a₁ * b₀ * cInner v₁ v₀ + star a₁ * b₁ * cInner v₁ v₁ := by
  have h : ∀ i, star (a₀ * v₀ i + a₁ * v₁ i) * (b₀ * v₀ i + b₁ * v₁ i) =
      star a₀ * b₀ * (star (v₀ i) * v₀ i) + star a₀ * b₁ * (star (v₀ i) * v₁ i) +
      star a₁ * b₀ * (star (v₁ i) * v₀ i) + star a₁ * b₁ * (star (v₁ i) * v₁ i) := fun i => by
    simp only [star_add, star_mul]; ring
  simp only [cInner, h, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma cNormSq_linComb {ι : Type*} [Fintype ι] (a b : ℝ) (v w : ι → ℂ) :
    cNormSq (fun i => (a : ℂ) * v i + (b : ℂ) * w i) =
      a ^ 2 * cNormSq v + b ^ 2 * cNormSq w + 2 * a * b * (cInner v w).re := by
  have hC : (cNormSq (fun i => (a : ℂ) * v i + (b : ℂ) * w i) : ℂ) =
      ((a ^ 2 * cNormSq v + b ^ 2 * cNormSq w : ℝ) : ℂ) +
      (a : ℂ) * (b : ℂ) * (cInner v w + star (cInner v w)) := by
    rw [← cInner_self, cInner_linComb, cInner_self, cInner_self, ← star_cInner v w]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  have hr := congrArg Complex.re hC
  have hre : (cInner v w + star (cInner v w)).re = 2 * (cInner v w).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, hre] at hr
  linarith

private lemma cInner_norm_sq_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖cInner v w‖ ^ 2 ≤ cNormSq v * cNormSq w := by
  have htri : ‖cInner v w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))

private lemma exists_ne_zero_of_cNormSq_eq_one {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : cNormSq v = 1) : ∃ i, v i ≠ 0 := by
  by_contra h; push Not at h
  have h0 : cNormSq v = 0 := Finset.sum_eq_zero fun i _ => by simp [h i]
  linarith

private lemma sq_le_mul_of_quad_nonneg {a b r : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a + b + 2 * t * r) : r ^ 2 ≤ a * b := by
  by_cases haz : a = 0
  · have hr : r = 0 := by
      by_contra hrne
      have h1 := h (-(b + 1) / (2 * r))
      have hm : 2 * (-(b + 1) / (2 * r)) * r = -(b + 1) := by field_simp
      rw [haz] at h1; linarith
    rw [haz, hr]; norm_num
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hmin := h (-r / a)
    have halg : (-r / a) ^ 2 * a + b + 2 * (-r / a) * r = (a * b - r ^ 2) / a := by
      field_simp; ring
    rw [halg] at hmin
    have hnum := mul_nonneg hmin (le_of_lt hap)
    rw [div_mul_cancel₀ _ haz] at hnum
    linarith

private lemma sum_ite_all_true {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : (ι → Bool) → M) :
    (∑ w : ι → Bool, if ∀ i, w i = true then f w else 0) = f (fun _ => true) := by
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp
  · intro w _ hw; rw [ite_eq_right (fun h => hw (funext h))]
  · intro h; exact absurd (mem_univ _) h

private lemma sum_mul_sq_univ_bool {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ y : Fin n → Bool, f y) ^ 2 ≤ (2 ^ n : ℝ) * ∑ y : Fin n → Bool, f y ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n → Bool)) (fun _ => (1 : ℝ)) f

private lemma prod_coe_sort_norm_sq {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℂ) :
    ‖∏ q : {q // q ∈ S}, f q.val‖ ^ 2 = ∏ q ∈ S, ‖f q‖ ^ 2 := by
  rw [norm_prod, ← Finset.prod_pow, Finset.prod_coe_sort S fun q => ‖f q‖ ^ 2]

private noncomputable def gate1Entry (u : Gate 1) (y x : Bool) : ℂ :=
  (u : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y) (fun _ => x)

private lemma gate1Entry_one (y x : Bool) :
    gate1Entry (1 : Gate 1) y x = if y = x then 1 else 0 := by
  unfold gate1Entry
  rw [OneMemClass.coe_one, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [funext_iff]; exact ⟨fun h => h 0, fun h _ => h⟩

private lemma gate1Entry_hadamard (y x : Bool) :
    gate1Entry Gate.hadamard y x = (if y && x then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  exact Gate.hadamard_apply (fun _ => y) (fun _ => x)

private lemma gate1Entry_mul (u v : Gate 1) (y x : Bool) :
    gate1Entry (u * v) y x =
      gate1Entry u y false * gate1Entry v false x + gate1Entry u y true * gate1Entry v true x := by
  unfold gate1Entry
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e.symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

private def czSign {N : ℕ} (S : Finset (Fin N)) (z : Fin N → Bool) : ℂ :=
  if ∀ q ∈ S, z q = true then -1 else 1

private lemma czSign_mul_self {N : ℕ} (S : Finset (Fin N)) (z : Fin N → Bool) :
    czSign S z * czSign S z = 1 := by
  unfold czSign; split_ifs <;> norm_num

private lemma star_czSign {N : ℕ} (S : Finset (Fin N)) (z : Fin N → Bool) :
    star (czSign S z) = czSign S z := by
  unfold czSign; split_ifs <;> simp

private lemma czSign_congr {N : ℕ} {S : Finset (Fin N)} {z₁ z₂ : Fin N → Bool}
    (hz : ∀ q ∈ S, z₁ q = z₂ q) : czSign S z₁ = czSign S z₂ :=
  if_congr (forall₂_congr fun q hq => by rw [hz q hq]) rfl rfl

private lemma czSign_eq_one_add_neg_two {N : ℕ} (S : Finset (Fin N)) (z : Fin N → Bool) :
    czSign S z = 1 + if ∀ q ∈ S, z q = true then (-2 : ℂ) else 0 := by
  unfold czSign; split_ifs <;> ring

private lemma diag_sign_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hstar : ∀ x, star (d x) = d x) (hsq : ∀ x, d x * d x = 1) :
    Matrix.diagonal d ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have h1 : (fun x => d x * star (d x)) = fun _ => (1 : ℂ) :=
    funext fun x => by rw [hstar x, hsq x]
  change Matrix.diagonal (fun x => d x * star (d x)) = 1
  rw [h1, Matrix.diagonal_one]

/-- The `k`-qubit multi-controlled-`Z` gate `CZ_k = I - 2 |1^k⟩⟨1^k|`. -/
noncomputable def multiCZ (k : ℕ) : Gate k :=
  ⟨Matrix.diagonal (fun z : Fin k → Bool => if ∀ i, z i = true then (-1 : ℂ) else 1),
    diag_sign_mem_unitary _
      (fun z => by split_ifs <;> simp)
      (fun z => by split_ifs <;> norm_num)⟩

/-- Matrix entries of `multiCZ k`: diagonal with `-1` on `|1^k⟩` and `1` elsewhere. -/
theorem multiCZ_apply (k : ℕ) (y x : Fin k → Bool) :
    (multiCZ k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then (if ∀ i, y i = true then (-1 : ℂ) else 1) else 0 :=
  Matrix.diagonal_apply _ y x

/-- Multi-qubit `CZ` acting on the qubit subset `S ⊆ Fin N`. -/
noncomputable def czOn {N : ℕ} (S : Finset (Fin N)) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨Matrix.diagonal (czSign S), diag_sign_mem_unitary _ (star_czSign S) (czSign_mul_self S)⟩

/-- Matrix entries of `czOn S`: diagonal with `-1` when all qubits in `S` are `true`. -/
theorem czOn_apply {N : ℕ} (S : Finset (Fin N)) (y x : Fin N → Bool) :
    (czOn S : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then (if ∀ q ∈ S, y q = true then (-1 : ℂ) else 1) else 0 :=
  Matrix.diagonal_apply _ y x

/-- Placing `multiCZ k` on wires `e : Fin k ↪ Fin N` produces `czOn (Finset.univ.image e)`. -/
theorem place_multiCZ_eq_czOn {N k : ℕ} (e : Fin k ↪ Fin N) :
    place e (multiCZ k) = czOn (Finset.univ.image e) := by
  apply Subtype.ext; ext y x
  rw [place_apply, multiCZ_apply, czOn_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i, e i = j) → y j = x j
    · rw [ite_eq_left hoff, ite_eq_right]
      intro hcomp; apply hyx; funext j
      by_cases hj : ∃ i, e i = j
      · rcases hj with ⟨i, rfl⟩; exact congrFun hcomp i
      · exact hoff j hj
    · rw [ite_eq_right hoff]

/-- Parallel layer of single-qubit unitaries `W : Fin N → Gate 1`, defined as a
`Cslib.Quantum.Circuit N`. -/
noncomputable def singleLayer {N : ℕ} (W : Fin N → Gate 1) : unitaryGroup (Fin N → Bool) ℂ :=
  Circuit.matrix ((List.finRange N).map fun q => ⟨1, W q, wire1 q⟩)

private lemma singleLayer_list_apply {N : ℕ} (W : Fin N → Gate 1) :
    ∀ (l : List (Fin N)) (_hl : l.Nodup) (y x : Fin N → Bool),
      (Circuit.matrix (l.map fun q => (⟨1, W q, wire1 q⟩ : PlacedGate N)) : Matrix _ _ ℂ) y x =
        if ∀ q, q ∉ l → y q = x q then
          ∏ q ∈ l.toFinset, gate1Entry (W q) (y q) (x q)
        else 0
  | [], _, y, x => by
    simp only [List.map_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
    exact if_congr funext_iff rfl rfl
  | a :: l, hl, y, x => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [singleLayer_list_apply W l hl.2, PlacedGate.matrix_apply]
    let z0 : Fin N → Bool := Function.update x a (y a)
    rw [Finset.sum_eq_single z0]
    · have hz0_off : ∀ j, (¬∃ i : Fin 1, wire1 a i = j) → z0 j = x j := fun j hj => by
        have hja : j ≠ a := fun h => hj ⟨0, h.symm⟩
        exact Function.update_of_ne hja (y a) x
      rw [ite_eq_left hz0_off]
      have hiff : (∀ q, q ∉ l → y q = z0 q) ↔ ∀ q, q ∉ a :: l → y q = x q := by
        refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
        · rw [List.mem_cons, not_or] at hq
          simpa [z0, Function.update_of_ne hq.1] using h q hq.2
        · by_cases hqa : q = a
          · subst hqa; simp [z0]
          · simpa [z0, Function.update_of_ne hqa] using h q (by simp [hqa, hq])
      rw [if_congr hiff rfl rfl]
      split_ifs with hall
      · rw [List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), mul_comm]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun q hq => ?_)
        · unfold gate1Entry
          have h1 : z0 ∘ wire1 a = fun _ => y a := funext fun _ => by simp [z0]
          rw [h1]; rfl
        · have hqa : q ≠ a := fun h => hl.1 (h ▸ List.mem_toFinset.mp hq)
          simp [z0, Function.update_of_ne hqa]
      · simp
    · intro z _ hz
      split_ifs with h1 h2
      · exfalso; apply hz; funext q
        by_cases hqa : q = a
        · subst hqa; simpa [z0] using (h1 q hl.1).symm
        · simpa [z0, Function.update_of_ne hqa] using h2 q (by rintro ⟨i, hi⟩; exact hqa hi.symm)
      all_goals ring
    · intro h; exact absurd (mem_univ _) h

private theorem singleLayer_apply {N : ℕ} (W : Fin N → Gate 1) (y x : Fin N → Bool) :
    (singleLayer W : Matrix _ _ ℂ) y x = ∏ q : Fin N, gate1Entry (W q) (y q) (x q) := by
  have h := singleLayer_list_apply W (List.finRange N) (List.nodup_finRange N) y x
  rw [singleLayer, h, ite_eq_left (fun q hq => absurd (List.mem_finRange q) hq),
    List.toFinset_finRange]

/-- Composing two parallel single-qubit layers multiplies their gates wirewise. -/
theorem singleLayer_mul {N : ℕ} (W V : Fin N → Gate 1) :
    singleLayer W * singleLayer V = singleLayer (fun q => W q * V q) := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, singleLayer_apply]
  simp_rw [singleLayer_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q b => gate1Entry (W q) (y q) b * gate1Entry (V q) b (x q))]
  exact Finset.prod_congr rfl fun q _ => by rw [Fintype.sum_bool, add_comm, gate1Entry_mul]

private lemma singleLayer_star {N : ℕ} (W : Fin N → Gate 1) :
    star (singleLayer W) = singleLayer (fun q => star (W q)) := by
  apply Subtype.ext; ext y x
  change star ((singleLayer W : Matrix _ _ ℂ) x y) =
    (singleLayer (fun q => star (W q)) : Matrix _ _ ℂ) y x
  rw [singleLayer_apply, singleLayer_apply, star_prod]
  exact Finset.prod_congr rfl fun _ _ => rfl

/-- The all-identity single-qubit layer equals the identity unitary. -/
theorem singleLayer_one {N : ℕ} :
    singleLayer (fun _ : Fin N => (1 : Gate 1)) = 1 := by
  apply Subtype.ext; ext y x
  rw [singleLayer_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp [gate1Entry_one]
  · rw [ite_eq_right hyx]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ x q := by by_contra h; push Not at h; exact hyx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [gate1Entry_one, ite_eq_right hq])

/-- A single layer of pairwise-disjoint unbounded-fanin multi-qubit `CZ` gates on `N` qubits. -/
structure QACLayer (N : ℕ) where
  /-- Pairwise disjoint nonempty subsets of qubits acted on by `CZ` gates in this layer. -/
  blocks : Finset (Finset (Fin N))
  /-- Every `CZ` gate acts on a nonempty subset of qubits. -/
  nonempty_blocks : ∀ S ∈ blocks, S.Nonempty
  /-- Gates in a single layer act on pairwise disjoint qubit subsets. -/
  pairwiseDisjoint : (blocks : Set (Finset (Fin N))).PairwiseDisjoint id

/-- The diagonal unitary matrix of a disjoint `QAC` layer `L`. -/
noncomputable def QACLayer.unitary {N : ℕ} (L : QACLayer N) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨Matrix.diagonal (fun z => ∏ S ∈ L.blocks, czSign S z),
    diag_sign_mem_unitary _
      (fun z => by rw [star_prod]; exact Finset.prod_congr rfl fun S _ => star_czSign S z)
      (fun z => by rw [← Finset.prod_mul_distrib]; simp [czSign_mul_self])⟩

private lemma QACLayer.unitary_apply {N : ℕ} (L : QACLayer N) (y x : Fin N → Bool) :
    (L.unitary : Matrix _ _ ℂ) y x =
      if y = x then ∏ S ∈ L.blocks, czSign S y else 0 :=
  Matrix.diagonal_apply _ y x

/-- Matrix entries of `L.unitary`: diagonal product of the `czOn S` phase factors over
`S ∈ L.blocks`. -/
theorem QACLayer.unitary_apply_eq_prod {N : ℕ} (L : QACLayer N) (y x : Fin N → Bool) :
    (L.unitary : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then ∏ S ∈ L.blocks, (czOn S : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y y
      else 0 := by
  rw [QACLayer.unitary_apply]
  refine if_congr Iff.rfl ?_ rfl
  exact Finset.prod_congr rfl fun S _ => by rw [czOn_apply, ite_eq_left rfl]; rfl

private lemma QACLayer.unitary_mul_self {N : ℕ} (L : QACLayer N) :
    L.unitary * L.unitary = 1 := by
  apply Subtype.ext
  change Matrix.diagonal (fun z => ∏ S ∈ L.blocks, czSign S z) *
    Matrix.diagonal (fun z => ∏ S ∈ L.blocks, czSign S z) = 1
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with z
  rw [← Finset.prod_mul_distrib]; simp [czSign_mul_self]

/-- A depth-2 `QAC⁰` circuit `W₃ · L₂ · W₂ · L₁ · W₁` on `N` qubits. -/
structure Depth2QAC (N : ℕ) where
  /-- First layer of single-qubit unitaries. -/
  w1 : Fin N → Gate 1
  /-- First layer of disjoint multi-qubit `CZ` gates. -/
  l1 : QACLayer N
  /-- Middle layer of single-qubit unitaries. -/
  w2 : Fin N → Gate 1
  /-- Second layer of disjoint multi-qubit `CZ` gates. -/
  l2 : QACLayer N
  /-- Final layer of single-qubit unitaries. -/
  w3 : Fin N → Gate 1

/-- The unitary operator `W₃ · L₂ · W₂ · L₁ · W₁` of a depth-2 `QAC⁰` circuit. -/
@[expose] noncomputable def Depth2QAC.unitary {N : ℕ} (C : Depth2QAC N) :
    unitaryGroup (Fin N → Bool) ℂ :=
  singleLayer C.w3 * C.l2.unitary * singleLayer C.w2 * C.l1.unitary * singleLayer C.w1

/-- Action of a depth-2 `QAC⁰` circuit on `N`-qubit states. -/
@[expose] noncomputable def Depth2QAC.eval {N : ℕ} (C : Depth2QAC N) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  unitaryEquiv C.unitary

/-! ### 2. Clean `Parity_n`, `Fanout_n`, Moore's equivalence, and sharp `n = 2` upper bound -/

/-- Basis string `|x, b, 0^a⟩` on `n + 1 + a` qubits: `x` on wires `0..n-1`, target/control bit `b`
on wire `n`, and `a` clean ancillas set to `false` on wires `n+1..n+a`. -/
@[expose] def parityInput (n a : ℕ) (x : Fin n → Bool) (b : Bool) : Fin (n + 1 + a) → Bool :=
  fun k => if hk : k.val < n then x ⟨k.val, hk⟩ else if k.val = n then b else false

private def inWire {n a : ℕ} (i : Fin n) : Fin (n + 1 + a) := ⟨i.val, by omega⟩

private def ctrlWire (n a : ℕ) : Fin (n + 1 + a) := ⟨n, by omega⟩

private def targetSet (n a : ℕ) : Finset (Fin (n + 1 + a)) :=
  Finset.univ.image (inWire (n := n) (a := a))

private lemma inWire_injective {n a : ℕ} : Function.Injective (inWire (n := n) (a := a)) :=
  fun _ _ h => Fin.ext (by simpa [inWire] using congrArg Fin.val h)

private lemma inWire_ne_ctrlWire {n a : ℕ} (i : Fin n) : inWire (a := a) i ≠ ctrlWire n a :=
  fun h => by have hv := congrArg Fin.val h; simp [inWire, ctrlWire] at hv; omega

private lemma mem_targetSet_iff {n a : ℕ} {q : Fin (n + 1 + a)} :
    q ∈ targetSet n a ↔ q.val < n := by
  constructor
  · intro h; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact i.isLt
  · intro h; exact Finset.mem_image.mpr ⟨⟨q.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma ctrlWire_notMem_targetSet (n a : ℕ) : ctrlWire n a ∉ targetSet n a := by
  simp [mem_targetSet_iff, ctrlWire]

@[simp] private lemma parityInput_inWire (n a : ℕ) (x : Fin n → Bool) (b : Bool) (i : Fin n) :
    parityInput n a x b (inWire i) = x i := by
  simp [parityInput, inWire, i.isLt]

@[simp] private lemma parityInput_ctrlWire (n a : ℕ) (x : Fin n → Bool) (b : Bool) :
    parityInput n a x b (ctrlWire n a) = b := by
  simp [parityInput, ctrlWire]

private lemma parityInput_anc (n a : ℕ) (x : Fin n → Bool) (b : Bool) {k : Fin (n + 1 + a)}
    (hk : n < k.val) : parityInput n a x b k = false := by
  simp [parityInput, show ¬(k.val < n) by omega, show k.val ≠ n by omega]

private lemma parityInput_ne_ctrl {n a : ℕ} (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)}
    (hq : q ≠ ctrlWire n a) : parityInput n a y b q = parityInput n a y false q := by
  have hval : q.val ≠ n := fun h => hq (Fin.ext h)
  simp only [parityInput, hval, ↓reduceIte]

private lemma parityInput_eq_iff {n a : ℕ} {z : Fin (n + 1 + a) → Bool} {x : Fin n → Bool}
    {c : Bool} :
    z = parityInput n a x c ↔
      (∀ k : Fin (n + 1 + a), n < k.val → z k = false) ∧
      (fun i => z (inWire i)) = x ∧ z (ctrlWire n a) = c := by
  constructor
  · rintro rfl
    exact ⟨fun k hk => parityInput_anc n a x c hk, funext fun i => parityInput_inWire n a x c i,
      parityInput_ctrlWire n a x c⟩
  · rintro ⟨hanc, hx, hc⟩
    funext k
    by_cases h1 : k.val < n
    · simpa [parityInput, h1, inWire] using congrFun hx ⟨k.val, h1⟩
    · by_cases h2 : k.val = n
      · have hk : k = ctrlWire n a := Fin.ext h2
        rw [hk, parityInput_ctrlWire, hc]
      · rw [parityInput_anc n a x c (by omega), hanc k (by omega)]

/-- A depth-2 `QAC⁰` circuit cleanly computes unitary `Parity_n` with `a` clean ancillas if
`C |x, b, 0^a⟩ = |x, b ⊕ Parity(x), 0^a⟩` for all `x : Fin n → Bool` and `b : Bool`. -/
@[expose] def CleanlyComputesParity (n a : ℕ) (C : Depth2QAC (n + 1 + a)) : Prop :=
  ∀ (x : Fin n → Bool) (b : Bool),
    C.eval (ket (parityInput n a x b)) = ket (parityInput n a x (b ^^ Cslib.parity n x))

/-- A depth-2 `QAC⁰` circuit cleanly computes unitary `Fanout_n` with `a` clean ancillas if
`C |y, b, 0^a⟩ = |y ⊕ b^n, b, 0^a⟩` for all `y : Fin n → Bool` and `b : Bool`. -/
@[expose] def CleanlyComputesFanout (n a : ℕ) (C : Depth2QAC (n + 1 + a)) : Prop :=
  ∀ (y : Fin n → Bool) (b : Bool),
    C.eval (ket (parityInput n a y b)) = ket (parityInput n a (fun i => y i ^^ b) b)

private noncomputable def activeHadamards (n a : ℕ) : Fin (n + 1 + a) → Gate 1 :=
  fun k => if k.val ≤ n then Gate.hadamard else 1

private lemma activeHadamards_mul_self (n a : ℕ) :
    singleLayer (activeHadamards n a) * singleLayer (activeHadamards n a) = 1 := by
  rw [singleLayer_mul]
  convert singleLayer_one with q
  unfold activeHadamards
  split_ifs
  · exact Gate.hadamard_mul_self
  · exact mul_one 1

private lemma prod_bool_xor_phase {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    (∏ i : Fin n, if x i && b then (-1 : ℂ) else 1) =
      if Cslib.parity n x && b then (-1 : ℂ) else 1 := by
  cases b
  · simp
  · simp only [Bool.and_true]
    have haux : ∀ s : Finset (Fin n),
        (∏ i ∈ s, if x i = true then (-1 : ℂ) else 1) =
          if Cslib.parityOn s x = true then (-1 : ℂ) else 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [Cslib.parityOn]
      | insert a s ha ih =>
        have hp : Cslib.parityOn (insert a s) x = (x a ^^ Cslib.parityOn s x) := by
          rw [Cslib.parityOn_eq_sum, Finset.sum_insert ha, ← Cslib.parityOn_eq_sum, Bool.add_eq_xor]
        rw [Finset.prod_insert ha, ih, hp]
        cases x a <;> cases Cslib.parityOn s x <;> simp
    exact haux Finset.univ

private lemma singleLayer_activeHadamards_ket (n a : ℕ) (y : Fin n → Bool) (b : Bool) :
    unitaryEquiv (singleLayer (activeHadamards n a)) (ket (parityInput n a y b)) =
      ∑ x : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) • ket (parityInput n a x c) := by
  ext z
  rw [unitaryEquiv_ket_apply, singleLayer_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hanc : ∀ k : Fin (n + 1 + a), n < k.val → z k = false
  · let xz : Fin n → Bool := fun i => z (inWire i)
    let cz : Bool := z (ctrlWire n a)
    have hsum : (∑ x : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) *
          (if z = parityInput n a x c then 1 else 0)) =
        (∏ i : Fin n, if xz i && y i then (-1 : ℂ) else 1) *
          (if cz && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) := by
      simp only [parityInput_eq_iff, eq_true hanc, true_and, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single xz]
      · rw [Finset.sum_eq_single cz]
        · simp [xz, cz]
        · intro c _ hcz; simp [cz, Ne.symm hcz]
        · intro h; exact absurd (mem_univ _) h
      · intro x _ hxz; refine Finset.sum_eq_zero fun c _ => by simp [xz, Ne.symm hxz]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum, ← Finset.prod_mul_prod_compl (targetSet n a),
      ← Finset.mul_prod_erase (targetSet n a)ᶜ _
        (Finset.mem_compl.mpr (ctrlWire_notMem_targetSet n a))]
    have hanc_prod : (∏ k ∈ (targetSet n a)ᶜ.erase (ctrlWire n a),
        gate1Entry (activeHadamards n a k) (z k) (parityInput n a y b k)) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hne := (Finset.mem_erase.mp hk).1
        have hnotlt : ¬ k.val < n := fun h =>
          Finset.mem_compl.mp (Finset.mem_of_mem_erase hk) (mem_targetSet_iff.mpr h)
        have hgt : n < k.val := by
          have : k.val ≠ n := fun h => hne (Fin.ext h)
          omega
        simp [activeHadamards, show ¬ k.val ≤ n by omega, gate1Entry_one, hanc k hgt,
          parityInput_anc n a y b hgt]
    rw [hanc_prod, mul_one, targetSet, Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
    have hin_term : ∀ i : Fin n,
        gate1Entry (activeHadamards n a (inWire i)) (z (inWire i))
          (parityInput n a y b (inWire i)) =
        (if xz i && y i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun i => by
      simp [activeHadamards, show (inWire (a := a) i).val ≤ n from Nat.le_of_lt i.isLt,
        gate1Entry_hadamard, xz]
    simp_rw [hin_term]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hctrl : gate1Entry (activeHadamards n a (ctrlWire n a))
        (z (ctrlWire n a)) (parityInput n a y b (ctrlWire n a)) =
        (if cz && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [parityInput_ctrlWire]
      simp [activeHadamards, show (ctrlWire n a).val ≤ n from le_rfl, gate1Entry_hadamard, cz]
    rw [hctrl, pow_succ]; ring
  · push Not at hanc
    obtain ⟨k, hgt, hzk⟩ := hanc
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      rw [activeHadamards, ite_eq_right (by omega), gate1Entry_one,
        parityInput_anc n a y b hgt, ite_eq_right hzk])]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c _ => ?_
    have hne : z ≠ parityInput n a x c := fun heq =>
      hzk (by simpa [parityInput_anc n a x c hgt] using congrFun heq k)
    simp [hne]

private noncomputable def conjActiveHadamards (n a : ℕ) (C : Depth2QAC (n + 1 + a)) :
    Depth2QAC (n + 1 + a) where
  w1 q := C.w1 q * activeHadamards n a q
  l1 := C.l1
  w2 := C.w2
  l2 := C.l2
  w3 q := activeHadamards n a q * C.w3 q

private lemma conjActiveHadamards_eval {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (out : (Fin n → Bool) → Bool → Fin (n + 1 + a) → Bool)
    (hC : ∀ x c, C.eval (ket (parityInput n a x c)) = ket (out x c))
    (y : Fin n → Bool) (b : Bool) :
    (conjActiveHadamards n a C).eval (ket (parityInput n a y b)) =
      unitaryEquiv (singleLayer (activeHadamards n a))
        (∑ x : Fin n → Bool, ∑ c : Bool,
          ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
            (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) •
            ket (out x c)) := by
  have hu : (conjActiveHadamards n a C).unitary =
      singleLayer (activeHadamards n a) * C.unitary * singleLayer (activeHadamards n a) := by
    simp only [conjActiveHadamards, Depth2QAC.unitary, ← singleLayer_mul, mul_assoc]
  rw [Depth2QAC.eval, hu, unitaryEquiv_mul, unitaryEquiv_mul, singleLayer_activeHadamards_ket]
  congr 1
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => congrArg _ (hC x c)

private lemma hadamard_parity_phase_eq {n : ℕ} (x y : Fin n → Bool) (b c : Bool) :
    (∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
      (if (c ^^ Cslib.parity n x) && b then (-1 : ℂ) else 1) =
    (∏ i : Fin n, if x i && (y i ^^ b) then (-1 : ℂ) else 1) *
      (if c && b then (-1 : ℂ) else 1) := by
  have hxor : (if (c ^^ Cslib.parity n x) && b then (-1 : ℂ) else 1) =
      (if c && b then (-1 : ℂ) else 1) * (if Cslib.parity n x && b then (-1 : ℂ) else 1) := by
    cases c <;> cases Cslib.parity n x <;> cases b <;> norm_num
  rw [hxor, ← prod_bool_xor_phase x b, ← mul_assoc, mul_comm _ (if c && b then _ else _),
    mul_assoc, mul_comm (if c && b then _ else _)]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by cases x i <;> cases y i <;> cases b <;> norm_num

private lemma cleanlyComputesFanout_of_parity {n a : ℕ} {C : Depth2QAC (n + 1 + a)}
    (hC : CleanlyComputesParity n a C) :
    CleanlyComputesFanout n a (conjActiveHadamards n a C) := by
  intro y b
  rw [conjActiveHadamards_eval C _ hC y b]
  have hreindex :
      (∑ x : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) •
          ket (parityInput n a x (c ^^ Cslib.parity n x))) =
      unitaryEquiv (singleLayer (activeHadamards n a))
        (ket (parityInput n a (fun i => y i ^^ b) b)) := by
    rw [singleLayer_activeHadamards_ket]
    refine Finset.sum_congr rfl fun x _ => ?_
    let e : Bool ≃ Bool := Equiv.mk (fun c => c ^^ Cslib.parity n x)
      (fun c => c ^^ Cslib.parity n x) (fun c => by cases c <;> cases Cslib.parity n x <;> rfl)
      (fun c => by cases c <;> cases Cslib.parity n x <;> rfl)
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    have he : (e.symm c ^^ Cslib.parity n x) = c := e.apply_symm_apply c
    rw [he]
    congr 1
    change (∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
      (if (c ^^ Cslib.parity n x) && b then (-1 : ℂ) else 1) * _ = _
    rw [hadamard_parity_phase_eq]
  rw [hreindex, ← unitaryEquiv_mul, activeHadamards_mul_self, unitaryEquiv_one]

private lemma cleanlyComputesParity_of_fanout {n a : ℕ} {C : Depth2QAC (n + 1 + a)}
    (hC : CleanlyComputesFanout n a C) :
    CleanlyComputesParity n a (conjActiveHadamards n a C) := by
  intro x b
  rw [conjActiveHadamards_eval C _ hC x b]
  have hreindex :
      (∑ y : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) •
          ket (parityInput n a (fun i => y i ^^ c) c)) =
      unitaryEquiv (singleLayer (activeHadamards n a))
        (ket (parityInput n a x (b ^^ Cslib.parity n x))) := by
    rw [singleLayer_activeHadamards_ket, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.mk (fun y i => y i ^^ c) (fun y i => y i ^^ c)
        (fun y => funext fun i => by dsimp only; cases y i <;> cases c <;> rfl)
        (fun y => funext fun i => by dsimp only; cases y i <;> cases c <;> rfl)
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : (fun i => e.symm y i ^^ c) = y := e.apply_symm_apply y
    rw [he]
    congr 1
    have hcomm : (∏ i : Fin n, if (y i ^^ c) && x i then (-1 : ℂ) else 1) =
        (∏ i : Fin n, if x i && (y i ^^ c) then (-1 : ℂ) else 1) :=
      Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
    have hcomm2 : (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) =
        (∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) :=
      Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
    have h1 : (∏ i : Fin n, if (y i ^^ c) && x i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) =
        (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) *
          (if c && (b ^^ Cslib.parity n x) then (-1 : ℂ) else 1) := by
      have h := hadamard_parity_phase_eq x y c b
      rw [← hcomm, ← hcomm2] at h
      have hbc : (if (b ^^ Cslib.parity n x) && c then (-1 : ℂ) else 1) =
          if c && (b ^^ Cslib.parity n x) then (-1 : ℂ) else 1 := by rw [Bool.and_comm]
      have hcb : (if b && c then (-1 : ℂ) else 1) = if c && b then (-1 : ℂ) else 1 := by
        rw [Bool.and_comm]
      rw [hbc, hcb] at h
      exact h.symm
    change (∏ i : Fin n, if (y i ^^ c) && x i then (-1 : ℂ) else 1) * _ * _ = _
    rw [h1]
  rw [hreindex, ← unitaryEquiv_mul, activeHadamards_mul_self, unitaryEquiv_one]

/-- **Moore's (1999) exact equivalence at depth 2:** cleanly computing unitary `Parity_n` in
depth-2 `QAC⁰` with `a` clean ancillas is equivalent to cleanly computing unitary `Fanout_n` in
depth-2 `QAC⁰` with `a` clean ancillas. -/
theorem cleanlyComputesParity_iff_fanout (n a : ℕ) :
    (∃ C : Depth2QAC (n + 1 + a), CleanlyComputesParity n a C) ↔
      (∃ C : Depth2QAC (n + 1 + a), CleanlyComputesFanout n a C) :=
  ⟨fun ⟨C, hC⟩ => ⟨conjActiveHadamards n a C, cleanlyComputesFanout_of_parity hC⟩,
   fun ⟨C, hC⟩ => ⟨conjActiveHadamards n a C, cleanlyComputesParity_of_fanout hC⟩⟩

private noncomputable def parityTwoHt : Fin 3 → Gate 1 :=
  fun k => if k = 2 then Gate.hadamard else 1

private lemma singleLayer_parityTwoHt_apply (u v : Fin 3 → Bool) :
    (singleLayer parityTwoHt : Matrix _ _ ℂ) u v =
      if u 0 = v 0 ∧ u 1 = v 1 then
        (if u 2 && v 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [singleLayer_apply, Fin.prod_univ_three]
  simp only [parityTwoHt, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ↓reduceIte, gate1Entry_one, gate1Entry_hadamard]
  split_ifs <;> simp_all

private lemma parityTwo_eval_match (x : Fin 2 → Bool) (b : Bool) (z : Fin 3 → Bool)
    (hz0 : z 0 = x 0) (hz1 : z 1 = x 1) :
    let S0 : Finset (Fin 3) := {0, 2}
    let S1 : Finset (Fin 3) := {1, 2}
    let w := parityInput 2 0 x b
    (∑ v : Fin 3 → Bool,
      (if z 0 = v 0 ∧ z 1 = v 1 then
          (if z 2 && v 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
        (czSign S1 v * czSign S0 v) *
        (if v 0 = w 0 ∧ v 1 = w 1 then
          (if v 2 && w 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)) =
      if z 0 = x 0 ∧ z 1 = x 1 ∧ z 2 = (b ^^ (x 0 ^^ x 1)) then 1 else 0 := by
  intro S0 S1 w
  have hw0 : w 0 = x 0 := rfl
  have hw1 : w 1 = x 1 := rfl
  have hw2 : w 2 = b := rfl
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have hsupp : ∀ v : Fin 3 → Bool,
      v ≠ Function.update w 2 false → v ≠ Function.update w 2 true →
      (if z 0 = v 0 ∧ z 1 = v 1 then
          (if z 2 && v 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
        (czSign S1 v * czSign S0 v) *
        (if v 0 = w 0 ∧ v 1 = w 1 then
          (if v 2 && w 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) = 0 := by
    intro v hvF hvT
    by_cases h1 : z 0 = v 0 ∧ z 1 = v 1
    · by_cases h2 : v 0 = w 0 ∧ v 1 = w 1
      · exfalso
        cases hv2 : v 2
        · apply hvF
          funext k
          fin_cases k <;> simp [Function.update, h2.1, h2.2, hv2]
        · apply hvT
          funext k
          fin_cases k <;> simp [Function.update, h2.1, h2.2, hv2]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul, zero_mul]
  have hneFT : Function.update w 2 false ≠ Function.update w 2 true := fun h => by
    have h2 := congrFun h 2
    simp at h2
  rw [Finset.sum_eq_add (Function.update w 2 false) (Function.update w 2 true) hneFT
    (fun v _ h1 => hsupp v h1.1 h1.2) (fun h => absurd (mem_univ _) h)
    (fun h => absurd (mem_univ _) h)]
  have hcz0F : czSign S0 (Function.update w 2 false) = 1 := by simp [czSign, S0]
  have hcz1F : czSign S1 (Function.update w 2 false) = 1 := by simp [czSign, S1]
  have hcz0T : czSign S0 (Function.update w 2 true) = if x 0 then -1 else 1 := by
    simp [czSign, S0, hw0]
  have hcz1T : czSign S1 (Function.update w 2 true) = if x 1 then -1 else 1 := by
    simp [czSign, S1, hw1]
  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), hz0, hz1, hw0, hw1, hw2,
    hcz0F, hcz1F, hcz0T, hcz1T, true_and, and_self, ↓reduceIte]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hb : b <;> cases hz2 : z 2
  all_goals
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  all_goals ring_nf
  all_goals
    rw [hsq2]
    norm_num

/-- **Sharpness at `n = 2`:** `Parity_2` (3 active qubits) is cleanly computable by a depth-2
`QAC⁰` circuit with `0` ancillas (`H_t · CZ_{1,t} · CZ_{0,t} · H_t`). -/
theorem exists_depth2QAC_clean_parity_two :
    ∃ C : Depth2QAC (2 + 1 + 0), CleanlyComputesParity 2 0 C := by
  let S0 : Finset (Fin 3) := {0, 2}
  let S1 : Finset (Fin 3) := {1, 2}
  let L0 : QACLayer 3 := ⟨{S0}, fun _ h => by rw [mem_singleton.mp h]; exact ⟨0, by simp [S0]⟩,
    by simp [Set.PairwiseDisjoint]⟩
  let L1 : QACLayer 3 := ⟨{S1}, fun _ h => by rw [mem_singleton.mp h]; exact ⟨1, by simp [S1]⟩,
    by simp [Set.PairwiseDisjoint]⟩
  refine ⟨⟨parityTwoHt, L0, fun _ => 1, L1, parityTwoHt⟩, fun x b => ?_⟩
  ext z
  rw [Depth2QAC.eval, unitaryEquiv_ket_apply, Depth2QAC.unitary, singleLayer_one, mul_one,
    Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, ket_apply]
  have hdiag : ∀ u v : Fin 3 → Bool,
      ((singleLayer parityTwoHt : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (L1.unitary : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (L0.unitary : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) u v =
      (singleLayer parityTwoHt : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) u v *
        (czSign S1 v * czSign S0 v) := fun u v => by
    simp only [Matrix.mul_apply, QACLayer.unitary_apply, L0, L1, Finset.prod_singleton,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hdiag, singleLayer_parityTwoHt_apply]
  let w := parityInput 2 0 x b
  let wOut := parityInput 2 0 x (b ^^ Cslib.parity 2 x)
  have hpar2 : Cslib.parity 2 x = (x 0 ^^ x 1) := by
    rw [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_two, Bool.add_eq_xor]
  have hzOut : (z = wOut) ↔ (z 0 = x 0 ∧ z 1 = x 1 ∧ z 2 = (b ^^ (x 0 ^^ x 1))) := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp [wOut, parityInput, hpar2]
  rw [if_congr hzOut rfl rfl]
  by_cases hxy : z 0 = x 0 ∧ z 1 = x 1
  · exact parityTwo_eval_match x b z hxy.1 hxy.2
  · rw [ite_eq_right (fun h => hxy ⟨h.1, h.2.1⟩)]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : z 0 = v 0 ∧ z 1 = v 1
    · by_cases h2 : v 0 = w 0 ∧ v 1 = w 1
      · exact absurd ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ hxy
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul, zero_mul]

/-! ### 3. Block partitions, middle-state factorization, and rank-2 `CZ` dichotomy -/

private noncomputable def QACLayer.blockOf {N : ℕ} (L : QACLayer N) (q : Fin N) : Finset (Fin N) :=
  open Classical in
  if h : ∃ S ∈ L.blocks, q ∈ S then h.choose else {q}

private lemma QACLayer.mem_blockOf {N : ℕ} (L : QACLayer N) (q : Fin N) :
    q ∈ L.blockOf q := by
  classical
  unfold QACLayer.blockOf
  split_ifs with h
  · exact h.choose_spec.2
  · exact mem_singleton_self q

private lemma QACLayer.blockOf_eq_of_mem {N : ℕ} (L : QACLayer N) {q : Fin N}
    {S : Finset (Fin N)} (hS : S ∈ L.blocks) (hq : q ∈ S) :
    L.blockOf q = S := by
  classical
  have hex : ∃ S' ∈ L.blocks, q ∈ S' := ⟨S, hS, hq⟩
  rw [QACLayer.blockOf, dite_eq_left hex]
  by_contra hne
  have hdisj := L.pairwiseDisjoint hex.choose_spec.1 hS hne
  exact Finset.disjoint_left.mp hdisj hex.choose_spec.2 hq

private lemma QACLayer.blockOf_eq_of_mem_blockOf {N : ℕ} (L : QACLayer N) {q q' : Fin N}
    (hq' : q' ∈ L.blockOf q) : L.blockOf q' = L.blockOf q := by
  classical
  by_cases h : ∃ S ∈ L.blocks, q ∈ S
  · have hq_eq : L.blockOf q = h.choose := by rw [QACLayer.blockOf, dite_eq_left h]
    rw [hq_eq] at hq' ⊢
    exact L.blockOf_eq_of_mem h.choose_spec.1 hq'
  · have hq_eq : L.blockOf q = {q} := by rw [QACLayer.blockOf, dite_eq_right h]
    rw [hq_eq] at hq' ⊢
    rw [mem_singleton.mp hq', QACLayer.blockOf, dite_eq_right h]

private lemma QACLayer.block_eq_or_disjoint_blockOf {N : ℕ} (L : QACLayer N)
    {B : Finset (Fin N)} (hB : B ∈ L.blocks) (q : Fin N) :
    B = L.blockOf q ∨ Disjoint B (L.blockOf q) := by
  by_cases hq : q ∈ B
  · left; exact (L.blockOf_eq_of_mem hB hq).symm
  · right
    rw [Finset.disjoint_left]
    intro r hrB hrq
    have h1 := L.blockOf_eq_of_mem hB hrB
    have h2 := L.blockOf_eq_of_mem_blockOf hrq
    rw [h1] at h2
    exact hq (h2 ▸ L.mem_blockOf q)

private lemma QACLayer.blockOf_mem_blocks_of_card_gt_one {N : ℕ} (L : QACLayer N)
    {q : Fin N} (hcard : 1 < (L.blockOf q).card) : L.blockOf q ∈ L.blocks := by
  classical
  unfold QACLayer.blockOf at hcard ⊢
  split_ifs with h
  · exact h.choose_spec.1
  · simp [h] at hcard

private lemma QACLayer.prod_czSign_split_blockOf {N : ℕ} (L : QACLayer N) (q₀ : Fin N)
    (z : Fin N → Bool) :
    let D := L.blockOf q₀
    (∏ B ∈ L.blocks, czSign B z) =
      (if D ∈ L.blocks then czSign D z else 1) * ∏ B ∈ L.blocks.filter (· ≠ D), czSign B z := by
  classical
  intro D
  rw [← Finset.prod_filter_mul_prod_filter_not L.blocks (· = D)]
  congr 1
  by_cases hD : D ∈ L.blocks
  · rw [ite_eq_left hD, Finset.filter_eq', ite_eq_left hD, Finset.prod_singleton]
  · rw [ite_eq_right hD, Finset.filter_eq', ite_eq_right hD, Finset.prod_empty]

private lemma gate1_col_inner (u : Gate 1) (b₁ b₂ : Bool) :
    ∑ c : Bool, star (gate1Entry u c b₁) * gate1Entry u c b₂ = if b₁ = b₂ then 1 else 0 := by
  have hu := congrFun (congrFun u.property.1 (fun _ => b₁)) (fun _ => b₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at hu
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at hu
  have hiff : ((fun _ : Fin 1 => b₁) = fun _ => b₂) ↔ b₁ = b₂ :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [if_congr hiff rfl rfl] at hu
  exact hu

private lemma gate1_unit_vec (u : Gate 1) (b : Bool) :
    ‖gate1Entry u false b‖ ^ 2 + ‖gate1Entry u true b‖ ^ 2 = 1 := by
  have h := gate1_col_inner u b b
  rw [ite_eq_left rfl, Fintype.sum_bool, add_comm] at h
  simp_rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_add] at h
  simpa [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h

private lemma gate1_norm_sq_le_one (u : Gate 1) (c b : Bool) :
    ‖gate1Entry u c b‖ ^ 2 ≤ 1 := by
  have h := gate1_unit_vec u b
  cases c <;> nlinarith [sq_nonneg ‖gate1Entry u false b‖, sq_nonneg ‖gate1Entry u true b‖]

private lemma gate1_orth_cols (u : Gate 1) :
    star (gate1Entry u false false) * gate1Entry u false true +
      star (gate1Entry u true false) * gate1Entry u true true = 0 := by
  have h := gate1_col_inner u false true
  rwa [Fintype.sum_bool, add_comm, ite_eq_right (by decide)] at h

private lemma gate1_true_sq_sum (u : Gate 1) :
    ‖gate1Entry u true false‖ ^ 2 + ‖gate1Entry u true true‖ ^ 2 = 1 := by
  have h := gate1_unit_vec (star u) true
  have hnorm : ∀ b : Bool, ‖gate1Entry (star u) b true‖ = ‖gate1Entry u true b‖ :=
    fun _ => norm_star _
  simpa [hnorm] using h

private lemma gate1_true_eq_zero_of_false_eq_zero (u : Gate 1) (b : Bool)
    (h0 : gate1Entry u false b = 0) : gate1Entry u true (!b) = 0 := by
  have hcol := gate1_orth_cols u
  have hunit := gate1_unit_vec u b
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hunit
  have hne : gate1Entry u true b ≠ 0 := fun h => by simp [h] at hunit
  cases b
  · rw [h0, star_zero, zero_mul, zero_add] at hcol
    exact (mul_eq_zero.mp hcol).resolve_left (star_ne_zero.mpr hne)
  · rw [h0, mul_zero, zero_add] at hcol
    exact star_eq_zero.mp ((mul_eq_zero.mp hcol).resolve_right hne)

private lemma czSign_four_point_prod {N : ℕ} (D : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    {qU qV : Fin N} (hqUV : qU ≠ qV) :
    (∏ q ∈ D, α q (if q = qU ∨ q = qV then false else true)) * (∏ q ∈ D, α q true) =
      (∏ q ∈ D, α q (if q = qU then false else true)) *
        (∏ q ∈ D, α q (if q = qV then false else true)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h1 : q = qU
  · subst h1
    simp [hqUV]
  · by_cases h2 : q = qV
    · subst h2
      simp [Ne.symm hqUV, mul_comm]
    · simp [h1, h2]

/-- Elementary `2 × 2` determinant proof of the rank-2 product-state dichotomy for `czOn`. -/
private lemma czSign_factor_dichotomy {N : ℕ} {D U V : Finset (Fin N)}
    (hUV : U ∪ V = D) (hdisj : Disjoint U V) (α : Fin N → Bool → ℂ)
    (g h : (Fin N → Bool) → ℂ)
    (hg : ∀ z₁ z₂, (∀ q ∈ U, z₁ q = z₂ q) → g z₁ = g z₂)
    (hh : ∀ z₁ z₂, (∀ q ∈ V, z₁ q = z₂ q) → h z₁ = h z₂)
    (hfac : ∀ z : Fin N → Bool, czSign D z * (∏ q ∈ D, α q (z q)) = g z * h z) :
    (∃ q ∈ U, α q true = 0) ∨ (∃ q ∈ V, α q true = 0) ∨
      (∀ q ∈ U, α q false = 0) ∨ (∀ q ∈ V, α q false = 0) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hU1, hV1, ⟨qU, hqU, hqU0⟩, ⟨qV, hqV, hqV0⟩⟩
  let z11 : Fin N → Bool := fun _ => true
  let z01 : Fin N → Bool := fun q => if q = qU then false else true
  let z10 : Fin N → Bool := fun q => if q = qV then false else true
  let z00 : Fin N → Bool := fun q => if q = qU ∨ q = qV then false else true
  have hqUV : qU ≠ qV := fun heq => Finset.disjoint_left.mp hdisj hqU (heq ▸ hqV)
  have hneV : ∀ q ∈ U, q ≠ qV := fun q hq heq => Finset.disjoint_left.mp hdisj hq (heq ▸ hqV)
  have hneU : ∀ q ∈ V, q ≠ qU := fun q hq heq => Finset.disjoint_right.mp hdisj hq (heq ▸ hqU)
  have hdet : (czSign D z00 * ∏ q ∈ D, α q (z00 q)) * (czSign D z11 * ∏ q ∈ D, α q (z11 q)) =
      (czSign D z01 * ∏ q ∈ D, α q (z01 q)) * (czSign D z10 * ∏ q ∈ D, α q (z10 q)) := by
    rw [hfac, hfac, hfac, hfac,
      hg z00 z01 (fun q hq => by simp [z00, z01, hneV q hq]),
      hg z10 z11 (fun q hq => by simp [z10, z11, hneV q hq]),
      hh z00 z10 (fun q hq => by simp [z00, z10, hneU q hq]),
      hh z01 z11 (fun q hq => by simp [z01, z11, hneU q hq])]
    ring
  have hqUD : qU ∈ D := hUV ▸ Finset.mem_union_left V hqU
  have hqVD : qV ∈ D := hUV ▸ Finset.mem_union_right U hqV
  have hs11 : czSign D z11 = -1 := by simp [czSign, z11]
  have hs01 : czSign D z01 = 1 :=
    ite_eq_right fun hall => by have hq := hall qU hqUD; simp [z01] at hq
  have hs10 : czSign D z10 = 1 :=
    ite_eq_right fun hall => by have hq := hall qV hqVD; simp [z10] at hq
  have hs00 : czSign D z00 = 1 :=
    ite_eq_right fun hall => by have hq := hall qU hqUD; simp [z00] at hq
  have hprod : (∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q)) =
      (∏ q ∈ D, α q (z01 q)) * (∏ q ∈ D, α q (z10 q)) :=
    czSign_four_point_prod D α hqUV
  rw [hs00, hs11, hs01, hs10] at hdet
  have hD1 : ∀ q ∈ D, α q true ≠ 0 := fun q hq => by
    rcases Finset.mem_union.mp (hUV.symm ▸ hq) with hq | hq
    · exact hU1 q hq
    · exact hV1 q hq
  have hne0 : (∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => by
      by_cases h1 : q = qU
      · subst h1
        simpa [z00] using hqU0
      · by_cases h2 : q = qV
        · subst h2
          simpa [z00] using hqV0
        · simpa [z00, h1, h2] using hD1 q hq)
      (Finset.prod_ne_zero_iff.mpr fun q hq => hD1 q hq)
  have h2 : (2 : ℂ) * ((∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q))) = 0 := by
    linear_combination hprod - hdet
  exact hne0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))

private def splitSubEquiv {N : ℕ} (S : Finset (Fin N)) :
    (Fin N → Bool) ≃ ({q // q ∈ S} → Bool) × ({q // q ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun q => q ∈ S) (fun _ => Bool)

private def complSubEquiv {N : ℕ} (S : Finset (Fin N)) :
    {q // q ∈ Sᶜ} ≃ {q // q ∉ S} :=
  ⟨fun q => ⟨q.val, Finset.mem_compl.mp q.property⟩,
    fun q => ⟨q.val, Finset.mem_compl.mpr q.property⟩,
    fun _ => rfl, fun _ => rfl⟩

private def splitSubsetEquiv {N : ℕ} {S A : Finset (Fin N)} (hAS : A ⊆ S) :
    ({q // q ∈ S} → Bool) ≃ ({q // q ∈ A} → Bool) × ({q // q ∈ S \ A} → Bool) :=
  { toFun := fun u =>
      (fun q => u ⟨q.val, hAS q.property⟩, fun q => u ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩)
    invFun := fun p q =>
      if h : q.val ∈ A then p.1 ⟨q.val, h⟩ else p.2 ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, h⟩⟩
    left_inv := fun u => funext fun q => by by_cases h : q.val ∈ A <;> simp [h]
    right_inv := fun ⟨p1, p2⟩ => Prod.ext
      (funext fun q => by have hq : q.val ∈ A := q.property; simp [hq])
      (funext fun q => by have hq : q.val ∉ A := (Finset.mem_sdiff.mp q.property).2; simp [hq]) }

private lemma prod_split_sub {N : ℕ} {M : Type*} [CommMonoid M]
    (S : Finset (Fin N)) (f : Fin N → M) :
    (∏ q : Fin N, f q) = (∏ q : {q // q ∈ S}, f q.val) * (∏ q : {q // q ∉ S}, f q.val) := by
  rw [← Finset.prod_mul_prod_compl S f, ← Finset.prod_coe_sort S f,
    ← Finset.prod_coe_sort Sᶜ f, ← (complSubEquiv S).prod_comp]
  rfl

private def mergeSub {N : ℕ} (S : Finset (Fin N))
    (u v : Fin N → Bool) : Fin N → Bool :=
  fun q => if q ∈ S then u q else v q

private lemma mergeSub_mem {N : ℕ} {S : Finset (Fin N)} {u v : Fin N → Bool} {q : Fin N}
    (hq : q ∈ S) : mergeSub S u v q = u q := by simp [mergeSub, hq]

private lemma mergeSub_not_mem {N : ℕ} {S : Finset (Fin N)} {u v : Fin N → Bool} {q : Fin N}
    (hq : q ∉ S) : mergeSub S u v q = v q := by simp [mergeSub, hq]

private lemma prod_mergeSub {N : ℕ} {M : Type*} [CommMonoid M]
    (S : Finset (Fin N)) (f : Fin N → Bool → M) (u v : Fin N → Bool) :
    (∏ q : Fin N, f q (mergeSub S u v q)) =
      (∏ q ∈ S, f q (u q)) * (∏ q ∈ Sᶜ, f q (v q)) := by
  rw [← Finset.prod_mul_prod_compl S]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun q hq => by rw [mergeSub_mem hq])
    (Finset.prod_congr rfl fun q hq => by rw [mergeSub_not_mem (Finset.mem_compl.mp hq)])

private lemma sum_prod_bool_eq_prod_sum {N : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin N)) (f : Fin N → Bool → R) :
    ∑ u : {q // q ∈ S} → Bool, ∏ q : {q // q ∈ S}, f q.val (u q) =
      ∏ q ∈ S, (f q false + f q true) := by
  rw [← Fintype.prod_sum]
  simp_rw [Fintype.sum_bool, add_comm]
  exact Finset.prod_coe_sort S fun q => f q false + f q true

private def splitComplSubsetEquiv {N : ℕ} {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    ({q // q ∉ A} → Bool) ≃ ({q // q ∈ B \ A} → Bool) × ({q // q ∉ B} → Bool) :=
  { toFun := fun zO =>
      (fun q => zO ⟨q.val, (Finset.mem_sdiff.mp q.property).2⟩,
       fun q => zO ⟨q.val, fun ht => q.property (hAB ht)⟩)
    invFun := fun p q =>
      if h : q.val ∈ B then p.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨h, q.property⟩⟩
      else p.2 ⟨q.val, h⟩
    left_inv := fun zO => funext fun q => by by_cases h : q.val ∈ B <;> simp [h]
    right_inv := fun ⟨p1, p2⟩ => Prod.ext
      (funext fun q => by have hq : q.val ∈ B := (Finset.mem_sdiff.mp q.property).1; simp [hq])
      (funext fun q => by have hq : q.val ∉ B := q.property; simp [hq]) }

private lemma prod_norm_sq_unit' {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Bool → ℂ)
    (hunit : ∀ q : ι, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ u : ι → Bool, ‖∏ q : ι, α q (u q)‖ ^ 2 = 1 := by
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun q b => ‖α q b‖ ^ 2)]
  exact Finset.prod_eq_one fun q _ => by rw [Fintype.sum_bool, add_comm]; exact hunit q

private lemma prod_norm_sq_unit {N : ℕ} (S : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ u : {q // q ∈ S} → Bool, ‖∏ q : {q // q ∈ S}, α q.val (u q)‖ ^ 2 = 1 :=
  prod_norm_sq_unit' (fun q : {q // q ∈ S} => α q.val) fun q => hunit q.val q.property

private lemma prod_norm_sq_unit_of_sign {N : ℕ} (S : Finset (Fin N))
    (P : ({q // q ∈ S} → Bool) → Prop) [DecidablePred P] (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ w : {q // q ∈ S} → Bool,
      ‖(if P w then (-1 : ℂ) else 1) * ∏ q : {q // q ∈ S}, α q.val (w q)‖ ^ 2 = 1 := by
  have hsign : ∀ w : {q // q ∈ S} → Bool,
      ‖(if P w then (-1 : ℂ) else 1) * ∏ q : {q // q ∈ S}, α q.val (w q)‖ ^ 2 =
      ‖∏ q : {q // q ∈ S}, α q.val (w q)‖ ^ 2 := fun _ => by
    rw [norm_mul]
    split_ifs <;> simp
  simp_rw [hsign]
  exact prod_norm_sq_unit S α hunit

private lemma exists_nonzero_prod_unit {N : ℕ} (S : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∃ z : Fin N → Bool, ∏ q ∈ S, α q (z q) ≠ 0 := by
  have hq : ∀ q ∈ S, ∃ b : Bool, α q b ≠ 0 := fun q hq => by
    by_contra h; push Not at h
    have h0 := hunit q hq; simp [h false, h true] at h0
  classical
  refine ⟨fun q => if h : q ∈ S then (hq q h).choose else false,
    Finset.prod_ne_zero_iff.mpr fun q hq' => ?_⟩
  simp only [hq', ↓reduceDIte]; exact (hq q hq').choose_spec

private lemma parseval_gate1_inner {N : ℕ} (S : Finset (Fin N)) (W : Fin N → Gate 1)
    (f g : ({q // q ∈ S} → Bool) → ℂ) :
    ∑ u : {q // q ∈ S} → Bool,
        star (∑ w : {q // q ∈ S} → Bool,
          (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * f w) *
        (∑ w : {q // q ∈ S} → Bool,
          (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * g w) =
      ∑ w : {q // q ∈ S} → Bool, star (f w) * g w := by
  simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext w1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  have horth : ∀ w2 : {q // q ∈ S} → Bool,
      ∑ u : {q // q ∈ S} → Bool,
        star ((∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w1 q)) * f w1) *
        ((∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w2 q)) * g w2) =
      if w1 = w2 then star (f w1) * g w1 else 0 := fun w2 => by
    have hpull : ∀ u : {q // q ∈ S} → Bool,
        star ((∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w1 q)) * f w1) *
        ((∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w2 q)) * g w2) =
        (star (f w1) * g w2) *
          ∏ q : {q // q ∈ S},
            star (gate1Entry (W q.val) (u q) (w1 q)) * gate1Entry (W q.val) (u q) (w2 q) :=
      fun u => by
      rw [star_mul, star_prod, Finset.prod_mul_distrib]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (q : {q // q ∈ S}) (c : Bool) =>
      star (gate1Entry (W q.val) c (w1 q)) * gate1Entry (W q.val) c (w2 q))]
    simp_rw [gate1_col_inner]
    by_cases heq : w1 = w2
    · subst heq; simp
    · rw [ite_eq_right heq]
      obtain ⟨q, hq⟩ : ∃ q, w1 q ≠ w2 q := by by_contra h; push Not at h; exact heq (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq), mul_zero]
  simp_rw [horth]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma parseval_gate1_prod {N : ℕ} (S : Finset (Fin N)) (W : Fin N → Gate 1)
    (f : ({q // q ∈ S} → Bool) → ℂ) :
    ∑ u : {q // q ∈ S} → Bool,
        ‖∑ w : {q // q ∈ S} → Bool,
          (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * f w‖ ^ 2 =
      ∑ w : {q // q ∈ S} → Bool, ‖f w‖ ^ 2 := by
  have hC : (cNormSq (fun u : {q // q ∈ S} → Bool => ∑ w : {q // q ∈ S} → Bool,
      (∏ q : {q // q ∈ S}, gate1Entry (W q.val) (u q) (w q)) * f w) : ℂ) = (cNormSq f : ℂ) := by
    rw [← cInner_self, ← cInner_self]
    exact parseval_gate1_inner S W f f
  exact Complex.ofReal_injective hC

/-- Elementary `2 × 2` variational projector bound (zero matrix square-root needed). -/
private lemma variational_two_by_two_bound {p q r c s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr1 : r ^ 2 ≤ p * q) (hr2 : r ^ 2 ≤ (1 - p) * (1 - q))
    (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    |s ^ 2 * (q - p) + 2 * c * s * r| ≤ s := by
  have h4r : (q - p) ^ 2 + 4 * r ^ 2 ≤ 1 := by
    by_cases hsum : p + q ≤ 1 <;> nlinarith
  have hsq : (s * (q - p) + 2 * c * r) ^ 2 ≤ 1 := by
    have hcs_ineq : (s * (q - p) + 2 * c * r) ^ 2 ≤
        (s ^ 2 + c ^ 2) * ((q - p) ^ 2 + (2 * r) ^ 2) := by
      nlinarith [sq_nonneg (s * (2 * r) - c * (q - p))]
    nlinarith
  have habs : |s * (q - p) + 2 * c * r| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hfac : s ^ 2 * (q - p) + 2 * c * s * r = s * (s * (q - p) + 2 * c * r) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hs0]
  nlinarith

/-! ### 4. Modular middle-state factorization for depth-2 `QAC⁰` -/

private lemma fanout_middle_eq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) (y : Fin n → Bool) (b : Bool) :
    unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y b)) =
      unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))
        (ket (parityInput n a (fun i => y i ^^ b) b)) := by
  have h1 := congrArg (unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))) (hC y b)
  rw [Depth2QAC.eval, Depth2QAC.unitary, ← unitaryEquiv_mul] at h1
  have hcancel : C.l2.unitary * star (singleLayer C.w3) *
      (singleLayer C.w3 * C.l2.unitary * singleLayer C.w2 * C.l1.unitary * singleLayer C.w1) =
      singleLayer C.w2 * C.l1.unitary * singleLayer C.w1 := by
    have h3 : star (singleLayer C.w3) * singleLayer C.w3 = 1 :=
      Subtype.ext (singleLayer C.w3).property.1
    have h2 : C.l2.unitary * C.l2.unitary = 1 := C.l2.unitary_mul_self
    calc C.l2.unitary * star (singleLayer C.w3) *
          (singleLayer C.w3 * C.l2.unitary * singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        = C.l2.unitary * ((star (singleLayer C.w3) * singleLayer C.w3) *
            (C.l2.unitary * (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1))) := by
              simp only [mul_assoc]
      _ = (C.l2.unitary * C.l2.unitary) * (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1) := by
            rw [h3, one_mul, ← mul_assoc]
      _ = singleLayer C.w2 * C.l1.unitary * singleLayer C.w1 := by rw [h2, one_mul]
  rw [hcancel] at h1
  exact h1

private noncomputable def rhsAlpha {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + a)) (c : Bool) : ℂ :=
  gate1Entry (star (C.w3 q)) c (parityInput n a (fun i => y i ^^ b) b q)

private lemma rhsAlpha_unit {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + a)) :
    ‖rhsAlpha C y b q false‖ ^ 2 + ‖rhsAlpha C y b q true‖ ^ 2 = 1 :=
  gate1_unit_vec (star (C.w3 q)) _

private lemma parityInput_flip_active {n a : ℕ} (y : Fin n → Bool) (b : Bool)
    {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    parityInput n a (fun i => y i ^^ !b) (!b) q = !(parityInput n a (fun i => y i ^^ b) b q) := by
  by_cases hlt : q.val < n
  · simp only [parityInput, hlt, ↓reduceDIte]; cases y ⟨q.val, hlt⟩ <;> cases b <;> rfl
  · have heq : q.val = n := by omega
    unfold parityInput
    rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left heq, ite_eq_left heq]

private lemma rhsAlpha_orth {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    star (rhsAlpha C y b q false) * rhsAlpha C y (!b) q false +
      star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true = 0 := by
  simp only [rhsAlpha, parityInput_flip_active y b hq]
  cases parityInput n a (fun i => y i ^^ b) b q
  · exact gate1_orth_cols (star (C.w3 q))
  · have h := congrArg star (gate1_orth_cols (star (C.w3 q)))
    simp only [star_add, star_mul', star_star, star_zero] at h
    simpa [mul_comm] using h

private lemma rhsAlpha_true_sq_sum {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    ‖rhsAlpha C y b q true‖ ^ 2 + ‖rhsAlpha C y (!b) q true‖ ^ 2 = 1 := by
  simp only [rhsAlpha, parityInput_flip_active y b hq]
  cases parityInput n a (fun i => y i ^^ b) b q
  · exact gate1_true_sq_sum (star (C.w3 q))
  · rw [add_comm]; exact gate1_true_sq_sum (star (C.w3 q))

private lemma rhsAlpha_anc {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (c : Bool) (hq : n < q.val) :
    rhsAlpha C y b q c = rhsAlpha C y false q c := by
  simp [rhsAlpha, parityInput_anc n a _ _ hq]

private lemma rhsAlpha_indep_y {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) (b c : Bool)
    {q : Fin (n + 1 + a)} (hq : q ∉ targetSet n a) :
    rhsAlpha C y b q c = rhsAlpha C (fun _ => false) b q c := by
  have hnotlt : ¬ q.val < n := fun h => hq (mem_targetSet_iff.mpr h)
  simp [rhsAlpha, parityInput, hnotlt]

private lemma rhsAlpha_norm_sq_le_one {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b c : Bool) (q : Fin (n + 1 + a)) :
    ‖rhsAlpha C y b q c‖ ^ 2 ≤ 1 :=
  gate1_norm_sq_le_one (star (C.w3 q)) c _

private lemma inWire_mem_erase_ctrl {n a : ℕ} {S : Finset (Fin (n + 1 + a))} {i : Fin n}
    (hi : inWire (a := a) i ∈ S) : inWire (a := a) i ∈ S.erase (ctrlWire n a) :=
  Finset.mem_erase.mpr ⟨inWire_ne_ctrlWire i, hi⟩

private lemma rhs_middle_apply {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    (unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))
        (ket (parityInput n a (fun i => y i ^^ b) b))).ofLp z =
      (∏ D ∈ C.l2.blocks, czSign D z) * ∏ q : Fin (n + 1 + a), rhsAlpha C y b q (z q) := by
  rw [singleLayer_star, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
  simp only [QACLayer.unitary_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, singleLayer_apply, rhsAlpha]

private noncomputable def phiIn {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  let S₁ := C.l1.blockOf (ctrlWire n a)
  ∑ w : {q // q ∈ S₁} → Bool,
    (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, w q = true then (-1 : ℂ) else 1) *
      ∏ q : {q // q ∈ S₁},
        gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y b q.val)

private noncomputable def phiOut {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  let S₁ := C.l1.blockOf (ctrlWire n a)
  ∑ w : {q // q ∉ S₁} → Bool,
    (∏ B ∈ C.l1.blocks.filter (· ≠ S₁),
      if ∀ q ∈ B, (if h : q ∉ S₁ then w ⟨q, h⟩ else false) = true then (-1 : ℂ) else 1) *
      ∏ q : {q // q ∉ S₁},
        gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)

private lemma phiIn_congr {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) {z₁ z₂ : Fin (n + 1 + a) → Bool}
    (hz : ∀ q ∈ C.l1.blockOf (ctrlWire n a), z₁ q = z₂ q) :
    phiIn C y b z₁ = phiIn C y b z₂ := by
  classical
  unfold phiIn
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  rw [hz q.val q.property]

private lemma phiOut_congr {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) {z₁ z₂ : Fin (n + 1 + a) → Bool}
    (hz : ∀ q ∉ C.l1.blockOf (ctrlWire n a), z₁ q = z₂ q) :
    phiOut C y z₁ = phiOut C y z₂ := by
  classical
  unfold phiOut
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  rw [hz q.val q.property]

private lemma phiOut_congr_y {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    {y₁ y₂ : Fin n → Bool} (z : Fin (n + 1 + a) → Bool)
    (hy : ∀ i : Fin n, inWire (a := a) i ∉ C.l1.blockOf (ctrlWire n a) → y₁ i = y₂ i) :
    phiOut C y₁ z = phiOut C y₂ z := by
  classical
  unfold phiOut
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  congr 2
  by_cases hlt : q.val.val < n
  · have hqeq : q.val = inWire (a := a) ⟨q.val.val, hlt⟩ := Fin.ext rfl
    have hnot : inWire (a := a) ⟨q.val.val, hlt⟩ ∉ C.l1.blockOf (ctrlWire n a) := hqeq ▸ q.property
    simp only [parityInput, hlt, ↓reduceDIte, hy ⟨q.val.val, hlt⟩ hnot]
  · simp [parityInput, hlt]

private lemma l1_blocks_split_ctrl {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (w1 : {q // q ∈ C.l1.blockOf (ctrlWire n a)} → Bool)
    (w2 : {q // q ∉ C.l1.blockOf (ctrlWire n a)} → Bool) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let w := (splitSubEquiv S₁).symm (w1, w2)
    (∏ B ∈ C.l1.blocks, czSign B w) =
      (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, w1 q = true then (-1 : ℂ) else 1) *
      (∏ B ∈ C.l1.blocks.filter (· ≠ S₁),
        if ∀ q ∈ B, (if h : q ∉ S₁ then w2 ⟨q, h⟩ else false) = true then (-1 : ℂ) else 1) := by
  classical
  intro S₁ w
  have hw_in : ∀ q : {q // q ∈ S₁}, w q.val = w1 q := fun q => by
    simp [w, splitSubEquiv, q.property]
  have hw_out : ∀ q : {q // q ∉ S₁}, w q.val = w2 q := fun q => by
    simp [w, splitSubEquiv, q.property]
  rw [C.l1.prod_czSign_split_blockOf (ctrlWire n a)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun B hB => ?_)
  · by_cases hS1 : S₁ ∈ C.l1.blocks
    · rw [ite_eq_left hS1]
      unfold czSign
      simp only [hS1, true_and]
      exact if_congr ⟨fun h q => hw_in q ▸ h q.val q.property,
        fun h q hq => (hw_in ⟨q, hq⟩).symm ▸ h ⟨q, hq⟩⟩ rfl rfl
    · rw [ite_eq_right hS1, ite_eq_right fun h => hS1 h.1]
  · have hB' := Finset.mem_filter.mp hB
    have hdisj := (C.l1.block_eq_or_disjoint_blockOf hB'.1 (ctrlWire n a)).resolve_left hB'.2
    unfold czSign
    refine if_congr (forall₂_congr fun q hq => ?_) rfl rfl
    have hqnot : q ∉ S₁ := Finset.disjoint_left.mp hdisj hq
    rw [hw_out ⟨q, hqnot⟩, dite_eq_left hqnot]

private lemma lhs_middle_eq_phiIn_mul_phiOut {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    (unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y b))).ofLp z = phiIn C y b z * phiOut C y z := by
  classical
  let N := n + 1 + a
  let S₁ := C.l1.blockOf (ctrlWire n a)
  rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
  have hmid : ∀ w : Fin N → Bool,
      (unitaryEquiv C.l1.unitary (unitaryEquiv (singleLayer C.w1)
        (ket (parityInput n a y b)))).ofLp w =
      (∏ B ∈ C.l1.blocks, czSign B w) *
        ∏ q : Fin N, gate1Entry (C.w1 q) (w q) (parityInput n a y b q) := fun w => by
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    simp only [QACLayer.unitary_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
      unitaryEquiv_ket_apply, singleLayer_apply]
    rfl
  simp_rw [hmid, singleLayer_apply]
  rw [← (splitSubEquiv S₁).symm.sum_comp, Fintype.sum_prod_type]
  unfold phiIn phiOut
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  let w := (splitSubEquiv S₁).symm (w1, w2)
  have hw_in : ∀ q : {q // q ∈ S₁}, w q.val = w1 q := fun q => by
    simp [w, splitSubEquiv, q.property]
  have hw_out : ∀ q : {q // q ∉ S₁}, w q.val = w2 q := fun q => by
    simp [w, splitSubEquiv, q.property]
  have hW2 := prod_split_sub S₁ (fun q => gate1Entry (C.w2 q) (z q) (w q))
  have hW1 := prod_split_sub S₁ (fun q => gate1Entry (C.w1 q) (w q) (parityInput n a y b q))
  have hIn : (∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (z q.val) (w q.val)) *
      (∏ q : {q // q ∈ S₁}, gate1Entry (C.w1 q.val) (w q.val) (parityInput n a y b q.val)) =
      ∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (z q.val) (w1 q) *
        gate1Entry (C.w1 q.val) (w1 q) (parityInput n a y b q.val) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by rw [hw_in q]
  have hOut : (∏ q : {q // q ∉ S₁}, gate1Entry (C.w2 q.val) (z q.val) (w q.val)) *
      (∏ q : {q // q ∉ S₁}, gate1Entry (C.w1 q.val) (w q.val) (parityInput n a y b q.val)) =
      ∏ q : {q // q ∉ S₁}, gate1Entry (C.w2 q.val) (z q.val) (w2 q) *
        gate1Entry (C.w1 q.val) (w2 q) (parityInput n a y false q.val) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hne : q.val ≠ ctrlWire n a := fun h => q.property (h ▸ C.l1.mem_blockOf (ctrlWire n a))
    rw [hw_out q, parityInput_ne_ctrl y b hne]
  change (∏ q : Fin N, gate1Entry (C.w2 q) (z q) (w q)) *
      ((∏ B ∈ C.l1.blocks, czSign B w) *
        ∏ q : Fin N, gate1Entry (C.w1 q) (w q) (parityInput n a y b q)) = _
  rw [hW2, hW1, l1_blocks_split_ctrl C w1 w2]
  have hreord : ∀ a1 a2 b1 b2 s1 s2 : ℂ,
      (a1 * a2) * (s1 * s2 * (b1 * b2)) = (s1 * (a1 * b1)) * (s2 * (a2 * b2)) :=
    fun _ _ _ _ _ _ => by ring
  rw [hreord, hIn, hOut]

private lemma phiIn_mul_phiOut_eq_rhs {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    phiIn C y b z * phiOut C y z =
      (∏ B ∈ C.l2.blocks, czSign B z) * ∏ q : Fin (n + 1 + a), rhsAlpha C y b q (z q) := by
  rw [← lhs_middle_eq_phiIn_mul_phiOut, fanout_middle_eq C hC y b, rhs_middle_apply]

private lemma phiIn_norm_sq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) :
    ∑ u : {q // q ∈ C.l1.blockOf (ctrlWire n a)} → Bool,
      ‖phiIn C y b (fun q =>
        if h : q ∈ C.l1.blockOf (ctrlWire n a) then u ⟨q, h⟩ else false)‖ ^ 2 = 1 := by
  let S₁ := C.l1.blockOf (ctrlWire n a)
  have heqIn : ∀ u : {q // q ∈ S₁} → Bool,
      phiIn C y b (fun q => if h : q ∈ S₁ then u ⟨q, h⟩ else false) =
      ∑ w : {q // q ∈ S₁} → Bool,
        (∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (u q) (w q)) *
          ((if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, w q = true then (-1 : ℂ) else 1) *
            ∏ q : {q // q ∈ S₁},
              gate1Entry (C.w1 q.val) (w q) (parityInput n a y b q.val)) := fun u => by
    unfold phiIn
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ q : {q // q ∈ S₁},
        gate1Entry (C.w2 q.val) (if h : q.val ∈ S₁ then u ⟨q.val, h⟩ else false) (w q)) =
        ∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (u q) (w q) :=
      Finset.prod_congr rfl fun q _ => by simp [q.property]
    rw [h1]
    ring
  change ∑ u : {q // q ∈ S₁} → Bool,
    ‖phiIn C y b (fun q => if h : q ∈ S₁ then u ⟨q, h⟩ else false)‖ ^ 2 = 1
  simp_rw [heqIn, parseval_gate1_prod]
  exact prod_norm_sq_unit_of_sign S₁
    (fun w => S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, w q = true)
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y b q))
    fun q _ => gate1_unit_vec (C.w1 q) _

private lemma phiOut_norm_sq {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    ∑ v : {q // q ∉ C.l1.blockOf (ctrlWire n a)} → Bool,
      ‖phiOut C y (fun q =>
        if h : q ∉ C.l1.blockOf (ctrlWire n a) then v ⟨q, h⟩ else false)‖ ^ 2 = 1 := by
  let S₁ := C.l1.blockOf (ctrlWire n a)
  have hunit_tot : ∑ z : Fin (n + 1 + a) → Bool,
      ‖(unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y false))).ofLp z‖ ^ 2 = 1 := by
    have h1 : ‖unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y false))‖ ^ 2 = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_ket, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at h1
  rw [← (splitSubEquiv S₁).symm.sum_comp, Fintype.sum_prod_type] at hunit_tot
  have hrew : ∀ (u : {q // q ∈ S₁} → Bool) (v : {q // q ∉ S₁} → Bool),
      ‖(unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y false))).ofLp ((splitSubEquiv S₁).symm (u, v))‖ ^ 2 =
      ‖phiIn C y false (fun q => if h : q ∈ S₁ then u ⟨q, h⟩ else false)‖ ^ 2 *
        ‖phiOut C y (fun q => if h : q ∉ S₁ then v ⟨q, h⟩ else false)‖ ^ 2 := fun u v => by
    rw [lhs_middle_eq_phiIn_mul_phiOut, norm_mul, mul_pow,
      phiIn_congr C y false (z₂ := fun q => if h : q ∈ S₁ then u ⟨q, h⟩ else false)
        (fun q hq => by have hq' : q ∈ S₁ := hq; simp [splitSubEquiv, hq']),
      phiOut_congr C y (z₂ := fun q => if h : q ∉ S₁ then v ⟨q, h⟩ else false)
        (fun q hq => by have hq' : q ∉ S₁ := hq; simp [splitSubEquiv, hq'])]
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul] at hunit_tot
  rw [phiIn_norm_sq C y false, one_mul] at hunit_tot
  exact hunit_tot

private lemma phiIn_exists_ne_zero {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) : ∃ z, phiIn C y b z ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne_zero_of_cNormSq_eq_one (phiIn_norm_sq C y b)
  exact ⟨_, hu⟩

private lemma phiOut_exists_ne_zero {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) : ∃ z, phiOut C y z ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_cNormSq_eq_one (phiOut_norm_sq C y)
  exact ⟨_, hv⟩

/-! ### 5. Step 2 of PFGT: Modular block-intersection lemmas for `T₀ = T \ S₁` -/

private noncomputable def rhsBlock {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (D : Finset (Fin (n + 1 + a))) (y : Fin n → Bool) (b : Bool)
    (z : Fin (n + 1 + a) → Bool) : ℂ :=
  open Classical in
  (if D ∈ C.l2.blocks then czSign D z else 1) * ∏ q ∈ D, rhsAlpha C y b q (z q)

private lemma l2_blocks_split {N : ℕ} (L : QACLayer N) (q₀ : Fin N) (z zext : Fin N → Bool) :
    let D := L.blockOf q₀
    (∏ B ∈ L.blocks, czSign B (mergeSub D z zext)) =
      (if D ∈ L.blocks then czSign D z else 1) *
        ∏ B ∈ L.blocks.filter (· ≠ D), czSign B zext := by
  classical
  intro D
  rw [L.prod_czSign_split_blockOf q₀]
  refine congrArg₂ (· * ·) (if_congr Iff.rfl (czSign_congr fun q hq => mergeSub_mem hq) rfl)
    (Finset.prod_congr rfl fun B hB => czSign_congr fun q hq => ?_)
  have hB' := Finset.mem_filter.mp hB
  exact mergeSub_not_mem (Finset.disjoint_left.mp
    ((L.block_eq_or_disjoint_blockOf hB'.1 q₀).resolve_left hB'.2) hq)

private lemma rhsBlock_factor_UV {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a)) (y : Fin n → Bool) (b : Bool) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let D := C.l2.blockOf q₀
    ∃ (g h : (Fin (n + 1 + a) → Bool) → ℂ),
      (∀ z₁ z₂, (∀ q ∈ D ∩ S₁, z₁ q = z₂ q) → g z₁ = g z₂) ∧
      (∀ z₁ z₂, (∀ q ∈ D \ S₁, z₁ q = z₂ q) → h z₁ = h z₂) ∧
      (∀ z, rhsBlock C D y b z = g z * h z) := by
  classical
  intro S₁ D
  obtain ⟨zext, hzext⟩ := exists_nonzero_prod_unit Dᶜ (rhsAlpha C y b)
    fun q _ => rhsAlpha_unit C y b q
  let K : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zext) *
    ∏ q ∈ Dᶜ, rhsAlpha C y b q (zext q)
  have hK_ne : K ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun B _ => by unfold czSign; split_ifs <;> norm_num) hzext
  refine ⟨fun z => K⁻¹ * phiIn C y b (mergeSub D z zext),
    fun z => phiOut C y (mergeSub D z zext), ?_, ?_, ?_⟩
  · intro z₁ z₂ hz
    exact congrArg (K⁻¹ * ·) (phiIn_congr C y b fun q hq => by
      by_cases hqD : q ∈ D <;> simp [mergeSub, hqD, fun h => hz q (Finset.mem_inter.mpr ⟨h, hq⟩)])
  · intro z₁ z₂ hz
    exact phiOut_congr C y fun q hq => by
      by_cases hqD : q ∈ D <;> simp [mergeSub, hqD, fun h => hz q (Finset.mem_sdiff.mpr ⟨h, hq⟩)]
  · intro z
    have hm := phiIn_mul_phiOut_eq_rhs C hC y b (mergeSub D z zext)
    rw [l2_blocks_split C.l2 q₀ z zext, prod_mergeSub] at hm
    have hkey : rhsBlock C D y b z * K =
        phiIn C y b (mergeSub D z zext) * phiOut C y (mergeSub D z zext) := by
      unfold rhsBlock
      simp only [K]
      linear_combination -hm
    dsimp only
    rw [mul_assoc, ← hkey]
    field_simp [hK_ne]

private lemma rhsBlock_mid_split {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (zb v : Fin (n + 1 + a) → Bool) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let D := C.l2.blockOf q₀
    phiIn C y b zb * phiOut C y (mergeSub (D \ S₁) v zb) =
      rhsBlock C D y b (mergeSub (D ∩ S₁) zb v) *
        ((∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb) *
          ∏ q ∈ Dᶜ, rhsAlpha C y b q (zb q)) := by
  classical
  intro S₁ D
  have hmerge_eq : mergeSub (D \ S₁) v zb = mergeSub D (mergeSub (D ∩ S₁) zb v) zb := by
    funext q
    by_cases hqD : q ∈ D <;> by_cases hqS : q ∈ S₁ <;> simp [mergeSub, hqD, hqS]
  have hm := phiIn_mul_phiOut_eq_rhs C hC y b (mergeSub (D \ S₁) v zb)
  rw [phiIn_congr C y b (z₂ := zb) fun q hq =>
    mergeSub_not_mem (fun hv => (Finset.mem_sdiff.mp hv).2 hq)] at hm
  rw [hm, hmerge_eq, l2_blocks_split C.l2 q₀ (mergeSub (D ∩ S₁) zb v) zb, prod_mergeSub]
  unfold rhsBlock
  ring

private lemma rhsBlock_slice_prop {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    {y₁ y₂ : Fin n → Bool} (b₁ b₂ : Bool)
    (hy : ∀ i : Fin n, inWire (a := a) i ∉ C.l1.blockOf (ctrlWire n a) → y₁ i = y₂ i) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let D := C.l2.blockOf q₀
    let U := D ∩ S₁
    ∃ (u₁ u₂ : Fin (n + 1 + a) → Bool) (c : ℂ), c ≠ 0 ∧
      (∃ v : Fin (n + 1 + a) → Bool, rhsBlock C D y₁ b₁ (mergeSub U u₁ v) ≠ 0) ∧
      (∀ v : Fin (n + 1 + a) → Bool,
        rhsBlock C D y₁ b₁ (mergeSub U u₁ v) = c * rhsBlock C D y₂ b₂ (mergeSub U u₂ v)) := by
  classical
  intro S₁ D U
  let V := D \ S₁
  obtain ⟨zIn1, hzIn1⟩ := phiIn_exists_ne_zero C y₁ b₁
  obtain ⟨zIn2, hzIn2⟩ := phiIn_exists_ne_zero C y₂ b₂
  obtain ⟨zOut, hzOut⟩ := phiOut_exists_ne_zero C y₁
  let zb1 := mergeSub S₁ zIn1 zOut
  let zb2 := mergeSub S₁ zIn2 zOut
  have hφ1 : phiIn C y₁ b₁ zb1 ≠ 0 :=
    (phiIn_congr C y₁ b₁ (z₁ := zb1) (z₂ := zIn1) fun _ hq => mergeSub_mem hq).symm ▸ hzIn1
  have hφ2 : phiIn C y₂ b₂ zb2 ≠ 0 :=
    (phiIn_congr C y₂ b₂ (z₁ := zb2) (z₂ := zIn2) fun _ hq => mergeSub_mem hq).symm ▸ hzIn2
  have hφO1 : phiOut C y₁ zb1 ≠ 0 :=
    (phiOut_congr C y₁ (z₁ := zb1) (z₂ := zOut) fun _ hq => mergeSub_not_mem hq).symm ▸ hzOut
  have hφO_eq : ∀ v, phiOut C y₁ (mergeSub V v zb1) = phiOut C y₂ (mergeSub V v zb2) := fun v => by
    rw [phiOut_congr_y C _ hy]
    refine phiOut_congr C y₂ fun q hq => ?_
    have hqS : q ∉ S₁ := hq
    by_cases hqV : q ∈ V <;> simp [mergeSub, hqV, zb1, zb2, hqS]
  have hV_id : ∀ zI, mergeSub V zOut (mergeSub S₁ zI zOut) = mergeSub S₁ zI zOut := fun zI => by
    funext q
    by_cases hqV : q ∈ V
    · simp [mergeSub, hqV, (Finset.mem_sdiff.mp hqV).2]
    · simp [mergeSub, hqV]
  let K1 : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb1) *
    ∏ q ∈ Dᶜ, rhsAlpha C y₁ b₁ q (zb1 q)
  let K2 : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb2) *
    ∏ q ∈ Dᶜ, rhsAlpha C y₂ b₂ q (zb2 q)
  have hnz1 : rhsBlock C D y₁ b₁ (mergeSub U zb1 zOut) * K1 ≠ 0 := by
    rw [← rhsBlock_mid_split C hC q₀ y₁ b₁ zb1 zOut, hV_id zIn1]
    exact mul_ne_zero hφ1 hφO1
  have hnz2 : rhsBlock C D y₂ b₂ (mergeSub U zb2 zOut) * K2 ≠ 0 := by
    rw [← rhsBlock_mid_split C hC q₀ y₂ b₂ zb2 zOut, hV_id zIn2]
    have hφO2 : phiOut C y₂ zb2 ≠ 0 := by
      have h := hφO_eq zOut
      rw [hV_id zIn1, hV_id zIn2] at h
      rwa [← h]
    exact mul_ne_zero hφ2 hφO2
  let c : ℂ := (phiIn C y₁ b₁ zb1 * K2) * (phiIn C y₂ b₂ zb2 * K1)⁻¹
  have hden : phiIn C y₂ b₂ zb2 * K1 ≠ 0 := mul_ne_zero hφ2 (right_ne_zero_of_mul hnz1)
  refine ⟨zb1, zb2, c,
    mul_ne_zero (mul_ne_zero hφ1 (right_ne_zero_of_mul hnz2)) (inv_ne_zero hden),
    ⟨zOut, left_ne_zero_of_mul hnz1⟩, fun v => ?_⟩
  have hm1 := rhsBlock_mid_split C hC q₀ y₁ b₁ zb1 v
  have hm2 := rhsBlock_mid_split C hC q₀ y₂ b₂ zb2 v
  have hO := hφO_eq v
  have hrel : rhsBlock C D y₁ b₁ (mergeSub U zb1 v) * (phiIn C y₂ b₂ zb2 * K1) =
      rhsBlock C D y₂ b₂ (mergeSub U zb2 v) * (phiIn C y₁ b₁ zb1 * K2) := by
    linear_combination -phiIn C y₂ b₂ zb2 * hm1 + phiIn C y₁ b₁ zb1 * hm2 +
      phiIn C y₁ b₁ zb1 * phiIn C y₂ b₂ zb2 * hO
  dsimp only [c]
  rw [← mul_inv_cancel_right₀ hden (rhsBlock C D y₁ b₁ (mergeSub U zb1 v)), hrel]
  ring

private lemma rhsBlock_eval_V {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (D S₁ : Finset (Fin (n + 1 + a))) (y : Fin n → Bool) (b : Bool)
    (u v : Fin (n + 1 + a) → Bool) :
    rhsBlock C D y b (mergeSub (D ∩ S₁) u v) =
      (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (u q)) *
      ((if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u q = true then czSign (D \ S₁) v else 1) *
        ∏ q ∈ D \ S₁, rhsAlpha C y b q (v q)) := by
  classical
  have hUV : (D ∩ S₁) ∪ (D \ S₁) = D := by ext q; by_cases h : q ∈ S₁ <;> simp
  have hdisj : Disjoint (D ∩ S₁) (D \ S₁) :=
    Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hprod_split : (∏ q ∈ D, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) =
      (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (u q)) * (∏ q ∈ D \ S₁, rhsAlpha C y b q (v q)) := by
    calc (∏ q ∈ D, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q))
        = (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) *
            (∏ q ∈ D \ S₁, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) := by
          rw [← Finset.prod_union hdisj, hUV]
      _ = _ := congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun q hq => by rw [mergeSub_mem hq])
            (Finset.prod_congr rfl fun q hq => by
              rw [mergeSub_not_mem (Finset.disjoint_right.mp hdisj hq)])
  unfold rhsBlock
  rw [hprod_split]
  have hs : (if D ∈ C.l2.blocks then czSign D (mergeSub (D ∩ S₁) u v) else 1) =
      if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u q = true then czSign (D \ S₁) v else 1 := by
    by_cases hDin : D ∈ C.l2.blocks
    · by_cases hUt : ∀ q ∈ D ∩ S₁, u q = true
      · rw [ite_eq_left hDin, ite_eq_left ⟨hDin, hUt⟩]
        refine if_congr ⟨fun h q hqV => ?_, fun h q hq => ?_⟩ rfl rfl
        · simpa [mergeSub, Finset.disjoint_right.mp hdisj hqV] using
            h q (hUV ▸ Finset.mem_union_right _ hqV)
        · rcases Finset.mem_union.mp (hUV.symm ▸ hq) with hqU | hqV
          · simp [mergeSub, hqU, hUt q hqU]
          · simp [mergeSub, Finset.disjoint_right.mp hdisj hqV, h q hqV]
      · rw [ite_eq_left hDin, ite_eq_right (fun h => hUt h.2)]
        exact ite_eq_right fun hall => hUt fun q hqU => by
          simpa [mergeSub, hqU] using hall q (hUV ▸ Finset.mem_union_left _ hqU)
    · rw [ite_eq_right hDin, ite_eq_right (fun h => hDin h.1)]
  rw [hs]; ring

private lemma orth_prod_V {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    {V : Finset (Fin (n + 1 + a))} {j : Fin n} (hjV : inWire (a := a) j ∈ V)
    (y : Fin n → Bool) (b : Bool) :
    ∑ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q)) = 0 := by
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod_bool_eq_prod_sum V (fun q c => star (rhsAlpha C y b q c) * rhsAlpha C y (!b) q c)]
  exact Finset.prod_eq_zero hjV (rhsAlpha_orth C y b (Nat.le_of_lt j.isLt))

private lemma prod_sub_eq_extend {N : ℕ} (V : Finset (Fin N)) (f : Fin N → Bool → ℂ)
    (v : {q // q ∈ V} → Bool) :
    (∏ q : {q // q ∈ V}, f q.val (v q)) =
      ∏ q ∈ V, f q (if h : q ∈ V then v ⟨q, h⟩ else false) := by
  rw [← Finset.prod_coe_sort V]
  exact Finset.prod_congr rfl fun q _ => by simp [q.property]

private lemma prod_rhsAlpha_inner_self {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (V : Finset (Fin (n + 1 + a))) (y : Fin n → Bool) (b : Bool) :
    (1 : ℂ) = ∑ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) := by
  change (1 : ℂ) = cInner (fun v : {q // q ∈ V} → Bool => ∏ q, rhsAlpha C y b q.val (v q)) _
  rw [cInner_self, cNormSq, prod_norm_sq_unit V (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q,
    Complex.ofReal_one]

private lemma not_prop_prod_V {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    {V : Finset (Fin (n + 1 + a))} {j : Fin n} (hjV : inWire (a := a) j ∈ V)
    (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * ∏ q ∈ V, rhsAlpha C y (!b) q (v q)) : False := by
  have hL := prod_rhsAlpha_inner_self C V y b
  have hrew : ∀ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
      c * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) := fun v => by
    have hv := hprop (fun q => if h : q ∈ V then v ⟨q, h⟩ else false)
    rw [← prod_sub_eq_extend V (rhsAlpha C y b) v,
      ← prod_sub_eq_extend V (rhsAlpha C y (!b)) v] at hv
    conv_lhs => arg 2; rw [hv]
    ring
  simp_rw [hrew, ← Finset.mul_sum, orth_prod_V C hjV y b, mul_zero] at hL
  exact one_ne_zero hL

private lemma flip_V_inner_eq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    {V : Finset (Fin (n + 1 + a))} {j : Fin n} (hjV : inWire (a := a) j ∈ V)
    (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * (czSign V v * ∏ q ∈ V, rhsAlpha C y (!b) q (v q))) :
    (1 : ℂ) =
      c * (-2 * ∏ q ∈ V, (star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true)) := by
  rw [prod_rhsAlpha_inner_self C V y b]
  have hrew : ∀ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
      c * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) +
      c * (if ∀ q : {q // q ∈ V}, v q = true then
        (-2 : ℂ) * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
          (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) else 0) := fun v => by
    let vv : Fin (n + 1 + a) → Bool := fun q => if h : q ∈ V then v ⟨q, h⟩ else false
    have hcs : czSign V vv = 1 + if ∀ q : {q // q ∈ V}, v q = true then (-2 : ℂ) else 0 := by
      rw [czSign_eq_one_add_neg_two]
      congr 1
      exact if_congr ⟨fun h q => by simpa [vv, q.property] using h q.val q.property,
        fun h q hq => by simp [vv, hq, h ⟨q, hq⟩]⟩ rfl rfl
    have hv_eq : (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
        c * ((1 + if ∀ q : {q // q ∈ V}, v q = true then (-2 : ℂ) else 0) *
          ∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q)) := by
      rw [prod_sub_eq_extend V (rhsAlpha C y b) v, hprop vv, hcs,
        ← prod_sub_eq_extend V (rhsAlpha C y (!b)) v]
    conv_lhs => arg 2; rw [hv_eq]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, orth_prod_V C hjV y b, mul_zero,
    zero_add, sum_ite_all_true]
  congr 1
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_coe_sort V fun q =>
    star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true)

private lemma flip_V_inner {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    {V : Finset (Fin (n + 1 + a))} {j : Fin n} (hjV : inWire (a := a) j ∈ V)
    (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * (czSign V v * ∏ q ∈ V, rhsAlpha C y (!b) q (v q))) :
    ‖c‖ = 1 ∧ (∀ j' : Fin n, inWire (a := a) j' ∈ V → j' = j) ∧
      ‖rhsAlpha C y b (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ ∧
      ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
  have hnorm : (1 : ℝ) = ‖c‖ ^ 2 * 1 := by
    conv_lhs => rw [← prod_norm_sq_unit V (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q]
    conv_rhs => rw [← prod_norm_sq_unit V (rhsAlpha C y (!b)) fun q _ => rhsAlpha_unit C y (!b) q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    let vv : Fin (n + 1 + a) → Bool := fun q => if h : q ∈ V then v ⟨q, h⟩ else false
    rw [prod_sub_eq_extend V (rhsAlpha C y b) v, hprop vv, norm_mul, norm_mul, mul_pow, mul_pow,
      ← prod_sub_eq_extend V (rhsAlpha C y (!b)) v]
    have hsn : ‖czSign V vv‖ ^ 2 = 1 := by unfold czSign; split_ifs <;> simp
    rw [hsn, one_mul]
  have hc1 : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have habs : (1 : ℝ) = 2 * ∏ q ∈ V, (‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖) := by
    have h := congrArg (fun z : ℂ => ‖z‖) (flip_V_inner_eq C hjV y b c hprop)
    simpa [hc1, norm_prod] using h
  have hle1 : ∀ q ∈ V, ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖ ≤ 1 := fun q _ => by
    have h1 : ‖rhsAlpha C y b q true‖ ≤ 1 := by
      nlinarith [rhsAlpha_norm_sq_le_one C y b true q, norm_nonneg (rhsAlpha C y b q true)]
    have h2 : ‖rhsAlpha C y (!b) q true‖ ≤ 1 := by
      nlinarith [rhsAlpha_norm_sq_le_one C y (!b) true q, norm_nonneg (rhsAlpha C y (!b) q true)]
    nlinarith [norm_nonneg (rhsAlpha C y b q true), norm_nonneg (rhsAlpha C y (!b) q true)]
  have hle_half : ∀ q ∈ V, q.val ≤ n →
      ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖ ≤ (2 : ℝ)⁻¹ := fun q _ hqn => by
    nlinarith [rhsAlpha_true_sq_sum C y b hqn,
      sq_nonneg (‖rhsAlpha C y b q true‖ - ‖rhsAlpha C y (!b) q true‖)]
  have hj_half : ‖rhsAlpha C y b (inWire (a := a) j) true‖ *
      ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ = (2 : ℝ)⁻¹ := by
    have hprod_le : (∏ q ∈ V.erase (inWire (a := a) j),
        ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun q hq => hle1 q (Finset.mem_of_mem_erase hq)
    rw [← Finset.mul_prod_erase V _ hjV] at habs
    have hle := hle_half (inWire (a := a) j) hjV (Nat.le_of_lt j.isLt)
    nlinarith [mul_nonneg (norm_nonneg (rhsAlpha C y b (inWire (a := a) j) true))
      (norm_nonneg (rhsAlpha C y (!b) (inWire (a := a) j) true))]
  have hj_sq : ‖rhsAlpha C y b (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ ∧
      ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
    have hsum := rhsAlpha_true_sq_sum C y b (q := inWire (a := a) j) (Nat.le_of_lt j.isLt)
    have hsqeq : (‖rhsAlpha C y b (inWire (a := a) j) true‖ -
        ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖) ^ 2 = 0 := by nlinarith
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp hsqeq)
    constructor <;> nlinarith
  refine ⟨hc1, fun j' hj'V => ?_, hj_sq.1, hj_sq.2⟩
  by_contra hne
  have hj'er : inWire (a := a) j' ∈ V.erase (inWire (a := a) j) :=
    Finset.mem_erase.mpr ⟨fun h => hne (inWire_injective h), hj'V⟩
  have hrest : (∏ q ∈ (V.erase (inWire (a := a) j)).erase (inWire (a := a) j'),
      ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun q hq => hle1 q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
  have hle' := hle_half (inWire (a := a) j') hj'V (Nat.le_of_lt j'.isLt)
  rw [← Finset.mul_prod_erase V _ hjV, ← Finset.mul_prod_erase (V.erase _) _ hj'er, hj_half] at habs
  nlinarith [mul_nonneg (norm_nonneg (rhsAlpha C y b (inWire (a := a) j') true))
    (norm_nonneg (rhsAlpha C y (!b) (inWire (a := a) j') true))]

private lemma rhsBlock_slice_ne_zero {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (D S₁ : Finset (Fin (n + 1 + a))) {y₁ y₂ : Fin n → Bool} {b₁ b₂ : Bool}
    {u₁ u₂ v₀ : Fin (n + 1 + a) → Bool} {c : ℂ}
    (hv₀ : rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v₀) ≠ 0)
    (hrel : rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v₀) =
      c * rhsBlock C D y₂ b₂ (mergeSub (D ∩ S₁) u₂ v₀)) :
    (∏ q ∈ D ∩ S₁, rhsAlpha C y₁ b₁ q (u₁ q)) ≠ 0 ∧
      (∏ q ∈ D ∩ S₁, rhsAlpha C y₂ b₂ q (u₂ q)) ≠ 0 := by
  rw [rhsBlock_eval_V] at hv₀
  rw [rhsBlock_eval_V, rhsBlock_eval_V] at hrel
  refine ⟨left_ne_zero_of_mul hv₀, fun h0 => ?_⟩
  rw [h0, zero_mul, mul_zero] at hrel
  exact hv₀ hrel

private lemma outsideControl_dichotomy {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {j : Fin n} (y : Fin n → Bool) (b' : Bool)
    (hDin : C.l2.blockOf (inWire (a := a) j) ∈ C.l2.blocks) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let D := C.l2.blockOf (inWire (a := a) j)
    (∃ q ∈ D ∩ S₁, rhsAlpha C y b' q true = 0) ∨
      (∃ q ∈ D \ S₁, rhsAlpha C y b' q true = 0) ∨
      (∀ q ∈ D ∩ S₁, rhsAlpha C y b' q false = 0) ∨
      (∀ q ∈ D \ S₁, rhsAlpha C y b' q false = 0) := by
  classical
  intro S₁ D
  have hUV : (D ∩ S₁) ∪ (D \ S₁) = D := by ext q; by_cases h : q ∈ S₁ <;> simp
  have hdisj : Disjoint (D ∩ S₁) (D \ S₁) :=
    Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  obtain ⟨g, h, hg, hh, hfac⟩ := rhsBlock_factor_UV C hC (inWire (a := a) j) y b'
  exact czSign_factor_dichotomy hUV hdisj (rhsAlpha C y b') g h hg hh fun z => by
    have hf := hfac z
    unfold rhsBlock at hf
    rwa [ite_eq_left hDin] at hf

private lemma outsideControl_branch {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ C.l1.blockOf (ctrlWire n a)) (y : Fin n → Bool)
    (hDin : C.l2.blockOf (inWire (a := a) j) ∈ C.l2.blocks)
    (b_on : Bool) (u_on u_off : Fin (n + 1 + a) → Bool) (c' : ℂ)
    (hu_on : ∀ q ∈ C.l2.blockOf (inWire (a := a) j) ∩ C.l1.blockOf (ctrlWire n a), u_on q = true)
    (hu_off : ¬∀ q ∈ C.l2.blockOf (inWire (a := a) j) ∩ C.l1.blockOf (ctrlWire n a),
      u_off q = true)
    (hUon_ne : (∏ q ∈ C.l2.blockOf (inWire (a := a) j) ∩ C.l1.blockOf (ctrlWire n a),
      rhsAlpha C y b_on q (u_on q)) ≠ 0)
    (hUoff_ne : (∏ q ∈ C.l2.blockOf (inWire (a := a) j) ∩ C.l1.blockOf (ctrlWire n a),
      rhsAlpha C y (!b_on) q (u_off q)) ≠ 0)
    (hVprop : ∀ v,
      (∏ q ∈ C.l2.blockOf (inWire (a := a) j) \ C.l1.blockOf (ctrlWire n a),
        rhsAlpha C y (!b_on) q (v q)) =
      c' * (czSign (C.l2.blockOf (inWire (a := a) j) \ C.l1.blockOf (ctrlWire n a)) v *
        ∏ q ∈ C.l2.blockOf (inWire (a := a) j) \ C.l1.blockOf (ctrlWire n a),
          rhsAlpha C y b_on q (v q))) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let D := C.l2.blockOf (inWire (a := a) j)
    (∀ j' : Fin n, inWire (a := a) j' ∈ D \ S₁ → j' = j) ∧
      (∀ q ∈ D ∩ S₁, rhsAlpha C y b_on q false = 0) ∧
      (∃ q ∈ D ∩ S₁, rhsAlpha C y (!b_on) q true = 0) ∧ ‖c'‖ = 1 := by
  classical
  intro S₁ D
  let U := D ∩ S₁
  let V := D \ S₁
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨C.l2.mem_blockOf (inWire (a := a) j), hjS1⟩
  have ⟨hc'1, hj'uniq, hj_off_half, hj_on_half⟩ := flip_V_inner C hjV y (!b_on) c' (by
    simpa using hVprop)
  have hjV_nz : ∀ b' : Bool, rhsAlpha C y b' (inWire (a := a) j) true ≠ 0 ∧
      rhsAlpha C y b' (inWire (a := a) j) false ≠ 0 := fun b' => by
    have hsq : ‖rhsAlpha C y b' (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
      cases b_on <;> cases b' <;> simp_all
    have hunitj := rhsAlpha_unit C y b' (inWire (a := a) j)
    exact ⟨fun h0 => by simp [h0] at hsq, fun h0 => by simp [h0, hsq] at hunitj⟩
  have hU_all_true : ∀ q ∈ U, rhsAlpha C y b_on q true ≠ 0 := fun q hq =>
    hu_on q hq ▸ (Finset.prod_ne_zero_iff.mp hUon_ne) q hq
  have hV_all_true_on : ∀ q ∈ V, rhsAlpha C y b_on q true ≠ 0 := fun q hq h0 =>
    not_prop_prod_V C hjV y (!b_on) c' fun v => by
      have hcz_id : czSign V v * ∏ r ∈ V, rhsAlpha C y b_on r (v r) =
          ∏ r ∈ V, rhsAlpha C y b_on r (v r) := by
        unfold czSign
        split_ifs with hall
        · rw [Finset.prod_eq_zero hq (by rw [hall q hq]; exact h0), mul_zero]
        · rw [one_mul]
      have hv : ∏ q ∈ V, rhsAlpha C y (!b_on) q (v q) =
          c' * (czSign V v * ∏ q ∈ V, rhsAlpha C y b_on q (v q)) := hVprop v
      simpa [hcz_id] using hv
  have hU_on_zero : ∀ q ∈ U, rhsAlpha C y b_on q false = 0 := by
    rcases outsideControl_dichotomy C hC y b_on hDin with ⟨q, hq, h0⟩ | ⟨q, hq, h0⟩ | hU0 | hV0
    · exact absurd h0 (hU_all_true q hq)
    · exact absurd h0 (hV_all_true_on q hq)
    · exact hU0
    · exact absurd (hV0 (inWire (a := a) j) hjV) (hjV_nz b_on).2
  have hU_off_zero : ∃ q ∈ U, rhsAlpha C y (!b_on) q true = 0 := by
    rcases outsideControl_dichotomy C hC y (!b_on) hDin with hU1 | ⟨q, hq, h0⟩ | hU0 | hV0
    · exact hU1
    · exfalso
      have hv_true := hVprop (fun _ => true)
      rw [Finset.prod_eq_zero hq h0] at hv_true
      exact (mul_ne_zero (fun hc0 => by simp [hc0] at hc'1)
        (mul_ne_zero (by simp [czSign])
          (Finset.prod_ne_zero_iff.mpr hV_all_true_on))) hv_true.symm
    · exfalso
      push Not at hu_off
      obtain ⟨q, hq, hqf⟩ := hu_off
      have hqf' : u_off q = false := by cases h : u_off q <;> simp_all
      exact (Finset.prod_ne_zero_iff.mp hUoff_ne) q hq (hqf'.symm ▸ hU0 q hq)
    · exact absurd (hV0 (inWire (a := a) j) hjV) (hjV_nz (!b_on)).2
  exact ⟨hj'uniq, hU_on_zero, hU_off_zero, hc'1⟩

private lemma outsideControl_V_prop_of_rel {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (D S₁ : Finset (Fin (n + 1 + a))) (y : Fin n → Bool) (b_off b_on : Bool)
    (u_off u_on : Fin (n + 1 + a) → Bool) (c : ℂ)
    (hUoff_ne : (∏ q ∈ D ∩ S₁, rhsAlpha C y b_off q (u_off q)) ≠ 0)
    (hoff : ¬(D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u_off q = true))
    (hon : D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u_on q = true)
    (hrel : ∀ v : Fin (n + 1 + a) → Bool,
      rhsBlock C D y b_off (mergeSub (D ∩ S₁) u_off v) =
        c * rhsBlock C D y b_on (mergeSub (D ∩ S₁) u_on v)) :
    ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ D \ S₁, rhsAlpha C y b_off q (v q)) =
        (c * (∏ q ∈ D ∩ S₁, rhsAlpha C y b_on q (u_on q)) *
          (∏ q ∈ D ∩ S₁, rhsAlpha C y b_off q (u_off q))⁻¹) *
        (czSign (D \ S₁) v * ∏ q ∈ D \ S₁, rhsAlpha C y b_on q (v q)) := fun v => by
  have hv := hrel v
  rw [rhsBlock_eval_V, rhsBlock_eval_V, ite_eq_right hoff, ite_eq_left hon, one_mul] at hv
  rw [← mul_inv_cancel_right₀ hUoff_ne (∏ q ∈ D \ S₁, rhsAlpha C y b_off q (v q)),
    mul_comm _ (∏ q ∈ D ∩ S₁, _), hv]
  ring

private lemma outsideControl_main_y {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ C.l1.blockOf (ctrlWire n a)) (y : Fin n → Bool) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let D := C.l2.blockOf (inWire (a := a) j)
    let U := D ∩ S₁
    let V := D \ S₁
    D ∈ C.l2.blocks ∧
    (∀ j' : Fin n, inWire (a := a) j' ∈ V → j' = j) ∧
    ∃ b_on : Bool,
      (∀ q ∈ U, rhsAlpha C y b_on q false = 0) ∧
      (∃ q ∈ U, rhsAlpha C y (!b_on) q true = 0) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (∀ v : Fin (n + 1 + a) → Bool,
          (∏ q ∈ V, rhsAlpha C y (!b_on) q (v q)) =
            c * (czSign V v * ∏ q ∈ V, rhsAlpha C y b_on q (v q))) := by
  classical
  intro S₁ D U V
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨C.l2.mem_blockOf (inWire (a := a) j), hjS1⟩
  obtain ⟨u0, u1, c, hc_ne, ⟨v0, hv0⟩, hrel⟩ :=
    rhsBlock_slice_prop C hC (inWire (a := a) j) false true (fun _ _ => rfl)
  obtain ⟨hU0_ne, hU1_ne⟩ := rhsBlock_slice_ne_zero C D S₁ hv0 (hrel v0)
  let on0 : Prop := D ∈ C.l2.blocks ∧ ∀ q ∈ U, u0 q = true
  let on1 : Prop := D ∈ C.l2.blocks ∧ ∀ q ∈ U, u1 q = true
  have hnot_same : ¬(on0 ↔ on1) := fun hiff =>
    not_prop_prod_V C hjV y false
      (c * (∏ q ∈ U, rhsAlpha C y true q (u1 q)) * (∏ q ∈ U, rhsAlpha C y false q (u0 q))⁻¹)
      fun v => by
        have hv := hrel v
        rw [rhsBlock_eval_V, rhsBlock_eval_V] at hv
        by_cases hon0 : on0
        · rw [ite_eq_left hon0, ite_eq_left (hiff.mp hon0)] at hv
          have h1 : (∏ q ∈ U, rhsAlpha C y false q (u0 q)) * (∏ q ∈ V, rhsAlpha C y false q (v q)) =
              c * (∏ q ∈ U, rhsAlpha C y true q (u1 q)) * (∏ q ∈ V, rhsAlpha C y true q (v q)) := by
            have h2 := congrArg (· * czSign V v) hv
            linear_combination h2
              - (∏ q ∈ U, rhsAlpha C y false q (u0 q)) * (∏ q ∈ V, rhsAlpha C y false q (v q)) *
                  czSign_mul_self V v
              + c * (∏ q ∈ U, rhsAlpha C y true q (u1 q)) * (∏ q ∈ V, rhsAlpha C y true q (v q)) *
                  czSign_mul_self V v
          rw [← mul_inv_cancel_right₀ hU0_ne (∏ q ∈ V, rhsAlpha C y false q (v q)),
            mul_comm _ (∏ q ∈ U, _), h1]
          simp only [Bool.not_false]
          ring
        · rw [ite_eq_right hon0, ite_eq_right (fun h => hon0 (hiff.mpr h)), one_mul, one_mul] at hv
          rw [← mul_inv_cancel_right₀ hU0_ne (∏ q ∈ V, rhsAlpha C y false q (v q)),
            mul_comm _ (∏ q ∈ U, _), hv]
          simp only [Bool.not_false]
          ring
  have hDin : D ∈ C.l2.blocks := by
    by_contra hnot
    exact hnot_same ⟨fun h => absurd h.1 hnot, fun h => absurd h.1 hnot⟩
  by_cases hon0 : on0
  · have hon1 : ¬on1 := fun h => hnot_same ⟨fun _ => h, fun _ => hon0⟩
    have hrel_symm : ∀ v, rhsBlock C D y true (mergeSub U u1 v) =
        c⁻¹ * rhsBlock C D y false (mergeSub U u0 v) := fun v => by
      have h2 := congrArg (c⁻¹ * ·) (hrel v)
      rw [inv_mul_cancel_left₀ hc_ne] at h2
      exact h2.symm
    have hVprop := outsideControl_V_prop_of_rel C D S₁ y true false u1 u0 c⁻¹ hU1_ne hon1 hon0
      hrel_symm
    obtain ⟨hj'u, hUon, hUoff, hc'1⟩ := outsideControl_branch C hC hjS1 y hDin false u0 u1 _
      hon0.2 (fun h => hon1 ⟨hDin, h⟩) hU0_ne hU1_ne hVprop
    exact ⟨hDin, hj'u, false, hUon, hUoff, _, hc'1, hVprop⟩
  · have hon1 : on1 := by
      by_contra h1
      exact hnot_same ⟨fun h => absurd h hon0, fun h => absurd h h1⟩
    have hVprop := outsideControl_V_prop_of_rel C D S₁ y false true u0 u1 c hU0_ne hon0 hon1 hrel
    obtain ⟨hj'u, hUon, hUoff, hc'1⟩ := outsideControl_branch C hC hjS1 y hDin true u1 u0 _
      hon1.2 (fun h => hon0 ⟨hDin, h⟩) hU1_ne hU0_ne hVprop
    exact ⟨hDin, hj'u, true, hUon, hUoff, _, hc'1, hVprop⟩

private lemma outsideControl_no_target_in_U {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ C.l1.blockOf (ctrlWire n a)) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ C.l1.blockOf (ctrlWire n a)) :
    inWire (a := a) t ∉ C.l2.blockOf (inWire (a := a) j) := by
  classical
  intro htD
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let D := C.l2.blockOf (inWire (a := a) j)
  let U := D ∩ S₁
  let V := D \ S₁
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨C.l2.mem_blockOf (inWire (a := a) j), hjS1⟩
  have htU : inWire (a := a) t ∈ U := Finset.mem_inter.mpr ⟨htD, htS1⟩
  let y0 : Fin n → Bool := fun _ => false
  let y1 : Fin n → Bool := Function.update y0 t true
  obtain ⟨hDin_all, _, b0, hUon0, _, c0, _, hVprop0⟩ := outsideControl_main_y C hC hjS1 y0
  have ht_b0_f : gate1Entry (star (C.w3 (inWire (a := a) t))) false b0 = 0 := by
    simpa [rhsAlpha, y0] using hUon0 (inWire (a := a) t) htU
  have ht_nb0_t :=
    gate1_true_eq_zero_of_false_eq_zero (star (C.w3 (inWire (a := a) t))) b0 ht_b0_f
  have hy_agree : ∀ i : Fin n, inWire (a := a) i ∉ S₁ → y0 i = y1 i := fun i hi => by
    simp [y1, Function.update_of_ne (fun h : i = t => hi (h ▸ htS1))]
  obtain ⟨u0, u1, c, _, ⟨v0, hv0⟩, hrel⟩ :=
    rhsBlock_slice_prop C hC (inWire (a := a) j) b0 b0 hy_agree
  obtain ⟨hU0_ne, hU1_ne⟩ := rhsBlock_slice_ne_zero C D S₁ hv0 (hrel v0)
  have hu0_all : ∀ q ∈ U, u0 q = true := fun q hq => by
    cases huq : u0 q
    · exact absurd (huq.symm ▸ hUon0 q hq) ((Finset.prod_ne_zero_iff.mp hU0_ne) q hq)
    · rfl
  have hu1_not : ¬∀ q ∈ U, u1 q = true := fun hall => by
    have hne := (Finset.prod_ne_zero_iff.mp hU1_ne) (inWire (a := a) t) htU
    rw [hall _ htU] at hne
    exact hne (by simpa [rhsAlpha, y1, Bool.true_xor] using ht_nb0_t)
  have hαV_eq : ∀ q ∈ V, ∀ d : Bool, rhsAlpha C y1 b0 q d = rhsAlpha C y0 b0 q d :=
    fun q hq d => by
      have hqS : q ∉ S₁ := (Finset.mem_sdiff.mp hq).2
      simp only [rhsAlpha, parityInput]
      by_cases hlt : q.val < n
      · simp only [hlt, ↓reduceDIte]
        have hne : (⟨q.val, hlt⟩ : Fin n) ≠ t := fun h =>
          hqS ((show q = inWire (a := a) t from
            Fin.ext (by simpa [inWire] using congrArg Fin.val h)) ▸ htS1)
        simp [y1, Function.update_of_ne hne]
      · simp [hlt]
  let c1 : ℂ := c * (∏ q ∈ U, rhsAlpha C y1 b0 q (u1 q)) *
    (∏ q ∈ U, rhsAlpha C y0 b0 q (u0 q))⁻¹
  have hcz_prop : ∀ v : Fin (n + 1 + a) → Bool,
      czSign V v * (∏ q ∈ V, rhsAlpha C y0 b0 q (v q)) =
        c1 * (∏ q ∈ V, rhsAlpha C y0 b0 q (v q)) := fun v => by
    have hv := hrel v
    rw [rhsBlock_eval_V, rhsBlock_eval_V, ite_eq_left ⟨hDin_all, hu0_all⟩,
      ite_eq_right (fun h => hu1_not h.2), one_mul,
      Finset.prod_congr rfl fun q hq => hαV_eq q hq (v q)] at hv
    rw [← mul_inv_cancel_right₀ hU0_ne (czSign V v * ∏ q ∈ V, rhsAlpha C y0 b0 q (v q)),
      mul_comm _ (∏ q ∈ U, _), hv]
    dsimp only [c1]
    ring
  exact not_prop_prod_V C hjV y0 (!b0) (c0 * c1) fun v => by
    have hv := hVprop0 v
    rw [hcz_prop v] at hv
    simpa [mul_assoc] using hv

private lemma fanout_outsideControl_single {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ C.l1.blockOf (ctrlWire n a)) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let Dc := C.l2.blockOf (ctrlWire n a)
    C.l2.blockOf (inWire (a := a) j) = Dc ∧
    (∀ j' : Fin n, inWire (a := a) j' ∈ Dc \ S₁ → j' = j) ∧
    (∀ t : Fin n, inWire (a := a) t ∈ S₁ → inWire (a := a) t ∉ Dc) := by
  classical
  intro S₁ Dc
  let D := C.l2.blockOf (inWire (a := a) j)
  have hmain0 := outsideControl_main_y C hC hjS1 (fun _ => false)
  have hno_T1_in_U : ∀ t : Fin n, inWire (a := a) t ∈ S₁ → inWire (a := a) t ∉ D := fun _ htS1 =>
    outsideControl_no_target_in_U C hC hjS1 htS1
  have hctrl_in_D : ctrlWire n a ∈ D := by
    obtain ⟨_, _, b0, hUon0, ⟨q0, hq0U, hq0_zero⟩, _, _, _⟩ := hmain0
    have hq0_le : q0.val ≤ n := by
      by_contra hgt
      push Not at hgt
      have h1 := hUon0 q0 hq0U
      rw [rhsAlpha_anc C _ _ false hgt] at h1
      rw [rhsAlpha_anc C _ _ true hgt] at hq0_zero
      have hu := rhsAlpha_unit C (fun _ => false) false q0
      simp [h1, hq0_zero] at hu
    have hq0_not_lt : ¬(q0.val < n) := fun hlt => by
      have hq0eq : q0 = inWire (a := a) ⟨q0.val, hlt⟩ := Fin.ext rfl
      exact hno_T1_in_U ⟨q0.val, hlt⟩ (hq0eq ▸ (Finset.mem_inter.mp hq0U).2)
        (hq0eq ▸ (Finset.mem_inter.mp hq0U).1)
    exact (show q0 = ctrlWire n a from Fin.ext (by dsimp [ctrlWire]; omega)) ▸
      (Finset.mem_inter.mp hq0U).1
  have hD_eq_Dc : D = Dc := (C.l2.blockOf_eq_of_mem_blockOf hctrl_in_D).symm
  refine ⟨hD_eq_Dc, fun j' hj' => hmain0.2.1 j' (by
    have hV_eq : C.l2.blockOf (inWire (a := a) j) \ C.l1.blockOf (ctrlWire n a) = Dc \ S₁ := by
      change D \ S₁ = Dc \ S₁
      rw [hD_eq_Dc]
    rwa [hV_eq]),
    fun t htS1 => hD_eq_Dc ▸ hno_T1_in_U t htS1⟩

private lemma fanout_outsideControl_structure {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let Dc := C.l2.blockOf (ctrlWire n a)
    (∀ j : Fin n, inWire (a := a) j ∉ S₁ →
      C.l2.blockOf (inWire (a := a) j) = Dc ∧
      (∀ j' : Fin n, inWire (a := a) j' ∉ S₁ → j' = j) ∧
      (∀ t : Fin n, inWire (a := a) t ∈ S₁ → inWire (a := a) t ∉ Dc)) := by
  intro S₁ Dc j hj
  have h1 := fanout_outsideControl_single C hC hj
  refine ⟨h1.1, fun j' hj' => h1.2.1 j' (Finset.mem_sdiff.mpr ⟨?_, hj'⟩), h1.2.2⟩
  have h2 := fanout_outsideControl_single C hC hj'
  have h3 := C.l2.mem_blockOf (inWire (a := a) j')
  rwa [h2.1] at h3

/-! ### 6. PFGT Steps 3–5: Left inner product, Case 1 overlap, and Case 2 variational bound -/

private noncomputable def lhsV0 {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool)
    (u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) : ℂ :=
  ∏ q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)},
    gate1Entry (C.w2 q.val * C.w1 q.val) (u q) (parityInput n a y false q.val)

private noncomputable def lhsV1 {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool)
    (u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) : ℂ :=
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let S₁' := S₁.erase (ctrlWire n a)
  ∑ w : {q // q ∈ S₁'} → Bool,
    (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁'}, w q = true then (-1 : ℂ) else 1) *
    ∏ q : {q // q ∈ S₁'},
      gate1Entry (C.w2 q.val) (u q) (w q) *
      gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)

private noncomputable def lhsDelta {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) : ℝ :=
  if C.l1.blockOf (ctrlWire n a) ∈ C.l1.blocks then
    ∏ q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a),
      ‖gate1Entry (C.w1 q) true (parityInput n a y false q)‖ ^ 2
  else 0

private noncomputable def splitCtrlEquiv {n a : ℕ} (C : Depth2QAC (n + 1 + a)) :
    ({q // q ∈ C.l1.blockOf (ctrlWire n a)} → Bool) ≃
      Bool × ({q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) :=
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let c0 : {q // q ∈ S₁} := ⟨ctrlWire n a, C.l1.mem_blockOf (ctrlWire n a)⟩
  { toFun := fun w => (w c0, fun q => w ⟨q.val, Finset.mem_of_mem_erase q.property⟩)
    invFun := fun p q => if h : q.val = ctrlWire n a then p.1
      else p.2 ⟨q.val, Finset.mem_erase.mpr ⟨h, q.property⟩⟩
    left_inv := fun w => funext fun q => by
      by_cases h : q.val = ctrlWire n a
      · simp only [h, ↓reduceDIte]
        exact congrArg w (Subtype.ext h.symm)
      · simp [h]
    right_inv := fun ⟨bc, wr⟩ => Prod.ext (by simp [c0]) (funext fun q => by
      simp [(Finset.mem_erase.mp q.property).1]) }

private lemma phiIn_split_ctrl_term {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) (bc : Bool)
    (wr : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let S₁' := S₁.erase (ctrlWire n a)
    (∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (z q.val) ((splitCtrlEquiv C).symm (bc, wr) q) *
        gate1Entry (C.w1 q.val) ((splitCtrlEquiv C).symm (bc, wr) q) (parityInput n a y b q.val)) =
      (gate1Entry (C.w1 (ctrlWire n a)) bc b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) bc) *
        ∏ q : {q // q ∈ S₁'},
          gate1Entry (C.w2 q.val) (z q.val) (wr q) *
          gate1Entry (C.w1 q.val) (wr q) (parityInput n a y false q.val) := by
  classical
  intro S₁ S₁'
  have hrew : (∏ q : {q // q ∈ S₁},
        gate1Entry (C.w2 q.val) (z q.val) ((splitCtrlEquiv C).symm (bc, wr) q) *
        gate1Entry (C.w1 q.val) ((splitCtrlEquiv C).symm (bc, wr) q) (parityInput n a y b q.val)) =
      ∏ q ∈ S₁,
        gate1Entry (C.w2 q) (z q) (if h : q = ctrlWire n a then bc else
          if h2 : q ∈ S₁ then wr ⟨q, Finset.mem_erase.mpr ⟨h, h2⟩⟩ else false) *
        gate1Entry (C.w1 q) (if h : q = ctrlWire n a then bc else
          if h2 : q ∈ S₁ then wr ⟨q, Finset.mem_erase.mpr ⟨h, h2⟩⟩ else false)
          (parityInput n a y b q) := by
    rw [← Finset.prod_coe_sort S₁]
    exact Finset.prod_congr rfl fun q _ => by
      by_cases h : q.val = ctrlWire n a <;> simp [splitCtrlEquiv, h, q.property]
  rw [hrew, ← Finset.mul_prod_erase S₁ _ (C.l1.mem_blockOf (ctrlWire n a)),
    ← Finset.prod_coe_sort S₁']
  refine congrArg₂ (· * ·) (by simp [parityInput_ctrlWire]; ring)
    (Finset.prod_congr rfl fun q _ => ?_)
  have hne : q.val ≠ ctrlWire n a := (Finset.mem_erase.mp q.property).1
  have hmem : q.val ∈ S₁ := Finset.mem_of_mem_erase q.property
  simp [hne, hmem, parityInput_ne_ctrl y b hne]

private lemma phiIn_split_ctrl_eq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    let S₁' := (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
    phiIn C y b z =
      gate1Entry (C.w1 (ctrlWire n a)) false b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) false *
        lhsV0 C y (fun q : {q // q ∈ S₁'} => z q.val) +
      gate1Entry (C.w1 (ctrlWire n a)) true b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) true *
        lhsV1 C y (fun q : {q // q ∈ S₁'} => z q.val) := by
  classical
  intro S₁'
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let c0 : {q // q ∈ S₁} := ⟨ctrlWire n a, C.l1.mem_blockOf (ctrlWire n a)⟩
  unfold phiIn lhsV0 lhsV1
  change ∑ w : {q // q ∈ S₁} → Bool,
    (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, w q = true then (-1 : ℂ) else 1) *
      ∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y b q.val) = _
  rw [← (splitCtrlEquiv C).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hsign0 : ∀ wr : {q // q ∈ S₁'} → Bool,
        (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, (splitCtrlEquiv C).symm (false, wr) q = true
          then (-1 : ℂ) else 1) = 1 := fun wr =>
      ite_eq_right fun ⟨_, hall⟩ => by
        have h := hall c0
        dsimp only [splitCtrlEquiv, Equiv.coe_fn_symm_mk, c0] at h
        simp at h
    have hrew0 : ∀ wr : {q // q ∈ S₁'} → Bool,
        (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, (splitCtrlEquiv C).symm (false, wr) q = true
          then (-1 : ℂ) else 1) *
          ∏ q : {q // q ∈ S₁},
            gate1Entry (C.w2 q.val) (z q.val) ((splitCtrlEquiv C).symm (false, wr) q) *
            gate1Entry (C.w1 q.val) ((splitCtrlEquiv C).symm (false, wr) q)
              (parityInput n a y b q.val) =
        (gate1Entry (C.w1 (ctrlWire n a)) false b *
          gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) false) *
          ∏ q : {q // q ∈ S₁'},
            gate1Entry (C.w2 q.val) (z q.val) (wr q) *
            gate1Entry (C.w1 q.val) (wr q) (parityInput n a y false q.val) := fun wr => by
      rw [hsign0 wr, one_mul]
      exact phiIn_split_ctrl_term C y b z false wr
    refine (Finset.sum_congr rfl fun wr _ => hrew0 wr).trans ?_
    rw [← Finset.mul_sum, sum_prod_bool_eq_prod_sum S₁' (fun q c =>
      gate1Entry (C.w2 q) (z q) c * gate1Entry (C.w1 q) c (parityInput n a y false q)),
      ← Finset.prod_coe_sort S₁']
    exact congrArg _ (Finset.prod_congr rfl fun q _ => (gate1Entry_mul (C.w2 q) (C.w1 q) _ _).symm)
  · have hsign1 : ∀ wr : {q // q ∈ S₁'} → Bool,
        (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, (splitCtrlEquiv C).symm (true, wr) q = true
          then (-1 : ℂ) else 1) =
        if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁'}, wr q = true then (-1 : ℂ) else 1 := fun wr =>
      if_congr (and_congr_right fun _ =>
        ⟨fun h q => by
          have hne := (Finset.mem_erase.mp q.property).1
          simpa [splitCtrlEquiv, hne] using h ⟨q.val, Finset.mem_of_mem_erase q.property⟩,
         fun h q => by
          by_cases hq : q.val = ctrlWire n a
          · simp [splitCtrlEquiv, hq]
          · simpa [splitCtrlEquiv, hq] using h ⟨q.val, Finset.mem_erase.mpr ⟨hq, q.property⟩⟩⟩)
        rfl rfl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wr _ => ?_
    rw [hsign1 wr, phiIn_split_ctrl_term C y b z true wr]
    ring

private lemma lhsDelta_mem_Icc {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    0 ≤ lhsDelta C y ∧ lhsDelta C y ≤ 1 := by
  unfold lhsDelta
  split_ifs
  · exact ⟨Finset.prod_nonneg fun _ _ => sq_nonneg _,
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _⟩
  · constructor <;> norm_num

private lemma lhsV0_eq_W2_apply {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool)
    (u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) :
    lhsV0 C y u =
      ∑ w : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool,
        (∏ q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)},
          gate1Entry (C.w2 q.val) (u q) (w q)) *
        (∏ q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)},
          gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) := by
  unfold lhsV0
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)})
    (c : Bool) => gate1Entry (C.w2 q.val) (u q) c *
      gate1Entry (C.w1 q.val) c (parityInput n a y false q.val))]
  exact Finset.prod_congr rfl fun q _ => by rw [gate1Entry_mul, Fintype.sum_bool, add_comm]

private lemma lhsV1_eq_W2_apply {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool)
    (u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) :
    lhsV1 C y u =
      ∑ w : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool,
        (∏ q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)},
          gate1Entry (C.w2 q.val) (u q) (w q)) *
        ((if C.l1.blockOf (ctrlWire n a) ∈ C.l1.blocks ∧
            ∀ q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)}, w q = true
          then (-1 : ℂ) else 1) *
          ∏ q : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)},
            gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) := by
  unfold lhsV1
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib]; ring

private lemma lhsV0_norm_sq {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    ∑ u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool,
      ‖lhsV0 C y u‖ ^ 2 = 1 := by
  simp_rw [lhsV0_eq_W2_apply, parseval_gate1_prod]
  exact prod_norm_sq_unit _ (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _

private lemma lhsV1_norm_sq {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    ∑ u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool,
      ‖lhsV1 C y u‖ ^ 2 = 1 := by
  simp_rw [lhsV1_eq_W2_apply, parseval_gate1_prod]
  exact prod_norm_sq_unit_of_sign _
    (fun w => C.l1.blockOf (ctrlWire n a) ∈ C.l1.blocks ∧ ∀ q, w q = true)
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _

private lemma lhsV0_inner_lhsV1 {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    ∑ u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool,
      star (lhsV0 C y u) * lhsV1 C y u = (((1 - 2 * lhsDelta C y : ℝ) : ℂ)) := by
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let S₁' := S₁.erase (ctrlWire n a)
  simp_rw [lhsV0_eq_W2_apply, lhsV1_eq_W2_apply]
  rw [parseval_gate1_inner S₁' C.w2]
  have hrew : ∀ w : {q // q ∈ S₁'} → Bool,
      star (∏ q : {q // q ∈ S₁'}, gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) *
        ((if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁'}, w q = true then (-1 : ℂ) else 1) *
          ∏ q : {q // q ∈ S₁'}, gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) =
      ((‖∏ q : {q // q ∈ S₁'},
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)‖ ^ 2 : ℝ) : ℂ) +
      (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁'}, w q = true then
        (-2 : ℂ) * ((‖∏ q : {q // q ∈ S₁'},
          gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)‖ ^ 2 : ℝ) : ℂ)
        else 0) := fun w => by
    have hm : star (∏ q : {q // q ∈ S₁'},
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) *
        (∏ q : {q // q ∈ S₁'}, gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) =
        ((‖∏ q : {q // q ∈ S₁'},
          gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul_self_eq_norm_sq, Complex.ofReal_pow]
    split_ifs
    · linear_combination (-1) * hm
    · linear_combination hm
  refine (Finset.sum_congr rfl fun w _ => hrew w).trans ?_
  rw [Finset.sum_add_distrib]
  rw [← Complex.ofReal_sum, prod_norm_sq_unit S₁'
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _, Complex.ofReal_one,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    sub_eq_add_neg]
  congr 1; unfold lhsDelta
  by_cases hS1 : S₁ ∈ C.l1.blocks
  · rw [ite_eq_left hS1]; simp only [hS1, true_and]
    rw [sum_ite_all_true]; dsimp only
    rw [prod_coe_sort_norm_sq S₁' (fun q => gate1Entry (C.w1 q) true (parityInput n a y false q))]
    ring
  · have hS1' : C.l1.blockOf (ctrlWire n a) ∉ C.l1.blocks := hS1
    rw [ite_eq_right hS1']; simp [hS1]

private lemma lhsV0_inner_self {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    cInner (lhsV0 C y) (lhsV0 C y) = 1 := by
  rw [cInner_self, cNormSq, lhsV0_norm_sq, Complex.ofReal_one]

private lemma lhsV1_inner_self {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    cInner (lhsV1 C y) (lhsV1 C y) = 1 := by
  rw [cInner_self, cNormSq, lhsV1_norm_sq, Complex.ofReal_one]

private lemma lhsV1_inner_lhsV0 {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (y : Fin n → Bool) :
    cInner (lhsV1 C y) (lhsV0 C y) = ((1 - 2 * lhsDelta C y : ℝ) : ℂ) := by
  rw [← star_cInner, cInner, lhsV0_inner_lhsV1, Complex.star_def, Complex.conj_ofReal]

private lemma parseval_gate1_single (u : Gate 1) (a0 a1 : ℂ) :
    ∑ bc : Bool, ‖gate1Entry u bc false * a0 + gate1Entry u bc true * a1‖ ^ 2 =
      ‖a0‖ ^ 2 + ‖a1‖ ^ 2 := by
  have hC : ((∑ bc : Bool, ‖gate1Entry u bc false * a0 + gate1Entry u bc true * a1‖ ^ 2 : ℝ) : ℂ) =
      ((‖a0‖ ^ 2 + ‖a1‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← star_mul_self_eq_norm_sq, Fintype.sum_bool, star_add, star_mul]
    have hu0 := congrArg (fun r : ℝ => (r : ℂ)) (gate1_unit_vec u false)
    have hu1 := congrArg (fun r : ℝ => (r : ℂ)) (gate1_unit_vec u true)
    have hor := gate1_orth_cols u
    have hor' := congrArg star hor
    simp only [star_add, star_mul', star_star, star_zero] at hor'
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow,
      ← star_mul_self_eq_norm_sq, ← star_mul_self_eq_norm_sq] at hu0 hu1
    linear_combination (star a0 * a0) * hu0 + (star a1 * a1) * hu1 +
      (star a0 * a1) * hor + (star a1 * a0) * hor'
  exact Complex.ofReal_injective hC

private lemma parseval_gate1_single_conj (u : Gate 1) (a0 a1 : ℂ) :
    ∑ bc : Bool, ‖star (gate1Entry u bc false) * a0 + star (gate1Entry u bc true) * a1‖ ^ 2 =
      ‖a0‖ ^ 2 + ‖a1‖ ^ 2 := by
  have hrew : ∀ bc : Bool,
      ‖star (gate1Entry u bc false) * a0 + star (gate1Entry u bc true) * a1‖ ^ 2 =
      ‖gate1Entry u bc false * star a0 + gate1Entry u bc true * star a1‖ ^ 2 := fun bc => by
    rw [← Complex.norm_conj]; congr 2
    change star (star (gate1Entry u bc false) * a0 + star (gate1Entry u bc true) * a1) = _
    simp only [star_add, star_mul', star_star]
  simp_rw [hrew, parseval_gate1_single, norm_star]

private lemma parseval_gate1_bilin (u : Gate 1) (A : Bool → Bool → ℂ) :
    ∑ bc0 : Bool, ∑ bc1 : Bool,
        ‖∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s‖ ^ 2 =
      ∑ r : Bool, ∑ s : Bool, ‖A r s‖ ^ 2 := by
  have hstep1 : ∀ bc0 : Bool,
      ∑ bc1 : Bool,
        ‖∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s‖ ^ 2 =
      ‖star (gate1Entry u bc0 false) * A false false +
        star (gate1Entry u bc0 true) * A true false‖ ^ 2 +
      ‖star (gate1Entry u bc0 false) * A false true +
        star (gate1Entry u bc0 true) * A true true‖ ^ 2 := fun bc0 => by
    have heq : ∀ bc1 : Bool,
        (∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s) =
        gate1Entry u bc1 false *
          (star (gate1Entry u bc0 false) * A false false +
            star (gate1Entry u bc0 true) * A true false) +
        gate1Entry u bc1 true *
          (star (gate1Entry u bc0 false) * A false true +
            star (gate1Entry u bc0 true) * A true true) := fun _ => by
      simp only [Fintype.sum_bool]; ring
    simp_rw [heq]; exact parseval_gate1_single u _ _
  simp_rw [hstep1, Finset.sum_add_distrib, parseval_gate1_single_conj]
  simp only [Fintype.sum_bool]; ring

private noncomputable def case1MkZ {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (u : {q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) :
    Fin (n + 1 + a) → Bool :=
  fun q =>
    if q = ctrlWire n a then bc
    else if h2 : q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a) then u ⟨q, h2⟩
    else zOut q

private lemma case1MkZ_eq_inU {n a : ℕ} (C : Depth2QAC (n + 1 + a)) {t : Fin n}
    (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ ((C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) \
      (C.l2.blockOf (inWire (a := a) t) ∩
        (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a))} → Bool)
    (uU : {q // q ∈ C.l2.blockOf (inWire (a := a) t) ∩
      (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool)
    (q : {q // q ∈ C.l2.blockOf (inWire (a := a) t) ∩
      (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)}) :
    case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q.val =
      uU q := by
  have hqS' : q.val ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a) :=
    (Finset.mem_inter.mp q.property).2
  have hne : q.val ≠ ctrlWire n a := (Finset.mem_erase.mp hqS').1
  dsimp only [case1MkZ, splitSubsetEquiv, Equiv.coe_fn_symm_mk]
  rw [ite_eq_right hne, dite_eq_left hqS', dite_eq_left q.property]

private lemma case1MkZ_eq_offU {n a : ℕ} (C : Depth2QAC (n + 1 + a)) {t : Fin n}
    (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ ((C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) \
      (C.l2.blockOf (inWire (a := a) t) ∩
        (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a))} → Bool)
    (uU₁ uU₂ : {q // q ∈ C.l2.blockOf (inWire (a := a) t) ∩
      (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool)
    {q : Fin (n + 1 + a)}
    (hq : q ∉ C.l2.blockOf (inWire (a := a) t) ∩
      (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) :
    case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU₁, uR)) q =
      case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU₂, uR)) q := by
  by_cases h1 : q = ctrlWire n a
  · simp [case1MkZ, h1]
  · by_cases h2 : q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
    · dsimp only [case1MkZ, splitSubsetEquiv, Equiv.coe_fn_symm_mk]
      rw [ite_eq_right h1, dite_eq_left h2, dite_eq_right hq,
        ite_eq_right h1, dite_eq_left h2, dite_eq_right hq]
    · simp [case1MkZ, h1, h2]

private lemma case1_rhs_term_factor {n a : ℕ} (C : Depth2QAC (n + 1 + a)) {t : Fin n}
    (htNotDc : C.l2.blockOf (inWire (a := a) t) ≠ C.l2.blockOf (ctrlWire n a))
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool)
    (uR : {q // q ∈ ((C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) \
      (C.l2.blockOf (inWire (a := a) t) ∩
        (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a))} → Bool)
    (uU : {q // q ∈ C.l2.blockOf (inWire (a := a) t) ∩
      (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) :
    let S₁' := (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
    let D := C.l2.blockOf (inWire (a := a) t)
    let U := D ∩ S₁'
    let eqvU := splitSubsetEquiv (Finset.inter_subset_right : U ⊆ S₁')
    let u0_ref : {q // q ∈ U} → Bool := fun _ => false
    let zRef0 := case1MkZ C zOut bc0 (eqvU.symm (u0_ref, uR))
    let zRef1 := case1MkZ C zOut bc1 (eqvU.symm (u0_ref, uR))
    star ((∏ B ∈ C.l2.blocks, czSign B (case1MkZ C zOut bc0 (eqvU.symm (uU, uR)))) *
      ∏ q : Fin (n + 1 + a),
        rhsAlpha C yStar false q (case1MkZ C zOut bc0 (eqvU.symm (uU, uR)) q)) *
    ((∏ B ∈ C.l2.blocks, czSign B (case1MkZ C zOut bc1 (eqvU.symm (uU, uR)))) *
      ∏ q : Fin (n + 1 + a),
        rhsAlpha C yStar true q (case1MkZ C zOut bc1 (eqvU.symm (uU, uR)) q)) =
    (star ((∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zRef0) *
        ∏ q ∈ Uᶜ, rhsAlpha C yStar false q (zRef0 q)) *
      ((∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zRef1) *
        ∏ q ∈ Uᶜ, rhsAlpha C yStar true q (zRef1 q))) *
    ∏ q : {q // q ∈ U},
      star (rhsAlpha C yStar false q.val (uU q)) * rhsAlpha C yStar true q.val (uU q) := by
  classical
  intro S₁' D U eqvU u0_ref zRef0 zRef1
  let z0 := case1MkZ C zOut bc0 (eqvU.symm (uU, uR))
  let z1 := case1MkZ C zOut bc1 (eqvU.symm (uU, uR))
  have hctrl_not_D : ctrlWire n a ∉ D := fun hmem =>
    htNotDc (C.l2.blockOf_eq_of_mem_blockOf hmem).symm
  have hD_same : czSign D z0 = czSign D z1 := czSign_congr fun q hqD => by
    have hne : q ≠ ctrlWire n a := fun h => hctrl_not_D (h ▸ hqD)
    by_cases h2 : q ∈ S₁' <;> simp [z0, z1, case1MkZ, S₁', hne, h2]
  have hblocks_eq : ∀ bc,
      (∏ B ∈ C.l2.blocks, czSign B (case1MkZ C zOut bc (eqvU.symm (uU, uR)))) =
      (if D ∈ C.l2.blocks then czSign D (case1MkZ C zOut bc (eqvU.symm (uU, uR))) else 1) *
        ∏ B ∈ C.l2.blocks.filter (· ≠ D),
          czSign B (case1MkZ C zOut bc (eqvU.symm (u0_ref, uR))) := fun bc => by
    rw [C.l2.prod_czSign_split_blockOf (inWire (a := a) t)]
    refine congrArg _ (Finset.prod_congr rfl fun B hB => czSign_congr fun q hq => ?_)
    have hB' := Finset.mem_filter.mp hB
    have hdisj := (C.l2.block_eq_or_disjoint_blockOf hB'.1 (inWire (a := a) t)).resolve_left hB'.2
    exact case1MkZ_eq_offU C zOut bc uR uU u0_ref fun hu =>
      Finset.disjoint_left.mp hdisj hq (Finset.mem_inter.mp hu).1
  have hpr_split : ∀ b bc,
      (∏ q : Fin (n + 1 + a), rhsAlpha C yStar b q (case1MkZ C zOut bc (eqvU.symm (uU, uR)) q)) =
      (∏ q : {q // q ∈ U}, rhsAlpha C yStar b q.val (uU q)) *
        (∏ q ∈ Uᶜ, rhsAlpha C yStar b q (case1MkZ C zOut bc (eqvU.symm (u0_ref, uR)) q)) :=
    fun b bc => by
      rw [← Finset.prod_mul_prod_compl U, ← Finset.prod_coe_sort U]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun q _ => by rw [case1MkZ_eq_inU C zOut bc uR uU q])
        (Finset.prod_congr rfl fun q hq => by
          rw [case1MkZ_eq_offU C zOut bc uR uU u0_ref (Finset.mem_compl.mp hq)])
  rw [hblocks_eq bc0, hblocks_eq bc1, hpr_split false bc0, hpr_split true bc1]
  have hD_cancel : star (if D ∈ C.l2.blocks then czSign D z0 else 1) *
      (if D ∈ C.l2.blocks then czSign D z1 else 1) = 1 := by
    rw [hD_same]
    split_ifs
    · rw [star_czSign, czSign_mul_self]
    · simp
  have hQprod : star (∏ q : {q // q ∈ U}, rhsAlpha C yStar false q.val (uU q)) *
      (∏ q : {q // q ∈ U}, rhsAlpha C yStar true q.val (uU q)) =
      ∏ q : {q // q ∈ U},
        star (rhsAlpha C yStar false q.val (uU q)) * rhsAlpha C yStar true q.val (uU q) := by
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← hQprod]
  simp only [star_mul]
  linear_combination (star (∏ q ∈ Uᶜ, rhsAlpha C yStar false q (zRef0 q)) *
    star (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zRef0) *
    (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zRef1) *
    (∏ q ∈ Uᶜ, rhsAlpha C yStar true q (zRef1 q)) *
    (star (∏ q : {q // q ∈ U}, rhsAlpha C yStar false q.val (uU q)) *
      ∏ q : {q // q ∈ U}, rhsAlpha C yStar true q.val (uU q))) * hD_cancel

private lemma case1_rhs_zero {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ C.l1.blockOf (ctrlWire n a))
    (htNotDc : C.l2.blockOf (inWire (a := a) t) ≠ C.l2.blockOf (ctrlWire n a))
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool) :
    let S₁' := (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
    ∑ u : {q // q ∈ S₁'} → Bool,
      star (phiIn C yStar false (case1MkZ C zOut bc0 u) * phiOut C yStar (case1MkZ C zOut bc0 u)) *
        (phiIn C yStar true (case1MkZ C zOut bc1 u) *
          phiOut C yStar (case1MkZ C zOut bc1 u)) = 0 := by
  classical
  intro S₁'
  let D := C.l2.blockOf (inWire (a := a) t)
  simp_rw [phiIn_mul_phiOut_eq_rhs C hC yStar]
  let U := D ∩ S₁'
  let eqvU := splitSubsetEquiv (Finset.inter_subset_right : U ⊆ S₁')
  rw [← eqvU.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun uR _ => ?_
  refine (Finset.sum_congr rfl fun uU _ =>
    case1_rhs_term_factor C htNotDc yStar zOut bc0 bc1 uR uU).trans ?_
  rw [← Finset.mul_sum, sum_prod_bool_eq_prod_sum U
    (fun q c => star (rhsAlpha C yStar false q c) * rhsAlpha C yStar true q c)]
  have htU : inWire (a := a) t ∈ U :=
    Finset.mem_inter.mpr ⟨C.l2.mem_blockOf (inWire (a := a) t), inWire_mem_erase_ctrl htS1⟩
  rw [Finset.prod_eq_zero htU (rhsAlpha_orth C yStar false (Nat.le_of_lt t.isLt)), mul_zero]

private lemma case1_lhs_inner_eq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool) :
    let S₁' := (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
    ∑ u : {q // q ∈ S₁'} → Bool,
      star (phiIn C yStar false (case1MkZ C zOut bc0 u) * phiOut C yStar (case1MkZ C zOut bc0 u)) *
        (phiIn C yStar true (case1MkZ C zOut bc1 u) * phiOut C yStar (case1MkZ C zOut bc1 u)) =
    ((‖phiOut C yStar zOut‖ ^ 2 : ℝ) : ℂ) *
      ∑ r : Bool, ∑ s : Bool,
        star (gate1Entry (C.w2 (ctrlWire n a)) bc0 r) *
        gate1Entry (C.w2 (ctrlWire n a)) bc1 s *
        (star (gate1Entry (C.w1 (ctrlWire n a)) r false) *
          gate1Entry (C.w1 (ctrlWire n a)) s true *
          (if r = s then (1 : ℂ) else ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ))) := by
  intro S₁'
  let g0 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r false
  let g1 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r true
  let w2 := fun bc r => gate1Entry (C.w2 (ctrlWire n a)) bc r
  have hΦ_lhs : ∀ b bc u,
      phiIn C yStar b (case1MkZ C zOut bc u) * phiOut C yStar (case1MkZ C zOut bc u) =
      (phiOut C yStar zOut * (gate1Entry (C.w1 (ctrlWire n a)) false b * w2 bc false)) *
        lhsV0 C yStar u +
      (phiOut C yStar zOut * (gate1Entry (C.w1 (ctrlWire n a)) true b * w2 bc true)) *
        lhsV1 C yStar u := fun b bc u => by
    rw [phiOut_congr C yStar (z₂ := zOut) fun q hq => by
      have h1 : q ≠ ctrlWire n a := fun h => hq (h ▸ C.l1.mem_blockOf (ctrlWire n a))
      have h2 : q ∉ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a) :=
        fun h => hq (Finset.mem_of_mem_erase h)
      simp [case1MkZ, h1, h2],
      phiIn_split_ctrl_eq C yStar b (case1MkZ C zOut bc u)]
    have hc_eq : case1MkZ C zOut bc u (ctrlWire n a) = bc := by simp [case1MkZ]
    have hu_eq : (fun q : {q // q ∈ S₁'} => case1MkZ C zOut bc u q.val) = u := funext fun q => by
      simp [case1MkZ, (Finset.mem_erase.mp q.property).1]
    rw [hc_eq, hu_eq]; ring
  change cInner _ _ = _
  simp_rw [hΦ_lhs]
  rw [cInner_linComb, lhsV0_inner_self, lhsV1_inner_self, lhsV1_inner_lhsV0]
  have hv01 : cInner (lhsV0 C yStar) (lhsV1 C yStar) = ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ) :=
    lhsV0_inner_lhsV1 C yStar
  rw [hv01]
  have hph : star (phiOut C yStar zOut) * phiOut C yStar zOut =
      ((‖phiOut C yStar zOut‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  simp only [star_mul, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  linear_combination
    ((star (g0 false) * star (w2 bc0 false) * (g1 false * w2 bc1 false) +
      star (g0 true) * star (w2 bc0 true) * (g1 true * w2 bc1 true)) +
     (star (g0 false) * star (w2 bc0 false) * (g1 true * w2 bc1 true) +
      star (g0 true) * star (w2 bc0 true) * (g1 false * w2 bc1 false)) *
      ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ)) * hph

private lemma case1_lhs_pos {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (yStar : Fin n → Bool) (hdelta_le : lhsDelta C yStar ≤ (4 : ℝ)⁻¹)
    (zOut : Fin (n + 1 + a) → Bool) (hzOut : phiOut C yStar zOut ≠ 0) :
    let S₁' := (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
    0 < ∑ bc0 : Bool, ∑ bc1 : Bool,
      ‖∑ u : {q // q ∈ S₁'} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 := by
  intro S₁'
  let g0 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r false
  let g1 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r true
  let d : ℝ := 1 - 2 * lhsDelta C yStar
  let M : Bool → Bool → ℂ := fun r s => star (g0 r) * g1 s * (if r = s then (1 : ℂ) else (d : ℂ))
  have hterm : ∀ bc0 bc1 : Bool,
      ‖∑ u : {q // q ∈ S₁'} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 =
      (‖phiOut C yStar zOut‖ ^ 2) ^ 2 *
        ‖∑ r : Bool, ∑ s : Bool,
          star (gate1Entry (C.w2 (ctrlWire n a)) bc0 r) *
          gate1Entry (C.w2 (ctrlWire n a)) bc1 s * M r s‖ ^ 2 := fun bc0 bc1 => by
    rw [case1_lhs_inner_eq C yStar zOut bc0 bc1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, parseval_gate1_bilin (C.w2 (ctrlWire n a)) M]
  have hM_ge : (4 : ℝ)⁻¹ ≤ ∑ r : Bool, ∑ s : Bool, ‖M r s‖ ^ 2 := by
    have hd_sq : (4 : ℝ)⁻¹ ≤ d ^ 2 := by dsimp only [d]; nlinarith
    have hterm_ge : ∀ r s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2) ≤ ‖M r s‖ ^ 2 :=
      fun r s => by
      simp only [M, norm_mul, norm_star, mul_pow]
      split_ifs
      · simp only [norm_one, one_pow, mul_one]; nlinarith [sq_nonneg ‖g0 r‖, sq_nonneg ‖g1 s‖]
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := mul_le_mul_of_nonneg_left hd_sq (mul_nonneg (sq_nonneg ‖g0 r‖) (sq_nonneg ‖g1 s‖))
        linarith
    have hsum_ge : ∑ r : Bool, ∑ s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2) ≤
        ∑ r : Bool, ∑ s : Bool, ‖M r s‖ ^ 2 :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hterm_ge r s
    have h1 : (∑ r : Bool, ∑ s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2)) = (4 : ℝ)⁻¹ := by
      simp_rw [← Finset.mul_sum, Fintype.sum_bool, add_comm]
      rw [gate1_unit_vec (C.w1 (ctrlWire n a)) true, mul_one, mul_one,
        gate1_unit_vec (C.w1 (ctrlWire n a)) false, mul_one]
    linarith
  have hph_pos : 0 < (‖phiOut C yStar zOut‖ ^ 2) ^ 2 := by
    have := norm_pos_iff.mpr hzOut; positivity
  nlinarith

/-- Step 4 of PFGT (Case 1): if `n ≥ 3` and some target `t ∈ T ∩ S₁` lies outside `Dc`,
`case1_lhs_pos` and `case1_rhs_zero` yield an immediate contradiction. -/
private lemma fanout_case1_contradiction {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ C.l1.blockOf (ctrlWire n a))
    (htNotDc : C.l2.blockOf (inWire (a := a) t) ≠ C.l2.blockOf (ctrlWire n a)) : False := by
  classical
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let S₁' := S₁.erase (ctrlWire n a)
  have hstruct := fanout_outsideControl_structure C hC
  have hcard_out : (Finset.univ.filter fun i : Fin n => inWire (a := a) i ∉ S₁).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj =>
      (hstruct j (Finset.mem_filter.mp hj).2).2.1 i (Finset.mem_filter.mp hi).2
  have hcard_in : 1 < (Finset.univ.filter fun i : Fin n => inWire (a := a) i ∈ S₁).card := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => inWire (a := a) i ∈ S₁)
    rw [Finset.card_univ, Fintype.card_fin] at htot; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp hcard_in
  have hi1S' : inWire (a := a) i₁ ∈ S₁' := inWire_mem_erase_ctrl (Finset.mem_filter.mp hi₁).2
  have hi2S' : inWire (a := a) i₂ ∈ S₁' := inWire_mem_erase_ctrl (Finset.mem_filter.mp hi₂).2
  let yStar : Fin n → Bool := fun i =>
    if ‖gate1Entry (C.w1 (inWire (a := a) i)) true false‖ ^ 2 ≤ (2 : ℝ)⁻¹ then false else true
  have hp_le : ∀ i : Fin n,
      ‖gate1Entry (C.w1 (inWire (a := a) i)) true (yStar i)‖ ^ 2 ≤ (2 : ℝ)⁻¹ := fun i => by
    dsimp only [yStar]; split_ifs with h
    · exact h
    · nlinarith [gate1_true_sq_sum (C.w1 (inWire (a := a) i))]
  have hdelta_le : lhsDelta C yStar ≤ (4 : ℝ)⁻¹ := by
    unfold lhsDelta; split_ifs
    · have hi2er : inWire (a := a) i₂ ∈ S₁'.erase (inWire (a := a) i₁) :=
        Finset.mem_erase.mpr ⟨fun h => hi12 (inWire_injective h).symm, hi2S'⟩
      change ∏ q ∈ S₁', ‖gate1Entry (C.w1 q) true (parityInput n a yStar false q)‖ ^ 2 ≤ _
      rw [← Finset.mul_prod_erase S₁' _ hi1S', ← Finset.mul_prod_erase (S₁'.erase _) _ hi2er,
        parityInput_inWire, parityInput_inWire]
      have hrest : (∏ q ∈ (S₁'.erase (inWire (a := a) i₁)).erase (inWire (a := a) i₂),
          ‖gate1Entry (C.w1 q) true (parityInput n a yStar false q)‖ ^ 2) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _
      have hrest0 : 0 ≤ ∏ q ∈ (S₁'.erase (inWire (a := a) i₁)).erase (inWire (a := a) i₂),
          ‖gate1Entry (C.w1 q) true (parityInput n a yStar false q)‖ ^ 2 :=
        Finset.prod_nonneg fun _ _ => sq_nonneg _
      have h12 : ‖gate1Entry (C.w1 (inWire (a := a) i₁)) true (yStar i₁)‖ ^ 2 *
          ‖gate1Entry (C.w1 (inWire (a := a) i₂)) true (yStar i₂)‖ ^ 2 ≤ (4 : ℝ)⁻¹ := by
        nlinarith [hp_le i₁, hp_le i₂,
          sq_nonneg ‖gate1Entry (C.w1 (inWire (a := a) i₁)) true (yStar i₁)‖,
          sq_nonneg ‖gate1Entry (C.w1 (inWire (a := a) i₂)) true (yStar i₂)‖]
      nlinarith [mul_nonneg (sq_nonneg ‖gate1Entry (C.w1 (inWire (a := a) i₁)) true (yStar i₁)‖)
        (sq_nonneg ‖gate1Entry (C.w1 (inWire (a := a) i₂)) true (yStar i₂)‖)]
    · norm_num
  obtain ⟨zOut, hzOut⟩ := phiOut_exists_ne_zero C yStar
  have hpos := case1_lhs_pos C yStar hdelta_le zOut hzOut
  have hzero : ∑ bc0 : Bool, ∑ bc1 : Bool,
      ‖∑ u : {q // q ∈ S₁'} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun bc0 _ => Finset.sum_eq_zero fun bc1 _ => by
      rw [case1_rhs_zero C hC htS1 htNotDc yStar zOut bc0 bc1, norm_zero, zero_pow two_ne_zero]
  linarith

private noncomputable def case2ProbT {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ zOff : {q // q ∉ targetSet n a} → Bool,
    ‖∑ zT : {q // q ∈ targetSet n a} → Bool,
      star (∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)) *
        (phiIn C y b ((splitSubEquiv (targetSet n a)).symm (zT, zOff)) *
          phiOut C y ((splitSubEquiv (targetSet n a)).symm (zT, zOff)))‖ ^ 2

private lemma targetSet_subset_erase_ctrl {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a)) :
    targetSet n a ⊆ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a) := fun _ hq => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact inWire_mem_erase_ctrl (hallS1 i)

private noncomputable def case2OffEquiv {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a)) :
    ({q // q ∉ targetSet n a} → Bool) ≃
      (Bool × ({q // q ∈ ((C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) \
        targetSet n a} → Bool)) ×
      ({q // q ∉ C.l1.blockOf (ctrlWire n a)} → Bool) :=
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  { toFun := fun zO =>
      ((zO ⟨ctrlWire n a, ctrlWire_notMem_targetSet n a⟩,
        fun q => zO ⟨q.val, (Finset.mem_sdiff.mp q.property).2⟩),
       fun q => zO ⟨q.val, fun ht => q.property (Finset.mem_of_mem_erase (hT_sub_S1' ht))⟩)
    invFun := fun p q =>
      if h1 : q.val = ctrlWire n a then p.1.1
      else if h2 : q.val ∈ S₁ then p.1.2 ⟨q.val, Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨h1, h2⟩, q.property⟩⟩
      else p.2 ⟨q.val, h2⟩
    left_inv := fun zO => funext fun q => by
      by_cases h1 : q.val = ctrlWire n a
      · simp only [h1, ↓reduceDIte]
        exact congrArg zO (Subtype.ext h1.symm)
      · by_cases h2 : q.val ∈ S₁ <;> simp [h1, h2]
    right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext (by simp)
      (funext fun q => by
        have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp q.property).1).1
        have hS : q.val ∈ S₁ := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp q.property).1
        simp [hne, hS]))
      (funext fun q => by
        have hqnot : q.val ∉ S₁ := q.property
        have hne : q.val ≠ ctrlWire n a :=
          fun h => hqnot (h.symm ▸ C.l1.mem_blockOf (ctrlWire n a))
        simp [hne, hqnot]) }

private noncomputable def case2Qproj {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) → ℂ)
    (zR : {q // q ∈ ((C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) \
      targetSet n a} → Bool) : ℂ :=
  let η : ({q // q ∈ targetSet n a} → Bool) → ℂ := fun zT =>
    ∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)
  cInner η (fun zT => v ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR)))

private noncomputable def case2PS1 {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) → ℂ) : ℝ :=
  cNormSq (case2Qproj C hallS1 bStar y v)

private lemma case2ProbT_inner_split {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) (bc : Bool)
    (zR : {q // q ∈ ((C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)) \
      targetSet n a} → Bool)
    (zO : {q // q ∉ C.l1.blockOf (ctrlWire n a)} → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) :
    let S₁ := C.l1.blockOf (ctrlWire n a)
    let Tset := targetSet n a
    let eqvS1' := splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)
    let eqvOff := case2OffEquiv C hallS1
    let η : ({q // q ∈ Tset} → Bool) → ℂ := fun zT =>
      ∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)
    star (η zT) *
      (phiIn C y b ((splitSubEquiv Tset).symm (zT, eqvOff.symm ((bc, zR), zO))) *
        phiOut C y ((splitSubEquiv Tset).symm (zT, eqvOff.symm ((bc, zR), zO)))) =
    phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false) *
      (gate1Entry (C.w2 (ctrlWire n a)) bc false * gate1Entry (C.w1 (ctrlWire n a)) false b *
        (star (η zT) * lhsV0 C y (eqvS1'.symm (zT, zR))) +
       gate1Entry (C.w2 (ctrlWire n a)) bc true * gate1Entry (C.w1 (ctrlWire n a)) true b *
        (star (η zT) * lhsV1 C y (eqvS1'.symm (zT, zR)))) := by
  classical
  intro S₁ Tset eqvS1' eqvOff η
  let S₁' := S₁.erase (ctrlWire n a)
  let hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  let zz := (splitSubEquiv Tset).symm (zT, eqvOff.symm ((bc, zR), zO))
  have hOut_eq : phiOut C y zz =
      phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false) :=
    phiOut_congr C y fun q hq => by
      have hq' : q ∉ S₁ := hq
      have hqT : q ∉ Tset := fun ht => hq' (Finset.mem_of_mem_erase (hT_sub_S1' ht))
      have hne : q ≠ ctrlWire n a := fun h => hq' (h ▸ C.l1.mem_blockOf (ctrlWire n a))
      simp [zz, splitSubEquiv, hqT, eqvOff, case2OffEquiv, S₁, hne, hq']
  have hc_eq : zz (ctrlWire n a) = bc := by
    have hctrlT : ctrlWire n a ∉ Tset := ctrlWire_notMem_targetSet n a
    simp [zz, splitSubEquiv, hctrlT, eqvOff, case2OffEquiv]
  have hS1'_eq : (fun q : {q // q ∈ S₁'} => zz q.val) = eqvS1'.symm (zT, zR) :=
    funext fun q => by
      have hne := (Finset.mem_erase.mp q.property).1
      have hS := Finset.mem_of_mem_erase q.property
      by_cases hqT : q.val ∈ Tset <;>
        simp [zz, splitSubEquiv, hqT, eqvOff, case2OffEquiv, S₁, Tset, hne, hS,
          eqvS1', splitSubsetEquiv]
  change star (η zT) * (phiIn C y b zz * phiOut C y zz) = _
  rw [hOut_eq, phiIn_split_ctrl_eq C y b zz, hc_eq, hS1'_eq]
  ring

private lemma case2ProbT_eq_ctrl_convex {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) :
    case2ProbT C bStar y b =
      ‖gate1Entry (C.w1 (ctrlWire n a)) false b‖ ^ 2 * case2PS1 C hallS1 bStar y (lhsV0 C y) +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true b‖ ^ 2 * case2PS1 C hallS1 bStar y (lhsV1 C y) := by
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let S₁' := S₁.erase (ctrlWire n a)
  let Tset := targetSet n a
  let eqvOff := case2OffEquiv C hallS1
  let η : ({q // q ∈ Tset} → Bool) → ℂ := fun zT =>
    ∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)
  unfold case2ProbT
  rw [← eqvOff.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (p1 : Bool × ({q // q ∈ S₁' \ Tset} → Bool)) (zO : {q // q ∉ S₁} → Bool),
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (η zT) *
          (phiIn C y b ((splitSubEquiv Tset).symm (zT, eqvOff.symm (p1, zO))) *
            phiOut C y ((splitSubEquiv Tset).symm (zT, eqvOff.symm (p1, zO))))‖ ^ 2 =
      ‖phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false)‖ ^ 2 *
      ‖gate1Entry (C.w2 (ctrlWire n a)) p1.1 false *
          (gate1Entry (C.w1 (ctrlWire n a)) false b *
            case2Qproj C hallS1 bStar y (lhsV0 C y) p1.2) +
       gate1Entry (C.w2 (ctrlWire n a)) p1.1 true *
          (gate1Entry (C.w1 (ctrlWire n a)) true b *
            case2Qproj C hallS1 bStar y (lhsV1 C y) p1.2)‖ ^ 2 := by
    rintro ⟨bc, zR⟩ zO
    rw [Finset.sum_congr rfl fun zT _ =>
      case2ProbT_inner_split C hallS1 bStar y b bc zR zO zT]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, norm_mul, mul_pow]
    refine congrArg (_ * ·) (congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_)
    dsimp only [case2Qproj, cInner, η]
    ring
  refine (Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun zO _ => hterm p1 zO).trans ?_
  rw [Finset.sum_comm]
  have hOut1 : ∑ zO : {q // q ∉ S₁} → Bool,
      ‖phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false)‖ ^ 2 = 1 :=
    phiOut_norm_sq C y
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hOut1, one_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hparseval : ∀ zR : {q // q ∈ S₁' \ Tset} → Bool,
      ∑ bc : Bool,
        ‖gate1Entry (C.w2 (ctrlWire n a)) bc false *
            (gate1Entry (C.w1 (ctrlWire n a)) false b *
              case2Qproj C hallS1 bStar y (lhsV0 C y) zR) +
         gate1Entry (C.w2 (ctrlWire n a)) bc true *
            (gate1Entry (C.w1 (ctrlWire n a)) true b *
              case2Qproj C hallS1 bStar y (lhsV1 C y) zR)‖ ^ 2 =
      ‖gate1Entry (C.w1 (ctrlWire n a)) false b *
          case2Qproj C hallS1 bStar y (lhsV0 C y) zR‖ ^ 2 +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true b *
          case2Qproj C hallS1 bStar y (lhsV1 C y) zR‖ ^ 2 := fun _ =>
    parseval_gate1_single (C.w2 (ctrlWire n a)) _ _
  simp_rw [hparseval, Finset.sum_add_distrib, norm_mul, mul_pow, ← Finset.mul_sum]
  rfl

private lemma case2_diff_le_abs_PS1 {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar) ≤
      |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| := by
  rw [case2ProbT_eq_ctrl_convex C hallS1 bStar y bStar,
    case2ProbT_eq_ctrl_convex C hallS1 bStar y (!bStar)]
  have h1 := gate1_unit_vec (C.w1 (ctrlWire n a)) bStar
  have h2 := gate1_unit_vec (C.w1 (ctrlWire n a)) (!bStar)
  have hrew :
      (‖gate1Entry (C.w1 (ctrlWire n a)) false bStar‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV0 C y) +
        ‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV1 C y)) -
      (‖gate1Entry (C.w1 (ctrlWire n a)) false (!bStar)‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV0 C y) +
        ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV1 C y)) =
      (‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
        ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2) *
      (case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)) := by
    linear_combination case2PS1 C hallS1 bStar y (lhsV0 C y) * h1 -
      case2PS1 C hallS1 bStar y (lhsV0 C y) * h2
  rw [hrew]
  have hcoeff : |‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
      ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) false bStar‖,
        sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖,
        sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) false (!bStar)‖,
        sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖]
  calc _ ≤ |(‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
          ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2) *
        (case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y))| :=
        le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ 1 * |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    _ = _ := one_mul _

private lemma case2PS1_le_cNormSq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) → ℂ) :
    case2PS1 C hallS1 bStar y v ≤ cNormSq v := by
  let eqvS1' := splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)
  let η : ({q // q ∈ targetSet n a} → Bool) → ℂ := fun zT =>
    ∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)
  have hη_norm : cNormSq η = 1 :=
    prod_norm_sq_unit (targetSet n a) (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q
  dsimp only [case2PS1, case2Qproj, cNormSq]
  rw [← eqvS1'.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun zR _ => ?_
  have hcs := cInner_norm_sq_le η (fun zT => v (eqvS1'.symm (zT, zR)))
  rw [hη_norm, one_mul] at hcs
  exact hcs

private lemma case2PS1_linComb {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool)
    (e0 e1 : ({q // q ∈ (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)} → Bool) → ℂ)
    (a0 a1 : ℝ) :
    case2PS1 C hallS1 bStar y (fun u => (a0 : ℂ) * e0 u + (a1 : ℂ) * e1 u) =
      a0 ^ 2 * case2PS1 C hallS1 bStar y e0 + a1 ^ 2 * case2PS1 C hallS1 bStar y e1 +
        2 * a0 * a1 *
          (cInner (case2Qproj C hallS1 bStar y e0) (case2Qproj C hallS1 bStar y e1)).re := by
  have hQp : case2Qproj C hallS1 bStar y (fun u => (a0 : ℂ) * e0 u + (a1 : ℂ) * e1 u) =
      fun zR => (a0 : ℂ) * case2Qproj C hallS1 bStar y e0 zR +
        (a1 : ℂ) * case2Qproj C hallS1 bStar y e1 zR := funext fun zR => by
    dsimp only [case2Qproj, cInner]
    let eqvS1' := splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)
    have h1 : ∀ zT,
        star (∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)) *
          ((a0 : ℂ) * e0 (eqvS1'.symm (zT, zR)) + (a1 : ℂ) * e1 (eqvS1'.symm (zT, zR))) =
        (a0 : ℂ) * (star (∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)) *
          e0 (eqvS1'.symm (zT, zR))) +
        (a1 : ℂ) * (star (∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)) *
          e1 (eqvS1'.symm (zT, zR))) :=
      fun _ => by ring
    simp_rw [eqvS1'] at h1
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [case2PS1]
  rw [hQp, cNormSq_linComb]

private lemma case2_PS1_diff_le_s {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool) {c s : ℝ}
    (hs0 : 0 ≤ s) (hs_ne : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc_def : c = 1 - 2 * lhsDelta C y)
    (hdiff_norm : cNormSq (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) = s ^ 2) :
    |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| ≤ s := by
  let S₁' := (C.l1.blockOf (ctrlWire n a)).erase (ctrlWire n a)
  let e0 : ({q // q ∈ S₁'} → Bool) → ℂ := lhsV0 C y
  let e1 : ({q // q ∈ S₁'} → Bool) → ℂ :=
    fun u => ((s⁻¹ : ℝ) : ℂ) * (lhsV1 C y u - (c : ℂ) * e0 u)
  have hv1_decomp : lhsV1 C y = fun u => (c : ℂ) * e0 u + (s : ℂ) * e1 u := funext fun u => by
    dsimp only [e1]
    have hss : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs_ne, Complex.ofReal_one]
    rw [← mul_assoc, hss, one_mul]
    ring
  have he0_norm : cNormSq e0 = 1 := lhsV0_norm_sq C y
  have he1_norm : cNormSq e1 = 1 := by
    have hsc : cNormSq e1 = (s⁻¹) ^ 2 * cNormSq (fun u => lhsV1 C y u - (c : ℂ) * e0 u) := by
      dsimp only [cNormSq, e1]
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← Finset.mul_sum]
    rw [hsc, hdiff_norm, ← mul_pow, inv_mul_cancel₀ hs_ne, one_pow]
  have he0_e1_orth : cInner e0 e1 = 0 := by
    have hrew : ∀ u, star (e0 u) * e1 u =
        ((s⁻¹ : ℝ) : ℂ) * (star (e0 u) * lhsV1 C y u - (c : ℂ) * (star (e0 u) * e0 u)) :=
      fun _ => by dsimp only [e1]; ring
    simp only [cInner, hrew, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hv01 : ∑ u, star (e0 u) * lhsV1 C y u = (c : ℂ) := by
      rw [hc_def]
      exact lhsV0_inner_lhsV1 C y
    have hv00 : ∑ u, star (e0 u) * e0 u = 1 := lhsV0_inner_self C y
    rw [hv01, hv00]
    ring
  let p : ℝ := case2PS1 C hallS1 bStar y e0
  let q : ℝ := case2PS1 C hallS1 bStar y e1
  let r : ℝ := (cInner (case2Qproj C hallS1 bStar y e0) (case2Qproj C hallS1 bStar y e1)).re
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 : p ≤ 1 := (case2PS1_le_cNormSq C hallS1 bStar y e0).trans he0_norm.le
  have hq1 : q ≤ 1 := (case2PS1_le_cNormSq C hallS1 bStar y e1).trans he1_norm.le
  have hr1 : r ^ 2 ≤ p * q :=
    sq_le_mul_of_quad_nonneg hp0 fun t => by
      have hnn : 0 ≤ case2PS1 C hallS1 bStar y (fun u => (t : ℂ) * e0 u + ((1 : ℝ) : ℂ) * e1 u) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [case2PS1_linComb] at hnn
      linarith
  have hr2 : r ^ 2 ≤ (1 - p) * (1 - q) := by
    have h := sq_le_mul_of_quad_nonneg (a := 1 - p) (b := 1 - q) (r := -r) (by linarith) fun t => by
      have hb := case2PS1_le_cNormSq C hallS1 bStar y
        (fun u => (t : ℂ) * e0 u + ((1 : ℝ) : ℂ) * e1 u)
      rw [case2PS1_linComb, cNormSq_linComb, he0_norm, he1_norm, he0_e1_orth] at hb
      simp only [Complex.zero_re] at hb
      linarith
    simpa using h
  have hdiff_eq : case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y) =
      s ^ 2 * (q - p) + 2 * c * s * r := by
    rw [hv1_decomp, case2PS1_linComb]
    change c ^ 2 * p + s ^ 2 * q + 2 * c * s * r - p = _
    linear_combination p * hcs
  rw [hdiff_eq]
  exact variational_two_by_two_bound hp0 hp1 hq0 hq1 hr1 hr2 hs0 hcs

private lemma case2_left_pt {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar) ≤
      2 * Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) := by
  have hdiff_le := case2_diff_le_abs_PS1 C hallS1 bStar y
  let δ : ℝ := lhsDelta C y
  have hδ := lhsDelta_mem_Icc C y
  let c : ℝ := 1 - 2 * δ
  let s : ℝ := 2 * Real.sqrt (δ * (1 - δ))
  have hs0 : 0 ≤ s := by positivity
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq : s ^ 2 = 4 * (δ * (1 - δ)) := by
      dsimp only [s]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hδ.1 (by linarith [hδ.2]))]
      ring
    dsimp only [c]
    linarith
  have hdiff_norm : cNormSq (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) = s ^ 2 := by
    have heq : (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) =
        (fun u => ((1 : ℝ) : ℂ) * lhsV1 C y u + ((-c : ℝ) : ℂ) * lhsV0 C y u) := by
      funext u
      push_cast
      ring
    rw [heq, cNormSq_linComb]
    have h10 : (cInner (lhsV1 C y) (lhsV0 C y)).re = c := by
      rw [lhsV1_inner_lhsV0, Complex.ofReal_re]
    have h0 : cNormSq (lhsV0 C y) = 1 := lhsV0_norm_sq C y
    have h1 : cNormSq (lhsV1 C y) = 1 := lhsV1_norm_sq C y
    rw [h0, h1, h10]
    linarith
  by_cases hs_zero : s = 0
  · rw [hs_zero, zero_pow two_ne_zero] at hdiff_norm
    have hv_eq : ∀ u, lhsV1 C y u = (c : ℂ) * lhsV0 C y u := fun u => by
      have hle := Finset.single_le_sum (f := fun u => ‖lhsV1 C y u - (c : ℂ) * lhsV0 C y u‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
      rw [cNormSq] at hdiff_norm
      rw [hdiff_norm] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
    have hPeq : case2PS1 C hallS1 bStar y (lhsV1 C y) = case2PS1 C hallS1 bStar y (lhsV0 C y) :=
      Finset.sum_congr rfl fun zR _ => by
        have hQp : case2Qproj C hallS1 bStar y (lhsV1 C y) zR =
            (c : ℂ) * case2Qproj C hallS1 bStar y (lhsV0 C y) zR := by
          dsimp only [case2Qproj, cInner]
          simp_rw [hv_eq]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hQp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          show c ^ 2 = 1 by rw [hs_zero] at hcs; linarith, one_mul]
    rw [hPeq, sub_self, abs_zero] at hdiff_le
    linarith
  · exact hdiff_le.trans (case2_PS1_diff_le_s C hallS1 bStar y hs0 hs_zero hcs rfl hdiff_norm)

private lemma sum_lhsDelta_le_one {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (hS1_mem : C.l1.blockOf (ctrlWire n a) ∈ C.l1.blocks) :
    ∑ y : Fin n → Bool, lhsDelta C y ≤ 1 := by
  classical
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let S₁' := S₁.erase (ctrlWire n a)
  let Tset := targetSet n a
  have hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  have hterm : ∀ y : Fin n → Bool,
      lhsDelta C y =
        (∏ i : Fin n, ‖gate1Entry (C.w1 (inWire (a := a) i)) true (y i)‖ ^ 2) *
        (∏ q ∈ S₁' \ Tset, ‖gate1Entry (C.w1 q) true false‖ ^ 2) := fun y => by
    unfold lhsDelta
    rw [ite_eq_left hS1_mem]
    change ∏ q ∈ S₁', ‖gate1Entry (C.w1 q) true (parityInput n a y false q)‖ ^ 2 = _
    rw [← Finset.prod_sdiff hT_sub_S1', mul_comm]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun q hq => ?_)
    · dsimp only [Tset, targetSet]
      rw [Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
      exact Finset.prod_congr rfl fun i _ => by rw [parityInput_inWire]
    · have hnotlt : ¬ q.val < n := fun h => (Finset.mem_sdiff.mp hq).2 (mem_targetSet_iff.mpr h)
      have hval : q.val ≠ n := fun h =>
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1 (Fin.ext h)
      simp [parityInput, hnotlt, hval]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum1 : ∑ y : Fin n → Bool,
      ∏ i : Fin n, ‖gate1Entry (C.w1 (inWire (a := a) i)) true (y i)‖ ^ 2 = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      ‖gate1Entry (C.w1 (inWire (a := a) i)) true b‖ ^ 2)]
    exact Finset.prod_eq_one fun i _ => by
      rw [Fintype.sum_bool, add_comm]
      exact gate1_true_sq_sum _
  rw [hsum1, one_mul]
  exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _

private lemma sum_lhsDelta_quad_le {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a))
    (hsum_delta_le : ∑ y : Fin n → Bool, lhsDelta C y ≤ 1) :
    ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) ≤ 1 - (2 ^ n : ℝ)⁻¹ := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let S := ∑ y : Fin n → Bool, lhsDelta C y
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => (lhsDelta_mem_Icc C y).1
  have hS_step : ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) ≤
      S - S ^ 2 * (2 ^ n : ℝ)⁻¹ := by
    have hrew : ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) =
        S - ∑ y : Fin n → Bool, lhsDelta C y ^ 2 := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 := mul_le_mul_of_nonneg_right (sum_mul_sq_univ_bool (lhsDelta C))
      (inv_nonneg.mpr h2n_pos.le)
    have hcancel : (2 ^ n : ℝ) * (∑ y : Fin n → Bool, lhsDelta C y ^ 2) * (2 ^ n : ℝ)⁻¹ =
        ∑ y : Fin n → Bool, lhsDelta C y ^ 2 := by field_simp
    linarith
  have h2n_ge2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have h2 : (2 : ℕ) ≤ 2 ^ n :=
      le_trans (show 2 ≤ 2 ^ 1 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h2
  have hinv : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ h2n_pos (by norm_num)]
    linarith
  have hfac : (1 - (2 ^ n : ℝ)⁻¹) - (S - S ^ 2 * (2 ^ n : ℝ)⁻¹) =
      (1 - S) * (1 - (1 + S) * (2 ^ n : ℝ)⁻¹) := by ring
  have hquad_S : S - S ^ 2 * (2 ^ n : ℝ)⁻¹ ≤ 1 - (2 ^ n : ℝ)⁻¹ := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - S by linarith)
      (show 0 ≤ 1 - (1 + S) * (2 ^ n : ℝ)⁻¹ by nlinarith)]
  exact hS_step.trans hquad_S

private lemma case2_left_avg {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a))
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (hS1_mem : C.l1.blockOf (ctrlWire n a) ∈ C.l1.blocks) (bStar : Bool) :
    ((2 ^ n : ℝ)⁻¹) * ∑ y : Fin n → Bool,
      (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) ≤
      2 * Real.sqrt ((2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹)) := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by
    have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    exact_mod_cast h1
  have h1 : ∑ y : Fin n → Bool, (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) ≤
      2 * ∑ y : Fin n → Bool, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => case2_left_pt C hallS1 bStar y
  have hcs1 : (∑ y : Fin n → Bool, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))) ^ 2 ≤
      (2 ^ n : ℝ) * ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) := by
    have h := sum_mul_sq_univ_bool fun y => Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))
    have hsq : ∀ y, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) ^ 2 =
        lhsDelta C y * (1 - lhsDelta C y) := fun y =>
      Real.sq_sqrt (mul_nonneg (lhsDelta_mem_Icc C y).1 (by linarith [(lhsDelta_mem_Icc C y).2]))
    simpa [hsq] using h
  have hquad := sum_lhsDelta_quad_le hn C (sum_lhsDelta_le_one C hallS1 hS1_mem)
  have hsq_bound : ((2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → Bool,
      Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))) ^ 2 ≤ (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) := by
    rw [mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hcs1 (sq_nonneg ((2 ^ n : ℝ)⁻¹))
    have hsimp : (2 ^ n : ℝ)⁻¹ ^ 2 * ((2 ^ n : ℝ) * ∑ y, lhsDelta C y * (1 - lhsDelta C y)) =
        (2 ^ n : ℝ)⁻¹ * ∑ y, lhsDelta C y * (1 - lhsDelta C y) := by field_simp
    rw [hsimp] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr h2n_pos.le))
  have hsqrt_le : (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → Bool,
      Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) ≤
      Real.sqrt ((2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹)) :=
    le_of_sq_le_sq (by
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr h2n_pos.le)
        (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h2n_ge1))]
      exact hsq_bound)
      (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2n_pos.le)
  linarith

private lemma targetSet_subset_Dc {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a)) :
    targetSet n a ⊆ C.l2.blockOf (ctrlWire n a) := fun _ hq => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact hallDc i

private lemma case2_probT_rhs_inner {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a))
    (hDc_mem : C.l2.blockOf (ctrlWire n a) ∈ C.l2.blocks)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool)
    (zR : {q // q ∈ C.l2.blockOf (ctrlWire n a) \ targetSet n a} → Bool)
    (zExt : {q // q ∉ C.l2.blockOf (ctrlWire n a)} → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) :
    let Dc := C.l2.blockOf (ctrlWire n a)
    let Tset := targetSet n a
    let R := Dc \ Tset
    let eqvDc := splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)
    let zRef : Fin (n + 1 + a) → Bool := fun q => if h : q ∉ Dc then zExt ⟨q, h⟩ else false
    let sExt : ℂ := ∏ B ∈ C.l2.blocks.filter (· ≠ Dc), czSign B zRef
    star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
      (phiIn C y b ((splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))) *
        phiOut C y ((splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt)))) =
    (sExt * ∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)) *
    (star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
      ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
        then (-1 : ℂ) else 1) *
        (∏ q : {q // q ∈ Tset}, rhsAlpha C y b q.val (zT q)) *
        (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)))) := by
  classical
  intro Dc Tset R eqvDc zRef sExt
  have hT_sub_Dc := targetSet_subset_Dc C hallDc
  let zz := (splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))
  rw [phiIn_mul_phiOut_eq_rhs C hC y b zz]
  have hzz_eq : zz = mergeSub Dc zz zRef := funext fun q => by
    by_cases hqD : q ∈ Dc
    · simp [mergeSub, hqD]
    · have hqT : q ∉ Tset := fun ht => hqD (hT_sub_Dc ht)
      simp [mergeSub, hqD, zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, zRef]
  have hbl : (∏ B ∈ C.l2.blocks, czSign B zz) =
      (if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
        then (-1 : ℂ) else 1) * sExt := by
    conv_lhs => rw [hzz_eq]
    rw [l2_blocks_split C.l2 (ctrlWire n a) zz zRef, ite_eq_left hDc_mem]
    refine congrArg (· * sExt) (if_congr ⟨fun hall => ⟨fun q => ?_, fun q => ?_⟩, ?_⟩ rfl rfl)
    · simpa [zz, splitSubEquiv, q.property] using hall q.val (hT_sub_Dc q.property)
    · have hqT := (Finset.mem_sdiff.mp q.property).2
      have hqD := (Finset.mem_sdiff.mp q.property).1
      simpa [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, hqD] using
        hall q.val hqD
    · rintro ⟨h1, h2⟩ q hqD
      have hqD' : q ∈ Dc := hqD
      by_cases hqT : q ∈ Tset
      · simpa [zz, splitSubEquiv, hqT] using h1 ⟨q, hqT⟩
      · simpa [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, hqD'] using
          h2 ⟨q, Finset.mem_sdiff.mpr ⟨hqD', hqT⟩⟩
  have hpr : (∏ q : Fin (n + 1 + a), rhsAlpha C y b q (zz q)) =
      (∏ q : {q // q ∈ Tset}, rhsAlpha C y b q.val (zT q)) *
        (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)) *
        (∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)) := by
    rw [prod_split_sub Dc (fun q => rhsAlpha C y b q (zz q))]
    have hDc_part : (∏ q : {q // q ∈ Dc}, rhsAlpha C y b q.val (zz q.val)) =
        (∏ q : {q // q ∈ Tset}, rhsAlpha C y b q.val (zT q)) *
          (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)) := by
      rw [Finset.prod_coe_sort Dc (fun q => rhsAlpha C y b q (zz q)),
        ← Finset.prod_sdiff hT_sub_Dc, mul_comm,
        ← Finset.prod_coe_sort Tset, ← Finset.prod_coe_sort R]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun q _ => by simp [zz, splitSubEquiv, q.property])
        (Finset.prod_congr rfl fun q _ => by
          have hqT := (Finset.mem_sdiff.mp q.property).2
          have hqD := (Finset.mem_sdiff.mp q.property).1
          simp [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, hqD])
    rw [hDc_part]
    exact congrArg _ (Finset.prod_congr rfl fun q _ => by
      have hqT : q.val ∉ Tset := fun ht => q.property (hT_sub_Dc ht)
      simp [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, q.property])
  rw [hbl, hpr]
  ring

private lemma case2_probT_rhs {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a))
    (hDc_mem : C.l2.blockOf (ctrlWire n a) ∈ C.l2.blocks)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) :
    let Dc := C.l2.blockOf (ctrlWire n a)
    let Tset := targetSet n a
    let R := Dc \ Tset
    case2ProbT C bStar y b =
      ∑ zR : {q // q ∈ R} → Bool,
        ‖∑ zT : {q // q ∈ Tset} → Bool,
          star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
            ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
              then (-1 : ℂ) else 1) *
              (∏ q : {q // q ∈ Tset}, rhsAlpha C y b q.val (zT q)) *
              (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)))‖ ^ 2 := by
  intro Dc Tset R
  let eqvDc := splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)
  unfold case2ProbT
  rw [← eqvDc.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (zR : {q // q ∈ R} → Bool) (zExt : {q // q ∉ Dc} → Bool),
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          (phiIn C y b ((splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))) *
            phiOut C y ((splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))))‖ ^ 2 =
      ‖∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)‖ ^ 2 *
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            (∏ q : {q // q ∈ Tset}, rhsAlpha C y b q.val (zT q)) *
            (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)))‖ ^ 2 := by
    intro zR zExt
    have hsExt_norm : ‖∏ B ∈ C.l2.blocks.filter (· ≠ Dc),
        czSign B (fun q => if h : q ∉ Dc then zExt ⟨q, h⟩ else false)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun _ _ => by unfold czSign; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun zT _ =>
      case2_probT_rhs_inner C hC hallDc hDc_mem bStar y b zR zExt zT]
    rw [← Finset.mul_sum, norm_mul, norm_mul, hsExt_norm, one_mul, mul_pow]
  refine (Finset.sum_congr rfl fun zR _ =>
    Finset.sum_congr rfl fun zExt _ => hterm zR zExt).trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [prod_norm_sq_unit' (fun q : {q // q ∉ Dc} => rhsAlpha C y b q.val)
    fun q => rhsAlpha_unit C y b q.val, one_mul]

private lemma case2_probT_bStar_eq {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a))
    (hDc_mem : C.l2.blockOf (ctrlWire n a) ∈ C.l2.blocks)
    (bStar : Bool) (y : Fin n → Bool) :
    let Dc := C.l2.blockOf (ctrlWire n a)
    let Tset := targetSet n a
    let R := Dc \ Tset
    let sR := ∏ q ∈ R, ‖rhsAlpha C (fun _ => false) bStar q true‖ ^ 2
    let qT := ∏ q ∈ Tset, ‖rhsAlpha C y bStar q true‖ ^ 2
    case2ProbT C bStar y bStar = 1 - 4 * sR * qT * (1 - qT) := by
  classical
  intro Dc Tset R sR qT
  rw [case2_probT_rhs C hC hallDc hDc_mem bStar y bStar]
  have hterm : ∀ zR : {q // q ∈ R} → Bool,
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
            (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)))‖ ^ 2 =
      ‖∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)‖ ^ 2 -
        if ∀ q : {q // q ∈ R}, zR q = true then
          ‖∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)‖ ^ 2 * (4 * qT * (1 - qT))
        else 0 := fun zR => by
    have hpull : ∀ zT : {q // q ∈ Tset} → Bool,
        star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
            (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q))) =
        (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)) *
          (((‖∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)‖ ^ 2 : ℝ) : ℂ) +
            if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true) then
              (-2 : ℂ) * ((‖∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)‖ ^ 2 : ℝ) : ℂ)
            else 0) := fun zT => by
      have hm : star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) =
          ((‖∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul_self_eq_norm_sq, Complex.ofReal_pow]
      split_ifs
      · linear_combination -(∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)) * hm
      · linear_combination (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)) * hm
    simp_rw [hpull, ← Finset.mul_sum, norm_mul, mul_pow, Finset.sum_add_distrib]
    rw [← Complex.ofReal_sum,
      prod_norm_sq_unit Tset (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q,
      Complex.ofReal_one]
    by_cases hzR : ∀ q : {q // q ∈ R}, zR q = true
    · simp only [eq_true hzR, and_true, ↓reduceIte]
      rw [sum_ite_all_true]; dsimp only
      rw [prod_coe_sort_norm_sq Tset (fun q => rhsAlpha C y bStar q true)]
      have heqC : (1 : ℂ) + (-2 : ℂ) * (qT : ℂ) = ((1 - 2 * qT : ℝ) : ℂ) := by push_cast; ring
      rw [heqC, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    · simp only [eq_false hzR, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero, norm_one,
        one_pow, mul_one, sub_zero]
  refine (Finset.sum_congr rfl fun zR _ => hterm zR).trans ?_
  rw [Finset.sum_sub_distrib,
    prod_norm_sq_unit R (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q, sum_ite_all_true]
  dsimp only; rw [prod_coe_sort_norm_sq R (fun q => rhsAlpha C y bStar q true)]
  have hsEq : (∏ q ∈ R, ‖rhsAlpha C y bStar q true‖ ^ 2) = sR :=
    Finset.prod_congr rfl fun q hq => by
      rw [rhsAlpha_indep_y C y bStar true (Finset.mem_sdiff.mp hq).2]
  rw [hsEq]; ring

private lemma case2_qT_mul_not_le {n a : ℕ} (C : Depth2QAC (n + 1 + a))
    (bStar : Bool) (y : Fin n → Bool) :
    (∏ q ∈ targetSet n a, ‖rhsAlpha C y bStar q true‖ ^ 2) *
      (∏ q ∈ targetSet n a, ‖rhsAlpha C y (!bStar) q true‖ ^ 2) ≤ (4 ^ n : ℝ)⁻¹ := by
  dsimp only [targetSet]
  rw [← Finset.prod_mul_distrib, Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
  calc (∏ i : Fin n, ‖rhsAlpha C y bStar (inWire (a := a) i) true‖ ^ 2 *
          ‖rhsAlpha C y (!bStar) (inWire (a := a) i) true‖ ^ 2)
      ≤ ∏ _i : Fin n, (4 : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          fun i _ => by
            have hsum := rhsAlpha_true_sq_sum C y bStar (q := inWire (a := a) i)
              (Nat.le_of_lt i.isLt)
            nlinarith [sq_nonneg (‖rhsAlpha C y bStar (inWire (a := a) i) true‖ ^ 2 -
              ‖rhsAlpha C y (!bStar) (inWire (a := a) i) true‖ ^ 2)]
    _ = (4 ^ n : ℝ)⁻¹ := by simp

private lemma case2_probT_not_le {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a))
    (hDc_mem : C.l2.blockOf (ctrlWire n a) ∈ C.l2.blocks)
    (bStar : Bool) (y : Fin n → Bool) :
    let Dc := C.l2.blockOf (ctrlWire n a)
    let Tset := targetSet n a
    let R := Dc \ Tset
    let sR := ∏ q ∈ R, ‖rhsAlpha C (fun _ => false) (!bStar) q true‖ ^ 2
    case2ProbT C bStar y (!bStar) ≤ 4 * sR * (4 ^ n : ℝ)⁻¹ := by
  classical
  intro Dc Tset R sR
  let qT : Bool → ℝ := fun b => ∏ q ∈ Tset, ‖rhsAlpha C y b q true‖ ^ 2
  rw [case2_probT_rhs C hC hallDc hDc_mem bStar y (!bStar)]
  have hterm : ∀ zR : {q // q ∈ R} → Bool,
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            (∏ q : {q // q ∈ Tset}, rhsAlpha C y (!bStar) q.val (zT q)) *
            (∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q)))‖ ^ 2 =
      if ∀ q : {q // q ∈ R}, zR q = true then
        4 * ‖∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q)‖ ^ 2 *
          (qT bStar * qT (!bStar))
      else 0 := fun zR => by
    have hpull : ∀ zT : {q // q ∈ Tset} → Bool,
        star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            (∏ q : {q // q ∈ Tset}, rhsAlpha C y (!bStar) q.val (zT q)) *
            (∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q))) =
        (∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q)) *
          (star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
            (∏ q : {q // q ∈ Tset}, rhsAlpha C y (!bStar) q.val (zT q)) +
          if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true) then
            (-2 : ℂ) * (star (∏ q : {q // q ∈ Tset}, rhsAlpha C y bStar q.val (zT q)) *
              (∏ q : {q // q ∈ Tset}, rhsAlpha C y (!bStar) q.val (zT q))) else 0) := fun _ => by
      split_ifs <;> ring
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h0T : inWire (a := a) ⟨0, by omega⟩ ∈ Tset :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    rw [orth_prod_V C h0T y bStar, zero_add]
    by_cases hzR : ∀ q : {q // q ∈ R}, zR q = true
    · simp only [eq_true hzR, and_true, ↓reduceIte]
      rw [sum_ite_all_true]
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_star,
        mul_pow, mul_pow, mul_pow,
        prod_coe_sort_norm_sq Tset (fun q => rhsAlpha C y bStar q true),
        prod_coe_sort_norm_sq Tset (fun q => rhsAlpha C y (!bStar) q true)]
      ring
    · simp only [eq_false hzR, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, norm_zero,
        zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl fun zR _ => hterm zR, sum_ite_all_true]
  dsimp only
  rw [prod_coe_sort_norm_sq R (fun q => rhsAlpha C y (!bStar) q true)]
  have hsEq : (∏ q ∈ R, ‖rhsAlpha C y (!bStar) q true‖ ^ 2) = sR :=
    Finset.prod_congr rfl fun q hq => by
      rw [rhsAlpha_indep_y C y (!bStar) true (Finset.mem_sdiff.mp hq).2]
  rw [hsEq]
  have hqprod := case2_qT_mul_not_le C bStar y
  have hs0 : 0 ≤ sR := Finset.prod_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma case2_sR_sum_le_one {n a : ℕ} (C : Depth2QAC (n + 1 + a)) :
    let R := C.l2.blockOf (ctrlWire n a) \ targetSet n a
    (∏ q ∈ R, ‖rhsAlpha C (fun _ => false) false q true‖ ^ 2) +
      (∏ q ∈ R, ‖rhsAlpha C (fun _ => false) true q true‖ ^ 2) ≤ 1 := by
  classical
  intro R
  have hctrl_R : ctrlWire n a ∈ R :=
    Finset.mem_sdiff.mpr ⟨C.l2.mem_blockOf (ctrlWire n a), ctrlWire_notMem_targetSet n a⟩
  have hle_ctrl : ∀ b : Bool,
      (∏ q ∈ R, ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2) ≤
        ‖rhsAlpha C (fun _ => false) b (ctrlWire n a) true‖ ^ 2 := fun b => by
    have hrest : (∏ q ∈ R.erase (ctrlWire n a),
        ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => rhsAlpha_norm_sq_le_one _ _ _ _ _
    have hrest0 : 0 ≤ ∏ q ∈ R.erase (ctrlWire n a),
        ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2 :=
      Finset.prod_nonneg fun _ _ => sq_nonneg _
    rw [← Finset.mul_prod_erase R _ hctrl_R]
    nlinarith [sq_nonneg ‖rhsAlpha C (fun _ => false) b (ctrlWire n a) true‖]
  have hsum1 := rhsAlpha_true_sq_sum C (fun _ => false) false
    (q := ctrlWire n a) (by simp [ctrlWire])
  simp only [Bool.not_false] at hsum1
  linarith [hle_ctrl false, hle_ctrl true]

private lemma case2_sum_qT_eq_one {n a : ℕ} (C : Depth2QAC (n + 1 + a)) (bStar : Bool) :
    ∑ y : Fin n → Bool, (∏ q ∈ targetSet n a, ‖rhsAlpha C y bStar q true‖ ^ 2) = 1 := by
  have heq : ∀ y : Fin n → Bool,
      (∏ q ∈ targetSet n a, ‖rhsAlpha C y bStar q true‖ ^ 2) =
        ∏ i : Fin n, ‖gate1Entry (star (C.w3 (inWire (a := a) i))) true (y i ^^ bStar)‖ ^ 2 :=
    fun y => by
      dsimp only [targetSet]
      rw [Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
      exact Finset.prod_congr rfl fun i _ => by simp [rhsAlpha, parityInput_inWire]
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    ‖gate1Entry (star (C.w3 (inWire (a := a) i))) true (b ^^ bStar)‖ ^ 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases bStar
  · simp only [Bool.xor_false]
    rw [add_comm]
    exact gate1_true_sq_sum _
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    exact gate1_true_sq_sum _

private lemma case2_right_avg_alg {n : ℕ} (hn : 3 ≤ n) {s0 s1 q2 : ℝ}
    (hs0_nonneg : 0 ≤ s0) (hs0_le : s0 ≤ (2 : ℝ)⁻¹) (hs1_le : s1 ≤ 1 - s0)
    (hq2_ge : (2 ^ n : ℝ)⁻¹ ≤ q2) :
    1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * (4 ^ n : ℝ)⁻¹ ≤
      1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) - 4 * s1 * (4 ^ n : ℝ)⁻¹ := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h4eq : (4 ^ n : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹ := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv]
  have h1 : 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) ≤ 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 4 * s1 * (4 ^ n : ℝ)⁻¹ ≤ 4 * (1 - s0) * (4 ^ n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ h2n_pos (by norm_num)]
    have h2n : (2 : ℕ) ≤ 2 ^ n :=
      le_trans (show 2 ≤ 2 ^ 1 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h2n
  have hstep : 1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) - 4 * (1 - s0) * (4 ^ n : ℝ)⁻¹ ≤
      1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) - 4 * s1 * (4 ^ n : ℝ)⁻¹ := by linarith
  rw [h4eq] at hstep ⊢
  have hfac : (1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) -
        4 * (1 - s0) * ((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹)) -
      (1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * ((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹)) =
      2 * (2 ^ n : ℝ)⁻¹ * (1 - 2 * (2 ^ n : ℝ)⁻¹) * (1 - 2 * s0) +
        2 * ((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹) := by ring
  have hnn : 0 ≤ 2 * (2 ^ n : ℝ)⁻¹ * (1 - 2 * (2 ^ n : ℝ)⁻¹) * (1 - 2 * s0) +
      2 * ((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ)⁻¹) :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      (by positivity)
  linarith

private lemma case2_right_avg {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a))
    (hDc_mem : C.l2.blockOf (ctrlWire n a) ∈ C.l2.blocks) :
    ∃ bStar : Bool,
      1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * (4 ^ n : ℝ)⁻¹ ≤
        ((2 ^ n : ℝ)⁻¹) * ∑ y : Fin n → Bool,
          (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) := by
  classical
  let Dc := C.l2.blockOf (ctrlWire n a)
  let Tset := targetSet n a
  let R := Dc \ Tset
  let sR : Bool → ℝ := fun b => ∏ q ∈ R, ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2
  have hsR_nonneg : ∀ b, 0 ≤ sR b := fun _ => Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hsR_sum_le : sR false + sR true ≤ 1 := case2_sR_sum_le_one C
  let bStar : Bool := if sR false ≤ (2 : ℝ)⁻¹ then false else true
  have hsStar_le : sR bStar ≤ (2 : ℝ)⁻¹ := by
    dsimp only [bStar]
    split_ifs with h
    · exact h
    · linarith
  have hsb : sR (!bStar) ≤ 1 - sR bStar := by
    cases bStar <;> simp only [Bool.not_true, Bool.not_false] <;> linarith [hsR_sum_le]
  refine ⟨bStar, ?_⟩
  let qT : (Fin n → Bool) → Bool → ℝ := fun y b => ∏ q ∈ Tset, ‖rhsAlpha C y b q true‖ ^ 2
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsum_q : ∑ y : Fin n → Bool, qT y bStar = 1 := case2_sum_qT_eq_one C bStar
  have hsum_q2 : (2 ^ n : ℝ)⁻¹ ≤ ∑ y : Fin n → Bool, qT y bStar ^ 2 := by
    have h := sum_mul_sq_univ_bool (fun y => qT y bStar)
    rw [hsum_q, one_pow] at h
    have h2 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr h2n_pos.le)
    have hcancel : (2 ^ n : ℝ) * (∑ y : Fin n → Bool, qT y bStar ^ 2) * (2 ^ n : ℝ)⁻¹ =
        ∑ y : Fin n → Bool, qT y bStar ^ 2 := by field_simp
    linarith
  have hsum_ge : ∑ y : Fin n → Bool,
      (1 - 4 * sR bStar * qT y bStar * (1 - qT y bStar) - 4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹) ≤
      ∑ y : Fin n → Bool, (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) :=
    Finset.sum_le_sum fun y _ => by
      linarith [case2_probT_bStar_eq C hC hallDc hDc_mem bStar y,
        case2_probT_not_le hn C hC hallDc hDc_mem bStar y]
  have hsum_eval : ∑ y : Fin n → Bool,
      (1 - 4 * sR bStar * qT y bStar * (1 - qT y bStar) - 4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹) =
      (2 ^ n : ℝ) - 4 * sR bStar * (1 - ∑ y : Fin n → Bool, qT y bStar ^ 2) -
        (2 ^ n : ℝ) * (4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹) := by
    have hrew : ∀ y : Fin n → Bool,
        1 - 4 * sR bStar * qT y bStar * (1 - qT y bStar) - 4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹ =
        (1 - 4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹) - 4 * sR bStar * qT y bStar +
          4 * sR bStar * qT y bStar ^ 2 := fun _ => by ring
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 ^ n : ℝ) := by simp
    rw [Finset.sum_congr rfl fun y _ => hrew y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_q, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  rw [hsum_eval] at hsum_ge
  have havg_ge := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h2n_pos.le)
  have hlhs_simp : (2 ^ n : ℝ)⁻¹ *
      ((2 ^ n : ℝ) - 4 * sR bStar * (1 - ∑ y : Fin n → Bool, qT y bStar ^ 2) -
        (2 ^ n : ℝ) * (4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹)) =
      1 - 4 * sR bStar * (2 ^ n : ℝ)⁻¹ * (1 - ∑ y : Fin n → Bool, qT y bStar ^ 2) -
        4 * sR (!bStar) * (4 ^ n : ℝ)⁻¹ := by field_simp
  rw [hlhs_simp] at havg_ge
  exact (case2_right_avg_alg hn (hsR_nonneg bStar) hsStar_le hsb hsum_q2).trans havg_ge

/-- Step 5 of PFGT (Case 2): combining `case2_left_avg` and `case2_right_avg` yields
`(1 - 2x - 2x²)² ≤ 4x(1 - x)` for `x = 2⁻ⁿ ≤ 1/8`, a 1-line contradiction for all `n ≥ 3`. -/
private lemma fanout_case2_contradiction {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a))
    (hC : CleanlyComputesFanout n a C)
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ C.l1.blockOf (ctrlWire n a))
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ C.l2.blockOf (ctrlWire n a)) : False := by
  classical
  have hmem_ctrl : ∀ (L : QACLayer (n + 1 + a)),
      (∀ i : Fin n, inWire (a := a) i ∈ L.blockOf (ctrlWire n a)) →
      L.blockOf (ctrlWire n a) ∈ L.blocks := fun L hall =>
    L.blockOf_mem_blocks_of_card_gt_one <| Finset.one_lt_card.mpr
      ⟨ctrlWire n a, L.mem_blockOf _, inWire (a := a) ⟨0, by omega⟩, hall _,
        (inWire_ne_ctrlWire _).symm⟩
  obtain ⟨bStar, hRight⟩ := case2_right_avg hn C hC hallDc (hmem_ctrl C.l2 hallDc)
  have hLeft := case2_left_avg hn C hallS1 (hmem_ctrl C.l1 hallS1) bStar
  let x : ℝ := (2 ^ n : ℝ)⁻¹
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hx_le : x ≤ (8 : ℝ)⁻¹ := by
    dsimp only [x]; rw [inv_le_inv₀ h2n_pos (by norm_num)]
    have : (8 : ℕ) ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    exact_mod_cast this
  rw [show (4 ^ n : ℝ)⁻¹ = x ^ 2 by
    dsimp only [x]; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv, sq]] at hRight
  have havg_sq : (1 - 2 * x - 2 * x ^ 2) ^ 2 ≤ (2 * Real.sqrt (x * (1 - x))) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith [inv_pos.mpr h2n_pos]) (hRight.trans hLeft) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr h2n_pos.le) (by linarith))] at havg_sq
  nlinarith [sq_nonneg x, inv_pos.mpr h2n_pos]

/-- **Depth-2 `QAC⁰` impossibility for `Fanout_n` (Padé–Fenner–Grier–Thierauf 2020):**
for every `n ≥ 3` (`n + 1 ≥ 4` active qubits) and every finite clean ancilla count `a`, no
depth-2 `QAC⁰` circuit cleanly computes unitary `Fanout_n`. -/
theorem no_depth2QAC_clean_fanout {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a)) :
    ¬ CleanlyComputesFanout n a C := by
  intro hC
  let S₁ := C.l1.blockOf (ctrlWire n a)
  let Dc := C.l2.blockOf (ctrlWire n a)
  by_cases hcase1 : ∃ t : Fin n, inWire (a := a) t ∈ S₁ ∧ C.l2.blockOf (inWire (a := a) t) ≠ Dc
  · obtain ⟨t, htS1, htNotDc⟩ := hcase1
    exact fanout_case1_contradiction hn C hC htS1 htNotDc
  · push Not at hcase1
    have hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ S₁ := by
      intro i
      by_contra hiNotS1
      have hstruct := fanout_outsideControl_structure C hC i hiNotS1
      -- Pick a target t ≠ i (exists since n ≥ 3); by uniqueness of i ∉ S₁, inWire t ∈ S₁!
      obtain ⟨t, hti⟩ : ∃ t : Fin n, t ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0); simp at this⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      have htS1 : inWire (a := a) t ∈ S₁ := by
        by_contra htNot; exact hti (hstruct.2.1 t htNot)
      have htDc : inWire (a := a) t ∈ Dc := by
        have heq := hcase1 t htS1
        have hmem := C.l2.mem_blockOf (inWire (a := a) t)
        rwa [heq] at hmem
      exact hstruct.2.2 t htS1 htDc
    have hallDc : ∀ i : Fin n, inWire (a := a) i ∈ Dc := by
      intro i
      have heq := hcase1 i (hallS1 i)
      have hmem := C.l2.mem_blockOf (inWire (a := a) i)
      rwa [heq] at hmem
    exact fanout_case2_contradiction hn C hC hallS1 hallDc

/-- **Depth-2 `QAC⁰` impossibility for `Parity_n` (Padé–Fenner–Grier–Thierauf 2020):**
for every `n ≥ 3` (`n + 1 ≥ 4` active qubits) and every finite clean ancilla count `a`, no
depth-2 `QAC⁰` circuit cleanly computes unitary `Parity_n`. -/
theorem no_depth2QAC_clean_parity {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a)) :
    ¬ CleanlyComputesParity n a C := by
  intro hC
  obtain ⟨C', hC'⟩ := (cleanlyComputesParity_iff_fanout n a).mp ⟨C, hC⟩
  exact no_depth2QAC_clean_fanout hn C' hC'

end Cslib.Quantum
