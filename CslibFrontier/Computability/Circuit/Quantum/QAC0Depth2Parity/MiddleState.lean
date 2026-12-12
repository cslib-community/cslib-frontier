/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Middle-state factorization and control decomposition for depth-2 `QAC⁰`

This internal helper module provides the shared algebraic infrastructure for the depth-2 `QAC⁰`
impossibility proof in `CslibFrontier/Computability/Circuit/Quantum/QAC0Depth2Parity.lean`:

1. **Complex vector inner products and Parseval identities** (`cInner`, `cNormSq`, `gate1Entry`,
   `parseval_gate1_single`) for single-qubit gate layers.
2. **Block partitions of `QACLayer`** (`blockOf`, `ctrlBlock1`, `ctrlBlock1Rest`, `ctrlBlock2`,
   `TargetsInCtrlBlocks`) and `±1` phase factors (`czSign`).
3. **Middle-state factorization for clean `Fanout_n`** (`phiIn`, `phiOut`, `rhsAlpha`,
   `phiIn_mul_phiOut_eq_rhs`): splitting `W₂ · L₁ · W₁ |y, b, 0^a⟩ = L₂ · W₃† |y ⊕ b^n, b, 0^a⟩`
   across the control qubit's `L₁`-block `S₁`.
4. **Control-wire decomposition** (`lhsV0`, `lhsV1`, `lhsDelta`, `phiIn_split_ctrl_eq`,
   `lhsV0_inner_lhsV1`): expanding `phiIn` in the two `W₁`-output states of the control qubit,
   whose inner product on `S₁ \ {c}` is `1 - 2 · lhsDelta C y`.

## Main definitions

* `Cslib.Quantum.QAC0Depth2Parity.inWire`, `ctrlWire`, `targetSet`: wire indices for the `n`
  target wires, control wire, and target finset in `Fin (n + 1 + a)`.
* `Cslib.Quantum.QAC0Depth2Parity.blockOf`, `ctrlBlock1`, `ctrlBlock1Rest`, `ctrlBlock2`:
  the unique `QACLayer` block (or singleton) containing a wire, and abbreviations for the control
  wire's blocks in `L₁` and `L₂`.
* `Cslib.Quantum.QAC0Depth2Parity.TargetsInCtrlBlocks`: `Prop`-valued structure asserting that
  every target wire lies in both `ctrlBlock1 C` and `ctrlBlock2 C`.
* `Cslib.Quantum.QAC0Depth2Parity.phiIn`, `phiOut`, `rhsAlpha`: left-side block factors and
  right-side single-qubit amplitudes of the depth-2 middle state.
* `Cslib.Quantum.QAC0Depth2Parity.lhsV0`, `lhsV1`, `lhsDelta`: conditional middle-state vectors
  on `ctrlBlock1Rest C` and their overlap parameter.

## Main results

* `Cslib.Quantum.QAC0Depth2Parity.phiIn_mul_phiOut_eq_rhs`: the middle-state amplitude identity
  for any clean depth-2 `QAC⁰` `Fanout_n` circuit.
* `Cslib.Quantum.QAC0Depth2Parity.phiIn_split_ctrl_eq`: decomposition of `phiIn` into `lhsV0`
  and `lhsV1` weighted by the control qubit's `W₁` and `W₂` entries.
* `Cslib.Quantum.QAC0Depth2Parity.lhsV0_inner_lhsV1`: exact overlap
  `⟨lhsV0 C y, lhsV1 C y⟩ = 1 - 2 · lhsDelta C y`.

## Implementation notes

All internal definitions live in `namespace Cslib.Quantum.QAC0Depth2Parity` and are imported
privately by the top-level module `QAC0Depth2Parity`, keeping the public `Cslib.Quantum` namespace
minimal. Algebraic abbreviations (`ctrlBlock1`, `ctrlBlock1Rest`, `ctrlBlock2`) are reducible
`abbrev`s so `Finset` lemmas apply without extra unfolding, while definitions unfolded across the
proof submodules (`cInner`, `cNormSq`, `gate1Entry`, `czSign`, `rhsAlpha`, `phiIn`, `phiOut`,
`lhsV0`, `lhsV1`, `lhsDelta`) are individually marked `@[expose]`.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
-/

public section

namespace Cslib.Quantum.QAC0Depth2Parity

open Matrix Finset Cslib.Quantum

/-! ### 1. Complex inner products and finite summation helpers -/

section InnerProduct

variable {ι : Type*} [Fintype ι]

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ : ℂ) ^ 2) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma unitaryEquiv_ket_apply [DecidableEq ι] (U : unitaryGroup ι ℂ) (w z : ι) :
    (unitaryEquiv U (ket w)).ofLp z = (U : Matrix ι ι ℂ) z w := by
  simp [unitaryEquiv_apply, mulVec, dotProduct]

/-- Standard Hermitian inner product `∑ i, star (v i) * w i` on `ι → ℂ`. -/
@[expose] def cInner (v w : ι → ℂ) : ℂ :=
  ∑ i, star (v i) * w i

/-- Squared Euclidean norm `∑ i, ‖v i‖ ^ 2` on `ι → ℂ`. -/
@[expose] noncomputable def cNormSq (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

lemma cInner_self (v : ι → ℂ) : cInner v v = (cNormSq v : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum, Complex.ofReal_pow, star_mul_self_eq_norm_sq]

lemma star_cInner (v w : ι → ℂ) : star (cInner v w) = cInner w v := by
  simp only [cInner, star_sum, star_mul', star_star, mul_comm]

lemma cInner_linComb (a₀ a₁ b₀ b₁ : ℂ) (v₀ v₁ : ι → ℂ) :
    cInner (fun i => a₀ * v₀ i + a₁ * v₁ i) (fun i => b₀ * v₀ i + b₁ * v₁ i) =
      star a₀ * b₀ * cInner v₀ v₀ + star a₀ * b₁ * cInner v₀ v₁ +
      star a₁ * b₀ * cInner v₁ v₀ + star a₁ * b₁ * cInner v₁ v₁ := by
  have h : ∀ i, star (a₀ * v₀ i + a₁ * v₁ i) * (b₀ * v₀ i + b₁ * v₁ i) =
      star a₀ * b₀ * (star (v₀ i) * v₀ i) + star a₀ * b₁ * (star (v₀ i) * v₁ i) +
      star a₁ * b₀ * (star (v₁ i) * v₀ i) + star a₁ * b₁ * (star (v₁ i) * v₁ i) := fun i => by
    simp only [star_add, star_mul]
    ring
  simp only [cInner, h, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma exists_ne_zero_of_cNormSq_eq_one {v : ι → ℂ} (hv : cNormSq v = 1) :
    ∃ i, v i ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : cNormSq v = 0 := Finset.sum_eq_zero fun i _ => by simp [h i]
  linarith

lemma sum_ite_all_true {M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : (ι → Bool) → M) :
    (∑ w : ι → Bool, if ∀ i, w i = true then f w else 0) = f (fun _ => true) := by
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp
  · intro w _ hw
    rw [ite_eq_right (fun h => hw (funext h))]
  · intro h
    exact absurd (mem_univ _) h

lemma prod_coe_sort_norm_sq {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℂ) :
    ‖∏ q : {q // q ∈ S}, f q.val‖ ^ 2 = ∏ q ∈ S, ‖f q‖ ^ 2 := by
  rw [norm_prod, ← Finset.prod_pow, Finset.prod_coe_sort S fun q => ‖f q‖ ^ 2]

end InnerProduct

/-! ### 2. Single-qubit gate entries and Parseval identities -/

section SingleQubitGate

/-- Matrix entry `⟨y| u |x⟩` of a single-qubit gate `u : Gate 1`. -/
@[expose] noncomputable def gate1Entry (u : Gate 1) (y x : Bool) : ℂ :=
  (u : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y) (fun _ => x)

lemma gate1Entry_one (y x : Bool) :
    gate1Entry (1 : Gate 1) y x = if y = x then 1 else 0 := by
  unfold gate1Entry
  rw [OneMemClass.coe_one, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [funext_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

lemma gate1Entry_hadamard (y x : Bool) :
    gate1Entry Gate.hadamard y x = (if y && x then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
  Gate.hadamard_apply (fun _ => y) (fun _ => x)

private lemma gate1Entry_mul (u v : Gate 1) (y x : Bool) :
    gate1Entry (u * v) y x =
      gate1Entry u y false * gate1Entry v false x + gate1Entry u y true * gate1Entry v true x := by
  unfold gate1Entry
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e.symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

lemma singleLayer_apply_gate1Entry {N : ℕ} (W : Fin N → Gate 1) (y x : Fin N → Bool) :
    (singleLayer W : Matrix _ _ ℂ) y x = ∏ q : Fin N, gate1Entry (W q) (y q) (x q) :=
  singleLayer_apply W y x

private lemma gate1_col_inner (u : Gate 1) (b₁ b₂ : Bool) :
    ∑ c : Bool, star (gate1Entry u c b₁) * gate1Entry u c b₂ = if b₁ = b₂ then 1 else 0 := by
  have hu := congrFun (congrFun u.property.1 (fun _ => b₁)) (fun _ => b₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at hu
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at hu
  have hiff : ((fun _ : Fin 1 => b₁) = fun _ => b₂) ↔ b₁ = b₂ :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [if_congr hiff rfl rfl] at hu
  exact hu

lemma gate1_unit_vec (u : Gate 1) (b : Bool) :
    ‖gate1Entry u false b‖ ^ 2 + ‖gate1Entry u true b‖ ^ 2 = 1 := by
  have h := gate1_col_inner u b b
  rw [ite_eq_left rfl, Fintype.sum_bool, add_comm] at h
  simp_rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_add] at h
  simpa [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h

lemma gate1_norm_sq_le_one (u : Gate 1) (c b : Bool) :
    ‖gate1Entry u c b‖ ^ 2 ≤ 1 := by
  have h := gate1_unit_vec u b
  cases c <;> nlinarith [sq_nonneg ‖gate1Entry u false b‖, sq_nonneg ‖gate1Entry u true b‖]

lemma gate1_orth_cols (u : Gate 1) :
    star (gate1Entry u false false) * gate1Entry u false true +
      star (gate1Entry u true false) * gate1Entry u true true = 0 := by
  have h := gate1_col_inner u false true
  rwa [Fintype.sum_bool, add_comm, ite_eq_right (by decide)] at h

lemma gate1_true_sq_sum (u : Gate 1) :
    ‖gate1Entry u true false‖ ^ 2 + ‖gate1Entry u true true‖ ^ 2 = 1 := by
  have h := gate1_unit_vec (star u) true
  have hnorm : ∀ b : Bool, ‖gate1Entry (star u) b true‖ = ‖gate1Entry u true b‖ :=
    fun _ => norm_star _
  simpa [hnorm] using h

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
  conv_lhs =>
    arg 2
    ext w1
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  -- Orthogonality of columns of `⨂_{q ∈ S} W q` collapses the inner `u`-sum onto `w1 = w2`.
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
        rw [star_mul, star_prod, Finset.prod_mul_distrib]
        ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (q : {q // q ∈ S}) (c : Bool) =>
      star (gate1Entry (W q.val) c (w1 q)) * gate1Entry (W q.val) c (w2 q))]
    simp_rw [gate1_col_inner]
    by_cases heq : w1 = w2
    · subst heq
      simp
    · rw [ite_eq_right heq]
      obtain ⟨q, hq⟩ : ∃ q, w1 q ≠ w2 q := by
        by_contra h
        push Not at h
        exact heq (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq), mul_zero]
  simp_rw [horth]
  simp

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

lemma parseval_gate1_single (u : Gate 1) (a0 a1 : ℂ) :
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

end SingleQubitGate

/-! ### 3. `czSign`, `QACLayer` block partitions, and subset-splitting equivalences -/

section LayerBlocks

variable {N : ℕ}

/-- Phase sign `(-1)` when all qubits in `S` are `true`, and `1` otherwise. -/
@[expose] def czSign (S : Finset (Fin N)) (z : Fin N → Bool) : ℂ :=
  if ∀ q ∈ S, z q = true then -1 else 1

lemma czSign_mul_self (S : Finset (Fin N)) (z : Fin N → Bool) :
    czSign S z * czSign S z = 1 := by
  unfold czSign
  split_ifs <;> norm_num

lemma star_czSign (S : Finset (Fin N)) (z : Fin N → Bool) :
    star (czSign S z) = czSign S z := by
  unfold czSign
  split_ifs <;> simp

lemma czSign_congr {S : Finset (Fin N)} {z₁ z₂ : Fin N → Bool}
    (hz : ∀ q ∈ S, z₁ q = z₂ q) : czSign S z₁ = czSign S z₂ :=
  if_congr (forall₂_congr fun q hq => by rw [hz q hq]) rfl rfl

lemma czSign_eq_one_add_neg_two (S : Finset (Fin N)) (z : Fin N → Bool) :
    czSign S z = 1 + if ∀ q ∈ S, z q = true then (-2 : ℂ) else 0 := by
  unfold czSign
  split_ifs <;> ring

lemma czSign_ne_zero (S : Finset (Fin N)) (z : Fin N → Bool) : czSign S z ≠ 0 := by
  unfold czSign
  split_ifs <;> norm_num

lemma norm_czSign (S : Finset (Fin N)) (z : Fin N → Bool) : ‖czSign S z‖ = 1 := by
  unfold czSign
  split_ifs <;> simp

lemma layerUnitary_apply (L : QACLayer N) (y x : Fin N → Bool) :
    (L.unitary : Matrix _ _ ℂ) y x =
      if y = x then ∏ S ∈ L.blocks, czSign S y else 0 := by
  rw [QACLayer.unitary_apply_eq_prod]
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun S _ => ?_) rfl
  rw [czOn_apply, ite_eq_left rfl]
  rfl

private lemma layerUnitary_mul_self (L : QACLayer N) : L.unitary * L.unitary = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply]
  simp only [layerUnitary_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  split_ifs with hyx
  · subst hyx
    rw [← Finset.prod_mul_distrib]
    simp [czSign_mul_self]
  · exact mul_zero _

/-- The unique block of `L` containing qubit `q`, or `{q}` if no block of `L` contains `q`. -/
@[expose] noncomputable def blockOf (L : QACLayer N) (q : Fin N) : Finset (Fin N) :=
  open Classical in
  if h : ∃ S ∈ L.blocks, q ∈ S then h.choose else {q}

lemma mem_blockOf (L : QACLayer N) (q : Fin N) : q ∈ blockOf L q := by
  classical
  unfold blockOf
  split_ifs with h
  · exact h.choose_spec.2
  · exact mem_singleton_self q

private lemma blockOf_eq_of_mem (L : QACLayer N) {q : Fin N} {S : Finset (Fin N)}
    (hS : S ∈ L.blocks) (hq : q ∈ S) : blockOf L q = S := by
  classical
  have hex : ∃ S' ∈ L.blocks, q ∈ S' := ⟨S, hS, hq⟩
  rw [blockOf, dite_eq_left hex]
  by_contra hne
  have hdisj := L.pairwiseDisjoint hex.choose_spec.1 hS hne
  exact Finset.disjoint_left.mp hdisj hex.choose_spec.2 hq

lemma blockOf_eq_of_mem_blockOf (L : QACLayer N) {q q' : Fin N} (hq' : q' ∈ blockOf L q) :
    blockOf L q' = blockOf L q := by
  classical
  by_cases h : ∃ S ∈ L.blocks, q ∈ S
  · have hq_eq : blockOf L q = h.choose := by rw [blockOf, dite_eq_left h]
    rw [hq_eq] at hq' ⊢
    exact blockOf_eq_of_mem L h.choose_spec.1 hq'
  · have hq_eq : blockOf L q = {q} := by rw [blockOf, dite_eq_right h]
    rw [hq_eq] at hq' ⊢
    rw [mem_singleton.mp hq', blockOf, dite_eq_right h]

lemma block_eq_or_disjoint_blockOf (L : QACLayer N) {B : Finset (Fin N)}
    (hB : B ∈ L.blocks) (q : Fin N) : B = blockOf L q ∨ Disjoint B (blockOf L q) := by
  by_cases hq : q ∈ B
  · left
    exact (blockOf_eq_of_mem L hB hq).symm
  · right
    rw [Finset.disjoint_left]
    intro r hrB hrq
    have h1 := blockOf_eq_of_mem L hB hrB
    have h2 := blockOf_eq_of_mem_blockOf L hrq
    rw [h1] at h2
    exact hq (h2 ▸ mem_blockOf L q)

lemma blockOf_mem_blocks_of_card_gt_one (L : QACLayer N) {q : Fin N}
    (hcard : 1 < (blockOf L q).card) : blockOf L q ∈ L.blocks := by
  classical
  unfold blockOf at hcard ⊢
  split_ifs with h
  · exact h.choose_spec.1
  · simp [h] at hcard

lemma prod_czSign_split_blockOf (L : QACLayer N) (q₀ : Fin N) (z : Fin N → Bool) :
    (∏ B ∈ L.blocks, czSign B z) =
      (if blockOf L q₀ ∈ L.blocks then czSign (blockOf L q₀) z else 1) *
        ∏ B ∈ L.blocks.filter (· ≠ blockOf L q₀), czSign B z := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not L.blocks (· = blockOf L q₀)]
  congr 1
  by_cases hD : blockOf L q₀ ∈ L.blocks
  · rw [ite_eq_left hD, Finset.filter_eq', ite_eq_left hD, Finset.prod_singleton]
  · rw [ite_eq_right hD, Finset.filter_eq', ite_eq_right hD, Finset.prod_empty]

/-- Splitting a bit string on `Fin N` into its restrictions to `S` and `Sᶜ`. -/
@[expose] def splitSubEquiv (S : Finset (Fin N)) :
    (Fin N → Bool) ≃ ({q // q ∈ S} → Bool) × ({q // q ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun q => q ∈ S) (fun _ => Bool)

private def complSubEquiv (S : Finset (Fin N)) : {q // q ∈ Sᶜ} ≃ {q // q ∉ S} :=
  ⟨fun q => ⟨q.val, Finset.mem_compl.mp q.property⟩,
    fun q => ⟨q.val, Finset.mem_compl.mpr q.property⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Splitting a bit string on `S` into its restrictions to `A ⊆ S` and `S \ A`. -/
@[expose] def splitSubsetEquiv {S A : Finset (Fin N)} (hAS : A ⊆ S) :
    ({q // q ∈ S} → Bool) ≃ ({q // q ∈ A} → Bool) × ({q // q ∈ S \ A} → Bool) where
  toFun u :=
    (fun q => u ⟨q.val, hAS q.property⟩, fun q => u ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩)
  invFun p q :=
    if h : q.val ∈ A then p.1 ⟨q.val, h⟩ else p.2 ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, h⟩⟩
  left_inv u := funext fun q => by by_cases h : q.val ∈ A <;> simp [h]
  right_inv := fun ⟨p1, p2⟩ => Prod.ext
    (funext fun q => by
      have hq : q.val ∈ A := q.property
      simp [hq])
    (funext fun q => by
      have hq : q.val ∉ A := (Finset.mem_sdiff.mp q.property).2
      simp [hq])

lemma prod_split_sub {M : Type*} [CommMonoid M] (S : Finset (Fin N)) (f : Fin N → M) :
    (∏ q : Fin N, f q) = (∏ q : {q // q ∈ S}, f q.val) * (∏ q : {q // q ∉ S}, f q.val) := by
  rw [← Finset.prod_mul_prod_compl S f, ← Finset.prod_coe_sort S f,
    ← Finset.prod_coe_sort Sᶜ f, ← (complSubEquiv S).prod_comp]
  rfl

/-- Combine two bit strings by taking `u` on `S` and `v` off `S`. -/
@[expose] def mergeSub (S : Finset (Fin N)) (u v : Fin N → Bool) : Fin N → Bool :=
  fun q => if q ∈ S then u q else v q

lemma mergeSub_mem {S : Finset (Fin N)} {u v : Fin N → Bool} {q : Fin N} (hq : q ∈ S) :
    mergeSub S u v q = u q := by
  simp [mergeSub, hq]

lemma mergeSub_not_mem {S : Finset (Fin N)} {u v : Fin N → Bool} {q : Fin N} (hq : q ∉ S) :
    mergeSub S u v q = v q := by
  simp [mergeSub, hq]

lemma sum_prod_bool_eq_prod_sum {R : Type*} [CommSemiring R]
    (S : Finset (Fin N)) (f : Fin N → Bool → R) :
    ∑ u : {q // q ∈ S} → Bool, ∏ q : {q // q ∈ S}, f q.val (u q) =
      ∏ q ∈ S, (f q false + f q true) := by
  rw [← Fintype.prod_sum]
  simp_rw [Fintype.sum_bool, add_comm]
  exact Finset.prod_coe_sort S fun q => f q false + f q true

private lemma prod_norm_sq_unit' {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Bool → ℂ)
    (hunit : ∀ q : ι, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ u : ι → Bool, ‖∏ q : ι, α q (u q)‖ ^ 2 = 1 := by
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun q b => ‖α q b‖ ^ 2)]
  exact Finset.prod_eq_one fun q _ => by
    rw [Fintype.sum_bool, add_comm]
    exact hunit q

lemma prod_norm_sq_unit (S : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∑ u : {q // q ∈ S} → Bool, ‖∏ q : {q // q ∈ S}, α q.val (u q)‖ ^ 2 = 1 :=
  prod_norm_sq_unit' (fun q : {q // q ∈ S} => α q.val) fun q => hunit q.val q.property

private lemma prod_norm_sq_unit_of_sign (S : Finset (Fin N))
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

lemma l2_blocks_split (L : QACLayer N) (q₀ : Fin N) (z zext : Fin N → Bool) :
    (∏ B ∈ L.blocks, czSign B (mergeSub (blockOf L q₀) z zext)) =
      (if blockOf L q₀ ∈ L.blocks then czSign (blockOf L q₀) z else 1) *
        ∏ B ∈ L.blocks.filter (· ≠ blockOf L q₀), czSign B zext := by
  classical
  rw [prod_czSign_split_blockOf L q₀]
  refine congrArg₂ (· * ·) (if_congr Iff.rfl (czSign_congr fun q hq => mergeSub_mem hq) rfl)
    (Finset.prod_congr rfl fun B hB => czSign_congr fun q hq => ?_)
  have hB' := Finset.mem_filter.mp hB
  exact mergeSub_not_mem (Finset.disjoint_left.mp
    ((block_eq_or_disjoint_blockOf L hB'.1 q₀).resolve_left hB'.2) hq)

end LayerBlocks

/-! ### 4. Wire layout and `parityInput` lemmas -/

section WireLayout

variable {n a : ℕ}

/-- The `i`-th input/target wire in `Fin (n + 1 + a)`. -/
@[expose] def inWire (i : Fin n) : Fin (n + 1 + a) := ⟨i.val, by omega⟩

/-- The control/parity wire `n` in `Fin (n + 1 + a)`. -/
@[expose] def ctrlWire (n a : ℕ) : Fin (n + 1 + a) := ⟨n, by omega⟩

/-- The finset of all `n` input/target wires in `Fin (n + 1 + a)`. -/
@[expose] def targetSet (n a : ℕ) : Finset (Fin (n + 1 + a)) :=
  Finset.univ.image (inWire (n := n) (a := a))

lemma inWire_injective : Function.Injective (inWire (n := n) (a := a)) :=
  fun _ _ h => Fin.ext (by simpa [inWire] using congrArg Fin.val h)

lemma inWire_ne_ctrlWire (i : Fin n) : inWire (a := a) i ≠ ctrlWire n a := fun h => by
  have hv := congrArg Fin.val h
  simp only [inWire, ctrlWire] at hv
  omega

lemma mem_targetSet_iff {q : Fin (n + 1 + a)} : q ∈ targetSet n a ↔ q.val < n := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact i.isLt
  · intro h
    exact Finset.mem_image.mpr ⟨⟨q.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

lemma ctrlWire_notMem_targetSet (n a : ℕ) : ctrlWire n a ∉ targetSet n a := by
  simp [mem_targetSet_iff, ctrlWire]

lemma inWire_mem_erase_ctrl {S : Finset (Fin (n + 1 + a))} {i : Fin n}
    (hi : inWire (a := a) i ∈ S) : inWire (a := a) i ∈ S.erase (ctrlWire n a) :=
  Finset.mem_erase.mpr ⟨inWire_ne_ctrlWire i, hi⟩

@[simp] lemma parityInput_inWire (n a : ℕ) (x : Fin n → Bool) (b : Bool) (i : Fin n) :
    parityInput n a x b (inWire i) = x i := by
  simp [parityInput, inWire, i.isLt]

@[simp] lemma parityInput_ctrlWire (n a : ℕ) (x : Fin n → Bool) (b : Bool) :
    parityInput n a x b (ctrlWire n a) = b := by
  simp [parityInput, ctrlWire]

lemma parityInput_anc (n a : ℕ) (x : Fin n → Bool) (b : Bool) {k : Fin (n + 1 + a)}
    (hk : n < k.val) : parityInput n a x b k = false := by
  simp [parityInput, show ¬(k.val < n) by omega, show k.val ≠ n by omega]

private lemma parityInput_ne_ctrl (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)}
    (hq : q ≠ ctrlWire n a) : parityInput n a y b q = parityInput n a y false q := by
  have hval : q.val ≠ n := fun h => hq (Fin.ext h)
  simp only [parityInput, hval, ↓reduceIte]

lemma parityInput_eq_iff {z : Fin (n + 1 + a) → Bool} {x : Fin n → Bool} {c : Bool} :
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

private lemma parityInput_flip_active (y : Fin n → Bool) (b : Bool)
    {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    parityInput n a (fun i => y i ^^ !b) (!b) q = !(parityInput n a (fun i => y i ^^ b) b q) := by
  by_cases hlt : q.val < n
  · simp only [parityInput, hlt, ↓reduceDIte]
    cases y ⟨q.val, hlt⟩ <;> cases b <;> rfl
  · have heq : q.val = n := by omega
    unfold parityInput
    rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left heq, ite_eq_left heq]

/-- The block of layer `L₁` containing the control wire. -/
noncomputable abbrev ctrlBlock1 (C : Depth2QAC (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l1 (ctrlWire n a)

/-- The non-control wires in the control wire's `L₁`-block. -/
noncomputable abbrev ctrlBlock1Rest (C : Depth2QAC (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  (ctrlBlock1 C).erase (ctrlWire n a)

/-- The block of layer `L₂` containing the control wire. -/
noncomputable abbrev ctrlBlock2 (C : Depth2QAC (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 (ctrlWire n a)

/-- Every target wire lies in the control wire's block in both `L₁` and `L₂`. -/
structure TargetsInCtrlBlocks (C : Depth2QAC (n + 1 + a)) : Prop where
  /-- Every target wire belongs to the control wire's `L₁`-block. -/
  mem_ctrlBlock1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C
  /-- Every target wire belongs to the control wire's `L₂`-block. -/
  mem_ctrlBlock2 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C

end WireLayout

/-! ### 5. Middle-state factorization for clean `Fanout_n` -/

section MiddleState

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private lemma fanout_middle_eq (hC : CleanlyComputesFanout n a C) (y : Fin n → Bool) (b : Bool) :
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
    have h2 : C.l2.unitary * C.l2.unitary = 1 := layerUnitary_mul_self C.l2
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

/-- Single-qubit amplitude `(W₃†)_{c, (y ⊕ b^n, b, 0^a)_q}` on wire `q`. -/
@[expose] noncomputable def rhsAlpha (y : Fin n → Bool) (b : Bool)
    (q : Fin (n + 1 + a)) (c : Bool) : ℂ :=
  gate1Entry (star (C.w3 q)) c (parityInput n a (fun i => y i ^^ b) b q)

lemma rhsAlpha_unit (y : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + a)) :
    ‖rhsAlpha C y b q false‖ ^ 2 + ‖rhsAlpha C y b q true‖ ^ 2 = 1 :=
  gate1_unit_vec (star (C.w3 q)) _

lemma rhsAlpha_orth (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    star (rhsAlpha C y b q false) * rhsAlpha C y (!b) q false +
      star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true = 0 := by
  simp only [rhsAlpha, parityInput_flip_active y b hq]
  cases parityInput n a (fun i => y i ^^ b) b q
  · exact gate1_orth_cols (star (C.w3 q))
  · have h := congrArg star (gate1_orth_cols (star (C.w3 q)))
    simp only [star_add, star_mul', star_star, star_zero] at h
    simpa [mul_comm] using h

lemma rhsAlpha_true_sq_sum (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (hq : q.val ≤ n) :
    ‖rhsAlpha C y b q true‖ ^ 2 + ‖rhsAlpha C y (!b) q true‖ ^ 2 = 1 := by
  simp only [rhsAlpha, parityInput_flip_active y b hq]
  cases parityInput n a (fun i => y i ^^ b) b q
  · exact gate1_true_sq_sum (star (C.w3 q))
  · rw [add_comm]
    exact gate1_true_sq_sum (star (C.w3 q))

lemma rhsAlpha_anc (y : Fin n → Bool) (b : Bool) {q : Fin (n + 1 + a)} (c : Bool)
    (hq : n < q.val) : rhsAlpha C y b q c = rhsAlpha C y false q c := by
  simp [rhsAlpha, parityInput_anc n a _ _ hq]

lemma rhsAlpha_indep_y (y : Fin n → Bool) (b c : Bool) {q : Fin (n + 1 + a)}
    (hq : q ∉ targetSet n a) : rhsAlpha C y b q c = rhsAlpha C (fun _ => false) b q c := by
  have hnotlt : ¬ q.val < n := fun h => hq (mem_targetSet_iff.mpr h)
  simp [rhsAlpha, parityInput, hnotlt]

lemma rhsAlpha_norm_sq_le_one (y : Fin n → Bool) (b c : Bool) (q : Fin (n + 1 + a)) :
    ‖rhsAlpha C y b q c‖ ^ 2 ≤ 1 :=
  gate1_norm_sq_le_one (star (C.w3 q)) c _

lemma orth_prod_V {V : Finset (Fin (n + 1 + a))} {j : Fin n} (hjV : inWire (a := a) j ∈ V)
    (y : Fin n → Bool) (b : Bool) :
    ∑ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q)) = 0 := by
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod_bool_eq_prod_sum V (fun q c => star (rhsAlpha C y b q c) * rhsAlpha C y (!b) q c)]
  exact Finset.prod_eq_zero hjV (rhsAlpha_orth C y b (Nat.le_of_lt j.isLt))

private lemma rhs_middle_apply (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    (unitaryEquiv (C.l2.unitary * star (singleLayer C.w3))
        (ket (parityInput n a (fun i => y i ^^ b) b))).ofLp z =
      (∏ D ∈ C.l2.blocks, czSign D z) * ∏ q : Fin (n + 1 + a), rhsAlpha C y b q (z q) := by
  rw [singleLayer_star, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
  simp only [layerUnitary_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  simp [ket_apply, rhsAlpha, gate1Entry]

/-- Left-side middle-state factor on `ctrlBlock1 C`, capturing all dependence on control bit `b`. -/
@[expose] noncomputable def phiIn (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  ∑ w : {q // q ∈ ctrlBlock1 C} → Bool,
    (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1 C}, w q = true then (-1 : ℂ)
      else 1) *
      ∏ q : {q // q ∈ ctrlBlock1 C},
        gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y b q.val)

/-- Left-side middle-state factor outside `ctrlBlock1 C`, independent of control bit `b`. -/
@[expose] noncomputable def phiOut (y : Fin n → Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  ∑ w : {q // q ∉ ctrlBlock1 C} → Bool,
    (∏ B ∈ C.l1.blocks.filter (· ≠ ctrlBlock1 C),
      if ∀ q ∈ B, (if h : q ∉ ctrlBlock1 C then w ⟨q, h⟩ else false) = true then (-1 : ℂ) else 1) *
      ∏ q : {q // q ∉ ctrlBlock1 C},
        gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)

lemma phiIn_congr (y : Fin n → Bool) (b : Bool) {z₁ z₂ : Fin (n + 1 + a) → Bool}
    (hz : ∀ q ∈ ctrlBlock1 C, z₁ q = z₂ q) : phiIn C y b z₁ = phiIn C y b z₂ := by
  classical
  unfold phiIn
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  rw [hz q.val q.property]

lemma phiOut_congr (y : Fin n → Bool) {z₁ z₂ : Fin (n + 1 + a) → Bool}
    (hz : ∀ q ∉ ctrlBlock1 C, z₁ q = z₂ q) : phiOut C y z₁ = phiOut C y z₂ := by
  classical
  unfold phiOut
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  rw [hz q.val q.property]

lemma phiOut_congr_y {y₁ y₂ : Fin n → Bool} (z : Fin (n + 1 + a) → Bool)
    (hy : ∀ i : Fin n, inWire (a := a) i ∉ ctrlBlock1 C → y₁ i = y₂ i) :
    phiOut C y₁ z = phiOut C y₂ z := by
  classical
  unfold phiOut
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
  congr 2
  by_cases hlt : q.val.val < n
  · have hqeq : q.val = inWire (a := a) ⟨q.val.val, hlt⟩ := Fin.ext rfl
    have hnot : inWire (a := a) ⟨q.val.val, hlt⟩ ∉ ctrlBlock1 C := hqeq ▸ q.property
    simp only [parityInput, hlt, ↓reduceDIte, hy ⟨q.val.val, hlt⟩ hnot]
  · simp [parityInput, hlt]

private lemma l1_blocks_split_ctrl
    (w1 : {q // q ∈ ctrlBlock1 C} → Bool) (w2 : {q // q ∉ ctrlBlock1 C} → Bool) :
    (∏ B ∈ C.l1.blocks, czSign B ((splitSubEquiv (ctrlBlock1 C)).symm (w1, w2))) =
      (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1 C}, w1 q = true then (-1 : ℂ)
        else 1) *
      (∏ B ∈ C.l1.blocks.filter (· ≠ ctrlBlock1 C),
        if ∀ q ∈ B, (if h : q ∉ ctrlBlock1 C then w2 ⟨q, h⟩ else false) = true then (-1 : ℂ)
        else 1) := by
  classical
  have hw_in : ∀ q : {q // q ∈ ctrlBlock1 C},
      (splitSubEquiv (ctrlBlock1 C)).symm (w1, w2) q.val = w1 q := fun q => by
    simp [splitSubEquiv, q.property]
  have hw_out : ∀ q : {q // q ∉ ctrlBlock1 C},
      (splitSubEquiv (ctrlBlock1 C)).symm (w1, w2) q.val = w2 q := fun q => by
    simp [splitSubEquiv, q.property]
  rw [prod_czSign_split_blockOf C.l1 (ctrlWire n a)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun B hB => ?_)
  · by_cases hS1 : ctrlBlock1 C ∈ C.l1.blocks
    · rw [ite_eq_left hS1]
      unfold czSign
      simp only [hS1, true_and]
      exact if_congr ⟨fun h q => hw_in q ▸ h q.val q.property,
        fun h q hq => (hw_in ⟨q, hq⟩).symm ▸ h ⟨q, hq⟩⟩ rfl rfl
    · rw [ite_eq_right hS1, ite_eq_right fun h => hS1 h.1]
  · have hB' := Finset.mem_filter.mp hB
    have hdisj := (block_eq_or_disjoint_blockOf C.l1 hB'.1 (ctrlWire n a)).resolve_left hB'.2
    unfold czSign
    refine if_congr (forall₂_congr fun q hq => ?_) rfl rfl
    have hqnot : q ∉ ctrlBlock1 C := Finset.disjoint_left.mp hdisj hq
    rw [hw_out ⟨q, hqnot⟩, dite_eq_left hqnot]

private lemma lhs_middle_eq_phiIn_mul_phiOut (y : Fin n → Bool) (b : Bool)
    (z : Fin (n + 1 + a) → Bool) :
    (unitaryEquiv (singleLayer C.w2 * C.l1.unitary * singleLayer C.w1)
        (ket (parityInput n a y b))).ofLp z = phiIn C y b z * phiOut C y z := by
  classical
  let N := n + 1 + a
  let S₁ := ctrlBlock1 C
  rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
  -- Evaluate `L₁ · W₁ |y, b, 0^a⟩` in the computational basis and split the sum over `S₁` vs `S₁ᶜ`.
  have hmid : ∀ w : Fin N → Bool,
      (unitaryEquiv C.l1.unitary (unitaryEquiv (singleLayer C.w1)
        (ket (parityInput n a y b)))).ofLp w =
      (∏ B ∈ C.l1.blocks, czSign B w) *
        ∏ q : Fin N, gate1Entry (C.w1 q) (w q) (parityInput n a y b q) := fun w => by
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    simp only [layerUnitary_apply, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    rw [unitaryEquiv_ket_apply, singleLayer_apply_gate1Entry]
  simp_rw [hmid, singleLayer_apply_gate1Entry]
  rw [← (splitSubEquiv S₁).symm.sum_comp, Fintype.sum_prod_type]
  unfold phiIn phiOut
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  -- Factor the `W₂`, `W₁`, and `L₁`-phase products cleanly into `S₁` and `S₁ᶜ` factors.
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
    have hne : q.val ≠ ctrlWire n a := fun h => q.property (h ▸ mem_blockOf C.l1 (ctrlWire n a))
    rw [hw_out q, parityInput_ne_ctrl y b hne]
  change (∏ q : Fin N, gate1Entry (C.w2 q) (z q) (w q)) *
      ((∏ B ∈ C.l1.blocks, czSign B w) *
        ∏ q : Fin N, gate1Entry (C.w1 q) (w q) (parityInput n a y b q)) = _
  rw [hW2, hW1, l1_blocks_split_ctrl C w1 w2]
  have hreord : ∀ a1 a2 b1 b2 s1 s2 : ℂ,
      (a1 * a2) * (s1 * s2 * (b1 * b2)) = (s1 * (a1 * b1)) * (s2 * (a2 * b2)) :=
    fun _ _ _ _ _ _ => by ring
  rw [hreord, hIn, hOut]

lemma phiIn_mul_phiOut_eq_rhs (hC : CleanlyComputesFanout n a C)
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    phiIn C y b z * phiOut C y z =
      (∏ B ∈ C.l2.blocks, czSign B z) * ∏ q : Fin (n + 1 + a), rhsAlpha C y b q (z q) := by
  rw [← lhs_middle_eq_phiIn_mul_phiOut, fanout_middle_eq C hC y b, rhs_middle_apply]

private lemma phiIn_norm_sq (y : Fin n → Bool) (b : Bool) :
    ∑ u : {q // q ∈ ctrlBlock1 C} → Bool,
      ‖phiIn C y b (fun q => if h : q ∈ ctrlBlock1 C then u ⟨q, h⟩ else false)‖ ^ 2 = 1 := by
  let S₁ := ctrlBlock1 C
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

lemma phiOut_norm_sq (y : Fin n → Bool) :
    ∑ v : {q // q ∉ ctrlBlock1 C} → Bool,
      ‖phiOut C y (fun q => if h : q ∉ ctrlBlock1 C then v ⟨q, h⟩ else false)‖ ^ 2 = 1 := by
  let S₁ := ctrlBlock1 C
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
        (fun q hq => by
          have hq' : q ∈ S₁ := hq
          simp [splitSubEquiv, hq']),
      phiOut_congr C y (z₂ := fun q => if h : q ∉ S₁ then v ⟨q, h⟩ else false)
        (fun q hq => by
          have hq' : q ∉ S₁ := hq
          simp [splitSubEquiv, hq'])]
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul] at hunit_tot
  rw [phiIn_norm_sq C y false, one_mul] at hunit_tot
  exact hunit_tot

lemma phiIn_exists_ne_zero (y : Fin n → Bool) (b : Bool) : ∃ z, phiIn C y b z ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_ne_zero_of_cNormSq_eq_one (phiIn_norm_sq C y b)
  exact ⟨_, hu⟩

lemma phiOut_exists_ne_zero (y : Fin n → Bool) : ∃ z, phiOut C y z ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_cNormSq_eq_one (phiOut_norm_sq C y)
  exact ⟨_, hv⟩

end MiddleState

/-! ### 6. Control-wire decomposition on `ctrlBlock1Rest C` -/

section ControlDecomp

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

/-- Conditional middle-state vector on `ctrlBlock1Rest C` when the control wire exits `W₁`
in `0`. -/
@[expose] noncomputable def lhsV0 (y : Fin n → Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) : ℂ :=
  ∏ q : {q // q ∈ ctrlBlock1Rest C},
    gate1Entry (C.w2 q.val * C.w1 q.val) (u q) (parityInput n a y false q.val)

/-- Conditional middle-state vector on `ctrlBlock1Rest C` when the control wire exits `W₁`
in `1`. -/
@[expose] noncomputable def lhsV1 (y : Fin n → Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) : ℂ :=
  ∑ w : {q // q ∈ ctrlBlock1Rest C} → Bool,
    (if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1Rest C}, w q = true then (-1 : ℂ)
      else 1) *
    ∏ q : {q // q ∈ ctrlBlock1Rest C},
      gate1Entry (C.w2 q.val) (u q) (w q) *
      gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)

/-- Probability weight `δ(y)` that every wire in `ctrlBlock1Rest C` exits `W₁` in `1` (or `0` when
`ctrlBlock1 C ∉ C.l1.blocks`). -/
@[expose] noncomputable def lhsDelta (y : Fin n → Bool) : ℝ :=
  if ctrlBlock1 C ∈ C.l1.blocks then
    ∏ q ∈ ctrlBlock1Rest C, ‖gate1Entry (C.w1 q) true (parityInput n a y false q)‖ ^ 2
  else 0

private noncomputable def splitCtrlEquiv :
    ({q // q ∈ ctrlBlock1 C} → Bool) ≃ Bool × ({q // q ∈ ctrlBlock1Rest C} → Bool) :=
  let c0 : {q // q ∈ ctrlBlock1 C} := ⟨ctrlWire n a, mem_blockOf C.l1 (ctrlWire n a)⟩
  { toFun := fun w => (w c0, fun q => w ⟨q.val, Finset.mem_of_mem_erase q.property⟩)
    invFun := fun p q => if h : q.val = ctrlWire n a then p.1
      else p.2 ⟨q.val, Finset.mem_erase.mpr ⟨h, q.property⟩⟩
    left_inv := fun w => funext fun q => by
      by_cases h : q.val = ctrlWire n a
      · simp only [h, ↓reduceDIte]
        exact congrArg w (Subtype.ext h.symm)
      · simp [h]
    right_inv := fun ⟨_, _⟩ => Prod.ext (by simp [c0]) (funext fun q => by
      simp [(Finset.mem_erase.mp q.property).1]) }

private lemma phiIn_split_ctrl_term (y : Fin n → Bool) (b : Bool)
    (z : Fin (n + 1 + a) → Bool) (bc : Bool) (wr : {q // q ∈ ctrlBlock1Rest C} → Bool) :
    (∏ q : {q // q ∈ ctrlBlock1 C},
        gate1Entry (C.w2 q.val) (z q.val) ((splitCtrlEquiv C).symm (bc, wr) q) *
        gate1Entry (C.w1 q.val) ((splitCtrlEquiv C).symm (bc, wr) q) (parityInput n a y b q.val)) =
      (gate1Entry (C.w1 (ctrlWire n a)) bc b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) bc) *
        ∏ q : {q // q ∈ ctrlBlock1Rest C},
          gate1Entry (C.w2 q.val) (z q.val) (wr q) *
          gate1Entry (C.w1 q.val) (wr q) (parityInput n a y false q.val) := by
  classical
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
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
  rw [hrew, ← Finset.mul_prod_erase S₁ _ (mem_blockOf C.l1 (ctrlWire n a)),
    ← Finset.prod_coe_sort S₁']
  refine congrArg₂ (· * ·) (by
    simp only [↓reduceDIte, parityInput_ctrlWire]
    ring)
    (Finset.prod_congr rfl fun q _ => ?_)
  have hne : q.val ≠ ctrlWire n a := (Finset.mem_erase.mp q.property).1
  have hmem : q.val ∈ S₁ := Finset.mem_of_mem_erase q.property
  simp [hne, hmem, parityInput_ne_ctrl y b hne]

lemma phiIn_split_ctrl_eq (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) :
    phiIn C y b z =
      gate1Entry (C.w1 (ctrlWire n a)) false b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) false *
        lhsV0 C y (fun q : {q // q ∈ ctrlBlock1Rest C} => z q.val) +
      gate1Entry (C.w1 (ctrlWire n a)) true b *
        gate1Entry (C.w2 (ctrlWire n a)) (z (ctrlWire n a)) true *
        lhsV1 C y (fun q : {q // q ∈ ctrlBlock1Rest C} => z q.val) := by
  classical
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
  let c0 : {q // q ∈ S₁} := ⟨ctrlWire n a, mem_blockOf C.l1 (ctrlWire n a)⟩
  unfold phiIn lhsV0 lhsV1
  change ∑ w : {q // q ∈ S₁} → Bool,
    (if S₁ ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ S₁}, w q = true then (-1 : ℂ) else 1) *
      ∏ q : {q // q ∈ S₁}, gate1Entry (C.w2 q.val) (z q.val) (w q) *
        gate1Entry (C.w1 q.val) (w q) (parityInput n a y b q.val) = _
  rw [← (splitCtrlEquiv C).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Control bit `false`: the `L₁` block gate acts trivially, collapsing `W₂ · W₁` wirewise.
    have hsign0 : ∀ wr : {q // q ∈ S₁'} → Bool,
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
  · -- Control bit `true`: the `L₁` block gate applies `-1` iff all remaining wires are `true`.
    have hsign1 : ∀ wr : {q // q ∈ S₁'} → Bool,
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
    simp_rw [hsign1]
    dsimp only [S₁, S₁']
    sum_ring [phiIn_split_ctrl_term C y b z true]

lemma lhsDelta_mem_Icc (y : Fin n → Bool) : 0 ≤ lhsDelta C y ∧ lhsDelta C y ≤ 1 := by
  unfold lhsDelta
  split_ifs
  · exact ⟨Finset.prod_nonneg fun _ _ => sq_nonneg _,
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _⟩
  · constructor <;> norm_num

private lemma lhsV0_eq_W2_apply (y : Fin n → Bool) (u : {q // q ∈ ctrlBlock1Rest C} → Bool) :
    lhsV0 C y u =
      ∑ w : {q // q ∈ ctrlBlock1Rest C} → Bool,
        (∏ q : {q // q ∈ ctrlBlock1Rest C}, gate1Entry (C.w2 q.val) (u q) (w q)) *
        (∏ q : {q // q ∈ ctrlBlock1Rest C},
          gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) := by
  unfold lhsV0
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (q : {q // q ∈ ctrlBlock1Rest C}) (c : Bool) =>
    gate1Entry (C.w2 q.val) (u q) c * gate1Entry (C.w1 q.val) c (parityInput n a y false q.val))]
  exact Finset.prod_congr rfl fun q _ => by rw [gate1Entry_mul, Fintype.sum_bool, add_comm]

private lemma lhsV1_eq_W2_apply (y : Fin n → Bool) (u : {q // q ∈ ctrlBlock1Rest C} → Bool) :
    lhsV1 C y u =
      ∑ w : {q // q ∈ ctrlBlock1Rest C} → Bool,
        (∏ q : {q // q ∈ ctrlBlock1Rest C}, gate1Entry (C.w2 q.val) (u q) (w q)) *
        ((if ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q : {q // q ∈ ctrlBlock1Rest C}, w q = true
          then (-1 : ℂ) else 1) *
          ∏ q : {q // q ∈ ctrlBlock1Rest C},
            gate1Entry (C.w1 q.val) (w q) (parityInput n a y false q.val)) := by
  unfold lhsV1
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.prod_mul_distrib]
    ring

lemma lhsV0_norm_sq (y : Fin n → Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool, ‖lhsV0 C y u‖ ^ 2 = 1 := by
  simp_rw [lhsV0_eq_W2_apply, parseval_gate1_prod]
  exact prod_norm_sq_unit _ (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _

lemma lhsV1_norm_sq (y : Fin n → Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool, ‖lhsV1 C y u‖ ^ 2 = 1 := by
  simp_rw [lhsV1_eq_W2_apply, parseval_gate1_prod]
  exact prod_norm_sq_unit_of_sign _
    (fun w => ctrlBlock1 C ∈ C.l1.blocks ∧ ∀ q, w q = true)
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _

lemma lhsV0_inner_lhsV1 (y : Fin n → Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (lhsV0 C y u) * lhsV1 C y u = (((1 - 2 * lhsDelta C y : ℝ) : ℂ)) := by
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
  simp_rw [lhsV0_eq_W2_apply, lhsV1_eq_W2_apply]
  rw [parseval_gate1_inner S₁' C.w2]
  -- Split the `±1` phase as `1 + (if all-true then -2 else 0)` to isolate the all-ones term.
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
  rw [Finset.sum_add_distrib, ← Complex.ofReal_sum, prod_norm_sq_unit S₁'
    (fun q c => gate1Entry (C.w1 q) c (parityInput n a y false q))
    fun q _ => gate1_unit_vec (C.w1 q) _, Complex.ofReal_one,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    sub_eq_add_neg]
  refine congrArg ((1 : ℂ) + ·) ?_
  unfold lhsDelta
  by_cases hS1 : S₁ ∈ C.l1.blocks
  · rw [ite_eq_left hS1]
    simp only [hS1, true_and]
    rw [sum_ite_all_true]
    dsimp only
    rw [prod_coe_sort_norm_sq S₁' (fun q => gate1Entry (C.w1 q) true (parityInput n a y false q))]
    ring
  · have hS1' : ctrlBlock1 C ∉ C.l1.blocks := hS1
    rw [ite_eq_right hS1']
    simp [hS1]

lemma lhsV0_inner_self (y : Fin n → Bool) : cInner (lhsV0 C y) (lhsV0 C y) = 1 := by
  rw [cInner_self, cNormSq, lhsV0_norm_sq, Complex.ofReal_one]

lemma lhsV1_inner_self (y : Fin n → Bool) : cInner (lhsV1 C y) (lhsV1 C y) = 1 := by
  rw [cInner_self, cNormSq, lhsV1_norm_sq, Complex.ofReal_one]

lemma lhsV1_inner_lhsV0 (y : Fin n → Bool) :
    cInner (lhsV1 C y) (lhsV0 C y) = ((1 - 2 * lhsDelta C y : ℝ) : ℂ) := by
  rw [← star_cInner, cInner, lhsV0_inner_lhsV1, Complex.star_def, Complex.conj_ofReal]

end ControlDecomp

end Cslib.Quantum.QAC0Depth2Parity
