/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.CondensateSandwich
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.QuasiEvenBound
import CslibFrontier.Foundations.Quantum.TableRegister
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic Compressed-Oracle Purification and State-Level Sandwiching

This module formalizes Section 9 (Lemma 9.1 and Corollary 9.1) and Lemma 10.4 / Theorem 10.1
(state-level condensate sandwiching) of [Bostanci, Haferkamp, Nirkhe, and
Zhandry][BostanciHaferkampNirkheZhandry2026].

## Main definitions

* `Cslib.Quantum.CompressedOracle.SecondQuantization.strongProb`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.strongWeightS`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.strongWeightU`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.strongWeight`: probabilities of the
  `Strong` classical oracle distribution `(S, U)` ([BostanciHaferkampNirkheZhandry2026],
  Definition 5.1).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.classicalPhaseOracle`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.runQueryAlg`: `T`-query quantum algorithm
  execution against a phase oracle on `((Bool × BitString n) × W)`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPurifyV1`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPhaseV2`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonOracle`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichedBosonOracle`: the purifying
  isometry `V₁`, phase oracle `V₂`, exact momentum-basis bosonic oracle `O`, and `(R, r)`-sandwiched
  bosonic oracle.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPostQueryState`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichedPostQueryState`: post-query states
  `|ψ_PQ⟩` and `|ψ_{R, r}⟩`.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.bosonPurifyV1_conj_phaseV2_eq_bosonOracle`:
  `V₁ᴴ V₂ V₁ = O` ([BostanciHaferkampNirkheZhandry2026], Corollary 9.1).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.expected_succ_prob_eq_norm_sq`:
  expected probability over `(S, U) ~ Strong` of outputting `v` distinct elements of `S` equals the
  squared norm of `Π_succ` on `|ψ_PQ⟩` ([BostanciHaferkampNirkheZhandry2026], Lemma 9.1).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.norm_bosonPostQueryState_sub_sandwiched_le`:
  state-level condensate sandwiching `‖|ψ_PQ⟩ - |ψ_{R, r}⟩‖ ≤ ι ‖ψ₀‖`
  ([BostanciHaferkampNirkheZhandry2026], Lemma 10.4 and Theorem 10.1).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 9 and 10
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Cslib.Quantum Cslib.Quantum.CompressedOracle
open scoped BigOperators Kronecker

/-! ### Product vectors and Kronecker action -/

section ProductVectors

/-- Product vector `u ⊗ v` in `EuclideanSpace ℂ (α × β)`. -/
@[expose] def vecTensor {α β : Type*} (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 fun p => u.ofLp p.1 * v.ofLp p.2

@[simp]
theorem vecTensor_ofLp {α β : Type*} (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) (p : α × β) :
    (vecTensor u v).ofLp p = u.ofLp p.1 * v.ofLp p.2 := rfl

/-- Right-linearity of `vecTensor` under subtraction. -/
theorem vecTensor_sub_right {α β : Type*} (u : EuclideanSpace ℂ α)
    (v₁ v₂ : EuclideanSpace ℂ β) :
    vecTensor u v₁ - vecTensor u v₂ = vecTensor u (v₁ - v₂) := by
  ext p
  simp [mul_sub]

/-- Multiplicativity of the Euclidean norm on product vectors: `‖u ⊗ v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_vecTensor {α β : Type*} [Fintype α] [Fintype β]
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ‖vecTensor u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖vecTensor u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mul_pow]
  nlinarith [norm_nonneg (vecTensor u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Kronecker product matrices act factorwise on product vectors. -/
theorem kronecker_toEuclideanLin_vecTensor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    (A ⊗ₖ B).toEuclideanLin (vecTensor u v) =
      vecTensor (A.toEuclideanLin u) (B.toEuclideanLin v) := by
  ext ⟨a, b⟩
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, kroneckerMap_apply,
    vecTensor_ofLp, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => by ring

/-- Factoring out the scalar `1` in a list product of matrices. -/
theorem listProd_filter_ne_one {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Matrix α α ℂ)) :
    L.prod = (L.filter fun M => decide (M ≠ 1)).prod := by
  induction L with
  | nil => simp
  | cons A tl ih =>
    rw [List.prod_cons, List.filter_cons]
    by_cases h1 : A = 1
    · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        Matrix.one_mul, ih]
    · simp only [decide_eq_true h1, ↓reduceIte, List.prod_cons, ih]

/-- Product of contractions has operator norm at most `1`. -/
theorem normBound_listProd_of_normBound_one {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Matrix α α ℂ)) (hL : ∀ A ∈ L, NormBound A 1) :
    NormBound L.prod 1 := by
  induction L with
  | nil => intro φ; simp
  | cons A tl ih =>
    rw [List.prod_cons]
    simpa only [one_mul] using
      (hL A (List.mem_cons_self ..)).mul (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))

end ProductVectors

/-! ### Strong oracle distribution and generic `T`-query runner -/

section StrongDistribution

/-- Bernoulli probability `p_y^{(S)} = (1 / 2) exp(-κ γ_y^{(S)})` that `U(y) = 1` under the
`Strong` distribution ([BostanciHaferkampNirkheZhandry2026], Definition 5.1). -/
@[expose] noncomputable def strongProb (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-κ * gammaWeight n ℓ s y)

theorem strongProb_nonneg (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) (y : BitString n) :
    0 ≤ strongProb κ n ℓ s y := by
  unfold strongProb
  positivity

theorem strongProb_le_half {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) :
    strongProb κ n ℓ s y ≤ 1 / 2 := by
  unfold strongProb
  have hexp : Real.exp (-κ * gammaWeight n ℓ s y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ (gammaWeight_nonneg n ℓ s y)])
  linarith

theorem strongProb_le_one {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) :
    strongProb κ n ℓ s y ≤ 1 :=
  (strongProb_le_half hκ n ℓ s y).trans (by norm_num)

/-- Marginal probability of multiset `s : Sym (BitString n) ℓ` when `ℓ` strings are sampled
independently and uniformly from `BitString n`. -/
@[expose] noncomputable def strongWeightS (n ℓ : ℕ) (s : Sym (BitString n) ℓ) : ℝ :=
  ((symFiber s).card : ℝ) / ((2 : ℝ) ^ n) ^ ℓ

/-- Conditional probability of truth table `u : BitString n → Bool` given multiset `s`. -/
@[expose] noncomputable def strongWeightU (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) : ℝ :=
  ∏ y : BitString n, if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y

/-- Joint probability mass `Pr_{(S, U) ~ Strong}[(S, U) = (s, u)]`. -/
@[expose] noncomputable def strongWeight (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) : ℝ :=
  strongWeightS n ℓ s * strongWeightU κ n ℓ s u

theorem strongWeightU_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) :
    0 ≤ strongWeightU κ n ℓ s u := by
  refine Finset.prod_nonneg fun y _ => ?_
  split_ifs
  · exact strongProb_nonneg κ n ℓ s y
  · linarith [strongProb_le_one hκ n ℓ s y]

theorem strongWeight_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) :
    0 ≤ strongWeight κ n ℓ s u :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (strongWeightU_nonneg hκ n ℓ s u)

/-- Classical phase oracle `|b, y, w⟩ ↦ (-1)^{b · U(y)} |b, y, w⟩` on
`((Bool × BitString n) × W)`. -/
@[expose] def classicalPhaseOracle {n : ℕ} {W : Type*} [DecidableEq W]
    (U : BitString n → Bool) :
    Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
  diagonal fun ⟨⟨b, y⟩, _⟩ => if b && U y then (-1 : ℂ) else 1

/-- Position-basis success projector on `Alg` for a fixed multiset `s : Sym (BitString n) ℓ`. -/
@[expose] def succProjAt {Alg : Type*} [DecidableEq Alg] {n ℓ v : ℕ}
    (s : Sym (BitString n) ℓ) (guesses : Alg → Fin v → BitString n) :
    Matrix Alg Alg ℂ :=
  diagonal fun a =>
    if Function.Injective (guesses a) ∧ ∀ i : Fin v, guesses a i ∈ s then 1 else 0

/-- Generic `T`-query algorithm runner applying `stepU t * O` sequentially for `t = 0, …, T - 1`. -/
@[expose] noncomputable def runQueryAlg {α : Type*} [Fintype α] [DecidableEq α] :
    (T : ℕ) → (Fin T → Matrix α α ℂ) → Matrix α α ℂ →
      EuclideanSpace ℂ α → EuclideanSpace ℂ α
  | 0, _, _, ψ => ψ
  | t + 1, stepU, O, ψ =>
    (stepU (Fin.last t) * O).toEuclideanLin (runQueryAlg t (fun i => stepU i.castSucc) O ψ)

/-- Scalar linearity of `runQueryAlg`. -/
theorem runQueryAlg_smul {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (T : ℕ) (stepU : Fin T → Matrix α α ℂ) (O : Matrix α α ℂ)
      (c : ℂ) (ψ : EuclideanSpace ℂ α),
      runQueryAlg T stepU O (c • ψ) = c • runQueryAlg T stepU O ψ
  | 0, _, _, _, _ => rfl
  | t + 1, stepU, O, c, ψ => by
    simp only [runQueryAlg, runQueryAlg_smul t (fun i => stepU i.castSucc) O c ψ, map_smul]

/-- Unitary gauge invariance of `runQueryAlg`: if `V` is unitary and commutes with every `stepU t`,
then running with `Vᴴ * O * V` is `Vᴴ` applied to running with `O` on `V ψ`. -/
theorem runQueryAlg_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {V : Matrix α α ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) :
    ∀ (T : ℕ) (stepU : Fin T → Matrix α α ℂ) (O : Matrix α α ℂ),
      (∀ t : Fin T, V * stepU t = stepU t * V) →
      ∀ (ψ : EuclideanSpace ℂ α),
      runQueryAlg T stepU (Vᴴ * O * V) ψ =
        Vᴴ.toEuclideanLin (runQueryAlg T stepU O (V.toEuclideanLin ψ))
  | 0, _, _, _, ψ => by
    simp only [runQueryAlg, ← toEuclideanLin_mul_apply, hV1, Matrix.toLpLin_one,
      LinearMap.id_apply]
  | t + 1, stepU, O, hcomm, ψ => by
    have ih := runQueryAlg_conj_unitary hV1 hV2 t (fun i => stepU i.castSucc) O
      (fun i => hcomm i.castSucc) ψ
    simp only [runQueryAlg, ih, ← toEuclideanLin_mul_apply]
    have hV_comm : Vᴴ * stepU (Fin.last t) = stepU (Fin.last t) * Vᴴ := by
      calc Vᴴ * stepU (Fin.last t)
          = Vᴴ * (stepU (Fin.last t) * (V * Vᴴ)) := by rw [hV2, Matrix.mul_one]
        _ = Vᴴ * ((stepU (Fin.last t) * V) * Vᴴ) := by rw [Matrix.mul_assoc (stepU (Fin.last t))]
        _ = Vᴴ * ((V * stepU (Fin.last t)) * Vᴴ) := by rw [hcomm]
        _ = (Vᴴ * V) * stepU (Fin.last t) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = stepU (Fin.last t) * Vᴴ := by rw [hV1, Matrix.one_mul]
    congr 2
    calc stepU (Fin.last t) * (Vᴴ * O * V) * Vᴴ
        = (stepU (Fin.last t) * Vᴴ) * O * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * stepU (Fin.last t)) * O * 1 := by rw [hV_comm, hV2]
      _ = Vᴴ * (stepU (Fin.last t) * O) := by rw [Matrix.mul_one, Matrix.mul_assoc]

end StrongDistribution

/-! ### Single-qubit and table-register bosonic purification (Corollary 9.1 & Lemma 9.1) -/

section BosonicPurification

/-- Canonical `DecidableEq` instance for the 5-factor purified bosonic Hilbert space, avoiding
Lean's default `synthInstance.maxSize` cutoff on deeply nested `Prod` types. -/
instance instDecidableEqBosonPurified (n ℓ : ℕ) (W : Type*) [DecidableEq W] :
    DecidableEq ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  @instDecidableEqProd _ _
    (@instDecidableEqProd _ _ inferInstance inferInstance)
    inferInstance

/-- Split a sum over the 5-factor purified bosonic Hilbert space into `Alg`, `U`, and `S` without
expanding `Alg = (Bool × BitString n) × W`. -/
theorem sum_bosonPurified {n ℓ : ℕ} {W M : Type*} [Fintype W] [AddCommMonoid M]
    (f : (((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ → M) :
    ∑ p, f p = ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
      ∑ s : Sym (BitString n) ℓ, f ((a, u), s) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Single-qubit Pauli `Z` in the `{false, true}` (`{|⊥⟩, |⊤⟩}`) basis. -/
@[expose] def pauliZBool : Matrix Bool Bool ℂ :=
  diagonal fun b => if b then -1 else 1

/-- Single-qubit Pauli `X` in the `{false, true}` (`{|⊥⟩, |⊤⟩}`) basis. -/
@[expose] def pauliXBool : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a != b then 1 else 0

/-- Single-qubit purifying involution `V₁(p)` mapping `|⊥⟩ ↦ √(1-p)|0⟩ + √p|1⟩` and
`|⊤⟩ ↦ √p|0⟩ - √(1-p)|1⟩` ([BostanciHaferkampNirkheZhandry2026], Eq. (2709)). -/
@[expose] noncomputable def v1Qubit (p : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    if !a && !b then (Real.sqrt (1 - p) : ℂ)
    else if a && b then -(Real.sqrt (1 - p) : ℂ)
    else (Real.sqrt p : ℂ)

theorem v1Qubit_isHermitian (p : ℝ) : (v1Qubit p).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [v1Qubit]

theorem v1Qubit_mul_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    v1Qubit p * v1Qubit p = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, v1Qubit, Matrix.of_apply, Matrix.one_apply,
      Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, mul_neg, neg_mul, neg_neg]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (Real.sqrt (1 - p))]
    ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (Real.sqrt (1 - p))]
    ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring

/-- Exact 2×2 conjugation identity underlying Corollary 9.1:
`V₁(p) Z V₁(p) = (1 - 2p) Z + 2 √(p (1 - p)) X`. -/
theorem v1Qubit_mul_pauliZBool_mul_v1Qubit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    v1Qubit p * pauliZBool * v1Qubit p =
      ((1 - 2 * p : ℝ) : ℂ) • pauliZBool +
        ((2 * Real.sqrt (p * (1 - p)) : ℝ) : ℂ) • pauliXBool := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, v1Qubit, pauliZBool, pauliXBool, Matrix.of_apply,
      diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Bool.not_false,
      Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, bne_self_eq_false,
      Bool.bne_false, Bool.false_bne, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_zero, add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg, neg_zero]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul hp0, ← Real.sqrt_mul (show 0 ≤ 1 - p by linarith), mul_comm (1 - p) p]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (show 0 ≤ 1 - p by linarith), ← Real.sqrt_mul hp0, mul_comm (1 - p) p]
    push_cast; ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith), Real.mul_self_sqrt hp0]
    push_cast; ring

/-- Pauli `Z` acting on coordinate `y : BitString n` of the table register `BitString n → Bool`. -/
@[expose] def pauliZAt {n : ℕ} (y : BitString n) :
    Matrix (BitString n → Bool) (BitString n → Bool) ℂ :=
  diagonal fun u => if u y then -1 else 1

/-- Pauli `X` acting on coordinate `y : BitString n` of the table register `BitString n → Bool`. -/
@[expose] def pauliXAt {n : ℕ} (y : BitString n) :
    Matrix (BitString n → Bool) (BitString n → Bool) ℂ :=
  Matrix.of fun u₁ u₂ => if u₁ = Function.update u₂ y (!u₂ y) then 1 else 0

theorem normBound_pauliZAt {n : ℕ} (y : BitString n) : NormBound (pauliZAt y) 1 := by
  intro φ
  have hsq : ‖(pauliZAt y).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [pauliZAt, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
    split_ifs <;> simp
  nlinarith [norm_nonneg ((pauliZAt y).toEuclideanLin φ), norm_nonneg φ]

theorem normBound_pauliXAt {n : ℕ} (y : BitString n) : NormBound (pauliXAt y) 1 := by
  intro φ
  let flip : (BitString n → Bool) ≃ (BitString n → Bool) :=
    { toFun := fun u => Function.update u y (!u y)
      invFun := fun u => Function.update u y (!u y)
      left_inv := fun u => by ext z; by_cases h : z = y <;> simp [h]
      right_inv := fun u => by ext z; by_cases h : z = y <;> simp [h] }
  have hsq : ‖(pauliXAt y).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hentry (u : BitString n → Bool) :
        ((pauliXAt y).toEuclideanLin φ).ofLp u = φ.ofLp (flip u) := by
      simp only [pauliXAt, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (flip u)]
      · have hinv : flip (flip u) = u := flip.left_inv u
        simp only [flip, Equiv.coe_fn_mk] at hinv ⊢
        rw [ite_eq_left hinv.symm, one_mul]
      · intro v _ hv
        have hne : u ≠ Function.update v y (!v y) := fun h =>
          hv (by rw [h]; exact (flip.left_inv v).symm)
        rw [ite_eq_right hne, zero_mul]
      · simp
    simp_rw [hentry]
    exact Fintype.sum_equiv flip (fun u => ‖φ.ofLp (flip u)‖ ^ 2) (fun u => ‖φ.ofLp u‖ ^ 2)
      fun _ => rfl
  nlinarith [norm_nonneg ((pauliXAt y).toEuclideanLin φ), norm_nonneg φ]

/-- Tensor-product purifying involution `⊗_y V₁(p_y^{(s)})` on `BitString n → Bool`. -/
@[expose] noncomputable def v1Table (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    Matrix (BitString n → Bool) (BitString n → Bool) ℂ :=
  Matrix.of fun u₁ u₂ => ∏ y : BitString n, v1Qubit (strongProb κ n ℓ s y) (u₁ y) (u₂ y)

theorem v1Table_isHermitian (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    (v1Table κ n ℓ s).IsHermitian := by
  ext u₁ u₂
  simp only [Matrix.conjTranspose_apply, v1Table, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  have h := congrFun (congrFun (v1Qubit_isHermitian (strongProb κ n ℓ s y)).eq (u₁ y)) (u₂ y)
  simpa [Matrix.conjTranspose_apply] using h

/-- Factorized sum identity for product matrices on `BitString n → Bool`. -/
theorem mul_v1Table_factor {n : ℕ} (M : BitString n → Matrix Bool Bool ℂ)
    (u₁ u₂ : BitString n → Bool) :
    ∑ v : BitString n → Bool, (∏ y : BitString n, M y (u₁ y) (v y)) *
        (∏ y : BitString n, M y (v y) (u₂ y)) =
      ∏ y : BitString n, (M y * M y) (u₁ y) (u₂ y) := by
  have h1 : ∀ v : BitString n → Bool,
      (∏ y : BitString n, M y (u₁ y) (v y)) * (∏ y : BitString n, M y (v y) (u₂ y)) =
      ∏ y : BitString n, M y (u₁ y) (v y) * M y (v y) (u₂ y) :=
    fun v => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  have hps := (Fintype.prod_sum fun y b => M y (u₁ y) b * M y b (u₂ y)).symm
  exact hps.trans (Finset.prod_congr rfl fun y _ => by simp only [Matrix.mul_apply])

theorem v1Table_mul_self {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    v1Table κ n ℓ s * v1Table κ n ℓ s = 1 := by
  ext u₁ u₂
  simp only [Matrix.mul_apply, v1Table, Matrix.of_apply]
  rw [mul_v1Table_factor]
  have h1 (y : BitString n) :
      (v1Qubit (strongProb κ n ℓ s y) * v1Qubit (strongProb κ n ℓ s y)) (u₁ y) (u₂ y) =
      if u₁ y = u₂ y then 1 else 0 := by
    rw [v1Qubit_mul_self (strongProb_nonneg κ n ℓ s y) (strongProb_le_one hκ n ℓ s y),
      Matrix.one_apply]
  simp_rw [h1, Matrix.one_apply]
  by_cases h : u₁ = u₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ y, u₁ y ≠ u₂ y := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨y, hy⟩ := hex
    exact Finset.prod_eq_zero (mem_univ y) (ite_eq_right hy)

/-- Conjugating `pauliZAt y` by `v1Table κ n ℓ s` yields
`e_0(γ_y^{(s)}) Z_y + e_1(γ_y^{(s)}) X_y`. -/
theorem v1Table_mul_pauliZAt_mul_v1Table {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) :
    v1Table κ n ℓ s * pauliZAt y * v1Table κ n ℓ s =
      (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ) • pauliZAt y +
        (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ) • pauliXAt y := by
  ext u₁ u₂
  have hLHS : (v1Table κ n ℓ s * pauliZAt y * v1Table κ n ℓ s) u₁ u₂ =
      ∏ z : BitString n,
        (v1Qubit (strongProb κ n ℓ s z) *
          (if z = y then pauliZBool else 1) *
          v1Qubit (strongProb κ n ℓ s z)) (u₁ z) (u₂ z) := by
    have hmul_z : (v1Table κ n ℓ s * pauliZAt y * v1Table κ n ℓ s) u₁ u₂ =
        ∑ v : BitString n → Bool,
          ∏ z : BitString n,
            (v1Qubit (strongProb κ n ℓ s z) (u₁ z) (v z) *
              (if z = y then (if v z then (-1 : ℂ) else 1) else 1)) *
            v1Qubit (strongProb κ n ℓ s z) (v z) (u₂ z) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pauliZAt, mul_diagonal]
      simp only [v1Table, Matrix.of_apply]
      have hprod_single :
          (if v y then (-1 : ℂ) else 1) =
            ∏ z : BitString n, if z = y then (if v z then (-1 : ℂ) else 1) else 1 := by
        rw [Finset.prod_eq_single y]
        · simp
        · intro z _ hz
          simp [hz]
        · simp
      rw [hprod_single, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hmul_z]
    have hps := (Fintype.prod_sum fun z b =>
      (v1Qubit (strongProb κ n ℓ s z) (u₁ z) b *
        (if z = y then (if b then (-1 : ℂ) else 1) else 1)) *
      v1Qubit (strongProb κ n ℓ s z) b (u₂ z)).symm
    refine hps.trans (Finset.prod_congr rfl fun z _ => ?_)
    split_ifs with hzy
    · subst hzy
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pauliZBool, mul_diagonal]
    · simp only [Matrix.mul_apply, mul_one]
  rw [hLHS, ← Finset.mul_prod_erase univ _ (mem_univ y)]
  have hother : ∏ z ∈ univ.erase y,
      (v1Qubit (strongProb κ n ℓ s z) * (if z = y then pauliZBool else 1) *
        v1Qubit (strongProb κ n ℓ s z)) (u₁ z) (u₂ z) =
      if ∀ z ≠ y, u₁ z = u₂ z then 1 else 0 := by
    have heach (z : BitString n) (hz : z ∈ univ.erase y) :
        (v1Qubit (strongProb κ n ℓ s z) * (if z = y then pauliZBool else 1) *
          v1Qubit (strongProb κ n ℓ s z)) (u₁ z) (u₂ z) =
        if u₁ z = u₂ z then 1 else 0 := by
      rw [ite_eq_right (mem_erase.mp hz).1, Matrix.mul_one,
        v1Qubit_mul_self (strongProb_nonneg κ n ℓ s z) (strongProb_le_one hκ n ℓ s z),
        Matrix.one_apply]
    rw [Finset.prod_congr rfl heach]
    by_cases hall : ∀ z ≠ y, u₁ z = u₂ z
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one fun z hz => ite_eq_left (hall z (mem_erase.mp hz).1)
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨z, hzy, hne⟩ := hall
      exact Finset.prod_eq_zero (mem_erase.mpr ⟨hzy, mem_univ z⟩) (ite_eq_right hne)
  rw [ite_eq_left rfl, hother,
    v1Qubit_mul_pauliZBool_mul_v1Qubit (strongProb_nonneg κ n ℓ s y) (strongProb_le_one hκ n ℓ s y)]
  have he0 : 1 - 2 * strongProb κ n ℓ s y = krausEigFn κ false (gammaWeight n ℓ s y) := by
    simp only [strongProb, krausEigFn]
    ring
  have he1 : 2 * Real.sqrt (strongProb κ n ℓ s y * (1 - strongProb κ n ℓ s y)) =
      krausEigFn κ true (gammaWeight n ℓ s y) := by
    have h2 : 2 * Real.sqrt (strongProb κ n ℓ s y * (1 - strongProb κ n ℓ s y)) =
        Real.sqrt ((2 : ℝ) ^ 2 * (strongProb κ n ℓ s y * (1 - strongProb κ n ℓ s y))) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h2]
    simp only [strongProb, krausEigFn]
    congr 1
    ring
  rw [he0, he1]
  by_cases hall : ∀ z ≠ y, u₁ z = u₂ z
  · rw [ite_eq_left hall, mul_one]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliZBool, pauliXBool,
      pauliZAt, pauliXAt, diagonal_apply, Matrix.of_apply]
    have hZ : (u₁ = u₂) ↔ (u₁ y = u₂ y) :=
      ⟨fun h => congrFun h y, fun hy => funext fun z => if h : z = y then h ▸ hy else hall z h⟩
    have hX : (u₁ = Function.update u₂ y (!u₂ y)) ↔ (u₁ y != u₂ y) = true := by
      constructor
      · intro h
        rw [h, Function.update_self]
        cases u₂ y <;> rfl
      · intro h
        funext z
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self]
          cases h1 : u₁ z <;> cases h2 : u₂ z <;> simp_all
        · rw [Function.update_of_ne hzy]
          exact hall z hzy
    simp only [hZ, hX]
  · rw [ite_eq_right hall, mul_zero]
    have hne1 : u₁ ≠ u₂ := fun h => hall fun z _ => congrFun h z
    have hne2 : u₁ ≠ Function.update u₂ y (!u₂ y) := fun h =>
      hall fun z hz => by
        have h' := congrFun h z
        rwa [Function.update_of_ne hz] at h'
    simp [pauliZAt, pauliXAt, hne1, hne2]

/-- Action of `v1Table κ n ℓ s` on `|⊥⟩^{⊗ 2^n}` prepares the exact purification of
`strongWeightU`. -/
theorem v1Table_toEuclideanLin_ket_false {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool) :
    ((v1Table κ n ℓ s).toEuclideanLin (ket (fun _ => false))).ofLp u =
      (Real.sqrt (strongWeightU κ n ℓ s u) : ℂ) := by
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, v1Table, Matrix.of_apply,
    strongWeightU]
  have hterm (y : BitString n) :
      v1Qubit (strongProb κ n ℓ s y) (u y) false =
        (Real.sqrt (if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y) : ℂ) := by
    cases u y <;> simp [v1Qubit]
  simp_rw [hterm, ← Complex.ofReal_prod]
  congr 1
  have hnn : ∀ y ∈ (univ : Finset (BitString n)),
      0 ≤ (if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y) := fun y _ => by
    split_ifs
    · exact strongProb_nonneg κ n ℓ s y
    · linarith [strongProb_le_one hκ n ℓ s y]
  exact (Real.sqrt_prod univ hnn).symm

/-- Generic controlled bosonic oracle step on
`(((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ`
applying `Z_y ⊗ op0 y + X_y ⊗ op1 y` when `b = true` and `I` when `b = false`. -/
@[expose] def bosonStepOp {n ℓ : ℕ} {W : Type*} [DecidableEq W]
    (op0 op1 : BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  Matrix.of fun ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩ =>
    if ((b₁, y₁), w₁) = a₂ then
      if b₁ then
        pauliZAt y₁ u₁ u₂ * op0 y₁ s₁ s₂ + pauliXAt y₁ u₁ u₂ * op1 y₁ s₁ s₂
      else
        if u₁ = u₂ ∧ s₁ = s₂ then 1 else 0
    else 0

/-- Exact momentum-basis bosonic oracle `O` ([BostanciHaferkampNirkheZhandry2026], Eq. (2758)). -/
@[expose] noncomputable def bosonOracle (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  bosonStepOp (krausOp n ℓ κ false) (krausOp n ℓ κ true)

/-- Condensate-sandwiched bosonic oracle `O_{R, r}` replacing `e_x(G̃_y^2)` by
`Con_r e_x(Con_R G̃_y^2 Con_R) Con_r`. -/
@[expose] noncomputable def sandwichedBosonOracle (n ℓ : ℕ) {W : Type*} [DecidableEq W]
    (κ : ℝ) (R r : ℕ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  bosonStepOp (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true)

/-- Position-basis purifying unitary `V₁_pos` acting on `U × S` (identity on `Alg`). -/
@[expose] noncomputable def bosonPurifyV1Pos (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  Matrix.of fun ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩ =>
    if a₁ = a₂ ∧ s₁ = s₂ then v1Table κ n ℓ s₁ u₁ u₂ else 0

/-- Full momentum-to-position purifying unitary `V₁ = V₁_pos * (1 ⊗ U_H)`. -/
@[expose] noncomputable def bosonPurifyV1 (n ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  bosonPurifyV1Pos n ℓ (W := W) κ *
    ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ)

/-- Purified classical phase oracle `V₂` applying `(-1)^{b · u(y)}`. -/
@[expose] def bosonPhaseV2 (n ℓ : ℕ) {W : Type*} [DecidableEq W] :
    Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
  diagonal fun ⟨⟨⟨⟨b, y⟩, _⟩, u⟩, _⟩ => if b && u y then (-1 : ℂ) else 1

theorem bosonPurifyV1Pos_isHermitian (n ℓ : ℕ) {W : Type*} [DecidableEq W] (κ : ℝ) :
    (bosonPurifyV1Pos n ℓ (W := W) κ).IsHermitian := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  simp only [Matrix.conjTranspose_apply, bosonPurifyV1Pos, Matrix.of_apply]
  by_cases h : a₁ = a₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have h1 := congrFun (congrFun (v1Table_isHermitian κ n ℓ s₁).eq u₁) u₂
    simpa [Matrix.conjTranspose_apply] using h1
  · have h' : ¬(a₂ = a₁ ∧ s₂ = s₁) := fun ⟨ha, hs⟩ => h ⟨ha.symm, hs.symm⟩
    simp [h, h']

theorem bosonPurifyV1Pos_mul_self {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] :
    bosonPurifyV1Pos n ℓ (W := W) κ * bosonPurifyV1Pos n ℓ (W := W) κ = 1 := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp only [bosonPurifyV1Pos, Matrix.of_apply]
  by_cases h : a₁ = a₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a₁]
    · have hinner (u : BitString n → Bool) :
          ∑ s : Sym (BitString n) ℓ,
            (if a₁ = a₁ ∧ s₁ = s then v1Table κ n ℓ s₁ u₁ u else 0) *
            (if a₁ = a₁ ∧ s = s₁ then v1Table κ n ℓ s u u₂ else 0) =
            v1Table κ n ℓ s₁ u₁ u * v1Table κ n ℓ s₁ u u₂ := by
        rw [Finset.sum_eq_single s₁]
        · simp only [and_self, ↓reduceIte]
        · intro s _ hs
          rw [ite_eq_right (fun h => hs h.2.symm), zero_mul]
        · simp
      have hsum_u :
          ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
            (if a₁ = a₁ ∧ s₁ = s then v1Table κ n ℓ s₁ u₁ u else 0) *
            (if a₁ = a₁ ∧ s = s₁ then v1Table κ n ℓ s u u₂ else 0) =
          ∑ u : BitString n → Bool, v1Table κ n ℓ s₁ u₁ u * v1Table κ n ℓ s₁ u u₂ :=
        Finset.sum_congr rfl fun u _ => hinner u
      rw [hsum_u]
      have h1 := congrFun (congrFun (v1Table_mul_self hκ n ℓ s₁) u₁) u₂
      simp only [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [h1, Matrix.one_apply]
      by_cases hu : u₁ = u₂ <;> simp [hu]
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [ite_eq_right (fun h => ha h.1.symm), zero_mul]
    · simp
  · rw [Matrix.one_apply, ite_eq_right (fun heq => h ⟨congrArg (·.1.1) heq, congrArg (·.2) heq⟩)]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : a₁ = a ∧ s₁ = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h]
    · simp [h1]

theorem bosonPurifyV1_unitary {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] :
    (bosonPurifyV1 n ℓ (W := W) κ)ᴴ * bosonPurifyV1 n ℓ (W := W) κ = 1 ∧
    bosonPurifyV1 n ℓ (W := W) κ * (bosonPurifyV1 n ℓ (W := W) κ)ᴴ = 1 := by
  have hH_h : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
      fockHadamard n ℓ)ᴴ = 1 ⊗ₖ fockHadamard n ℓ := by
    rw [conjTranspose_kronecker, conjTranspose_one, (fockHadamard_isHermitian n ℓ).eq]
  have hH2 : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
      fockHadamard n ℓ) * (1 ⊗ₖ fockHadamard n ℓ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, fockHadamard_mul_self, one_kronecker_one]
  have hP_h := (bosonPurifyV1Pos_isHermitian n ℓ (W := W) κ).eq
  have hP2 := bosonPurifyV1Pos_mul_self hκ n ℓ (W := W)
  constructor
  · simp only [bosonPurifyV1, conjTranspose_mul, hH_h, hP_h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bosonPurifyV1Pos n ℓ κ) (bosonPurifyV1Pos n ℓ κ), hP2,
      Matrix.one_mul, hH2]
  · simp only [bosonPurifyV1, conjTranspose_mul, hH_h, hP_h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ fockHadamard n ℓ) (1 ⊗ₖ fockHadamard n ℓ), hH2,
      Matrix.one_mul, hP2]

/-- Position-basis conjugation `V₁_pos V₂ V₁_pos` producing the diagonal Kraus eigenvalues. -/
theorem bosonPurifyV1Pos_conj_phaseV2 {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    {W : Type*} [Fintype W] [DecidableEq W] :
    bosonPurifyV1Pos n ℓ (W := W) κ * bosonPhaseV2 n ℓ * bosonPurifyV1Pos n ℓ κ =
      bosonStepOp
        (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
        (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ)) := by
  ext ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp only [bosonPhaseV2, mul_diagonal, bosonPurifyV1Pos, bosonStepOp, Matrix.of_apply]
  by_cases ha : ((b₁, y₁), w₁) = a₂
  · subst ha
    rw [ite_eq_left rfl]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [Finset.sum_eq_single ((b₁, y₁), w₁)]
      · have hinner (u : BitString n → Bool) :
            ∑ s : Sym (BitString n) ℓ,
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s₁ = s then v1Table κ n ℓ s₁ u₁ u else 0) *
              (if b₁ && u y₁ then (-1 : ℂ) else 1) *
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s = s₁ then v1Table κ n ℓ s u u₂ else 0) =
              v1Table κ n ℓ s₁ u₁ u * (if b₁ && u y₁ then (-1 : ℂ) else 1) *
                v1Table κ n ℓ s₁ u u₂ := by
          rw [Finset.sum_eq_single s₁]
          · simp only [and_self, ↓reduceIte]
          · intro s _ hs
            rw [ite_eq_right (fun h => hs h.2.symm), zero_mul, zero_mul]
          · simp
        have hsum_u :
            ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s₁ = s then v1Table κ n ℓ s₁ u₁ u else 0) *
              (if b₁ && u y₁ then (-1 : ℂ) else 1) *
              (if ((b₁, y₁), w₁) = ((b₁, y₁), w₁) ∧ s = s₁ then v1Table κ n ℓ s u u₂ else 0) =
            ∑ u : BitString n → Bool,
              v1Table κ n ℓ s₁ u₁ u * (if b₁ && u y₁ then (-1 : ℂ) else 1) *
                v1Table κ n ℓ s₁ u u₂ :=
          Finset.sum_congr rfl fun u _ => hinner u
        rw [hsum_u]
        simp only [diagonal_apply_eq]
        cases b₁
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
          have h1 := congrFun (congrFun (v1Table_mul_self hκ n ℓ s₁) u₁) u₂
          simp only [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
          by_cases hu : u₁ = u₂ <;> simp [hu]
        · simp only [Bool.true_and, ↓reduceIte]
          have h1 := congrFun (congrFun (v1Table_mul_pauliZAt_mul_v1Table hκ n ℓ s₁ y₁) u₁) u₂
          rw [Matrix.mul_apply] at h1
          simp_rw [pauliZAt, mul_diagonal] at h1
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
          rw [h1, pauliZAt]
          ring
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right (fun h => ha h.1.symm), zero_mul, zero_mul]
      · simp
    · have h0 : ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
          ∑ s : Sym (BitString n) ℓ,
          (if ((b₁, y₁), w₁) = a ∧ s₁ = s then v1Table κ n ℓ s₁ u₁ u else 0) *
            (if a.1.1 && u a.1.2 then (-1 : ℂ) else 1) *
            (if a = ((b₁, y₁), w₁) ∧ s = s₂ then v1Table κ n ℓ s u u₂ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun s _ => by
            by_cases h1 : ((b₁, y₁), w₁) = a ∧ s₁ = s
            · rcases h1 with ⟨rfl, rfl⟩
              simp [hs]
            · simp [h1]
      rw [h0]
      cases b₁ <;> simp [hs]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : ((b₁, y₁), w₁) = a ∧ s₁ = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [ha]
    · simp [h1]

/-- **Corollary 9.1 (`cor:krausoperators`)**: conjugating the classical phase oracle `V₂` by the
bosonic purifying unitary `V₁` produces the exact momentum-basis bosonic oracle `bosonOracle`
([BostanciHaferkampNirkheZhandry2026], Corollary 9.1). -/
theorem bosonPurifyV1_conj_phaseV2_eq_bosonOracle {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    {W : Type*} [Fintype W] [DecidableEq W] :
    (bosonPurifyV1 n ℓ (W := W) κ)ᴴ * bosonPhaseV2 n ℓ * bosonPurifyV1 n ℓ κ =
      bosonOracle n ℓ κ := by
  have hH_h : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
      fockHadamard n ℓ)ᴴ = 1 ⊗ₖ fockHadamard n ℓ := by
    rw [conjTranspose_kronecker, conjTranspose_one, (fockHadamard_isHermitian n ℓ).eq]
  have hconj_step :
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
          fockHadamard n ℓ) *
        bosonStepOp (W := W)
          (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
          (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ)) *
        (1 ⊗ₖ fockHadamard n ℓ) = bosonOracle n ℓ (W := W) κ := by
    ext ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
    rw [Matrix.mul_apply, sum_bosonPurified]
    have hmul_left (a : (Bool × BitString n) × W) (u : BitString n → Bool)
        (t₂ : Sym (BitString n) ℓ) :
        (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
            fockHadamard n ℓ) *
          bosonStepOp (W := W)
            (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
            (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ)))
          ((((b₁, y₁), w₁), u₁), s₁) ((a, u), t₂) =
        ∑ t₁ : Sym (BitString n) ℓ,
          fockHadamard n ℓ s₁ t₁ *
            bosonStepOp (W := W)
              (fun y => diagonal fun s => (krausEigFn κ false (gammaWeight n ℓ s y) : ℂ))
              (fun y => diagonal fun s => (krausEigFn κ true (gammaWeight n ℓ s y) : ℂ))
              ((((b₁, y₁), w₁), u₁), t₁) ((a, u), t₂) := by
      rw [Matrix.mul_apply, sum_bosonPurified]
      rw [Finset.sum_eq_single ((b₁, y₁), w₁)]
      · rw [Finset.sum_eq_single u₁]
        · refine Finset.sum_congr rfl fun t₁ _ => ?_
          simp [kroneckerMap_apply]
        · intro u' _ hu'
          exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu'.symm]
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [kroneckerMap_apply, ha'.symm]
      · simp
    simp_rw [hmul_left]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single u₂]
      · simp only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, bosonOracle,
          bosonStepOp, Matrix.of_apply]
        by_cases ha : ((b₁, y₁), w₁) = a₂
        · subst ha
          rw [ite_eq_left rfl]
          cases b₁
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hu : u₁ = u₂
            · subst hu
              simp only [true_and, mul_ite, mul_one, mul_zero]
              have hinner (t₂ : Sym (BitString n) ℓ) :
                  (∑ t₁ : Sym (BitString n) ℓ, if t₁ = t₂ then fockHadamard n ℓ s₁ t₁ else 0) =
                    fockHadamard n ℓ s₁ t₂ := by
                rw [Finset.sum_eq_single t₂]
                · simp
                · intro t₁ _ ht₁
                  simp [ht₁]
                · simp
              simp_rw [hinner]
              have h2 := congrFun (congrFun (fockHadamard_mul_self n ℓ) s₁) s₂
              simpa [Matrix.mul_apply, Matrix.one_apply] using h2
            · simp [hu]
          · simp only [↓reduceIte, krausOp_eq_conj_diagonal, Matrix.mul_apply, Finset.sum_mul,
              mul_add, add_mul, Finset.sum_add_distrib]
            congr 1 <;>
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t₁ _ => by ring
        · rw [ite_eq_right ha]
          refine Finset.sum_eq_zero fun t₂ _ => ?_
          simp [ha]
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu']
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [kroneckerMap_apply, ha']
    · simp
  calc (bosonPurifyV1 n ℓ (W := W) κ)ᴴ * bosonPhaseV2 n ℓ * bosonPurifyV1 n ℓ κ
      = (1 ⊗ₖ fockHadamard n ℓ) *
          (bosonPurifyV1Pos n ℓ κ * bosonPhaseV2 n ℓ * bosonPurifyV1Pos n ℓ κ) *
          (1 ⊗ₖ fockHadamard n ℓ) := by
        simp only [bosonPurifyV1, conjTranspose_mul, hH_h,
          (bosonPurifyV1Pos_isHermitian n ℓ κ).eq, Matrix.mul_assoc]
    _ = bosonOracle n ℓ κ := by rw [bosonPurifyV1Pos_conj_phaseV2 hκ n ℓ, hconj_step]

/-- Initial bosonic oracle state `ψ₀ ⊗ |⊥⟩^{⊗ 2^n} ⊗ |ℓ, 0, …, 0⟩` in the momentum basis. -/
@[expose] noncomputable def bosonInitState (n ℓ : ℕ) {W : Type*}
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  vecTensor (vecTensor ψ₀ (ket (fun _ : BitString n => false))) (ket (zeroModeSym n ℓ))

/-- Momentum-basis post-query state `|ψ_PQ⟩` after `T` queries to `bosonOracle`. -/
@[expose] noncomputable def bosonPostQueryState (n ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) (T : ℕ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  runQueryAlg T (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
    (bosonOracle n ℓ κ) (bosonInitState n ℓ ψ₀)

/-- Sandwiched post-query state `|ψ_{R, r}⟩` after `T` queries to `sandwichedBosonOracle R r`. -/
@[expose] noncomputable def sandwichedPostQueryState (n ℓ : ℕ) {W : Type*} [Fintype W]
    [DecidableEq W] (κ : ℝ) (R r T : ℕ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) :=
  runQueryAlg T (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
    (sandwichedBosonOracle n ℓ κ R r) (bosonInitState n ℓ ψ₀)

/-- `bosonPurifyV1` commutes with any algorithm step unitary `(A ⊗ 1) ⊗ 1`. -/
theorem bosonPurifyV1_comm_step {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W] (κ : ℝ)
    (A : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ) :
    bosonPurifyV1 n ℓ κ *
        ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        bosonPurifyV1 n ℓ κ := by
  have h1 : bosonPurifyV1Pos n ℓ κ *
        ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        bosonPurifyV1Pos n ℓ κ := by
    ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_bosonPurified, sum_bosonPurified]
    simp only [bosonPurifyV1Pos, kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single s₁]
          · symm
            rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single u₁]
              · rw [Finset.sum_eq_single s₁]
                · simp [mul_comm]
                · intro s _ hs; simp [hs.symm]
                · simp
              · intro u _ hu
                exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
              · simp
            · intro a _ ha
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
            · simp
          · intro s _ hs; simp [hs.symm]
          · simp
        · intro u _ hu
          exact Finset.sum_eq_zero fun _ _ => by simp [hu]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha.symm]
      · simp
    · have hL : ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
          ∑ s : Sym (BitString n) ℓ,
          (if a₁ = a ∧ s₁ = s then v1Table κ n ℓ s₁ u₁ u else 0) *
            (A a a₂ * (if u = u₂ then 1 else 0) * (if s = s₂ then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun s _ => by
            by_cases h : a₁ = a ∧ s₁ = s
            · rcases h with ⟨rfl, rfl⟩; simp [hs]
            · simp [h]
      have hR : ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool,
          ∑ s : Sym (BitString n) ℓ,
          (A a₁ a * (if u₁ = u then 1 else 0) * (if s₁ = s then 1 else 0)) *
            (if a = a₂ ∧ s = s₂ then v1Table κ n ℓ s u u₂ else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun s _ => by
            by_cases h : s₁ = s
            · subst h; simp [hs]
            · simp [h]
      rw [hL, hR]
  have h2 : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
        fockHadamard n ℓ) *
        ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((A ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        (1 ⊗ₖ fockHadamard n ℓ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  calc bosonPurifyV1 n ℓ κ * ((A ⊗ₖ 1) ⊗ₖ 1)
      = bosonPurifyV1Pos n ℓ κ * ((1 ⊗ₖ fockHadamard n ℓ) * ((A ⊗ₖ 1) ⊗ₖ 1)) := by
        simp only [bosonPurifyV1, Matrix.mul_assoc]
    _ = (bosonPurifyV1Pos n ℓ κ * ((A ⊗ₖ 1) ⊗ₖ 1)) * (1 ⊗ₖ fockHadamard n ℓ) := by
        rw [h2, Matrix.mul_assoc]
    _ = ((A ⊗ₖ 1) ⊗ₖ 1) * bosonPurifyV1 n ℓ κ := by
        rw [h1, bosonPurifyV1, Matrix.mul_assoc]

/-- Running with `bosonPhaseV2` on a state diagonal in `(u, s)` acts independently on each classical
oracle branch `(u, s)`. -/
theorem runQueryAlg_bosonPhaseV2_apply {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ (T : ℕ)
      (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (Φ : EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) ×
        Sym (BitString n) ℓ))
      (a : (Bool × BitString n) × W) (u : BitString n → Bool) (s : Sym (BitString n) ℓ),
      (runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ) Φ).ofLp ((a, u), s) =
        (runQueryAlg T stepU (classicalPhaseOracle u)
          (WithLp.toLp 2 fun a' => Φ.ofLp ((a', u), s))).ofLp a
  | 0, _, _, _, _, _ => rfl
  | t + 1, stepU, Φ, a, u, s => by
    simp only [runQueryAlg, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [sum_bosonPurified]
    have hrow (a' : (Bool × BitString n) × W) (u' : BitString n → Bool) (s' : Sym (BitString n) ℓ) :
        (((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          bosonPhaseV2 n ℓ (W := W)) ((a, u), s) ((a', u'), s') =
        if u = u' ∧ s = s' then (stepU (Fin.last t) * classicalPhaseOracle (W := W) u) a a'
        else 0 := by
      rcases a' with ⟨⟨b', y'⟩, w'⟩
      unfold bosonPhaseV2 classicalPhaseOracle
      rw [mul_diagonal, mul_diagonal]
      simp only [kroneckerMap_apply, Matrix.one_apply]
      by_cases hus : u = u' ∧ s = s'
      · rcases hus with ⟨rfl, rfl⟩
        simp
      · have hnot : ¬(u = u' ∧ s = s') := hus
        by_cases hu : u = u'
        · subst hu
          have hs : s ≠ s' := fun h => hnot ⟨rfl, h⟩
          simp [hs]
        · simp [hu]
    have hsum_eq :
        ∑ a' : (Bool × BitString n) × W, ∑ u' : BitString n → Bool, ∑ s' : Sym (BitString n) ℓ,
          (((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
            bosonPhaseV2 n ℓ (W := W)) ((a, u), s) ((a', u'), s') *
          (runQueryAlg t (fun i => ((stepU i.castSucc ⊗ₖ 1) ⊗ₖ 1)) (bosonPhaseV2 n ℓ) Φ).ofLp
            ((a', u'), s') =
        ∑ a' : (Bool × BitString n) × W, ∑ u' : BitString n → Bool, ∑ s' : Sym (BitString n) ℓ,
          (if u = u' ∧ s = s' then (stepU (Fin.last t) * classicalPhaseOracle (W := W) u) a a'
            else 0) *
          (runQueryAlg t (fun i => ((stepU i.castSucc ⊗ₖ 1) ⊗ₖ 1)) (bosonPhaseV2 n ℓ) Φ).ofLp
            ((a', u'), s') :=
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun s' _ => by rw [hrow a' u' s']
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single s]
      · simp only [and_self, ↓reduceIte]
        congr 1
        exact runQueryAlg_bosonPhaseV2_apply t (fun i => stepU i.castSucc) Φ a' u s
      · intro s' _ hs'
        rw [ite_eq_right (fun h => hs' h.2.symm), zero_mul]
      · simp
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun h => hu' h.1.symm), zero_mul]
    · simp

/-- `bosonPurifyV1` maps `bosonInitState ψ₀` to the exact superposition weighted by
`√(strongWeight κ n ℓ s u)`. -/
theorem bosonPurifyV1_apply_initState {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (a : (Bool × BitString n) × W) (u : BitString n → Bool) (s : Sym (BitString n) ℓ) :
    ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀)).ofLp ((a, u), s) =
      (Real.sqrt (strongWeight κ n ℓ s u) : ℂ) * ψ₀.ofLp a := by
  rw [bosonPurifyV1, toEuclideanLin_mul_apply, bosonInitState, kronecker_toEuclideanLin_vecTensor,
    Matrix.toLpLin_one, LinearMap.id_apply]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  rw [sum_bosonPurified]
  simp only [bosonPurifyV1Pos, Matrix.of_apply, vecTensor_ofLp]
  rw [Finset.sum_eq_single a]
  · have hinner (u' : BitString n → Bool) :
        ∑ s' : Sym (BitString n) ℓ,
          (if a = a ∧ s = s' then v1Table κ n ℓ s u u' else 0) *
            (ψ₀.ofLp a * (ket (fun _ => false)).ofLp u' *
              ((fockHadamard n ℓ).toEuclideanLin (ket (zeroModeSym n ℓ))).ofLp s') =
          v1Table κ n ℓ s u u' * (ψ₀.ofLp a * (ket (fun _ => false)).ofLp u' *
            (initBosonState n ℓ).ofLp s) := by
      rw [Finset.sum_eq_single s]
      · simp [initBosonState]
      · intro s' _ hs'; simp [hs'.symm]
      · simp
    refine (Finset.sum_congr rfl fun u' _ => hinner u').trans ?_
    have hfactor : ∑ u' : BitString n → Bool,
        v1Table κ n ℓ s u u' * (ψ₀.ofLp a * (ket (fun _ => false)).ofLp u' *
          (initBosonState n ℓ).ofLp s) =
        ((v1Table κ n ℓ s).toEuclideanLin (ket (fun _ => false))).ofLp u *
          (initBosonState n ℓ).ofLp s * ψ₀.ofLp a := by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' _ => by ring
    rw [hfactor, v1Table_toEuclideanLin_ket_false hκ n ℓ s u, initBosonState_apply,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (strongWeightU_nonneg hκ n ℓ s u),
      strongWeight, strongWeightS, mul_comm (strongWeightU κ n ℓ s u)]
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
  · simp

/-- `bosonPurifyV1Pos` commutes with the position-basis success projector `succProj`. -/
theorem bosonPurifyV1Pos_comm_succProj {n ℓ v : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (κ : ℝ) (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    bosonPurifyV1Pos n ℓ κ *
        succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) =>
          guesses au.1) =
      succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) =>
          guesses au.1) *
        bosonPurifyV1Pos n ℓ κ := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_bosonPurified, sum_bosonPurified]
  simp only [succProj, controlled, bosonPurifyV1Pos, Matrix.of_apply]
  by_cases h : a₁ = a₂ ∧ s₁ = s₂
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single u₂]
      · rw [Finset.sum_eq_single s₁]
        · symm
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single u₁]
            · rw [Finset.sum_eq_single s₁]
              · simp [mul_comm]
              · intro s _ hs; simp [hs.symm]
              · simp
            · intro u _ hu
              exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
            · simp
          · intro a _ ha
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
          · simp
        · intro s _ hs; simp [hs.symm]
        · simp
      · intro u _ hu
        exact Finset.sum_eq_zero fun _ _ => by simp [hu]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha.symm]
    · simp
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro a _
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : a = a₂ ∧ s = s₂
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : (a₁, u₁) = (a, u)
        · have ha : a₁ = a := congrArg Prod.fst h2
          have hs : s₁ ≠ s := fun hs => h ⟨ha, hs⟩
          simp [h2, hs]
        · simp [h2]
      · simp [h1]
    · intro a _
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : a₁ = a ∧ s₁ = s
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : (a₁, u) = (a₂, u₂)
        · have ha : a₁ = a₂ := congrArg Prod.fst h2
          have hs : s₁ ≠ s₂ := fun hs => h ⟨ha, hs⟩
          simp [h2, hs]
        · simp [h2]
      · simp [h1]

/-- Unitary reduction of the momentum-basis success probability on `bosonPostQueryState` to the
position-basis success probability on the purified `bosonPhaseV2` post-query state. -/
theorem norm_sq_bosonPostQuery_succProj_eq {n ℓ v T : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    let P_pos := succProj n ℓ v
      (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
    let Ψ := runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ)
      ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀))
    ‖(((1 ⊗ₖ fockHadamard n ℓ) * P_pos * (1 ⊗ₖ fockHadamard n ℓ)).toEuclideanLin
      (bosonPostQueryState n ℓ κ T stepU ψ₀))‖ ^ 2 =
      ‖P_pos.toEuclideanLin Ψ‖ ^ 2 := by
  intro P_pos Ψ
  have hV_u := bosonPurifyV1_unitary hκ n ℓ (W := W)
  have hPQ : bosonPostQueryState n ℓ κ T stepU ψ₀ = (bosonPurifyV1 n ℓ κ)ᴴ.toEuclideanLin Ψ := by
    unfold bosonPostQueryState
    rw [← bosonPurifyV1_conj_phaseV2_eq_bosonOracle hκ n ℓ]
    exact runQueryAlg_conj_unitary hV_u.1 hV_u.2 T _ (bosonPhaseV2 n ℓ)
      (fun t => bosonPurifyV1_comm_step κ (stepU t)) (bosonInitState n ℓ ψ₀)
  set H : Matrix ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ)
      ((((Bool × BitString n) × W) × (BitString n → Bool)) × Sym (BitString n) ℓ) ℂ :=
    (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ
  have hH2 : H * H = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, fockHadamard_mul_self, one_kronecker_one]
  have hH_mem : H ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, (fockHadamard_isHermitian n ℓ).eq, hH2]
  have hPpos_mem : bosonPurifyV1Pos n ℓ (W := W) κ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, (bosonPurifyV1Pos_isHermitian n ℓ κ).eq,
      bosonPurifyV1Pos_mul_self hκ n ℓ]
  have hcomm_P := bosonPurifyV1Pos_comm_succProj (n := n) (ℓ := ℓ) κ guesses
  have hmat : bosonPurifyV1Pos n ℓ (W := W) κ * (P_pos * H) *
      (bosonPurifyV1 n ℓ (W := W) κ)ᴴ = P_pos := by
    rw [bosonPurifyV1, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      (fockHadamard_isHermitian n ℓ).eq, (bosonPurifyV1Pos_isHermitian n ℓ κ).eq,
      ← Matrix.mul_assoc (bosonPurifyV1Pos n ℓ κ) P_pos H, hcomm_P]
    calc P_pos * bosonPurifyV1Pos n ℓ κ * H * (H * bosonPurifyV1Pos n ℓ κ)
        = P_pos * (bosonPurifyV1Pos n ℓ κ * ((H * H) * bosonPurifyV1Pos n ℓ κ)) := by
          simp only [Matrix.mul_assoc]
      _ = P_pos := by
          rw [hH2, Matrix.one_mul, bosonPurifyV1Pos_mul_self hκ n ℓ, Matrix.mul_one]
  change ‖(H * P_pos * H).toEuclideanLin (bosonPostQueryState n ℓ κ T stepU ψ₀)‖ ^ 2 =
    ‖P_pos.toEuclideanLin Ψ‖ ^ 2
  rw [hPQ, Matrix.mul_assoc H, toEuclideanLin_mul_apply,
    norm_toEuclideanLin_of_mem_unitaryGroup hH_mem,
    ← norm_toEuclideanLin_of_mem_unitaryGroup hPpos_mem, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, hmat]

/-- **Lemma 9.1 (`lem:bot_oracle_identical`)**: the expected probability over `(S, U) ~ Strong`
that a `T`-query algorithm outputs `v` distinct elements of `S` equals the squared norm of the
momentum-basis success projector on `bosonPostQueryState`
([BostanciHaferkampNirkheZhandry2026], Lemma 9.1). -/
theorem expected_succ_prob_eq_norm_sq {n ℓ v T : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        strongWeight κ n ℓ s u *
          ‖(succProjAt s guesses).toEuclideanLin
            (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀)‖ ^ 2 =
      ‖(((1 ⊗ₖ fockHadamard n ℓ) *
          succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) =>
            guesses au.1) *
          (1 ⊗ₖ fockHadamard n ℓ)).toEuclideanLin
          (bosonPostQueryState n ℓ κ T stepU ψ₀))‖ ^ 2 := by
  set P_pos := succProj n ℓ v
    (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
  set Ψ := runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ)
    ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀))
  rw [norm_sq_bosonPostQuery_succProj_eq hκ stepU ψ₀ guesses]
  have hΨ_apply (a : (Bool × BitString n) × W) (u : BitString n → Bool) (s : Sym (BitString n) ℓ) :
      Ψ.ofLp ((a, u), s) =
        (Real.sqrt (strongWeight κ n ℓ s u) : ℂ) *
          (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀).ofLp a := by
    rw [show Ψ = runQueryAlg T (fun t => (stepU t ⊗ₖ 1) ⊗ₖ 1) (bosonPhaseV2 n ℓ)
      ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀)) from rfl,
      runQueryAlg_bosonPhaseV2_apply]
    have hsmul : (WithLp.toLp 2 fun a' =>
        ((bosonPurifyV1 n ℓ κ).toEuclideanLin (bosonInitState n ℓ ψ₀)).ofLp ((a', u), s)) =
        (Real.sqrt (strongWeight κ n ℓ s u) : ℂ) • ψ₀ := by
      ext a'
      exact bosonPurifyV1_apply_initState hκ ψ₀ a' u s
    rw [hsmul, runQueryAlg_smul]
    rfl
  rw [EuclideanSpace.norm_sq_eq, sum_bosonPurified]
  have hswap :
      ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
        ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 =
      ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool, ∑ a : (Bool × BitString n) × W,
        ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ u : BitString n → Bool, ∑ a : (Bool × BitString n) × W, ∑ s : Sym (BitString n) ℓ,
            ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2
        = ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ, ∑ a : (Bool × BitString n) × W,
            ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool, ∑ a : (Bool × BitString n) × W,
            ‖(P_pos.toEuclideanLin Ψ).ofLp ((a, u), s)‖ ^ 2 := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hP_entry : (P_pos.toEuclideanLin Ψ).ofLp ((a, u), s) =
      if Function.Injective (guesses a) ∧ ∀ i : Fin v, guesses a i ∈ s then
        Ψ.ofLp ((a, u), s) else 0 := by
    simp only [P_pos, succProj, controlled, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec,
      dotProduct]
    rw [sum_bosonPurified, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'
          simp [hs'.symm]
        · simp
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ => by simp [hu'.symm]
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
    · simp
  rw [hP_entry, hΨ_apply]
  simp only [succProjAt, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
  split_ifs
  · rw [one_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (strongWeight_nonneg hκ n ℓ s u)]
  · simp

end BosonicPurification

/-! ### Path expansion and Lemma 10.4 (State-level condensate sandwiching) -/

section StateSandwiching

/-- Query-register projector onto `(b, y) : Bool × BitString n`. -/
@[expose] def queryProj {n : ℕ} {W : Type*} [DecidableEq W] (b : Bool) (y : BitString n) :
    Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ :=
  diagonal fun q => if q.1 = (b, y) then 1 else 0

theorem normBound_queryProj {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (b : Bool) (y : BitString n) : NormBound (queryProj (W := W) b y) 1 :=
  normBound_diagonal_ite _

/-- A single branch `(active, query, bit)` in the bosonic oracle path expansion. -/
@[ext] structure BosonBranch (n : ℕ) where
  /-- Whether the query control bit `b` is active (`true`). -/
  active : Bool
  /-- Query string `y : BitString n`. -/
  query : BitString n
  /-- Kraus operator outcome bit `x : Bool`. -/
  bit : Bool
  deriving DecidableEq

/-- Equivalence between `BosonBranch n` and `(Bool × BitString n) × Bool`. -/
@[expose] def bosonBranchEquiv (n : ℕ) : BosonBranch n ≃ (Bool × BitString n) × Bool where
  toFun τ := ((τ.active, τ.query), τ.bit)
  invFun := fun ⟨⟨b, y⟩, x⟩ => ⟨b, y, x⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

instance (n : ℕ) : Fintype (BosonBranch n) :=
  Fintype.ofEquiv ((Bool × BitString n) × Bool) (bosonBranchEquiv n).symm

/-- Table-register branch operator for path index `τ : BosonBranch n`. -/
@[expose] def uBranchOp {n : ℕ} (τ : BosonBranch n) :
    Matrix (BitString n → Bool) (BitString n → Bool) ℂ :=
  if τ.active then (if τ.bit then pauliXAt τ.query else pauliZAt τ.query)
  else if τ.bit then 0 else 1

theorem normBound_uBranchOp {n : ℕ} (τ : BosonBranch n) :
    NormBound (uBranchOp τ) 1 := by
  unfold uBranchOp
  split_ifs
  · exact normBound_pauliXAt _
  · exact normBound_pauliZAt _
  · exact normBound_zero zero_le_one
  · intro φ
    simp

/-- Boson-register branch operator for path index `τ : BosonBranch n`. -/
@[expose] def sBranchOp {n ℓ : ℕ}
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (τ : BosonBranch n) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  if τ.active then op τ.bit τ.query else 1

/-- Single-step path decomposition of `((U ⊗ 1) ⊗ 1) * bosonStepOp (op false) (op true)`. -/
theorem step_mul_bosonStepOp_eq_sum {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (U : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
        (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
      bosonStepOp (op false) (op true) =
      ∑ τ : BosonBranch n,
        ((U * queryProj τ.active τ.query) ⊗ₖ uBranchOp τ) ⊗ₖ sBranchOp op τ := by
  ext ⟨⟨a₁, u₁⟩, s₁⟩ ⟨⟨⟨⟨b₂, y₂⟩, w₂⟩, u₂⟩, s₂⟩
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp only [Matrix.sum_apply, kroneckerMap_apply, bosonStepOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((b₂, y₂), w₂)]
  · rw [Finset.sum_eq_single u₁]
    · rw [Finset.sum_eq_single s₁]
      · simp only [↓reduceIte, mul_one]
        refine Eq.trans ?_ (Fintype.sum_equiv (bosonBranchEquiv n)
          (fun c : BosonBranch n =>
            (U * queryProj (W := W) c.active c.query) a₁ ((b₂, y₂), w₂) *
              uBranchOp c u₁ u₂ * sBranchOp op c s₁ s₂)
          (fun p : (Bool × BitString n) × Bool =>
            (U * queryProj (W := W) p.1.1 p.1.2) a₁ ((b₂, y₂), w₂) *
              uBranchOp ⟨p.1.1, p.1.2, p.2⟩ u₁ u₂ *
              sBranchOp op ⟨p.1.1, p.1.2, p.2⟩ s₁ s₂)
          (fun _ => rfl)).symm
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (b₂, y₂)]
        · simp only [queryProj, mul_diagonal, ↓reduceIte, mul_one, Fintype.sum_bool, uBranchOp,
            sBranchOp]
          cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.zero_apply, Matrix.one_apply,
              zero_mul, mul_zero, zero_add]
            by_cases hu : u₁ = u₂ <;> by_cases hs : s₁ = s₂ <;> simp [hu, hs]
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_add]
            ring
        · intro by' _ hne
          exact Finset.sum_eq_zero fun _ _ => by simp [queryProj, mul_diagonal, hne.symm]
        · simp
      · intro s _ hs
        simp [hs.symm]
      · simp
    · intro u _ hu
      exact Finset.sum_eq_zero fun _ _ => by simp [hu.symm]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rcases a with ⟨⟨b, y⟩, w⟩
      simp [ha]
  · simp

/-- `T`-step path expansion of `runQueryAlg` with `bosonStepOp`. -/
theorem runQueryAlg_bosonStepOp_eq_sum_paths {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
    ∀ (T : ℕ)
      (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
      (φU : EuclideanSpace ℂ (BitString n → Bool))
      (φS : EuclideanSpace ℂ (Sym (BitString n) ℓ)),
      runQueryAlg T (fun t => (stepU t ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ))
          ⊗ₖ (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ))
        (bosonStepOp (op false) (op true))
        (vecTensor (vecTensor ψ₀ φU) φS) =
        ∑ path : Fin T → BosonBranch n,
          vecTensor
            (vecTensor
              ((List.ofFn fun i : Fin T =>
                  stepU i.rev *
                    queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀)
              ((List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin φU))
            ((List.ofFn fun i : Fin T => sBranchOp op (path i.rev)).prod.toEuclideanLin φS)
  | 0, _, ψ₀, φU, φS => by
    simp only [runQueryAlg, List.ofFn_zero, List.prod_nil, Matrix.toLpLin_one,
      LinearMap.id_apply, Fintype.sum_unique]
  | t + 1, stepU, ψ₀, φU, φS => by
    have ih := runQueryAlg_bosonStepOp_eq_sum_paths op t (fun i => stepU i.castSucc) ψ₀ φU φS
    simp only [runQueryAlg, ih, step_mul_bosonStepOp_eq_sum, map_sum, LinearMap.sum_apply,
      kronecker_toEuclideanLin_vecTensor, ← toEuclideanLin_mul_apply]
    rw [Finset.sum_comm]
    let g : BosonBranch n × (Fin t → BosonBranch n) →
        EuclideanSpace ℂ ((((Bool × BitString n) × W) × (BitString n → Bool)) ×
          Sym (BitString n) ℓ) := fun pair =>
      vecTensor
        (vecTensor
          ((stepU (Fin.last t) * queryProj pair.1.active pair.1.query *
            (List.ofFn fun i : Fin t =>
              stepU i.rev.castSucc *
                queryProj (pair.2 i.rev).active (pair.2 i.rev).query).prod).toEuclideanLin ψ₀)
          ((uBranchOp pair.1 *
            (List.ofFn fun i : Fin t => uBranchOp (pair.2 i.rev)).prod).toEuclideanLin φU))
        ((sBranchOp op pair.1 *
          (List.ofFn fun i : Fin t => sBranchOp op (pair.2 i.rev)).prod).toEuclideanLin φS)
    refine (Fintype.sum_prod_type g).symm.trans ?_
    refine Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (t + 1) => BosonBranch n)
      g _ fun pair => ?_
    rcases pair with ⟨τ, p⟩
    have hrev0 : (Fin.snoc (α := fun _ => BosonBranch n) p τ) (Fin.rev 0) = τ := by
      simp [Fin.rev_zero]
    have hrev_succ (i : Fin t) :
        (Fin.snoc (α := fun _ => BosonBranch n) p τ) (Fin.rev i.succ) = p i.rev := by
      rw [Fin.rev_succ, Fin.snoc_castSucc]
    have hA : (List.ofFn fun i : Fin (t + 1) =>
          stepU i.rev * queryProj
            ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev).active
            ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev).query).prod =
        (stepU (Fin.last t) * queryProj τ.active τ.query) *
          (List.ofFn fun i : Fin t =>
            stepU i.rev.castSucc * queryProj (p i.rev).active (p i.rev).query).prod := by
      rw [List.ofFn_succ, List.prod_cons, hrev0, Fin.rev_zero]
      congr 3
      funext i
      rw [hrev_succ, Fin.rev_succ]
    have hU : (List.ofFn fun i : Fin (t + 1) =>
          uBranchOp ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev)).prod =
        uBranchOp τ * (List.ofFn fun i : Fin t => uBranchOp (p i.rev)).prod := by
      rw [List.ofFn_succ, List.prod_cons, hrev0]
      congr 3
      funext i
      rw [hrev_succ]
    have hS : (List.ofFn fun i : Fin (t + 1) =>
          sBranchOp op ((Fin.snoc (α := fun _ => BosonBranch n) p τ) i.rev)).prod =
        sBranchOp op τ * (List.ofFn fun i : Fin t => sBranchOp op (p i.rev)).prod := by
      rw [List.ofFn_succ, List.prod_cons, hrev0]
      congr 3
      funext i
      rw [hrev_succ]
    simp only [g, Fin.snocEquiv, Equiv.coe_fn_mk, hA, hU, hS]

/-- Filtering out `active = false` (identity) steps in a path product of `sBranchOp`. -/
theorem listProd_sBranchOp_eq_filtered {n ℓ T : ℕ}
    (op : Bool → BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (path : Fin T → BosonBranch n) :
    (List.ofFn fun i : Fin T => sBranchOp op (path i.rev)).prod =
      (List.ofFn fun j : Fin ((List.finRange T).filter fun i => (path i.rev).active).length =>
        let idx := ((List.finRange T).filter fun i => (path i.rev).active)[j]
        op (path idx.rev).bit (path idx.rev).query).prod := by
  have hlist : ∀ L : List (Fin T),
      (L.map fun i => sBranchOp op (path i.rev)).prod =
        ((L.filter fun i => (path i.rev).active).map fun i =>
          op (path i.rev).bit (path i.rev).query).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.prod_cons, List.filter_cons, ih]
      unfold sBranchOp
      cases (path a.rev).active <;> simp
  rw [List.ofFn_eq_map, hlist (List.finRange T)]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

/-- Antitonicity of `aKrausDeg m r ε` in the accuracy parameter `ε > 0`. -/
theorem aKrausDeg_anti_eps (m r : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    aKrausDeg m r ε₂ ≤ aKrausDeg m r ε₁ := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hle
  unfold aKrausDeg flatPolyDeg
  have hsq : krausSqrtDeg m ε₂ ≤ krausSqrtDeg m ε₁ := by
    unfold krausSqrtDeg flatLogParam
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (max_le_max_left 1 (Nat.ceil_mono (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (div_le_div_of_nonneg_right hle (by positivity))))))) 2
  have hL : flatLogParam (ε₂ / (2 * (2 : ℝ) ^ m)) ≤ flatLogParam (ε₁ / (2 * (2 : ℝ) ^ m)) := by
    unfold flatLogParam
    refine max_le_max_left 1 (Nat.ceil_mono (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (div_le_div_of_nonneg_right hle (by positivity)))))
  have hM : Nat.ceil ((2 * krausSqrtDeg m ε₂ + 2 : ℕ) * m * (32 : ℝ)) ≤
      Nat.ceil ((2 * krausSqrtDeg m ε₁ + 2 : ℕ) * m * (32 : ℝ)) := by
    apply Nat.ceil_mono; gcongr
  gcongr

/-- **Lemma 10.4 + Theorem 10.1 (state-level condensate sandwiching)**:
for any `T`-query algorithm with contraction step operators `stepU`, `0 ≤ κ ≤ 1`, `0 < ι ≤ 1`,
setting `ε = ι / 2^((n + 2) * T)`, if `r ≥ sandwichInnerRad T ε` and
`R ≥ r + 2 * aKrausDeg 1 r (ε / (4 * (T + 1)))`, then
`‖|ψ_PQ⟩ - |ψ_{R, r}⟩‖ ≤ ι * ‖ψ₀‖`
([BostanciHaferkampNirkheZhandry2026], Lemma 10.4 & Theorem 10.1). -/
theorem norm_bosonPostQueryState_sub_sandwiched_le {n ℓ T r R : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] {κ ι : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r)
    (hR : r + 2 * aKrausDeg 1 r (ι / (2 : ℝ) ^ ((n + 2) * T) / (4 * (T + 1 : ℝ))) ≤ R)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖bosonPostQueryState n ℓ κ T stepU ψ₀ - sandwichedPostQueryState n ℓ κ R r T stepU ψ₀‖ ≤
      ι * ‖ψ₀‖ := by
  set ε : ℝ := ι / (2 : ℝ) ^ ((n + 2) * T)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hι1.trans (by exact_mod_cast Nat.one_le_two_pow)
  unfold bosonPostQueryState sandwichedPostQueryState bosonOracle sandwichedBosonOracle
    bosonInitState
  rw [runQueryAlg_bosonStepOp_eq_sum_paths (krausOp n ℓ κ),
    runQueryAlg_bosonStepOp_eq_sum_paths (sandwichedKrausOp n ℓ κ R r),
    ← Finset.sum_sub_distrib]
  have hcard : (univ : Finset (Fin T → BosonBranch n)).card = 2 ^ ((n + 2) * T) := by
    have hbc : Fintype.card (BosonBranch n) = 2 ^ (n + 2) := by
      rw [Fintype.card_congr (bosonBranchEquiv n)]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      rw [pow_add]
      ring
    rw [card_univ, Fintype.card_fun, hbc, Fintype.card_fin, ← pow_mul]
  have hterm (path : Fin T → BosonBranch n) :
      ‖vecTensor
          (vecTensor
            ((List.ofFn fun i : Fin T =>
                stepU i.rev *
                  queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀)
            ((List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
              (ket (fun _ : BitString n => false))))
          ((List.ofFn fun i : Fin T => sBranchOp (krausOp n ℓ κ) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ))) -
        vecTensor
          (vecTensor
            ((List.ofFn fun i : Fin T =>
                stepU i.rev *
                  queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀)
            ((List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
              (ket (fun _ : BitString n => false))))
          ((List.ofFn fun i : Fin T =>
              sBranchOp (sandwichedKrausOp n ℓ κ R r) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ)))‖ ≤ ε * ‖ψ₀‖ := by
    rw [vecTensor_sub_right, norm_vecTensor, norm_vecTensor]
    have hA_le : ‖(List.ofFn fun i : Fin T =>
          stepU i.rev * queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀‖ ≤
        ‖ψ₀‖ := by
      simpa only [one_mul] using normBound_listProd_of_normBound_one
        (List.ofFn fun i : Fin T => stepU i.rev * queryProj (path i.rev).active (path i.rev).query)
        (fun M hM => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
          simpa only [one_mul] using (hstepU i.rev).mul (normBound_queryProj _ _)) ψ₀
    have hU_le : ‖(List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
          (ket (fun _ : BitString n => false))‖ ≤ 1 := by
      have hb := normBound_listProd_of_normBound_one
        (List.ofFn fun i : Fin T => uBranchOp (path i.rev))
        (fun M hM => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
          exact normBound_uBranchOp _) (ket (fun _ : BitString n => false))
      simpa only [one_mul, norm_ket] using hb
    have hS_le :
        ‖(List.ofFn fun i : Fin T => sBranchOp (krausOp n ℓ κ) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ)) -
          (List.ofFn fun i : Fin T =>
              sBranchOp (sandwichedKrausOp n ℓ κ R r) (path i.rev)).prod.toEuclideanLin
            (ket (zeroModeSym n ℓ))‖ ≤ ε := by
      rw [listProd_sBranchOp_eq_filtered (krausOp n ℓ κ),
        listProd_sBranchOp_eq_filtered (sandwichedKrausOp n ℓ κ R r),
        ← conProj_zero_toEuclideanLin_zeroModeSym (n := n) (ℓ := ℓ),
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← LinearMap.sub_apply,
        ← map_sub, ← Matrix.sub_mul]
      let active := (List.finRange T).filter fun i => (path i.rev).active
      have hlen : active.length ≤ T := (List.length_filter_le _ _).trans (by simp)
      have hr' : sandwichInnerRad active.length ε ≤ r := by
        refine (Nat.mul_le_mul_left 2 ?_).trans hr
        have hε_le : ε / (2 * (T + 1 : ℝ)) ≤ ε / (2 * (active.length + 1 : ℝ)) :=
          div_le_div_of_nonneg_left hε0.le (by positivity) (by gcongr)
        exact (aKrausDeg_anti_eps active.length 0 (by positivity) hε_le).trans
          (aKrausDeg_mono_m hlen 0 (by positivity))
      have hR' : r + 2 * aKrausDeg 1 r (ε / (4 * (active.length + 1 : ℝ))) ≤ R := by
        refine (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) r).trans hR
        exact aKrausDeg_anti_eps 1 r (by positivity)
          (div_le_div_of_nonneg_left hε0.le (by positivity) (by gcongr))
      have hb := normBound_prod_krausOp_sub_sandwiched (n := n) (ℓ := ℓ) hκ0 hκ1 hε0 hε1 hr' hR'
        (fun j : Fin active.length => (path (active[j]).rev).bit)
        (fun j : Fin active.length => (path (active[j]).rev).query)
        (ket (zeroModeSym n ℓ))
      simpa only [norm_ket, mul_one] using hb
    have hAU : ‖(List.ofFn fun i : Fin T =>
          stepU i.rev * queryProj (path i.rev).active (path i.rev).query).prod.toEuclideanLin ψ₀‖ *
        ‖(List.ofFn fun i : Fin T => uBranchOp (path i.rev)).prod.toEuclideanLin
          (ket (fun _ => false))‖ ≤ ‖ψ₀‖ :=
      (mul_le_mul hA_le hU_le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    calc _ ≤ ‖ψ₀‖ * ε := mul_le_mul hAU hS_le (norm_nonneg _) (norm_nonneg _)
      _ = ε * ‖ψ₀‖ := mul_comm _ _
  calc ‖∑ path : Fin T → BosonBranch n, _‖
      ≤ ∑ path : Fin T → BosonBranch n, (ε * ‖ψ₀‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun path _ => hterm path)
    _ = ((2 : ℝ) ^ ((n + 2) * T)) * (ε * ‖ψ₀‖) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ι * ‖ψ₀‖ := by
        simp only [ε]
        field_simp

end StateSandwiching

end Cslib.Quantum.CompressedOracle.SecondQuantization
