/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.LiebRobinson
public import CslibFrontier.Computability.Circuit.Quantum.LocalLightCone
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topological and correlation-based quantum state-preparation depth lower bounds

This module proves unconditional depth and continuous-time lower bounds for preparing long-range
correlated states and quantum error-correcting code states from arbitrary product states (with or
without distance-preserving product ancillas), building on the continuous-time Lieb-Robinson / BHV
machinery in `CslibFrontier.Foundations.Quantum.LiebRobinson` and the exact discrete causal light
cones in `CslibFrontier.Computability.Circuit.Quantum.LocalLightCone`.

## Main definitions

* `Cslib.Quantum.expectVal`, `Cslib.Quantum.connectedCorr`: pure-state expectation values
  `⟨ψ| A |ψ⟩` and connected two-point correlation functions
  `⟨ψ| A B |ψ⟩ - ⟨ψ| A |ψ⟩ ⟨ψ| B |ψ⟩`.
* `Cslib.Quantum.quditProdState`, `Cslib.Quantum.prodStateBool`: arbitrary unentangled product
  states on `n` qudits or `n` qubits.
* `Cslib.Quantum.ghzState`: the `n`-qubit GHZ / cat state `(|0^n⟩ + |1^n⟩) / √2`.
* `Cslib.Quantum.tensorExt`: tensor-product embedding of a system state and an ancilla state into
  a `DistancePreservingExt` register.
* `Cslib.Quantum.qubitToQuditState`: canonical isometric transport of `Qubits n` to
  `EuclideanSpace ℂ (QuditConfig n 2)`.

## Main results

* `Cslib.Quantum.expectVal_mul_quditProdState_of_disjoint`,
  `Cslib.Quantum.connectedCorr_prodStateBool_eq_zero`: product states have zero connected
  correlations between disjoint-support observables.
* `Cslib.Quantum.norm_connectedCorr_sub_le`,
  `Cslib.Quantum.norm_connectedCorr_sub_le_of_fidelity`: Lipschitz and fidelity stability of
  connected two-point correlations.
* `Cslib.Quantum.layeredLocalCircuit_depth_lb_of_connectedCorr`,
  `Cslib.Quantum.layeredLocalCircuit_ext_depth_lb_of_connectedCorr`: unconditional discrete depth
  lower bounds `L ≤ 2 r · depth` from long-range connected correlations, including approximate
  fidelity and arbitrary distance-preserving product ancillas.
* `Cslib.Quantum.ghz_depth_lower_bound`, `Cslib.Quantum.ghz_ext_depth_lower_bound`: unconditional
  `n - 1 ≤ 2 r · depth` depth lower bounds for the infinite `n`-qubit 1D GHZ family on
  `SimpleGraph.pathGraph n`.
* `Cslib.Quantum.code_state_prep_exists_ball_card_ge_distance`,
  `Cslib.Quantum.code_state_prep_degree_depth_lb`,
  `Cslib.Quantum.code_state_prep_pathGraph_depth_lb`,
  `Cslib.Quantum.code_state_bipartite_depth_lb`: unconditional ball-volume, bounded-degree, 1D
  linear, and bipartite depth lower bounds for preparing any code state of a distance-`d` QECC
  with `2 ≤ codeDim P`.
* `Cslib.Quantum.bhv_connectedCorr_le`, `Cslib.Quantum.bhv_state_prep_time_lower_bound`,
  `Cslib.Quantum.bhv_state_prep_time_linear_lb`, `Cslib.Quantum.bhv_ghz_time_lower_bound`:
  continuous-time BHV (2006) Theorem 1 correlation-decay and linear state-preparation time lower
  bounds ([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006]).

## References

* [S. Bravyi, M. B. Hastings, and F. Verstraete, *Lieb-Robinson bounds and the generation of
  correlations and topological quantum order*][BravyiHastingsVerstraete2006],
  Phys. Rev. Lett. 97 (2006), 050401.
* [E. H. Lieb and D. W. Robinson, *The finite group velocity of quantum spin
  systems*][LiebRobinson1972], Commun. Math. Phys. 28 (1972), 251-257.
* [B. Nachtergaele and R. Sims, *Lieb-Robinson bounds and the exponential clustering
  theorem*][NachtergaeleSims2006], Commun. Math. Phys. 265 (2006), 119-130.
-/

public section

namespace Cslib.Quantum

open Matrix Finset SimpleGraph Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### Expectation values, connected correlations, product states, and stability -/

section Correlations

variable {ι : Type*} [Fintype ι]

/-- Pure-state expectation value `⟨ψ| A |ψ⟩ = star ψ ⬝ᵥ (A *ᵥ ψ)`. -/
@[expose] noncomputable def expectVal (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) : ℂ :=
  star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)

/-- Connected two-point correlation function `⟨ψ| A B |ψ⟩ - ⟨ψ| A |ψ⟩ ⟨ψ| B |ψ⟩`. -/
@[expose] noncomputable def connectedCorr (ψ : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) : ℂ :=
  expectVal ψ (A * B) - expectVal ψ A * expectVal ψ B

/-- Arbitrary `n`-qudit unentangled product state `⨂_{i : Fin n} φ i`. -/
@[expose] noncomputable def quditProdState {n q : ℕ}
    (φ : Fin n → EuclideanSpace ℂ (Fin q)) : EuclideanSpace ℂ (QuditConfig n q) :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (φ i).ofLp (x i)

/-- Arbitrary `n`-qubit unentangled product state `⨂_{i : Fin n} φ i`. -/
@[expose] noncomputable def prodStateBool {n : ℕ}
    (φ : Fin n → EuclideanSpace ℂ Bool) : Qubits n :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (φ i).ofLp (x i)

@[simp] theorem quditProdState_apply {n q : ℕ} (φ : Fin n → EuclideanSpace ℂ (Fin q))
    (x : QuditConfig n q) :
    (quditProdState φ).ofLp x = ∏ i : Fin n, (φ i).ofLp (x i) :=
  rfl

@[simp] theorem prodStateBool_apply {n : ℕ} (φ : Fin n → EuclideanSpace ℂ Bool)
    (x : Fin n → Bool) :
    (prodStateBool φ).ofLp x = ∏ i : Fin n, (φ i).ofLp (x i) :=
  rfl

private theorem norm_piProd {n : ℕ} {α : Type*} [Fintype α]
    (φ : Fin n → EuclideanSpace ℂ α) :
    ‖(WithLp.toLp 2 fun x : Fin n → α => ∏ i : Fin n, (φ i).ofLp (x i))‖ =
      ∏ i : Fin n, ‖φ i‖ := by
  have hsq : ‖(WithLp.toLp 2 fun x : Fin n → α => ∏ i : Fin n, (φ i).ofLp (x i))‖ ^ 2 =
      (∏ i : Fin n, ‖φ i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    calc ∑ x : Fin n → α, ‖∏ i : Fin n, (φ i).ofLp (x i)‖ ^ 2
        = ∑ x : Fin n → α, ∏ i : Fin n, ‖(φ i).ofLp (x i)‖ ^ 2 :=
          Finset.sum_congr rfl fun x _ => by rw [norm_prod, ← Finset.prod_pow]
      _ = ∏ i : Fin n, ∑ a : α, ‖(φ i).ofLp a‖ ^ 2 :=
          (Fintype.prod_sum (fun i a => ‖(φ i).ofLp a‖ ^ 2)).symm
      _ = ∏ i : Fin n, ‖φ i‖ ^ 2 :=
          Finset.prod_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (φ i)).symm
  have hnonneg : 0 ≤ ∏ i : Fin n, ‖φ i‖ := Finset.prod_nonneg fun i _ => norm_nonneg (φ i)
  nlinarith [norm_nonneg (WithLp.toLp 2 fun x : Fin n → α => ∏ i : Fin n, (φ i).ofLp (x i))]

theorem norm_quditProdState {n q : ℕ} (φ : Fin n → EuclideanSpace ℂ (Fin q)) :
    ‖quditProdState φ‖ = ∏ i : Fin n, ‖φ i‖ :=
  norm_piProd φ

theorem norm_prodStateBool {n : ℕ} (φ : Fin n → EuclideanSpace ℂ Bool) :
    ‖prodStateBool φ‖ = ∏ i : Fin n, ‖φ i‖ :=
  norm_piProd φ

theorem norm_quditProdState_eq_one {n q : ℕ} {φ : Fin n → EuclideanSpace ℂ (Fin q)}
    (hφ : ∀ i, ‖φ i‖ = 1) : ‖quditProdState φ‖ = 1 := by
  rw [norm_quditProdState]
  exact Finset.prod_eq_one fun i _ => hφ i

theorem norm_prodStateBool_eq_one {n : ℕ} {φ : Fin n → EuclideanSpace ℂ Bool}
    (hφ : ∀ i, ‖φ i‖ = 1) : ‖prodStateBool φ‖ = 1 := by
  rw [norm_prodStateBool]
  exact Finset.prod_eq_one fun i _ => hφ i

/-- Every computational basis state `|x⟩` is a product state of single-qubit basis states. -/
theorem ket_eq_prodStateBool {n : ℕ} (x : Fin n → Bool) :
    ket x = prodStateBool (fun i => ket (x i)) := by
  ext y
  rw [ket_apply, prodStateBool_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl]
    exact (Finset.prod_eq_one fun i _ => by rw [ket_apply, ite_eq_left rfl]).symm
  · rw [ite_eq_right hyx]
    have hex : ∃ i, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hyx (funext h)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ket_apply, ite_eq_right hi])).symm

private theorem star_dotProduct_self_eq_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq ψ
  rw [hψ, one_pow] at hsq
  calc ∑ i, star (ψ.ofLp i) * ψ.ofLp i
      = ∑ i, ((‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    _ = ((∑ i, ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = 1 := by rw [← hsq]; norm_num

theorem expectVal_eq_inner [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal ψ A = ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ⟫_ℂ := by
  rw [expectVal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

theorem expectVal_smul_unit {z : ℂ} (hz : ‖z‖ = 1) (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal (z • ψ) A = expectVal ψ A := by
  have hzz : star z * z = 1 := by rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  simp only [expectVal, WithLp.ofLp_smul, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, mul_comm z, hzz, one_mul]

theorem connectedCorr_smul_unit {z : ℂ} (hz : ‖z‖ = 1) (ψ : EuclideanSpace ℂ ι)
    (A B : Matrix ι ι ℂ) :
    connectedCorr (z • ψ) A B = connectedCorr ψ A B := by
  simp only [connectedCorr, expectVal_smul_unit hz]

theorem expectVal_sub (ψ : EuclideanSpace ℂ ι) (A B : Matrix ι ι ℂ) :
    expectVal ψ (A - B) = expectVal ψ A - expectVal ψ B := by
  simp only [expectVal, Matrix.sub_mulVec, dotProduct_sub]

theorem norm_expectVal_le [DecidableEq ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (A : Matrix ι ι ℂ) :
    ‖expectVal ψ A‖ ≤ ‖A‖ := by
  rw [expectVal_eq_inner]
  calc ‖⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A‖ := by rw [hψ, one_mul, mul_one]; exact Matrix.l2_opNorm_def A

private theorem norm_connectedCorr_le_two_mul [DecidableEq ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc ‖expectVal ψ (A * B) - expectVal ψ A * expectVal ψ B‖
      ≤ ‖expectVal ψ (A * B)‖ + ‖expectVal ψ A * expectVal ψ B‖ := norm_sub_le _ _
    _ ≤ ‖A * B‖ + ‖expectVal ψ A‖ * ‖expectVal ψ B‖ := by
        rw [norm_mul]; exact add_le_add (norm_expectVal_le hψ _) le_rfl
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ :=
        add_le_add (Matrix.l2_opNorm_mul A B)
          (mul_le_mul (norm_expectVal_le hψ A) (norm_expectVal_le hψ B)
            (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖A‖ * ‖B‖ := by ring

theorem expectVal_mulVec (ψ : EuclideanSpace ℂ ι) (U A : Matrix ι ι ℂ) :
    expectVal (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) A = expectVal ψ (Uᴴ * A * U) := by
  simp only [expectVal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
  congr 1
  rw [← Matrix.conjTranspose_conjTranspose U, ← Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

theorem expectVal_unitary [DecidableEq ι] (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (A : Matrix ι ι ℂ) :
    expectVal (unitaryEquiv U ψ) A =
      expectVal ψ ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) :=
  expectVal_mulVec ψ (U : Matrix ι ι ℂ) A

theorem connectedCorr_unitary [DecidableEq ι] (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (A B : Matrix ι ι ℂ) :
    connectedCorr (unitaryEquiv U ψ) A B =
      connectedCorr ψ ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ))
        ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  have hprod : (U : Matrix ι ι ℂ)ᴴ * (A * B) * (U : Matrix ι ι ℂ) =
      ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) := by
    calc (U : Matrix ι ι ℂ)ᴴ * (A * B) * (U : Matrix ι ι ℂ)
        = (U : Matrix ι ι ℂ)ᴴ * A * (((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) *
            (B * (U : Matrix ι ι ℂ))) := by
          rw [hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [connectedCorr, expectVal_unitary, hprod]

/-- Expectation value of `liftOp S A₀` on a normalized product state depends only on `S`. -/
private theorem expectVal_liftOp_quditProdState {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    (S : Finset (Fin n)) (A₀ : Matrix (S → Fin q) (S → Fin q) ℂ) :
    expectVal (quditProdState φ) (liftOp S A₀) =
      ∑ u : S → Fin q, ∑ v : S → Fin q,
        (∏ i : S, star ((φ i.val).ofLp (u i))) * A₀ u v * (∏ i : S, (φ i.val).ofLp (v i)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin q)
  have hprod_split (x : QuditConfig n q) :
      (∏ i : Fin n, (φ i).ofLp (x i)) =
        (∏ i : S, (φ i.val).ofLp ((e x).fst i)) *
          (∏ i : {i : Fin n // i ∉ S}, (φ i.val).ofLp ((e x).snd i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
    congr 1
    · exact Finset.prod_subtype (p := fun i : Fin n => i ∈ S) _
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
    · exact Finset.prod_subtype (p := fun i : Fin n => i ∉ S) _
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  have hout_sum : ∑ r : {i : Fin n // i ∉ S} → Fin q,
      (∏ i : {i : Fin n // i ∉ S}, star ((φ i.val).ofLp (r i)) * (φ i.val).ofLp (r i)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin n // i ∉ S}) (a : Fin q) =>
      star ((φ i.val).ofLp a) * (φ i.val).ofLp a)]
    exact Finset.prod_eq_one fun i _ => star_dotProduct_self_eq_one (hφ i.val)
  simp only [expectVal, dotProduct, mulVec, Pi.star_apply, quditProdState_apply, liftOp_apply]
  calc ∑ x : QuditConfig n q,
          star (∏ i : Fin n, (φ i).ofLp (x i)) * ∑ y : QuditConfig n q,
            (if ∀ i, i ∉ S → x i = y i then A₀ (fun i => x i.val) (fun i => y i.val) else 0) *
              (∏ i : Fin n, (φ i).ofLp (y i))
      = ∑ p : (S → Fin q) × ({i : Fin n // i ∉ S} → Fin q),
          star ((∏ i : S, (φ i.val).ofLp (p.fst i)) *
            (∏ i : {i : Fin n // i ∉ S}, (φ i.val).ofLp (p.snd i))) *
            ∑ q' : (S → Fin q) × ({i : Fin n // i ∉ S} → Fin q),
              (if p.snd = q'.snd then A₀ p.fst q'.fst else 0) *
                ((∏ i : S, (φ i.val).ofLp (q'.fst i)) *
                  (∏ i : {i : Fin n // i ∉ S}, (φ i.val).ofLp (q'.snd i))) := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        rw [hprod_split x]; congr 1
        refine Fintype.sum_equiv e _ _ fun y => ?_
        rw [hprod_split y]
        have hiff : (∀ i, i ∉ S → x i = y i) ↔ (e x).snd = (e y).snd :=
          ⟨fun h => funext fun i => h i.val i.property, fun h i hi => congrFun h ⟨i, hi⟩⟩
        rw [if_congr hiff rfl rfl]; rfl
    _ = ∑ r : {i : Fin n // i ∉ S} → Fin q,
          (∏ i : {i : Fin n // i ∉ S}, star ((φ i.val).ofLp (r i)) * (φ i.val).ofLp (r i)) *
            (∑ u : S → Fin q, ∑ v : S → Fin q,
              (∏ i : S, star ((φ i.val).ofLp (u i))) * A₀ u v *
                (∏ i : S, (φ i.val).ofLp (v i))) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single r]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_mul', star_prod, star_prod, Finset.prod_mul_distrib]; ring
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun v _ => by rw [ite_eq_right hr'.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
    _ = _ := by rw [← Finset.sum_mul, hout_sum, one_mul]

/-- **Product-state correlation factorization (qudits)**: on any normalized product state,
expectation values of products of disjoint-support operators factorize. -/
theorem expectVal_mul_quditProdState_of_disjoint {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    expectVal (quditProdState φ) (A * B) =
      expectVal (quditProdState φ) A * expectVal (quditProdState φ) B := by
  classical
  obtain ⟨A₀, rfl⟩ := hA; obtain ⟨B₀, rfl⟩ := hB
  let C₀ : Matrix ((S ∪ T : Finset (Fin n)) → Fin q) ((S ∪ T : Finset (Fin n)) → Fin q) ℂ :=
    fun u v =>
      A₀ (fun i => u ⟨i.val, Finset.mem_union_left T i.property⟩)
        (fun i => v ⟨i.val, Finset.mem_union_left T i.property⟩) *
      B₀ (fun i => u ⟨i.val, Finset.mem_union_right S i.property⟩)
        (fun i => v ⟨i.val, Finset.mem_union_right S i.property⟩)
  have hmul : liftOp S A₀ * liftOp T B₀ = liftOp (S ∪ T) C₀ := by
    ext x y; rw [liftOp_mul_apply_of_disjoint hST A₀ B₀ x y, liftOp_apply]
  rw [hmul, expectVal_liftOp_quditProdState hφ (S ∪ T) C₀,
    expectVal_liftOp_quditProdState hφ S A₀, expectVal_liftOp_quditProdState hφ T B₀]
  let eST : ((S ∪ T : Finset (Fin n)) → Fin q) ≃ (S → Fin q) × (T → Fin q) :=
    { toFun := fun u =>
        (fun i => u ⟨i.val, Finset.mem_union_left T i.property⟩,
         fun i => u ⟨i.val, Finset.mem_union_right S i.property⟩)
      invFun := fun p i =>
        if h : i.val ∈ S then p.fst ⟨i.val, h⟩
        else p.snd ⟨i.val, (Finset.mem_union.mp i.property).resolve_left h⟩
      left_inv := fun u => funext fun i => by by_cases h : i.val ∈ S <;> simp only [h, ↓reduceDIte]
      right_inv := fun p => by
        ext i
        · simp only [i.property, ↓reduceDIte]
        · simp only [Finset.disjoint_right.mp hST i.property, ↓reduceDIte] }
  have hprod_ST (g : Fin n → Fin q → ℂ) (u : (S ∪ T : Finset (Fin n)) → Fin q) :
      (∏ i : (S ∪ T : Finset (Fin n)), g i.val (u i)) =
        (∏ i : S, g i.val ((eST u).fst i)) * (∏ i : T, g i.val ((eST u).snd i)) := by
    let f : Fin n → ℂ := fun j => if h : j ∈ S ∪ T then g j (u ⟨j, h⟩) else 1
    have hU : ∏ i ∈ (S ∪ T).attach, g i.val (u i) = ∏ j ∈ S ∪ T, f j := by
      rw [← Finset.prod_attach (S ∪ T) f]
      exact Finset.prod_congr rfl fun i _ => by simp only [f, i.property, ↓reduceDIte]
    have hS' : ∏ i ∈ S.attach, g i.val ((eST u).fst i) = ∏ j ∈ S, f j := by
      rw [← Finset.prod_attach S f]
      exact Finset.prod_congr rfl fun i _ => by
        simp only [f, Finset.mem_union_left T i.property, ↓reduceDIte, eST, Equiv.coe_fn_mk]
    have hT' : ∏ i ∈ T.attach, g i.val ((eST u).snd i) = ∏ j ∈ T, f j := by
      rw [← Finset.prod_attach T f]
      exact Finset.prod_congr rfl fun i _ => by
        simp only [f, Finset.mem_union_right S i.property, ↓reduceDIte, eST, Equiv.coe_fn_mk]
    change ∏ i ∈ (S ∪ T).attach, g i.val (u i) =
      (∏ i ∈ S.attach, g i.val ((eST u).fst i)) * ∏ i ∈ T.attach, g i.val ((eST u).snd i)
    rw [hU, hS', hT', Finset.prod_union hST]
  let fA (uS vS : S → Fin q) : ℂ :=
    (∏ i : S, star ((φ i.val).ofLp (uS i))) * A₀ uS vS * ∏ i : S, (φ i.val).ofLp (vS i)
  let fB (uT vT : T → Fin q) : ℂ :=
    (∏ i : T, star ((φ i.val).ofLp (uT i))) * B₀ uT vT * ∏ i : T, (φ i.val).ofLp (vT i)
  calc ∑ u : (S ∪ T : Finset (Fin n)) → Fin q, ∑ v : (S ∪ T : Finset (Fin n)) → Fin q,
          (∏ i : (S ∪ T : Finset (Fin n)), star ((φ i.val).ofLp (u i))) * C₀ u v *
            (∏ i : (S ∪ T : Finset (Fin n)), (φ i.val).ofLp (v i))
      = ∑ p : (S → Fin q) × (T → Fin q), ∑ q' : (S → Fin q) × (T → Fin q),
          fA p.fst q'.fst * fB p.snd q'.snd := by
        refine Fintype.sum_equiv eST _ _ fun u => Fintype.sum_equiv eST _ _ fun v => ?_
        rw [hprod_ST (fun j a => star ((φ j).ofLp a)) u, hprod_ST (fun j a => (φ j).ofLp a) v]
        dsimp only [C₀, eST, fA, fB, Equiv.coe_fn_mk]; ring
    _ = (∑ uS, ∑ vS, fA uS vS) * (∑ uT, ∑ vT, fB uT vT) := by
        rw [Fintype.sum_prod_type]
        calc ∑ uS, ∑ uT, ∑ q' : (S → Fin q) × (T → Fin q), fA uS q'.fst * fB uT q'.snd
            = ∑ uS, ∑ uT, (∑ vS, fA uS vS) * (∑ vT, fB uT vT) :=
              Finset.sum_congr rfl fun uS _ => Finset.sum_congr rfl fun uT _ => by
                rw [Fintype.sum_prod_type, Finset.sum_mul]
                exact Finset.sum_congr rfl fun vS _ => by
                  dsimp only; exact (Finset.mul_sum _ _ _).symm
          _ = (∑ uS, ∑ vS, fA uS vS) * (∑ uT, ∑ vT, fB uT vT) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun uS _ => (Finset.mul_sum _ _ _).symm

theorem connectedCorr_quditProdState_eq_zero {n q : ℕ}
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    connectedCorr (quditProdState φ) A B = 0 := by
  rw [connectedCorr, expectVal_mul_quditProdState_of_disjoint hφ hST hA hB, sub_self]

/-- Canonical isometric transport of an `n`-qubit state on `Fin n → Bool` to an `n`-qudit
(`q = 2`) state on `QuditConfig n 2`. -/
@[expose] noncomputable def qubitToQuditState {n : ℕ} (ψ : Qubits n) :
    EuclideanSpace ℂ (QuditConfig n 2) :=
  WithLp.toLp 2 (ψ.ofLp ∘ (qubitConfigEquiv n).symm)

@[simp] theorem qubitToQuditState_apply {n : ℕ} (ψ : Qubits n) (x : QuditConfig n 2) :
    (qubitToQuditState ψ).ofLp x = ψ.ofLp ((qubitConfigEquiv n).symm x) :=
  rfl

theorem norm_qubitToQuditState {n : ℕ} (ψ : Qubits n) :
    ‖qubitToQuditState ψ‖ = ‖ψ‖ := by
  have hsq : ‖qubitToQuditState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (qubitConfigEquiv n).symm _ _ fun _ => rfl
  nlinarith [norm_nonneg (qubitToQuditState ψ), norm_nonneg ψ]

theorem expectVal_qubitToQuditOp {n : ℕ} (ψ : Qubits n)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal (qubitToQuditState ψ) (qubitToQuditOp A) = expectVal ψ A := by
  simp only [expectVal, dotProduct, mulVec, Pi.star_apply, qubitToQuditState_apply,
    qubitToQuditOp, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (qubitConfigEquiv n).symm _ _ fun x => ?_
  congr 1
  exact Fintype.sum_equiv (qubitConfigEquiv n).symm _ _ fun _ => rfl

theorem connectedCorr_qubitToQuditOp {n : ℕ} (ψ : Qubits n)
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    connectedCorr (qubitToQuditState ψ) (qubitToQuditOp A) (qubitToQuditOp B) =
      connectedCorr ψ A B := by
  have hmul : qubitToQuditOp (A * B) = qubitToQuditOp A * qubitToQuditOp B :=
    (Matrix.submatrix_mul_equiv A B (qubitConfigEquiv n).symm
      (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm).symm
  simp only [connectedCorr, ← hmul, expectVal_qubitToQuditOp]

theorem qubitToQuditState_prodStateBool {n : ℕ} (φ : Fin n → EuclideanSpace ℂ Bool) :
    qubitToQuditState (prodStateBool φ) =
      quditProdState (fun i => WithLp.toLp 2 ((φ i).ofLp ∘ finTwoEquiv)) := by
  ext x
  simp only [qubitToQuditState_apply, prodStateBool_apply, quditProdState_apply,
    Function.comp_apply]
  rfl

/-- **Product-state correlation factorization (qubits)**: on any normalized qubit product state,
disjoint-support observables have zero connected correlation. -/
theorem connectedCorr_prodStateBool_eq_zero {n : ℕ}
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn S A) (hB : QubitSupportedOn T B) :
    connectedCorr (prodStateBool φ) A B = 0 := by
  rw [← connectedCorr_qubitToQuditOp, qubitToQuditState_prodStateBool]
  refine connectedCorr_quditProdState_eq_zero (fun i => ?_) hST hA hB
  have hsq : ‖WithLp.toLp 2 ((φ i).ofLp ∘ finTwoEquiv)‖ ^ 2 = ‖φ i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv finTwoEquiv _ _ fun _ => rfl
  rw [hφ i, one_pow] at hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 ((φ i).ofLp ∘ finTwoEquiv))]

/-- Lipschitz stability of pure-state expectation values on unit vectors:
`|⟨ψ| A |ψ⟩ - ⟨φ| A |φ⟩| ≤ 2 ‖A‖ ‖ψ - φ‖`. -/
theorem norm_expectVal_sub_le [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (A : Matrix ι ι ℂ) :
    ‖expectVal ψ A - expectVal φ A‖ ≤ 2 * ‖A‖ * ‖ψ - φ‖ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have hT : ‖T‖ = ‖A‖ := Matrix.l2_opNorm_def A
  have hsplit : expectVal ψ A - expectVal φ A = ⟪ψ - φ, T ψ⟫_ℂ + ⟪φ, T (ψ - φ)⟫_ℂ := by
    rw [expectVal_eq_inner, expectVal_eq_inner, inner_sub_left, map_sub, inner_sub_right]; ring
  have h1 : ‖⟪ψ - φ, T ψ⟫_ℂ‖ ≤ ‖A‖ * ‖ψ - φ‖ :=
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm ψ) (norm_nonneg _)).trans_eq (by rw [hT, hψ]; ring)
  have h2 : ‖⟪φ, T (ψ - φ)⟫_ℂ‖ ≤ ‖A‖ * ‖ψ - φ‖ :=
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (T.le_opNorm (ψ - φ)) (norm_nonneg _)).trans_eq
        (by rw [hT, hφ, one_mul])
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- Lipschitz stability of connected two-point correlations on unit vectors:
`|C_ψ(A, B) - C_φ(A, B)| ≤ 6 ‖A‖ ‖B‖ ‖ψ - φ‖`. -/
theorem norm_connectedCorr_sub_le [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B - connectedCorr φ A B‖ ≤ 6 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
  have hsplit : connectedCorr ψ A B - connectedCorr φ A B =
      (expectVal ψ (A * B) - expectVal φ (A * B)) -
        ((expectVal ψ A - expectVal φ A) * expectVal ψ B +
          expectVal φ A * (expectVal ψ B - expectVal φ B)) := by
    simp only [connectedCorr]; ring
  have hAB : ‖expectVal ψ (A * B) - expectVal φ (A * B)‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ :=
    (norm_expectVal_sub_le hψ hφ (A * B)).trans (by
      have := Matrix.l2_opNorm_mul A B
      have h1 : 2 * ‖A * B‖ * ‖ψ - φ‖ ≤ 2 * (‖A‖ * ‖B‖) * ‖ψ - φ‖ := by gcongr
      linarith)
  have hA : ‖(expectVal ψ A - expectVal φ A) * expectVal ψ B‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
    rw [norm_mul]
    exact (mul_le_mul (norm_expectVal_sub_le hψ hφ A) (norm_expectVal_le hψ B)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hB : ‖expectVal φ A * (expectVal ψ B - expectVal φ B)‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖ψ - φ‖ := by
    rw [norm_mul]
    exact (mul_le_mul (norm_expectVal_le hφ A) (norm_expectVal_sub_le hψ hφ B)
      (norm_nonneg _) (norm_nonneg A)).trans_eq (by ring)
  rw [hsplit]
  exact (norm_sub_le _ _).trans <| (add_le_add le_rfl (norm_add_le _ _)).trans (by linarith)

/-- High fidelity `1 - ε ≤ |⟨ψ, φ⟩|²` implies proximity up to a global unit phase:
`∃ z, ‖z‖ = 1 ∧ ‖z • ψ - φ‖ ≤ √(2 ε)`. -/
theorem exists_unit_phase_norm_sub_le_of_fidelity
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hfid : 1 - ε ≤ ‖⟪ψ, φ⟫_ℂ‖ ^ 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ψ - φ‖ ≤ Real.sqrt (2 * ε) := by
  let a : ℂ := ⟪ψ, φ⟫_ℂ
  let z : ℂ := if a = 0 then 1 else a / (‖a‖ : ℂ)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]; split_ifs with ha
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
        div_self (norm_ne_zero_iff.mpr ha)]
  refine ⟨z, hz, ?_⟩
  have hre : (⟪z • ψ, φ⟫_ℂ).re = ‖a‖ := by
    rw [inner_smul_left]; dsimp only [z]; split_ifs with ha
    · simp only [map_one, one_mul]; change a.re = ‖a‖; rw [ha, Complex.zero_re, norm_zero]
    · have hconj : starRingEnd ℂ (a / (‖a‖ : ℂ)) * a = ((‖a‖ : ℝ) : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq]
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
      change (starRingEnd ℂ (a / (‖a‖ : ℂ)) * a).re = ‖a‖; rw [hconj, Complex.ofReal_re]
  have hnorm_sq : ‖z • ψ - φ‖ ^ 2 = 2 - 2 * ‖a‖ := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz, one_mul, hψ, hφ, RCLike.re_to_complex, hre]; ring
  have ha_le1 : ‖a‖ ≤ 1 := (norm_inner_le_norm ψ φ).trans_eq (by rw [hψ, hφ, mul_one])
  have hle : ‖z • ψ - φ‖ ^ 2 ≤ 2 * ε := by nlinarith [norm_nonneg a]
  have hsq : (Real.sqrt (2 * ε)) ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  nlinarith [norm_nonneg (z • ψ - φ), Real.sqrt_nonneg (2 * ε)]

/-- Fidelity stability of connected two-point correlations:
`1 - ε ≤ |⟨ψ, φ⟩|²` implies `|C_ψ(A, B) - C_φ(A, B)| ≤ 6 ‖A‖ ‖B‖ √(2 ε)`. -/
theorem norm_connectedCorr_sub_le_of_fidelity [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hfid : 1 - ε ≤ ‖⟪ψ, φ⟫_ℂ‖ ^ 2) (A B : Matrix ι ι ℂ) :
    ‖connectedCorr ψ A B - connectedCorr φ A B‖ ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by
  obtain ⟨z, hz, hdist⟩ := exists_unit_phase_norm_sub_le_of_fidelity hψ hφ hε hfid
  rw [← connectedCorr_smul_unit hz ψ A B]
  have hzψ : ‖z • ψ‖ = 1 := by rw [norm_smul, hz, hψ, mul_one]
  calc ‖connectedCorr (z • ψ) A B - connectedCorr φ A B‖
      ≤ 6 * ‖A‖ * ‖B‖ * ‖z • ψ - φ‖ := norm_connectedCorr_sub_le hzψ hφ A B
    _ ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by gcongr

end Correlations

/-! ### Discrete unconditional state-preparation depth lower bounds -/

section DiscreteDepthLB

variable {n : ℕ}

/-- Every unitary matrix on a nonempty finite index type has L2 operator norm `1`. -/
theorem l2OpNorm_eq_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ = 1 := by
  have h1 : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 : Matrix ι ι ℂ) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    ext v i
    change (1 *ᵥ v.ofLp) i = v.ofLp i
    rw [Matrix.one_mulVec]
  have : Nontrivial (EuclideanSpace ℂ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨ket i₀, 0, fun h => ?_⟩⟩
    have hnorm : ‖ket i₀‖ = 0 := by rw [h, norm_zero]
    rw [norm_ket] at hnorm
    norm_num at hnorm
  calc ‖U‖ = ‖U * 1‖ := by rw [Matrix.mul_one]
    _ = ‖(1 : Matrix ι ι ℂ)‖ := l2OpNorm_unitary_mul hU 1
    _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 : Matrix ι ι ℂ)‖ := Matrix.l2_opNorm_def 1
    _ = 1 := by rw [h1, ContinuousLinearMap.norm_id]

/-- Lifting an `n`-qubit observable to a distance-preserving extension does not increase its L2
operator norm. -/
theorem norm_liftToExt_le {N : ℕ} {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖liftToExt ext A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
  intro v
  let e := splitEquiv ext.emb
  let vSlice (r : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool) : Qubits n :=
    WithLp.toLp 2 fun b => v.ofLp (e.symm (b, r))
  have hv_sq : ‖v‖ ^ 2 = ∑ r, ‖vSlice r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,
      (Fintype.sum_equiv e.symm (fun p => ‖v.ofLp (e.symm p)‖ ^ 2) _ fun _ => rfl).symm,
      Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun r _ => (EuclideanSpace.norm_sq_eq (vSlice r)).symm
  have hact (b : Fin n → Bool) (r : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool) :
      (liftToExt ext A *ᵥ v.ofLp) (e.symm (b, r)) = (A *ᵥ (vSlice r).ofLp) b := by
    simp only [mulVec, dotProduct, liftToExt_apply]
    let y : Fin N → Bool := e.symm (b, r)
    calc ∑ x : Fin N → Bool,
            (if AgreeOff ext.emb y x then A (y ∘ ext.emb) (x ∘ ext.emb) else 0) * v.ofLp x
        = ∑ p : (Fin n → Bool) × ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool),
            (if r = p.snd then A b p.fst else 0) * v.ofLp (e.symm p) := by
          refine (Fintype.sum_equiv e.symm _ _ fun p => ?_).symm
          have hyc : y ∘ ext.emb = b := funext fun i => splitEquiv_symm_apply_wire ext.emb b r i
          have hpc : e.symm p ∘ ext.emb = p.fst :=
            funext fun i => splitEquiv_symm_apply_wire ext.emb p.fst p.snd i
          have hiff : AgreeOff ext.emb y (e.symm p) ↔ r = p.snd := by
            constructor
            · intro h; funext j
              rw [← splitEquiv_symm_apply_of_not ext.emb b r j.val j.property,
                ← splitEquiv_symm_apply_of_not ext.emb p.fst p.snd j.val j.property]
              exact h j.val fun i hi => j.property ⟨i, hi⟩
            · intro h j hj
              have hnot : ¬∃ i, ext.emb i = j := fun ⟨i, hi⟩ => hj i hi
              dsimp only [y, e]
              rw [splitEquiv_symm_apply_of_not ext.emb b r j hnot,
                splitEquiv_symm_apply_of_not ext.emb p.fst p.snd j hnot, h]
          rw [if_congr hiff rfl rfl, hyc, hpc]
      _ = ∑ r' : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool,
            ∑ b' : Fin n → Bool, (if r = r' then A b b' else 0) * v.ofLp (e.symm (b', r')) :=
          Fintype.sum_prod_type_right _
      _ = ∑ b' : Fin n → Bool, A b b' * (vSlice r).ofLp b' := by
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte, vSlice]
          · intro r' _ hr'
            exact Finset.sum_eq_zero fun b' _ => by rw [ite_eq_right hr'.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r) h
  have hnorm_v (r) : ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A (vSlice r)‖ ^ 2 =
      ∑ b : Fin n → Bool, ‖(A *ᵥ (vSlice r).ofLp) b‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have hAv_sq : ‖Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A) v‖ ^ 2 ≤
      (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hv_sq, Finset.mul_sum,
      (Fintype.sum_equiv e.symm (fun p => ‖(liftToExt ext A *ᵥ v.ofLp) (e.symm p)‖ ^ 2) _
        fun _ => rfl).symm, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun r _ => ?_
    have hsum : ∑ b : Fin n → Bool, ‖(liftToExt ext A *ᵥ v.ofLp) (e.symm (b, r))‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A (vSlice r)‖ ^ 2 := by
      rw [hnorm_v r]; exact Finset.sum_congr rfl fun b _ => by rw [hact b r]
    rw [hsum]
    have hAnorm : ‖Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A‖ = ‖A‖ :=
      (Matrix.l2_opNorm_def A).symm
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A) (vSlice r)
    rw [hAnorm] at hle
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) A (vSlice r)),
      norm_nonneg A, norm_nonneg (vSlice r)]
  have hAv_nn :=
    norm_nonneg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A) v)
  have hrhs_nn : 0 ≤ ‖A‖ * ‖v‖ := mul_nonneg (norm_nonneg A) (norm_nonneg v)
  change ‖Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (liftToExt ext A) v‖ ≤ ‖A‖ * ‖v‖
  nlinarith

/-- Tensor product of a system state `ψ_sys : Qubits n` and an ancilla state `ψ_anc` on the
complementary wires of a distance-preserving extension `ext`. -/
@[expose] noncomputable def tensorExt {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) : Qubits N :=
  WithLp.toLp 2 fun x =>
    ψ_sys.ofLp (x ∘ ext.emb) * ψ_anc.ofLp (fun j => x j.val)

theorem norm_tensorExt {N : ℕ} {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (ψ_sys : Qubits n)
    (ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)) :
    ‖tensorExt ext ψ_sys ψ_anc‖ = ‖ψ_sys‖ * ‖ψ_anc‖ := by
  let e := splitEquiv ext.emb
  have hsq : ‖tensorExt ext ψ_sys ψ_anc‖ ^ 2 = (‖ψ_sys‖ * ‖ψ_anc‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ x : Fin N → Bool, ‖ψ_sys.ofLp (x ∘ ext.emb) * ψ_anc.ofLp (fun j => x j.val)‖ ^ 2
        = ∑ p : (Fin n → Bool) × ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool),
            ‖ψ_sys.ofLp p.fst‖ ^ 2 * ‖ψ_anc.ofLp p.snd‖ ^ 2 := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          rw [norm_mul, mul_pow]
          rfl
      _ = (∑ b : Fin n → Bool, ‖ψ_sys.ofLp b‖ ^ 2) *
            ∑ r : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool, ‖ψ_anc.ofLp r‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
  have hmul_nn : 0 ≤ ‖ψ_sys‖ * ‖ψ_anc‖ := mul_nonneg (norm_nonneg ψ_sys) (norm_nonneg ψ_anc)
  nlinarith [norm_nonneg (tensorExt ext ψ_sys ψ_anc)]

theorem expectVal_tensorExt_liftToExt {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    expectVal (tensorExt ext ψ_sys ψ_anc) (liftToExt ext A) = expectVal ψ_sys A := by
  let e := splitEquiv ext.emb
  simp only [expectVal, dotProduct, mulVec, Pi.star_apply, tensorExt, liftToExt_apply]
  calc ∑ y : Fin N → Bool,
          star (ψ_sys.ofLp (y ∘ ext.emb) * ψ_anc.ofLp (fun j => y j.val)) *
            ∑ x : Fin N → Bool,
              (if AgreeOff ext.emb y x then A (y ∘ ext.emb) (x ∘ ext.emb) else 0) *
                (ψ_sys.ofLp (x ∘ ext.emb) * ψ_anc.ofLp (fun j => x j.val))
      = ∑ p : (Fin n → Bool) × ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool),
          star (ψ_sys.ofLp p.fst * ψ_anc.ofLp p.snd) *
            ∑ q' : (Fin n → Bool) × ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool),
              (if p.snd = q'.snd then A p.fst q'.fst else 0) *
                (ψ_sys.ofLp q'.fst * ψ_anc.ofLp q'.snd) := by
        refine Fintype.sum_equiv e _ _ fun y => ?_
        congr 1; refine Fintype.sum_equiv e _ _ fun x => ?_
        have hiff : AgreeOff ext.emb y x ↔ (e y).snd = (e x).snd :=
          ⟨fun h => funext fun j => h j.val fun i hi => j.property ⟨i, hi⟩,
           fun h j hj => congrFun h ⟨j, fun ⟨i, hi⟩ => hj i hi⟩⟩
        rw [if_congr hiff rfl rfl]; rfl
    _ = ∑ r : {j : Fin N // ¬∃ i, ext.emb i = j} → Bool,
          (star (ψ_anc.ofLp r) * ψ_anc.ofLp r) *
            ∑ b : Fin n → Bool,
              star (ψ_sys.ofLp b) * ∑ b' : Fin n → Bool, A b b' * ψ_sys.ofLp b' := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single r]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => by rw [star_mul']; ring
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun b' _ => by rw [ite_eq_right hr'.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
    _ = _ := by rw [← Finset.sum_mul, show ∑ r, star (ψ_anc.ofLp r) * ψ_anc.ofLp r = 1 from
        star_dotProduct_self_eq_one hanc, one_mul]

private theorem liftToExt_mul {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    liftToExt ext (A * B) = liftToExt ext A * liftToExt ext B := by
  ext y x
  simp only [liftToExt_apply, Matrix.mul_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  split_ifs with hyx
  · have hiff (z : Fin N → Bool) : AgreeOff ext.emb y z ↔ AgreeOff ext.emb z x :=
      ⟨fun h => h.symm.trans hyx, fun h => hyx.trans h.symm⟩
    simp only [hiff, ← ite_and, and_self]
    exact (sum_agreeOff_comp ext.emb x fun w => A (y ∘ ext.emb) w * B w (x ∘ ext.emb)).symm
  · symm
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) hyx
    · rfl
    · rfl

theorem connectedCorr_tensorExt_liftToExt {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) (ψ_sys : Qubits n)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1) (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    connectedCorr (tensorExt ext ψ_sys ψ_anc) (liftToExt ext A) (liftToExt ext B) =
      connectedCorr ψ_sys A B := by
  simp only [connectedCorr, ← liftToExt_mul, expectVal_tensorExt_liftToExt ext ψ_sys hanc]

/-- **Zero connected correlations outside the causal light cone (arbitrary product states)**:
a layered `r`-local circuit `C` of depth `T` acting on any normalized product state
`prodStateBool φ` produces zero connected correlation between observables separated by graph
distance `> 2 r T` ([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006]). -/
theorem connectedCorr_layeredLocalCircuit_eq_zero {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v) :
    connectedCorr (C.toCircuit.eval (prodStateBool φ)) A B = 0 := by
  rw [Circuit.eval, connectedCorr_unitary]
  obtain ⟨hdisj, hA', hB', -⟩ := layeredLocalCircuit_heisenberg_disjoint_of_two_mul_lt C hA hB hdist
  exact connectedCorr_prodStateBool_eq_zero hφ hdisj hA' hB'

/-- **Unconditional discrete depth lower bound from connected correlations (approximate fidelity)**:
preparing any unit state `ψ` up to fidelity `1 - ε` from an arbitrary product state via a layered
`r`-local circuit on `G` requires `L ≤ 2 r · C.depth` whenever `ψ` exhibits connected correlation
exceeding `6 ‖A‖ ‖B‖ √(2 ε)` between regions at distance at least `L`. -/
theorem layeredLocalCircuit_depth_lb_of_connectedCorr {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (prodStateBool φ), ψ⟫_ℂ‖ ^ 2)
    (hcorr : 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) < ‖connectedCorr ψ A B‖) :
    L ≤ 2 * r * C.depth := by
  by_contra hlt
  push Not at hlt
  have hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v := fun u hu v hv =>
    lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ((le_setEdist_iff G X Y L).mp hL u hu v hv)
  have hzero := connectedCorr_layeredLocalCircuit_eq_zero C hφ hA hB hdist
  have hnorm_prep : ‖C.toCircuit.eval (prodStateBool φ)‖ = 1 := by
    rw [Circuit.norm_eval, norm_prodStateBool_eq_one hφ]
  have hstab := norm_connectedCorr_sub_le_of_fidelity hnorm_prep hψ hε hfid A B
  rw [hzero, zero_sub, norm_neg] at hstab
  linarith

/-- Exact-preparation special case of `layeredLocalCircuit_depth_lb_of_connectedCorr`. -/
theorem layeredLocalCircuit_depth_lb_of_connectedCorr_exact {G : SimpleGraph (Fin n)} {r : ℕ}
    (C : LayeredLocalCircuit G r) {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    {ψ : Qubits n} (hprep : C.toCircuit.eval (prodStateBool φ) = ψ)
    (hcorr : connectedCorr ψ A B ≠ 0) :
    L ≤ 2 * r * C.depth := by
  by_contra hlt
  push Not at hlt
  have hdist : ∀ u ∈ X, ∀ v ∈ Y, ((2 * r * C.depth : ℕ) : ℕ∞) < G.edist u v := fun u hu v hv =>
    lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ((le_setEdist_iff G X Y L).mp hL u hu v hv)
  have hzero := connectedCorr_layeredLocalCircuit_eq_zero C hφ hA hB hdist
  rw [hprep] at hzero
  exact hcorr hzero

private theorem le_setEdist_map_ext {N : ℕ} {G : SimpleGraph (Fin n)}
    (ext : DistancePreservingExt G N) {X Y : Finset (Fin n)} {L : ℕ}
    (hL : (L : ℕ∞) ≤ setEdist G X Y) :
    (L : ℕ∞) ≤ setEdist ext.graph (X.map ext.emb) (Y.map ext.emb) := by
  rw [le_setEdist_iff]
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
  exact ((le_setEdist_iff G X Y L).mp hL u hu v hv).trans (ext.edist_le u v)

/-- **Unconditional discrete depth lower bound with arbitrary product ancillas**: on any
distance-preserving graph extension `ext : DistancePreservingExt G N`, preparing a unit state `ψ`
up to fidelity `1 - ε` from any `N`-qubit product state requires `L ≤ 2 r · C.depth` whenever `ψ`
exhibits connected correlation exceeding `6 ‖A‖ ‖B‖ √(2 ε)` between lifted observables `A` (on `X`)
and `B` (on `Y`) separated by distance at least `L` in `G`. -/
theorem layeredLocalCircuit_ext_depth_lb_of_connectedCorr {N : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ}
    (ext : DistancePreservingExt G N) (C : LayeredLocalCircuit ext.graph r)
    {φ : Fin N → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    {ψ : Qubits N} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (prodStateBool φ), ψ⟫_ℂ‖ ^ 2)
    (hcorr : 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) <
      ‖connectedCorr ψ (liftToExt ext A) (liftToExt ext B)‖) :
    L ≤ 2 * r * C.depth := by
  have hcorr_ext : 6 * ‖liftToExt ext A‖ * ‖liftToExt ext B‖ * Real.sqrt (2 * ε) <
      ‖connectedCorr ψ (liftToExt ext A) (liftToExt ext B)‖ := by
    have hle : 6 * ‖liftToExt ext A‖ * ‖liftToExt ext B‖ * Real.sqrt (2 * ε) ≤
        6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by
      have h1 := norm_liftToExt_le ext A; have h2 := norm_liftToExt_le ext B; gcongr
    linarith
  exact layeredLocalCircuit_depth_lb_of_connectedCorr C hφ (le_setEdist_map_ext ext hL)
    (liftToExt_qubitSupportedOn ext hA) (liftToExt_qubitSupportedOn ext hB) hψ hε hfid hcorr_ext

/-- Exact-preparation special case of `layeredLocalCircuit_ext_depth_lb_of_connectedCorr`. -/
theorem layeredLocalCircuit_ext_depth_lb_of_connectedCorr_exact {N : ℕ}
    {G : SimpleGraph (Fin n)} {r : ℕ}
    (ext : DistancePreservingExt G N) (C : LayeredLocalCircuit ext.graph r)
    {φ : Fin N → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {L : ℕ} (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    {ψ : Qubits N} (hprep : C.toCircuit.eval (prodStateBool φ) = ψ)
    (hcorr : connectedCorr ψ (liftToExt ext A) (liftToExt ext B) ≠ 0) :
    L ≤ 2 * r * C.depth :=
  layeredLocalCircuit_depth_lb_of_connectedCorr_exact C hφ (le_setEdist_map_ext ext hL)
    (liftToExt_qubitSupportedOn ext hA) (liftToExt_qubitSupportedOn ext hB) hprep hcorr

end DiscreteDepthLB

/-! ### Application 1: Infinite `n`-qubit 1D GHZ / cat state family -/

section GHZFamily

/-- The `n`-qubit GHZ / cat state `(|0^n⟩ + |1^n⟩) / √2`. -/
@[expose] noncomputable def ghzState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x =>
    if x = (fun _ => false) ∨ x = (fun _ => true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

@[simp] theorem ghzState_apply (n : ℕ) (x : Fin n → Bool) :
    (ghzState n).ofLp x =
      if x = (fun _ => false) ∨ x = (fun _ => true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

private theorem sum_ghz_pair {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → α)
    (hf : ∀ x, x ≠ (fun _ => false) → x ≠ (fun _ => true) → f x = 0) :
    ∑ x : Fin n → Bool, f x = f (fun _ => false) + f (fun _ => true) := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) :=
    fun h => Bool.false_ne_true (congrFun h ⟨0, hn⟩)
  rw [← Finset.sum_subset (Finset.subset_univ {(fun _ => false), (fun _ => true)}) fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hf x hx.1 hx.2,
    Finset.sum_pair hne]

theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  have hsq : ‖ghzState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_ghz_pair hn _ fun x h0 h1 => by
      rw [ghzState_apply, ite_eq_right (not_or.mpr ⟨h0, h1⟩), norm_zero, sq, mul_zero]]
    simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg (ghzState n)]

private theorem singleQubitOp_pauliZ_mulVec {n : ℕ} (i : Fin n) (v : (Fin n → Bool) → ℂ)
    (y : Fin n → Bool) :
    (singleQubitOp i pauliZ *ᵥ v) y = (if y i then -1 else 1) * v y := by
  simp only [mulVec, dotProduct, singleQubitOp_apply, pauliZ_apply]
  rw [Finset.sum_eq_single y]
  · simp only [implies_true, ↓reduceIte]
  · intro x _ hxy
    by_cases hout : ∀ j, j ≠ i → y j = x j
    · have hne : y i ≠ x i := fun h => hxy <| funext fun j =>
        if hji : j = i then hji ▸ h.symm else (hout j hji).symm
      rw [ite_eq_left hout, ite_eq_right hne, zero_mul]
    · rw [ite_eq_right hout, zero_mul]
  · intro h; exact absurd (Finset.mem_univ y) h

private theorem singleQubitOp_one {n : ℕ} (i : Fin n) :
    singleQubitOp i (1 : Matrix Bool Bool ℂ) = 1 := by
  rw [singleQubitOp, Matrix.submatrix_one_equiv finTwoEquiv, oneLocalOp_one,
    Matrix.submatrix_one_equiv (qubitConfigEquiv n)]

private theorem singleQubitOp_mul {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    singleQubitOp i (A * B) = singleQubitOp i A * singleQubitOp i B := by
  rw [singleQubitOp, singleQubitOp, singleQubitOp,
    Matrix.submatrix_mul_equiv (oneLocalOp i _) (oneLocalOp i _)
      (qubitConfigEquiv n) (qubitConfigEquiv n) (qubitConfigEquiv n),
    oneLocalOp_mul, Matrix.submatrix_mul_equiv A B finTwoEquiv finTwoEquiv finTwoEquiv]

private theorem singleQubitOp_conjTranspose {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    (singleQubitOp i A)ᴴ = singleQubitOp i Aᴴ := by
  rw [singleQubitOp, singleQubitOp, Matrix.conjTranspose_submatrix, oneLocalOp_conjTranspose,
    Matrix.conjTranspose_submatrix]

theorem norm_singleQubitOp_pauliZ {n : ℕ} (i : Fin n) : ‖singleQubitOp i pauliZ‖ = 1 := by
  refine l2OpNorm_eq_one_of_mem_unitaryGroup ?_
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, singleQubitOp_conjTranspose,
    pauliZ_isHermitian.eq, ← singleQubitOp_mul, pauliZ_mul_self, singleQubitOp_one]

private theorem expectVal_ghzState_singleQubitOp_pauliZ {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    expectVal (ghzState n) (singleQubitOp i pauliZ) = 0 := by
  simp only [expectVal, dotProduct, Pi.star_apply, singleQubitOp_pauliZ_mulVec]
  rw [sum_ghz_pair hn _ fun x h0 h1 => by
    rw [ghzState_apply, ite_eq_right (not_or.mpr ⟨h0, h1⟩), star_zero, zero_mul]]
  simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Bool.false_eq_true]; ring

private theorem expectVal_ghzState_mul_singleQubitOp_pauliZ {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    expectVal (ghzState n) (singleQubitOp i pauliZ * singleQubitOp j pauliZ) = 1 := by
  simp only [expectVal, dotProduct, Pi.star_apply, ← Matrix.mulVec_mulVec,
    singleQubitOp_pauliZ_mulVec]
  rw [sum_ghz_pair hn _ fun x h0 h1 => by
    rw [ghzState_apply, ite_eq_right (not_or.mpr ⟨h0, h1⟩), star_zero, zero_mul]]
  simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Bool.false_eq_true,
    Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linear_combination 2 * hsq

/-- The `n`-qubit GHZ state has unit connected `Z₀ Z_{n-1}` correlation between its endpoints. -/
theorem connectedCorr_ghzState_pauliZ {n : ℕ} (hn : 2 ≤ n) :
    connectedCorr (ghzState n)
      (singleQubitOp ⟨0, by omega⟩ pauliZ) (singleQubitOp ⟨n - 1, by omega⟩ pauliZ) = 1 := by
  have hn1 : 1 ≤ n := by omega
  rw [connectedCorr, expectVal_ghzState_mul_singleQubitOp_pauliZ hn1,
    expectVal_ghzState_singleQubitOp_pauliZ hn1, expectVal_ghzState_singleQubitOp_pauliZ hn1]
  ring

theorem setEdist_pathGraph_endpoints {n : ℕ} (hn : 2 ≤ n) :
    setEdist (SimpleGraph.pathGraph n) {⟨0, by omega⟩} {⟨n - 1, by omega⟩} =
      ((n - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · calc setEdist (SimpleGraph.pathGraph n) {⟨0, by omega⟩} {⟨n - 1, by omega⟩}
        ≤ (SimpleGraph.pathGraph n).edist ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
          setEdist_le_of_mem _ (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
      _ = (((n - 1 : ℕ) : ℕ∞)) := by
          rw [SimpleGraph.edist_pathGraph]
          simp only [Nat.sub_zero, Nat.zero_sub, add_zero]
  · rw [le_setEdist_iff]
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, SimpleGraph.edist_pathGraph]
    simp only [Nat.sub_zero, Nat.zero_sub, add_zero, le_rfl]

/-- **Unconditional linear depth lower bound for the infinite `n`-qubit 1D GHZ family
(approximate fidelity)**: preparing `ghzState n` (`n ≥ 2`) up to fidelity `1 - ε` with
`6 √(2 ε) < 1` on `SimpleGraph.pathGraph n` from any product state requires
`n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_depth_lower_bound_approx {n r : ℕ} (hn : 2 ≤ n)
    (C : LayeredLocalCircuit (SimpleGraph.pathGraph n) r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (prodStateBool φ), ghzState n⟫_ℂ‖ ^ 2) :
    n - 1 ≤ 2 * r * C.depth := by
  refine layeredLocalCircuit_depth_lb_of_connectedCorr C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
    (norm_ghzState (by omega)) hε hfid ?_
  rw [connectedCorr_ghzState_pauliZ hn, norm_one, norm_singleQubitOp_pauliZ,
    norm_singleQubitOp_pauliZ]
  linarith

/-- **Unconditional linear depth lower bound for the infinite `n`-qubit 1D GHZ family (exact)**:
any layered `r`-local circuit on `SimpleGraph.pathGraph n` (`n ≥ 2`) preparing `ghzState n` from
any product state satisfies `n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_depth_lower_bound {n r : ℕ} (hn : 2 ≤ n)
    (C : LayeredLocalCircuit (SimpleGraph.pathGraph n) r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hprep : C.toCircuit.eval (prodStateBool φ) = ghzState n) :
    n - 1 ≤ 2 * r * C.depth := by
  refine layeredLocalCircuit_depth_lb_of_connectedCorr_exact C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ) hprep ?_
  rw [connectedCorr_ghzState_pauliZ hn]
  exact one_ne_zero

/-- **Unconditional linear depth lower bound for 1D GHZ with arbitrary product ancillas
(approximate fidelity)**: on any distance-preserving extension `ext` of `SimpleGraph.pathGraph n`
(`n ≥ 2`), preparing `|GHZ_n⟩ ⊗ |ψ_anc⟩` up to fidelity `1 - ε` (`6 √(2 ε) < 1`) from any `N`-qubit
product state requires `n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_ext_depth_lower_bound_approx {n N r : ℕ} (hn : 2 ≤ n)
    (ext : DistancePreservingExt (SimpleGraph.pathGraph n) N)
    (C : LayeredLocalCircuit ext.graph r)
    {φ : Fin N → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    (hfid : 1 - ε ≤ ‖⟪C.toCircuit.eval (prodStateBool φ),
      tensorExt ext (ghzState n) ψ_anc⟫_ℂ‖ ^ 2) :
    n - 1 ≤ 2 * r * C.depth := by
  have hnorm : ‖tensorExt ext (ghzState n) ψ_anc‖ = 1 := by
    rw [norm_tensorExt, norm_ghzState (by omega), hanc, mul_one]
  refine layeredLocalCircuit_ext_depth_lb_of_connectedCorr ext C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ) hnorm hε hfid ?_
  rw [connectedCorr_tensorExt_liftToExt ext (ghzState n) hanc,
    connectedCorr_ghzState_pauliZ hn, norm_one, norm_singleQubitOp_pauliZ,
    norm_singleQubitOp_pauliZ]
  linarith

/-- **Unconditional linear depth lower bound for 1D GHZ with arbitrary product ancillas (exact)**:
preparing `|GHZ_n⟩ ⊗ |ψ_anc⟩` on any distance-preserving extension `ext` of
`SimpleGraph.pathGraph n` (`n ≥ 2`) from any `N`-qubit product state requires
`n - 1 ≤ 2 r · C.depth`. -/
theorem ghz_ext_depth_lower_bound {n N r : ℕ} (hn : 2 ≤ n)
    (ext : DistancePreservingExt (SimpleGraph.pathGraph n) N)
    (C : LayeredLocalCircuit ext.graph r)
    {φ : Fin N → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    {ψ_anc : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc : ‖ψ_anc‖ = 1)
    (hprep : C.toCircuit.eval (prodStateBool φ) = tensorExt ext (ghzState n) ψ_anc) :
    n - 1 ≤ 2 * r * C.depth := by
  refine layeredLocalCircuit_ext_depth_lb_of_connectedCorr_exact ext C hφ
    (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ) hprep ?_
  rw [connectedCorr_tensorExt_liftToExt ext (ghzState n) hanc,
    connectedCorr_ghzState_pauliZ hn]
  exact one_ne_zero

end GHZFamily

/-! ### Application 2: Distance-`d` QECC state-preparation depth lower bounds -/

section QECDepthLB

/-- Canonical inverse transport of an `n`-qudit (`q = 2`) state to `Qubits n`. -/
@[expose] noncomputable def quditToQubitState {n : ℕ} (ψ : EuclideanSpace ℂ (QuditConfig n 2)) :
    Qubits n :=
  WithLp.toLp 2 (ψ.ofLp ∘ qubitConfigEquiv n)

@[simp] theorem quditToQubitState_apply {n : ℕ} (ψ : EuclideanSpace ℂ (QuditConfig n 2))
    (x : Fin n → Bool) :
    (quditToQubitState ψ).ofLp x = ψ.ofLp (qubitConfigEquiv n x) :=
  rfl

@[simp] theorem qubitToQuditState_quditToQubitState {n : ℕ}
    (ψ : EuclideanSpace ℂ (QuditConfig n 2)) :
    qubitToQuditState (quditToQubitState ψ) = ψ := by
  ext x
  simp only [qubitToQuditState_apply, quditToQubitState_apply, Equiv.apply_symm_apply]

theorem inner_qubitToQuditState {n : ℕ} (ψ φ : Qubits n) :
    ⟪qubitToQuditState ψ, qubitToQuditState φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  exact Fintype.sum_equiv (qubitConfigEquiv n).symm _ _ fun _ => rfl

private theorem expectVal_proj_sandwich {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsCodeProjector P) {η : EuclideanSpace ℂ ι} (hη : P *ᵥ η.ofLp = η.ofLp)
    (M : Matrix ι ι ℂ) :
    expectVal η (P * M * P) = expectVal η M := by
  calc expectVal η (P * M * P)
      = star η.ofLp ⬝ᵥ (P *ᵥ (M *ᵥ (P *ᵥ η.ofLp))) := by
        simp only [expectVal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (star η.ofLp ᵥ* Pᴴ) ⬝ᵥ (M *ᵥ η.ofLp) := by rw [hη, dotProduct_mulVec, hP.conjTranspose_eq]
    _ = star (P *ᵥ η.ofLp) ⬝ᵥ (M *ᵥ η.ofLp) := by rw [← Matrix.star_mulVec]
    _ = expectVal η M := by rw [hη]; rfl

private theorem pureState_isCodeProjector {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : IsCodeProjector (pureState v) where
  isHermitian := by
    ext i j; simp only [conjTranspose_apply, pureState_apply, star_mul', star_star, mul_comm]
  idempotent := by
    ext i j; simp only [Matrix.mul_apply, pureState_apply]
    calc ∑ k, v.ofLp i * star (v.ofLp k) * (v.ofLp k * star (v.ofLp j))
        = v.ofLp i * (star v.ofLp ⬝ᵥ v.ofLp) * star (v.ofLp j) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = v.ofLp i * star (v.ofLp j) := by rw [star_dotProduct_self_eq_one hv, mul_one]

private theorem singleQubitOp_pureState_mulVec_prodStateBool {n : ℕ}
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1) (i : Fin n) :
    singleQubitOp i (pureState (φ i)) *ᵥ (prodStateBool φ).ofLp = (prodStateBool φ).ofLp := by
  ext y
  simp only [mulVec, dotProduct, singleQubitOp_apply, pureState_apply, prodStateBool_apply]
  let emb : Bool → Fin n → Bool := Function.update y i
  have hemb_inj : Function.Injective emb := fun _ _ h => by
    simpa only [emb, Function.update_self] using congrFun h i
  let T : Finset (Fin n → Bool) := Finset.univ.image emb
  have hzero : ∀ x ∈ Finset.univ, x ∉ T →
      (if ∀ j, j ≠ i → y j = x j then (φ i).ofLp (y i) * star ((φ i).ofLp (x i)) else 0) *
        ∏ j : Fin n, (φ j).ofLp (x j) = 0 := fun x _ hxT => by
    have hne : ¬ ∀ j, j ≠ i → y j = x j := fun hx => hxT <| Finset.mem_image.mpr
      ⟨x i, Finset.mem_univ _, funext fun j => by
        by_cases hji : j = i
        · subst hji; simp only [emb, Function.update_self]
        · simp only [emb, Function.update_of_ne hji, hx j hji]⟩
    rw [ite_eq_right hne, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ T) hzero,
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  calc ∑ b : Bool, (if ∀ j, j ≠ i → y j = emb b j then
          (φ i).ofLp (y i) * star ((φ i).ofLp (emb b i)) else 0) * ∏ j, (φ j).ofLp (emb b j)
      = ∑ b : Bool, (star ((φ i).ofLp b) * (φ i).ofLp b) * ∏ j, (φ j).ofLp (y j) :=
        Finset.sum_congr rfl fun b _ => by
          have hout : ∀ j, j ≠ i → y j = emb b j := fun j hj => by
            simp only [emb, Function.update_of_ne hj]
          rw [ite_eq_left hout, show emb b i = b by simp only [emb, Function.update_self],
            ← Finset.mul_prod_erase Finset.univ (fun j => (φ j).ofLp (emb b j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => (φ j).ofLp (y j)) (Finset.mem_univ i)]
          have herase : ∏ j ∈ Finset.univ.erase i, (φ j).ofLp (emb b j) =
              ∏ j ∈ Finset.univ.erase i, (φ j).ofLp (y j) := Finset.prod_congr rfl fun j hj => by
            have hne := Finset.ne_of_mem_erase hj
            rw [show emb b j = y j by simp only [emb, Function.update_of_ne hne]]
          rw [herase, show emb b i = b by simp only [emb, Function.update_self]]; ring
    _ = (star (φ i).ofLp ⬝ᵥ (φ i).ofLp) * ∏ j, (φ j).ofLp (y j) := (Finset.sum_mul _ _ _).symm
    _ = ∏ j, (φ j).ofLp (y j) := by rw [star_dotProduct_self_eq_one (hφ i), one_mul]

/-- Any `n`-qubit vector fixed by every single-site rank-1 projector `|φ_i⟩⟨φ_i|` is a scalar
multiple of `prodStateBool φ`. -/
private theorem eq_smul_prodStateBool_of_forall_pureState_mulVec {n : ℕ}
    (φ : Fin n → EuclideanSpace ℂ Bool) (w : Qubits n)
    (hw : ∀ i : Fin n, singleQubitOp i (pureState (φ i)) *ᵥ w.ofLp = w.ofLp) :
    w = (star (prodStateBool φ).ofLp ⬝ᵥ w.ofLp) • prodStateBool φ := by
  let projS : Finset (Fin n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun S y x => if ∀ j, j ∉ S → y j = x j then ∏ j ∈ S, pureState (φ j) (y j) (x j) else 0
  have hS : ∀ S : Finset (Fin n), projS S *ᵥ w.ofLp = w.ofLp := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : projS ∅ = 1 := by
        ext y x
        simp only [projS, Finset.notMem_empty, not_false_eq_true, forall_const,
          Finset.prod_empty, Matrix.one_apply]
        by_cases hyx : y = x
        · subst hyx; simp only [implies_true, ↓reduceIte]
        · have hne : ¬ ∀ j, y j = x j := fun h => hyx (funext h)
          rw [ite_eq_right hne, ite_eq_right hyx]
      rw [h1, Matrix.one_mulVec]
    | @insert i S hi ih =>
      have hmul : projS (insert i S) = singleQubitOp i (pureState (φ i)) * projS S := by
        ext y x
        rw [Matrix.mul_apply]
        simp only [singleQubitOp_apply]
        dsimp only [projS]
        by_cases hout : ∀ j, j ∉ insert i S → y j = x j
        · rw [ite_eq_left hout]
          let z₀ : Fin n → Bool := Function.update y i (x i)
          rw [Finset.sum_eq_single z₀]
          · have h1 : ∀ j, j ≠ i → y j = z₀ j := fun j hj => by
              simp only [z₀, Function.update_of_ne hj]
            have h2 : ∀ j, j ∉ S → z₀ j = x j := fun j hj => by
              by_cases hji : j = i
              · subst hji; simp only [z₀, Function.update_self]
              · simp only [z₀, Function.update_of_ne hji]
                exact hout j (by simp only [Finset.mem_insert, not_or]; exact ⟨hji, hj⟩)
            rw [ite_eq_left h1, ite_eq_left h2, Finset.prod_insert hi,
              show z₀ i = x i by simp only [z₀, Function.update_self]]
            congr 1
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            rw [show z₀ j = y j by simp only [z₀, Function.update_of_ne hji]]
          · intro z _ hne
            by_cases h1 : ∀ j, j ≠ i → y j = z j
            · have h2 : ¬ ∀ j, j ∉ S → z j = x j := by
                intro h2; apply hne; funext j
                by_cases hji : j = i
                · rw [hji]; simp only [z₀, Function.update_self]; exact h2 i hi
                · simp only [z₀, Function.update_of_ne hji]; exact (h1 j hji).symm
              rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
          · intro h; exact absurd (Finset.mem_univ z₀) h
        · rw [ite_eq_right hout]
          symm
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases h1 : ∀ j, j ≠ i → y j = z j
          · have h2 : ¬ ∀ j, j ∉ S → z j = x j := by
              intro h2; apply hout; intro j hj
              simp only [Finset.mem_insert, not_or] at hj
              exact (h1 j hj.1).trans (h2 j hj.2)
            rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
      rw [hmul, ← Matrix.mulVec_mulVec, ih, hw i]
  have huniv : projS Finset.univ = pureState (prodStateBool φ) := by
    ext y x
    simp only [projS, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true,
      ↓reduceIte, pureState_apply, prodStateBool_apply, star_prod, Finset.prod_mul_distrib]
  have hfix := hS Finset.univ
  rw [huniv] at hfix
  ext y
  have hy := congrFun hfix y
  simp only [mulVec, dotProduct, pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply] at hy ⊢
  rw [← hy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Unconditional ball-volume lower bound for preparing QECC states**: if a layered `r`-local
circuit `C` on `G` prepares any code state of a distance-`d` quantum error-correcting code `P`
with `2 ≤ codeDim P` from an arbitrary product state, then at least one site `i : Fin n` has its
`r · C.depth`-ball containing at least `d` vertices. -/
theorem code_state_prep_exists_ball_card_ge_distance {n r d : ℕ}
    {P : QuditOp n 2} (hP : IsCodeProjector P) (hd : HasDistance P d)
    {G : SimpleGraph (Fin n)} (C : LayeredLocalCircuit G r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hcode : P *ᵥ (qubitToQuditState (C.toCircuit.eval (prodStateBool φ))).ofLp =
      (qubitToQuditState (C.toCircuit.eval (prodStateBool φ))).ofLp) :
    ∃ i : Fin n, d ≤ (graphBall G {i} (r * C.depth)).card := by
  by_contra hlt
  push Not at hlt
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C.toCircuit.matrix
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp C.toCircuit.matrix.property
  have hU'U : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp C.toCircuit.matrix.property
  let ψ : Qubits n := C.toCircuit.eval (prodStateBool φ)
  have hψ_norm : ‖ψ‖ = 1 := by rw [Circuit.norm_eval, norm_prodStateBool_eq_one hφ]
  have hψ_dot : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := star_dotProduct_self_eq_one hψ_norm
  have hcode_fix : ∀ (i : Fin n) (χ : EuclideanSpace ℂ (QuditConfig n 2)),
      P *ᵥ χ.ofLp = χ.ofLp →
      singleQubitOp i (pureState (φ i)) *ᵥ (Uᴴ *ᵥ (quditToQubitState χ).ofLp) =
        Uᴴ *ᵥ (quditToQubitState χ).ofLp := by
    intro i χ hχ
    let Pi_i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := singleQubitOp i (pureState (φ i))
    let Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U * Pi_i * Uᴴ
    have hPi_proj : IsCodeProjector Pi_i :=
      ⟨by rw [IsHermitian, singleQubitOp_conjTranspose,
            (pureState_isCodeProjector (hφ i)).conjTranspose_eq],
       by rw [← singleQubitOp_mul, (pureState_isCodeProjector (hφ i)).idempotent]⟩
    have hQ_proj : IsCodeProjector Q :=
      ⟨by dsimp only [Q]; rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, hPi_proj.conjTranspose_eq, ← Matrix.mul_assoc],
       by calc (U * Pi_i * Uᴴ) * (U * Pi_i * Uᴴ) = U * Pi_i * ((Uᴴ * U) * (Pi_i * Uᴴ)) := by
                simp only [Matrix.mul_assoc]
            _ = U * (Pi_i * Pi_i) * Uᴴ := by rw [hU'U, Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = U * Pi_i * Uᴴ := by rw [hPi_proj.idempotent]⟩
    have hQ_supp : IsSupportedOn (graphBall G {i} (r * C.depth)) (qubitToQuditOp Q) :=
      layeredLocalCircuit_forward_supportedOn C
        (qubitSupportedOn_singleQubitOp i (pureState (φ i)))
    obtain ⟨c, hc⟩ := hd.2 (graphBall G {i} (r * C.depth)) (hlt i) (qubitToQuditOp Q) hQ_supp
    have hQψ : Q *ᵥ ψ.ofLp = ψ.ofLp := by
      change (U * Pi_i * Uᴴ) *ᵥ (U *ᵥ (prodStateBool φ).ofLp) = U *ᵥ (prodStateBool φ).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU'U, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, singleQubitOp_pureState_mulVec_prodStateBool hφ i]
    have hc1 : c = 1 := by
      have hev := congrArg (expectVal (qubitToQuditState ψ)) hc
      rw [expectVal_proj_sandwich hP hcode, expectVal_qubitToQuditOp, expectVal, hQψ, hψ_dot] at hev
      have hRHS : expectVal (qubitToQuditState ψ) (c • P) = c := by
        have hdot := star_dotProduct_self_eq_one (by rw [norm_qubitToQuditState, hψ_norm])
        simp only [expectVal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        change c * (star (qubitToQuditState ψ).ofLp ⬝ᵥ (P *ᵥ (qubitToQuditState ψ).ofLp)) = c
        rw [hcode, hdot, mul_one]
      rw [hRHS] at hev; exact hev.symm
    rw [hc1, one_smul] at hc
    have hzero_dot : expectVal (quditToQubitState χ) (1 - Q) = 0 := by
      have hsub : qubitToQuditOp (1 - Q) = 1 - qubitToQuditOp Q := by
        change (1 : Matrix _ _ ℂ).submatrix (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm -
            Q.submatrix (qubitConfigEquiv n).symm (qubitConfigEquiv n).symm = 1 - qubitToQuditOp Q
        rw [Matrix.submatrix_one_equiv (qubitConfigEquiv n).symm]
        rfl
      rw [← expectVal_qubitToQuditOp, qubitToQuditState_quditToQubitState, hsub,
        expectVal_sub, ← expectVal_proj_sandwich hP hχ (qubitToQuditOp Q), hc]
      have h1 : expectVal χ 1 = expectVal χ P := by simp only [expectVal, Matrix.one_mulVec, hχ]
      rw [h1, sub_self]
    have h1Q_zero : (1 - Q) *ᵥ (quditToQubitState χ).ofLp = 0 := by
      open scoped ComplexOrder in
      exact hQ_proj.one_sub.posSemidef.dotProduct_mulVec_zero_iff.mp hzero_dot
    have hQχ : Q *ᵥ (quditToQubitState χ).ofLp = (quditToQubitState χ).ofLp := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1Q_zero; exact h1Q_zero.symm
    calc Pi_i *ᵥ (Uᴴ *ᵥ (quditToQubitState χ).ofLp)
        = (Uᴴ * (U * Pi_i * Uᴴ)) *ᵥ (quditToQubitState χ).ofLp := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Uᴴ (U * Pi_i),
            ← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      _ = Uᴴ *ᵥ (Q *ᵥ (quditToQubitState χ).ofLp) := by rw [← Matrix.mulVec_mulVec]
      _ = Uᴴ *ᵥ (quditToQubitState χ).ofLp := by rw [hQχ]
  obtain ⟨v, horth, hv_code, -⟩ := hP.exists_orthonormalBasis
  have hK : 2 ≤ codeDim P := hd.1
  let i0 : Fin (codeDim P) := ⟨0, by omega⟩
  let i1 : Fin (codeDim P) := ⟨1, by omega⟩
  have hprop (k : Fin (codeDim P)) : ∃ c : ℂ, quditToQubitState (v k) = c • ψ := by
    let w : Qubits n := WithLp.toLp 2 (Uᴴ *ᵥ (quditToQubitState (v k)).ofLp)
    have hw := congrArg WithLp.ofLp <| eq_smul_prodStateBool_of_forall_pureState_mulVec φ w fun i =>
      hcode_fix i (v k) (hv_code k)
    set c : ℂ := star (prodStateBool φ).ofLp ⬝ᵥ w.ofLp
    refine ⟨c, ?_⟩
    have hUw : U *ᵥ w.ofLp = (quditToQubitState (v k)).ofLp := by
      change U *ᵥ (Uᴴ *ᵥ (quditToQubitState (v k)).ofLp) = _
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    ext y; rw [← congrFun hUw y, hw, WithLp.ofLp_smul, Matrix.mulVec_smul]; rfl
  obtain ⟨c0, hc0⟩ := hprop i0; obtain ⟨c1, hc1⟩ := hprop i1
  have hnorm_c : ∀ {k : Fin (codeDim P)} {c : ℂ}, quditToQubitState (v k) = c • ψ → ‖c‖ = 1 := by
    intro k c hc
    have h1 : ‖quditToQubitState (v k)‖ = 1 := by
      rw [← norm_qubitToQuditState, qubitToQuditState_quditToQubitState]; exact horth.1 k
    rwa [hc, norm_smul, hψ_norm, mul_one] at h1
  have hnorm0 := hnorm_c hc0; have hnorm1 := hnorm_c hc1
  have hinner0 : ⟪quditToQubitState (v i0), quditToQubitState (v i1)⟫_ℂ = 0 := by
    rw [← inner_qubitToQuditState, qubitToQuditState_quditToQubitState,
      qubitToQuditState_quditToQubitState]
    exact horth.2 (fun h => by have hv := congrArg Fin.val h; norm_num [i0, i1] at hv)
  rw [hc0, hc1, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm] at hinner0
  simp only [one_pow, map_one, mul_one] at hinner0
  rcases mul_eq_zero.mp hinner0 with h0 | h1
  · have h0' : c0 = 0 := by simpa only [map_eq_zero] using h0
    rw [h0', norm_zero] at hnorm0; norm_num at hnorm0
  · rw [h1, norm_zero] at hnorm1; norm_num at hnorm1

/-- **Bounded-degree logarithmic depth lower bound for distance-`d` QECC state preparation**:
on any graph of maximum degree at most `Δ`, preparing a code state of a distance-`d` QECC with
`2 ≤ codeDim P` from a product state requires `d ≤ (Δ + 1) ^ (r * C.depth)`. -/
theorem code_state_prep_degree_depth_lb {n r d Δ : ℕ}
    {P : QuditOp n 2} (hP : IsCodeProjector P) (hd : HasDistance P d)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (C : LayeredLocalCircuit G r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hcode : P *ᵥ (qubitToQuditState (C.toCircuit.eval (prodStateBool φ))).ofLp =
      (qubitToQuditState (C.toCircuit.eval (prodStateBool φ))).ofLp) :
    d ≤ (Δ + 1) ^ (r * C.depth) := by
  obtain ⟨i, hi⟩ := code_state_prep_exists_ball_card_ge_distance hP hd C hφ hcode
  have hball := card_graphBall_le G hΔ {i} (r * C.depth)
  rw [Finset.card_singleton, one_mul] at hball
  exact hi.trans hball

/-- A closed `R`-ball around a single vertex in `SimpleGraph.pathGraph n` has cardinality at most
`2 * R + 1`. -/
theorem card_graphBall_pathGraph_singleton_le (n : ℕ) (i : Fin n) (R : ℕ) :
    (graphBall (SimpleGraph.pathGraph n) {i} R).card ≤ 2 * R + 1 := by
  have hsub : (graphBall (SimpleGraph.pathGraph n) {i} R).image Fin.val ⊆
      Finset.Icc (i.val - R) (i.val + R) := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    rw [mem_graphBall_iff] at hv
    obtain ⟨u, hu, huv⟩ := hv
    rw [Finset.mem_singleton.mp hu, SimpleGraph.edist_pathGraph] at huv
    have hnat : (v.val - i.val) + (i.val - v.val) ≤ R := by exact_mod_cast huv
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc (graphBall (SimpleGraph.pathGraph n) {i} R).card
      = ((graphBall (SimpleGraph.pathGraph n) {i} R).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Icc (i.val - R) (i.val + R)).card := Finset.card_le_card hsub
    _ = i.val + R + 1 - (i.val - R) := Nat.card_Icc _ _
    _ ≤ 2 * R + 1 := by omega

/-- **Unconditional 1D linear depth lower bound for distance-`d` QECC state preparation**:
on `SimpleGraph.pathGraph n`, preparing any code state of a distance-`d` QECC with `2 ≤ codeDim P`
from an arbitrary product state requires `d - 1 ≤ 2 * r * C.depth`. -/
theorem code_state_prep_pathGraph_depth_lb {n r d : ℕ}
    {P : QuditOp n 2} (hP : IsCodeProjector P) (hd : HasDistance P d)
    (C : LayeredLocalCircuit (SimpleGraph.pathGraph n) r)
    {φ : Fin n → EuclideanSpace ℂ Bool} (hφ : ∀ i, ‖φ i‖ = 1)
    (hcode : P *ᵥ (qubitToQuditState (C.toCircuit.eval (prodStateBool φ))).ofLp =
      (qubitToQuditState (C.toCircuit.eval (prodStateBool φ))).ofLp) :
    d - 1 ≤ 2 * r * C.depth := by
  obtain ⟨i, hi⟩ := code_state_prep_exists_ball_card_ge_distance hP hd C hφ hcode
  have hball := card_graphBall_pathGraph_singleton_le n i (r * C.depth)
  have hle : d ≤ 2 * r * C.depth + 1 := by
    have h1 : d ≤ 2 * (r * C.depth) + 1 := hi.trans hball
    rwa [← Nat.mul_assoc] at h1
  omega

/-- **Bipartite QECC state-preparation depth lower bound with arbitrary product ancillas**:
if a distance-`d` code `P` has two unit code states `ψ₁, ψ₂` distinguished by a bipartite observable
`A * B` with `QubitSupportedOn X A`, `QubitSupportedOn Y B`, `X.card < d`, `Y.card < d`, and
`(L : ℕ∞) ≤ setEdist G X Y`, then preparing `|ψ₁⟩ ⊗ |ψ_anc₁⟩` and `|ψ₂⟩ ⊗ |ψ_anc₂⟩` from product
states on any distance-preserving ancilla extension `ext` requires
`L ≤ 2 * r * max C₁.depth C₂.depth`. -/
theorem code_state_bipartite_depth_lb {n N r d L : ℕ}
    {P : QuditOp n 2} (hP : IsCodeProjector P) (hd : HasDistance P d)
    {G : SimpleGraph (Fin n)} (ext : DistancePreservingExt G N)
    (C₁ C₂ : LayeredLocalCircuit ext.graph r)
    {φ₁ φ₂ : Fin N → EuclideanSpace ℂ Bool} (hφ₁ : ∀ i, ‖φ₁ i‖ = 1) (hφ₂ : ∀ i, ‖φ₂ i‖ = 1)
    {ψ₁ ψ₂ : Qubits n} (hψ₁_norm : ‖ψ₁‖ = 1) (hψ₂_norm : ‖ψ₂‖ = 1)
    (hψ₁_code : P *ᵥ (qubitToQuditState ψ₁).ofLp = (qubitToQuditState ψ₁).ofLp)
    (hψ₂_code : P *ᵥ (qubitToQuditState ψ₂).ofLp = (qubitToQuditState ψ₂).ofLp)
    {ψ_anc₁ ψ_anc₂ : EuclideanSpace ℂ ({j : Fin N // ¬∃ i, ext.emb i = j} → Bool)}
    (hanc₁ : ‖ψ_anc₁‖ = 1) (hanc₂ : ‖ψ_anc₂‖ = 1)
    (hprep₁ : C₁.toCircuit.eval (prodStateBool φ₁) = tensorExt ext ψ₁ ψ_anc₁)
    (hprep₂ : C₂.toCircuit.eval (prodStateBool φ₂) = tensorExt ext ψ₂ ψ_anc₂)
    {X Y : Finset (Fin n)} (hXd : X.card < d) (hYd : Y.card < d)
    (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : QubitSupportedOn X A) (hB : QubitSupportedOn Y B)
    (hdiff : expectVal ψ₁ (A * B) ≠ expectVal ψ₂ (A * B)) :
    L ≤ 2 * r * max C₁.depth C₂.depth := by
  have heq_of_lt : ∀ {S : Finset (Fin n)} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
      S.card < d → QubitSupportedOn S M → expectVal ψ₁ M = expectVal ψ₂ M := by
    intro S M hSd hM
    obtain ⟨c, hc⟩ := hd.2 S hSd (qubitToQuditOp M) hM
    have heval (ψ : Qubits n) (hψn : ‖ψ‖ = 1)
        (hψc : P *ᵥ (qubitToQuditState ψ).ofLp = (qubitToQuditState ψ).ofLp) :
        expectVal ψ M = c := by
      rw [← expectVal_qubitToQuditOp, ← expectVal_proj_sandwich hP hψc, hc]
      have hdot := star_dotProduct_self_eq_one (by rw [norm_qubitToQuditState, hψn])
      simp only [expectVal, Matrix.smul_mulVec, hψc, dotProduct_smul, smul_eq_mul, hdot, mul_one]
    rw [heval ψ₁ hψ₁_norm hψ₁_code, heval ψ₂ hψ₂_norm hψ₂_code]
  have hAeq := heq_of_lt hXd hA
  have hBeq := heq_of_lt hYd hB
  by_cases h1 : connectedCorr ψ₁ A B ≠ 0
  · have hle := layeredLocalCircuit_ext_depth_lb_of_connectedCorr_exact ext C₁ hφ₁ hL hA hB hprep₁
      (by rwa [connectedCorr_tensorExt_liftToExt ext ψ₁ hanc₁])
    exact hle.trans (Nat.mul_le_mul_left (2 * r) (le_max_left _ _))
  · push Not at h1
    have h2 : connectedCorr ψ₂ A B ≠ 0 := by
      intro h2
      rw [connectedCorr, sub_eq_zero] at h1 h2
      exact hdiff (by rw [h1, h2, hAeq, hBeq])
    have hle := layeredLocalCircuit_ext_depth_lb_of_connectedCorr_exact ext C₂ hφ₂ hL hA hB hprep₂
      (by rwa [connectedCorr_tensorExt_liftToExt ext ψ₂ hanc₂])
    exact hle.trans (Nat.mul_le_mul_left (2 * r) (le_max_right _ _))

end QECDepthLB

/-! ### Application 3: Continuous-time BHV (2006) Theorem 1 lower bounds -/

section ContinuousTimeBHV

/-- Every vertex of `SimpleGraph.pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  have hsub : ((SimpleGraph.pathGraph n).neighborFinset v).image Fin.val ⊆
      ({v.val + 1, v.val - 1} : Finset ℕ) := by
    intro k hk
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by omega)
  calc (SimpleGraph.pathGraph n).degree v
      = ((SimpleGraph.pathGraph n).neighborFinset v).card := rfl
    _ = (((SimpleGraph.pathGraph n).neighborFinset v).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ({v.val + 1, v.val - 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- **BHV (2006) exponential connected-correlation decay bound**
([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006], Theorem 1): evolving a normalized
product state under a local Hermitian Hamiltonian `H` on a graph of maximum degree at most `Δ` for
time `t` generates connected correlations between regions `X, Y` at distance `L ≥ 1` bounded by
`2 ‖A‖ ‖B‖ (|X| + |Y|) exp(v_BHV |t| - μ ⌊(L - 1) / 2⌋)`. -/
theorem bhv_connectedCorr_le {n q Δ r N_site : ℕ} {J : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    ‖connectedCorr (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (quditProdState φ).ofLp)) A B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) *
        Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (((L - 1) / 2 : ℕ) : ℝ)) := by
  let ℓ : ℕ := (L - 1) / 2
  let ω : EuclideanSpace ℂ (QuditConfig n q) := quditProdState φ
  have hω : ‖ω‖ = 1 := norm_quditProdState_eq_one hφ
  let A_t : QuditOp n q := heisenbergEvol H.hamiltonian t A
  let B_t : QuditOp n q := heisenbergEvol H.hamiltonian t B
  let H_X := H.restrict (graphBall G X ℓ)
  let H_Y := H.restrict (graphBall G Y ℓ)
  let A_loc : QuditOp n q := heisenbergEvol H_X.hamiltonian t A
  let B_loc : QuditOp n q := heisenbergEvol H_Y.hamiltonian t B
  have hconj : ∀ M : QuditOp n q,
      expectVal (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ ω.ofLp)) M =
        expectVal ω (heisenbergEvol H.hamiltonian t M) := fun M => by
    rw [expectVal_mulVec, unitaryEvol_conjTranspose H.hamiltonian_isHermitian t, heisenbergEvol]
  have hcorr_eq : connectedCorr (WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ ω.ofLp)) A B =
      connectedCorr ω A_t B_t := by
    simp only [connectedCorr, hconj, heisenbergEvol_mul, A_t, B_t]
  have hdisj : Disjoint (graphBall G X ℓ) (graphBall G Y ℓ) := by
    refine disjoint_graphBall_of_lt_setEdist G ?_
    have hlt : ℓ + ℓ < L := by dsimp only [ℓ]; omega
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hL
  have hAloc_supp : IsSupportedOn (graphBall G X ℓ) A_loc :=
    heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn _)
      (isSupportedOn_mono (subset_graphBall G X ℓ) hA) t
  have hBloc_supp : IsSupportedOn (graphBall G Y ℓ) B_loc :=
    heisenbergEvol_isSupportedOn (H.restrict_hamiltonian_isSupportedOn _)
      (isSupportedOn_mono (subset_graphBall G Y ℓ) hB) t
  have hloc_zero : connectedCorr ω A_loc B_loc = 0 :=
    connectedCorr_quditProdState_eq_zero hφ hdisj hAloc_supp hBloc_supp
  have hsplit : connectedCorr ω A_t B_t =
      connectedCorr ω (A_t - A_loc) B_t + connectedCorr ω A_loc (B_t - B_loc) := by
    have h0 := hloc_zero
    simp only [connectedCorr, Matrix.sub_mul, Matrix.mul_sub, expectVal_sub] at h0 ⊢
    linear_combination h0
  have hBt_norm : ‖B_t‖ = ‖B‖ := heisenbergEvol_norm H.hamiltonian_isHermitian t B
  have hAloc_norm : ‖A_loc‖ = ‖A‖ := heisenbergEvol_norm H_X.hamiltonian_isHermitian t A
  have htruncA := bhv_local_evolution_truncation hΔ H hA ℓ hμ t
  have htruncB := bhv_local_evolution_truncation hΔ H hB ℓ hμ t
  have hterm1 : ‖connectedCorr ω (A_t - A_loc) B_t‖ ≤ 2 * ‖A_t - A_loc‖ * ‖B‖ := by
    simpa only [hBt_norm] using norm_connectedCorr_le_two_mul hω (A_t - A_loc) B_t
  have hterm2 : ‖connectedCorr ω A_loc (B_t - B_loc)‖ ≤ 2 * ‖A‖ * ‖B_t - B_loc‖ := by
    simpa only [hAloc_norm] using norm_connectedCorr_le_two_mul hω A_loc (B_t - B_loc)
  rw [hcorr_eq, hsplit]
  calc ‖connectedCorr ω (A_t - A_loc) B_t + connectedCorr ω A_loc (B_t - B_loc)‖
      ≤ ‖connectedCorr ω (A_t - A_loc) B_t‖ + ‖connectedCorr ω A_loc (B_t - B_loc)‖ :=
        norm_add_le _ _
    _ ≤ 2 * ‖A_t - A_loc‖ * ‖B‖ + 2 * ‖A‖ * ‖B_t - B_loc‖ := add_le_add hterm1 hterm2
    _ ≤ 2 * (‖A‖ * (X.card : ℝ) * Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ))) * ‖B‖ +
        2 * ‖A‖ *
          (‖B‖ * (Y.card : ℝ) * Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ))) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htruncA (by norm_num))
            (norm_nonneg B))
          (mul_le_mul_of_nonneg_left htruncB (by positivity))
    _ = 2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) *
          Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (ℓ : ℝ)) := by ring

/-- **BHV (2006) Theorem 1 continuous-time state-preparation lower bound**
([Bravyi, Hastings, and Verstraete][BravyiHastingsVerstraete2006], Theorem 1): preparing a target
unit state `ψ_target` up to fidelity `1 - ε` from a product state under a local Hamiltonian `H`
requires evolution time `|t|` bounded below logarithmically in the support prefactor and linearly
in the correlation separation `L`. -/
theorem bhv_state_prep_time_lower_bound {n q Δ r N_site : ℕ} {J : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hv_pos : 0 < bhvVelocity Δ r J N_site μ)
    {ψ_target : EuclideanSpace ℂ (QuditConfig n q)} (hψ_norm : ‖ψ_target‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr_pos : 0 < ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))
    {t : ℝ}
    (hfid : 1 - ε ≤
      ‖⟪WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (quditProdState φ).ofLp), ψ_target⟫_ℂ‖ ^ 2) :
    (μ * (((L - 1) / 2 : ℕ) : ℝ) -
        Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
          (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)))) /
      bhvVelocity Δ r J N_site μ ≤ |t| := by
  have hcorr_ne : connectedCorr ψ_target A B ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcorr_pos
    have hnn : 0 ≤ 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) := by positivity
    linarith
  have hA_pos : 0 < ‖A‖ := by
    refine lt_of_le_of_ne (norm_nonneg A) (Ne.symm fun h0 => hcorr_ne ?_)
    rw [norm_eq_zero.mp h0]
    simp only [connectedCorr, expectVal, Matrix.zero_mulVec, dotProduct_zero,
      zero_mul, sub_self]
  have hB_pos : 0 < ‖B‖ := by
    refine lt_of_le_of_ne (norm_nonneg B) (Ne.symm fun h0 => hcorr_ne ?_)
    rw [norm_eq_zero.mp h0]
    simp only [connectedCorr, expectVal, Matrix.zero_mulVec, dotProduct_zero,
      mul_zero, sub_self]
  have hXY_pos : 0 < X.card + Y.card := by
    by_contra h0
    have hX : X = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hX] at hA
    obtain ⟨c, rfl⟩ := isSupportedOn_empty_exists_smul hA
    apply hcorr_ne
    have h1 : expectVal ψ_target (1 : QuditOp n q) = 1 := by
      simp only [expectVal, Matrix.one_mulVec]
      exact star_dotProduct_self_eq_one hψ_norm
    simp only [connectedCorr, expectVal, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    change c * expectVal ψ_target B - c * expectVal ψ_target 1 * expectVal ψ_target B = 0
    rw [h1, mul_one, sub_self]
  let ψ_t : EuclideanSpace ℂ (QuditConfig n q) :=
    WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (quditProdState φ).ofLp)
  have hψt_norm : ‖ψ_t‖ = 1 := by
    let U : unitaryGroup (QuditConfig n q) ℂ :=
      ⟨unitaryEvol H.hamiltonian t, unitaryEvol_mem_unitaryGroup H.hamiltonian_isHermitian t⟩
    have heq : ψ_t = unitaryEquiv U (quditProdState φ) := by ext x; rfl
    rw [heq, LinearIsometryEquiv.norm_map, norm_quditProdState_eq_one hφ]
  have hstab := norm_connectedCorr_sub_le_of_fidelity hψt_norm hψ_norm hε hfid A B
  have hlb : ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε) ≤
      ‖connectedCorr ψ_t A B‖ := by
    have htri : ‖connectedCorr ψ_target A B‖ - ‖connectedCorr ψ_t A B‖ ≤
        ‖connectedCorr ψ_t A B - connectedCorr ψ_target A B‖ := by
      rw [norm_sub_rev]
      exact (abs_le.mp (abs_norm_sub_norm_le _ _)).2
    linarith
  have hub := bhv_connectedCorr_le hΔ H hφ hA hB hL1 hL hμ t
  set c : ℝ := ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)
  set M : ℝ := 2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ))
  have hXY_real : (0 : ℝ) < (X.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast hXY_pos
  have hM_pos : 0 < M := by positivity
  have hcle : c ≤ M * Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (((L - 1) / 2 : ℕ) : ℝ)) :=
    hlb.trans hub
  have hdiv : c / M ≤ Real.exp (bhvVelocity Δ r J N_site μ * |t| - μ * (((L - 1) / 2 : ℕ) : ℝ)) :=
    (div_le_iff₀ hM_pos).mpr (by linarith)
  have hlog := Real.log_le_log (div_pos hcorr_pos hM_pos) hdiv
  rw [Real.log_exp] at hlog
  have hlog_inv : Real.log (c / M) = -Real.log (M / c) := by
    rw [Real.log_div (ne_of_gt hcorr_pos) (ne_of_gt hM_pos),
      Real.log_div (ne_of_gt hM_pos) (ne_of_gt hcorr_pos)]
    ring
  rw [hlog_inv] at hlog
  rw [div_le_iff₀ hv_pos]
  linarith

/-- Explicit linear-in-`L` continuous-time state-preparation lower bound from
`bhv_state_prep_time_lower_bound` once the separation `L` exceeds the logarithmic threshold. -/
theorem bhv_state_prep_time_linear_lb {n q Δ r N_site : ℕ} {J : ℝ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (H : LocalInteraction G q r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin q)} (hφ : ∀ i, ‖φ i‖ = 1)
    {X Y : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : (L : ℕ∞) ≤ setEdist G X Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hv_pos : 0 < bhvVelocity Δ r J N_site μ)
    {ψ_target : EuclideanSpace ℂ (QuditConfig n q)} (hψ_norm : ‖ψ_target‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr_pos : 0 < ‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))
    (hthresh : Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
        (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))) ≤
      (μ / 2) * (((L - 1) / 2 : ℕ) : ℝ))
    {t : ℝ}
    (hfid : 1 - ε ≤
      ‖⟪WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (quditProdState φ).ofLp), ψ_target⟫_ℂ‖ ^ 2) :
    (μ / (2 * bhvVelocity Δ r J N_site μ)) * (((L - 1) / 2 : ℕ) : ℝ) ≤ |t| := by
  have hbase := bhv_state_prep_time_lower_bound hΔ H hφ hA hB
    hL1 hL hμ hv_pos hψ_norm hε hcorr_pos hfid
  have h1 : (μ / (2 * bhvVelocity Δ r J N_site μ)) * (((L - 1) / 2 : ℕ) : ℝ) ≤
      (μ * (((L - 1) / 2 : ℕ) : ℝ) -
        Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
          (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε)))) /
      bhvVelocity Δ r J N_site μ := by
    have hnum : (μ / 2) * (((L - 1) / 2 : ℕ) : ℝ) ≤
        μ * (((L - 1) / 2 : ℕ) : ℝ) -
          Real.log (2 * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) /
            (‖connectedCorr ψ_target A B‖ - 6 * ‖A‖ * ‖B‖ * Real.sqrt (2 * ε))) := by linarith
    calc (μ / (2 * bhvVelocity Δ r J N_site μ)) * (((L - 1) / 2 : ℕ) : ℝ)
        = ((μ / 2) * (((L - 1) / 2 : ℕ) : ℝ)) / bhvVelocity Δ r J N_site μ := by
          field_simp [ne_of_gt hv_pos]
      _ ≤ _ := div_le_div_of_nonneg_right hnum (le_of_lt hv_pos)
  exact h1.trans hbase

/-- **BHV continuous-time state-preparation lower bound for the `n`-qubit 1D GHZ state**:
evolving any `n`-qubit product state under a local Hermitian Hamiltonian on
`SimpleGraph.pathGraph n` (`n ≥ 2`) to fidelity `1 - ε` (`6 √(2 ε) < 1`) with `ghzState n`
requires `(μ * ⌊(n - 2) / 2⌋ - log(4 / (1 - 6 √(2 ε)))) / v_BHV(2, r, J, N_site, μ) ≤ |t|`. -/
theorem bhv_ghz_time_lower_bound {n r N_site : ℕ} {J : ℝ} (hn : 2 ≤ n)
    (H : LocalInteraction (SimpleGraph.pathGraph n) 2 r J N_site)
    {φ : Fin n → EuclideanSpace ℂ (Fin 2)} (hφ : ∀ i, ‖φ i‖ = 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hv_pos : 0 < bhvVelocity 2 r J N_site μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_lt : 6 * Real.sqrt (2 * ε) < 1)
    {t : ℝ}
    (hfid : 1 - ε ≤
      ‖⟪WithLp.toLp 2 (unitaryEvol H.hamiltonian t *ᵥ (quditProdState φ).ofLp),
        qubitToQuditState (ghzState n)⟫_ℂ‖ ^ 2) :
    (μ * (((n - 2) / 2 : ℕ) : ℝ) - Real.log (4 / (1 - 6 * Real.sqrt (2 * ε)))) /
      bhvVelocity 2 r J N_site μ ≤ |t| := by
  classical
  let A : QuditOp n 2 := qubitToQuditOp (singleQubitOp ⟨0, by omega⟩ pauliZ)
  let B : QuditOp n 2 := qubitToQuditOp (singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
  have hZ_norm (i : Fin n) : ‖qubitToQuditOp (singleQubitOp i pauliZ)‖ = 1 := by
    refine l2OpNorm_eq_one_of_mem_unitaryGroup ?_
    rw [qubitToQuditOp, Matrix.submatrix_equiv_mem_unitary, mem_unitaryGroup_iff',
      star_eq_conjTranspose, singleQubitOp_conjTranspose, pauliZ_isHermitian.eq,
      ← singleQubitOp_mul, pauliZ_mul_self, singleQubitOp_one]
  have hA_norm : ‖A‖ = 1 := hZ_norm ⟨0, by omega⟩
  have hB_norm : ‖B‖ = 1 := hZ_norm ⟨n - 1, by omega⟩
  have hcorr : connectedCorr (qubitToQuditState (ghzState n)) A B = 1 := by
    rw [connectedCorr_qubitToQuditOp, connectedCorr_ghzState_pauliZ hn]
  have hbase := bhv_state_prep_time_lower_bound
    (degree_pathGraph_le_two n) H hφ
    (qubitSupportedOn_singleQubitOp ⟨0, by omega⟩ pauliZ)
    (qubitSupportedOn_singleQubitOp ⟨n - 1, by omega⟩ pauliZ)
    (by omega : 1 ≤ n - 1) (le_of_eq (setEdist_pathGraph_endpoints hn).symm)
    hμ hv_pos (by rw [norm_qubitToQuditState, norm_ghzState (by omega)])
    hε (by rw [hcorr, norm_one, hA_norm, hB_norm]; linarith) hfid
  rw [hcorr, norm_one, hA_norm, hB_norm, Finset.card_singleton, Finset.card_singleton] at hbase
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hnum : 2 * (1 : ℝ) * 1 * ((1 : ℕ) + (1 : ℕ) : ℝ) = 4 := by norm_num
  have hden : 1 - 6 * (1 : ℝ) * 1 * Real.sqrt (2 * ε) = 1 - 6 * Real.sqrt (2 * ε) := by ring
  simpa only [hsub, hnum, hden] using hbase

end ContinuousTimeBHV

end Cslib.Quantum
