/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.PhaseWalsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled-Hadamard phase-interference amplification for marked sets

Consider a `|K|`-qubit data register paired with a single-qubit oracle flag register, with basis
`(K → Bool) × Bool`. Given a marked set `M : Finset (K → Bool)` and a unit-modulus phase `c : ℂ`
(`‖c‖ = 1`), the **controlled-Hadamard phase-interference circuit** prepares the unit state
`Cslib.Quantum.phaseInterferenceState c hc M` from `|0, false⟩` in four single-query isometric
steps ([Nielsen and Chuang, Section 4.2 and Chapter 6][NielsenChuang2010];
[de Wolf, Chapter 2][deWolf2019]):

1. apply the register Walsh–Hadamard transform `H^{⊗ K} ⊗ I` (`Cslib.Quantum.hadamardTransform`);
2. apply the diagonal phase layer `D_c^{⊗ K} ⊗ I` (`Cslib.Quantum.phaseLayerOn`);
3. apply the reversible complement-marking oracle `Cslib.Quantum.markComplementOracle M`, flipping
   the flag qubit precisely on unmarked strings `x ∉ M`;
4. apply the controlled Walsh–Hadamard transform `Cslib.Quantum.ctrlHadamardOnTrue`, acting as
   `H^{⊗ K}` on the `true` branch and as the identity on the `false` branch.

On the `false` branch each marked string `z ∈ M` retains amplitude `2^{-|K|/2} c^{w(z)}`
(`Cslib.Quantum.phaseInterferenceState_apply_false`), while on the `true` branch the unmarked
strings interfere with amplitude `2^{-|K|} * filteredPhaseWalshSum c M z`
(`Cslib.Quantum.phaseInterferenceState_apply_true`). Tracing out the flag qubit, every marked
string `y ∈ M` is measured with probability `(2^{|K|} + ‖filteredPhaseWalshSum c M y‖²) / 4^{|K|}`
(`Cslib.Quantum.phaseInterferenceProb_of_mem`) and every unmarked string `y ∉ M` with probability
`‖filteredPhaseWalshSum c M y‖² / 4^{|K|}` (`Cslib.Quantum.phaseInterferenceProb_of_notMem`).

For the Clifford phase gate `S = diag(1, i)` (`c = Complex.I`), combining the flat Walsh–Hadamard
modulus `√(2^{|K|})` (`Cslib.Quantum.norm_phaseWalshSum_I`) with the `|M|`-perturbation bound
(`Cslib.Quantum.norm_filteredPhaseWalshSum_sub_le`) shows that whenever `|M| ≤ √(2^{|K|})`, every
marked `y ∈ M` is observed with probability at least `(2^{|K|} + (√(2^{|K|}) - |M|)²) / 4^{|K|}`
(`Cslib.Quantum.phaseInterferenceProb_I_lower_bound`), strictly beating uniform sampling `2^{-|K|}`
whenever `|M| < √(2^{|K|})` (`Cslib.Quantum.phaseInterferenceProb_I_gt_uniform`) and achieving
asymptotic probability doubling `2^{|K|} * P(y) ≥ 2 - 2 |M| / √(2^{|K|})`
(`Cslib.Quantum.two_pow_mul_phaseInterferenceProb_I_ge`). For a bitwise-complement pair
`M = {y, flipBits y}`, `Cslib.Quantum.phaseWalshSum_I_even` and
`Cslib.Quantum.phaseWalshSum_I_odd` yield exact closed-form `true`-branch amplitudes
(`Cslib.Quantum.filteredPhaseWalshSum_complementPair_even`,
`Cslib.Quantum.filteredPhaseWalshSum_complementPair_odd`) and explicit probability lower bounds for
all `|K| ≥ 2` (`Cslib.Quantum.phaseInterferenceProb_complementPair_lower_bound`).

## Main definitions

* `Cslib.Quantum.markComplementOracle`: reversible oracle flipping the flag qubit off `M`.
* `Cslib.Quantum.ctrlHadamardOnTrue`: controlled Walsh–Hadamard transform on `flag = true`.
* `Cslib.Quantum.filteredPhaseWalshSum`: unnormalized `true`-branch Walsh–Hadamard sum over `Mᶜ`.
* `Cslib.Quantum.phaseInterferenceState`, `Cslib.Quantum.phaseInterferenceProb`: final unit state
  and marginal data-register measurement probability of the single-query interference circuit.
* `Cslib.Quantum.flipBits`: bitwise negation `fun i => !x i` on `K → Bool`.

## Main results

* `Cslib.Quantum.norm_phaseInterferenceState`,
  `Cslib.Quantum.phaseInterferenceState_apply_false`,
  `Cslib.Quantum.phaseInterferenceState_apply_true`: unit norm and exact branch amplitudes.
* `Cslib.Quantum.phaseInterferenceProb_of_mem`, `Cslib.Quantum.phaseInterferenceProb_of_notMem`:
  exact marginal probabilities on marked and unmarked outcomes.
* `Cslib.Quantum.phaseInterferenceProb_I_lower_bound`,
  `Cslib.Quantum.phaseInterferenceProb_I_gt_uniform`,
  `Cslib.Quantum.two_pow_mul_phaseInterferenceProb_I_ge`: single-query amplification and asymptotic
  probability doubling for `|M| < √(2^{|K|})`.
* `Cslib.Quantum.complementPairSum_I_eq`,
  `Cslib.Quantum.filteredPhaseWalshSum_complementPair_even`,
  `Cslib.Quantum.filteredPhaseWalshSum_complementPair_odd`,
  `Cslib.Quantum.phaseInterferenceProb_complementPair_lower_bound`: exact closed-form amplitudes
  and probability bound for complement-symmetric marked pairs `{y, flipBits y}`.

## References

* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting
  Codes*][MacWilliamsSloane1977]
* [M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information: 10th Anniversary
  Edition*][NielsenChuang2010]
-/

public section

namespace Cslib.Quantum

open Finset BitString

/-! ### Isometric building blocks on `(K → Bool) × Bool` -/

section Circuit

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The reversible oracle `|x, b⟩ ↦ |x, b ^^ decide (x ∉ M)⟩` flipping the flag qubit precisely on
unmarked strings `x ∉ M`. -/
noncomputable def markComplementOracle (M : Finset (K → Bool)) :
    EuclideanSpace ℂ ((K → Bool) × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ ((K → Bool) × Bool) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.1, p.2 ^^ decide (p.1 ∉ M))
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    let swap : ((K → Bool) × Bool) ≃ ((K → Bool) × Bool) :=
      { toFun := fun p => (p.1, p.2 ^^ decide (p.1 ∉ M))
        invFun := fun p => (p.1, p.2 ^^ decide (p.1 ∉ M))
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
    exact Fintype.sum_equiv swap (fun p => ‖ψ.ofLp (swap p)‖ ^ 2) (fun p => ‖ψ.ofLp p‖ ^ 2)
      fun _ => rfl

@[simp] theorem markComplementOracle_apply (M : Finset (K → Bool))
    (ψ : EuclideanSpace ℂ ((K → Bool) × Bool)) (x : K → Bool) (b : Bool) :
    (markComplementOracle M ψ).ofLp (x, b) = ψ.ofLp (x, b ^^ decide (x ∉ M)) := by
  rfl

/-- The controlled Walsh–Hadamard transform on `(K → Bool) × Bool`: applies `H^{⊗ K}` to the data
register when the flag qubit is `true` and acts as the identity when the flag qubit is `false`. -/
noncomputable def ctrlHadamardOnTrue :
    EuclideanSpace ℂ ((K → Bool) × Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ ((K → Bool) × Bool) where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.2 then (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) ψ).ofLp p else ψ.ofLp p
  map_add' _ _ := by ext ⟨_, b⟩; cases b <;> simp [map_add]
  map_smul' _ _ := by ext ⟨_, b⟩; cases b <;> simp [map_smul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    congr 1
    let φ : EuclideanSpace ℂ (K → Bool) := WithLp.toLp 2 fun x => ψ.ofLp (x, true)
    have hnorm := congrArg (· ^ 2)
      ((hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm).norm_map φ)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
    have hslice (x : K → Bool) :
        (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) ψ).ofLp (x, true) =
          (hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm φ).ofLp x := by
      simp only [hadamardTransform_apply, Equiv.refl_apply, Equiv.refl_symm,
        Equiv.prodUnique_symm_apply, Equiv.symm_symm, Equiv.prodUnique_apply, φ]
    simpa only [hslice] using hnorm

@[simp] theorem ctrlHadamardOnTrue_apply_false (ψ : EuclideanSpace ℂ ((K → Bool) × Bool))
    (z : K → Bool) :
    (ctrlHadamardOnTrue ψ).ofLp (z, false) = ψ.ofLp (z, false) := by
  rfl

@[simp] theorem ctrlHadamardOnTrue_apply_true (ψ : EuclideanSpace ℂ ((K → Bool) × Bool))
    (z : K → Bool) :
    (ctrlHadamardOnTrue ψ).ofLp (z, true) =
      (hadamardTransform (Equiv.refl ((K → Bool) × Bool)) ψ).ofLp (z, true) := by
  rfl

/-! ### Phase-interference state and exact branch amplitudes -/

/-- The unnormalized `true`-branch interference amplitude
`∑ x ∈ Mᶜ, c ^ hammingNorm x * (-1)^{z ⬝ᵥ x}`. -/
@[expose] noncomputable def filteredPhaseWalshSum (c : ℂ) (M : Finset (K → Bool))
    (z : K → Bool) : ℂ :=
  ∑ x ∈ Mᶜ, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ)

/-- The final unit state of the single-query controlled-Hadamard phase-interference circuit started
in `|0, false⟩`, reusing `Cslib.Quantum.phaseLayerOn` and `Cslib.Quantum.hadamardTransform`. -/
@[expose] noncomputable def phaseInterferenceState (c : ℂ) (hc : ‖c‖ = 1)
    (M : Finset (K → Bool)) : EuclideanSpace ℂ ((K → Bool) × Bool) :=
  let e := Equiv.refl ((K → Bool) × Bool)
  ctrlHadamardOnTrue (markComplementOracle M
    (phaseLayerOn e c hc (hadamardTransform e (ket ((0 : K → Bool), false)))))

/-- The phase-interference circuit output is a unit vector. -/
@[simp] theorem norm_phaseInterferenceState {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool)) :
    ‖phaseInterferenceState c hc M‖ = 1 := by
  simp only [phaseInterferenceState, LinearIsometry.norm_map, norm_ket]

/-- **Exact `false`-branch amplitudes**: marked strings `z ∈ M` carry amplitude
`2^{-|K|/2} * c ^ hammingNorm z`, and unmarked strings carry amplitude `0`. -/
theorem phaseInterferenceState_apply_false {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (z : K → Bool) :
    (phaseInterferenceState c hc M).ofLp (z, false) =
      if z ∈ M then (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) * c ^ hammingNorm z else 0 := by
  simp only [phaseInterferenceState, ctrlHadamardOnTrue_apply_false, markComplementOracle_apply,
    phaseLayerOn_apply, hadamardTransform_ket, Equiv.refl_apply, Bool.false_xor]
  by_cases hz : z ∈ M
  · simp only [hz, not_true_eq_false, decide_false, ↓reduceIte, zero_dotProduct,
      Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one]
    ring
  · simp [hz]

/-- **Exact `true`-branch amplitudes**: every string `z` carries amplitude
`2^{-|K|} * filteredPhaseWalshSum c M z`. -/
theorem phaseInterferenceState_apply_true {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (z : K → Bool) :
    (phaseInterferenceState c hc M).ofLp (z, true) =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ * filteredPhaseWalshSum c M z := by
  have h2 : (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ Fintype.card K)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  rw [phaseInterferenceState, ctrlHadamardOnTrue_apply_true, hadamardTransform_apply]
  simp only [Equiv.refl_apply, Equiv.refl_symm, markComplementOracle_apply,
    phaseLayerOn_apply, hadamardTransform_ket, Bool.true_xor]
  have hfilter : (univ.filter fun x : K → Bool => x ∉ M) = Mᶜ := by ext x; simp
  rw [filteredPhaseWalshSum, ← hfilter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ M
  · simp [hx]
  · simp only [hx, not_false_eq_true, decide_true, Bool.not_true, ↓reduceIte, zero_dotProduct,
      Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one]
    rw [dotProduct_comm x z, ← h2]
    ring

/-- Decomposition of `filteredPhaseWalshSum` as the full `phaseWalshSum` minus the marked terms. -/
theorem filteredPhaseWalshSum_eq_sub (c : ℂ) (M : Finset (K → Bool)) (z : K → Bool) :
    filteredPhaseWalshSum c M z =
      phaseWalshSum c z - ∑ x ∈ M, c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ) := by
  have h := Finset.sum_add_sum_compl M
    (fun x : K → Bool => c ^ hammingNorm x * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ))
  exact eq_sub_of_add_eq' h

/-- **Perturbation bound**: for any unit-modulus phase `c`, removing `M` perturbs `phaseWalshSum`
by at most `|M|`. -/
theorem norm_filteredPhaseWalshSum_sub_le {c : ℂ} (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (z : K → Bool) :
    ‖filteredPhaseWalshSum c M z - phaseWalshSum c z‖ ≤ M.card := by
  rw [filteredPhaseWalshSum_eq_sub, sub_sub_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  trans ∑ _x ∈ M, (1 : ℝ)
  · exact Finset.sum_congr rfl fun x _ => by
      rw [norm_mul, norm_pow, hc, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_signVal]
  · simp

/-! ### Marginal measurement probabilities and amplification bounds -/

/-- Marginal probability of observing `y : K → Bool` after tracing out the flag qubit. -/
@[expose] noncomputable def phaseInterferenceProb (c : ℂ) (hc : ‖c‖ = 1) (M : Finset (K → Bool))
    (y : K → Bool) : ℝ :=
  measureProb (phaseInterferenceState c hc M) {(y, false), (y, true)}

/-- **Exact marginal probability of a marked string `y ∈ M`**:
`P(y) = (2^{|K|} + ‖filteredPhaseWalshSum c M y‖²) / 4^{|K|}`. -/
theorem phaseInterferenceProb_of_mem {c : ℂ} (hc : ‖c‖ = 1) {M : Finset (K → Bool)}
    {y : K → Bool} (hy : y ∈ M) :
    phaseInterferenceProb c hc M y =
      ((2 : ℝ) ^ Fintype.card K + ‖filteredPhaseWalshSum c M y‖ ^ 2) /
        (4 : ℝ) ^ Fintype.card K := by
  rw [phaseInterferenceProb, measureProb, Finset.sum_pair (by simp : (y, false) ≠ (y, true)),
    phaseInterferenceState_apply_false hc M y, phaseInterferenceState_apply_true hc M y,
    ite_eq_left hy]
  have h4 : (4 : ℝ) ^ Fintype.card K = (2 : ℝ) ^ Fintype.card K * (2 : ℝ) ^ Fintype.card K := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [norm_mul, norm_pow, hc, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity),
    norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, inv_pow, h4]
  field_simp

/-- **Exact marginal probability of an unmarked string `y ∉ M`**:
`P(y) = ‖filteredPhaseWalshSum c M y‖² / 4^{|K|}`. -/
theorem phaseInterferenceProb_of_notMem {c : ℂ} (hc : ‖c‖ = 1) {M : Finset (K → Bool)}
    {y : K → Bool} (hy : y ∉ M) :
    phaseInterferenceProb c hc M y =
      ‖filteredPhaseWalshSum c M y‖ ^ 2 / (4 : ℝ) ^ Fintype.card K := by
  rw [phaseInterferenceProb, measureProb, Finset.sum_pair (by simp : (y, false) ≠ (y, true)),
    phaseInterferenceState_apply_false hc M y, phaseInterferenceState_apply_true hc M y,
    ite_eq_right hy, norm_zero, zero_pow (by decide), zero_add, norm_mul, norm_inv, norm_pow,
    Complex.norm_ofNat, mul_pow, inv_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
    div_eq_inv_mul]
  ring

/-- **General amplification lower bound for the `S`-gate phase layer (`c = Complex.I`)**:
whenever `|M| ≤ √(2^{|K|})`, every marked `y ∈ M` is observed with probability at least
`(2^{|K|} + (√(2^{|K|}) - |M|)²) / 4^{|K|}`. -/
theorem phaseInterferenceProb_I_lower_bound {M : Finset (K → Bool)} {y : K → Bool}
    (hy : y ∈ M) (hM : (M.card : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card K)) :
    ((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2) /
        (4 : ℝ) ^ Fintype.card K ≤
      phaseInterferenceProb Complex.I Complex.norm_I M y := by
  rw [phaseInterferenceProb_of_mem Complex.norm_I hy]
  have hsub := norm_filteredPhaseWalshSum_sub_le Complex.norm_I M y
  have htri : ‖phaseWalshSum Complex.I y‖ ≤ ‖filteredPhaseWalshSum Complex.I M y‖ +
      ‖filteredPhaseWalshSum Complex.I M y - phaseWalshSum Complex.I y‖ := by
    simpa using norm_sub_le (filteredPhaseWalshSum Complex.I M y)
      (filteredPhaseWalshSum Complex.I M y - phaseWalshSum Complex.I y)
  have hle : Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card ≤
      ‖filteredPhaseWalshSum Complex.I M y‖ := by linarith [norm_phaseWalshSum_I y]
  have hsq : (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2 ≤
      ‖filteredPhaseWalshSum Complex.I M y‖ ^ 2 := by nlinarith
  gcongr

/-- **Strict advantage over uniform sampling**: whenever `|M| < √(2^{|K|})`, every marked `y ∈ M`
is observed with probability strictly exceeding `2^{-|K|}`. -/
theorem phaseInterferenceProb_I_gt_uniform {M : Finset (K → Bool)} {y : K → Bool}
    (hy : y ∈ M) (hM : (M.card : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card K)) :
    ((2 : ℝ) ^ Fintype.card K)⁻¹ < phaseInterferenceProb Complex.I Complex.norm_I M y := by
  refine lt_of_lt_of_le ?_ (phaseInterferenceProb_I_lower_bound hy hM.le)
  have hpos : 0 < (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr hM)
  have hunif : ((2 : ℝ) ^ Fintype.card K)⁻¹ =
      (2 : ℝ) ^ Fintype.card K / (4 : ℝ) ^ Fintype.card K := by
    rw [show (4 : ℝ) ^ Fintype.card K = (2 : ℝ) ^ Fintype.card K * (2 : ℝ) ^ Fintype.card K by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]
    field_simp
  rw [hunif]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- **Quantitative asymptotic probability doubling**: whenever `|M| ≤ √(2^{|K|})`,
`2 - 2 |M| / √(2^{|K|}) ≤ 2^{|K|} * P(y)`, approaching `2` as `|M| / 2^{|K|/2} → 0`. -/
theorem two_pow_mul_phaseInterferenceProb_I_ge {M : Finset (K → Bool)} {y : K → Bool}
    (hy : y ∈ M) (hM : (M.card : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card K)) :
    2 - 2 * (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ Fintype.card K) ≤
      (2 : ℝ) ^ Fintype.card K * phaseInterferenceProb Complex.I Complex.norm_I M y := by
  have hlb := phaseInterferenceProb_I_lower_bound hy hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card K := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ Fintype.card K) ^ 2 = (2 : ℝ) ^ Fintype.card K :=
    Real.sq_sqrt h2pos.le
  have h4 : (4 : ℝ) ^ Fintype.card K = (2 : ℝ) ^ Fintype.card K * (2 : ℝ) ^ Fintype.card K := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hcalc : (2 : ℝ) ^ Fintype.card K *
      (((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - M.card) ^ 2) /
        (4 : ℝ) ^ Fintype.card K) =
      2 - 2 * (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ Fintype.card K) +
        (M.card : ℝ) ^ 2 / (2 : ℝ) ^ Fintype.card K := by
    rw [h4]; field_simp; nlinarith [hsq]
  have hnn : 0 ≤ (M.card : ℝ) ^ 2 / (2 : ℝ) ^ Fintype.card K := by positivity
  exact (by linarith : _ ≤ _ + (M.card : ℝ) ^ 2 / (2 : ℝ) ^ Fintype.card K).trans
    (hcalc ▸ mul_le_mul_of_nonneg_left hlb h2pos.le)

end Circuit

/-! ### Bitwise-complement pairs and exact closed-form amplitudes -/

section ComplementPair

/-- Bitwise negation `x ↦ fun i => !x i` on a Boolean register `K → Bool`. -/
@[expose] def flipBits {K : Type*} (x : K → Bool) : K → Bool := fun i => !x i

@[simp] theorem flipBits_flipBits {K : Type*} (x : K → Bool) : flipBits (flipBits x) = x := by
  funext i; simp [flipBits]

theorem ne_flipBits {K : Type*} [Nonempty K] (y : K → Bool) : y ≠ flipBits y := by
  obtain ⟨i⟩ := ‹Nonempty K›
  intro h
  have hi := congrFun h i
  cases hy : y i <;> simp [flipBits, hy] at hi

variable {K : Type*} [Fintype K]

theorem hammingNorm_flipBits (y : K → Bool) :
    hammingNorm (flipBits y) = Fintype.card K - hammingNorm y := by
  have h1 : (univ.filter fun i : K => flipBits y i ≠ 0) =
      univ.filter fun i : K => ¬(y i ≠ 0) := by
    ext i; cases y i <;> simp [flipBits]
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
    (p := fun i => y i ≠ 0)
  rw [Finset.card_univ] at hsum
  simp only [hammingNorm, h1]; omega

theorem signVal_dotProduct_self (y : K → Bool) :
    ((signVal (y ⬝ᵥ y) : ℝ) : ℂ) = (-1 : ℂ) ^ hammingNorm y := by
  rw [signVal_dotProduct_eq_prod, pow_hammingNorm_eq_prod]
  exact Finset.prod_congr rfl fun i _ => by cases y i <;> simp

@[simp] theorem dotProduct_flipBits_self (y : K → Bool) : y ⬝ᵥ flipBits y = false := by
  rw [dotProduct]
  exact Finset.sum_eq_zero fun i _ => show (y i && !y i) = false by cases y i <;> rfl

/-- **Exact complement-pair interference sum** for `c = Complex.I`:
`i^{w(y)} (-1)^{y ⬝ᵥ y} + i^{w(!y)} (-1)^{y ⬝ᵥ !y} = (-1)^{w(y)} i^{w(y)} (1 + i^{|K|})`. -/
theorem complementPairSum_I_eq (y : K → Bool) :
    Complex.I ^ hammingNorm y * ((signVal (y ⬝ᵥ y) : ℝ) : ℂ) +
        Complex.I ^ hammingNorm (flipBits y) * ((signVal (y ⬝ᵥ flipBits y) : ℝ) : ℂ) =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ hammingNorm y *
        (1 + Complex.I ^ Fintype.card K) := by
  rw [signVal_dotProduct_self, dotProduct_flipBits_self, signVal_false, Complex.ofReal_one,
    mul_one, hammingNorm_flipBits]
  have hle : hammingNorm y ≤ Fintype.card K := hammingNorm_le_card_fintype
  have hpow : Complex.I ^ (Fintype.card K - hammingNorm y) =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ (hammingNorm y + Fintype.card K) := by
    rw [show hammingNorm y + Fintype.card K =
      2 * hammingNorm y + (Fintype.card K - hammingNorm y) by omega,
      pow_add, pow_mul, Complex.I_sq, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hpow, pow_add]; ring

/-- Exact `filteredPhaseWalshSum` for a complement pair `{y, flipBits y}` when `|K| = 2 * m`. -/
theorem filteredPhaseWalshSum_complementPair_even [DecidableEq K] [Nonempty K] {m : ℕ}
    (hcard : Fintype.card K = 2 * m) (y : K → Bool) :
    filteredPhaseWalshSum Complex.I ({y, flipBits y} : Finset (K → Bool)) y =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ hammingNorm y *
        (Complex.I ^ m * (2 : ℂ) ^ m - (1 + Complex.I ^ (2 * m))) := by
  rw [filteredPhaseWalshSum_eq_sub, Finset.sum_pair (ne_flipBits y), complementPairSum_I_eq,
    phaseWalshSum_I_even hcard, hcard, pow_add]
  ring

/-- Exact `filteredPhaseWalshSum` for a complement pair `{y, flipBits y}` when `|K| = 2 * m + 1`. -/
theorem filteredPhaseWalshSum_complementPair_odd [DecidableEq K] [Nonempty K] {m : ℕ}
    (hcard : Fintype.card K = 2 * m + 1) (y : K → Bool) :
    filteredPhaseWalshSum Complex.I ({y, flipBits y} : Finset (K → Bool)) y =
      (-1 : ℂ) ^ hammingNorm y * Complex.I ^ hammingNorm y *
        (Complex.I ^ m * (2 : ℂ) ^ m * (1 + Complex.I) - (1 + Complex.I ^ (2 * m + 1))) := by
  rw [filteredPhaseWalshSum_eq_sub, Finset.sum_pair (ne_flipBits y), complementPairSum_I_eq,
    phaseWalshSum_I_odd hcard, hcard, pow_add]
  ring

/-- **Probability-doubling lower bound for a complement pair**: for `|K| ≥ 2`, measuring the
controlled-Hadamard `S`-layer interference state yields `y` with probability at least
`(2^{|K|} + (√(2^{|K|}) - 2)²) / 4^{|K|}`. -/
theorem phaseInterferenceProb_complementPair_lower_bound [DecidableEq K]
    (hcard : 2 ≤ Fintype.card K) (y : K → Bool) :
    ((2 : ℝ) ^ Fintype.card K + (Real.sqrt ((2 : ℝ) ^ Fintype.card K) - 2) ^ 2) /
        (4 : ℝ) ^ Fintype.card K ≤
      phaseInterferenceProb Complex.I Complex.norm_I ({y, flipBits y} : Finset (K → Bool)) y := by
  have : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  have hpair : ({y, flipBits y} : Finset (K → Bool)).card = 2 := Finset.card_pair (ne_flipBits y)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ Fintype.card K := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hcard
  have h2 : (2 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card K) :=
    Real.le_sqrt_of_sq_le (by linarith : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ Fintype.card K)
  simpa only [hpair, Nat.cast_ofNat] using phaseInterferenceProb_I_lower_bound
    (M := ({y, flipBits y} : Finset (K → Bool))) (y := y) (by simp)
    (by simpa only [hpair, Nat.cast_ofNat] using h2)

end ComplementPair

end Cslib.Quantum
