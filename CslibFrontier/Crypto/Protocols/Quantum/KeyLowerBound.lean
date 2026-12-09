/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.Product
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.ToReal

/-!
# The `2n`-bit key lower bound for private quantum channels

[Ambainis, Mosca, Tapp, and de Wolf][AmbainisMoscaTappdeWolf2000] prove that the `2n`-bit quantum
one-time pad (`Cslib.Crypto.Protocols.Quantum.OneTimePad`) is optimal: any **private quantum
channel** (PQC, Definition 3.1) that hides every `n`-qubit state—even if restricted to unentangled
product states, and even when encryption may append an arbitrary finite ancilla in a fixed mixed
state `ρa` before applying key-dependent unitaries `U k`—requires at least `2n` bits of Shannon key
entropy (`two_mul_card_le_entropy_of_unentangled`, Corollary 5.4;
`two_mul_card_le_entropy_of_pureStates`, Corollary 5.5) and hence at least `4ⁿ` keys in the key
support (`four_pow_card_le_of_unentangled`).

The proof follows Section 5 and Appendix A of
[Ambainis, Mosca, Tapp, and de Wolf][AmbainisMoscaTappdeWolf2000]:
1. **Quantum Shannon bound for classical basis messages** (`logb_card_le_entropy_of_basis`,
   Theorem 5.3): if a PQC with ancilla `ρa` maps every computational-basis state `|x⟩⟨x|` on `ℂ^ι`
   to the same state `ρ₀`, then `S(ρ₀) ≤ H(p) + S(ρa)` (by `holevoInformation_le_entropy` applied
   to a single basis input) while `log₂ |ι| + S(ρa) ≤ S(ρ₀)` (by `holevoInformation_nonneg` applied
   to the maximally mixed input), giving `log₂ |ι| ≤ H(p)`.
2. **Off-diagonal annihilation on product states** (`encryptAvg_single_eq_zero_of_ne`, Lemma 4.4):
   decomposing each single-qubit off-diagonal unit `|a⟩⟨b|` (`a ≠ b`) as a zero-sum linear
   combination of four pure states `(|a⟩ + i^k |b⟩) / √2` and taking tensor products over `α`
   expresses `|x⟩⟨y|` (`x ≠ y`) as a zero-sum linear combination of unentangled `n`-qubit pure
   states, so hiding all unentangled states forces `encryptAvg p U ρa (|x⟩⟨y|) = 0`.
3. **Bell-basis / superdense reduction** (`exists_basis_pqc_of_unentangled`, Theorem 5.2): encoding
   `(a, b) ∈ (α → Bool) × (α → Bool)` into the generalized Bell state `(X^a Z^b ⊗ 1) |Φ⟩` and
   encrypting only the second `n`-qubit register with `(p, U, ρa)` maps every basis pair `(a, b)`
   to `(1 / 2ⁿ) ⊗ ρ₀` by step 2, yielding a classical-basis PQC on `4ⁿ` basis states with the same
   key distribution `p`. Applying step 1 gives `2n ≤ H(p)`.

## Main definitions

* `Cslib.Crypto.Protocols.Quantum.encryptAvg`: key-averaged unitary encryption with ancilla `ρa`.
* `Cslib.Crypto.Protocols.Quantum.IsPrivateQuantumChannel`: AMTW Definition 3.1.
* `Cslib.Crypto.Protocols.Quantum.unentangledPureStates`: `n`-qubit product unit states `ℋ₂^{⊗ n}`.

## Main results

* `Cslib.Crypto.Protocols.Quantum.isDensityMatrix_encryptAvg`: key-averaged unitary encryption
  preserves density matrices.
* `Cslib.Crypto.Protocols.Quantum.logb_card_le_entropy_of_basis`: AMTW Theorem 5.3
  (`log₂ |ι| ≤ H(p)`).
* `Cslib.Crypto.Protocols.Quantum.encryptAvg_single_eq_zero_of_ne`: AMTW Lemma 4.4.
* `Cslib.Crypto.Protocols.Quantum.exists_basis_pqc_of_unentangled`: AMTW Theorem 5.2.
* `Cslib.Crypto.Protocols.Quantum.two_mul_card_le_entropy_of_unentangled`,
  `Cslib.Crypto.Protocols.Quantum.four_pow_card_le_of_unentangled`: AMTW Corollary 5.4 (`2n ≤ H(p)`
  and `4ⁿ ≤ |supp(p)|` for unentangled `n`-qubit states with arbitrary ancilla).
* `Cslib.Crypto.Protocols.Quantum.two_mul_card_le_entropy_of_pureStates`,
  `Cslib.Crypto.Protocols.Quantum.two_mul_card_le_entropy_noAncilla`: AMTW Corollary 5.5 and
  Theorem 5.1 (`2n ≤ H(p)` for general `n`-qubit states, with or without ancilla).

## References

* [A. Ambainis, M. Mosca, A. Tapp, R. de Wolf, *Private Quantum
  Channels*][AmbainisMoscaTappdeWolf2000], Definition 3.1, Lemma 4.4, Theorems 5.1–5.3,
  Corollaries 5.4–5.5.
-/

public section

namespace Cslib.Crypto.Protocols.Quantum

open Matrix Finset Cslib.Quantum
open Cslib.Probability.PMF
open scoped ComplexOrder Kronecker

private theorem sum_kronecker {ι₁ ι₂ κ₁ κ₂ β : Type*} (s : Finset β)
    (f : β → Matrix ι₁ ι₂ ℂ) (B : Matrix κ₁ κ₂ ℂ) :
    (∑ x ∈ s, f x) ⊗ₖ B = ∑ x ∈ s, f x ⊗ₖ B := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

private theorem kronecker_sum {ι₁ ι₂ κ₁ κ₂ β : Type*} (s : Finset β)
    (A : Matrix ι₁ ι₂ ℂ) (f : β → Matrix κ₁ κ₂ ℂ) :
    A ⊗ₖ (∑ x ∈ s, f x) = ∑ x ∈ s, A ⊗ₖ f x := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

private theorem kronecker_conj {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁]
    (A X : Matrix ι₁ ι₁ ℂ) (B Y : Matrix κ₁ κ₁ ℂ) :
    (A ⊗ₖ B) * (X ⊗ₖ Y) * (A ⊗ₖ B)ᴴ = (A * X * Aᴴ) ⊗ₖ (B * Y * Bᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

private theorem inv_sqrt_mul_star_inv_sqrt {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℂ))⁻¹ * star ((Real.sqrt r : ℂ))⁻¹ = (r : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr]

section GeneralRegister

variable {K ι κ : Type*} [Fintype K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The key-averaged encryption map `M ↦ ∑_k p(k) U_k (M ⊗ ρa) U_kᴴ` of a private quantum channel
with key distribution `p`, encryption unitaries `U`, and ancilla state `ρa`
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Definition 3.1). -/
@[expose] noncomputable def encryptAvg (p : PMF K) (U : K → unitaryGroup (ι × κ) ℂ)
    (ρa : Matrix κ κ ℂ) (M : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ k, (p k).toReal •
    ((U k : Matrix (ι × κ) (ι × κ) ℂ) * (M ⊗ₖ ρa) * (U k : Matrix (ι × κ) (ι × κ) ℂ)ᴴ)

/-- Key-averaged unitary encryption with a density-matrix ancilla preserves density matrices. -/
theorem isDensityMatrix_encryptAvg {p : PMF K} (U : K → unitaryGroup (ι × κ) ℂ)
    {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    {M : Matrix ι ι ℂ} (hM : IsDensityMatrix M) :
    IsDensityMatrix (encryptAvg p U ρa M) :=
  isDensityMatrix_pmf_sum p _ fun k => (hM.kronecker hρa).conj_unitary (U k).property

/-- A **Private Quantum Channel** (PQC) hiding a set `S` of pure states on `ℂ^ι` using key
distribution `p : PMF K`, encryption unitaries `U : K → unitaryGroup (ι × κ) ℂ`, ancilla density
matrix `ρa`, and eavesdropper state `ρ₀`
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Definition 3.1, generalized from
`Fin N` keys and qubit spaces to arbitrary finite key and register types). -/
structure IsPrivateQuantumChannel (S : Set (EuclideanSpace ℂ ι)) (p : PMF K)
    (U : K → unitaryGroup (ι × κ) ℂ) (ρa : Matrix κ κ ℂ)
    (ρ₀ : Matrix (ι × κ) (ι × κ) ℂ) : Prop where
  /-- The ancilla register is initialized to a valid density matrix. -/
  ancilla_density : IsDensityMatrix ρa
  /-- Every pure state in `S` maps to the same key-averaged ciphertext state `ρ₀`. -/
  encryptAvg_eq : ∀ ψ ∈ S, encryptAvg p U ρa (pureState ψ) = ρ₀

/-- Restricting the plaintext set preserves the private-quantum-channel property. -/
theorem IsPrivateQuantumChannel.mono {S T : Set (EuclideanSpace ℂ ι)} (hST : S ⊆ T)
    {p : PMF K} {U : K → unitaryGroup (ι × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix (ι × κ) (ι × κ) ℂ} (h : IsPrivateQuantumChannel T p U ρa ρ₀) :
    IsPrivateQuantumChannel S p U ρa ρ₀ :=
  ⟨h.ancilla_density, fun ψ hψ => h.encryptAvg_eq ψ (hST hψ)⟩

private theorem encryptAvg_smul (p : PMF K) (U : K → unitaryGroup (ι × κ) ℂ)
    (ρa : Matrix κ κ ℂ) (c : ℂ) (A : Matrix ι ι ℂ) :
    encryptAvg p U ρa (c • A) = c • encryptAvg p U ρa A := by
  simp only [encryptAvg, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c,
    Finset.smul_sum]

private theorem encryptAvg_sum {β : Type*} (p : PMF K) (U : K → unitaryGroup (ι × κ) ℂ)
    (ρa : Matrix κ κ ℂ) (s : Finset β) (f : β → Matrix ι ι ℂ) :
    encryptAvg p U ρa (∑ b ∈ s, f b) = ∑ b ∈ s, encryptAvg p U ρa (f b) := by
  simp only [encryptAvg, sum_kronecker, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_comm

private theorem pureState_ket_eq_single {ι : Type*} [DecidableEq ι] (z : ι) :
    pureState (ket z) = single z z (1 : ℂ) := by
  ext u u'
  by_cases hu : u = z <;> by_cases hu' : u' = z <;> simp [pureState_apply, hu, hu', Ne.symm]

private theorem single_one_apply_eq_ket_mul {ι : Type*} [DecidableEq ι] (a b u₁ u₂ : ι) :
    single a b (1 : ℂ) u₁ u₂ = (ket a).ofLp u₁ * (ket b).ofLp u₂ := by
  by_cases ha : a = u₁ <;> by_cases hb : b = u₂ <;> simp [ket_apply, ha, hb, eq_comm]

private theorem mul_single_one_mul_apply {α β γ δ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℂ) (C : Matrix γ δ ℂ)
    (i : β) (j : γ) (r : α) (c : δ) :
    (A * single i j (1 : ℂ) * C) r c = A r i * C j c := by
  simp only [Matrix.mul_apply, single_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Quantum Shannon lower bound for classical basis messages**
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Theorem 5.3): any private quantum
channel (with arbitrary ancilla `ρa`) that hides all computational-basis states `{|x⟩ | x : ι}` of
a nonempty register `ℂ^ι` requires Shannon key entropy `log₂ |ι| ≤ H(p)`. -/
theorem logb_card_le_entropy_of_basis [Nonempty ι]
    {p : PMF K} {U : K → unitaryGroup (ι × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix (ι × κ) (ι × κ) ℂ}
    (h : IsPrivateQuantumChannel (Set.range (ket (ι := ι))) p U ρa ρ₀) :
    Real.logb 2 (Fintype.card ι) ≤ entropy p := by
  have hχ {A : Matrix ι ι ℂ} (hA : IsDensityMatrix A) (havg : encryptAvg p U ρa A = ρ₀) :
      holevoInformation p (fun k => (U k : Matrix (ι × κ) (ι × κ) ℂ) * (A ⊗ₖ ρa) *
          (U k : Matrix (ι × κ) (ι × κ) ℂ)ᴴ) =
        vonNeumannEntropy ρ₀ - (vonNeumannEntropy A + vonNeumannEntropy ρa) := by
    rw [holevoInformation, show ∑ k, _ = ρ₀ from havg]
    simp_rw [vonNeumannEntropy_conj_isometry ((mem_unitaryGroup_iff').mp (U _).property)
        (hA.kronecker h.ancilla_density).posSemidef.isHermitian,
      vonNeumannEntropy_kronecker hA h.ancilla_density, ← Finset.sum_mul, sum_toReal p, one_mul]
  let x₀ : ι := Classical.arbitrary ι
  have hket : IsDensityMatrix (pureState (ket x₀)) := isDensityMatrix_pureState (norm_ket x₀)
  have hup := holevoInformation_le_entropy p fun k =>
    (hket.kronecker h.ancilla_density).conj_unitary (U k).property
  rw [hχ hket (h.encryptAvg_eq _ ⟨x₀, rfl⟩), vonNeumannEntropy_pureState (norm_ket x₀),
    zero_add] at hup
  let π : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • 1
  have hπ_dens : IsDensityMatrix π := isDensityMatrix_invCard_smul_one
  have hπ_avg : encryptAvg p U ρa π = ρ₀ := by
    rw [show π = (Fintype.card ι : ℂ)⁻¹ • ∑ x : ι, pureState (ket x) by
          simp only [π, pureState_ket_eq_single, sum_single_one],
        encryptAvg_smul, encryptAvg_sum]
    simp_rw [fun x => h.encryptAvg_eq (ket x) ⟨x, rfl⟩]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have hlo := holevoInformation_nonneg p fun k =>
    (hπ_dens.kronecker h.ancilla_density).conj_unitary (U k).property
  rw [hχ hπ_dens hπ_avg, vonNeumannEntropy_maximallyMixed] at hlo
  linarith

end GeneralRegister

/-! ### Unentangled `n`-qubit states and the `2n`-bit lower bound -/

section Qubits

variable {K α κ : Type*} [Fintype K] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The set `ℋ₂^{⊗ n}` of unentangled `n`-qubit pure states (`n = |α|`): unit vectors on
`ℂ^{α → Bool}` whose amplitudes factor as `∏ i, φ_i(u_i)` for single-qubit unit vectors `φ_i`
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Section 4 and Corollary 5.4). -/
def unentangledPureStates (α : Type*) [Fintype α] : Set (EuclideanSpace ℂ (α → Bool)) :=
  {ψ | ∃ φ : α → EuclideanSpace ℂ Bool,
    (∀ i, ‖φ i‖ = 1) ∧ ∀ u, ψ.ofLp u = ∏ i, (φ i).ofLp (u i)}

omit [DecidableEq α] in
@[simp]
theorem mem_unentangledPureStates (ψ : EuclideanSpace ℂ (α → Bool)) :
    ψ ∈ unentangledPureStates α ↔
      ∃ φ : α → EuclideanSpace ℂ Bool,
        (∀ i, ‖φ i‖ = 1) ∧ ∀ u, ψ.ofLp u = ∏ i, (φ i).ofLp (u i) := by
  rfl

/-- Every unentangled product state has unit Euclidean norm. -/
theorem norm_eq_one_of_mem_unentangledPureStates {ψ : EuclideanSpace ℂ (α → Bool)}
    (hψ : ψ ∈ unentangledPureStates α) : ‖ψ‖ = 1 := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := hψ
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ u, ‖ψ.ofLp u‖ ^ 2 = ∏ i, ‖(φ i).ofLp (u i)‖ ^ 2 from
      fun u => by rw [hφ_eq u, norm_prod, Finset.prod_pow]]
    rw [← Fintype.prod_sum (fun i b => ‖(φ i).ofLp b‖ ^ 2)]
    exact Finset.prod_eq_one fun i _ => by rw [← EuclideanSpace.norm_sq_eq, hφ_norm i, one_pow]
  nlinarith [norm_nonneg ψ]

omit [DecidableEq α] in
private theorem ket_apply_eq_prod (x u : α → Bool) :
    (ket x).ofLp u = ∏ i, (ket (x i)).ofLp (u i) := by
  by_cases hux : u = x
  · subst hux; simp [ket_apply]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hux
    rw [ket_apply, ite_eq_right hux]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ket_apply, hi₀])).symm

omit [DecidableEq α] in
/-- Computational-basis states are unentangled product states. -/
theorem ket_mem_unentangledPureStates (x : α → Bool) :
    ket x ∈ unentangledPureStates α :=
  ⟨fun i => ket (x i), fun i => norm_ket (x i), ket_apply_eq_prod x⟩

/-- **Off-diagonal annihilation** ([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000],
Lemma 4.4): if a private quantum channel hides every unentangled `n`-qubit pure state, then it
annihilates every off-diagonal computational-basis unit `|x⟩⟨y|` (`x ≠ y`). -/
theorem encryptAvg_single_eq_zero_of_ne {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ}
    (h : IsPrivateQuantumChannel (unentangledPureStates α) p U ρa ρ₀)
    {x y : α → Bool} (hxy : x ≠ y) :
    encryptAvg p U ρa (single x y 1) = 0 := by
  have h1 (a b : Bool) : ∃ (c : Fin 4 → ℂ) (φ : Fin 4 → EuclideanSpace ℂ Bool),
      (∀ k, ‖φ k‖ = 1) ∧ single a b (1 : ℂ) = ∑ k, c k • pureState (φ k) ∧
      (a ≠ b → ∑ k, c k = 0) := by
    by_cases hab : a = b
    · subst hab
      refine ⟨fun k => if k = 0 then 1 else 0, fun _ => ket a, fun _ => norm_ket a, ?_,
        fun h => absurd rfl h⟩
      simp [pureState_ket_eq_single]
    · let ω : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
      let φ (k : Fin 4) : EuclideanSpace ℂ Bool :=
        ((Real.sqrt 2 : ℂ))⁻¹ • (ket a + ω k • ket b)
      have hsqrt : ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
        simpa using inv_sqrt_mul_star_inv_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hω_norm (k : Fin 4) : ‖ω k‖ = 1 := by fin_cases k <;> simp [ω]
      have hket_star (z u : Bool) : star ((ket z).ofLp u) = (ket z).ofLp u := by
        rw [ket_apply]; split_ifs <;> simp
      refine ⟨fun k => (2 : ℂ)⁻¹ * ω k, φ, fun k => ?_, ?_, fun _ => ?_⟩
      · have hsq : ‖φ k‖ ^ 2 = 1 := by
          rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
            Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          cases a <;> cases b
          · exact absurd rfl hab
          · simp [ket_apply, hω_norm]; norm_num
          · simp [ket_apply, hω_norm]; norm_num
          · exact absurd rfl hab
        nlinarith [norm_nonneg (φ k)]
      · ext u u'
        have hφ_pure (k : Fin 4) :
            pureState (φ k) u u' =
              (2 : ℂ)⁻¹ * ((ket a).ofLp u + ω k * (ket b).ofLp u) *
                ((ket a).ofLp u' + star (ω k) * (ket b).ofLp u') := by
          simp only [φ, pureState_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul, star_mul', star_add, hket_star]
          linear_combination ((ket a).ofLp u + ω k * (ket b).ofLp u) *
            ((ket a).ofLp u' + star (ω k) * (ket b).ofLp u') * hsqrt
        rw [single_one_apply_eq_ket_mul, Matrix.sum_apply, Fin.sum_univ_four]
        simp only [Matrix.smul_apply, smul_eq_mul, hφ_pure, ω, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, star_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
        linear_combination ((ket a).ofLp u * (ket b).ofLp u' -
            (ket b).ofLp u * (ket a).ofLp u') * (2 : ℂ)⁻¹ * Complex.I_sq
      · simp [Fin.sum_univ_four, ω]
  choose c φ hφ_norm hsingle hc_zero using fun i => h1 (x i) (y i)
  let Ψ (f : α → Fin 4) : EuclideanSpace ℂ (α → Bool) :=
    WithLp.toLp 2 fun u => ∏ i, (φ i (f i)).ofLp (u i)
  have hdecomp : single x y (1 : ℂ) = ∑ f : α → Fin 4, (∏ i, c i (f i)) • pureState (Ψ f) := by
    ext u u'
    rw [single_one_apply_eq_ket_mul, ket_apply_eq_prod, ket_apply_eq_prod,
      ← Finset.prod_mul_distrib]
    simp_rw [← single_one_apply_eq_ket_mul, hsingle, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Fintype.prod_sum]
    simp only [pureState_apply, Ψ, star_prod, Finset.prod_mul_distrib]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hΨ_enc (f : α → Fin 4) : encryptAvg p U ρa (pureState (Ψ f)) = ρ₀ :=
    h.encryptAvg_eq (Ψ f) ⟨fun i => φ i (f i), fun i => hφ_norm i (f i), fun _ => rfl⟩
  rw [hdecomp, encryptAvg_sum]
  simp_rw [encryptAvg_smul, hΨ_enc, ← Finset.sum_smul, ← Fintype.prod_sum]
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hc_zero i₀ hi₀), zero_smul]

/-- **Bell-basis reduction** ([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000],
Theorem 5.2): any private quantum channel hiding all unentangled `n`-qubit pure states with key
distribution `p` and ancilla `ρa` yields a private quantum channel hiding all `4ⁿ` computational
basis states of `((α → Bool) × (α → Bool))` with the same key distribution `p` and ancilla `ρa`. -/
theorem exists_basis_pqc_of_unentangled {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ}
    (h : IsPrivateQuantumChannel (unentangledPureStates α) p U ρa ρ₀) :
    ∃ (U' : K → unitaryGroup (((α → Bool) × (α → Bool)) × κ) ℂ)
      (ρ₀' : Matrix (((α → Bool) × (α → Bool)) × κ) (((α → Bool) × (α → Bool)) × κ) ℂ),
      IsPrivateQuantumChannel
        (Set.range (ket (ι := (α → Bool) × (α → Bool)))) p U' ρa ρ₀' := by
  let Q := α → Bool
  have hcardQ : (Fintype.card Q : ℂ) = (2 : ℂ) ^ Fintype.card α := by simp [Q]
  have hscale :
      ((Real.sqrt (Fintype.card Q) : ℂ))⁻¹ * star ((Real.sqrt (Fintype.card Q) : ℂ))⁻¹ =
        (Fintype.card Q : ℂ)⁻¹ := by
    simpa using inv_sqrt_mul_star_inv_sqrt (Nat.cast_nonneg (Fintype.card Q))
  let P : Matrix (Q × Q) (Q × Q) ℂ := Matrix.of fun yz ab => pauliString ab.1 ab.2 yz.1 yz.2
  let B : Matrix (Q × Q) (Q × Q) ℂ := ((Real.sqrt (Fintype.card Q) : ℂ))⁻¹ • P
  have hB_mem : B ∈ unitaryGroup (Q × Q) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hscale]
    ext ⟨y, z⟩ ⟨y', z'⟩
    have htwirl := congrArg (fun M : Matrix Q Q ℂ => M y y') (sum_pauliTwirl (single z z' (1 : ℂ)))
    simp only [Matrix.sum_apply, mul_single_one_mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← hcardQ] at htwirl
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    change (Fintype.card Q : ℂ)⁻¹ *
        (∑ a : Q, ∑ b : Q, pauliString a b y z * (pauliString a b)ᴴ z' y') = _
    rw [htwirl]
    by_cases hz : z = z'
    · subst hz
      have hne : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [trace_single_eq_same, Matrix.one_apply, hne]
    · simp [trace_single_eq_of_ne z z' (1 : ℂ) hz, Matrix.one_apply, hz]
  let reind := reindexStarAlgEquiv ℂ ℂ (Equiv.prodAssoc Q Q κ).symm
  let M₁ (k : K) : unitaryGroup ((Q × Q) × κ) ℂ :=
    ⟨reind ((1 : Matrix Q Q ℂ) ⊗ₖ (U k : Matrix (Q × κ) (Q × κ) ℂ)), by
      rw [mem_unitaryGroup_iff', ← map_star, ← map_mul,
        (mem_unitaryGroup_iff').mp (kronecker_mem_unitary (one_mem _) (U k).property), map_one]⟩
  let U' (k : K) : unitaryGroup ((Q × Q) × κ) ℂ :=
    M₁ k * ⟨B ⊗ₖ (1 : Matrix κ κ ℂ), kronecker_mem_unitary hB_mem (one_mem _)⟩
  let ρ₀' : Matrix ((Q × Q) × κ) ((Q × Q) × κ) ℂ :=
    reind (((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) ⊗ₖ ρ₀)
  have henc_kr (A C : Matrix Q Q ℂ) :
      encryptAvg p M₁ ρa (A ⊗ₖ C) = reind (A ⊗ₖ encryptAvg p U ρa C) := by
    have hassoc : (A ⊗ₖ C) ⊗ₖ ρa = reind (A ⊗ₖ (C ⊗ₖ ρa)) := by
      ext ⟨⟨q₁, q₂⟩, r₁⟩ ⟨⟨q₁', q₂'⟩, r₂⟩
      simp [reind, kroneckerMap_apply, mul_assoc]
    have hreind_rsmul (r : ℝ) (X : Matrix (Q × (Q × κ)) (Q × (Q × κ)) ℂ) :
        reind (r • X) = r • reind X := by ext p q; rfl
    have hterm (k : K) :
        (M₁ k : Matrix ((Q × Q) × κ) ((Q × Q) × κ) ℂ) * ((A ⊗ₖ C) ⊗ₖ ρa) *
            (M₁ k : Matrix ((Q × Q) × κ) ((Q × Q) × κ) ℂ)ᴴ =
          reind (A ⊗ₖ ((U k : Matrix (Q × κ) (Q × κ) ℂ) * (C ⊗ₖ ρa) *
            (U k : Matrix (Q × κ) (Q × κ) ℂ)ᴴ)) := by
      dsimp only [M₁]
      rw [hassoc, ← star_eq_conjTranspose, ← map_star, ← map_mul, ← map_mul,
        star_eq_conjTranspose, kronecker_conj, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp_rw [encryptAvg, hterm, ← hreind_rsmul, ← map_sum, ← kronecker_smul, ← kronecker_sum]
  have henc_single (z z' : Q) :
      encryptAvg p U ρa (single z z' (1 : ℂ)) = if z = z' then ρ₀ else 0 := by
    by_cases hzz : z = z'
    · subst hzz
      rw [ite_eq_left rfl, ← pureState_ket_eq_single]
      exact h.encryptAvg_eq (ket z) (ket_mem_unentangledPureStates z)
    · rw [ite_eq_right hzz]
      exact encryptAvg_single_eq_zero_of_ne h hzz
  refine ⟨U', ρ₀', h.ancilla_density, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hconj_B : encryptAvg p U' ρa (pureState (ket (a, b))) =
      encryptAvg p M₁ ρa (B * pureState (ket (a, b)) * Bᴴ) := by
    have hassoc (A X Y : Matrix ((Q × Q) × κ) ((Q × Q) × κ) ℂ) :
        (A * X) * Y * (A * X)ᴴ = A * (X * Y * Xᴴ) * Aᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    refine sum_congr rfl fun k _ => congrArg _ ?_
    change ((M₁ k : Matrix _ _ ℂ) * (B ⊗ₖ (1 : Matrix κ κ ℂ))) * (pureState (ket (a, b)) ⊗ₖ ρa) *
        ((M₁ k : Matrix _ _ ℂ) * (B ⊗ₖ (1 : Matrix κ κ ℂ)))ᴴ = _
    rw [hassoc, kronecker_conj, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hBell_ket :
      B * pureState (ket (a, b)) * Bᴴ =
        (Fintype.card Q : ℂ)⁻¹ • ∑ z : Q, ∑ z' : Q,
          (pauliString a b * single z z' (1 : ℂ) * (pauliString a b)ᴴ) ⊗ₖ single z z' (1 : ℂ) := by
    simp only [B, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star _), hscale]
    congr 1
    ext ⟨y, z₀⟩ ⟨y', z₀'⟩
    simp only [pureState_ket_eq_single, mul_single_one_mul_apply, Matrix.sum_apply,
      kroneckerMap_apply, single_apply, ite_and, mul_ite, mul_one, mul_zero, P, of_apply,
      conjTranspose_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_pauli :
      (∑ z : Q, pauliString a b * single z z (1 : ℂ) * (pauliString a b)ᴴ) = 1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_one, Matrix.mul_one]
    simpa only [mem_unitaryGroup_iff, star_eq_conjTranspose] using pauliString_mem_unitaryGroup a b
  rw [hconj_B, hBell_ket, encryptAvg_smul, encryptAvg_sum]
  simp only [encryptAvg_sum, henc_kr, henc_single, apply_ite, kronecker_zero, map_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← map_sum, ← sum_kronecker,
    hsum_pauli, ← map_smul, ← smul_kronecker, ρ₀']

/-- **Key-entropy lower bound for unentangled `n`-qubit states**
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Corollary 5.4): any private quantum
channel hiding all unentangled `n`-qubit pure states (`n = |α|`), even with an arbitrary finite
ancilla `ρa`, requires at least `2n` bits of Shannon key entropy. -/
theorem two_mul_card_le_entropy_of_unentangled {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ}
    (h : IsPrivateQuantumChannel (unentangledPureStates α) p U ρa ρ₀) :
    2 * (Fintype.card α : ℝ) ≤ entropy p := by
  obtain ⟨U', ρ₀', h'⟩ := exists_basis_pqc_of_unentangled h
  have hbound := logb_card_le_entropy_of_basis h'
  have hcard :
      Real.logb 2 (Fintype.card ((α → Bool) × (α → Bool))) = 2 * (Fintype.card α : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← pow_add, ← two_mul,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb,
      div_self (Real.log_pos (by norm_num)).ne', mul_one, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- **Key-count lower bound for unentangled `n`-qubit states**
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Corollary 5.4): if `p` is supported
on `s : Finset K`, any private quantum channel hiding all unentangled `n`-qubit pure states
satisfies `4ⁿ ≤ |s|`. -/
theorem four_pow_card_le_of_unentangled {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ}
    (h : IsPrivateQuantumChannel (unentangledPureStates α) p U ρa ρ₀)
    {s : Finset K} (hs : p.support ⊆ ↑s) :
    4 ^ Fintype.card α ≤ s.card := by
  obtain ⟨k₀, hk₀⟩ := p.support_nonempty
  have hs_pos : (0 : ℝ) < s.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k₀, hs hk₀⟩)
  have hent : 2 * (Fintype.card α : ℝ) ≤ Real.logb 2 s.card :=
    (two_mul_card_le_entropy_of_unentangled h).trans
      (entropy_le_logb_card_of_support_subset p hs)
  have hrpow : (2 : ℝ) ^ (2 * (Fintype.card α : ℝ)) ≤ (s.card : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hs_pos).mp hent
  have h4 : (2 : ℝ) ^ (2 * (Fintype.card α : ℝ)) = ((4 ^ Fintype.card α : ℕ) : ℝ) := by
    rw [show (2 * (Fintype.card α : ℝ)) = ((2 * Fintype.card α : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    norm_num
  rw [h4] at hrpow
  exact_mod_cast hrpow

/-- **Key-entropy lower bound for all `n`-qubit pure states**
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Corollary 5.5): any private quantum
channel hiding all unit pure `n`-qubit states (with arbitrary ancilla `ρa`) requires at least
`2n` bits of Shannon key entropy, matching `Cslib.Crypto.Protocols.Quantum.OneTimePad`. -/
theorem two_mul_card_le_entropy_of_pureStates {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ}
    {ρ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ}
    (h : IsPrivateQuantumChannel {ψ : EuclideanSpace ℂ (α → Bool) | ‖ψ‖ = 1} p U ρa ρ₀) :
    2 * (Fintype.card α : ℝ) ≤ entropy p :=
  two_mul_card_le_entropy_of_unentangled
    (h.mono fun _ => norm_eq_one_of_mem_unentangledPureStates)

/-- **Ancilla-free `2n`-bit key-entropy lower bound**
([Ambainis, Mosca, Tapp, de Wolf][AmbainisMoscaTappdeWolf2000], Theorem 5.1 / Corollary 5.5
without ancilla): if unitaries `U : K → unitaryGroup (α → Bool) ℂ` under key law `p : PMF K` map
every unit pure `n`-qubit state to the same ciphertext state `ρ₀`, then `2n ≤ H(p)`. -/
theorem two_mul_card_le_entropy_noAncilla (p : PMF K)
    (U : K → unitaryGroup (α → Bool) ℂ) (ρ₀ : OneTimePad.Op α)
    (h : ∀ ψ : EuclideanSpace ℂ (α → Bool), ‖ψ‖ = 1 →
      ∑ k : K, (p k).toReal •
        ((U k : OneTimePad.Op α) * pureState ψ * (U k : OneTimePad.Op α)ᴴ) = ρ₀) :
    2 * (Fintype.card α : ℝ) ≤ entropy p := by
  let U₁ (k : K) : unitaryGroup ((α → Bool) × Unit) ℂ :=
    ⟨(U k : OneTimePad.Op α) ⊗ₖ (1 : Matrix Unit Unit ℂ),
      kronecker_mem_unitary (U k).property (one_mem _)⟩
  refine two_mul_card_le_entropy_of_pureStates
    (U := U₁) (ρa := 1) (ρ₀ := ρ₀ ⊗ₖ 1) ⟨⟨PosSemidef.one, by simp⟩, fun ψ hψ => ?_⟩
  simp only [encryptAvg, U₁, kronecker_conj, conjTranspose_one, Matrix.mul_one,
    ← smul_kronecker, ← sum_kronecker, h ψ hψ]

end Qubits

end Cslib.Crypto.Protocols.Quantum
