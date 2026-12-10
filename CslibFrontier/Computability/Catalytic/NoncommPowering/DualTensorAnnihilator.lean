/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.UnipotentTelescoping
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sections 3 & 4a: Concatenation Tensor Calculus, Non-Straddling Pullback, `Thm 34.2`, & `Lemma 4.1`

Proves unconditionally over any commutative ring `K` (`including every field F of char p ≥ 0`):
1. `Definition 3.0`: Single-letter functionals `ell θ`, the shift law `ell_comp_sigmaAut`, and the
   associative concatenation tensor `ctensor` on `ℒ_+ = {Φ : FreeAlg K m →ₗ[K] K | Φ 1 = 0}`,
   together with exact distributivity `ctensor_comp_sigmaAut`.
2. `Lemma 3.1` (`lemma_3_1_left_prefix_annihilation`): Universal Left-Prefix Annihilation Law for
   `ℓ_{-φ_2} ⊗ ℓ_0 ⊗ Θ`.
3. `Lemma 3.2` (`lemma_3_2_non_straddling_pullback`): The Non-Straddling Pullback Identity
   `((Φ_pre ⊗ ℓ_0 ⊗ (Ξ ∘ Ĝ⁻¹)) ∘ Ĝ) = (Φ_pre ∘ Ĝ) ⊗ ℓ_0 ⊗ Ξ`.
4. `Lemma 4.1` (`lemma_4_1_recursive_right_chain`) & `Theorem 34.2` (`thm_34_2_closed_form_omega5`):
   All-`R` recursive right-chain dual annihilator `Ψ̃_R` and closed-form two-length `Ω_k^{(5)}`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section ConcatenationTensorCalculus
variable {K : Type*} [CommRing K] {m : ℕ}

/-- Canonical `K`-linear extension of `f : Word m → K` to `FreeAlg K m →ₗ[K] K`. -/
@[expose] def evalFunc (f : Word m → K) : FreeAlg K m →ₗ[K] K where
  toFun P := P.coeff.sum fun w c => c * f w
  map_add' A B := by
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r A := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply,
      Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => smul_mul_assoc r (A.coeff w) (f w)

@[simp] private lemma evalFunc_single (f : Word m → K) (w : Word m) (c : K) :
    evalFunc f (MonoidAlgebra.single w c) = c * f w := by
  change (MonoidAlgebra.single w c).coeff.sum (fun u a => a * f u) = c * f w
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

lemma evalFunc_of (f : Word m → K) (w : Word m) :
    evalFunc f (MonoidAlgebra.of K (Word m) w) = f w := by
  rw [MonoidAlgebra.of_apply, evalFunc_single, one_mul]

@[simp] private lemma evalFunc_one (f : Word m → K) : evalFunc f 1 = f 1 := by
  change evalFunc f (MonoidAlgebra.of K (Word m) 1) = f 1
  exact evalFunc_of f 1

private lemma linearFunc_ext {Λ₁ Λ₂ : FreeAlg K m →ₗ[K] K}
    (h : ∀ w : Word m, Λ₁ (MonoidAlgebra.of K (Word m) w) =
      Λ₂ (MonoidAlgebra.of K (Word m) w)) : Λ₁ = Λ₂ := by
  classical
  refine LinearMap.ext fun P => ?_
  have hP := (MonoidAlgebra.sum_coeff_single P).symm
  conv_lhs => rw [hP]
  conv_rhs => rw [hP]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, map_smul, h w]

private lemma sigmaAut_hom_comp (φ ψ : Fin (m + 1) → K) :
    (sigmaAut φ).hom.comp (sigmaAut ψ).hom = (sigmaAut (φ + ψ)).hom :=
  congrArg FreeAut.hom (sigmaAut_comp φ ψ)

lemma sigmaAut_hom_comp_neg_self (ψ : Fin (m + 1) → K) :
    (sigmaAut (-ψ)).hom.comp (sigmaAut ψ).hom = AlgHom.id K (FreeAlg K m) := by
  rw [sigmaAut_hom_comp, neg_add_cancel, sigmaAut_zero]
  rfl

/-- Pullback `Λ ∘ Φ` of a `K`-linear functional along a `K`-algebra endomorphism `Φ`. -/
@[expose] def pullFunc (Λ : FreeAlg K m →ₗ[K] K) (Φ : FreeAlg K m →ₐ[K] FreeAlg K m) :
    FreeAlg K m →ₗ[K] K :=
  Λ.comp Φ.toLinearMap

@[simp] lemma pullFunc_apply (Λ : FreeAlg K m →ₗ[K] K) (Φ : FreeAlg K m →ₐ[K] FreeAlg K m)
    (P : FreeAlg K m) : pullFunc Λ Φ P = Λ (Φ P) := rfl

@[simp] lemma pullFunc_id (Λ : FreeAlg K m →ₗ[K] K) :
    pullFunc Λ (AlgHom.id K (FreeAlg K m)) = Λ := rfl

lemma pullFunc_comp (Λ : FreeAlg K m →ₗ[K] K) (Φ Ψ : FreeAlg K m →ₐ[K] FreeAlg K m) :
    pullFunc (pullFunc Λ Φ) Ψ = pullFunc Λ (Φ.comp Ψ) := rfl

/-- Left-multiplication functional `Q ↦ A(P * Q)`. -/
private def leftMulFunc (A : FreeAlg K m →ₗ[K] K) (P : FreeAlg K m) : FreeAlg K m →ₗ[K] K where
  toFun Q := A (P * Q)
  map_add' Q₁ Q₂ := by rw [mul_add, map_add]
  map_smul' r Q := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

@[simp] private lemma leftMulFunc_apply (A : FreeAlg K m →ₗ[K] K) (P Q : FreeAlg K m) :
    leftMulFunc A P Q = A (P * Q) := rfl

@[simp] private lemma leftMulFunc_one (A : FreeAlg K m →ₗ[K] K) : leftMulFunc A 1 = A := by
  ext Q; simp

private lemma leftMulFunc_mul (A : FreeAlg K m →ₗ[K] K) (P₁ P₂ : FreeAlg K m) :
    leftMulFunc (leftMulFunc A P₁) P₂ = leftMulFunc A (P₁ * P₂) := by
  ext Q; simp [mul_assoc]

/-- Augmentation-annihilating functional space `ℒ_+ = {Φ : Φ(1) = 0}` (`Definition 3.0(2)`). -/
@[expose] def InLPlus (Φ : FreeAlg K m →ₗ[K] K) : Prop := Φ 1 = 0

lemma pullFunc_inLPlus {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ)
    (Ψ : FreeAlg K m →ₐ[K] FreeAlg K m) : InLPlus (pullFunc Φ Ψ) := by
  unfold InLPlus
  rw [pullFunc_apply, map_one]
  exact hΦ

/-- Single-letter evaluation functional `ℓ_θ` (`Definition 3.0(1)`). -/
@[expose] def ell (θ : Fin (m + 1) → K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    match FreeMonoid.toList w with
    | [none] => 1
    | [some j] => θ j
    | _ => 0

@[simp] lemma ell_one (θ : Fin (m + 1) → K) : ell θ 1 = 0 := by
  simp [ell]

lemma ell_inLPlus (θ : Fin (m + 1) → K) : InLPlus (ell θ) := ell_one θ

@[simp] lemma ell_genX (θ : Fin (m + 1) → K) : ell θ (genX K m) = 1 := by
  change ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of none)) = 1
  simp [ell]

@[simp] lemma ell_genTau (θ : Fin (m + 1) → K) (j : Fin (m + 1)) :
    ell θ (genTau K j) = θ j := by
  change ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j))) = θ j
  simp [ell]

lemma ell_of_wordLen_ne_one (θ : Fin (m + 1) → K) {w : Word m} (hw : wordLen w ≠ 1) :
    ell θ (MonoidAlgebra.of K (Word m) w) = 0 := by
  rw [ell, evalFunc_of]
  change wordLen w ≠ 1 at hw
  unfold wordLen at hw
  rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s', rest⟩⟩
  · rfl
  · rw [hL] at hw; simp at hw
  · cases s <;> rfl

lemma ell_eq_zero_of_inAugPow_two (θ : Fin (m + 1) → K) {Q : FreeAlg K m}
    (hQ : InAugPow 2 Q) : ell θ Q = 0 := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single Q, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hcu : Q.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
  have hu2 : 2 ≤ wordLen u := by
    by_contra hlt
    exact hcu (hQ u (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul,
    ell_of_wordLen_ne_one θ (by omega), smul_zero]

/-- Exact Shift Law (`Definition 3.0(1)`): `ℓ_θ ∘ Σ_ψ = ℓ_{θ + ψ}`. -/
@[simp] theorem ell_comp_sigmaAut (θ ψ : Fin (m + 1) → K) :
    pullFunc (ell θ) (sigmaAut ψ).hom = ell (θ + ψ) := by
  refine linearFunc_ext fun w => ?_
  rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s', rest⟩⟩
  · have hw : w = 1 := FreeMonoid.ext_iff.mpr (by simpa using hL)
    subst hw
    rw [pullFunc_apply, map_one, map_one, ell_one, ell_one]
  · have hw : w = FreeMonoid.of s := FreeMonoid.ext_iff.mpr (by simpa using hL)
    subst hw
    cases s with
    | none =>
      change (ell θ) ((sigmaAut ψ).hom (genX K m)) = ell (θ + ψ) (genX K m)
      simp [sigmaAut]
    | some j =>
      change (ell θ) ((sigmaAut ψ).hom (genTau K j)) = ell (θ + ψ) (genTau K j)
      simp [sigmaAut]
  · have hw2 : 2 ≤ wordLen w := by
      unfold wordLen
      rw [hL]; simp
    have hsig2 : InAugPow 2 ((sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) w)) :=
      inAugPow_mono hw2 (algHom_word_inAugPow (by simp [sigmaAut, inAugPow_genX])
        (sigmaAut_inAugPow_one ψ) w)
    rw [pullFunc_apply, ell_eq_zero_of_inAugPow_two θ hsig2,
      ell_of_wordLen_ne_one (θ + ψ) (by omega)]

/-- Inhomogeneous concatenation tensor product `Φ ⊗ Ψ` (`Definition 3.0(2)`). -/
@[expose] def ctensor (Φ Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    let L := FreeMonoid.toList w
    ∑ t ∈ Finset.Ico 1 L.length,
      Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
        Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t)))

/-- Defining evaluation formula for `ctensor Φ Ψ` on basis words `w`. -/
lemma ctensor_of (Φ Ψ : FreeAlg K m →ₗ[K] K) (w : Word m) :
    ctensor Φ Ψ (MonoidAlgebra.of K (Word m) w) =
      let L := FreeMonoid.toList w
      ∑ t ∈ Finset.Ico 1 L.length,
        Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
          Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t))) :=
  evalFunc_of _ w

/-- Full coalgebra convolution summing over `0 ≤ t ≤ |w|` (coincides with `ctensor` on `ℒ_+`). -/
private def ctensorFull (Φ Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    let L := FreeMonoid.toList w
    ∑ t ∈ Finset.range (L.length + 1),
      Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
        Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t)))

@[simp] lemma ctensor_one (Φ Ψ : FreeAlg K m →ₗ[K] K) : ctensor Φ Ψ 1 = 0 := by
  simp [ctensor]

lemma ctensor_inLPlus (Φ Ψ : FreeAlg K m →ₗ[K] K) : InLPlus (ctensor Φ Ψ) :=
  ctensor_one Φ Ψ

@[simp] private lemma ctensorFull_one (Φ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorFull Φ Ψ 1 = Φ 1 * Ψ 1 := by
  simp [ctensorFull, ← MonoidAlgebra.one_def]

private lemma ctensor_eq_ctensorFull {Φ Ψ : FreeAlg K m →ₗ[K] K}
    (hΦ : InLPlus Φ) (hΨ : InLPlus Ψ) : ctensor Φ Ψ = ctensorFull Φ Ψ := by
  refine linearFunc_ext fun w => ?_
  simp only [ctensor, ctensorFull, evalFunc_of]
  set L := FreeMonoid.toList w
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · rw [h0]
    simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, List.take_zero, FreeMonoid.ofList_nil]
    change 0 = Φ 1 * Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop 0)))
    rw [hΦ, zero_mul]
  · rw [Finset.sum_range_succ, List.drop_length, FreeMonoid.ofList_nil]
    change _ = (∑ x ∈ Finset.range L.length, _) + _ * Ψ 1
    rw [hΨ, mul_zero, add_zero]
    obtain ⟨d, hd⟩ : ∃ d, L.length = d + 1 := ⟨L.length - 1, (Nat.sub_add_cancel hpos).symm⟩
    rw [hd, Finset.sum_range_succ', List.take_zero, FreeMonoid.ofList_nil]
    change _ = ∑ k ∈ Finset.range d, _ + Φ 1 * _
    rw [hΦ, zero_mul, add_zero]
    symm
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ _ k₂ _ h; omega
    · intro t ht
      rw [Finset.mem_Ico] at ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl

private lemma ctensorFull_cons (Φ Ψ : FreeAlg K m →ₗ[K] K) (s : Sym m) (ws : Word m) :
    ctensorFull Φ Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) =
      Φ 1 * Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) +
      ctensorFull (leftMulFunc Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) Ψ
        (MonoidAlgebra.of K (Word m) ws) := by
  simp only [ctensorFull, evalFunc_of, FreeMonoid.toList_of_mul]
  rw [List.length_cons, Finset.sum_range_succ', List.take_zero, List.drop_zero,
    FreeMonoid.ofList_nil, FreeMonoid.ofList_cons, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [List.take_succ_cons, List.drop_succ_cons, FreeMonoid.ofList_cons, map_mul,
    leftMulFunc_apply]

private lemma ctensorFull_add_left (Φ₁ Φ₂ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorFull (Φ₁ + Φ₂) Ψ = ctensorFull Φ₁ Ψ + ctensorFull Φ₂ Ψ := by
  refine linearFunc_ext fun w => ?_
  simp [ctensorFull, add_mul, Finset.sum_add_distrib]

private lemma ctensorFull_smul_left (c : K) (Φ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorFull (c • Φ) Ψ = c • ctensorFull Φ Ψ := by
  refine linearFunc_ext fun w => ?_
  simp only [ctensorFull, LinearMap.smul_apply, evalFunc_of, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

private lemma ctensorFull_assoc (Φ₁ Φ₂ Φ₃ : FreeAlg K m →ₗ[K] K) :
    ctensorFull (ctensorFull Φ₁ Φ₂) Φ₃ = ctensorFull Φ₁ (ctensorFull Φ₂ Φ₃) := by
  refine linearFunc_ext fun w => ?_
  induction w using FreeMonoid.mulRecOn generalizing Φ₁ with
  | one =>
    change ctensorFull (ctensorFull Φ₁ Φ₂) Φ₃ 1 = ctensorFull Φ₁ (ctensorFull Φ₂ Φ₃) 1
    simp [mul_assoc]
  | of_mul s ws ih =>
    rw [ctensorFull_cons, ctensorFull_cons, ctensorFull_cons]
    have hleft : leftMulFunc (ctensorFull Φ₁ Φ₂) (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) =
        (Φ₁ 1) • leftMulFunc Φ₂ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) +
        ctensorFull (leftMulFunc Φ₁ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) Φ₂ := by
      refine linearFunc_ext fun u => ?_
      simp only [leftMulFunc_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ← map_mul, ctensorFull_cons]
    rw [hleft, ctensorFull_add_left, ctensorFull_smul_left]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ctensorFull_one]
    rw [ih (leftMulFunc Φ₁ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)))]
    ring

/-- Associativity of `ctensor` on `ℒ_+` (`Definition 3.0(2)`). -/
theorem ctensor_assoc {Φ₁ Φ₂ Φ₃ : FreeAlg K m →ₗ[K] K}
    (h₁ : InLPlus Φ₁) (h₂ : InLPlus Φ₂) (h₃ : InLPlus Φ₃) :
    ctensor (ctensor Φ₁ Φ₂) Φ₃ = ctensor Φ₁ (ctensor Φ₂ Φ₃) := by
  rw [ctensor_eq_ctensorFull (ctensor_inLPlus _ _) h₃, ctensor_eq_ctensorFull h₁ h₂,
    ctensor_eq_ctensorFull h₁ (ctensor_inLPlus _ _), ctensor_eq_ctensorFull h₂ h₃]
  exact ctensorFull_assoc Φ₁ Φ₂ Φ₃

private lemma ctensor_of_wordLen_le_one (Φ Ψ : FreeAlg K m →ₗ[K] K) {w : Word m}
    (hw : wordLen w ≤ 1) : ctensor Φ Ψ (MonoidAlgebra.of K (Word m) w) = 0 := by
  simp only [ctensor, evalFunc_of]
  have hL : (FreeMonoid.toList w).length ≤ 1 := hw
  rw [Finset.Ico_eq_empty_of_le hL, Finset.sum_empty]

/-- Left-factorization `(ℓ_θ ⊗ Ψ)(a * Q) = ℓ_θ(a) * Ψ(Q)` for single-letter `a`, `Ψ ∈ ℒ_+`. -/
lemma ctensor_ell_of_mul (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    (s : Sym m) (Q : FreeAlg K m) :
    ctensor (ell θ) Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s) * Q) =
      ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) * Ψ Q := by
  have heq : leftMulFunc (ctensor (ell θ) Ψ) (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) =
      ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) • Ψ := by
    refine linearFunc_ext fun ws => ?_
    simp only [leftMulFunc_apply, LinearMap.smul_apply, smul_eq_mul, ← map_mul]
    rw [ctensor_eq_ctensorFull (ell_inLPlus θ) hΨ, ctensorFull_cons, ell_one, zero_mul, zero_add]
    cases ws using FreeMonoid.mulCasesOn with
    | one =>
      change ctensorFull _ Ψ 1 = _ * Ψ 1
      rw [ctensorFull_one, hΨ, mul_zero, mul_zero]
    | of_mul s' rest =>
      simp only [ctensorFull, evalFunc_of]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t _ ht0
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        have hlen : wordLen (FreeMonoid.of s *
            FreeMonoid.ofList
              ((FreeMonoid.toList (FreeMonoid.of s' * rest)).take (r + 1))) ≠ 1 := by
          unfold wordLen
          simp
        simp only [leftMulFunc_apply, ← map_mul]
        rw [ell_of_wordLen_ne_one θ hlen, zero_mul]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  exact DFunLike.congr_fun heq Q

lemma ctensor_ell_genX_mul (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    (Q : FreeAlg K m) :
    ctensor (ell θ) Ψ (genX K m * Q) = Ψ Q := by
  have h := ctensor_ell_of_mul θ hΨ none Q
  change ctensor (ell θ) Ψ (genX K m * Q) = ell θ (genX K m) * Ψ Q at h
  rw [h, ell_genX, one_mul]

private lemma ctensor_ell_lin_mul (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    (j : Fin (m + 1)) (c : K) (Q : FreeAlg K m) :
    ctensor (ell θ) Ψ ((genTau K j + c • genX K m) * Q) =
      (θ j + c) * Ψ Q := by
  rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  have h1 := ctensor_ell_of_mul θ hΨ (some j) Q
  have h2 := ctensor_ell_of_mul θ hΨ none Q
  change ctensor (ell θ) Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j)) * Q) +
    c * ctensor (ell θ) Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of none) * Q) = _
  rw [h1, h2]
  change ell θ (genTau K j) * Ψ Q + c * (ell θ (genX K m) * Ψ Q) = _
  rw [ell_genTau, ell_genX]
  ring

/-- Right-factorization `(Φ ⊗ ℓ_θ)(P * a) = Φ(P) * ℓ_θ(a)` for `Φ ∈ ℒ_+`, single-letter `a`. -/
lemma ctensor_mul_ell_of {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ) (θ : Fin (m + 1) → K)
    (P : FreeAlg K m) (s : Sym m) :
    ctensor Φ (ell θ) (P * MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) =
      Φ P * ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) := by
  let os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
  let R1 : FreeAlg K m →ₗ[K] K :=
    { toFun := fun Q => ctensor Φ (ell θ) (Q * os)
      map_add' := fun A B => by rw [add_mul, map_add]
      map_smul' := fun r A => by rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
  let R2 : FreeAlg K m →ₗ[K] K :=
    { toFun := fun Q => Φ Q * ell θ os
      map_add' := fun A B => by rw [map_add, add_mul]
      map_smul' := fun r A => by
        rw [map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_assoc] }
  have heq : R1 = R2 := by
    refine linearFunc_ext fun w => ?_
    change ctensor Φ (ell θ) (MonoidAlgebra.of K (Word m) w * os) =
      Φ (MonoidAlgebra.of K (Word m) w) * ell θ os
    dsimp only [os]
    rw [← (MonoidAlgebra.of K (Word m)).map_mul, ctensor, evalFunc_of]
    set L := FreeMonoid.toList w
    change (∑ t ∈ Finset.Ico 1 (FreeMonoid.toList (w * FreeMonoid.of s)).length,
      Φ (MonoidAlgebra.of K (Word m)
          (FreeMonoid.ofList ((FreeMonoid.toList (w * FreeMonoid.of s)).take t))) *
        ell θ (MonoidAlgebra.of K (Word m)
          (FreeMonoid.ofList ((FreeMonoid.toList (w * FreeMonoid.of s)).drop t)))) =
      Φ (MonoidAlgebra.of K (Word m) w) * ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))
    have hLw : FreeMonoid.toList (w * FreeMonoid.of s) = L ++ [s] := rfl
    rw [hLw, List.length_append, List.length_singleton]
    rcases Nat.eq_zero_or_pos L.length with h0 | hpos
    · have hw : w = 1 := FreeMonoid.ext_iff.mpr (List.length_eq_zero_iff.mp h0)
      subst hw
      change ∑ t ∈ Finset.Ico 1 1, _ = Φ 1 * _
      rw [Finset.Ico_self, Finset.sum_empty, hΦ, zero_mul]
    · rw [Finset.sum_eq_single L.length]
      · have htake : (L ++ [s]).take L.length = L := List.take_left
        have hdrop : (L ++ [s]).drop L.length = [s] := List.drop_left
        rw [htake, hdrop, FreeMonoid.ofList_toList, FreeMonoid.ofList_singleton]
      · intro t ht hne
        rw [Finset.mem_Ico] at ht
        have hdrop_len : wordLen (FreeMonoid.ofList ((L ++ [s]).drop t)) ≠ 1 := by
          unfold wordLen
          rw [FreeMonoid.toList_ofList, List.length_drop, List.length_append, List.length_singleton]
          omega
        rw [ell_of_wordLen_ne_one θ hdrop_len, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_Ico.mpr ⟨hpos, Nat.lt_succ_self _⟩)).elim
  exact DFunLike.congr_fun heq P

private lemma ctensor_mul_ell_lin {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ) (θ : Fin (m + 1) → K)
    (P : FreeAlg K m) (j : Fin (m + 1)) (c : K) :
    ctensor Φ (ell θ) (P * (genTau K j + c • genX K m)) =
      Φ P * (θ j + c) := by
  rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  have h1 := ctensor_mul_ell_of hΦ θ P (some j)
  have h2 := ctensor_mul_ell_of hΦ θ P none
  change ctensor Φ (ell θ) (P * MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j))) +
    c * ctensor Φ (ell θ) (P * MonoidAlgebra.of K (Word m) (FreeMonoid.of none)) = _
  rw [h1, h2]
  change Φ P * ell θ (genTau K j) + c * (Φ P * ell θ (genX K m)) = _
  rw [ell_genTau, ell_genX]
  ring

/-! ### Exact Distributivity `(Φ ⊗ Ψ) ∘ Σ_ψ = (Φ ∘ Σ_ψ) ⊗ (Ψ ∘ Σ_ψ)` (`Definition 3.0(2)`) -/

/-- Homogeneous length-`d` predicate on `FreeAlg K m`. -/
private def InHomogLen (d : ℕ) (P : FreeAlg K m) : Prop :=
  ∀ w ∈ P.coeff.support, wordLen w = d

private lemma inHomogLen_single {w : Word m} (c : K) :
    InHomogLen (wordLen w) (MonoidAlgebra.single w c) := by
  classical
  intro u hu
  by_contra hne
  have : u ≠ w := fun h => hne (h ▸ rfl)
  rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
    Finsupp.single_eq_of_ne this] at hu
  exact hu rfl

private lemma inHomogLen_add {d : ℕ} {A B : FreeAlg K m}
    (hA : InHomogLen d A) (hB : InHomogLen d B) : InHomogLen d (A + B) := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact hA w h
  · exact hB w h

private lemma inHomogLen_smul {d : ℕ} (c : K) {A : FreeAlg K m} (hA : InHomogLen d A) :
    InHomogLen d (c • A) := by
  intro w hw
  have hw' : A.coeff w ≠ 0 := by
    intro h0
    rw [Finsupp.mem_support_iff] at hw
    apply hw
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, h0, mul_zero]
  exact hA w (Finsupp.mem_support_iff.mpr hw')

private lemma inHomogLen_mul {d₁ d₂ : ℕ} {A B : FreeAlg K m}
    (hA : InHomogLen d₁ A) (hB : InHomogLen d₂ B) : InHomogLen (d₁ + d₂) (A * B) := by
  classical
  intro w hw
  rw [MonoidAlgebra.mul_def, Finsupp.sum, MonoidAlgebra.coeff_sum] at hw
  obtain ⟨w₁, hw₁, hw'⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset Finsupp.support_finsetSum hw)
  rw [Finsupp.sum, MonoidAlgebra.coeff_sum] at hw'
  obtain ⟨w₂, hw₂, hw''⟩ :=
    Finset.mem_biUnion.mp (Finset.mem_of_subset Finsupp.support_finsetSum hw')
  have heq : w = w₁ * w₂ := by
    by_contra hne
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_eq_of_ne hne] at hw''
    exact hw'' rfl
  rw [heq, wordLen_mul, hA w₁ hw₁, hB w₂ hw₂]

private lemma sigmaAut_hom_inHomogLen (ψ : Fin (m + 1) → K) (w : Word m) :
    InHomogLen (wordLen w) ((sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) w)) := by
  induction w using FreeMonoid.mulRecOn with
  | one =>
    rw [map_one, map_one, MonoidAlgebra.one_def]
    exact inHomogLen_single (1 : K)
  | of_mul s ws ih =>
    rw [map_mul, map_mul, wordLen_mul, wordLen_of]
    have hX1 : InHomogLen 1 (genX K m) :=
      inHomogLen_single (m := m) (w := FreeMonoid.of none) (1 : K)
    have hs : InHomogLen 1 ((sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) := by
      cases s with
      | none =>
        change InHomogLen 1 ((sigmaAut ψ).hom (genX K m))
        rw [sigmaAut, mkEndo_genX]
        exact hX1
      | some j =>
        change InHomogLen 1 ((sigmaAut ψ).hom (genTau K j))
        simp only [sigmaAut, mkEndo_genTau]
        have hT1 : InHomogLen 1 (genTau K j) :=
          inHomogLen_single (m := m) (w := FreeMonoid.of (some j)) (1 : K)
        exact inHomogLen_add hT1 (inHomogLen_smul (ψ j) hX1)
    exact inHomogLen_mul hs ih

/-- Fixed-position cut functional `ctensorAt t Φ Ψ` (`evaluates cut at exact prefix length t`). -/
private def ctensorAt (t : ℕ) (Φ Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    let L := FreeMonoid.toList w
    if 0 < t ∧ t < L.length then
      Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
        Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t)))
    else 0

private lemma ctensor_eq_sum_ctensorAt_of_inHomogLen {d : ℕ} {P : FreeAlg K m} (hP : InHomogLen d P)
    (Φ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensor Φ Ψ P = ∑ t ∈ Finset.Ico 1 d, ctensorAt t Φ Ψ P := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single P]
  rw [map_finsuppSum, Finsupp.sum]
  have hrhs : ∑ t ∈ Finset.Ico 1 d, ctensorAt t Φ Ψ P =
      ∑ x ∈ P.coeff.support, ∑ t ∈ Finset.Ico 1 d,
        ctensorAt t Φ Ψ (MonoidAlgebra.single x (P.coeff x)) := by
    conv_lhs => enter [2, t]; rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, Finsupp.sum]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwd : (FreeMonoid.toList w).length = d := hP w hw
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul]
  simp_rw [map_smul, ← Finset.smul_sum]
  congr 1
  simp only [ctensor, ctensorAt, evalFunc_of, hwd]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Ico] at ht
  have hcond : 0 < t ∧ t < d := ⟨ht.1, ht.2⟩
  simp [hcond]

private lemma ctensorAt_mul_of_inHomogLen {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    {A B : FreeAlg K m} (hA : InHomogLen t A) (hB : InHomogLen q B)
    (Φ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorAt t Φ Ψ (A * B) = Φ A * Ψ B := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single A, ← MonoidAlgebra.sum_coeff_single B]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single A, ← MonoidAlgebra.sum_coeff_single B]
  simp only [Finsupp.sum]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    enter [2, u]
    rw [Finset.mul_sum, map_sum]
  conv_rhs =>
    rw [map_sum, map_sum, Finset.sum_mul]
    enter [2, u]
    rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have hut : (FreeMonoid.toList u).length = t := hA u hu
  have hvq : (FreeMonoid.toList v).length = q := hB v hv
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_eq_algebraMap_mul_of,
    MonoidAlgebra.single_eq_algebraMap_mul_of, MonoidAlgebra.single_eq_algebraMap_mul_of,
    ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
    map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [ctensorAt, evalFunc_of, FreeMonoid.toList_mul, List.length_append, hut, hvq]
  rw [ite_eq_left_iff.mpr fun h => (h ⟨ht, by omega⟩).elim,
    List.take_left' hut, List.drop_left' hut,
    FreeMonoid.ofList_toList, FreeMonoid.ofList_toList]
  ring

/-- Distributivity of `Σ_ψ` over `ctensor` (`Definition 3.0(2)`):
    `(Φ ⊗ Ψ) ∘ Σ_ψ = (Φ ∘ Σ_ψ) ⊗ (Ψ ∘ Σ_ψ)`. -/
theorem ctensor_comp_sigmaAut (Φ Ψ : FreeAlg K m →ₗ[K] K) (ψ : Fin (m + 1) → K) :
    pullFunc (ctensor Φ Ψ) (sigmaAut ψ).hom =
      ctensor (pullFunc Φ (sigmaAut ψ).hom) (pullFunc Ψ (sigmaAut ψ).hom) := by
  refine linearFunc_ext fun w => ?_
  rw [pullFunc_apply, ctensor_eq_sum_ctensorAt_of_inHomogLen (sigmaAut_hom_inHomogLen ψ w)]
  simp only [ctensor, evalFunc_of, pullFunc_apply]
  set L := FreeMonoid.toList w
  have hlen : wordLen w = L.length := rfl
  rw [hlen]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Ico] at ht
  set u := FreeMonoid.ofList (L.take t)
  set v := FreeMonoid.ofList (L.drop t)
  have huv : w = u * v := by
    apply FreeMonoid.ext_iff.mpr
    simp [u, v, L, List.take_append_drop]
  have hu_len : wordLen u = t := by
    unfold wordLen
    simp [u, Nat.le_of_lt ht.2]
  have hv_len : wordLen v = L.length - t := by
    unfold wordLen
    simp [v]
  conv_lhs => rw [huv, map_mul, map_mul]
  exact ctensorAt_mul_of_inHomogLen ht.1 (by omega)
    (hu_len ▸ sigmaAut_hom_inHomogLen ψ u) (hv_len ▸ sigmaAut_hom_inHomogLen ψ v) Φ Ψ

end ConcatenationTensorCalculus

/-! ### `Lemma 3.1` & `Lemma 3.2`: Left-Prefix Annihilation & Non-Straddling Pullback Identity -/

section NonStraddlingAndLeftPrefix
variable {K : Type*} [CommRing K] {m : ℕ}

/-- Recursive `X`-splitting representation of `(A ⊗ ℓ_0 ⊗ Ψ)` on `List (Sym m)`. -/
private def xSplitList (A Ψ : FreeAlg K m →ₗ[K] K) : List (Sym m) → K
  | [] => 0
  | none :: rest =>
      A 1 * Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList rest)) +
        xSplitList (leftMulFunc A (genX K m)) Ψ rest
  | some j :: rest =>
      xSplitList (leftMulFunc A (genTau K j)) Ψ rest

/-- Linear functional induced by `xSplitList A Ψ`. -/
private def xSplit (A Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w => xSplitList A Ψ (FreeMonoid.toList w)

@[simp] private lemma xSplit_one (A Ψ : FreeAlg K m →ₗ[K] K) : xSplit A Ψ 1 = 0 := by
  simp [xSplit, xSplitList]

private lemma ctensorFull_ell0_eq_xSplit (A : FreeAlg K m →ₗ[K] K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ : InLPlus Ψ) :
    ctensorFull A (ctensor (ell 0) Ψ) = xSplit A Ψ := by
  refine linearFunc_ext fun w => ?_
  induction w using FreeMonoid.mulRecOn generalizing A with
  | one =>
    change ctensorFull A (ctensor (ell 0) Ψ) 1 = xSplit A Ψ 1
    simp [ctensor_one]
  | of_mul s ws ih =>
    rw [ctensorFull_cons, ih]
    cases s with
    | none =>
      have h1 : ctensor (ell 0) Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of none * ws)) =
          Ψ (MonoidAlgebra.of K (Word m) ws) := by
        rw [map_mul]
        exact ctensor_ell_genX_mul 0 hΨ (MonoidAlgebra.of K (Word m) ws)
      rw [h1]
      simp [xSplit, xSplitList, genX]
    | some j =>
      have h0 : ctensor (ell 0) Ψ
          (MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j) * ws)) = 0 := by
        rw [map_mul, ctensor_ell_of_mul 0 hΨ (some j)]
        change ell 0 (genTau K j) * _ = 0
        simp
      rw [h0, mul_zero, zero_add]
      simp [xSplit, xSplitList, genTau]

private lemma ctensor_ell0_eq_xSplit {A Ψ : FreeAlg K m →ₗ[K] K}
    (hA : InLPlus A) (hΨ : InLPlus Ψ) :
    ctensor A (ctensor (ell 0) Ψ) = xSplit A Ψ := by
  rw [ctensor_eq_ctensorFull hA (ctensor_inLPlus _ _), ctensorFull_ell0_eq_xSplit A hΨ]

private lemma xSplit_genX_mul (A Ψ : FreeAlg K m →ₗ[K] K) (Q : FreeAlg K m) :
    xSplit A Ψ (genX K m * Q) = A 1 * Ψ Q + xSplit (leftMulFunc A (genX K m)) Ψ Q := by
  have heq : leftMulFunc (xSplit A Ψ) (genX K m) =
      (A 1) • Ψ + xSplit (leftMulFunc A (genX K m)) Ψ := by
    refine linearFunc_ext fun ws => ?_
    simp [leftMulFunc_apply, genX, xSplit, xSplitList]
  exact DFunLike.congr_fun heq Q

private lemma xSplit_pureTau_word_mul (A Ψ : FreeAlg K m →ₗ[K] K) {u : Word m}
    (hu : (none : Sym m) ∉ FreeMonoid.toList u) (Q : FreeAlg K m) :
    xSplit A Ψ (MonoidAlgebra.of K (Word m) u * Q) =
      xSplit (leftMulFunc A (MonoidAlgebra.of K (Word m) u)) Ψ Q := by
  induction u using FreeMonoid.mulRecOn generalizing A with
  | one => rw [map_one, one_mul, leftMulFunc_one]
  | of_mul s us ih =>
    rw [FreeMonoid.toList_of_mul, List.mem_cons, not_or] at hu
    cases s with
    | none => exact (hu.1 rfl).elim
    | some j =>
      have hstep : leftMulFunc (xSplit A Ψ) (genTau K j) =
          xSplit (leftMulFunc A (genTau K j)) Ψ := by
        refine linearFunc_ext fun ws => ?_
        simp [leftMulFunc_apply, genTau, xSplit, xSplitList]
      have h1 := DFunLike.congr_fun hstep (MonoidAlgebra.of K (Word m) us * Q)
      simp only [leftMulFunc_apply] at h1
      have hmul : MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j) * us) * Q =
          genTau K j * (MonoidAlgebra.of K (Word m) us * Q) := by
        rw [(MonoidAlgebra.of K (Word m)).map_mul, mul_assoc]
        rfl
      rw [hmul, h1, ih (leftMulFunc A (genTau K j)) hu.2, leftMulFunc_mul]
      have hgen : genTau K j * MonoidAlgebra.of K (Word m) us =
          MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j) * us) :=
        ((MonoidAlgebra.of K (Word m)).map_mul (FreeMonoid.of (some j)) us).symm
      rw [hgen]

private lemma xSplit_zero_left {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) :
    xSplit 0 Ψ = 0 := by
  rw [← ctensorFull_ell0_eq_xSplit 0 hΨ]
  refine linearFunc_ext fun w => ?_
  simp [ctensorFull]

private lemma xSplit_add_left (A₁ A₂ : FreeAlg K m →ₗ[K] K)
    {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) :
    xSplit (A₁ + A₂) Ψ = xSplit A₁ Ψ + xSplit A₂ Ψ := by
  rw [← ctensorFull_ell0_eq_xSplit _ hΨ, ← ctensorFull_ell0_eq_xSplit _ hΨ,
    ← ctensorFull_ell0_eq_xSplit _ hΨ, ctensorFull_add_left]

private lemma xSplit_smul_left (c : K) (A : FreeAlg K m →ₗ[K] K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ : InLPlus Ψ) :
    xSplit (c • A) Ψ = c • xSplit A Ψ := by
  rw [← ctensorFull_ell0_eq_xSplit _ hΨ, ← ctensorFull_ell0_eq_xSplit _ hΨ, ctensorFull_smul_left]

private lemma leftMulFunc_zero (A : FreeAlg K m →ₗ[K] K) : leftMulFunc A 0 = 0 := by
  ext Q; simp

private lemma leftMulFunc_add (A : FreeAlg K m →ₗ[K] K) (P₁ P₂ : FreeAlg K m) :
    leftMulFunc A (P₁ + P₂) = leftMulFunc A P₁ + leftMulFunc A P₂ := by
  ext Q; simp [add_mul]

private lemma leftMulFunc_smul (A : FreeAlg K m →ₗ[K] K) (c : K) (P : FreeAlg K m) :
    leftMulFunc A (c • P) = c • leftMulFunc A P := by
  ext Q; simp

private lemma xSplit_sum_leftMulFunc {ι : Type*} (s : Finset ι) (A : FreeAlg K m →ₗ[K] K)
    {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) (f : ι → FreeAlg K m) (Q : FreeAlg K m) :
    xSplit (leftMulFunc A (∑ i ∈ s, f i)) Ψ Q =
      ∑ i ∈ s, xSplit (leftMulFunc A (f i)) Ψ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftMulFunc_zero, xSplit_zero_left hΨ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, leftMulFunc_add, xSplit_add_left _ _ hΨ, LinearMap.add_apply,
      Finset.sum_insert ha, ih]

private lemma xSplit_isPureTau_mul (A : FreeAlg K m →ₗ[K] K)
    {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    {P : FreeAlg K m} (hP : IsPureTau P) (Q : FreeAlg K m) :
    xSplit A Ψ (P * Q) = xSplit (leftMulFunc A P) Ψ Q := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single P]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single P]
  rw [Finsupp.sum, Finset.sum_mul, map_sum, xSplit_sum_leftMulFunc _ A hΨ]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hnu : (none : Sym m) ∉ FreeMonoid.toList u := hP u hu
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, smul_mul_assoc, map_smul,
    leftMulFunc_smul, xSplit_smul_left _ _ hΨ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    xSplit_pureTau_word_mul A Ψ hnu Q]

/-- Pure-`τ` vanishing: `(A ⊗ ℓ_0 ⊗ Ψ)(h) = 0` for all `A, Ψ ∈ ℒ_+` and pure-`τ` `h`. -/
private lemma ctensor_ell0_annihilates_isPureTau {A Ψ : FreeAlg K m →ₗ[K] K}
    (hA : InLPlus A) (hΨ : InLPlus Ψ) {h : FreeAlg K m} (hh : IsPureTau h) :
    ctensor A (ctensor (ell 0) Ψ) h = 0 := by
  rw [ctensor_ell0_eq_xSplit hA hΨ, ← mul_one h, xSplit_isPureTau_mul A hΨ hh, xSplit_one]

/-- **`Lemma 3.1` (Universal Left-Prefix Annihilation Law):**
    For any `φ₂ : Fin (m + 1) → K`, unipotent pure-`τ` automorphism `Ĝ₂`, and `Θ ∈ ℒ_+`,
    `Ω := ℓ_{-φ₂} ⊗ ℓ_0 ⊗ Θ` vanishes on `h` and on `Ĝ₂(Σ_{φ₂}(h))` for every `h ∈ 𝔪_τ`. -/
theorem lemma_3_1_left_prefix_annihilation (φ₂ : Fin (m + 1) → K)
    {G₂ : FreeAut K m} (hG₂ : IsUnipotentAut G₂)
    {Θ : FreeAlg K m →ₗ[K] K} (hΘ : InLPlus Θ)
    {h : FreeAlg K m} (hPure : IsPureTau h) (hAug1 : InAugPow 1 h) :
    let Ω := ctensor (ell (-φ₂)) (ctensor (ell 0) Θ)
    Ω h = 0 ∧ Ω (G₂.hom ((sigmaAut φ₂).hom h)) = 0 := by
  intro Ω
  refine ⟨ctensor_ell0_annihilates_isPureTau (ell_inLPlus _) hΘ hPure, ?_⟩
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single h]
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hcw : h.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hnw : (none : Sym m) ∉ FreeMonoid.toList w := hPure w hw
  have hw1 : 1 ≤ wordLen w := by
    by_contra hlt
    exact hcw (hAug1 w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, map_smul, map_smul,
    smul_eq_mul]
  cases w using FreeMonoid.mulCasesOn with
  | one => simp at hw1
  | of_mul s ws =>
    rw [FreeMonoid.toList_of_mul, List.mem_cons, not_or] at hnw
    cases s with
    | none => exact (hnw.1 rfl).elim
    | some j =>
      set W_right := G₂.hom ((sigmaAut φ₂).hom (MonoidAlgebra.of K (Word m) ws))
      set g₂ := G₂.hom (genTau K j) - genTau K j
      have hexp : G₂.hom ((sigmaAut φ₂).hom (MonoidAlgebra.of K (Word m)
          (FreeMonoid.of (some j) * ws))) =
          (genTau K j + (φ₂ j) • genX K m) * W_right + g₂ * W_right := by
        rw [map_mul, map_mul, map_mul]
        change G₂.hom ((sigmaAut φ₂).hom (genTau K j)) * W_right = _
        have h1 : G₂.hom ((sigmaAut φ₂).hom (genTau K j)) =
            (genTau K j + (φ₂ j) • genX K m) + g₂ := by
          simp only [sigmaAut, mkEndo_genTau, map_add, map_smul, G₂.hom_X, g₂]
          abel
        rw [h1, add_mul]
      rw [hexp, map_add]
      have hterm1 : Ω ((genTau K j + (φ₂ j) • genX K m) * W_right) = 0 := by
        change ctensor (ell (-φ₂)) (ctensor (ell 0) Θ)
          ((genTau K j + (φ₂ j) • genX K m) * W_right) = 0
        rw [ctensor_ell_lin_mul (-φ₂) (ctensor_inLPlus _ _) j (φ₂ j) W_right]
        simp
      have hterm2 : Ω (g₂ * W_right) = 0 := by
        have hgPure : IsPureTau g₂ := isPureTau_sub (hG₂.1.1 j) (isPureTau_genTau j)
        have hgAug2 : InAugPow 2 g₂ := hG₂.2 j
        rw [← MonoidAlgebra.sum_coeff_single g₂, Finsupp.sum, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hcu : g₂.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
        have hnu : (none : Sym m) ∉ FreeMonoid.toList u := hgPure u hu
        have hu2 : 2 ≤ wordLen u := by
          by_contra hlt
          exact hcu (hgAug2 u (Nat.lt_of_not_le hlt))
        rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, smul_mul_assoc,
          map_smul, smul_eq_mul]
        cases u using FreeMonoid.mulCasesOn with
        | one => simp at hu2
        | of_mul s₁ u₁ =>
          cases u₁ using FreeMonoid.mulCasesOn with
          | one => simp [wordLen_of] at hu2
          | of_mul s₂ u₂ =>
            rw [FreeMonoid.toList_of_mul, FreeMonoid.toList_of_mul, List.mem_cons,
              List.mem_cons, not_or, not_or] at hnu
            cases s₁ with
            | none => exact (hnu.1 rfl).elim
            | some i₁ =>
              cases s₂ with
              | none => exact (hnu.2.1 rfl).elim
              | some i₂ =>
                have hof_u : MonoidAlgebra.of K (Word m)
                    (FreeMonoid.of (some i₁) * (FreeMonoid.of (some i₂) * u₂)) * W_right =
                    MonoidAlgebra.of K (Word m) (FreeMonoid.of (some i₁)) *
                      (MonoidAlgebra.of K (Word m) (FreeMonoid.of (some i₂)) *
                        (MonoidAlgebra.of K (Word m) u₂ * W_right)) := by
                  rw [(MonoidAlgebra.of K (Word m)).map_mul, (MonoidAlgebra.of K (Word m)).map_mul,
                    mul_assoc, mul_assoc]
                dsimp only [Ω]
                rw [hof_u, ctensor_ell_of_mul (-φ₂) (ctensor_inLPlus _ _),
                  ctensor_ell_of_mul 0 hΘ (some i₂)]
                change _ * (_ * (ell 0 (genTau K i₂) * _)) = 0
                simp
      rw [hterm1, hterm2, add_zero, mul_zero]

private lemma xSplit_pullback_pureTauAut {G : FreeAut K m} (hG : IsPureTauAut G)
    {Ξ : FreeAlg K m →ₗ[K] K} (hΞ : InLPlus Ξ) (A : FreeAlg K m →ₗ[K] K) (w : Word m) :
    xSplit A (pullFunc Ξ G.inv) (G.hom (MonoidAlgebra.of K (Word m) w)) =
      xSplit (pullFunc A G.hom) Ξ (MonoidAlgebra.of K (Word m) w) := by
  have hΨ : InLPlus (pullFunc Ξ G.inv) := pullFunc_inLPlus hΞ G.inv
  induction w using FreeMonoid.mulRecOn generalizing A with
  | one => rw [map_one, map_one, xSplit_one, xSplit_one]
  | of_mul s ws ih =>
    rw [map_mul, map_mul]
    cases s with
    | none =>
      change xSplit A (pullFunc Ξ G.inv)
          (G.hom (genX K m) * G.hom (MonoidAlgebra.of K (Word m) ws)) =
        xSplit (pullFunc A G.hom) Ξ (genX K m * MonoidAlgebra.of K (Word m) ws)
      rw [G.hom_X, xSplit_genX_mul, xSplit_genX_mul, pullFunc_apply, G.inv_hom_apply,
        ih (leftMulFunc A (genX K m))]
      have hcomm : pullFunc (leftMulFunc A (genX K m)) G.hom =
          leftMulFunc (pullFunc A G.hom) (genX K m) := by
        ext Q; simp [G.hom_X]
      rw [hcomm]
      simp
    | some j =>
      change xSplit A (pullFunc Ξ G.inv)
          (G.hom (genTau K j) * G.hom (MonoidAlgebra.of K (Word m) ws)) =
        xSplit (pullFunc A G.hom) Ξ (genTau K j * MonoidAlgebra.of K (Word m) ws)
      rw [xSplit_isPureTau_mul A hΨ (hG.1 j),
        xSplit_isPureTau_mul (pullFunc A G.hom) hΞ (isPureTau_genTau j),
        ih (leftMulFunc A (G.hom (genTau K j)))]
      have hcomm : pullFunc (leftMulFunc A (G.hom (genTau K j))) G.hom =
          leftMulFunc (pullFunc A G.hom) (genTau K j) := by
        ext Q; simp [map_mul]
      rw [hcomm]

/-- **`Lemma 3.2` (The Non-Straddling Pullback Identity):**
    For any unipotent pure-`τ` automorphism `Ĝ`, `Φ_pre ∈ ℒ_+`, and `Ξ ∈ ℒ_+`, setting
    `Ψ̃ := Ξ ∘ Ĝ⁻¹`, we have `((Φ_pre ⊗ ℓ_0 ⊗ Ψ̃) ∘ Ĝ) = (Φ_pre ∘ Ĝ) ⊗ ℓ_0 ⊗ Ξ`
    on all of `FreeAlg K m`. -/
theorem lemma_3_2_non_straddling_pullback {G : FreeAut K m} (hG : IsUnipotentAut G)
    {Φ_pre Ξ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ_pre) (hΞ : InLPlus Ξ) :
    pullFunc (ctensor Φ_pre (ctensor (ell 0) (pullFunc Ξ G.inv))) G.hom =
      ctensor (pullFunc Φ_pre G.hom) (ctensor (ell 0) Ξ) := by
  have hΨ : InLPlus (pullFunc Ξ G.inv) := pullFunc_inLPlus hΞ G.inv
  have hΦG : InLPlus (pullFunc Φ_pre G.hom) := pullFunc_inLPlus hΦ G.hom
  rw [ctensor_ell0_eq_xSplit hΦ hΨ, ctensor_ell0_eq_xSplit hΦG hΞ]
  exact linearFunc_ext (xSplit_pullback_pureTauAut hG.1 hΞ Φ_pre)

end NonStraddlingAndLeftPrefix

/-! ### `Lemma 4.1` & `Theorem 34.2`: Recursive Right-Chain Annihilator & Closed-Form `Ω_k^{(5)}` -/

section RecursiveRightChainAndOmega5
variable {K : Type*} [CommRing K] {m : ℕ}

lemma pow_genX_eq_of_replicate : ∀ k : ℕ,
    (genX K m) ^ k = MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (List.replicate k none))
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', pow_genX_eq_of_replicate k, genX, ← map_mul,
      List.replicate_succ, FreeMonoid.ofList_cons]

/-- Recursive right-chain functional `Ψ̃_{r+1}` (`0`-indexed: `r = 0` is `Ψ̃_1 = ℓ_{-α_0}`). -/
@[expose] def psiChain (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) :
    ℕ → (FreeAlg K m →ₗ[K] K)
  | 0 => ell (-α 0)
  | r + 1 =>
      pullFunc
        (ctensor (ell (-α (r + 1))) (pullFunc (psiChain α G r) (sigmaAut (-α (r + 1))).hom))
        (G (r + 1)).inv

/-- Forward right-chain operator `(G^{(r)} ∘ Σ_{α_r} ∘ ⋯ ∘ G^{(j)} ∘ Σ_{α_j})` (`0 ≤ j ≤ r`). -/
@[expose] def rightChain (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) (j : ℕ) :
    ℕ → (FreeAlg K m →ₐ[K] FreeAlg K m)
  | 0 => (G 0).hom.comp (sigmaAut (α 0)).hom
  | r + 1 =>
      if j = r + 1 then (G (r + 1)).hom.comp (sigmaAut (α (r + 1))).hom
      else ((G (r + 1)).hom.comp (sigmaAut (α (r + 1))).hom).comp (rightChain α G j r)

private lemma psiChain_inLPlus (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) :
    ∀ r : ℕ, InLPlus (psiChain α G r)
  | 0 => ell_inLPlus _
  | _ + 1 => pullFunc_inLPlus (ctensor_inLPlus _ _) _

lemma ctensor_ell_vanishes_on_augPow {θ : Fin (m + 1) → K} {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ0 : InLPlus Ψ) {q : ℕ} (hΨ : ∀ P : FreeAlg K m, InAugPow q P → Ψ P = 0)
    {P : FreeAlg K m} (hP : InAugPow (q + 1) P) :
    ctensor (ell θ) Ψ P = 0 := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hcw : P.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hwq : q + 1 ≤ wordLen w := by
    by_contra hlt
    exact hcw (hP w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, smul_eq_mul]
  cases w using FreeMonoid.mulCasesOn with
  | one => simp at hwq
  | of_mul s ws =>
    rw [wordLen_mul, wordLen_of] at hwq
    rw [(MonoidAlgebra.of K (Word m)).map_mul, ctensor_ell_of_mul θ hΨ0 s]
    have hws : InAugPow q (MonoidAlgebra.of K (Word m) ws) := by
      rw [MonoidAlgebra.of_apply]
      exact inAugPow_single (by omega)
    rw [hΨ _ hws, mul_zero, mul_zero]

lemma word_snoc_of_pos {w : Word m} (hw : 1 ≤ wordLen w) :
    ∃ (ws : Word m) (s : Sym m), w = ws * FreeMonoid.of s := by
  have hne : FreeMonoid.toList w ≠ [] := by
    intro h0
    unfold wordLen at hw
    rw [h0] at hw; simp at hw
  obtain ⟨last, init, hL⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
  refine ⟨FreeMonoid.ofList init.reverse, last, ?_⟩
  apply FreeMonoid.ext_iff.mpr
  have hrev := congrArg List.reverse hL
  rw [List.reverse_reverse, List.reverse_cons] at hrev
  simpa using hrev

private lemma word_snoc2_of_ge_two {w : Word m} (hw : 2 ≤ wordLen w) :
    ∃ (u : Word m) (s₁ s₂ : Sym m), w = u * FreeMonoid.of s₁ * FreeMonoid.of s₂ := by
  obtain ⟨w₁, s₂, rfl⟩ := word_snoc_of_pos (w := w) (by omega)
  rw [wordLen_mul, wordLen_of] at hw
  obtain ⟨u, s₁, rfl⟩ := word_snoc_of_pos (w := w₁) (by omega)
  exact ⟨u, s₁, s₂, rfl⟩

private lemma psiChain_vanishes_on_augPow (α : ℕ → (Fin (m + 1) → K))
    (G : ℕ → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r)) :
    ∀ (r : ℕ) (P : FreeAlg K m), InAugPow (r + 2) P → psiChain α G r P = 0
  | 0, P, hP => by
    rw [psiChain]
    exact ell_eq_zero_of_inAugPow_two _ hP
  | r + 1, P, hP => by
    rw [psiChain, pullFunc_apply]
    have hΨprev0 : InLPlus (pullFunc (psiChain α G r) (sigmaAut (-α (r + 1))).hom) :=
      pullFunc_inLPlus (psiChain_inLPlus α G r) _
    have hΨprev_van : ∀ Q : FreeAlg K m, InAugPow (r + 2) Q →
        pullFunc (psiChain α G r) (sigmaAut (-α (r + 1))).hom Q = 0 := fun Q hQ =>
      psiChain_vanishes_on_augPow α G hG r _
        (algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
          (sigmaAut_inAugPow_one _) hQ)
    have hGi1 := inv_inAugPow_one_of_hom (unipotentAut_inAugPow_one (hG (r + 1)))
    exact ctensor_ell_vanishes_on_augPow hΨprev0 hΨprev_van
      (algHom_preserves_inAugPow (by simpa [(G (r + 1)).inv_X] using inAugPow_genX) hGi1 hP)

private lemma psiChain_genX_pow (α : ℕ → (Fin (m + 1) → K))
    (G : ℕ → FreeAut K m) :
    ∀ (r d : ℕ), psiChain α G r ((genX K m) ^ d) = if d = r + 1 then 1 else 0
  | 0, d => by
    rcases d with _ | _ | d
    · simp [psiChain]
    · simp [psiChain]
    · have hlen : wordLen (FreeMonoid.ofList (List.replicate (d + 2) (none : Sym m))) ≠ 1 := by
        unfold wordLen; simp
      rw [psiChain, pow_genX_eq_of_replicate, ell_of_wordLen_ne_one _ hlen]
      simp
  | r + 1, d => by
    rw [psiChain, pullFunc_apply, map_pow, (G (r + 1)).inv_X]
    rcases d with _ | d
    · simp
    · have hΨprev0 : InLPlus (pullFunc (psiChain α G r) (sigmaAut (-α (r + 1))).hom) :=
        pullFunc_inLPlus (psiChain_inLPlus α G r) _
      rw [pow_succ', ctensor_ell_genX_mul (-α (r + 1)) hΨprev0,
        pullFunc_apply, map_pow, sigmaAut, mkEndo_genX,
        psiChain_genX_pow α G r d]
      simp only [Nat.add_right_cancel_iff]

private lemma psiChain_annihilates_zero_step (α₀ : Fin (m + 1) → K)
    {G₀ : FreeAut K m} (hG₀ : IsUnipotentAut G₀)
    {Φ_pre : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ_pre)
    {h : FreeAlg K m} (hPure : IsPureTau h) (hAug1 : InAugPow 1 h) :
    ctensor Φ_pre (ctensor (ell 0) (ell (-α₀))) (G₀.hom ((sigmaAut α₀).hom h)) = 0 := by
  rw [← ctensor_assoc hΦ (ell_inLPlus 0) (ell_inLPlus (-α₀))]
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single h]
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hcw : h.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hnw : (none : Sym m) ∉ FreeMonoid.toList w := hPure w hw
  have hw1 : 1 ≤ wordLen w := by
    by_contra hlt
    exact hcw (hAug1 w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def,
    map_smul, map_smul, map_smul, smul_eq_mul]
  obtain ⟨ws, s, rfl⟩ := word_snoc_of_pos hw1
  rw [FreeMonoid.toList_mul, List.mem_append, not_or] at hnw
  cases s with
  | none =>
    have : (none : Sym m) ∈ FreeMonoid.toList (FreeMonoid.of none) := by simp
    exact (hnw.2 this).elim
  | some i =>
    obtain ⟨W_left, hW_def⟩ : ∃ W_left,
        W_left = G₀.hom ((sigmaAut α₀).hom (MonoidAlgebra.of K (Word m) ws)) :=
      ⟨_, rfl⟩
    obtain ⟨g₀, hg₀_def⟩ : ∃ g₀, g₀ = G₀.hom (genTau K i) - genTau K i := ⟨_, rfl⟩
    have hexp : G₀.hom ((sigmaAut α₀).hom
        (MonoidAlgebra.of K (Word m) (ws * FreeMonoid.of (some i)))) =
        W_left * (genTau K i + (α₀ i) • genX K m) + W_left * g₀ := by
      rw [(MonoidAlgebra.of K (Word m)).map_mul, map_mul, map_mul, ← hW_def]
      have h1 : G₀.hom ((sigmaAut α₀).hom (genTau K i)) =
          (genTau K i + (α₀ i) • genX K m) + g₀ := by
        rw [hg₀_def]
        simp only [sigmaAut, mkEndo_genTau, map_add, map_smul, G₀.hom_X]
        abel
      change W_left * G₀.hom ((sigmaAut α₀).hom (genTau K i)) = _
      rw [h1, mul_add]
    rw [hexp, map_add]
    have hterm1 : ctensor (ctensor Φ_pre (ell 0)) (ell (-α₀))
        (W_left * (genTau K i + (α₀ i) • genX K m)) = 0 := by
      rw [ctensor_mul_ell_lin (ctensor_inLPlus _ _) (-α₀) W_left i (α₀ i)]
      simp
    have hterm2 : ctensor (ctensor Φ_pre (ell 0)) (ell (-α₀)) (W_left * g₀) = 0 := by
      have hgPure : IsPureTau g₀ := by
        rw [hg₀_def]; exact isPureTau_sub (hG₀.1.1 i) (isPureTau_genTau i)
      have hgAug2 : InAugPow 2 g₀ := by rw [hg₀_def]; exact hG₀.2 i
      rw [← MonoidAlgebra.sum_coeff_single g₀, Finsupp.sum, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hcu : g₀.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
      have hnu : (none : Sym m) ∉ FreeMonoid.toList u := hgPure u hu
      have hu2 : 2 ≤ wordLen u := by
        by_contra hlt
        exact hcu (hgAug2 u (Nat.lt_of_not_le hlt))
      rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, mul_smul_comm,
        map_smul, smul_eq_mul]
      obtain ⟨u_pre, s₁, s₂, rfl⟩ := word_snoc2_of_ge_two hu2
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.mem_append, List.mem_append,
        not_or, not_or] at hnu
      cases s₁ with
      | none => exact (hnu.1.2 (by simp)).elim
      | some i₁ =>
        cases s₂ with
        | none => exact (hnu.2 (by simp)).elim
        | some i₂ =>
          have hof_u : W_left * MonoidAlgebra.of K (Word m)
              (u_pre * FreeMonoid.of (some i₁) * FreeMonoid.of (some i₂)) =
              ((W_left * MonoidAlgebra.of K (Word m) u_pre) *
                MonoidAlgebra.of K (Word m) (FreeMonoid.of (some i₁))) *
                MonoidAlgebra.of K (Word m) (FreeMonoid.of (some i₂)) := by
            rw [(MonoidAlgebra.of K (Word m)).map_mul, (MonoidAlgebra.of K (Word m)).map_mul,
              ← mul_assoc, ← mul_assoc]
          rw [hof_u, ctensor_mul_ell_of (ctensor_inLPlus _ _) (-α₀),
            ctensor_mul_ell_of hΦ 0 _ (some i₁)]
          change _ * ((_ * ell 0 (genTau K i₁)) * _) = 0
          simp
    rw [hterm1, hterm2, add_zero, mul_zero]

private lemma psiChain_annihilates (α : ℕ → (Fin (m + 1) → K))
    (G : ℕ → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r)) :
    ∀ (r : ℕ) (Φ_pre : FreeAlg K m →ₗ[K] K), InLPlus Φ_pre →
      ∀ (h : FreeAlg K m), IsPureTau h → InAugPow 1 h →
        ctensor Φ_pre (ctensor (ell 0) (psiChain α G r)) h = 0 ∧
        ∀ j ≤ r, ctensor Φ_pre (ctensor (ell 0) (psiChain α G r))
          (rightChain α G j r h) = 0
  | 0, Φ_pre, hΦ, h, hPure, hAug1 => by
    refine ⟨ctensor_ell0_annihilates_isPureTau hΦ (ell_inLPlus _) hPure, ?_⟩
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rw [rightChain, psiChain, AlgHom.comp_apply]
    exact psiChain_annihilates_zero_step (α 0) (hG 0) hΦ hPure hAug1
  | r + 1, Φ_pre, hΦ, h, hPure, hAug1 => by
    refine ⟨ctensor_ell0_annihilates_isPureTau hΦ (psiChain_inLPlus α G (r + 1)) hPure, ?_⟩
    intro j hj
    obtain ⟨Ξ, hΞ_def⟩ : ∃ Ξ, Ξ = ctensor (ell (-α (r + 1)))
        (pullFunc (psiChain α G r) (sigmaAut (-α (r + 1))).hom) := ⟨_, rfl⟩
    have hΞ0 : InLPlus Ξ := by rw [hΞ_def]; exact ctensor_inLPlus _ _
    have hpsi_step : psiChain α G (r + 1) = pullFunc Ξ (G (r + 1)).inv := by
      rw [psiChain, ← hΞ_def]
    have hpullG : pullFunc (ctensor Φ_pre (ctensor (ell 0) (psiChain α G (r + 1))))
        (G (r + 1)).hom =
        ctensor (pullFunc Φ_pre (G (r + 1)).hom) (ctensor (ell 0) Ξ) := by
      rw [hpsi_step]
      exact lemma_3_2_non_straddling_pullback (hG (r + 1)) hΦ hΞ0
    have hΞ_sig : pullFunc Ξ (sigmaAut (α (r + 1))).hom =
        ctensor (ell 0) (psiChain α G r) := by
      rw [hΞ_def, ctensor_comp_sigmaAut, ell_comp_sigmaAut, neg_add_cancel,
        pullFunc_comp, sigmaAut_hom_comp_neg_self, pullFunc_id]
    obtain ⟨Φ'_pre, hΦ'_def⟩ : ∃ Φ'_pre, Φ'_pre =
        ctensor (pullFunc (pullFunc Φ_pre (G (r + 1)).hom)
          (sigmaAut (α (r + 1))).hom) (ell (α (r + 1))) := ⟨_, rfl⟩
    have hΦ' : InLPlus Φ'_pre := by rw [hΦ'_def]; exact ctensor_inLPlus _ _
    have hpullGSig : pullFunc (pullFunc (ctensor Φ_pre (ctensor (ell 0) (psiChain α G (r + 1))))
        (G (r + 1)).hom) (sigmaAut (α (r + 1))).hom =
        ctensor Φ'_pre (ctensor (ell 0) (psiChain α G r)) := by
      rw [hpullG, ctensor_comp_sigmaAut, ctensor_comp_sigmaAut, ell_comp_sigmaAut, zero_add,
        hΞ_sig, hΦ'_def,
        ← ctensor_assoc (pullFunc_inLPlus (pullFunc_inLPlus hΦ _) _)
          (ell_inLPlus _) (ctensor_inLPlus _ _)]
    have hIH := psiChain_annihilates α G hG r Φ'_pre hΦ' h hPure hAug1
    rw [rightChain]
    split_ifs with hj_top
    · rw [AlgHom.comp_apply]
      change pullFunc (pullFunc (ctensor Φ_pre (ctensor (ell 0) (psiChain α G (r + 1))))
        (G (r + 1)).hom) (sigmaAut (α (r + 1))).hom h = 0
      rw [hpullGSig]
      exact hIH.1
    · have hj_le : j ≤ r := by omega
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      change pullFunc (pullFunc (ctensor Φ_pre (ctensor (ell 0) (psiChain α G (r + 1))))
        (G (r + 1)).hom) (sigmaAut (α (r + 1))).hom (rightChain α G j r h) = 0
      rw [hpullGSig]
      exact hIH.2 j hj_le

/-- **`Lemma 4.1` (Recursive Right-Chain Dual Annihilator):**
    For all `r : ℕ` (`representing chain length R = r + 1 ≥ 1`):
    1. `Ψ̃_{r+1} ∈ ℒ_+`, vanishes on `𝔪^{r+2}`, and satisfies `Ψ̃_{r+1}(X^d) = δ_{d, r+1}`.
    2. For every `Φ_pre ∈ ℒ_+`, `Λ := Φ_pre ⊗ ℓ_0 ⊗ Ψ̃_{r+1}` vanishes on `h ∈ 𝔪_τ` and on
       `(G^{(r)} ∘ Σ_{α_r} ∘ ⋯ ∘ G^{(j)} ∘ Σ_{α_j})(h)` for all `0 ≤ j ≤ r`. -/
theorem lemma_4_1_recursive_right_chain (α : ℕ → (Fin (m + 1) → K))
    (G : ℕ → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r)) (r : ℕ) :
    InLPlus (psiChain α G r) ∧
    (∀ P : FreeAlg K m, InAugPow (r + 2) P → psiChain α G r P = 0) ∧
    (∀ d : ℕ, psiChain α G r ((genX K m) ^ d) = if d = r + 1 then 1 else 0) ∧
    (∀ (Φ_pre : FreeAlg K m →ₗ[K] K), InLPlus Φ_pre →
      ∀ (h : FreeAlg K m), IsPureTau h → InAugPow 1 h →
        ctensor Φ_pre (ctensor (ell 0) (psiChain α G r)) h = 0 ∧
        ∀ j ≤ r, ctensor Φ_pre (ctensor (ell 0) (psiChain α G r))
          (rightChain α G j r h) = 0) :=
  ⟨psiChain_inLPlus α G r, psiChain_vanishes_on_augPow α G hG r,
    psiChain_genX_pow α G r, psiChain_annihilates α G hG r⟩

/-- Iterated left tensor power `Φ^{⊗ n} ⊗ Ψ` (`n = 0` returns `Ψ`). -/
@[expose] def tensorLeftPow (Φ : FreeAlg K m →ₗ[K] K) :
    ℕ → (FreeAlg K m →ₗ[K] K) → (FreeAlg K m →ₗ[K] K)
  | 0, Ψ => Ψ
  | n + 1, Ψ => ctensor Φ (tensorLeftPow Φ n Ψ)

lemma tensorLeftPow_inLPlus {Φ Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) :
    ∀ n : ℕ, InLPlus (tensorLeftPow Φ n Ψ)
  | 0 => hΨ
  | _ + 1 => ctensor_inLPlus _ _

lemma tensorLeftPow_vanishes_on_augPow (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ0 : InLPlus Ψ) {q : ℕ} (hΨ : ∀ P : FreeAlg K m, InAugPow q P → Ψ P = 0) :
    ∀ (n : ℕ) {P : FreeAlg K m}, InAugPow (n + q) P → tensorLeftPow (ell θ) n Ψ P = 0
  | 0, _, hP => hΨ _ (by simpa using hP)
  | n + 1, _, hP => by
    have heq : (n + 1) + q = (n + q) + 1 := by omega
    rw [heq] at hP
    exact ctensor_ell_vanishes_on_augPow (tensorLeftPow_inLPlus hΨ0 n)
      (fun Q hQ => tensorLeftPow_vanishes_on_augPow θ hΨ0 hΨ n hQ) hP

lemma tensorLeftPow_genX_pow (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ0 : InLPlus Ψ) :
    ∀ (n d : ℕ), tensorLeftPow (ell θ) n Ψ ((genX K m) ^ (n + d)) = Ψ ((genX K m) ^ d)
  | 0, d => by simp [tensorLeftPow]
  | n + 1, d => by
    rw [Nat.succ_add, pow_succ', tensorLeftPow,
      ctensor_ell_genX_mul θ (tensorLeftPow_inLPlus hΨ0 n)]
    exact tensorLeftPow_genX_pow θ hΨ0 n d

lemma tensorLeftPow_comp_sigmaAut (Φ : FreeAlg K m →ₗ[K] K) (ψ : Fin (m + 1) → K)
    (Ψ : FreeAlg K m →ₗ[K] K) :
    ∀ n : ℕ, pullFunc (tensorLeftPow Φ n Ψ) (sigmaAut ψ).hom =
      tensorLeftPow (pullFunc Φ (sigmaAut ψ).hom) n (pullFunc Ψ (sigmaAut ψ).hom)
  | 0 => rfl
  | n + 1 => by
    rw [tensorLeftPow, ctensor_comp_sigmaAut, tensorLeftPow_comp_sigmaAut Φ ψ Ψ n]
    rfl

lemma ctensor_tensorLeftPow_ell0_reassoc {A Ψ : FreeAlg K m →ₗ[K] K}
    (hA : InLPlus A) (hΨ : InLPlus Ψ) :
    ∀ n : ℕ, ∃ Φ_pre : FreeAlg K m →ₗ[K] K, InLPlus Φ_pre ∧
      ctensor A (tensorLeftPow (ell 0) (n + 1) Ψ) = ctensor Φ_pre (ctensor (ell 0) Ψ)
  | 0 => ⟨A, hA, rfl⟩
  | n + 1 => by
    rw [tensorLeftPow, ← ctensor_assoc hA (ell_inLPlus 0) (tensorLeftPow_inLPlus hΨ (n + 1))]
    exact ctensor_tensorLeftPow_ell0_reassoc (ctensor_inLPlus A (ell 0)) hΨ n

lemma isUnipotentAut_symm {G : FreeAut K m} (hG : IsUnipotentAut G) : IsUnipotentAut G.symm := by
  refine ⟨isPureTauAut_symm hG.1, fun j => ?_⟩
  have hG1 := unipotentAut_inAugPow_one hG
  have hGi1 := inv_inAugPow_one_of_hom hG1
  have hf : InAugPow 2 (G.hom (genTau K j) - genTau K j) := hG.2 j
  have hinv_f : InAugPow 2 (G.inv (G.hom (genTau K j) - genTau K j)) :=
    algHom_preserves_inAugPow (by simpa [G.inv_X] using inAugPow_genX) hGi1 hf
  have heq : G.inv (genTau K j) - genTau K j = -G.inv (G.hom (genTau K j) - genTau K j) := by
    rw [map_sub, G.inv_hom_apply]; abel
  change InAugPow 2 (G.inv (genTau K j) - genTau K j)
  rw [heq]
  exact inAugPow_neg hinv_f

lemma isUnipotentAut_comp {G₁ G₂ : FreeAut K m}
    (h₁ : IsUnipotentAut G₁) (h₂ : IsUnipotentAut G₂) : IsUnipotentAut (G₁.comp G₂) := by
  refine ⟨isPureTauAut_comp h₁.1 h₂.1, fun j => ?_⟩
  change InAugPow 2 (G₁.hom (G₂.hom (genTau K j)) - genTau K j)
  have hsplit : G₁.hom (G₂.hom (genTau K j)) - genTau K j =
      G₁.hom (G₂.hom (genTau K j) - genTau K j) + (G₁.hom (genTau K j) - genTau K j) := by
    rw [map_sub]; abel
  rw [hsplit]
  exact inAugPow_add
    (algHom_preserves_inAugPow (by simpa [G₁.hom_X] using inAugPow_genX)
      (unipotentAut_inAugPow_one h₁) (h₂.2 j))
    (h₁.2 j)

private lemma unipotentAut_word_sub_inAugPow {G : FreeAut K m}
    (hG : IsUnipotentAut G) (w : Word m) :
    InAugPow (wordLen w + 1)
      (G.hom (MonoidAlgebra.of K (Word m) w) - MonoidAlgebra.of K (Word m) w) := by
  induction w using FreeMonoid.mulRecOn with
  | one =>
    rw [map_one, map_one, sub_self]
    exact inAugPow_zero_elem 1
  | of_mul s ws ih =>
    set os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
    set ows := MonoidAlgebra.of K (Word m) ws
    have hsplit : G.hom (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) -
        MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws) =
        (G.hom os - os) * G.hom ows + os * (G.hom ows - ows) := by
      rw [map_mul, map_mul, sub_mul, mul_sub]; abel
    rw [hsplit, wordLen_mul, wordLen_of]
    have hA : InAugPow 2 (G.hom os - os) := by
      cases s with
      | none =>
        change InAugPow 2 (G.hom (genX K m) - genX K m)
        rw [G.hom_X, sub_self]; exact inAugPow_zero_elem 2
      | some j => exact hG.2 j
    have hB : InAugPow (wordLen ws) (G.hom ows) :=
      algHom_word_inAugPow (by simpa [G.hom_X] using inAugPow_genX)
        (unipotentAut_inAugPow_one hG) ws
    have h1 : InAugPow (1 + wordLen ws + 1) ((G.hom os - os) * G.hom ows) := by
      have hm := inAugPow_mul hA hB
      have heq : 2 + wordLen ws = 1 + wordLen ws + 1 := by omega
      rwa [← heq]
    have h2 : InAugPow (1 + wordLen ws + 1) (os * (G.hom ows - ows)) := by
      have hos : InAugPow 1 os := inAugPow_single (by simp [wordLen_of])
      simpa [Nat.add_assoc] using inAugPow_mul hos ih
    exact inAugPow_add h1 h2

/-- Closed-form two-length functional `Ω_k^{(5)}` (`Theorem 34.2`). -/
@[expose] def omega5ClosedForm (k : ℕ) (ψ₁ φ₂ phiTilde4 phiTilde5 : Fin (m + 1) → K)
    (G₅ : FreeAut K m) : FreeAlg K m →ₗ[K] K :=
  let Ξ₂ := ctensor (ell (-phiTilde5)) (ell (-phiTilde5 - phiTilde4))
  let muBar5 : FreeAlg K m →ₗ[K] K := evalFunc fun w =>
    match FreeMonoid.toList w with
    | [some j] => -Ξ₂ (G₅.hom (genTau K j) - genTau K j)
    | _ => 0
  ctensor (ell (-φ₂))
    (ctensor (ell 0)
      (tensorLeftPow (ell (-ψ₁)) (k - 4)
        (ctensor (ell (-ψ₁ - phiTilde5)) (ell (-ψ₁ - phiTilde5 - phiTilde4)) + muBar5)))

/-- **`Theorem 34.2` (Closed-Form Two-Length Dual Tensor Annihilator `Ω_k^{(5)}` at `C = 5`):**
    For all `k ≥ 5`, `Ω_k^{(5)}` vanishes on `𝔪^{k+1}`, satisfies `Ω_k^{(5)}(X^k) = 1`, and
    annihilates all five `5`-call epoch images of `h ∈ 𝔪_τ`. -/
theorem thm_34_2_closed_form_omega5 {k : ℕ} (hk : 5 ≤ k)
    (ψ₁ φ₂ phiTilde4 phiTilde5 : Fin (m + 1) → K)
    {G₂ G₅ G₅₄ : FreeAut K m}
    (hG₂ : IsUnipotentAut G₂) (hG₅ : IsUnipotentAut G₅) (hG₅₄ : IsUnipotentAut G₅₄) :
    let Ω := omega5ClosedForm k ψ₁ φ₂ phiTilde4 phiTilde5 G₅
    (∀ P : FreeAlg K m, InAugPow (k + 1) P → Ω P = 0) ∧
    Ω ((genX K m) ^ k) = 1 ∧
    (∀ h : FreeAlg K m, IsPureTau h → InAugPow 1 h →
      Ω h = 0 ∧
      Ω ((sigmaAut ψ₁).hom h) = 0 ∧
      Ω (G₂.hom ((sigmaAut φ₂).hom h)) = 0 ∧
      Ω ((sigmaAut ψ₁).hom (G₅.hom ((sigmaAut phiTilde5).hom h))) = 0 ∧
      Ω ((sigmaAut ψ₁).hom (G₅.hom ((sigmaAut phiTilde5).hom
        (G₅₄.hom ((sigmaAut phiTilde4).hom h))))) = 0) := by
  intro Ω
  let α : ℕ → (Fin (m + 1) → K) := fun r => if r = 0 then phiTilde4 else phiTilde5
  let Gseq : ℕ → FreeAut K m := fun r => if r = 0 then G₅₄ else G₅
  have hGseq : ∀ r, IsUnipotentAut (Gseq r) := fun r => by
    dsimp [Gseq]; split_ifs <;> assumption
  let Ξ₂ := ctensor (ell (-phiTilde5)) (ell (-phiTilde5 - phiTilde4))
  let muBar5 : FreeAlg K m →ₗ[K] K := evalFunc fun w =>
    match FreeMonoid.toList w with
    | [some j] => -Ξ₂ (G₅.hom (genTau K j) - genTau K j)
    | _ => 0
  have hμ_ge2 : ∀ u : Word m, 2 ≤ wordLen u → muBar5 (MonoidAlgebra.of K (Word m) u) = 0 := by
    intro u hu2
    dsimp only [muBar5]
    rw [evalFunc_of]
    unfold wordLen at hu2
    rcases hLu : FreeMonoid.toList u with _ | ⟨hd1, _ | ⟨hd2, tl⟩⟩
    · rfl
    · rw [hLu] at hu2; simp at hu2
    · cases hd1 <;> rfl
  have hΞ₂_van3 : ∀ P : FreeAlg K m, InAugPow 3 P → Ξ₂ P = 0 := fun _ hP =>
    ctensor_ell_vanishes_on_augPow (ell_inLPlus _)
      (fun _ hQ => ell_eq_zero_of_inAugPow_two _ hQ) hP
  have hpsi1_eq : psiChain α Gseq 1 = Ξ₂ + muBar5 := by
    have hinner : ctensor (ell (-α 1))
        (pullFunc (psiChain α Gseq 0) (sigmaAut (-α 1)).hom) = Ξ₂ := by
      simp [psiChain, α, Ξ₂, ell_comp_sigmaAut, sub_eq_add_neg, add_comm]
    change pullFunc (ctensor (ell (-α 1)) (pullFunc (psiChain α Gseq 0) (sigmaAut (-α 1)).hom))
      (Gseq 1).inv = Ξ₂ + muBar5
    rw [hinner]
    change pullFunc Ξ₂ G₅.inv = Ξ₂ + muBar5
    refine linearFunc_ext fun w => ?_
    rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s₂, _ | ⟨s₃, rest⟩⟩⟩
    · have hw : w = 1 := FreeMonoid.ext_iff.mpr (by simpa using hL)
      subst hw
      rw [pullFunc_apply, map_one, map_one]
      simp [Ξ₂, muBar5]
    · have hw : w = FreeMonoid.of s := FreeMonoid.ext_iff.mpr (by simpa using hL)
      subst hw
      cases s with
      | none =>
        change Ξ₂ (G₅.inv (genX K m)) = Ξ₂ (genX K m) + muBar5 (genX K m)
        rw [G₅.inv_X]
        have hμ0 : muBar5 (genX K m) = 0 := by
          change muBar5 (MonoidAlgebra.of K (Word m) (FreeMonoid.of none)) = 0
          simp [muBar5]
        rw [hμ0, add_zero]
      | some j =>
        change Ξ₂ (G₅.inv (genTau K j)) = Ξ₂ (genTau K j) + muBar5 (genTau K j)
        have hΞtau : Ξ₂ (genTau K j) = 0 :=
          ctensor_of_wordLen_le_one _ _ (by simp [wordLen_of])
        have hμtau : muBar5 (genTau K j) = -Ξ₂ (G₅.hom (genTau K j) - genTau K j) := by
          change muBar5 (MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j))) = _
          simp [muBar5]
        rw [hΞtau, zero_add]
        set f := G₅.hom (genTau K j) - genTau K j
        have hinv_eq : G₅.inv (genTau K j) = genTau K j - f - (G₅.inv f - f) := by
          have : G₅.hom (genTau K j) = genTau K j + f := by simp [f]
          have h1 := congrArg G₅.inv this
          rw [G₅.inv_hom_apply, map_add] at h1
          have h2 : G₅.inv (genTau K j) = genTau K j - G₅.inv f := eq_sub_of_add_eq h1.symm
          rw [h2]; abel
        have hrem3 : InAugPow 3 (G₅.inv f - f) := by
          classical
          have hsum : G₅.inv f - f = ∑ u ∈ f.coeff.support,
              (G₅.inv (MonoidAlgebra.single u (f.coeff u)) -
                MonoidAlgebra.single u (f.coeff u)) := by
            conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
            rw [map_finsuppSum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
          rw [hsum]
          refine inAugPow_sum _ fun u hu => ?_
          have hcu : f.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
          have hu2 : 2 ≤ wordLen u := by
            by_contra hlt; exact hcu (hG₅.2 j u (Nat.lt_of_not_le hlt))
          rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes,
            ← mul_sub, ← Algebra.smul_def]
          exact inAugPow_smul _ (inAugPow_mono (by omega)
            (unipotentAut_word_sub_inAugPow (isUnipotentAut_symm hG₅) u))
        rw [hμtau, hinv_eq, map_sub, map_sub, hΞtau, zero_sub, hΞ₂_van3 _ hrem3, sub_zero]
    · have hw2 : wordLen w = 2 := by
        unfold wordLen; rw [hL]; simp
      have hrem3 : InAugPow 3 (G₅.inv (MonoidAlgebra.of K (Word m) w) -
          MonoidAlgebra.of K (Word m) w) := by
        simpa [hw2] using unipotentAut_word_sub_inAugPow (isUnipotentAut_symm hG₅) w
      have hdiff0 : Ξ₂ (G₅.inv (MonoidAlgebra.of K (Word m) w) -
          MonoidAlgebra.of K (Word m) w) = 0 := hΞ₂_van3 _ hrem3
      rw [map_sub, sub_eq_zero] at hdiff0
      rw [pullFunc_apply, LinearMap.add_apply, hdiff0, hμ_ge2 w (by omega), add_zero]
    · have hw3 : 3 ≤ wordLen w := by
        unfold wordLen; rw [hL]; simp
      have hG3 : InAugPow 3 (G₅.inv (MonoidAlgebra.of K (Word m) w)) :=
        inAugPow_mono hw3 (algHom_word_inAugPow (by simpa [G₅.inv_X] using inAugPow_genX)
          (inv_inAugPow_one_of_hom (unipotentAut_inAugPow_one hG₅)) w)
      have hw_aug : InAugPow 3 (MonoidAlgebra.of K (Word m) w) := by
        rw [MonoidAlgebra.of_apply]; exact inAugPow_single hw3
      rw [pullFunc_apply, LinearMap.add_apply, hΞ₂_van3 _ hG3,
        hΞ₂_van3 _ hw_aug, hμ_ge2 w (by omega), add_zero]
  have hμ_sig : pullFunc muBar5 (sigmaAut (-ψ₁)).hom = muBar5 := by
    refine linearFunc_ext fun w => ?_
    rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s₂, rest⟩⟩
    · have hw : w = 1 := FreeMonoid.ext_iff.mpr (by simpa using hL)
      subst hw
      rw [pullFunc_apply, map_one, map_one]
    · have hw : w = FreeMonoid.of s := FreeMonoid.ext_iff.mpr (by simpa using hL)
      subst hw
      cases s with
      | none =>
        change muBar5 ((sigmaAut (-ψ₁)).hom (genX K m)) = muBar5 (genX K m)
        simp [sigmaAut]
      | some j =>
        change muBar5 ((sigmaAut (-ψ₁)).hom (genTau K j)) = muBar5 (genTau K j)
        simp only [sigmaAut, mkEndo_genTau, map_add, map_smul]
        have hμX : muBar5 (genX K m) = 0 := by
          change muBar5 (MonoidAlgebra.of K (Word m) (FreeMonoid.of none)) = 0
          simp [muBar5]
        rw [hμX, smul_zero, add_zero]
    · have hw2 : 2 ≤ wordLen w := by
        unfold wordLen; rw [hL]; simp
      have hsig2 : InAugPow 2 ((sigmaAut (-ψ₁)).hom (MonoidAlgebra.of K (Word m) w)) :=
        inAugPow_mono hw2 (algHom_word_inAugPow (by simp [sigmaAut, inAugPow_genX])
          (sigmaAut_inAugPow_one _) w)
      have hlhs : muBar5 ((sigmaAut (-ψ₁)).hom (MonoidAlgebra.of K (Word m) w)) = 0 := by
        classical
        set Q := (sigmaAut (-ψ₁)).hom (MonoidAlgebra.of K (Word m) w)
        rw [← MonoidAlgebra.sum_coeff_single Q, map_finsuppSum, Finsupp.sum]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hcu : Q.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
        have hu2 : 2 ≤ wordLen u := by
          by_contra hlt; exact hcu (hsig2 u (Nat.lt_of_not_le hlt))
        rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul,
          hμ_ge2 u hu2, smul_zero]
      rw [pullFunc_apply, hlhs, hμ_ge2 w hw2]
  have hΩ_eq : Ω = ctensor (ell (-φ₂))
      (ctensor (ell 0)
        (tensorLeftPow (ell (-ψ₁)) (k - 4)
          (pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom))) := by
    have hpull_psi : pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom =
        ctensor (ell (-ψ₁ - phiTilde5)) (ell (-ψ₁ - phiTilde5 - phiTilde4)) + muBar5 := by
      rw [hpsi1_eq]
      change pullFunc Ξ₂ (sigmaAut (-ψ₁)).hom + pullFunc muBar5 (sigmaAut (-ψ₁)).hom = _
      rw [hμ_sig]
      simp only [Ξ₂, ctensor_comp_sigmaAut, ell_comp_sigmaAut]
      have h1 : -phiTilde5 + -ψ₁ = -ψ₁ - phiTilde5 := by abel
      have h2 : (-phiTilde5 - phiTilde4) + -ψ₁ = -ψ₁ - phiTilde5 - phiTilde4 := by abel
      rw [h1, h2]
    rw [hpull_psi]
    rfl
  obtain ⟨hL0, hVan, hNorm, hAnn⟩ := lemma_4_1_recursive_right_chain α Gseq hGseq 1
  have hΨ_sig0 : InLPlus (pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom) :=
    pullFunc_inLPlus hL0 _
  have hΘ0 : InLPlus (tensorLeftPow (ell (-ψ₁)) (k - 4)
      (pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom)) :=
    tensorLeftPow_inLPlus hΨ_sig0 (k - 4)
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [hΩ_eq]
    have h1 : ∀ Q : FreeAlg K m, InAugPow (k - 1) Q →
        tensorLeftPow (ell (-ψ₁)) (k - 4)
          (pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom) Q = 0 := by
      intro Q hQ
      have hEq : k - 1 = (k - 4) + 3 := by omega
      rw [hEq] at hQ
      refine tensorLeftPow_vanishes_on_augPow (-ψ₁) hΨ_sig0 ?_ (k - 4) hQ
      intro R hR
      exact hVan _ (algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
        (sigmaAut_inAugPow_one _) hR)
    have h2 : ∀ Q : FreeAlg K m, InAugPow k Q →
        ctensor (ell 0) (tensorLeftPow (ell (-ψ₁)) (k - 4)
          (pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom)) Q = 0 := by
      intro Q hQ
      have hEq : k = (k - 1) + 1 := by omega
      rw [hEq] at hQ
      exact ctensor_ell_vanishes_on_augPow hΘ0 h1 hQ
    exact ctensor_ell_vanishes_on_augPow (ctensor_inLPlus _ _) h2 hP
  · rw [hΩ_eq]
    have hk_eq : k = 1 + (1 + ((k - 4) + 2)) := by omega
    conv_lhs =>
      enter [2]
      rw [hk_eq]
    rw [pow_add, pow_one, ctensor_ell_genX_mul (-φ₂) (ctensor_inLPlus _ _),
      pow_add, pow_one, ctensor_ell_genX_mul 0 hΘ0,
      tensorLeftPow_genX_pow (-ψ₁) hΨ_sig0 (k - 4) 2]
    simp [pullFunc_apply, sigmaAut, hNorm]
  · intro h hPure hAug1
    have hleft := lemma_3_1_left_prefix_annihilation φ₂ hG₂ hΘ0 hPure hAug1
    rw [← hΩ_eq] at hleft
    have hpull_sig : pullFunc Ω (sigmaAut ψ₁).hom =
        ctensor (ell (ψ₁ - φ₂))
          (ctensor (ell ψ₁) (tensorLeftPow (ell 0) (k - 4) (psiChain α Gseq 1))) := by
      rw [hΩ_eq, ctensor_comp_sigmaAut, ctensor_comp_sigmaAut, ell_comp_sigmaAut,
        ell_comp_sigmaAut, zero_add, tensorLeftPow_comp_sigmaAut, ell_comp_sigmaAut,
        neg_add_cancel, pullFunc_comp, sigmaAut_hom_comp_neg_self, pullFunc_id]
      have hsub : -φ₂ + ψ₁ = ψ₁ - φ₂ := by abel
      rw [hsub]
    obtain ⟨m', hm'⟩ : ∃ m', k - 4 = m' + 1 := ⟨k - 5, by omega⟩
    obtain ⟨Φ_pre, hΦ_pre, hreassoc⟩ :=
      ctensor_tensorLeftPow_ell0_reassoc
        (ctensor_inLPlus (ell (ψ₁ - φ₂)) (ell ψ₁)) hL0 m'
    have hpull_form : pullFunc Ω (sigmaAut ψ₁).hom =
        ctensor Φ_pre (ctensor (ell 0) (psiChain α Gseq 1)) := by
      rw [hpull_sig, hm', ← ctensor_assoc (ell_inLPlus _) (ell_inLPlus _)
        (tensorLeftPow_inLPlus hL0 (m' + 1)), hreassoc]
    have hright := hAnn Φ_pre hΦ_pre h hPure hAug1
    refine ⟨hleft.1, ?_, hleft.2, ?_, ?_⟩
    · change pullFunc Ω (sigmaAut ψ₁).hom h = 0
      rw [hpull_form]; exact hright.1
    · change pullFunc Ω (sigmaAut ψ₁).hom (rightChain α Gseq 1 1 h) = 0
      rw [hpull_form]; exact hright.2 1 le_rfl
    · change pullFunc Ω (sigmaAut ψ₁).hom (rightChain α Gseq 0 1 h) = 0
      rw [hpull_form]; exact hright.2 0 (Nat.zero_le 1)

end RecursiveRightChainAndOmega5
end Cslib.Catalytic.NoncommPowering

end
