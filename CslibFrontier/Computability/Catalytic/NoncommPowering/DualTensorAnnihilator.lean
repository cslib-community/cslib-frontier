/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.UnipotentTelescoping
public import CslibFrontier.Computability.Catalytic.NoncommPowering.ConcatenationTensor
public import CslibFrontier.Computability.Catalytic.NoncommPowering.NonStraddlingPullback
import Mathlib.Tactic.Abel

/-!
# Sections 3 & 4a: Recursive Right-Chain Dual Annihilator (`Lemma 4.1`) & `Thm 34.2`

Umbrella module re-exporting `UnipotentTelescoping`, `ConcatenationTensor`, and
`NonStraddlingPullback`, and proving unconditionally over any commutative ring `K`:
1. `Lemma 4.1` (`lemma_4_1_recursive_right_chain`): all-`R` recursive right-chain dual
   annihilator `psiChain` and forward right-chain operator `rightChain` (with `rightChain_diag`
   and `rightChain_comp_step`).
2. `pullFunc_inv_of_vanishes_augPow3`: exact closed-form expansion of `Ξ ∘ G⁻¹` for any
   functional `Ξ` vanishing on `𝔪^3` and unipotent `G`.
3. `Theorem 34.2` (`thm_34_2_closed_form_omega5`): closed-form two-length annihilator `Ω_k^{(5)}`
   at `C = 5`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section RecursiveRightChainAndOmega5
variable {K : Type*} [CommRing K] {m : ℕ}

/-! ### 1. Recursive Right-Chain Annihilator `psiChain` and Operator `rightChain` -/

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

lemma rightChain_diag (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) (j : ℕ) :
    rightChain α G j j = (G j).hom.comp (sigmaAut (α j)).hom := by
  cases j with
  | zero => rfl
  | succ j => simp [rightChain]

lemma rightChain_comp_step (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) :
    ∀ {j r : ℕ}, j + 1 ≤ r →
      (rightChain α G (j + 1) r).comp ((G j).hom.comp (sigmaAut (α j)).hom) =
        rightChain α G j r := by
  intro j r hjr
  induction r with
  | zero => omega
  | succ s ih =>
    by_cases htop : j + 1 = s + 1
    · have hjs : j = s := by omega
      subst hjs
      have hne : j ≠ j + 1 := by omega
      simp only [rightChain, ↓reduceIte,
        ite_eq_right_iff.mpr fun h => (hne h).elim, rightChain_diag]
    · have hjle : j + 1 ≤ s := by omega
      have hne2 : j ≠ s + 1 := by omega
      simp only [rightChain,
        ite_eq_right_iff.mpr fun h => (htop h).elim,
        ite_eq_right_iff.mpr fun h => (hne2 h).elim,
        AlgHom.comp_assoc, ih hjle]

private lemma psiChain_inLPlus (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) :
    ∀ r : ℕ, InLPlus (psiChain α G r)
  | 0 => ell_inLPlus _
  | _ + 1 => pullFunc_inLPlus (ctensor_inLPlus _ _) _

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
        unfold wordLen
        simp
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
    have hpullG : pullFunc (ctensor Φ_pre (ctensor (ell 0) (psiChain α G (r + 1))))
        (G (r + 1)).hom =
        ctensor (pullFunc Φ_pre (G (r + 1)).hom) (ctensor (ell 0) Ξ) := by
      rw [psiChain, ← hΞ_def]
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
    · rw [AlgHom.comp_apply, AlgHom.comp_apply]
      change pullFunc (pullFunc (ctensor Φ_pre (ctensor (ell 0) (psiChain α G (r + 1))))
        (G (r + 1)).hom) (sigmaAut (α (r + 1))).hom (rightChain α G j r h) = 0
      rw [hpullGSig]
      exact hIH.2 j (by omega)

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

/-! ### 2. Closed-Form Pullback Expansion & `Theorem 34.2` (`Ω_k^{(5)}`) -/

/-- Exact pullback expansion of a functional `Ξ` vanishing on `𝔪^3` along the inverse of a
    unipotent automorphism `G`: `Ξ ∘ G⁻¹ = Ξ + (ℓ_c - ℓ_0)` where `c_j = -Ξ(G(τ_j) - τ_j)`. -/
lemma pullFunc_inv_of_vanishes_augPow3 {Ξ : FreeAlg K m →ₗ[K] K}
    (hΞ3 : ∀ P : FreeAlg K m, InAugPow 3 P → Ξ P = 0)
    {G : FreeAut K m} (hG : IsUnipotentAut G) :
    pullFunc Ξ G.inv = Ξ + (ell (fun j => -Ξ (G.hom (genTau K j) - genTau K j)) - ell 0) := by
  refine linearFunc_ext fun w => ?_
  rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s₂, rest⟩⟩
  · have hw : w = 1 := FreeMonoid.ext_iff.mpr (by simpa using hL)
    rw [hw, map_one]
    simp
  · have hw : w = FreeMonoid.of s := FreeMonoid.ext_iff.mpr (by simpa using hL)
    subst hw
    cases s with
    | none =>
      change Ξ (G.inv (genX K m)) = Ξ (genX K m) + (ell _ (genX K m) - ell 0 (genX K m))
      rw [G.inv_X, ell_genX, ell_genX, sub_self, add_zero]
    | some j =>
      change Ξ (G.inv (genTau K j)) = Ξ (genTau K j) + (ell _ (genTau K j) - ell 0 (genTau K j))
      set f := G.hom (genTau K j) - genTau K j
      have hinv_eq : G.inv (genTau K j) = genTau K j - f - (G.inv f - f) := by
        have h1 := congrArg G.inv (show G.hom (genTau K j) = genTau K j + f by simp [f])
        rw [G.inv_hom_apply, map_add] at h1
        have h2 : G.inv (genTau K j) = genTau K j - G.inv f := eq_sub_of_add_eq h1.symm
        rw [h2]
        abel
      have hrem3 : InAugPow 3 (G.inv f - f) :=
        unipotentAut_sub_inAugPow (isUnipotentAut_symm hG) (hG.2 j)
      rw [hinv_eq, map_sub, map_sub, hΞ3 _ hrem3, ell_genTau, ell_genTau]
      simp [f, sub_eq_add_neg]
  · have hw2 : 2 ≤ wordLen w := by unfold wordLen; rw [hL]; simp
    have hrem3 : InAugPow 3 (G.inv (MonoidAlgebra.of K (Word m) w) -
        MonoidAlgebra.of K (Word m) w) :=
      inAugPow_mono (by omega) (unipotentAut_word_sub_inAugPow (isUnipotentAut_symm hG) w)
    have hdiff0 : Ξ (G.inv (MonoidAlgebra.of K (Word m) w) -
        MonoidAlgebra.of K (Word m) w) = 0 := hΞ3 _ hrem3
    rw [map_sub, sub_eq_zero] at hdiff0
    simp only [pullFunc_apply, LinearMap.add_apply, LinearMap.sub_apply, hdiff0,
      ell_of_wordLen_ne_one _ (by omega : wordLen w ≠ 1), sub_self, add_zero]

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
  let c : Fin (m + 1) → K := fun j => -Ξ₂ (G₅.hom (genTau K j) - genTau K j)
  let muBar5 : FreeAlg K m →ₗ[K] K := evalFunc fun w =>
    match FreeMonoid.toList w with
    | [some j] => c j
    | _ => 0
  have hμ_eq : muBar5 = ell c - ell 0 := by
    refine linearFunc_ext fun w => ?_
    simp only [muBar5, LinearMap.sub_apply, ell, evalFunc_of]
    rcases FreeMonoid.toList w with _ | ⟨s, _ | ⟨s', rest⟩⟩ <;> [simp; cases s <;> simp; simp]
  have hΞ₂_van3 : ∀ P : FreeAlg K m, InAugPow 3 P → Ξ₂ P = 0 := fun _ hP =>
    ctensor_ell_vanishes_on_augPow (ell_inLPlus _)
      (fun _ hQ => ell_eq_zero_of_inAugPow_two _ hQ) hP
  have hpsi1_eq : psiChain α Gseq 1 = Ξ₂ + muBar5 := by
    have hinner : ctensor (ell (-α 1))
        (pullFunc (psiChain α Gseq 0) (sigmaAut (-α 1)).hom) = Ξ₂ := by
      simp [psiChain, α, Ξ₂, ell_comp_sigmaAut, sub_eq_add_neg, add_comm]
    change pullFunc (ctensor (ell (-α 1)) (pullFunc (psiChain α Gseq 0) (sigmaAut (-α 1)).hom))
      (Gseq 1).inv = Ξ₂ + muBar5
    rw [hinner, hμ_eq]
    exact pullFunc_inv_of_vanishes_augPow3 hΞ₂_van3 hG₅
  have hΩ_eq : Ω = ctensor (ell (-φ₂))
      (ctensor (ell 0)
        (tensorLeftPow (ell (-ψ₁)) (k - 4)
          (pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom))) := by
    have hpull_psi : pullFunc (psiChain α Gseq 1) (sigmaAut (-ψ₁)).hom =
        ctensor (ell (-ψ₁ - phiTilde5)) (ell (-ψ₁ - phiTilde5 - phiTilde4)) + muBar5 := by
      rw [hpsi1_eq]
      change pullFunc Ξ₂ (sigmaAut (-ψ₁)).hom + pullFunc muBar5 (sigmaAut (-ψ₁)).hom = _
      rw [hμ_eq, ell_sub_ell_zero_comp_sigmaAut, ← hμ_eq]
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
    refine ctensor_ell_vanishes_on_augPow (ctensor_inLPlus _ _) (fun Q hQ => ?_) hP
    rw [show k = (k - 1) + 1 by omega] at hQ
    refine ctensor_ell_vanishes_on_augPow hΘ0 (fun R hR => ?_) hQ
    rw [show k - 1 = (k - 4) + 3 by omega] at hR
    exact tensorLeftPow_vanishes_on_augPow (-ψ₁) hΨ_sig0
      (fun S hS => hVan _ (algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
        (sigmaAut_inAugPow_one _) hS)) (k - 4) hR
  · have hxk : genX K m ^ k = genX K m * (genX K m * genX K m ^ ((k - 4) + 2)) := by
      rw [← pow_succ', ← pow_succ']
      congr 1
      omega
    rw [hΩ_eq, hxk, ctensor_ell_genX_mul (-φ₂) (ctensor_inLPlus _ _),
      ctensor_ell_genX_mul 0 hΘ0, tensorLeftPow_genX_pow (-ψ₁) hΨ_sig0 (k - 4) 2]
    simp [pullFunc_apply, sigmaAut, hNorm]
  · intro h hPure hAug1
    have hleft := lemma_3_1_left_prefix_annihilation φ₂ hG₂ hΘ0 hPure hAug1
    rw [← hΩ_eq] at hleft
    obtain ⟨Φ_pre, hΦ_pre, hreassoc⟩ :=
      ctensor_tensorLeftPow_ell0_reassoc
        (ctensor_inLPlus (ell (ψ₁ - φ₂)) (ell ψ₁)) hL0 (k - 5)
    have hpull_form : pullFunc Ω (sigmaAut ψ₁).hom =
        ctensor Φ_pre (ctensor (ell 0) (psiChain α Gseq 1)) := by
      rw [hΩ_eq, ctensor_comp_sigmaAut, ctensor_comp_sigmaAut, ell_comp_sigmaAut,
        ell_comp_sigmaAut, zero_add, tensorLeftPow_comp_sigmaAut, ell_comp_sigmaAut,
        neg_add_cancel, pullFunc_comp, sigmaAut_hom_comp_neg_self, pullFunc_id,
        show -φ₂ + ψ₁ = ψ₁ - φ₂ by abel, show k - 4 = (k - 5) + 1 by omega,
        ← ctensor_assoc (ell_inLPlus _) (ell_inLPlus _)
          (tensorLeftPow_inLPlus hL0 ((k - 5) + 1)), hreassoc]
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
