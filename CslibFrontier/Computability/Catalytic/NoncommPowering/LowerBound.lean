/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Tactic.Abel
public import CslibFrontier.Computability.Catalytic.NoncommPowering.DualTensorAnnihilator

/-!
# Section 4b: Base Case `k = 1`, All-`C` `Thm 34.3`, & `Corollary 34.4`

Proves unconditionally (`0` custom axioms) over every nontrivial commutative ring `K` (in
particular every field of characteristic `p ≥ 0`), all space `m ≥ 0`, arbitrary finite shear
polynomial degrees, and both active and passive output `R_0`:
1. `thm_1_1_1_base_case_k1`: `C*_K(1) = C*_Z(1) = 1` (`0` calls impossible, `1` passive unit call
   over `ℤ` computes `x^1` cleanly in every associative ring `R`).
2. `no_clean_pow_modAug` and `thm_34_3_allC_lower_bound`: for every `k ≥ 2` and every `C ≤ k`,
   no `C`-call clean register program computes `X^k`.
3. `cor_34_4_upper_tri_matrix_obstruction` and `cor_34_4_matrix_obstruction`: for every `k ≥ 2` and
   every `C ≤ k`, no `C`-call register program (even with scalar constants) computes `x^k` cleanly
   on `(k + 1) × (k + 1)` upper-triangular matrices (nor on full `(k + 1) × (k + 1)` matrices).
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section LowerBoundEngine
variable {K : Type*} [CommRing K] {m : ℕ}

private lemma coeff_pow_genX_replicate (k : ℕ) :
    ((genX K m) ^ k).coeff (FreeMonoid.ofList (List.replicate k none)) = 1 := by
  classical
  rw [pow_genX_eq_of_replicate, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

private lemma isPureTau_coeff_replicate_none {P : FreeAlg K m} (hP : IsPureTau P)
    {k : ℕ} (hk : 1 ≤ k) :
    P.coeff (FreeMonoid.ofList (List.replicate k none)) = 0 := by
  by_contra hc
  have hmem := hP _ (Finsupp.mem_support_iff.mpr hc)
  rw [FreeMonoid.toList_ofList] at hmem
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp at hmem

/-- **`Theorem 1.1(1)` (Exact Base Case `k = 1`):**
    (i) Over any nontrivial commutative ring `K`, no `0`-call register program computes `X^1`.
    (ii) Over `ℤ`, an explicit `1`-unit-call passive program on `m = 0` work registers computes
         `x^1` cleanly in `FreeAlg ℤ 0` and in every associative ring `R` with `1`. -/
theorem thm_1_1_1_base_case_k1 :
    (∀ (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) (P : RegProg K m),
      P.numCalls = 0 → ¬ CleanlyComputesPowFree P 1) ∧
    (∃ P : RegProg ℤ 0,
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = 1 ∧
      CleanlyComputesPowFree P 1 ∧
      ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P 1) := by
  refine ⟨?_, ?_⟩
  · intro K _ _ m P h0 hClean
    obtain ⟨Us, S_end, hlen, hSend, _, heq⟩ := progAut_factor_general P FreeAut.id isPureTauAut_id
    rw [FreeAut.id_comp] at heq
    have hUs_nil : Us = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
    subst hUs_nil
    rw [FreeAut.listProd_nil, FreeAut.id_comp] at heq
    have hPure0 : IsPureTau (evalProgFree P 0) := by
      rw [evalProgFree_eq_progAut, heq]
      exact hSend.1 0
    have hc1 := congrArg
      (fun Q : FreeAlg K m => Q.coeff (FreeMonoid.ofList (List.replicate 1 none))) hClean.1
    rw [isPureTau_coeff_replicate_none hPure0 le_rfl, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      isPureTau_coeff_replicate_none (isPureTau_genTau 0) le_rfl,
      coeff_pow_genX_replicate 1, zero_add] at hc1
    exact zero_ne_one hc1
  · let P₁ : RegProg ℤ 0 := [RegInstr.call 0 1]
    refine ⟨P₁, ?_, ?_, rfl, ?_, ?_⟩
    · intro I hI
      rcases List.mem_singleton.mp hI with rfl
      trivial
    · intro I hI
      rcases List.mem_singleton.mp hI with rfl
      exact Or.inl rfl
    · refine ⟨?_, fun j => Fin.elim0 j⟩
      simp [P₁, evalProgFree, evalProgInAlg, evalInstrInAlg, initRegsFree]
    · intro R _ _ x tau
      refine ⟨?_, fun j => Fin.elim0 j⟩
      simp [P₁, evalProgInAlg, evalInstrInAlg, Algebra.smul_def]

private lemma ctensor_ell0_left_annihilates_pureTau {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    {h : FreeAlg K m} (hPure : IsPureTau h) (hAug1 : InAugPow 1 h) :
    ctensor (ell 0) Ψ h = 0 := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single h, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hcw : h.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hnw : (none : Sym m) ∉ FreeMonoid.toList w := hPure w hw
  have hw1 : 1 ≤ wordLen w := by
    by_contra hlt; exact hcw (hAug1 w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, smul_eq_mul]
  cases w using FreeMonoid.mulCasesOn with
  | one => simp at hw1
  | of_mul s ws =>
    rw [FreeMonoid.toList_of_mul, List.mem_cons, not_or] at hnw
    cases s with
    | none => exact (hnw.1 rfl).elim
    | some j =>
      rw [(MonoidAlgebra.of K (Word m)).map_mul, ctensor_ell_of_mul 0 hΨ (some j)]
      change _ * (ell 0 (genTau K j) * _) = 0
      simp

private lemma ctensor_ell0_right_annihilates_pureTau {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ)
    {h : FreeAlg K m} (hPure : IsPureTau h) (hAug1 : InAugPow 1 h) :
    ctensor Φ (ell 0) h = 0 := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single h, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hcw : h.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hnw : (none : Sym m) ∉ FreeMonoid.toList w := hPure w hw
  have hw1 : 1 ≤ wordLen w := by
    by_contra hlt; exact hcw (hAug1 w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, smul_eq_mul]
  obtain ⟨ws, s, rfl⟩ := word_snoc_of_pos hw1
  rw [FreeMonoid.toList_mul, List.mem_append, not_or] at hnw
  cases s with
  | none => exact (hnw.2 (by simp)).elim
  | some j =>
    rw [(MonoidAlgebra.of K (Word m)).map_mul, ctensor_mul_ell_of hΦ 0 _ (some j)]
    change _ * (_ * ell 0 (genTau K j)) = 0
    simp

private lemma tensorLeftPow_reassoc_right {θ : Fin (m + 1) → K} {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ : InLPlus Ψ) :
    ∀ n : ℕ, ∃ Φ : FreeAlg K m →ₗ[K] K, InLPlus Φ ∧
      tensorLeftPow (ell θ) (n + 1) Ψ = ctensor Φ Ψ
  | 0 => ⟨ell θ, ell_inLPlus θ, rfl⟩
  | n + 1 => by
    obtain ⟨Φ, hΦ, heq⟩ := tensorLeftPow_reassoc_right hΨ n
    refine ⟨ctensor (ell θ) Φ, ctensor_inLPlus _ _, ?_⟩
    rw [tensorLeftPow, heq, ← ctensor_assoc (ell_inLPlus θ) hΦ hΨ]

private lemma rightChain_diag (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) (j : ℕ) :
    rightChain α G j j = (G j).hom.comp (sigmaAut (α j)).hom := by
  cases j with
  | zero => rfl
  | succ j => simp [rightChain]

private lemma rightChain_comp_step (α : ℕ → (Fin (m + 1) → K)) (G : ℕ → FreeAut K m) :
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
      have hne1 : j + 1 ≠ s + 1 := htop
      have hne2 : j ≠ s + 1 := by omega
      simp only [rightChain,
        ite_eq_right_iff.mpr fun h => (hne1 h).elim,
        ite_eq_right_iff.mpr fun h => (hne2 h).elim]
      calc (((G (s + 1)).hom.comp (sigmaAut (α (s + 1))).hom).comp (rightChain α G (j + 1) s)).comp
            ((G j).hom.comp (sigmaAut (α j)).hom)
          = ((G (s + 1)).hom.comp (sigmaAut (α (s + 1))).hom).comp
              ((rightChain α G (j + 1) s).comp ((G j).hom.comp (sigmaAut (α j)).hom)) := by
              rw [AlgHom.comp_assoc]
        _ = ((G (s + 1)).hom.comp (sigmaAut (α (s + 1))).hom).comp (rightChain α G j s) := by
              rw [ih hjle]

private lemma suffixInvAut_eq_rightChain {C : ℕ} (hC4 : 4 ≤ C)
    (G : Fin C → FreeAut K m) (φ : Fin C → (Fin (m + 1) → K)) :
    let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
    let α : ℕ → (Fin (m + 1) → K) := fun r =>
      if hr : r + 3 < C then -φ ⟨r + 3, hr⟩ else 0
    let Gseq : ℕ → FreeAut K m := fun r =>
      if hr4 : r + 4 < C then (G ⟨r + 4, hr4⟩).symm.comp (G ⟨r + 3, by omega⟩)
      else if hr3 : r + 3 < C then (G ⟨0, by omega⟩).symm.comp (G ⟨r + 3, hr3⟩)
      else FreeAut.id
    ∀ (j : ℕ) (hj : j ≤ C - 4),
      (G ⟨0, by omega⟩).inv.comp (suffixInvAut U (j + 3)).hom =
        (rightChain α Gseq j (C - 4)).comp (G ⟨j + 3, by omega⟩).inv := by
  intro U α Gseq j hj
  obtain ⟨d, hd⟩ : ∃ d, (C - 4) - j = d := ⟨(C - 4) - j, rfl⟩
  induction d generalizing j with
  | zero =>
    have hj_eq : j = C - 4 := by omega
    subst hj_eq
    have hidx : C - 4 + 3 = C - 1 := by omega
    let rLast : Fin C := ⟨C - 4 + 3, by omega⟩
    rw [suffixInvAut_step U rLast]
    have hdrop : (List.ofFn U).drop (rLast.val + 1) = [] :=
      List.drop_eq_nil_of_le (by simp [rLast]; omega)
    have hnil : suffixInvAut U (rLast.val + 1) = FreeAut.id := by simp [suffixInvAut, hdrop]
    rw [hnil, FreeAut.id_comp, unipotentCall_symm, rightChain_diag]
    have hr4 : ¬ (C - 4 + 4 < C) := by omega
    have hr3 : C - 4 + 3 < C := by omega
    have hGtop : Gseq (C - 4) = (G ⟨0, by omega⟩).symm.comp (G ⟨C - 4 + 3, hr3⟩) := by
      simp [Gseq, hr4, hr3]
    have hαtop : α (C - 4) = -φ ⟨C - 4 + 3, hr3⟩ := by simp [α, hr3]
    rw [hGtop, hαtop]
    dsimp only [rLast]
    simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_assoc]
  | succ d ih =>
    have hj_lt : j < C - 4 := by omega
    have hj1_le : j + 1 ≤ C - 4 := by omega
    have hd1 : (C - 4) - (j + 1) = d := by omega
    let rCurr : Fin C := ⟨j + 3, by omega⟩
    have hsuf : suffixInvAut U (j + 3) = (suffixInvAut U (j + 1 + 3)).comp (U rCurr).symm :=
      suffixInvAut_step U rCurr
    have hstep_ih := ih (j + 1) hj1_le hd1
    rw [hsuf, unipotentCall_symm]
    calc (G ⟨0, by omega⟩).inv.comp ((suffixInvAut U (j + 1 + 3)).hom.comp
          (FreeAut.conj (G rCurr) (sigmaAut (-φ rCurr))).hom)
        = ((G ⟨0, by omega⟩).inv.comp (suffixInvAut U (j + 1 + 3)).hom).comp
            (FreeAut.conj (G rCurr) (sigmaAut (-φ rCurr))).hom := by
            rw [← AlgHom.comp_assoc]
      _ = ((rightChain α Gseq (j + 1) (C - 4)).comp (G ⟨j + 1 + 3, by omega⟩).inv).comp
            (FreeAut.conj (G rCurr) (sigmaAut (-φ rCurr))).hom := by rw [hstep_ih]
      _ = ((rightChain α Gseq (j + 1) (C - 4)).comp
            ((Gseq j).hom.comp (sigmaAut (α j)).hom)).comp (G rCurr).inv := by
          have hr4 : j + 4 < C := by omega
          have hr3 : j + 3 < C := by omega
          have hGj : Gseq j = (G ⟨j + 4, hr4⟩).symm.comp (G ⟨j + 3, hr3⟩) := by
            simp [Gseq, hr4]
          have hαj : α j = -φ ⟨j + 3, hr3⟩ := by simp [α, hr3]
          have hfin4 : (⟨j + 1 + 3, by omega⟩ : Fin C) = ⟨j + 4, hr4⟩ := rfl
          rw [hGj, hαj, hfin4]
          dsimp [rCurr]
          simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_assoc]
      _ = (rightChain α Gseq j (C - 4)).comp (G rCurr).inv := by
          rw [rightChain_comp_step α Gseq hj1_le]

private lemma firstCallInv_preserves_modAugEq {G0 : FreeAut K m} (hG0 : IsUnipotentAut G0)
    (φ0 : Fin (m + 1) → K) {q : ℕ} {A B : FreeAlg K m} (hAB : ModAugEq q A B) :
    ModAugEq q (((sigmaAut (-φ0)).comp G0.symm).hom A)
      (((sigmaAut (-φ0)).comp G0.symm).hom B) := by
  have hG0inv := isUnipotentAut_symm hG0
  refine modAugEq_algHom (by simpa [((sigmaAut (-φ0)).comp G0.symm).hom_X] using inAugPow_genX)
    (fun j => ?_) hAB
  exact algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
    (sigmaAut_inAugPow_one (-φ0)) (unipotentAut_inAugPow_one hG0inv j)

private lemma firstCallInv_comp_call (G0 : FreeAut K m) (φ0 : Fin (m + 1) → K) :
    ((sigmaAut (-φ0)).comp G0.symm).comp (FreeAut.conj G0 (sigmaAut φ0)) = G0.symm := by
  apply FreeAut.ext
  calc ((sigmaAut (-φ0)).hom.comp G0.inv).comp
        (G0.hom.comp ((sigmaAut φ0).hom.comp G0.inv))
      = (sigmaAut (-φ0)).hom.comp ((G0.inv.comp G0.hom).comp
          ((sigmaAut φ0).hom.comp G0.inv)) := by
          simp only [AlgHom.comp_assoc]
    _ = ((sigmaAut (-φ0)).hom.comp (sigmaAut φ0).hom).comp G0.inv := by
          rw [G0.inv_hom, AlgHom.id_comp, AlgHom.comp_assoc]
    _ = G0.inv := by
          rw [sigmaAut_hom_comp_neg_self φ0, AlgHom.id_comp]

private lemma unipotent_inv_pureTau_augOne {G0 : FreeAut K m} (hG0 : IsUnipotentAut G0)
    {h : FreeAlg K m} (hp : IsPureTau h) (ha2 : InAugPow 2 h) :
    IsPureTau (G0.inv h) ∧ InAugPow 1 (G0.inv h) := by
  have hGi := isUnipotentAut_symm hG0
  exact ⟨algHom_preserves_isPureTau hGi.1.1 hp,
    inAugPow_mono (by decide : 1 ≤ 2)
      (algHom_preserves_inAugPow (by simpa [G0.inv_X] using inAugPow_genX)
        (unipotentAut_inAugPow_one hGi) ha2)⟩

private lemma no_clean_pow_modAug_ge4 [Nontrivial K] {C k : ℕ}
    (hk : 2 ≤ k) (hCk : C ≤ k) (hC4 : 4 ≤ C)
    (G : Fin C → FreeAut K m) (φ : Fin C → (Fin (m + 1) → K))
    (hG : ∀ r, IsUnipotentAut (G r))
    (hU_mod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j))) : False := by
  have hCpos : 0 < C := by omega
  let U := fun r : Fin C => FreeAut.conj (G r) (sigmaAut (φ r))
  let r0 : Fin C := ⟨0, hCpos⟩
  let r1 : Fin C := ⟨1, by omega⟩
  let ψ₁ := -φ r0
  let T₁ : FreeAut K m := (sigmaAut ψ₁).comp (G r0).symm
  have hG0inv_uni : IsUnipotentAut (G r0).symm := isUnipotentAut_symm (hG r0)
  have hT₁_pres : ∀ {A B : FreeAlg K m}, ModAugEq (k + 1) A B →
      ModAugEq (k + 1) (T₁.hom A) (T₁.hom B) :=
    firstCallInv_preserves_modAugEq (hG r0) (φ r0)
  have hT₁_U0 : T₁.comp (U r0) = (G r0).symm := firstCallInv_comp_call (G r0) (φ r0)
  have hpure_inv : ∀ (r : Fin C) {h : FreeAlg K m}, IsPureTau h → InAugPow 2 h →
      IsPureTau ((G r).inv h) ∧ InAugPow 1 ((G r).inv h) := fun r =>
    unipotent_inv_pureTau_augOne (hG r)
  obtain ⟨hh0P, hh0A, hhe, hsp⟩ := thm_34_1_unipotent_telescoping hCpos hk G hG φ hU_mod 2
  have hTsp := hT₁_pres hsp
  rw [map_pow, T₁.hom_X, map_add, map_sum] at hTsp
  let α : ℕ → (Fin (m + 1) → K) := fun r =>
    if hr : r + 3 < C then -φ ⟨r + 3, hr⟩ else 0
  let Gseq : ℕ → FreeAut K m := fun r =>
    if hr4 : r + 4 < C then (G ⟨r + 4, hr4⟩).symm.comp (G ⟨r + 3, by omega⟩)
    else if hr3 : r + 3 < C then (G r0).symm.comp (G ⟨r + 3, hr3⟩)
    else FreeAut.id
  have hGseq : ∀ r, IsUnipotentAut (Gseq r) := by
    intro r
    dsimp [Gseq]
    split_ifs with hr4 hr3
    · exact isUnipotentAut_comp (isUnipotentAut_symm (hG _)) (hG _)
    · exact isUnipotentAut_comp hG0inv_uni (hG _)
    · exact ⟨isPureTauAut_id, fun j => by
        rw [FreeAut.id_hom_apply, sub_self]
        exact inAugPow_zero_elem 2⟩
  obtain ⟨hL0, hVan, hNorm, hAnn⟩ :=
    lemma_4_1_recursive_right_chain α Gseq hGseq (C - 4)
  let Ψ_sig := pullFunc (psiChain α Gseq (C - 4)) (sigmaAut (-ψ₁)).hom
  have hΨ_sig0 : InLPlus Ψ_sig := pullFunc_inLPlus hL0 _
  let Θ := tensorLeftPow (ell (-ψ₁)) (k - C + 1) Ψ_sig
  have hΘ0 : InLPlus Θ := tensorLeftPow_inLPlus hΨ_sig0 (k - C + 1)
  let Ω := ctensor (ell (-φ r1)) (ctensor (ell 0) Θ)
  have hΩ_van : ∀ Q : FreeAlg K m, InAugPow (k + 1) Q → Ω Q = 0 := by
    intro Q hQ
    have h1 : ∀ S : FreeAlg K m, InAugPow (k - 1) S → Θ S = 0 := by
      intro S hS
      have hEq : k - 1 = (k - C + 1) + ((C - 4) + 2) := by omega
      rw [hEq] at hS
      refine tensorLeftPow_vanishes_on_augPow (-ψ₁) hΨ_sig0 ?_ (k - C + 1) hS
      intro R hR
      exact hVan _ (algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
        (sigmaAut_inAugPow_one _) hR)
    have h2 : ∀ S : FreeAlg K m, InAugPow k S → ctensor (ell 0) Θ S = 0 := by
      intro S hS
      have hEq : k = (k - 1) + 1 := by omega
      rw [hEq] at hS
      exact ctensor_ell_vanishes_on_augPow hΘ0 h1 hS
    exact ctensor_ell_vanishes_on_augPow (ctensor_inLPlus _ _) h2 hQ
  have hΩ_Xk : Ω ((genX K m) ^ k) = 1 := by
    have hk_eq : k = 1 + (1 + ((k - C + 1) + (C - 3))) := by omega
    conv_lhs =>
      enter [2]
      rw [hk_eq]
    dsimp [Ω]
    rw [pow_add, pow_one, ctensor_ell_genX_mul (-φ r1) (ctensor_inLPlus _ _),
      pow_add, pow_one, ctensor_ell_genX_mul 0 hΘ0]
    dsimp [Θ, Ψ_sig]
    rw [tensorLeftPow_genX_pow (-ψ₁) hΨ_sig0 (k - C + 1) (C - 3)]
    change psiChain α Gseq (C - 4) ((sigmaAut (-ψ₁)).hom ((genX K m) ^ (C - 3))) = 1
    rw [map_pow, sigmaAut, mkEndo_genX, hNorm]
    have hEq : C - 3 = (C - 4) + 1 := by omega
    simp [hEq]
  obtain ⟨m', hm'⟩ : ∃ m', k - C + 1 = m' + 1 := ⟨k - C, by omega⟩
  obtain ⟨Φ_pre, hΦ_pre, hreassoc⟩ :=
    ctensor_tensorLeftPow_ell0_reassoc
      (ctensor_inLPlus (ell (ψ₁ - φ r1)) (ell ψ₁)) hL0 m'
  have hpull_Ω : pullFunc Ω (sigmaAut ψ₁).hom =
      ctensor Φ_pre (ctensor (ell 0) (psiChain α Gseq (C - 4))) := by
    dsimp [Ω, Θ, Ψ_sig]
    rw [ctensor_comp_sigmaAut, ctensor_comp_sigmaAut, ell_comp_sigmaAut,
      ell_comp_sigmaAut, zero_add, tensorLeftPow_comp_sigmaAut, ell_comp_sigmaAut,
      neg_add_cancel, pullFunc_comp, sigmaAut_hom_comp_neg_self, pullFunc_id]
    have hsub : -φ r1 + ψ₁ = ψ₁ - φ r1 := by abel
    rw [hsub, hm',
      ← ctensor_assoc (ell_inLPlus _) (ell_inLPlus _)
        (tensorLeftPow_inLPlus hL0 (m' + 1)), hreassoc]
  have hΩ_h0 : Ω (T₁.hom ((G r0).hom (genTau K 0) - genTau K 0 -
      ((G ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩).hom (genTau K 0) - genTau K 0))) = 0 := by
    set hTilde0 := (G r0).inv ((G r0).hom (genTau K 0) - genTau K 0 -
      ((G ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩).hom (genTau K 0) - genTau K 0))
    obtain ⟨hhTilde0P, hhTilde0A⟩ := hpure_inv r0 hh0P hh0A
    change pullFunc Ω (sigmaAut ψ₁).hom hTilde0 = 0
    rw [hpull_Ω]
    exact (hAnn Φ_pre hΦ_pre hTilde0 hhTilde0P hhTilde0A).1
  have hΩ_sum : ∀ e : Fin (C - 1),
      Ω (T₁.hom (if e.val < 2 then (prefixAut U (e.val + 1)).hom
          ((G ⟨e.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
            ((G ⟨e.val, by omega⟩).hom (genTau K 0) - genTau K 0))
        else (suffixInvAut U (e.val + 1)).hom
          ((G ⟨e.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
            ((G ⟨e.val, by omega⟩).hom (genTau K 0) - genTau K 0)))) = 0 := by
    intro e
    set he_e := (G ⟨e.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
      ((G ⟨e.val, by omega⟩).hom (genTau K 0) - genTau K 0)
    have hheP : IsPureTau he_e := (hhe e).1
    have hheA : InAugPow 2 he_e := (hhe e).2
    split_ifs with he2
    · rcases (show e.val = 0 ∨ e.val = 1 by omega) with he0 | he1
      · have hp1 : prefixAut U (e.val + 1) = U r0 := by
          rw [he0]; simpa [r0] using prefixAut_succ U r0
        rw [hp1]
        change Ω ((T₁.comp (U r0)).hom he_e) = 0
        rw [hT₁_U0]
        obtain ⟨hp, ha⟩ := hpure_inv r0 hheP hheA
        exact (lemma_3_1_left_prefix_annihilation (φ r1)
          (isUnipotentAut_comp hG0inv_uni (hG r1)) hΘ0 hp ha).1
      · have hp2 : prefixAut U (e.val + 1) = (U r0).comp (U r1) := by
          rw [he1]
          have s1 := prefixAut_succ U r1
          have s0 := prefixAut_succ U r0
          simpa [r0, r1, s0] using s1
        rw [hp2]
        let GHat2 := (G r0).symm.comp (G r1)
        have hGHat2 : IsUnipotentAut GHat2 := isUnipotentAut_comp hG0inv_uni (hG r1)
        have hT_U01 : T₁.hom (((U r0).comp (U r1)).hom he_e) =
            GHat2.hom ((sigmaAut (φ r1)).hom ((G r1).inv he_e)) := by
          change ((T₁.comp (U r0)).comp (U r1)).hom he_e = _
          rw [hT₁_U0]
          simp only [U, GHat2, FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply]
        rw [hT_U01]
        obtain ⟨hp, ha⟩ := hpure_inv r1 hheP hheA
        exact (lemma_3_1_left_prefix_annihilation (φ r1) hGHat2 hΘ0 hp ha).2
    · let j := e.val - 2
      have hj_le : j ≤ C - 4 := by omega
      have hj3 : e.val + 1 = j + 3 := by omega
      rw [hj3]
      have hchain := suffixInvAut_eq_rightChain hC4 G φ j hj_le
      have hT_suf : T₁.hom ((suffixInvAut U (j + 3)).hom he_e) =
          (sigmaAut ψ₁).hom (rightChain α Gseq j (C - 4)
            ((G ⟨j + 3, by omega⟩).inv he_e)) := by
        change (sigmaAut ψ₁).hom (((G r0).inv.comp (suffixInvAut U (j + 3)).hom) he_e) = _
        rw [hchain]; rfl
      rw [hT_suf]
      obtain ⟨hp, ha⟩ := hpure_inv ⟨j + 3, by omega⟩ hheP hheA
      change pullFunc Ω (sigmaAut ψ₁).hom
        (rightChain α Gseq j (C - 4) ((G ⟨j + 3, by omega⟩).inv he_e)) = 0
      rw [hpull_Ω]
      exact (hAnn Φ_pre hΦ_pre _ hp ha).2 j hj_le
  have hdiff0 := hΩ_van _ hTsp
  rw [map_sub, map_add, map_sum, hΩ_h0, Finset.sum_eq_zero fun e _ => hΩ_sum e,
    hΩ_Xk, add_zero, zero_sub, neg_eq_zero] at hdiff0
  exact one_ne_zero hdiff0

private lemma no_clean_pow_modAug_from_calls [Nontrivial K] {C k : ℕ}
    (hk : 2 ≤ k) (hCk : C ≤ k)
    (G : Fin C → FreeAut K m) (φ : Fin C → (Fin (m + 1) → K))
    (hG : ∀ r, IsUnipotentAut (G r))
    (hU_mod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j))) : False := by
  let U := fun r : Fin C => FreeAut.conj (G r) (sigmaAut (φ r))
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · have hlist : List.ofFn U = [] := List.length_eq_zero_iff.mp (by simp [hC0])
    have h0 := hU_mod 0
    change ModAugEq (k + 1) ((FreeAut.listProd (List.ofFn U)).hom (genTau K 0))
      ((outAut k).hom (genTau K 0)) at h0
    rw [hlist, FreeAut.listProd_nil] at h0
    have hout0 : (outAut (K := K) (m := m) k).hom (genTau K 0) = genTau K 0 + (genX K m) ^ k := by
      simp [outAut]
    rw [hout0] at h0
    let w_Xk := FreeMonoid.ofList (List.replicate k (none : Sym m))
    have hlen : wordLen w_Xk < k + 1 := by
      unfold wordLen; simp [w_Xk]
    have hc := h0 w_Xk hlen
    have hdiff : (FreeAut.id : FreeAut K m).hom (genTau K 0) - (genTau K 0 + (genX K m) ^ k) =
        -(genX K m) ^ k := by simp
    rw [hdiff, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      coeff_pow_genX_replicate, neg_eq_zero] at hc
    exact one_ne_zero hc
  · let r0 : Fin C := ⟨0, hCpos⟩
    let ψ₁ := -φ r0
    let T₁ : FreeAut K m := (sigmaAut ψ₁).comp (G r0).symm
    have hG0inv_uni : IsUnipotentAut (G r0).symm := isUnipotentAut_symm (hG r0)
    have hT₁_pres : ∀ {A B : FreeAlg K m}, ModAugEq (k + 1) A B →
        ModAugEq (k + 1) (T₁.hom A) (T₁.hom B) :=
      firstCallInv_preserves_modAugEq (hG r0) (φ r0)
    have hT₁_U0 : T₁.comp (U r0) = (G r0).symm := firstCallInv_comp_call (G r0) (φ r0)
    have hpure_inv : ∀ (r : Fin C) {h : FreeAlg K m}, IsPureTau h → InAugPow 2 h →
        IsPureTau ((G r).inv h) ∧ InAugPow 1 ((G r).inv h) := fun r =>
      unipotent_inv_pureTau_augOne (hG r)
    by_cases hC1 : C = 1
    · obtain ⟨hh0P, _, _, hsp⟩ := thm_34_1_unipotent_telescoping hCpos hk G hG φ hU_mod 0
      have hsub0 : C - 1 = 0 := by omega
      rw [Finset.sum_eq_zero (fun e _ => Fin.elim0 (Fin.cast hsub0 e)), add_zero] at hsp
      let w_Xk := FreeMonoid.ofList (List.replicate k (none : Sym m))
      have hc := hsp w_Xk (by unfold wordLen; simp [w_Xk])
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        isPureTau_coeff_replicate_none hh0P (by omega), coeff_pow_genX_replicate,
        zero_sub, neg_eq_zero] at hc
      exact one_ne_zero hc
    · by_cases hC2 : C = 2
      · obtain ⟨hh0P, hh0A, hhe, hsp⟩ := thm_34_1_unipotent_telescoping hCpos hk G hG φ hU_mod 1
        have hTsp := hT₁_pres hsp
        rw [map_pow, T₁.hom_X, map_add] at hTsp
        let e0 : Fin (C - 1) := ⟨0, by omega⟩
        have hsum1 : (∑ e : Fin (C - 1),
            if e.val < 1 then (prefixAut U (e.val + 1)).hom
              ((G ⟨e.val + 1, by omega⟩).hom (genTau K 0) -
              genTau K 0 - ((G ⟨e.val, by omega⟩).hom (genTau K 0) - genTau K 0))
            else (suffixInvAut U (e.val + 1)).hom ((G ⟨e.val + 1, by omega⟩).hom (genTau K 0) -
              genTau K 0 - ((G ⟨e.val, by omega⟩).hom (genTau K 0) - genTau K 0))) =
            (U r0).hom ((G ⟨1, by omega⟩).hom (genTau K 0) - genTau K 0 -
              ((G r0).hom (genTau K 0) - genTau K 0)) := by
          rw [Finset.sum_eq_single e0]
          · have hp1 : prefixAut U 1 = U r0 := by
              have := prefixAut_succ U r0
              simpa [r0] using this
            dsimp only [e0]
            rw [ite_eq_left_iff.mpr fun h => (h Nat.zero_lt_one).elim, hp1]
          · intro b _ hb
            exfalso; apply hb; ext; omega
          · intro hnot; exact (hnot (Finset.mem_univ e0)).elim
        rw [hsum1] at hTsp
        set hTilde0 := (G r0).inv ((G r0).hom (genTau K 0) - genTau K 0 -
          ((G ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩).hom (genTau K 0) - genTau K 0))
        set hTilde1 := (G r0).inv ((G ⟨1, by omega⟩).hom (genTau K 0) - genTau K 0 -
          ((G r0).hom (genTau K 0) - genTau K 0))
        have hT0 : T₁.hom ((G r0).hom (genTau K 0) - genTau K 0 -
            ((G ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩).hom (genTau K 0) - genTau K 0)) =
            (sigmaAut ψ₁).hom hTilde0 := rfl
        have hT1 : T₁.hom ((U r0).hom ((G ⟨1, by omega⟩).hom (genTau K 0) - genTau K 0 -
            ((G r0).hom (genTau K 0) - genTau K 0))) = hTilde1 := by
          change (T₁.comp (U r0)).hom _ = hTilde1
          rw [hT₁_U0]; rfl
        rw [hT0, hT1] at hTsp
        obtain ⟨hhTilde0P, hhTilde0A⟩ := hpure_inv r0 hh0P hh0A
        obtain ⟨hhTilde1P, hhTilde1A⟩ := hpure_inv r0 (hhe e0).1 (hhe e0).2
        let Ω₂ := tensorLeftPow (ell 0) (k - 1) (ell (-ψ₁))
        have hΩ₂_van : ∀ Q : FreeAlg K m, InAugPow (k + 1) Q → Ω₂ Q = 0 := by
          intro Q hQ
          have hEq : k + 1 = (k - 1) + 2 := by omega
          rw [hEq] at hQ
          exact tensorLeftPow_vanishes_on_augPow 0 (ell_inLPlus _)
            (fun _ hR => ell_eq_zero_of_inAugPow_two _ hR) (k - 1) hQ
        have hΩ₂_Xk : Ω₂ ((genX K m) ^ k) = 1 := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs =>
            enter [2]
            rw [hk_eq]
          dsimp only [Ω₂]
          rw [tensorLeftPow_genX_pow 0 (ell_inLPlus _) (k - 1) 1, pow_one, ell_genX]
        have hΩ₂_h1 : Ω₂ hTilde1 = 0 := by
          obtain ⟨m', hm'⟩ : ∃ m', k - 1 = m' + 1 := ⟨k - 2, by omega⟩
          dsimp [Ω₂]
          rw [hm', tensorLeftPow]
          exact ctensor_ell0_left_annihilates_pureTau
            (tensorLeftPow_inLPlus (ell_inLPlus _) m') hhTilde1P hhTilde1A
        obtain ⟨m', hm'⟩ : ∃ m', k - 1 = m' + 1 := ⟨k - 2, by omega⟩
        obtain ⟨Φ, hΦ, hre⟩ :=
          tensorLeftPow_reassoc_right (θ := ψ₁) (ell_inLPlus (0 : Fin (m + 1) → K)) m'
        have hpull₂ : pullFunc Ω₂ (sigmaAut ψ₁).hom = ctensor Φ (ell 0) := by
          dsimp only [Ω₂]
          rw [tensorLeftPow_comp_sigmaAut, ell_comp_sigmaAut, zero_add, ell_comp_sigmaAut,
            neg_add_cancel, hm', hre]
        have hΩ₂_h0 : Ω₂ ((sigmaAut ψ₁).hom hTilde0) = 0 := by
          change pullFunc Ω₂ (sigmaAut ψ₁).hom hTilde0 = 0
          rw [hpull₂]
          exact ctensor_ell0_right_annihilates_pureTau hΦ hhTilde0P hhTilde0A
        have hdiff0 : Ω₂ (((sigmaAut ψ₁).hom hTilde0 + hTilde1) - (genX K m) ^ k) = 0 :=
          hΩ₂_van _ hTsp
        rw [map_sub, map_add, hΩ₂_h0, hΩ₂_h1, hΩ₂_Xk, add_zero, zero_sub, neg_eq_zero] at hdiff0
        exact one_ne_zero hdiff0
      · by_cases hC3 : C = 3
        · have hk3 : 3 ≤ k := by omega
          obtain ⟨hh0P, hh0A, hhe, hsp⟩ := thm_34_1_unipotent_telescoping hCpos hk G hG φ hU_mod 1
          have hTsp := hT₁_pres hsp
          rw [map_pow, T₁.hom_X, map_add] at hTsp
          let e0 : Fin (C - 1) := ⟨0, by omega⟩
          let e1 : Fin (C - 1) := ⟨1, by omega⟩
          let r1 : Fin C := ⟨1, by omega⟩
          let r2 : Fin C := ⟨2, by omega⟩
          have hsum2 : ∀ f : Fin (C - 1) → FreeAlg K m, ∑ e : Fin (C - 1), f e = f e0 + f e1 := by
            intro f
            have hsub2 : C - 1 = 2 := by omega
            let eqv : Fin 2 ≃ Fin (C - 1) := finCongr hsub2.symm
            rw [← Equiv.sum_comp eqv, Fin.sum_univ_two]
            rfl
          have hp1 : prefixAut U 1 = U r0 := by
            simpa [r0] using prefixAut_succ U r0
          have hs2 : suffixInvAut U 2 = (U r2).symm := by
            have hst := suffixInvAut_step U r2
            have hdrop : (List.ofFn U).drop (r2.val + 1) = [] :=
              List.drop_eq_nil_of_le (by simp [r2]; omega)
            have hnil : suffixInvAut U (r2.val + 1) = FreeAut.id := by simp [suffixInvAut, hdrop]
            rw [hnil, FreeAut.id_comp] at hst
            exact hst
          let fhat := fun r : Fin C => (G r).hom (genTau K 0) - genTau K 0
          have hterm_e0 : (if e0.val < 1 then
              (prefixAut U (e0.val + 1)).hom
                ((G ⟨e0.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
                  ((G ⟨e0.val, by omega⟩).hom (genTau K 0) - genTau K 0))
            else (suffixInvAut U (e0.val + 1)).hom
              ((G ⟨e0.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
                ((G ⟨e0.val, by omega⟩).hom (genTau K 0) - genTau K 0))) =
              (U r0).hom (fhat r1 - fhat r0) := by
            dsimp [e0]
            rw [hp1]
          have hterm_e1 : (if e1.val < 1 then
              (prefixAut U (e1.val + 1)).hom
                ((G ⟨e1.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
                  ((G ⟨e1.val, by omega⟩).hom (genTau K 0) - genTau K 0))
            else (suffixInvAut U (e1.val + 1)).hom
              ((G ⟨e1.val + 1, by omega⟩).hom (genTau K 0) - genTau K 0 -
                ((G ⟨e1.val, by omega⟩).hom (genTau K 0) - genTau K 0))) =
              (U r2).symm.hom (fhat r2 - fhat r1) := by
            dsimp [e1]
            rw [hs2]; rfl
          rw [hsum2, hterm_e0, hterm_e1, map_add] at hTsp
          set hTilde0 := (G r0).inv (fhat r0 - fhat ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩)
          set hTilde1 := (G r0).inv (fhat r1 - fhat r0)
          set hTilde2 := (G r2).inv (fhat r2 - fhat r1)
          let GHat3 := (G r0).symm.comp (G r2)
          have hGHat3 : IsUnipotentAut GHat3 := isUnipotentAut_comp hG0inv_uni (hG r2)
          have hTh0 : T₁.hom ((G r0).hom (genTau K 0) - genTau K 0 -
              ((G ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩).hom (genTau K 0) - genTau K 0)) =
              (sigmaAut ψ₁).hom hTilde0 := rfl
          have hTe0 : T₁.hom ((U r0).hom (fhat r1 - fhat r0)) = hTilde1 := by
            change (T₁.comp (U r0)).hom _ = hTilde1
            rw [hT₁_U0]; rfl
          have hTe1 : T₁.hom ((U r2).symm.hom (fhat r2 - fhat r1)) =
              (sigmaAut ψ₁).hom (GHat3.hom ((sigmaAut (-φ r2)).hom hTilde2)) := by
            dsimp only [U]
            rw [unipotentCall_symm]
            simp only [T₁, GHat3, hTilde2, FreeAut.conj, FreeAut.comp, FreeAut.symm,
              AlgHom.comp_apply]
          rw [hTh0, hTe0, hTe1] at hTsp
          obtain ⟨hhTilde0P, hhTilde0A⟩ := hpure_inv r0 hh0P hh0A
          obtain ⟨hhTilde1P, hhTilde1A⟩ := hpure_inv r0 (hhe e0).1 (hhe e0).2
          obtain ⟨hhTilde2P, hhTilde2A⟩ := hpure_inv r2 (hhe e1).1 (hhe e1).2
          let Ω₃ := tensorLeftPow (ell 0) (k - 2) (ctensor (ell (-ψ₁)) (ell (-ψ₁ + φ r2)))
          have hΞ_van3 : ∀ Q : FreeAlg K m, InAugPow 3 Q →
              ctensor (ell (-ψ₁)) (ell (-ψ₁ + φ r2)) Q = 0 := fun _ hQ =>
            ctensor_ell_vanishes_on_augPow (ell_inLPlus _)
              (fun _ hR => ell_eq_zero_of_inAugPow_two _ hR) hQ
          have hΩ₃_van : ∀ Q : FreeAlg K m, InAugPow (k + 1) Q → Ω₃ Q = 0 := by
            intro Q hQ
            have hEq : k + 1 = (k - 2) + 3 := by omega
            rw [hEq] at hQ
            exact tensorLeftPow_vanishes_on_augPow 0 (ctensor_inLPlus _ _) hΞ_van3 (k - 2) hQ
          have hΩ₃_Xk : Ω₃ ((genX K m) ^ k) = 1 := by
            have hk_eq : k = (k - 2) + 2 := by omega
            conv_lhs =>
              enter [2]
              rw [hk_eq]
            dsimp only [Ω₃]
            rw [tensorLeftPow_genX_pow 0 (ctensor_inLPlus _ _) (k - 2) 2,
              pow_two, ctensor_ell_genX_mul (-ψ₁) (ell_inLPlus _), ell_genX]
          have hΩ₃_h1 : Ω₃ hTilde1 = 0 := by
            obtain ⟨m', hm'⟩ : ∃ m', k - 2 = m' + 1 := ⟨k - 3, by omega⟩
            dsimp [Ω₃]
            rw [hm', tensorLeftPow]
            exact ctensor_ell0_left_annihilates_pureTau
              (tensorLeftPow_inLPlus (ctensor_inLPlus _ _) m') hhTilde1P hhTilde1A
          let α₃ : ℕ → (Fin (m + 1) → K) := fun _ => -φ r2
          let Gseq₃ : ℕ → FreeAut K m := fun _ => GHat3
          obtain ⟨_, _, _, hAnn₃⟩ :=
            lemma_4_1_recursive_right_chain α₃ Gseq₃ (fun _ => hGHat3) 0
          obtain ⟨m', hm'⟩ : ∃ m', k - 2 = m' + 1 := ⟨k - 3, by omega⟩
          obtain ⟨Φ_pre, hΦ_pre, hre⟩ :=
            tensorLeftPow_reassoc_right
              (ctensor_inLPlus (ell (0 : Fin (m + 1) → K)) (psiChain α₃ Gseq₃ 0))
              (θ := ψ₁) m'
          have hpull₃ : pullFunc Ω₃ (sigmaAut ψ₁).hom =
              ctensor Φ_pre (ctensor (ell 0) (psiChain α₃ Gseq₃ 0)) := by
            dsimp [Ω₃]
            rw [tensorLeftPow_comp_sigmaAut, ell_comp_sigmaAut, zero_add,
              ctensor_comp_sigmaAut, ell_comp_sigmaAut, ell_comp_sigmaAut, neg_add_cancel]
            have hadd : -ψ₁ + φ r2 + ψ₁ = -(-φ r2) := by abel
            rw [hadd, hm']
            exact hre
          have hΩ₃_h0 : Ω₃ ((sigmaAut ψ₁).hom hTilde0) = 0 := by
            change pullFunc Ω₃ (sigmaAut ψ₁).hom hTilde0 = 0
            rw [hpull₃]; exact (hAnn₃ Φ_pre hΦ_pre hTilde0 hhTilde0P hhTilde0A).1
          have hΩ₃_h2 : Ω₃ ((sigmaAut ψ₁).hom
              (GHat3.hom ((sigmaAut (-φ r2)).hom hTilde2))) = 0 := by
            change pullFunc Ω₃ (sigmaAut ψ₁).hom (rightChain α₃ Gseq₃ 0 0 hTilde2) = 0
            rw [hpull₃]; exact (hAnn₃ Φ_pre hΦ_pre hTilde2 hhTilde2P hhTilde2A).2 0 le_rfl
          have hdiff0 := hΩ₃_van _ hTsp
          rw [map_sub, map_add, map_add, hΩ₃_h0, hΩ₃_h1, hΩ₃_h2, hΩ₃_Xk] at hdiff0
          simp at hdiff0
        · exact no_clean_pow_modAug_ge4 hk hCk (by omega) G φ hG hU_mod

/-- Core `mod 𝔪^{k+1}` lower-bound engine (`covers both Theorem 34.3 and Corollary 34.4`):
    over any nontrivial commutative ring `K`, if `2 ≤ k` and `P.numCalls ≤ k`, then `progAut P`
    cannot match `outAut k` modulo `𝔪^{k+1}` across `(τ_0, …, τ_m)`. -/
theorem no_clean_pow_modAug [Nontrivial K] {P : RegProg K m} {k : ℕ}
    (hk : 2 ≤ k) (hCk : P.numCalls ≤ k)
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((progAut P).hom (genTau K j)) ((outAut k).hom (genTau K j))) : False := by
  obtain ⟨G, φ, hG, hU_mod⟩ := lemma_2_1_modAug_factorization (by omega : 1 ≤ k) hMod
  exact no_clean_pow_modAug_from_calls hk hCk G φ hG hU_mod

/-- **`Theorem 34.3` (All-`C`, All-Characteristic Lower Bound `C*_K(k) ≥ k + 1`):**
    Over every nontrivial commutative ring `K` (in particular every field `F` of arbitrary
    characteristic `p ≥ 0`), for every `k ≥ 2`, every `m ≥ 0`, and every `C ≤ k`, no `C`-call
    clean register program (active or passive, any finite shear degree) computes `X^k`. -/
theorem thm_34_3_allC_lower_bound {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {P : RegProg K m} {k : ℕ} (hk : 2 ≤ k) (hCk : P.numCalls ≤ k) :
    ¬ CleanlyComputesPowFree P k := by
  intro hClean
  refine no_clean_pow_modAug hk hCk fun j => ?_
  rw [← evalProgFree_eq_progAut]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [hClean.1]; simpa [outAut] using modAugEq_refl (k + 1) _
  · rw [hClean.2 i]; simpa [outAut] using modAugEq_refl (k + 1) _

end LowerBoundEngine

/-! ### `Corollary 34.4`: Finite-Dimensional `(k + 1) × (k + 1)` Matrix-Algebra Obstruction -/

section MatrixObstruction
variable {K : Type*} [CommRing K] {m : ℕ}

/-- Superdiagonal word-extractor matrix `M_sym L c ∈ Matrix (Fin (k + 1)) (Fin (k + 1)) K`. -/
private def superdiagMat (k : ℕ) (L : List (Sym m)) (c : Sym m) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun a b =>
    if ha : a.val < L.length then
      if b.val = a.val + 1 ∧ L[a.val]'ha = c then 1 else 0
    else 0

private lemma superdiagMat_isUpperTriangular (k : ℕ) (L : List (Sym m)) (c : Sym m) :
    (superdiagMat (K := K) k L c).IsUpperTriangular := by
  intro a b hba
  simp only [superdiagMat, Matrix.of_apply]
  have hlt : b.val < a.val := hba
  split_ifs with ha hcond
  · omega
  · rfl
  · rfl

private lemma superdiag_eval_off_diag (k : ℕ) (L : List (Sym m)) (u : Word m) :
    let x : Matrix (Fin (k + 1)) (Fin (k + 1)) K := superdiagMat k L none
    let tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      fun i => superdiagMat k L (some i)
    ∀ (a b : Fin (k + 1)), b.val ≠ a.val + wordLen u →
      (evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u)) a b = 0 := by
  intro x tau
  induction u using FreeMonoid.mulRecOn with
  | one =>
    intro a b hne
    have hab : a ≠ b := fun h => hne (by subst h; simp)
    have h1 : evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) 1) = 1 := by
      rw [map_one, map_one]
    rw [h1]
    exact Matrix.one_apply_ne hab
  | of_mul s us ih =>
    intro a b hne
    have hmul : evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * us)) =
        superdiagMat (K := K) k L s * evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) us) := by
      rw [map_mul, map_mul]
      congr 1
      cases s with
      | none => exact evalFreeInAlg_genX x tau
      | some i => exact evalFreeInAlg_genTau x tau i
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun mid _ => ?_
    by_cases hmid : mid.val = a.val + 1
    · have hb_ne : b.val ≠ mid.val + wordLen us := by
        rw [wordLen_mul, wordLen_of] at hne; omega
      rw [ih mid b hb_ne, mul_zero]
    · have h0 : superdiagMat (K := K) k L s a mid = 0 := by
        simp only [superdiagMat, Matrix.of_apply]
        split_ifs with ha hcond
        · exact (hmid hcond.1).elim
        · rfl
        · rfl
      rw [h0, zero_mul]

private lemma superdiag_eval_on_diag {k : ℕ} {L : List (Sym m)} (u : Word m) :
    let x : Matrix (Fin (k + 1)) (Fin (k + 1)) K := superdiagMat k L none
    let tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      fun i => superdiagMat k L (some i)
    ∀ (a b : Fin (k + 1)), b.val = a.val + wordLen u → a.val + wordLen u ≤ L.length →
      (evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u)) a b =
        if (L.drop a.val).take (wordLen u) = FreeMonoid.toList u then 1 else 0 := by
  intro x tau
  induction u using FreeMonoid.mulRecOn with
  | one =>
    intro a b hb _
    have hab : a = b := Fin.ext (by simpa using hb.symm)
    subst hab
    have h1 : evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) 1) = 1 := by
      rw [map_one, map_one]
    rw [h1]
    simp
  | of_mul s us ih =>
    intro a b hb hlen
    rw [wordLen_mul, wordLen_of] at hb hlen
    have hmul : evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * us)) =
        superdiagMat (K := K) k L s * evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) us) := by
      rw [map_mul, map_mul]
      congr 1
      cases s with
      | none => exact evalFreeInAlg_genX x tau
      | some i => exact evalFreeInAlg_genTau x tau i
    rw [hmul, Matrix.mul_apply]
    let mid0 : Fin (k + 1) := ⟨a.val + 1, by omega⟩
    rw [Finset.sum_eq_single mid0]
    · have ha_lt : a.val < L.length := by omega
      have h1 : superdiagMat (K := K) k L s a mid0 = if L[a.val]'ha_lt = s then 1 else 0 := by
        simp [superdiagMat, ha_lt, mid0]
      have h2 := ih mid0 b (by simp [mid0]; omega) (by simp [mid0]; omega)
      rw [h1, h2]
      have hdrop_cons : L.drop a.val = (L[a.val]'ha_lt) :: L.drop (a.val + 1) :=
        List.drop_eq_getElem_cons ha_lt
      have hmid0_val : mid0.val = a.val + 1 := rfl
      rw [hmid0_val, wordLen_mul, wordLen_of, Nat.add_comm 1 (wordLen us), hdrop_cons,
        List.take_succ_cons, FreeMonoid.toList_of_mul]
      simp only [List.cons.injEq]
      by_cases hsc : L[a.val]'ha_lt = s <;>
        by_cases hrest : (L.drop (a.val + 1)).take (wordLen us) = FreeMonoid.toList us <;>
        simp [hsc, hrest]
    · intro mid _ hne
      have hmid_ne : mid.val ≠ a.val + 1 := fun h => hne (Fin.ext h)
      have h0 : superdiagMat (K := K) k L s a mid = 0 := by
        simp only [superdiagMat, Matrix.of_apply]
        split_ifs with ha hcond
        · exact (hmid_ne hcond.1).elim
        · rfl
        · rfl
      rw [h0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ mid0)).elim

private lemma evalFreeInAlg_single_apply {N : ℕ}
    (x : Matrix (Fin N) (Fin N) K) (tau : Fin (m + 1) → Matrix (Fin N) (Fin N) K)
    (u : Word m) (c : K) (a b : Fin N) :
    (evalFreeInAlg x tau (MonoidAlgebra.single u c)) a b =
      c * (evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u)) a b := by
  have h : evalFreeInAlg x tau (MonoidAlgebra.single u c) =
      c • evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u) := by
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul]
  rw [h, Matrix.smul_apply, smul_eq_mul]

private lemma evalFreeInAlg_zero_of_ne_one {N : ℕ} {u : Word m} (hu1 : u ≠ 1) :
    evalFreeInAlg (0 : Matrix (Fin N) (Fin N) K) (fun _ => 0)
      (MonoidAlgebra.of K (Word m) u) = 0 := by
  cases u using FreeMonoid.mulCasesOn with
  | one => exact (hu1 rfl).elim
  | of_mul s us =>
    rw [(MonoidAlgebra.of K (Word m)).map_mul, map_mul]
    have hs0 : evalFreeInAlg (0 : Matrix (Fin N) (Fin N) K) (fun _ => 0)
        (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) = 0 := by
      cases s with
      | none => exact evalFreeInAlg_genX _ _
      | some i => exact evalFreeInAlg_genTau _ _ i
    rw [hs0, zero_mul]

private lemma upperTri_zero_implies_inAugPow {k : ℕ} {Δ : FreeAlg K m}
    (hZero : ∀ (x : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
      (tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      x.IsUpperTriangular → (∀ i, (tau i).IsUpperTriangular) → evalFreeInAlg x tau Δ = 0) :
    InAugPow (k + 1) Δ := by
  classical
  have h0_ut : (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) K).IsUpperTriangular :=
    fun _ _ _ => rfl
  have hc1 : Δ.coeff 1 = 0 := by
    have hev0 := hZero 0 (fun _ => 0) h0_ut (fun _ => h0_ut)
    have hentry := congrArg (fun M => M 0 0) hev0
    conv_lhs at hentry => rw [← MonoidAlgebra.sum_coeff_single Δ, map_finsuppSum, Finsupp.sum]
    rw [Matrix.sum_apply] at hentry
    have hsingle1 : ∑ u ∈ Δ.coeff.support,
        (evalFreeInAlg (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (fun _ => 0)
          (MonoidAlgebra.single u (Δ.coeff u))) 0 0 = Δ.coeff 1 := by
      by_cases h1mem : (1 : Word m) ∈ Δ.coeff.support
      · rw [Finset.sum_eq_single 1]
        · rw [evalFreeInAlg_single_apply]
          have h1 : evalFreeInAlg (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (fun _ => 0)
              (MonoidAlgebra.of K (Word m) 1) = 1 := by
            rw [map_one, map_one]
          rw [h1, Matrix.one_apply_eq, mul_one]
        · intro u _ hu1
          rw [evalFreeInAlg_single_apply, evalFreeInAlg_zero_of_ne_one hu1,
            Matrix.zero_apply, mul_zero]
        · intro hnot; exact (hnot h1mem).elim
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp h1mem).symm
        · intro u hu
          have hu1 : u ≠ 1 := fun h => h1mem (h ▸ hu)
          rw [evalFreeInAlg_single_apply, evalFreeInAlg_zero_of_ne_one hu1,
            Matrix.zero_apply, mul_zero]
    simpa [hsingle1] using hentry
  intro w hw
  rcases Nat.eq_zero_or_pos (wordLen w) with hw0 | hwpos
  · rw [wordLen_eq_zero_iff.mp hw0]; exact hc1
  · set L := FreeMonoid.toList w
    set d := wordLen w
    have hdk : d ≤ k := by omega
    have hLd : L.length = d := rfl
    let x : Matrix (Fin (k + 1)) (Fin (k + 1)) K := superdiagMat k L none
    let tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      fun i => superdiagMat k L (some i)
    have hev := hZero x tau (superdiagMat_isUpperTriangular k L none)
      (fun i => superdiagMat_isUpperTriangular k L (some i))
    let a0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
    let bd : Fin (k + 1) := ⟨d, by omega⟩
    have hentry := congrArg (fun M => M a0 bd) hev
    conv_lhs at hentry => rw [← MonoidAlgebra.sum_coeff_single Δ, map_finsuppSum, Finsupp.sum]
    rw [Matrix.sum_apply] at hentry
    have hoff : ∀ u : Word m, u ≠ w →
        (evalFreeInAlg x tau (MonoidAlgebra.single u (Δ.coeff u))) a0 bd = 0 := by
      intro u huw
      rw [evalFreeInAlg_single_apply]
      by_cases hlen_eq : wordLen u = d
      · rw [superdiag_eval_on_diag u a0 bd
          (by simp [a0, bd, hlen_eq]) (by simp [a0, hlen_eq, hLd])]
        have hne_list : (L.drop 0).take (wordLen u) ≠ FreeMonoid.toList u := by
          rw [hlen_eq, List.drop_zero, ← hLd, List.take_length]
          intro heq
          exact huw (FreeMonoid.ext_iff.mpr heq.symm)
        rw [ite_eq_right_iff.mpr fun h => (hne_list h).elim, mul_zero]
      · rw [superdiag_eval_off_diag k L u a0 bd (by simp [a0, bd]; omega), mul_zero]
    have hsum_eq : ∑ u ∈ Δ.coeff.support,
        (evalFreeInAlg x tau (MonoidAlgebra.single u (Δ.coeff u))) a0 bd = Δ.coeff w := by
      by_cases hwmem : w ∈ Δ.coeff.support
      · rw [Finset.sum_eq_single w]
        · rw [evalFreeInAlg_single_apply,
            superdiag_eval_on_diag w a0 bd (by simp [a0, bd, d]) (by simp [a0, hLd, d])]
          have htake : (L.drop 0).take d = FreeMonoid.toList w := by
            simp [L, ← hLd]
          rw [ite_eq_left_iff.mpr fun h => (h htake).elim, mul_one]
        · intro u _ huw; exact hoff u huw
        · intro hnot; exact (hnot hwmem).elim
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hwmem).symm
        · intro u hu; exact hoff u (fun h => hwmem (h ▸ hu))
    simpa [hsum_eq] using hentry

/-- **`Corollary 34.4` (Upper-Triangular `(k + 1) × (k + 1)` Matrix Obstruction):**
    Over any nontrivial commutative ring `K` (`in particular, every field F, including F_2`),
    for every `k ≥ 2` and `C ≤ k`, no `C`-call register program (active or passive, arbitrary
    `m ≥ 0`, arbitrary degree, with or without scalar constants) computes `x^k` cleanly on
    upper-triangular matrices in `Matrix (Fin (k + 1)) (Fin (k + 1)) K`. -/
theorem cor_34_4_upper_tri_matrix_obstruction {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {P : RegProg K m} {k : ℕ} (hk : 2 ≤ k) (hCk : P.numCalls ≤ k) :
    ¬ CleanlyComputesPowUpperTri P (k + 1) k := by
  intro hUT
  refine no_clean_pow_modAug hk hCk fun j => ?_
  refine upperTri_zero_implies_inAugPow fun x tau hx htau => ?_
  rw [map_sub, sub_eq_zero, ← evalProgInAlg_apply_eq]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [(hUT x tau hx htau).1]; simp [outAut]
  · rw [(hUT x tau hx htau).2 i]; simp [outAut]

/-- **`Corollary 34.4` (Full `Matrix (Fin (k + 1)) (Fin (k + 1)) K` Obstruction):** -/
theorem cor_34_4_matrix_obstruction {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {P : RegProg K m} {k : ℕ} (hk : 2 ≤ k) (hCk : P.numCalls ≤ k) :
    ¬ CleanlyComputesPowInAlg (Matrix (Fin (k + 1)) (Fin (k + 1)) K) P k := by
  intro hAll
  exact cor_34_4_upper_tri_matrix_obstruction hk hCk fun x tau _ _ => hAll x tau

end MatrixObstruction
end Cslib.Catalytic.NoncommPowering

end
