/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.GLBorelWeyl

import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.GLBruhatBNPair
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Schubert Normal Form, Bruhat Cell Cardinalities, and Flag Poincaré Factorization for `GL_n`

Establishes the unique Schubert normal form `g = u * P_π * b` on `GL_n(K)` over an arbitrary field
`K`, constructs computable `Fintype` instances for `glBorelSubgroup n F` and `glBruhatCell F π`,
and proves the finite-field Bruhat cell size `|B| * q ^ inv(π)`, Borel order
`(q - 1) ^ n * q ^ (n * (n - 1) / 2)`, Bruhat decomposition sum formula for `|GL_n(F)|`, and the
Mahonian flag Poincaré factorization.

## Main definitions

* `IsSchubertUnitUpper`: predicate for Schubert-reduced unit upper-triangular matrices relative to
  a permutation `π`.
* `GlSchubertFactor`: bundled triple `(perm, unitUpper, borel)` for a Schubert factorization in
  `GL_n(K)`.
* `bruhatInvCount`: computable inversion count `|{(i, j) | i < j ∧ π j < π i}|`.
* `instFintypeGlBorelSubgroup`, `instFintypeGlBruhatCell`: computable `Fintype` instances.

## Main results

* `gl_schubert_normal_form_existsUnique`: every `g ∈ GL_n(K)` has a unique Schubert factorization
  `g = u * P_π * b` with `IsSchubertUnitUpper π u` and `b ∈ B_n(K)`.
* `card_glBruhatCell`: `|B * P_π * B| = |B| * q ^ bruhatInvCount π`.
* `card_glBorelSubgroup`: `|B_n(F)| = (q - 1) ^ n * q ^ (n * (n - 1) / 2)`.
* `natCard_gl_eq_borel_mul_poincare`: `|GL_n(F)| = |B_n(F)| * ∑ π, q ^ bruhatInvCount π`.
* `flag_poincare_factorization`: `∑ π, q ^ bruhatInvCount π = ∏_{k < n} ∑_{j ≤ k} q ^ j`.

## Implementation notes

A single private equivalence parametrizing `B_n(F)` by diagonal units and strictly upper entries
drives both `instFintypeGlBorelSubgroup` and `card_glBorelSubgroup`.
-/

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

public section

assert_not_exists Real
assert_not_exists Complex

universe u

open scoped Matrix

/-! ### Schubert-reduced unit upper-triangular matrices and unique normal form -/

section SchubertNormalForm

variable {n : ℕ} {K : Type u} [Field K]

/-- Schubert-reduced unit upper-triangular matrix predicate for `π`. -/
structure IsSchubertUnitUpper {n : ℕ} {K : Type u} [Field K] (π : Equiv.Perm (Fin n))
    (u : Matrix.GeneralLinearGroup (Fin n) K) : Prop where
  /-- Every diagonal entry of `u` equals `1`. -/
  diag_one : ∀ i : Fin n, u.val i i = 1
  /-- Every strictly lower-triangular entry of `u` vanishes. -/
  lower_zero : ∀ i j : Fin n, j < i → u.val i j = 0
  /-- Strictly upper-triangular entries not inverted by `π⁻¹` vanish. -/
  nonInv_zero : ∀ i j : Fin n, i < j → π⁻¹ i < π⁻¹ j → u.val i j = 0

/-- Every Schubert-reduced unit upper-triangular matrix belongs to the Borel subgroup `B_n(K)`. -/
theorem IsSchubertUnitUpper.mem_borel {π : Equiv.Perm (Fin n)}
    {u : Matrix.GeneralLinearGroup (Fin n) K} (hu : IsSchubertUnitUpper π u) :
    u ∈ glBorelSubgroup n K :=
  (mem_glBorelSubgroup_iff u).mpr hu.lower_zero

/-- A Schubert factorization `(perm, unitUpper, borel)` of an element of `GL_n(K)`. -/
@[ext]
structure GlSchubertFactor (n : ℕ) (K : Type u) [Field K] where
  /-- The Weyl permutation `π ∈ Perm (Fin n)`. -/
  perm : Equiv.Perm (Fin n)
  /-- The Schubert-reduced unit upper-triangular factor `u`. -/
  unitUpper : Matrix.GeneralLinearGroup (Fin n) K
  /-- The right Borel factor `b ∈ B_n(K)`. -/
  borel : Matrix.GeneralLinearGroup (Fin n) K

/-- Unit upper-triangular matrix whose strictly upper entries in columns `< j` are already
Schubert-reduced relative to `π`. -/
private def IsSchubertColsCleaned (π : Equiv.Perm (Fin n)) (j : ℕ)
    (u : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  (∀ i : Fin n, u.val i i = 1) ∧
  (∀ i r : Fin n, r < i → u.val i r = 0) ∧
  (∀ (r c : Fin n), c.val < j → r < c → π⁻¹ r < π⁻¹ c → u.val r c = 0)

/-- Sweep non-inverted entries above the diagonal in column `j` bottom-to-top by pushing
transvections across `P_π` into the right Borel factor. -/
private lemma gl_schubert_sweep_col (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j < n)
    (u b : Matrix.GeneralLinearGroup (Fin n) K) (hu : IsSchubertColsCleaned π j u)
    (hb : b ∈ glBorelSubgroup n K) :
    ∃ (u' b' : Matrix.GeneralLinearGroup (Fin n) K),
      IsSchubertColsCleaned π (j + 1) u' ∧ b' ∈ glBorelSubgroup n K ∧
      u * glPermUnit K π * b = u' * glPermUnit K π * b' := by
  let colj : Fin n := ⟨j, hj⟩
  suffices hcol : ∀ (d : ℕ), d ≤ j →
      ∃ (u' b' : Matrix.GeneralLinearGroup (Fin n) K),
        IsSchubertColsCleaned π j u' ∧
        (∀ r : Fin n, j - d ≤ r.val → r < colj → π⁻¹ r < π⁻¹ colj → u'.val r colj = 0) ∧
        b' ∈ glBorelSubgroup n K ∧
        u * glPermUnit K π * b = u' * glPermUnit K π * b' by
    obtain ⟨u', b', ⟨hd', ht', hs'⟩, hcj, hb', heq'⟩ := hcol j le_rfl
    refine ⟨u', b', ⟨hd', ht', fun r c hc hrc hπrc => ?_⟩, hb', heq'⟩
    by_cases hcj' : c.val < j
    · exact hs' r c hcj' hrc hπrc
    · have hceq : c = colj := Fin.ext (show c.val = j by omega)
      rw [hceq] at hrc hπrc ⊢
      exact hcj r (by omega) hrc hπrc
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨u, b, hu, fun r hr hlt => by
      have : r.val < j := hlt
      omega, hb, rfl⟩
  | succ d ihd =>
    intro hdj
    obtain ⟨u₁, b₁, ⟨hd₁, ht₁, hs₁⟩, hcj₁, hb₁, heq₁⟩ := ihd (Nat.le_of_succ_le hdj)
    let rowi : Fin n := ⟨j - (d + 1), by omega⟩
    have hij : rowi < colj := by
      simp only [Fin.lt_def, rowi, colj]
      omega
    by_cases hπ : π⁻¹ rowi < π⁻¹ colj
    · let α : K := u₁.val rowi colj
      let tr := glTransvecUnit rowi colj (ne_of_lt hij) (-α)
      let trInv := glTransvecUnit rowi colj (ne_of_lt hij) α
      have htr_inv : tr * trInv = 1 := by
        simp only [tr, trInv, glTransvecUnit_mul_same, neg_add_cancel, glTransvecUnit_zero]
      have hconj_B : (glPermUnit K π)⁻¹ * trInv * glPermUnit K π ∈ glBorelSubgroup n K :=
        glPermUnit_inv_conj_transvec_mem_borel π hπ α
      refine ⟨u₁ * tr, (glPermUnit K π)⁻¹ * trInv * glPermUnit K π * b₁, ⟨?_, ?_, ?_⟩, ?_,
        (glBorelSubgroup n K).mul_mem hconj_B hb₁, ?_⟩
      · intro r
        simp only [tr, Units.val_mul, glTransvecUnit_val]
        by_cases hr : r = colj
        · subst hr
          rw [Matrix.mul_transvection_apply_same, ht₁ colj rowi hij, mul_zero, add_zero, hd₁]
        · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hr, hd₁]
      · intro r c hcr
        simp only [tr, Units.val_mul, glTransvecUnit_val]
        by_cases hc : c = colj
        · subst hc
          rw [Matrix.mul_transvection_apply_same, ht₁ r colj hcr,
            ht₁ r rowi (lt_trans hij hcr), mul_zero, add_zero]
        · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hc, ht₁ r c hcr]
      · intro r c hc hrc hπrc
        have hne : c ≠ colj := Fin.ne_of_val_ne (show c.val ≠ j by omega)
        simp only [tr, Units.val_mul, glTransvecUnit_val]
        rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hne, hs₁ r c hc hrc hπrc]
      · intro r hr hrc hπrc
        simp only [tr, Units.val_mul, glTransvecUnit_val, Matrix.mul_transvection_apply_same]
        by_cases hreq : r = rowi
        · subst hreq
          rw [hd₁ rowi, mul_one]
          exact add_neg_cancel α
        · have hgt : rowi < r := by
            have hne : r.val ≠ j - (d + 1) := fun h => hreq (Fin.ext h)
            simp only [Fin.lt_def, rowi]
            omega
          rw [ht₁ r rowi hgt, mul_zero, add_zero]
          have hge : j - d ≤ r.val := by
            have hlt_v : j - (d + 1) < r.val := hgt
            omega
          exact hcj₁ r hge hrc hπrc
      · rw [heq₁]
        calc
          u₁ * glPermUnit K π * b₁
              = u₁ * (tr * trInv) * glPermUnit K π * b₁ := by rw [htr_inv, mul_one]
          _ = (u₁ * tr) * glPermUnit K π *
                ((glPermUnit K π)⁻¹ * trInv * glPermUnit K π * b₁) := by
              simp only [mul_assoc, mul_inv_cancel_left]
    · refine ⟨u₁, b₁, ⟨hd₁, ht₁, hs₁⟩, fun r hr hrc hπrc => ?_, hb₁, heq₁⟩
      have hne : r ≠ rowi := fun h => hπ (h ▸ hπrc)
      have hgt : j - d ≤ r.val := by
        have : r.val ≠ j - (d + 1) := fun h => hne (Fin.ext h)
        omega
      exact hcj₁ r hgt hrc hπrc

/-- Existence of a Schubert normal form `g = u * P_π * b` on `GL_n(K)`. -/
private lemma gl_schubert_normal_form_exists (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ f : GlSchubertFactor n K,
      IsSchubertUnitUpper f.perm f.unitUpper ∧
      f.borel ∈ glBorelSubgroup n K ∧
      g = f.unitUpper * glPermUnit K f.perm * f.borel := by
  obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
  -- Normalize `b₁` to unit upper-triangular `u₀` by pushing its diagonal across `P_π`.
  let D := glDiagUnit (fun i => b₁.val i i) (glBorel_diag_ne_zero hb₁)
  have hD_B : D ∈ glBorelSubgroup n K := glDiagUnit_mem_borel _ _
  let u₀ := b₁ * D⁻¹
  have hu₀_B : u₀ ∈ glBorelSubgroup n K :=
    (glBorelSubgroup n K).mul_mem hb₁ ((glBorelSubgroup n K).inv_mem hD_B)
  have hu₀_diag : ∀ i : Fin n, u₀.val i i = 1 := fun i => by
    simp only [u₀, D, Units.val_mul, glDiagUnit_inv_val, Matrix.mul_diagonal]
    exact mul_inv_cancel₀ (glBorel_diag_ne_zero hb₁ i)
  let b' := (glPermUnit K π)⁻¹ * D * glPermUnit K π * b₂
  have hb'_B : b' ∈ glBorelSubgroup n K := by
    have hconjD : (glPermUnit K π)⁻¹ * D * glPermUnit K π ∈ glBorelSubgroup n K := by
      rw [mem_glBorelSubgroup_iff]
      intro a b hba
      simp only [Units.val_mul]
      rw [← glPermUnit_inv, ← inv_inv (glPermUnit K π), ← glPermUnit_inv,
        glPermUnit_conj_apply, inv_inv, glDiagUnit_val]
      exact Matrix.diagonal_apply_ne _ (fun h => ne_of_gt hba (π.injective h))
    exact (glBorelSubgroup n K).mul_mem hconjD hb₂
  have hstep0 : b₁ * glPermUnit K π * b₂ = u₀ * glPermUnit K π * b' := by
    simp only [u₀, b', mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  suffices hclean : ∀ (j : ℕ), j ≤ n →
      ∃ (u b : Matrix.GeneralLinearGroup (Fin n) K),
        IsSchubertColsCleaned π j u ∧ b ∈ glBorelSubgroup n K ∧
        u₀ * glPermUnit K π * b' = u * glPermUnit K π * b by
    obtain ⟨u, b, ⟨hdiag, htri, hsch⟩, hbB, heq⟩ := hclean n le_rfl
    exact ⟨⟨π, u, b⟩, ⟨hdiag, htri, fun r c hrc hπrc => hsch r c c.isLt hrc hπrc⟩, hbB,
      hstep0.trans heq⟩
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨u₀, b', ⟨hu₀_diag, (mem_glBorelSubgroup_iff u₀).mp hu₀_B,
      fun _ _ hc => absurd hc (Nat.not_lt_zero _)⟩, hb'_B, rfl⟩
  | succ j ih =>
    intro hjn
    obtain ⟨u, b, hu, hbB, heq⟩ := ih (Nat.le_of_succ_le hjn)
    obtain ⟨u', b', hu', hb', heq'⟩ := gl_schubert_sweep_col π hjn u b hu hbB
    exact ⟨u', b', hu', hb', heq.trans heq'⟩

/-- Uniqueness of a Schubert normal form `g = u * P_π * b` on `GL_n(K)`. -/
private lemma gl_schubert_normal_form_unique {g : Matrix.GeneralLinearGroup (Fin n) K}
    {f₁ f₂ : GlSchubertFactor n K}
    (hf₁ : IsSchubertUnitUpper f₁.perm f₁.unitUpper ∧ f₁.borel ∈ glBorelSubgroup n K ∧
      g = f₁.unitUpper * glPermUnit K f₁.perm * f₁.borel)
    (hf₂ : IsSchubertUnitUpper f₂.perm f₂.unitUpper ∧ f₂.borel ∈ glBorelSubgroup n K ∧
      g = f₂.unitUpper * glPermUnit K f₂.perm * f₂.borel) :
    f₂ = f₁ := by
  rcases f₁ with ⟨π, u, b⟩
  rcases f₂ with ⟨π₂, u₂, b₂⟩
  rcases hf₁ with ⟨hu, hb, hg⟩
  rcases hf₂ with ⟨hu₂, hb₂, hg₂⟩
  have hπ_eq : π₂ = π :=
    (gl_bruhatCell_existsUnique g).unique ⟨u₂, hu₂.mem_borel, b₂, hb₂, hg₂⟩
      ⟨u, hu.mem_borel, b, hb, hg⟩
  rcases hπ_eq with rfl
  let w : Matrix.GeneralLinearGroup (Fin n) K := u₂⁻¹ * u
  have hw_eq : w = glPermUnit K π₂ * (b₂ * b⁻¹) * (glPermUnit K π₂)⁻¹ := by
    have h1 : u₂ * glPermUnit K π₂ * b₂ = u * glPermUnit K π₂ * b := hg₂.symm.trans hg
    have h2 : u₂⁻¹ * (u₂ * glPermUnit K π₂ * b₂) * b⁻¹ * (glPermUnit K π₂)⁻¹ =
        u₂⁻¹ * (u * glPermUnit K π₂ * b) * b⁻¹ * (glPermUnit K π₂)⁻¹ := by rw [h1]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at h2
    simpa only [mul_assoc] using h2.symm
  have hw_B : w ∈ glBorelSubgroup n K :=
    (glBorelSubgroup n K).mul_mem ((glBorelSubgroup n K).inv_mem hu₂.mem_borel) hu.mem_borel
  have hw_diag : ∀ i : Fin n, w.val i i = 1 := by
    intro i
    have h1 : (u₂.val * w.val) i i = u.val i i := by
      change (u₂ * (u₂⁻¹ * u)).val i i = u.val i i
      simp only [mul_inv_cancel_left]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · rw [hu₂.diag_one i, hu.diag_one i, one_mul] at h1
      exact h1
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu₂.lower_zero i k hlt, zero_mul]
      · rw [(mem_glBorelSubgroup_iff w).mp hw_B k i hgt, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hw_zero_inv : ∀ i j : Fin n, π₂⁻¹ j < π₂⁻¹ i → w.val i j = 0 := by
    intro i j hinv
    rw [hw_eq]
    change ((glPermUnit K π₂).val * (b₂ * b⁻¹).val * (glPermUnit K π₂)⁻¹.val) i j = 0
    rw [glPermUnit_conj_apply]
    exact (mem_glBorelSubgroup_iff _).mp
      ((glBorelSubgroup n K).mul_mem hb₂ ((glBorelSubgroup n K).inv_mem hb))
      (π₂⁻¹ i) (π₂⁻¹ j) hinv
  have hw_zero_upper : ∀ d : ℕ, ∀ i j : Fin n, i < j → j.val - i.val = d → w.val i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hij hd
      have hmul : (u₂.val * w.val) i j = u.val i j := by
        change (u₂ * (u₂⁻¹ * u)).val i j = u.val i j
        simp only [mul_inv_cancel_left]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩)] at hmul
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, u₂.val i k * w.val k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
        by_cases hlt1 : k < i
        · rw [hu₂.lower_zero i k hlt1, zero_mul]
        · by_cases hgt2 : j < k
          · rw [(mem_glBorelSubgroup_iff w).mp hw_B k j hgt2, mul_zero]
          · have hlt2 : k < j := lt_of_le_of_ne (not_lt.mp hgt2) hkj
            have hgt1 : i < k := lt_of_le_of_ne (not_lt.mp hlt1) hki.symm
            have hgt1_v : i.val < k.val := hgt1
            rw [ih (j.val - k.val) (by omega) k j hlt2 rfl, mul_zero]
      rw [hrest, add_zero, hu₂.diag_one i, one_mul, hw_diag j, mul_one] at hmul
      rcases lt_or_gt_of_ne (fun h => ne_of_lt hij (π₂.symm.injective h)) with hlt | hgt
      · rw [hu₂.nonInv_zero i j hij hlt, hu.nonInv_zero i j hij hlt, add_zero] at hmul
        exact hmul
      · exact hw_zero_inv i j hgt
  have hw1 : w = 1 := by
    apply Units.ext
    ext i j
    change w.val i j = (1 : Matrix (Fin n) (Fin n) K) i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [hw_zero_upper (j.val - i.val) i j hlt rfl, Matrix.one_apply_ne (ne_of_lt hlt)]
    · rw [hw_diag i, Matrix.one_apply_eq]
    · rw [(mem_glBorelSubgroup_iff w).mp hw_B i j hgt, Matrix.one_apply_ne (ne_of_gt hgt)]
  have hu_eq : u₂ = u := by
    have hmul : u₂ * w = u := by simp only [w, mul_inv_cancel_left]
    rw [hw1, mul_one] at hmul
    exact hmul
  have hb_eq : b₂ = b := by
    rw [hw1] at hw_eq
    have h1 : glPermUnit K π₂ * (b₂ * b⁻¹) = glPermUnit K π₂ := by
      have hmul := congrArg (· * glPermUnit K π₂) hw_eq.symm
      simpa only [one_mul, mul_assoc, inv_mul_cancel, mul_one] using hmul
    exact mul_inv_eq_one.mp (mul_left_cancel (h1.trans (mul_one _).symm))
  exact GlSchubertFactor.ext rfl hu_eq hb_eq

/-- Unique Schubert normal form `g = u * P_π * b` on `GL_n(K)` over any field `K`. -/
theorem gl_schubert_normal_form_existsUnique (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃! f : GlSchubertFactor n K,
      IsSchubertUnitUpper f.perm f.unitUpper ∧
      f.borel ∈ glBorelSubgroup n K ∧
      g = f.unitUpper * glPermUnit K f.perm * f.borel := by
  obtain ⟨f, hf⟩ := gl_schubert_normal_form_exists g
  exact ⟨f, hf, fun _ hf₂ => gl_schubert_normal_form_unique hf hf₂⟩

end SchubertNormalForm

/-! ### Computable inversion count, `Fintype` instances, and finite-field cardinalities -/

section FiniteFieldPoincare

/-- Computable Bruhat inversion count `|{(i, j) | i < j ∧ π j < π i}|` of `π : Perm (Fin n)`. -/
@[expose] def bruhatInvCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.fst < p.snd ∧ π p.snd < π p.fst).card

private lemma bruhatInvCount_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    bruhatInvCount π⁻¹ = bruhatInvCount π := by
  unfold bruhatInvCount
  refine Finset.card_bij (fun p _ => (π⁻¹ p.snd, π⁻¹ p.fst)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hlt, hinv⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv, ?_⟩
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hlt
  · intro p₁ _ p₂ _ h
    have h1 := π.symm.injective (congrArg Prod.fst h)
    have h2 := π.symm.injective (congrArg Prod.snd h)
    exact Prod.ext h2 h1
  · intro p hp
    obtain ⟨_, hlt, hinv⟩ := Finset.mem_filter.mp hp
    refine ⟨(π p.snd, π p.fst), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv, ?_⟩, ?_⟩
    · rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hlt
    · exact Prod.ext (π.symm_apply_apply p.fst) (π.symm_apply_apply p.snd)

private lemma card_fin_strict_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.fst < p.snd).card =
      n * (n - 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p => p.fst < p.snd
    let S_old := S.filter fun p => p.snd ≠ Fin.last n
    let S_new := S.filter fun p => p.snd = Fin.last n
    have hdisj : Disjoint S_old S_new :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : S_old ∪ S_new = S := by
      ext p
      simp only [S_old, S_new, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hp => (em _).symm.imp (And.intro hp) (And.intro hp)⟩
    have hcard_old : S_old.card = n * (n - 1) / 2 := by
      rw [← ih]
      refine Finset.card_bij (fun p _ =>
          (⟨p.fst.val, by
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).left).right
              have h2 := (Finset.mem_filter.mp ‹_›).right
              have hlt : p.snd.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.snd.isLt)
                (fun heq => h2 (Fin.ext heq))
              exact lt_trans h1 hlt⟩,
           ⟨p.snd.val, by
              have h2 := (Finset.mem_filter.mp ‹_›).right
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp p.snd.isLt)
                (fun heq => h2 (Fin.ext heq))⟩))
        ?_ ?_ ?_
      · intro p hp
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).left).right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Fin.ext (congrArg (fun x => x.fst.val) h))
          (Fin.ext (congrArg (fun x => x.snd.val) h))
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).right
        refine ⟨(p.fst.castSucc, p.snd.castSucc), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, h1⟩, Fin.castSucc_ne_last p.snd⟩
    have hcard_new : S_new.card = n := by
      suffices h : S_new.card = (Finset.univ : Finset (Fin n)).card by
        simpa only [Finset.card_univ, Fintype.card_fin] using h
      refine Finset.card_bij (fun p hp =>
          ⟨p.fst.val, by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).left).right
            have h2 := (Finset.mem_filter.mp hp).right
            rw [h2] at h1
            exact h1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          ((Finset.mem_filter.mp hp₁).right.trans (Finset.mem_filter.mp hp₂).right.symm))
        (fun i _ => ⟨(i.castSucc, Fin.last n),
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.castSucc_lt_last⟩, rfl⟩,
          Fin.ext rfl⟩)
    have hS : S.card = S_old.card + S_new.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [hS, hcard_old, hcard_new]
    have hmul : 2 * (n * (n - 1) / 2 + n) = (n + 1) * n := by
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          have hsub : 2 * k + 1 - 1 = 2 * k := by omega
          rw [hsub]
          ring
      rw [mul_add, Nat.mul_div_cancel' heven]
      cases n with
      | zero => rfl
      | succ m =>
        rw [Nat.add_sub_cancel]
        ring
    rw [Nat.add_sub_cancel, ← hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private def glBorelOfPair {n : ℕ} {F : Type u} [Field F]
    (p : (Fin n → Fˣ) ×
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.fst < x.snd) → F)) :
    glBorelSubgroup n F :=
  let upSet := (Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.fst < x.snd
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if i = j then (p.fst i).val
    else if h : (i, j) ∈ upSet then p.snd ⟨(i, j), h⟩ else 0
  have htri : ∀ a b : Fin n, b < a → M a b = 0 := fun a b hba => by
    simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
    have hnot : (a, b) ∉ upSet := fun hm => lt_asymm (Finset.mem_filter.mp hm).right hba
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => htri a b hab)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simp only [M, Matrix.of_apply, ↓reduceIte]
      exact (p.fst i).ne_zero
  ⟨{ val := M
     inv := M.det⁻¹ • M.adjugate
     val_inv := by
       rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
     inv_val := by
       rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul] },
   (mem_glBorelSubgroup_iff _).mpr htri⟩

private lemma glBorelOfPair_val {n : ℕ} {F : Type u} [Field F]
    (p : (Fin n → Fˣ) ×
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.fst < x.snd) → F))
    (i j : Fin n) :
    (glBorelOfPair p).val.val i j =
      if i = j then (p.fst i).val
      else if h : (i, j) ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun x => x.fst < x.snd) then p.snd ⟨(i, j), h⟩ else 0 := by
  rfl

private def glBorelEquiv (n : ℕ) (F : Type u) [Field F] :
    glBorelSubgroup n F ≃
      (Fin n → Fˣ) ×
        (((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.fst < p.snd) → F) where
  toFun g :=
    (fun i => Units.mk0 (g.val.val i i) (glBorel_diag_ne_zero g.property i),
     fun p => g.val.val p.val.fst p.val.snd)
  invFun := glBorelOfPair
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    rw [glBorelOfPair_val]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.fst < p.snd) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hlt)),
        dite_eq_left_of_eq_true (eq_true hmem)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Units.val_mk0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hgt))]
      have hnot : (i, j) ∉ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.fst < p.snd) := fun hm => lt_asymm (Finset.mem_filter.mp hm).right hgt
      rw [dite_eq_right_of_eq_false (eq_false hnot),
        (mem_glBorelSubgroup_iff g.val).mp g.property i j hgt]
  right_inv p := by
    refine Prod.ext (funext fun i => Units.ext ?_) (funext fun x => ?_)
    · dsimp only
      rw [Units.val_mk0, glBorelOfPair_val]
      simp only [↓reduceIte]
    · have hlt : x.val.fst < x.val.snd := (Finset.mem_filter.mp x.property).right
      have hx : (x.val.fst, x.val.snd) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun q => q.fst < q.snd) := by
        simpa only [Prod.mk.eta] using x.property
      dsimp only
      rw [glBorelOfPair_val, ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hlt)),
        dite_eq_left_of_eq_true (eq_true hx)]

/-- Explicit computable `Fintype` instance on `glBorelSubgroup n F`. -/
@[no_expose] instance instFintypeGlBorelSubgroup (n : ℕ) (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] : Fintype (glBorelSubgroup n F) :=
  Fintype.ofEquiv _ (glBorelEquiv n F).symm

/-- Explicit computable `Fintype` instance on each Bruhat cell `{g // g ∈ glBruhatCell F π}`. -/
instance instFintypeGlBruhatCell {n : ℕ} (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (π : Equiv.Perm (Fin n)) : Fintype {g : Matrix.GeneralLinearGroup (Fin n) F //
      g ∈ glBruhatCell F π} :=
  letI : DecidableEq (Matrix.GeneralLinearGroup (Fin n) F) :=
    fun a b => decidable_of_iff (a.val = b.val) Units.ext_iff.symm
  Fintype.ofFinset
    ((Finset.univ : Finset (glBorelSubgroup n F × glBorelSubgroup n F)).image
      fun p => p.fst.val * glPermUnit F π * p.snd.val)
    (by
      intro g
      rw [Finset.mem_image]
      constructor
      · rintro ⟨p, _, rfl⟩
        exact ⟨p.fst.val, p.fst.property, p.snd.val, p.snd.property, rfl⟩
      · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        exact ⟨(⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩), Finset.mem_univ _, rfl⟩)

private def schubertUnitUpperOfFun {n : ℕ} {F : Type u} [Field F]
    (π : Equiv.Perm (Fin n))
    (f : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst) → F) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  let invSet := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if i = j then 1 else if h : (i, j) ∈ invSet then f ⟨(i, j), h⟩ else 0
  have htri : ∀ a b : Fin n, b < a → M a b = 0 := fun a b hba => by
    simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
    have hnot : (a, b) ∉ invSet := fun hm =>
      lt_asymm (Finset.mem_filter.mp hm).2.1 hba
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hdet1 : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => htri a b hab)]
    exact Finset.prod_eq_one fun i _ => by simp only [M, Matrix.of_apply, ↓reduceIte]
  { val := M
    inv := M.adjugate
    val_inv := by rw [Matrix.mul_adjugate, hdet1, one_smul]
    inv_val := by rw [Matrix.adjugate_mul, hdet1, one_smul] }

private lemma schubertUnitUpperOfFun_val {n : ℕ} {F : Type u} [Field F]
    (π : Equiv.Perm (Fin n))
    (f : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst) → F)
    (i j : Fin n) :
    (schubertUnitUpperOfFun π f).val i j =
      if i = j then 1
      else if h : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst) then f ⟨(i, j), h⟩ else 0 := by
  rfl

variable (n : ℕ) (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- Each finite-field Bruhat cell `B_n(F) * P_π * B_n(F)` has cardinality
`|B_n(F)| * |F| ^ bruhatInvCount π`. -/
theorem card_glBruhatCell (π : Equiv.Perm (Fin n)) :
    Fintype.card {g : Matrix.GeneralLinearGroup (Fin n) F // g ∈ glBruhatCell F π} =
      Fintype.card (glBorelSubgroup n F) * Fintype.card F ^ bruhatInvCount π := by
  let invSet := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst
  have hmkU_sch : ∀ f : invSet → F, IsSchubertUnitUpper π (schubertUnitUpperOfFun π f) := by
    intro f
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [schubertUnitUpperOfFun_val]
      simp only [↓reduceIte]
    · intro i j hji
      rw [schubertUnitUpperOfFun_val]
      simp only [ne_of_gt hji, ↓reduceIte]
      have hnot : (i, j) ∉ invSet := fun hm =>
        lt_asymm (Finset.mem_filter.mp hm).2.1 hji
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
    · intro i j hij hπij
      rw [schubertUnitUpperOfFun_val]
      simp only [ne_of_lt hij, ↓reduceIte]
      have hnot : (i, j) ∉ invSet := fun hm =>
        lt_asymm (Finset.mem_filter.mp hm).2.2 hπij
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
  let φ : (invSet → F) × glBorelSubgroup n F →
      {g : Matrix.GeneralLinearGroup (Fin n) F // g ∈ glBruhatCell F π} := fun p =>
    ⟨schubertUnitUpperOfFun π p.fst * glPermUnit F π * p.snd.val,
      ⟨schubertUnitUpperOfFun π p.fst, (hmkU_sch p.fst).mem_borel,
        p.snd.val, p.snd.property, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro p₁ p₂ h
      have huniq :
          GlSchubertFactor.mk π (schubertUnitUpperOfFun π p₁.fst) p₁.snd.val =
            GlSchubertFactor.mk π (schubertUnitUpperOfFun π p₂.fst) p₂.snd.val :=
        (gl_schubert_normal_form_existsUnique
          (schubertUnitUpperOfFun π p₁.fst * glPermUnit F π * p₁.snd.val)).unique
          ⟨hmkU_sch p₁.fst, p₁.snd.property, rfl⟩
          ⟨hmkU_sch p₂.fst, p₂.snd.property, congrArg Subtype.val h⟩
      have hu_eq : schubertUnitUpperOfFun π p₁.fst = schubertUnitUpperOfFun π p₂.fst :=
        congrArg GlSchubertFactor.unitUpper huniq
      have hb_eq : p₁.snd = p₂.snd := Subtype.ext (congrArg GlSchubertFactor.borel huniq)
      refine Prod.ext (funext fun x => ?_) hb_eq
      have hlt : x.val.fst < x.val.snd := (Finset.mem_filter.mp x.property).2.1
      have hent := congrFun (congrFun
        (congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) F => M.val) hu_eq)
        x.val.fst) x.val.snd
      rw [schubertUnitUpperOfFun_val, schubertUnitUpperOfFun_val] at hent
      have hx : (x.val.fst, x.val.snd) ∈ invSet := by simpa only [Prod.mk.eta] using x.property
      simp only [ne_of_lt hlt, ↓reduceIte] at hent
      rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hx)] at hent
      simpa only [Prod.mk.eta, Subtype.eta] using hent
    · rintro ⟨g, b₁, hb₁, b₂, hb₂, rfl⟩
      obtain ⟨⟨σ, u, b⟩, ⟨hu, hb, hgu⟩, _⟩ :=
        gl_schubert_normal_form_existsUnique (b₁ * glPermUnit F π * b₂)
      have hσπ : σ = π :=
        (gl_bruhatCell_existsUnique (b₁ * glPermUnit F π * b₂)).unique
          ⟨u, hu.mem_borel, b, hb, hgu⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rcases hσπ.symm with rfl
      let f : invSet → F := fun x => u.val x.val.fst x.val.snd
      have hmk_eq : schubertUnitUpperOfFun π f = u := by
        apply Units.ext
        ext i j
        rw [schubertUnitUpperOfFun_val]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hlt))]
          by_cases hmem : (i, j) ∈ invSet
          · rw [dite_eq_left_of_eq_true (eq_true hmem)]
          · rw [dite_eq_right_of_eq_false (eq_false hmem)]
            have hπlt : π⁻¹ i < π⁻¹ j := by
              have hnot : ¬ π⁻¹ j < π⁻¹ i := fun h => hmem (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hlt, h⟩)
              exact lt_of_le_of_ne (not_lt.mp hnot) (fun h => ne_of_lt hlt (π.symm.injective h))
            exact (hu.nonInv_zero i j hlt hπlt).symm
        · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hu.diag_one i]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hgt))]
          have hnot : (i, j) ∉ invSet := fun hm =>
            lt_asymm (Finset.mem_filter.mp hm).2.1 hgt
          rw [dite_eq_right_of_eq_false (eq_false hnot), hu.lower_zero i j hgt]
      refine ⟨(f, ⟨b, hb⟩), Subtype.ext ?_⟩
      change schubertUnitUpperOfFun π f * glPermUnit F π * b = b₁ * glPermUnit F π * b₂
      rw [hmk_eq, ← hgu]
  rw [Fintype.card_congr (Equiv.ofBijective φ hφ_bij).symm, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, mul_comm]
  congr 2
  exact bruhatInvCount_inv π

/-- Order of the upper-triangular Borel subgroup `B_n(F)` over a finite field `F`. -/
theorem card_glBorelSubgroup :
    Fintype.card (glBorelSubgroup n F) =
      (Fintype.card F - 1) ^ n * Fintype.card F ^ (n * (n - 1) / 2) := by
  rw [Fintype.card_congr (glBorelEquiv n F), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_units F, Fintype.card_coe, card_fin_strict_pairs]

/-- Bruhat cell decomposition formula for `|GL_n(F)|`. -/
theorem natCard_gl_eq_borel_mul_poincare :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card (glBorelSubgroup n F) *
        ∑ π : Equiv.Perm (Fin n), Fintype.card F ^ bruhatInvCount π := by
  let φ : (Σ π : Equiv.Perm (Fin n), {g : Matrix.GeneralLinearGroup (Fin n) F //
      g ∈ glBruhatCell F π}) → Matrix.GeneralLinearGroup (Fin n) F := fun x => x.snd.val
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ h
      change x₁.snd.val = x₂.snd.val at h
      have hπ : x₁.fst = x₂.fst :=
        (gl_bruhatCell_existsUnique x₁.snd.val).unique x₁.snd.property (h ▸ x₂.snd.property)
      cases x₁ with
      | mk π₁ g₁ =>
        cases x₂ with
        | mk π₂ g₂ =>
          dsimp only at hπ
          subst hπ
          exact congrArg (Sigma.mk π₁) (Subtype.ext h)
    · intro g
      obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
      exact ⟨⟨π, ⟨b₁ * glPermUnit F π * b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij).symm, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [card_glBruhatCell n F]
  rw [Finset.mul_sum]

/-- Mahonian flag Poincaré polynomial factorization for the symmetric group `S_n`. -/
theorem flag_poincare_factorization (n : ℕ) (F : Type u) [Field F] [Fintype F] :
    (∑ π : Equiv.Perm (Fin n), Fintype.card F ^ bruhatInvCount π) =
      ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), Fintype.card F ^ j := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hgeom : ∀ k : ℕ, (q - 1) * ∑ j ∈ Finset.range (k + 1), q ^ j = q ^ (k + 1) - 1 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        pow_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, ← pow_succ']
      have hle : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hle2 : q ^ (k + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      omega
  have hGL_prod : Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card (glBorelSubgroup n F) *
        ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j := by
    rw [Matrix.card_GL_field n, card_glBorelSubgroup n F]
    have hrec : ∀ m : ℕ, ∏ i : Fin m, (q ^ m - q ^ i.val) =
        (q - 1) ^ m * q ^ (m * (m - 1) / 2) *
          ∏ k ∈ Finset.range m, ∑ j ∈ Finset.range (k + 1), q ^ j := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.prod_univ_succ, Fin.val_zero, pow_zero]
        have hshift : ∏ i : Fin m, (q ^ (m + 1) - q ^ i.succ.val) =
            q ^ m * ∏ i : Fin m, (q ^ m - q ^ i.val) := by
          have hterm : ∀ i : Fin m, q ^ (m + 1) - q ^ i.succ.val = q * (q ^ m - q ^ i.val) :=
            fun i => by rw [Fin.val_succ, pow_succ', pow_succ', Nat.mul_sub]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        have htri : (m + 1) * m / 2 = m + m * (m - 1) / 2 := by
          rcases m with _ | m
          · simp
          · have : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
            rw [Nat.add_sub_cancel, this, Nat.mul_add_div (by omega)]
        rw [hshift, ih, Finset.prod_range_succ, ← hgeom m, Nat.add_sub_cancel, htri, pow_add,
          pow_succ]
        ring
    exact hrec n
  have hB_pos : 0 < Fintype.card (glBorelSubgroup n F) := by
    rw [card_glBorelSubgroup n F]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  exact Nat.eq_of_mul_eq_mul_left hB_pos
    ((natCard_gl_eq_borel_mul_poincare n F).symm.trans hGL_prod)

end FiniteFieldPoincare

end

end Cslib.GroupTheory.SymplecticPSLAndBruhat
