/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.GLBorelWeyl

/-!
# Tits `(B, N)`-Pair and Bruhat Decomposition of `GL_n(K)`

Proves that the Borel subgroup `glBorelSubgroup n K`, monomial subgroup `glMonomialSubgroup n K`,
and adjacent-transposition simple reflections `glSimpleReflSet n K` form a Tits `(B, N)`-pair on
`GL_n(K)` over any field `K`, yielding the unique Bruhat double-coset decomposition and the exact
count `2 ^ (n - 1)` of standard parabolic subgroups containing `B_n(K)`.

## Main results

* `gl_exists_bruhat`: Bruhat Gaussian elimination `g = b₁ * P_π * b₂` in `GL_n(K)`.
* `gl_isTitsBNPair`: `(B_n(K), N_n(K), S_n)` satisfies `IsTitsBNPair` over every field `K`.
* `gl_bruhatCell_existsUnique`: every `g ∈ GL_n(K)` lies in a unique Bruhat cell `glBruhatCell K π`.
* `gl_standardParabolic_card`: there are exactly `2 ^ (n - 1)` subgroups of `GL_n(K)` containing
  the Borel subgroup `B_n(K)`.

## Implementation notes

Upper-triangular column and row elimination units (`glColElimUnit`, `glRowElimUnit`) are factored
as square-zero rank-1 perturbations of the identity so that their left/right inverse and
multiplication formulas are proved once and reused across the Bruhat induction.
-/

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

public section

universe u

open scoped Matrix

/-! ### Upper-triangular column and row elimination units -/

section EliminationUnits

variable {n : ℕ} {K : Type u} [Field K]

/-- Matrix `I + ∑_{a < r₀} v a • E_{a, r₀}` eliminating entries above pivot row `r₀`. -/
private def glColElimMat (r₀ : Fin n) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a = b then 1 else if a < r₀ ∧ b = r₀ then v a else 0

private lemma glColElimMat_mul_apply (r₀ : Fin n) (v : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (glColElimMat r₀ v * M) a b = if a < r₀ then M a b + v a * M r₀ b else M a b := by
  rw [Matrix.mul_apply]
  by_cases ha : a < r₀
  · have har : a ≠ r₀ := ne_of_lt ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ r₀⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase a).erase r₀, glColElimMat r₀ v a l * M l b = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hlr : l ≠ r₀ := (Finset.mem_erase.mp hl).left
      have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
      simp [glColElimMat, hla.symm, hlr]
    rw [hrest, add_zero]
    simp [glColElimMat, ha, har]
  · rw [Finset.sum_eq_single a]
    · simp [glColElimMat, ha]
    · intro l _ hla
      simp [glColElimMat, hla.symm, ha]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma glColElimMat_mul_neg (r₀ : Fin n) (v : Fin n → K) :
    glColElimMat r₀ v * glColElimMat r₀ (-v) = 1 := by
  ext a b
  rw [glColElimMat_mul_apply, Matrix.one_apply]
  by_cases ha : a < r₀
  · have har : a ≠ r₀ := ne_of_lt ha
    simp only [ha, ↓reduceIte, glColElimMat, Matrix.of_apply, Pi.neg_apply, lt_irrefl, false_and]
    by_cases hb : b = r₀
    · subst hb
      simp [har]
    · simp [hb, Ne.symm hb]
  · simp [ha, glColElimMat]

private def glColElimUnit (r₀ : Fin n) (v : Fin n → K) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := glColElimMat r₀ v
  inv := glColElimMat r₀ (-v)
  val_inv := glColElimMat_mul_neg r₀ v
  inv_val := by simpa only [neg_neg] using glColElimMat_mul_neg r₀ (-v)

private lemma glColElimUnit_mem_borel (r₀ : Fin n) (v : Fin n → K) :
    glColElimUnit r₀ v ∈ glBorelSubgroup n K := by
  rw [mem_glBorelSubgroup_iff]
  intro a b hba
  change glColElimMat r₀ v a b = 0
  simp only [glColElimMat, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
  have hnot : ¬ (a < r₀ ∧ b = r₀) := by
    rintro ⟨h1, rfl⟩
    exact lt_asymm h1 hba
  simp [hnot]

/-- Matrix `I + ∑_{c₀ < b} w b • E_{c₀, b}` eliminating entries right of pivot column `c₀`. -/
private def glRowElimMat (c₀ : Fin n) (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a = b then 1 else if a = c₀ ∧ c₀ < b then w b else 0

private lemma mul_glRowElimMat_apply (c₀ : Fin n) (w : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (M * glRowElimMat c₀ w) a b = if c₀ < b then M a b + M a c₀ * w b else M a b := by
  rw [Matrix.mul_apply]
  by_cases hb : c₀ < b
  · have hne : c₀ ≠ b := ne_of_lt hb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c₀⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase b).erase c₀, M a l * glRowElimMat c₀ w l b = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hlc : l ≠ c₀ := (Finset.mem_erase.mp hl).left
      have hlb : l ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
      simp [glRowElimMat, hlb, hlc]
    rw [hrest, add_zero]
    simp [glRowElimMat, hb, hne]
  · rw [Finset.sum_eq_single b]
    · simp [glRowElimMat, hb]
    · intro l _ hlb
      simp [glRowElimMat, hlb, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma glRowElimMat_mul_neg (c₀ : Fin n) (w : Fin n → K) :
    glRowElimMat c₀ w * glRowElimMat c₀ (-w) = 1 := by
  ext a b
  rw [mul_glRowElimMat_apply, Matrix.one_apply]
  by_cases hb : c₀ < b
  · have hne : c₀ ≠ b := ne_of_lt hb
    simp only [hb, ↓reduceIte, glRowElimMat, Matrix.of_apply, Pi.neg_apply, lt_irrefl, and_false]
    by_cases ha : a = c₀
    · subst ha
      simp [hne]
    · simp [ha]
  · simp [hb, glRowElimMat]

private def glRowElimUnit (c₀ : Fin n) (w : Fin n → K) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := glRowElimMat c₀ w
  inv := glRowElimMat c₀ (-w)
  val_inv := glRowElimMat_mul_neg c₀ w
  inv_val := by simpa only [neg_neg] using glRowElimMat_mul_neg c₀ (-w)

private lemma glRowElimUnit_mem_borel (c₀ : Fin n) (w : Fin n → K) :
    glRowElimUnit c₀ w ∈ glBorelSubgroup n K := by
  rw [mem_glBorelSubgroup_iff]
  intro a b hba
  change glRowElimMat c₀ w a b = 0
  simp only [glRowElimMat, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
  have hnot : ¬ (a = c₀ ∧ c₀ < b) := by
    rintro ⟨rfl, h1⟩
    exact lt_asymm h1 hba
  simp [hnot]

end EliminationUnits

/-! ### Bruhat Gaussian elimination in `GL_n(K)` -/

section BruhatDecomposition

variable {n : ℕ} {K : Type u} [Field K]

/-- Every invertible matrix `g ∈ GL_n(K)` admits a Bruhat factorization `g = b₁ * P_π * b₂`
with `b₁, b₂ ∈ B_n(K)` and `π ∈ Perm (Fin n)`. -/
theorem gl_exists_bruhat (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ (π : Equiv.Perm (Fin n)) (b₁ b₂ : Matrix.GeneralLinearGroup (Fin n) K),
      b₁ ∈ glBorelSubgroup n K ∧ b₂ ∈ glBorelSubgroup n K ∧ g = b₁ * glPermUnit K π * b₂ := by
  -- Inductively clear the first `k` columns and their pivot rows using Borel row/column moves.
  suffices h : ∀ (k : ℕ) (hk : k ≤ n), ∃ (b₁ b₂ : Matrix.GeneralLinearGroup (Fin n) K),
      b₁ ∈ glBorelSubgroup n K ∧ b₂ ∈ glBorelSubgroup n K ∧
      ∃ (f : Fin k ↪ Fin n),
        ∀ (c : Fin k),
          (∀ r : Fin n, (b₁.val * g.val * b₂.val) r ⟨c.val, by omega⟩ =
            if r = f c then 1 else 0) ∧
          (∀ j : Fin n, (b₁.val * g.val * b₂.val) (f c) j =
            if j.val = c.val then 1 else 0) by
    obtain ⟨b₁, b₂, hb₁, hb₂, f, hf⟩ := h n le_rfl
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
    refine ⟨π, b₁⁻¹, b₂⁻¹, (glBorelSubgroup n K).inv_mem hb₁,
      (glBorelSubgroup n K).inv_mem hb₂, ?_⟩
    have hprod : b₁ * g * b₂ = glPermUnit K π := by
      apply Units.ext
      ext r j
      rw [glPermUnit_val]
      exact (hf j).left r
    rw [← hprod]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, 1, (glBorelSubgroup n K).one_mem, (glBorelSubgroup n K).one_mem,
      ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun c => Fin.elim0 c⟩
  | succ k ih =>
    intro hkn
    obtain ⟨b₁, b₂, hb₁, hb₂, f, hf⟩ := ih (Nat.le_of_succ_le hkn)
    set M := b₁ * g * b₂
    let colk : Fin n := ⟨k, by omega⟩
    -- Phase 1: Pick the lowest nonzero entry `r₀` in column `k`.
    have hcol_ne : ∃ r : Fin n, M.val r colk ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdet0 : M.val.det = 0 := Matrix.det_eq_zero_of_column_eq_zero colk hall
      exact ((Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit).ne_zero hdet0
    let _ : DecidablePred (fun r : Fin n => M.val r colk ≠ 0) := Classical.decPred _
    let S_nz : Finset (Fin n) := Finset.univ.filter fun r : Fin n => M.val r colk ≠ 0
    have hSnz : S_nz.Nonempty := by
      obtain ⟨r, hr⟩ := hcol_ne
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r₀ : Fin n := S_nz.max' hSnz
    have hr₀_ne : M.val r₀ colk ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hSnz)).right
    have hr₀_max : ∀ r : Fin n, r₀ < r → M.val r colk = 0 := by
      intro r hgt
      by_contra hne
      have hle : r ≤ r₀ :=
        Finset.le_max' S_nz r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
      exact not_lt.mpr hle hgt
    have hr₀_fresh : ∀ c : Fin k, f c ≠ r₀ := by
      intro c heq
      have h0 := (hf c).right colk
      rw [heq] at h0
      have hne : colk.val ≠ c.val := by
        dsimp only [colk]
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h0
      exact hr₀_ne h0
    -- Phase 2: Scale column `k` so `(r₀, k)` becomes `1`.
    let dFun : Fin n → K := fun j => if j = colk then (M.val r₀ colk)⁻¹ else 1
    have hdFun_ne : ∀ j : Fin n, dFun j ≠ 0 := fun j => by
      by_cases hj : j = colk
      · simp [dFun, hj, hr₀_ne]
      · simp [dFun, hj]
    let D : Matrix.GeneralLinearGroup (Fin n) K := glDiagUnit dFun hdFun_ne
    have hD_B : D ∈ glBorelSubgroup n K := glDiagUnit_mem_borel dFun hdFun_ne
    set M₁ := M * D
    have hM₁_apply : ∀ a b : Fin n, M₁.val a b =
        if b = colk then M.val a colk * (M.val r₀ colk)⁻¹ else M.val a b := by
      intro a b
      simp only [M₁, D, Units.val_mul, glDiagUnit_val, Matrix.mul_diagonal]
      by_cases hb : b = colk
      · subst hb
        simp [dFun]
      · simp [dFun, hb]
    have hM₁_r0k : M₁.val r₀ colk = 1 := by
      rw [hM₁_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_inv_cancel₀ hr₀_ne]
    -- Phase 3: Clear entries above `r₀` in column `k` by left multiplication with `E_L ∈ B`.
    let E_L : Matrix.GeneralLinearGroup (Fin n) K :=
      glColElimUnit r₀ (fun a => -M₁.val a colk)
    have hEL_B : E_L ∈ glBorelSubgroup n K := glColElimUnit_mem_borel r₀ _
    set M₂ := E_L * M₁
    have hM₂_apply : ∀ a b : Fin n, M₂.val a b =
        if a < r₀ then M₁.val a b - M₁.val a colk * M₁.val r₀ b else M₁.val a b := by
      intro a b
      change (glColElimMat r₀ (fun x => -M₁.val x colk) * M₁.val) a b = _
      rw [glColElimMat_mul_apply]
      simp only [neg_mul, sub_eq_add_neg]
    have hM₂_colk : ∀ r : Fin n, M₂.val r colk = if r = r₀ then 1 else 0 := by
      intro r
      rw [hM₂_apply]
      by_cases hr : r < r₀
      · simp [hr, ne_of_lt hr, hM₁_r0k]
      · by_cases hreq : r = r₀
        · subst hreq
          simp [hM₁_r0k]
        · have hgt : r₀ < r := lt_of_le_of_ne (not_lt.mp hr) (Ne.symm hreq)
          simp [hr, hreq, hM₁_apply, hr₀_max r hgt]
    -- Phase 4: Clear entries to the right of `k` in row `r₀` via right multiplication by `E_R`.
    let E_R : Matrix.GeneralLinearGroup (Fin n) K :=
      glRowElimUnit colk (fun b => -M₂.val r₀ b)
    have hER_B : E_R ∈ glBorelSubgroup n K := glRowElimUnit_mem_borel colk _
    set M₃ := M₂ * E_R
    have hM₃_apply : ∀ a b : Fin n, M₃.val a b =
        if colk < b then M₂.val a b - M₂.val a colk * M₂.val r₀ b else M₂.val a b := by
      intro a b
      change (M₂.val * glRowElimMat colk (fun y => -M₂.val r₀ y)) a b = _
      rw [mul_glRowElimMat_apply]
      simp only [mul_neg, sub_eq_add_neg]
    -- Phase 5: Extend the pivot embedding `f` to `Fin (k + 1)` and check all cleared rows/columns.
    let f' : Fin (k + 1) ↪ Fin n :=
      { toFun := fun c => if hc : c.val < k then f ⟨c.val, hc⟩ else r₀
        inj' := by
          intro a b hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (f.injective hab))
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd hab (hr₀_fresh ⟨a.val, ha⟩)
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd hab.symm (hr₀_fresh ⟨b.val, hb⟩)
          · exact Fin.ext (by omega) }
    refine ⟨E_L * b₁, b₂ * D * E_R, (glBorelSubgroup n K).mul_mem hEL_B hb₁,
      (glBorelSubgroup n K).mul_mem ((glBorelSubgroup n K).mul_mem hb₂ hD_B) hER_B, f', ?_⟩
    have hM₃_eq : (E_L * b₁).val * g.val * (b₂ * D * E_R).val = M₃.val := by
      simp only [M₃, M₂, M₁, M, Units.val_mul, Matrix.mul_assoc]
    rw [hM₃_eq]
    intro c
    by_cases hc : c.val < k
    · have hfc : f' c = f ⟨c.val, hc⟩ := by
        change (if hc' : c.val < k then f ⟨c.val, hc'⟩ else r₀) = f ⟨c.val, hc⟩
        simp only [hc, ↓reduceDIte]
      have hck : (⟨c.val, by omega⟩ : Fin n) ≠ colk :=
        Fin.ne_of_val_ne (show c.val ≠ k by omega)
      have hck_lt : ¬ colk < ⟨c.val, by omega⟩ := by
        simp only [Fin.lt_def, colk]
        omega
      have hM₁_c : ∀ r : Fin n,
          M₁.val r ⟨c.val, by omega⟩ = if r = f ⟨c.val, hc⟩ then 1 else 0 := by
        intro r
        rw [hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false hck)]
        exact (hf ⟨c.val, hc⟩).left r
      have hM₁_r0c : M₁.val r₀ ⟨c.val, by omega⟩ = 0 := by
        rw [hM₁_c]
        exact ite_eq_right_of_eq_false _ _ (eq_false (hr₀_fresh ⟨c.val, hc⟩).symm)
      have hM₁_fck : M₁.val (f ⟨c.val, hc⟩) colk = 0 := by
        rw [hM₁_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have h0 : M.val (f ⟨c.val, hc⟩) colk = if colk.val = c.val then 1 else 0 :=
          (hf ⟨c.val, hc⟩).right colk
        have hne : colk.val ≠ c.val := by
          dsimp only [colk]
          omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h0
        rw [h0, zero_mul]
      rw [hfc]
      constructor
      · intro r
        rw [hM₃_apply, ite_eq_right_of_eq_false _ _ (eq_false hck_lt), hM₂_apply]
        by_cases hr : r < r₀
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), hM₁_r0c, mul_zero, sub_zero, hM₁_c]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), hM₁_c]
      · intro j
        rw [hM₃_apply, hM₂_apply]
        have hM₂_fc : ∀ x : Fin n,
            M₂.val (f ⟨c.val, hc⟩) x = M₁.val (f ⟨c.val, hc⟩) x := fun x => by
          rw [hM₂_apply]
          by_cases hlt : f ⟨c.val, hc⟩ < r₀
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hM₁_fck, zero_mul, sub_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        have hM₂_fck : M₂.val (f ⟨c.val, hc⟩) colk = 0 := by rw [hM₂_fc, hM₁_fck]
        by_cases hjb : colk < j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hjb), hM₂_fck, zero_mul, sub_zero, ← hM₂_apply,
            hM₂_fc, hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hjb))]
          exact (hf ⟨c.val, hc⟩).right j
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjb), ← hM₂_apply, hM₂_fc]
          by_cases hjk : j = colk
          · subst hjk
            rw [hM₁_fck]
            have hne : colk.val ≠ c.val := by
              dsimp only [colk]
              omega
            exact (ite_eq_right_of_eq_false _ _ (eq_false hne)).symm
          · rw [hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false hjk)]
            exact (hf ⟨c.val, hc⟩).right j
    · have hck_val : c.val = k := by omega
      have hfc : f' c = r₀ := by
        change (if hc' : c.val < k then f ⟨c.val, hc'⟩ else r₀) = r₀
        simp only [hc, ↓reduceDIte]
      have hceq : (⟨c.val, by omega⟩ : Fin n) = colk := Fin.ext hck_val
      rw [hfc, hceq]
      constructor
      · intro r
        rw [hM₃_apply, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl colk)), hM₂_colk]
      · intro j
        rw [hM₃_apply]
        by_cases hjb : colk < j
        · have hne : j.val ≠ c.val := by
            have : k < j.val := hjb
            omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjb), hM₂_colk r₀,
            ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, sub_self,
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
        · by_cases hjk : j = colk
          · subst hjk
            rw [ite_eq_right_of_eq_false _ _ (eq_false hjb), hM₂_colk r₀,
              ite_eq_left_of_eq_true _ _ (eq_true rfl),
              ite_eq_left_of_eq_true _ _ (eq_true hck_val.symm)]
          · have hjlt : j.val < k := by
              have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
              have hle : j.val ≤ k := not_lt.mp hjb
              omega
            have hM₁_r0j : M₁.val r₀ j = 0 := by
              rw [hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false hjk)]
              have h0 := (hf ⟨j.val, hjlt⟩).left r₀
              rw [ite_eq_right_of_eq_false _ _ (eq_false (hr₀_fresh ⟨j.val, hjlt⟩).symm)] at h0
              exact h0
            rw [ite_eq_right_of_eq_false _ _ (eq_false hjb), hM₂_apply,
              ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl r₀)), hM₁_r0j]
            have hne : j.val ≠ c.val := by omega
            exact (ite_eq_right_of_eq_false _ _ (eq_false hne)).symm

end BruhatDecomposition

/-! ### Tits `(B, N)`-pair axioms for `GL_n(K)` -/

section GLTitsBNPair

private lemma gl_adj_swaps_generate (n : ℕ) :
    Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
      s = Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩} = ⊤ := by
  set T := Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
    s = Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩}
  have hlt_swap : ∀ d : ℕ, ∀ (a b : Fin n), a.val + d + 1 = b.val →
      Equiv.swap a b ∈ T := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have ha1 : a.val + 1 < n := by omega
      have hb : b = ⟨a.val + 1, ha1⟩ := Fin.ext (show b.val = a.val + 1 by omega)
      rw [hb]
      exact Subgroup.subset_closure ⟨a.val, ha1, rfl⟩
    | succ d ih =>
      intro a b hab
      have hm_lt : a.val + d + 1 < n := by omega
      let m : Fin n := ⟨a.val + d + 1, hm_lt⟩
      have hm_val : m.val = a.val + d + 1 := rfl
      have h1 : Equiv.swap a m ∈ T := ih a m rfl
      have h2 : Equiv.swap m b ∈ T := by
        have hb : b = ⟨m.val + 1, by omega⟩ := Fin.ext (show b.val = m.val + 1 by omega)
        rw [hb]
        exact Subgroup.subset_closure ⟨m.val, by omega, rfl⟩
      have hconj : Equiv.swap m b * Equiv.swap a m * Equiv.swap m b = Equiv.swap a b := by
        ext x
        have ham : a ≠ m := Fin.ne_of_val_ne (by omega)
        have hab' : a ≠ b := Fin.ne_of_val_ne (by omega)
        have hmb : m ≠ b := Fin.ne_of_val_ne (by omega)
        simp only [Equiv.Perm.mul_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_of_ne_of_ne ham hab', Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne ham hab', Equiv.swap_apply_right]
          · by_cases hxm : x = m
            · subst hxm
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab'.symm hmb.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ham.symm hmb]
            · rw [Equiv.swap_apply_of_ne_of_ne hxm hxb, Equiv.swap_apply_of_ne_of_ne hxa hxm,
                Equiv.swap_apply_of_ne_of_ne hxm hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rw [← hconj]
      exact T.mul_mem (T.mul_mem h2 h1) h2
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_swap (b.val - a.val - 1) a b (by omega)
  · rw [Equiv.swap_comm]
    exact hlt_swap (a.val - b.val - 1) b a (by omega)

/-- Rank-1 `SL₂` Bruhat identity: on a two-coordinate block `(idx0, idx1)`,
`s * u(c) = u(c⁻¹) * diag(-c⁻¹, c) * u₋(c⁻¹)` for `c ≠ 0`. -/
private lemma glPermUnit_swap_mul_transvec {n : ℕ} {K : Type u} [Field K]
    {idx0 idx1 : Fin n} (h01 : idx0 < idx1) {c : K} (hc0 : c ≠ 0)
    (hd2_ne : ∀ k : Fin n,
      (if k = idx0 then -c⁻¹ else if k = idx1 then c else (1 : K)) ≠ 0) :
    glPermUnit K (Equiv.swap idx0 idx1) * glTransvecUnit idx0 idx1 (ne_of_lt h01) c =
      glTransvecUnit idx0 idx1 (ne_of_lt h01) c⁻¹ *
        glDiagUnit (fun k => if k = idx0 then -c⁻¹ else if k = idx1 then c else 1) hd2_ne *
        glTransvecUnit idx1 idx0 (ne_of_gt h01) c⁻¹ := by
  let d2Fun : Fin n → K := fun k => if k = idx0 then -c⁻¹ else if k = idx1 then c else 1
  let sPerm : Equiv.Perm (Fin n) := Equiv.swap idx0 idx1
  apply Units.ext
  ext a b
  simp only [Units.val_mul, glTransvecUnit_val, glDiagUnit_val]
  have hL : ((glPermUnit K sPerm).val * Matrix.transvection idx0 idx1 c) a b =
      if a = idx0 then if b = idx1 then 1 else 0
      else if a = idx1 then if b = idx0 then 1 else if b = idx1 then c else 0
      else if a = b then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (sPerm a)]
    · have h1 : sPerm (sPerm a) = a := Equiv.swap_apply_self idx0 idx1 a
      simp only [glPermUnit_val, Matrix.of_apply, h1, ↓reduceIte, one_mul,
        Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases ha0 : a = idx0
      · subst a
        simp only [sPerm, Equiv.swap_apply_left, ne_of_lt h01, false_and, ↓reduceIte, add_zero]
        by_cases hb1 : b = idx1
        · subst b
          simp
        · simp [hb1, Ne.symm hb1]
      · by_cases ha1 : a = idx1
        · subst a
          simp only [sPerm, Equiv.swap_apply_right, ha0, ↓reduceIte, true_and]
          by_cases hb0 : b = idx0
          · subst b
            simp [ne_of_gt h01]
          · by_cases hb1 : b = idx1
            · subst b
              simp [ne_of_lt h01, ne_of_gt h01]
            · simp [hb0, Ne.symm hb0, hb1, Ne.symm hb1]
        · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
          simp [ha0, ha1, Ne.symm ha0]
    · intro k _ hk
      have hne : a ≠ sPerm k := by
        intro h
        apply hk
        rw [h]
        exact (Equiv.swap_apply_self _ _ k).symm
      simp [glPermUnit_val, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (Matrix.transvection idx0 idx1 c⁻¹ * Matrix.diagonal d2Fun *
      Matrix.transvection idx1 idx0 c⁻¹) a b =
      if a = idx0 then if b = idx1 then 1 else 0
      else if a = idx1 then if b = idx0 then 1 else if b = idx1 then c else 0
      else if a = b then 1 else 0 := by
    have hstep : ∀ x y : Fin n, (Matrix.transvection idx0 idx1 c⁻¹ * Matrix.diagonal d2Fun) x y =
        if x = idx0 ∧ y = idx0 then -c⁻¹
        else if x = idx0 ∧ y = idx1 then 1
        else if x = idx1 ∧ y = idx1 then c
        else if x = y ∧ x ≠ idx0 ∧ x ≠ idx1 then 1 else 0 := by
      intro x y
      rw [Matrix.mul_diagonal]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        d2Fun]
      by_cases hx0 : x = idx0 <;> by_cases hx1 : x = idx1 <;>
        by_cases hy0 : y = idx0 <;> by_cases hy1 : y = idx1 <;>
        simp [hx0, hx1, hy0, hy1, Ne.symm, ne_of_lt h01, ne_of_gt h01, inv_mul_cancel₀ hc0]
    by_cases hb0 : b = idx0
    · subst b
      rw [Matrix.mul_transvection_apply_same, hstep a idx0, hstep a idx1]
      by_cases ha0 : a = idx0 <;> by_cases ha1 : a = idx1 <;>
        simp [ha0, ha1, ne_of_lt h01, ne_of_gt h01, inv_mul_cancel₀ hc0]
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hb0, hstep a b]
      by_cases ha0 : a = idx0 <;> by_cases ha1 : a = idx1 <;> by_cases hb1 : b = idx1 <;>
        simp [ha0, ha1, hb0, hb1, ne_of_lt h01, ne_of_gt h01]
  rw [hL, hR]

variable {n : ℕ} {K : Type u} [Field K]

/-- `(B_n(K), N_n(K), S_n)` is a Tits `(B, N)`-pair on `GL_n(K)` over any field `K`. -/
theorem gl_isTitsBNPair (n : ℕ) (K : Type u) [Field K] :
    IsTitsBNPair (glBorelSubgroup n K) (glMonomialSubgroup n K) (glSimpleReflSet n K) := by
  set B := glBorelSubgroup n K
  set N := glMonomialSubgroup n K
  -- Axiom (3): Every simple reflection is an involution in the Weyl group.
  have hS_sq : ∀ s ∈ glSimpleReflSet n K, s ^ 2 = 1 := by
    rintro _ ⟨i, hi, h, rfl⟩
    rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, mem_glTorus_iff]
    refine ⟨fun _ => 1, ?_⟩
    change (glPermUnit K _ * glPermUnit K _).val = Matrix.diagonal (fun _ => (1 : K))
    rw [← glPermUnit_mul, Equiv.swap_mul_self, glPermUnit_one, Units.val_one, Matrix.diagonal_one]
  refine ⟨?_, ?_, hS_sq, ?_, ?_⟩
  · -- Axiom (1): `B ⊔ N = ⊤` follows immediately from Bruhat existence.
    rw [eq_top_iff]
    intro g _
    obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hb₁)
      (Subgroup.mem_sup_right (glPermUnit_mem_monomial K π))) (Subgroup.mem_sup_left hb₂)
  · -- Axiom (2): Adjacent transpositions generate `W = N / T ≃ S_n`.
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨σ, d, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
    have hσ_mem : σ ∈ Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
        s = Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩} := by
      rw [gl_adj_swaps_generate]
      trivial
    have hq_eq : (QuotientGroup.mk g : TitsWeylGroup B N) =
        QuotientGroup.mk ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩ := by
      rw [QuotientGroup.eq, mem_glTorus_iff]
      refine ⟨fun k => (d k)⁻¹, ?_⟩
      change (g.val⁻¹ * glPermUnit K σ).val = Matrix.diagonal (fun k => ((d k)⁻¹ : Kˣ).val)
      have hmul : g.val.val * Matrix.diagonal (fun k => ((d k)⁻¹ : Kˣ).val) =
          (glPermUnit K σ).val := by
        rw [hg, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i => (d i).val * ((d i)⁻¹ : Kˣ).val) = 1 := by
          have hfun : (fun i : Fin n => (d i).val * ((d i)⁻¹ : Kˣ).val) = fun _ => 1 :=
            funext fun i => Units.mul_inv (d i)
          rw [hfun, Matrix.diagonal_one]
        rw [h1, Matrix.mul_one]
      have h2 := congrArg (g.val.inv * ·) hmul
      rw [← Matrix.mul_assoc, g.val.inv_val, Matrix.one_mul] at h2
      exact h2.symm
    rw [hq_eq]
    refine Subgroup.closure_induction
      (p := fun π _ => (QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ :
        TitsWeylGroup B N) ∈ Subgroup.closure (glSimpleReflSet n K)) ?_ ?_ ?_ ?_ hσ_mem
    · rintro _ ⟨i, hi, rfl⟩
      exact Subgroup.subset_closure ⟨i, hi, glPermUnit_mem_monomial K _, rfl⟩
    · have h1 : (⟨glPermUnit K 1, glPermUnit_mem_monomial K 1⟩ : N) = 1 :=
        Subtype.ext (glPermUnit_one K)
      rw [h1, QuotientGroup.mk_one]
      exact Subgroup.one_mem _
    · intro π₁ π₂ _ _ h1 h2
      have hm : (⟨glPermUnit K (π₁ * π₂), glPermUnit_mem_monomial K (π₁ * π₂)⟩ : N) =
          ⟨glPermUnit K π₁, glPermUnit_mem_monomial K π₁⟩ *
          ⟨glPermUnit K π₂, glPermUnit_mem_monomial K π₂⟩ := Subtype.ext (glPermUnit_mul K π₁ π₂)
      rw [hm, QuotientGroup.mk_mul]
      exact Subgroup.mul_mem _ h1 h2
    · intro π _ h1
      have hi : (⟨glPermUnit K π⁻¹, glPermUnit_mem_monomial K π⁻¹⟩ : N) =
          (⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : N)⁻¹ := Subtype.ext (glPermUnit_inv K π)
      rw [hi, QuotientGroup.mk_inv]
      exact Subgroup.inv_mem _ h1
  · -- Axiom (4): `s B w ⊆ B w B ∪ B (s w) B` via factoring out the root `(i, i + 1)` transvection.
    rintro _ ⟨i, hi, hs_mem, rfl⟩ w ns nw b hns hnw
    let idx0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let idx1 : Fin n := ⟨i + 1, hi⟩
    have h01 : idx0 < idx1 := by
      simp only [Fin.lt_def, idx0, idx1]
      omega
    let sPerm : Equiv.Perm (Fin n) := Equiv.swap idx0 idx1
    obtain ⟨σ, d, hnw_eq⟩ := (mem_glMonomialSubgroup_iff nw.val).mp nw.property
    have hns_rel : (⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns ∈ B.subgroupOf N :=
      QuotientGroup.eq.mp hns.symm
    let b_s : B := ⟨(⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns, hns_rel⟩
    have hns_eq : ns.val = glPermUnit K sPerm * b_s.val := by
      simp only [b_s, Subgroup.coe_inv, mul_inv_cancel_left]
    let dUnit : Matrix.GeneralLinearGroup (Fin n) K :=
      glDiagUnit (fun k => (d k).val) (fun k => (d k).ne_zero)
    have hdUnit_B : dUnit ∈ B := glDiagUnit_mem_borel _ _
    have hnw_unit : nw.val = glPermUnit K σ * dUnit :=
      Units.ext (by simpa only [dUnit, Units.val_mul, glDiagUnit_val] using hnw_eq)
    let b' : B := b_s * b
    let c : K := (b'.val.val idx0 idx0)⁻¹ * b'.val.val idx0 idx1
    let trNeg : Matrix.GeneralLinearGroup (Fin n) K := glTransvecUnit idx0 idx1 (ne_of_lt h01) (-c)
    let trPos : Matrix.GeneralLinearGroup (Fin n) K := glTransvecUnit idx0 idx1 (ne_of_lt h01) c
    have htrNeg_B : trNeg ∈ B := glTransvecUnit_mem_borel h01 (-c)
    let b0 : Matrix.GeneralLinearGroup (Fin n) K := b'.val * trNeg
    have hb0_B : b0 ∈ B := B.mul_mem b'.property htrNeg_B
    have hb0_01 : b0.val idx0 idx1 = 0 := by
      simp only [b0, trNeg, Units.val_mul, glTransvecUnit_val, Matrix.mul_transvection_apply_same]
      have hdiag0 : b'.val.val idx0 idx0 ≠ 0 := glBorel_diag_ne_zero b'.property idx0
      simp only [c]
      rw [neg_mul, mul_comm _ (b'.val.val idx0 idx0), ← mul_assoc, mul_inv_cancel₀ hdiag0,
        one_mul, add_neg_cancel]
    have hconj_b0 : glPermUnit K sPerm * b0 * (glPermUnit K sPerm)⁻¹ ∈ B := by
      rw [mem_glBorelSubgroup_iff]
      intro a b_idx hba
      change ((glPermUnit K sPerm).val * b0.val * (glPermUnit K sPerm)⁻¹.val) a b_idx = 0
      rw [glPermUnit_conj_apply, Equiv.swap_inv]
      by_cases hpair : a = idx1 ∧ b_idx = idx0
      · rcases hpair with ⟨rfl, rfl⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact hb0_01
      · have hlt : sPerm b_idx < sPerm a := by
          have hba' : b_idx.val < a.val := hba
          by_cases ha0 : a = idx0
          · subst ha0
            have hb_ne0 : b_idx ≠ idx0 := ne_of_lt hba
            have hb_ne1 : b_idx ≠ idx1 := ne_of_lt (lt_trans hba h01)
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb_ne0 hb_ne1]
            exact lt_trans hba h01
          · by_cases ha1 : a = idx1
            · subst ha1
              have hb_ne0 : b_idx ≠ idx0 := fun h => hpair ⟨rfl, h⟩
              have hb_ne1 : b_idx ≠ idx1 := ne_of_lt hba
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne0 hb_ne1]
              have hne : b_idx.val ≠ i := fun h => hb_ne0 (Fin.ext h)
              simp only [Fin.lt_def, idx0, idx1] at hba' ⊢
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              by_cases hb0 : b_idx = idx0
              · subst hb0
                rw [Equiv.swap_apply_left]
                have hne : a.val ≠ i + 1 := fun h => ha1 (Fin.ext h)
                simp only [Fin.lt_def, idx0, idx1] at hba' ⊢
                omega
              · by_cases hb1 : b_idx = idx1
                · subst hb1
                  rw [Equiv.swap_apply_right]
                  exact lt_trans h01 hba
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                  exact hba
        exact (mem_glBorelSubgroup_iff b0).mp hb0_B (sPerm a) (sPerm b_idx) hlt
    have hb'_eq : b'.val = b0 * trPos := by
      simp only [b0, trNeg, trPos, mul_assoc, glTransvecUnit_mul_same, neg_add_cancel,
        glTransvecUnit_zero, mul_one]
    have hfactor : ns.val * b.val * nw.val =
        (glPermUnit K sPerm * b0 * (glPermUnit K sPerm)⁻¹) *
        (glPermUnit K sPerm * trPos * glPermUnit K σ) * dUnit := by
      rw [hns_eq, hnw_unit]
      have hbb : b_s.val * b.val = b'.val := rfl
      calc
        glPermUnit K sPerm * b_s.val * b.val * (glPermUnit K σ * dUnit)
            = glPermUnit K sPerm * (b_s.val * b.val) * glPermUnit K σ * dUnit := by
              simp only [mul_assoc]
        _ = glPermUnit K sPerm * (b0 * trPos) * glPermUnit K σ * dUnit := by rw [hbb, hb'_eq]
        _ = (glPermUnit K sPerm * b0 * (glPermUnit K sPerm)⁻¹) *
            (glPermUnit K sPerm * trPos * glPermUnit K σ) * dUnit := by
              simp only [mul_assoc, inv_mul_cancel_left]
    rw [hfactor]
    have hnw_mk : (QuotientGroup.mk ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩ :
        TitsWeylGroup B N) = w := by
      rw [← hnw, QuotientGroup.eq, mem_glTorus_iff]
      refine ⟨d, ?_⟩
      change (glPermUnit K σ).inv * nw.val.val = Matrix.diagonal (fun k => (d k).val)
      rw [hnw_eq, ← Matrix.mul_assoc, (glPermUnit K σ).inv_val, Matrix.one_mul]
    have hsw_mk : (QuotientGroup.mk ⟨glPermUnit K (sPerm * σ),
        glPermUnit_mem_monomial K (sPerm * σ)⟩ : TitsWeylGroup B N) =
        QuotientGroup.mk ⟨glPermUnit K sPerm, hs_mem⟩ * w := by
      rw [← hnw_mk, ← QuotientGroup.mk_mul]
      congr 1
      exact Subtype.ext (glPermUnit_mul K sPerm σ)
    by_cases hlt_σ : σ⁻¹ idx0 < σ⁻¹ idx1
    · right
      have htr_conj : (glPermUnit K σ)⁻¹ * trPos * glPermUnit K σ ∈ B := by
        rw [← glPermUnit_inv, ← inv_inv (glPermUnit K σ), ← glPermUnit_inv]
        simpa only [trPos, glPermUnit_conj_transvec, inv_inv] using
          glTransvecUnit_mem_borel hlt_σ c
      refine bruhat_mul_B_right ⟨dUnit, hdUnit_B⟩ (bruhat_mul_B_left ⟨_, hconj_b0⟩ ?_)
      have heq : glPermUnit K sPerm * trPos * glPermUnit K σ =
          glPermUnit K (sPerm * σ) * ((glPermUnit K σ)⁻¹ * trPos * glPermUnit K σ) := by
        rw [glPermUnit_mul]
        simp only [mul_assoc, mul_inv_cancel_left]
      rw [heq]
      exact bruhat_mul_B_right ⟨_, htr_conj⟩ (hsw_mk ▸ bruhat_mem_of_rep ⟨glPermUnit K (sPerm * σ),
        glPermUnit_mem_monomial K (sPerm * σ)⟩)
    · by_cases hc0 : c = 0
      · right
        have htr1 : trPos = 1 := by simp [trPos, hc0]
        rw [htr1, mul_one, ← glPermUnit_mul]
        exact bruhat_mul_B_right ⟨dUnit, hdUnit_B⟩ (bruhat_mul_B_left ⟨_, hconj_b0⟩
          (hsw_mk ▸ bruhat_mem_of_rep ⟨glPermUnit K (sPerm * σ),
            glPermUnit_mem_monomial K (sPerm * σ)⟩))
      · left
        have hgt_σ : σ⁻¹ idx1 < σ⁻¹ idx0 :=
          lt_of_le_of_ne (not_lt.mp hlt_σ) (fun h => ne_of_lt h01 (σ.symm.injective h.symm))
        let d2Fun : Fin n → K := fun k => if k = idx0 then -c⁻¹ else if k = idx1 then c else 1
        have hd2_ne : ∀ k : Fin n, d2Fun k ≠ 0 := fun k => by
          by_cases hk0 : k = idx0
          · simp [d2Fun, hk0, hc0]
          · by_cases hk1 : k = idx1
            · subst hk1
              simp [d2Fun, ne_of_gt h01, hc0]
            · simp [d2Fun, hk0, hk1]
        let trL : Matrix.GeneralLinearGroup (Fin n) K :=
          glTransvecUnit idx0 idx1 (ne_of_lt h01) c⁻¹
        let d2 : Matrix.GeneralLinearGroup (Fin n) K := glDiagUnit d2Fun hd2_ne
        let trR : Matrix.GeneralLinearGroup (Fin n) K :=
          glTransvecUnit idx1 idx0 (ne_of_gt h01) c⁻¹
        have htrL_B : trL ∈ B := glTransvecUnit_mem_borel h01 c⁻¹
        have hd2_B : d2 ∈ B := glDiagUnit_mem_borel d2Fun hd2_ne
        have h2x2 : glPermUnit K sPerm * trPos = trL * d2 * trR :=
          glPermUnit_swap_mul_transvec h01 hc0 hd2_ne
        have htrR_conj : (glPermUnit K σ)⁻¹ * trR * glPermUnit K σ ∈ B := by
          rw [← glPermUnit_inv, ← inv_inv (glPermUnit K σ), ← glPermUnit_inv]
          simpa only [trR, glPermUnit_conj_transvec, inv_inv] using
            glTransvecUnit_mem_borel hgt_σ c⁻¹
        have heq : glPermUnit K sPerm * trPos * glPermUnit K σ =
            (trL * d2) * glPermUnit K σ * ((glPermUnit K σ)⁻¹ * trR * glPermUnit K σ) := by
          rw [h2x2]
          simp only [mul_assoc, mul_inv_cancel_left]
        rw [heq]
        refine bruhat_mul_B_right ⟨dUnit, hdUnit_B⟩ (bruhat_mul_B_left ⟨_, hconj_b0⟩ ?_)
        exact bruhat_mul_B_right ⟨_, htrR_conj⟩
          (bruhat_mul_B_left ⟨trL * d2, B.mul_mem htrL_B hd2_B⟩
            (hnw_mk ▸ bruhat_mem_of_rep ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩))
  · -- Axiom (5): No simple reflection normalizes `B`.
    rintro _ ⟨i, hi, hs_mem, rfl⟩ ns hns hconj
    let idx0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let idx1 : Fin n := ⟨i + 1, hi⟩
    have h01 : idx0 < idx1 := by
      simp only [Fin.lt_def, idx0, idx1]
      omega
    let sPerm : Equiv.Perm (Fin n) := Equiv.swap idx0 idx1
    have hns_rel : (⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns ∈ B.subgroupOf N :=
      QuotientGroup.eq.mp hns.symm
    let b_s : B := ⟨(⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns, hns_rel⟩
    have hns_eq : ns.val = glPermUnit K sPerm * b_s.val := by
      simp only [b_s, Subgroup.coe_inv, mul_inv_cancel_left]
    let t01 : B := ⟨glTransvecUnit idx0 idx1 (ne_of_lt h01) 1, glTransvecUnit_mem_borel h01 1⟩
    let b_test : B := b_s⁻¹ * t01 * b_s
    have hmem : ns.val * b_test.val * ns.val⁻¹ ∈ B := hconj b_test
    have heq : ns.val * b_test.val * ns.val⁻¹ =
        glPermUnit K sPerm * t01.val * (glPermUnit K sPerm)⁻¹ := by
      rw [hns_eq]
      simp only [b_test, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
    rw [heq, glPermUnit_conj_transvec] at hmem
    have h0 := (mem_glBorelSubgroup_iff _).mp hmem idx1 idx0 h01
    rw [glTransvecUnit_val] at h0
    simp only [sPerm, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h01), Matrix.single_apply, and_self,
      ↓reduceIte, zero_add] at h0
    exact one_ne_zero h0

/-- The abstract BN-pair double coset of `P_π` coincides with the concrete `glBruhatCell K π`. -/
private theorem bruhatDoubleCoset_eq_glBruhatCell (π : Equiv.Perm (Fin n)) :
    bruhatDoubleCoset (glBorelSubgroup n K) (glMonomialSubgroup n K)
      (QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩) = glBruhatCell K π := by
  ext g
  constructor
  · rintro ⟨b₁, b₂, nw, hnw, rfl⟩
    have hrel : (⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : glMonomialSubgroup n K)⁻¹ * nw ∈
        (glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K) :=
      QuotientGroup.eq.mp hnw.symm
    have hnw_eq : nw.val = glPermUnit K π *
        ((⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : glMonomialSubgroup n K)⁻¹ * nw).val := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    refine ⟨b₁.val, b₁.property,
      ((⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : glMonomialSubgroup n K)⁻¹ * nw).val *
        b₂.val,
      (glBorelSubgroup n K).mul_mem hrel b₂.property, ?_⟩
    rw [hnw_eq]
    simp only [mul_assoc]
  · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩, rfl, rfl⟩

private lemma glPermUnit_mk_injective {π₁ π₂ : Equiv.Perm (Fin n)}
    (heq : (QuotientGroup.mk ⟨glPermUnit K π₁, glPermUnit_mem_monomial K π₁⟩ :
        TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K)) =
      QuotientGroup.mk ⟨glPermUnit K π₂, glPermUnit_mem_monomial K π₂⟩) :
    π₁ = π₂ := by
  rw [QuotientGroup.eq, mem_glTorus_iff] at heq
  obtain ⟨d, hd⟩ := heq
  change ((glPermUnit K π₁)⁻¹ * glPermUnit K π₂).val = Matrix.diagonal (fun i => (d i).val) at hd
  rw [← glPermUnit_inv, ← glPermUnit_mul] at hd
  have hdiag : ∀ j : Fin n, (π₁⁻¹ * π₂) j = j := by
    intro j
    have hj := congrFun (congrFun hd ((π₁⁻¹ * π₂) j)) j
    simp only [glPermUnit_val, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply] at hj
    by_contra hne
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hj
    exact one_ne_zero hj
  exact inv_mul_eq_one.mp (Equiv.ext hdiag)

/-- Every matrix `g ∈ GL_n(K)` lies in a unique Bruhat cell `glBruhatCell K π`. -/
theorem gl_bruhatCell_existsUnique (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃! π : Equiv.Perm (Fin n), g ∈ glBruhatCell K π := by
  obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
  refine ⟨π, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, fun σ hσ => ?_⟩
  have h1 : b₁ * glPermUnit K π * b₂ ∈
      bruhatDoubleCoset (glBorelSubgroup n K) (glMonomialSubgroup n K)
        (QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩) := by
    rw [bruhatDoubleCoset_eq_glBruhatCell]
    exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  have h2 : b₁ * glPermUnit K π * b₂ ∈
      bruhatDoubleCoset (glBorelSubgroup n K) (glMonomialSubgroup n K)
        (QuotientGroup.mk ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩) := by
    rw [bruhatDoubleCoset_eq_glBruhatCell]
    exact hσ
  exact glPermUnit_mk_injective (tits_bruhat_eq_of_mem (gl_isTitsBNPair n K) h2 h1)

/-- `GL_n(K)` has exactly `2 ^ (n - 1)` standard parabolic subgroups containing `B_n(K)`. -/
theorem gl_standardParabolic_card (n : ℕ) (K : Type u) [Field K] :
    Nat.card {P : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) //
      glBorelSubgroup n K ≤ P} = 2 ^ (n - 1) := by
  let eS : Fin (n - 1) → glSimpleReflSet n K := fun k =>
    ⟨QuotientGroup.mk ⟨glPermUnit K (Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩),
      glPermUnit_mem_monomial K _⟩,
     ⟨k.val, by omega, glPermUnit_mem_monomial K _, rfl⟩⟩
  have heS_bij : Function.Bijective eS := by
    constructor
    · intro a b hab
      have hsw := glPermUnit_mk_injective (congrArg Subtype.val hab)
      by_contra hne
      have hne_v : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
      have hcontra : ∀ {x y : Fin (n - 1)}, x.val < y.val →
          Equiv.swap (⟨x.val, by omega⟩ : Fin n) ⟨x.val + 1, by omega⟩ =
            Equiv.swap ⟨y.val, by omega⟩ ⟨y.val + 1, by omega⟩ → False := by
        intro x y hlt heq
        have h := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨x.val, by omega⟩) heq
        have h1 : (⟨x.val, by omega⟩ : Fin n) ≠ ⟨y.val, by omega⟩ :=
          Fin.ne_of_val_ne (show x.val ≠ y.val by omega)
        have h2 : (⟨x.val, by omega⟩ : Fin n) ≠ ⟨y.val + 1, by omega⟩ :=
          Fin.ne_of_val_ne (show x.val ≠ y.val + 1 by omega)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2] at h
        have hv : x.val + 1 = x.val := congrArg (Fin.val : Fin n → ℕ) h
        omega
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · exact hcontra hlt hsw
      · exact hcontra hgt hsw.symm
    · rintro ⟨_, i, hi, _, rfl⟩
      exact ⟨⟨i, by omega⟩, Subtype.ext rfl⟩
  let _ : Fintype (glSimpleReflSet n K) :=
    Fintype.ofEquiv (Fin (n - 1)) (Equiv.ofBijective eS heS_bij)
  have hcardS : Fintype.card (glSimpleReflSet n K) = n - 1 := by
    rw [Fintype.card_congr (Equiv.ofBijective eS heS_bij).symm, Fintype.card_fin]
  rw [natCard_titsStandardParabolic (gl_isTitsBNPair n K), hcardS]

end GLTitsBNPair

end

end Cslib.GroupTheory.SymplecticPSLAndBruhat
