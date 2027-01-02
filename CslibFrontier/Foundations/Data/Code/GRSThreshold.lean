/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ExtendedGRSCode
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.MDSLength
import CslibFrontier.Foundations.Data.Code.Duality
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSSystematic

/-!
# Lengths at which every MDS code is an extended GRS code

If two punctured codes of an MDS code are extended GRS codes, then so is the code itself, and the
same holds for two shortened codes. Hence, if all MDS codes of dimension `k` at one length are
extended GRS codes, then the same is true at every larger length. An extended GRS code has length
at most `q + 1`, so this settles the MDS conjecture in that dimension.

`Cslib.Code.grsThreshold F k` is the least length `Γ_q(k)` from which every MDS code of dimension
`k` is an extended GRS code. The results below move upper bounds for it between dimensions.

The statements of [Roth2006] about two deletions fail in one case each. Puncturing needs `k ≥ 2`,
because of repetition codes of length `q + 2`. Shortening needs `n ≥ k + 2`, because of the dual
parity codes. Counterexamples are given for both.

## Main definitions

* `Cslib.Code.grsThreshold`: the least length from which MDS codes are extended GRS codes.

## Main results

* `Cslib.Code.IsExtendedGRS.of_two_punctureLinear`, `Cslib.Code.IsExtendedGRS.of_two_shortenLinear`:
  recovery from two punctured or shortened codes.
* `Cslib.Code.exists_not_isExtendedGRS_of_punctureLinear`,
  `Cslib.Code.exists_not_isExtendedGRS_of_shortenLinear`: the excluded cases.
* `Cslib.Code.grsThreshold_le_of_forall`: one length determines all larger lengths.
* `Cslib.Code.grsThreshold_succ_le`, `Cslib.Code.grsThreshold_sub_le`: change of dimension.
* `Cslib.Code.grsThreshold_le_of_mem_intervals`, `Cslib.Code.mdsMaxLength_eq_of_mem_intervals`: the
  two intervals of dimensions settled by one bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §11.4, pp. 342–346][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix
open Cslib.BitString (orthogonal orthogonal_orthogonal finrank_orthogonal_add_finrank)
open Cslib.Code.MacWilliamsGleason
open Cslib.ForMathlib.Matrix (IsExtendedCauchy)

variable {F : Type*} [Field F]

section TwoDeletions

variable [DecidableEq F] {n : ℕ}

/-- The coordinates other than `i` and `j`, followed by `i` and `j`, with `k` of the others put
first. -/
private theorem exists_equiv_sum {k r : ℕ} (hn : n = k + (r + 2)) {i j : Fin n} (hij : i ≠ j) :
    ∃ (e : Fin k ⊕ Fin (r + 2) ≃ Fin n) (a b : Fin (r + 2)), a ≠ b ∧ e (.inr a) = i ∧
      e (.inr b) = j := by
  let e₀ : Fin k ⊕ Fin (r + 2) ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  let f : Fin k ⊕ Fin (r + 2) ≃ Fin n :=
    (e₀.trans (Equiv.swap (e₀ (.inr 0)) i))
  have hf0 : f (.inr 0) = i := by simp [f]
  refine ⟨f.trans (Equiv.swap (f (.inr 1)) j), 0, 1, by simp, ?_, by simp⟩
  have h1 : f (.inr 1) ≠ i := fun h => by simpa using f.injective (h.trans hf0.symm)
  simp [hf0, Equiv.swap_apply_of_ne_of_ne h1.symm hij]

private theorem exists_equiv_succAbove (i : Fin (n + 1)) {κ : Type*} {a : κ}
    (e : κ ≃ Fin (n + 1)) (ha : e a = i) :
    ∃ g : {c // c ≠ a} ≃ Fin n, ∀ c, i.succAbove (g c) = e c := by
  let g₀ : {c // c ≠ a} ≃ {c // c ≠ i} := e.subtypeEquiv fun c => by rw [← ha, e.injective.ne_iff]
  refine ⟨g₀.trans (finSuccAboveEquiv i).symm, fun c => ?_⟩
  have := congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply (g₀ c))
  exact this

omit [DecidableEq F] in
private theorem isExtendedCauchy_of_punctureLinear {k r : ℕ}
    {C : Submodule F (Fin (n + 1) → F)} {A : Matrix (Fin k) (Fin (r + 2)) F}
    {e : Fin k ⊕ Fin (r + 2) ≃ Fin (n + 1)}
    (hA : C.map (LinearEquiv.funCongrLeft F F e).toLinearMap =
      LinearMap.range (fromCols (1 : Matrix (Fin k) (Fin k) F) A).vecMulLinear)
    {i : Fin (n + 1)} {a : Fin (r + 2)} (ha : e (.inr a) = i)
    (h : IsExtendedGRS (punctureLinear C i.succAbove)) :
    IsExtendedCauchy (A.submatrix id ((↑) : {c // c ≠ a} → Fin (r + 2))) := by
  classical
  obtain ⟨g, hg⟩ := exists_equiv_succAbove i e ha
  let u : Fin (r + 1) ≃ {c // c ≠ a} := finSuccAboveEquiv a
  let w : Fin k ⊕ Fin (r + 1) ≃ {c : Fin k ⊕ Fin (r + 2) // c ≠ .inr a} :=
    { toFun := Sum.elim (fun c => ⟨.inl c, by simp⟩) fun c =>
        ⟨.inr (u c), by simpa using (u c).property⟩
      invFun := fun c => match c with
        | ⟨.inl c, _⟩ => .inl c
        | ⟨.inr c, hc⟩ => .inr (u.symm ⟨c, by simpa using hc⟩)
      left_inv := by rintro (c | c) <;> simp
      right_inv := by rintro ⟨c | c, hc⟩ <;> simp }
  have hw (c) : ((w c : Fin k ⊕ Fin (r + 2))) = Sum.map id (fun c => (u c : Fin (r + 2))) c := by
    rcases c with c | c <;> rfl
  have hmap : (punctureLinear C i.succAbove).map
      (LinearEquiv.funCongrLeft F F (w.trans g)).toLinearMap =
        LinearMap.range (fromCols (1 : Matrix (Fin k) (Fin k) F)
          (A.submatrix id fun c => (u c : Fin (r + 2)))).vecMulLinear := by
    have h1 : (punctureLinear C i.succAbove).map
        (LinearEquiv.funCongrLeft F F (w.trans g)).toLinearMap =
          (C.map (LinearEquiv.funCongrLeft F F e).toLinearMap).map
            (LinearMap.funLeft F F (Sum.map id fun c => (u c : Fin (r + 2)))) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := mem_punctureLinear.mp hz
        refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
        ext c
        change y (e _) = y (i.succAbove (g (w c)))
        rw [hg, hw]
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨_, mem_punctureLinear.mpr ⟨y, hy, rfl⟩, ?_⟩
        ext c
        change y (i.succAbove (g (w c))) = y (e _)
        rw [hg, hw]
    rw [h1, hA, ← LinearMap.range_comp]
    congr 1
    ext x c
    rcases c with c | c <;> rfl
  rw [← isExtendedGRS_map_funCongrLeft_iff (w.trans g), hmap,
    isExtendedGRS_range_fromCols_one_iff] at h
  exact (Cslib.ForMathlib.Matrix.isExtendedCauchy_submatrix_equiv u).mp h

/-- **Recovery from two punctured codes**, [Roth2006], Lemma 11.19, p. 343, and Problem 11.14,
p. 359. Let `C` be an MDS code of length greater than `k + 3`, where `k ≥ 2` is its dimension. If
puncturing at each of two coordinates gives an extended GRS code, then `C` is an extended GRS code.
The source omits `k ≥ 2`, which is needed by `exists_not_isExtendedGRS_of_punctureLinear`. -/
theorem IsExtendedGRS.of_two_punctureLinear {C : Submodule F (Fin (n + 1) → F)}
    (hC : IsMDSCode C) (hk : 2 ≤ Module.finrank F C) (hn : Module.finrank F C + 3 < n + 1)
    {i j : Fin (n + 1)} (hij : i ≠ j) (hi : IsExtendedGRS (punctureLinear C i.succAbove))
    (hj : IsExtendedGRS (punctureLinear C j.succAbove)) : IsExtendedGRS C := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = Module.finrank F C + (r + 2) :=
    ⟨n - 1 - Module.finrank F C, by omega⟩
  obtain ⟨e, a, b, hab, ha, hb⟩ := exists_equiv_sum hr hij
  obtain ⟨A, hAr, hA⟩ := hC.exists_map_funCongrLeft_eq rfl e
  rw [← isExtendedGRS_map_funCongrLeft_iff e, hA, isExtendedGRS_range_fromCols_one_iff]
  exact Cslib.ForMathlib.Matrix.IsExtendedCauchy.of_two_deletions hAr hk (by omega) hab
    (isExtendedCauchy_of_punctureLinear hA ha hi) (isExtendedCauchy_of_punctureLinear hA hb hj)

/-- **Recovery from two shortened codes**, [Roth2006], Lemma 11.20, p. 343, and Problem 11.15,
p. 360. Let `C` be an MDS code of dimension `k > 3` and length at least `k + 2`. If shortening at
each of two coordinates gives an extended GRS code, then `C` is an extended GRS code. The source
omits the condition on the length, which is needed by
`exists_not_isExtendedGRS_of_shortenLinear`. -/
theorem IsExtendedGRS.of_two_shortenLinear {C : Submodule F (Fin (n + 1) → F)}
    (hC : IsMDSCode C) (hk : 3 < Module.finrank F C) (hn : Module.finrank F C + 2 ≤ n + 1)
    {i j : Fin (n + 1)} (hij : i ≠ j)
    (hi : IsExtendedGRS (shortenLinear C i.succAboveEmb))
    (hj : IsExtendedGRS (shortenLinear C j.succAboveEmb)) : IsExtendedGRS C := by
  have hdim := finrank_orthogonal_add_finrank C
  rw [Fintype.card_fin] at hdim
  rw [← isExtendedGRS_orthogonal_iff, orthogonal_shortenLinear] at hi hj
  rw [← isExtendedGRS_orthogonal_iff]
  exact IsExtendedGRS.of_two_punctureLinear ((isMDSCode_orthogonal_iff C).mpr hC) (by omega)
    (by omega) hij hi hj

/-- Puncturing an MDS code other than the whole space keeps the dimension and the MDS property. -/
theorem isMDSCode_punctureLinear {C : Submodule F (Fin (n + 1) → F)} (hC : IsMDSCode C)
    (hn : Module.finrank F C ≤ n) (i : Fin (n + 1)) :
    Module.finrank F (punctureLinear C i.succAbove) = Module.finrank F C ∧
      IsMDSCode (punctureLinear C i.succAbove) := by
  have hwt (x : Fin (n + 1) → F) (hx : x ∈ C) (hx0 : x ≠ 0) :
      n + 1 ≤ Module.finrank F C + hammingNorm (x ∘ i.succAbove) := by
    have h : n + 1 + 1 ≤ Module.finrank F C + hammingNorm x := hC x hx hx0
    have h1 : hammingNorm x = (if x i ≠ 0 then 1 else 0) + hammingNorm (x ∘ i.succAbove) := by
      simp only [hammingNorm, card_filter, Function.comp_apply]
      exact Fin.sum_univ_succAbove _ i
    split_ifs at h1 <;> omega
  have hk : Module.finrank F (punctureLinear C i.succAbove) = Module.finrank F C := by
    let L : C →ₗ[F] punctureLinear C i.succAbove :=
      ((LinearMap.funLeft F F i.succAbove).comp C.subtype).codRestrict _
        fun x => mem_punctureLinear.mpr ⟨x, x.property, rfl⟩
    refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective L ⟨?_, ?_⟩)).symm
    · refine (injective_iff_map_eq_zero L).mpr fun x hx => ?_
      by_contra hx0
      have h1 := hwt x x.property (by simpa using hx0)
      have h2 : (x : Fin (n + 1) → F) ∘ i.succAbove = 0 := congrArg Subtype.val hx
      rw [h2, hammingNorm_zero] at h1
      omega
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := mem_punctureLinear.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨hk, fun y hy hy0 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_punctureLinear.mp hy
  rw [hk]
  exact hwt x hx fun h => hy0 (by rw [h]; rfl)

/-- Shortening a nonzero MDS code lowers the dimension by one and keeps the MDS property. -/
theorem isMDSCode_shortenLinear {C : Submodule F (Fin (n + 1) → F)} (hC : IsMDSCode C)
    (hk : 1 ≤ Module.finrank F C) (i : Fin (n + 1)) :
    Module.finrank F (shortenLinear C i.succAboveEmb) + 1 = Module.finrank F C ∧
      IsMDSCode (shortenLinear C i.succAboveEmb) := by
  have h1 := finrank_orthogonal_add_finrank C
  have h2 := finrank_orthogonal_add_finrank (shortenLinear C i.succAboveEmb)
  have h := isMDSCode_punctureLinear ((isMDSCode_orthogonal_iff C).mpr hC)
    (by rw [Fintype.card_fin] at h1; omega) i
  rw [← isMDSCode_orthogonal_iff (shortenLinear C _)]
  rw [orthogonal_shortenLinear] at h2 ⊢
  rw [Fintype.card_fin] at h1 h2
  have h3 : Module.finrank F (punctureLinear (orthogonal C) i.succAboveEmb) =
    Module.finrank F (orthogonal C) := h.1
  exact ⟨by omega, h.2⟩

end TwoDeletions

section Counterexamples

variable [DecidableEq F] [Fintype F]

omit [Field F] [DecidableEq F] in
private theorem nonempty_embedding {n : ℕ} (hn : n ≤ Fintype.card F + 1) :
    Nonempty (Fin n ↪ Option F) :=
  Function.Embedding.nonempty_of_card_le (by simpa using hn)

omit [DecidableEq F] in
private theorem not_isExtendedGRS {C : Submodule F (Fin (Fintype.card F + 2) → F)} :
    ¬ IsExtendedGRS C := fun h => by
  have := h.card_le
  rw [Fintype.card_fin, Nat.card_eq_fintype_card] at this
  omega

/-- Recovery from two punctured codes fails for `k = 1`. The repetition code of length `q + 2` is an
MDS code, and puncturing it at any coordinate gives an extended GRS code. It is too long to be an
extended GRS code itself. For `q ≥ 3` its length exceeds `k + 3`, so [Roth2006], Lemma 11.19,
p. 343, needs the further condition `k ≥ 2`. -/
theorem exists_not_isExtendedGRS_of_punctureLinear :
    ∃ C : Submodule F (Fin (Fintype.card F + 2) → F), IsMDSCode C ∧ Module.finrank F C = 1 ∧
      (∀ i : Fin (Fintype.card F + 2), IsExtendedGRS (punctureLinear C i.succAbove)) ∧
        ¬ IsExtendedGRS C := by
  obtain ⟨C, hC, hk⟩ := (exists_isMDSCode_iff (F := F) (n := Fintype.card F + 2) (k := 1)).mpr
    ⟨by omega, mdsMaxLength_one (F := F) ▸ le_top⟩
  obtain ⟨loc⟩ := nonempty_embedding (F := F) le_rfl
  refine ⟨C, hC, hk, fun i => ?_, not_isExtendedGRS⟩
  obtain ⟨h1, h2⟩ := isMDSCode_punctureLinear hC (hk.trans_le (by omega)) i
  exact .of_isMDSCode_of_finrank_le_one h2 (h1.trans hk).le loc

/-- Recovery from two shortened codes fails for `n = k + 1`. The parity code of length `q + 2` is an
MDS code of dimension `q + 1`, and shortening it at any coordinate gives an extended GRS code. It is
too long to be an extended GRS code itself. For `q ≥ 3` its dimension exceeds `3`, so [Roth2006],
Lemma 11.20, p. 343, needs a further condition on the length. -/
theorem exists_not_isExtendedGRS_of_shortenLinear :
    ∃ C : Submodule F (Fin (Fintype.card F + 2) → F), IsMDSCode C ∧
      Module.finrank F C = Fintype.card F + 1 ∧
        (∀ i : Fin (Fintype.card F + 2), IsExtendedGRS (shortenLinear C i.succAboveEmb)) ∧
          ¬ IsExtendedGRS C := by
  obtain ⟨C, hC, hk⟩ := (exists_isMDSCode_iff (F := F) (n := Fintype.card F + 2)
    (k := Fintype.card F + 1)).mpr ⟨by omega, add_one_le_mdsMaxLength _⟩
  obtain ⟨loc⟩ := nonempty_embedding (F := F) le_rfl
  refine ⟨C, hC, hk, fun i => ?_, not_isExtendedGRS⟩
  obtain ⟨h1, h2⟩ := isMDSCode_shortenLinear hC (le_trans (by omega) hk.ge) i
  exact .of_isMDSCode_of_le_add_one h2 (h1.trans hk).ge loc

end Counterexamples

section Threshold

variable [Fintype F]

local notation "q" => Fintype.card F

variable (F) in
open Classical in
/-- The least length `Γ_q(k)` such that every MDS code of dimension `k` and at least this length is
an extended GRS code, and `q + 2` if there is no such length up to `q + 1`, [Roth2006], §11.4,
p. 342. Only lengths `n ≥ k` are considered. No extended GRS code is longer than `q + 1`, so a
threshold above `q + 1` would say only that there are no MDS codes beyond it. As on p. 345 of the
source, the value is then `q + 2`. -/
noncomputable def grsThreshold (k : ℕ) : ℕ :=
  sInf ({N | k ≤ N ∧ ∀ n ≥ N, ∀ C : Submodule F (Fin n → F), IsMDSCode C →
    Module.finrank F C = k → IsExtendedGRS C} ∪ {Fintype.card F + 2})

/-- The threshold is at most `q + 2`. -/
theorem grsThreshold_le_card_add_two (k : ℕ) : grsThreshold F k ≤ q + 2 :=
  Nat.sInf_le (.inr rfl)

/-- A length from which all MDS codes of dimension `k` are extended GRS codes bounds the
threshold. -/
theorem grsThreshold_le [DecidableEq F] {k N : ℕ} (hk : k ≤ N)
    (h : ∀ n ≥ N, ∀ C : Submodule F (Fin n → F), IsMDSCode C → Module.finrank F C = k →
      IsExtendedGRS C) : grsThreshold F k ≤ N :=
  Nat.sInf_le (.inl ⟨hk, fun n hn C hC => h n hn C (by convert hC)⟩)

private theorem grsThreshold_spec {k : ℕ} (h : grsThreshold F k ≤ q + 1) :
    k ≤ grsThreshold F k ∧ ∀ [DecidableEq F], ∀ n ≥ grsThreshold F k,
      ∀ C : Submodule F (Fin n → F), IsMDSCode C → Module.finrank F C = k → IsExtendedGRS C := by
  rcases Nat.sInf_mem (s := {N | k ≤ N ∧ ∀ n ≥ N, ∀ C : Submodule F (Fin n → F),
    (open Classical in IsMDSCode C) → Module.finrank F C = k → IsExtendedGRS C} ∪
      {Fintype.card F + 2}) ⟨_, .inr rfl⟩ with h' | h'
  · exact ⟨h'.1, fun n hn C hC => h'.2 n hn C (by convert hC)⟩
  · have : grsThreshold F k = q + 2 := h'
    omega

/-- If the threshold is at most `q + 1`, every MDS code from that length on is an extended GRS
code. -/
theorem isExtendedGRS_of_grsThreshold_le [DecidableEq F] {k n : ℕ} (h : grsThreshold F k ≤ q + 1)
    (hn : grsThreshold F k ≤ n) {C : Submodule F (Fin n → F)} (hC : IsMDSCode C)
    (hk : Module.finrank F C = k) : IsExtendedGRS C :=
  (grsThreshold_spec h).2 n hn C hC hk

/-- A dimension up to `q + 2` is at most its threshold. -/
theorem le_grsThreshold {k : ℕ} (hk : k ≤ q + 2) : k ≤ grsThreshold F k := by
  by_cases h : grsThreshold F k ≤ q + 1
  · exact (grsThreshold_spec h).1
  · omega

/-- **The threshold settles the MDS conjecture**, [Roth2006], Lemma 11.17, p. 342. The range
`2 ≤ k ≤ q - 1` of the source is not needed. -/
theorem mdsMaxLength_eq_of_grsThreshold_le {k : ℕ} (h : grsThreshold F k ≤ q + 1) :
    mdsMaxLength F k = ((q + 1 : ℕ) : ℕ∞) := by
  classical
  have hk := (grsThreshold_spec h).1.trans h
  refine le_antisymm ?_ (card_add_one_le_mdsMaxLength k)
  by_contra! hlt
  obtain ⟨C, hC, hCk⟩ := (exists_isMDSCode_iff (F := F) (n := q + 2) (k := k)).mpr
    ⟨by omega, Order.add_one_le_of_lt hlt⟩
  exact not_isExtendedGRS (isExtendedGRS_of_grsThreshold_le h (by omega) hC hCk)

/-- Every MDS code of dimension two is an extended GRS code, [Roth2006], Lemma 11.18, p. 342. The
source assumes `q ≥ 3`. -/
theorem grsThreshold_two : grsThreshold F 2 = 2 := by
  classical
  refine le_antisymm (grsThreshold_le le_rfl fun n hn C hC hk => ?_) (le_grsThreshold (by omega))
  have hnq : n ≤ q + 1 := by
    exact_mod_cast (le_mdsMaxLength_of_isMDSCode hC hk).trans mdsMaxLength_two_le
  obtain ⟨loc⟩ := nonempty_embedding hnq
  rcases le_or_gt n 3 with h3 | h3
  · exact .of_isMDSCode_of_le_add_one hC (by omega) loc
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 + (r + 1) := ⟨n - 3, by omega⟩
  obtain ⟨A, hAr, hA⟩ := hC.exists_map_funCongrLeft_eq hk finSumFinEquiv
  rw [← isExtendedGRS_map_funCongrLeft_iff finSumFinEquiv, hA, isExtendedGRS_range_fromCols_one_iff]
  refine .of_isTotallyRegular hAr le_rfl (by omega) fun e _ => ?_
  exact absurd (Fintype.card_le_of_embedding e) (by simp)

/-- **One length determines all larger lengths**, [Roth2006], Lemma 11.21, p. 343. If every MDS code
of dimension `k ≥ 2` and length `N ≥ k + 3` is an extended GRS code, then so is every longer MDS
code of dimension `k`. The upper bounds on `k` and `N` in the source are not needed. -/
theorem grsThreshold_le_of_forall [DecidableEq F] {k N : ℕ} (hk : 2 ≤ k) (hN : k + 3 ≤ N)
    (h : ∀ C : Submodule F (Fin N → F), IsMDSCode C → Module.finrank F C = k → IsExtendedGRS C) :
    grsThreshold F k ≤ N := by
  refine grsThreshold_le (by omega) fun n hn => ?_
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    intro C hC hCk
    have hp (i : Fin (n + 1)) : IsExtendedGRS (punctureLinear C i.succAbove) := by
      obtain ⟨h1, h2⟩ := isMDSCode_punctureLinear hC (by omega) i
      exact ih _ h2 (h1.trans hCk)
    exact .of_two_punctureLinear hC (by omega) (by omega)
      (show (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ by simp) (hp _) (hp _)

/-- **Raising the dimension**, [Roth2006], Lemma 11.22, p. 343. The source assumes `k ≤ q - 2`. -/
theorem grsThreshold_succ_le {k : ℕ} (hk : 3 ≤ k) (hkq : k + 1 ≤ q) :
    grsThreshold F (k + 1) ≤ grsThreshold F k + 1 := by
  classical
  by_cases h : q + 1 ≤ grsThreshold F k
  · exact (grsThreshold_le_card_add_two _).trans (by omega)
  have hkt := le_grsThreshold (F := F) (k := k) (by omega)
  refine grsThreshold_le (by omega) fun n hn C hC hCk => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases le_or_gt (m + 1) (k + 2) with hm | hm
  · obtain ⟨loc⟩ := nonempty_embedding (F := F) (n := m + 1) (by omega)
    exact .of_isMDSCode_of_le_add_one hC (by omega) loc
  have hp (i : Fin (m + 1)) : IsExtendedGRS (shortenLinear C i.succAboveEmb) := by
    obtain ⟨h1, h2⟩ := isMDSCode_shortenLinear hC (by omega) i
    exact isExtendedGRS_of_grsThreshold_le (k := k) (by omega) (by omega) h2 (by omega)
  exact .of_two_shortenLinear hC (by omega) (by omega)
    (show (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ by simp) (hp _) (hp _)

/-- **Duality for thresholds**, [Roth2006], Lemma 11.23, p. 344. The source assumes
`n ≤ q + 2`. -/
theorem grsThreshold_sub_le {k n : ℕ} (hk : 3 ≤ k) (hkn : k + 2 ≤ n)
    (hn : grsThreshold F k ≤ n) : grsThreshold F (n - k) ≤ n := by
  classical
  rcases le_or_gt (q + 2) n with hnq | hnq
  · exact (grsThreshold_le_card_add_two _).trans hnq
  refine grsThreshold_le_of_forall (by omega) (by omega) fun C hC hCk => ?_
  have hdim := finrank_orthogonal_add_finrank C
  rw [Fintype.card_fin] at hdim
  exact isExtendedGRS_orthogonal_iff.mp (isExtendedGRS_of_grsThreshold_le (k := k) (by omega) hn
    ((isMDSCode_orthogonal_iff C).mpr hC) (by omega))

/-- **A partial converse**, [Roth2006], Problem 11.16, p. 360. -/
theorem le_grsThreshold_sub_sub_one {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 3 < n)
    (hn : n ≤ grsThreshold F k) : n ≤ grsThreshold F (n - k - 1) := by
  classical
  by_contra! h
  have hnq := hn.trans (grsThreshold_le_card_add_two k)
  have h1 : grsThreshold F k ≤ n - 1 := by
    refine grsThreshold_le_of_forall hk (by omega) fun C hC hCk => ?_
    have hdim := finrank_orthogonal_add_finrank C
    rw [Fintype.card_fin] at hdim
    exact isExtendedGRS_orthogonal_iff.mp (isExtendedGRS_of_grsThreshold_le
      (k := n - k - 1) (by omega) (by omega) ((isMDSCode_orthogonal_iff C).mpr hC) (by omega))
  omega

private theorem grsThreshold_add_le {K : ℕ} (hK : 3 ≤ K) (l : ℕ) (hl : K + l ≤ q) :
    grsThreshold F (K + l) ≤ grsThreshold F K + l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h1 := ih (by omega)
    have h2 := grsThreshold_succ_le (F := F) (k := K + l) (by omega) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- **Two intervals of dimensions**, [Roth2006], Proposition 11.24(i), p. 344. Let `K ≥ 3` and let
`J ≥ 2` with `Γ_q(K) ≤ K + J`. The threshold is at most `q + 1` for `K ≤ k ≤ q + 1 - J` and for
`J ≤ k ≤ q + 1 - K`. The source takes the least such `J`. -/
theorem grsThreshold_le_of_mem_intervals {K J k : ℕ} (hK : 3 ≤ K) (hJ : 2 ≤ J)
    (hKJ : grsThreshold F K ≤ K + J)
    (hk : K ≤ k ∧ k + J ≤ q + 1 ∨ J ≤ k ∧ k + K ≤ q + 1) : grsThreshold F k ≤ q + 1 := by
  have h1 (k : ℕ) (hk : K ≤ k) (hkJ : k + J ≤ q + 1) : grsThreshold F k ≤ q + 1 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    have := grsThreshold_add_le (F := F) hK l (by omega)
    omega
  rcases hk with ⟨hk, hkJ⟩ | ⟨hk, hkK⟩
  · exact h1 k hk hkJ
  · have := grsThreshold_sub_le (F := F) (k := q + 1 - k) (n := q + 1) (by omega) (by omega)
      (h1 _ (by omega) (by omega))
    rwa [show q + 1 - (q + 1 - k) = k by omega] at this

/-- **The MDS conjecture on two intervals**, [Roth2006], Proposition 11.24(ii), p. 344. Let `K ≥ 3`
with `Γ_q(K) ≤ q + 1`, and let `J ≥ 2` with `Γ_q(K) ≤ K + J`. The largest length is `q + 1` for
`K ≤ k ≤ q + 2 - J` and for `J ≤ k ≤ q + 2 - K`. The source takes the least such `J`. -/
theorem mdsMaxLength_eq_of_mem_intervals {K J k : ℕ} (hK : 3 ≤ K) (hKq : grsThreshold F K ≤ q + 1)
    (hJ : 2 ≤ J) (hKJ : grsThreshold F K ≤ K + J)
    (hk : K ≤ k ∧ k + J ≤ q + 2 ∨ J ≤ k ∧ k + K ≤ q + 2) :
    mdsMaxLength F k = ((q + 1 : ℕ) : ℕ∞) := by
  have hdual {l : ℕ} (hl : 1 ≤ l) (hkl : k + l = q + 2) (h : grsThreshold F l ≤ q + 1) :
      mdsMaxLength F k = ((q + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ (card_add_one_le_mdsMaxLength k)
    have := mdsMaxLength_sub_add_one_le (mdsMaxLength_eq_of_grsThreshold_le h).le
    rwa [show q + 1 - l + 1 = k by omega] at this
  by_cases h1 : K ≤ k ∧ k + J ≤ q + 1 ∨ J ≤ k ∧ k + K ≤ q + 1
  · exact mdsMaxLength_eq_of_grsThreshold_le (grsThreshold_le_of_mem_intervals hK hJ hKJ h1)
  rcases hk with ⟨hk, hkJ⟩ | ⟨hk, hkK⟩
  · rcases hk.eq_or_lt with rfl | hk
    · exact mdsMaxLength_eq_of_grsThreshold_le hKq
    · exact hdual (l := J) (by omega) (by omega)
        (grsThreshold_le_of_mem_intervals hK hJ hKJ (.inr ⟨le_rfl, by omega⟩))
  · exact hdual (l := K) (by omega) (by omega) hKq

/-- **The method for the MDS conjecture**, [Roth2006], §11.4, p. 345. Let `K ≥ 3` and `K + 3 ≤ N`.
If every MDS code of dimension `K` and length `N` is an extended GRS code, then the largest length
is `q + 1` for `K ≤ k ≤ q + 2 - N + K` and for `N - K ≤ k ≤ q + 2 - K`. The source allows every
positive `K`, but for `q = 4`, `K = 2` and `N = 5` the conclusion is false at `k = 3`. The source
assumes `N ≤ q + 1`. These ranges are empty for `N > q + 2`, and for `N = q + 2` the premise says
that there is no such code. -/
theorem mdsMaxLength_eq_of_forall_isExtendedGRS [DecidableEq F] {K N k : ℕ} (hK : 3 ≤ K)
    (hN : K + 3 ≤ N)
    (h : ∀ C : Submodule F (Fin N → F), IsMDSCode C → Module.finrank F C = K → IsExtendedGRS C)
    (hk : K ≤ k ∧ k + N ≤ q + 2 + K ∨ N ≤ k + K ∧ k + K ≤ q + 2) :
    mdsMaxLength F k = ((q + 1 : ℕ) : ℕ∞) := by
  rcases le_or_gt N (q + 1) with hNq | hNq
  · have hΓ := grsThreshold_le_of_forall (by omega) hN h
    exact mdsMaxLength_eq_of_mem_intervals (J := N - K) hK (by omega) (by omega) (by omega)
      (by omega)
  obtain rfl : N = q + 2 := by omega
  have hmax : mdsMaxLength F K ≤ ((q + 1 : ℕ) : ℕ∞) := by
    by_contra! hlt
    obtain ⟨C, hC, hCK⟩ := exists_isMDSCode_iff.mpr
      ⟨(by omega : K ≤ q + 2), by exact_mod_cast Order.add_one_le_of_lt hlt⟩
    exact not_isExtendedGRS (h C hC hCK)
  refine le_antisymm ?_ (card_add_one_le_mdsMaxLength k)
  obtain rfl | rfl : k = K ∨ k = q + 1 - K + 1 := by omega
  · exact hmax
  · exact mdsMaxLength_sub_add_one_le hmax

end Threshold

end Cslib.Code
