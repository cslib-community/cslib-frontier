/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSGenerator
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSSystematic
import CslibFrontier.Foundations.Data.Code.RothLempel
import CslibFrontier.Foundations.Data.Matrix.ExtendedCauchy

/-!
# The largest length of a linear MDS code

For a field `F` with `q` elements, `Cslib.Code.mdsMaxLength F k` is the supremum `L_q(k)` of the
lengths of the linear MDS codes of dimension `k` over `F`. It is infinite for `k = 1`. A length
`k + r` occurs exactly when there is a `k × r` matrix in which every square submatrix is
nonsingular. The bounds below are proved for such matrices.

The MDS conjecture (`Cslib.Code.MDSConjecture`) predicts the value for every `k`. It is an open
problem and is stated here only as a proposition. The values for `k ≤ 3`, for `k ≥ q`, and for
`k = q - 1` with `q` odd are proved below. By `Cslib.Code.mdsConjecture_iff` the rest of the
conjecture consists of upper bounds for `4 ≤ k ≤ q - 2`, and for `k = q - 1` with `q` even.

## Main definitions

* `Cslib.Code.mdsMaxLength`: the largest length of a linear MDS code of given dimension.
* `Cslib.Code.MDSConjecture`: the statement of the MDS conjecture over a given field.

## Main results

* `Cslib.Code.add_le_mdsMaxLength_iff`: the description by totally regular matrices.
* `Cslib.Code.image_div_eq_compl`: the ratios of two enumerations of the nonzero elements.
* `Cslib.Code.mdsMaxLength_succ_le`, `Cslib.Code.mdsMaxLength_sub_add_one_le`: the bounds from
  shortening and duality.
* `Cslib.Code.mdsMaxLength_one`, `Cslib.Code.mdsMaxLength_two`,
  `Cslib.Code.mdsMaxLength_three_of_odd`, `Cslib.Code.mdsMaxLength_three_of_even`,
  `Cslib.Code.mdsMaxLength_card_sub_one_of_odd`, `Cslib.Code.mdsMaxLength_of_card_le`: the known
  values.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §11.3, pp. 338–342][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix
open Cslib.Code.MacWilliamsGleason
open Cslib.ForMathlib

variable (F : Type*) [Field F]

open Classical in
/-- The supremum of the lengths of the linear MDS codes of dimension `k` over `F`, written `L_q(k)`
in [Roth2006], §11.3, p. 338, for a field with `q` elements. The value is `⊤` if these lengths are
unbounded. -/
noncomputable def mdsMaxLength (k : ℕ) : ℕ∞ :=
  ⨆ (n : ℕ) (C : Submodule F (Fin n → F)) (_ : IsMDSCode C ∧ Module.finrank F C = k), (n : ℕ∞)

variable {F}

/-- An MDS code of dimension `k` has length at most `mdsMaxLength F k`. -/
theorem le_mdsMaxLength_of_isMDSCode [DecidableEq F] {n k : ℕ} {C : Submodule F (Fin n → F)}
    (hC : IsMDSCode C) (hk : Module.finrank F C = k) : (n : ℕ∞) ≤ mdsMaxLength F k :=
  le_iSup₂_of_le n C (le_iSup_of_le ⟨by convert hC, hk⟩ le_rfl)

/-- A code on any finite set of coordinates that attains the Singleton bound gives a lower bound for
`mdsMaxLength`. -/
theorem card_le_mdsMaxLength [DecidableEq F] {ι : Type*} [Fintype ι] {k : ℕ}
    {C : Submodule F (ι → F)} (hk : Module.finrank F C = k)
    (hd : ((Fintype.card ι - k + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    (Fintype.card ι : ℕ∞) ≤ mdsMaxLength F k := by
  let e := (Fintype.equivFin ι).symm
  refine le_mdsMaxLength_of_isMDSCode (C := C.map (LinearEquiv.funCongrLeft F F e).toLinearMap)
    ?_ ((LinearEquiv.finrank_map_eq _ _).trans hk)
  rwa [isMDSCode_iff_le_minDist, LinearEquiv.finrank_map_eq, hk, minDist_map_funCongrLeft]

private theorem add_le_of_isTotallyRegular {k r : ℕ} {A : Matrix (Fin k) (Fin r) F}
    (hA : A.IsTotallyRegular) : ((k + r : ℕ) : ℕ∞) ≤ mdsMaxLength F k := by
  classical
  refine le_mdsMaxLength_of_isMDSCode ((isMDSCode_systematic_iff_totallyRegular A).mpr hA) ?_
  refine (LinearMap.finrank_range_of_inj fun x y h => funext fun i => ?_).trans
    (Module.finrank_fin_fun F)
  simpa [Matrix.vecMul, dotProduct, Matrix.one_apply] using
    congrFun h (finSumFinEquiv (.inl i))

/-- There is an MDS code of dimension `k` and length `k + r` exactly when some `k × r` matrix has
only nonsingular square submatrices, [Roth2006], §11.3, p. 338. In particular the lengths that
occur are all those from `k` to `mdsMaxLength F k`. -/
theorem add_le_mdsMaxLength_iff {k r : ℕ} :
    ((k + r : ℕ) : ℕ∞) ≤ mdsMaxLength F k ↔
      ∃ A : Matrix (Fin k) (Fin r) F, A.IsTotallyRegular := by
  classical
  refine ⟨fun h => ?_, fun ⟨A, hA⟩ => add_le_of_isTotallyRegular hA⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun l f g _ _ => by
      cases l with
      | zero => simp
      | succ l => exact (g 0).elim0⟩
  have hlt : ((k + r - 1 : ℕ) : ℕ∞) < mdsMaxLength F k :=
    lt_of_lt_of_le (by exact_mod_cast (by omega)) h
  simp only [mdsMaxLength, lt_iSup_iff] at hlt
  obtain ⟨n, C, ⟨hC, hk⟩, hn⟩ := hlt
  have hn : k + r - 1 < n := by exact_mod_cast hn
  obtain ⟨s, rfl⟩ : ∃ s, n = k + s := ⟨n - k, by omega⟩
  obtain ⟨A, hA, -⟩ := IsMDSCode.exists_map_funCongrLeft_eq (by convert hC) hk finSumFinEquiv
  exact ⟨A.submatrix id (Fin.castLE (by omega)),
    hA.submatrix Function.injective_id (Fin.castLE_injective _)⟩

/-- An MDS code of dimension `k` and length `n` exists iff `k ≤ n ≤ mdsMaxLength F k`. -/
theorem exists_isMDSCode_iff [DecidableEq F] {n k : ℕ} :
    (∃ C : Submodule F (Fin n → F), IsMDSCode C ∧ Module.finrank F C = k) ↔
      k ≤ n ∧ (n : ℕ∞) ≤ mdsMaxLength F k := by
  constructor
  · rintro ⟨C, hC, hk⟩
    exact ⟨hk ▸ (Submodule.finrank_le C).trans_eq (Module.finrank_fin_fun F),
      le_mdsMaxLength_of_isMDSCode hC hk⟩
  · rintro ⟨hk, hn⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨A, hA⟩ := add_le_mdsMaxLength_iff.mp hn
    refine ⟨_, (isMDSCode_systematic_iff_totallyRegular A).mpr hA, ?_⟩
    refine (LinearMap.finrank_range_of_inj fun x y h => funext fun i => ?_).trans
      (Module.finrank_fin_fun F)
    simpa [Matrix.vecMul, dotProduct, Matrix.one_apply] using
      congrFun h (finSumFinEquiv (.inl i))

/-- The dimension is at most the largest length. -/
theorem le_mdsMaxLength (k : ℕ) : (k : ℕ∞) ≤ mdsMaxLength F k :=
  add_le_mdsMaxLength_iff (r := 0).mpr ⟨0, fun l f g _ _ => by
    cases l with
    | zero => simp
    | succ l => exact (g 0).elim0⟩

private theorem isTotallyRegular_of_subsingleton {m n : Type*} {A : Matrix m n F}
    (h : Subsingleton m ∨ Subsingleton n) (hA : ∀ i j, A i j ≠ 0) : A.IsTotallyRegular := by
  intro l f g hf hg
  match l, f, g, hf, hg with
  | 0, _, _, _, _ => simp
  | 1, f, g, _, _ => simpa using hA _ _
  | l + 2, f, g, hf, hg =>
    rcases h with h | h
    · exact absurd (hf (Subsingleton.elim (f 0) (f 1))) (by simp)
    · exact absurd (hg (Subsingleton.elim (g 0) (g 1))) (by simp)

/-- Repetition codes have every length, [Roth2006], Propositions 11.6 and 11.15. -/
theorem mdsMaxLength_one : mdsMaxLength F 1 = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
  refine le_trans ?_ (add_le_mdsMaxLength_iff.mpr ⟨Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : F),
    isTotallyRegular_of_subsingleton (.inl inferInstance) fun _ _ => one_ne_zero⟩)
  exact_mod_cast Nat.le_add_left n 1

/-- The parity code of dimension `k`, [Roth2006], Proposition 11.6, p. 338. -/
theorem add_one_le_mdsMaxLength (k : ℕ) : ((k + 1 : ℕ) : ℕ∞) ≤ mdsMaxLength F k :=
  add_le_mdsMaxLength_iff.mpr ⟨Matrix.of fun (_ : Fin k) (_ : Fin 1) => (1 : F),
    isTotallyRegular_of_subsingleton (.inr inferInstance) fun _ _ => one_ne_zero⟩

/-- **Shortening**, [Roth2006], Lemma 11.8, p. 339. -/
theorem mdsMaxLength_succ_le (k : ℕ) : mdsMaxLength F (k + 1) ≤ mdsMaxLength F k + 1 := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rcases le_or_gt n (k + 1) with h | h
  · exact (Nat.cast_le.mpr h).trans (by
      rw [Nat.cast_add_one]; gcongr; exact le_mdsMaxLength k)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨A, hA⟩ := add_le_mdsMaxLength_iff.mp hn
    have := add_le_mdsMaxLength_iff.mpr
      ⟨A.submatrix Fin.castSucc id, hA.submatrix (Fin.castSucc_injective k) Function.injective_id⟩
    rw [show k + 1 + r = k + r + 1 by omega, Nat.cast_add_one]
    gcongr

/-- **Duality for MDS lengths.** For `k ≤ n` there is an MDS code of length `n` and dimension `k`
iff there is one of dimension `n - k`. With `1 < k < n` this is [Roth2006], Problem 11.12,
p. 359. -/
theorem natCast_le_mdsMaxLength_sub_iff {n k : ℕ} (hk : k ≤ n) :
    (n : ℕ∞) ≤ mdsMaxLength F (n - k) ↔ (n : ℕ∞) ≤ mdsMaxLength F k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, add_le_mdsMaxLength_iff, Nat.add_comm, add_le_mdsMaxLength_iff]
  exact ⟨fun ⟨A, hA⟩ => ⟨_, hA.transpose⟩, fun ⟨A, hA⟩ => ⟨_, hA.transpose⟩⟩

/-- **The bound from duality**, [Roth2006], Lemma 11.12, p. 341. The source assumes `k ≥ 2`. For
`k = 1` the hypothesis fails. -/
theorem mdsMaxLength_sub_add_one_le {n k : ℕ} (hn : mdsMaxLength F k ≤ n) :
    mdsMaxLength F (n - k + 1) ≤ n := by
  have hkn : k ≤ n := by exact_mod_cast (le_mdsMaxLength k).trans hn
  by_contra! h
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ mdsMaxLength F (n + 1 - k) := by
    rw [show n + 1 - k = n - k + 1 by omega, Nat.cast_add_one]
    exact Order.add_one_le_of_lt h
  have h2 := ((natCast_le_mdsMaxLength_sub_iff (by omega)).mp h1).trans hn
  exact absurd (Nat.cast_le.mp h2) (by omega)

private theorem mdsMaxLength_add_le {k b : ℕ} (h : mdsMaxLength F k ≤ b) (l : ℕ) :
    mdsMaxLength F (k + l) ≤ ((b + l : ℕ) : ℕ∞) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    refine (mdsMaxLength_succ_le (k + l)).trans ?_
    rw [show b + (l + 1) = b + l + 1 by omega, Nat.cast_add_one]
    gcongr

/-- **Lemma on ratios**, [Roth2006], Lemma 11.9, pp. 339–340. Let `β` and `γ` enumerate the nonzero
elements of a finite field. If the ratios `β j / γ j` with `j ≠ i` are distinct, then they are all
the nonzero elements except `-β i / γ i`. -/
theorem image_div_eq_compl [Finite F] {ι : Type*} {β γ : ι → Fˣ} (hβ : β.Bijective)
    (hγ : γ.Bijective) {i : ι} (h : Set.InjOn (fun j => β j / γ j) {i}ᶜ) :
    (fun j => β j / γ j) '' {i}ᶜ = {-(β i / γ i)}ᶜ := by
  classical
  let _ := Fintype.ofFinite F
  let _ : Fintype ι := Fintype.ofBijective _ (Equiv.ofBijective β hβ).symm.bijective
  let S : Finset Fˣ := (univ.erase i).image fun j => β j / γ j
  have hinj : Set.InjOn (fun j => β j / γ j) (univ.erase i : Finset ι) := fun a ha b hb =>
    h (by simpa using ha) (by simpa using hb)
  have hcard : S.card + 1 = Fintype.card Fˣ := by
    rw [card_image_of_injOn hinj, card_erase_add_one (mem_univ i), card_univ,
      Fintype.card_of_bijective hβ]
  obtain ⟨δ, hδ⟩ : ∃ δ, Sᶜ = {δ} := card_eq_one.mp (by rw [card_compl]; omega)
  have hprod : (∏ u ∈ S, u) * δ = -1 := by
    rw [← FiniteField.prod_univ_units_id_eq_neg_one, ← prod_mul_prod_compl S, hδ, prod_singleton]
  have hall : (∏ u ∈ S, u) * (β i / γ i) = 1 := by
    rw [prod_image hinj, prod_erase_mul _ _ (mem_univ i), prod_div_distrib,
      hβ.prod_comp fun u => u, hγ.prod_comp fun u => u, div_self']
  have hδ' : δ = -(β i / γ i) := by
    refine mul_left_cancel (a := ∏ u ∈ S, u) ?_
    rw [hprod, mul_neg, hall]
  have hS : (S : Set Fˣ) = (fun j => β j / γ j) '' {i}ᶜ := by
    ext u
    simp [S]
  rw [← hS, ← hδ', ← compl_compl S, hδ]
  simp

section Finite

variable [Fintype F]

local notation "q" => Fintype.card F

/-- **Doubly extended GRS codes** give length `q + 1` in every dimension up to `q + 1`,
[Roth2006], Proposition 11.6, p. 338. For larger dimensions the bound is trivial. -/
theorem card_add_one_le_mdsMaxLength (k : ℕ) : ((q + 1 : ℕ) : ℕ∞) ≤ mdsMaxLength F k := by
  classical
  rcases le_or_gt (q + 1) k with hk | hk
  · exact (Nat.cast_le.mpr hk).trans (le_mdsMaxLength k)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show k ≤ q by omega)
  obtain ⟨g⟩ : Nonempty (Fin k ⊕ Fin r ≃ F) := ⟨Fintype.equivOfCardEq (by simp [hr])⟩
  rw [hr, Nat.add_assoc, add_le_mdsMaxLength_iff]
  refine ⟨Matrix.of fun i j => (finSuccEquiv r j).elim (1 / 1)
    (Cslib.ForMathlib.Matrix.scaledCauchy (g ∘ .inl) (g ∘ .inr) 1 1 i), ?_⟩
  refine ((Cslib.ForMathlib.Matrix.isExtendedCauchy_submatrix_equiv (finSuccEquiv r).symm).mp
    ?_).isTotallyRegular
  refine Cslib.ForMathlib.Matrix.isExtendedCauchy_option_iff.mpr ⟨g ∘ .inl, g ∘ .inr, 1, 1, 1,
    g.injective.comp Sum.inl_injective, g.injective.comp Sum.inr_injective,
    fun i j h => Sum.inl_ne_inr (g.injective h), by simp, by simp, one_ne_zero, ?_⟩
  ext i j
  simp

/-- **Triply extended GRS codes** and their duals give length `q + 2` in dimensions `3` and `q - 1`
for even `q`, [Roth2006], Proposition 11.6, p. 338. -/
theorem card_add_two_le_mdsMaxLength [CharP F 2] {k : ℕ} (hk : k = 3 ∨ k = q - 1) :
    ((q + 2 : ℕ) : ℕ∞) ≤ mdsMaxLength F k := by
  classical
  have hq := Fintype.one_lt_card (α := F)
  have h1 : ((q + 2 : ℕ) : ℕ∞) ≤ mdsMaxLength F (q - 1) := by
    obtain ⟨h1, h2⟩ := triplyExtendedRS_parameters (F := F)
    have h3 : Fintype.card (Option (Option F)) = q + 2 := by simp
    have := card_le_mdsMaxLength h1 (by
      rw [h2, h3, show q + 2 - (q - 1) + 1 = 4 by omega]; rfl)
    rwa [h3] at this
  rcases hk with rfl | rfl
  · rw [← natCast_le_mdsMaxLength_sub_iff (by omega), show q + 2 - 3 = q - 1 by omega]
    exact h1
  · exact h1

private theorem isEmpty_isTotallyRegular_two {A : Matrix (Fin 2) (Fin q) F} :
    ¬ A.IsTotallyRegular := by
  classical
  intro hA
  have h := Fintype.card_le_of_injective (fun j => Units.mk0 (A 1 j / A 0 j)
    (div_ne_zero (hA.apply_ne_zero _ _) (hA.apply_ne_zero _ _)))
    fun i j hij => hA.div_injective one_ne_zero (congrArg Units.val hij)
  rw [Fintype.card_fin, Fintype.card_units] at h
  have := Fintype.card_pos (α := F)
  omega

/-- [Roth2006], Lemma 11.7, p. 339. -/
theorem mdsMaxLength_two_le : mdsMaxLength F 2 ≤ ((q + 1 : ℕ) : ℕ∞) := by
  by_contra! h
  have h1 : ((2 + q : ℕ) : ℕ∞) ≤ mdsMaxLength F 2 := by
    rw [show 2 + q = q + 1 + 1 by omega, Nat.cast_add_one]
    exact Order.add_one_le_of_lt h
  obtain ⟨A, hA⟩ := add_le_mdsMaxLength_iff.mp h1
  exact isEmpty_isTotallyRegular_two hA

private theorem not_isTotallyRegular_three (hq : Odd q) {A : Matrix (Fin 3) (Fin (q - 1)) F} :
    ¬ A.IsTotallyRegular := by
  classical
  intro hA
  have hq1 := Fintype.one_lt_card (α := F)
  let c (a : Fin 3) (j : Fin (q - 1)) : Fˣ := Units.mk0 (A a j) (hA.apply_ne_zero _ _)
  have hinj {a b : Fin 3} (hab : a ≠ b) : Function.Injective fun j => c b j / c a j :=
    fun i j h => hA.div_injective hab.symm (by simpa [c] using congrArg Units.val h)
  have hbij {a b : Fin 3} (hab : a ≠ b) : Function.Bijective fun j => c b j / c a j :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj hab, by rw [Fintype.card_fin, Fintype.card_units]⟩
  let i : Fin (q - 1) := ⟨0, by omega⟩
  have hr (j) : (c 1 j / c 0 j) / (c 2 j / c 0 j) = c 1 j / c 2 j := div_div_div_cancel_right _ _ _
  have h := image_div_eq_compl (i := i) (hbij (a := 0) (b := 1) (by decide))
    (hbij (a := 0) (b := 2) (by decide))
    fun a _ b _ hab => hinj (a := 2) (b := 1) (by decide) (by simpa only [hr] using hab)
  have h2 : (2 : F) ≠ 0 :=
    Ring.two_ne_zero (mt FiniteField.even_card_of_char_two (by rw [Nat.odd_iff.mp hq]; decide))
  have hmem : c 1 i / c 2 i ∈ ({-((c 1 i / c 0 i) / (c 2 i / c 0 i))}ᶜ : Set Fˣ) := by
    rw [hr]
    intro h'
    have h' := congrArg Units.val (Set.mem_singleton_iff.mp h')
    rw [Units.val_neg, eq_neg_iff_add_eq_zero, ← two_mul] at h'
    exact (mul_ne_zero h2 (Units.ne_zero _)) h'
  rw [← h] at hmem
  obtain ⟨j, hj, hji⟩ := hmem
  exact hj (hinj (a := 2) (b := 1) (by decide) (by simpa only [hr] using hji))

/-- [Roth2006], Lemma 11.10, p. 340, for odd `q`. -/
theorem mdsMaxLength_three_le_of_odd (hq : Odd q) :
    mdsMaxLength F 3 ≤ ((q + 1 : ℕ) : ℕ∞) := by
  by_contra! h
  have hq1 := Fintype.one_lt_card (α := F)
  have h1 : ((3 + (q - 1) : ℕ) : ℕ∞) ≤ mdsMaxLength F 3 := by
    rw [show 3 + (q - 1) = q + 1 + 1 by omega, Nat.cast_add_one]
    exact Order.add_one_le_of_lt h
  obtain ⟨A, hA⟩ := add_le_mdsMaxLength_iff.mp h1
  exact not_isTotallyRegular_three hq hA

/-- The bound for `k ≥ 2` and every `q`. For `k = 3` and even `q` it is [Roth2006], Lemma 11.10,
p. 340, and for `k ≥ 3` and even `q` it is Lemma 11.11. The source also derives it from the
Griesmer bound, p. 341. -/
theorem mdsMaxLength_le {k : ℕ} (hk : 2 ≤ k) : mdsMaxLength F k ≤ ((q + k - 1 : ℕ) : ℕ∞) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  convert mdsMaxLength_add_le (mdsMaxLength_two_le (F := F)) l using 2
  omega

/-- [Roth2006], Lemma 11.11, p. 340, for odd `q`. -/
theorem mdsMaxLength_le_of_odd (hq : Odd q) {k : ℕ} (hk : 3 ≤ k) :
    mdsMaxLength F k ≤ ((q + k - 2 : ℕ) : ℕ∞) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  convert mdsMaxLength_add_le (mdsMaxLength_three_le_of_odd hq) l using 2
  omega

/-- [Roth2006], Lemma 11.13, p. 341. -/
theorem mdsMaxLength_le_add_one {k : ℕ} (hk : q ≤ k) :
    mdsMaxLength F k ≤ ((k + 1 : ℕ) : ℕ∞) := by
  have h := mdsMaxLength_sub_add_one_le (mdsMaxLength_two_le (F := F))
  have hq1 := Fintype.one_lt_card (α := F)
  rw [show q + 1 - 2 + 1 = q by omega] at h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  convert mdsMaxLength_add_le h l using 2
  omega

/-- [Roth2006], Lemma 11.14, p. 341. -/
theorem mdsMaxLength_card_sub_one_le_of_odd (hq : Odd q) :
    mdsMaxLength F (q - 1) ≤ ((q + 1 : ℕ) : ℕ∞) := by
  have h := mdsMaxLength_sub_add_one_le (mdsMaxLength_three_le_of_odd hq)
  have hq1 := Fintype.one_lt_card (α := F)
  rwa [show q + 1 - 3 + 1 = q - 1 by omega] at h

/-- [Roth2006], Proposition 11.15, p. 341. -/
theorem mdsMaxLength_two : mdsMaxLength F 2 = ((q + 1 : ℕ) : ℕ∞) :=
  mdsMaxLength_two_le.antisymm (card_add_one_le_mdsMaxLength 2)

/-- [Roth2006], Proposition 11.15, p. 341, for `k = 3` and odd `q`. -/
theorem mdsMaxLength_three_of_odd (hq : Odd q) : mdsMaxLength F 3 = ((q + 1 : ℕ) : ℕ∞) :=
  (mdsMaxLength_three_le_of_odd hq).antisymm (card_add_one_le_mdsMaxLength 3)

/-- [Roth2006], Proposition 11.15, p. 341, for `k = 3` and even `q`. -/
theorem mdsMaxLength_three_of_even (hq : Even q) : mdsMaxLength F 3 = ((q + 2 : ℕ) : ℕ∞) := by
  have : CharP F 2 := ringChar.eq_iff.mp
    (FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp hq))
  exact (mdsMaxLength_le (by omega)).antisymm (card_add_two_le_mdsMaxLength (.inl rfl))

/-- [Roth2006], Proposition 11.15, p. 341, for `k = q - 1` and odd `q`. -/
theorem mdsMaxLength_card_sub_one_of_odd (hq : Odd q) :
    mdsMaxLength F (q - 1) = ((q + 1 : ℕ) : ℕ∞) :=
  (mdsMaxLength_card_sub_one_le_of_odd hq).antisymm (card_add_one_le_mdsMaxLength _)

/-- [Roth2006], Proposition 11.15, p. 341, for `k ≥ q`. -/
theorem mdsMaxLength_of_card_le {k : ℕ} (hk : q ≤ k) : mdsMaxLength F k = ((k + 1 : ℕ) : ℕ∞) :=
  (mdsMaxLength_le_add_one hk).antisymm (add_one_le_mdsMaxLength k)

variable (F) in
/-- **The MDS conjecture** over `F`, [Roth2006], Conjecture 11.16, p. 342. It is open in general,
and is recorded as a proposition and not asserted. The hypothesis `2 ≤ k` in the third clause is not
in the source, where `q = 2` and `k = q - 1 = 1` would give two different values. -/
def MDSConjecture : Prop :=
  mdsMaxLength F 1 = ⊤ ∧
    (∀ k, 2 ≤ k → k < q → ¬ (Even q ∧ (k = 3 ∨ k = q - 1)) →
      mdsMaxLength F k = ((q + 1 : ℕ) : ℕ∞)) ∧
    (∀ k, 2 ≤ k → Even q ∧ (k = 3 ∨ k = q - 1) → mdsMaxLength F k = ((q + 2 : ℕ) : ℕ∞)) ∧
    ∀ k, q ≤ k → mdsMaxLength F k = ((k + 1 : ℕ) : ℕ∞)

/-- The MDS conjecture over `F` amounts to the upper bounds in the cases that Proposition 11.15 of
[Roth2006] leaves open: `4 ≤ k ≤ q - 2`, and `k = q - 1` for even `q`. -/
theorem mdsConjecture_iff : MDSConjecture F ↔
    (∀ k, 4 ≤ k → k + 2 ≤ q → mdsMaxLength F k ≤ ((q + 1 : ℕ) : ℕ∞)) ∧
      (Even q → 5 ≤ q → mdsMaxLength F (q - 1) ≤ ((q + 2 : ℕ) : ℕ∞)) := by
  have hq1 := Fintype.one_lt_card (α := F)
  constructor
  · rintro ⟨-, h1, h2, -⟩
    exact ⟨fun k hk hkq => (h1 k (by omega) (by omega) (by omega)).le,
      fun he hq => (h2 _ (by omega) ⟨he, .inr rfl⟩).le⟩
  · rintro ⟨h1, h2⟩
    refine ⟨mdsMaxLength_one, fun k hk hkq hne => ?_, ?_, fun k hk => mdsMaxLength_of_card_le hk⟩
    · rcases Nat.even_or_odd q with he | ho
      · rcases hk.eq_or_lt with rfl | hk
        · exact mdsMaxLength_two
        · have hne' : ¬ (k = 3 ∨ k = q - 1) := fun h => hne ⟨he, h⟩
          exact (h1 k (by omega) (by omega)).antisymm (card_add_one_le_mdsMaxLength k)
      · rcases (by omega : k = 2 ∨ k = 3 ∨ k = q - 1 ∨ (4 ≤ k ∧ k + 2 ≤ q)) with
          rfl | rfl | rfl | ⟨h4, h5⟩
        · exact mdsMaxLength_two
        · exact mdsMaxLength_three_of_odd ho
        · exact mdsMaxLength_card_sub_one_of_odd ho
        · exact (h1 k h4 h5).antisymm (card_add_one_le_mdsMaxLength k)
    · rintro k hk ⟨he, rfl | rfl⟩
      · exact mdsMaxLength_three_of_even he
      · have : CharP F 2 := ringChar.eq_iff.mp
          (FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp he))
        refine le_antisymm ?_ (card_add_two_le_mdsMaxLength (.inr rfl))
        rcases Nat.lt_or_ge q 5 with h | h
        · have h4 : q = 4 := by obtain ⟨m, hm⟩ := he; omega
          have := mdsMaxLength_three_of_even he
          rw [show q - 1 = 3 by omega]
          exact this.le
        · exact h2 he h

end Finite

end Cslib.Code
