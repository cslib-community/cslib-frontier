/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ConstrainedMCA
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# List-Decoding-Regime Affine-Subspace MCA Past `δ/2` via Puncturing Invariance

Proves Theorem 6 (`affineSubspace_mca_listDecoding`): across the entire cubic regime
`(1 - e/n)^3 > 1 - d/n`—including strictly past the unique-decoding radius `δ/2` whenever
`δ > 3 - √5`—for every `m ≥ 1`, every linear code `C` with `d ≤ minDist C` over a finite field `F`
satisfies `m`-dimensional affine-subspace Mutual Correlated Agreement with exception fraction at
most `(∑_{t < m} L^t) * (curveMcaBound n d 1 1 (n - e) + 1) / |F|`, where
`L = max 1 ⌊johnsonListBound n d e⌋₊`.

The proof proceeds by induction on `m`, combining Markov averaging across 1D slices, the
alphabet-independent interleaved Johnson list bound (`interleaved_johnson_list_bound`), and
puncturing invariance (`Cslib.Code.punctureLinear` + `puncturing_params_mono`).

## Main results

* `Cslib.Code.LinearCodeIOPP.affineSubspace_mca_listDecoding`: list-decoding-regime
  affine-subspace Mutual Correlated Agreement across all `(1 - e/n)^3 > 1 - d/n`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Difference of two affine evaluations equals the homogeneous evaluation on the difference. -/
private lemma affineEval_sub_zero {F ι : Type*} [Field F] {m : ℕ}
    (u₀ : ι → F) (u : Fin m → ι → F) (x y : Fin m → F) :
    affineEval 0 u (x - y) = affineEval u₀ u x - affineEval u₀ u y := by
  ext i
  simp only [affineEval, Pi.zero_apply, zero_add, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Puncturing a linear code `C` of minimum distance at least `d` at strictly fewer than `d`
coordinates `E` is injective on `C`. -/
private lemma punctureLinear_injOn {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ} (E : Finset ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) (hEd : E.card < d)
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : LinearMap.funLeft F F (Subtype.val : {i : ι // i ∉ E} → ι) c₁ =
      LinearMap.funLeft F F (Subtype.val : {i : ι // i ∉ E} → ι) c₂) :
    c₁ = c₂ := by
  by_contra hne
  have hd_le := le_hammingDist_zero_of_le_minDist hmin (C.sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)
  have hsub : Finset.univ.filter (fun i : ι => (c₁ - c₂) i ≠ 0) ⊆ E := by
    intro i hi
    by_contra hiE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hi
    exact hi (congr_fun heq ⟨i, hiE⟩)
  have hle : hammingDist (c₁ - c₂) 0 ≤ E.card := Finset.card_le_card hsub
  omega

/-- Puncturing a linear code `C` at a set `E` of coordinates lowers its minimum distance by at
most `E.card`. -/
private lemma minDist_punctureLinear_sub {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    [DecidableEq ι] {C : Submodule F (ι → F)} {d : ℕ} (E : Finset ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    ((d - E.card : ℕ) : ℕ∞) ≤
      minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
        Set ({i : ι // i ∉ E} → F)) := by
  classical
  have hpunc := minDist_le_minDist_puncture_add (C : Set (ι → F))
    (Subtype.val : {i : ι // i ∉ E} → ι)
  rw [← coe_punctureLinear] at hpunc
  have hcompl : Finset.univ \ Finset.univ.image (Subtype.val : {i : ι // i ∉ E} → ι) = E := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, Subtype.exists,
      not_exists]
    exact ⟨fun h => by_contra fun hi => h i hi rfl, fun hi x hx hxi => hx (hxi ▸ hi)⟩
  rw [hcompl] at hpunc
  have hle : (d : ℕ∞) ≤
      minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
        Set ({i : ι // i ∉ E} → F)) + (E.card : ℕ∞) :=
    hmin.trans hpunc
  cases hm : minDist (punctureLinear C (Subtype.val : {i : ι // i ∉ E} → ι) :
      Set ({i : ι // i ∉ E} → F)) with
  | top => exact le_top
  | coe m =>
    rw [hm, ← Nat.cast_add, Nat.cast_le] at hle
    exact Nat.cast_le.mpr (by omega)

/-- Slicing cardinality identity for `S ⊆ (Fin (k + 1) → F)` along the last coordinate via
`Fin.snoc`. -/
private lemma card_eq_sum_snoc_slice {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (S : Finset (Fin (k + 1) → F)) :
    S.card = ∑ xbar : Fin k → F, (Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card :=
  card_eq_sum_equiv_slice
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun x => (Fin.init x, x (Fin.last k))
      left_inv := fun ⟨xbar, α⟩ => by
        simp only [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun x => Fin.snoc_init_self x }
    S

/-- Markov slicing bound on `F ^ (k + 1)`: splitting last-coordinate slices of `S` at threshold
`M ≥ 0` bounds `|S| / |F| ^ (k + 1)` by `M / |F| + |Heavy| / |F| ^ k`. -/
private lemma heavy_slice_markov_bound {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {k : ℕ}
    (S : Finset (Fin (k + 1) → F)) {M : ℝ} (hM : 0 ≤ M) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
      M / (Fintype.card F : ℝ) +
        ((Finset.univ.filter (fun xbar : Fin k → F =>
          M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) /
          (Fintype.card F : ℝ) ^ k := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_real : (S.card : ℝ) = ∑ xbar : Fin k → F,
      ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ) := by
    exact_mod_cast card_eq_sum_snoc_slice S
  have hsum_ub : (S.card : ℝ) ≤
      ((Finset.univ.filter (fun xbar : Fin k → F =>
        M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) *
          (q : ℝ) + (q : ℝ) ^ k * M := by
    rw [hS_real]
    have h := sum_filter_split_le_card_mul (Finset.univ : Finset (Fin k → F))
      (fun xbar => ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))
      (q : ℝ) M (fun _ _ => Nat.cast_le.mpr (Finset.card_le_univ _)) hM
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h
  rw [div_le_iff₀ (pow_pos hq_pos (k + 1))]
  have hRHS : (M / (q : ℝ) +
      ((Finset.univ.filter (fun xbar : Fin k → F =>
        M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) /
        (q : ℝ) ^ k) * (q : ℝ) ^ (k + 1) =
      (q : ℝ) ^ k * M +
        ((Finset.univ.filter (fun xbar : Fin k → F =>
          M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) *
          (q : ℝ) := by
    rw [pow_succ]
    field_simp [hq_pos.ne', (pow_pos hq_pos k).ne']
  linarith

/-- One-dimensional base case (`m = 1`) of list-decoding affine-subspace MCA, reducing to
`unweighted_mca_line_beyond_unique`. -/
private lemma affineSubspace_mca_dim_one
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin 1 → ι → F) (S : Finset (Fin 1 → F))
    (hS : ∀ x ∈ S, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e ∧
      ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ≤
      (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  refine div_le_div_of_nonneg_right ?_ hq_pos.le
  let S₁ : Finset F := S.image (fun x : Fin 1 → F => x 0)
  have hS₁_card : S₁.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ hxy => funext fun j => by
      fin_cases j
      exact hxy)
  let u_line : Fin 2 → ι → F := fun j => if j = 0 then u₀ else u 0
  have hline_le := unweighted_mca_line_beyond_unique hn hd hdn he hmin hη u_line S₁
    (fun β hβ => by
      rcases Finset.mem_image.mp hβ with ⟨x, hxS, rfl⟩
      rcases hS x hxS with ⟨c, hcC, hdist, hunexp⟩
      have hev_eq : curveEval u_line (x 0) = affineEval u₀ u x := funext fun i => by
        rw [curveEval, Fin.sum_univ_two, affineEval, Fin.sum_univ_one]
        simp only [u_line, Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one,
          one_ne_zero]
      refine ⟨c, hcC, hev_eq.symm ▸ hdist, fun v hv => ?_⟩
      have haff : IsAffineCorrAgree C e u₀ u (v 0) (fun _ => v 1) := by
        refine ⟨hv.1 0, fun _ => hv.1 1, (Finset.card_le_card (fun i hi => ?_)).trans hv.2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with h0 | ⟨j, hj⟩
        · exact ⟨0, by simpa only [u_line, ↓reduceIte] using h0⟩
        · have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          exact ⟨1, by simpa only [u_line, one_ne_zero, ↓reduceIte] using hj⟩
      have hveq : curveEval v (x 0) = affineEval (v 0) (fun _ => v 1) x := funext fun i => by
        rw [curveEval, Fin.sum_univ_two, affineEval, Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
      rw [hveq]
      exact hunexp (v 0) (fun _ => v 1) haff)
  rw [← hS₁_card]
  linarith

/-- Heavy 1D fiber witness: if the last-coordinate slice of `S` above `xbar` has size strictly
greater than `curveMcaBound n d 1 1 (n - e)`, then the fiber line admits a correlated codeword
pair `(v_bar, w_bar)` matching some witness `c_wit (Fin.snoc xbar α)`. -/
private lemma heavy_slice_correl_line
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e k : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin (k + 2) → ι → F)
    (S : Finset (Fin (k + 2) → F))
    (c_wit : ∀ x ∈ S, ι → F)
    (hc_mem : ∀ x (hx : x ∈ S), c_wit x hx ∈ C)
    (hc_dist : ∀ x (hx : x ∈ S), hammingDist (affineEval u₀ u x) (c_wit x hx) ≤ e)
    (xbar : Fin (k + 1) → F)
    (hgt : curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) <
      ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ)) :
    ∃ (v_bar w_bar : ι → F) (α : F) (hα : Fin.snoc xbar α ∈ S),
      v_bar ∈ C ∧ w_bar ∈ C ∧
      (Finset.univ.filter (fun i : ι =>
        affineEval u₀ (fun j => u j.castSucc) xbar i ≠ v_bar i ∨
          u (Fin.last (k + 1)) i ≠ w_bar i)).card ≤ e ∧
      c_wit (Fin.snoc xbar α) hα = fun i => v_bar i + α * w_bar i := by
  classical
  let u_pre : Fin (k + 1) → ι → F := fun j => u j.castSucc
  let u_last : ι → F := u (Fin.last (k + 1))
  let g : Fin 2 → ι → F := fun j => if j = 0 then affineEval u₀ u_pre xbar else u_last
  have hg_eval : ∀ α : F, curveEval g α = affineEval u₀ u (Fin.snoc xbar α) := by
    intro α
    ext i
    rw [curveEval, Fin.sum_univ_two]
    simp only [g, Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one, one_ne_zero,
      affineEval]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [u_pre, u_last, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  by_contra hno
  push Not at hno
  have hle := unweighted_mca_line_beyond_unique hn hd hdn he hmin hη g
    (Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)) (fun α hα => by
      have hαS : Fin.snoc xbar α ∈ S := (Finset.mem_filter.mp hα).2
      refine ⟨c_wit _ hαS, hc_mem _ hαS, (hg_eval α).symm ▸ hc_dist _ hαS, fun v hv => ?_⟩
      have hdis : (Finset.univ.filter (fun i : ι =>
          affineEval u₀ u_pre xbar i ≠ v 0 i ∨ u_last i ≠ v 1 i)).card ≤ e := by
        refine (Finset.card_le_card (fun i hi => ?_)).trans hv.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with h0 | h1
        · exact ⟨0, by simpa only [g, ↓reduceIte] using h0⟩
        · exact ⟨1, by simpa only [g, one_ne_zero, ↓reduceIte] using h1⟩
      have hveq : curveEval v α = fun i => v 0 i + α * v 1 i := funext fun i => by
        rw [curveEval, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
      rw [hveq]
      exact hno (v 0) (v 1) α hαS (hv.1 0) (hv.1 1) hdis)
  linarith

/-- Johnson list-size bound for the set of slope codewords `w ∈ C` within Hamming distance `e` of
a single target word `u_last`. -/
private lemma card_slope_list_le_johnson
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u_last : ι → F) (W_list : Finset (ι → F))
    (hW : ∀ w ∈ W_list, w ∈ C ∧ (Finset.univ.filter (fun i : ι => u_last i ≠ w i)).card ≤ e) :
    W_list.card ≤ max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) := by
  classical
  let T₁ : Finset (Fin 1 → ι → F) := W_list.image (fun w _ => w)
  have hT₁_card : T₁.card = W_list.card :=
    Finset.card_image_of_injective _ (fun _ _ hab => congr_fun hab 0)
  have hT₁_corr : ∀ v ∈ T₁, IsCorrAgree C e (fun _ : Fin 1 => u_last) v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hwW, rfl⟩
    refine ⟨fun _ => (hW w hwW).1, (Finset.card_le_card (fun i hi => ?_)).trans (hW w hwW).2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨_, hj⟩
    exact hj
  have hJ := interleaved_johnson_list_bound hn hd hdn he hmin (sq_gap_of_cubic_gap hn hη)
    (fun _ : Fin 1 => u_last) T₁ hT₁_corr
  rw [hT₁_card] at hJ
  exact (Nat.le_floor hJ).trans (le_max_right 1 _)

/-- Zero-distance (`e = 0`) affine-subspace MCA: any set `H` of points `x ∈ F^(k + 1)` admitting an
unexplained exact codeword `affineEval u₀ u x ∈ C` lies in a proper coset and therefore has
cardinality at most `|F| ^ k`. -/
private lemma affineSubspace_mca_dist_zero
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {k : ℕ}
    (u₀ : ι → F) (u : Fin (k + 1) → ι → F) (H : Finset (Fin (k + 1) → F))
    (hH : ∀ x ∈ H, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ 0 ∧
      ∀ v₀ v, IsAffineCorrAgree C 0 u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    H.card ≤ (Fintype.card F) ^ k := by
  classical
  by_cases hH_emp : H = ∅
  · rw [hH_emp, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨xb0, hxb0⟩ := Finset.ne_empty_iff_nonempty.mp hH_emp
  rcases hH xb0 hxb0 with ⟨c0, hc0C, hc0d, hc0unexp⟩
  rw [Nat.le_zero, hammingDist_eq_zero] at hc0d
  let W₀ := affineEvalSubmodule C u ∅
  have hW0_ne_top : W₀ ≠ ⊤ := by
    intro htop
    obtain ⟨v₀, v, haff, heq⟩ := isAffineCorrAgree_of_evalSubspace_top hc0C
      (fun i _ => congr_fun hc0d i) htop
    have hv₀_eq : v₀ = u₀ := funext (fun i => (heq i (Finset.notMem_empty i)).1)
    have hv_eq : v = u := funext (fun j => funext (fun i => (heq i (Finset.notMem_empty i)).2 j))
    rw [Finset.card_empty] at haff
    exact hc0unexp v₀ v haff (by rw [hv₀_eq, hv_eq, hc0d])
  let H_shift := H.image (fun x => x - xb0)
  have hshift_card : H_shift.card = H.card :=
    Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
  have hshift_sub : ∀ y ∈ H_shift, y ∈ W₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxH, rfl⟩
    rcases hH x hxH with ⟨cx, hcxC, hcxd, _⟩
    rw [Nat.le_zero, hammingDist_eq_zero] at hcxd
    rw [mem_affineEvalSubmodule_empty_iff, affineEval_sub_zero u₀ u x xb0, hcxd, hc0d]
    exact C.sub_mem hcxC hc0C
  have hcard_le := card_proper_submodule_le (Nat.succ_pos k) W₀ hW0_ne_top H_shift hshift_sub
  simpa only [hshift_card, Nat.succ_sub_one] using hcard_le

/-- Puncturing lift: given a fixed slope `w0 ∈ C` with error support `E0 = {i | u_last i ≠ w0 i}`
of size `≤ e < d`, any point `xbar` with an unexplained witness `v_bar + α • w0` yields an
unexplained witness `res v_bar` in the punctured code `punctureLinear C Subtype.val` at radius
`e - E0.card`. -/
private lemma puncture_unexplained_lift
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    {C : Submodule F (ι → F)} {d e k : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (u₀ : ι → F) (u : Fin (k + 2) → ι → F)
    (w0 v_bar : ι → F) (hw0C : w0 ∈ C) (hv_bar_mem : v_bar ∈ C)
    (xbar : Fin (k + 1) → F) (α : F)
    (hE0_le : (Finset.univ.filter (fun i : ι => u (Fin.last (k + 1)) i ≠ w0 i)).card ≤ e)
    (hE0_lt_d : (Finset.univ.filter (fun i : ι => u (Fin.last (k + 1)) i ≠ w0 i)).card < d)
    (hbar_dis : (Finset.univ.filter (fun i : ι =>
      affineEval u₀ (fun j => u j.castSucc) xbar i ≠ v_bar i ∨
        u (Fin.last (k + 1)) i ≠ w0 i)).card ≤ e)
    (hunexp : ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v →
      (fun i => v_bar i + α * w0 i) ≠ affineEval v₀ v (Fin.snoc xbar α)) :
    let E0 := Finset.univ.filter (fun i : ι => u (Fin.last (k + 1)) i ≠ w0 i)
    let res : (ι → F) →ₗ[F] ({i : ι // i ∉ E0} → F) := LinearMap.funLeft F F Subtype.val
    let C' := punctureLinear C (Subtype.val : {i : ι // i ∉ E0} → ι)
    ∃ c' ∈ C',
      hammingDist (affineEval (res u₀) (fun j => res (u j.castSucc)) xbar) c' ≤ e - E0.card ∧
      ∀ v₀' v', IsAffineCorrAgree C' (e - E0.card) (res u₀) (fun j => res (u j.castSucc)) v₀' v' →
        c' ≠ affineEval v₀' v' xbar := by
  classical
  intro E0 res C'
  let u_pre : Fin (k + 1) → ι → F := fun j => u j.castSucc
  refine ⟨res v_bar, mem_punctureLinear.mpr ⟨v_bar, hv_bar_mem, rfl⟩, ?_, ?_⟩
  · have hsub_u : E0 ∪ (Finset.univ.filter (fun i : ι =>
        i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar i)) ⊆
        Finset.univ.filter (fun i : ι =>
          affineEval u₀ u_pre xbar i ≠ v_bar i ∨ u (Fin.last (k + 1)) i ≠ w0 i) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiE | hi2
      · simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hiE ⊢
        exact Or.inr hiE
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi2 ⊢
        exact Or.inl hi2.2
    have hcard_eq :
        hammingDist (affineEval (res u₀) (fun j => res (u j.castSucc)) xbar) (res v_bar) =
        (Finset.univ.filter (fun i : ι => i ∉ E0 ∧ affineEval u₀ u_pre xbar i ≠ v_bar i)).card := by
      rw [hammingDist]
      refine Finset.card_bij (fun (i : {i : ι // i ∉ E0}) _ => i.val)
        (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ hab => Subtype.ext hab)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩)
    have hle_tot := Finset.card_le_card hsub_u
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr (fun _ hiE hi2 => (Finset.mem_filter.mp hi2).2.1 hiE)),
      ← hcard_eq] at hle_tot
    have hbar_dis' : (Finset.univ.filter (fun i : ι =>
        affineEval u₀ u_pre xbar i ≠ v_bar i ∨ u (Fin.last (k + 1)) i ≠ w0 i)).card ≤ e := hbar_dis
    omega
  · intro v₀' v' hv' hceq'
    rcases mem_punctureLinear.mp hv'.1 with ⟨v₀_lift, hv₀C, rfl⟩
    choose v_pre_lift hv_preC hv_pre_eq using fun j => mem_punctureLinear.mp (hv'.2.1 j)
    let v_full : Fin (k + 2) → ι → F := Fin.snoc v_pre_lift w0
    have hv_full_mem : ∀ j, v_full j ∈ C := fun j =>
      Fin.lastCases (by simpa only [v_full, Fin.snoc_last] using hw0C)
        (fun j' => by simpa only [v_full, Fin.snoc_castSucc] using hv_preC j') j
    have hcorr_full : IsAffineCorrAgree C e u₀ u v₀_lift v_full := by
      refine ⟨hv₀C, hv_full_mem, ?_⟩
      let D' := Finset.univ.filter (fun i : {i : ι // i ∉ E0} =>
        res u₀ i ≠ res v₀_lift i ∨ ∃ j : Fin (k + 1), res (u_pre j) i ≠ v' j i)
      have hsub : Finset.univ.filter (fun i : ι => u₀ i ≠ v₀_lift i ∨ ∃ j, u j i ≠ v_full j i) ⊆
          E0 ∪ D'.image Subtype.val := by
        intro i hi
        by_cases hiE : i ∈ E0
        · exact Finset.mem_union_left _ hiE
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨⟨i, hiE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases hi with h0 | ⟨j, hj⟩
          · exact Or.inl h0
          · refine Fin.lastCases (fun hlast => absurd ?_ hiE) (fun j' hj' => Or.inr ⟨j', ?_⟩) j hj
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simpa only [v_full, Fin.snoc_last] using hlast⟩
            · have hvp : v' j' ⟨i, hiE⟩ = v_pre_lift j' i :=
                (congr_fun (hv_pre_eq j') ⟨i, hiE⟩).symm
              rw [hvp]
              simpa only [res, u_pre, v_full, LinearMap.funLeft_apply, Function.comp_apply,
                Fin.snoc_castSucc] using hj'
      calc (Finset.univ.filter (fun i : ι => u₀ i ≠ v₀_lift i ∨ ∃ j, u j i ≠ v_full j i)).card
          ≤ (E0 ∪ D'.image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ E0.card + (D'.image Subtype.val).card := Finset.card_union_le _ _
        _ ≤ E0.card + D'.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ E0.card + (e - E0.card) := Nat.add_le_add_left hv'.2.2 _
        _ = e := Nat.add_sub_of_le hE0_le
    have hvbar_eq : v_bar = affineEval v₀_lift v_pre_lift xbar := by
      refine punctureLinear_injOn E0 hmin hE0_lt_d hv_bar_mem
        (affineEval_mem_of_mem hv₀C hv_preC xbar) ?_
      rw [hceq']
      ext i'
      simp only [affineEval, LinearMap.funLeft_apply]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hvp : v' j i' = v_pre_lift j i'.val := (congr_fun (hv_pre_eq j) i').symm
      rw [hvp]
    have hcontr : (fun i => v_bar i + α * w0 i) = affineEval v₀_lift v_full (Fin.snoc xbar α) := by
      rw [hvbar_eq]
      ext i
      simp only [affineEval, v_full, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    exact hunexp v₀_lift v_full hcorr_full hcontr

/-- Inductive fiber bound for a fixed error set `E0`: bounds the fraction of points `xbar ∈ Hw`
with unexplained punctured witnesses by `G_sum * (M_line + 1) / |F|`, handling both the `|E0| = e`
zero-distance case and the `|E0| < e` punctured inductive step. -/
private lemma puncture_fiber_bound.{u_F, u_ι}
    {F : Type u_F} {ι : Type u_ι} [Field F] [Fintype F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    {C : Submodule F (ι → F)} {d e k : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin (k + 2) → ι → F)
    (E0 : Finset ι) (hE0_le : E0.card ≤ e)
    (Hw : Finset (Fin (k + 1) → F))
    (hHw_unexp : ∀ xbar ∈ Hw,
      let res : (ι → F) →ₗ[F] ({i : ι // i ∉ E0} → F) := LinearMap.funLeft F F Subtype.val
      let C' := punctureLinear C (Subtype.val : {i : ι // i ∉ E0} → ι)
      ∃ c' ∈ C',
        hammingDist (affineEval (res u₀) (fun j => res (u j.castSucc)) xbar) c' ≤ e - E0.card ∧
        ∀ v₀' v', IsAffineCorrAgree C' (e - E0.card) (res u₀) (fun j => res (u j.castSucc))
          v₀' v' → c' ≠ affineEval v₀' v' xbar)
    (ih : ∀ {ι' : Type u_ι} [Fintype ι'] {C' : Submodule F (ι' → F)} {d' e' : ℕ},
      0 < Fintype.card ι' → 0 < d' → d' ≤ Fintype.card ι' → e' ≤ Fintype.card ι' →
      (d' : ℕ∞) ≤ minDist (C' : Set (ι' → F)) →
      0 < (1 - (e' : ℝ) / Fintype.card ι') ^ 3 - (1 - (d' : ℝ) / Fintype.card ι') →
      ∀ (u₀' : ι' → F) (u' : Fin (k + 1) → ι' → F) (S' : Finset (Fin (k + 1) → F)),
        (∀ x ∈ S', ∃ c' ∈ C', hammingDist (affineEval u₀' u' x) c' ≤ e' ∧
          ∀ v₀' v', IsAffineCorrAgree C' e' u₀' u' v₀' v' → c' ≠ affineEval v₀' v' x) →
        (S'.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
          (∑ t ∈ Finset.range (k + 1),
            ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι') d' e')) : ℕ) : ℝ) ^ t) *
            (curveMcaBound (Fintype.card ι') d' 1 1 (Fintype.card ι' - e') + 1) /
            (Fintype.card F : ℝ)) :
    (Hw.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
      (∑ t ∈ Finset.range (k + 1),
        ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) : ℕ) : ℝ) ^ t) *
        (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card F
  set M_line := curveMcaBound n d 1 1 (n - e)
  set L_nat : ℕ := max 1 (Nat.floor (johnsonListBound n d e))
  set G_sum : ℝ := ∑ t ∈ Finset.range (k + 1), (L_nat : ℝ) ^ t
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he hη
  have hGsum_nn : 0 ≤ G_sum := Finset.sum_nonneg (fun _ _ => by positivity)
  have hed : e < d := lt_of_cubic_gap hn he hη
  let res : (ι → F) →ₗ[F] ({i : ι // i ∉ E0} → F) := LinearMap.funLeft F F Subtype.val
  let C' := punctureLinear C (Subtype.val : {i : ι // i ∉ E0} → ι)
  by_cases hE0_eq : E0.card = e
  · have hcard_le : Hw.card ≤ q ^ k := affineSubspace_mca_dist_zero (res u₀)
      (fun j => res (u j.castSucc)) Hw (by simpa only [hE0_eq, Nat.sub_self] using hHw_unexp)
    have hGsum_ge1 : (1 : ℝ) ≤ G_sum := by
      rw [show (1 : ℝ) = (L_nat : ℝ) ^ 0 from (pow_zero _).symm]
      exact Finset.single_le_sum (f := fun t => (L_nat : ℝ) ^ t)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos k))
    calc (Hw.card : ℝ) / (q : ℝ) ^ (k + 1)
        ≤ (q : ℝ) ^ k / (q : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (pow_pos hq_pos _).le
      _ = 1 / (q : ℝ) := by
          rw [pow_succ]
          field_simp [hq_pos.ne', (pow_pos hq_pos k).ne']
      _ ≤ G_sum * (M_line + 1) / (q : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hq_pos.le
  · have hn'_eq : Fintype.card {i : ι // i ∉ E0} = n - E0.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    obtain ⟨hn'_pos, hd'_pos, hdn', hen', hη_mono, hM_mono, hJ_mono⟩ :=
      puncturing_params_mono hn hd hdn he hE0_le (by omega) hη
    have hIH := ih (ι' := {i : ι // i ∉ E0}) (C' := C') (d' := d - E0.card) (e' := e - E0.card)
      (hn'_eq.symm ▸ hn'_pos) hd'_pos (hn'_eq.symm ▸ hdn') (hn'_eq.symm ▸ hen')
      (minDist_punctureLinear_sub E0 hmin) (hn'_eq.symm ▸ lt_of_lt_of_le hη hη_mono)
      (res u₀) (fun j => res (u j.castSucc)) Hw hHw_unexp
    rw [hn'_eq] at hIH
    have hsum_le : (∑ t ∈ Finset.range (k + 1),
        ((max 1 (Nat.floor
          (johnsonListBound (n - E0.card) (d - E0.card) (e - E0.card))) : ℕ) : ℝ) ^ t) ≤
        G_sum := Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (max_le_max_left 1 (Nat.floor_mono hJ_mono))) t)
    have hM'_nn : 0 ≤
        curveMcaBound (n - E0.card) (d - E0.card) 1 1 (n - E0.card - (e - E0.card)) + 1 := by
      linarith [curveMcaBound_line_nonneg hn'_pos hen' (lt_of_lt_of_le hη hη_mono)]
    exact hIH.trans (div_le_div_of_nonneg_right
      (mul_le_mul hsum_le (by linarith) hM'_nn hGsum_nn) hq_pos.le)

/-- **Theorem 6 (List-Decoding-Regime Affine-Subspace MCA Past `δ/2` via Puncturing Invariance).**
Over any finite field `F`, for every linear code `C` with `d ≤ minDist C`, every dimension `m ≥ 1`,
and every `e ≤ n` across the full regime `(1 - e/n)^3 > 1 - d/n` (including `e ≥ d/2` whenever
`d/n > 3 - √5`), the fraction of `x ∈ F^m` admitting an unexplained close codeword satisfies
`|S| / |F|^m ≤ (∑_{t < m} L^t) * (curveMcaBound n d 1 1 (n - e) + 1) / |F|`, where
`L = max 1 ⌊johnsonListBound n d e⌋₊`. -/
theorem affineSubspace_mca_listDecoding
    {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e m : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hm : 1 ≤ m) (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u₀ : ι → F) (u : Fin m → ι → F)
    (S : Finset (Fin m → F))
    (hS : ∀ x ∈ S, ∃ c ∈ C, hammingDist (affineEval u₀ u x) c ≤ e ∧
      ∀ v₀ v, IsAffineCorrAgree C e u₀ u v₀ v → c ≠ affineEval v₀ v x) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ m ≤
      (∑ t ∈ Finset.range m,
        ((max 1 (Nat.floor (johnsonListBound (Fintype.card ι) d e)) : ℕ) : ℝ) ^ t) *
        (curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) + 1) /
        (Fintype.card F : ℝ) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k generalizing ι C d e with
  | zero =>
    simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
      using affineSubspace_mca_dim_one hn hd hdn he hmin hη u₀ u S hS
  | succ k ih =>
    set n := Fintype.card ι
    set q := Fintype.card F
    set M_line := curveMcaBound n d 1 1 (n - e)
    set L_nat : ℕ := max 1 (Nat.floor (johnsonListBound n d e))
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have hM_nonneg : 0 ≤ M_line := curveMcaBound_line_nonneg hn he hη
    set G_sum : ℝ := ∑ t ∈ Finset.range (k + 1), (L_nat : ℝ) ^ t
    have hG_sum_rec : (∑ t ∈ Finset.range (k + 2), (L_nat : ℝ) ^ t) = 1 + (L_nat : ℝ) * G_sum := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      simp only [G_sum, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl (fun _ _ => by rw [pow_succ']))
    rw [hG_sum_rec]
    choose c_wit hc_mem hc_dist hc_unexp using hS
    let Heavy : Finset (Fin (k + 1) → F) :=
      Finset.univ.filter (fun xbar => M_line <
        ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))
    have hmarkov : (S.card : ℝ) / (q : ℝ) ^ (k + 2) ≤
        M_line / q + (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1) := heavy_slice_markov_bound S hM_nonneg
    choose v_bar w_bar α_wit hαS hv_bar_mem hw_bar_mem hbar_dis hc_eq using
      fun xbar (hxbar : xbar ∈ Heavy) => heavy_slice_correl_line hn hd hdn he hmin hη u₀ u S
        c_wit hc_mem hc_dist xbar (Finset.mem_filter.mp hxbar).2
    have hE_le : ∀ xbar (hx : xbar ∈ Heavy),
        (Finset.univ.filter (fun i => u (Fin.last (k + 1)) i ≠ w_bar xbar hx i)).card ≤ e :=
      fun xbar hx => (Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hi).2⟩)).trans
        (hbar_dis xbar hx)
    let W_list : Finset (ι → F) := Heavy.attach.image (fun p => w_bar p.val p.property)
    have hW_card_le : W_list.card ≤ L_nat :=
      card_slope_list_le_johnson hn hd hdn he hmin hη (u (Fin.last (k + 1))) W_list (fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨⟨xbar, hxbar⟩, _, rfl⟩
        exact ⟨hw_bar_mem xbar hxbar, hE_le xbar hxbar⟩)
    have hfiber_bound : ∀ wstar ∈ W_list,
        ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ) /
          (q : ℝ) ^ (k + 1) ≤ G_sum * (M_line + 1) / (q : ℝ) := by
      intro wstar hwstar
      rcases Finset.mem_image.mp hwstar with ⟨⟨x₀, hx₀⟩, _, rfl⟩
      set w0 := w_bar x₀ hx₀
      let E0 : Finset ι := Finset.univ.filter (fun i => u (Fin.last (k + 1)) i ≠ w0 i)
      have hE0_le : E0.card ≤ e := hE_le x₀ hx₀
      have hed : e < d := lt_of_cubic_gap hn he hη
      refine puncture_fiber_bound hn hd hdn he hmin hη u₀ u E0 hE0_le _ (fun xbar hxbar => ?_)
        (fun hn' hd' hdn' hen' hmin' hη' u₀' u' S' hS' =>
          ih hn' hd' hdn' hen' hmin' hη' u₀' u' S' hS')
      have hxH : xbar ∈ Heavy := (Finset.mem_filter.mp hxbar).1
      rcases (Finset.mem_filter.mp hxbar).2 with ⟨_, hw_eq⟩
      exact puncture_unexplained_lift hmin u₀ u w0 (v_bar xbar hxH) (hw_bar_mem x₀ hx₀)
        (hv_bar_mem xbar hxH) xbar (α_wit xbar hxH) hE0_le (lt_of_le_of_lt hE0_le hed)
        (hw_eq ▸ hbar_dis xbar hxH)
        (fun v₀ v hv => by
          rw [← hw_eq, ← hc_eq xbar hxH]
          exact hc_unexp _ (hαS xbar hxH) v₀ v hv)
    have hHeavy_le : (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1) ≤
        (L_nat : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) := by
      have hnat : Heavy.card ≤ ∑ wstar ∈ W_list,
          (Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card :=
        Finset.card_le_sum_card (fun xbar hxbar =>
          ⟨w_bar xbar hxbar, Finset.mem_image.mpr ⟨⟨xbar, hxbar⟩, Finset.mem_attach _ _, rfl⟩,
            Finset.mem_filter.mpr ⟨hxbar, hxbar, rfl⟩⟩)
      calc (Heavy.card : ℝ) / (q : ℝ) ^ (k + 1)
          ≤ (∑ wstar ∈ W_list,
              ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ)) /
              (q : ℝ) ^ (k + 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hnat) (pow_pos hq_pos _).le
        _ = ∑ wstar ∈ W_list,
              ((Heavy.filter (fun xbar => ∃ h : xbar ∈ Heavy, w_bar xbar h = wstar)).card : ℝ) /
                (q : ℝ) ^ (k + 1) := Finset.sum_div _ _ _
        _ ≤ ∑ _wstar ∈ W_list, (G_sum * (M_line + 1) / (q : ℝ)) := Finset.sum_le_sum hfiber_bound
        _ = (W_list.card : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L_nat : ℝ) * (G_sum * (M_line + 1) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW_card_le)
              (div_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
                (by linarith)) hq_pos.le)
    have hdiff : (1 + (L_nat : ℝ) * G_sum) * (M_line + 1) / q -
        (M_line / q + (L_nat : ℝ) * (G_sum * (M_line + 1) / q)) = 1 / q := by ring
    linarith [div_nonneg zero_le_one hq_pos.le]

end Cslib.Code.LinearCodeIOPP
