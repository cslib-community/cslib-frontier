/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawProfile

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Selecting a bounded, nearly flat grid

If a function of a word depends on only `m` coordinates, its maximum is at most
`|A| ^ m` times its mean when the function is nonnegative. Apply this bound to the
four words defining a square and the two words defining a distance. Averaging the
resulting bounds controls how often either flatness or the diameter bound fails.

## Main results

* `exists_good_grid` finds a positive-probability grid and a single background word
  with many profiles in a prescribed set. The grid satisfies `IsFlat` and the diameter bound.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.2.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

/-! ### Functions of few coordinates -/

/-- **A function of few coordinates is at most `|A|^|W|` times its mean.** -/
private theorem le_card_pow_mul_expect (W : Finset ι) (G : (ι → A) → ℝ) (hG0 : ∀ x, 0 ≤ G x)
    (hW : ∀ x x', (∀ i ∈ W, x i = x' i) → G x = G x') (x₀ : ι → A) :
    G x₀ ≤ (Fintype.card A : ℝ) ^ W.card * 𝔼 x, G x := by
  set e := Equiv.piEquivPiSubtypeProd (· ∈ W) (fun _ : ι => A)
  have h1 : 𝔼 x, G x = 𝔼 q, G (e.symm q) :=
    Fintype.expect_equiv e G (fun q => G (e.symm q)) fun x => by simp
  rw [h1, show (univ : Finset (((i : {i // i ∈ W}) → A) × ((i : {i // i ∉ W}) → A))) =
    univ ×ˢ univ from rfl, Finset.expect_product]
  set b₀ := (e x₀).2
  set H : ({i // i ∈ W} → A) → ℝ := fun a => G (e.symm (a, b₀))
  have h2 : ∀ a, 𝔼 b, G (e.symm (a, b)) = H a := fun a => by
    rw [Finset.expect_congr rfl fun b _ => hW (e.symm (a, b)) (e.symm (a, b₀)) fun i hi => by
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]]
    exact Finset.expect_const Finset.univ_nonempty _
  rw [Finset.expect_congr rfl fun a _ => h2 a]
  have hx₀ : G x₀ = H (e x₀).1 := by
    simp only [H, b₀, Prod.mk.eta, Equiv.symm_apply_apply]
  have hsum : H (e x₀).1 ≤ ∑ a, H a :=
    Finset.single_le_sum (f := H) (fun a _ => hG0 _) (Finset.mem_univ _)
  rw [← Finset.card_smul_expect, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hsum
  exact hx₀.trans_le hsum

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem piecewise_agree {T J : Finset ι} {u u' x x' : ι → A} (hu : ∀ i ∈ T, u i = u' i)
    (hx : ∀ i ∈ T, x i = x' i) : ∀ i ∈ T, J.piecewise u x i = J.piecewise u' x' i := by
  intro i hi
  by_cases hJ : i ∈ J
  · simp [Finset.piecewise_eq_of_mem _ _ _ hJ, hu i hi]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hJ, hx i hi]

/-! ### Flat grids -/

/-- A grid is `ε`-flat if every square spanned by two disjoint blocks of active coordinates has
defect at most `ε`. -/
@[expose] def IsFlat (L : GridLaw M ι A) (ε : ℝ) (ω : L.Ω) : Prop :=
  ∀ J S : Finset ι, J ⊆ L.act ω → S ⊆ L.act ω \ J → ∀ u v x y,
    sqDefect (L.g ω) J S u v x y ≤ ε

omit [Fintype ι] [Fintype A] [Nonempty A] in
private theorem sqDefect_nonneg (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι) (u v x y : ι → A) :
    0 ≤ sqDefect (L.g ω) J S u v x y :=
  quadDefect_nonneg _ _ _ _

/-- One square of a grid is at most `|A|^{4m}` times the mean square with the same blocks. -/
private theorem sqDefect_le (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι) (u₀ v₀ x₀ y₀ : ι → A) :
    sqDefect (L.g ω) J S u₀ v₀ x₀ y₀ ≤ (Fintype.card A : ℝ) ^ (4 * (L.act ω).card) *
      𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y := by
  set T := L.act ω
  set c := (Fintype.card A : ℝ) ^ T.card
  have hc : 0 ≤ c := by positivity
  -- the defect depends only on the active coordinates of each word
  have hdep : ∀ u u' v v' x x' y y' : ι → A, (∀ i ∈ T, u i = u' i) → (∀ i ∈ T, v i = v' i) →
      (∀ i ∈ T, x i = x' i) → (∀ i ∈ T, y i = y' i) →
      sqDefect (L.g ω) J S u v x y = sqDefect (L.g ω) J S u' v' x' y' := by
    intro u u' v v' x x' y y' hu hv hx hy
    have hSx := piecewise_agree (J := S) hy hx
    simp only [sqDefect]
    rw [L.dummy ω _ _ (piecewise_agree hu hx), L.dummy ω _ _ (piecewise_agree hu hSx),
      L.dummy ω _ _ (piecewise_agree hv hSx), L.dummy ω _ _ (piecewise_agree hv hx)]
  have hn := L.sqDefect_nonneg ω J S
  have h₁ (u v x : ι → A) :
      sqDefect (L.g ω) J S u v x y₀ ≤ c * 𝔼 y, sqDefect (L.g ω) J S u v x y :=
    le_card_pow_mul_expect T _ (hn u v x)
      (fun _ _ h => hdep _ _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) h) y₀
  have h₂ (u v : ι → A) : sqDefect (L.g ω) J S u v x₀ y₀ ≤
      c * (c * 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) := by
    refine (le_card_pow_mul_expect T (fun x => sqDefect (L.g ω) J S u v x y₀)
      (fun x => hn u v x y₀) (fun _ _ h => hdep _ _ _ _ _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) h (fun _ _ => rfl)) x₀).trans ?_
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ => h₁ u v x
  have h₃ (u : ι → A) : sqDefect (L.g ω) J S u v₀ x₀ y₀ ≤
      c * (c * (c * 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y)) := by
    refine (le_card_pow_mul_expect T (fun v => sqDefect (L.g ω) J S u v x₀ y₀)
      (fun v => hn u v x₀ y₀) (fun _ _ h => hdep _ _ _ _ _ _ _ _ (fun _ _ => rfl)
        h (fun _ _ => rfl) (fun _ _ => rfl)) v₀).trans ?_
    apply mul_le_mul_of_nonneg_left _ hc
    simp only [Finset.mul_expect]
    refine Finset.expect_le_expect fun v _ => ?_
    simpa only [Finset.mul_expect] using h₂ u v
  rw [Nat.mul_comm 4, pow_mul]
  simp only [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_one, mul_assoc]
  refine (le_card_pow_mul_expect T (fun u => sqDefect (L.g ω) J S u v₀ x₀ y₀)
    (fun u => hn u v₀ x₀ y₀) (fun _ _ h => hdep _ _ _ _ _ _ _ _ h
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)) u₀).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun u _ => ?_
  simpa only [Finset.mul_expect] using h₃ u

/-! ### Markov bounds -/

omit [Nonempty A] in
private theorem mean_sqDefect_nonneg (L : GridLaw M ι A) (ω : L.Ω) (J S : Finset ι) :
    0 ≤ 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
        L.sqDefect_nonneg ω _ _ _ _ _ _

/-- The sum over all block sizes of the mean squares with those block sizes. -/
private noncomputable def defSum (L : GridLaw M ι A) (m : ℕ) (ω : L.Ω) : ℝ :=
  ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), 𝔼 J ∈ (L.act ω).powersetCard j,
    𝔼 S ∈ (L.act ω \ J).powersetCard k, 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y

omit [Nonempty A] in
private theorem E_defSum (L : GridLaw M ι A) (m : ℕ) :
    L.E (L.defSum m) = ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L.defect j k := by
  simp only [E, defSum, defect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] in
private theorem le_block_mean {T S : Finset ι} {m : ℕ} (hT : T.card ≤ m) (hS : S ⊆ T)
    (f : Finset ι → ℝ) (hf : ∀ J, 0 ≤ f J) :
    f S ≤ 2 ^ m * 𝔼 J ∈ T.powersetCard S.card, f J := by
  have hmem : S ∈ T.powersetCard S.card := mem_powersetCard.2 ⟨hS, rfl⟩
  have hc : (T.powersetCard S.card).card ≤ 2 ^ m := by
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hT)
  have h := single_le_sum (f := f) (fun J _ => hf J) hmem
  rw [← card_smul_expect, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (expect_nonneg fun J _ => hf J))

/-- **Markov's inequality for flatness**: a grid with `m` active coordinates that is not `ε`-flat
has `ε < |A|^{4m} 4^m ∑_{j,k ≤ m} 𝔼 (defects)`. -/
private theorem lt_of_not_isFlat (L : GridLaw M ι A) {m : ℕ} {ω : L.Ω} (hm : (L.act ω).card = m)
    {ε : ℝ} (h : ¬ L.IsFlat ε ω) :
    ε < (Fintype.card A : ℝ) ^ (4 * m) * 4 ^ m * L.defSum m ω := by
  unfold IsFlat at h
  push Not at h
  obtain ⟨J, S, hJ, hS, u, v, x, y, hlt⟩ := h
  have hnn := L.mean_sqDefect_nonneg ω
  let Q := fun J S => 𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y
  have h1 := L.sqDefect_le ω J S u v x y
  rw [hm] at h1
  have hJm : J.card ≤ m := hm ▸ Finset.card_le_card hJ
  have hSm : S.card ≤ m := (card_le_card (hS.trans sdiff_subset)).trans hm.le
  -- the square is one term of the sum with block sizes `|J|`, `|S|`
  have h2 : Q J S ≤ 4 ^ m * 𝔼 J' ∈ (L.act ω).powersetCard J.card,
      𝔼 S' ∈ (L.act ω \ J').powersetCard S.card, Q J' S' := by
    have hcard : (L.act ω \ J).card ≤ m :=
      (card_le_card sdiff_subset).trans hm.le
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
    exact (le_block_mean hcard hS (Q J) (hnn J)).trans
      (mul_le_mul_of_nonneg_left (le_block_mean hm.le hJ
        (fun J' => 𝔼 S' ∈ (L.act ω \ J').powersetCard S.card, Q J' S')
        (fun _ => expect_nonneg fun _ _ => hnn _ _)) (by positivity))
  have h3 : 𝔼 J' ∈ (L.act ω).powersetCard J.card,
      𝔼 S' ∈ (L.act ω \ J').powersetCard S.card, Q J' S' ≤ L.defSum m ω := by
    unfold defSum
    have hj : J.card ∈ range (m + 1) := Finset.mem_range.2 (by omega)
    have hk : S.card ∈ range (m + 1) := Finset.mem_range.2 (by omega)
    have hnn' : ∀ j k, 0 ≤ 𝔼 J' ∈ (L.act ω).powersetCard j,
        𝔼 S' ∈ (L.act ω \ J').powersetCard k, Q J' S' := fun j k =>
      Finset.expect_nonneg fun J' _ => Finset.expect_nonneg fun S' _ => hnn J' S'
    calc _ ≤ ∑ k ∈ range (m + 1), 𝔼 J' ∈ (L.act ω).powersetCard J.card,
          𝔼 S' ∈ (L.act ω \ J').powersetCard k, Q J' S' :=
          Finset.single_le_sum (f := fun k => 𝔼 J' ∈ (L.act ω).powersetCard J.card,
            𝔼 S' ∈ (L.act ω \ J').powersetCard k, Q J' S') (fun k _ => hnn' _ k) hk
      _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k ∈ range (m + 1),
            𝔼 J' ∈ (L.act ω).powersetCard j, 𝔼 S' ∈ (L.act ω \ J').powersetCard k, Q J' S')
          (fun j _ => Finset.sum_nonneg fun k _ => hnn' j k) hj
  have hc : (0 : ℝ) ≤ (Fintype.card A : ℝ) ^ (4 * m) := by positivity
  calc ε < sqDefect (L.g ω) J S u v x y := hlt
    _ ≤ (Fintype.card A : ℝ) ^ (4 * m) * Q J S := h1
    _ ≤ (Fintype.card A : ℝ) ^ (4 * m) * (4 ^ m * L.defSum m ω) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hc
    _ = _ := by ring

omit [Nonempty A] in
/-- The pair variance of all active coordinates is the mean squared distance of two uniform
words. -/
private theorem pv_act (L : GridLaw M ι A) (ω : L.Ω) :
    pv (L.g ω) (L.act ω) = 𝔼 x, 𝔼 y, dist (L.g ω x) (L.g ω y) ^ 2 := by
  unfold pv
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [L.dummy ω ((L.act ω).piecewise y x) y fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi]

/-- **Markov's inequality for the diameter**: if two words of a grid with `m` active coordinates
are more than `R` apart, then `R² < |A|^{2m} PV_{act}`. -/
private theorem sq_lt_of_dist_lt (L : GridLaw M ι A) {m : ℕ} {ω : L.Ω} (hm : (L.act ω).card = m)
    {R : ℝ} (hR : 0 ≤ R) {x₀ y₀ : ι → A} (h : R < dist (L.g ω x₀) (L.g ω y₀)) :
    R ^ 2 < (Fintype.card A : ℝ) ^ (2 * m) * pv (L.g ω) (L.act ω) := by
  have hc : (0 : ℝ) ≤ (Fintype.card A : ℝ) ^ m := by positivity
  have h1 : dist (L.g ω x₀) (L.g ω y₀) ^ 2 ≤
      (Fintype.card A : ℝ) ^ m * 𝔼 x, dist (L.g ω x) (L.g ω y₀) ^ 2 := by
    have := le_card_pow_mul_expect (L.act ω) (fun x => dist (L.g ω x) (L.g ω y₀) ^ 2)
      (fun _ => sq_nonneg _) (fun x x' hx => by rw [L.dummy ω x x' hx]) x₀
    rwa [hm] at this
  have h2 : 𝔼 x, dist (L.g ω x) (L.g ω y₀) ^ 2 ≤
      (Fintype.card A : ℝ) ^ m * 𝔼 y, 𝔼 x, dist (L.g ω x) (L.g ω y) ^ 2 := by
    have := le_card_pow_mul_expect (L.act ω) (fun y => 𝔼 x, dist (L.g ω x) (L.g ω y) ^ 2)
      (fun _ => Finset.expect_nonneg fun _ _ => sq_nonneg _)
      (fun y y' hy => by rw [L.dummy ω y y' hy]) y₀
    rwa [hm] at this
  rw [pv_act, Finset.expect_comm, two_mul, pow_add, mul_assoc]
  calc R ^ 2 < dist (L.g ω x₀) (L.g ω y₀) ^ 2 := pow_lt_pow_left₀ h hR two_ne_zero
    _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left h2 hc)

omit [Nonempty A] in
/-- With `m` active coordinates on the support, `V_m` is the mean pair variance of all of them. -/
private theorem V_eq_E_pv_act (L : GridLaw M ι A) {m : ℕ}
    (hm : ∀ ω, 0 < L.p ω → (L.act ω).card = m) :
    L.V m = L.E fun ω => pv (L.g ω) (L.act ω) := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (L.p_nonneg ω).lt_or_eq with hp | hp
  · beta_reduce
    rw [← hm ω hp, Finset.powersetCard_self, Finset.expect_singleton]
  · rw [← hp, zero_mul, zero_mul]

/-- **Selecting a good grid** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2]. Let each grid of
positive mass have `m ≥ 1` active coordinates, and let `P` be the probability that the profile of a
uniform active coordinate at a uniform background lies in `K`. If the defects and `V_m` are small
enough, some grid of positive probability is `ε`-flat, has diameter at most `R`, and has at least
`m P / 2` active coordinates whose profile at a common background word `x` lies in `K`. -/
theorem exists_good_grid (L : GridLaw M ι A) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ ω, 0 < L.p ω → (L.act ω).card = m)
    (K : (A → A → ℝ) → Prop) [DecidablePred K] {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R)
    (hsmall : (Fintype.card A : ℝ) ^ (4 * m) * 4 ^ m / ε *
        (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), L.defect j k) +
      (Fintype.card A : ℝ) ^ (2 * m) / R ^ 2 * L.V m <
        L.profE (fun d => if K d then 1 else 0) / 2) :
    ∃ ω, 0 < L.p ω ∧ ∃ x, L.IsFlat ε ω ∧ (∀ x y, dist (L.g ω x) (L.g ω y) ≤ R) ∧
      (m : ℝ) * L.profE (fun d => if K d then 1 else 0) / 2 ≤
        ((L.act ω).filter fun i => K (prof (L.g ω) i x)).card := by
  set P := L.profE fun d => if K d then 1 else 0
  set c₁ := (Fintype.card A : ℝ) ^ (4 * m) * 4 ^ m
  set c₂ := (Fintype.card A : ℝ) ^ (2 * m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (L.p_nonneg ω) (Finset.expect_nonneg fun i _ =>
      Finset.expect_nonneg fun x _ => ite_nonneg zero_le_one le_rfl)
  by_contra hne
  push Not at hne
  let F ω := c₁ / ε * L.defSum m ω
  let B ω := c₂ / R ^ 2 * pv (L.g ω) (L.act ω)
  have hN (ω : L.Ω) (x : ι → A) :
      L.p ω * (𝔼 i ∈ L.act ω, if K (prof (L.g ω) i x) then (1 : ℝ) else 0) ≤
        L.p ω * (P / 2 + F ω + B ω) := by
    rcases (L.p_nonneg ω).lt_or_eq with hp | hp
    · refine mul_le_mul_of_nonneg_left ?_ hp.le
      rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, hm ω hp]
      have hmax : (((L.act ω).filter fun i => K (prof (L.g ω) i x)).card : ℝ) / m ≤ 1 := by
        rw [div_le_iff₀ hm0, one_mul, ← hm ω hp]
        exact_mod_cast Finset.card_filter_le _ _
      have hf : 0 ≤ F ω :=
        mul_nonneg (div_nonneg (by positivity) hε.le) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
            Finset.expect_nonneg fun _ _ => L.mean_sqDefect_nonneg ω _ _)
      have hb : 0 ≤ B ω := mul_nonneg (div_nonneg (by positivity) (sq_nonneg _))
        (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _)
      by_cases hflat : L.IsFlat ε ω
      · by_cases hbdd : ∀ x y, dist (L.g ω x) (L.g ω y) ≤ R
        · refine (div_le_iff₀ hm0).2 ?_
          nlinarith [hne ω hp x hflat hbdd]
        push Not at hbdd
        obtain ⟨a, b, hab⟩ := hbdd
        have : 1 < B ω := by
          unfold B
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
          exact L.sq_lt_of_dist_lt (hm ω hp) hR.le hab
        linarith
      have : 1 < F ω := by
        unfold F
        rw [div_mul_eq_mul_div, lt_div_iff₀ hε, one_mul]
        exact L.lt_of_not_isFlat (hm ω hp) hflat
      linarith
    · rw [← hp, zero_mul, zero_mul]
  have hmean : P ≤ P / 2 + c₁ / ε * L.E (L.defSum m) +
      c₂ / R ^ 2 * L.E (fun ω => pv (L.g ω) (L.act ω)) := by
    calc P ≤ ∑ ω, L.p ω * (P / 2 + F ω + B ω) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          beta_reduce
          rw [Finset.expect_comm, Finset.mul_expect]
          exact (Finset.expect_le_expect fun x _ => hN ω x).trans_eq
            (Finset.expect_const Finset.univ_nonempty _)
      _ = _ := by
        simp only [E, F, B, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, L.p_sum,
          one_mul, Finset.mul_sum, mul_left_comm (L.p _) (c₁ / ε),
          mul_left_comm (L.p _) (c₂ / R ^ 2)]
  rw [E_defSum, ← V_eq_E_pv_act L hm] at hmean
  change c₁ / ε * _ + c₂ / R ^ 2 * _ < P / 2 at hsmall
  linarith

end Cslib.CAT0.GridLaw
