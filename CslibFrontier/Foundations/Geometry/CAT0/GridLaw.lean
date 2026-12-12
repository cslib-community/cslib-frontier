/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral
public import CslibFrontier.Foundations.Geometry.CAT0.Tables
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Data.Finset.Piecewise

/-!
# Random grids and averaging of slices

We use the finite averaging step of [OpenAI2026HamiltonianPermanent, Section 6.1]. A *random
grid* (`Cslib.CAT0.GridLaw`) is a finite probability family of placements `g ω : (ι → A) → Y ω` of
the words over an alphabet `A` in members of a class, each depending only on the letters at a set
`act ω` of *active* coordinates whose size may vary with the sample.
The *pair variance* of a block `S` of coordinates
is `PV_S(g) = 𝔼_x 𝔼_y d(g x, g (x with S replaced by y))²` (`Cslib.CAT0.GridLaw.pv`),
and
`V_k = 𝔼_ω avg_{S ⊆ act ω, |S| = k} PV_S(g ω)` (`Cslib.CAT0.GridLaw.V`): this is the paper's
expected uniform pair variance of the `k`-grid across all block positions.

*Averaging slices* (`Cslib.CAT0.GridLaw.avgStep`): choose a block `J` of `j` active coordinates and
two independent uniform settings `u, v` of it, and replace `g` by the pointwise midpoints of the two
slices at `u` and `v`. By Equation (6.1) every `V_k` decreases by at least a quarter of the expected
defect of the squares spanned by a change in `J` and a change in a `k`-block disjoint from it
(`Cslib.CAT0.GridLaw.V_avgStep_le`): `V_k(avg L) ≤ V_k(L) - Def_{j,k}(L) / 4`.

## Main definitions

* `Cslib.CAT0.GridLaw`, `Cslib.CAT0.GridLaw.pv`, `Cslib.CAT0.GridLaw.V`,
  `Cslib.CAT0.GridLaw.defect`, `Cslib.CAT0.GridLaw.avgStep`.

## Main results

* `Cslib.CAT0.GridLaw.expect_expect_piecewise`: uniform slices of a uniform word are uniform.
* `Cslib.CAT0.GridLaw.V_avgStep_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 6.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0

universe u v

/-- A *random grid* of words over `A` with coordinates `ι` in members of the class `M`. -/
structure GridLaw (M : HadamardClass) (ι : Type u) (A : Type v) [Fintype ι] where
  /-- The sample space. -/
  Ω : Type (max u v)
  [fΩ : Fintype Ω]
  /-- The probabilities. -/
  p : Ω → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  p_sum : ∑ ω, p ω = 1
  /-- The spaces. -/
  Y : Ω → Type
  [met : ∀ ω, MetricSpace (Y ω)]
  mem : ∀ ω, M.Mem (Y ω)
  /-- The placements. -/
  g : ∀ ω, (ι → A) → Y ω
  /-- The active coordinates. -/
  act : Ω → Finset ι
  /-- The placements only depend on the active coordinates. -/
  dummy : ∀ ω (x x' : ι → A), (∀ i ∈ act ω, x i = x' i) → g ω x = g ω x'

attribute [instance] GridLaw.fΩ GridLaw.met

namespace GridLaw

variable {M : HadamardClass} {ι : Type u} {A : Type v} [Fintype ι] [DecidableEq ι] [Fintype A]

instance (L : GridLaw M ι A) (ω : L.Ω) : CompleteCAT0Space (L.Y ω) := M.cat0 _ (L.mem ω)

/-- The expectation over the random grid. -/
@[expose] noncomputable def E (L : GridLaw M ι A) (F : L.Ω → ℝ) : ℝ := ∑ ω, L.p ω * F ω

/-- The pair variance of the block `S`: `𝔼_x 𝔼_y d(g x, g (S.piecewise y x))²`. -/
@[expose] noncomputable def pv {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (S : Finset ι) : ℝ :=
  𝔼 x, 𝔼 y, dist (g x) (g (S.piecewise y x)) ^ 2

/-- The expected pair variance of `k`-blocks of active coordinates. -/
@[expose] noncomputable def V (L : GridLaw M ι A) (k : ℕ) : ℝ :=
  L.E fun ω => 𝔼 S ∈ (L.act ω).powersetCard k, pv (L.g ω) S

/-- The defect of the square spanned by the change `u → v` in `J` and `x → S.piecewise y x`. -/
@[expose] noncomputable def sqDefect {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y)
    (J S : Finset ι) (u v x y : ι → A) : ℝ :=
  quadDefect (g (J.piecewise u x)) (g (J.piecewise u (S.piecewise y x)))
    (g (J.piecewise v (S.piecewise y x))) (g (J.piecewise v x))

/-- The expected defect of the squares spanned by a change in a `j`-block and a change in a
disjoint `k`-block of active coordinates. -/
@[expose] noncomputable def defect (L : GridLaw M ι A) (j k : ℕ) : ℝ :=
  L.E fun ω => 𝔼 J ∈ (L.act ω).powersetCard j, 𝔼 S ∈ (L.act ω \ J).powersetCard k,
    𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y

/-! ### Uniform slices -/

omit [Fintype ι] in
/-- Replacing a block by a uniform setting of a uniform word gives a uniform word. -/
theorem expect_expect_piecewise [Fintype ι] [Nonempty A] (J : Finset ι) (F : (ι → A) → ℝ) :
    𝔼 u, 𝔼 x, F (J.piecewise u x) = 𝔼 z, F z := by
  rw [← Finset.expect_product' (f := fun u x => F (J.piecewise u x))]
  let Φ : Equiv.Perm ((ι → A) × (ι → A)) :=
    Function.Involutive.toPerm (fun p => (J.piecewise p.1 p.2, J.piecewise p.2 p.1)) fun p => by
      ext i <;> by_cases h : i ∈ J <;> simp [Finset.piecewise_eq_of_mem, h,
        Finset.piecewise_eq_of_notMem]
  exact (Fintype.expect_equiv Φ _ (fun p => F p.1) (fun _ => rfl)).trans
    (Fintype.expect_comp_fst F)

omit [Fintype ι] [Fintype A] in
theorem piecewise_comm {J S : Finset ι} (hd : Disjoint J S) (u y x : ι → A) :
    J.piecewise u (S.piecewise y x) = S.piecewise y (J.piecewise u x) := by
  ext i
  by_cases hJ : i ∈ J
  · have hS : i ∉ S := Finset.disjoint_left.1 hd hJ
    simp [Finset.piecewise_eq_of_mem, hJ, Finset.piecewise_eq_of_notMem, hS]
  · by_cases hS : i ∈ S <;> simp [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, hJ, hS]

/-- The pair variance of a uniform slice is the pair variance. -/
theorem expect_pv_slice [Nonempty A] {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) {J S : Finset ι}
    (hd : Disjoint J S) :
    𝔼 u, pv (fun x => g (J.piecewise u x)) S = pv g S := by
  have key := expect_expect_piecewise J fun z => 𝔼 y, dist (g z) (g (S.piecewise y z)) ^ 2
  have e : ∀ u, pv (fun x => g (J.piecewise u x)) S =
      𝔼 x, 𝔼 y, dist (g (J.piecewise u x)) (g (S.piecewise y (J.piecewise u x))) ^ 2 := by
    intro u
    unfold pv
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
    simp only
    rw [piecewise_comm hd]
  simp only [e]
  exact key

/-! ### Averaging slices -/

/-- A sample, a block and two settings of it. -/
abbrev StepΩ (L : GridLaw M ι A) : Type (max u v) := L.Ω × Finset ι × (ι → A) × (ι → A)

/-- **Averaging slices**: the midpoints of the slices at two independent uniform settings of a
uniform block of `j` active coordinates. -/
@[expose] noncomputable def avgStep [Nonempty A] (L : GridLaw M ι A) (j : ℕ)
    (hj : ∀ ω, j ≤ (L.act ω).card) : GridLaw M ι A where
  Ω := StepΩ L
  p := fun ⟨ω, J, _⟩ => if J ∈ (L.act ω).powersetCard j then
    L.p ω / (((L.act ω).powersetCard j).card * Fintype.card (ι → A) ^ 2) else 0
  p_nonneg := fun ⟨ω, J, _⟩ => by
    dsimp only
    split_ifs
    · exact div_nonneg (L.p_nonneg _) (by positivity)
    · exact le_rfl
  p_sum := by
    rw [Fintype.sum_prod_type, ← L.p_sum]
    refine sum_congr rfl fun ω _ => ?_
    have hJ : (0 : ℝ) < ((L.act ω).powersetCard j).card := by
      exact_mod_cast Finset.card_pos.2 (Finset.powersetCard_nonempty.2 (hj ω))
    have hA : (0 : ℝ) < Fintype.card (ι → A) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.sum_prod_type]
    change (∑ J : Finset ι, ∑ _ : (ι → A) × (ι → A), if J ∈ (L.act ω).powersetCard j then
      L.p ω / (((L.act ω).powersetCard j).card * Fintype.card (ι → A) ^ 2) else 0) = _
    simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, sum_const,
      nsmul_eq_mul]
    push_cast
    field_simp
  Y := fun q => L.Y q.1
  mem := fun q => L.mem q.1
  g := fun ⟨ω, J, u, v⟩ x => mid (L.g ω (J.piecewise u x)) (L.g ω (J.piecewise v x))
  act := fun ⟨ω, J, _⟩ => L.act ω \ J
  dummy := fun ⟨ω, J, u, v⟩ x x' h => by
    have e : ∀ w : ι → A, ∀ i ∈ L.act ω,
        (J.piecewise w x) i = (J.piecewise w x') i := fun w i hi => by
      by_cases hJ : i ∈ J
      · simp [Finset.piecewise_eq_of_mem, hJ]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hJ]
        exact h i (Finset.mem_sdiff.2 ⟨hi, hJ⟩)
    change mid _ _ = mid _ _
    rw [L.dummy _ _ _ (e u), L.dummy _ _ _ (e v)]

/-! ### Double counting of disjoint blocks -/

omit [Fintype ι] [Fintype A] in
private theorem choose_mul_choose_comm (n j k : ℕ) :
    n.choose j * (n - j).choose k = n.choose k * (n - k).choose j := by
  have h1 := Nat.choose_mul (n := n) (k := j + k) (s := j) (by omega)
  have h2 := Nat.choose_mul (n := n) (k := j + k) (s := k) (by omega)
  rw [show j + k - j = k by omega] at h1
  rw [show j + k - k = j by omega, ← Nat.choose_symm_add] at h2
  exact h1.symm.trans h2

omit [Fintype ι] [Fintype A] in
/-- **Double counting**: a uniform `k`-block disjoint from a uniform `j`-block of `T` is a uniform
`k`-block of `T`. -/
theorem expect_powersetCard_sdiff (T : Finset ι) {j k : ℕ} (hjk : j + k ≤ T.card)
    (f : Finset ι → ℝ) :
    𝔼 J ∈ T.powersetCard j, 𝔼 S ∈ (T \ J).powersetCard k, f S = 𝔼 S ∈ T.powersetCard k, f S := by
  have hcard : ∀ J ∈ T.powersetCard j, ((T \ J).powersetCard k).card = (T.card - j).choose k :=
    fun J hJ => by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hJ).1,
        (Finset.mem_powersetCard.1 hJ).2]
  have hswap : ∑ J ∈ T.powersetCard j, ∑ S ∈ (T \ J).powersetCard k, f S =
      ∑ S ∈ T.powersetCard k, ∑ J ∈ (T \ S).powersetCard j, f S := by
    refine Finset.sum_comm' fun J S => ?_
    simp only [Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨⟨hJ, hj⟩, ⟨hS, hd⟩, hk⟩
      exact ⟨⟨⟨hJ, hd.symm⟩, hj⟩, hS, hk⟩
    · rintro ⟨⟨⟨hJ, hd⟩, hj⟩, hS, hk⟩
      exact ⟨⟨hJ, hj⟩, ⟨hS, hd.symm⟩, hk⟩
  have hcard' : ∀ S ∈ T.powersetCard k, ((T \ S).powersetCard j).card = (T.card - k).choose j :=
    fun S hS => by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hS).1,
        (Finset.mem_powersetCard.1 hS).2]
  have hL : 𝔼 J ∈ T.powersetCard j, 𝔼 S ∈ (T \ J).powersetCard k, f S =
      (∑ J ∈ T.powersetCard j, ∑ S ∈ (T \ J).powersetCard k, f S) /
        ((T.card.choose j : ℝ) * (T.card - j).choose k) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl fun J hJ => by
      rw [Finset.expect_eq_sum_div_card, hcard J hJ]]
    rw [← Finset.sum_div, div_div, mul_comm]
  rw [hL, hswap, Finset.expect_eq_sum_div_card, Finset.card_powersetCard]
  have h2 : ∑ S ∈ T.powersetCard k, ∑ J ∈ (T \ S).powersetCard j, f S =
      (T.card - k).choose j * ∑ S ∈ T.powersetCard k, f S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by
      rw [Finset.sum_const, hcard' S hS, nsmul_eq_mul]
  rw [h2]
  have hc := choose_mul_choose_comm T.card j k
  have hpos1 : (0 : ℝ) < (T.card - j).choose k := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < T.card.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos3 : (0 : ℝ) < T.card.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos4 : (0 : ℝ) < (T.card - k).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have hc' : (T.card.choose j : ℝ) * (T.card - j).choose k =
      T.card.choose k * (T.card - k).choose j := by
    exact_mod_cast hc
  rw [hc']
  field_simp

/-! ### Averaging decreases the pair variances -/

omit [Fintype ι] in
/-- Averaging the pointwise midpoint inequality (6.1) bounds the pair variance. -/
private theorem pv_mid_le [Fintype ι] {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
    (g : (ι → A) → Y) (J S : Finset ι) (u v : ι → A) :
    pv (fun x => mid (g (J.piecewise u x)) (g (J.piecewise v x))) S ≤
      (pv (fun x => g (J.piecewise u x)) S + pv (fun x => g (J.piecewise v x)) S) / 2 -
        (𝔼 x, 𝔼 y, sqDefect g J S u v x y) / 4 := by
  unfold pv sqDefect
  calc 𝔼 x, 𝔼 y, dist (mid (g (J.piecewise u x)) (g (J.piecewise v x)))
        (mid (g (J.piecewise u (S.piecewise y x))) (g (J.piecewise v (S.piecewise y x)))) ^ 2
      ≤ 𝔼 x, 𝔼 y, ((dist (g (J.piecewise u x)) (g (J.piecewise u (S.piecewise y x))) ^ 2 +
          dist (g (J.piecewise v x)) (g (J.piecewise v (S.piecewise y x))) ^ 2) / 2 -
          quadDefect (g (J.piecewise u x)) (g (J.piecewise u (S.piecewise y x)))
            (g (J.piecewise v (S.piecewise y x))) (g (J.piecewise v x)) / 4) :=
        Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ =>
          dist_mid_mid_sq_le_quadDefect _ _ _ _
    _ = _ := by
        simp only [Finset.expect_sub_distrib, ← Finset.expect_div, Finset.expect_add_distrib]

/-- Expectations over the averaged grid. -/
theorem E_avgStep [Nonempty A] (L : GridLaw M ι A) (j : ℕ) (hj : ∀ ω, j ≤ (L.act ω).card)
    (F : (L.avgStep j hj).Ω → ℝ) :
    (L.avgStep j hj).E F =
      L.E fun ω => 𝔼 J ∈ (L.act ω).powersetCard j, 𝔼 u, 𝔼 v, F (ω, J, u, v) := by
  unfold E
  change ∑ q : StepΩ L, (if q.2.1 ∈ (L.act q.1).powersetCard j then
    L.p q.1 / (((L.act q.1).powersetCard j).card * Fintype.card (ι → A) ^ 2) else 0) * F q = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  beta_reduce
  have hJ : (0 : ℝ) < ((L.act ω).powersetCard j).card := by
    exact_mod_cast Finset.card_pos.2 (Finset.powersetCard_nonempty.2 (hj ω))
  have hA : (0 : ℝ) < Fintype.card (ι → A) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun J _ => (show ∑ uv : (ι → A) × (ι → A),
      (if J ∈ (L.act ω).powersetCard j then
        L.p ω / (((L.act ω).powersetCard j).card * Fintype.card (ι → A) ^ 2) else 0) *
          F (ω, J, uv) = if J ∈ (L.act ω).powersetCard j then ∑ uv : (ι → A) × (ι → A),
        L.p ω / (((L.act ω).powersetCard j).card * Fintype.card (ι → A) ^ 2) * F (ω, J, uv)
          else 0 by split_ifs <;> simp)]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  set PC := (L.act ω).powersetCard j
  set c := L.p ω / ((PC.card : ℝ) * Fintype.card (ι → A) ^ 2)
  have e1 : ∑ J ∈ PC, ∑ uv : (ι → A) × (ι → A), c * F (ω, J, uv) =
      c * ∑ J ∈ PC, ∑ u, ∑ v, F (ω, J, u, v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  have e2 : 𝔼 J ∈ PC, 𝔼 u, 𝔼 v, F (ω, J, u, v) =
      (∑ J ∈ PC, ∑ u, ∑ v, F (ω, J, u, v)) / (PC.card * Fintype.card (ι → A) ^ 2) := by
    simp only [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.card_univ]
    field_simp
  rw [e1, e2]
  simp only [c]
  field_simp

/-- **Averaging decreases the pair variances** [OpenAI2026HamiltonianPermanent, Section 6.1,
consequence of Equation (6.1)] gives `V_k(avg L) ≤ V_k(L) - Def_{j,k}(L) / 4`. -/
theorem V_avgStep_le [Nonempty A] (L : GridLaw M ι A) (j k : ℕ)
    (hjk : ∀ ω, j + k ≤ (L.act ω).card) :
    (L.avgStep j (fun ω => (Nat.le_add_right j k).trans (hjk ω))).V k ≤
      L.V k - L.defect j k / 4 := by
  unfold V defect
  rw [E_avgStep L j _]
  unfold E
  beta_reduce
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_div_assoc, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (L.p_nonneg ω)
  change 𝔼 J ∈ (L.act ω).powersetCard j, 𝔼 u, 𝔼 v, 𝔼 S ∈ (L.act ω \ J).powersetCard k,
    pv (fun x => mid (L.g ω (J.piecewise u x)) (L.g ω (J.piecewise v x))) S ≤ _
  -- one sample `ω`
  rw [← expect_powersetCard_sdiff (L.act ω) (hjk ω) (fun S => pv (L.g ω) S), Finset.expect_div,
    ← Finset.expect_sub_distrib]
  refine Finset.expect_le_expect fun J _ => ?_
  set Ss := (L.act ω \ J).powersetCard k
  have hpt : ∀ S ∈ Ss, 𝔼 u, 𝔼 v,
      pv (fun x => mid (L.g ω (J.piecewise u x)) (L.g ω (J.piecewise v x))) S ≤
        pv (L.g ω) S - (𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) / 4 := by
    intro S hS
    have hd : Disjoint J S := by
      have := (Finset.mem_powersetCard.1 hS).1
      exact Finset.disjoint_of_subset_right this Finset.disjoint_sdiff
    calc 𝔼 u, 𝔼 v, pv (fun x => mid (L.g ω (J.piecewise u x)) (L.g ω (J.piecewise v x))) S
        ≤ 𝔼 u, 𝔼 v, ((pv (fun x => L.g ω (J.piecewise u x)) S +
            pv (fun x => L.g ω (J.piecewise v x)) S) / 2 -
              (𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) / 4) :=
          Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
            pv_mid_le (L.g ω) J S u v
      _ = pv (L.g ω) S - (𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) / 4 := by
          have h1 : 𝔼 u : ι → A, 𝔼 v : ι → A, pv (fun x => L.g ω (J.piecewise u x)) S =
              pv (L.g ω) S := by
            rw [Finset.expect_congr rfl fun u _ => Finset.expect_const univ_nonempty _]
            exact expect_pv_slice _ hd
          have h2 : 𝔼 u : ι → A, 𝔼 v : ι → A, pv (fun x => L.g ω (J.piecewise v x)) S =
              pv (L.g ω) S := by
            rw [Finset.expect_const univ_nonempty]
            exact expect_pv_slice _ hd
          have h3 : 𝔼 u : ι → A, 𝔼 v : ι → A, ((pv (fun x => L.g ω (J.piecewise u x)) S +
              pv (fun x => L.g ω (J.piecewise v x)) S) / 2 -
                (𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) / 4) =
              (𝔼 u : ι → A, 𝔼 v : ι → A, pv (fun x => L.g ω (J.piecewise u x)) S +
                𝔼 u : ι → A, 𝔼 v : ι → A, pv (fun x => L.g ω (J.piecewise v x)) S) / 2 -
                (𝔼 u, 𝔼 v, 𝔼 x, 𝔼 y, sqDefect (L.g ω) J S u v x y) / 4 := by
            simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.expect_div]
          rw [h3, h1, h2]
          ring
  have hcomm : ∀ (P : (ι → A) → (ι → A) → Finset ι → ℝ),
      𝔼 u, 𝔼 v, 𝔼 S ∈ Ss, P u v S = 𝔼 S ∈ Ss, 𝔼 u, 𝔼 v, P u v S := fun P => by
    rw [Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _, Finset.expect_comm]
  rw [hcomm, Finset.expect_div, ← Finset.expect_sub_distrib]
  exact Finset.expect_le_expect hpt

end GridLaw

end Cslib.CAT0
