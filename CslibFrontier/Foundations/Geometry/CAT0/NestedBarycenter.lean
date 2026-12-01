/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.BarycenterCoupling

/-!
# Nested barycenters

For a weighting `q` of a finite set of layouts and a function `F` of charts `θ : Fin P → ι` with
values in a complete CAT(0) space, `nest q F a b θ` averages the coordinates `a ≤ c < b` of the
chart by successive barycenters, the coordinate `b - 1` first and the coordinate `a` last
(`Cslib.CAT0.nest`), as in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.2]. The matching
average of real functions is `Cslib.CAT0.nestEx`.

* The result does not depend on the averaged coordinates (`Cslib.CAT0.nest_congr`).
* Nesting splits at any intermediate coordinate (`Cslib.CAT0.nest_split`).
* **Contraction**: two nested barycenters are at most the nested root-mean-square distance apart,
  `|nest F, nest G|² ≤ nestEx |F, G|²` (`Cslib.CAT0.dist_nest_sq_le`), from the contraction of
  barycenters under couplings (`Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`) with the identity
  coupling.

## Main definitions

* `Cslib.CAT0.nest`, `Cslib.CAT0.nestEx`.

## Main results

* `Cslib.CAT0.dist_nest_sq_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] {ι : Type*} [Fintype ι]
  (q : ι → ℝ) (hq : ∀ ℓ, 0 ≤ q ℓ)

/-- A chosen barycenter. -/
@[expose] noncomputable def bary (f : ι → Y) : Y := (exists_isBarycenter q hq f).choose

theorem isBarycenter_bary (f : ι → Y) : IsBarycenter q f (bary q hq f) :=
  (exists_isBarycenter q hq f).choose_spec

variable {P : ℕ}

/-- **Nested barycenters**: average the chart coordinates `a ≤ c < b` by successive barycenters,
the last first. -/
@[expose] noncomputable def nest (F : (Fin P → ι) → Y) (a b : ℕ) (θ : Fin P → ι) : Y :=
  if h : a < b ∧ a < P then
    bary q hq fun ℓ => nest F (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ)
  else F θ
termination_by b - a

/-- The nested average of a real function, with the same weights. -/
@[expose] noncomputable def nestEx (φ : (Fin P → ι) → ℝ) (a b : ℕ) (θ : Fin P → ι) : ℝ :=
  if h : a < b ∧ a < P then
    ∑ ℓ, q ℓ * nestEx φ (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ)
  else φ θ
termination_by b - a

theorem nest_of_lt {F : (Fin P → ι) → Y} {a b : ℕ} (h : a < b ∧ a < P) (θ : Fin P → ι) :
    nest q hq F a b θ =
      bary q hq fun ℓ => nest q hq F (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ) := by
  rw [nest]; simp only [h, and_self, ↓reduceDIte]

theorem nest_of_not_lt {F : (Fin P → ι) → Y} {a b : ℕ} (h : ¬(a < b ∧ a < P)) (θ : Fin P → ι) :
    nest q hq F a b θ = F θ := by
  rw [nest]; simp only [h, ↓reduceDIte]

omit [CompleteCAT0Space Y] [Nonempty Y] in
theorem nestEx_of_lt {φ : (Fin P → ι) → ℝ} {a b : ℕ} (h : a < b ∧ a < P) (θ : Fin P → ι) :
    nestEx q φ a b θ = ∑ ℓ, q ℓ * nestEx q φ (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ) := by
  rw [nestEx]; simp only [h, and_self, ↓reduceDIte]

omit [CompleteCAT0Space Y] [Nonempty Y] in
theorem nestEx_of_not_lt {φ : (Fin P → ι) → ℝ} {a b : ℕ} (h : ¬(a < b ∧ a < P))
    (θ : Fin P → ι) : nestEx q φ a b θ = φ θ := by
  rw [nestEx]; simp only [h, ↓reduceDIte]

/-- Two charts agree outside the coordinates `a ≤ c < b`. -/
@[expose] def AgreeOutside (a b : ℕ) (θ θ' : Fin P → ι) : Prop :=
  ∀ c : Fin P, ((c : ℕ) < a ∨ b ≤ c) → θ c = θ' c

omit [Fintype ι] in
theorem AgreeOutside.update {a b : ℕ} {θ θ' : Fin P → ι} (h : AgreeOutside a b θ θ')
    (ha : a < P) (ℓ : ι) :
    AgreeOutside (a + 1) b (Function.update θ ⟨a, ha⟩ ℓ) (Function.update θ' ⟨a, ha⟩ ℓ) := by
  intro c hc
  by_cases hca : c = ⟨a, ha⟩
  · subst hca; simp
  · rw [Function.update_of_ne hca, Function.update_of_ne hca]
    refine h c (hc.imp (fun h' => ?_) id)
    have : (c : ℕ) ≠ a := fun e => hca (Fin.ext e)
    omega

omit [Fintype ι] in
theorem AgreeOutside.trans {a b : ℕ} {θ θ' θ'' : Fin P → ι} (h : AgreeOutside a b θ θ')
    (h' : AgreeOutside a b θ' θ'') : AgreeOutside a b θ θ'' := fun c hc => (h c hc).trans (h' c hc)

omit [Fintype ι] in
theorem AgreeOutside.of_update {a b : ℕ} {θ θ'' : Fin P → ι} (ha : a < P) (hab : a < b) {ℓ : ι}
    (h : AgreeOutside (a + 1) b (Function.update θ ⟨a, ha⟩ ℓ) θ'') : AgreeOutside a b θ θ'' := by
  intro c hc
  have hca : c ≠ ⟨a, ha⟩ := by
    rintro rfl; simp only [lt_self_iff_false, false_or] at hc; omega
  rw [← h c (hc.imp (fun h' => by omega) id), Function.update_of_ne hca]

omit [Fintype ι] in
theorem AgreeOutside.eq {a b : ℕ} {θ θ' : Fin P → ι} (hab : ¬(a < b ∧ a < P))
    (h : AgreeOutside a b θ θ') : θ = θ' := by
  rw [not_and_or, not_lt, not_lt] at hab
  exact funext fun c => h c (by have := c.isLt; omega)

omit [Fintype ι] in
theorem AgreeOutside.refl (a b : ℕ) (θ : Fin P → ι) : AgreeOutside a b θ θ := fun _ _ => rfl

/-- **Congruence**: the nested barycenter depends only on the coordinates outside the averaged
ones, and on the values of `F` at charts agreeing with them there. -/
theorem nest_congr {F G : (Fin P → ι) → Y} {b : ℕ} :
    ∀ (k a : ℕ), b - a = k → ∀ {θ θ' : Fin P → ι}, AgreeOutside a b θ θ' →
      (∀ θ'', AgreeOutside a b θ θ'' → F θ'' = G θ'') →
        nest q hq F a b θ = nest q hq G a b θ' := by
  intro k
  induction k with
  | zero =>
    intro a hk θ θ' hθ hF
    have h : ¬(a < b ∧ a < P) := fun h => by omega
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, ← hθ.eq h]
    exact hF θ (AgreeOutside.refl _ _ _)
  | succ k ih =>
    intro a hk θ θ' hθ hF
    by_cases h : a < b ∧ a < P
    · rw [nest_of_lt q hq h, nest_of_lt q hq h]
      congr 1
      funext ℓ
      exact ih (a + 1) (by omega) (hθ.update h.2 ℓ) fun θ'' h'' => hF θ'' (h''.of_update h.2 h.1)
    · rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, ← hθ.eq h]
      exact hF θ (AgreeOutside.refl _ _ _)

/-- The nested barycenter does not depend on the averaged coordinates. -/
theorem nest_congr_chart (F : (Fin P → ι) → Y) {a b : ℕ} {θ θ' : Fin P → ι}
    (h : AgreeOutside a b θ θ') : nest q hq F a b θ = nest q hq F a b θ' :=
  nest_congr q hq _ a rfl h fun _ _ => rfl

/-- **A coordinate below the averaged ones** can be set inside the function: for `a < c`,
`nest F c b (θ with coordinate a set to ℓ) = nest (F ∘ (set coordinate a to ℓ)) c b θ`. -/
theorem nest_update_below (F : (Fin P → ι) → Y) {a' : Fin P} (ℓ' : ι) {b : ℕ} :
    ∀ (k c : ℕ), b - c = k → (a' : ℕ) < c → ∀ θ : Fin P → ι,
      nest q hq F c b (Function.update θ a' ℓ') =
        nest q hq (fun θ'' => F (Function.update θ'' a' ℓ')) c b θ := by
  intro k
  induction k with
  | zero =>
    intro c hk hac θ
    have h : ¬(c < b ∧ c < P) := fun h => by omega
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h]
  | succ k ih =>
    intro c hk hac θ
    by_cases h : c < b ∧ c < P
    · rw [nest_of_lt q hq h, nest_of_lt q hq h]
      congr 1
      funext ℓ
      have hne : (⟨c, h.2⟩ : Fin P) ≠ a' := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      rw [← Function.update_comm hne]
      exact ih (c + 1) (by omega) (by omega) _
    · rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h]

/-! ### Contraction -/

variable {q hq}

/-- **Contraction of nested barycenters**: their squared distance is at most the nested mean of
the squared distances. -/
theorem dist_nest_sq_le (hq1 : ∑ ℓ, q ℓ = 1) (F G : (Fin P → ι) → Y) (b : ℕ) :
    ∀ (k a : ℕ), b - a = k → ∀ θ : Fin P → ι, dist (nest q hq F a b θ) (nest q hq G a b θ) ^ 2 ≤
      nestEx q (fun θ' => dist (F θ') (G θ') ^ 2) a b θ := by
  classical
  intro k
  induction k with
  | zero =>
    intro a hk θ
    have h : ¬(a < b ∧ a < P) := fun h => by omega
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, nestEx_of_not_lt q h]
  | succ k ih =>
    intro a hk θ
    by_cases h : a < b ∧ a < P
    · rw [nest_of_lt q hq h, nest_of_lt q hq h, nestEx_of_lt q h]
      set f := fun ℓ => nest q hq F (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ)
      set g := fun ℓ => nest q hq G (a + 1) b (Function.update θ ⟨a, h.2⟩ ℓ)
      set π : ι → ι → ℝ := fun ℓ ℓ' => if ℓ = ℓ' then q ℓ else 0
      have hπ0 : ∀ ℓ ℓ', 0 ≤ π ℓ ℓ' := fun ℓ ℓ' => by simp only [π]; split_ifs <;> simp [hq]
      have hrow : (fun ℓ => ∑ ℓ', π ℓ ℓ') = q := funext fun ℓ => by simp [π]
      have hcol : (fun ℓ' => ∑ ℓ, π ℓ ℓ') = q := funext fun ℓ' => by simp [π]
      have hb : IsBarycenter (fun ℓ => ∑ ℓ', π ℓ ℓ') f (bary q hq f) := by
        rw [hrow]; exact isBarycenter_bary q hq f
      have hb' : IsBarycenter (fun ℓ' => ∑ ℓ, π ℓ ℓ') g (bary q hq g) := by
        rw [hcol]; exact isBarycenter_bary q hq g
      have hc := IsBarycenter.dist_sq_le_of_coupling π hπ0 hb hb'
      have htot : ∑ ℓ, ∑ ℓ', π ℓ ℓ' = 1 := by rw [show (∑ ℓ, ∑ ℓ', π ℓ ℓ') = ∑ ℓ, q ℓ from
        Finset.sum_congr rfl fun ℓ _ => congrFun hrow ℓ, hq1]
      have hdiag : ∑ ℓ, ∑ ℓ', π ℓ ℓ' * dist (f ℓ) (g ℓ') ^ 2 = ∑ ℓ, q ℓ * dist (f ℓ) (g ℓ) ^ 2 :=
        Finset.sum_congr rfl fun ℓ _ => by simp [π]
      rw [htot, one_mul, hdiag] at hc
      refine hc.trans (Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (hq ℓ))
      exact ih (a + 1) (by omega) _
    · rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, nestEx_of_not_lt q h]

variable (q hq)

/-- **Splitting**: averaging the coordinates `a ≤ c' < b` is averaging those from `c` on, then
those below `c`. -/
theorem nest_split (F : (Fin P → ι) → Y) {b : ℕ} :
    ∀ (k a c : ℕ), c - a = k → a ≤ c → c ≤ b → ∀ θ : Fin P → ι,
      nest q hq F a b θ = nest q hq (fun θ' => nest q hq F c b θ') a c θ := by
  intro k
  induction k with
  | zero =>
    intro a c hk hac hcb θ
    have hca : c = a := by omega
    subst hca
    rw [nest_of_not_lt q hq (fun h => lt_irrefl _ h.1)]
  | succ k ih =>
    intro a c hk hac hcb θ
    by_cases hP : a < P
    · have h1 : a < b ∧ a < P := ⟨by omega, hP⟩
      have h2 : a < c ∧ a < P := ⟨by omega, hP⟩
      rw [nest_of_lt q hq h1, nest_of_lt q hq h2]
      congr 1
      funext ℓ
      exact ih (a + 1) c (by omega) (by omega) hcb _
    · have h1 : ¬(a < b ∧ a < P) := fun h => hP h.2
      have h2 : ¬(a < c ∧ a < P) := fun h => hP h.2
      have h3 : ¬(c < b ∧ c < P) := fun h => by omega
      rw [nest_of_not_lt q hq h1, nest_of_not_lt q hq h2, nest_of_not_lt q hq h3]

/-- A barycenter of a constant family is the constant. -/
theorem bary_const (hq1 : ∑ ℓ, q ℓ = 1) (o : Y) : bary q hq (fun _ : ι => o) = o := by
  have h1 := isBarycenter_bary q hq fun _ : ι => o
  have h2 : IsBarycenter q (fun _ : ι => o) o := fun y => by
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, zero_add, Finset.sum_mul, le_refl]
  exact IsBarycenter.unique (by rw [hq1]; norm_num) h1 h2

/-- The nested barycenter of a constant is the constant. -/
theorem nest_const (hq1 : ∑ ℓ, q ℓ = 1) (o : Y) (b : ℕ) :
    ∀ (k a : ℕ), b - a = k → ∀ θ : Fin P → ι, nest q hq (fun _ => o) a b θ = o := by
  intro k
  induction k with
  | zero =>
    intro a hk θ
    rw [nest_of_not_lt q hq (fun h => by omega)]
  | succ k ih =>
    intro a hk θ
    by_cases h : a < b ∧ a < P
    · rw [nest_of_lt q hq h]
      simp only [ih (a + 1) (by omega)]
      exact bary_const q hq hq1 o
    · rw [nest_of_not_lt q hq h]

/-! ### Nested averages -/

omit [CompleteCAT0Space Y] [Nonempty Y] in
include hq in
theorem nestEx_mono {φ ψ : (Fin P → ι) → ℝ} (hφψ : ∀ θ, φ θ ≤ ψ θ) (b : ℕ) :
    ∀ (k a : ℕ), b - a = k → ∀ θ : Fin P → ι, nestEx q φ a b θ ≤ nestEx q ψ a b θ := by
  intro k
  induction k with
  | zero =>
    intro a hk θ
    have h : ¬(a < b ∧ a < P) := fun h => by omega
    rw [nestEx_of_not_lt q h, nestEx_of_not_lt q h]
    exact hφψ θ
  | succ k ih =>
    intro a hk θ
    by_cases h : a < b ∧ a < P
    · rw [nestEx_of_lt q h, nestEx_of_lt q h]
      exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (ih (a + 1) (by omega) _)
        (hq ℓ)
    · rw [nestEx_of_not_lt q h, nestEx_of_not_lt q h]
      exact hφψ θ

omit [CompleteCAT0Space Y] [Nonempty Y] in
theorem nestEx_const (hq1 : ∑ ℓ, q ℓ = 1) (c : ℝ) (b : ℕ) :
    ∀ (k a : ℕ), b - a = k → ∀ θ : Fin P → ι, nestEx q (fun _ => c) a b θ = c := by
  intro k
  induction k with
  | zero =>
    intro a hk θ
    rw [nestEx_of_not_lt q (fun h => by omega)]
  | succ k ih =>
    intro a hk θ
    by_cases h : a < b ∧ a < P
    · rw [nestEx_of_lt q h]
      simp only [ih (a + 1) (by omega), ← Finset.sum_mul, hq1, one_mul]
    · rw [nestEx_of_not_lt q h]

omit [CompleteCAT0Space Y] [Nonempty Y] in
/-- Nested averages commute with uniform expectations. -/
theorem nestEx_expect {Ω : Type*} [Fintype Ω] (φ : Ω → (Fin P → ι) → ℝ) (b : ℕ) :
    ∀ (k a : ℕ), b - a = k → ∀ θ : Fin P → ι,
      nestEx q (fun θ' => 𝔼 ω, φ ω θ') a b θ = 𝔼 ω, nestEx q (φ ω) a b θ := by
  intro k
  induction k with
  | zero =>
    intro a hk θ
    have h : ¬(a < b ∧ a < P) := fun h => by omega
    simp only [nestEx_of_not_lt q h]
  | succ k ih =>
    intro a hk θ
    by_cases h : a < b ∧ a < P
    · simp only [nestEx_of_lt q h, ih (a + 1) (by omega), Finset.mul_expect]
      exact (Finset.expect_sum_comm _ _ _).symm
    · simp only [nestEx_of_not_lt q h]

end Cslib.CAT0
