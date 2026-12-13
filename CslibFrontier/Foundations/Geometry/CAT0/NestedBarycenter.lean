/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit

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

In a complete CAT(0) space, the barycenters of two finitely supported distributions are at most
the root-mean-square distance of any coupling apart: if `π` is a coupling of the weights of the
points `x_i` and `y_k`, with barycenters `b` and `b'`, then
`(∑ π) |b b'|² ≤ ∑_{i,k} π_{ik} |x_i y_k|²`
(`Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`). This is the root-mean-square form of the
contraction of barycenters under couplings [Sturm2003], which the proof of
[OpenAI2026HamiltonianPermanent, Lemma 7.2] uses for its successive barycenters.

Sturm's Theorem 6.3, equation (6.1), bounds the mean distance. Lifting both families to the
coupling and applying weighted Cauchy–Schwarz yields the squared bound.

## Main definitions

* `Cslib.CAT0.nest`, `Cslib.CAT0.nestEx`.

## Main results

* `Cslib.CAT0.dist_nest_sq_le`.
* `Cslib.CAT0.IsBarycenter.dist_sq_le_of_coupling`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
* [K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*][Sturm2003]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.2][OpenAI2026HamiltonianPermanent]
-/

public section

section

open Finset

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- **Barycenters contract couplings.** If `π ≥ 0` is a coupling of the weights of the points
`x_i` and `y_k` (the weights are its marginals), and `b`, `b'` are their barycenters, then
`(∑ π) |b b'|² ≤ ∑_{i,k} π_{ik} |x_i y_k|²`. -/
theorem IsBarycenter.dist_sq_le_of_coupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ → ℝ) (hπ : ∀ i k, 0 ≤ π i k) {x : ι → Y} {y : κ → Y} {b b' : Y}
    (hb : IsBarycenter (fun i => ∑ k, π i k) x b) (hb' : IsBarycenter (fun k => ∑ i, π i k) y b') :
    (∑ i, ∑ k, π i k) * dist b b' ^ 2 ≤ ∑ i, ∑ k, π i k * dist (x i) (y k) ^ 2 := by
  let w (t : ι × κ) := π t.1 t.2
  let d (t : ι × κ) := dist (x t.1) (y t.2)
  have hw (t : ι × κ) : 0 ≤ w t := hπ _ _
  have h₁ : IsBarycenter w (fun t => x t.1) b := fun z => by
    simpa only [Fintype.sum_prod_type, w, sum_mul] using hb z
  have h₂ : IsBarycenter w (fun t => y t.2) b' := fun z => by
    have h := hb' z
    simp only [sum_mul] at h
    rw [sum_comm, sum_comm (f := fun k i => π i k * dist z b' ^ 2),
      sum_comm (f := fun k i => π i k * dist z (y k) ^ 2)] at h
    simpa only [Fintype.sum_prod_type, w, sum_mul] using h
  have hmean := IsBarycenter.sum_mul_dist_le hw h₁ h₂
  change (∑ t, w t) * dist b b' ≤ ∑ t, w t * d t at hmean
  have hmass := sum_nonneg (fun t (_ : t ∈ univ) => hw t)
  have hsq : (∑ t, w t * d t) ^ 2 ≤ (∑ t, w t) * ∑ t, w t * d t ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun t _ => hw t)
      (fun t _ => mul_nonneg (hw t) (sq_nonneg _)) (fun t _ => by ring_nf; rfl)
  have hbound : (∑ t, w t) * dist b b' ^ 2 ≤ ∑ t, w t * d t ^ 2 := by
    rcases hmass.eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
      exact sum_nonneg fun t _ => mul_nonneg (hw t) (sq_nonneg _)
    · apply le_of_mul_le_mul_left _ hp
      calc
        _ = ((∑ t, w t) * dist b b') ^ 2 := by ring
        _ ≤ _ := (pow_le_pow_left₀ (mul_nonneg hmass dist_nonneg) hmean 2).trans hsq
  simpa only [Fintype.sum_prod_type, w, d] using hbound

end Cslib.CAT0

end

/-! ### Nested barycenters -/

section

open Finset
open scoped BigOperators

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] {ι : Type*} [Fintype ι]
  (q : ι → ℝ) (hq : ∀ ℓ, 0 ≤ q ℓ)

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
  Set.EqOn θ θ' {c | (c : ℕ) < a ∨ b ≤ c}

omit [Fintype ι] in
private theorem AgreeOutside.update {a b : ℕ} {θ θ' : Fin P → ι} (h : AgreeOutside a b θ θ')
    (ha : a < P) (ℓ : ι) :
    AgreeOutside (a + 1) b (Function.update θ ⟨a, ha⟩ ℓ) (Function.update θ' ⟨a, ha⟩ ℓ) := by
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  by_cases hca : c = ⟨a, ha⟩
  · subst hca; simp
  · rw [Function.update_of_ne hca, Function.update_of_ne hca]
    refine h (hc.imp (fun h' => ?_) id)
    have : (c : ℕ) ≠ a := fun e => hca (Fin.ext e)
    omega

omit [Fintype ι] in
private theorem AgreeOutside.of_update {a b : ℕ} {θ θ'' : Fin P → ι}
    (ha : a < P) (hab : a < b) {ℓ : ι}
    (h : AgreeOutside (a + 1) b (Function.update θ ⟨a, ha⟩ ℓ) θ'') : AgreeOutside a b θ θ'' := by
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  have hca : c ≠ ⟨a, ha⟩ := by
    rintro rfl; simp only [lt_self_iff_false, false_or] at hc; omega
  rw [← h (hc.imp (fun h' => by omega) id), Function.update_of_ne hca]

omit [Fintype ι] in
private theorem AgreeOutside.eq {a b : ℕ} {θ θ' : Fin P → ι} (hab : ¬(a < b ∧ a < P))
    (h : AgreeOutside a b θ θ') : θ = θ' := by
  rw [not_and_or, not_lt, not_lt] at hab
  exact funext fun c => h (by change (c : ℕ) < a ∨ b ≤ (c : ℕ); have := c.isLt; omega)

/-- **Congruence**: the nested barycenter depends only on the coordinates outside the averaged
ones, and on the values of `F` at charts agreeing with them there. -/
theorem nest_congr {F G : (Fin P → ι) → Y} {b : ℕ} (a : ℕ) :
    ∀ {θ θ' : Fin P → ι}, AgreeOutside a b θ θ' →
      (∀ θ'', AgreeOutside a b θ θ'' → F θ'' = G θ'') →
        nest q hq F a b θ = nest q hq G a b θ' := by
  generalize hk : b - a = k
  revert a
  induction k with
  | zero =>
    intro a hk θ θ' hθ hF
    have h : ¬(a < b ∧ a < P) := fun h => by omega
    rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, ← hθ.eq h]
    exact hF θ (fun _ _ => rfl)
  | succ k ih =>
    intro a hk θ θ' hθ hF
    by_cases h : a < b ∧ a < P
    · rw [nest_of_lt q hq h, nest_of_lt q hq h]
      congr 1
      funext ℓ
      exact ih (a + 1) (by omega) (hθ.update h.2 ℓ) fun θ'' h'' => hF θ'' (h''.of_update h.2 h.1)
    · rw [nest_of_not_lt q hq h, nest_of_not_lt q hq h, ← hθ.eq h]
      exact hF θ (fun _ _ => rfl)

/-- The nested barycenter does not depend on the averaged coordinates. -/
theorem nest_congr_chart (F : (Fin P → ι) → Y) {a b : ℕ} {θ θ' : Fin P → ι}
    (h : AgreeOutside a b θ θ') : nest q hq F a b θ = nest q hq F a b θ' :=
  nest_congr q hq a h fun _ _ => rfl

/-- **A coordinate below the averaged ones** can be set inside the function: for `a < c`,
`nest F c b (θ with coordinate a set to ℓ) = nest (F ∘ (set coordinate a to ℓ)) c b θ`. -/
theorem nest_update_below (F : (Fin P → ι) → Y) {a' : Fin P} (ℓ' : ι) {b : ℕ} (c : ℕ) :
    (a' : ℕ) < c → ∀ θ : Fin P → ι,
      nest q hq F c b (Function.update θ a' ℓ') =
        nest q hq (fun θ'' => F (Function.update θ'' a' ℓ')) c b θ := by
  generalize hk : b - c = k
  revert c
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
theorem dist_nest_sq_le (hq1 : ∑ ℓ, q ℓ = 1) (F G : (Fin P → ι) → Y) (a b : ℕ) :
    ∀ θ : Fin P → ι, dist (nest q hq F a b θ) (nest q hq G a b θ) ^ 2 ≤
      nestEx q (fun θ' => dist (F θ') (G θ') ^ 2) a b θ := by
  classical
  generalize hk : b - a = k
  revert a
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
theorem nest_split (F : (Fin P → ι) → Y) {b : ℕ} (a c : ℕ) :
    a ≤ c → c ≤ b → ∀ θ : Fin P → ι,
      nest q hq F a b θ = nest q hq (fun θ' => nest q hq F c b θ') a c θ := by
  generalize hk : c - a = k
  revert a c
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

/-- The nested barycenter of a constant is the constant. -/
theorem nest_const (hq1 : ∑ ℓ, q ℓ = 1) (o : Y) (a b : ℕ) :
    ∀ θ : Fin P → ι, nest q hq (fun _ => o) a b θ = o := by
  generalize hk : b - a = k
  revert a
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
theorem nestEx_mono {φ ψ : (Fin P → ι) → ℝ} (hφψ : ∀ θ, φ θ ≤ ψ θ) (a b : ℕ) :
    ∀ θ : Fin P → ι, nestEx q φ a b θ ≤ nestEx q ψ a b θ := by
  generalize hk : b - a = k
  revert a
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
theorem nestEx_const (hq1 : ∑ ℓ, q ℓ = 1) (c : ℝ) (a b : ℕ) :
    ∀ θ : Fin P → ι, nestEx q (fun _ => c) a b θ = c := by
  generalize hk : b - a = k
  revert a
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
theorem nestEx_expect {Ω : Type*} [Fintype Ω] (φ : Ω → (Fin P → ι) → ℝ) (a b : ℕ) :
    ∀ θ : Fin P → ι,
      nestEx q (fun θ' => 𝔼 ω, φ ω θ') a b θ = 𝔼 ω, nestEx q (φ ω) a b θ := by
  generalize hk : b - a = k
  revert a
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

end
