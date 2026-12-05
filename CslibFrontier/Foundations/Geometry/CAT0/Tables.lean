/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.HadamardClass

/-!
# Allowed and power-realizable tables of a class of Hadamard spaces

**[OpenAI2026HamiltonianPermanent, Section 6, proof of Theorem 6.1].** A *table* on `A` is an array
`d : A → A → ℝ` of distances. It is *allowed* by a class `M` of Hadamard spaces if some member
realizes it by an `A`-indexed tuple, whose points may coincide (`Cslib.CAT0.HadamardClass.Allowed`).
Allowed tables are closed under restriction and repetition of labels
(`Cslib.CAT0.HadamardClass.Allowed.comp`), positive rescaling
(`Cslib.CAT0.HadamardClass.Allowed.smul`) and coordinatewise sequential limits, by closure under
pointed ultralimits (`Cslib.CAT0.HadamardClass.allowed_of_tendsto`).

A nonnegative table is *power-realizable* if for every `s ≥ 1` the table on `A^s` with squared
distances `∑ᵢ d(aᵢ, bᵢ)²` is allowed (`Cslib.CAT0.HadamardClass.PowerRealizable`); these tables have
the same closure properties.

The manuscript considers finite configurations. Here the labels may have any type, and the limit
theorems use the hyperfilter on `ℕ` to realize the limit of a sequence.

## Main definitions

* `Cslib.CAT0.HadamardClass.Allowed`, `Cslib.CAT0.powTable`,
  `Cslib.CAT0.HadamardClass.PowerRealizable`.

## Main results

* `Cslib.CAT0.HadamardClass.allowed_of_tendsto`,
  `Cslib.CAT0.HadamardClass.powerRealizable_of_tendsto`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Theorem 6.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology

namespace Cslib.CAT0

/-- The `s`-th power of a table: squared distances add over the coordinates. -/
@[expose] noncomputable def powTable {A : Type*} (d : A → A → ℝ) (s : ℕ) :
    (Fin s → A) → (Fin s → A) → ℝ :=
  fun u v => √(∑ i, d (u i) (v i) ^ 2)

namespace HadamardClass

variable (M : HadamardClass)

/-- A table is *allowed* if some member of the class realizes it. -/
@[expose] def Allowed {A : Type*} (d : A → A → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (x : A → Y), M.Mem Y ∧ ∀ a b, dist (x a) (x b) = d a b

/-- A nonnegative table is *power-realizable* if all its positive powers are allowed. -/
structure PowerRealizable {A : Type*} (d : A → A → ℝ) : Prop where
  /-- The original distances are nonnegative. -/
  nonneg : ∀ a b, 0 ≤ d a b
  /-- Every positive power is realized by a tuple in a member of the class. -/
  allowed_pow : ∀ s, 1 ≤ s → M.Allowed (powTable d s)

variable {M}

/-- The table of a tuple in a member is allowed. -/
theorem allowed_dist {Y : Type} [MetricSpace Y] (hY : M.Mem Y) {A : Type*} (x : A → Y) :
    M.Allowed fun a b => dist (x a) (x b) :=
  ⟨Y, _, x, hY, fun _ _ => rfl⟩

/-- **Restriction and repetition of labels.** -/
theorem Allowed.comp {A B : Type*} {d : A → A → ℝ} (h : M.Allowed d) (f : B → A) :
    M.Allowed fun a b => d (f a) (f b) := by
  obtain ⟨Y, _, x, hY, hx⟩ := h
  exact ⟨Y, _, x ∘ f, hY, fun a b => hx (f a) (f b)⟩

/-- **Positive rescaling.** -/
theorem Allowed.smul {A : Type*} {d : A → A → ℝ} (h : M.Allowed d) {c : ℝ} (hc : 0 < c) :
    M.Allowed fun a b => c * d a b := by
  obtain ⟨Y, _, x, hY, hx⟩ := h
  have : Fact (0 < c) := ⟨hc⟩
  exact ⟨Rescaled c Y, _, fun a => Rescaled.of (x a), M.rescale Y c hY,
    fun a b => by rw [Rescaled.dist_of, hx]⟩

theorem Allowed.nonneg {A : Type*} {d : A → A → ℝ} (h : M.Allowed d) (a b : A) : 0 ≤ d a b := by
  obtain ⟨Y, _, x, -, hx⟩ := h
  rw [← hx]
  exact dist_nonneg

/-- **Allowed tables are closed under coordinatewise sequential limits**, by closure of the class
under pointed ultralimits. -/
theorem allowed_of_tendsto {A : Type*} {d : ℕ → A → A → ℝ} {d₀ : A → A → ℝ}
    (h : ∀ k, M.Allowed (d k)) (hlim : ∀ a b, Tendsto (fun k => d k a b) atTop (𝓝 (d₀ a b))) :
    M.Allowed d₀ := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · obtain ⟨Y, _, x, hY, -⟩ := h 0
    exact ⟨Y, _, fun a => isEmptyElim a, hY, fun a => isEmptyElim a⟩
  choose Y inst x hY hx using h
  set ω : Ultrafilter ℕ := hyperfilter ℕ
  have hω : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) → Tendsto f ω (𝓝 l) := fun hf =>
    hf.mono_left ((hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le)
  set o : ∀ k, Y k := fun k => x k a₀
  have hb : ∀ a, ∃ C, ∀ k, dist (o k) (x k a) ≤ C := fun a => by
    obtain ⟨C, hC⟩ := (hlim a₀ a).bddAbove_range
    exact ⟨C, fun k => by rw [hx]; exact hC ⟨k, rfl⟩⟩
  refine ⟨Ultralimit ω o, _, fun a => Ultralimit.mk ⟨fun k => x k a, hb a⟩,
    M.ultralimit Y o hY, fun a b => ?_⟩
  refine (Ultralimit.dist_mk (ω := ω) (o := o) _ _).trans (Ultralimit.ulim_eq ω (hω ?_))
  simp only [hx]
  exact hlim a b

private theorem powTable_one {A : Type*} (d : A → A → ℝ) (u v : Fin 1 → A) :
    powTable d 1 u v = |d (u 0) (v 0)| := by
  simp [powTable, Real.sqrt_sq_eq_abs]

private theorem powTable_smul {A : Type*} (d : A → A → ℝ) {c : ℝ} (hc : 0 ≤ c) (s : ℕ)
    (u v : Fin s → A) : powTable (fun a b => c * d a b) s u v = c * powTable d s u v := by
  simp only [powTable, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Taking the first power shows that the original table is allowed. -/
theorem PowerRealizable.allowed {A : Type*} {d : A → A → ℝ} (h : M.PowerRealizable d) :
    M.Allowed d := by
  have h1 := (h.allowed_pow 1 le_rfl).comp (fun a : A => fun _ : Fin 1 => a)
  simp only [powTable_one, abs_of_nonneg (h.nonneg _ _)] at h1
  exact h1

theorem PowerRealizable.comp {A B : Type*} {d : A → A → ℝ} (h : M.PowerRealizable d)
    (f : B → A) : M.PowerRealizable fun a b => d (f a) (f b) :=
  ⟨fun a b => h.nonneg (f a) (f b), fun s hs => (h.allowed_pow s hs).comp (fun u => f ∘ u)⟩

theorem PowerRealizable.smul {A : Type*} {d : A → A → ℝ} (h : M.PowerRealizable d) {c : ℝ}
    (hc : 0 < c) : M.PowerRealizable fun a b => c * d a b := by
  refine ⟨fun a b => mul_nonneg hc.le (h.nonneg a b), fun s hs => ?_⟩
  have := (h.allowed_pow s hs).smul hc
  simp only [← powTable_smul d hc.le] at this
  exact this

/-- **Power-realizable tables are closed under coordinatewise sequential limits.** -/
theorem powerRealizable_of_tendsto {A : Type*} {d : ℕ → A → A → ℝ} {d₀ : A → A → ℝ}
    (h : ∀ k, M.PowerRealizable (d k))
    (hlim : ∀ a b, Tendsto (fun k => d k a b) atTop (𝓝 (d₀ a b))) :
    M.PowerRealizable d₀ where
  nonneg a b := ge_of_tendsto' (hlim a b) fun k => (h k).nonneg a b
  allowed_pow s hs := allowed_of_tendsto (fun k => (h k).allowed_pow s hs) fun u v =>
    (tendsto_finsetSum Finset.univ fun i _ => (hlim (u i) (v i)).pow 2).sqrt

end HadamardClass

end Cslib.CAT0
