/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ConstraintGraph
public import CslibFrontier.Computability.PCP.ParallelRepetition.Projection
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical `(2 → (2, ∞))` Norm Multiplicativity and Parallel Repetition

This module formalizes the analytical `(2 → (2, ∞))` operator-norm approach to parallel repetition
for bi-regular two-query projection games, following [Dinur and Steurer][DinurSteurer2014].

Unlike `CslibFrontier/Computability/PCP/Approximation/LabelCover/Repetition.lean` (which requires
`NoParallelEdges`) and `CslibFrontier/Computability/PCP/ParallelRepetition/Projection.lean` (which
uses Holenstein's information-theoretic framework with constant `3200`), a `BiRegularProjGame`
permits parallel edges with distinct projections and hooks directly onto
`Cslib.PCP.ConstraintGraph.unsatVal`. When parallel edges carry consistent projections, it also
bridges directly to `Cslib.PCP.TwoProverGame` and `Cslib.PCP.ParallelRepetition.IsProjectionGame`.

## Model and Scope

* A `(dL, dR)`-bi-regular 2-query projection game `G : BiRegularProjGame U V E A B` consists of
  types `U, V, E, A, B` (with `[Fintype E]`), endpoint maps `src : E → U` and `dst : E → V` with
  uniform left-degree `dL > 0` and right-degree `dR > 0`, and projections `π : E → A → B`.
* The game value `1 - G.toConstraintGraph.unsatVal` equals the maximum fraction of edges satisfied
  by deterministic assignments `f : U → A`, `g₀ : V → B`.
* The `(2 → (2, ∞))` norm `G.opNorm` is `√(sSup G.opNormSet)`, where `G.opNormSet` collects
  `norm2InfSq (G.opT g)` over all nonnegative `g : V × B → ℝ` with `norm22Sq g = 1`.
* The single-shot contraction constant `256` in `opNorm_le_of_unsatVal_sigma2` is a self-contained
  explicit constant proved via spectral-gap decomposition on `w⊥` and `1 / √2` rounding.

## Main definitions

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame`: `(dL, dR)`-bi-regular 2-query projection game
  allowing parallel edges.
* `Cslib.PCP.ParallelRepetition.PowT`: iterated product type `α^{r+1}` for `(r + 1)`-fold tensor
  powers.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.tensor`, `.tensorPow`: tensor product and
  `(r + 1)`-fold parallel repetition.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.toConstraintGraph`: canonical embedding into
  `Cslib.PCP.ConstraintGraph`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.toTwoProverGame`: canonical embedding into
  `Cslib.PCP.TwoProverGame`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opT`, `.avgB`, `.norm22Sq`, `.norm2InfSq`,
  `.opNormSet`, `.opNormSq`, `.opNorm`, `.Sigma2Le`, `.assignMatrix`: analytical norm and spectral
  primitives.

## Main results

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.one_sub_unsatVal_le_opNorm`, `.opNorm_le_one`:
  `1 - unsatVal ≤ ‖G‖_{2 → (2, ∞)} ≤ 1`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opNormSq_eq_sup_eigenvalue`: exact extremal
  spectral identity `‖G‖² = max_{σ : U → A} (|V| / |U|) · λ_max(T_σ T_σᵀ)`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opNorm_tensor_eq`, `.opNorm_tensorPow_eq`:
  exact multiplicativity `‖G₁ ⊗ G₂‖ = ‖G₁‖ · ‖G₂‖` and `‖G^{⊗(r+1)}‖ = ‖G‖^{r+1}`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opNorm_le_of_unsatVal_sigma2`: unconditional
  Dinur–Steurer single-shot contraction `‖G‖ ≤ 1 - (1 - λ²) δ² / 256`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.one_sub_unsatVal_tensorPow_le`: unconditional
  analytical parallel repetition on `Cslib.PCP.ConstraintGraph.unsatVal`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.isProjectionGame_toTwoProverGame_iff`,
  `.value_toTwoProverGame_eq`, `.value_pow_toTwoProverGame_le`: canonical bridge to
  `Cslib.PCP.TwoProverGame.pow` and `Cslib.PCP.ParallelRepetition.IsProjectionGame`.

## References

* [I. Dinur, D. Steurer, *Analytical Approach to Parallel Repetition*][DinurSteurer2014]
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open scoped BigOperators Matrix

/-- A `(dL, dR)`-bi-regular 2-query projection game (allowing parallel edges). -/
structure BiRegularProjGame (U V E A B : Type*) [Fintype E] [DecidableEq U] [DecidableEq V] where
  /-- Left endpoint of each edge. -/
  src : E → U
  /-- Right endpoint of each edge. -/
  dst : E → V
  /-- Projection constraint attached to each edge. -/
  π : E → A → B
  /-- Uniform left degree. -/
  dL : ℕ
  /-- Uniform right degree. -/
  dR : ℕ
  /-- Both degrees are positive. -/
  hpos : 0 < dL ∧ 0 < dR
  /-- Left and right regularity conditions. -/
  reg : (∀ u, #(univ.filter (src · = u)) = dL) ∧ ∀ v, #(univ.filter (dst · = v)) = dR

/-- Iterated product type `α^{r+1}` used for `(r + 1)`-fold tensor repetition. -/
abbrev PowT.{u} (α : Type u) : ℕ → Type u
  | 0 => α
  | r + 1 => α × PowT α r

instance instFintypePowT {α : Type*} [Fintype α] : ∀ r, Fintype (PowT α r)
  | 0 => inferInstance
  | r + 1 => @instFintypeProd _ _ inferInstance (instFintypePowT r)

instance instNonemptyPowT {α : Type*} [Nonempty α] : ∀ r, Nonempty (PowT α r)
  | 0 => inferInstance
  | r + 1 => @instNonemptyProd _ _ inferInstance (instNonemptyPowT r)

instance instDecEqPowT {α : Type*} [DecidableEq α] : ∀ r, DecidableEq (PowT α r)
  | 0 => inferInstance
  | r + 1 => @instDecidableEqProd _ _ inferInstance (instDecEqPowT r)

namespace BiRegularProjGame

noncomputable section

private lemma filter_prod_eq {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq β₁]
    [DecidableEq β₂] (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (b : β₁ × β₂) :
    (univ.filter fun e : α₁ × α₂ => (f₁ e.1, f₂ e.2) = b) =
      (univ.filter (f₁ · = b.1)) ×ˢ (univ.filter (f₂ · = b.2)) := by
  ext ⟨e₁, e₂⟩
  simp [Prod.ext_iff]

section CoreDefs

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

/-- Tensor product of two bi-regular projection games. -/
@[expose] def tensor {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype E₂] [DecidableEq U₂] [DecidableEq V₂]
    (G : BiRegularProjGame U V E A B) (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    BiRegularProjGame (U × U₂) (V × V₂) (E × E₂) (A × A₂) (B × B₂) where
  src e := (G.src e.1, G₂.src e.2)
  dst e := (G.dst e.1, G₂.dst e.2)
  π e a := (G.π e.1 a.1, G₂.π e.2 a.2)
  dL := G.dL * G₂.dL
  dR := G.dR * G₂.dR
  hpos := ⟨Nat.mul_pos G.hpos.1 G₂.hpos.1, Nat.mul_pos G.hpos.2 G₂.hpos.2⟩
  reg :=
    ⟨fun _ => by rw [filter_prod_eq, card_product, G.reg.1, G₂.reg.1],
     fun _ => by rw [filter_prod_eq, card_product, G.reg.2, G₂.reg.2]⟩

/-- `(r + 1)`-fold tensor power of a bi-regular projection game. -/
@[expose] def tensorPow (G : BiRegularProjGame U V E A B) :
    (r : ℕ) → BiRegularProjGame (PowT U r) (PowT V r) (PowT E r) (PowT A r) (PowT B r)
  | 0 => G
  | r + 1 => G.tensor (G.tensorPow r)

/-- Canonical embedding into `Cslib.PCP.ConstraintGraph` so `1 - unsatVal = val(G)`. -/
@[expose] def toConstraintGraph (G : BiRegularProjGame U V E A B) :
    Cslib.PCP.ConstraintGraph (U ⊕ V) E (A × B) where
  src := Sum.inl ∘ G.src
  dst := Sum.inr ∘ G.dst
  rel e x y := G.π e x.1 = y.2

/-- Canonical embedding into `Cslib.PCP.TwoProverGame` by sampling a uniformly random edge. -/
@[expose] def toTwoProverGame (G : BiRegularProjGame U V E A B) [Nonempty E] :
    Cslib.PCP.TwoProverGame U V A B where
  questions := (Cslib.Probability.PMF.uniformOfFintype E).map fun e => (G.src e, G.dst e)
  accepts u v a b := ∃ e : E, G.src e = u ∧ G.dst e = v ∧ G.π e a = b

/-- The projection-game operator `(T_G g)(u, a)`. -/
@[expose] def opT (G : BiRegularProjGame U V E A B) (g : V × B → ℝ) (u : U) (a : A) : ℝ :=
  (∑ e ∈ univ.filter (G.src · = u), g (G.dst e, G.π e a)) / G.dL

/-- Normalized bipartite averaging operator `(B_G h)(u)`. -/
@[expose] def avgB (G : BiRegularProjGame U V E A B) (h : V → ℝ) (u : U) : ℝ :=
  (∑ e ∈ univ.filter (G.src · = u), h (G.dst e)) / G.dL

/-- Assignment matrix `(T_σ)_{u, (v, b)}` for a left assignment `σ : U → A`. -/
@[expose] def assignMatrix (G : BiRegularProjGame U V E A B) [DecidableEq B] (σ : U → A) :
    Matrix U (V × B) ℝ :=
  fun u vb =>
    (#(univ.filter fun e : E => G.src e = u ∧ G.dst e = vb.1 ∧ G.π e (σ u) = vb.2) : ℝ) / G.dL

/-- Squared normalized `L_{2,2}` norm `‖g‖_{2,2}^2`. -/
@[expose] def norm22Sq [Fintype V] [Fintype B] (g : V × B → ℝ) : ℝ :=
  (∑ v, ∑ b, g (v, b) ^ 2) / Fintype.card V

/-- Squared normalized `L_{2,∞}` norm `‖F‖_{2,∞}^2` on nonnegative `F` (since `^ 2` is outside
`sup'`, matching `opNormSet`'s `g ≥ 0` restriction). -/
@[expose] def norm2InfSq [Fintype U] [Fintype A] [Nonempty A] (F : U → A → ℝ) : ℝ :=
  (∑ u, (univ.sup' univ_nonempty (F u)) ^ 2) / Fintype.card U

/-- Values `‖T_G g‖_{2,∞}^2` over nonnegative `g` with `‖g‖_{2,2}^2 = 1`. -/
@[expose] def opNormSet (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : Set ℝ :=
  { r | ∃ g : V × B → ℝ, (∀ x, 0 ≤ g x) ∧ norm22Sq g = 1 ∧ r = norm2InfSq (G.opT g) }

/-- Squared `(2 → (2, ∞))` operator norm `‖G‖_{2 → (2, ∞)}^2`. -/
@[expose] def opNormSq (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : ℝ :=
  sSup G.opNormSet

/-- The `(2 → (2, ∞))` operator norm `‖G‖_{2 → (2, ∞)}`. -/
@[expose] def opNorm (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : ℝ :=
  Real.sqrt G.opNormSq

/-- Spectral bound `σ₂(B_G) ≤ |lam|` on mean-zero functions in `L₂(V)`. -/
@[expose] def Sigma2Le (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] (lam : ℝ) :
    Prop :=
  ∀ h : V → ℝ, (∑ v : V, h v) = 0 →
    (∑ u : U, (G.avgB h u) ^ 2) / Fintype.card U ≤
      lam ^ 2 * ((∑ v : V, (h v) ^ 2) / Fintype.card V)

end CoreDefs

/-! ### Counting, Bi-Regularity, and `avgB` Contraction -/

section Counting

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma card_edge_eq_dL_mul (G : BiRegularProjGame U V E A B) [Fintype U] :
    Fintype.card E = G.dL * Fintype.card U := by
  have hpart : Fintype.card E = ∑ u : U, #(univ.filter (G.src · = u)) := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := G.src) (t := univ) (by simp)]
  rw [hpart, sum_congr rfl fun u _ => G.reg.1 u, sum_const, card_univ, smul_eq_mul, mul_comm]

private lemma card_edge_eq_dR_mul (G : BiRegularProjGame U V E A B) [Fintype V] :
    Fintype.card E = G.dR * Fintype.card V := by
  have hpart : Fintype.card E = ∑ v : V, #(univ.filter (G.dst · = v)) := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := G.dst) (t := univ) (by simp)]
  rw [hpart, sum_congr rfl fun v _ => G.reg.2 v, sum_const, card_univ, smul_eq_mul, mul_comm]

private lemma nonempty_edge (G : BiRegularProjGame U V E A B) [Nonempty U] : Nonempty E := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have hpos : 0 < #(univ.filter (G.src · = u)) := by rw [G.reg.1 u]; exact G.hpos.1
  obtain ⟨e, _⟩ := Finset.card_pos.mp hpos
  exact ⟨e⟩

private lemma nonempty_right (G : BiRegularProjGame U V E A B) [Nonempty U] : Nonempty V :=
  let ⟨e⟩ := G.nonempty_edge
  ⟨G.dst e⟩

private lemma nonempty_alphabetB (G : BiRegularProjGame U V E A B) [Nonempty U] [Nonempty A] :
    Nonempty B :=
  let ⟨e⟩ := G.nonempty_edge
  ⟨G.π e (Classical.arbitrary A)⟩

private lemma avgB_const (G : BiRegularProjGame U V E A B) (c : ℝ) (u : U) :
    G.avgB (fun _ => c) u = c := by
  have hd : (G.dL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.hpos.1.ne'
  rw [avgB, sum_const, G.reg.1 u, nsmul_eq_mul, mul_div_cancel_left₀ _ hd]

private lemma avgB_expect (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] (h : V → ℝ) :
    (∑ u : U, G.avgB h u) / Fintype.card U = (∑ v : V, h v) / Fintype.card V := by
  have : Nonempty V := G.nonempty_right
  have hsum_src : ∑ u : U, ∑ e ∈ univ.filter (G.src · = u), h (G.dst e) = ∑ e : E, h (G.dst e) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have hsum_dst : ∑ v : V, ∑ e ∈ univ.filter (G.dst · = v), h (G.dst e) = ∑ e : E, h (G.dst e) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have hdst : ∑ e : E, h (G.dst e) = (G.dR : ℝ) * ∑ v : V, h v := by
    rw [← hsum_dst, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2]), sum_const, G.reg.2 v,
      nsmul_eq_mul]
  have hcard : (G.dL : ℝ) * Fintype.card U = (G.dR : ℝ) * Fintype.card V := by
    exact_mod_cast G.card_edge_eq_dL_mul.symm.trans G.card_edge_eq_dR_mul
  have hdL : (G.dL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.hpos.1.ne'
  have hU : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avgB, ← sum_div, hsum_src, hdst, div_div]
  rw [mul_comm (G.dL : ℝ), div_eq_div_iff (mul_ne_zero hU hdL) hV]
  calc (G.dR : ℝ) * (∑ v : V, h v) * Fintype.card V
      = (∑ v : V, h v) * ((G.dR : ℝ) * Fintype.card V) := by ring
    _ = (∑ v : V, h v) * ((G.dL : ℝ) * Fintype.card U) := by rw [← hcard]
    _ = (∑ v : V, h v) * (Fintype.card U * G.dL) := by ring

private lemma avgB_contraction (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] (h : V → ℝ) :
    (∑ u : U, (G.avgB h u) ^ 2) / Fintype.card U ≤
      (∑ v : V, (h v) ^ 2) / Fintype.card V := by
  have hdL : (0 : ℝ) < G.dL := Nat.cast_pos.mpr G.hpos.1
  have hpt : ∀ u : U, (G.avgB h u) ^ 2 ≤ G.avgB (fun v => (h v) ^ 2) u := fun u => by
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (G.src · = u))
      (f := fun e => h (G.dst e))
    rw [G.reg.1 u] at hcs
    rw [avgB, avgB, div_pow, div_le_div_iff₀ (pow_pos hdL 2) hdL]
    calc (∑ e ∈ univ.filter (G.src · = u), h (G.dst e)) ^ 2 * (G.dL : ℝ)
        ≤ ((G.dL : ℝ) * ∑ e ∈ univ.filter (G.src · = u), h (G.dst e) ^ 2) * (G.dL : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hdL.le
      _ = (∑ e ∈ univ.filter (G.src · = u), h (G.dst e) ^ 2) * (G.dL : ℝ) ^ 2 := by ring
  calc (∑ u : U, (G.avgB h u) ^ 2) / Fintype.card U
      ≤ (∑ u : U, G.avgB (fun v => (h v) ^ 2) u) / Fintype.card U :=
        div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpt u) (Nat.cast_nonneg _)
    _ = (∑ v : V, (h v) ^ 2) / Fintype.card V := G.avgB_expect (fun v => (h v) ^ 2)

end Counting

/-! ### Part (1): Operator Norm Basics and Value Bound -/

section NormBasics

private lemma norm22Sq_nonneg {V B : Type*} [Fintype V] [Fintype B] (g : V × B → ℝ) :
    0 ≤ norm22Sq g :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma norm2InfSq_nonneg {U A : Type*} [Fintype U] [Fintype A] [Nonempty A]
    (F : U → A → ℝ) : 0 ≤ norm2InfSq F :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma norm22Sq_smul {V B : Type*} [Fintype V] [Fintype B] (c : ℝ) (g : V × B → ℝ) :
    norm22Sq (fun x => c * g x) = c ^ 2 * norm22Sq g := by
  simp only [norm22Sq, mul_pow, ← mul_sum, mul_div_assoc]

private lemma norm2InfSq_smul {U A : Type*} [Fintype U] [Fintype A] [Nonempty A] {c : ℝ}
    (hc : 0 ≤ c) (F : U → A → ℝ) : norm2InfSq (fun u a => c * F u a) = c ^ 2 * norm2InfSq F := by
  have hsup : ∀ u : U, univ.sup' univ_nonempty (fun a => c * F u a) =
      c * univ.sup' univ_nonempty (F u) := fun u => by
    refine le_antisymm (sup'_le univ_nonempty _ fun a _ =>
        mul_le_mul_of_nonneg_left (le_sup' (F u) (mem_univ a)) hc) ?_
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (F u)
    rw [ha]
    exact le_sup' (fun a => c * F u a) (mem_univ a)
  simp only [norm2InfSq, hsup, mul_pow, ← mul_sum, mul_div_assoc]

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma opT_nonneg (G : BiRegularProjGame U V E A B) {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x)
    (u : U) (a : A) : 0 ≤ G.opT g u a :=
  div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)

private lemma opT_smul (G : BiRegularProjGame U V E A B) (c : ℝ) (g : V × B → ℝ) (u : U) (a : A) :
    G.opT (fun x => c * g x) u a = c * G.opT g u a := by
  simp only [opT, ← mul_sum, mul_div_assoc]

private lemma opT_le_avgB_rowNorm (G : BiRegularProjGame U V E A B) [Fintype B]
    (g : V × B → ℝ) (u : U) (a : A) :
    G.opT g u a ≤ G.avgB (fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)) u := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun e _ => ?_) (Nat.cast_nonneg _)
  exact Real.le_sqrt_of_sq_le
    (single_le_sum (fun b _ => sq_nonneg (g (G.dst e, b))) (mem_univ (G.π e a)))

private lemma norm2InfSq_opT_le_norm22Sq (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {g : V × B → ℝ}
    (hg : ∀ x, 0 ≤ g x) : norm2InfSq (G.opT g) ≤ norm22Sq g := by
  let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
  have hpt : ∀ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2 ≤ (G.avgB w u) ^ 2 := fun u =>
    pow_le_pow_left₀ ((G.opT_nonneg hg u (Classical.arbitrary A)).trans
      (le_sup' (G.opT g u) (mem_univ _)))
      (sup'_le univ_nonempty _ fun a _ => G.opT_le_avgB_rowNorm g u a) 2
  calc norm2InfSq (G.opT g)
      ≤ (∑ u : U, (G.avgB w u) ^ 2) / Fintype.card U :=
        div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpt u) (Nat.cast_nonneg _)
    _ ≤ (∑ v : V, (w v) ^ 2) / Fintype.card V := G.avgB_contraction w
    _ = norm22Sq g := by
        simp only [norm22Sq, w]
        congr 1
        exact sum_congr rfl fun v _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private lemma opNormSet_nonempty (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : G.opNormSet.Nonempty := by
  classical
  have : Nonempty V := G.nonempty_right
  have : Nonempty B := G.nonempty_alphabetB
  let b₀ : B := Classical.arbitrary B
  let g : V × B → ℝ := fun x => if x.2 = b₀ then 1 else 0
  refine ⟨norm2InfSq (G.opT g), g, fun x => by dsimp [g]; split_ifs <;> norm_num, ?_, rfl⟩
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [norm22Sq, g, hV]

/-- Every element of `G.opNormSet` is at most `1`. -/
theorem bddAbove_opNormSet (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : BddAbove G.opNormSet := by
  refine ⟨1, ?_⟩
  rintro _ ⟨g, hg, hn, rfl⟩
  exact (G.norm2InfSq_opT_le_norm22Sq hg).trans_eq hn

private lemma opNormSq_nonneg (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : 0 ≤ G.opNormSq := by
  obtain ⟨r, g, hg, hn, rfl⟩ := G.opNormSet_nonempty
  exact (norm2InfSq_nonneg _).trans (le_csSup G.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩)

private lemma opNormSq_le_one (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : G.opNormSq ≤ 1 :=
  csSup_le G.opNormSet_nonempty fun _ ⟨_, hg, hn, hr⟩ =>
    hr ▸ (G.norm2InfSq_opT_le_norm22Sq hg).trans_eq hn

/-- `0 ≤ G.opNorm`. -/
theorem opNorm_nonneg (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : 0 ≤ G.opNorm :=
  Real.sqrt_nonneg _

/-- `G.opNorm ≤ 1`. -/
theorem opNorm_le_one (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : G.opNorm ≤ 1 :=
  Real.sqrt_le_one.mpr G.opNormSq_le_one

private lemma norm2InfSq_le_opNormSq_mul (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {g : V × B → ℝ}
    (hg : ∀ x, 0 ≤ g x) : norm2InfSq (G.opT g) ≤ G.opNormSq * norm22Sq g := by
  have : Nonempty V := G.nonempty_right
  rcases eq_or_lt_of_le (norm22Sq_nonneg g) with hzero | hpos
  · have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ v : V, ∑ b : B, g (v, b) ^ 2 = 0 := by
      have hz := hzero.symm
      rw [norm22Sq, div_eq_zero_iff] at hz
      exact hz.resolve_right hV.ne'
    have hg0 : ∀ x : V × B, g x = 0 := fun ⟨v, b⟩ => by
      have hv := (sum_eq_zero_iff_of_nonneg fun v _ =>
        sum_nonneg fun b _ => sq_nonneg (g (v, b))).mp hsum v (mem_univ v)
      exact sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (g (v, b))).mp hv b (mem_univ b))
    have hop : ∀ u a, G.opT g u a = 0 := fun u a => by simp [opT, hg0]
    have hinf : norm2InfSq (G.opT g) = 0 := by simp [norm2InfSq, hop]
    rw [hinf, ← hzero, mul_zero]
  · let s : ℝ := Real.sqrt (norm22Sq g)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    let g' : V × B → ℝ := fun x => s⁻¹ * g x
    have hg' : ∀ x, 0 ≤ g' x := fun x => mul_nonneg (inv_nonneg.mpr hs.le) (hg x)
    have hn' : norm22Sq g' = 1 := by
      rw [norm22Sq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle : norm2InfSq (G.opT g') ≤ G.opNormSq :=
      le_csSup G.bddAbove_opNormSet ⟨g', hg', hn', rfl⟩
    have hscaled : G.opT g' = fun u a => s⁻¹ * G.opT g u a := funext₂ (G.opT_smul s⁻¹ g)
    rw [hscaled, norm2InfSq_smul (inv_nonneg.mpr hs.le), inv_pow, Real.sq_sqrt hpos.le] at hle
    calc norm2InfSq (G.opT g)
        = norm22Sq g * ((norm22Sq g)⁻¹ * norm2InfSq (G.opT g)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ norm22Sq g * G.opNormSq := mul_le_mul_of_nonneg_left hle hpos.le
      _ = G.opNormSq * norm22Sq g := mul_comm _ _

private lemma satFrac_eq_one_sub_unsatFrac (G : BiRegularProjGame U V E A B) [Nonempty U]
    [Nonempty A] [DecidableEq B] (f : U → A) (g₀ : V → B) :
    haveI : Nonempty B := G.nonempty_alphabetB
    let σ : U ⊕ V → A × B :=
      Sum.elim (fun u => (f u, Classical.arbitrary B)) (fun v => (Classical.arbitrary A, g₀ v))
    (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E =
      1 - G.toConstraintGraph.unsatFrac σ := by
  have : Nonempty B := G.nonempty_alphabetB
  intro σ
  have : Nonempty E := G.nonempty_edge
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : G.toConstraintGraph.unsatEdges σ =
      univ.filter (fun e => ¬ G.π e (f (G.src e)) = g₀ (G.dst e)) := by
    ext e
    simp [Cslib.PCP.ConstraintGraph.mem_unsatEdges, Cslib.PCP.ConstraintGraph.Satisfies,
      toConstraintGraph, σ]
  have hcompl : #(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) +
      #(G.toConstraintGraph.unsatEdges σ) = Fintype.card E := by
    classical
    rw [h1, ← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      ← card_univ]
    congr 1
    ext e
    simp [em]
  rw [Cslib.PCP.ConstraintGraph.unsatFrac, eq_sub_iff_add_eq, ← add_div, div_eq_iff hEpos.ne',
    one_mul]
  exact_mod_cast hcompl

private lemma satFrac_le_one_sub_unsatVal (G : BiRegularProjGame U V E A B) [Nonempty U]
    [Nonempty A] [DecidableEq B] (f : U → A) (g₀ : V → B) :
    (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E ≤
      1 - G.toConstraintGraph.unsatVal := by
  have : Nonempty B := G.nonempty_alphabetB
  let σ : U ⊕ V → A × B :=
    Sum.elim (fun u => (f u, Classical.arbitrary B)) (fun v => (Classical.arbitrary A, g₀ v))
  rw [G.satFrac_eq_one_sub_unsatFrac f g₀]
  exact sub_le_sub_left (G.toConstraintGraph.unsatVal_le σ) 1

private lemma exists_satFrac_eq_one_sub_unsatVal (G : BiRegularProjGame U V E A B) [Nonempty U]
    [Nonempty A] [DecidableEq B] :
    ∃ (f : U → A) (g₀ : V → B),
      (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E =
        1 - G.toConstraintGraph.unsatVal := by
  have : Nonempty B := G.nonempty_alphabetB
  obtain ⟨σ, hσ⟩ := G.toConstraintGraph.exists_unsatFrac_eq_unsatVal
  let f : U → A := fun u => (σ (Sum.inl u)).1
  let g₀ : V → B := fun v => (σ (Sum.inr v)).2
  refine ⟨f, g₀, ?_⟩
  let σ' : U ⊕ V → A × B :=
    Sum.elim (fun u => (f u, Classical.arbitrary B)) (fun v => (Classical.arbitrary A, g₀ v))
  have hsame : G.toConstraintGraph.unsatEdges σ' = G.toConstraintGraph.unsatEdges σ := by
    ext e
    simp [Cslib.PCP.ConstraintGraph.mem_unsatEdges, Cslib.PCP.ConstraintGraph.Satisfies,
      toConstraintGraph, σ', f, g₀]
  have hfrac : G.toConstraintGraph.unsatFrac σ' = G.toConstraintGraph.unsatVal := by
    rw [← hσ, Cslib.PCP.ConstraintGraph.unsatFrac, Cslib.PCP.ConstraintGraph.unsatFrac, hsame]
  rw [G.satFrac_eq_one_sub_unsatFrac f g₀, hfrac]

private lemma avg_opT_ind_eq_satFrac (G : BiRegularProjGame U V E A B) [Fintype U] [DecidableEq B]
    (f : U → A) (g₀ : V → B) :
    (∑ u : U, G.opT (fun x => if x.2 = g₀ x.1 then (1 : ℝ) else 0) u (f u)) / Fintype.card U =
      (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E := by
  rw [G.card_edge_eq_dL_mul, Nat.cast_mul, mul_comm (G.dL : ℝ)]
  simp only [opT, ← sum_div, div_div, mul_comm (G.dL : ℝ)]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := G.src)
    (fun _ _ => mem_univ _)
    (fun e => if G.π e (f (G.src e)) = g₀ (G.dst e) then (1 : ℝ) else 0)
  have hcongr : ∑ u : U, ∑ e ∈ univ.filter (G.src · = u),
        (if G.π e (f u) = g₀ (G.dst e) then (1 : ℝ) else 0) =
      ∑ u : U, ∑ e ∈ univ.filter (G.src · = u),
        (if G.π e (f (G.src e)) = g₀ (G.dst e) then (1 : ℝ) else 0) :=
    sum_congr rfl fun u _ => sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  rw [hcongr, hfib, sum_boole]

/-- Lower bound `val(G) ≤ ‖G‖_{2 → (2, ∞)}` on `Cslib.PCP.ConstraintGraph.unsatVal`. -/
theorem one_sub_unsatVal_le_opNorm (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] :
    1 - G.toConstraintGraph.unsatVal ≤ G.opNorm := by
  classical
  have : Nonempty V := G.nonempty_right
  obtain ⟨f, g₀, hfg⟩ := G.exists_satFrac_eq_one_sub_unsatVal
  let g : V × B → ℝ := fun x => if x.2 = g₀ x.1 then 1 else 0
  have hg : ∀ x, 0 ≤ g x := fun x => by dsimp [g]; split_ifs <;> norm_num
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : norm22Sq g = 1 := by simp [norm22Sq, g, hV]
  have hval_eq : (∑ u : U, G.opT g u (f u)) / Fintype.card U =
      1 - G.toConstraintGraph.unsatVal :=
    (G.avg_opT_ind_eq_satFrac f g₀).trans hfg
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (1 - G.toConstraintGraph.unsatVal) ^ 2 ≤ norm2InfSq (G.opT g) := by
    rw [← hval_eq]
    have hle_sup : ∑ u : U, G.opT g u (f u) ≤ ∑ u : U, univ.sup' univ_nonempty (G.opT g u) :=
      sum_le_sum fun u _ => le_sup' (G.opT g u) (mem_univ (f u))
    have hsum0 : 0 ≤ ∑ u : U, G.opT g u (f u) := sum_nonneg fun u _ => G.opT_nonneg hg u (f u)
    have hsq := sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : U => univ.sup' univ_nonempty (G.opT g u))
    rw [card_univ] at hsq
    rw [norm2InfSq, div_pow, div_le_div_iff₀ (pow_pos hUpos 2) hUpos]
    have h1 := pow_le_pow_left₀ hsum0 hle_sup 2
    calc (∑ u : U, G.opT g u (f u)) ^ 2 * (Fintype.card U : ℝ)
        ≤ ((Fintype.card U : ℝ) * ∑ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2) *
            (Fintype.card U : ℝ) := mul_le_mul_of_nonneg_right (h1.trans hsq) hUpos.le
      _ = (∑ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2) * (Fintype.card U : ℝ) ^ 2 := by
          ring
  exact Real.le_sqrt_of_sq_le
    (hcs.trans (le_csSup G.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩))

end NormBasics

/-! ### Exact Spectral Characterization (`‖G‖² = max_σ (|V| / |U|) λ_max(T_σ T_σᵀ)`) -/

section Spectral

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma assignMatrix_mulVec (G : BiRegularProjGame U V E A B) [Fintype V] [Fintype B]
    [DecidableEq B] (σ : U → A) (g : V × B → ℝ) (u : U) :
    (G.assignMatrix σ *ᵥ g) u = G.opT g u (σ u) := by
  simp only [Matrix.mulVec, dotProduct, assignMatrix, opT, div_mul_eq_mul_div, ← sum_div]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := univ.filter (G.src · = u)) (t := univ)
    (g := fun e : E => (G.dst e, G.π e (σ u))) (fun _ _ => mem_univ _)
    (fun e => g (G.dst e, G.π e (σ u)))
  rw [← hfib]
  refine sum_congr rfl fun ⟨v, b⟩ _ => ?_
  have hfilt : (univ.filter (G.src · = u)).filter (fun e => (G.dst e, G.π e (σ u)) = (v, b)) =
      univ.filter (fun e => G.src e = u ∧ G.dst e = v ∧ G.π e (σ u) = b) := by
    ext e
    simp [Prod.ext_iff]
  rw [hfilt]
  have hconst : ∑ e ∈ univ.filter (fun e => G.src e = u ∧ G.dst e = v ∧ G.π e (σ u) = b),
      g (G.dst e, G.π e (σ u)) =
      ∑ _e ∈ univ.filter (fun e => G.src e = u ∧ G.dst e = v ∧ G.π e (σ u) = b), g (v, b) :=
    sum_congr rfl fun e he => by
      have h := (mem_filter.mp he).2
      rw [h.2.1, h.2.2]
  rw [hconst, sum_const, nsmul_eq_mul]

private lemma assignMatrix_nonneg (G : BiRegularProjGame U V E A B) [DecidableEq B] (σ : U → A)
    (u : U) (vb : V × B) : 0 ≤ G.assignMatrix σ u vb :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma sum_sq_mulVec_eq_quad {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    ∑ i : m, (M *ᵥ x) i ^ 2 = x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
    star_trivial, dotProduct]
  exact sum_congr rfl fun i _ => sq _

private lemma sum_sq_mulVec_le_sup_eigenvalues {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    [DecidableEq n] (M : Matrix m n ℝ) (x : n → ℝ) :
    ∑ i : m, (M *ᵥ x) i ^ 2 ≤
      univ.sup' univ_nonempty (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues *
        ∑ j : n, x j ^ 2 := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hexpand : x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = ∑ k : n, hH.eigenvalues k * (Uᴴ *ᵥ x) k ^ 2 := by
    have h := hH.re_star_dotProduct_cfc_mulVec id x
    rw [cfc_id ℝ _ hH.isSelfAdjoint] at h
    simpa only [U, RCLike.re_to_real, star_trivial, id_eq, Real.norm_eq_abs, sq_abs] using h
  have hparseval : ∑ k : n, (Uᴴ *ᵥ x) k ^ 2 = ∑ j : n, x j ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_mul_abs_self, RCLike.re_to_real, star_trivial, dotProduct,
      sq] using Matrix.sum_norm_sq_isometry_mulVec hUU x
  rw [sum_sq_mulVec_eq_quad, hexpand, ← hparseval, mul_sum]
  exact sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (le_sup' hH.eigenvalues (mem_univ k)) (sq_nonneg _)

private lemma exists_unit_sum_sq_mulVec_eq_sup_eigenvalues {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] [DecidableEq n] (M : Matrix m n ℝ) :
    ∃ x : n → ℝ, (∑ j : n, x j ^ 2) = 1 ∧
      ∑ i : m, (M *ᵥ x) i ^ 2 =
        univ.sup' univ_nonempty (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' univ_nonempty hH.eigenvalues
  let x : n → ℝ := ⇑(hH.eigenvectorBasis k)
  refine ⟨x, ?_, ?_⟩
  · have h1 := hH.eigenvectorBasis.orthonormal.1 k
    rw [← sq_eq_one_iff.mpr (Or.inl h1), EuclideanSpace.norm_sq_eq]
    simp [x]
  · rw [sum_sq_mulVec_eq_quad, hk, hH.eigenvalues_eq k]
    simp [x]

private lemma sup_eigenvalues_conjTranspose_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    univ.sup' univ_nonempty (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues ≤
      univ.sup' univ_nonempty (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues := by
  obtain ⟨x, hx1, hxeq⟩ := exists_unit_sum_sq_mulVec_eq_sup_eigenvalues M
  rw [← hxeq]
  let y : m → ℝ := M *ᵥ x
  rcases eq_or_lt_of_le (sum_nonneg fun i _ => sq_nonneg (y i)) with hy0 | hypos
  · rw [← hy0]
    exact (Matrix.eigenvalues_self_mul_conjTranspose_nonneg M (Classical.arbitrary m)).trans
      (le_sup' _ (mem_univ _))
  · have hcs : (∑ i : m, y i ^ 2) ^ 2 ≤ (∑ j : n, (Mᵀ *ᵥ y) j ^ 2) * (∑ j : n, x j ^ 2) := by
      have hid : ∑ i : m, y i ^ 2 = ∑ j : n, (Mᵀ *ᵥ y) j * x j := by
        have hdot : y ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ y) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        simpa [dotProduct, sq, y] using hdot
      rw [hid]
      exact Finset.sum_mul_sq_le_sq_mul_sq univ (Mᵀ *ᵥ y) x
    rw [hx1, mul_one] at hcs
    have hM := sum_sq_mulVec_le_sup_eigenvalues Mᵀ y
    have hMt : (Mᵀ)ᴴ * Mᵀ = M * Mᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hbound : ∑ j : n, (Mᵀ *ᵥ y) j ^ 2 ≤
        univ.sup' univ_nonempty (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues *
          ∑ i : m, y i ^ 2 := by
      simpa [hMt] using hM
    exact le_of_mul_le_mul_right ((sq (∑ i : m, y i ^ 2)).symm ▸ hcs.trans hbound) hypos

private lemma sup_eigenvalues_mul_conjTranspose_eq {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    univ.sup' univ_nonempty (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues =
      univ.sup' univ_nonempty (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues := by
  refine le_antisymm ?_ (sup_eigenvalues_conjTranspose_mul_le M)
  have h := sup_eigenvalues_conjTranspose_mul_le Mᵀ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma opNormSq_le_sup_eigenvalue (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B] :
    G.opNormSq ≤
      univ.sup' univ_nonempty fun σ : U → A =>
        (Fintype.card V : ℝ) / Fintype.card U *
          univ.sup' univ_nonempty
            (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues := by
  have : Nonempty V := G.nonempty_right
  have : Nonempty B := G.nonempty_alphabetB
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine csSup_le G.opNormSet_nonempty ?_
  rintro _ ⟨g, _, hn, rfl⟩
  have hchoice : ∀ u : U, ∃ a : A, univ.sup' univ_nonempty (G.opT g u) = G.opT g u a := fun u => by
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (G.opT g u)
    exact ⟨a, ha⟩
  choose σ hσ using hchoice
  have hsumg : ∑ vb : V × B, g vb ^ 2 = Fintype.card V := by
    rw [Fintype.sum_prod_type]
    rw [norm22Sq, div_eq_iff hVpos.ne', one_mul] at hn
    exact hn
  have hle : norm2InfSq (G.opT g) ≤
      (Fintype.card V : ℝ) / Fintype.card U *
        univ.sup' univ_nonempty
          (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues := by
    rw [norm2InfSq, sup_eigenvalues_mul_conjTranspose_eq (G.assignMatrix σ)]
    have hrewrite : ∑ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2 =
        ∑ u : U, (G.assignMatrix σ *ᵥ g) u ^ 2 :=
      sum_congr rfl fun u _ => by rw [hσ u, G.assignMatrix_mulVec]
    rw [hrewrite, div_mul_eq_mul_div, mul_comm (Fintype.card V : ℝ)]
    refine div_le_div_of_nonneg_right ?_ hUpos.le
    simpa [hsumg] using sum_sq_mulVec_le_sup_eigenvalues (G.assignMatrix σ) g
  exact hle.trans (le_sup' (fun σ : U → A => (Fintype.card V : ℝ) / Fintype.card U *
    univ.sup' univ_nonempty
      (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues) (mem_univ σ))

private lemma sup_eigenvalue_le_opNormSq (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B] (σ : U → A) :
    (Fintype.card V : ℝ) / Fintype.card U *
      univ.sup' univ_nonempty
        (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues ≤
      G.opNormSq := by
  have : Nonempty V := G.nonempty_right
  have : Nonempty B := G.nonempty_alphabetB
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [sup_eigenvalues_mul_conjTranspose_eq (G.assignMatrix σ)]
  obtain ⟨x, hx1, hxeq⟩ := exists_unit_sum_sq_mulVec_eq_sup_eigenvalues (G.assignMatrix σ)
  let g : V × B → ℝ := fun vb => Real.sqrt (Fintype.card V) * |x vb|
  have hg : ∀ vb, 0 ≤ g vb := fun vb => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hn : norm22Sq g = 1 := by
    have hsum : ∑ v : V, ∑ b : B, x (v, b) ^ 2 = 1 := by
      simpa only [Fintype.sum_prod_type] using hx1
    simp only [norm22Sq, g, mul_pow, Real.sq_sqrt hVpos.le, sq_abs, ← mul_sum, hsum, mul_one,
      div_self hVpos.ne']
  have hpt : ∀ u : U, (Fintype.card V : ℝ) * (G.assignMatrix σ *ᵥ x) u ^ 2 ≤
      (univ.sup' univ_nonempty (G.opT g u)) ^ 2 := fun u => by
    have habs : |(G.assignMatrix σ *ᵥ x) u| ≤ (G.assignMatrix σ *ᵥ (fun vb => |x vb|)) u := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun vb _ => by
        rw [abs_mul, abs_of_nonneg (G.assignMatrix_nonneg σ u vb)])
    have hvec : (G.assignMatrix σ *ᵥ g) u =
        Real.sqrt (Fintype.card V) * (G.assignMatrix σ *ᵥ (fun vb => |x vb|)) u := by
      simp only [Matrix.mulVec, dotProduct, g, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hmul : (Fintype.card V : ℝ) * (G.assignMatrix σ *ᵥ x) u ^ 2 ≤
        (G.assignMatrix σ *ᵥ g) u ^ 2 := by
      rw [hvec, mul_pow, Real.sq_sqrt hVpos.le, ← sq_abs ((G.assignMatrix σ *ᵥ x) u)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2) hVpos.le
    refine hmul.trans ?_
    rw [G.assignMatrix_mulVec]
    exact pow_le_pow_left₀ (G.opT_nonneg hg u (σ u)) (le_sup' (G.opT g u) (mem_univ (σ u))) 2
  have hle : (Fintype.card V : ℝ) / Fintype.card U *
      univ.sup' univ_nonempty
        (Matrix.isHermitian_conjTranspose_mul_self (G.assignMatrix σ)).eigenvalues ≤
      norm2InfSq (G.opT g) := by
    rw [← hxeq, div_mul_eq_mul_div, mul_sum, norm2InfSq]
    exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpt u) hUpos.le
  exact hle.trans (le_csSup G.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩)

/-- **Exact spectral identity**:
`‖G‖_{2 → (2, ∞)}^2 = max_{σ : U → A} (|V| / |U|) · λ_max(T_σ T_σᵀ)`. -/
theorem opNormSq_eq_sup_eigenvalue (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B] :
    G.opNormSq =
      univ.sup' univ_nonempty fun σ : U → A =>
        (Fintype.card V : ℝ) / Fintype.card U *
          univ.sup' univ_nonempty
            (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues :=
  le_antisymm G.opNormSq_le_sup_eigenvalue
    (sup'_le univ_nonempty _ fun σ _ => G.sup_eigenvalue_le_opNormSq σ)

end Spectral

/-! ### Part (2): Exact Tensor Multiplicativity -/

section Multiplicativity

variable {U V E A B : Type*} [Fintype U] [Nonempty U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [Fintype A] [Nonempty A] [Fintype B]

private lemma opNorm_tensor_le (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Nonempty U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).opNorm ≤ G.opNorm * G₂.opNorm := by
  rw [opNorm, opNorm, opNorm, ← Real.sqrt_mul G.opNormSq_nonneg]
  refine Real.sqrt_le_sqrt (csSup_le (G.tensor G₂).opNormSet_nonempty ?_)
  rintro _ ⟨g, hg, hn, rfl⟩
  let gS : V₂ × B₂ → V × B → ℝ := fun x₂ x₁ => g ((x₁.1, x₂.1), (x₁.2, x₂.2))
  let H : U → V₂ × B₂ → ℝ := fun u₁ x₂ => univ.sup' univ_nonempty (G.opT (gS x₂) u₁)
  calc norm2InfSq ((G.tensor G₂).opT g)
      ≤ (∑ u₁ : U, norm2InfSq (G₂.opT (H u₁))) / Fintype.card U := by
        simp only [norm2InfSq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div,
          div_div, mul_comm (Fintype.card U : ℝ)]
        refine div_le_div_of_nonneg_right (sum_le_sum fun u₁ _ => sum_le_sum fun u₂ _ =>
          pow_le_pow_left₀ ((div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)).trans
            (le_sup' ((G.tensor G₂).opT g (u₁, u₂)) (mem_univ (Classical.arbitrary _))))
            (sup'_le univ_nonempty _ fun ⟨a₁, a₂⟩ _ => (by
              rw [opT, tensor, filter_prod_eq, sum_product_right, Nat.cast_mul, ← div_div, sum_div]
              exact div_le_div_of_nonneg_right (sum_le_sum fun e₂ _ => le_sup'
                (G.opT (gS (G₂.dst e₂, G₂.π e₂ a₂)) u₁) (mem_univ a₁)) (Nat.cast_nonneg _) :
              (G.tensor G₂).opT g (u₁, u₂) (a₁, a₂) ≤ G₂.opT (H u₁) u₂ a₂).trans
              (le_sup' _ (mem_univ a₂))) 2) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ (∑ u₁ : U, G₂.opNormSq * norm22Sq (H u₁)) / Fintype.card U :=
        div_le_div_of_nonneg_right (sum_le_sum fun u₁ _ => G₂.norm2InfSq_le_opNormSq_mul fun x₂ =>
          (G.opT_nonneg (fun _ => hg _) u₁ (Classical.arbitrary A)).trans
            (le_sup' (G.opT (gS x₂) u₁) (mem_univ _))) (Nat.cast_nonneg _)
    _ = G₂.opNormSq * ((∑ v₂, ∑ b₂, norm2InfSq (G.opT (gS (v₂, b₂)))) / Fintype.card V₂) := by
        simp only [norm22Sq, norm2InfSq, ← mul_sum, mul_div_assoc, ← sum_div, div_div,
          mul_comm (Fintype.card U : ℝ), H]
        congr 2
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ G₂.opNormSq * ((∑ v₂, ∑ b₂, G.opNormSq * norm22Sq (gS (v₂, b₂))) / Fintype.card V₂) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum
          fun _ _ => G.norm2InfSq_le_opNormSq_mul (fun _ => hg _)) (Nat.cast_nonneg _))
          G₂.opNormSq_nonneg
    _ = G.opNormSq * G₂.opNormSq := by
        rw [mul_comm]
        refine congrArg (· * G₂.opNormSq) ((?_ : _ = G.opNormSq * norm22Sq g).trans
          (by rw [hn, mul_one]))
        simp only [norm22Sq, ← mul_sum, mul_div_assoc, ← sum_div, div_div, Fintype.sum_prod_type,
          Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card V : ℝ)]
        refine congrArg (G.opNormSq * ·) (congrArg (· / _) ?_)
        exact (sum_congr rfl fun _ _ => sum_comm).trans <|
          sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm)

omit [Nonempty U] in
private lemma opNormSet_mul_mem (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ G.opNormSet) (hr₂ : r₂ ∈ G₂.opNormSet) :
    r₁ * r₂ ∈ (G.tensor G₂).opNormSet := by
  obtain ⟨g₁, hg₁, hn₁, rfl⟩ := hr₁
  obtain ⟨g₂, hg₂, hn₂, rfl⟩ := hr₂
  let g : (V × V₂) × (B × B₂) → ℝ := fun x => g₁ (x.1.1, x.2.1) * g₂ (x.1.2, x.2.2)
  refine ⟨g, fun x => mul_nonneg (hg₁ _) (hg₂ _), ?_, ?_⟩
  · have hnorm : norm22Sq g = norm22Sq g₁ * norm22Sq g₂ := by
      simp only [norm22Sq, g, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_pow,
        div_mul_div_comm]
      congr 1
      calc ∑ v₁, ∑ v₂, ∑ b₁, ∑ b₂, g₁ (v₁, b₁) ^ 2 * g₂ (v₂, b₂) ^ 2
          = ∑ v₁, ∑ v₂, (∑ b₁, g₁ (v₁, b₁) ^ 2) * (∑ b₂, g₂ (v₂, b₂) ^ 2) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp_rw [← mul_sum, ← sum_mul]
        _ = (∑ v₁, ∑ b₁, g₁ (v₁, b₁) ^ 2) * (∑ v₂, ∑ b₂, g₂ (v₂, b₂) ^ 2) := by
            simp_rw [← mul_sum, ← sum_mul]
    rw [hnorm, hn₁, hn₂, mul_one]
  · have hop : ∀ u₁ u₂ a₁ a₂,
        (G.tensor G₂).opT g (u₁, u₂) (a₁, a₂) = G.opT g₁ u₁ a₁ * G₂.opT g₂ u₂ a₂ :=
      fun u₁ u₂ a₁ a₂ => by
        rw [opT, opT, opT, tensor, filter_prod_eq, sum_product]
        simp only [g, Nat.cast_mul, div_mul_div_comm]
        congr 1
        simp_rw [← mul_sum, ← sum_mul]
    have hsup : ∀ u₁ u₂,
        univ.sup' univ_nonempty ((G.tensor G₂).opT g (u₁, u₂)) =
          univ.sup' univ_nonempty (G.opT g₁ u₁) * univ.sup' univ_nonempty (G₂.opT g₂ u₂) :=
      fun u₁ u₂ => by
        refine le_antisymm (sup'_le univ_nonempty _ fun ⟨a₁, a₂⟩ _ => ?_) ?_
        · rw [hop]
          exact mul_le_mul (le_sup' (G.opT g₁ u₁) (mem_univ a₁))
            (le_sup' (G₂.opT g₂ u₂) (mem_univ a₂)) (G₂.opT_nonneg hg₂ u₂ a₂)
            ((G.opT_nonneg hg₁ u₁ a₁).trans (le_sup' (G.opT g₁ u₁) (mem_univ a₁)))
        · obtain ⟨a₁, _, ha₁⟩ := exists_mem_eq_sup' univ_nonempty (G.opT g₁ u₁)
          obtain ⟨a₂, _, ha₂⟩ := exists_mem_eq_sup' univ_nonempty (G₂.opT g₂ u₂)
          rw [ha₁, ha₂, ← hop]
          exact le_sup' ((G.tensor G₂).opT g (u₁, u₂)) (mem_univ (a₁, a₂))
    simp only [norm2InfSq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, hsup, mul_pow,
      div_mul_div_comm]
    congr 1
    simp_rw [← mul_sum, ← sum_mul]

private lemma opNorm_tensor_ge (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Nonempty U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    G.opNorm * G₂.opNorm ≤ (G.tensor G₂).opNorm := by
  rw [opNorm, opNorm, opNorm, ← Real.sqrt_mul G.opNormSq_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ r₂ ∈ G₂.opNormSet, G.opNormSq * r₂ ≤ (G.tensor G₂).opNormSq := fun r₂ hr₂ => by
    obtain ⟨g₂, hg₂, hn₂, rfl⟩ := hr₂
    rcases eq_or_lt_of_le (norm2InfSq_nonneg (G₂.opT g₂)) with h0 | hpos
    · rw [← h0, mul_zero]
      exact (G.tensor G₂).opNormSq_nonneg
    · rw [← le_div_iff₀ hpos]
      refine csSup_le G.opNormSet_nonempty fun r₁ hr₁ => (le_div_iff₀ hpos).mpr ?_
      exact le_csSup (G.tensor G₂).bddAbove_opNormSet
        (G.opNormSet_mul_mem G₂ hr₁ ⟨g₂, hg₂, hn₂, rfl⟩)
  rcases eq_or_lt_of_le G.opNormSq_nonneg with h0 | hpos
  · rw [← h0, zero_mul]
    exact (G.tensor G₂).opNormSq_nonneg
  · rw [mul_comm, ← le_div_iff₀ hpos]
    exact csSup_le G₂.opNormSet_nonempty fun r₂ hr₂ =>
      (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact h1 r₂ hr₂)

/-- **Exact tensor multiplicativity**:
`‖G₁ ⊗ G₂‖_{2 → (2, ∞)} = ‖G₁‖_{2 → (2, ∞)} · ‖G₂‖_{2 → (2, ∞)}`. -/
theorem opNorm_tensor_eq (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Nonempty U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).opNorm = G.opNorm * G₂.opNorm :=
  le_antisymm (G.opNorm_tensor_le G₂) (G.opNorm_tensor_ge G₂)

/-- Exact multiplicativity on `(r + 1)`-fold tensor powers. -/
theorem opNorm_tensorPow_eq (G : BiRegularProjGame U V E A B) (r : ℕ) :
    (G.tensorPow r).opNorm = G.opNorm ^ (r + 1) := by
  induction r with
  | zero => simp [tensorPow]
  | succ k ih =>
    rw [tensorPow, G.opNorm_tensor_eq (G.tensorPow k), ih, ← pow_succ']

end Multiplicativity

/-! ### Part (3): Unconditional Dinur–Steurer Single-Shot Contraction & Parallel Repetition -/

section Contraction

private lemma sqrt_one_sub_le {x : ℝ} (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 :=
  Real.sqrt_le_iff.mpr ⟨by linarith only [hx1], by
    have h : (1 - x / 2) ^ 2 - (1 - x) = (x / 2) ^ 2 := by ring
    linarith only [h, sq_nonneg (x / 2)]⟩

private lemma sqrt_avg_sq_add_le {U : Type*} [Fintype U] [Nonempty U] (x y : U → ℝ) :
    Real.sqrt ((∑ u : U, (x u + y u) ^ 2) / Fintype.card U) ≤
      Real.sqrt ((∑ u : U, x u ^ 2) / Fintype.card U) +
        Real.sqrt ((∑ u : U, y u ^ 2) / Fintype.card U) := by
  have hU : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hsx : 0 ≤ ∑ u : U, x u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsy : 0 ≤ ∑ u : U, y u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ u : U, x u * y u ≤
      Real.sqrt ((∑ u : U, x u ^ 2) * (∑ u : U, y u ^ 2)) :=
    Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq univ x y)
  have hsum : ∑ u : U, (x u + y u) ^ 2 =
      (∑ u : U, x u ^ 2) + 2 * (∑ u : U, x u * y u) + (∑ u : U, y u ^ 2) := by
    calc ∑ u : U, (x u + y u) ^ 2
        = ∑ u : U, (x u ^ 2 + 2 * (x u * y u) + y u ^ 2) :=
          sum_congr rfl fun _ _ => by ring
      _ = (∑ u : U, x u ^ 2) + 2 * (∑ u : U, x u * y u) + (∑ u : U, y u ^ 2) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt (div_nonneg hsx hU.le), Real.sq_sqrt (div_nonneg hsy hU.le),
    mul_assoc 2, ← Real.sqrt_mul (div_nonneg hsx hU.le), div_mul_div_comm, ← sq,
    Real.sqrt_div (mul_nonneg hsx hsy), Real.sqrt_sq hU.le, hsum, add_div, add_div]
  have hterm : 2 * (∑ u : U, x u * y u) / Fintype.card U ≤
      2 * (Real.sqrt ((∑ u : U, x u ^ 2) * (∑ u : U, y u ^ 2)) / Fintype.card U) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs hU.le) (by norm_num)
  linarith

private lemma rounding_pointwise {V B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    {p : V × B → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ v : V, ∑ b : B, p (v, b) ^ 2 ≤ 1) :
    ∃ bStar : V → B, ∀ v : V, ∀ b : B,
      p (v, b) ≤ 1 / Real.sqrt 2 +
        (1 - 1 / Real.sqrt 2) * (if b = bStar v then (1 : ℝ) else 0) := by
  have hchoiceB : ∀ v : V, ∃ b : B, ∀ b' : B, p (v, b') ≤ p (v, b) := fun v => by
    obtain ⟨b, _, hb⟩ := exists_mem_eq_sup' univ_nonempty (fun b => p (v, b))
    exact ⟨b, fun b' => by rw [← hb]; exact le_sup' (fun b => p (v, b)) (mem_univ b')⟩
  choose bStar hbStar using hchoiceB
  refine ⟨bStar, fun v b => ?_⟩
  have hθ_pos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hθ_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  by_cases h : b = bStar v
  · simp only [h, ↓reduceIte, mul_one, add_sub_cancel]
    have hsq : p (v, bStar v) ^ 2 ≤ 1 :=
      (single_le_sum (fun b' _ => sq_nonneg (p (v, b'))) (mem_univ (bStar v))).trans (hp1 v)
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (hsq.trans_eq (one_pow 2).symm)
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    have hpair : p (v, b) ^ 2 + p (v, bStar v) ^ 2 ≤ ∑ b' : B, p (v, b') ^ 2 := by
      have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ ({b, bStar v} : Finset B))
        (fun b' _ _ => sq_nonneg (p (v, b')))
      rwa [sum_pair h] at hsum
    have hle_sq : p (v, b) ^ 2 ≤ p (v, bStar v) ^ 2 :=
      pow_le_pow_left₀ (hp0 (v, b)) (hbStar v b) 2
    have hsq : p (v, b) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by linarith [hp1 v, hθ_sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero hθ_pos.le hsq

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma avgB_pythagoras (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] (w : V → ℝ) :
    let μ := (∑ v : V, w v) / Fintype.card V
    (∑ u : U, (G.avgB w u) ^ 2) / Fintype.card U =
      μ ^ 2 + (∑ u : U, (G.avgB (fun v => w v - μ) u) ^ 2) / Fintype.card U := by
  have : Nonempty V := G.nonempty_right
  intro μ
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_perp : ∑ v : V, (w v - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hVpos.ne', sub_self]
  have havg_split : ∀ u : U, G.avgB w u = μ + G.avgB (fun v => w v - μ) u := fun u => by
    have : G.avgB w u - G.avgB (fun v => w v - μ) u = G.avgB (fun _ => μ) u := by
      simp only [avgB, ← sub_div, ← sum_sub_distrib, sub_sub_cancel]
    rw [G.avgB_const] at this
    linarith
  have hsum_avg : ∑ u : U, G.avgB (fun v => w v - μ) u = 0 := by
    have h := G.avgB_expect (fun v => w v - μ)
    rw [hsum_perp, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right hUpos.ne'
  have hexp : ∑ u : U, (G.avgB w u) ^ 2 =
      Fintype.card U * μ ^ 2 + 2 * μ * (∑ u : U, G.avgB (fun v => w v - μ) u) +
        ∑ u : U, (G.avgB (fun v => w v - μ) u) ^ 2 := by
    calc ∑ u : U, (G.avgB w u) ^ 2
        = ∑ u : U, (μ ^ 2 + 2 * μ * G.avgB (fun v => w v - μ) u +
            (G.avgB (fun v => w v - μ) u) ^ 2) :=
          sum_congr rfl fun u _ => by rw [havg_split u]; ring
      _ = Fintype.card U * μ ^ 2 + 2 * μ * (∑ u : U, G.avgB (fun v => w v - μ) u) +
            ∑ u : U, (G.avgB (fun v => w v - μ) u) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [hexp, hsum_avg, mul_zero, add_zero, add_div, mul_div_cancel_left₀ _ hUpos.ne']

private lemma rowNorm_l2Sq_eq_one {V B : Type*} [Fintype V] [Fintype B] {g : V × B → ℝ}
    (hn : norm22Sq g = 1) :
    (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2) ^ 2) / Fintype.card V = 1 := by
  have hsq : ∀ v, Real.sqrt (∑ b : B, g (v, b) ^ 2) ^ 2 = ∑ b : B, g (v, b) ^ 2 :=
    fun v => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  unfold norm22Sq at hn
  simpa only [hsq] using hn

private lemma case_small_mean (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {δ lam : ℝ}
    (hδ0 : 0 < δ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hspec : G.Sigma2Le lam) {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x) (hn : norm22Sq g = 1)
    (hμ : (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2)) / Fintype.card V ≤ 1 - δ ^ 2 / 128) :
    Real.sqrt (norm2InfSq (G.opT g)) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  have : Nonempty V := G.nonempty_right
  let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
  let μ : ℝ := (∑ v : V, w v) / Fintype.card V
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hw2 : (∑ v : V, w v ^ 2) / Fintype.card V = 1 := rowNorm_l2Sq_eq_one hn
  have hμ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hVpos.le
  have hμ_le : μ ≤ 1 - δ ^ 2 / 128 := hμ
  have hsum_perp : ∑ v : V, (w v - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hVpos.ne', sub_self]
  have hperp2 : (∑ v : V, (w v - μ) ^ 2) / Fintype.card V = 1 - μ ^ 2 := by
    have hexp : ∑ v : V, (w v - μ) ^ 2 =
        (∑ v : V, w v ^ 2) - 2 * μ * (∑ v : V, w v) + Fintype.card V * μ ^ 2 := by
      calc ∑ v : V, (w v - μ) ^ 2
          = ∑ v : V, (w v ^ 2 - 2 * μ * w v + μ ^ 2) := sum_congr rfl fun _ _ => by ring
        _ = (∑ v : V, w v ^ 2) - 2 * μ * (∑ v : V, w v) + Fintype.card V * μ ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have hsumw : ∑ v : V, w v = Fintype.card V * μ := by rw [mul_div_cancel₀ _ hVpos.ne']
    rw [hexp, hsumw, add_div, sub_div, hw2, mul_div_cancel_left₀ _ hVpos.ne']
    field_simp [hVpos.ne']
    ring
  have h1ml0 : 0 ≤ 1 - lam ^ 2 :=
    sub_nonneg.mpr ((pow_le_pow_left₀ hlam0 hlam1.le 2).trans_eq (one_pow 2))
  have h1ml1 : 1 - lam ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg lam)
  have hd0 : 0 ≤ δ ^ 2 / 128 := by positivity
  have hd1 : δ ^ 2 / 128 ≤ 1 := by linarith only [hμ0, hμ_le]
  have hnorm_le : norm2InfSq (G.opT g) ≤ 1 - (1 - lam ^ 2) * (δ ^ 2 / 128) := by
    have hpt : ∀ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2 ≤ (G.avgB w u) ^ 2 := fun u =>
      pow_le_pow_left₀ ((G.opT_nonneg hg u (Classical.arbitrary A)).trans
        (le_sup' (G.opT g u) (mem_univ _)))
        (sup'_le univ_nonempty _ fun a _ => G.opT_le_avgB_rowNorm g u a) 2
    have h1 : norm2InfSq (G.opT g) ≤ (∑ u : U, (G.avgB w u) ^ 2) / Fintype.card U :=
      div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpt u) hUpos.le
    have hpyth := G.avgB_pythagoras w
    have h2 := hspec (fun v => w v - μ) hsum_perp
    rw [hperp2] at h2
    have hμsq : μ ^ 2 ≤ μ := by
      rw [sq]
      exact mul_le_of_le_one_left hμ0 (by linarith only [hμ_le, hd0])
    have h1mμ : δ ^ 2 / 128 ≤ 1 - μ ^ 2 := by linarith only [hμ_le, hμsq]
    have hmul := mul_le_mul_of_nonneg_left h1mμ h1ml0
    have hid : μ ^ 2 + lam ^ 2 * (1 - μ ^ 2) = 1 - (1 - lam ^ 2) * (1 - μ ^ 2) := by ring
    linarith only [h1, hpyth, h2, hmul, hid]
  calc Real.sqrt (norm2InfSq (G.opT g))
      ≤ Real.sqrt (1 - (1 - lam ^ 2) * (δ ^ 2 / 128)) := Real.sqrt_le_sqrt hnorm_le
    _ ≤ 1 - (1 - lam ^ 2) * (δ ^ 2 / 128) / 2 :=
        sqrt_one_sub_le ((mul_le_mul h1ml1 hd1 hd0 zero_le_one).trans_eq (one_mul 1))
    _ = 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by ring

private lemma opT_rounding_sq_le (G : BiRegularProjGame U V E A B) [Fintype A] [Nonempty A]
    [DecidableEq B] {p : V × B → ℝ} (hp0 : ∀ x, 0 ≤ p x) (bStar : V → B)
    (hp_bound : ∀ v b, p (v, b) ≤ 1 / Real.sqrt 2 +
      (1 - 1 / Real.sqrt 2) * (if b = bStar v then (1 : ℝ) else 0)) (u : U) :
    (univ.sup' univ_nonempty (G.opT p u)) ^ 2 ≤
      1 / 2 + 1 / 2 *
        univ.sup' univ_nonempty (G.opT (fun x => if x.2 = bStar x.1 then (1 : ℝ) else 0) u) := by
  let θ : ℝ := 1 / Real.sqrt 2
  have hθ_sq : θ ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg 2)
  let indOp : A → ℝ := G.opT (fun x => if x.2 = bStar x.1 then (1 : ℝ) else 0) u
  let X : ℝ := univ.sup' univ_nonempty indOp
  have hX0 : 0 ≤ X :=
    (G.opT_nonneg (fun _ => by split_ifs <;> norm_num) u (Classical.arbitrary A)).trans
      (le_sup' indOp (mem_univ _))
  have hX1 : X ≤ 1 := sup'_le univ_nonempty _ fun a _ => by
    dsimp only [indOp]
    rw [opT, div_le_one (Nat.cast_pos.mpr G.hpos.1)]
    calc ∑ e ∈ univ.filter (G.src · = u), (if G.π e a = bStar (G.dst e) then (1 : ℝ) else 0)
        ≤ ∑ _e ∈ univ.filter (G.src · = u), (1 : ℝ) :=
          sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = G.dL := by rw [sum_const, G.reg.1 u, nsmul_eq_mul, mul_one]
  have hsup_le : univ.sup' univ_nonempty (G.opT p u) ≤ θ + (1 - θ) * X :=
    sup'_le univ_nonempty _ fun a _ => by
      have hstep : G.opT p u a ≤ G.avgB (fun _ => θ) u + (1 - θ) * indOp a := by
        dsimp only [indOp]
        rw [opT, opT, avgB, ← mul_div_assoc, mul_sum, ← add_div, ← sum_add_distrib]
        exact div_le_div_of_nonneg_right
          (sum_le_sum fun e _ => hp_bound (G.dst e) (G.π e a)) (Nat.cast_nonneg _)
      rw [G.avgB_const] at hstep
      exact hstep.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_sup' indOp (mem_univ a)) (by linarith)) θ)
  have h1 : (univ.sup' univ_nonempty (G.opT p u)) ^ 2 ≤ (θ + (1 - θ) * X) ^ 2 :=
    pow_le_pow_left₀ ((G.opT_nonneg hp0 u (Classical.arbitrary A)).trans
      (le_sup' (G.opT p u) (mem_univ _))) hsup_le 2
  have hXsq : X ^ 2 ≤ X := by
    rw [sq]
    exact mul_le_of_le_one_left hX0 hX1
  have h2 : (θ + (1 - θ) * X) ^ 2 = θ ^ 2 + 2 * θ * (1 - θ) * X + (1 - θ) ^ 2 * X ^ 2 := by ring
  have hm := mul_le_mul_of_nonneg_left hXsq (sq_nonneg (1 - θ))
  have hid : θ ^ 2 + 2 * θ * (1 - θ) * X + (1 - θ) ^ 2 * X = 1 / 2 + 1 / 2 * X := by
    linear_combination (1 - X) * hθ_sq
  linarith only [h1, h2, hm, hid]

private lemma norm2InfSq_rounding_le (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype A] [Nonempty A] [Fintype B] {δ : ℝ} (hval : δ ≤ G.toConstraintGraph.unsatVal)
    {p : V × B → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ v : V, ∑ b : B, p (v, b) ^ 2 ≤ 1) :
    norm2InfSq (G.opT p) ≤ 1 - δ / 2 := by
  classical
  have : Nonempty B := G.nonempty_alphabetB
  obtain ⟨bStar, hp_bound⟩ := rounding_pointwise hp0 hp1
  let indOp : U → A → ℝ := G.opT (fun x => if x.2 = bStar x.1 then (1 : ℝ) else 0)
  let X : U → ℝ := fun u => univ.sup' univ_nonempty (indOp u)
  have hchoiceA : ∀ u : U, ∃ a : A, X u = indOp u a := fun u => by
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (indOp u)
    exact ⟨a, ha⟩
  choose aStar haStar using hchoiceA
  have havgX : (∑ u : U, X u) / Fintype.card U ≤ 1 - δ := by
    rw [show (∑ u : U, X u) / Fintype.card U =
        (#(univ.filter fun e => G.π e (aStar (G.src e)) = bStar (G.dst e)) : ℝ) / Fintype.card E
      from by simpa only [haStar, indOp] using G.avg_opT_ind_eq_satFrac aStar bStar]
    exact (G.satFrac_le_one_sub_unsatVal aStar bStar).trans (sub_le_sub_left hval 1)
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  calc norm2InfSq (G.opT p)
      ≤ (∑ u : U, (1 / 2 + 1 / 2 * X u)) / Fintype.card U :=
        div_le_div_of_nonneg_right
          (sum_le_sum fun u _ => G.opT_rounding_sq_le hp0 bStar hp_bound u) hUpos.le
    _ = 1 / 2 + 1 / 2 * ((∑ u : U, X u) / Fintype.card U) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, add_div,
          mul_div_cancel_left₀ _ hUpos.ne', mul_div_assoc]
    _ ≤ 1 / 2 + 1 / 2 * (1 - δ) := by linarith
    _ = 1 - δ / 2 := by ring

private lemma case_large_mean_decomp (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype A] [Nonempty A] [Fintype B] {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x) :
    let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
    let p : V × B → ℝ := fun x => if w x.1 = 0 then 0 else g x / w x.1
    (∀ x, 0 ≤ p x) ∧ (∀ v, ∑ b : B, p (v, b) ^ 2 ≤ 1) ∧
      Real.sqrt (norm2InfSq (G.opT g)) ≤
        Real.sqrt (norm2InfSq (G.opT p)) +
          Real.sqrt ((∑ u : U, (G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U) := by
  intro w p
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    dsimp [p]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hg x) (Real.sqrt_nonneg _)
  have hp1 : ∀ v : V, ∑ b : B, p (v, b) ^ 2 ≤ 1 := fun v => by
    by_cases hw : w v = 0
    · simp [p, hw]
    · simp only [p, hw, ↓reduceIte, div_pow, ← sum_div]
      rw [div_le_one (pow_pos (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)) 2),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have hp_le_one : ∀ x, p x ≤ 1 := fun ⟨v, b⟩ => by
    have hsq : p (v, b) ^ 2 ≤ 1 :=
      (single_le_sum (fun b' _ => sq_nonneg (p (v, b'))) (mem_univ b)).trans (hp1 v)
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (hsq.trans_eq (one_pow 2).symm)
  have hg_diff : ∀ x : V × B, g x ≤ p x + |w x.1 - 1| := fun ⟨v, b⟩ => by
    by_cases hw : w v = 0
    · have hsum0 : ∑ b' : B, g (v, b') ^ 2 = 0 :=
        (Real.sqrt_eq_zero (sum_nonneg fun _ _ => sq_nonneg _)).mp hw
      have hgb : g (v, b) = 0 := sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun b' _ => sq_nonneg (g (v, b'))).mp hsum0 b (mem_univ b))
      simp [p, hw, hgb]
    · have hgw : g (v, b) = w v * p (v, b) := by simp [p, hw, mul_div_cancel₀ _ hw]
      have h2 : (w v - 1) * p (v, b) ≤ |w v - 1| * 1 :=
        mul_le_mul (le_abs_self _) (hp_le_one (v, b)) (hp0 (v, b)) (abs_nonneg _)
      linarith
  have hsup_split : ∀ u : U, univ.sup' univ_nonempty (G.opT g u) ≤
      univ.sup' univ_nonempty (G.opT p u) + G.avgB (fun v => |w v - 1|) u := fun u =>
    sup'_le univ_nonempty _ fun a _ => by
      have hlin : G.opT g u a ≤ G.opT p u a + G.avgB (fun v => |w v - 1|) u := by
        simp only [opT, avgB, ← add_div, ← sum_add_distrib]
        exact div_le_div_of_nonneg_right
          (sum_le_sum fun e _ => hg_diff (G.dst e, G.π e a)) (Nat.cast_nonneg _)
      exact hlin.trans (add_le_add_left (le_sup' (G.opT p u) (mem_univ a)) _)
  refine ⟨hp0, hp1, ?_⟩
  have hle : norm2InfSq (G.opT g) ≤
      (∑ u : U, (univ.sup' univ_nonempty (G.opT p u) +
        G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U :=
    div_le_div_of_nonneg_right (sum_le_sum fun u _ =>
      pow_le_pow_left₀ ((G.opT_nonneg hg u (Classical.arbitrary A)).trans
        (le_sup' (G.opT g u) (mem_univ _))) (hsup_split u) 2) (Nat.cast_nonneg _)
  exact (Real.sqrt_le_sqrt hle).trans (sqrt_avg_sq_add_le
    (fun u => univ.sup' univ_nonempty (G.opT p u))
    (fun u => G.avgB (fun v => |w v - 1|) u))

private lemma case_large_mean (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {δ lam : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hval : δ ≤ G.toConstraintGraph.unsatVal)
    {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x) (hn : norm22Sq g = 1)
    (hμ : 1 - δ ^ 2 / 128 < (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2)) / Fintype.card V) :
    Real.sqrt (norm2InfSq (G.opT g)) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  have : Nonempty V := G.nonempty_right
  let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
  let μ : ℝ := (∑ v : V, w v) / Fintype.card V
  let p : V × B → ℝ := fun x => if w x.1 = 0 then 0 else g x / w x.1
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hp0, hp1, htri⟩ := G.case_large_mean_decomp hg
  have hp_norm : Real.sqrt (norm2InfSq (G.opT p)) ≤ 1 - δ / 4 := by
    calc Real.sqrt (norm2InfSq (G.opT p))
        ≤ Real.sqrt (1 - δ / 2) := Real.sqrt_le_sqrt (G.norm2InfSq_rounding_le hval hp0 hp1)
      _ ≤ 1 - (δ / 2) / 2 := sqrt_one_sub_le (by linarith)
      _ = 1 - δ / 4 := by ring
  have herr_sq : (∑ v : V, |w v - 1| ^ 2) / Fintype.card V = 2 * (1 - μ) := by
    have hw2 : (∑ v : V, w v ^ 2) / Fintype.card V = 1 := rowNorm_l2Sq_eq_one hn
    have hexp : ∑ v : V, |w v - 1| ^ 2 =
        (∑ v : V, w v ^ 2) - 2 * (∑ v : V, w v) + Fintype.card V := by
      calc ∑ v : V, |w v - 1| ^ 2
          = ∑ v : V, (w v ^ 2 - 2 * w v + 1) := sum_congr rfl fun _ _ => by rw [sq_abs]; ring
        _ = (∑ v : V, w v ^ 2) - 2 * (∑ v : V, w v) + Fintype.card V := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
              mul_one]
    rw [hexp, add_div, sub_div, hw2, div_self hVpos.ne', mul_div_assoc]
    change 1 - 2 * μ + 1 = 2 * (1 - μ)
    ring
  have herr : Real.sqrt ((∑ u : U, (G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U) ≤
      δ / 8 := by
    have h1 := G.avgB_contraction (fun v => |w v - 1|)
    rw [herr_sq] at h1
    have hμ' : 1 - δ ^ 2 / 128 < μ := hμ
    have h2 : 2 * (1 - μ) ≤ (δ / 8) ^ 2 := by linarith
    calc Real.sqrt ((∑ u : U, (G.avgB (fun v => |w v - 1|) u) ^ 2) / Fintype.card U)
        ≤ Real.sqrt ((δ / 8) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
      _ = δ / 8 := Real.sqrt_sq (by linarith)
  have hfinal : 1 - δ / 4 + δ / 8 ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
    have hδsq : δ ^ 2 ≤ δ := by
      rw [sq]
      exact mul_le_of_le_one_left hδ0.le hδ1
    have hprod : (1 - lam ^ 2) * δ ^ 2 ≤ δ :=
      (mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg lam)) (sq_nonneg δ)).trans
        (by rwa [one_mul])
    linarith only [hprod, hδ0]
  linarith

/-- **Unconditional Dinur–Steurer single-shot contraction**: if `val(G) ≤ 1 - δ` (`0 ≤ δ`) and
`σ₂(B_G) ≤ lam`, then `‖G‖_{2 → (2, ∞)} ≤ 1 - (1 - lam²) δ² / 256`. -/
theorem opNorm_le_of_unsatVal_sigma2 (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hval : δ ≤ G.toConstraintGraph.unsatVal) (hspec : G.Sigma2Le lam) :
    G.opNorm ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  have hδ1 : δ ≤ 1 := hval.trans G.toConstraintGraph.unsatVal_le_one
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · simpa using G.opNorm_le_one
  by_cases hlam : 1 ≤ lam ^ 2
  · have hge : (1 : ℝ) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
      have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam) (sq_nonneg δ)
      linarith only [hnp]
    exact G.opNorm_le_one.trans hge
  · have hlamlt : |lam| < 1 := by
      by_contra! h1
      refine hlam ?_
      rw [← sq_abs, ← one_pow 2]
      exact pow_le_pow_left₀ zero_le_one h1 2
    have hspec' : G.Sigma2Le |lam| := fun h hh => by simpa [sq_abs] using hspec h hh
    have hc0 : 0 ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
      have hprod := mul_le_mul (sub_le_self 1 (sq_nonneg lam))
        ((pow_le_pow_left₀ hδ0 hδ1 2).trans_eq (one_pow 2)) (sq_nonneg δ) zero_le_one
      linarith only [hprod, hδ0]
    rw [opNorm]
    refine Real.sqrt_le_iff.mpr ⟨hc0, csSup_le G.opNormSet_nonempty ?_⟩
    rintro _ ⟨g, hg, hn, rfl⟩
    have hsqrt : Real.sqrt (norm2InfSq (G.opT g)) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
      by_cases hμ : (∑ v : V, Real.sqrt (∑ b : B, g (v, b) ^ 2)) / Fintype.card V ≤ 1 - δ ^ 2 / 128
      · simpa only [sq_abs] using G.case_small_mean hδpos (abs_nonneg lam) hlamlt hspec' hg hn hμ
      · exact G.case_large_mean hδpos hδ1 hval hg hn (lt_of_not_ge hμ)
    calc norm2InfSq (G.opT g)
        = (Real.sqrt (norm2InfSq (G.opT g))) ^ 2 := (Real.sq_sqrt (norm2InfSq_nonneg _)).symm
      _ ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- **Unconditional analytical parallel repetition on `Cslib.PCP.ConstraintGraph.unsatVal`**:
for every bi-regular 2-query projection game `G` (allowing parallel edges) with `0 ≤ δ ≤ unsatVal`
and `σ₂(B_G) ≤ lam`, the `(r + 1)`-fold tensor power has value at most
`(1 - (1 - lam²) δ² / 256)^(r + 1)`. -/
theorem one_sub_unsatVal_tensorPow_le (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Finite A] [Nonempty A] [Finite B] {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hval : δ ≤ G.toConstraintGraph.unsatVal) (hspec : G.Sigma2Le lam) (r : ℕ) :
    1 - (G.tensorPow r).toConstraintGraph.unsatVal ≤
      (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ (r + 1) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  calc 1 - (G.tensorPow r).toConstraintGraph.unsatVal
      ≤ (G.tensorPow r).opNorm := (G.tensorPow r).one_sub_unsatVal_le_opNorm
    _ = G.opNorm ^ (r + 1) := G.opNorm_tensorPow_eq r
    _ ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ (r + 1) :=
        pow_le_pow_left₀ G.opNorm_nonneg (G.opNorm_le_of_unsatVal_sigma2 hδ0 hval hspec) (r + 1)

end Contraction

/-! ### Canonical Bridge to `Cslib.PCP.TwoProverGame` and `IsProjectionGame` -/

section TwoProverBridge

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

/-- `G.toTwoProverGame` is a projection game in the canonical sense of
`Cslib.PCP.ParallelRepetition.IsProjectionGame` if and only if parallel edges carry identical
projections. -/
theorem isProjectionGame_toTwoProverGame_iff (G : BiRegularProjGame U V E A B) [Nonempty E] :
    IsProjectionGame G.toTwoProverGame ↔
      ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → G.π e₁ = G.π e₂ := by
  constructor
  · intro hproj e₁ e₂ hs hd
    funext a
    exact hproj (G.src e₁) (G.dst e₁) a (G.π e₁ a) (G.π e₂ a)
      ⟨e₁, rfl, rfl, rfl⟩ ⟨e₂, hs.symm, hd.symm, rfl⟩
  · rintro hcons u v a b₁ b₂ ⟨e₁, hs₁, hd₁, hp₁⟩ ⟨e₂, hs₂, hd₂, hp₂⟩
    have hπ := hcons e₁ e₂ (hs₁.trans hs₂.symm) (hd₁.trans hd₂.symm)
    rw [← hp₁, hπ, hp₂]

private lemma winProb_toTwoProverGame_eq (G : BiRegularProjGame U V E A B) [Nonempty E]
    [DecidableEq B] (hproj : IsProjectionGame G.toTwoProverGame) (f : U → A) (g₀ : V → B) :
    G.toTwoProverGame.winProb f g₀ =
      (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E := by
  have hcons := G.isProjectionGame_toTwoProverGame_iff.mp hproj
  rw [Cslib.PCP.TwoProverGame.winProb, toTwoProverGame, PMF.toOuterMeasure_map_apply]
  have hset : (fun e : E => (G.src e, G.dst e)) ⁻¹'
      {q | ∃ e : E, G.src e = q.1 ∧ G.dst e = q.2 ∧ G.π e (f q.1) = g₀ q.2} =
      {e : E | G.π e (f (G.src e)) = g₀ (G.dst e)} := by
    ext e
    constructor
    · rintro ⟨e', hs, hd, hp⟩
      rwa [hcons e' e hs hd] at hp
    · intro hp
      exact ⟨e, rfl, rfl, hp⟩
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  rfl

/-- When `G.toTwoProverGame` is a projection game (consistent projections on parallel edges),
`G.toTwoProverGame.value = 1 - unsatVal`. -/
theorem value_toTwoProverGame_eq (G : BiRegularProjGame U V E A B) [Nonempty E] [Nonempty A]
    (hproj : IsProjectionGame G.toTwoProverGame) :
    G.toTwoProverGame.value = 1 - G.toConstraintGraph.unsatVal := by
  classical
  have : Nonempty U := ⟨G.src (Classical.arbitrary E)⟩
  have : Nonempty B := G.nonempty_alphabetB
  have hbdd_in : ∀ ha : U → A, BddAbove (Set.range (G.toTwoProverGame.winProb ha)) := fun ha =>
    ⟨1, Set.forall_mem_range.mpr fun hb => G.toTwoProverGame.winProb_le_one ha hb⟩
  have hbdd_out : BddAbove (Set.range fun ha : U → A => ⨆ hb : V → B,
      G.toTwoProverGame.winProb ha hb) :=
    ⟨1, Set.forall_mem_range.mpr fun ha =>
      ciSup_le fun hb => G.toTwoProverGame.winProb_le_one ha hb⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun f => ciSup_le fun g₀ => ?_
    rw [G.winProb_toTwoProverGame_eq hproj]
    exact G.satFrac_le_one_sub_unsatVal f g₀
  · obtain ⟨f, g₀, hfg⟩ := G.exists_satFrac_eq_one_sub_unsatVal
    rw [← hfg, ← G.winProb_toTwoProverGame_eq hproj]
    exact (le_ciSup (hbdd_in f) g₀).trans (le_ciSup hbdd_out f)

private def powTEquivFin.{u} (α : Type u) : ∀ r : ℕ, PowT α r ≃ (Fin (r + 1) → α)
  | 0 =>
    { toFun := fun a _ => a
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
  | r + 1 =>
    { toFun := fun p => Fin.cons p.1 (powTEquivFin α r p.2)
      invFun := fun f => (f 0, (powTEquivFin α r).symm (Fin.tail f))
      left_inv := fun ⟨a, rest⟩ => by simp
      right_inv := fun f => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.tail] }

private lemma tensorPow_cons (G : BiRegularProjGame U V E A B)
    (hcons : ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → G.π e₁ = G.π e₂) :
    ∀ r : ℕ, ∀ e₁ e₂ : PowT E r,
      (G.tensorPow r).src e₁ = (G.tensorPow r).src e₂ →
      (G.tensorPow r).dst e₁ = (G.tensorPow r).dst e₂ →
      (G.tensorPow r).π e₁ = (G.tensorPow r).π e₂
  | 0, e₁, e₂, hs, hd => hcons e₁ e₂ hs hd
  | r + 1, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hs, hd => by
    simp only [tensorPow, tensor, Prod.mk.injEq] at hs hd ⊢
    ext ⟨x₁, x₂⟩
    · exact congrFun (hcons a₁ a₂ hs.1 hd.1) x₁
    · exact congrFun (tensorPow_cons G hcons r b₁ b₂ hs.2 hd.2) x₂

private lemma powTEquivFin_tensorPow_src (G : BiRegularProjGame U V E A B) (r : ℕ)
    (e : PowT E r) (i : Fin (r + 1)) :
    powTEquivFin U r ((G.tensorPow r).src e) i = G.src (powTEquivFin E r e i) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    refine Fin.cases rfl (fun j => ?_) i
    simpa [powTEquivFin, tensorPow, tensor] using ih er j

private lemma powTEquivFin_tensorPow_dst (G : BiRegularProjGame U V E A B) (r : ℕ)
    (e : PowT E r) (i : Fin (r + 1)) :
    powTEquivFin V r ((G.tensorPow r).dst e) i = G.dst (powTEquivFin E r e i) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    refine Fin.cases rfl (fun j => ?_) i
    simpa [powTEquivFin, tensorPow, tensor] using ih er j

private lemma powTEquivFin_tensorPow_π (G : BiRegularProjGame U V E A B) (r : ℕ)
    (e : PowT E r) (a : PowT A r) (i : Fin (r + 1)) :
    powTEquivFin B r ((G.tensorPow r).π e a) i =
      G.π (powTEquivFin E r e i) (powTEquivFin A r a i) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    rcases a with ⟨a₀, ar⟩
    refine Fin.cases rfl (fun j => ?_) i
    simpa [powTEquivFin, tensorPow, tensor] using ih er ar j

private lemma winProb_pow_succ_eq (G : BiRegularProjGame U V E A B) [Finite U] [Finite V]
    [Nonempty E] (hproj : IsProjectionGame G.toTwoProverGame) (r : ℕ)
    (ha : (Fin (r + 1) → U) → Fin (r + 1) → A) (hb : (Fin (r + 1) → V) → Fin (r + 1) → B) :
    (G.toTwoProverGame.pow (r + 1)).winProb ha hb =
      (G.tensorPow r).toTwoProverGame.winProb
        (fun u => (powTEquivFin A r).symm (ha (powTEquivFin U r u)))
        (fun v => (powTEquivFin B r).symm (hb (powTEquivFin V r v))) := by
  classical
  have hcons := G.isProjectionGame_toTwoProverGame_iff.mp hproj
  have hprojr : IsProjectionGame (G.tensorPow r).toTwoProverGame :=
    (G.tensorPow r).isProjectionGame_toTwoProverGame_iff.mpr (tensorPow_cons G hcons r)
  let eU := powTEquivFin U r
  let eV := powTEquivFin V r
  let eE := powTEquivFin E r
  let eA := powTEquivFin A r
  let eB := powTEquivFin B r
  have hq : (G.toTwoProverGame.pow (r + 1)).questions =
      (Cslib.Probability.PMF.uniformOfFintype (PowT E r)).map
        (fun e => (eU ((G.tensorPow r).src e), eV ((G.tensorPow r).dst e))) := by
    rw [Cslib.PCP.TwoProverGame.pow, toTwoProverGame, Cslib.Probability.PMF.pi_map,
      Cslib.Probability.PMF.pi_uniformOfFintype,
      ← Cslib.Probability.PMF.uniformOfFintype_map_equiv eE,
      PMF.map_comp, PMF.map_comp]
    dsimp only
    congr 1
    funext e
    refine Prod.ext (funext fun i => (G.powTEquivFin_tensorPow_src r e i).symm)
      (funext fun i => (G.powTEquivFin_tensorPow_dst r e i).symm)
  rw [Cslib.PCP.TwoProverGame.winProb, hq, PMF.toOuterMeasure_map_apply,
    (G.tensorPow r).winProb_toTwoProverGame_eq hprojr]
  have hset : (fun e : PowT E r => (eU ((G.tensorPow r).src e), eV ((G.tensorPow r).dst e))) ⁻¹'
      {q | (G.toTwoProverGame.pow (r + 1)).accepts q.1 q.2 (ha q.1) (hb q.2)} =
      {e : PowT E r | (G.tensorPow r).π e (eA.symm (ha (eU ((G.tensorPow r).src e)))) =
        eB.symm (hb (eV ((G.tensorPow r).dst e)))} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Cslib.PCP.TwoProverGame.pow, toTwoProverGame]
    constructor
    · intro hall
      apply eB.injective
      funext i
      obtain ⟨e', hs, hd, hp⟩ := hall i
      rw [G.powTEquivFin_tensorPow_src r e i] at hs
      rw [G.powTEquivFin_tensorPow_dst r e i] at hd
      rw [G.powTEquivFin_tensorPow_π r e, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← hcons e' (eE e i) hs hd, hp]
    · intro h i
      refine ⟨eE e i, (G.powTEquivFin_tensorPow_src r e i).symm,
        (G.powTEquivFin_tensorPow_dst r e i).symm, ?_⟩
      have hi := congrArg (fun b => eB b i) h
      simpa [eA, eB, G.powTEquivFin_tensorPow_π r e] using hi
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  rfl

private lemma value_pow_succ_toTwoProverGame_eq (G : BiRegularProjGame U V E A B) [Finite U]
    [Finite V] [Nonempty E] [Finite A] [Nonempty A] [Finite B]
    (hproj : IsProjectionGame G.toTwoProverGame) (r : ℕ) :
    (G.toTwoProverGame.pow (r + 1)).value = 1 - (G.tensorPow r).toConstraintGraph.unsatVal := by
  have : Nonempty U := ⟨G.src (Classical.arbitrary E)⟩
  have : Nonempty B := G.nonempty_alphabetB
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hcons := G.isProjectionGame_toTwoProverGame_iff.mp hproj
  have hprojr : IsProjectionGame (G.tensorPow r).toTwoProverGame :=
    (G.tensorPow r).isProjectionGame_toTwoProverGame_iff.mpr (tensorPow_cons G hcons r)
  rw [← (G.tensorPow r).value_toTwoProverGame_eq hprojr]
  refine le_antisymm ?_ ?_
  · obtain ⟨ha, hb, h⟩ := (G.toTwoProverGame.pow (r + 1)).exists_winProb_eq_value
    rw [← h, G.winProb_pow_succ_eq hproj r ha hb]
    exact (G.tensorPow r).toTwoProverGame.winProb_le_value _ _
  · obtain ⟨ha, hb, h⟩ := (G.tensorPow r).toTwoProverGame.exists_winProb_eq_value
    let ha' := fun u => powTEquivFin A r (ha ((powTEquivFin U r).symm u))
    let hb' := fun v => powTEquivFin B r (hb ((powTEquivFin V r).symm v))
    have hback := G.winProb_pow_succ_eq hproj r ha' hb'
    simp only [ha', hb', Equiv.symm_apply_apply] at hback
    rw [← h, ← hback]
    exact (G.toTwoProverGame.pow (r + 1)).winProb_le_value ha' hb'

/-- **Unconditional Dinur–Steurer parallel repetition on `Cslib.PCP.TwoProverGame.pow`**:
for every bi-regular game `G` whose `toTwoProverGame` is a projection game with
`G.toTwoProverGame.value ≤ 1 - δ` (`0 ≤ δ`) and `σ₂(B_G) ≤ lam`, the `n`-fold parallel repetition
satisfies `(G.toTwoProverGame.pow n).value ≤ (1 - (1 - lam²) δ² / 256)^n` for all `n : ℕ`. -/
theorem value_pow_toTwoProverGame_le (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V]
    [Nonempty E] [Finite A] [Nonempty A] [Finite B]
    (hproj : IsProjectionGame G.toTwoProverGame) {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hval : G.toTwoProverGame.value ≤ 1 - δ) (hspec : G.Sigma2Le lam) (n : ℕ) :
    (G.toTwoProverGame.pow n).value ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ n := by
  have : Nonempty U := ⟨G.src (Classical.arbitrary E)⟩
  have : Nonempty B := G.nonempty_alphabetB
  cases n with
  | zero =>
    simpa using (G.toTwoProverGame.pow 0).value_le_one
  | succ r =>
    rw [G.value_pow_succ_toTwoProverGame_eq hproj r]
    have hunsat : δ ≤ G.toConstraintGraph.unsatVal := by
      rw [G.value_toTwoProverGame_eq hproj] at hval
      linarith
    exact G.one_sub_unsatVal_tensorPow_le hδ0 hunsat hspec r

end TwoProverBridge

end

end BiRegularProjGame

end Cslib.PCP.ParallelRepetition
