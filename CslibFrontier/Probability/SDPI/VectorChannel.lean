/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.SDPI.BinaryChannel
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Vector-Channel Strong Data Processing Inequality

Proves the tensorized strong data processing inequality comparing a product of binary symmetric
channels `N_ρ(X)` with per-coordinate correlations `ρ : Fin k → [0, 1]` against a product of
binary erasure channels `E_{ρ²}(X)` with retention probabilities `(ρ i)²`:

- `I(U; N_ρ(X)) ≤ I(U; E_{ρ²}(X))` (`mutualInfo_noisyVecChannel_le_erasureVecChannel`),
- `H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | N_ρ(X))` for any `[Finite γ]` codomain
  (`conditionalEntropy_erasureVecChannel_le_noisyVecChannel`),

together with the homogeneous `Cslib.BitString.bsc` corollaries obtained by setting `ρ` constant.

## Source Correspondence

* `mutualInfo_noisyVecChannel_le_erasureVecChannel`: specializes the BSC/BEC case of
  [PolyanskiyWu2017], §6.2, Theorem 20 (which applies to general memoryless channels with
  coordinate-specific KL contraction coefficients) by induction using the chain rule and the
  single-bit bounds in `CslibFrontier.Probability.SDPI.BinaryChannel`.
* `conditionalEntropy_erasureVecChannel_le_noisyVecChannel`: arbitrary-input-law conditional-entropy
  consequence of the mutual-information bound above (compare [Samorodnitsky2016], Theorem 1.7 and
  Corollary 1.10, for the noisy-function inequality and its uniform-input Boolean consequence).

## Main definitions

* `Cslib.Probability.noisyVecChannel`: heterogeneous `k`-bit BSC `N_ρ`.
* `Cslib.Probability.erasureVecChannel`: heterogeneous `k`-bit BEC `E_η`.

## Main results

* `Cslib.Probability.mutualInfo_noisyVecChannel_le_erasureVecChannel`:
  heterogeneous BSC-vs-BEC mutual-information SDPI.
* `Cslib.Probability.conditionalEntropy_erasureVecChannel_le_noisyVecChannel`:
  heterogeneous BSC-vs-BEC conditional-entropy SDPI for arbitrary finite codomain `γ`.
* `Cslib.Probability.mutualInfo_bsc_le_erasureVecChannel`:
  homogeneous `Cslib.BitString.bsc` specialization.
* `Cslib.Probability.conditionalEntropy_erasureVecChannel_le_bsc`:
  homogeneous `Cslib.BitString.bsc` conditional-entropy specialization.

## References

* [Y. Polyanskiy and Y. Wu, *Strong Data-Processing Inequalities for Channels and Bayesian
  Networks*, Convexity and Concentration, Springer, 2017, §6.2, Theorem 20][PolyanskiyWu2017]
* [A. Samorodnitsky, *On the Entropy of a Noisy Function*, IEEE Trans. Inf. Theory 62(10),
  2016, Theorem 1.7 & Corollary 1.10][Samorodnitsky2016]
-/

public section

namespace Cslib.Probability

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal unitInterval

section HeterogeneousSDPI

/-- Heterogeneous `k`-bit BSC channel `N_ρ(x)` with coordinate biases `ρ : Fin k → ℝ`. -/
noncomputable def noisyVecChannel (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) : PMF (Fin k → Bool) :=
  pi fun i => noisyBitChannel (ρ i) (hρ i) (x i)

lemma noisyVecChannel_apply (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin k → Bool) :
    noisyVecChannel k ρ hρ x y = ∏ i : Fin k, noisyBitChannel (ρ i) (hρ i) (x i) (y i) :=
  pi_apply _ _

/-- Heterogeneous `k`-bit erasure channel `E_η(x)` with keep probabilities `η : Fin k → ℝ`. -/
noncomputable def erasureVecChannel (k : ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) : PMF (Fin k → Option Bool) :=
  pi fun i => erasureBitChannel (η i) (hη i) (x i)

lemma erasureVecChannel_apply (k : ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) (z : Fin k → Option Bool) :
    erasureVecChannel k η hη x z = ∏ i : Fin k, erasureBitChannel (η i) (hη i) (x i) (z i) :=
  pi_apply _ _

/-- Coordinatewise square of a `[0, 1]`-valued bias vector remains in `[0, 1]`. -/
lemma vecSq_mem_unit {k : ℕ} {ρ : Fin k → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun i =>
  ⟨sq_nonneg _, by nlinarith [(hρ i).1, (hρ i).2]⟩

private lemma noisyVecChannel_succ_apply (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin (k + 1) → Bool) :
    noisyVecChannel (k + 1) ρ hρ x y =
      noisyBitChannel (ρ 0) (hρ 0) (x 0) (y 0) *
        noisyVecChannel k (Fin.tail ρ) (fun i => hρ i.succ) (Fin.tail x) (Fin.tail y) := by
  rw [noisyVecChannel_apply, Fin.prod_univ_succ]
  congr 1

private lemma erasureVecChannel_succ_apply (k : ℕ) (η : Fin (k + 1) → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin (k + 1) → Bool)
    (z : Fin (k + 1) → Option Bool) :
    erasureVecChannel (k + 1) η hη x z =
      erasureBitChannel (η 0) (hη 0) (x 0) (z 0) *
        erasureVecChannel k (Fin.tail η) (fun i => hη i.succ) (Fin.tail x) (Fin.tail z) := by
  rw [erasureVecChannel_apply, Fin.prod_univ_succ]
  congr 1

/-- Coupled joint law `(U, X, Y, Z)` with `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)`. -/
private noncomputable def coupledVecChannels (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) {υ : Type*} (μ : PMF (υ × (Fin k → Bool))) :
    PMF (υ × (Fin k → Bool) × (Fin k → Bool) × (Fin k → Option Bool)) :=
  let ρ2 : Fin k → ℝ := fun i => (ρ i) ^ 2
  have hρ2 : ∀ i, ρ2 i ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ
  μ.bind fun ux =>
    (noisyVecChannel k ρ hρ ux.2).bind fun y =>
      (erasureVecChannel k ρ2 hρ2 ux.2).map fun z => (ux.1, ux.2, y, z)

private lemma coupledVecChannels_apply (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) {υ : Type*} (μ : PMF (υ × (Fin k → Bool)))
    (u : υ) (x y : Fin k → Bool) (z : Fin k → Option Bool) :
    coupledVecChannels k ρ hρ μ (u, x, y, z) =
      μ (u, x) * noisyVecChannel k ρ hρ x y *
        erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x z := by
  classical
  rw [coupledVecChannels, PMF.bind_apply, tsum_eq_single (u, x)]
  · rw [PMF.bind_apply, tsum_eq_single y]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [Ne.symm hz']
    · intro y' hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' => by simp [hy'.symm], mul_zero]
  · intro ux' hux'
    rw [PMF.bind_apply]
    have h0 : (∑' y', noisyVecChannel k ρ hρ ux'.2 y' *
        ((erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux'.2).map
          fun z' => (ux'.1, ux'.2, y', z')) (u, x, y, z)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun y' => ?_
      rw [PMF.map_apply]
      have h1 : (∑' a, if (u, x, y, z) = (ux'.1, ux'.2, y', a) then
          erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux'.2 a else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun z' => ?_
        split_ifs with h
        · exfalso
          exact hux' (Prod.ext (congrArg Prod.fst h).symm (congrArg (Prod.fst ∘ Prod.snd) h).symm)
        · rfl
      convert mul_zero _
      convert h1
    rw [h0, mul_zero]

private lemma coupledVecChannels_map_UY {υ : Type*} (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin k → Bool))) :
    (coupledVecChannels k ρ hρ μ).map (fun t => (t.1, t.2.2.1)) =
      μ.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·) := by
  dsimp [coupledVecChannels]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_congr_on_support μ _ _ fun ux _ => ?_
  have hc : ∀ (y : Fin k → Bool),
      (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map
        (fun _ => (ux.1, y)) = PMF.pure (ux.1, y) := fun y => PMF.map_const _ _
  simp_rw [hc]
  exact PMF.bind_pure_comp (ux.1, ·) (noisyVecChannel k ρ hρ ux.2)

private lemma coupledVecChannels_map_UZ {υ : Type*} (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin k → Bool))) :
    (coupledVecChannels k ρ hρ μ).map (fun t => (t.1, t.2.2.2)) =
      μ.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·) := by
  dsimp [coupledVecChannels]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

/-- Pointwise evaluation of a mapped conditional distribution `(P | f = c).map g`. -/
private lemma map_conditionalSnd_map_prodMk_apply {Ω α β : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β]
    (P : PMF Ω) (f : Ω → α) {c : α} (hc : (P.map f) c ≠ 0) (g : Ω → β) (b : β) :
    ((conditionalSnd (P.map fun ω => (f ω, ω)) c).map g) b =
      (∑ ω : Ω, if f ω = c ∧ g ω = b then P ω else 0) / (P.map f) c := by
  classical
  have hfst : (P.map fun ω => (f ω, ω)).map Prod.fst = P.map f := by
    rw [PMF.map_comp]; rfl
  have hm : c ∈ ((P.map fun ω => (f ω, ω)).map Prod.fst).support :=
    (PMF.mem_support_iff _ _).mpr (hfst.symm ▸ hc)
  rw [PMF.map_apply, tsum_fintype]
  have hterm (ω : Ω) :
      (if b = g ω then conditionalSnd (P.map fun ω => (f ω, ω)) c ω else 0) =
        (if f ω = c ∧ g ω = b then P ω else 0) * ((P.map f) c)⁻¹ := by
    rw [conditionalSnd_apply _ _ hm, hfst, PMF.map_apply, tsum_fintype, div_eq_mul_inv]
    have hsingle : (∑ x : Ω, if (c, ω) = (f x, x) then P x else 0) =
        if f ω = c then P ω else 0 := by
      rw [Finset.sum_eq_single ω]
      · simp [eq_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases h1 : f ω = c <;> by_cases h2 : g ω = b
    · simp only [h1, h2, and_self, ↓reduceIte]; congr 1; convert hsingle; simp [h1]
    · have h2' : b ≠ g ω := Ne.symm h2
      simp [h1, h2, h2']
    · have h0 : (∑ x : Ω, if c = f x ∧ ω = x then P x else 0) = 0 := by
        convert hsingle using 1
        · refine Finset.sum_congr rfl fun x _ => by simp [Prod.mk.injEq]
        · simp [h1]
      simp [h1, h2, h0]
    · have h2' : b ≠ g ω := Ne.symm h2
      simp [h1, h2, h2']
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by convert hterm ω

/-- Pushing a projection `proj` that preserves the conditioned coordinate `f` commutes with
`conditionalSnd`. -/
private lemma map_conditionalSnd_proj {Ω α β : Type*} [Finite Ω]
    (P : PMF Ω) (f : Ω → α) (proj : Ω → β) (f' : β → α) (hproj : ∀ ω, f' (proj ω) = f ω)
    {c : α} (hc : (P.map f) c ≠ 0) :
    (conditionalSnd (P.map fun ω => (f ω, ω)) c).map proj =
      conditionalSnd ((P.map proj).map fun p => (f' p, p)) c := by
  classical
  let := Fintype.ofFinite Ω
  have hfst_eq : ((P.map proj).map f') c = (P.map f) c := by
    have hmap : (P.map proj).map f' = P.map f := by
      rw [PMF.map_comp]; exact congrArg P.map (funext hproj)
    exact congrArg (fun q : PMF α => q c) hmap
  have hhc : ((P.map proj).map f') c ≠ 0 := hfst_eq.symm ▸ hc
  have hm : c ∈ (((P.map proj).map fun p => (f' p, p)).map Prod.fst).support := by
    rw [PMF.map_comp]; exact (PMF.mem_support_iff _ _).mpr hhc
  ext p
  have hden : (P.map (Prod.fst ∘ (fun p => (f' p, p)) ∘ proj)) c = (P.map f) c := by
    exact congrArg (fun q : PMF α => q c) (congrArg P.map (funext fun ω => hproj ω))
  rw [map_conditionalSnd_map_prodMk_apply P f hc, conditionalSnd_apply _ _ hm,
    PMF.map_comp, PMF.map_comp, hden]
  conv_rhs => rw [PMF.map_apply, tsum_fintype]
  simp only [Function.comp_def, hproj]
  refine congrArg (· / (P.map f) c) (Finset.sum_congr rfl fun t _ => ?_)
  split_ifs <;> simp_all

/-- Generic conditional-independence step: if `P` on `(U, A, B, C)` factors as
`P(u, a, b, c) = w(u, a, c) * K(a, b)` for a Markov kernel `K : α → PMF β`, then conditioning on
`C = c₀` yields `(U, B) ~ (U, A).bind K`. -/
private lemma cond_channel_law_of_factor {υ α β γ : Type*} [Finite υ] [Finite α] [Finite β]
    [Finite γ] (P : PMF (υ × α × β × γ)) (w : υ → α → γ → ℝ≥0∞) (K : α → PMF β)
    (hP : ∀ u a b c, P (u, a, b, c) = w u a c * K a b)
    (c₀ : γ) (hc₀ : (P.map fun t => t.2.2.2) c₀ ≠ 0) :
    (conditionalSnd (P.map fun t => (t.2.2.2, t)) c₀).map (fun t => (t.1, t.2.2.1)) =
      ((conditionalSnd (P.map fun t => (t.2.2.2, t)) c₀).map fun t => (t.1, t.2.1)).bind
        (fun p => (K p.2).map (p.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  let marg := (P.map fun t => t.2.2.2) c₀
  ext ⟨u, b⟩
  rw [map_conditionalSnd_map_prodMk_apply P (fun t => t.2.2.2) hc₀, PMF.bind_apply, tsum_fintype]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · have hLHS : (∑ t : υ × α × β × γ, if t.2.2.2 = c₀ ∧ (t.1, t.2.2.1) = (u, b) then P t else 0) =
        ∑ a : α, w u a c₀ * K a b := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single c₀]
          · simp [hP]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hb'; refine Finset.sum_eq_zero fun c _ => by simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b' _ =>
          Finset.sum_eq_zero fun c _ => by simp [hu']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_conditionalSnd_map_prodMk_apply P (fun t => t.2.2.2) hc₀]
    have hA : (∑ t : υ × α × β × γ, if t.2.2.2 = c₀ ∧ (t.1, t.2.1) = (u, a) then P t else 0) =
        w u a c₀ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single a]
        · have hsum : (∑ b' : β, ∑ c : γ,
              if c = c₀ ∧ (u, a) = (u, a) then P (u, a, b', c) else 0) =
              w u a c₀ * ∑ b' : β, K a b' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.sum_eq_single c₀]
            · simp [hP]
            · intro c _ hc; simp [hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hK1 : (∑ b' : β, K a b') = 1 := by simpa [tsum_fintype] using (K a).tsum_coe
          rw [hsum, hK1, mul_one]
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
          Finset.sum_eq_zero fun c _ => by simp [hu']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmap : ((K a).map (u, ·)) (u, b) = K a b := by
      rw [PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'; simp [Ne.symm hb']
    rw [hA, hmap, div_eq_mul_inv, mul_right_comm]
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
    rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun b' => by simp [hu'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginalization of `coupledVecChannels` onto `(U, X₀, Y₀, Y')` and `(U, X₀, Z₀, Y')` factors
as `w(u, x₀, y') * K(x₀, ·)`. -/
private lemma cond_vec_Y'_law {υ : Type*} [Finite υ] (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin (k + 1) → Bool)))
    (y' : Fin k → Bool)
    (hy' : ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => Fin.tail t.2.2.1) y' ≠ 0) :
    let C := coupledVecChannels (k + 1) ρ hρ μ
    let cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
    cond.map (fun t => (t.1, t.2.2.1 0)) =
      (cond.map fun t => (t.1, t.2.1 0)).bind
        (fun p => (noisyBitChannel (ρ 0) (hρ 0) p.2).map (p.1, ·)) ∧
    cond.map (fun t => (t.1, t.2.2.2 0)) =
      (cond.map fun t => (t.1, t.2.1 0)).bind
        (fun p => (erasureBitChannel ((ρ 0) ^ 2) (vecSq_mem_unit hρ 0) p.2).map (p.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  have hρ2 : ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ
  let ρ' := Fin.tail ρ
  have hρ' : ∀ i, ρ' i ∈ Set.Icc (0 : ℝ) 1 := fun i => hρ i.succ
  let ρ'2 : Fin k → ℝ := fun i => (ρ' i) ^ 2
  have hρ'2 : ∀ i, ρ'2 i ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ'
  set C := coupledVecChannels (k + 1) ρ hρ μ
  let w (u : υ) (x0 : Bool) (q' : Fin k → Bool) : ℝ≥0∞ :=
    ∑ x' : Fin k → Bool, μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' q'
  -- Step 1: reduce to the 4-tuple projections `(U, X₀, Y₀, Y')` and `(U, X₀, Z₀, Y')`.
  let projY (t : υ × (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) × (Fin (k + 1) → Option Bool)) :=
    (t.1, t.2.1 0, t.2.2.1 0, Fin.tail t.2.2.1)
  let projZ (t : υ × (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) × (Fin (k + 1) → Option Bool)) :=
    (t.1, t.2.1 0, t.2.2.2 0, Fin.tail t.2.2.1)
  have hmapY : ∀ u x0 y0 q', (C.map projY) (u, x0, y0, q') =
      w u x0 q' * noisyBitChannel (ρ 0) (hρ 0) x0 y0 := by
    intro u x0 y0 q'
    rw [PMF.map_apply, tsum_fintype]
    simp only [Fintype.sum_prod_type, projY]
    rw [Finset.sum_eq_single u]
    · symm
      have heq : (∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if (u, x0, y0, q') = (u, x 0, y 0, Fin.tail y) then C (u, x, y, z) else 0) =
          ∑ x' : Fin k → Bool,
            μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' q' *
              noisyBitChannel (ρ 0) (hρ 0) x0 y0 := by
        have hstep := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool)
          (fun p => ∑ y : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if (u, x0, y0, q') = (u, p.1, y 0, Fin.tail y) then
              C (u, Fin.cons p.1 p.2, y, z) else 0)
          (fun x => ∑ y : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if (u, x0, y0, q') = (u, x 0, y 0, Fin.tail y) then C (u, x, y, z) else 0)
          (fun _ => by simp [Fin.consEquiv_apply])
        rw [← hstep, Fintype.sum_prod_type, Finset.sum_eq_single x0]
        · refine Finset.sum_congr rfl fun x' _ => ?_
          have hstepY := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool)
            (fun q => ∑ z : Fin (k + 1) → Option Bool,
              if (u, x0, y0, q') = (u, x0, q.1, q.2) then
                C (u, Fin.cons x0 x', Fin.cons q.1 q.2, z) else 0)
            (fun y => ∑ z : Fin (k + 1) → Option Bool,
              if (u, x0, y0, q') = (u, x0, y 0, Fin.tail y) then
                C (u, Fin.cons x0 x', y, z) else 0)
            (fun _ => by simp [Fin.consEquiv_apply])
          rw [← hstepY, Fintype.sum_prod_type, Finset.sum_eq_single y0]
          · rw [Finset.sum_eq_single q']
            · simp only [↓reduceIte]
              have hsum : (∑ z : Fin (k + 1) → Option Bool,
                    C (u, Fin.cons x0 x', Fin.cons y0 q', z)) =
                  (μ (u, Fin.cons x0 x') * noisyVecChannel (k + 1) ρ hρ
                    (Fin.cons x0 x') (Fin.cons y0 q')) *
                    ∑ z : Fin (k + 1) → Option Bool,
                      erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 (Fin.cons x0 x') z := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun z _ => coupledVecChannels_apply ..
              have hz1 : (∑ z : Fin (k + 1) → Option Bool,
                  erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 (Fin.cons x0 x') z) = 1 := by
                simpa [tsum_fintype] using
                  (erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 (Fin.cons x0 x')).tsum_coe
              rw [hsum, hz1, mul_one, noisyVecChannel_succ_apply, Fin.cons_zero, Fin.cons_zero,
                Fin.tail_cons, Fin.tail_cons]
              ring
            · intro q'₁ _ hq; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y0₁ _ hy0
            refine Finset.sum_eq_zero fun q'₁ _ => Finset.sum_eq_zero fun z _ => by
              simp [Ne.symm hy0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x0₁ _ hx0
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ =>
            Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx0]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [w]
      rw [Finset.sum_mul]
      convert heq.symm
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => by simp [Ne.symm hu']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmapZ : ∀ u x0 z0 q', (C.map projZ) (u, x0, z0, q') =
      w u x0 q' * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 := by
    intro u x0 z0 q'
    rw [PMF.map_apply, tsum_fintype]
    simp only [Fintype.sum_prod_type, projZ]
    rw [Finset.sum_eq_single u]
    · symm
      have heq : (∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if (u, x0, z0, q') = (u, x 0, z 0, Fin.tail y) then C (u, x, y, z) else 0) =
          ∑ x' : Fin k → Bool,
            μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' q' *
              erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 := by
        have hstep := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool)
          (fun p => ∑ y : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if (u, x0, z0, q') = (u, p.1, z 0, Fin.tail y) then
              C (u, Fin.cons p.1 p.2, y, z) else 0)
          (fun x => ∑ y : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if (u, x0, z0, q') = (u, x 0, z 0, Fin.tail y) then C (u, x, y, z) else 0)
          (fun _ => by simp [Fin.consEquiv_apply])
        rw [← hstep, Fintype.sum_prod_type, Finset.sum_eq_single x0]
        · refine Finset.sum_congr rfl fun x' _ => ?_
          have hstepY := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool)
            (fun q => ∑ z : Fin (k + 1) → Option Bool,
              if (u, x0, z0, q') = (u, x0, z 0, q.2) then
                C (u, Fin.cons x0 x', Fin.cons q.1 q.2, z) else 0)
            (fun y => ∑ z : Fin (k + 1) → Option Bool,
              if (u, x0, z0, q') = (u, x0, z 0, Fin.tail y) then
                C (u, Fin.cons x0 x', y, z) else 0)
            (fun _ => by simp [Fin.consEquiv_apply])
          rw [← hstepY, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single q']
          · have hinner (y0 : Bool) :
                (∑ z : Fin (k + 1) → Option Bool,
                  if (u, x0, z0, q') = (u, x0, z 0, q') then
                    C (u, Fin.cons x0 x', Fin.cons y0 q', z) else 0) =
                  (μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' q' *
                    erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
                    noisyBitChannel (ρ 0) (hρ 0) x0 y0 := by
              have hstepZ := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Option Bool)
                (fun r => if (u, x0, z0, q') = (u, x0, r.1, q') then
                  C (u, Fin.cons x0 x', Fin.cons y0 q', Fin.cons r.1 r.2) else 0)
                (fun z => if (u, x0, z0, q') = (u, x0, z 0, q') then
                  C (u, Fin.cons x0 x', Fin.cons y0 q', z) else 0)
                (fun _ => by simp [Fin.consEquiv_apply])
              rw [← hstepZ, Fintype.sum_prod_type, Finset.sum_eq_single z0]
              · simp only [↓reduceIte]
                have hsum : (∑ r' : Fin k → Option Bool,
                      C (u, Fin.cons x0 x', Fin.cons y0 q', Fin.cons z0 r')) =
                    (μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' q' *
                      erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 *
                      noisyBitChannel (ρ 0) (hρ 0) x0 y0) *
                      ∑ r' : Fin k → Option Bool, erasureVecChannel k ρ'2 hρ'2 x' r' := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  dsimp [C]
                  rw [coupledVecChannels_apply, noisyVecChannel_succ_apply,
                    erasureVecChannel_succ_apply, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero,
                    Fin.tail_cons, Fin.tail_cons, Fin.tail_cons]
                  dsimp only [ρ', ρ'2]
                  have htail : (Fin.tail fun i => ρ i ^ 2) = fun i => Fin.tail ρ i ^ 2 := rfl
                  simp only [htail]
                  ring
                have hr1 : (∑ r' : Fin k → Option Bool,
                    erasureVecChannel k ρ'2 hρ'2 x' r') = 1 := by
                  simpa [tsum_fintype] using (erasureVecChannel k ρ'2 hρ'2 x').tsum_coe
                rw [hsum, hr1, mul_one]
              · intro r0 _ hr0; refine Finset.sum_eq_zero fun r' _ => by simp [Ne.symm hr0]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hinner, ← Finset.mul_sum]
            have hy0 : (∑ y0 : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 y0) = 1 := by
              simpa [tsum_fintype] using (noisyBitChannel (ρ 0) (hρ 0) x0).tsum_coe
            rw [hy0, mul_one]
          · intro q'₁ _ hq
            refine Finset.sum_eq_zero fun y0 _ => Finset.sum_eq_zero fun z _ => by
              simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x0₁ _ hx0
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ =>
            Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx0]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [w]
      rw [Finset.sum_mul]
      convert heq.symm
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => by simp [Ne.symm hu']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 2: apply `cond_channel_law_of_factor` to both projections.
  constructor
  · have hy'_p : ((C.map projY).map fun p => p.2.2.2) y' ≠ 0 := by
      rw [PMF.map_comp]; exact hy'
    have h := cond_channel_law_of_factor (C.map projY) w
      (noisyBitChannel (ρ 0) (hρ 0)) hmapY y' hy'_p
    rw [← map_conditionalSnd_proj C (fun t => Fin.tail t.2.2.1) projY (fun p => p.2.2.2)
      (fun _ => rfl) hy', PMF.map_comp, PMF.map_comp] at h
    exact h
  · have hy'_p : ((C.map projZ).map fun p => p.2.2.2) y' ≠ 0 := by
      rw [PMF.map_comp]; exact hy'
    have h := cond_channel_law_of_factor (C.map projZ) w
      (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0)) hmapZ y' hy'_p
    rw [← map_conditionalSnd_proj C (fun t => Fin.tail t.2.2.1) projZ (fun p => p.2.2.2)
      (fun _ => rfl) hy', PMF.map_comp, PMF.map_comp] at h
    exact h

/-- Conditioning `coupledVecChannels` on `Z₀ = z₀` produces a `(k)`-coordinate coupled channel. -/
private lemma cond_vec_Z0_law {υ : Type*} [Finite υ] (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin (k + 1) → Bool)))
    (z0 : Option Bool)
    (hz0 : ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => t.2.2.2 0) z0 ≠ 0) :
    (conditionalSnd ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0).map
        (fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)) =
      coupledVecChannels k (Fin.tail ρ) (fun i => hρ i.succ)
        ((conditionalSnd
          ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0).map
          fun t => (t.1, Fin.tail t.2.1)) := by
  classical
  let := Fintype.ofFinite υ
  have hρ2 : ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ
  let ρ' : Fin k → ℝ := Fin.tail ρ
  have hρ' : ∀ i, ρ' i ∈ Set.Icc (0 : ℝ) 1 := fun i => hρ i.succ
  let ρ'2 : Fin k → ℝ := fun i => (ρ' i) ^ 2
  have hρ'2 : ∀ i, ρ'2 i ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ'
  set C := coupledVecChannels (k + 1) ρ hρ μ
  let K (x' : Fin k → Bool) : PMF ((Fin k → Bool) × (Fin k → Option Bool)) :=
    (noisyVecChannel k ρ' hρ' x').bind fun y' => (erasureVecChannel k ρ'2 hρ'2 x').map (y', ·)
  let w (u : υ) (x' : Fin k → Bool) (r0 : Option Bool) : ℝ≥0∞ :=
    ∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r0
  let proj (t : υ × (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) × (Fin (k + 1) → Option Bool)) :=
    (t.1, Fin.tail t.2.1, (Fin.tail t.2.2.1, Fin.tail t.2.2.2), t.2.2.2 0)
  have hmap : ∀ u x' yz r0, (C.map proj) (u, x', yz, r0) = w u x' r0 * K x' yz := by
    intro u x' ⟨y', z'⟩ r0
    have hK : K x' (y', z') =
        noisyVecChannel k ρ' hρ' x' y' * erasureVecChannel k ρ'2 hρ'2 x' z' := by
      rw [PMF.bind_apply, tsum_eq_single y']
      · rw [PMF.map_apply, tsum_eq_single z']
        · simp
        · intro z'₁ hz; simp [Ne.symm hz]
      · intro y'₁ hy
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z'₁ => by simp [hy.symm], mul_zero]
    rw [hK, PMF.map_apply, tsum_fintype]
    simp only [Fintype.sum_prod_type, proj]
    rw [Finset.sum_eq_single u]
    · symm
      have heq : (∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if (u, x', (y', z'), r0) = (u, Fin.tail x, (Fin.tail y, Fin.tail z), z 0) then
                C (u, x, y, z) else 0) =
          ∑ x0 : Bool,
            μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r0 *
              (noisyVecChannel k ρ' hρ' x' y' * erasureVecChannel k ρ'2 hρ'2 x' z') := by
        have hstepX := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool)
          (fun p => ∑ y : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if (u, x', (y', z'), r0) = (u, p.2, (Fin.tail y, Fin.tail z), z 0) then
              C (u, Fin.cons p.1 p.2, y, z) else 0)
          (fun x => ∑ y : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if (u, x', (y', z'), r0) = (u, Fin.tail x, (Fin.tail y, Fin.tail z), z 0) then
              C (u, x, y, z) else 0)
          (fun _ => by simp [Fin.consEquiv_apply])
        rw [← hstepX, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [Finset.sum_eq_single x']
        · have hstepY := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool)
            (fun q => ∑ z : Fin (k + 1) → Option Bool,
              if (u, x', (y', z'), r0) = (u, x', (q.2, Fin.tail z), z 0) then
                C (u, Fin.cons x0 x', Fin.cons q.1 q.2, z) else 0)
            (fun y => ∑ z : Fin (k + 1) → Option Bool,
              if (u, x', (y', z'), r0) = (u, x', (Fin.tail y, Fin.tail z), z 0) then
                C (u, Fin.cons x0 x', y, z) else 0)
            (fun _ => by simp [Fin.consEquiv_apply])
          rw [← hstepY, Fintype.sum_prod_type]
          have hinner (y0 : Bool) :
              (∑ q2 : Fin k → Bool, ∑ z : Fin (k + 1) → Option Bool,
                if (u, x', (y', z'), r0) = (u, x', (q2, Fin.tail z), z 0) then
                  C (u, Fin.cons x0 x', Fin.cons y0 q2, z) else 0) =
                (μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r0 *
                  (noisyVecChannel k ρ' hρ' x' y' * erasureVecChannel k ρ'2 hρ'2 x' z')) *
                  noisyBitChannel (ρ 0) (hρ 0) x0 y0 := by
            rw [Finset.sum_eq_single y']
            · have hstepZ := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Option Bool)
                (fun r => if (u, x', (y', z'), r0) = (u, x', (y', r.2), r.1) then
                  C (u, Fin.cons x0 x', Fin.cons y0 y', Fin.cons r.1 r.2) else 0)
                (fun z => if (u, x', (y', z'), r0) = (u, x', (y', Fin.tail z), z 0) then
                  C (u, Fin.cons x0 x', Fin.cons y0 y', z) else 0)
                (fun _ => by simp [Fin.consEquiv_apply])
              rw [← hstepZ, Fintype.sum_prod_type, Finset.sum_eq_single r0]
              · rw [Finset.sum_eq_single z']
                · simp only [↓reduceIte]
                  dsimp [C]
                  rw [coupledVecChannels_apply, noisyVecChannel_succ_apply,
                    erasureVecChannel_succ_apply, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero,
                    Fin.tail_cons, Fin.tail_cons, Fin.tail_cons]
                  dsimp only [ρ', ρ'2]
                  have htail : (Fin.tail fun i => ρ i ^ 2) = fun i => Fin.tail ρ i ^ 2 := rfl
                  simp only [htail]
                  ring
                · intro r2 _ hr2; simp [Ne.symm hr2]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro r0₁ _ hr0; refine Finset.sum_eq_zero fun r2 _ => by simp [Ne.symm hr0]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro q2 _ hq2; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hq2]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hinner, ← Finset.mul_sum]
          have hy0 : (∑ y0 : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 y0) = 1 := by
            simpa [tsum_fintype] using (noisyBitChannel (ρ 0) (hρ 0) x0).tsum_coe
          rw [hy0, mul_one]
        · intro p2 _ hp2
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
            simp [Ne.symm hp2]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [w]
      rw [Finset.sum_mul]
      convert heq.symm
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => by simp [Ne.symm hu']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep :
      (conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0).map
          (fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)) =
        ((conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0).map
          fun t => (t.1, Fin.tail t.2.1)).bind
          (fun p => (K p.2).map fun yz => (p.1, p.2, yz.1, yz.2)) := by
    ext ⟨u, x', y', z'⟩
    rw [PMF.bind_apply, tsum_eq_single (u, x')]
    · have hKmap : ((K x').map fun yz => (u, x', yz.1, yz.2)) (u, x', y', z') = K x' (y', z') := by
        rw [PMF.map_apply, tsum_eq_single (y', z')]
        · simp
        · intro yz hyz; simp [Ne.symm hyz]
      dsimp only
      rw [hKmap, map_conditionalSnd_map_prodMk_apply C (fun t => t.2.2.2 0) hz0,
        map_conditionalSnd_map_prodMk_apply C (fun t => t.2.2.2 0) hz0]
      have hnum1 : (∑ t, if t.2.2.2 0 = z0 ∧
            (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2) = (u, x', y', z') then
            C t else 0) = w u x' z0 * K x' (y', z') := by
        have hm := hmap u x' (y', z') z0
        rw [PMF.map_apply, tsum_fintype] at hm
        rw [← hm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [proj, Prod.mk.injEq]
        by_cases h1 : t.2.2.2 0 = z0 ∧ t.1 = u ∧ Fin.tail t.2.1 = x' ∧
            Fin.tail t.2.2.1 = y' ∧ Fin.tail t.2.2.2 = z'
        · rcases h1 with ⟨a1, a2, a3, a4, a5⟩
          simp [a1, a2, a3, a4, a5]
        · have hL : ¬ (t.2.2.2 0 = z0 ∧ t.1 = u ∧ Fin.tail t.2.1 = x' ∧
              Fin.tail t.2.2.1 = y' ∧ Fin.tail t.2.2.2 = z') := h1
          have hR : ¬ (u = t.1 ∧ x' = Fin.tail t.2.1 ∧ (y' = Fin.tail t.2.2.1 ∧
              z' = Fin.tail t.2.2.2) ∧ z0 = t.2.2.2 0) := fun ⟨b1, b2, ⟨b3, b4⟩, b5⟩ =>
            h1 ⟨b5.symm, b1.symm, b2.symm, b3.symm, b4.symm⟩
          simp only [hL, hR, ↓reduceIte]
      have hnum2 : (∑ t, if t.2.2.2 0 = z0 ∧ (t.1, Fin.tail t.2.1) = (u, x') then C t else 0) =
          w u x' z0 := by
        have hsum : (∑ yz : (Fin k → Bool) × (Fin k → Option Bool),
            (C.map proj) (u, x', yz, z0)) = w u x' z0 * ∑ yz, K x' yz := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun yz _ => hmap u x' yz z0
        have hK1 : (∑ yz, K x' yz) = 1 := by simpa [tsum_fintype] using (K x').tsum_coe
        rw [hK1, mul_one] at hsum
        rw [← hsum]
        simp only [PMF.map_apply, tsum_fintype, proj]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.2.2.2 0 = z0 ∧ (t.1, Fin.tail t.2.1) = (u, x')
        · rcases h with ⟨h1, h2⟩
          have h2' := Prod.mk.inj h2
          rw [Finset.sum_eq_single (Fin.tail t.2.2.1, Fin.tail t.2.2.2)]
          · simp [h1, h2'.1, h2'.2]
          · intro yz _ hyz; simp [hyz]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [h, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun yz _ => ?_
          exact ite_eq_right fun heq => absurd
            ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2.symm,
              Prod.ext (Prod.mk.inj heq).1.symm (Prod.mk.inj (Prod.mk.inj heq).2).1.symm⟩ h
      rw [hnum1, hnum2, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    · intro p hp
      refine mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun yz => ?_
      exact ite_eq_right fun heq => absurd
        (Prod.ext (Prod.mk.inj heq).1.symm (Prod.mk.inj (Prod.mk.inj heq).2).1.symm) hp
  rw [hstep]
  dsimp [coupledVecChannels, K]
  refine bind_congr_on_support _ _ _ fun p _ => ?_
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- Heterogeneous SDPI for mutual information: for `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)` with
coordinate biases `ρ : Fin k → [0, 1]`, we have `I(U; Y) ≤ I(U; Z)`. -/
theorem mutualInfo_noisyVecChannel_le_erasureVecChannel {υ : Type*} [Finite υ]
    (k : ℕ) (ρ : Fin k → ℝ) (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin k → Bool))) :
    mutualInfo (μ.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·)) ≤
      mutualInfo (μ.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  induction k with
  | zero =>
    have hsub : ∀ {α : Type} [Finite α] [Subsingleton α] (m : PMF (υ × α)),
        mutualInfo m = 0 := fun {α} _ _ m => by
      have hsnd : (m.map Prod.snd).support.Subsingleton := fun a _ b _ => Subsingleton.elim a b
      have h0 := mutualInfo_nonneg m
      have hle := mutualInfo_le_entropy_map_snd m
      rw [entropy_eq_zero_of_subsingleton_support _ hsnd] at hle
      linarith
    rw [hsub (α := Fin 0 → Bool), hsub (α := Fin 0 → Option Bool)]
  | succ k ih =>
    let C := coupledVecChannels (k + 1) ρ hρ μ
    rw [← coupledVecChannels_map_UY (k + 1) ρ hρ μ, ← coupledVecChannels_map_UZ (k + 1) ρ hρ μ]
    have hsplitY :
        mutualInfo (C.map fun t => (t.1, t.2.2.1)) =
          mutualInfo (C.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) :=
      (mutualInfo_map_congr C (fun t => t.1)
        (Fin.consEquiv fun _ : Fin (k + 1) => Bool).symm.injective (fun _ _ => rfl)).symm
    have hsplitZ :
        mutualInfo (C.map fun t => (t.1, t.2.2.2)) =
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) :=
      (mutualInfo_map_congr C (fun t => t.1)
        (Fin.consEquiv fun _ : Fin (k + 1) => Option Bool).symm.injective (fun _ _ => rfl)).symm
    have hstep1 :
        mutualInfo (C.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) ≤
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) := by
      have hchainY := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (t.2.2.1 0, Fin.tail t.2.2.1)) (fun t => Fin.tail t.2.2.1) Prod.snd (fun _ => rfl)
      have hchainZ := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (t.2.2.2 0, Fin.tail t.2.2.1)) (fun t => Fin.tail t.2.2.1) Prod.snd (fun _ => rfl)
      rw [hchainY, hchainZ]
      refine add_le_add_right (Finset.sum_le_sum fun y' _ => ?_) _
      by_cases hy' : (C.map fun t => Fin.tail t.2.2.1) y' = 0
      · simp [hy']
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
      have hfix : ∀ t ∈ cond.support, Fin.tail t.2.2.1 = y' := fun t ht =>
        eq_of_mem_support_conditionalSnd_map C (fun t => Fin.tail t.2.2.1) hy' ht
      have hLHS : mutualInfo (cond.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) =
          mutualInfo (cond.map fun t => (t.1, t.2.2.1 0)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun b => (b, y'))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      have hRHS : mutualInfo (cond.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) =
          mutualInfo (cond.map fun t => (t.1, t.2.2.2 0)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun z0 => (z0, y'))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      rw [hLHS, hRHS]
      obtain ⟨hY_law, hZ_law⟩ := cond_vec_Y'_law k ρ hρ μ y' hy'
      rw [hY_law, hZ_law, mutualInfo_erasureBit_eq]
      exact mutualInfo_noisyBit_le _ (ρ 0) (hρ 0)
    have hstep2 :
        mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) ≤
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) := by
      have hswap1 :
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) =
            mutualInfo (C.map fun t => (t.1, (Fin.tail t.2.2.1, t.2.2.2 0))) :=
        mutualInfo_map_congr C (fun t => t.1) Prod.swap_injective (fun _ _ => rfl)
      have hswap2 :
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) =
            mutualInfo (C.map fun t => (t.1, (Fin.tail t.2.2.2, t.2.2.2 0))) :=
        mutualInfo_map_congr C (fun t => t.1) Prod.swap_injective (fun _ _ => rfl)
      rw [hswap1, hswap2]
      have hchainY := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (Fin.tail t.2.2.1, t.2.2.2 0)) (fun t => t.2.2.2 0) Prod.snd (fun _ => rfl)
      have hchainZ := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (Fin.tail t.2.2.2, t.2.2.2 0)) (fun t => t.2.2.2 0) Prod.snd (fun _ => rfl)
      rw [hchainY, hchainZ]
      refine add_le_add_right (Finset.sum_le_sum fun z0 _ => ?_) _
      by_cases hz0 : (C.map fun t => t.2.2.2 0) z0 = 0
      · simp [hz0]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let cond := conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0
      have hfix : ∀ t ∈ cond.support, t.2.2.2 0 = z0 := fun t ht =>
        eq_of_mem_support_conditionalSnd_map C (fun t => t.2.2.2 0) hz0 ht
      have hLHS : mutualInfo (cond.map fun t => (t.1, (Fin.tail t.2.2.1, t.2.2.2 0))) =
          mutualInfo (cond.map fun t => (t.1, Fin.tail t.2.2.1)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun y' => (y', z0))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      have hRHS : mutualInfo (cond.map fun t => (t.1, (Fin.tail t.2.2.2, t.2.2.2 0))) =
          mutualInfo (cond.map fun t => (t.1, Fin.tail t.2.2.2)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun z' => (z', z0))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      rw [hLHS, hRHS]
      have hlaw := cond_vec_Z0_law k ρ hρ μ z0 hz0
      let C' := coupledVecChannels k (Fin.tail ρ) (fun i => hρ i.succ)
        (cond.map fun t => (t.1, Fin.tail t.2.1))
      have hmY : cond.map (fun t => (t.1, Fin.tail t.2.2.1)) = C'.map fun q => (q.1, q.2.2.1) := by
        calc cond.map (fun t => (t.1, Fin.tail t.2.2.1))
            = (cond.map fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)).map
                (fun q => (q.1, q.2.2.1)) := by rw [PMF.map_comp]; rfl
          _ = C'.map fun q => (q.1, q.2.2.1) := by rw [hlaw]
      have hmZ : cond.map (fun t => (t.1, Fin.tail t.2.2.2)) = C'.map fun q => (q.1, q.2.2.2) := by
        calc cond.map (fun t => (t.1, Fin.tail t.2.2.2))
            = (cond.map fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)).map
                (fun q => (q.1, q.2.2.2)) := by rw [PMF.map_comp]; rfl
          _ = C'.map fun q => (q.1, q.2.2.2) := by rw [hlaw]
      rw [hmY, hmZ]
      change mutualInfo (C'.map fun q => (q.1, q.2.2.1)) ≤
        mutualInfo (C'.map fun q => (q.1, q.2.2.2))
      rw [coupledVecChannels_map_UY k (Fin.tail ρ) (fun i => hρ i.succ),
        coupledVecChannels_map_UZ k (Fin.tail ρ) (fun i => hρ i.succ)]
      exact ih (Fin.tail ρ) (fun i => hρ i.succ) (cond.map fun t => (t.1, Fin.tail t.2.1))
    rw [hsplitY, hsplitZ]
    exact hstep1.trans hstep2

private lemma mutualInfo_bind_map_eq_entropy_sub_conditionalEntropy
    {α β γ : Type*} [Finite β] [Finite γ]
    (μ : PMF α) (g : α → γ) (K : α → PMF β) :
    mutualInfo ((μ.map fun x => (g x, x)).bind fun ux => (K ux.2).map (ux.1, ·)) =
      entropy (μ.map g) - conditionalEntropy (μ.bind fun x => (K x).map (·, g x)) := by
  let joint := (μ.map fun x => (g x, x)).bind fun ux => (K ux.2).map (ux.1, ·)
  have hswap : joint.map Prod.swap = μ.bind fun x => (K x).map (·, g x) := by
    simp only [joint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      Prod.swap_prod_mk]
  have hfst : joint.map Prod.fst = μ.map g := by
    simp only [joint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    have hconst : (fun a => (K a).map fun _ => g a) = fun a => PMF.pure (g a) :=
      funext fun a => PMF.map_const (K a) (g a)
    rw [hconst]
    exact PMF.bind_pure_comp g μ
  rw [← mutualInfo_map_swap, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    PMF.map_comp, show Prod.snd ∘ Prod.swap = Prod.fst from rfl, hfst, hswap]

/-- Heterogeneous SDPI for conditional entropy: for any function `g : (Fin k → Bool) → γ`
into a finite codomain `γ` and `ρ : Fin k → [0, 1]`, `H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | N_ρ(X))`. -/
theorem conditionalEntropy_erasureVecChannel_le_noisyVecChannel {γ : Type*} [Finite γ]
    (k : ℕ) (ρ : Fin k → ℝ) (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1)
    (g : (Fin k → Bool) → γ) (μ : PMF (Fin k → Bool)) :
    let jointZ := μ.bind fun x =>
      (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (noisyVecChannel k ρ hρ x).map (·, g x)
    conditionalEntropy jointZ ≤ conditionalEntropy jointY := by
  intro jointZ jointY
  have hsdpi := mutualInfo_noisyVecChannel_le_erasureVecChannel k ρ hρ (μ.map fun x => (g x, x))
  rw [mutualInfo_bind_map_eq_entropy_sub_conditionalEntropy,
    mutualInfo_bind_map_eq_entropy_sub_conditionalEntropy] at hsdpi
  linarith

/-- Homogeneous `n`-bit BSC coincides with `noisyVecChannel` at constant bias `ρ`. -/
private lemma bsc_eq_noisyVecChannel (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) :
    Cslib.BitString.bsc ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩ x =
      noisyVecChannel n (fun _ => ρ) (fun _ => hρ) x := by
  rw [Cslib.BitString.bsc_eq_map, Cslib.BitString.bscNoise_eq_pi, noisyVecChannel]
  ext y
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have hbool : ∀ a b c : Bool, a = b + c ↔ c = b + a := by decide
  have huniq : ∀ e : Fin n → Bool, y = x + e ↔ e = x + y := fun e => by
    constructor <;> intro h <;> funext i <;> exact (hbool _ _ _).mp (congrFun h i)
  simp_rw [huniq]
  rw [Fintype.sum_eq_single (x + y) (fun e he => ite_eq_right fun h => absurd h he)]
  simp only [↓reduceIte, pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [noisyBitChannel_apply_toReal, coin_apply_toReal]
  have hxyi : (x + y) i = xor (x i) (y i) := rfl
  cases hx : x i <;> cases hy : y i <;> simp [hxyi, hx, hy] <;> ring

/-- Homogeneous `n`-bit BSC-vs-BEC mutual-information SDPI: for `Y ~ bsc ((1 - ρ) / 2) X` and
`Z ~ E_{ρ²}(X)`, `I(U; Y) ≤ I(U; Z)`. -/
theorem mutualInfo_bsc_le_erasureVecChannel {υ : Type*} [Finite υ]
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin n → Bool))) :
    let p : I := ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩
    mutualInfo (μ.bind fun ux => (Cslib.BitString.bsc p ux.2).map (ux.1, ·)) ≤
      mutualInfo (μ.bind fun ux =>
        (erasureVecChannel n (fun _ => ρ ^ 2) (vecSq_mem_unit fun _ => hρ) ux.2).map
          (ux.1, ·)) := by
  intro p
  simpa only [p, bsc_eq_noisyVecChannel n ρ hρ] using
    mutualInfo_noisyVecChannel_le_erasureVecChannel n (fun _ => ρ) (fun _ => hρ) μ

/-- Homogeneous `n`-bit BSC-vs-BEC conditional-entropy SDPI for any finite codomain `γ`:
`H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | bsc ((1 - ρ) / 2) X)`. -/
theorem conditionalEntropy_erasureVecChannel_le_bsc {γ : Type*} [Finite γ]
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (g : (Fin n → Bool) → γ)
    (μ : PMF (Fin n → Bool)) :
    let p : I := ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩
    let jointZ := μ.bind fun x =>
      (erasureVecChannel n (fun _ => ρ ^ 2) (vecSq_mem_unit fun _ => hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (Cslib.BitString.bsc p x).map (·, g x)
    conditionalEntropy jointZ ≤ conditionalEntropy jointY := by
  intro p jointZ jointY
  simpa only [jointY, p, bsc_eq_noisyVecChannel n ρ hρ] using
    conditionalEntropy_erasureVecChannel_le_noisyVecChannel n (fun _ => ρ) (fun _ => hρ) g μ

end HeterogeneousSDPI

end Cslib.Probability
