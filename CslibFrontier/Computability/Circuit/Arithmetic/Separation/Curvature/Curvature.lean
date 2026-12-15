/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Fan
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.MidpointTerm
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every price is the metric of a price space

Proposition C.3 of *VP ≠ VNP over every field* [AnthropicVPVNP2026]. Every price `w` on a set `V`
is the pull-back of the metric of a complete CAT(0) space whose metric is a price
(`exists_completeCAT0Space_of_isPrice`).

The construction uses formal midpoint terms over `V` (`FreeMagma V`, with C1's
`Separation.MidpointTerm.depth` and `place`) are added depth by depth, each new point placed by
random points (Proposition A.8) halfway between its two arguments; together the steps form a price
in which every new point is a midpoint of its pair. After identifying points at distance `0`, the
completion satisfies the CN inequality by Theorem C.1 (`isPrice_sq_le_of_mid`), since midpoints of
Cauchy sequences are Cauchy, and its metric is a price as a limit.

The additional price constraint is an original strengthening here. Each finite extension
retains the whole point using `SpectralPoint.exists_extend_keep`. Normalization and an
ultrafilter pass all nonzero tensor prices to the term space and then to its completion.

## Main results

* `exists_completeCAT0Space_of_isPrice`: Proposition C.3.
* `exists_completeCAT0Space_of_spectralPoint`: also preserve every nonzero tensor price.
* `pow_le_iff_forall_priceBits_le`: an original criterion for asymptotic restriction
  by comparison in all complete CAT(0) spectral spaces.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition C.3 of the paper; module `Paper.Curvature` (`prop_space`)
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Curvature

open Finset Filter Topology Cslib.PartyTensor

variable {K : Type} [Field K]

section Space

open Cslib.CAT0 Cslib.Circuits.Arithmetic.Separation.MidpointTerm

variable {V : Type} {w : V → V → ℝ}

/-- An invariant on term distances can retain more than pairwise prices, for instance
an entire spectral point on the original generators. The extension places each pair at its midpoint. -/
private theorem prop_space_midpoints
    (P : (FreeMagma V → FreeMagma V → ℝ) → Prop)
    (start : P fun s t => w (base s) (base t))
    (price : ∀ d, P d → IsPrice K d)
    (extend : ∀ d, P d → ∃ e : FreeMagma V ⊕ (FreeMagma V × FreeMagma V) →
        FreeMagma V ⊕ (FreeMagma V × FreeMagma V) → ℝ,
      (∀ n, P fun s t => e (place n s) (place n t)) ∧
      (∀ s t, e (.inl s) (.inl t) = d s t) ∧
      ∀ s t, e (.inl s) (.inr (s, t)) ≤ d s t / 2 ∧ e (.inl t) (.inr (s, t)) ≤ d s t / 2) :
    ∃ d : FreeMagma V → FreeMagma V → ℝ, IsPrice K d ∧
      (∀ a b, d (FreeMagma.of a) (FreeMagma.of b) = w a b) ∧
      (∀ s t, d s (s * t) ≤ d s t / 2 ∧ d t (s * t) ≤ d s t / 2) ∧
      ∃ D : ℕ → FreeMagma V → FreeMagma V → ℝ, (∀ n, P (D n)) ∧
        ∀ s t, Tendsto (fun n => D n s t) atTop (𝓝 (d s t)) := by
  choose! e he heq hmid using extend
  let D : ℕ → FreeMagma V → FreeMagma V → ℝ := fun n => Nat.rec
    (fun s t => w (base s) (base t)) (fun n d s t => e d (place n s) (place n t)) n
  have hDs (n s t) : D (n + 1) s t = e (D n) (place n s) (place n t) := rfl
  have hP (n : ℕ) : P (D n) := Nat.rec start (fun n ih => he _ ih n) n
  let d (s t : FreeMagma V) := D (max (depth s) (depth t)) s t
  have hlim (s t) : Tendsto (fun n => D n s t) atTop (𝓝 (d s t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (depth s) (depth t))] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [hDs, show place n s = .inl s from ite_eq_left ((le_max_left _ _).trans hn),
        show place n t = .inl t from ite_eq_left ((le_max_right _ _).trans hn), heq _ (hP n)]
      exact ih
  refine ⟨d, isPrice_of_tendsto hlim (Eventually.of_forall fun n => price _ (hP n)),
    fun _ _ => rfl, fun s t => ?_, D, hP, hlim⟩
  let m := max (depth s) (depth t)
  have e1 : max (depth s) (depth (s * t)) = m + 1 := by simp [m, depth]; lia
  have e2 : max (depth t) (depth (s * t)) = m + 1 := by simp [m, depth]; lia
  have hp : place m (s * t) = .inr (s, t) := by simp [place, depth, m]
  simp only [d, e1, e2, hDs, hp, show place m s = .inl s from ite_eq_left (le_max_left _ _),
    show place m t = .inl t from ite_eq_left (le_max_right _ _)]
  exact hmid _ (hP m) s t

/-- Midpoints of Cauchy sequences are Cauchy by (CN) itself: if a n → x and b n → v, and m n
satisfies (CN) for a n and b n,
then (m n) is a Cauchy sequence. -/
private theorem prop_space_cauchy {X : Type*} [MetricSpace X] {a b m : ℕ → X} {x v : X}
    (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 v))
    (hm : ∀ n z,
        dist z (m n) ^ 2 ≤ (dist z (a n) ^ 2 + dist z (b n) ^ 2) / 2 - dist (a n) (b n) ^ 2 / 4) :
    CauchySeq m := by
  have hmid (n) : dist (a n) (m n) ≤ dist (a n) (b n) / 2 ∧
      dist (b n) (m n) ≤ dist (a n) (b n) / 2 := by
    have h1 := hm n (a n)
    have h2 := hm n (b n)
    rw [dist_self] at h1 h2
    rw [dist_comm (b n) (a n)] at h2
    exact ⟨(abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2,
      (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set R := dist x v + 1
  have hR0 : 0 < R := by positivity
  set δ := min 1 (ε ^ 2 / (2 * (2 * R + 4)))
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (δ / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hb.cauchySeq (δ / 2) (by positivity)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 ((ha.dist hb).eventually (gt_mem_nhds (lt_add_one _)))
  refine ⟨max N₁ (max N₂ N₃), fun l hl k hk => ?_⟩
  have e1 := hN₁ l ((le_max_left _ _).trans hl) k ((le_max_left _ _).trans hk)
  have e2 := hN₂ l (((le_max_left _ _).trans (le_max_right _ _)).trans hl) k
    (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have e3 := hN₃ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  set e := dist (a l) (a k) + dist (b l) (b k)
  have he0 : 0 ≤ e := by positivity
  have hed : e < δ := by linarith
  have t2 := dist_triangle4 (a l) (a k) (b k) (b l)
  rw [dist_comm (b k) (b l)] at t2
  have d1 : dist (m l) (a k) ≤ dist (a k) (b k) / 2 + 2 * e := by
    linarith [dist_triangle_left (m l) (a k) (a l), (hmid l).1, dist_nonneg (x := b l) (y := b k)]
  have d2 : dist (m l) (b k) ≤ dist (a k) (b k) / 2 + 2 * e := by
    linarith [dist_triangle_left (m l) (b k) (b l), (hmid l).2, dist_nonneg (x := a l) (y := a k)]
  have d6 : dist (m l) (m k) ^ 2 ≤ (2 * R + 4) * e := by
    nlinarith [hm k (m l), pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2,
      hed.le.trans (min_le_left _ _), mul_le_mul_of_nonneg_right e3.le he0]
  have e4 := (lt_div_iff₀ (by positivity)).1 (hed.trans_le (min_le_right _ _))
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (d6.trans_lt (by nlinarith [sq_pos_of_pos hε]))

/-- The completion satisfies (CN): a complete metric space is CAT(0) if any two points x, v of a
dense subset S have a
point m for which (CN) holds at all z in S. -/
private theorem prop_space_completion {X : Type*} [MetricSpace X] [CompleteSpace X] {S : Set X}
    (hS : Dense S)
    (h : ∀ x ∈ S, ∀ v ∈ S, ∃ m, ∀ z ∈ S,
      dist z m ^ 2 ≤ (dist z x ^ 2 + dist z v ^ 2) / 2 - dist x v ^ 2 / 4) :
    CompleteCAT0Space X := by
  have h' (x) (hx : x ∈ S) (v) (hv : v ∈ S) : ∃ m, ∀ z,
      dist z m ^ 2 ≤ (dist z x ^ 2 + dist z v ^ 2) / 2 - dist x v ^ 2 / 4 := by
    obtain ⟨m, hm⟩ := h x hx v hv
    have hc : IsClosed {z | dist z m ^ 2 ≤ (dist z x ^ 2 + dist z v ^ 2) / 2 - dist x v ^ 2 / 4} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact ⟨m, fun z => hc.closure_subset_iff.2 hm (hS z)⟩
  refine { exists_mid := fun x v => ?_ }
  obtain ⟨a, haS, ha⟩ := mem_closure_iff_seq_limit.1 (hS x)
  obtain ⟨b, hbS, hb⟩ := mem_closure_iff_seq_limit.1 (hS v)
  choose m hm using fun n => h' (a n) (haS n) (b n) (hbS n)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (prop_space_cauchy ha hb hm)
  refine ⟨p, fun z => ?_⟩
  exact (le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hp).pow 2)
    (((((tendsto_const_nhds.dist ha).pow 2).add ((tendsto_const_nhds.dist hb).pow 2)).div_const
      2).sub (((ha.dist hb).pow 2).div_const 4)) fun n => hm n z).trans_eq (by ring)

/-- Preserve all nonzero tensor prices on passage to the completion. -/
private theorem spectral_completion {T : Type} [PseudoMetricSpace T] [DecidableEq T]
    [DecidableEq (UniformSpace.Completion T)] (S : SpectralSpace K T) :
    ∃ Q : SpectralSpace K (UniformSpace.Completion T),
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → T) (A : PartyTensor K I)
        (y : ∀ i, A.Index i), A.entry y ≠ 0 →
        Q.toPricedSpace.price (fun i => ↑(z i)) A = S.toPricedSpace.price z A := by
  have hseq (a : UniformSpace.Completion T) :
      ∃ u : ℕ → T, Tendsto (fun n => ((u n : T) : UniformSpace.Completion T)) atTop (𝓝 a) := by
    obtain ⟨u, hu, ha⟩ :=
      mem_closure_iff_seq_limit.1 (UniformSpace.Completion.denseRange_coe (α := T) a)
    choose u' hu' using hu
    exact ⟨u', by simpa only [hu'] using ha⟩
  choose u hu using hseq
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have h (a : UniformSpace.Completion T) :
      Tendsto (fun n => (↑(u a n) : UniformSpace.Completion T)) U (𝓝 a) :=
    (hu a).mono_left (Ultrafilter.of_le _)
  obtain ⟨Q, _, hQ⟩ := SpectralSpace.exists_of_rescaled_family
    (fun _ : ℕ => S) U (fun n a => u a n) (fun _ => 1)
    (fun a b => by simpa only [one_mul, UniformSpace.Completion.dist_eq] using (h a).dist (h b))
  refine ⟨Q, fun {I} _ _ z A y hy => ?_⟩
  refine tendsto_nhds_unique (hQ (fun i => ↑(z i)) A y hy) ?_
  simp only [one_mul]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hzero : Tendsto (fun n => ∑ i, dist (u ↑(z i) n) (z i) *
      Real.log (Fintype.card (A.Index i))) U (𝓝 0) := by
    simpa only [UniformSpace.Completion.dist_eq, dist_self, zero_mul, sum_const_zero] using
      tendsto_finsetSum univ (fun i _ =>
        ((h ↑(z i)).dist (tendsto_const_nhds (x := (↑(z i) : UniformSpace.Completion T)))).mul_const
          (Real.log (Fintype.card (A.Index i))))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
  rw [Real.dist_eq]
  exact S.toPricedSpace.transport _ _ A hy

/-- Complete the term model using its named midpoints. -/
private theorem complete_terms {d : FreeMagma V → FreeMagma V → ℝ} (hd : IsPrice K d)
    (hmid : ∀ s t, d s (s * t) ≤ d s t / 2 ∧ d t (s * t) ≤ d s t / 2) :
    letI : PseudoMetricSpace (FreeMagma V) :=
      { dist := d, dist_self := hd.self, dist_comm := hd.symm, dist_triangle := hd.triangle }
    CompleteCAT0Space (UniformSpace.Completion (FreeMagma V)) := by
  let : PseudoMetricSpace (FreeMagma V) :=
    { dist := d, dist_self := hd.self, dist_comm := hd.symm, dist_triangle := hd.triangle }
  have hdd : ∀ s t : FreeMagma V, dist s t = d s t := fun _ _ => rfl
  refine prop_space_completion UniformSpace.Completion.denseRange_coe ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  refine ⟨(((s * t) : FreeMagma V) : UniformSpace.Completion (FreeMagma V)), ?_⟩
  rintro _ ⟨z, rfl⟩
  simp only [UniformSpace.Completion.dist_eq, hdd]
  exact (isPrice_sq_le_of_mid hd s t (s * t) z (D := d s t / 2)
    (hmid s t).1 (hmid s t).2 (by ring)).trans_eq (by ring)

/-- **Paper: Proposition C.3.** Every price `w` on a set `V` is the pull-back of the metric of a
price space: a complete CAT(0) space whose metric is a price. -/
theorem exists_completeCAT0Space_of_isPrice {V : Type} {w : V → V → ℝ} (hw : IsPrice K w) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (f : V → X),
      IsPrice K (fun a b : X => dist a b) ∧ ∀ a b, dist (f a) (f b) = w a b := by
  classical
  obtain ⟨d, hd, hof, hmid, _⟩ := prop_space_midpoints (K := K) (w := w) (IsPrice K)
    (hw.comp _) (fun _ h => h) (by
      intro d hd
      obtain ⟨e, he, h1, h2⟩ := IsPrice.exists_extend_of_weights hd (Q := FreeMagma V × FreeMagma V)
        (Λ := Fin 2) (fun _ => 1 / 2) (fun _ => by norm_num) (by simp)
        (fun l κ => if l = 0 then κ.1 else κ.2)
      refine ⟨e, fun n => he.comp _, h1, fun s t => ?_⟩
      have g1 := h2 (Sum.inl s) (Sum.inr (s, t))
      have g2 := h2 (Sum.inl t) (Sum.inr (s, t))
      simp only [Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, id, ite_true, Fin.isValue,
        one_ne_zero, ite_false, hd.self] at g1 g2
      rw [hd.symm t s] at g2
      exact ⟨by linarith, by linarith⟩)
  let : PseudoMetricSpace (FreeMagma V) :=
    { dist := d, dist_self := hd.self, dist_comm := hd.symm, dist_triangle := hd.triangle }
  obtain ⟨S⟩ := (SpectralSpace.nonempty_iff_isPrice (K := K) (X := FreeMagma V)).mpr hd
  obtain ⟨Q, _⟩ := spectral_completion S
  refine ⟨_, inferInstance, complete_terms hd hmid, fun v => ↑(FreeMagma.of v),
    Q.toPricedSpace_hasExactWirePrices.isPrice_dist, fun a b => ?_⟩
  rw [UniformSpace.Completion.dist_eq]
  exact hof a b

/-- Original strengthening for a finite spectral point. The complete CAT(0) realization
preserves every wire distance and simultaneously realizes the logarithmic prices
of all tensors with a nonzero entry. -/
theorem exists_completeCAT0Space_of_spectralPoint [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SpectralPoint K V) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteCAT0Space X) (_ : DecidableEq X)
      (S : SpectralSpace K X) (f : V → X),
      (∀ a b, dist (f a) (f b) = F.wireExponent a b) ∧
      ∀ (T : PartyTensor K V) (y : ∀ i, T.Index i), T.entry y ≠ 0 →
        S.toPricedSpace.price f T = Real.log (F T) := by
  classical
  -- Retain a finite realization at each stage, with no fixed bound on its size.
  let P (d : FreeMagma V → FreeMagma V → ℝ) := ∃ (A : Type) (_ : Fintype A)
      (_ : DecidableEq A) (G : SpectralPoint K A) (z : FreeMagma V → A),
      (∀ s t, G.wireExponent (z s) (z t) = d s t) ∧
      G.pull (z ∘ FreeMagma.of) = F
  have start : P (fun s t => F.wireExponent (base s) (base t)) :=
    ⟨V, inferInstance, inferInstance, F, base, fun _ _ => rfl, F.pull_id⟩
  have price (d) (h : P d) : IsPrice K d := by
    obtain ⟨A, _, _, G, z, h, _⟩ := h
    exact (funext fun s => funext (h s)) ▸ (isPrice_wireExponent G).comp z
  obtain ⟨d, hd, hof, hmid, D, hP, hlim⟩ :=
    prop_space_midpoints (w := F.wireExponent) P start price (by
      rintro d ⟨A, _, _, G, z, hz, hT⟩
      obtain ⟨G', _, hb, he⟩ := G.exists_extend_keep (fun _ : Fin 2 => 1 / 2)
        (fun _ => by norm_num) (by norm_num) ![Prod.fst, Prod.snd]
      let g := Sum.map z (Prod.map z z)
      refine ⟨fun s t => G'.wireExponent (g s) (g t), fun n => ?_,
        fun s t => ?_, fun s t => ?_⟩
      · refine ⟨_, _, _, G', g ∘ place n, fun _ _ => rfl, ?_⟩
        have hz' : (g ∘ place n) ∘ FreeMagma.of = Sum.inl ∘ (z ∘ FreeMagma.of) := by
          funext v
          simp [g, place]
        rw [hz', ← G'.pull_comp, he, hT]
      · change G'.wireExponent (Sum.inl (z s)) (Sum.inl (z t)) = _
        rw [← G'.pull_wireExponent, he, hz]
      · have h1 := hb (.inl (z s)) (.inr (z s, z t))
        have h2 := hb (.inl (z t)) (.inr (z s, z t))
        simp only [Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, id_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, G.wireExponent_self, G.wireExponent_comm (z t) (z s)] at h1 h2
        rw [← hz]
        exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩)
  let : PseudoMetricSpace (FreeMagma V) :=
    { dist := d, dist_self := hd.self, dist_comm := hd.symm, dist_triangle := hd.triangle }
  choose A a b G z hz ht using hP
  let (n : ℕ) := a n
  let (n : ℕ) := b n
  let (n : ℕ) := (G n).wirePseudoMetricSpace
  have hn (n : ℕ) : Nonempty (A n) := ⟨z n (.of (Classical.arbitrary V))⟩
  choose S hs using fun n => SpectralSpace.exists_of_wireExponent (G n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨Q, _, hQ⟩ := SpectralSpace.exists_of_rescaled_family (E := FreeMagma V)
    S U z (fun _ => 1) (by
      intro s t
      change Tendsto (fun n => 1 * (G n).wireExponent (z n s) (z n t)) U (𝓝 (d s t))
      simp only [one_mul, hz]
      exact (hlim s t).mono_left (Ultrafilter.of_le _))
  obtain ⟨R, hR⟩ := spectral_completion Q
  refine ⟨_, inferInstance, complete_terms hd hmid, _, R, fun v => ↑(FreeMagma.of v),
    fun a b => ?_, ?_⟩
  · rw [UniformSpace.Completion.dist_eq]
    exact hof a b
  intro T y hy
  rw [hR FreeMagma.of T y hy]
  refine tendsto_nhds_unique (hQ FreeMagma.of T y hy) (tendsto_const_nhds.congr ?_)
  intro n
  rw [one_mul, hs n _ _ _ hy, ← SpectralPoint.pull_apply, ht]

/-- **Asymptotic restriction via complete CAT(0) spaces.** A nonzero supply suffices with
arbitrarily small exponential overhead precisely when every placement in every complete
CAT(0) spectral space respects the price inequality. Zero demand is allowed. -/
theorem pow_le_iff_forall_priceBits_le [Fintype V] [DecidableEq V] [Nonempty V]
    {s t : PartyTensor K V} (ht : ∃ x, t.entry x ≠ 0) :
    (∀ k : ℕ, ∃ C : ℕ, ∀ r : ℕ, s ^ (k * r) ≤ unit K V (C * 2 ^ r) * t ^ (k * r)) ↔
    ∀ (X : Type) [MetricSpace X] [CompleteCAT0Space X] [DecidableEq X]
      (S : SpectralSpace K X) (z : V → X),
      S.toPricedSpace.priceBits z s ≤ S.toPricedSpace.priceBits z t := by
  classical
  by_cases hs : ∃ x, s.entry x ≠ 0
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    have pos (F : SpectralPoint K V) : 0 < F s := one_pos.trans_le (F.toUpperFunctional.one_le hx)
    have log2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [PricedSpace.priceBits, show ∃ x, s.entry x ≠ 0 from ⟨x, hx⟩,
      show ∃ y, t.entry y ≠ 0 from ⟨y, hy⟩, ite_true, WithBot.coe_le_coe,
      div_le_div_iff_of_pos_right log2]
    constructor
    · intro h X _ _ _ S z
      let F := S.toPricedSpace.point z
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (pos F) ?_) (S.toPricedSpace.scale_nonneg z)
      refine le_of_forall_pow_le_poly_mul_pow (C := 2) 0 fun k => ?_
      obtain ⟨C, hc⟩ := h k
      rw [pow_zero, mul_one]
      refine le_of_forall_pow_le_poly_mul_pow (C := C) 0 fun r => ?_
      have le := (F.toUpperFunctional.monotone (hc r)).trans
        ((F.map_mul _ _).le.trans (mul_le_mul_of_nonneg_right
          (F.toUpperFunctional.le_of_le_unit le_rfl) (F.nonneg _)))
      simpa [F.map_pow, pow_mul, mul_pow, mul_assoc] using le
    · intro h
      refine (AdditiveSpectralPoint.forall_le_iff_pow_le ⟨y, hy⟩).mp fun F => ?_
      obtain ⟨X, m, c, e, S, z, _, he⟩ :=
        exists_completeCAT0Space_of_spectralPoint F.toSpectralPoint
      have le := h X S z
      rw [he s x hx, he t y hy, Real.log_le_log_iff (pos _)
        (one_pos.trans_le (F.toSpectralPoint.toUpperFunctional.one_le hy))] at le
      exact le
  · have hz : ∀ x, s.entry x = 0 := by simpa using hs
    rw [← AdditiveSpectralPoint.forall_le_iff_pow_le ht]
    exact iff_of_true (fun F => by
      have h := F.toSpectralPoint.toUpperFunctional.eq_zero hz
      exact (show F.toSpectralPoint s ≤ F.toSpectralPoint t from
        h.le.trans (F.toSpectralPoint.nonneg _)))
      (fun _ _ _ _ S z => by rw [(S.toPricedSpace.priceBits_eq_bot_iff z s).mpr hz]; exact bot_le)

end Space

end Cslib.Circuits.Arithmetic.Separation.Curvature
