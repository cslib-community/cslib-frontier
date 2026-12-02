/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LampChart.Graph
public import CslibFrontier.Foundations.Geometry.CAT0.NestedBarycenter
public import CslibFrontier.Foundations.Geometry.CAT0.Exchange
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Changing one lamp through the batches

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "Changing one lamp through the
batches"].** Let `p` place the states of the lamp graph in a complete CAT(0) space with every
squared edge length at most its cost. For an array `g` and batches `y`, the point `T(g, y)`
averages `p(g, θ, reports of y under θ)` over independent layouts `θ_a ∼ q` by nested
barycenters, the last batch first (`Cslib.Probability.LampChart.Tpt`).

The paper compares the change of one lamp by a uniform word `x` along two routes: with independent
batches, and with the batches of the hash chain of `x` itself, whose reports put `x` on their
list. Replacing the batches one at a time costs, in root mean square, the separation `J` of
barycentric tests times `√(r_a cf)` per batch, up to the error of the hash chain's law; the middle
step costs `√(cl + cS τ)`. Against the separation of the placement, this gives
(`Cslib.Probability.LampChart.separation_le`)
`(√D₀ - 2 √cS) / √M ≤ 2 ∑ₐ √(rₐ cf J² + 4 cS tvₐ) + √(cl + cS τ)`.

## Main definitions

* `Cslib.Probability.LampChart.readRep`: the report of a batch, the layout bits of its first
  letters.
* `Cslib.Probability.LampChart.Tpt`: the nested barycenter `T(g, y)`.

## Main results

* `Cslib.Probability.LampChart.separation_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.LampChart

/-! ### Averages over finite products -/

section Expect

/-- **Resampling one coordinate** of a uniform point of a finite product leaves its law
unchanged. -/
theorem expect_expect_update {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → Type*}
    [∀ c, Fintype (β c)] [∀ c, Nonempty (β c)] (a : κ) (G : (∀ c, β c) → ℝ) :
    𝔼 y, 𝔼 w : β a, G (Function.update y a w) = 𝔼 y, G y := by
  classical
  set e := Equiv.piSplitAt a β
  have hupd (x : β a) (f : ∀ c : {c // c ≠ a}, β c) (w : β a) :
      Function.update (e.symm (x, f)) a w = e.symm (w, f) := by
    funext c
    by_cases hc : c = a
    · subst hc; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hc]
  have hsum : ∑ y, ∑ w : β a, G (Function.update y a w) =
      Fintype.card (β a) * ∑ y, G y := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [hupd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  have hβ : (0 : ℝ) < Fintype.card (β a) := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card (∀ c, β c) := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, hsum]
  field_simp

/-- **Minkowski's inequality for root mean squares** along a path: if `0 ≤ D ≤ ∑ₖ fₖ`, then
`√(𝔼 D²) ≤ ∑ₖ √(𝔼 fₖ²)`. -/
theorem sqrt_expect_sq_le_sum {Ω κ : Type*} [Fintype Ω] [Nonempty Ω] (K : Finset κ)
    (D : Ω → ℝ) (f : κ → Ω → ℝ) (hD : ∀ ω, 0 ≤ D ω)
    (hle : ∀ ω, D ω ≤ ∑ k ∈ K, f k ω) :
    √(𝔼 ω, D ω ^ 2) ≤ ∑ k ∈ K, √(𝔼 ω, f k ω ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hnorm (g : Ω → ℝ) : √(𝔼 ω, g ω ^ 2) = ‖(WithLp.toLp 2 g : EuclideanSpace ℝ Ω)‖ /
      √(Fintype.card Ω) := by
    rw [EuclideanSpace.norm_eq, Fintype.expect_eq_sum_div_card, Real.sqrt_div' _ hN.le]
    simp [Real.norm_eq_abs, sq_abs]
  have h1 : 𝔼 ω, D ω ^ 2 ≤ 𝔼 ω, (∑ k ∈ K, f k ω) ^ 2 :=
    Finset.expect_le_expect fun ω _ => pow_le_pow_left₀ (hD ω) (hle ω) 2
  have h2 : (WithLp.toLp 2 (fun ω => ∑ k ∈ K, f k ω) : EuclideanSpace ℝ Ω) =
      ∑ k ∈ K, (WithLp.toLp 2 (f k) : EuclideanSpace ℝ Ω) := by
    ext ω; simp
  calc √(𝔼 ω, D ω ^ 2) ≤ √(𝔼 ω, (∑ k ∈ K, f k ω) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ‖(WithLp.toLp 2 (fun ω => ∑ k ∈ K, f k ω) : EuclideanSpace ℝ Ω)‖ /
          √(Fintype.card Ω) := hnorm _
    _ ≤ (∑ k ∈ K, ‖(WithLp.toLp 2 (f k) : EuclideanSpace ℝ Ω)‖) / √(Fintype.card Ω) := by
        rw [h2]; gcongr; exact norm_sum_le _ _
    _ = ∑ k ∈ K, √(𝔼 ω, f k ω ^ 2) := by rw [Finset.sum_div]; simp only [hnorm]

end Expect

/-! ### Reports, chains and the averaged points -/

section Setup

variable {n : ℕ} {r : ℕ → ℕ} {ι : Type} {P M : ℕ} (b : ι → Fin n → Bool) (cut : ℕ → ι → ℕ)

/-- **The report of a batch** under a layout: the layout bits of its first `cut` letters, then
zeros. -/
@[expose] def readRep (a : ℕ) (ℓ : ι) (y : Batch n r a) : Fin (r a) → Bool :=
  fun k => decide ((k : ℕ) < cut a ℓ) && b ℓ (y k)

/-- The batches of all stages. -/
abbrev Batches (n : ℕ) (r : ℕ → ℕ) (P : ℕ) : Type := ∀ a : Fin P, Batch n r a

/-- The reports of batches under a chart. -/
@[expose] def repOf (θ : Fin P → ι) (y : Batches n r P) : Reports r P :=
  fun a => readRep b cut a (θ a) (y a)

/-- The batches of the hash chain of a word. -/
@[expose] def chainB (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (x : Batch n r 0) :
    Batches n r P :=
  fun a => HashChain.chain σ x a

/-- The first `a` batches from the hash chain of `x`, the others from `y`. -/
@[expose] def mixB (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (a : ℕ) (x : Batch n r 0)
    (y : Batches n r P) : Batches n r P :=
  fun c => if (c : ℕ) < a then HashChain.chain σ x c else y c

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] (q : ι → ℝ)
  (hq : ∀ ℓ, 0 ≤ q ℓ) (p : State n r ι P M → Y)

/-- The placed states of an array and batches, as a function of the chart. -/
@[expose] def Fpl (g : Fin M → Batch n r 0) (y : Batches n r P) : (Fin P → ι) → Y :=
  fun θ => p (g, θ, repOf b cut θ y)

variable [Fintype ι] [Nonempty ι]

/-- **The averaged point** `T(g, y)`: the placed states averaged over the chart by nested
barycenters, the last batch first. -/
@[expose] noncomputable def Tpt (g : Fin M → Batch n r 0) (y : Batches n r P) : Y :=
  CAT0.nest q hq (Fpl b cut p g y) 0 P fun _ => Classical.arbitrary ι

/-- **The averaged point is near the reference state**: every change of the chart and the reports
costs at most `cS`. -/
theorem dist_Tpt_ref_sq_le (hq1 : ∑ ℓ, q ℓ = 1) {cS : ℝ} (θ₀ : Fin P → ι)
    (hSame : ∀ u v : State n r ι P M, u.1 = v.1 → dist (p u) (p v) ^ 2 ≤ cS)
    (g : Fin M → Batch n r 0) (y : Batches n r P) :
    dist (Tpt b cut q hq p g y) (p (ref θ₀ g)) ^ 2 ≤ cS := by
  have hconst := CAT0.nest_const q hq hq1 (p (ref θ₀ g)) 0 P
    (fun _ : Fin P => Classical.arbitrary ι)
  unfold Tpt
  conv_lhs => rw [← hconst]
  refine (CAT0.dist_nest_sq_le hq1 _ _ 0 P _).trans ?_
  refine (CAT0.nestEx_mono q hq (ψ := fun _ => cS)
    (fun θ => hSame (g, θ, repOf b cut θ y) (ref θ₀ g) rfl) 0 P _).trans
    (le_of_eq ?_)
  exact CAT0.nestEx_const q hq1 cS 0 P _

end Setup

/-! ### Changing the letters of one batch -/

section Letters

variable {n : ℕ} [NeZero n] {r : ℕ → ℕ} {ι : Type} [Fintype ι] {P M : ℕ}
  (b : ι → Fin n → Bool) (cut : ℕ → ι → ℕ)
  {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] (q : ι → ℝ)
  (hq : ∀ ℓ, 0 ≤ q ℓ) (p : State n r ι P M → Y)
  (g : Fin M → Batch n r 0) (H : Reports r P) (y : Batches n r P) (a : Fin P)
  (θ : Fin P → ι)

/-- The reports with the prefix `H` before the batch `a`, and the reports of `y` from it on. -/
@[expose] def Rb (θ' : Fin P → ι) : Reports r P := fun c =>
  if (c : ℕ) < a then H c else readRep b cut c (θ' c) (y c)

/-- The reports with the prefix `H`, the word `w` at the batch `a` and `y` after it. -/
@[expose] def Rw (θ' : Fin P → ι) (w : Batch n r a) : Reports r P :=
  Rb b cut H (Function.update y a w) a θ'

/-- The inner point: the placed states with the prefix reports `H` and the word `w` at the batch
`a`, averaged over the layouts from `a` on. -/
@[expose] noncomputable def fw (w : Batch n r a) : Y :=
  CAT0.nest q hq (fun θ' => p (g, θ', Rw b cut H y a θ' w)) a P θ

/-- The report of the batch `a` under `ℓ`, with the bit of the letter `k` set to `β` if it is
read. -/
@[expose] def rk (w : Batch n r a) (k : Fin (r a)) (ℓ : ι) (β : Bool) : Fin (r a) → Bool :=
  fun k' => if k' = k then (decide ((k : ℕ) < cut a ℓ) && β) else readRep b cut a ℓ w k'

/-- The test points: the layout `ℓ` at the batch `a`, the bit `β` for the letter `k`, averaged
over the later layouts. -/
@[expose] noncomputable def zc (w : Batch n r a) (k : Fin (r a)) (ℓ : ι) (β : Bool) : Y :=
  CAT0.nest q hq (fun θ' => p (g, θ', Function.update (Rb b cut H y a θ') a (rk b cut a w k ℓ β)))
    (a + 1) P (Function.update θ a ℓ)

omit [NeZero n] [Fintype ι] in
theorem Rw_update_eq (w : Batch n r a) (k : Fin (r a)) (i : Fin n) (ℓ : ι) {θ'' : Fin P → ι}
    (hθ : θ'' a = ℓ) :
    Rw b cut H y a θ'' (Function.update w k i) =
      Function.update (Rb b cut H y a θ'') a (rk b cut a w k ℓ (b ℓ i)) := by
  funext c
  rcases eq_or_ne c a with rfl | hc
  · rw [Function.update_self]
    simp only [Rw, Rb, lt_self_iff_false, ↓reduceIte, Function.update_self, hθ]
    funext k'
    simp only [readRep, rk]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk]
  · rw [Function.update_of_ne hc]
    simp only [Rw, Rb, Function.update_of_ne hc]

omit [NeZero n] in
/-- **The inner point of a changed letter** is the barycenter of the test points. -/
theorem fw_update (w : Batch n r a) (k : Fin (r a)) (i : Fin n) :
    fw b cut q hq p g H y a θ (Function.update w k i) =
      CAT0.bary q hq fun ℓ => zc b cut q hq p g H y a θ w k ℓ (b ℓ i) := by
  unfold fw
  rw [CAT0.nest_of_lt q hq ⟨a.isLt, a.isLt⟩]
  congr 1
  funext ℓ
  refine CAT0.nest_congr q hq (a + 1) (fun _ _ => rfl)
    fun θ'' h'' => ?_
  have hθ : θ'' a = ℓ := by
    have := @h'' a (Or.inl (Nat.lt_succ_self _))
    rw [← this]; simp
  rw [Rw_update_eq b cut H y a w k i ℓ hθ]

omit [NeZero n] in
/-- The test points do not depend on the letter `k` itself. -/
theorem zc_update (w : Batch n r a) (k : Fin (r a)) (i : Fin n) :
    zc b cut q hq p g H y a θ (Function.update w k i) k = zc b cut q hq p g H y a θ w k := by
  have : ∀ ℓ β, rk b cut a (Function.update w k i) k ℓ β = rk b cut a w k ℓ β := fun ℓ β => by
    funext k'
    by_cases hk : k' = k
    · simp [rk, hk]
    · simp [rk, readRep, hk]
  funext ℓ β
  simp only [zc, this]

variable {q hq p}

omit [NeZero n] in
/-- **The two bits of a test are one flip apart.** -/
theorem dist_zc_bit_sq_le (hq1 : ∑ ℓ, q ℓ = 1) {cf : ℝ} (hcf : 0 ≤ cf)
    (hFlip : ∀ u v : State n r ι P M, u.1 = v.1 → OneBit u.chart v.chart u.reports v.reports →
      dist (p u) (p v) ^ 2 ≤ cf) (w : Batch n r a) (k : Fin (r a)) (ℓ : ι) :
    dist (zc b cut q hq p g H y a θ w k ℓ false) (zc b cut q hq p g H y a θ w k ℓ true) ^ 2 ≤
      cf := by
  refine (CAT0.dist_nest_sq_le hq1 _ _ (a + 1) P _).trans ?_
  refine (CAT0.nestEx_mono q hq (ψ := fun _ => cf) (fun θ'' => ?_) (a + 1) P _).trans
    (le_of_eq (CAT0.nestEx_const q hq1 cf (a + 1) P _))
  by_cases hk : (k : ℕ) < cut a ℓ
  · refine hFlip _ _ rfl ⟨rfl, a, k, ?_⟩
    simp only [State.reports, Function.update_self, Function.update_idem]
    congr 1
    funext k'
    by_cases hk' : k' = k
    · subst hk'; simp [rk, hk]
    · simp [rk, hk']
  · have : rk b cut a w k ℓ false = rk b cut a w k ℓ true := by
      funext k'; simp [rk, hk]
    rw [this, dist_self]
    simpa using hcf

omit [NeZero n] in
/-- **The tests have diameter at most a batch change.** -/
theorem dist_zc_sq_le (hq1 : ∑ ℓ, q ℓ = 1) {cb : ℝ}
    (hBatch : ∀ (u v : State n r ι P M) (c : Fin P), u.1 = v.1 →
      AgreeOff c u.chart v.chart u.reports v.reports → dist (p u) (p v) ^ 2 ≤ cb)
    (w : Batch n r a) (k : Fin (r a)) (ℓ ℓ' : ι) (β β' : Bool) :
    dist (zc b cut q hq p g H y a θ w k ℓ β) (zc b cut q hq p g H y a θ w k ℓ' β') ^ 2 ≤ cb := by
  have hre : zc b cut q hq p g H y a θ w k ℓ' β' = CAT0.nest q hq (fun θ'' =>
      p (g, Function.update θ'' a ℓ', Function.update (Rb b cut H y a (Function.update θ'' a ℓ'))
        a (rk b cut a w k ℓ' β'))) (a + 1) P (Function.update θ a ℓ) := by
    unfold zc
    rw [← Function.update_idem (a := a) ℓ ℓ' θ]
    exact CAT0.nest_update_below q hq _ ℓ' (a + 1) (Nat.lt_succ_self _) _
  rw [hre]
  refine (CAT0.dist_nest_sq_le hq1 _ _ (a + 1) P _).trans ?_
  refine (CAT0.nestEx_mono q hq (ψ := fun _ => cb) (fun θ'' => ?_) (a + 1) P _).trans
    (le_of_eq (CAT0.nestEx_const q hq1 cb (a + 1) P _))
  refine hBatch _ _ a rfl fun c hc => ⟨by simp [State.chart, Function.update_of_ne hc], ?_⟩
  simp only [State.reports, Function.update_of_ne hc, Rb]

omit [NeZero n] in
/-- **One letter**: changing the letter `k` of the batch `a` moves the inner point, in mean
square, by at most `cf J²`. -/
theorem letter_bound (hq1 : ∑ ℓ, q ℓ = 1) {cf cb J : ℝ} (hcf : 0 ≤ cf)
    (hFlip : ∀ u v : State n r ι P M, u.1 = v.1 → OneBit u.chart v.chart u.reports v.reports →
      dist (p u) (p v) ^ 2 ≤ cf)
    (hBatch : ∀ (u v : State n r ι P M) (c : Fin P), u.1 = v.1 →
      AgreeOff c u.chart v.chart u.reports v.reports → dist (p u) (p v) ^ 2 ≤ cb)
    (hJ : ∀ (z : ι → Bool → Y) (u : Fin n → Y), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
      (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
      (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
      𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2)
    [NeZero n] (k : Fin (r a)) :
    𝔼 w : Batch n r a, 𝔼 i : Fin n,
      dist (fw b cut q hq p g H y a θ w) (fw b cut q hq p g H y a θ (Function.update w k i)) ^ 2 ≤
        cf * J ^ 2 := by
  have hres := expect_expect_update (β := fun _ : Fin (r a) => Fin n) k fun w => 𝔼 i : Fin n,
    dist (fw b cut q hq p g H y a θ w) (fw b cut q hq p g H y a θ (Function.update w k i)) ^ 2
  rw [← hres]
  refine (Finset.expect_le_expect fun w _ => ?_).trans
    (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
  simp only [Function.update_idem]
  have hu : ∀ i, CAT0.IsBarycenter q (fun ℓ => zc b cut q hq p g H y a θ w k ℓ (b ℓ i))
      (fw b cut q hq p g H y a θ (Function.update w k i)) := fun i => by
    rw [fw_update]; exact CAT0.isBarycenter_bary q hq _
  exact hJ _ _ (fun ℓ => dist_zc_bit_sq_le b cut g H y a θ hq1 hcf hFlip w k ℓ)
    (fun ℓ β ℓ' β' => dist_zc_sq_le b cut g H y a θ hq1 hBatch w k ℓ ℓ' β β') hu

omit [NeZero n] in
/-- **One batch**: replacing the batch `a` by an independent word moves the inner point, in mean
square, by at most `r_a cf J²`. -/
theorem batch_bound (hq1 : ∑ ℓ, q ℓ = 1) {cf cb J : ℝ} (hcf : 0 ≤ cf)
    (hFlip : ∀ u v : State n r ι P M, u.1 = v.1 → OneBit u.chart v.chart u.reports v.reports →
      dist (p u) (p v) ^ 2 ≤ cf)
    (hBatch : ∀ (u v : State n r ι P M) (c : Fin P), u.1 = v.1 →
      AgreeOff c u.chart v.chart u.reports v.reports → dist (p u) (p v) ^ 2 ≤ cb)
    (hJ : ∀ (z : ι → Bool → Y) (u : Fin n → Y), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
      (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
      (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
      𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2)
    [NeZero n] :
    𝔼 w : Batch n r a, 𝔼 w' : Batch n r a,
      dist (fw b cut q hq p g H y a θ w) (fw b cut q hq p g H y a θ w') ^ 2 ≤
        r a * (cf * J ^ 2) := by
  refine (CAT0.expect_dist_sq_le_sum_expect_update (α := fun _ : Fin (r a) => Fin n)
    (fw b cut q hq p g H y a θ)).trans ?_
  calc ∑ k : Fin (r a), 𝔼 v : Batch n r a, 𝔼 i : Fin n,
        dist (fw b cut q hq p g H y a θ v) (fw b cut q hq p g H y a θ (Function.update v k i)) ^ 2
      ≤ ∑ _k : Fin (r a), cf * J ^ 2 := Finset.sum_le_sum fun k _ =>
        letter_bound b cut g H y a θ hq1 hcf hFlip hBatch hJ k
    _ = r a * (cf * J ^ 2) := by simp

omit [NeZero n] in
/-- The inner point uses the prefix only before the batch `a`. -/
theorem fw_prefix {H' : Reports r P} (hH : ∀ c : Fin P, (c : ℕ) < a → H c = H' c)
    (w : Batch n r a) : fw b cut q hq p g H y a θ w = fw b cut q hq p g H' y a θ w := by
  have : ∀ θ', Rw b cut H y a θ' w = Rw b cut H' y a θ' w := fun θ' => by
    funext c
    simp only [Rw, Rb]
    split_ifs with hc
    · exact hH c hc
    · rfl
  simp only [fw, this]

omit [NeZero n] in
/-- The inner point does not use the batch `a` of `y`. -/
theorem fw_update_y (w' w : Batch n r a) :
    fw b cut q hq p g H (Function.update y a w') a θ w = fw b cut q hq p g H y a θ w := by
  simp only [fw, Rw, Function.update_idem]

omit [NeZero n] in
/-- **The inner point is near the reference state.** -/
theorem dist_fw_ref_sq_le (hq1 : ∑ ℓ, q ℓ = 1) {cS : ℝ} (θ₀ : Fin P → ι)
    (hSame : ∀ u v : State n r ι P M, u.1 = v.1 → dist (p u) (p v) ^ 2 ≤ cS)
    (w : Batch n r a) : dist (fw b cut q hq p g H y a θ w) (p (ref θ₀ g)) ^ 2 ≤ cS := by
  have hconst := CAT0.nest_const q hq hq1 (p (ref θ₀ g)) a P θ
  unfold fw
  conv_lhs => rw [← hconst]
  refine (CAT0.dist_nest_sq_le hq1 _ _ a P _).trans ?_
  refine (CAT0.nestEx_mono q hq (ψ := fun _ => cS)
    (fun θ' => hSame (g, θ', Rw b cut H y a θ' w) (ref θ₀ g) rfl) a P _).trans
    (le_of_eq (CAT0.nestEx_const q hq1 cS a P _))

end Letters

/-! ### Replacing one batch -/

section Step

variable {n : ℕ} [NeZero n] {r : ℕ → ℕ} {ι : Type} [Fintype ι] {P M : ℕ}
  (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (b : ι → Fin n → Bool) (cut : ℕ → ι → ℕ)
  {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [Nonempty Y] {q : ι → ℝ}
  {hq : ∀ ℓ, 0 ≤ q ℓ} {p : State n r ι P M → Y}

omit [NeZero n] in
/-- With the first `a` batches from the chain, the inner point is that of the word `y a`. -/
theorem nest_mixB (g : Fin M → Batch n r 0) (a : Fin P) (x : Batch n r 0) (y : Batches n r P)
    (θ : Fin P → ι) :
    CAT0.nest q hq (Fpl b cut p g (mixB σ a x y)) a P θ =
      fw b cut q hq p g (repOf b cut θ (chainB σ x)) y a θ (y a) := by
  unfold fw
  refine CAT0.nest_congr q hq a (fun _ _ => rfl) fun θ'' h'' => ?_
  simp only [Fpl, Rw, Function.update_eq_self]
  congr 3
  funext c
  simp only [repOf, Rb, mixB]
  split_ifs with hc
  · rw [@h'' c (Or.inl hc)]; rfl
  · rfl

omit [NeZero n] in
/-- With the first `a + 1` batches from the chain, the inner point is that of the chain's batch
`a`. -/
theorem nest_mixB_succ (g : Fin M → Batch n r 0) (a : Fin P) (x : Batch n r 0)
    (y : Batches n r P) (θ : Fin P → ι) :
    CAT0.nest q hq (Fpl b cut p g (mixB σ (a + 1) x y)) a P θ =
      fw b cut q hq p g (repOf b cut θ (chainB σ x)) y a θ (HashChain.chain σ x a) := by
  unfold fw
  refine CAT0.nest_congr q hq a (fun _ _ => rfl) fun θ'' h'' => ?_
  simp only [Fpl, Rw]
  congr 3
  funext c
  simp only [repOf, Rb, mixB]
  by_cases hc : (c : ℕ) < a
  · have hc' : (c : ℕ) < a + 1 := Nat.lt_succ_of_lt hc
    simp only [hc, hc', ↓reduceIte, @h'' c (Or.inl hc)]
    rfl
  · simp only [hc, ↓reduceIte]
    rcases eq_or_ne c a with rfl | hca
    · simp only [Nat.lt_succ_self, ↓reduceIte, Function.update_self]
    · have : ¬(c : ℕ) < a + 1 := fun h => hca (Fin.ext (by omega))
      simp only [this, ↓reduceIte, Function.update_of_ne hca]

omit [NeZero n] in
/-- **The fresh comparison**: with independent prefix reports and an independent word at the
batch `a`, the inner point moves in mean square by at most `r_a cf J²`. -/
theorem inner_fresh_bound (hq1 : ∑ ℓ, q ℓ = 1) {cf cb J : ℝ} (hcf : 0 ≤ cf)
    (hFlip : ∀ u v : State n r ι P M, u.1 = v.1 → OneBit u.chart v.chart u.reports v.reports →
      dist (p u) (p v) ^ 2 ≤ cf)
    (hBatch : ∀ (u v : State n r ι P M) (c : Fin P), u.1 = v.1 →
      AgreeOff c u.chart v.chart u.reports v.reports → dist (p u) (p v) ^ 2 ≤ cb)
    (hJ : ∀ (z : ι → Bool → Y) (u : Fin n → Y), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
      (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
      (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
      𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2)
    [NeZero n] (g : Fin M → Batch n r 0) (a : Fin P) (θ : Fin P → ι) :
    𝔼 y : Batches n r P, 𝔼 y' : Batches n r P,
      dist (fw b cut q hq p g (repOf b cut θ y') y a θ (y a))
        (fw b cut q hq p g (repOf b cut θ y') y a θ (y' a)) ^ 2 ≤ r a * (cf * J ^ 2) := by
  rw [Finset.expect_comm]
  -- resample the batch `a` of `y`
  have h1 (y' : Batches n r P) : 𝔼 y : Batches n r P,
      dist (fw b cut q hq p g (repOf b cut θ y') y a θ (y a))
        (fw b cut q hq p g (repOf b cut θ y') y a θ (y' a)) ^ 2 =
      𝔼 y : Batches n r P, 𝔼 w : Batch n r a,
        dist (fw b cut q hq p g (repOf b cut θ y') y a θ w)
          (fw b cut q hq p g (repOf b cut θ y') y a θ (y' a)) ^ 2 := by
    rw [← expect_expect_update (β := fun c : Fin P => Batch n r c) a]
    simp only [Function.update_self, fw_update_y]
  simp only [h1]
  -- resample the batch `a` of `y'`
  have h2 := expect_expect_update (β := fun c : Fin P => Batch n r c) a fun y' =>
    𝔼 y : Batches n r P, 𝔼 w : Batch n r a,
      dist (fw b cut q hq p g (repOf b cut θ y') y a θ w)
        (fw b cut q hq p g (repOf b cut θ y') y a θ (y' a)) ^ 2
  rw [← h2]
  have hpre (y' : Batches n r P) (w' : Batch n r a) :
      ∀ c : Fin P, (c : ℕ) < a →
        repOf b cut θ (Function.update y' a w') c = repOf b cut θ y' c := fun c hc => by
    have : c ≠ a := fun e => by rw [e] at hc; exact lt_irrefl _ hc
    simp only [repOf, Function.update_of_ne this]
  simp only [Function.update_self]
  refine (Finset.expect_le_expect fun y' _ => ?_).trans
    (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
  have h3 : 𝔼 w' : Batch n r a, 𝔼 y : Batches n r P, 𝔼 w : Batch n r a,
      dist (fw b cut q hq p g (repOf b cut θ (Function.update y' a w')) y a θ w)
        (fw b cut q hq p g (repOf b cut θ (Function.update y' a w')) y a θ w') ^ 2 =
      𝔼 y : Batches n r P, 𝔼 w : Batch n r a, 𝔼 w' : Batch n r a,
        dist (fw b cut q hq p g (repOf b cut θ y') y a θ w)
          (fw b cut q hq p g (repOf b cut θ y') y a θ w') ^ 2 := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun w' _ => ?_
    rw [fw_prefix b cut g _ y a θ (hpre y' w') w, fw_prefix b cut g _ y a θ (hpre y' w') w']
  rw [h3]
  refine (Finset.expect_le_expect fun y _ => ?_).trans
    (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
  exact batch_bound b cut g _ y a θ hq1 hcf hFlip hBatch hJ

omit [NeZero n] in
/-- **Replacing the batch `a`** by the chain's batch moves `T`, in mean square, by at most
`r_a cf J² + 4 cS tv`, where `tv` bounds the error of the chain's law (property 1). -/
theorem step_bound (hq1 : ∑ ℓ, q ℓ = 1) {cf cb cS J tv : ℝ} (hcf : 0 ≤ cf) (θ₀ : Fin P → ι)
    (hSame : ∀ u v : State n r ι P M, u.1 = v.1 → dist (p u) (p v) ^ 2 ≤ cS)
    (hFlip : ∀ u v : State n r ι P M, u.1 = v.1 → OneBit u.chart v.chart u.reports v.reports →
      dist (p u) (p v) ^ 2 ≤ cf)
    (hBatch : ∀ (u v : State n r ι P M) (c : Fin P), u.1 = v.1 →
      AgreeOff c u.chart v.chart u.reports v.reports → dist (p u) (p v) ^ 2 ≤ cb)
    (hJ : ∀ (z : ι → Bool → Y) (u : Fin n → Y), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
      (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
      (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
      𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2)
    [NeZero n] [Nonempty ι] (a : Fin P)
    (hP1 : ∀ (θ : Fin P → ι) (Φ : Reports r P → Batch n r a → ℝ) (B : ℝ),
      (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
      (∀ H H' w, (∀ c : Fin P, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
      𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
        𝔼 y' : Batches n r P, Φ (repOf b cut θ y') (y' a) + B * tv) :
    𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
      dist (Tpt b cut q hq p g (mixB σ a x y)) (Tpt b cut q hq p g (mixB σ (a + 1) x y)) ^ 2 ≤
        r a * (cf * J ^ 2) + 4 * cS * tv := by
  set θz : Fin P → ι := fun _ => Classical.arbitrary ι
  have hcS : 0 ≤ cS := by
    have := hSame (fun _ => 0, θz, fun _ _ => false) (fun _ => 0, θz, fun _ _ => false) rfl
    simpa using (sq_nonneg _).trans this
  set Φ : (Fin M → Batch n r 0) → (Fin P → ι) → Batches n r P → Reports r P → Batch n r a → ℝ :=
    fun g θ y H w => dist (fw b cut q hq p g H y a θ (y a)) (fw b cut q hq p g H y a θ w) ^ 2
  -- the outer layouts: contraction
  have hout (g : Fin M → Batch n r 0) (x : Batch n r 0) (y : Batches n r P) :
      dist (Tpt b cut q hq p g (mixB σ a x y)) (Tpt b cut q hq p g (mixB σ (a + 1) x y)) ^ 2 ≤
        CAT0.nestEx q (fun θ => Φ g θ y (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a))
          0 a θz := by
    unfold Tpt
    rw [CAT0.nest_split q hq _ 0 a (Nat.zero_le _) a.isLt.le,
      CAT0.nest_split q hq (Fpl b cut p g (mixB σ (a + 1) x y)) 0 a (Nat.zero_le _)
        a.isLt.le]
    refine (CAT0.dist_nest_sq_le hq1 _ _ 0 a _).trans (le_of_eq ?_)
    congr 1
    funext θ
    rw [nest_mixB, nest_mixB_succ]
  -- the bound on `Φ`
  have hΦ (g : Fin M → Batch n r 0) (θ : Fin P → ι) (y : Batches n r P) (H : Reports r P)
      (w : Batch n r a) : Φ g θ y H w ≤ 4 * cS := by
    have h1 := dist_fw_ref_sq_le (hq := hq) b cut g H y a θ hq1 θ₀ hSame (y a)
    have h2 := dist_fw_ref_sq_le (hq := hq) b cut g H y a θ hq1 θ₀ hSame w
    have h3 := dist_triangle_right (fw b cut q hq p g H y a θ (y a)) (fw b cut q hq p g H y a θ w)
      (p (ref θ₀ g))
    have hs1 : dist (fw b cut q hq p g H y a θ (y a)) (p (ref θ₀ g)) ≤ √cS :=
      Real.le_sqrt_of_sq_le h1
    have hs2 : dist (fw b cut q hq p g H y a θ w) (p (ref θ₀ g)) ≤ √cS := Real.le_sqrt_of_sq_le h2
    have : dist (fw b cut q hq p g H y a θ (y a)) (fw b cut q hq p g H y a θ w) ≤ 2 * √cS := by
      linarith
    calc Φ g θ y H w ≤ (2 * √cS) ^ 2 := pow_le_pow_left₀ dist_nonneg this 2
      _ = 4 * cS := by rw [mul_pow, Real.sq_sqrt hcS]; ring
  have hpre (g : Fin M → Batch n r 0) (θ : Fin P → ι) (y : Batches n r P) :
      ∀ H H' w, (∀ c : Fin P, (c : ℕ) < a → H c = H' c) → Φ g θ y H w = Φ g θ y H' w :=
    fun H H' w hH => by simp only [Φ, fw_prefix b cut g H y a θ hH]
  calc 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
        dist (Tpt b cut q hq p g (mixB σ a x y)) (Tpt b cut q hq p g (mixB σ (a + 1) x y)) ^ 2
      ≤ 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
          CAT0.nestEx q (fun θ => Φ g θ y (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a))
            0 a θz :=
        Finset.expect_le_expect fun g _ => Finset.expect_le_expect fun x _ =>
          Finset.expect_le_expect fun y _ => hout g x y
    _ = 𝔼 g : Fin M → Batch n r 0, 𝔼 y : Batches n r P, CAT0.nestEx q (fun θ =>
          𝔼 x : Batch n r 0, Φ g θ y (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a))
            0 a θz := by
        refine Finset.expect_congr rfl fun g _ => ?_
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [CAT0.nestEx_expect q _ 0 a]
    _ ≤ 𝔼 g : Fin M → Batch n r 0, 𝔼 y : Batches n r P, CAT0.nestEx q (fun θ =>
          𝔼 y' : Batches n r P, Φ g θ y (repOf b cut θ y') (y' a) + 4 * cS * tv) 0 a θz :=
        Finset.expect_le_expect fun g _ => Finset.expect_le_expect fun y _ =>
          CAT0.nestEx_mono q hq (fun θ => hP1 θ (Φ g θ y) (4 * cS)
            (fun H w => sq_nonneg _) (hΦ g θ y) (hpre g θ y)) 0 a θz
    _ = 𝔼 g : Fin M → Batch n r 0, CAT0.nestEx q (fun θ =>
          𝔼 y : Batches n r P, 𝔼 y' : Batches n r P, Φ g θ y (repOf b cut θ y') (y' a) +
            4 * cS * tv) 0 a θz := by
        refine Finset.expect_congr rfl fun g _ => ?_
        rw [← CAT0.nestEx_expect q _ 0 a]
        congr 1
        funext θ
        rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 𝔼 _g : Fin M → Batch n r 0, CAT0.nestEx q (fun _ => r a * (cf * J ^ 2) + 4 * cS * tv)
          0 a θz :=
        Finset.expect_le_expect fun g _ => CAT0.nestEx_mono q hq (fun θ => by
          have := inner_fresh_bound (hq := hq) b cut hq1 hcf hFlip hBatch hJ g a θ
          simp only [Φ]
          linarith) 0 a θz
    _ = _ := by
        rw [CAT0.nestEx_const q hq1 _ 0 a,
          Finset.expect_const Finset.univ_nonempty]

open Classical in
/-- **The middle step**: with the chain's own batches in place, a lamp increment by the word
uses the list move when the reports are typical: in mean square at most `cl + cS τ`. -/
theorem middle_bound (hq1 : ∑ ℓ, q ℓ = 1) {cS cl τ : ℝ} (hcl : 0 ≤ cl) (hcS : 0 ≤ cS)
    (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop)
    (hLamp : ∀ (u v : State n r ι P M) (j : Fin M), u.2 = v.2 → OneLamp j u.1 v.1 →
      dist (p u) (p v) ^ 2 ≤ cS)
    (hList : ∀ (u v : State n r ι P M) (j : Fin M), u.2 = v.2 → Typical typ u.chart u.reports →
      OneLamp j u.1 v.1 → v.1 j - u.1 j ∈ list σ (readRep b cut) u.chart u.reports →
      dist (p u) (p v) ^ 2 ≤ cl)
    [Nonempty ι] (hτ : ∀ θ : Fin P → ι,
      𝔼 x : Batch n r 0, (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ)
    (j : Fin M) :
    𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
      dist (Tpt b cut q hq p g (chainB σ x))
        (Tpt b cut q hq p (Function.update g j (g j + x)) (chainB σ x)) ^ 2 ≤ cl + cS * τ := by
  classical
  set θz : Fin P → ι := fun _ => Classical.arbitrary ι
  have hpt (g : Fin M → Batch n r 0) (x : Batch n r 0) (θ : Fin P → ι) :
      dist (Fpl b cut p g (chainB σ x) θ) (Fpl b cut p (Function.update g j (g j + x))
        (chainB σ x) θ) ^ 2 ≤
        cl + cS * (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) := by
    by_cases ht : Typical typ θ (repOf b cut θ (chainB σ x))
    · simp only [ht, ↓reduceIte, mul_zero, add_zero]
      refine hList _ _ j rfl ht (fun i hi => (Function.update_of_ne hi _ _).symm) ?_
      have hx : Function.update g j (g j + x) j - g j = x := by
        rw [Function.update_self]; abel
      rw [hx]
      simp only [list, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a
      rfl
    · simp only [ht, ↓reduceIte, mul_one]
      have := hLamp (g, θ, repOf b cut θ (chainB σ x))
        (Function.update g j (g j + x), θ, repOf b cut θ (chainB σ x)) j rfl
        (fun i hi => (Function.update_of_ne hi _ _).symm)
      unfold Fpl
      linarith
  calc 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
        dist (Tpt b cut q hq p g (chainB σ x))
          (Tpt b cut q hq p (Function.update g j (g j + x)) (chainB σ x)) ^ 2
      ≤ 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, CAT0.nestEx q (fun θ =>
          cl + cS * (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1)) 0 P θz :=
        Finset.expect_le_expect fun g _ => Finset.expect_le_expect fun x _ =>
          (CAT0.dist_nest_sq_le hq1 _ _ 0 P θz).trans
            (CAT0.nestEx_mono q hq (hpt g x) 0 P θz)
    _ = 𝔼 _g : Fin M → Batch n r 0, CAT0.nestEx q (fun θ => cl + cS * 𝔼 x : Batch n r 0,
          (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1)) 0 P θz := by
        refine Finset.expect_congr rfl fun g _ => ?_
        rw [← CAT0.nestEx_expect q _ 0 P]
        congr 1
        funext θ
        rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
          ← Finset.mul_expect]
    _ ≤ 𝔼 _g : Fin M → Batch n r 0, CAT0.nestEx q (fun _ => cl + cS * τ) 0 P θz :=
        Finset.expect_le_expect fun g _ => CAT0.nestEx_mono q hq (fun θ => by
          have := mul_le_mul_of_nonneg_left (hτ θ) hcS
          linarith) 0 P θz
    _ = cl + cS * τ := by
        rw [CAT0.nestEx_const q hq1 _ 0 P, Finset.expect_const Finset.univ_nonempty]

omit [NeZero n] in
theorem expect_prod_univ {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    𝔼 ω : α × β, f ω.1 ω.2 = 𝔼 a, 𝔼 b', f a b' := by
  rw [← Finset.expect_product', Finset.univ_product_univ]

/-- **The demand separation survives averaging**: the placement's reference states are separated,
the averaged points stay within `√cS` of them, and the coordinate exchange over the lamps bounds
the separation by the changes of single lamps. -/
theorem demand_bound (hq1 : ∑ ℓ, q ℓ = 1) {cS : ℝ} (θ₀ : Fin P → ι)
    (hSame : ∀ u v : State n r ι P M, u.1 = v.1 → dist (p u) (p v) ^ 2 ≤ cS)
    [Nonempty ι] (y : Batches n r P) :
    √(𝔼 g : Fin M → Batch n r 0, 𝔼 g' : Fin M → Batch n r 0,
        dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) ≤
      √(∑ j : Fin M, 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
        dist (Tpt b cut q hq p g y) (Tpt b cut q hq p (Function.update g j (g j + x)) y) ^ 2) +
        2 * √cS := by
  set T := fun g : Fin M → Batch n r 0 => Tpt b cut q hq p g y
  have hcS : 0 ≤ cS := by
    have := dist_Tpt_ref_sq_le b cut q hq p hq1 θ₀ hSame (fun _ => 0) y
    exact (sq_nonneg _).trans this
  have hc (g : Fin M → Batch n r 0) : dist (T g) (p (ref θ₀ g)) ≤ √cS :=
    Real.le_sqrt_of_sq_le (dist_Tpt_ref_sq_le b cut q hq p hq1 θ₀ hSame g y)
  -- Minkowski over pairs
  have hmink := sqrt_expect_sq_le_sum (Ω := (Fin M → Batch n r 0) × (Fin M → Batch n r 0))
    (Finset.univ : Finset (Fin 2)) (fun ω => dist (p (ref θ₀ ω.1)) (p (ref θ₀ ω.2)))
    (fun k ω => if k = 0 then dist (T ω.1) (T ω.2) else 2 * √cS) (fun ω => dist_nonneg)
    (fun ω => by
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have h1 := dist_triangle4 (p (ref θ₀ ω.1)) (T ω.1) (T ω.2) (p (ref θ₀ ω.2))
      linarith [hc ω.1, hc ω.2, dist_comm (p (ref θ₀ ω.1)) (T ω.1)])
  rw [Fin.sum_univ_two] at hmink
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hmink
  rw [expect_prod_univ (fun g g' => dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2),
    expect_prod_univ (fun g g' => dist (T g) (T g') ^ 2)] at hmink
  have hconst : √(𝔼 _ω : (Fin M → Batch n r 0) × (Fin M → Batch n r 0), (2 * √cS) ^ 2) =
      2 * √cS := by
    rw [Fintype.expect_const, Real.sqrt_sq (by positivity)]
  rw [hconst] at hmink
  refine hmink.trans (add_le_add_left (Real.sqrt_le_sqrt ?_) _)
  -- the coordinate exchange over the lamps
  refine (CAT0.expect_dist_sq_le_sum_expect_update (α := fun _ : Fin M => Batch n r 0) T).trans
    (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.expect_congr rfl fun g _ => ?_
  exact (Fintype.expect_equiv (Equiv.addLeft (g j)) _ _ fun x => rfl).symm

omit [NeZero n] in
theorem mixB_zero (x : Batch n r 0) (y : Batches n r P) : mixB σ 0 x y = y := by
  funext c; simp [mixB]

omit [NeZero n] in
theorem mixB_P (x : Batch n r 0) (y : Batches n r P) : mixB σ P x y = chainB σ x := by
  funext c; simp [mixB, chainB, c.isLt]

omit [NeZero n] in
/-- **The path through the batches**: change the lamp after replacing every batch by the chain's,
and restore them. -/
theorem dist_Tpt_le_path [Nonempty ι] (g g' : Fin M → Batch n r 0) (x : Batch n r 0)
    (y : Batches n r P) :
    dist (Tpt b cut q hq p g y) (Tpt b cut q hq p g' y) ≤
      (∑ a : Fin P, dist (Tpt b cut q hq p g (mixB σ a x y))
        (Tpt b cut q hq p g (mixB σ (a + 1) x y))) +
      (∑ a : Fin P, dist (Tpt b cut q hq p g' (mixB σ a x y))
        (Tpt b cut q hq p g' (mixB σ (a + 1) x y))) +
      dist (Tpt b cut q hq p g (chainB σ x)) (Tpt b cut q hq p g' (chainB σ x)) := by
  have h1 := dist_le_range_sum_dist (fun a => Tpt b cut q hq p g (mixB σ a x y)) P
  have h2 := dist_le_range_sum_dist (fun a => Tpt b cut q hq p g' (mixB σ a x y)) P
  simp only [mixB_zero, mixB_P] at h1 h2
  rw [Finset.sum_range (fun a => dist (Tpt b cut q hq p g (mixB σ a x y))
    (Tpt b cut q hq p g (mixB σ (a + 1) x y)))] at h1
  rw [Finset.sum_range (fun a => dist (Tpt b cut q hq p g' (mixB σ a x y))
    (Tpt b cut q hq p g' (mixB σ (a + 1) x y)))] at h2
  have h3 := dist_triangle4 (Tpt b cut q hq p g y) (Tpt b cut q hq p g (chainB σ x))
    (Tpt b cut q hq p g' (chainB σ x)) (Tpt b cut q hq p g' y)
  rw [dist_comm (Tpt b cut q hq p g' (chainB σ x)) (Tpt b cut q hq p g' y)] at h3
  linarith

open Classical in
include hq in
/-- **Changing one lamp through the batches** [OpenAI2026HamiltonianPermanent, proof of
Lemma 7.2]: against the separation of the placement's reference states,
`√D₀ - 2 √cS ≤ √M (2 ∑ₐ √(rₐ cf J² + 4 cS tvₐ) + √(cl + cS τ))`. -/
theorem separation_le (hq1 : ∑ ℓ, q ℓ = 1) {cf cb cS cl J τ : ℝ} (tv : Fin P → ℝ)
    (hcf : 0 ≤ cf) (hcl : 0 ≤ cl) (θ₀ : Fin P → ι) (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop)
    (hSame : ∀ u v : State n r ι P M, u.1 = v.1 → dist (p u) (p v) ^ 2 ≤ cS)
    (hFlip : ∀ u v : State n r ι P M, u.1 = v.1 → OneBit u.chart v.chart u.reports v.reports →
      dist (p u) (p v) ^ 2 ≤ cf)
    (hBatch : ∀ (u v : State n r ι P M) (c : Fin P), u.1 = v.1 →
      AgreeOff c u.chart v.chart u.reports v.reports → dist (p u) (p v) ^ 2 ≤ cb)
    (hLamp : ∀ (u v : State n r ι P M) (j : Fin M), u.2 = v.2 → OneLamp j u.1 v.1 →
      dist (p u) (p v) ^ 2 ≤ cS)
    (hList : ∀ (u v : State n r ι P M) (j : Fin M), u.2 = v.2 → Typical typ u.chart u.reports →
      OneLamp j u.1 v.1 → v.1 j - u.1 j ∈ list σ (readRep b cut) u.chart u.reports →
      dist (p u) (p v) ^ 2 ≤ cl)
    (hJ : ∀ (z : ι → Bool → Y) (u : Fin n → Y), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
      (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
      (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
      𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2)
    [Nonempty ι]
    (hP1 : ∀ (a : Fin P) (θ : Fin P → ι) (Φ : Reports r P → Batch n r a → ℝ) (B : ℝ),
      (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
      (∀ H H' w, (∀ c : Fin P, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
      𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
        𝔼 y' : Batches n r P, Φ (repOf b cut θ y') (y' a) + B * tv a)
    (hτ : ∀ θ : Fin P → ι,
      𝔼 x : Batch n r 0, (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ) :
    √(𝔼 g : Fin M → Batch n r 0, 𝔼 g' : Fin M → Batch n r 0,
        dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) - 2 * √cS ≤
      √M * (2 * ∑ a : Fin P, √(r a * (cf * J ^ 2) + 4 * cS * tv a) + √(cl + cS * τ)) := by
  set T := Tpt b cut q hq p
  have hcS : 0 ≤ cS := by
    have := dist_Tpt_ref_sq_le b cut q hq p hq1 θ₀ hSame (fun _ => 0) (fun _ _ => 0)
    exact (sq_nonneg _).trans this
  set Bd := 2 * ∑ a : Fin P, √(r a * (cf * J ^ 2) + 4 * cS * tv a) + √(cl + cS * τ)
  have hBd : 0 ≤ Bd := add_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  -- each lamp
  have hlamp (j : Fin M) : 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
      dist (T g y) (T (Function.update g j (g j + x)) y) ^ 2 ≤ Bd ^ 2 := by
    set Ω := (Fin M → Batch n r 0) × (Batch n r 0 × Batches n r P)
    have h3 (F : (Fin M → Batch n r 0) → Batch n r 0 → Batches n r P → ℝ) :
        𝔼 ω : Ω, F ω.1 ω.2.1 ω.2.2 = 𝔼 g, 𝔼 x, 𝔼 y, F g x y := by
      rw [expect_prod_univ (fun g (xy : Batch n r 0 × Batches n r P) => F g xy.1 xy.2)]
      exact Finset.expect_congr rfl fun g _ => expect_prod_univ (F g)
    set gt := fun (g : Fin M → Batch n r 0) (x : Batch n r 0) => Function.update g j (g j + x)
    set fwd := fun (a : Fin P) (g : Fin M → Batch n r 0) (x : Batch n r 0) (y : Batches n r P) =>
      dist (T g (mixB σ a x y)) (T g (mixB σ (a + 1) x y))
    -- Minkowski along the path
    have hmink := sqrt_expect_sq_le_sum (Ω := Ω) (Finset.univ : Finset (Fin P ⊕ Fin P ⊕ Unit))
      (fun ω => dist (T ω.1 ω.2.2) (T (gt ω.1 ω.2.1) ω.2.2))
      (fun k ω => match k with
        | Sum.inl a => fwd a ω.1 ω.2.1 ω.2.2
        | Sum.inr (Sum.inl a) => fwd a (gt ω.1 ω.2.1) ω.2.1 ω.2.2
        | Sum.inr (Sum.inr _) => dist (T ω.1 (chainB σ ω.2.1)) (T (gt ω.1 ω.2.1) (chainB σ ω.2.1)))
      (fun ω => dist_nonneg) (fun ω => by
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have := dist_Tpt_le_path σ b cut (q := q) (hq := hq) (p := p) ω.1 (gt ω.1 ω.2.1) ω.2.1
          ω.2.2
        linarith)
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hmink
    -- the forward steps
    have hfwd (a : Fin P) : √(𝔼 ω : Ω, fwd a ω.1 ω.2.1 ω.2.2 ^ 2) ≤
        √(r a * (cf * J ^ 2) + 4 * cS * tv a) := by
      rw [h3 (fun g x y => fwd a g x y ^ 2)]
      exact Real.sqrt_le_sqrt (step_bound σ b cut hq1 hcf θ₀ hSame hFlip hBatch hJ a (hP1 a))
    -- the backward steps: the shifted array is uniform
    have hbwd (a : Fin P) : 𝔼 ω : Ω, fwd a (gt ω.1 ω.2.1) ω.2.1 ω.2.2 ^ 2 =
        𝔼 ω : Ω, fwd a ω.1 ω.2.1 ω.2.2 ^ 2 := by
      rw [h3 (fun g x y => fwd a (gt g x) x y ^ 2), h3 (fun g x y => fwd a g x y ^ 2),
        Finset.expect_comm, Finset.expect_comm (s := (univ : Finset (Fin M → Batch n r 0)))]
      refine Finset.expect_congr rfl fun x _ => ?_
      let e : (Fin M → Batch n r 0) ≃ (Fin M → Batch n r 0) :=
        { toFun := fun g => gt g x
          invFun := fun g => Function.update g j (g j - x)
          left_inv := fun g => by simp [gt]
          right_inv := fun g => by simp [gt] }
      exact Fintype.expect_equiv e _ _ fun g => rfl
    -- the middle step
    have hmid : √(𝔼 ω : Ω, dist (T ω.1 (chainB σ ω.2.1)) (T (gt ω.1 ω.2.1) (chainB σ ω.2.1)) ^ 2) ≤
        √(cl + cS * τ) := by
      rw [h3 (fun g x _ => dist (T g (chainB σ x)) (T (gt g x) (chainB σ x)) ^ 2)]
      simp only [Fintype.expect_const]
      exact Real.sqrt_le_sqrt (middle_bound σ b cut hq1 hcl hcS typ hLamp hList hτ j)
    have hD : √(𝔼 ω : Ω, dist (T ω.1 ω.2.2) (T (gt ω.1 ω.2.1) ω.2.2) ^ 2) ≤ Bd := by
      refine hmink.trans ?_
      simp only [hbwd]
      have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hfwd a
      simp only [Bd]
      linarith
    rw [h3 (fun g x y => dist (T g y) (T (gt g x) y) ^ 2)] at hD
    have hnn : 0 ≤ 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
        dist (T g y) (T (gt g x) y) ^ 2 :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
        Finset.expect_nonneg fun _ _ => sq_nonneg _
    calc _ = (√(𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
          dist (T g y) (T (gt g x) y) ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ Bd ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
  -- the demand
  set Dm := √(𝔼 g : Fin M → Batch n r 0, 𝔼 g' : Fin M → Batch n r 0,
    dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2)
  rcases le_or_gt (Dm - 2 * √cS) 0 with h | h
  · exact h.trans (by positivity)
  have hy (y : Batches n r P) : (Dm - 2 * √cS) ^ 2 ≤ ∑ j : Fin M,
      𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
        dist (T g y) (T (Function.update g j (g j + x)) y) ^ 2 := by
    have := demand_bound b cut hq1 θ₀ hSame (q := q) (hq := hq) (p := p) y
    have hnn : 0 ≤ ∑ j : Fin M, 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
        dist (T g y) (T (Function.update g j (g j + x)) y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Finset.expect_nonneg
        fun _ _ => sq_nonneg _
    calc (Dm - 2 * √cS) ^ 2 ≤ (√(∑ j : Fin M, 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
          dist (T g y) (T (Function.update g j (g j + x)) y) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ h.le (by linarith) 2
      _ = _ := Real.sq_sqrt hnn
  have hall : (Dm - 2 * √cS) ^ 2 ≤ M * Bd ^ 2 := by
    calc (Dm - 2 * √cS) ^ 2 = 𝔼 _y : Batches n r P, (Dm - 2 * √cS) ^ 2 :=
          (Fintype.expect_const _).symm
      _ ≤ 𝔼 y : Batches n r P, ∑ j : Fin M, 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0,
            dist (T g y) (T (Function.update g j (g j + x)) y) ^ 2 :=
          Finset.expect_le_expect fun y _ => hy y
      _ = ∑ j : Fin M, 𝔼 g : Fin M → Batch n r 0, 𝔼 x : Batch n r 0, 𝔼 y : Batches n r P,
            dist (T g y) (T (Function.update g j (g j + x)) y) ^ 2 := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.expect_comm]
          refine Finset.expect_congr rfl fun g _ => Finset.expect_comm _ _ _
      _ ≤ ∑ _j : Fin M, Bd ^ 2 := Finset.sum_le_sum fun j _ => hlamp j
      _ = M * Bd ^ 2 := by simp
  calc Dm - 2 * √cS = √((Dm - 2 * √cS) ^ 2) := (Real.sqrt_sq h.le).symm
    _ ≤ √(M * Bd ^ 2) := Real.sqrt_le_sqrt hall
    _ = √M * Bd := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hBd]

end Step



end Cslib.Probability.LampChart
