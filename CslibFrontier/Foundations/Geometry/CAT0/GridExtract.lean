/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.FlatTable
public import CslibFrontier.Foundations.Geometry.CAT0.ResidualPower
import CslibFrontier.Foundations.Geometry.CAT0.GridHomogeneity
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous limits of nearly flat grids

This is a deterministic extraction step in the proof of Lemma 6.2 of
[OpenAI2026HamiltonianPermanent]. The input here is a supply of arbitrarily large grids with
controlled defects and one-coordinate changes. The paper starts with a probability law.
We use finite coordinate selection before taking limits of the resulting distance tables.

## Main definitions

* `GoodGrid` records a placement, an origin and a set of good coordinates.
* `GoodGrid.bc` measures the cross term of two changes at the origin.

## Main results

* `exists_realizedIn_with_kernel` preserves a closed constraint on the cross terms.
* `exists_decomposition` splits a limiting profile into power-realizable and Euclidean parts.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.2, `build/product.tex` lines 157–190.
-/

public section

open Finset Filter Topology

namespace Cslib.CAT0.GridExtract

variable {α β γ : Type*} {f : α → β}

private theorem extend_piecewise [DecidableEq α] [DecidableEq β] (hf : Function.Injective f)
    (J : Finset α) (u w : α → γ) (e' : β → γ) :
    Function.extend f (J.piecewise u w) e' =
      (J.map ⟨f, hf⟩).piecewise (Function.extend f u e') (Function.extend f w e') := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    simp [Finset.piecewise, hf.extend_apply]
  · simp [Finset.piecewise, Function.extend_apply' _ _ _ hb]

private theorem extend_origin {e' : β → γ} {o : γ} (hf : Function.Injective f)
    (ho : ∀ a, e' (f a) = o) : Function.extend f (fun _ => o) e' = e' := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [hf.extend_apply, ho]
  · rw [Function.extend_apply' _ _ _ hb]

universe u

/-- A *good grid* at precision `δ` with `N` good coordinates: a grid in a member of the class, an
origin word and a set `G` of at least `N` coordinates such that the squares spanned by blocks in
`G` have defect at most `δ`, one-coordinate changes in `G` are at most `δ` longer (in square) than
at the origin, and the profiles at the origin of the coordinates in `G` lie in `K`. -/
structure GoodGrid (M : HadamardClass) (A : Type*) (K : Set (A → A → ℝ)) (δ : ℝ) (N : ℕ) where
  /-- The coordinates. -/
  ι : Type u
  [dι : DecidableEq ι]
  /-- The space. -/
  Y : Type
  [met : MetricSpace Y]
  mem : M.Mem Y
  /-- The grid. -/
  g : (ι → A) → Y
  /-- The origin. -/
  o : ι → A
  /-- The good coordinates. -/
  G : Finset ι
  card_le : N ≤ G.card
  flat : ∀ J S : Finset ι, J ⊆ G → S ⊆ G → Disjoint J S → ∀ u v x y : ι → A,
    FlatTable.tableDefect (fun p q => dist (g p) (g q)) (J.piecewise u x)
      (J.piecewise u (S.piecewise y x)) (J.piecewise v (S.piecewise y x)) (J.piecewise v x) ≤ δ
  one : ∀ i ∈ G, ∀ (x : ι → A) (a b : A),
    dist (g (Function.update x i a)) (g (Function.update x i b)) ^ 2 ≤
      dist (g (Function.update o i a)) (g (Function.update o i b)) ^ 2 + δ
  prof : ∀ i ∈ G, (fun a b => dist (g (Function.update o i a)) (g (Function.update o i b))) ∈ K

attribute [instance] GoodGrid.dι GoodGrid.met

/-- **Words differing in few coordinates** are close: if one-coordinate changes are at most `c`,
words that agree off `T` are at most `|T| c` apart. -/
private theorem dist_le_card_mul {m : ℕ} {A Y : Type*} [PseudoMetricSpace Y]
    {x : (Fin m → A) → Y} {c : ℝ}
    (hc : ∀ (w : Fin m → A) i a b,
      dist (x (Function.update w i a)) (x (Function.update w i b)) ≤ c) :
    ∀ (T : Finset (Fin m)) (w w' : Fin m → A), (∀ i ∉ T, w i = w' i) →
      dist (x w) (x w') ≤ T.card * c := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w w' h
    have : w = w' := funext fun i => h i (Finset.notMem_empty i)
    simp [this]
  | insert i T hi ih =>
    intro w w' h
    set w'' := Function.update w' i (w i)
    have h1 : dist (x w) (x w'') ≤ T.card * c := ih w w'' fun k hk => by
      by_cases hki : k = i
      · subst hki; simp [w'']
      · simp only [w'', Function.update_of_ne hki]
        exact h k (by simp [hki, hk])
    have h2 : dist (x w'') (x w') ≤ c := by
      have := hc w' i (w i) (w' i)
      rwa [Function.update_eq_self] at this
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    linarith [dist_triangle (x w) (x w'') (x w')]

namespace GoodGrid

variable {M : HadamardClass} {A : Type*} {K : Set (A → A → ℝ)} {δ : ℝ} {N : ℕ}

/-- The profile at the origin of a coordinate. -/
@[expose] noncomputable def pr (Gd : GoodGrid M A K δ N) (i : Gd.ι) (a b : A) : ℝ :=
  dist (Gd.g (Function.update Gd.o i a)) (Gd.g (Function.update Gd.o i b))

/-- The cross term at the origin of two coordinates. -/
@[expose] noncomputable def bc (Gd : GoodGrid M A K δ N) (i j : Gd.ι) (u v : A × A) : ℝ :=
  (dist (Gd.g (Function.update (Function.update Gd.o i u.1) j v.1))
      (Gd.g (Function.update (Function.update Gd.o i u.2) j v.2)) ^ 2 -
    Gd.pr i u.1 u.2 ^ 2 - Gd.pr j v.1 v.2 ^ 2) / 2

variable {R : ℝ}

private theorem pr_le (Gd : GoodGrid M A K δ N) (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R) {i : Gd.ι}
    (hi : i ∈ Gd.G) (a b : A) : Gd.pr i a b ≤ R :=
  hKR _ (Gd.prof i hi) a b

/-- One-coordinate changes of good coordinates are at most `R + 1`. -/
private theorem dist_update_le (Gd : GoodGrid M A K δ N) (hR : 0 ≤ R)
    (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R)
    (hδ : δ ≤ 1) {i : Gd.ι} (hi : i ∈ Gd.G) (x : Gd.ι → A) (a b : A) :
    dist (Gd.g (Function.update x i a)) (Gd.g (Function.update x i b)) ≤ R + 1 := by
  have h1 := Gd.one i hi x a b
  have h2 := Gd.pr_le hKR hi a b
  have h0 : 0 ≤ Gd.pr i a b := dist_nonneg
  change _ ≤ Gd.pr i a b ^ 2 + δ at h1
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  nlinarith

/-- Cross terms of good coordinates are bounded. -/
private theorem abs_bc_le (Gd : GoodGrid M A K δ N) (hR : 0 ≤ R) (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R)
    (hδ : δ ≤ 1) {i j : Gd.ι} (hi : i ∈ Gd.G) (hj : j ∈ Gd.G) (hij : i ≠ j) (u v : A × A) :
    |Gd.bc i j u v| ≤ 2 * (R + 1) ^ 2 := by
  have e1 : Function.update (Function.update Gd.o i u.1) j v.1 =
      Function.update (Function.update Gd.o j v.1) i u.1 := Function.update_comm hij _ _ _
  have e2 : Function.update (Function.update Gd.o i u.2) j v.1 =
      Function.update (Function.update Gd.o j v.1) i u.2 := Function.update_comm hij _ _ _
  have d1 := Gd.dist_update_le hR hKR hδ hi (Function.update Gd.o j v.1) u.1 u.2
  have d2 := Gd.dist_update_le hR hKR hδ hj (Function.update Gd.o i u.2) v.1 v.2
  rw [← e1, ← e2] at d1
  have htri := dist_triangle (Gd.g (Function.update (Function.update Gd.o i u.1) j v.1))
    (Gd.g (Function.update (Function.update Gd.o i u.2) j v.1))
    (Gd.g (Function.update (Function.update Gd.o i u.2) j v.2))
  set dd := dist (Gd.g (Function.update (Function.update Gd.o i u.1) j v.1))
    (Gd.g (Function.update (Function.update Gd.o i u.2) j v.2))
  have hdd0 : 0 ≤ dd := dist_nonneg
  have hpi := Gd.pr_le hKR hi u.1 u.2
  have hpj := Gd.pr_le hKR hj v.1 v.2
  have hpi0 : 0 ≤ Gd.pr i u.1 u.2 := dist_nonneg
  have hpj0 : 0 ≤ Gd.pr j v.1 v.2 := dist_nonneg
  unfold bc
  rw [abs_le]
  constructor <;> nlinarith

end GoodGrid

private theorem exists_fin_grid_mem {M : HadamardClass} {A : Type*} [Finite A]
    {K : Set (A → A → ℝ)} {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R)
    {δ h : ℝ} (hδ : δ ≤ 1) (hh : 0 < h) (n : ℕ) {L : Set (A × A → A × A → ℝ)}
    (supply : ∀ N : ℕ, ∃ Gd : GoodGrid M A K δ N,
      ∀ i ∈ Gd.G, ∀ j ∈ Gd.G, i ≠ j → Gd.bc i j ∈ L) :
    ∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin (n + 2) → A) → Y) (o : A) (d : A → A → ℝ)
      (B : A × A → A × A → ℝ), B ∈ L ∧ M.Mem Y ∧ d ∈ K ∧
      (∀ J S : Finset (Fin (n + 2)), Disjoint J S → ∀ u v w y : Fin (n + 2) → A,
        FlatTable.tableDefect (fun p q => dist (x p) (x q)) (J.piecewise u w)
          (J.piecewise u (S.piecewise y w)) (J.piecewise v (S.piecewise y w))
          (J.piecewise v w) ≤ δ) ∧
      (∀ i a b, |dist (x (Function.update (Function.const _ o) i a))
        (x (Function.update (Function.const _ o) i b)) - d a b| < h) ∧
      (∀ i j, i < j → ∀ a b c e : A,
        |dist (x (Function.update (Function.update (Function.const _ o) i a) j c))
            (x (Function.update (Function.update (Function.const _ o) i b) j e)) ^ 2 -
          dist (x (Function.update (Function.const _ o) i a))
            (x (Function.update (Function.const _ o) i b)) ^ 2 -
          dist (x (Function.update (Function.const _ o) j c))
            (x (Function.update (Function.const _ o) j e)) ^ 2 - 2 * B (a, b) (c, e)| < 2 * h) ∧
      (∀ w i a b, dist (x (Function.update w i a)) (x (Function.update w i b)) ≤ R + 1) ∧
      (∀ u v, |B u v| ≤ 2 * (R + 1) ^ 2) := by
  classical
  obtain ⟨N, hN⟩ := exists_homogeneous_coordinates A (A × A) ((A × A) × (A × A)) R
    (2 * (R + 1) ^ 2) hh (n + 2)
  obtain ⟨Gd, hL⟩ := supply N
  let _ : LinearOrder Gd.G := LinearOrder.lift' (Fintype.equivFin Gd.G)
    (Fintype.equivFin Gd.G).injective
  obtain ⟨e, ho, hp, hq⟩ := hN (ι := Gd.G) (by rw [Fintype.card_coe]; exact Gd.card_le)
    (fun i => Gd.o i) (fun i p => Gd.pr i p.1 p.2) (fun i j p => Gd.bc i j p.1 p.2)
    (fun i p => by rw [abs_of_nonneg (show 0 ≤ Gd.pr i p.1 p.2 from dist_nonneg)]
                   exact Gd.pr_le hKR i.property _ _)
    (fun i j hij p => Gd.abs_bc_le hR hKR hδ i.property j.property
      (Subtype.val_injective.ne hij.ne) _ _)
  let ε : Fin (n + 2) → Gd.ι := fun i => (e i).val
  have hεG : ∀ i, ε i ∈ Gd.G := fun i => (e i).property
  have hεinj : Function.Injective ε := Subtype.val_injective.comp e.injective
  let i₀ : Fin (n + 2) := 0
  let i₁ : Fin (n + 2) := 1
  have h01 : i₀ < i₁ := by simp [i₀, i₁]
  let o := Gd.o (ε i₀)
  have hog : ∀ i, Gd.o (ε i) = o := fun i => ho i i₀
  -- the reindexed grid
  set ext : (Fin (n + 2) → A) → Gd.ι → A := fun w => Function.extend ε w Gd.o
  have hext0 : ext (Function.const _ o) = Gd.o := extend_origin hεinj hog
  have hextu : ∀ w i a, ext (Function.update w i a) = Function.update (ext w) (ε i) a :=
    fun w i a => hεinj.extend_update w Gd.o i a
  have hextp : ∀ (J : Finset (Fin (n + 2))) u w,
      ext (J.piecewise u w) = (J.map ⟨ε, hεinj⟩).piecewise (ext u) (ext w) :=
    fun J u w => extend_piecewise hεinj J u w Gd.o
  refine ⟨Gd.Y, inferInstance, fun w => Gd.g (ext w), o, Gd.pr (ε i₀),
    Gd.bc (ε i₀) (ε i₁), hL _ (hεG _) _ (hεG _) (hεinj.ne (ne_of_lt h01)),
    Gd.mem, Gd.prof _ (hεG i₀), ?_, ?_, ?_, ?_, ?_⟩
  · -- flatness
    intro J S' hJS u v w y
    change FlatTable.tableDefect (fun p q => dist (Gd.g p) (Gd.g q)) (ext _) (ext _) (ext _)
      (ext _) ≤ δ
    rw [hextp, hextp, hextp, hextp, hextp, hextp]
    have sub (T : Finset (Fin (n + 2))) : T.map ⟨ε, hεinj⟩ ⊆ Gd.G := fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz
      exact hεG i
    exact Gd.flat _ _ (sub J) (sub S') (Finset.disjoint_map _ |>.2 hJS) _ _ _ _
  · -- profiles
    intro i a b
    simp only [hextu, hext0]
    exact hp i i₀ (a, b)
  · intro i j hij a b c e'
    simp only [hextu, hext0]
    have hlt := hq i j i₀ i₁ hij h01 ((a, b), (c, e'))
    change |Gd.bc (ε i) (ε j) (a, b) (c, e') - Gd.bc (ε i₀) (ε i₁) (a, b) (c, e')| < h at hlt
    change |_ - Gd.pr (ε i) a b ^ 2 - Gd.pr (ε j) c e' ^ 2 - _| < _
    unfold GoodGrid.bc at hlt ⊢
    rw [abs_lt] at hlt ⊢
    constructor <;> linarith
  · -- one-coordinate changes
    intro w i a b
    simp only [hextu]
    exact Gd.dist_update_le hR hKR hδ (hεG i) _ a b
  · -- the kernel is bounded
    intro u v
    exact Gd.abs_bc_le hR hKR hδ (hεG i₀) (hεG i₁) (hεinj.ne (ne_of_lt h01)) u v

/-- A sequence within `ε k → 0` of a convergent sequence converges to the same limit. -/
private theorem tendsto_of_abs_sub_le {u v ε : ℕ → ℝ} {L : ℝ} (hv : Tendsto v atTop (𝓝 L))
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ k, |u k - v k| ≤ ε k) : Tendsto u atTop (𝓝 L) := by
  have h0 : Tendsto (fun k => u k - v k) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact h k) hε
  simpa using h0.add hv

/-- Extraction also preserves any closed constraint on the two-coordinate cross terms
of distinct good coordinates. -/
theorem exists_realizedIn_with_kernel {M : HadamardClass} {A : Type*} [Finite A]
    {K : Set (A → A → ℝ)} (hK : IsCompact K)
    {L : Set (A × A → A × A → ℝ)} (hL : IsClosed L)
    (H : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ Gd : GoodGrid M A K δ N,
      ∀ i ∈ Gd.G, ∀ j ∈ Gd.G, i ≠ j → Gd.bc i j ∈ L) :
    ∃ d ∈ K, ∃ B ∈ L, HomGrid.RealizedIn M (fun p => d p.1 p.2 ^ 2) B ∧
      (∀ u v, B (Prod.swap u) v = -B u v) ∧ (∀ u v, B u (Prod.swap v) = -B u v) := by
  classical
  let := Fintype.ofFinite A
  have hδ0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hδ1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hKR : ∀ d ∈ K, ∀ a b, d a b ≤ R := by
    intro d hd a b
    have hnorm := mem_closedBall_zero_iff.mp (hR₀ hd)
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (d a) b).trans ((norm_le_pi_norm d a).trans
      (hnorm.trans (le_max_left _ _)))
  have step (n : ℕ) := exists_fin_grid_mem hR hKR (hδ1 n) (hδ0 n) n (H _ (hδ0 n))
  choose Y inst x o d B hBL hY hdK hflat hprof hcross hone hB using step
  -- a subsequence with constant origin letter
  obtain ⟨o₀, hinf⟩ := Finite.exists_infinite_fiber o
  obtain ⟨φ₁, hφ₁, ho₁⟩ := Filter.extraction_of_frequently_atTop
    ((Nat.frequently_atTop_iff_infinite (p := fun n => o n = o₀)).2 (Set.infinite_coe_iff.1 hinf))
  -- a subsequence along which the profiles and kernels converge
  let Q := 2 * (R + 1) ^ 2
  have hQ : 0 ≤ Q := by positivity
  have hz (n : ℕ) : (d n, B n) ∈ K ×ˢ (Metric.closedBall 0 Q ∩ L) := by
    refine ⟨hdK n, ?_, hBL n⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hQ).2 fun u => (pi_norm_le_iff_of_nonneg hQ).2 fun v => ?_
    rw [Real.norm_eq_abs]
    exact hB n u v
  obtain ⟨⟨dL, BL⟩, ⟨hdLK, -, hBLL⟩, φ₂, hφ₂, hlim⟩ :=
    (hK.prod ((isCompact_closedBall _ _).inter_right hL)).tendsto_subseq (fun m => hz (φ₁ m))
  set φ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have ho : ∀ m, o (φ m) = o₀ := fun m => ho₁ (φ₂ m)
  have hd : Tendsto (fun m => d (φ m)) atTop (𝓝 dL) := (continuous_fst.tendsto _).comp hlim
  have hBl : Tendsto (fun m => B (φ m)) atTop (𝓝 BL) := (continuous_snd.tendsto _).comp hlim
  suffices hs : ∀ s, (∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin s → A) → Y), M.Mem Y ∧
      ∀ u w, dist (x u) (x w) ^ 2 =
        HomGrid.gramSq (fun p => dL p.1 p.2 ^ 2) BL fun i => (u i, w i)) ∧
      (2 ≤ s → (∀ u v, BL (Prod.swap u) v = -BL u v) ∧
        (∀ u v, BL u (Prod.swap v) = -BL u v)) from
    ⟨dL, hdLK, BL, hBLL,
      fun s => (hs s).1, ((hs 2).2 le_rfl).1, ((hs 2).2 le_rfl).2⟩
  intro s
  -- the tables of the first `s` coordinates
  set n : ℕ → ℕ := fun m => φ (m + s)
  have hn : ∀ m, m + s ≤ n m := fun m => hφ.id_le (m + s)
  have hsn : ∀ m, s ≤ n m + 2 := fun m => by have := hn m; omega
  set emb : ∀ m, Fin s → Fin (n m + 2) := fun m => Fin.castLE (hsn m)
  have hemb : ∀ m, Function.Injective (emb m) := fun m => Fin.castLE_injective _
  set ext : ∀ m, (Fin s → A) → Fin (n m + 2) → A :=
    fun m w => Function.extend (emb m) w (Function.const _ o₀)
  set t : ℕ → (Fin s → A) → (Fin s → A) → ℝ :=
    fun m w w' => dist (x (n m) (ext m w)) (x (n m) (ext m w'))
  have hext0 : ∀ m, ext m (Function.const _ o₀) = Function.const _ o₀ := fun m =>
    Function.extend_const _ _
  have horig : ∀ m, Function.const _ (o (n m)) = (Function.const _ o₀ : Fin (n m + 2) → A) :=
    fun m => by rw [show o (n m) = o₀ from ho (m + s)]
  -- uniform bound
  have hbound : ∀ m w w', t m w w' ≤ s * (R + 1) := fun m w w' => by
    have := dist_le_card_mul (x := x (n m)) (fun w i a b => hone (n m) w i a b)
      (univ.map ⟨emb m, hemb m⟩) (ext m w) (ext m w') fun i hi => by
        have hi' : ¬∃ a, emb m a = i := fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, mem_univ _, ha⟩)
        simp only [ext, Function.extend_apply' _ _ _ hi']
    simpa using this
  have hT : ∀ m, t m ∈ Metric.closedBall (0 : (Fin s → A) → (Fin s → A) → ℝ) (s * (R + 1)) :=
    fun m => by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w' => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hbound m w w'
  obtain ⟨t₀, -, ψ, hψ, htlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hT
  have hlim' : ∀ w w', Tendsto (fun k => t (ψ k) w w') atTop (𝓝 (t₀ w w')) := fun w w' =>
    ((continuous_apply w').tendsto _).comp (((continuous_apply w).tendsto _).comp htlim)
  have hsub : Tendsto (fun k => ψ k + s) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hψ.tendsto_atTop
  have hδ : Tendsto (fun k => 1 / ((n (ψ k) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.tendsto_atTop.comp hsub)
  have hdψ : Tendsto (fun k => d (n (ψ k))) atTop (𝓝 dL) := hd.comp hsub
  have hBψ : Tendsto (fun k => B (n (ψ k))) atTop (𝓝 BL) := hBl.comp hsub
  -- the reindexed one-coordinate changes
  have hextu : ∀ m w i a, ext m (Function.update w i a) =
      Function.update (ext m w) (emb m i) a := fun m w i a => (hemb m).extend_update w _ i a
  have hprof' : ∀ i a b, Tendsto (fun k => t (ψ k) (Function.update (Function.const _ o₀) i a)
      (Function.update (Function.const _ o₀) i b)) atTop (𝓝 (dL a b)) := fun i a b => by
    refine tendsto_of_abs_sub_le ((continuous_apply b).tendsto _ |>.comp
      ((continuous_apply a).tendsto _ |>.comp hdψ)) hδ fun k => ?_
    have := hprof (n (ψ k)) (emb _ i) a b
    rw [horig] at this
    simp only [t, hextu, hext0]
    exact this.le
  have hD : ∀ (i : Fin s) (a b : A), t₀ (Function.update (Function.const _ o₀) i a)
      (Function.update (Function.const _ o₀) i b) ^ 2 = dL a b ^ 2 := fun i a b => by
    rw [tendsto_nhds_unique (hlim' _ _) (hprof' i a b)]
  refine FlatTable.exists_realization_of_tendsto (fun _ => o₀) (fun p => dL p.1 p.2 ^ 2) BL
    (t := fun k => t (ψ k)) (fun k => HadamardClass.allowed_dist (hY _) _) hlim' hδ
    (fun k J S hJS u v w y => ?_) hD (fun i j hij a b c e => ?_)
  · -- flatness
    have hextp : ∀ (J : Finset (Fin s)) u w, ext (ψ k) (J.piecewise u w) =
        (J.map ⟨emb (ψ k), hemb _⟩).piecewise (ext (ψ k) u) (ext (ψ k) w) := fun J u w =>
      extend_piecewise (hemb _) J u w _
    change FlatTable.tableDefect (fun p q => dist (x (n (ψ k)) p) (x (n (ψ k)) q)) (ext (ψ k) _)
      (ext (ψ k) _) (ext (ψ k) _) (ext (ψ k) _) ≤ _
    rw [hextp, hextp, hextp, hextp, hextp, hextp]
    exact hflat _ _ _ (Finset.disjoint_map _ |>.2 hJS) _ _ _ _
  · -- cross terms
    have hij' : ∀ m, emb m i < emb m j := fun m => by
      rw [Fin.lt_def] at hij ⊢; simpa [emb] using hij
    have hpi := (hprof' i a b).pow 2
    have hpj := (hprof' j c e).pow 2
    have hBc : Tendsto (fun k => B (n (ψ k)) (a, b) (c, e)) atTop (𝓝 (BL (a, b) (c, e))) :=
      (continuous_apply (c, e)).tendsto _ |>.comp ((continuous_apply (a, b)).tendsto _ |>.comp
        hBψ)
    have hcr : Tendsto (fun k => t (ψ k) (Function.update (Function.update
        (Function.const _ o₀) i a) j c) (Function.update (Function.update (Function.const _ o₀) i b)
          j e) ^ 2) atTop (𝓝 (dL a b ^ 2 + dL c e ^ 2 + 2 * BL (a, b) (c, e))) := by
      refine tendsto_of_abs_sub_le ((hpi.add hpj).add (hBc.const_mul 2))
        (by simpa using hδ.const_mul 2) fun k => ?_
      have := hcross (n (ψ k)) (emb _ i) (emb _ j) (hij' _) a b c e
      rw [horig] at this
      simp only [t, hextu, hext0]
      rw [abs_le]
      rw [abs_lt, one_div] at this
      constructor <;> linarith
    exact tendsto_nhds_unique ((hlim' _ _).pow 2) hcr

/-- Deterministic decomposition step for [OpenAI2026HamiltonianPermanent, Lemma 6.2].
Arbitrarily large good grids with vanishing error yield a profile in the compact set
that splits into a power-realizable table and Euclidean distances. -/
theorem exists_decomposition {M : HadamardClass} {A : Type*} [Fintype A]
    {K : Set (A → A → ℝ)} (hK : IsCompact K)
    (H : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, Nonempty (GoodGrid M A K δ N)) :
    ∃ d ∈ K, ∃ (ρ : A → A → ℝ) (v : A → EuclideanSpace ℝ (A × A)), M.PowerRealizable ρ ∧
      ∀ a b, d a b ^ 2 = ρ a b ^ 2 + ‖v b - v a‖ ^ 2 := by
  obtain ⟨d, hd, B, -, hRe, hodd, hodd'⟩ := exists_realizedIn_with_kernel hK
    (L := Set.univ) isClosed_univ (fun δ hδ N => ⟨(H δ hδ N).some, by simp⟩)
  obtain ⟨v, hv, hle⟩ := hRe.realized.exists_vectors hodd hodd'
  refine ⟨d, hd, _, v, hRe.powerRealizable hv, fun a b => ?_⟩
  have h0 : 0 ≤ HomGrid.resid (D := fun p => d p.1 p.2 ^ 2) v a b := by
    unfold HomGrid.resid
    linarith [hle a b]
  rw [Real.sq_sqrt h0]
  unfold HomGrid.resid
  ring

end Cslib.CAT0.GridExtract
