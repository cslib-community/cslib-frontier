/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Phase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Chong–Han–Lam threads: a phase preserves the requirements

The lists of a thread satisfy the requirements R1 to R5 for the forest `B`. A phase
receives the edges `I`. This file proves that the lists after the phase satisfy the
requirements for `B ∪ I` ([ChongHanLam2001], §5).

The paper calls the trees of `B` joined by full edges a cluster. Here the cluster of `x`
is `joined ends (B ∪ full ends σ I) x`.

## Main definitions

* `Cslib.Algorithms.ChongHanLam.Phase`: the assumptions of a phase.

## Main results

* `Cslib.Multigraph.IsStaged.requirements_step`: after a phase that receives the stages
  `a + 1` to `a'`, lists that satisfy the requirements for the first `a` stages satisfy
  them for the first `a'`.
* `Cslib.Algorithms.ChongHanLam.Phase.requirements_step`: its general form, for any old
  forest and new edges that meet the assumptions of a phase.
* `Cslib.Multigraph.IsStaged.phase`: Borůvka stages meet those assumptions.

## Proof outline

The proof follows the paper lemma by lemma, for a tree of `B ∪ I` with fewer than `N`
vertices. For `IsCore ends w S N (B ∪ I) a f`, the cluster of `a` is the paper's core
cluster and the merged list of `a` its core list.

* The core list stores no new edge at one end only (Lemma 5.1(i)) and has at most `c ^ 2`
  entries, so it is kept.
* A stored light edge leaving the tree is in the core list (Lemma 5.2), and a light entry
  of the core list is primary (Lemma 5.4).
* An entry of a kept cleaned list below the merged threshold leaves the new tree
  (Lemmas 5.3 and 5.9).
* A merged list whose cluster has a forest edge as its lightest leaving edge does not
  survive (the test of Lemma 5.5), so a new tree has at most one surviving list (§5.2).
* A light weight is below the merged threshold (Lemma 5.6), and the merged threshold of a
  kept list is at most the weight of every forest edge leaving its cluster (Lemma 5.7).
  These give R4 (§5.3, p. 314) and R5 (Lemma 5.8) after the phase.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §5.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph Finset

variable {V E W : Type*} [LinearOrder W] {ends : E → Sym2 V} {w : E → W} {S : Finset E}
  {N : ℕ}

/-- The merged groups lie in the new forest. -/
private theorem Requirements.merged_subset {B I : Set E} {c : ℕ} {σ : State V E W}
    (h : Requirements ends w S N B c σ) : merged ends σ I ⊆ B ∪ I :=
  Set.union_subset_union h.group_subset fun _ he => he.1

/-- A weight that is light for the new forest is below the merged threshold (after
[ChongHanLam2001], Lemma 5.6): old thresholds are heavy, and heavy weights stay heavy. -/
private theorem Requirements.lt_mergedThreshold_of_light {B I : Set E} {c : ℕ}
    {σ : State V E W} (h : Requirements ends w S N B c σ) {a : V} {α : W}
    (hl : Light ends w S N (B ∪ I) a α) : (α : WithTop W) < mergedThreshold ends σ I a := by
  rw [mergedThreshold, Finset.lt_inf_iff (WithTop.coe_lt_top α)]
  intro d hd
  obtain ⟨hD, had⟩ := mem_mergedList.1 hd
  exact h.lt_threshold_of_light (h.external hD).2.1
    ((hl.congr (had.mono h.merged_subset)).mono Set.subset_union_left le_rfl)

/-- The assumptions of a phase: lists `σ` that satisfy the requirements for the forest
`B` with lists of length at most `c`, new forest edges `I`, and the length test `m` of
step 1(b). Trees of `B` that an edge leaves have at least `g` vertices, and trees of
`B ∪ I` at least `g'`. -/
structure Phase (ends : E → Sym2 V) (w : E → W) (S : Finset E) (N : ℕ) (B I : Set E)
    (c g c' g' : ℕ) (σ : State V E W) (m : ℕ) : Prop where
  /-- The lists satisfy the requirements for the old forest. -/
  requirements : Requirements ends w S N B c σ
  /-- Weights are distinct. -/
  injective : Function.Injective w
  /-- The new forest lies in the minimum spanning forest. -/
  subset_msf : B ∪ I ⊆ msf ends w S
  /-- The new forest satisfies the Claim of the paper's appendix. -/
  exitBounded : ExitBounded ends w S (B ∪ I)
  /-- Old trees that an edge leaves have at least `g` vertices. -/
  grown : Grown ends S B g
  /-- The old length bound fits the size bound. -/
  le_mul : N ≤ (c + 1) * g
  /-- New trees that an edge leaves have at least `g'` vertices. -/
  grown' : Grown ends S (B ∪ I) g'
  /-- The new length bound fits the size bound. -/
  le_mul' : N ≤ (c' + 1) * g'
  /-- The length test keeps every merged list with at most `c ^ 2` entries. -/
  sq_le : c ^ 2 ≤ m

namespace Phase

variable {B I : Set E} {c g c' g' : ℕ} {σ : State V E W} {m : ℕ}

private theorem merged_subset_full (h : Phase ends w S N B I c g c' g' σ m) :
    merged ends σ I ⊆ B ∪ full ends σ I :=
  Set.union_subset_union_left _ h.requirements.group_subset

omit [LinearOrder W] in
private theorem full_subset : B ∪ full ends σ I ⊆ B ∪ I :=
  Set.union_subset_union_right _ fun _ he => he.1

/-- A stored edge leaves the old tree at its far end. -/
private theorem not_joins_of_mem (h : Phase ends w S N B I c g c' g' σ m) {e : E} {x y : V}
    (hd : (e, x) ∈ σ.darts) (hxy : ends e = s(x, y)) : ¬Joins ends B x y := by
  obtain ⟨-, -, y', hxy', hy'⟩ := h.requirements.external hd
  rcases Sym2.eq_iff.1 (hxy.symm.trans hxy') with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact hy'
  · exact absurd (Joins.refl _) hy'

/-- Live vertices of one old tree share a merged list. -/
private theorem joins_merged_of_live (h : Phase ends w S N B I c g c' g' σ m) {u v : V}
    (hu : u ∈ σ.live) (hv : v ∈ σ.live) (huv : Joins ends B u v) :
    Joins ends (merged ends σ I) u v :=
  (h.requirements.unique hu hv huv).mono Set.subset_union_left

/-- Every vertex of the cluster of a stored end `x` is in the old tree of a stored end
whose list is merged with the list of `x`. -/
private theorem exists_dart_joins (h : Phase ends w S N B I c g c' g' σ m) {f₀ : E} {x p : V}
    (hx : (f₀, x) ∈ σ.darts) (hp : Joins ends (B ∪ full ends σ I) x p) :
    ∃ f t, (f, t) ∈ σ.darts ∧ Joins ends (merged ends σ I) x t ∧ Joins ends B t p := by
  induction hp with
  | refl => exact ⟨f₀, x, hx, Joins.refl _, Joins.refl _⟩
  | @tail a b _ hstep ih =>
    obtain ⟨f, t, hft, hxt, hta⟩ := ih
    obtain ⟨k, hk | hk, hab⟩ := hstep
    · exact ⟨f, t, hft, hxt, hta.trans (Joins.of_mem hk hab)⟩
    · obtain ⟨-, hka, hkb⟩ := (mem_full_iff hab).1 hk
      refine ⟨k, b, hkb, (hxt.trans (h.joins_merged_of_live
        (h.requirements.external hft).2.1 (h.requirements.external hka).2.1 hta)).trans
        (Joins.of_mem (Or.inr hk) hab), Joins.refl _⟩

/-- A stored end in the cluster of a stored end is in its merged list. -/
private theorem joins_merged_of_mem_cluster (h : Phase ends w S N B I c g c' g' σ m)
    {f₀ e : E} {x p : V} (hx : (f₀, x) ∈ σ.darts)
    (hp : Joins ends (B ∪ full ends σ I) x p) (hD : (e, p) ∈ σ.darts) :
    Joins ends (merged ends σ I) x p := by
  obtain ⟨f, t, hft, hxt, htp⟩ := h.exists_dart_joins hx hp
  exact hxt.trans (h.joins_merged_of_live (h.requirements.external hft).2.1
    (h.requirements.external hD).2.1 htp)

/-- R5 before the phase, for a merged list: its merged threshold is at most the weight of
an edge that leaves an old tree in its cluster and is not stored there, when the edge is
primary or stored at its far end. -/
private theorem mergedThreshold_le_of_notMem (h : Phase ends w S N B I c g c' g' σ m)
    {f₀ e : E} {x p q : V} (hx : (f₀, x) ∈ σ.darts)
    (hp : Joins ends (B ∪ full ends σ I) x p) (he : e ∈ S) (hpq : ends e = s(p, q))
    (hq : ¬Joins ends B p q) (hnd : (e, p) ∉ σ.darts)
    (hor : IsPrimary ends w S B e ∨ (e, q) ∈ σ.darts) :
    mergedThreshold ends σ I x ≤ w e := by
  obtain ⟨f, t, hft, hxt, htp⟩ := h.exists_dart_joins hx hp
  exact (mergedThreshold_le hft hxt).trans (h.requirements.threshold_le
    (h.requirements.external hft).2.1 htp he hpq hq hnd hor)

/-- A new forest edge is primary for the old forest. -/
private theorem isPrimary_of_notMem (h : Phase ends w S N B I c g c' g' σ m) {e : E}
    (he : e ∈ B ∪ I) (heB : e ∉ B) : IsPrimary ends w S B e :=
  isPrimary_of_mem_msf h.injective (fun _ hk => h.subset_msf (.inl hk)) (h.subset_msf he) heB

/-- The merged threshold of a kept list is at most the weight of every forest edge
leaving its cluster (after [ChongHanLam2001], Lemma 5.7). -/
private theorem mergedThreshold_le_of_leaves (h : Phase ends w S N B I c g c' g' σ m)
    {f₀ : E} {x : V} (hx : (f₀, x) ∈ σ.darts) (hk : Kept ends σ I m x) {f : E}
    (hf : f ∈ B ∪ I)
    (hcut : f ∈ (toGraph ends).edgeCut (joined ends (B ∪ full ends σ I) x)) :
    mergedThreshold ends σ I x ≤ w f := by
  obtain ⟨p, q, hpq, hp, hq⟩ := Graph.mem_edgeCut_iff.1 hcut
  have hfB : f ∉ B ∪ full ends σ I := fun hf' => notMem_edgeCut_joined hf' x hcut
  have hfI : f ∈ I := hf.resolve_left fun hfB' => hfB (.inl hfB')
  by_cases hmem : (f, p) ∈ σ.darts
  · exact absurd (hk.2 (f, p)
      (mem_mergedList.2 ⟨hmem, h.joins_merged_of_mem_cluster hx hp hmem⟩) hfI)
      fun hfull => hfB (.inr hfull)
  · exact h.mergedThreshold_le_of_notMem hx hp (msf_subset w (h.subset_msf hf)) hpq
      (fun hj => hq (Joins.trans hp (hj.mono Set.subset_union_left))) hmem
      (.inl (h.isPrimary_of_notMem hf fun hfB' => hfB (.inl hfB')))

/-- An entry of a kept cleaned list below the merged threshold leaves the new tree
(after [ChongHanLam2001], Lemmas 5.3 and 5.9). -/
private theorem not_joins_of_lt_mergedThreshold (h : Phase ends w S N B I c g c' g' σ m) {e : E}
    {x y : V} (hd : (e, x) ∈ cleanedList ends w σ I m x) (hk : Kept ends σ I m x)
    (hxy : ends e = s(x, y)) (hlt : (w e : WithTop W) < mergedThreshold ends σ I x) :
    ¬Joins ends (B ∪ I) x y := by
  intro hj
  obtain ⟨hml, hred⟩ := mem_cleanedList.1 hd
  have hD := (mem_mergedList.1 hml).1
  have heS := (h.requirements.external hD).1
  by_cases hyZ : y ∈ joined ends (B ∪ full ends σ I) x
  · by_cases hm : (e, y) ∈ σ.darts
    · have hxy' := h.joins_merged_of_mem_cluster hD hyZ hm
      exact hred ⟨y, hxy, hm, kept_congr hxy' hk, .inl hxy'⟩
    · exact (hlt.trans_le (h.mergedThreshold_le_of_notMem hD hyZ heS
        (hxy.trans Sym2.eq_swap) (fun hyx => h.not_joins_of_mem hD hxy hyx.symm) hm
        (.inr hD))).false
  · have hcut : e ∈ (toGraph ends).edgeCut (joined ends (B ∪ full ends σ I) x) :=
      mem_edgeCut_joined hxy hyZ
    by_cases heB : e ∈ B ∪ I
    · exact (hlt.trans_le (h.mergedThreshold_le_of_leaves hD hk heB hcut)).false
    · have hem : e ∉ msf ends w S := fun hem =>
        isAcyclic_iff.1 (isAcyclic_msf w h.injective) e hem x y hxy
          (hj.mono fun g hg => ⟨h.subset_msf hg, fun hge => heB (hge ▸ hg)⟩)
      have hlight : Joins ends {g | g ∈ S ∧ w g < w e} x y := by
        by_contra hlight
        exact hem ((mem_msf_iff w hxy).2 ⟨heS, hlight⟩)
      obtain ⟨f, ⟨hfB, hfe⟩, hfcut⟩ :=
        (hj.lt_of_subset_msf h.injective h.subset_msf hlight).exists_mem_edgeCut
          (mem_joined_self _ x) hyZ
      exact (hlt.trans_le ((h.mergedThreshold_le_of_leaves hD hk hfB hfcut).trans
        (WithTop.coe_le_coe.2 hfe.le))).false

/-- A merged list whose cluster has a forest edge as its lightest leaving edge does not
survive (after [ChongHanLam2001], §5.2, by the test of Lemma 5.5). -/
private theorem not_survives_of_mem (h : Phase ends w S N B I c g c' g' σ m) {u : V} {f : E}
    (hf : IsLightestLeaving ends w S (joined ends (B ∪ full ends σ I) u) f)
    (hfB : f ∈ B ∪ I) : ¬Survives ends w σ I m u := by
  rintro ⟨hk, ⟨e, x⟩, hd, hlt⟩
  obtain ⟨hD, hux⟩ := mem_mergedList.1 (mem_cleanedList.1 hd).1
  have hkx := kept_congr hux hk
  rw [joined_eq_of_joins (hux.mono h.merged_subset_full)] at hf
  rw [mergedThreshold_congr hux] at hlt
  obtain ⟨heS, -, y, hxy, -⟩ := h.requirements.external hD
  by_cases hyZ : y ∈ joined ends (B ∪ full ends σ I) x
  · exact h.not_joins_of_lt_mergedThreshold (cleanedList_congr hux ▸ hd) hkx hxy hlt
      (Joins.mono full_subset hyZ)
  · have hle := hf.le e heS (mem_edgeCut_joined hxy hyZ)
    exact (hlt.trans_le ((h.mergedThreshold_le_of_leaves hD hkx hfB hf.mem_edgeCut).trans
      (WithTop.coe_le_coe.2 hle))).false

/-- A surviving list whose cluster is not its whole new tree: the lightest edge leaving
the cluster is the lightest edge leaving the tree. -/
private theorem exists_isLightestLeaving_of_survives (h : Phase ends w S N B I c g c' g' σ m)
    {z z' : V} (hz : Survives ends w σ I m z) (hzz' : Joins ends (B ∪ I) z z')
    (hne : ¬Joins ends (B ∪ full ends σ I) z z') :
    ∃ f a b, ends f = s(a, b) ∧ IsLightestLeaving ends w S (joined ends (B ∪ I) z) f ∧
      a ∈ joined ends (B ∪ full ends σ I) z ∧ b ∉ joined ends (B ∪ I) z := by
  obtain ⟨k, hk, hkcut⟩ := hzz'.exists_mem_edgeCut (mem_joined_self _ z) hne
  obtain ⟨f, hf⟩ := exists_isLightestLeaving (w := w) (msf_subset w (h.subset_msf hk)) hkcut
  have hfT := (hf.mem_or_isLightestLeaving h.exitBounded h.injective h.subset_msf
    (joined_mono full_subset z)).resolve_left fun hfB => h.not_survives_of_mem hf hfB hz
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ends_of_mem_edgeCut_of_subset (joined_mono full_subset z)
    hf.mem_edgeCut hfT.mem_edgeCut
  exact ⟨f, a, b, hab, hfT, ha, hb⟩

/-- A new tree has at most one surviving list (after [ChongHanLam2001], §5.2). Of two
clusters in one tree, one has a tree edge as its lightest leaving edge. -/
private theorem joins_merged_of_survives (h : Phase ends w S N B I c g c' g' σ m) {u u' : V}
    (hu : Survives ends w σ I m u) (hu' : Survives ends w σ I m u')
    (huu' : Joins ends (B ∪ I) u u') : Joins ends (merged ends σ I) u u' := by
  obtain ⟨⟨e, x⟩, hd, -⟩ := hu.2
  obtain ⟨⟨e', x'⟩, hd', -⟩ := hu'.2
  obtain ⟨hD, hux⟩ := mem_mergedList.1 (mem_cleanedList.1 hd).1
  obtain ⟨hD', hux'⟩ := mem_mergedList.1 (mem_cleanedList.1 hd').1
  by_cases hZ : Joins ends (B ∪ full ends σ I) u u'
  · exact (hux.trans (h.joins_merged_of_mem_cluster hD (((hux.mono
      h.merged_subset_full).symm.trans hZ).trans (hux'.mono h.merged_subset_full)) hD')).trans
      hux'.symm
  exfalso
  -- each of the two clusters has a lightest leaving edge, which leaves the tree
  obtain ⟨f, a, b, hab, hf, ha, -⟩ := h.exists_isLightestLeaving_of_survives hu huu' hZ
  obtain ⟨f', a', b', hab', hf', ha', hb'⟩ :=
    h.exists_isLightestLeaving_of_survives hu' huu'.symm fun hj => hZ hj.symm
  rw [← joined_eq_of_joins huu'] at hf' hb'
  obtain rfl : f = f' := hf.unique h.injective hf'
  rcases Sym2.eq_iff.1 (hab.symm.trans hab') with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hZ (Joins.trans ha (Joins.symm ha'))
  · exact hb' (joined_mono full_subset u ha)

/-! ### The core list of a small tree -/

/-- The core list of a small tree stores no new edge at one end only
(after [ChongHanLam2001], Lemma 5.1(i)). Otherwise cut the tree at such an edge `e`. On the far
side `e` is the lightest leaving edge, so the base of `e` at its far end lies in the far
side, and it is heavy because `e` is not stored there. -/
private theorem mem_full_of_isCore (h : Phase ends w S N B I c g c' g' σ m) {a : V} {f : E}
    (hc : IsCore ends w S N (B ∪ I) a f) {d : E × V} (hd : d ∈ mergedList ends σ I a)
    (hdI : d.1 ∈ I) : d.1 ∈ full ends σ I := by
  obtain ⟨e, p⟩ := d
  by_contra hfull
  obtain ⟨hD, hap⟩ := mem_mergedList.1 hd
  obtain ⟨heS, -, q, hpq, hq⟩ := h.requirements.external hD
  have hmq : (e, q) ∉ σ.darts := fun hmq => hfull ((mem_full_iff hpq).2 ⟨hdI, hD, hmq⟩)
  have heB' : e ∈ B ∪ I := .inr hdI
  have heB : e ∉ B := fun heB => hq (Joins.of_mem heB hpq)
  have hheavy : ¬Light ends w S N B q (w e) := fun hl =>
    hmq (h.requirements.mem_of_light heS (hpq.trans Sym2.eq_swap) (fun hj => hq hj.symm)
      (h.isPrimary_of_notMem heB' heB) hl)
  have hMC : merged ends σ I ⊆ (B ∪ I) \ {e} := fun k hk =>
    ⟨h.requirements.merged_subset hk, fun hke => (h.merged_subset_full hk).elim
      (fun hkB => heB (hke ▸ hkB)) fun hkf => hfull (hke ▸ hkf)⟩
  have hacyc : ¬Joins ends ((B ∪ I) \ {e}) p q :=
    isAcyclic_iff.1 ((isAcyclic_msf w h.injective).mono h.subset_msf) e heB' p q hpq
  have hcut : e ∈ (toGraph ends).edgeCut (joined ends ((B ∪ I) \ {e}) q) :=
    mem_edgeCut_joined (hpq.trans Sym2.eq_swap) fun hj => hacyc (Joins.symm hj)
  obtain ⟨l, hl⟩ := exists_isLightestLeaving (w := w) heS hcut
  have hTb : joined ends ((B ∪ I) \ {e}) q ⊆ joined ends (B ∪ I) a := fun z hz =>
    ((hap.mono h.requirements.merged_subset).trans (Joins.of_mem heB' hpq)).trans
      (Joins.mono Set.sdiff_subset hz)
  obtain rfl : l = e := by
    rcases hl.mem_or_isLightestLeaving h.exitBounded h.injective h.subset_msf hTb with hlB | hlT
    · by_contra hne
      exact notMem_edgeCut_joined (B := (B ∪ I) \ {e}) ⟨hlB, hne⟩ q hl.mem_edgeCut
    · exact absurd (Joins.symm (Joins.trans
        (hc.mem_of_isLightestLeaving h.injective hTb hl.mem_edgeCut hlT) (hap.mono hMC))) hacyc
  have hbase := hl.base_subset (B := B)
    (fun k hk => ⟨.inl hk, fun hke => heB (hke ▸ hk)⟩) (mem_joined_self _ q)
  exact hheavy ((Set.encard_le_encard (hbase.trans hTb)).trans_lt hc.small)

/-- The merged list of a tree with fewer than `N` vertices has at most `c ^ 2` entries:
at most `c` old trees inside it store entries, and each stores at most `c`. -/
private theorem card_mergedList_le (h : Phase ends w S N B I c g c' g' σ m) {a : V}
    (ha : (joined ends (B ∪ I) a).encard < N) : #(mergedList ends σ I a) ≤ c ^ 2 := by
  classical
  set t : E × V → Set V := fun d => joined ends B d.2
  have hfiber : ∀ P ∈ (mergedList ends σ I a).image t,
      #{d ∈ mergedList ends σ I a | t d = P} ≤ c := by
    intro P hP
    obtain ⟨d₀, hd₀, rfl⟩ := mem_image.1 hP
    have hsub : (({d ∈ mergedList ends σ I a | t d = t d₀} : Finset (E × V)) : Set (E × V)) ⊆
        {d | d ∈ σ.darts ∧ Joins ends σ.group d₀.2 d.2} := by
      intro d hd
      obtain ⟨hd, heq⟩ := mem_filter.1 (mem_coe.1 hd)
      have hD := (mem_mergedList.1 hd).1
      have hj : d.2 ∈ t d₀ := heq ▸ (mem_joined_self B d.2 : d.2 ∈ t d)
      exact ⟨hD, h.requirements.unique (h.requirements.external (mem_mergedList.1 hd₀).1).2.1
        (h.requirements.external hD).2.1 hj⟩
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (σ.darts.finite_toSet.subset fun d hd => hd.1)).trans
      (h.requirements.card_le d₀.2)
  set r : Set V → V := fun P => if hP : P.Nonempty then hP.choose else a
  have hr : ∀ d ∈ mergedList ends σ I a, joined ends B (r (t d)) = t d := by
    intro d _
    have hne : (t d).Nonempty := ⟨d.2, mem_joined_self B d.2⟩
    have hmem : r (t d) ∈ t d := by
      have hrd : r (t d) = hne.choose := by simp only [r, hne, ↓reduceDIte]
      rw [hrd]
      exact hne.choose_spec
    exact (joined_eq_of_joins hmem).symm
  have himage : ((#((mergedList ends σ I a).image t) * g : ℕ) : ℕ∞) ≤
      (joined ends (B ∪ I) a).encard := by
    refine card_mul_le_encard_of_not_joins (ends := ends) (B := B) _ r ?_ ?_ ?_
    · intro P hP P' hP' hne hj
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hP
      obtain ⟨d', hd', rfl⟩ := mem_image.1 hP'
      exact hne (by rw [← hr d hd, ← hr d' hd', joined_eq_of_joins hj])
    · intro P hP
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hP
      rw [hr d hd]
      obtain ⟨heS, -, y, hxy, hy⟩ := h.requirements.external (mem_mergedList.1 hd).1
      exact h.grown.le_encard heS (mem_edgeCut_joined hxy hy)
    · intro P hP
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hP
      rw [hr d hd]
      exact fun z hz => Joins.trans
        ((mem_mergedList.1 hd).2.mono h.requirements.merged_subset)
        (Joins.mono Set.subset_union_left hz)
  have hlt : #((mergedList ends σ I a).image t) * g < (c + 1) * g :=
    (Nat.cast_lt.1 (himage.trans_lt ha)).trans_le h.le_mul
  have hc : #((mergedList ends σ I a).image t) ≤ c :=
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right hlt)
  calc #(mergedList ends σ I a) ≤ c * #((mergedList ends σ I a).image t) :=
        card_le_mul_card_image _ c hfiber
    _ ≤ c * c := Nat.mul_le_mul_left c hc
    _ = c ^ 2 := (sq c).symm

/-- An entry for a primary edge leaving the new tree is not removed in step 2(b). -/
private theorem not_redundant_of_isPrimary (h : Phase ends w S N B I c g c' g' σ m) {e : E}
    {x y : V} (hxy : ends e = s(x, y)) (hy : ¬Joins ends (B ∪ I) x y)
    (hprim : IsPrimary ends w S (B ∪ I) e) : ¬Redundant ends w σ I m (e, x) := by
  have hM : merged ends σ I ⊆ B ∪ I := h.requirements.merged_subset
  rintro ⟨y', hxy', -, -, hred⟩
  obtain rfl : y = y' := Sym2.congr_right.1 (hxy.symm.trans hxy')
  rcases hred with hj | ⟨e', x', y'', hd', -, he', hxx', hyy', hlt⟩
  · exact hy (hj.mono hM)
  · exact (hprim e' (h.requirements.external hd').1 x y x' y'' hxy he' (hxx'.mono hM)
      (hyy'.mono hM)).not_gt hlt

/-- The core list of a small tree survives the phase. -/
private theorem survives_of_isCore (h : Phase ends w S N B I c g c' g' σ m) {a : V}
    {f : E} (hc : IsCore ends w S N (B ∪ I) a f) : Survives ends w σ I m a := by
  obtain ⟨b, hab, hb⟩ := hc.exists_ends
  have hD := h.requirements.mem_darts_of_isCore Set.subset_union_left hc
  exact ⟨⟨(h.card_mergedList_le hc.small).trans h.sq_le,
    fun d hd hdI => h.mem_full_of_isCore hc hd hdI⟩, (f, a),
    mem_cleanedList.2 ⟨mem_mergedList.2 ⟨hD, Joins.refl _⟩,
      h.not_redundant_of_isPrimary hab hb hc.lightest.isPrimary⟩,
    h.requirements.lt_mergedThreshold_of_light hc.light⟩

/-- A stored light edge leaving a small new tree is stored in the core list
(after [ChongHanLam2001], Lemma 5.2). Otherwise the lightest edge leaving its cluster is a tree
edge stored at its inner end only, which is heavy at its far end. -/
private theorem joins_merged_of_light (h : Phase ends w S N B I c g c' g' σ m) {a : V}
    {f : E} (hc : IsCore ends w S N (B ∪ I) a f) {e : E} {x y : V} (hD : (e, x) ∈ σ.darts)
    (hxy : ends e = s(x, y)) (hy : ¬Joins ends (B ∪ I) x y) (hax : Joins ends (B ∪ I) a x)
    (hl : Light ends w S N (B ∪ I) x (w e)) : Joins ends (merged ends σ I) a x := by
  suffices hZ : Joins ends (B ∪ full ends σ I) a x from
    h.joins_merged_of_mem_cluster
      (h.requirements.mem_darts_of_isCore Set.subset_union_left hc) hZ hD
  by_contra hZ
  have heS := (h.requirements.external hD).1
  have hsub : joined ends (B ∪ full ends σ I) x ⊆ joined ends (B ∪ I) a := fun z hz =>
    hax.trans (Joins.mono full_subset hz)
  have hcut : e ∈ (toGraph ends).edgeCut (joined ends (B ∪ full ends σ I) x) :=
    mem_edgeCut_joined hxy fun hj => hy (Joins.mono full_subset hj)
  obtain ⟨l, hl'⟩ := exists_isLightestLeaving (w := w) heS hcut
  have hle : w l ≤ w e := hl'.le e heS hcut
  rcases hl'.mem_or_isLightestLeaving h.exitBounded h.injective h.subset_msf
    (joined_mono full_subset x) with hlB | hlT
  · obtain ⟨p, q, (hpq : ends l = s(p, q)), hp, hq⟩ := Graph.mem_edgeCut_iff.1 hl'.mem_edgeCut
    have hlB0 : l ∉ B := fun hb =>
      notMem_edgeCut_joined (B := B ∪ full ends σ I) (Or.inl hb) x hl'.mem_edgeCut
    have hlfull : l ∉ full ends σ I := fun hf =>
      notMem_edgeCut_joined (B := B ∪ full ends σ I) (Or.inr hf) x hl'.mem_edgeCut
    have hlI : l ∈ I := hlB.resolve_left hlB0
    have hprim := h.isPrimary_of_notMem hlB hlB0
    have hlS := msf_subset w (h.subset_msf hlB)
    have hpqB : ¬Joins ends B p q := fun hj =>
      hq (Joins.trans hp (hj.mono Set.subset_union_left))
    have hbase := hl'.base_subset (B := B) Set.subset_union_left hp
    have hlp : (l, p) ∈ σ.darts := h.requirements.mem_of_light hlS hpq hpqB hprim
      ((Set.encard_le_encard (hbase.trans hsub)).trans_lt hc.small)
    have hlq : (l, q) ∉ σ.darts := fun hlq => hlfull ((mem_full_iff hpq).2 ⟨hlI, hlp, hlq⟩)
    refine hlq (h.requirements.mem_of_light hlS (hpq.trans Sym2.eq_swap)
      (fun hj => hpqB hj.symm) hprim ((hl.congr ?_).mono Set.subset_union_left hle))
    exact (Joins.mono full_subset hp).trans (Joins.of_mem hlB hpq)
  · rw [← joined_eq_of_joins hax] at hlT
    exact hZ (Joins.symm (hc.mem_of_isLightestLeaving h.injective hsub hl'.mem_edgeCut hlT))

/-- A light entry of the core list of a small tree is primary (after
[ChongHanLam2001], Lemma 5.4). Otherwise the primary edge between the same two trees is
stored at both ends, in the core lists of the two trees, and the entry is removed in
step 2(b). -/
private theorem isPrimary_of_light (h : Phase ends w S N B I c g c' g' σ m) {a : V}
    {f : E} (hc : IsCore ends w S N (B ∪ I) a f) {e : E} {x y : V}
    (hd : (e, x) ∈ cleanedList ends w σ I m a) (hxy : ends e = s(x, y))
    (hy : ¬Joins ends (B ∪ I) x y) (hl : Light ends w S N (B ∪ I) x (w e)) :
    IsPrimary ends w S (B ∪ I) e := by
  by_contra hsec
  obtain ⟨hml, hred⟩ := mem_cleanedList.1 hd
  obtain ⟨hD, hax⟩ := mem_mergedList.1 hml
  have heS := (h.requirements.external hD).1
  have hM : merged ends σ I ⊆ B ∪ I := h.requirements.merged_subset
  have hBB : B ⊆ B ∪ I := Set.subset_union_left
  -- the lightest edge between the two trees
  obtain ⟨e₀, x₀, y₀, he₀S, hxy₀, hxx₀, hyy₀, hprim₀, hle₀⟩ :=
    exists_isPrimary_le (w := w) (B := B ∪ I) heS hxy
  have hlt : w e₀ < w e := lt_of_le_of_ne hle₀ fun heq => hsec (h.injective heq ▸ hprim₀)
  have hy₀ : ¬Joins ends (B ∪ I) x₀ y₀ := fun hj => hy ((hxx₀.trans hj).trans hyy₀.symm)
  -- its entry at the first tree is in the core list
  have hl₀ : Light ends w S N (B ∪ I) x₀ (w e₀) := (hl.congr hxx₀).mono subset_rfl hlt.le
  have hD₀ : (e₀, x₀) ∈ σ.darts :=
    h.requirements.mem_of_light_of_subset hBB he₀S hxy₀ hy₀ hprim₀ hl₀
  have hax₀ := h.joins_merged_of_light hc hD₀ hxy₀ hy₀ ((hax.mono hM).trans hxx₀) hl₀
  -- the second tree is small as well
  have hjoin : Joins ends (B ∪ I ∪ {k | k ∈ S ∧ w k < w e}) x y :=
    ((hxx₀.mono Set.subset_union_left).trans
      (Joins.of_mem (Or.inr (show e₀ ∈ {k | k ∈ S ∧ w k < w e} from ⟨he₀S, hlt⟩)) hxy₀)).trans
      (hyy₀.symm.mono Set.subset_union_left)
  have hly : Light ends w S N (B ∪ I) y (w e) := by
    unfold Light base at hl ⊢
    rwa [← joined_eq_of_joins hjoin]
  have hly₀ : Light ends w S N (B ∪ I) y₀ (w e₀) := (hly.congr hyy₀).mono subset_rfl hlt.le
  obtain ⟨a', f', hya', hc'⟩ :=
    hly.exists_isCore heS (hxy.trans Sym2.eq_swap) fun hj => hy hj.symm
  -- both edges are stored in its core list
  have hD₀' : (e₀, y₀) ∈ σ.darts := h.requirements.mem_of_light_of_subset hBB he₀S
    (hxy₀.trans Sym2.eq_swap) (fun hj => hy₀ hj.symm) hprim₀ hly₀
  have ha'y₀ := h.joins_merged_of_light hc' hD₀' (hxy₀.trans Sym2.eq_swap)
    (fun hj => hy₀ hj.symm) (hya'.symm.trans hyy₀) hly₀
  have hprimB : IsPrimary ends w S B e := by
    by_contra hn
    exact h.requirements.heavy_of_not_isPrimary hD hn (hl.mono hBB le_rfl)
  have hDy : (e, y) ∈ σ.darts := h.requirements.mem_of_light heS
    (hxy.trans Sym2.eq_swap) (fun hj => hy (hj.symm.mono hBB)) hprimB (hly.mono hBB le_rfl)
  have ha'y := h.joins_merged_of_light hc' hDy (hxy.trans Sym2.eq_swap)
    (fun hj => hy hj.symm) hya'.symm hly
  exact hred ⟨y, hxy, hDy, kept_congr ha'y (h.survives_of_isCore hc').1,
    .inr ⟨e₀, x₀, y₀, hD₀, hD₀', hxy₀, hax.symm.trans hax₀, ha'y.symm.trans ha'y₀, hlt⟩⟩

/-! ### The requirements after the phase -/

/-- A light entry of the core list of a small tree is a light primary edge leaving the
tree. -/
private theorem mem_lightPrimary_of_light (h : Phase ends w S N B I c g c' g' σ m)
    {a : V} {f : E} (hc : IsCore ends w S N (B ∪ I) a f) {d : E × V}
    (hd : d ∈ cleanedList ends w σ I m a) (hl : Light ends w S N (B ∪ I) a (w d.1)) :
    d ∈ lightPrimary ends w S N (B ∪ I) a := by
  obtain ⟨e, x⟩ := d
  obtain ⟨hD, hax⟩ := mem_mergedList.1 (mem_cleanedList.1 hd).1
  have hax' := hax.mono h.requirements.merged_subset
  obtain ⟨heS, -, y, hxy, -⟩ := h.requirements.external hD
  have hlx := hl.congr hax'
  have hdx : (e, x) ∈ cleanedList ends w σ I m x := by rwa [← cleanedList_congr hax]
  have hy := h.not_joins_of_lt_mergedThreshold hdx
    (kept_congr hax (h.survives_of_isCore hc).1) hxy
    (h.requirements.lt_mergedThreshold_of_light hlx)
  exact ⟨heS, hax', ⟨y, hxy, hy⟩, h.isPrimary_of_light hc hd hxy hy hlx, hlx⟩

/-- A light entry of the core list of a small tree is among its `c'` lightest entries:
it and the lighter entries are light primary edges leaving the tree, and there are at
most `c'` of those. -/
private theorem mem_truncatedList_of_light (h : Phase ends w S N B I c g c' g' σ m)
    {a : V} {f : E} (hc : IsCore ends w S N (B ∪ I) a f) {d : E × V}
    (hd : d ∈ cleanedList ends w σ I m a) (hl : Light ends w S N (B ∪ I) a (w d.1)) :
    d ∈ truncatedList ends w σ I m c' a := by
  classical
  refine mem_truncatedList.2 ⟨hd, ?_⟩
  set L := {d' ∈ cleanedList ends w σ I m a | w d'.1 < w d.1}
  have hsub : ((insert d L : Finset (E × V)) : Set (E × V)) ⊆
      lightPrimary ends w S N (B ∪ I) a := by
    intro d' hd'
    rcases mem_insert.1 (mem_coe.1 hd') with rfl | hd'
    · exact h.mem_lightPrimary_of_light hc hd hl
    · obtain ⟨hd'c, hlt⟩ := mem_filter.1 hd'
      exact h.mem_lightPrimary_of_light hc hd'c (hl.mono subset_rfl hlt.le)
  have hcard := (Set.encard_le_encard hsub).trans
    (encard_lightPrimary_le h.injective h.grown' h.le_mul' a)
  rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le,
    card_insert_of_notMem fun hmem => (mem_filter.1 hmem).2.false] at hcard

/-- R2 after the phase: a list has at most `c'` entries. -/
private theorem ncard_step_le (h : Phase ends w S N B I c g c' g' σ m) (u : V) :
    {d | d ∈ (step ends w σ I m c').darts ∧
      Joins ends (merged ends σ I) u d.2}.ncard ≤ c' := by
  classical
  rcases Set.eq_empty_or_nonempty {d | d ∈ (step ends w σ I m c').darts ∧
      Joins ends (merged ends σ I) u d.2} with h0 | ⟨d₀, hd₀, hud₀⟩
  · rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  have hk : Kept ends σ I m u := kept_congr hud₀.symm (mem_darts_step.1 hd₀).2.1.1
  have hsub : {d | d ∈ (step ends w σ I m c').darts ∧
      Joins ends (merged ends σ I) u d.2} ⊆
      (truncatedList ends w σ I m c' u : Set (E × V)) := by
    rintro d ⟨hd, hud⟩
    rw [mem_coe, truncatedList_congr hud]
    exact (mem_darts_step.1 hd).2.2.1
  have hinj : Set.InjOn (fun d : E × V => w d.1) (cleanedList ends w σ I m u) := by
    rintro ⟨e, x⟩ hd ⟨e', x'⟩ hd' hww
    obtain rfl : e = e' := h.injective hww
    by_contra hne
    obtain ⟨hml, hred⟩ := mem_cleanedList.1 (mem_coe.1 hd)
    obtain ⟨hD, hux⟩ := mem_mergedList.1 hml
    obtain ⟨hD', hux'⟩ := mem_mergedList.1 (mem_cleanedList.1 (mem_coe.1 hd')).1
    obtain ⟨-, -, y, hxy, -⟩ := h.requirements.external hD
    obtain ⟨-, -, y', hxy', -⟩ := h.requirements.external hD'
    have hx'y : x' = y := by
      rcases Sym2.eq_iff.1 (hxy'.symm.trans hxy) with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl hne
      · rfl
    subst hx'y
    exact hred ⟨x', hxy, hD', kept_congr hux' hk, .inl (hux.symm.trans hux')⟩
  calc _ ≤ #(truncatedList ends w σ I m c' u) :=
        (Set.ncard_le_ncard hsub (finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ ≤ c' := card_truncatedList_le hinj

/-- R3 after the phase: a light primary edge leaving a new tree is stored. -/
private theorem mem_step_of_light (h : Phase ends w S N B I c g c' g' σ m) {e : E}
    {x y : V} (he : e ∈ S) (hxy : ends e = s(x, y)) (hy : ¬Joins ends (B ∪ I) x y)
    (hprim : IsPrimary ends w S (B ∪ I) e) (hl : Light ends w S N (B ∪ I) x (w e)) :
    (e, x) ∈ (step ends w σ I m c').darts := by
  classical
  have hBB : B ⊆ B ∪ I := Set.subset_union_left
  obtain ⟨a, f, hxa, hc⟩ := hl.exists_isCore he hxy hy
  have hD := h.requirements.mem_of_light_of_subset hBB he hxy hy hprim hl
  have hax := h.joins_merged_of_light hc hD hxy hy hxa.symm hl
  have hcl : (e, x) ∈ cleanedList ends w σ I m a := mem_cleanedList.2
    ⟨mem_mergedList.2 ⟨hD, hax⟩, h.not_redundant_of_isPrimary hxy hy hprim⟩
  have hla : Light ends w S N (B ∪ I) a (w e) := hl.congr hxa
  refine mem_darts_step.2 ⟨hD, survives_congr hax (h.survives_of_isCore hc), ?_, ?_⟩
  · rw [← truncatedList_congr hax]
    exact h.mem_truncatedList_of_light hc hcl hla
  · rw [← newThreshold_congr hax, newThreshold, lt_inf_iff]
    refine ⟨h.requirements.lt_mergedThreshold_of_light hla,
      (Finset.lt_inf_iff (WithTop.coe_lt_top _)).2 fun d hd => ?_⟩
    obtain ⟨hdc, hdt⟩ := mem_sdiff.1 hd
    exact WithTop.coe_lt_coe.2 (lt_of_not_ge fun hle =>
      hdt (h.mem_truncatedList_of_light hc hdc (hla.mono subset_rfl hle)))

/-- R1 after the phase: an entry leaves the new tree at its far end. -/
private theorem not_joins_of_mem_step (h : Phase ends w S N B I c g c' g' σ m) {e : E}
    {x y : V} (hd : (e, x) ∈ (step ends w σ I m c').darts) (hxy : ends e = s(x, y)) :
    ¬Joins ends (B ∪ I) x y := by
  obtain ⟨-, hs, htr, hlt⟩ := mem_darts_step.1 hd
  exact h.not_joins_of_lt_mergedThreshold (mem_truncatedList.1 htr).1 hs.1 hxy
    (hlt.trans_le inf_le_left)

/-- R3 after the phase: a light stored edge is primary. -/
private theorem isPrimary_of_mem_step (h : Phase ends w S N B I c g c' g' σ m) {e : E}
    {x : V} (hd : (e, x) ∈ (step ends w σ I m c').darts)
    (hl : Light ends w S N (B ∪ I) x (w e)) : IsPrimary ends w S (B ∪ I) e := by
  obtain ⟨hD, hs, htr, -⟩ := mem_darts_step.1 hd
  obtain ⟨heS, -, y, hxy, -⟩ := h.requirements.external hD
  have hcl := (mem_truncatedList.1 htr).1
  have hy := h.not_joins_of_mem_step hd hxy
  obtain ⟨a, f, hxa, hc⟩ := hl.exists_isCore heS hxy hy
  have hxa' := h.joins_merged_of_survives hs (h.survives_of_isCore hc) hxa
  refine h.isPrimary_of_light hc ?_ hxy hy hl
  rwa [← cleanedList_congr hxa']

/-- R4 after the phase: a finite threshold is heavy. The merged threshold is heavy
because old thresholds are, and an entry cut off in step 3(a) is heavy because light
entries are among the `c'` lightest. -/
private theorem newThreshold_heavy (h : Phase ends w S N B I c g c' g' σ m) {u : V}
    {α : W} (hu : Survives ends w σ I m u)
    (hth : newThreshold ends w σ I m c' u = α) : ¬Light ends w S N (B ∪ I) u α := by
  classical
  intro hl
  have hmt := h.requirements.lt_mergedThreshold_of_light hl
  rw [newThreshold] at hth
  rcases le_total (mergedThreshold ends σ I u)
    ((cleanedList ends w σ I m u \ truncatedList ends w σ I m c' u).inf
      fun d => (w d.1 : WithTop W)) with hle | hle
  · rw [inf_eq_left.2 hle] at hth
    exact (hth ▸ hmt).false
  · rw [inf_eq_right.2 hle] at hth
    have hne : (cleanedList ends w σ I m u \ truncatedList ends w σ I m c' u).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.inf_empty] at hth
      exact WithTop.top_ne_coe hth
    obtain ⟨⟨e, x⟩, hd, heq⟩ := exists_mem_eq_inf _ hne fun d : E × V => (w d.1 : WithTop W)
    obtain ⟨hdc, hdt⟩ := mem_sdiff.1 hd
    obtain rfl : w e = α := WithTop.coe_injective (heq.symm.trans hth)
    obtain ⟨hD, hux⟩ := mem_mergedList.1 (mem_cleanedList.1 hdc).1
    obtain ⟨heS, -, y, hxy, -⟩ := h.requirements.external hD
    have hux' := hux.mono h.requirements.merged_subset
    have hdx : (e, x) ∈ cleanedList ends w σ I m x := by rwa [← cleanedList_congr hux]
    have hmx : (w e : WithTop W) < mergedThreshold ends σ I x := by
      rwa [← mergedThreshold_congr hux]
    have hy := h.not_joins_of_lt_mergedThreshold hdx (kept_congr hux hu.1) hxy hmx
    obtain ⟨a, f, hxa, hc⟩ := (hl.congr hux').exists_isCore heS hxy hy
    have hua := hux'.trans hxa
    have hua' := h.joins_merged_of_survives hu (h.survives_of_isCore hc) hua
    refine hdt ?_
    rw [truncatedList_congr hua']
    refine h.mem_truncatedList_of_light hc ?_ (hl.congr hua)
    rwa [← cleanedList_congr hua']

/-- The merged threshold of a surviving list is at most the weight of an edge leaving
the new tree outside the cluster of the list (after [ChongHanLam2001], Lemma 5.8, case 2): the
lightest edge leaving the rest of the tree is a tree edge leaving the cluster. -/
private theorem mergedThreshold_le_of_notMem_cluster (h : Phase ends w S N B I c g c' g' σ m)
    {e₁ : E} {x₁ x y : V} {e : E} (hD₁ : (e₁, x₁) ∈ σ.darts)
    (hs : Survives ends w σ I m x₁) (hx₁x : Joins ends (B ∪ I) x₁ x)
    (hZ : x ∉ joined ends (B ∪ full ends σ I) x₁) (he : e ∈ S) (hxy : ends e = s(x, y))
    (hy : ¬Joins ends (B ∪ I) x y) : mergedThreshold ends σ I x₁ ≤ w e := by
  have hZT : joined ends (B ∪ full ends σ I) x₁ ⊆ joined ends (B ∪ I) x₁ :=
    joined_mono full_subset x₁
  have hcut : e ∈ (toGraph ends).edgeCut
      (joined ends (B ∪ I) x₁ \ joined ends (B ∪ full ends σ I) x₁) :=
    Graph.mem_edgeCut_iff.2 ⟨x, y, hxy, ⟨hx₁x, hZ⟩, fun hyP => hy (hx₁x.symm.trans hyP.1)⟩
  obtain ⟨l, hl⟩ := exists_isLightestLeaving (w := w) he hcut
  refine le_trans ?_ (WithTop.coe_le_coe.2 (hl.le e he hcut))
  rcases hl.mem_or_isLightestLeaving h.exitBounded h.injective h.subset_msf
    Set.sdiff_subset with hlB | hlT
  · obtain ⟨p, q, (hpq : ends l = s(p, q)), hp, hq⟩ := Graph.mem_edgeCut_iff.1 hl.mem_edgeCut
    have hqT : q ∈ joined ends (B ∪ I) x₁ := Joins.trans hp.1 (Joins.of_mem hlB hpq)
    have hqZ : q ∈ joined ends (B ∪ full ends σ I) x₁ := by
      by_contra hqZ
      exact hq ⟨hqT, hqZ⟩
    exact h.mergedThreshold_le_of_leaves hD₁ hs.1 hlB
      (Graph.mem_edgeCut_iff.2 ⟨q, p, hpq.trans Sym2.eq_swap, hqZ, hp.2⟩)
  · exfalso
    obtain ⟨lZ, a', b', hab', hlZT, ha', -⟩ :=
      h.exists_isLightestLeaving_of_survives hs hx₁x hZ
    obtain rfl : lZ = l := hlZT.unique h.injective hlT
    obtain ⟨p, q, hpq, hp, hq⟩ := exists_ends_of_mem_edgeCut_of_subset
      (Set.sdiff_subset : joined ends (B ∪ I) x₁ \ joined ends (B ∪ full ends σ I) x₁ ⊆ _)
      hl.mem_edgeCut hlT.mem_edgeCut
    rcases Sym2.eq_iff.1 (hab'.symm.trans hpq) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hp.2 ha'
    · exact hq (hZT ha')

/-- R5 after the phase (after [ChongHanLam2001], Lemma 5.8). Inside the cluster of the list,
the edge was missing before the phase or was removed in one of its steps. -/
private theorem newThreshold_le (h : Phase ends w S N B I c g c' g' σ m) {u x y : V} {e : E}
    (hu : Survives ends w σ I m u) (hux : Joins ends (B ∪ I) u x) (he : e ∈ S)
    (hxy : ends e = s(x, y)) (hy : ¬Joins ends (B ∪ I) x y)
    (hnd : (e, x) ∉ (step ends w σ I m c').darts)
    (hor : IsPrimary ends w S (B ∪ I) e ∨ (e, y) ∈ (step ends w σ I m c').darts) :
    newThreshold ends w σ I m c' u ≤ w e := by
  classical
  have hM : merged ends σ I ⊆ B ∪ I := h.requirements.merged_subset
  have hBB : B ⊆ B ∪ I := Set.subset_union_left
  obtain ⟨⟨e₁, x₁⟩, hd₁, -⟩ := hu.2
  obtain ⟨hD₁, hux₁⟩ := mem_mergedList.1 (mem_cleanedList.1 hd₁).1
  have hk₁ := kept_congr hux₁ hu.1
  have hnt : newThreshold ends w σ I m c' u ≤ mergedThreshold ends σ I x₁ := by
    rw [← mergedThreshold_congr hux₁]
    exact inf_le_left
  by_cases hZ : x ∈ joined ends (B ∪ full ends σ I) x₁
  · by_cases hD : (e, x) ∈ σ.darts
    · have hux' : Joins ends (merged ends σ I) u x :=
        hux₁.trans (h.joins_merged_of_mem_cluster hD₁ hZ hD)
      rw [newThreshold_congr hux']
      by_contra hlt
      rw [not_le] at hlt
      have htr : (e, x) ∉ truncatedList ends w σ I m c' x := fun htr =>
        hnd (mem_darts_step.2 ⟨hD, survives_congr hux' hu, htr, hlt⟩)
      by_cases hcl : (e, x) ∈ cleanedList ends w σ I m x
      · exact (hlt.trans_le (inf_le_right.trans (Finset.inf_le
          (f := fun d : E × V => (w d.1 : WithTop W)) (mem_sdiff.2 ⟨hcl, htr⟩)))).false
      · have hred : Redundant ends w σ I m (e, x) := by
          by_contra hred
          exact hcl (mem_cleanedList.2 ⟨mem_mergedList.2 ⟨hD, Joins.refl _⟩, hred⟩)
        obtain ⟨y', hxy', -, -, hred⟩ := hred
        obtain rfl : y = y' := Sym2.congr_right.1 (hxy.symm.trans hxy')
        rcases hred with hj | ⟨e₂, x₂, y₂, hD₂, hD₂', he₂, hxx₂, hyy₂, hlt₂⟩
        · exact hy (hj.mono hM)
        · rcases hor with hprim | hmy
          · exact (hprim e₂ (h.requirements.external hD₂).1 x y x₂ y₂ hxy he₂ (hxx₂.mono hM)
              (hyy₂.mono hM)).not_gt hlt₂
          · have hcy := (mem_truncatedList.1 (mem_darts_step.1 hmy).2.2.1).1
            exact (mem_cleanedList.1 hcy).2 ⟨x, hxy.trans Sym2.eq_swap, hD,
              kept_congr hux' hu.1, .inr ⟨e₂, y₂, x₂, hD₂', hD₂, he₂.trans Sym2.eq_swap,
                hyy₂, hxx₂, hlt₂⟩⟩
    · exact hnt.trans (h.mergedThreshold_le_of_notMem hD₁ hZ he hxy
        (fun hj => hy (hj.mono hBB)) hD
        (hor.imp (fun hp => hp.mono hBB) fun hm => (mem_darts_step.1 hm).1))
  · exact hnt.trans (h.mergedThreshold_le_of_notMem_cluster hD₁ (survives_congr hux₁ hu)
      ((hux₁.mono hM).symm.trans hux) hZ he hxy hy)

/-- A phase preserves the requirements: the general form of
`Cslib.Multigraph.IsStaged.requirements_step`. -/
theorem requirements_step (h : Phase ends w S N B I c g c' g' σ m) :
    Requirements ends w S N (B ∪ I) c' (step ends w σ I m c') where
  group_subset := h.requirements.merged_subset
  external {e x} hd := by
    obtain ⟨hD, hs, -, -⟩ := mem_darts_step.1 hd
    obtain ⟨heS, -, y, hxy, -⟩ := h.requirements.external hD
    exact ⟨heS, hs, y, hxy, h.not_joins_of_mem_step hd hxy⟩
  unique := h.joins_merged_of_survives
  card_le := h.ncard_step_le
  mem_of_light := h.mem_step_of_light
  heavy_of_not_isPrimary hd hsec hl := hsec (h.isPrimary_of_mem_step hd hl)
  threshold_heavy := h.newThreshold_heavy
  threshold_le := h.newThreshold_le

end Phase

/-! ### A phase on Borůvka stages -/

section Staged

variable {B : ℕ → Set E} {a a' i m : ℕ} {σ : State V E W}

/-- Borůvka stages meet the assumptions of a phase. The old forest is the first `a`
stages, the new edges are the stages `a + 1` to `a'`, the size bound is `2 ^ i`, and the
length bounds are those of [ChongHanLam2001], Lemma 4.1. -/
theorem _root_.Cslib.Multigraph.IsStaged.phase (hB : IsStaged ends w S B a')
    (hw : Function.Injective w) (ha : a ≤ a')
    (hreq : Requirements ends w S (2 ^ i) (upTo B a) (2 ^ (i - a) - 1) σ)
    (hm : (2 ^ (i - a) - 1) ^ 2 ≤ m) :
    Phase ends w S (2 ^ i) (upTo B a) (between B a a') (2 ^ (i - a) - 1) (2 ^ a)
      (2 ^ (i - a') - 1) (2 ^ a') σ m where
  requirements := hreq
  injective := hw
  subset_msf := by
    rw [upTo_union_between B ha]
    exact hB.subset_msf
  exitBounded := by
    rw [upTo_union_between B ha]
    exact hB.exitBounded hw
  grown := (hB.mono ha).grown
  le_mul := two_pow_le_succ_mul_two_pow i a
  grown' := by
    rw [upTo_union_between B ha]
    exact hB.grown
  le_mul' := two_pow_le_succ_mul_two_pow i a'
  sq_le := hm

/-- **A phase preserves the requirements** ([ChongHanLam2001], §5). For distinct weights,
lists that satisfy the requirements for the first `a` stages, with size bound `2 ^ i` and
length bound `2 ^ (i - a) - 1`, satisfy them for the first `a'` stages with length bound
`2 ^ (i - a') - 1` after a phase that receives the stages `a + 1` to `a'`. Phase `j` of
thread `i` has `a = a_(j-1)` and `a' = a_j`, where `a_j = i - ⌊i / 2 ^ j⌋`. The phase is
`step`: it drops the merged lists with more than `m` entries, where the paper has
`m = (2 ^ (i - a) - 1) ^ 2`, and it removes entries in step 2(b) by the test
`Redundant`. -/
theorem _root_.Cslib.Multigraph.IsStaged.requirements_step (hB : IsStaged ends w S B a')
    (hw : Function.Injective w) (ha : a ≤ a')
    (hreq : Requirements ends w S (2 ^ i) (upTo B a) (2 ^ (i - a) - 1) σ)
    (hm : (2 ^ (i - a) - 1) ^ 2 ≤ m) :
    Requirements ends w S (2 ^ i) (upTo B a') (2 ^ (i - a') - 1)
      (step ends w σ (between B a a') m (2 ^ (i - a') - 1)) := by
  have h := (hB.phase hw ha hreq hm).requirements_step
  rwa [upTo_union_between B ha] at h

-- A first phase with the paper's length test: the lists of Phase 0 receive the first `a'`
-- stages.
private example (hB : IsStaged ends w S B a') (hw : Function.Injective w)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) (hpar : Set.InjOn ends S) :
    Requirements ends w S (2 ^ i) (upTo B a') (2 ^ (i - a') - 1)
      (step ends w (initial ends w S (2 ^ i - 1)) (between B 0 a') ((2 ^ i - 1) ^ 2)
        (2 ^ (i - a') - 1)) :=
  hB.requirements_step hw a'.zero_le
    (by
      rw [upTo_zero, Nat.sub_zero]
      exact requirements_initial hw hloop hpar (Nat.sub_add_cancel Nat.one_le_two_pow).ge)
    (by rw [Nat.sub_zero])

end Staged

end Cslib.Algorithms.ChongHanLam
