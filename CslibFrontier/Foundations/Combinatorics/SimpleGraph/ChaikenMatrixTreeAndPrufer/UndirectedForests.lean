/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.AllMinors
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Undirected Kirchhoff–Chaiken `W`-Rooted Spanning-Forest Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
all-`CommRing` undirected Kirchhoff–Chaiken weighted `W`-rooted spanning-forest minor identity,
derived from `chaiken_principal_minor_inForest` by bijectively orienting every acyclic component
toward its unique root in `W`.

For single-root `W = {r}` on general vertex types, see
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree`
(`SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`).

## Main definitions

* `IsSpanningRootedForest`: `Prop`-valued structure characterizing undirected spanning `W`-rooted
  forests of a simple graph `G`.

## Main results

* `kirchhoff_chaiken_undirected_rootedForest`: for symmetric edge weights `wt : Sym2 (Fin n) → R`
  on `G`, `det (L|_{Wᶜ × Wᶜ})` equals the edge-weight sum over all edge subsets `E ⊆ G.edgeFinset`
  forming a spanning `W`-rooted forest of `G`.

## Implementation notes

The proof specializes `chaiken_principal_minor_inForest` to the symmetric weighted adjacency matrix
of `G`, filters to parent functions `f` whose arcs lie in `G`, and establishes a bijection
`f ↦ forestEdgeFinset W f` onto edge sets `E ⊆ G.edgeFinset` whose graph `SimpleGraph.fromEdgeSet E`
satisfies `IsSpanningRootedForest G W`:

* Acyclicity of `forestGraph W f` follows by considering a cycle vertex maximizing
  `rootStepDist W f`, forcing both incident cycle edges to point to its unique parent `f u`.
* Injectivity uses uniqueness of simple paths in an acyclic graph to recover `f i` as the second
  vertex on the path from `i` to its unique root in `W`.
* Surjectivity orients every non-root `i ∉ W` toward the second vertex on the unique path from `i`
  to its root in `W`, whose path length strictly decreases along `f`.

## References

* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* S. Chaiken and D. J. Kleitman, *Matrix tree theorems*, J. Combin. Theory Ser. A 24 (1978).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

universe u

/-- An undirected spanning `W`-rooted forest of `G`: an acyclic subgraph `F ≤ G` in which every
vertex reaches a unique root in `W`. -/
structure IsSpanningRootedForest {V : Type*} (G : SimpleGraph V)
    (W : Finset V) (F : SimpleGraph V) : Prop where
  /-- `F` is a subgraph of `G`. -/
  le : F ≤ G
  /-- `F` contains no cycles. -/
  isAcyclic : F.IsAcyclic
  /-- Every vertex `v` reaches a unique root `r ∈ W` in `F`. -/
  existsUnique_root : ∀ v : V, ∃! r : V, r ∈ W ∧ F.Reachable v r

private theorem edgesOfForest_injOn {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) :
    Set.InjOn (fun i : Fin n => s(i, f i)) ((Wᶜ : Finset (Fin n)) : Set (Fin n)) := by
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_compl] at hi hj
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have h2cycle : ∀ t : ℕ, f^[t] i = i ∨ f^[t] i = j := by
      intro t
      induction t with
      | zero => exact Or.inl rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with hti | htj
        · rw [hti, h2]
          exact Or.inr rfl
        · rw [htj, ← h1]
          exact Or.inl rfl
    rcases h2cycle n with hni | hnj
    · exact absurd (hni ▸ hf.iterate_mem i) hi
    · exact absurd (hnj ▸ hf.iterate_mem i) hj

private theorem walk_snd_copy {V : Type*} {F : SimpleGraph V} {u v u' v' : V}
    (p : F.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).snd = p.snd := by
  subst hu hv
  rfl

private def forestEdgeFinset {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) :
    Finset (Sym2 (Fin n)) :=
  Wᶜ.image fun i => s(i, f i)

private def forestGraph {n : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (forestEdgeFinset W f : Set (Sym2 (Fin n)))

private theorem adj_forestGraph {n : ℕ} {W : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsRootedInForest W f) (u v : Fin n) :
    (forestGraph W f).Adj u v ↔ (u ∈ Wᶜ ∧ f u = v) ∨ (v ∈ Wᶜ ∧ f v = u) := by
  rw [forestGraph, SimpleGraph.fromEdgeSet_adj]
  simp only [Finset.mem_coe, forestEdgeFinset, Finset.mem_image, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩
    · exact Or.inl ⟨hi, rfl⟩
    · exact Or.inr ⟨hi, rfl⟩
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact ⟨⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩,
        (hf.ne_self_of_notMem u (Finset.mem_compl.mp hu)).symm⟩
    · exact ⟨⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩,
        hf.ne_self_of_notMem v (Finset.mem_compl.mp hv)⟩

private theorem isSpanningRootedForest_of_rootedInForest {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} {f : Fin n → Fin n} (hf : IsRootedInForest W f)
    (hadjG : ∀ i ∈ Wᶜ, G.Adj i (f i)) :
    IsSpanningRootedForest G W (forestGraph W f) := by
  set F := forestGraph W f
  -- Phase 1: Subgraph inclusion `F ≤ G`.
  have hF_le : F ≤ G := by
    intro u v huv
    rcases (adj_forestGraph hf u v).mp huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hadjG u hu
    · exact (hadjG v hv).symm
  -- Phase 2: Acyclicity via a cycle vertex maximizing `rootStepDist W f`.
  have hF_acyc : F.IsAcyclic := by
    by_contra hnot_acyc
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot_acyc
    obtain ⟨v₀, c₀, hc₀⟩ := hnot_acyc
    let Dset : Set ℕ := {k : ℕ | ∃ (u : Fin n) (c : F.Walk u u),
      c.IsCycle ∧ rootStepDist W f u = k}
    have hD_fin : Dset.Finite := by
      refine Set.Finite.subset (Set.finite_le_nat n) ?_
      rintro k ⟨u, _, _, rfl⟩
      exact le_trans (Finset.card_filter_le (Finset.range n) (fun s => f^[s] u ∉ W))
        (by rw [Finset.card_range])
    obtain ⟨kmax, ⟨u, c', hc', hkmax⟩, hmax_prop⟩ :=
      hD_fin.exists_maximal ⟨rootStepDist W f v₀, ⟨v₀, c₀, hc₀, rfl⟩⟩
    have hsnd_mem : ∀ {a b : Fin n} (p : F.Walk a b), ¬ p.Nil → p.snd ∈ p.support := by
      intro a b p hp
      cases p with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
      | cons _ q =>
        rw [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ q.start_mem_support
    have h_adj_forced : ∀ x : Fin n, F.Adj u x → x ∈ c'.support → x = f u := by
      intro x hux hx_supp
      have hc_x : (c'.rotate x hx_supp).IsCycle := hc'.rotate hx_supp
      have hdx : rootStepDist W f x ≤ kmax := by
        by_contra hgt
        exact hgt (hmax_prop ⟨x, c'.rotate x hx_supp, hc_x, rfl⟩ (le_of_lt (not_le.mp hgt)))
      rw [← hkmax] at hdx
      rcases (adj_forestGraph hf u x).mp hux with ⟨_, hfu⟩ | ⟨hxWc, hfx⟩
      · exact hfu.symm
      · have hstep := rootStepDist_step hf (Finset.mem_compl.mp hxWc)
        rw [hfx] at hstep
        omega
    have hpen_mem : c'.penultimate ∈ c'.support := by
      have hrev_not_nil : ¬ c'.reverse.Nil := hc'.reverse.not_nil
      have hmem_rev := hsnd_mem c'.reverse hrev_not_nil
      rw [SimpleGraph.Walk.snd_reverse, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hmem_rev
      exact hmem_rev
    have hsnd_eq : c'.snd = f u :=
      h_adj_forced c'.snd (c'.adj_snd hc'.not_nil) (hsnd_mem c' hc'.not_nil)
    have hpen_eq : c'.penultimate = f u :=
      h_adj_forced c'.penultimate (c'.adj_penultimate hc'.not_nil).symm hpen_mem
    exact hc'.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)
  -- Phase 3: Every vertex reaches its unique root `f^[n] v ∈ W`.
  have hreach_inv : ∀ {u v : Fin n}, F.Reachable u v → f^[n] u = f^[n] v := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      rw [← ih]
      rcases (adj_forestGraph hf a b).mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hf.iterate_step a).symm
      · exact hf.iterate_step b
  have hreach_iter : ∀ (s : ℕ) (v : Fin n), F.Reachable v (f^[s] v) := by
    intro s
    induction s with
    | zero => exact fun v => SimpleGraph.Reachable.refl v
    | succ s ih =>
      intro v
      rw [Function.iterate_succ_apply']
      by_cases hfs : f^[s] v ∈ W
      · rw [hf.fixed_on_roots _ hfs]
        exact ih v
      · have hadj_step : F.Adj (f^[s] v) (f (f^[s] v)) :=
          (adj_forestGraph hf _ _).mpr (Or.inl ⟨Finset.mem_compl.mpr hfs, rfl⟩)
        exact (ih v).trans hadj_step.reachable
  refine ⟨hF_le, hF_acyc, fun v => ⟨f^[n] v, ⟨hf.iterate_mem v, hreach_iter n v⟩, ?_⟩⟩
  rintro r ⟨hrW, hvr⟩
  rw [hreach_inv hvr, Function.iterate_fixed (hf.fixed_on_roots _ hrW) n]

private theorem exists_path_to_root_of_rootedInForest {n : ℕ} {W : Finset (Fin n)}
    {f : Fin n → Fin n} (hf : IsRootedInForest W f) (i : Fin n) :
    ∃ p : (forestGraph W f).Walk i (f^[n] i), p.IsPath ∧ (i ∈ Wᶜ → p.snd = f i) := by
  set F := forestGraph W f
  suffices ∀ (k : ℕ) (j : Fin n), rootStepDist W f j = k →
      ∃ p : F.Walk j (f^[n] j), p.IsPath ∧
        (∀ x ∈ p.support, rootStepDist W f x ≤ k) ∧ (j ∈ Wᶜ → p.snd = f j) by
    obtain ⟨p, hp, _, hsnd⟩ := this (rootStepDist W f i) i rfl
    exact ⟨p, hp, hsnd⟩
  intro k
  induction k with
  | zero =>
    intro j hdj
    have hjW : j ∈ W := by
      by_contra hj_not
      have hstep := rootStepDist_step hf hj_not
      omega
    have hroot_eq : f^[n] j = j := Function.iterate_fixed (hf.fixed_on_roots _ hjW) n
    refine ⟨SimpleGraph.Walk.nil.copy rfl hroot_eq.symm, ?_, ?_,
      fun hc => absurd hjW (Finset.mem_compl.mp hc)⟩
    · rw [SimpleGraph.Walk.isPath_copy]
      exact SimpleGraph.Walk.IsPath.nil
    · intro x hx
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rw [hx, hdj]
  | succ k ih =>
    intro j hdj
    have hj_not : j ∉ W := by
      intro hjW
      have h0 := rootStepDist_zero_of_mem hf hjW
      omega
    have hjWc : j ∈ Wᶜ := Finset.mem_compl.mpr hj_not
    have hdfj : rootStepDist W f (f j) = k := by
      have := rootStepDist_step hf hj_not
      omega
    obtain ⟨q, hq_path, hq_le, _⟩ := ih (f j) hdfj
    have hadj_step : F.Adj j (f j) :=
      (adj_forestGraph hf j (f j)).mpr (Or.inl ⟨hjWc, rfl⟩)
    have hj_not_supp : j ∉ q.support := by
      intro hmem
      have hle := hq_le j hmem
      omega
    let p : F.Walk j (f^[n] j) := (SimpleGraph.Walk.cons hadj_step q).copy rfl (hf.iterate_step j)
    refine ⟨p, ?_, ?_, fun _ => ?_⟩
    · dsimp only [p]
      rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hq_path, hj_not_supp⟩
    · intro x hx
      dsimp only [p] at hx
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq
      · omega
      · exact Nat.le_succ_of_le (hq_le x hxq)
    · dsimp only [p]
      rw [walk_snd_copy, SimpleGraph.Walk.snd_cons]

/-- **Undirected Kirchhoff–Chaiken weighted `W`-rooted spanning-forest theorem:** for symmetric
edge weights `wt : Sym2 (Fin n) → R` on `G`, orienting every tree component toward its unique root
in `W` identifies `det (L|_{Wᶜ × Wᶜ})` (for the Laplacian of the weighted adjacency matrix) with
the edge-weight sum over all edge subsets `E ⊆ G.edgeFinset` forming a spanning `W`-rooted forest
of `G` (recovering Kirchhoff's weighted spanning-tree sum at `W = {r}`). -/
theorem kirchhoff_chaiken_undirected_rootedForest {R : Type u} [CommRing R] {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → R)
    (W : Finset (Fin n))
    [DecidablePred fun E : Finset (Sym2 (Fin n)) =>
      IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))] :
    (finsetComplMinor
      (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0).laplacian W W rfl).det =
      ∑ E ∈ G.edgeFinset.powerset.filter (fun E : Finset (Sym2 (Fin n)) =>
          IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))),
        ∏ e ∈ E, wt e := by
  rw [chaiken_principal_minor_inForest]
  -- Phase 1: Drop parent functions that use non-edges of `G`.
  have hfilter_adj :
      (∑ f ∈ Finset.univ.filter (IsRootedInForest W),
        forestArcWeight (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0) W f) =
      ∑ f ∈ Finset.univ.filter (fun f => IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)),
        ∏ i ∈ Wᶜ, wt s(i, f i) := by
    have hrewrite : ∀ f ∈ Finset.univ.filter (IsRootedInForest W),
        forestArcWeight (Matrix.of fun i j => if G.Adj i j then wt s(i, j) else 0) W f =
          if ∀ i ∈ Wᶜ, G.Adj i (f i) then ∏ i ∈ Wᶜ, wt s(i, f i) else 0 := by
      intro f _
      dsimp only [forestArcWeight, Matrix.of_apply]
      by_cases hadj : ∀ i ∈ Wᶜ, G.Adj i (f i)
      · rw [ite_eq_left hadj]
        exact Finset.prod_congr rfl fun i hi => ite_eq_left (hadj i hi)
      · rw [ite_eq_right hadj]
        push Not at hadj
        obtain ⟨i₀, hi₀, hnot⟩ := hadj
        exact Finset.prod_eq_zero hi₀ (ite_eq_right hnot)
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter, Finset.filter_filter]
  rw [hfilter_adj]
  -- Phase 2: Biject `G`-supported in-forests with undirected `W`-rooted forest edge sets.
  refine Finset.sum_nbij (forestEdgeFinset W) ?_ ?_ ?_ ?_
  · intro f hf_mem
    rw [Finset.mem_filter] at hf_mem
    obtain ⟨_, hf, hadjG⟩ := hf_mem
    have hE_sub : forestEdgeFinset W f ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr (hadjG i hi)
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hE_sub, isSpanningRootedForest_of_rootedInForest hf hadjG⟩
  · -- Injectivity: recover `f i` from the unique path in `forestGraph W f` to `W`.
    intro f₁ hf₁_mem f₂ hf₂_mem heq_edges
    rw [Finset.mem_coe, Finset.mem_filter] at hf₁_mem hf₂_mem
    obtain ⟨_, hf₁, hadj₁⟩ := hf₁_mem
    obtain ⟨_, hf₂, _⟩ := hf₂_mem
    set F := forestGraph W f₁
    have hF_forest : IsSpanningRootedForest G W F :=
      isSpanningRootedForest_of_rootedInForest hf₁ hadj₁
    funext i
    by_cases hi : i ∈ W
    · rw [hf₁.fixed_on_roots i hi, hf₂.fixed_on_roots i hi]
    · have hiWc : i ∈ Wᶜ := Finset.mem_compl.mpr hi
      obtain ⟨p₁, hp₁, hsnd₁⟩ := exists_path_to_root_of_rootedInForest hf₁ i
      have hF_eq : forestGraph W f₂ = F := by
        dsimp only [F, forestGraph]
        rw [heq_edges]
      obtain ⟨p₂, hp₂, hsnd₂⟩ : ∃ p₂ : F.Walk i (f₂^[n] i), p₂.IsPath ∧ (i ∈ Wᶜ → p₂.snd = f₂ i) :=
        hF_eq ▸ exists_path_to_root_of_rootedInForest hf₂ i
      have hroot_eq : f₁^[n] i = f₂^[n] i :=
        (hF_forest.existsUnique_root i).unique ⟨hf₁.iterate_mem i, p₁.reachable⟩
          ⟨hf₂.iterate_mem i, p₂.reachable⟩
      have hp_eq : p₁ = p₂.copy rfl hroot_eq.symm :=
        Subtype.mk.inj (hF_forest.isAcyclic.subsingleton_path i (f₁^[n] i) |>.elim
          ⟨p₁, hp₁⟩ ⟨p₂.copy rfl hroot_eq.symm, (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp₂⟩)
      rw [← hsnd₁ hiWc, ← hsnd₂ hiWc, hp_eq, walk_snd_copy]
  · -- Surjectivity: orient every non-root along its unique path to `W`.
    intro E hE_mem
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hE_mem
    obtain ⟨hE_sub, hF_forest⟩ := hE_mem
    set F := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
    choose root hroot_spec hroot_uniq using hF_forest.existsUnique_root
    have hex_path : ∀ v : Fin n, ∃ p : F.Walk v (root v), p.IsPath :=
      fun v => (hroot_spec v).right.exists_isPath
    choose path hpath using hex_path
    let f (v : Fin n) : Fin n := if v ∈ W then v else (path v).snd
    have hroot_of_W : ∀ r ∈ W, root r = r :=
      fun r hr => (hroot_uniq r r ⟨hr, SimpleGraph.Reachable.refl r⟩).symm
    have hadj_step : ∀ i : Fin n, i ∉ W → F.Adj i (f i) := by
      intro i hi
      dsimp only [f]
      rw [ite_eq_right hi]
      have hne : i ≠ root i := fun heq => hi (heq ▸ (hroot_spec i).left)
      exact (path i).adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
    have hlen_step : ∀ i : Fin n, i ∉ W → (path (f i)).length + 1 = (path i).length := by
      intro i hi
      have hne : i ≠ root i := fun heq => hi (heq ▸ (hroot_spec i).left)
      have hnot_nil : ¬ (path i).Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hroot_fi : root (f i) = root i :=
        (hroot_uniq (f i) (root i)
          ⟨(hroot_spec i).left, (hadj_step i hi).symm.reachable.trans (hroot_spec i).right⟩).symm
      have hfi_eq : f i = (path i).snd := by
        dsimp only [f]
        rw [ite_eq_right hi]
      let q : F.Walk (f i) (root (f i)) := (path i).tail.copy hfi_eq.symm hroot_fi.symm
      have hq_path : q.IsPath := by
        dsimp only [q]
        rw [SimpleGraph.Walk.isPath_copy]
        exact (hpath i).tail
      have hq_eq : path (f i) = q :=
        Subtype.mk.inj (hF_forest.isAcyclic.subsingleton_path (f i) (root (f i)) |>.elim
          ⟨path (f i), hpath (f i)⟩ ⟨q, hq_path⟩)
      rw [hq_eq]
      dsimp only [q]
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_tail_add_one hnot_nil]
    have hpath_W_zero : ∀ r ∈ W, (path r).length = 0 := by
      intro r hr
      let hnil : F.Walk r (root r) := SimpleGraph.Walk.nil.copy rfl (hroot_of_W r hr).symm
      have hnil_path : hnil.IsPath :=
        (SimpleGraph.Walk.isPath_copy _ _ _).mpr SimpleGraph.Walk.IsPath.nil
      have heq : path r = hnil :=
        Subtype.mk.inj (hF_forest.isAcyclic.subsingleton_path r (root r) |>.elim
          ⟨path r, hpath r⟩ ⟨hnil, hnil_path⟩)
      rw [heq]
      simp [hnil]
    have hlen_lt_n : ∀ v : Fin n, (path v).length < n := by
      intro v
      have hle := (hpath v).support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
      omega
    have hreach_W : ∀ v : Fin n, f^[n] v ∈ W := by
      suffices ∀ (k : ℕ) (v : Fin n), (path v).length ≤ k → f^[k] v ∈ W by
        exact fun v => this n v (Nat.le_of_lt (hlen_lt_n v))
      intro k
      induction k with
      | zero =>
        intro v hv
        rw [Function.iterate_zero_apply]
        by_contra hv_not
        have := hlen_step v hv_not
        omega
      | succ k ih =>
        intro v hv
        rw [Function.iterate_succ_apply]
        by_cases hvW : v ∈ W
        · have hfv : f v = v := ite_eq_left hvW
          have hle0 : (path v).length ≤ k := by
            rw [hpath_W_zero v hvW]
            exact Nat.zero_le k
          rw [hfv]
          exact ih v hle0
        · have hstep := hlen_step v hvW
          exact ih (f v) (by omega)
    have hf_valid : IsRootedInForest W f :=
      ⟨fun r hr => ite_eq_left hr, fun i hi => (hadj_step i hi).ne.symm, hreach_W⟩
    have hf_adjG : ∀ i ∈ Wᶜ, G.Adj i (f i) :=
      fun i hi => hF_forest.le (hadj_step i (Finset.mem_compl.mp hi))
    have hedges_eq : forestEdgeFinset W f = E := by
      apply Finset.Subset.antisymm
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        have hadjF := hadj_step i (Finset.mem_compl.mp hi)
        rw [SimpleGraph.fromEdgeSet_adj] at hadjF
        exact Finset.mem_coe.mp hadjF.left
      · intro e he
        have heG : e ∈ G.edgeFinset := hE_sub he
        induction e using Sym2.ind with
        | _ u v =>
          have huvG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
          have huvF : F.Adj u v := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr he, huvG.ne⟩
          have hru_eq_rv : root u = root v :=
            (hroot_uniq u (root v)
              ⟨(hroot_spec v).left, huvF.reachable.trans (hroot_spec v).right⟩).symm
          have h_orient : ∀ {x y : Fin n}, F.Adj x y → y ∈ (path x).support →
              s(x, y) ∈ forestEdgeFinset W f := by
            intro x y hxy hy_supp
            have hy_eq_snd : y = (path x).snd :=
              hF_forest.isAcyclic.eq_snd_of_adj_start (hpath x) hxy hy_supp
            have hx_not_W : x ∉ W := by
              intro hxW
              have hnil := SimpleGraph.Walk.length_eq_zero_iff.mp (hpath_W_zero x hxW)
              rw [SimpleGraph.Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hy_supp
              exact hxy.ne hy_supp.symm
            have hfx : f x = y := by
              dsimp only [f]
              rw [ite_eq_right hx_not_W, hy_eq_snd]
            rw [← hfx]
            exact Finset.mem_image.mpr ⟨x, Finset.mem_compl.mpr hx_not_W, rfl⟩
          by_cases hv_supp : v ∈ (path u).support
          · exact h_orient huvF hv_supp
          · have hu_supp : u ∈ (path v).support := by
              by_contra hu_not_supp
              let q : F.Walk u (root u) :=
                (SimpleGraph.Walk.cons huvF (path v)).copy rfl hru_eq_rv.symm
              have hq_path : q.IsPath := by
                dsimp only [q]
                rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.cons_isPath_iff]
                exact ⟨hpath v, hu_not_supp⟩
              have hpu_eq : path u = q :=
                Subtype.mk.inj (hF_forest.isAcyclic.subsingleton_path u (root u) |>.elim
                  ⟨path u, hpath u⟩ ⟨q, hq_path⟩)
              apply hv_supp
              rw [hpu_eq]
              dsimp only [q]
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem u (path v).start_mem_support
            rw [Sym2.eq_swap]
            exact h_orient huvF.symm hu_supp
    refine ⟨f, ?_, hedges_eq⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hf_valid, hf_adjG⟩
  · -- Weight preservation via injectivity of `i ↦ s(i, f i)` on `Wᶜ`.
    intro f hf_mem
    rw [Finset.mem_filter] at hf_mem
    exact (Finset.prod_image (edgesOfForest_injOn hf_mem.right.left)).symm

end Cslib.Combinatorics.ChaikenAndPrufer
