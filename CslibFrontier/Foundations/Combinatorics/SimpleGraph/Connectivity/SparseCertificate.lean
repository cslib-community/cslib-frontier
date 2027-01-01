/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2

/-!
# Edge-disjoint forest layers preserve small cuts

Let `F 0, F 1, …` be pairwise edge-disjoint simple graphs on a finite vertex type such that, for
`i < k`, every edge of `G` that lies in none of `F 0, …, F (i - 1)` joins two vertices that are
connected in `F i`. This holds when `F i` is a maximal spanning forest of `G` minus the edges of
the earlier layers. The union `H` of `F 0, …, F (k - 1)` then keeps `min k c` of the `c` edges of
`G` across every vertex set `S` (the cut-wise form of the sparse certificate of
[NagamochiIbaraki1992]).
In particular every cut of `G` with fewer than `k` edges keeps all of them, and `H` is
`k`-edge-connected whenever `G` is.

The scan-first-search construction of the layers, the bound on the number of edges of `H` and the
preservation of local vertex connectivity are not treated here.

## Main definitions

* `Cslib.Combinatorics.SparseCertificate.cross`: the ordered pairs `(u, v)` with `u ∈ S`, `v ∉ S`
  and `R u v`; for a symmetric `R` this lists each edge across `S` once.

## Main results

* `Cslib.Combinatorics.SparseCertificate.cross_of_reachable`: a pair across `S` that is connected in
  `F` gives an edge of `F` across `S`.
* `Cslib.Combinatorics.SparseCertificate.certificate`: `min k |δ_G(S)| ≤ |δ_H(S)|`.
* `Cslib.Combinatorics.SparseCertificate.certificate_eq`: if the layers are subgraphs of `G` and
  `|δ_H(S)| < k`, then `|δ_G(S)| = |δ_H(S)|`.
* `Cslib.Combinatorics.SparseCertificate.isEdgeConnected_of_certificate`: if `G` is
  `k`-edge-connected, so is the union of the first `k` layers.

## References

* [H. Nagamochi and T. Ibaraki, *Computing Edge-Connectivity in Multigraphs and Capacitated
  Graphs*][NagamochiIbaraki1992]
-/

public section

namespace Cslib.Combinatorics.SparseCertificate

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The ordered pairs `(u, v)` with `u ∈ S`, `v ∉ S` and `R u v`. For a symmetric `R` each edge
across `S` is listed once, with its endpoint in `S` first. -/
@[expose] noncomputable def cross (R : V → V → Prop) (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter (fun p => R p.1 p.2)

theorem mem_cross {R : V → V → Prop} {S : Finset V} {p : V × V} :
    p ∈ cross R S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ R p.1 p.2 := by
  simp [cross, and_assoc]

theorem cross_mono {R R' : V → V → Prop} (h : ∀ u v, R u v → R' u v) (S : Finset V) :
    cross R S ⊆ cross R' S := by
  intro p hp
  rw [mem_cross] at hp ⊢
  exact ⟨hp.1, hp.2.1, h _ _ hp.2.2⟩

/-- A pair across `S` that is connected in `F` gives an edge of `F` across `S`. -/
theorem cross_of_reachable {F : SimpleGraph V} {S : Finset V} {u v : V}
    (h : F.Reachable u v) (hu : u ∈ S) (hv : v ∉ S) : ∃ q, q ∈ cross F.Adj S := by
  obtain ⟨w⟩ := h
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart (S : Set V) (by simpa using hu)
    (by simpa using hv)
  exact ⟨(d.fst, d.snd), mem_cross.2 ⟨by simpa using h1, by simpa using h2, d.adj⟩⟩

/-- **Certificate.** If the `F i` are edge-disjoint and, for `i < k`, every edge of `G` outside
`F 0, …, F (i - 1)` joins two vertices connected in `F i`, then the union of `F 0, …, F (k - 1)` has
at least `min k c` edges across `S`, where `c` is the number of edges of `G` across `S`. -/
theorem certificate (G : SimpleGraph V) (F : ℕ → SimpleGraph V) (k : ℕ)
    (hdisj : ∀ i j, i ≠ j → ∀ u v, (F i).Adj u v → ¬ (F j).Adj u v)
    (hmax : ∀ i < k, ∀ u v, G.Adj u v → (∀ j < i, ¬ (F j).Adj u v) → (F i).Reachable u v)
    (S : Finset V) :
    min k (cross G.Adj S).card ≤ (cross (fun u v => ∃ i < k, (F i).Adj u v) S).card := by
  by_cases hall : ∀ i < k, ∃ p ∈ cross G.Adj S, ∀ j < i, ¬ (F j).Adj p.1 p.2
  · have hq : ∀ i, i < k → ∃ q, q ∈ cross (F i).Adj S := by
      intro i hi
      obtain ⟨p, hp, hnot⟩ := hall i hi
      rw [mem_cross] at hp
      exact cross_of_reachable (hmax i hi p.1 p.2 hp.2.2 hnot) hp.1 hp.2.1
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have : Nonempty (V × V) := ⟨(hq 0 hk0).choose⟩
    choose! q hq using hq
    have hinj : Set.InjOn q (Finset.range k) := by
      intro i hi j hj hij
      by_contra hne
      have hi' := mem_cross.1 (hq i (Finset.mem_range.1 hi))
      have hj' := mem_cross.1 (hq j (Finset.mem_range.1 hj))
      rw [hij] at hi'
      exact hdisj i j hne _ _ hi'.2.2 hj'.2.2
    have hsub : (Finset.range k).image q ⊆ cross (fun u v => ∃ i < k, (F i).Adj u v) S := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have h := mem_cross.1 (hq i (Finset.mem_range.1 hi))
      exact mem_cross.2 ⟨h.1, h.2.1, i, Finset.mem_range.1 hi, h.2.2⟩
    calc min k (cross G.Adj S).card ≤ k := min_le_left _ _
      _ = ((Finset.range k).image q).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  · push Not at hall
    obtain ⟨i, hi, hno⟩ := hall
    have hsub : cross G.Adj S ⊆ cross (fun u v => ∃ i < k, (F i).Adj u v) S := by
      intro p hp
      obtain ⟨j, hj, hadj⟩ := hno p hp
      have h := mem_cross.1 hp
      exact mem_cross.2 ⟨h.1, h.2.1, j, lt_trans hj hi, hadj⟩
    exact le_trans (min_le_right _ _) (Finset.card_le_card hsub)

/-- **Small cuts are exact.** If moreover every `F i` is a subgraph of `G` and the union of
`F 0, …, F (k - 1)` has fewer than `k` edges across `S`, then `G` has the same number of edges
across `S`. -/
theorem certificate_eq (G : SimpleGraph V) (F : ℕ → SimpleGraph V) (k : ℕ) (hle : ∀ i, F i ≤ G)
    (hdisj : ∀ i j, i ≠ j → ∀ u v, (F i).Adj u v → ¬ (F j).Adj u v)
    (hmax : ∀ i < k, ∀ u v, G.Adj u v → (∀ j < i, ¬ (F j).Adj u v) → (F i).Reachable u v)
    (S : Finset V) (hsmall : (cross (fun u v => ∃ i < k, (F i).Adj u v) S).card < k) :
    (cross G.Adj S).card = (cross (fun u v => ∃ i < k, (F i).Adj u v) S).card := by
  have h1 := certificate G F k hdisj hmax S
  have h2 : (cross (fun u v => ∃ i < k, (F i).Adj u v) S).card ≤ (cross G.Adj S).card :=
    Finset.card_le_card (cross_mono (fun u v ⟨i, _, h⟩ => hle i h) S)
  have h3 : (cross G.Adj S).card ≤ (cross (fun u v => ∃ i < k, (F i).Adj u v) S).card := by
    rcases le_total k (cross G.Adj S).card with hk | hk
    · rw [min_eq_left hk] at h1; omega
    · rwa [min_eq_right hk] at h1
  omega

omit [Fintype V] [DecidableEq V] in
/-- **Edge-connectivity is kept.** Let `H` be the union of the layers `F 0, …, F (k - 1)` of the
certificate. If `G` is `k`-edge-connected, so is `H`. -/
theorem isEdgeConnected_of_certificate [Finite V] {G H : SimpleGraph V} {k : ℕ}
    (F : ℕ → SimpleGraph V)
    (hH : ∀ u v, H.Adj u v ↔ ∃ i < k, (F i).Adj u v)
    (hdisj : ∀ i j, i ≠ j → ∀ u v, (F i).Adj u v → ¬ (F j).Adj u v)
    (hmax : ∀ i < k, ∀ u v, G.Adj u v → (∀ j < i, ¬ (F j).Adj u v) → (F i).Reachable u v)
    (hG : G.IsEdgeConnected k) : H.IsEdgeConnected k := by
  classical
  have := Fintype.ofFinite V
  intro u v C hC
  by_contra hnr
  have hnr' : ¬ (H.deleteEdges C).Reachable u v := hnr
  -- `S` is the vertex set reached from `u` in `H` after deleting `C`
  set S : Finset V := Finset.univ.filter (fun x => (H.deleteEdges C).Reachable u x) with hS
  have huS : u ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.Reachable.refl u
  have hvS : v ∉ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnr'
  have hcut : ∀ x ∈ S, ∀ y, H.Adj x y → y ∉ S → s(x, y) ∈ C := by
    intro x hx y hxy hy
    by_contra hxC
    apply hy
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans (SimpleGraph.Adj.reachable ((SimpleGraph.deleteEdges_adj).2 ⟨hxy, hxC⟩))
  -- the cut of `H` at `S` has fewer than `k` edges
  have hsub : (((cross H.Adj S).image fun p : V × V => (s(p.1, p.2) : Sym2 V) : Finset (Sym2 V)) :
      Set (Sym2 V)) ⊆ C := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    have h := mem_cross.1 hp
    exact hcut p.1 h.1 p.2 h.2.2 h.2.1
  have hinj : Set.InjOn (fun p : V × V => (s(p.1, p.2) : Sym2 V)) ↑(cross H.Adj S) := by
    intro p hp q hq hpq
    have hp' := mem_cross.1 (Finset.mem_coe.1 hp)
    have hq' := mem_cross.1 (Finset.mem_coe.1 hq)
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      apply hp'.2.1
      rw [h2]
      exact hq'.1
  have hcard : (cross H.Adj S).card < k := by
    have h1 := Finset.card_image_of_injOn hinj
    have h2 := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, h1] at h2
    exact_mod_cast lt_of_le_of_lt h2 hC
  -- hence the cut of `G` at `S` has fewer than `k` edges, and deleting it separates `u` from `v`
  have hHc : cross H.Adj S = cross (fun u v => ∃ i < k, (F i).Adj u v) S := by
    ext p
    simp only [mem_cross, hH]
  have hc := certificate G F k hdisj hmax S
  rw [← hHc] at hc
  have hGlt : (cross G.Adj S).card < k := by omega
  have hnrG : ¬ (G.deleteEdges (((cross G.Adj S).image
      fun p : V × V => (s(p.1, p.2) : Sym2 V) : Finset (Sym2 V)) :
      Set (Sym2 V))).Reachable u v := by
    apply SimpleGraph.not_reachable_deleteEdges_of_forall_adj (S := (S : Set V))
      (Finset.mem_coe.2 huS) (by simpa using hvS)
    intro x hx y hxy hy
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(x, y), mem_cross.2 ⟨Finset.mem_coe.1 hx, by simpa using hy, hxy⟩, rfl⟩)
  have hDlt : (((cross G.Adj S).image fun p : V × V => (s(p.1, p.2) : Sym2 V) : Finset (Sym2 V)) :
      Set (Sym2 V)).encard < k := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have := Finset.card_image_le (s := cross G.Adj S) (f := fun p : V × V => (s(p.1, p.2) : Sym2 V))
    exact_mod_cast lt_of_le_of_lt this hGlt
  exact hnrG (hG u v hDlt)

-- the hypotheses of `certificate` are satisfiable: one layer `⊤` on two vertices, `k = 1`
private example : ∃ F : ℕ → SimpleGraph (Fin 2),
    (∀ i j, i ≠ j → ∀ u v, (F i).Adj u v → ¬ (F j).Adj u v) ∧
    (∀ i < 1, ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → (∀ j < i, ¬ (F j).Adj u v) →
      (F i).Reachable u v) := by
  refine ⟨fun i => if i = 0 then ⊤ else ⊥, ?_, ?_⟩
  · intro i j hij u v hi hj
    by_cases h0 : i = 0
    · have hj0 : j ≠ 0 := fun h => hij (h0.trans h.symm)
      simp [hj0] at hj
    · simp [h0] at hi
  · intro i hi u v _ _
    obtain rfl : i = 0 := by omega
    simp

end Cslib.Combinatorics.SparseCertificate
