/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.Blocking
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Parity

/-!
# Black pebbling of pyramids

The pyramid `Π_h` of height `h` has levels `0, …, h`, with `h + 1 - k` vertices on level `k`.
The vertex at level `k + 1` and position `j` has the two predecessors at level `k` and positions
`j` and `j + 1`. Level `0` holds the sources and level `h` the single sink.

Cook proved that pebbling the sink of `Π_h` requires `h + 2` pebbles; we follow the formulation of
[Nordstrom2015Survey], Theorem 4.8, in the game without sliding. We
derive this from the path-blocking engine in `CslibFrontier.Computability.Pebbling.Blocking`:
blocking the column path into one predecessor and the diagonal path into the other gives the
extra pebble at each level. The matching upper bound pebbles the two predecessors of a vertex one
after the other.

## Main definitions

* `Cslib.Pebbling.PyramidVertex h`, `Cslib.Pebbling.pyramid h`: the pyramid graph.
* `Cslib.Pebbling.PyramidVertex.top h`: its sink.
* `Cslib.Pebbling.PyramidVertex.below v`: the sub-pyramid with sink `v`.
* `Cslib.Pebbling.PyramidVertex.count`, `index`, `equivFin`, `instFintype`, `instDecidableRelAdj`,
  `vertices`, `preds`: canonical vertex enumeration, finite indexing, and predecessor lists.

## Main results

* `Cslib.Pebbling.blackPebblable_pyramid`: a vertex at level `k` is pebblable with `k + 2`
  pebbles.
* `Cslib.Pebbling.forcesPebbles_pyramid`: a vertex at level `k ≥ 1` forces `k + 2` pebbles on its
  sub-pyramid.
* `Cslib.Pebbling.blackPebblingPrice_pyramid_top`: **Cook's theorem**, the pyramid of height
  `h ≥ 1` has black pebbling price `h + 2`.
* `Cslib.Pebbling.PyramidVertex.card`, `length_vertices`, `mem_preds_iff_adj`: exact cardinality
  `(h + 1) * (h + 2) / 2` and adjacency specification of `vertices` and `preds`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 4.5 and
  Theorem 4.8.
* [J. E. Savage, *Models of Computation*][Savage1998], Section 10.2 (with sliding, so its bound
  is one lower).
-/

public section

namespace Cslib.Pebbling

/-! ## Pyramids -/

/-- A vertex of the pyramid of height `h`: level `level ≤ h` (sources at level `0`, the sink at
level `h`) and position `pos` with `level + pos ≤ h`. -/
@[ext]
structure PyramidVertex (h : ℕ) where
  /-- The level, from `0` at the sources to `h` at the sink. -/
  level : ℕ
  /-- The position within the level. -/
  pos : ℕ
  /-- Level `k` has positions `0, …, h - k`. -/
  le : level + pos ≤ h
  deriving DecidableEq

/-- The pyramid graph `Π_h`. -/
def pyramid (h : ℕ) : Digraph (PyramidVertex h) where
  Adj u v := v.level = u.level + 1 ∧ (u.pos = v.pos ∨ u.pos = v.pos + 1)

/-- The sink of `Π_h`. -/
@[expose] def PyramidVertex.top (h : ℕ) : PyramidVertex h := ⟨h, 0, by omega⟩

@[simp] theorem pyramid_adj {h : ℕ} {u v : PyramidVertex h} :
    (pyramid h).Adj u v ↔ v.level = u.level + 1 ∧ (u.pos = v.pos ∨ u.pos = v.pos + 1) :=
  Iff.rfl

theorem blackPebblable_pyramid {h : ℕ} (v : PyramidVertex h) :
    BlackPebblable (pyramid h) (v.level + 2) v := by
  obtain ⟨k, j, hkj⟩ := v
  induction k generalizing j with
  | zero =>
    exact BlackPebblable.of_forall_adj (s := 1) ∅ (fun _ hu => by simp [pyramid_adj] at hu)
      (by simp) (by simp) (by simp)
  | succ k ih =>
    let y : PyramidVertex h := ⟨k, j, by omega⟩
    let z : PyramidVertex h := ⟨k, j + 1, by omega⟩
    have hyz := Finset.card_le_two (a := y) (b := z)
    change BlackPebblable _ (k + 1 + 2) _
    refine BlackPebblable.of_forall_adj (s := k + 2) {y, z} (fun u hu => ?_)
      ((Finset.forall_mem_insert _ _ _).2
        ⟨ih j _, fun _ hu => Finset.mem_singleton.1 hu ▸ ih (j + 1) _⟩)
      (by omega) (by omega)
    simp only [pyramid_adj, Finset.mem_insert, Finset.mem_singleton, PyramidVertex.ext_iff, y, z]
      at hu ⊢
    omega

/-- The vertices of the sub-pyramid with sink `v`. -/
def PyramidVertex.below {h : ℕ} (v : PyramidVertex h) : Set (PyramidVertex h) :=
  {u | u.level ≤ v.level ∧ v.pos ≤ u.pos ∧ u.level + u.pos ≤ v.level + v.pos}

@[simp] theorem PyramidVertex.mem_below {h : ℕ} {u v : PyramidVertex h} :
    u ∈ v.below ↔ u.level ≤ v.level ∧ v.pos ≤ u.pos ∧ u.level + u.pos ≤ v.level + v.pos :=
  Iff.rfl

@[simp] theorem PyramidVertex.top_level (h : ℕ) : (PyramidVertex.top h).level = h := rfl

@[simp] theorem PyramidVertex.top_pos (h : ℕ) : (PyramidVertex.top h).pos = 0 := rfl

/-- The straight path into `v` from the source below it is open when `P` has no pebble on it. -/
private theorem pyramid_unblocked_column {h : ℕ} {P : Finset (PyramidVertex h)}
    (v : PyramidVertex h) (hP : ∀ w ∈ P, w.pos = v.pos → v.level < w.level) :
    Unblocked (pyramid h) P v := by
  obtain ⟨k, j, hkj⟩ := v
  induction k with
  | zero =>
    exact .source (by simp [pyramid_adj]) fun hv => lt_irrefl _ (hP _ hv rfl)
  | succ k ih =>
    exact .step (u := ⟨k, j, by omega⟩)
      (ih (by omega) fun w hw hwj => Nat.lt_of_succ_lt (hP w hw hwj))
      (pyramid_adj.2 ⟨rfl, .inl rfl⟩) fun hv => lt_irrefl _ (hP _ hv rfl)

/-- The diagonal path into `v` is open when `P` has no pebble on it. -/
private theorem pyramid_unblocked_diagonal {h : ℕ} {P : Finset (PyramidVertex h)}
    (v : PyramidVertex h) (hP : ∀ w ∈ P, w.level + w.pos = v.level + v.pos → v.level < w.level) :
    Unblocked (pyramid h) P v := by
  obtain ⟨k, j, hkj⟩ := v
  induction k generalizing j with
  | zero =>
    exact .source (by simp [pyramid_adj]) fun hv => lt_irrefl _ (hP _ hv rfl)
  | succ k ih =>
    exact .step (u := ⟨k, j + 1, by omega⟩)
      (ih (j + 1) (by omega) fun w hw hwj =>
        Nat.lt_of_succ_lt (hP w hw (by dsimp only at hwj ⊢; omega)))
      (pyramid_adj.2 ⟨rfl, .inr rfl⟩) fun hv => lt_irrefl _ (hP _ hv rfl)

private theorem forcesPebbles_pyramid_aux {h : ℕ} (k j : ℕ) (hkj : k + 1 + j ≤ h) :
    ForcesPebbles (pyramid h) (PyramidVertex.below ⟨k + 1, j, hkj⟩) ⟨k + 1, j, hkj⟩ (k + 3) := by
  induction k generalizing j with
  | zero =>
    refine forcesPebbles_three (y := ⟨0, j, by omega⟩) (z := ⟨0, j + 1, by omega⟩)
      (pyramid_adj.2 ⟨rfl, .inl rfl⟩) (pyramid_adj.2 ⟨rfl, .inr rfl⟩)
      (fun h => absurd (congrArg PyramidVertex.pos h) (by dsimp only; omega)) ?_ ?_ ?_ <;>
    simp only [PyramidVertex.mem_below] <;> omega
  | succ k ih =>
    let y : PyramidVertex h := ⟨k + 1, j, by omega⟩
    let z : PyramidVertex h := ⟨k + 1, j + 1, by omega⟩
    rw [show k + 1 + 3 = k + 3 + 1 by omega]
    refine ForcesPebbles.step (y := y) (z := z) (Ry := y.below) (Rz := z.below)
      (pyramid_adj.2 ⟨rfl, .inl rfl⟩) (pyramid_adj.2 ⟨rfl, .inr rfl⟩)
      (fun u hu => by simp only [pyramid_adj, PyramidVertex.ext_iff, y, z] at hu ⊢; omega)
      (fun w hw => by simp only [PyramidVertex.mem_below, y] at hw ⊢; omega)
      (fun w hw => by simp only [PyramidVertex.mem_below, z] at hw ⊢; omega)
      (fun P hP => by_contra fun hcon => hP <| pyramid_unblocked_column y fun w hw hwj =>
        by_contra fun hlt => hcon ⟨w, hw, ?_, ?_⟩)
      (fun P hP => by_contra fun hcon => hP <| pyramid_unblocked_diagonal z fun w hw hwj =>
        by_contra fun hlt => hcon ⟨w, hw, ?_, ?_⟩)
      (ih j _) (ih (j + 1) _) <;>
      simp only [PyramidVertex.mem_below, y, z] at hwj hlt ⊢ <;> omega

/-- Cook's path-blocking argument: every vertex `v` of `Π_h` above the sources forces
`v.level + 2` pebbles on the sub-pyramid below it. -/
theorem forcesPebbles_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    ForcesPebbles (pyramid h) v.below v (v.level + 2) := by
  obtain ⟨_ | k, j, hkj⟩ := v
  · exact absurd rfl hv
  · exact forcesPebbles_pyramid_aux k j hkj

theorem unblocked_pyramid_empty {h : ℕ} (v : PyramidVertex h) : Unblocked (pyramid h) ∅ v :=
  pyramid_unblocked_column v fun w hw => absurd hw (Finset.notMem_empty w)

/-- Every successful budget for a vertex of `Π_h` at level `k ≥ 1` is at least `k + 2`. -/
theorem PyramidVertex.le_of_blackPebblable {h s : ℕ} {v : PyramidVertex h} (hv : v.level ≠ 0)
    (hs : BlackPebblable (pyramid h) s v) : v.level + 2 ≤ s :=
  (forcesPebbles_pyramid v hv).le_of_blackPebblable (unblocked_pyramid_empty v) hs

/-- The black pebbling price of a vertex of `Π_h` at level `k ≥ 1` is `k + 2`. -/
theorem blackPebblingPrice_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    blackPebblingPrice (pyramid h) v = v.level + 2 :=
  blackPebblingPrice_eq (blackPebblable_pyramid v) fun _ => PyramidVertex.le_of_blackPebblable hv

/-- **Cook's theorem.** The pyramid of height `h ≥ 1` has black pebbling price `h + 2`. -/
theorem blackPebblingPrice_pyramid_top {h : ℕ} (hh : h ≠ 0) :
    blackPebblingPrice (pyramid h) (PyramidVertex.top h) = h + 2 :=
  blackPebblingPrice_pyramid _ hh

/-! ## Enumeration, finiteness, and predecessor lists -/

private theorem tri_succ (r : ℕ) : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
  obtain ⟨q, hq⟩ := Nat.two_dvd_mul_add_one r
  have hq' : (r + 1) * (r + 2) = 2 * (q + (r + 1)) := by
    rw [Nat.mul_add, Nat.mul_comm (r + 1) r, hq]
    omega
  rw [hq, hq']
  omega

private theorem tri_add_lt_of_lt {r s : ℕ} (hrs : r < s) :
    r * (r + 1) / 2 + r < s * (s + 1) / 2 := by
  have h1 : r * (r + 1) / 2 + (r + 1) = (r + 1) * (r + 2) / 2 := (tri_succ r).symm
  have h2 : (r + 1) * (r + 2) / 2 ≤ s * (s + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hrs (by omega))
  omega

/-- Number of vertices `(h + 1) * (h + 2) / 2` in the pyramid `Π_h` of height `h`. -/
@[expose] def PyramidVertex.count (h : ℕ) : ℕ := (h + 1) * (h + 2) / 2

/-- `2 * PyramidVertex.count h = (h + 1) * (h + 2)`. -/
theorem PyramidVertex.two_mul_count (h : ℕ) :
    2 * PyramidVertex.count h = (h + 1) * (h + 2) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (h + 1))

/-- Every pyramid of height at least `1` has at least `3` vertices. -/
theorem PyramidVertex.three_le_count {h : ℕ} (hh : 1 ≤ h) : 3 ≤ PyramidVertex.count h := by
  have hmul : 6 ≤ (h + 1) * (h + 2) :=
    Nat.mul_le_mul (show 2 ≤ h + 1 by omega) (show 3 ≤ h + 2 by omega)
  dsimp only [PyramidVertex.count]
  omega

/-- Closed-form top-down triangular index `(h - v.level) * (h - v.level + 1) / 2 + v.pos` of a
pyramid vertex `v`. -/
@[expose] def PyramidVertex.index {h : ℕ} (v : PyramidVertex h) : ℕ :=
  (h - v.level) * (h - v.level + 1) / 2 + v.pos

/-- Every pyramid vertex index lies strictly below `PyramidVertex.count h`. -/
theorem PyramidVertex.index_lt {h : ℕ} (v : PyramidVertex h) :
    v.index < PyramidVertex.count h := by
  have hv := v.le
  have h1 : (h - v.level) * (h - v.level + 1) / 2 + v.pos ≤
      (h - v.level) * (h - v.level + 1) / 2 + (h - v.level) := by omega
  exact lt_of_le_of_lt h1 (tri_add_lt_of_lt (by omega))

/-- `PyramidVertex.index` is injective on `PyramidVertex h`. -/
private theorem PyramidVertex.index_injective (h : ℕ) :
    Function.Injective (PyramidVertex.index (h := h)) := by
  intro u v huv
  have hu := u.le
  have hv := v.le
  have hru_eq : h - u.level = h - v.level := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := tri_add_lt_of_lt hlt
      simp only [PyramidVertex.index] at huv
      omega
    · have := tri_add_lt_of_lt hgt
      simp only [PyramidVertex.index] at huv
      omega
  have hpos : u.pos = v.pos := by
    simp only [PyramidVertex.index, hru_eq] at huv
    omega
  exact PyramidVertex.ext (by omega) hpos

/-- Recursive decoder from a triangular index `n < (r + 1) * (r + 2) / 2` back to `PyramidVertex h`,
used as the computable inverse of `PyramidVertex.equivFin`. -/
private def PyramidVertex.ofNatAux (h : ℕ) : ℕ → ℕ → PyramidVertex h
  | 0, _ => ⟨h, 0, by omega⟩
  | r + 1, n =>
    if _ : (r + 1) * (r + 2) / 2 ≤ n then
      if hlt : n - (r + 1) * (r + 2) / 2 ≤ r + 1 then
        if hrh : r + 1 ≤ h then
          ⟨h - (r + 1), n - (r + 1) * (r + 2) / 2, by omega⟩
        else ⟨h, 0, by omega⟩
      else ⟨h, 0, by omega⟩
    else
      PyramidVertex.ofNatAux h r n

/-- `PyramidVertex.ofNatAux h r` right-inverts `PyramidVertex.index` on
`[0, (r + 1) * (r + 2) / 2)`. -/
private theorem PyramidVertex.index_ofNatAux (h : ℕ) :
    ∀ (r n : ℕ), r ≤ h → n < (r + 1) * (r + 2) / 2 →
      (PyramidVertex.ofNatAux h r n).index = n
  | 0, n, _, hn => by
    have hn0 : n = 0 := by
      simp at hn
      omega
    subst hn0
    simp [PyramidVertex.ofNatAux, PyramidVertex.index]
  | r + 1, n, hrh, hn => by
    simp only [PyramidVertex.ofNatAux]
    by_cases hle : (r + 1) * (r + 2) / 2 ≤ n
    · have htri : (r + 1 + 1) * (r + 1 + 2) / 2 = (r + 1) * (r + 2) / 2 + (r + 2) :=
        tri_succ (r + 1)
      have hlt : n - (r + 1) * (r + 2) / 2 ≤ r + 1 := by omega
      simp only [hle, hlt, hrh, ↓reduceDIte, PyramidVertex.index]
      have hsub : h - (h - (r + 1)) = r + 1 := by omega
      rw [hsub, show r + 1 + 1 = r + 2 by omega]
      omega
    · simp only [hle, ↓reduceDIte]
      exact PyramidVertex.index_ofNatAux h r n (by omega) (by omega)

/-- Explicit computable indexing `PyramidVertex h ≃ Fin ((h + 1) * (h + 2) / 2)`. -/
def PyramidVertex.equivFin (h : ℕ) : PyramidVertex h ≃ Fin (PyramidVertex.count h) where
  toFun v := ⟨v.index, v.index_lt⟩
  invFun i := PyramidVertex.ofNatAux h h i.val
  left_inv v :=
    PyramidVertex.index_injective h
      (PyramidVertex.index_ofNatAux h h v.index le_rfl v.index_lt)
  right_inv i :=
    Fin.ext (PyramidVertex.index_ofNatAux h h i.val le_rfl i.isLt)

/-- Underlying natural value of `PyramidVertex.equivFin`. -/
@[simp] theorem PyramidVertex.val_equivFin (h : ℕ) (v : PyramidVertex h) :
    (PyramidVertex.equivFin h v).val = v.index := by
  rfl

/-- `PyramidVertex h` is finite, with cardinality `(h + 1) * (h + 2) / 2`. -/
instance PyramidVertex.instFintype (h : ℕ) : Fintype (PyramidVertex h) :=
  Fintype.ofEquiv _ (PyramidVertex.equivFin h).symm

/-- Decidable adjacency on `pyramid h`. -/
instance PyramidVertex.instDecidableRelAdj (h : ℕ) : DecidableRel (pyramid h).Adj := fun u v =>
  decidable_of_iff (v.level = u.level + 1 ∧ (u.pos = v.pos ∨ u.pos = v.pos + 1)) pyramid_adj.symm

/-- Exact vertex count of the pyramid `Π_h`: `|V(Π_h)| = (h + 1) * (h + 2) / 2`. -/
theorem PyramidVertex.card (h : ℕ) :
    Fintype.card (PyramidVertex h) = (h + 1) * (h + 2) / 2 := by
  rw [Fintype.card_congr (PyramidVertex.equivFin h), Fintype.card_fin]
  rfl

/-- All vertices of Cook's pyramid `Π_h`, ordered by increasing level `0, 1, ..., h`. -/
@[expose] def PyramidVertex.vertices (h : ℕ) : List (PyramidVertex h) :=
  (List.range (h + 1)).flatMap fun l =>
    (List.range (h + 1 - l)).attach.map fun ⟨p, hp⟩ =>
      ⟨l, p, by
        have hlt : p < h + 1 - l := List.mem_range.mp hp
        omega⟩

/-- Explicit predecessor list of a vertex `v` in Cook's pyramid `Π_h`. -/
@[expose] def PyramidVertex.preds (h : ℕ) (v : PyramidVertex h) : List (PyramidVertex h) :=
  match hl : v.level with
  | 0 => []
  | l + 1 =>
    [⟨l, v.pos, by
      have := v.le
      omega⟩,
     ⟨l, v.pos + 1, by
      have := v.le
      omega⟩]

/-- Membership in `PyramidVertex.preds h v` characterizes adjacency in `pyramid h`. -/
theorem PyramidVertex.mem_preds_iff_adj (h : ℕ) (u v : PyramidVertex h) :
    u ∈ PyramidVertex.preds h v ↔ (pyramid h).Adj u v := by
  rcases v with ⟨lev, pos, hle⟩
  rw [pyramid_adj]
  cases lev with
  | zero => simp [PyramidVertex.preds]
  | succ l =>
    simp only [PyramidVertex.preds, List.mem_cons, List.not_mem_nil, or_false,
      PyramidVertex.ext_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨by omega, h2⟩

/-- `PyramidVertex.preds h v` has length `0` at sources (`v.level = 0`) and `2` otherwise. -/
theorem PyramidVertex.length_preds (h : ℕ) (v : PyramidVertex h) :
    (PyramidVertex.preds h v).length = if v.level = 0 then 0 else 2 := by
  rcases v with ⟨_ | l, pos, hle⟩
  · rfl
  · simp [PyramidVertex.preds]

/-- Every `v : PyramidVertex h` belongs to `PyramidVertex.vertices h`. -/
theorem PyramidVertex.mem_vertices (h : ℕ) (v : PyramidVertex h) :
    v ∈ PyramidVertex.vertices h := by
  unfold PyramidVertex.vertices
  rw [List.mem_flatMap]
  refine ⟨v.level, List.mem_range.2 (by have := v.le; omega), ?_⟩
  rw [List.mem_map]
  exact ⟨⟨v.pos, List.mem_range.2 (by have := v.le; omega)⟩, List.mem_attach _ _, by ext <;> rfl⟩

/-- `PyramidVertex.vertices h` has no duplicate vertices. -/
theorem PyramidVertex.nodup_vertices (h : ℕ) : (PyramidVertex.vertices h).Nodup := by
  unfold PyramidVertex.vertices
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => List.Nodup.map (fun a b hab => Subtype.ext (congrArg PyramidVertex.pos hab))
      (List.nodup_attach.2 List.nodup_range),
    List.Pairwise.imp (fun {l₁ l₂} hne v hv₁ hv₂ => by
      rw [List.mem_map] at hv₁ hv₂
      rcases hv₁ with ⟨_, _, rfl⟩
      rcases hv₂ with ⟨_, _, hEq⟩
      exact hne (congrArg PyramidVertex.level hEq).symm) (List.nodup_range (n := h + 1))⟩

/-- Exact vertex count of `PyramidVertex.vertices h`: `(h + 1) * (h + 2) / 2`. -/
theorem PyramidVertex.length_vertices (h : ℕ) :
    (PyramidVertex.vertices h).length = (h + 1) * (h + 2) / 2 := by
  have hto : (PyramidVertex.vertices h).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (PyramidVertex.mem_vertices h v)
  rw [← List.toFinset_card_of_nodup (PyramidVertex.nodup_vertices h), hto, Finset.card_univ,
    PyramidVertex.card]

end Cslib.Pebbling
