/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Basic
public import CslibFrontier.Logics.FirstOrder.Basic
public import CslibFrontier.Logics.FirstOrder.Locality.Gaifman
public import CslibFrontier.Logics.SecondOrder.Monadic
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Tactic.FinCases

/-!
# Picture relational structures, existential MSO, and `REC ⊆ EMSO`

Following [GiammarresiRestivo1997, §8.2] and [GiammarresiRestivoSeibertThomas1996], a finite
rectangular picture `p : Picture Σ` is modeled as the relational structure
`M_p = (p.Pos, S₁, S₂, (P_a)_{a ∈ Σ})`, where:

* `p.Pos` is the finite grid of positions `(row, col) : Fin p.rows × Fin p.cols`,
* `S₁` (`Picture.Rel.succRow`) is the vertical successor relation `(r, c) ↦ (r + 1, c)`,
* `S₂` (`Picture.Rel.succCol`) is the horizontal successor relation `(r, c) ↦ (r, c + 1)`, and
* `P_a` (`Picture.Rel.label a`) is the unary predicate `p.entry r c = a`.

Existential monadic second-order definability (`Picture.EMSODefinable`) reuses `Cslib.Logic.ESO`
directly: a picture language `L : Set (Picture Σ)` is EMSO-definable when some monadic existential
second-order sentence `Φ : ESO.Sentence (Picture.language Σ)` (`Φ.IsMonadic`) holds on `p.Pos` if
and only if `p ∈ L`.

This module establishes:

1. **Grid Gaifman geometry:** the Gaifman graph of `p.Pos` over `Picture.language Σ` is the
   four-neighbor grid graph, its extended distance equals Manhattan (`L₁`) distance
   (`Picture.edist_eq_manhattan`), and every radius-`s` single-point ball has cardinality at most
   `(2 * s + 1) ^ 2` (`Picture.ncard_ball_le`).
2. **Zero-dimension invariance:** any two zero-dimension pictures have isomorphic (empty)
   structures (`Picture.posEquivOfNotIsNonempty`), so every EMSO sentence agrees on them.
3. **Tiling-recognizable implies EMSO-definable (`REC ⊆ EMSO`):** every tiling system `T` compiles
   to a monadic ESO sentence `T.toESO` whose unary relation variables encode the local alphabet
   labeling and whose first-order matrix checks the partition, letter projection, all nine
   bordered `2 × 2` window classes via FO-defined boundary predicates, and the zero-dimension
   all-border tile condition (`Picture.TilingSystem.realize_toESO`,
   `Picture.IsRecognizable.emsoDefinable`).

## Main definitions

* `Cslib.Picture.Pos`: position domain `Fin p.rows × Fin p.cols` carrying the relational structure
  of `p`.
* `Cslib.Picture.Rel`, `Cslib.Picture.language`: the picture signature `{S₁, S₂, (P_a)_{a ∈ Σ}}`.
* `Cslib.Picture.EMSODefinable`, `Cslib.Picture.FODefinable`: existential MSO and first-order
  definability of picture languages.
* `Cslib.Picture.manhattan`: Manhattan (`L₁`) distance between grid positions.
* `Cslib.Picture.TilingSystem.toESO`: translation of a tiling system into a monadic ESO sentence.

## Main results

* `Cslib.Picture.edist_eq_manhattan`, `Cslib.Picture.ncard_ball_le`: Gaifman distance equals
  Manhattan distance and balls have quadratic size bound.
* `Cslib.Picture.TilingSystem.isMonadic_toESO`, `Cslib.Picture.TilingSystem.realize_toESO`:
  correctness of the `REC → EMSO` translation.
* `Cslib.Picture.IsRecognizable.emsoDefinable`: every tiling-recognizable picture language is
  existential MSO-definable (`REC ⊆ EMSO`, first half of [GiammarresiRestivo1997, Theorem 8.2]).

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §8.2,
  Theorem 8.2
* [D. Giammarresi, A. Restivo, S. Seibert, and W. Thomas, *Monadic Second-Order Logic over
  Rectangular Pictures and Recognizability by Tiling Systems*][GiammarresiRestivoSeibertThomas1996]
-/

public section

universe u v

open FirstOrder Language Structure Cslib.Logic

namespace Cslib.Picture

variable {α : Type u}

/-! ### Picture positions and relational signature -/

/-- The domain of positions of a picture `p`, carrying `p`'s relational structure. -/
structure Pos (p : Picture α) where
  /-- Row index (`0`-based, increasing downward). -/
  row : Fin p.rows
  /-- Column index (`0`-based, increasing rightward). -/
  col : Fin p.cols

instance (p : Picture α) : DecidableEq p.Pos
  | ⟨r₁, c₁⟩, ⟨r₂, c₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then isTrue (by rw [hr, hc])
      else isFalse fun h => hc (congrArg Pos.col h)
    else isFalse fun h => hr (congrArg Pos.row h)

/-- Equivalence between `p.Pos` and `Fin p.rows × Fin p.cols`. -/
@[expose] def Pos.equivProd (p : Picture α) : p.Pos ≃ Fin p.rows × Fin p.cols where
  toFun x := (x.row, x.col)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (p : Picture α) : Fintype p.Pos := Fintype.ofEquiv _ (Pos.equivProd p).symm

theorem nonempty_pos_iff (p : Picture α) : Nonempty p.Pos ↔ p.IsNonempty := by
  constructor
  · rintro ⟨⟨r, c⟩⟩
    exact ⟨Fin.pos r, Fin.pos c⟩
  · rintro ⟨hr, hc⟩
    exact ⟨⟨⟨0, hr⟩, ⟨0, hc⟩⟩⟩

/-- Relation symbols of the picture signature `{S₁, S₂, (P_a)_{a ∈ Σ}}`
[GiammarresiRestivo1997, §8.2]. -/
inductive Rel (α : Type u) : ℕ → Type u
  /-- Unary letter predicate `P_a(x)`. -/
  | label (a : α) : Rel α 1
  /-- Binary vertical (row) successor relation `S₁(x, y)`: `(r, c) ↦ (r + 1, c)`. -/
  | succRow : Rel α 2
  /-- Binary horizontal (column) successor relation `S₂(x, y)`: `(r, c) ↦ (r, c + 1)`. -/
  | succCol : Rel α 2

/-- The first-order relational language of pictures over `Σ`: unary letter predicates
`(P_a)_{a ∈ Σ}` and binary vertical (`S₁`) and horizontal (`S₂`) successor relations
[GiammarresiRestivo1997, §8.2]. -/
@[expose] def language (α : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations := Rel α

instance (α : Type u) : (Picture.language α).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- The relational structure `M_p = (dom(p), S₁, S₂, (P_a)_{a ∈ Σ})` of a picture `p`. -/
@[instance_reducible]
instance instStructurePos (p : Picture α) : (Picture.language α).Structure p.Pos where
  funMap f := PEmpty.elim f
  RelMap
    | .label a, x => p.entry (x 0).row (x 0).col = a
    | .succRow, x => (x 0).row.val + 1 = (x 1).row.val ∧ (x 0).col = (x 1).col
    | .succCol, x => (x 0).row = (x 1).row ∧ (x 0).col.val + 1 = (x 1).col.val

@[simp] theorem relMap_label (p : Picture α) (a : α) (x : Fin 1 → p.Pos) :
    RelMap (L := Picture.language α) (.label a) x ↔ p.entry (x 0).row (x 0).col = a :=
  Iff.rfl

@[simp] theorem relMap_succRow (p : Picture α) (x : Fin 2 → p.Pos) :
    RelMap (L := Picture.language α) .succRow x ↔
      (x 0).row.val + 1 = (x 1).row.val ∧ (x 0).col = (x 1).col :=
  Iff.rfl

@[simp] theorem relMap_succCol (p : Picture α) (x : Fin 2 → p.Pos) :
    RelMap (L := Picture.language α) .succCol x ↔
      (x 0).row = (x 1).row ∧ (x 0).col.val + 1 = (x 1).col.val :=
  Iff.rfl

/-- Any two zero-dimension pictures have isomorphic (empty) relational structures. -/
def posEquivOfNotIsNonempty {p₁ p₂ : Picture α} (h₁ : ¬ p₁.IsNonempty) (h₂ : ¬ p₂.IsNonempty) :
    p₁.Pos ≃[Picture.language α] p₂.Pos :=
  have : IsEmpty p₁.Pos := not_nonempty_iff.1 ((nonempty_pos_iff p₁).not.2 h₁)
  have : IsEmpty p₂.Pos := not_nonempty_iff.1 ((nonempty_pos_iff p₂).not.2 h₂)
  { toEquiv := Equiv.equivOfIsEmpty p₁.Pos p₂.Pos
    map_fun' := fun f _ => PEmpty.elim f
    map_rel' := fun R x => by
      cases R with
      | label a => exact isEmptyElim (x 0)
      | succRow => exact isEmptyElim (x 0)
      | succCol => exact isEmptyElim (x 0) }

/-- Every existential second-order sentence agrees on all zero-dimension pictures. -/
theorem realize_eso_iff_of_not_isNonempty (Φ : ESO.Sentence (Picture.language α))
    {p₁ p₂ : Picture α} (h₁ : ¬ p₁.IsNonempty) (h₂ : ¬ p₂.IsNonempty) :
    Φ.Realize p₁.Pos ↔ Φ.Realize p₂.Pos :=
  Φ.realize_iff_of_equiv (posEquivOfNotIsNonempty h₁ h₂)

/-! ### EMSO and FO definability -/

/-- A picture language is **existential MSO-definable** (`EMSO`) when some monadic existential
second-order sentence over `Picture.language Σ` holds in `p.Pos` if and only if `p ∈ L`
[GiammarresiRestivo1997, §8.2]. -/
@[expose] def EMSODefinable (L : Set (Picture α)) : Prop :=
  ∃ Φ : ESO.Sentence (Picture.language α), Φ.IsMonadic ∧ ∀ p : Picture α, p ∈ L ↔ Φ.Realize p.Pos

/-- A picture language is **first-order definable** (`FO`) when some first-order sentence over
`Picture.language Σ` holds in `p.Pos` if and only if `p ∈ L`. -/
@[expose] def FODefinable (L : Set (Picture α)) : Prop :=
  ∃ φ : (Picture.language α).Sentence, ∀ p : Picture α, p ∈ L ↔ p.Pos ⊨ φ

theorem FODefinable.emsoDefinable {L : Set (Picture α)} (h : FODefinable L) : EMSODefinable L := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.ofSentence φ, ESO.Sentence.isMonadic_ofSentence φ,
    fun p => by rw [hφ p, ESO.Sentence.realize_ofSentence]⟩

/-! ### Grid Gaifman graph and Manhattan distance -/

/-- Manhattan (`L₁`) distance between two positions in a picture. -/
@[expose] def manhattan {p : Picture α} (x y : p.Pos) : ℕ :=
  Int.natAbs ((x.row.val : ℤ) - y.row.val) + Int.natAbs ((x.col.val : ℤ) - y.col.val)

/-- Adjacency in the Gaifman graph of `p.Pos` is four-neighbor grid adjacency. -/
theorem gaifmanGraph_adj {p : Picture α} {x y : p.Pos} :
    (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Adj x y ↔
      ((x.row.val + 1 = y.row.val ∨ y.row.val + 1 = x.row.val) ∧ x.col = y.col) ∨
      (x.row = y.row ∧ (x.col.val + 1 = y.col.val ∨ y.col.val + 1 = x.col.val)) := by
  rw [FO.Locality.gaifmanGraph_adj]
  constructor
  · rintro ⟨hne, l, R, t, hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    cases R with
    | label a =>
      have : i = j := Subsingleton.elim i j
      exact absurd (congrArg t this) hne
    | succRow =>
      rw [relMap_succRow] at hR
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact Or.inl ⟨Or.inl hR.1, hR.2⟩
      · exact Or.inl ⟨Or.inr hR.1, hR.2.symm⟩
      · exact absurd rfl hne
    | succCol =>
      rw [relMap_succCol] at hR
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact Or.inr ⟨hR.1, Or.inl hR.2⟩
      · exact Or.inr ⟨hR.1.symm, Or.inr hR.2⟩
      · exact absurd rfl hne
  · rintro (⟨hr | hr, hc⟩ | ⟨hr, hc | hc⟩)
    · refine ⟨fun h => by cases h; omega, 2, .succRow, ![x, y], ⟨hr, hc⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · refine ⟨fun h => by cases h; omega, 2, .succRow, ![y, x], ⟨hr, hc.symm⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · refine ⟨fun h => by cases h; omega, 2, .succCol, ![x, y], ⟨hr, hc⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · refine ⟨fun h => by cases h; omega, 2, .succCol, ![y, x], ⟨hr.symm, hc⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

private theorem manhattan_le_length {p : Picture α} {x y : p.Pos}
    (w : (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Walk x y) :
    manhattan x y ≤ w.length := by
  induction w with
  | nil => simp [manhattan]
  | @cons u v z huv q ih =>
    have hstep : manhattan u v = 1 := by
      rw [gaifmanGraph_adj] at huv
      simp only [manhattan]
      rcases huv with ⟨h | h, hc⟩ | ⟨hr, h | h⟩
      · simp [hc]; omega
      · simp [hc]; omega
      · simp [hr]; omega
      · simp [hr]; omega
    have htri : manhattan u z ≤ manhattan u v + manhattan v z := by
      simp only [manhattan]
      omega
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Along any sequence of vertices `f : Fin m → p.Pos` whose consecutive entries are adjacent in
the Gaifman graph, the extended distance between `f i` and `f j` is at most `|i - j|`. -/
private theorem edist_line_le {p : Picture α} {m : ℕ} (f : Fin m → p.Pos)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < m),
      (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Adj
        (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    ∀ (d : ℕ) (i j : Fin m), Int.natAbs ((i.val : ℤ) - j.val) = d →
      (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist (f i) (f j) ≤ d
  | 0, i, j, h => by
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | d + 1, i, j, h => by
    have hstep : ∀ (i' : Fin m),
        (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Adj (f i) (f i') →
        Int.natAbs ((i'.val : ℤ) - j.val) = d →
        (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist (f i) (f j) ≤ (d + 1 : ℕ) := by
      intro i' h1 h2
      calc (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist (f i) (f j)
          ≤ _ + _ := SimpleGraph.edist_triangle
        _ ≤ 1 + (d : ℕ∞) := add_le_add
            (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl h1))
            (edist_line_le f hadj d i' j h2)
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; exact add_comm 1 (d : ℕ∞)
    by_cases hlt : i.val < j.val
    · exact hstep ⟨i.val + 1, by have := j.isLt; omega⟩
        (hadj i.val (by have := j.isLt; omega)) (by dsimp only; omega)
    · have hpos : 0 < i.val := by omega
      have hlt' : i.val - 1 + 1 < m := by have := i.isLt; omega
      exact hstep ⟨i.val - 1, by omega⟩
        (by simpa [show i.val - 1 + 1 = i.val by omega] using (hadj (i.val - 1) hlt').symm)
        (by dsimp only; omega)

/-- Extended Gaifman distance on a picture equals Manhattan (`L₁`) distance. -/
theorem edist_eq_manhattan {p : Picture α} (x y : p.Pos) :
    (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist x y = (manhattan x y : ℕ∞) := by
  apply le_antisymm
  · have h1 := edist_line_le (fun r => (⟨r, x.col⟩ : p.Pos))
      (fun k hk => gaifmanGraph_adj.2 (Or.inl ⟨Or.inl rfl, rfl⟩)) _ x.row y.row rfl
    have h2 := edist_line_le (fun c => (⟨y.row, c⟩ : p.Pos))
      (fun k hk => gaifmanGraph_adj.2 (Or.inr ⟨rfl, Or.inl rfl⟩)) _ x.col y.col rfl
    calc (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist x y
        ≤ (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist x ⟨y.row, x.col⟩ +
          (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist ⟨y.row, x.col⟩ y :=
            SimpleGraph.edist_triangle
      _ ≤ _ := add_le_add h1 h2
      _ = (manhattan x y : ℕ∞) := by simp [manhattan]
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    exact_mod_cast manhattan_le_length w

/-- Every radius-`s` single-point ball in a picture has cardinality at most `(2 * s + 1) ^ 2`. -/
theorem ncard_ball_le (p : Picture α) (x : p.Pos) (s : ℕ) :
    (FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) s).ncard ≤ (2 * s + 1) ^ 2 := by
  let B := FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) s
  let emb : B → Fin (2 * s + 1) × Fin (2 * s + 1) := fun ⟨y, hy⟩ =>
    have hman : manhattan x y ≤ s := by
      have hed := FO.Locality.mem_ball_const.1 hy
      rw [edist_eq_manhattan] at hed
      exact_mod_cast hed
    (⟨y.row.val + s - x.row.val, by simp only [manhattan] at hman; omega⟩,
     ⟨y.col.val + s - x.col.val, by simp only [manhattan] at hman; omega⟩)
  have hinj : Function.Injective emb := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    have h1 : manhattan x y₁ ≤ s := by
      have hed := FO.Locality.mem_ball_const.1 hy₁
      rw [edist_eq_manhattan] at hed
      exact_mod_cast hed
    have h2 : manhattan x y₂ ≤ s := by
      have hed := FO.Locality.mem_ball_const.1 hy₂
      rw [edist_eq_manhattan] at hed
      exact_mod_cast hed
    have hr := congrArg (fun z => z.1.val) heq
    have hc := congrArg (fun z => z.2.val) heq
    dsimp only [emb] at hr hc
    simp only [manhattan] at h1 h2
    apply Subtype.ext
    have hrow : y₁.row = y₂.row := Fin.ext (by omega)
    have hcol : y₁.col = y₂.col := Fin.ext (by omega)
    cases y₁ with
    | mk r₁ c₁ =>
      cases y₂ with
      | mk r₂ c₂ =>
        dsimp only at hrow hcol
        subst hrow hcol
        rfl
  have hcard : Nat.card B ≤ Nat.card (Fin (2 * s + 1) × Fin (2 * s + 1)) :=
    Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_coe_set_eq] at hcard
  simpa [Nat.card_eq_fintype_card, sq] using hcard

/-! ### Finite conjunctions and disjunctions of formulas -/

section FinConnectives

variable {L : FirstOrder.Language.{u, v}} {V : Type*}

/-- Finite conjunction of formulas over a `Finset`. -/
private noncomputable def finAnd {ι : Type*} (s : Finset ι) (f : ι → L.Formula V) : L.Formula V :=
  (s.toList.map f).foldr (· ⊓ ·) ⊤

/-- Finite disjunction of formulas over a `Finset`. -/
private noncomputable def finOr {ι : Type*} (s : Finset ι) (f : ι → L.Formula V) : L.Formula V :=
  (s.toList.map f).foldr (· ⊔ ·) ⊥

private theorem realize_foldr_inf {M : Type*} [L.Structure M] (v : V → M)
    (l : List (L.Formula V)) :
    (l.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private theorem realize_foldr_sup {M : Type*} [L.Structure M] (v : V → M)
    (l : List (L.Formula V)) :
    (l.foldr (· ⊔ ·) ⊥).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private theorem realize_finAnd {M : Type*} [L.Structure M] {ι : Type*} (v : V → M)
    (s : Finset ι) (f : ι → L.Formula V) :
    (finAnd s f).Realize v ↔ ∀ i ∈ s, (f i).Realize v := by
  simp [finAnd, realize_foldr_inf]

private theorem realize_finOr {M : Type*} [L.Structure M] {ι : Type*} (v : V → M)
    (s : Finset ι) (f : ι → L.Formula V) :
    (finOr s f).Realize v ↔ ∃ i ∈ s, (f i).Realize v := by
  simp [finOr, realize_foldr_sup]

end FinConnectives

/-! ### `REC ⊆ EMSO`: compiling a tiling system to a monadic ESO sentence -/

namespace TilingSystem

section ToESO

variable {Γ : Type}

/-- Expanded language adding unary relation variables `X_γ` (`γ : Γ`) to `Picture.language α`. -/
private abbrev extLang (α : Type u) (Γ : Type) : FirstOrder.Language.{0, u} :=
  (Picture.language α).sum (ESO.varLanguage fun _ : Γ => 1)

private abbrev labelSym (a : α) : (extLang α Γ).Relations 1 := Sum.inl (.label a)
private abbrev succRowSym : (extLang α Γ).Relations 2 := Sum.inl .succRow
private abbrev succColSym : (extLang α Γ).Relations 2 := Sum.inl .succCol
private abbrev varSym (γ : Γ) : (extLang α Γ).Relations 1 := Sum.inr ⟨γ, rfl⟩

private theorem relMap_labelSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (a : α)
    (x : Fin 1 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 1
      (labelSym a) x ↔ p.entry (x 0).row (x 0).col = a :=
  Iff.rfl

private theorem relMap_succRowSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (x : Fin 2 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 2
      succRowSym x ↔ (x 0).row.val + 1 = (x 1).row.val ∧ (x 0).col = (x 1).col :=
  Iff.rfl

private theorem relMap_succColSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (x : Fin 2 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 2
      succColSym x ↔ (x 0).row = (x 1).row ∧ (x 0).col.val + 1 = (x 1).col.val :=
  Iff.rfl

private theorem relMap_varSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (γ : Γ)
    (x : Fin 1 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 1
      (varSym γ) x ↔ x ∈ R γ :=
  Iff.rfl

private theorem realize_isTop {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isZero (succRowSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).row.val = 0 := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  have h1 : (FO.isZero (succRowSym (α := α) (Γ := Γ)) u).Realize v ↔
      ∀ z : p.Pos, ¬ (z.row.val + 1 = (v u).row.val ∧ z.col = (v u).col) := by
    fo_simp [FO.isZero, relMap_succRowSym]
  rw [h1]
  have hlt := (v u).row.isLt
  constructor
  · intro h
    by_contra hne
    exact h ⟨⟨(v u).row.val - 1, by omega⟩, (v u).col⟩ ⟨by dsimp only; omega, rfl⟩
  · intro h z hz
    omega

private theorem realize_isBottom {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isMax (succRowSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).row.val + 1 = p.rows := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  have h1 : (FO.isMax (succRowSym (α := α) (Γ := Γ)) u).Realize v ↔
      ∀ z : p.Pos, ¬ ((v u).row.val + 1 = z.row.val ∧ (v u).col = z.col) := by
    fo_simp [FO.isMax, relMap_succRowSym]
  rw [h1]
  have hlt := (v u).row.isLt
  constructor
  · intro h
    by_contra hne
    exact h ⟨⟨(v u).row.val + 1, by omega⟩, (v u).col⟩ ⟨rfl, rfl⟩
  · intro h z hz
    have := z.row.isLt
    omega

private theorem realize_isLeft {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isZero (succColSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).col.val = 0 := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  have h1 : (FO.isZero (succColSym (α := α) (Γ := Γ)) u).Realize v ↔
      ∀ z : p.Pos, ¬ (z.row = (v u).row ∧ z.col.val + 1 = (v u).col.val) := by
    fo_simp [FO.isZero, relMap_succColSym]
  rw [h1]
  have hlt := (v u).col.isLt
  constructor
  · intro h
    by_contra hne
    exact h ⟨(v u).row, ⟨(v u).col.val - 1, by omega⟩⟩ ⟨rfl, by dsimp only; omega⟩
  · intro h z hz
    omega

private theorem realize_isRight {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isMax (succColSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).col.val + 1 = p.cols := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  have h1 : (FO.isMax (succColSym (α := α) (Γ := Γ)) u).Realize v ↔
      ∀ z : p.Pos, ¬ ((v u).row = z.row ∧ (v u).col.val + 1 = z.col.val) := by
    fo_simp [FO.isMax, relMap_succColSym]
  rw [h1]
  have hlt := (v u).col.isLt
  constructor
  · intro h
    by_contra hne
    exact h ⟨(v u).row, ⟨(v u).col.val + 1, by omega⟩⟩ ⟨rfl, rfl⟩
  · intro h z hz
    have := z.col.isLt
    omega

open Classical in
/-- Partition and projection constraints of `T.localMatrix`. -/
private noncomputable def localPartProj (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let part : (extLang α Γ).Sentence :=
    FO.closeAll (Fin 1)
      ((finOr Finset.univ fun γ => FO.rel₁ (varSym γ) 0) ⊓
        finAnd Finset.univ fun γ₁ =>
          finAnd (Finset.univ.filter (· ≠ γ₁)) fun γ₂ =>
            ∼(FO.rel₁ (varSym γ₁) 0 ⊓ FO.rel₁ (varSym γ₂) 0))
  let proj : (extLang α Γ).Sentence :=
    FO.closeAll (Fin 1)
      (finAnd Finset.univ fun γ => FO.rel₁ (varSym γ) 0 ⟹ FO.rel₁ (labelSym (T.proj γ)) 0)
  part ⊓ proj

open Classical in
/-- Four corner tile constraints of `T.localMatrix`. -/
private noncomputable def localCorners (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let isTop := FO.isZero (succRowSym (α := α) (Γ := Γ)) (0 : Fin 1)
  let isBot := FO.isMax (succRowSym (α := α) (Γ := Γ)) (0 : Fin 1)
  let isLft := FO.isZero (succColSym (α := α) (Γ := Γ)) (0 : Fin 1)
  let isRgt := FO.isMax (succColSym (α := α) (Γ := Γ)) (0 : Fin 1)
  let corner (guard : (extLang α Γ).Formula (Fin 1)) (mkTile : Γ → Tile Γ) :
      (extLang α Γ).Sentence :=
    FO.closeAll (Fin 1)
      (guard ⟹ finOr (Finset.univ.filter fun γ => mkTile γ ∈ T.tiles) fun γ =>
        FO.rel₁ (varSym γ) 0)
  corner (isTop ⊓ isLft) (fun γ => ⟨none, none, none, some γ⟩) ⊓
    corner (isTop ⊓ isRgt) (fun γ => ⟨none, none, some γ, none⟩) ⊓
    corner (isBot ⊓ isLft) (fun γ => ⟨none, some γ, none, none⟩) ⊓
    corner (isBot ⊓ isRgt) (fun γ => ⟨some γ, none, none, none⟩)

open Classical in
/-- Four border-edge tile constraints of `T.localMatrix`. -/
private noncomputable def localEdges (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let isTop := FO.isZero (succRowSym (α := α) (Γ := Γ)) (0 : Fin 2)
  let isBot := FO.isMax (succRowSym (α := α) (Γ := Γ)) (0 : Fin 2)
  let isLft := FO.isZero (succColSym (α := α) (Γ := Γ)) (0 : Fin 2)
  let isRgt := FO.isMax (succColSym (α := α) (Γ := Γ)) (0 : Fin 2)
  let edge (guard : (extLang α Γ).Formula (Fin 2)) (mkTile : Γ → Γ → Tile Γ) :
      (extLang α Γ).Sentence :=
    FO.closeAll (Fin 2)
      (guard ⟹ finOr (Finset.univ.filter fun g : Fin 2 → Γ => mkTile (g 0) (g 1) ∈ T.tiles)
        fun g => FO.rel₁ (varSym (g 0)) 0 ⊓ FO.rel₁ (varSym (g 1)) 1)
  edge (isTop ⊓ FO.rel₂ succColSym 0 1) (fun a b => ⟨none, none, some a, some b⟩) ⊓
    edge (isBot ⊓ FO.rel₂ succColSym 0 1) (fun a b => ⟨some a, some b, none, none⟩) ⊓
    edge (isLft ⊓ FO.rel₂ succRowSym 0 1) (fun a b => ⟨none, some a, none, some b⟩) ⊓
    edge (isRgt ⊓ FO.rel₂ succRowSym 0 1) (fun a b => ⟨some a, none, some b, none⟩)

open Classical in
/-- Interior `2 × 2` window constraint of `T.localMatrix`. -/
private noncomputable def localInterior (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  FO.closeAll (Fin 4)
    ((FO.rel₂ succColSym 0 1 ⊓ FO.rel₂ succRowSym 0 2 ⊓ FO.rel₂ succColSym 2 3) ⟹
      finOr (Finset.univ.filter fun g : Fin 4 → Γ =>
        ⟨some (g 0), some (g 1), some (g 2), some (g 3)⟩ ∈ T.tiles) fun g =>
        FO.rel₁ (varSym (g 0)) 0 ⊓ FO.rel₁ (varSym (g 1)) 1 ⊓
          FO.rel₁ (varSym (g 2)) 2 ⊓ FO.rel₁ (varSym (g 3)) 3)

open Classical in
/-- The first-order sentence over `extLang α Γ` checking that unary predicates `(X_γ)_{γ : Γ}`
form a valid local `T.tiles`-tiling projecting onto the input picture via `T.proj`, on nonempty
pictures. -/
private noncomputable def localMatrix (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  T.localPartProj ⊓ T.localCorners ⊓ T.localEdges ⊓ T.localInterior

private theorem bordered_row_zero {q : Picture Γ} {r : Fin (q.rows + 2)} {c : Fin (q.cols + 2)}
    (hr : r.val = 0) : q.bordered r c = none := by
  have : r = 0 := Fin.ext hr
  rw [this, bordered_top]

private theorem bordered_row_last {q : Picture Γ} {r : Fin (q.rows + 2)} {c : Fin (q.cols + 2)}
    (hr : r.val = q.rows + 1) : q.bordered r c = none := by
  have : r = ⟨q.rows + 1, by omega⟩ := Fin.ext hr
  rw [this, bordered_bottom]

private theorem bordered_col_zero {q : Picture Γ} {r : Fin (q.rows + 2)} {c : Fin (q.cols + 2)}
    (hc : c.val = 0) : q.bordered r c = none := by
  have : c = 0 := Fin.ext hc
  rw [this, bordered_left]

private theorem bordered_col_last {q : Picture Γ} {r : Fin (q.rows + 2)} {c : Fin (q.cols + 2)}
    (hc : c.val = q.cols + 1) : q.bordered r c = none := by
  have : c = ⟨q.cols + 1, by omega⟩ := Fin.ext hc
  rw [this, bordered_right]

private theorem bordered_at {q : Picture Γ} {r' : Fin (q.rows + 2)} {c' : Fin (q.cols + 2)}
    {r : Fin q.rows} {c : Fin q.cols} (hr : r'.val = r.val + 1) (hc : c'.val = c.val + 1) :
    q.bordered r' c' = some (q.entry r c) := by
  have hr' : r' = ⟨r.val + 1, by omega⟩ := Fin.ext hr
  have hc' : c' = ⟨c.val + 1, by omega⟩ := Fin.ext hc
  rw [hr', hc', bordered_interior]

private theorem bordered_at_eq {q : Picture Γ} {r' : Fin (q.rows + 2)} {c' : Fin (q.cols + 2)}
    {r : Fin q.rows} {c : Fin q.cols} {γ : Γ}
    (hr : r'.val = r.val + 1) (hc : c'.val = c.val + 1) (h : q.entry r c = γ) :
    q.bordered r' c' = some γ :=
  (bordered_at hr hc).trans (congrArg some h)

private theorem window_eq {q : Picture Γ} {r : Fin (q.rows + 1)} {c : Fin (q.cols + 1)}
    {tl tr bl br : Option Γ}
    (htl : q.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = tl)
    (htr : q.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ = tr)
    (hbl : q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ = bl)
    (hbr : q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = br) :
    q.window r c = ⟨tl, tr, bl, br⟩ := by
  unfold window
  rw [htl, htr, hbl, hbr]

open Classical in
/-- First-order matrix of `T.toESO`, including the zero-dimension guard. -/
private noncomputable def toESOMatrix (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  let nonemptySent : (extLang α Γ).Sentence := FO.closeEx (Fin 1) (FO.varEq 0 0)
  if Tile.allBorder ∈ T.tiles then
    ∼nonemptySent ⊔ (nonemptySent ⊓ T.localMatrix)
  else
    nonemptySent ⊓ T.localMatrix

open Classical in
/-- The monadic existential second-order sentence translating a tiling system `T` into EMSO
[GiammarresiRestivo1997, §8.2]. -/
noncomputable def toESO (T : TilingSystem α Γ) : ESO.Sentence (Picture.language α) where
  Var := Γ
  finite := T.finite
  arity := fun _ => 1
  matrix := T.toESOMatrix

theorem isMonadic_toESO (T : TilingSystem α Γ) : T.toESO.IsMonadic := fun _ => rfl

private def liftedAssign (T : TilingSystem α Γ) (q : Picture Γ) :
    ∀ _ : Γ, Set (Fin 1 → (q.map T.proj).Pos) :=
  fun γ => {t | q.entry (t 0).row (t 0).col = γ}

private theorem relMap_liftedVar (T : TilingSystem α Γ) (q : Picture Γ) (γ : Γ)
    (x : (q.map T.proj).Pos) :
    (@RelMap _ (q.map T.proj).Pos
      (@sumStructure (Picture.language α) _ (q.map T.proj).Pos _
        (ESO.varLanguage.structure (T.liftedAssign q))) 1 (varSym γ) ![x]) ↔
      q.entry x.row x.col = γ :=
  Iff.rfl

/-- Helper: partition and projection sentences hold for the lifted assignment from `q`. -/
private theorem realize_localPartProj_of_local (T : TilingSystem α Γ) (q : Picture Γ) :
    letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
    (q.map T.proj).Pos ⊨ T.localPartProj := by
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
  dsimp only [localPartProj]
  rw [Sentence.realize_inf]
  constructor
  · rw [FO.realize_closeAll]
    intro v
    rw [Formula.realize_inf, realize_finOr, realize_finAnd]
    refine ⟨⟨q.entry (v 0).row (v 0).col, Finset.mem_univ _,
      by simp [FO.realize_rel₁, relMap_liftedVar]⟩, fun γ₁ _ => ?_⟩
    rw [realize_finAnd]
    intro γ₂ hγ₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ₂
    simp only [Formula.realize_not, Formula.realize_inf, FO.realize_rel₁, relMap_liftedVar]
    rintro ⟨h1, h2⟩
    exact hγ₂ (h2.symm.trans h1)
  · rw [FO.realize_closeAll]
    intro v
    rw [realize_finAnd]
    intro γ _
    simp only [Formula.realize_imp, FO.realize_rel₁, relMap_liftedVar, relMap_labelSym]
    intro h
    exact congrArg T.proj h

/-- Helper: corner tile constraints hold for the lifted assignment from a local picture `q`. -/
private theorem realize_localCorners_of_local (T : TilingSystem α Γ) {q : Picture Γ}
    (hloc : q.IsLocal T.tiles) :
    letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
    (q.map T.proj).Pos ⊨ T.localCorners := by
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
  dsimp only [localCorners]
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isTop, realize_isLeft,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_liftedVar]
    rintro ⟨hr, hc⟩
    refine ⟨q.entry (v 0).row (v 0).col, ?_, rfl⟩
    have hwin : q.window ⟨0, by omega⟩ ⟨0, by omega⟩ =
        ⟨none, none, none, some (q.entry (v 0).row (v 0).col)⟩ :=
      window_eq (bordered_row_zero rfl) (bordered_row_zero rfl) (bordered_col_zero rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega))
    exact hwin ▸ hloc ⟨0, by omega⟩ ⟨0, by omega⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isTop, realize_isRight,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_liftedVar, map_cols]
    rintro ⟨hr, hc⟩
    refine ⟨q.entry (v 0).row (v 0).col, ?_, rfl⟩
    have hwin : q.window ⟨0, by omega⟩ ⟨q.cols, by omega⟩ =
        ⟨none, none, some (q.entry (v 0).row (v 0).col), none⟩ :=
      window_eq (bordered_row_zero rfl) (bordered_row_zero rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega)) (bordered_col_last rfl)
    exact hwin ▸ hloc ⟨0, by omega⟩ ⟨q.cols, by omega⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isBottom, realize_isLeft,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_liftedVar, map_rows]
    rintro ⟨hr, hc⟩
    refine ⟨q.entry (v 0).row (v 0).col, ?_, rfl⟩
    have hwin : q.window ⟨q.rows, by omega⟩ ⟨0, by omega⟩ =
        ⟨none, some (q.entry (v 0).row (v 0).col), none, none⟩ :=
      window_eq (bordered_col_zero rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega))
        (bordered_row_last rfl) (bordered_row_last rfl)
    exact hwin ▸ hloc ⟨q.rows, by omega⟩ ⟨0, by omega⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isBottom, realize_isRight,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_liftedVar, map_rows, map_cols]
    rintro ⟨hr, hc⟩
    refine ⟨q.entry (v 0).row (v 0).col, ?_, rfl⟩
    have hwin : q.window ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩ =
        ⟨some (q.entry (v 0).row (v 0).col), none, none, none⟩ :=
      window_eq (bordered_at (by dsimp only; omega) (by dsimp only; omega))
        (bordered_col_last rfl) (bordered_row_last rfl) (bordered_row_last rfl)
    exact hwin ▸ hloc ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩

/-- Helper: border-edge tile constraints hold for the lifted assignment from a local picture `q`. -/
private theorem realize_localEdges_of_local (T : TilingSystem α Γ) {q : Picture Γ}
    (hloc : q.IsLocal T.tiles) :
    letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
    (q.map T.proj).Pos ⊨ T.localEdges := by
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
  dsimp only [localEdges]
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isTop, FO.realize_rel₂,
      relMap_succColSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_liftedVar, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨hr, ⟨hreq, hc⟩⟩
    refine ⟨![q.entry (v 0).row (v 0).col, q.entry (v 1).row (v 1).col], ?_, rfl, rfl⟩
    have hlt1 : (v 1).col.val < q.cols := (v 1).col.isLt
    have hr1 : (v 1).row.val = 0 := (congrArg Fin.val hreq.symm).trans hr
    have hwin : q.window ⟨0, by omega⟩ ⟨(v 0).col.val + 1, by omega⟩ =
        ⟨none, none, some (q.entry (v 0).row (v 0).col), some (q.entry (v 1).row (v 1).col)⟩ :=
      window_eq (bordered_row_zero rfl) (bordered_row_zero rfl)
        (bordered_at (by dsimp only; omega) rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega))
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      hwin ▸ hloc ⟨0, by omega⟩ ⟨(v 0).col.val + 1, by omega⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isBottom, FO.realize_rel₂,
      relMap_succColSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_liftedVar, map_rows, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨hr, ⟨hreq, hc⟩⟩
    refine ⟨![q.entry (v 0).row (v 0).col, q.entry (v 1).row (v 1).col], ?_, rfl, rfl⟩
    have hlt1 : (v 1).col.val < q.cols := (v 1).col.isLt
    have hr1 : (v 1).row.val + 1 = q.rows :=
      (congrArg (· + 1) (congrArg Fin.val hreq.symm)).trans hr
    have hwin : q.window ⟨q.rows, by omega⟩ ⟨(v 0).col.val + 1, by omega⟩ =
        ⟨some (q.entry (v 0).row (v 0).col), some (q.entry (v 1).row (v 1).col), none, none⟩ :=
      window_eq (bordered_at (by dsimp only; omega) rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega))
        (bordered_row_last rfl) (bordered_row_last rfl)
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      hwin ▸ hloc ⟨q.rows, by omega⟩ ⟨(v 0).col.val + 1, by omega⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isLeft, FO.realize_rel₂,
      relMap_succRowSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_liftedVar, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨hc, ⟨hr, hceq⟩⟩
    refine ⟨![q.entry (v 0).row (v 0).col, q.entry (v 1).row (v 1).col], ?_, rfl, rfl⟩
    have hlt1 : (v 1).row.val < q.rows := (v 1).row.isLt
    have hc1 : (v 1).col.val = 0 := (congrArg Fin.val hceq.symm).trans hc
    have hwin : q.window ⟨(v 0).row.val + 1, by omega⟩ ⟨0, by omega⟩ =
        ⟨none, some (q.entry (v 0).row (v 0).col), none, some (q.entry (v 1).row (v 1).col)⟩ :=
      window_eq (bordered_col_zero rfl)
        (bordered_at rfl (by dsimp only; omega))
        (bordered_col_zero rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega))
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      hwin ▸ hloc ⟨(v 0).row.val + 1, by omega⟩ ⟨0, by omega⟩
  · rw [FO.realize_closeAll]
    intro v
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isRight, FO.realize_rel₂,
      relMap_succRowSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_liftedVar, map_cols, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨hc, ⟨hr, hceq⟩⟩
    refine ⟨![q.entry (v 0).row (v 0).col, q.entry (v 1).row (v 1).col], ?_, rfl, rfl⟩
    have hlt1 : (v 1).row.val < q.rows := (v 1).row.isLt
    have hc1 : (v 1).col.val + 1 = q.cols :=
      (congrArg (· + 1) (congrArg Fin.val hceq.symm)).trans hc
    have hwin : q.window ⟨(v 0).row.val + 1, by omega⟩ ⟨q.cols, by omega⟩ =
        ⟨some (q.entry (v 0).row (v 0).col), none, some (q.entry (v 1).row (v 1).col), none⟩ :=
      window_eq (bordered_at rfl (by dsimp only; omega))
        (bordered_col_last rfl)
        (bordered_at (by dsimp only; omega) (by dsimp only; omega))
        (bordered_col_last rfl)
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      hwin ▸ hloc ⟨(v 0).row.val + 1, by omega⟩ ⟨q.cols, by omega⟩

/-- Helper: interior `2 × 2` tile constraint holds for the lifted assignment from `q`. -/
private theorem realize_localInterior_of_local (T : TilingSystem α Γ) {q : Picture Γ}
    (hloc : q.IsLocal T.tiles) :
    letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
    (q.map T.proj).Pos ⊨ T.localInterior := by
  let _ := T.finite
  let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) (T.liftedAssign q)
  dsimp only [localInterior]
  rw [FO.realize_closeAll]
  intro v
  simp only [Formula.realize_imp, Formula.realize_inf, FO.realize_rel₂,
    relMap_succColSym, relMap_succRowSym, realize_finOr, Finset.mem_filter, Finset.mem_univ,
    true_and, FO.realize_rel₁, relMap_liftedVar, Matrix.cons_val_zero, Matrix.cons_val_one]
  rintro ⟨⟨⟨hr01, hc01⟩, ⟨hr02, hc02⟩⟩, ⟨hr23, hc23⟩⟩
  refine ⟨![q.entry (v 0).row (v 0).col, q.entry (v 1).row (v 1).col,
    q.entry (v 2).row (v 2).col, q.entry (v 3).row (v 3).col], ?_, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
  have hlt2 : (v 2).row.val < q.rows := (v 2).row.isLt
  have hlt1 : (v 1).col.val < q.cols := (v 1).col.isLt
  have hr1 : (v 1).row.val = (v 0).row.val := congrArg Fin.val hr01.symm
  have hc2 : (v 2).col.val = (v 0).col.val := congrArg Fin.val hc02.symm
  have hr3 : (v 3).row.val = (v 2).row.val := congrArg Fin.val hr23.symm
  have hwin : q.window ⟨(v 0).row.val + 1, by omega⟩ ⟨(v 0).col.val + 1, by omega⟩ =
      ⟨some (q.entry (v 0).row (v 0).col), some (q.entry (v 1).row (v 1).col),
       some (q.entry (v 2).row (v 2).col), some (q.entry (v 3).row (v 3).col)⟩ :=
    window_eq
      (bordered_at rfl rfl)
      (bordered_at (by dsimp only; omega) (by dsimp only; omega))
      (bordered_at (by dsimp only; omega) (by dsimp only; omega))
      (bordered_at (by dsimp only; omega) (by dsimp only; omega))
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    hwin ▸ hloc ⟨(v 0).row.val + 1, by omega⟩ ⟨(v 0).col.val + 1, by omega⟩

/-- Helper: a picture `q` over `Γ` projecting onto `p` induces a unary relation assignment
satisfying `T.localMatrix` whenever `q.IsLocal T.tiles`. -/
private theorem realize_localMatrix_of_local (T : TilingSystem α Γ) {p : Picture α}
    {q : Picture Γ} (hloc : q.IsLocal T.tiles) (hmap : q.map T.proj = p) :
    let R : ∀ _ : Γ, Set (Fin 1 → p.Pos) := fun γ =>
      {t | q.entry (Fin.cast (congrArg Picture.rows hmap).symm (t 0).row)
        (Fin.cast (congrArg Picture.cols hmap).symm (t 0).col) = γ}
    letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
    p.Pos ⊨ T.localMatrix := by
  subst hmap
  intro R
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  dsimp only [localMatrix]
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf]
  exact ⟨⟨⟨T.realize_localPartProj_of_local q, T.realize_localCorners_of_local hloc⟩,
    T.realize_localEdges_of_local hloc⟩, T.realize_localInterior_of_local hloc⟩

open Classical in
/-- Helper: corner windows of the decoded picture lie in `T.tiles`. -/
private theorem mem_tiles_corners (T : TilingSystem α Γ) {p : Picture α} (hp : p.IsNonempty)
    (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (e : Fin p.rows → Fin p.cols → Γ)
    (heR : ∀ (x : p.Pos) (γ : Γ), (![x] : Fin 1 → p.Pos) ∈ R γ → e x.row x.col = γ)
    (hC : letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.localCorners)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1))
    (hr : r.val = 0 ∨ r.val = p.rows) (hc : c.val = 0 ∨ c.val = p.cols) :
    (Picture.mk p.rows p.cols e).window r c ∈ T.tiles := by
  let _ := T.finite; let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  dsimp only [localCorners] at hC
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf] at hC
  rcases hC with ⟨⟨⟨hTL, hTR⟩, hBL⟩, hBR⟩
  obtain ⟨hrpos, hcpos⟩ := hp
  rcases hr with hr0 | hrm <;> rcases hc with hc0 | hcn
  · let x : p.Pos := ⟨⟨0, hrpos⟩, ⟨0, hcpos⟩⟩
    have h := (FO.realize_closeAll (Fin 1) _).1 hTL (fun _ => x)
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isTop, realize_isLeft,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_varSym] at h
    obtain ⟨γ, hmem, hR⟩ := h ⟨rfl, rfl⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨none, none, none, some γ⟩ :=
      window_eq (bordered_row_zero hr0) (bordered_row_zero hr0) (bordered_col_zero hc0)
        (bordered_at_eq (by dsimp only [x]; omega) (by dsimp only [x]; omega) (heR x γ hR))
    exact hwin.symm ▸ hmem
  · let x : p.Pos := ⟨⟨0, hrpos⟩, ⟨p.cols - 1, by omega⟩⟩
    have h := (FO.realize_closeAll (Fin 1) _).1 hTR (fun _ => x)
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isTop, realize_isRight,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_varSym] at h
    obtain ⟨γ, hmem, hR⟩ := h ⟨rfl, by dsimp [x]; omega⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨none, none, some γ, none⟩ :=
      window_eq (bordered_row_zero hr0) (bordered_row_zero hr0)
        (bordered_at_eq (by dsimp only [x]; omega) (by dsimp only [x]; omega) (heR x γ hR))
        (bordered_col_last (by dsimp only; omega))
    exact hwin.symm ▸ hmem
  · let x : p.Pos := ⟨⟨p.rows - 1, by omega⟩, ⟨0, hcpos⟩⟩
    have h := (FO.realize_closeAll (Fin 1) _).1 hBL (fun _ => x)
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isBottom, realize_isLeft,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_varSym] at h
    obtain ⟨γ, hmem, hR⟩ := h ⟨by dsimp [x]; omega, rfl⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨none, some γ, none, none⟩ :=
      window_eq (bordered_col_zero hc0)
        (bordered_at_eq (by dsimp only [x]; omega) (by dsimp only [x]; omega) (heR x γ hR))
        (bordered_row_last (by dsimp only; omega)) (bordered_row_last (by dsimp only; omega))
    exact hwin.symm ▸ hmem
  · let x : p.Pos := ⟨⟨p.rows - 1, by omega⟩, ⟨p.cols - 1, by omega⟩⟩
    have h := (FO.realize_closeAll (Fin 1) _).1 hBR (fun _ => x)
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isBottom, realize_isRight,
      realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and, FO.realize_rel₁,
      relMap_varSym] at h
    obtain ⟨γ, hmem, hR⟩ := h ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨some γ, none, none, none⟩ :=
      window_eq
        (bordered_at_eq (by dsimp only [x]; omega) (by dsimp only [x]; omega) (heR x γ hR))
        (bordered_col_last (by dsimp only; omega))
        (bordered_row_last (by dsimp only; omega)) (bordered_row_last (by dsimp only; omega))
    exact hwin.symm ▸ hmem

open Classical in
/-- Helper: top and bottom border-edge windows of the decoded picture lie in `T.tiles`. -/
private theorem mem_tiles_horizEdges (T : TilingSystem α Γ) {p : Picture α} (hp : p.IsNonempty)
    (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (e : Fin p.rows → Fin p.cols → Γ)
    (heR : ∀ (x : p.Pos) (γ : Γ), (![x] : Fin 1 → p.Pos) ∈ R γ → e x.row x.col = γ)
    (hE : letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.localEdges)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1))
    (hr : r.val = 0 ∨ r.val = p.rows) (hc1 : 0 < c.val) (hc2 : c.val < p.cols) :
    (Picture.mk p.rows p.cols e).window r c ∈ T.tiles := by
  let _ := T.finite; let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  dsimp only [localEdges] at hE
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf] at hE
  rcases hE with ⟨⟨⟨hET, hEB⟩, _⟩, _⟩
  obtain ⟨hrpos, _⟩ := hp
  rcases hr with hr0 | hrm
  · let x₀ : p.Pos := ⟨⟨0, hrpos⟩, ⟨c.val - 1, by omega⟩⟩
    let x₁ : p.Pos := ⟨⟨0, hrpos⟩, ⟨c.val, by omega⟩⟩
    have h := (FO.realize_closeAll (Fin 2) _).1 hET ![x₀, x₁]
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isTop, FO.realize_rel₂,
      relMap_succColSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_varSym, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨g, hmem, hR0, hR1⟩ := h ⟨rfl, rfl, by dsimp [x₀, x₁]; omega⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨none, none, some (g 0), some (g 1)⟩ :=
      window_eq (bordered_row_zero hr0) (bordered_row_zero hr0)
        (bordered_at_eq (by dsimp only [x₀]; omega) (by dsimp only [x₀]; omega) (heR x₀ (g 0) hR0))
        (bordered_at_eq (by dsimp only [x₁]; omega) rfl (heR x₁ (g 1) hR1))
    exact hwin.symm ▸ hmem
  · let x₀ : p.Pos := ⟨⟨p.rows - 1, by omega⟩, ⟨c.val - 1, by omega⟩⟩
    let x₁ : p.Pos := ⟨⟨p.rows - 1, by omega⟩, ⟨c.val, by omega⟩⟩
    have h := (FO.realize_closeAll (Fin 2) _).1 hEB ![x₀, x₁]
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isBottom, FO.realize_rel₂,
      relMap_succColSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_varSym, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨g, hmem, hR0, hR1⟩ := h ⟨by dsimp [x₀]; omega, rfl, by dsimp [x₀, x₁]; omega⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨some (g 0), some (g 1), none, none⟩ :=
      window_eq
        (bordered_at_eq (by dsimp only [x₀]; omega) (by dsimp only [x₀]; omega) (heR x₀ (g 0) hR0))
        (bordered_at_eq (by dsimp only [x₁]; omega) rfl (heR x₁ (g 1) hR1))
        (bordered_row_last (by dsimp only; omega)) (bordered_row_last (by dsimp only; omega))
    exact hwin.symm ▸ hmem

open Classical in
/-- Helper: left and right border-edge windows of the decoded picture lie in `T.tiles`. -/
private theorem mem_tiles_vertEdges (T : TilingSystem α Γ) {p : Picture α} (hp : p.IsNonempty)
    (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (e : Fin p.rows → Fin p.cols → Γ)
    (heR : ∀ (x : p.Pos) (γ : Γ), (![x] : Fin 1 → p.Pos) ∈ R γ → e x.row x.col = γ)
    (hE : letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.localEdges)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1))
    (hr1 : 0 < r.val) (hr2 : r.val < p.rows) (hc : c.val = 0 ∨ c.val = p.cols) :
    (Picture.mk p.rows p.cols e).window r c ∈ T.tiles := by
  let _ := T.finite; let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  dsimp only [localEdges] at hE
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf] at hE
  rcases hE with ⟨⟨_, hEL⟩, hER⟩
  obtain ⟨_, hcpos⟩ := hp
  rcases hc with hc0 | hcn
  · let x₀ : p.Pos := ⟨⟨r.val - 1, by omega⟩, ⟨0, hcpos⟩⟩
    let x₁ : p.Pos := ⟨⟨r.val, by omega⟩, ⟨0, hcpos⟩⟩
    have h := (FO.realize_closeAll (Fin 2) _).1 hEL ![x₀, x₁]
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isLeft, FO.realize_rel₂,
      relMap_succRowSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_varSym, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨g, hmem, hR0, hR1⟩ := h ⟨rfl, by dsimp [x₀, x₁]; omega, rfl⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨none, some (g 0), none, some (g 1)⟩ :=
      window_eq (bordered_col_zero hc0)
        (bordered_at_eq (by dsimp only [x₀]; omega) (by dsimp only [x₀]; omega) (heR x₀ (g 0) hR0))
        (bordered_col_zero hc0)
        (bordered_at_eq rfl (by dsimp only [x₁]; omega) (heR x₁ (g 1) hR1))
    exact hwin.symm ▸ hmem
  · let x₀ : p.Pos := ⟨⟨r.val - 1, by omega⟩, ⟨p.cols - 1, by omega⟩⟩
    let x₁ : p.Pos := ⟨⟨r.val, by omega⟩, ⟨p.cols - 1, by omega⟩⟩
    have h := (FO.realize_closeAll (Fin 2) _).1 hER ![x₀, x₁]
    simp only [Formula.realize_imp, Formula.realize_inf, realize_isRight, FO.realize_rel₂,
      relMap_succRowSym, realize_finOr, Finset.mem_filter, Finset.mem_univ, true_and,
      FO.realize_rel₁, relMap_varSym, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨g, hmem, hR0, hR1⟩ := h ⟨by dsimp [x₀]; omega, by dsimp [x₀, x₁]; omega, rfl⟩
    have hwin : (Picture.mk p.rows p.cols e).window r c = ⟨some (g 0), none, some (g 1), none⟩ :=
      window_eq
        (bordered_at_eq (by dsimp only [x₀]; omega) (by dsimp only [x₀]; omega) (heR x₀ (g 0) hR0))
        (bordered_col_last (by dsimp only; omega))
        (bordered_at_eq rfl (by dsimp only [x₁]; omega) (heR x₁ (g 1) hR1))
        (bordered_col_last (by dsimp only; omega))
    exact hwin.symm ▸ hmem

open Classical in
/-- Helper: interior `2 × 2` windows of the decoded picture lie in `T.tiles`. -/
private theorem mem_tiles_interior (T : TilingSystem α Γ) {p : Picture α}
    (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (e : Fin p.rows → Fin p.cols → Γ)
    (heR : ∀ (x : p.Pos) (γ : Γ), (![x] : Fin 1 → p.Pos) ∈ R γ → e x.row x.col = γ)
    (hI : letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.localInterior)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1))
    (hr1 : 0 < r.val) (hr2 : r.val < p.rows) (hc1 : 0 < c.val) (hc2 : c.val < p.cols) :
    (Picture.mk p.rows p.cols e).window r c ∈ T.tiles := by
  let _ := T.finite; let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  dsimp only [localInterior] at hI
  let x₀ : p.Pos := ⟨⟨r.val - 1, by omega⟩, ⟨c.val - 1, by omega⟩⟩
  let x₁ : p.Pos := ⟨⟨r.val - 1, by omega⟩, ⟨c.val, by omega⟩⟩
  let x₂ : p.Pos := ⟨⟨r.val, by omega⟩, ⟨c.val - 1, by omega⟩⟩
  let x₃ : p.Pos := ⟨⟨r.val, by omega⟩, ⟨c.val, by omega⟩⟩
  have h := (FO.realize_closeAll (Fin 4) _).1 hI ![x₀, x₁, x₂, x₃]
  simp only [Formula.realize_imp, Formula.realize_inf, FO.realize_rel₂,
    relMap_succColSym, relMap_succRowSym, realize_finOr, Finset.mem_filter, Finset.mem_univ,
    true_and, FO.realize_rel₁, relMap_varSym, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  obtain ⟨g, hmem, ⟨⟨⟨hR0, hR1⟩, hR2⟩, hR3⟩⟩ :=
    h ⟨⟨⟨rfl, by dsimp [x₀, x₁]; omega⟩, ⟨by dsimp [x₀, x₂]; omega, rfl⟩⟩,
      ⟨rfl, by dsimp [x₂, x₃]; omega⟩⟩
  have hwin : (Picture.mk p.rows p.cols e).window r c =
      ⟨some (g 0), some (g 1), some (g 2), some (g 3)⟩ :=
    window_eq
      (bordered_at_eq (by dsimp only [x₀]; omega) (by dsimp only [x₀]; omega) (heR x₀ (g 0) hR0))
      (bordered_at_eq (by dsimp only [x₁]; omega) rfl (heR x₁ (g 1) hR1))
      (bordered_at_eq rfl (by dsimp only [x₂]; omega) (heR x₂ (g 2) hR2))
      (bordered_at_eq rfl rfl (heR x₃ (g 3) hR3))
  exact hwin.symm ▸ hmem

open Classical in
/-- Helper: any unary relation assignment satisfying `T.localMatrix` on a nonempty picture `p`
yields a valid local lift `q : Picture Γ` projecting to `p`. -/
private theorem mem_language_of_realize_localMatrix (T : TilingSystem α Γ) {p : Picture α}
    (hp : p.IsNonempty) (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (hmat : letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.localMatrix) :
    p ∈ T.language := by
  let _ := T.finite; let _ := Fintype.ofFinite Γ
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  dsimp only [localMatrix] at hmat
  rw [Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_inf] at hmat
  rcases hmat with ⟨⟨⟨hPP, hC⟩, hE⟩, hI⟩
  dsimp only [localPartProj] at hPP
  rw [Sentence.realize_inf] at hPP
  rcases hPP with ⟨hpart, hproj⟩
  have hex : ∀ x : p.Pos, ∃ γ : Γ, (![x] : Fin 1 → p.Pos) ∈ R γ := by
    intro x
    have hx := (FO.realize_closeAll (Fin 1) _).1 hpart (fun _ => x)
    rw [Formula.realize_inf, realize_finOr] at hx
    obtain ⟨γ, _, hγ⟩ := hx.1
    exact ⟨γ, (FO.realize_rel₁ _ _ _).1 hγ⟩
  have huniq : ∀ (x : p.Pos) (γ₁ γ₂ : Γ),
      (![x] : Fin 1 → p.Pos) ∈ R γ₁ → (![x] : Fin 1 → p.Pos) ∈ R γ₂ → γ₁ = γ₂ := by
    intro x γ₁ γ₂ h1 h2
    by_contra hne
    have hx := (FO.realize_closeAll (Fin 1) _).1 hpart (fun _ => x)
    rw [Formula.realize_inf, realize_finAnd] at hx
    have hx1 := hx.2 γ₁ (Finset.mem_univ _)
    rw [realize_finAnd] at hx1
    have hx2 := hx1 γ₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hne⟩)
    simp only [Formula.realize_not, Formula.realize_inf, FO.realize_rel₁, relMap_varSym] at hx2
    exact hx2 ⟨h1, h2⟩
  let e : Fin p.rows → Fin p.cols → Γ := fun r c => (hex ⟨r, c⟩).choose
  have heR : ∀ (x : p.Pos) (γ : Γ), (![x] : Fin 1 → p.Pos) ∈ R γ → e x.row x.col = γ :=
    fun x γ hγ => huniq x _ γ (hex x).choose_spec hγ
  have hmap : (Picture.mk p.rows p.cols e).map T.proj = p := by
    refine Picture.ext rfl rfl fun r c => ?_
    have hp' := (FO.realize_closeAll (Fin 1) _).1 hproj (fun _ => ⟨r, c⟩)
    rw [realize_finAnd] at hp'
    have hγ := hp' (e r c) (Finset.mem_univ _)
    simp only [Formula.realize_imp, FO.realize_rel₁, relMap_varSym, relMap_labelSym] at hγ
    exact (hγ (hex ⟨r, c⟩).choose_spec).symm
  refine ⟨Picture.mk p.rows p.cols e, fun r c => ?_, hmap⟩
  have hrlt : r.val < p.rows + 1 := r.isLt
  have hclt : c.val < p.cols + 1 := c.isLt
  by_cases hrb : r.val = 0 ∨ r.val = p.rows
  · by_cases hcb : c.val = 0 ∨ c.val = p.cols
    · exact T.mem_tiles_corners hp R e heR hC r c hrb hcb
    · exact T.mem_tiles_horizEdges hp R e heR hE r c hrb (by omega) (by omega)
  · by_cases hcb : c.val = 0 ∨ c.val = p.cols
    · exact T.mem_tiles_vertEdges hp R e heR hE r c (by omega) (by omega) hcb
    · exact T.mem_tiles_interior R e heR hI r c (by omega) (by omega) (by omega) (by omega)

/-- `T.toESO` holds on `p.Pos` if and only if `p ∈ T.language`. -/
theorem realize_toESO (T : TilingSystem α Γ) (p : Picture α) :
    T.toESO.Realize p.Pos ↔ p ∈ T.language := by
  change (∃ R : ∀ _ : Γ, Set (Fin 1 → p.Pos),
      letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
      p.Pos ⊨ T.toESOMatrix) ↔ p ∈ T.language
  have hne : ∀ (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)),
      (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
        p.Pos ⊨ (FO.closeEx (Fin 1) (FO.varEq (L := extLang α Γ) 0 0))) ↔ p.IsNonempty := by
    intro R
    let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
    rw [FO.realize_closeEx]
    simp only [FO.realize_varEq, ← nonempty_pos_iff]
    exact ⟨fun ⟨f, _⟩ => ⟨f 0⟩, fun ⟨x⟩ => ⟨fun _ => x, trivial⟩⟩
  by_cases hp : p.IsNonempty
  · constructor
    · rintro ⟨R, hR⟩
      let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
      have hmat : p.Pos ⊨ T.localMatrix := by
        dsimp only [toESOMatrix] at hR
        split_ifs at hR with hall
        · rcases (Sentence.realize_sup p.Pos).1 hR with hemp | hpos
          · exact absurd ((hne R).2 hp) ((Sentence.realize_not p.Pos).1 hemp)
          · exact ((Sentence.realize_inf p.Pos).1 hpos).2
        · exact ((Sentence.realize_inf p.Pos).1 hR).2
      exact T.mem_language_of_realize_localMatrix hp R hmat
    · rintro ⟨q, hloc, hmap⟩
      let R : ∀ _ : Γ, Set (Fin 1 → p.Pos) := fun γ =>
        {t | q.entry (Fin.cast (congrArg Picture.rows hmap).symm (t 0).row)
          (Fin.cast (congrArg Picture.cols hmap).symm (t 0).col) = γ}
      refine ⟨R, ?_⟩
      let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
      have hmat := T.realize_localMatrix_of_local hloc hmap
      dsimp only [toESOMatrix]
      split_ifs with hall
      · exact (Sentence.realize_sup p.Pos).2
          (Or.inr ((Sentence.realize_inf p.Pos).2 ⟨(hne R).2 hp, hmat⟩))
      · exact (Sentence.realize_inf p.Pos).2 ⟨(hne R).2 hp, hmat⟩
  · rw [T.mem_language_of_not_isNonempty hp]
    constructor
    · rintro ⟨R, hR⟩
      let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
      dsimp only [toESOMatrix] at hR
      split_ifs at hR with hall
      · exact hall
      · exact absurd ((hne R).1 ((Sentence.realize_inf p.Pos).1 hR).1) hp
    · intro hall
      let R : ∀ _ : Γ, Set (Fin 1 → p.Pos) := fun _ => ∅
      refine ⟨R, ?_⟩
      let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
      dsimp only [toESOMatrix]
      simp only [hall, ↓reduceIte]
      exact (Sentence.realize_sup p.Pos).2
        (Or.inl ((Sentence.realize_not p.Pos).2 fun h => hp ((hne R).1 h)))

end ToESO

end TilingSystem

/-- **Tiling-recognizable picture languages are existential MSO-definable** (`REC ⊆ EMSO`, first
direction of [GiammarresiRestivo1997, Theorem 8.2]). Note that finiteness of the external alphabet
`Σ` is not needed for this direction. -/
theorem IsRecognizable.emsoDefinable {L : Set (Picture α)} (hL : IsRecognizable L) :
    EMSODefinable L := by
  obtain ⟨Γ, T, rfl⟩ := hL
  exact ⟨T.toESO, T.isMonadic_toESO, fun p => (T.realize_toESO p).symm⟩

end Cslib.Picture
