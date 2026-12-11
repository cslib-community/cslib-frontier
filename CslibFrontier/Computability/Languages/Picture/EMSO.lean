/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Logic
import CslibFrontier.Logics.FirstOrder.Locality.ThresholdHanf
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Tactic.FinCases

/-!
# Tiling-recognizable picture languages equal existential MSO (`REC = EMSO`)

This module completes the proof of the Giammarresi–Restivo–Seibert–Thomas theorem
[GiammarresiRestivo1997, §8.2, Theorem 8.2], [GiammarresiRestivoSeibertThomas1996]: over a finite
alphabet `Σ`, a picture language `L : Set (Picture Σ)` is recognizable by a tiling system (`REC`)
if and only if it is definable in existential monadic second-order logic (`EMSO`) over the picture
signature `{S₁, S₂, (P_a)_{a ∈ Σ}}`.

The `REC ⊆ EMSO` translation lives in `CslibFrontier.Computability.Languages.Picture.Logic`. This
module proves the converse `EMSO ⊆ REC` in three modular steps:

1. **Monadic ESO to first-order over an expanded alphabet:** given a monadic ESO sentence
   `Φ : ESO.Sentence (Picture.language Σ)`, each interpretation of its finitely many unary relation
   variables `Φ.Var` is folded into the expanded finite alphabet `Σ × (Φ.Var → Bool)`, and
   `Φ.matrix` translates to a pure first-order sentence `ψ` over `Picture.language (Σ × (Φ.Var →
   Bool))` whose language projects along `Prod.fst` onto the language of `Φ`.
2. **Threshold Hanf locality on finite rectangles:** for a first-order sentence `ψ` of quantifier
   rank `n`, set radius `R = (3 ^ n - 1) / 2`, ball bound `B = (4 * R + 3) ^ 2`, and threshold
   `t = n * B + 1`. Two positions with identical `(2 * R + 1) × (2 * R + 1)` bordered square views
   (`Picture.view p R x`) have isomorphic radius-`R` Gaifman neighborhoods. Hence, by
   `Cslib.Logic.FO.Locality.ThresholdHanf.realize_sentence_iff`, satisfaction of `ψ` on a nonempty
   picture depends solely on its threshold-`t` window-count profile `Picture.profile p R t`.
3. **Local window propagation and 2D prefix-sum tiling system:** a finite tiling system annotates
   each grid cell with its `(2 * R + 1) × (2 * R + 1)` view, its left-to-right row prefix profile,
   and its top-to-bottom rectangular prefix profile (using capped addition `min (a + b) t`). All
   propagation and border checks are local `2 × 2` tile constraints, and the bottom-right corner
   tile checks whether the resulting total profile belongs to the accepting profiles of `ψ`.
   Zero-dimension pictures are handled cleanly via `Picture.IsRecognizable.of_eq_on_isNonempty`.

Both translations are exercised at the end of the file on the concrete `2 × 2` checkerboard
singleton language `{checker2x2}` (with positive, negative, `1 × 1`, and zero-dimension witnesses).

## Main definitions

* `Cslib.Picture.Window`, `Cslib.Picture.view`: `(2 * R + 1) × (2 * R + 1)` bordered square views.
* `Cslib.Picture.Profile`, `Cslib.Picture.profile`: threshold-`t` count profiles of radius-`R`
  views.

## Main results

* `Cslib.Picture.FODefinable.isRecognizable`: every first-order definable picture language over a
  finite alphabet is tiling-recognizable.
* `Cslib.Picture.EMSODefinable.isRecognizable`: every existential MSO-definable picture language
  over a finite alphabet is tiling-recognizable (`EMSO ⊆ REC`).
* `Cslib.Picture.isRecognizable_iff_emsoDefinable`: **Giammarresi–Restivo–Seibert–Thomas
  theorem (`REC = EMSO`)** ([GiammarresiRestivo1997, §8.2, Theorem 8.2]).

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §8.2,
  Theorem 8.2
* [D. Giammarresi, A. Restivo, S. Seibert, and W. Thomas, *Monadic Second-Order Logic over
  Rectangular Pictures and Recognizability by Tiling Systems*][GiammarresiRestivoSeibertThomas1996]
-/

public section

universe u

open FirstOrder Language Structure Cslib.Logic

namespace Cslib.Picture

/-! ### Step 1: Translating monadic ESO to FO over an expanded alphabet -/

section ExpandMonadic

variable {α : Type u}

/-- Disjunction of a list of bounded formulas. -/
private def bfOrList {L : FirstOrder.Language.{0, u}} {k : ℕ} :
    List (L.BoundedFormula Empty k) → L.BoundedFormula Empty k
  | [] => ⊥
  | φ :: l => φ ⊔ bfOrList l

private theorem realize_bfOrList {L : FirstOrder.Language.{0, u}} {M : Type*} [L.Structure M]
    {k : ℕ} (xs : Fin k → M) (l : List (L.BoundedFormula Empty k)) :
    (bfOrList l).Realize default xs ↔ ∃ φ ∈ l, φ.Realize default xs := by
  induction l with
  | nil => simp [bfOrList]
  | cons φ l ih => simp [bfOrList, ih]

/-- Relabel terms from `(Picture.language α).sum (ESO.varLanguage arity)` into
`Picture.language (α × (ι → Bool))` (both languages are relational, so every term is a variable). -/
private def expandTerm {ι : Type} {arity : ι → ℕ} {β : Type*} :
    ((Picture.language α).sum (ESO.varLanguage arity)).Term β →
      (Picture.language (α × (ι → Bool))).Term β
  | .var v => .var v
  | .func f _ => match f with
    | .inl f => PEmpty.elim f
    | .inr f => Empty.elim f

private theorem realize_expandTerm {ι : Type} {arity : ι → ℕ} {p : Picture (α × (ι → Bool))}
    (R : ∀ i : ι, Set (Fin (arity i) → (p.map Prod.fst).Pos)) {k : ℕ}
    (xs : Fin k → (p.map Prod.fst).Pos)
    (t : ((Picture.language α).sum (ESO.varLanguage arity)).Term (Empty ⊕ Fin k)) :
    letI := ESO.varLanguage.structure R
    let posMap : (p.map Prod.fst).Pos → p.Pos := fun x => ⟨x.row, x.col⟩
    (expandTerm t).realize (Sum.elim default (posMap ∘ xs)) =
      posMap (t.realize (Sum.elim default xs)) := by
  cases t with
  | var v => cases v with
    | inl e => exact Empty.elim e
    | inr j => rfl
  | func f _ => cases f with
    | inl f => exact PEmpty.elim f
    | inr f => exact Empty.elim f

open Classical in
/-- Translate a first-order formula over `(Picture.language α).sum (ESO.varLanguage Φ.arity)`
(for a monadic `Φ`) into a first-order formula over `Picture.language (α × (Φ.Var → Bool))`. -/
private noncomputable def expandFormula [Finite α] {Φ : ESO.Sentence (Picture.language α)}
    (hmon : Φ.IsMonadic) :
    {k : ℕ} → ((Picture.language α).sum (ESO.varLanguage Φ.arity)).BoundedFormula Empty k →
      (Picture.language (α × (Φ.Var → Bool))).BoundedFormula Empty k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (expandTerm t₁) (expandTerm t₂)
  | _, .rel r ts =>
    let _ := Fintype.ofFinite α
    let _ := Fintype.ofFinite Φ.Var
    match r with
    | .inl (.label a) =>
      bfOrList ((Finset.univ : Finset (Φ.Var → Bool)).toList.map fun f =>
        .rel (.label (a, f)) fun i => expandTerm (ts i))
    | .inl .succRow => .rel .succRow fun i => expandTerm (ts i)
    | .inl .succCol => .rel .succCol fun i => expandTerm (ts i)
    | .inr ⟨v, hv⟩ =>
      have hpos : 0 < _ := by rw [← hv, hmon v]; omega
      bfOrList (((Finset.univ : Finset (α × (Φ.Var → Bool))).filter fun af =>
        af.2 v = true).toList.map fun af =>
          .rel (.label af) fun _ => expandTerm (ts ⟨0, hpos⟩))
  | _, .imp φ ψ => .imp (expandFormula hmon φ) (expandFormula hmon ψ)
  | _, .all φ => .all (expandFormula hmon φ)

private theorem realize_expandFormula [Finite α] {Φ : ESO.Sentence (Picture.language α)}
    (hmon : Φ.IsMonadic) (q : Picture (α × (Φ.Var → Bool))) :
    let p := q.map Prod.fst
    let R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → p.Pos) := fun i =>
      {t | (q.entry (t ⟨0, by rw [hmon i]; omega⟩).row (t ⟨0, by rw [hmon i]; omega⟩).col).2 i =
        true}
    let posMap : p.Pos → q.Pos := fun x => ⟨x.row, x.col⟩
    ∀ {k : ℕ} (φ : ((Picture.language α).sum (ESO.varLanguage Φ.arity)).BoundedFormula Empty k)
      (xs : Fin k → p.Pos),
      (expandFormula hmon φ).Realize default (posMap ∘ xs) ↔
        (letI := ESO.varLanguage.structure R; φ.Realize default xs) := by
  intro p R posMap k φ
  have hposInj : Function.Injective posMap := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    cases h
    rfl
  induction φ with
  | falsum => intro xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    let _ := ESO.varLanguage.structure R
    change (expandTerm t₁).realize (Sum.elim default (posMap ∘ xs)) =
        (expandTerm t₂).realize (Sum.elim default (posMap ∘ xs)) ↔
        t₁.realize (Sum.elim default xs) = t₂.realize (Sum.elim default xs)
    rw [realize_expandTerm R xs, realize_expandTerm R xs]
    exact hposInj.eq_iff
  | @rel k l r ts =>
    intro xs
    let _ := ESO.varLanguage.structure R
    cases r with
    | inl r =>
      cases r with
      | label a =>
        dsimp only [expandFormula]
        rw [realize_bfOrList]
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        have ht0 := realize_expandTerm R xs (ts 0)
        constructor
        · rintro ⟨_, ⟨f, rfl⟩, hf⟩
          change q.entry ((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).row
            ((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).col = (a, f) at hf
          rw [ht0] at hf
          exact congrArg Prod.fst hf
        · intro h
          change (q.entry ((ts 0).realize (Sum.elim default xs)).row
            ((ts 0).realize (Sum.elim default xs)).col).1 = a at h
          refine ⟨_, ⟨(q.entry ((ts 0).realize (Sum.elim default xs)).row
            ((ts 0).realize (Sum.elim default xs)).col).2, rfl⟩, ?_⟩
          change q.entry ((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).row
            ((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).col = _
          rw [ht0]
          exact Prod.ext h rfl
      | succRow =>
        dsimp only [expandFormula]
        change (((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).row.val + 1 =
            ((expandTerm (ts 1)).realize (Sum.elim default (posMap ∘ xs))).row.val ∧
            ((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).col =
            ((expandTerm (ts 1)).realize (Sum.elim default (posMap ∘ xs))).col) ↔
          (((ts 0).realize (Sum.elim default xs)).row.val + 1 =
            ((ts 1).realize (Sum.elim default xs)).row.val ∧
            ((ts 0).realize (Sum.elim default xs)).col =
            ((ts 1).realize (Sum.elim default xs)).col)
        rw [realize_expandTerm R xs, realize_expandTerm R xs]
        rfl
      | succCol =>
        dsimp only [expandFormula]
        change (((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).row =
            ((expandTerm (ts 1)).realize (Sum.elim default (posMap ∘ xs))).row ∧
            ((expandTerm (ts 0)).realize (Sum.elim default (posMap ∘ xs))).col.val + 1 =
            ((expandTerm (ts 1)).realize (Sum.elim default (posMap ∘ xs))).col.val) ↔
          (((ts 0).realize (Sum.elim default xs)).row =
            ((ts 1).realize (Sum.elim default xs)).row ∧
            ((ts 0).realize (Sum.elim default xs)).col.val + 1 =
            ((ts 1).realize (Sum.elim default xs)).col.val)
        rw [realize_expandTerm R xs, realize_expandTerm R xs]
        rfl
    | inr r =>
      rcases r with ⟨v, hv⟩
      have hpos : 0 < l := by rw [← hv, hmon v]; omega
      dsimp only [expandFormula]
      rw [realize_bfOrList]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht0 := realize_expandTerm R xs (ts ⟨0, hpos⟩)
      have hidx : Fin.cast hv ⟨0, by rw [hmon v]; omega⟩ = (⟨0, hpos⟩ : Fin l) := rfl
      constructor
      · rintro ⟨_, ⟨af, haf, rfl⟩, hrel⟩
        change q.entry ((expandTerm (ts ⟨0, hpos⟩)).realize (Sum.elim default (posMap ∘ xs))).row
          ((expandTerm (ts ⟨0, hpos⟩)).realize (Sum.elim default (posMap ∘ xs))).col = af at hrel
        rw [ht0] at hrel
        change (q.entry (((fun i => (ts i).realize (Sum.elim default xs))
            (Fin.cast hv ⟨0, by rw [hmon v]; omega⟩)).row)
          (((fun i => (ts i).realize (Sum.elim default xs))
            (Fin.cast hv ⟨0, by rw [hmon v]; omega⟩)).col)).2 v = true
        rw [hidx]
        simpa [posMap, hrel] using haf
      · intro hR
        let x := (ts ⟨0, hpos⟩).realize (Sum.elim default xs)
        have htrue : (q.entry x.row x.col).2 v = true := by
          change (q.entry (((fun i => (ts i).realize (Sum.elim default xs))
              (Fin.cast hv ⟨0, by rw [hmon v]; omega⟩)).row)
            (((fun i => (ts i).realize (Sum.elim default xs))
              (Fin.cast hv ⟨0, by rw [hmon v]; omega⟩)).col)).2 v = true at hR
          rw [hidx] at hR
          exact hR
        refine ⟨_, ⟨q.entry x.row x.col, htrue, rfl⟩, ?_⟩
        change q.entry ((expandTerm (ts ⟨0, hpos⟩)).realize (Sum.elim default (posMap ∘ xs))).row
          ((expandTerm (ts ⟨0, hpos⟩)).realize (Sum.elim default (posMap ∘ xs))).col =
          q.entry x.row x.col
        rw [ht0]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    let _ := ESO.varLanguage.structure R
    simp only [expandFormula, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
  | all φ ih =>
    intro xs
    let _ := ESO.varLanguage.structure R
    simp only [expandFormula, BoundedFormula.realize_all]
    constructor
    · intro h x
      have hx := h (posMap x)
      rw [← Fin.comp_snoc] at hx
      exact (ih (Fin.snoc xs x)).1 hx
    · intro h y
      let x : p.Pos := ⟨y.row, y.col⟩
      have hxy : posMap x = y := rfl
      rw [← hxy, ← Fin.comp_snoc]
      exact (ih (Fin.snoc xs x)).2 (h x)

/-- Every monadic ESO sentence over `Picture.language α` is the `Prod.fst`-projection of a
first-order sentence over `Picture.language (α × (Φ.Var → Bool))`. -/
private theorem exists_foSentence_map_fst [Finite α] (Φ : ESO.Sentence (Picture.language α))
    (hmon : Φ.IsMonadic) :
    ∃ ψ : (Picture.language (α × (Φ.Var → Bool))).Sentence,
      ∀ p : Picture α, Φ.Realize p.Pos ↔
        ∃ q : Picture (α × (Φ.Var → Bool)), q.Pos ⊨ ψ ∧ q.map Prod.fst = p := by
  refine ⟨expandFormula hmon Φ.matrix, fun p => ?_⟩
  constructor
  · rintro ⟨R, hR⟩
    classical
    cases p with
    | mk rows cols entry =>
      let q : Picture (α × (Φ.Var → Bool)) :=
        ⟨rows, cols, fun r c =>
          (entry r c, fun v => decide
            ((fun _ : Fin (Φ.arity v) => (⟨r, c⟩ : (Picture.mk rows cols entry).Pos)) ∈ R v))⟩
      refine ⟨q, ?_, rfl⟩
      have hEqR : (fun i : Φ.Var => {t : Fin (Φ.arity i) → (q.map Prod.fst).Pos |
          (q.entry (t ⟨0, by rw [hmon i]; omega⟩).row
            (t ⟨0, by rw [hmon i]; omega⟩).col).2 i = true}) = R := by
        funext i
        ext t
        have hsub : Subsingleton (Fin (Φ.arity i)) := by rw [hmon i]; infer_instance
        have ht : t = fun _ => t ⟨0, by rw [hmon i]; omega⟩ := funext fun j =>
          congrArg t (Subsingleton.elim j _)
        conv_rhs => rw [ht]
        simp only [Set.mem_ofPred_eq, q, decide_eq_true_eq]
        rfl
      have hmain := realize_expandFormula hmon q Φ.matrix Fin.elim0
      rw [Subsingleton.elim ((fun x : (q.map Prod.fst).Pos => (⟨x.row, x.col⟩ : q.Pos)) ∘ Fin.elim0)
        Fin.elim0] at hmain
      refine hmain.2 ?_
      rw [hEqR]
      exact hR
  · rintro ⟨q, hq, rfl⟩
    have hmain := realize_expandFormula hmon q Φ.matrix Fin.elim0
    rw [Subsingleton.elim ((fun x : (q.map Prod.fst).Pos => (⟨x.row, x.col⟩ : q.Pos)) ∘ Fin.elim0)
      Fin.elim0] at hmain
    exact ⟨_, hmain.1 hq⟩

end ExpandMonadic

/-! ### Step 2: Radius-`R` square views, `NbhdIso`, and threshold profiles -/

section ViewsAndProfiles

variable {α : Type u}

/-- A `(2 * R + 1) × (2 * R + 1)` bordered square view centered at `(R, R)`. -/
abbrev Window (α : Type u) (R : ℕ) : Type u :=
  Fin (2 * R + 1) → Fin (2 * R + 1) → Option α

/-- The `(2 * R + 1) × (2 * R + 1)` bordered view around position `x` in `p`: entry `(dr, dc)`
reads `(x.row + dr - R, x.col + dc - R)` when in bounds, and `none` (`#`) outside the picture. -/
@[expose] def view (p : Picture α) (R : ℕ) (x : p.Pos) : Window α R :=
  fun dr dc =>
    if h : R ≤ x.row.val + dr.val ∧ x.row.val + dr.val < p.rows + R ∧
        R ≤ x.col.val + dc.val ∧ x.col.val + dc.val < p.cols + R then
      some (p.entry ⟨x.row.val + dr.val - R, by omega⟩ ⟨x.col.val + dc.val - R, by omega⟩)
    else
      none

private theorem view_center (p : Picture α) (R : ℕ) (x : p.Pos) :
    p.view R x ⟨R, by omega⟩ ⟨R, by omega⟩ = some (p.entry x.row x.col) := by
  have hr := x.row.isLt
  have hc := x.col.isLt
  unfold view
  split_ifs with h
  · congr 1
    congr 1 <;> exact Fin.ext (by dsimp only; omega)
  · exfalso; apply h; dsimp only; omega

private theorem view_top_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.row.val = 0)
    (dr dc : Fin (2 * R + 1)) (hdr : dr.val < R) : p.view R x dr dc = none := by
  unfold view; split_ifs; · omega
  · rfl

private theorem view_bottom_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.row.val + 1 = p.rows)
    (dr dc : Fin (2 * R + 1)) (hdr : R < dr.val) : p.view R x dr dc = none := by
  unfold view; split_ifs; · omega
  · rfl

private theorem view_left_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.col.val = 0)
    (dr dc : Fin (2 * R + 1)) (hdc : dc.val < R) : p.view R x dr dc = none := by
  unfold view; split_ifs; · omega
  · rfl

private theorem view_right_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.col.val + 1 = p.cols)
    (dr dc : Fin (2 * R + 1)) (hdc : R < dc.val) : p.view R x dr dc = none := by
  unfold view; split_ifs; · omega
  · rfl

private theorem view_shift_row (p : Picture α) (R : ℕ) {x₁ x₂ : p.Pos}
    (hr : x₁.row.val + 1 = x₂.row.val) (hc : x₁.col = x₂.col)
    (dr : Fin (2 * R)) (dc : Fin (2 * R + 1)) :
    p.view R x₁ ⟨dr.val + 1, by omega⟩ dc = p.view R x₂ ⟨dr.val, by omega⟩ dc := by
  unfold view
  split_ifs with h1 h2 h2
  · congr 1
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by have := congrArg Fin.val hc; dsimp only; omega)
  · exfalso; apply h2; rw [← hc]; dsimp only at h1 ⊢; omega
  · exfalso; apply h1; rw [hc]; dsimp only at h2 ⊢; omega
  · rfl

private theorem view_shift_col (p : Picture α) (R : ℕ) {x₁ x₂ : p.Pos}
    (hr : x₁.row = x₂.row) (hc : x₁.col.val + 1 = x₂.col.val)
    (dr : Fin (2 * R + 1)) (dc : Fin (2 * R)) :
    p.view R x₁ dr ⟨dc.val + 1, by omega⟩ = p.view R x₂ dr ⟨dc.val, by omega⟩ := by
  unfold view
  split_ifs with h1 h2 h2
  · congr 1
    congr 1
    · exact Fin.ext (by have := congrArg Fin.val hr; dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
  · exfalso; apply h2; rw [← hr]; dsimp only at h1 ⊢; omega
  · exfalso; apply h1; rw [hr]; dsimp only at h2 ⊢; omega
  · rfl

/-- Translating a position `u` within Manhattan distance `R` of `x₁` across equal radius-`R` views
gives a corresponding position `w` in `p₂` with matching relative offset and label. -/
private theorem exists_shiftPos {p₁ p₂ : Picture α} {R : ℕ} {x₁ : p₁.Pos} {x₂ : p₂.Pos}
    (hv : p₁.view R x₁ = p₂.view R x₂) (u : p₁.Pos) (hman : manhattan x₁ u ≤ R) :
    ∃ w : p₂.Pos,
      w.row.val + x₁.row.val = x₂.row.val + u.row.val ∧
      w.col.val + x₁.col.val = x₂.col.val + u.col.val ∧
      p₁.entry u.row u.col = p₂.entry w.row w.col := by
  have hdr : u.row.val + R - x₁.row.val < 2 * R + 1 := by simp [manhattan] at hman; omega
  have hdc : u.col.val + R - x₁.col.val < 2 * R + 1 := by simp [manhattan] at hman; omega
  have heq := congrFun (congrFun hv ⟨u.row.val + R - x₁.row.val, hdr⟩)
    ⟨u.col.val + R - x₁.col.val, hdc⟩
  have hv1 : p₁.view R x₁ ⟨u.row.val + R - x₁.row.val, hdr⟩
      ⟨u.col.val + R - x₁.col.val, hdc⟩ = some (p₁.entry u.row u.col) := by
    unfold view
    split_ifs with h1
    · congr 1
      congr 1 <;> exact Fin.ext (by dsimp only; simp [manhattan] at hman; omega)
    · exfalso; apply h1
      have := u.row.isLt; have := u.col.isLt; simp [manhattan] at hman; dsimp only; omega
  rw [hv1] at heq
  unfold view at heq
  split_ifs at heq with h2
  exact ⟨⟨⟨x₂.row.val + (u.row.val + R - x₁.row.val) - R, by dsimp only at h2; omega⟩,
    ⟨x₂.col.val + (u.col.val + R - x₁.col.val) - R, by dsimp only at h2; omega⟩⟩,
    by dsimp only at h2 ⊢; simp [manhattan] at hman; omega,
    by dsimp only at h2 ⊢; simp [manhattan] at hman; omega, Option.some.inj heq⟩

/-- Equal radius-`R` square views imply isomorphic radius-`R` Gaifman neighborhoods. -/
private theorem nbhdIso_of_view_eq {p₁ p₂ : Picture α} {R : ℕ} {x₁ : p₁.Pos} {x₂ : p₂.Pos}
    (hv : p₁.view R x₁ = p₂.view R x₂) :
    FO.Locality.NbhdIso (Picture.language α) R (fun _ : Fin 1 => x₁) (fun _ : Fin 1 => x₂) := by
  classical
  let h : p₁.Pos → p₂.Pos := fun u =>
    if hu : manhattan x₁ u ≤ R then (exists_shiftPos hv u hu).choose else x₂
  have hspec : ∀ u (hu : manhattan x₁ u ≤ R),
      (h u).row.val + x₁.row.val = x₂.row.val + u.row.val ∧
      (h u).col.val + x₁.col.val = x₂.col.val + u.col.val ∧
      p₁.entry u.row u.col = p₂.entry (h u).row (h u).col := by
    intro u hu
    simp only [h, hu, ↓reduceDIte]
    exact (exists_shiftPos hv u hu).choose_spec
  have hmem : ∀ {p : Picture α} (x u : p.Pos),
      u ∈ FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) R ↔ manhattan x u ≤ R := by
    intro p x u
    rw [FO.Locality.mem_ball_const, edist_eq_manhattan]
    exact_mod_cast Iff.rfl
  refine FO.Locality.nbhdIso_iff.2 ⟨h, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro u hu
    have hm := (hmem x₁ u).1 hu
    obtain ⟨hr, hc, _⟩ := hspec u hm
    rw [hmem]
    simp only [manhattan] at hm ⊢
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨hr₁, hc₁, _⟩ := hspec u₁ ((hmem x₁ u₁).1 hu₁)
    obtain ⟨hr₂, hc₂, _⟩ := hspec u₂ ((hmem x₁ u₂).1 hu₂)
    rw [heq] at hr₁ hc₁
    cases u₁
    cases u₂
    congr 1 <;> exact Fin.ext (by dsimp only at hr₁ hc₁ hr₂ hc₂; omega)
  · intro w hw
    have hm := (hmem x₂ w).1 hw
    obtain ⟨u, hr, hc, _⟩ := exists_shiftPos hv.symm w hm
    have hum : manhattan x₁ u ≤ R := by simp only [manhattan] at hm ⊢; omega
    obtain ⟨hr', hc', _⟩ := hspec u hum
    refine ⟨u, (hmem x₁ u).2 hum, ?_⟩
    generalize hz : h u = z
    rw [hz] at hr' hc'
    cases z
    cases w
    congr 1 <;> exact Fin.ext (by dsimp only at hr hr' hc hc'; omega)
  · intro _
    obtain ⟨hr, hc, _⟩ := hspec x₁ (by simp [manhattan])
    generalize hz : h x₁ = z
    rw [hz] at hr hc
    cases z
    cases x₂
    congr 1 <;> exact Fin.ext (by dsimp only at hr hc; omega)
  · intro l rel t ht
    cases rel with
    | label a =>
      obtain ⟨_, _, he⟩ := hspec (t 0) ((hmem x₁ (t 0)).1 (ht 0))
      simp only [relMap_label, Function.comp_apply, ← he]
    | succRow =>
      obtain ⟨hr₀, hc₀, _⟩ := hspec (t 0) ((hmem x₁ (t 0)).1 (ht 0))
      obtain ⟨hr₁, hc₁, _⟩ := hspec (t 1) ((hmem x₁ (t 1)).1 (ht 1))
      simp only [relMap_succRow, Function.comp_apply, Fin.ext_iff]
      omega
    | succCol =>
      obtain ⟨hr₀, hc₀, _⟩ := hspec (t 0) ((hmem x₁ (t 0)).1 (ht 0))
      obtain ⟨hr₁, hc₁, _⟩ := hspec (t 1) ((hmem x₁ (t 1)).1 (ht 1))
      simp only [relMap_succCol, Function.comp_apply, Fin.ext_iff]
      omega

/-- Threshold-`t` count profile of radius-`R` square views over alphabet `α`. -/
abbrev Profile (α : Type u) (R t : ℕ) : Type u :=
  Window α R → Fin (t + 1)

/-- The threshold-`t` window-count profile of a picture `p`: for each radius-`R` square view `w`,
records `min (#{x : p.Pos | p.view R x = w}) t`. -/
@[expose] noncomputable def profile (p : Picture α) (R t : ℕ) : Profile α R t :=
  fun w => ⟨min ({x : p.Pos | p.view R x = w}.ncard) t, by omega⟩

/-- Two nonempty pictures with equal threshold-`t` window profiles at radius `R` are
threshold-`t` Hanf-equivalent at radius `R`. -/
private theorem thresholdHanf_of_profile_eq [Finite α] {p₁ p₂ : Picture α}
    (hp₁ : p₁.IsNonempty) (hp₂ : p₂.IsNonempty) {R t : ℕ}
    (hprof : p₁.profile R t = p₂.profile R t) :
    FO.Locality.ThresholdHanf (Picture.language α) R t p₁.Pos p₂.Pos := by
  have : Nonempty p₁.Pos := (nonempty_pos_iff p₁).2 hp₁
  have : Nonempty p₂.Pos := (nonempty_pos_iff p₂).2 hp₂
  refine FO.Locality.ThresholdHanf.of_refinement (p₁.view R) (p₂.view R)
    (fun _ _ h => nbhdIso_of_view_eq h)
    (fun _ _ h => nbhdIso_of_view_eq h)
    (fun _ _ h => nbhdIso_of_view_eq h)
    (fun w => ?_)
  have hw := congrArg Fin.val (congrFun hprof w)
  simpa [profile] using hw

/-- Threshold Hanf invariance for pictures: satisfaction of a first-order sentence `ψ` of
quantifier rank `n` on a nonempty picture depends only on its threshold-`t` radius-`R` window
profile, where `R = (3 ^ n - 1) / 2` and `t = n * (4 * R + 3) ^ 2 + 1`. -/
private theorem realize_sentence_iff_of_profile_eq [Finite α]
    (ψ : (Picture.language α).Sentence) {p₁ p₂ : Picture α}
    (hp₁ : p₁.IsNonempty) (hp₂ : p₂.IsNonempty)
    (hprof : p₁.profile ((3 ^ FO.quantifierRank ψ - 1) / 2)
        (FO.quantifierRank ψ * (4 * ((3 ^ FO.quantifierRank ψ - 1) / 2) + 3) ^ 2 + 1) =
      p₂.profile ((3 ^ FO.quantifierRank ψ - 1) / 2)
        (FO.quantifierRank ψ * (4 * ((3 ^ FO.quantifierRank ψ - 1) / 2) + 3) ^ 2 + 1)) :
    p₁.Pos ⊨ ψ ↔ p₂.Pos ⊨ ψ := by
  have : Nonempty p₁.Pos := (nonempty_pos_iff p₁).2 hp₁
  have : Nonempty p₂.Pos := (nonempty_pos_iff p₂).2 hp₂
  set n := FO.quantifierRank ψ
  set R := (3 ^ n - 1) / 2
  set B := (4 * R + 3) ^ 2
  set t := n * B + 1
  have hB1 : ∀ x : p₁.Pos,
      (FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) (2 * R + 1)).ncard ≤ B := by
    intro x
    simpa only [B, show 2 * (2 * R + 1) + 1 = 4 * R + 3 by omega] using
      ncard_ball_le p₁ x (2 * R + 1)
  have hB2 : ∀ y : p₂.Pos,
      (FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => y) (2 * R + 1)).ncard ≤ B := by
    intro y
    simpa only [B, show 2 * (2 * R + 1) + 1 = 4 * R + 3 by omega] using
      ncard_ball_le p₂ y (2 * R + 1)
  exact (thresholdHanf_of_profile_eq hp₁ hp₂ hprof).realize_sentence_iff
    (fun R => by cases R) hB1 hB2 (by omega) le_rfl

end ViewsAndProfiles

/-! ### Step 3: Window-propagation and 2D prefix-sum tiling system (`FO ⊆ REC`) -/

section FOToRec

variable {α : Type u}

/-- Local cell annotation carrying the input letter, its radius-`R` square view, the left-to-right
row prefix profile, and the top-to-bottom rectangular prefix profile. -/
private structure Annot (α : Type u) (R t : ℕ) where
  letter : α
  cellView : Window α R
  rowSum : Profile α R t
  totSum : Profile α R t

private def Annot.equivProd (α : Type u) (R t : ℕ) :
    Annot α R t ≃ α × Window α R × Profile α R t × Profile α R t where
  toFun a := (a.letter, a.cellView, a.rowSum, a.totSum)
  invFun
    | (l, v, r, t) => ⟨l, v, r, t⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance [Finite α] (R t : ℕ) : Finite (Annot α R t) :=
  Finite.of_equiv _ (Annot.equivProd α R t).symm

/-- Pointwise capped addition on threshold-`t` profiles. -/
private def capAdd (t : ℕ) {R : ℕ} (μ₁ μ₂ : Profile α R t) : Profile α R t :=
  fun w => ⟨min ((μ₁ w).val + (μ₂ w).val) t, by omega⟩

open Classical in
/-- Singleton profile assigning count `min 1 t` to view `v` and `0` to all other views. -/
private noncomputable def unitProfile (R t : ℕ) (v : Window α R) : Profile α R t :=
  fun w => ⟨min (if v = w then 1 else 0) t, by omega⟩

/-- Running row prefix profile: counts occurrences of each view in row `r`, columns `0 .. c`. -/
private noncomputable def rowPrefixProfile (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (c : Fin p.cols) : Profile α R t :=
  fun w => ⟨min ({j : Fin p.cols | j.val ≤ c.val ∧ p.view R ⟨r, j⟩ = w}.ncard) t, by omega⟩

/-- Running rectangular prefix profile: counts occurrences of each view in rows `0 .. r` and
columns `0 .. c`. -/
private noncomputable def rectPrefixProfile (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (c : Fin p.cols) : Profile α R t :=
  fun w =>
    ⟨min ({x : p.Pos | x.row.val ≤ r.val ∧ x.col.val ≤ c.val ∧ p.view R x = w}.ncard) t, by omega⟩

private theorem rowPrefixProfile_zero (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (hc : 0 < p.cols) :
    rowPrefixProfile p R t r ⟨0, hc⟩ = unitProfile R t (p.view R ⟨r, ⟨0, hc⟩⟩) := by
  funext w
  apply Fin.ext
  dsimp only [rowPrefixProfile, unitProfile]
  congr 1
  by_cases hw : p.view R ⟨r, ⟨0, hc⟩⟩ = w
  · simp only [hw, ↓reduceIte]
    have hset : {j : Fin p.cols | j.val ≤ 0 ∧ p.view R ⟨r, j⟩ = w} = {⟨0, hc⟩} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hj0, _⟩
        exact Fin.ext (by dsimp only; omega)
      · rintro rfl
        exact ⟨le_rfl, hw⟩
    rw [hset, Set.ncard_singleton]
  · simp only [hw, ↓reduceIte]
    have hset : {j : Fin p.cols | j.val ≤ 0 ∧ p.view R ⟨r, j⟩ = w} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hj0, hjw⟩
      have h0 : j = ⟨0, hc⟩ := Fin.ext (by dsimp only; omega)
      subst h0
      exact hw hjw
    rw [hset, Set.ncard_empty]

private theorem rowPrefixProfile_succ (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (c : ℕ) (hc : c + 1 < p.cols) :
    rowPrefixProfile p R t r ⟨c + 1, hc⟩ =
      capAdd t (rowPrefixProfile p R t r ⟨c, by omega⟩)
        (unitProfile R t (p.view R ⟨r, ⟨c + 1, hc⟩⟩)) := by
  funext w
  apply Fin.ext
  dsimp only [rowPrefixProfile, capAdd, unitProfile]
  set S₁ : Set (Fin p.cols) := {j | j.val ≤ c ∧ p.view R ⟨r, j⟩ = w}
  set S₂ : Set (Fin p.cols) := {j | j.val = c + 1 ∧ p.view R ⟨r, j⟩ = w}
  have hunion : {j : Fin p.cols | j.val ≤ c + 1 ∧ p.view R ⟨r, j⟩ = w} = S₁ ∪ S₂ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨heq, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun j h1 h2 => by
    simp only [Set.mem_ofPred_eq, S₁, S₂] at h1 h2; omega
  classical
  have hcard2 : S₂.ncard = if p.view R ⟨r, ⟨c + 1, hc⟩⟩ = w then 1 else 0 := by
    by_cases hw : p.view R ⟨r, ⟨c + 1, hc⟩⟩ = w
    · simp only [hw, ↓reduceIte]
      have : S₂ = {⟨c + 1, hc⟩} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, S₂]
        exact ⟨fun ⟨hj, _⟩ => Fin.ext hj, fun hj => ⟨congrArg Fin.val hj, hj ▸ hw⟩⟩
      rw [this, Set.ncard_singleton]
    · simp only [hw, ↓reduceIte]
      have : S₂ = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S₂]
        rintro ⟨hj, hjw⟩
        exact hw ((Fin.ext hj : j = ⟨c + 1, hc⟩) ▸ hjw)
      rw [this, Set.ncard_empty]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard2]
  simp only [Nat.min_def]
  split_ifs <;> omega

private theorem rectPrefixProfile_zero (p : Picture α) (R t : ℕ)
    (hr : 0 < p.rows) (c : Fin p.cols) :
    rectPrefixProfile p R t ⟨0, hr⟩ c = rowPrefixProfile p R t ⟨0, hr⟩ c := by
  funext w
  apply Fin.ext
  dsimp only [rectPrefixProfile, rowPrefixProfile]
  congr 1
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx1, hx2, hx3⟩ => ⟨x.col, hx2, by
        have hx' : x = ⟨⟨0, hr⟩, x.col⟩ := by
          cases x; congr 1; exact Fin.ext (by dsimp only at hx1 ⊢; omega)
        simpa [← hx'] using hx3⟩
      invFun := fun ⟨j, hj⟩ => ⟨⟨⟨0, hr⟩, j⟩, le_rfl, hj⟩
      left_inv := fun ⟨⟨r', c'⟩, hr', _, _⟩ => by
        apply Subtype.ext
        cases r'
        simp only [Pos.mk.injEq, Fin.mk.injEq, and_true]
        dsimp only at hr'
        omega
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem rectPrefixProfile_succ (p : Picture α) (R t : ℕ)
    (r : ℕ) (hr : r + 1 < p.rows) (c : Fin p.cols) :
    rectPrefixProfile p R t ⟨r + 1, hr⟩ c =
      capAdd t (rectPrefixProfile p R t ⟨r, by omega⟩ c)
        (rowPrefixProfile p R t ⟨r + 1, hr⟩ c) := by
  funext w
  apply Fin.ext
  dsimp only [rectPrefixProfile, capAdd, rowPrefixProfile]
  set S₁ : Set p.Pos := {x | x.row.val ≤ r ∧ x.col.val ≤ c.val ∧ p.view R x = w}
  set S₂ : Set p.Pos := {x | x.row.val = r + 1 ∧ x.col.val ≤ c.val ∧ p.view R x = w}
  have hunion : {x : p.Pos | x.row.val ≤ r + 1 ∧ x.col.val ≤ c.val ∧ p.view R x = w} = S₁ ∪ S₂ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl ⟨by omega, h2, h3⟩
      · exact Or.inr ⟨heq, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, h2, h3⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun x h1 h2 => by
    simp only [Set.mem_ofPred_eq, S₁, S₂] at h1 h2; omega
  have hcard2 : S₂.ncard =
      ({j : Fin p.cols | j.val ≤ c.val ∧ p.view R ⟨⟨r + 1, hr⟩, j⟩ = w}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx1, hx2, hx3⟩ => ⟨x.col, hx2, by
          have hx' : x = ⟨⟨r + 1, hr⟩, x.col⟩ := by cases x; congr 1; exact Fin.ext hx1
          simpa [← hx'] using hx3⟩
        invFun := fun ⟨j, hj⟩ => ⟨⟨⟨r + 1, hr⟩, j⟩, rfl, hj⟩
        left_inv := fun ⟨⟨r', c'⟩, hr', _, _⟩ => by
          apply Subtype.ext
          cases r'
          simp only [Pos.mk.injEq, Fin.mk.injEq, and_true]
          dsimp only at hr'
          exact hr'.symm
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard2]
  simp only [Nat.min_def]
  split_ifs <;> omega

private theorem rectPrefixProfile_last (p : Picture α) (R t : ℕ) (hp : p.IsNonempty) :
    rectPrefixProfile p R t ⟨p.rows - 1, by exact Nat.sub_lt hp.1 Nat.zero_lt_one⟩
      ⟨p.cols - 1, by exact Nat.sub_lt hp.2 Nat.zero_lt_one⟩ = p.profile R t := by
  obtain ⟨hrpos, hcpos⟩ := hp
  funext w
  apply Fin.ext
  dsimp only [rectPrefixProfile, profile]
  congr 2
  ext x
  have hr := x.row.isLt
  have hc := x.col.isLt
  simp only [Set.mem_ofPred_eq, show x.row.val ≤ p.rows - 1 by omega,
    show x.col.val ≤ p.cols - 1 by omega, true_and]

/-- Single-cell consistency: the center of `cellView` matches `letter`. -/
private def CellOk (R t : ℕ) (a : Annot α R t) : Prop :=
  a.cellView ⟨R, by omega⟩ ⟨R, by omega⟩ = some a.letter

/-- Top-border consistency when the cell above is `#`: upper view entries are `none` and
`totSum = rowSum`. -/
private def TopOk (R t : ℕ) (a : Annot α R t) : Prop :=
  (∀ dr dc : Fin (2 * R + 1), dr.val < R → a.cellView dr dc = none) ∧ a.totSum = a.rowSum

/-- Bottom-border consistency when the cell below is `#`: lower view entries are `none`. -/
private def BotOk (R t : ℕ) (a : Annot α R t) : Prop :=
  ∀ dr dc : Fin (2 * R + 1), R < dr.val → a.cellView dr dc = none

/-- Left-border consistency when the cell to the left is `#`: left view entries are `none` and
`rowSum` starts at `unitProfile`. -/
private def LeftOk (R t : ℕ) (a : Annot α R t) : Prop :=
  (∀ dr dc : Fin (2 * R + 1), dc.val < R → a.cellView dr dc = none) ∧
    a.rowSum = unitProfile R t a.cellView

/-- Right-border consistency when the cell to the right is `#`: right view entries are `none`. -/
private def RightOk (R t : ℕ) (a : Annot α R t) : Prop :=
  ∀ dr dc : Fin (2 * R + 1), R < dc.val → a.cellView dr dc = none

/-- Vertical adjacency consistency between cell `a` above and cell `b` below. -/
private def VertOk (R t : ℕ) (a b : Annot α R t) : Prop :=
  (∀ (dr : Fin (2 * R)) (dc : Fin (2 * R + 1)),
    a.cellView ⟨dr.val + 1, by omega⟩ dc = b.cellView ⟨dr.val, by omega⟩ dc) ∧
  b.totSum = capAdd t a.totSum b.rowSum

/-- Horizontal adjacency consistency between cell `a` on the left and cell `b` on the right. -/
private def HorizOk (R t : ℕ) (a b : Annot α R t) : Prop :=
  (∀ (dr : Fin (2 * R + 1)) (dc : Fin (2 * R)),
    a.cellView dr ⟨dc.val + 1, by omega⟩ = b.cellView dr ⟨dc.val, by omega⟩) ∧
  b.rowSum = capAdd t a.rowSum (unitProfile R t b.cellView)

/-- Named local `2 × 2` window constraint checking view propagation, 2D prefix sums, and acceptance
of the total profile at the bottom-right corner against `Accept : Set (Profile α R t)`. -/
private structure FOWindowOk (R t : ℕ) (Accept : Set (Profile α R t))
    (τ : Tile (Annot α R t)) : Prop where
  ne_allBorder : τ ≠ Tile.allBorder
  cell_tl : ∀ a, τ.topLeft = some a → CellOk R t a
  cell_tr : ∀ a, τ.topRight = some a → CellOk R t a
  cell_bl : ∀ a, τ.bottomLeft = some a → CellOk R t a
  cell_br : ∀ a, τ.bottomRight = some a → CellOk R t a
  top_l : ∀ a, τ.topLeft = none → τ.bottomLeft = some a → TopOk R t a
  top_r : ∀ a, τ.topRight = none → τ.bottomRight = some a → TopOk R t a
  bot_l : ∀ a, τ.topLeft = some a → τ.bottomLeft = none → BotOk R t a
  bot_r : ∀ a, τ.topRight = some a → τ.bottomRight = none → BotOk R t a
  left_t : ∀ a, τ.topLeft = none → τ.topRight = some a → LeftOk R t a
  left_b : ∀ a, τ.bottomLeft = none → τ.bottomRight = some a → LeftOk R t a
  right_t : ∀ a, τ.topLeft = some a → τ.topRight = none → RightOk R t a
  right_b : ∀ a, τ.bottomLeft = some a → τ.bottomRight = none → RightOk R t a
  vert_l : ∀ a b, τ.topLeft = some a → τ.bottomLeft = some b → VertOk R t a b
  vert_r : ∀ a b, τ.topRight = some a → τ.bottomRight = some b → VertOk R t a b
  horiz_t : ∀ a b, τ.topLeft = some a → τ.topRight = some b → HorizOk R t a b
  horiz_b : ∀ a b, τ.bottomLeft = some a → τ.bottomRight = some b → HorizOk R t a b
  accept_br : ∀ a, τ = ⟨some a, none, none, none⟩ → a.totSum ∈ Accept

/-- The local `2 × 2` tile set for `FO ⊆ REC`. -/
private def foTiles (R t : ℕ) (Accept : Set (Profile α R t)) : Set (Tile (Annot α R t)) :=
  {τ | FOWindowOk R t Accept τ}

private theorem bordered_at' {Γ : Type u} {q : Picture Γ}
    {r' : Fin (q.rows + 2)} {c' : Fin (q.cols + 2)} {r : Fin q.rows} {c : Fin q.cols}
    (hr : r'.val = r.val + 1) (hc : c'.val = c.val + 1) :
    q.bordered r' c' = some (q.entry r c) := by
  have hr' : r' = ⟨r.val + 1, by omega⟩ := Fin.ext hr
  have hc' : c' = ⟨c.val + 1, by omega⟩ := Fin.ext hc
  rw [hr', hc', bordered_interior]

private theorem window_eq' {Γ : Type u} {q : Picture Γ}
    {r : Fin (q.rows + 1)} {c : Fin (q.cols + 1)} {tl tr bl br : Option Γ}
    (htl : q.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = tl)
    (htr : q.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ = tr)
    (hbl : q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ = bl)
    (hbr : q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = br) :
    q.window r c = ⟨tl, tr, bl, br⟩ := by
  unfold window
  rw [htl, htr, hbl, hbr]

private theorem cellView_step_vert {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept)) {k : ℕ}
    (ih : ∀ (r : Fin q.rows) (c : Fin q.cols) (dr dc : Fin (2 * R + 1)),
      Int.natAbs ((dr.val : ℤ) - R) + Int.natAbs ((dc.val : ℤ) - R) = k →
      (q.entry r c).cellView dr dc = (q.map Annot.letter).view R ⟨r, c⟩ dr dc)
    (r : Fin q.rows) (c : Fin q.cols) (dr dc : Fin (2 * R + 1))
    (hk : Int.natAbs ((dr.val : ℤ) - R) + Int.natAbs ((dc.val : ℤ) - R) = k + 1)
    (hne : dr.val ≠ R) :
    (q.entry r c).cellView dr dc = (q.map Annot.letter).view R ⟨r, c⟩ dr dc := by
  by_cases hltR : dr.val < R
  · rcases Nat.eq_zero_or_pos r.val with hr0 | hrp
    · have hw := hloc ⟨0, by omega⟩ ⟨c.val, by omega⟩
      have hbr : (q.window ⟨0, by omega⟩ ⟨c.val, by omega⟩).bottomRight = some (q.entry r c) := by
        dsimp only [window]; exact bordered_at' (by dsimp only; omega) rfl
      have htop : TopOk R t (q.entry r c) :=
        hw.top_r _ (q.bordered_top ⟨c.val + 1, by omega⟩) hbr
      rw [htop.1 dr dc hltR, view_top_none (p := q.map Annot.letter) R ⟨r, c⟩ hr0 dr dc hltR]
    · let r' : Fin q.rows := ⟨r.val - 1, by omega⟩
      have hw := hloc ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
      have htr : (q.window ⟨r.val, by omega⟩ ⟨c.val, by omega⟩).topRight =
          some (q.entry r' c) := by
        dsimp only [window]; exact bordered_at' (r := r') (by dsimp only [r']; omega) rfl
      have hvert := hw.vert_r _ _ htr (q.bordered_interior r c)
      rw [← hvert.1 ⟨dr.val, by omega⟩ dc, ih r' c ⟨dr.val + 1, by omega⟩ dc (by dsimp only; omega)]
      exact view_shift_row (q.map Annot.letter) R (x₁ := ⟨r', c⟩) (x₂ := ⟨r, c⟩)
        (by dsimp [r']; omega) rfl ⟨dr.val, by omega⟩ dc
  · have hgtR : R < dr.val := by omega
    by_cases hlast : r.val + 1 = q.rows
    · have hw := hloc ⟨q.rows, by omega⟩ ⟨c.val, by omega⟩
      have htr : (q.window ⟨q.rows, by omega⟩ ⟨c.val, by omega⟩).topRight =
          some (q.entry r c) := by
        dsimp only [window]; exact bordered_at' (by dsimp only; omega) rfl
      have hbot : BotOk R t (q.entry r c) := hw.bot_r _ htr (q.bordered_bottom _)
      rw [hbot dr dc hgtR, view_bottom_none (p := q.map Annot.letter) R ⟨r, c⟩ hlast dr dc hgtR]
    · let r' : Fin q.rows := ⟨r.val + 1, by have := r.isLt; omega⟩
      have hw := hloc ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩
      have hbr : (q.window ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩).bottomRight =
          some (q.entry r' c) := by
        dsimp only [window]; exact bordered_at' (r := r') rfl rfl
      have hvert := hw.vert_r _ _ (q.bordered_interior r c) hbr
      have hshift := hvert.1 ⟨dr.val - 1, by omega⟩ dc
      have hdrEq : (⟨dr.val - 1 + 1, by omega⟩ : Fin (2 * R + 1)) = dr :=
        Fin.ext (by dsimp only; omega)
      rw [hdrEq] at hshift
      rw [hshift, ih r' c ⟨dr.val - 1, by omega⟩ dc (by dsimp only; omega)]
      have hvs := view_shift_row (q.map Annot.letter) R (x₁ := ⟨r, c⟩) (x₂ := ⟨r', c⟩)
        rfl rfl ⟨dr.val - 1, by omega⟩ dc
      rw [hdrEq] at hvs
      exact hvs.symm

private theorem cellView_step_horiz {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept)) {k : ℕ}
    (ih : ∀ (r : Fin q.rows) (c : Fin q.cols) (dr dc : Fin (2 * R + 1)),
      Int.natAbs ((dr.val : ℤ) - R) + Int.natAbs ((dc.val : ℤ) - R) = k →
      (q.entry r c).cellView dr dc = (q.map Annot.letter).view R ⟨r, c⟩ dr dc)
    (r : Fin q.rows) (c : Fin q.cols) (dr dc : Fin (2 * R + 1))
    (hk : Int.natAbs ((dr.val : ℤ) - R) + Int.natAbs ((dc.val : ℤ) - R) = k + 1)
    (hne : dc.val ≠ R) :
    (q.entry r c).cellView dr dc = (q.map Annot.letter).view R ⟨r, c⟩ dr dc := by
  by_cases hltC : dc.val < R
  · rcases Nat.eq_zero_or_pos c.val with hc0 | hcp
    · have hw := hloc ⟨r.val, by omega⟩ ⟨0, by omega⟩
      have hbr : (q.window ⟨r.val, by omega⟩ ⟨0, by omega⟩).bottomRight = some (q.entry r c) := by
        dsimp only [window]; exact bordered_at' rfl (by dsimp only; omega)
      have hleft : LeftOk R t (q.entry r c) :=
        hw.left_b _ (q.bordered_left ⟨r.val + 1, by omega⟩) hbr
      rw [hleft.1 dr dc hltC, view_left_none (p := q.map Annot.letter) R ⟨r, c⟩ hc0 dr dc hltC]
    · let c' : Fin q.cols := ⟨c.val - 1, by omega⟩
      have hw := hloc ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
      have hbl : (q.window ⟨r.val, by omega⟩ ⟨c.val, by omega⟩).bottomLeft =
          some (q.entry r c') := by
        dsimp only [window]; exact bordered_at' (c := c') rfl (by dsimp only [c']; omega)
      have hhoriz := hw.horiz_b _ _ hbl (q.bordered_interior r c)
      rw [← hhoriz.1 dr ⟨dc.val, by omega⟩,
        ih r c' dr ⟨dc.val + 1, by omega⟩ (by dsimp only; omega)]
      exact view_shift_col (q.map Annot.letter) R (x₁ := ⟨r, c'⟩) (x₂ := ⟨r, c⟩)
        rfl (by dsimp [c']; omega) dr ⟨dc.val, by omega⟩
  · have hgtC : R < dc.val := by omega
    by_cases hlast : c.val + 1 = q.cols
    · have hw := hloc ⟨r.val, by omega⟩ ⟨q.cols, by omega⟩
      have hbl : (q.window ⟨r.val, by omega⟩ ⟨q.cols, by omega⟩).bottomLeft =
          some (q.entry r c) := by
        dsimp only [window]; exact bordered_at' rfl (by dsimp only; omega)
      have hright : RightOk R t (q.entry r c) :=
        hw.right_b _ hbl (q.bordered_right ⟨r.val + 1, by omega⟩)
      rw [hright dr dc hgtC, view_right_none (p := q.map Annot.letter) R ⟨r, c⟩ hlast dr dc hgtC]
    · let c' : Fin q.cols := ⟨c.val + 1, by have := c.isLt; omega⟩
      have hw := hloc ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩
      have hbr : (q.window ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩).bottomRight =
          some (q.entry r c') := by
        dsimp only [window]; exact bordered_at' (c := c') rfl rfl
      have hhoriz := hw.horiz_b _ _ (q.bordered_interior r c) hbr
      have hshift := hhoriz.1 dr ⟨dc.val - 1, by omega⟩
      have hdcEq : (⟨dc.val - 1 + 1, by omega⟩ : Fin (2 * R + 1)) = dc :=
        Fin.ext (by dsimp only; omega)
      rw [hdcEq] at hshift
      rw [hshift, ih r c' dr ⟨dc.val - 1, by omega⟩ (by dsimp only; omega)]
      have hvs := view_shift_col (q.map Annot.letter) R (x₁ := ⟨r, c⟩) (x₂ := ⟨r, c'⟩)
        rfl rfl dr ⟨dc.val - 1, by omega⟩
      rw [hdcEq] at hvs
      exact hvs.symm

/-- Any picture local for `foTiles` has `cellView` agreeing everywhere with the true `view` of its
projected picture. -/
private theorem cellView_eq_view {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept)) :
    ∀ (k : ℕ) (r : Fin q.rows) (c : Fin q.cols) (dr dc : Fin (2 * R + 1)),
      Int.natAbs ((dr.val : ℤ) - R) + Int.natAbs ((dc.val : ℤ) - R) = k →
      (q.entry r c).cellView dr dc = (q.map Annot.letter).view R ⟨r, c⟩ dr dc := by
  intro k
  induction k with
  | zero =>
    intro r c dr dc hk
    have hRlt : R < 2 * R + 1 := by omega
    have hdr : dr = ⟨R, hRlt⟩ := Fin.ext (by dsimp only; omega)
    have hdc : dc = ⟨R, hRlt⟩ := Fin.ext (by dsimp only; omega)
    subst hdr hdc
    have hw := hloc ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
    rw [hw.cell_br _ (q.bordered_interior r c), view_center (p := q.map Annot.letter)]
    rfl
  | succ k ih =>
    intro r c dr dc hk
    by_cases hne : dr.val ≠ R
    · exact cellView_step_vert hloc ih r c dr dc hk hne
    · exact cellView_step_horiz hloc ih r c dr dc hk (by omega)

/-- For a picture local for `foTiles`, `rowSum` equals the true left-to-right row prefix profile. -/
private theorem rowSum_eq_rowPrefixProfile {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (r : Fin q.rows) :
    ∀ (c : ℕ) (hc : c < q.cols),
      (q.entry r ⟨c, hc⟩).rowSum = rowPrefixProfile (q.map Annot.letter) R t r ⟨c, hc⟩ := by
  have hview : ∀ (r' : Fin q.rows) (c' : Fin q.cols),
      (q.entry r' c').cellView = (q.map Annot.letter).view R ⟨r', c'⟩ := fun r' c' =>
    funext fun dr => funext fun dc => cellView_eq_view hloc _ r' c' dr dc rfl
  intro c
  induction c with
  | zero =>
    intro hc
    have hw := hloc ⟨r.val, by omega⟩ ⟨0, by omega⟩
    have hleft := hw.left_b _ (q.bordered_left ⟨r.val + 1, by omega⟩)
      (q.bordered_interior r ⟨0, hc⟩)
    rw [hleft.2, hview r ⟨0, hc⟩]
    exact (rowPrefixProfile_zero (q.map Annot.letter) R t r hc).symm
  | succ c ih =>
    intro hc
    have hw := hloc ⟨r.val, by omega⟩ ⟨c + 1, by omega⟩
    have hhoriz := hw.horiz_b _ _
      (q.bordered_interior r ⟨c, by omega⟩) (q.bordered_interior r ⟨c + 1, hc⟩)
    rw [hhoriz.2, ih (by omega), hview r ⟨c + 1, hc⟩]
    exact (rowPrefixProfile_succ (q.map Annot.letter) R t r c hc).symm

/-- For a picture local for `foTiles`, `totSum` equals the true 2D rectangular prefix profile. -/
private theorem totSum_eq_rectPrefixProfile {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (c : Fin q.cols) :
    ∀ (r : ℕ) (hr : r < q.rows),
      (q.entry ⟨r, hr⟩ c).totSum = rectPrefixProfile (q.map Annot.letter) R t ⟨r, hr⟩ c := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hw := hloc ⟨0, by omega⟩ ⟨c.val, by omega⟩
    have htop := hw.top_r _ (q.bordered_top ⟨c.val + 1, by omega⟩)
      (q.bordered_interior ⟨0, hr⟩ c)
    rw [htop.2, rowSum_eq_rowPrefixProfile hloc ⟨0, hr⟩ c.val c.isLt]
    exact (rectPrefixProfile_zero (q.map Annot.letter) R t hr c).symm
  | succ r ih =>
    intro hr
    have hw := hloc ⟨r + 1, by omega⟩ ⟨c.val, by omega⟩
    have hvert := hw.vert_r _ _
      (q.bordered_interior ⟨r, by omega⟩ c) (q.bordered_interior ⟨r + 1, hr⟩ c)
    rw [hvert.2, ih (by omega), rowSum_eq_rowPrefixProfile hloc ⟨r + 1, hr⟩ c.val c.isLt]
    exact (rectPrefixProfile_succ (q.map Annot.letter) R t r hr c).symm

/-- Canonical annotated lift of a picture `p` carrying true views and prefix profiles. -/
private noncomputable def canonicalAnnot (p : Picture α) (R t : ℕ) : Picture (Annot α R t) :=
  ⟨p.rows, p.cols, fun r c =>
    ⟨p.entry r c, p.view R ⟨r, c⟩, rowPrefixProfile p R t r c, rectPrefixProfile p R t r c⟩⟩

private theorem bordered_eq_none_iff {p : Picture α} {r : Fin (p.rows + 2)} {c : Fin (p.cols + 2)} :
    p.bordered r c = none ↔ ¬ (0 < r.val ∧ r.val ≤ p.rows ∧ 0 < c.val ∧ c.val ≤ p.cols) := by
  constructor
  · intro h ⟨h1, h2, h3, h4⟩
    have hs := (bordered_eq_some_iff (p := p) (r := r) (c := c)
      (a := p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩)).2 ⟨⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩
    rw [h] at hs
    cases hs
  · intro h
    unfold bordered
    split_ifs <;> first | rfl | omega

private theorem canonicalAnnot_top (p : Picture α) (R t : ℕ)
    (r' : Fin (p.rows + 1)) (c' : Fin (p.cols + 2)) (a : Annot α R t)
    (h1 : (canonicalAnnot p R t).bordered ⟨r'.val, by dsimp only [canonicalAnnot]; omega⟩ c' = none)
    (h2 : (canonicalAnnot p R t).bordered ⟨r'.val + 1, by dsimp only [canonicalAnnot]; omega⟩ c' =
      some a) : TopOk R t a := by
  obtain ⟨hr2, hc2, rfl⟩ := bordered_eq_some_iff.1 h2
  have h1' := bordered_eq_none_iff.1 h1
  dsimp only [canonicalAnnot] at hr2 hc2 h1'
  have hr0 : r'.val = 0 := by omega
  have hidx : (⟨r'.val, by omega⟩ : Fin p.rows) = ⟨0, by omega⟩ := Fin.ext hr0
  refine ⟨fun dr dc hdr => view_top_none p R _ (by dsimp only; omega) dr dc hdr, ?_⟩
  simpa [canonicalAnnot, hidx] using rectPrefixProfile_zero p R t (by omega) ⟨c'.val - 1, by omega⟩

private theorem canonicalAnnot_left (p : Picture α) (R t : ℕ)
    (r' : Fin (p.rows + 2)) (c' : Fin (p.cols + 1)) (a : Annot α R t)
    (h1 : (canonicalAnnot p R t).bordered r' ⟨c'.val, by dsimp only [canonicalAnnot]; omega⟩ = none)
    (h2 : (canonicalAnnot p R t).bordered r' ⟨c'.val + 1, by dsimp only [canonicalAnnot]; omega⟩ =
      some a) : LeftOk R t a := by
  obtain ⟨hr2, hc2, rfl⟩ := bordered_eq_some_iff.1 h2
  have h1' := bordered_eq_none_iff.1 h1
  dsimp only [canonicalAnnot] at hr2 hc2 h1'
  have hc0 : c'.val = 0 := by omega
  have hidx : (⟨c'.val, by omega⟩ : Fin p.cols) = ⟨0, by omega⟩ := Fin.ext hc0
  refine ⟨fun dr dc hdc => view_left_none p R _ (by dsimp only; omega) dr dc hdc, ?_⟩
  simpa [canonicalAnnot, hidx] using rowPrefixProfile_zero p R t ⟨r'.val - 1, by omega⟩ (by omega)

private theorem canonicalAnnot_vert (p : Picture α) (R t : ℕ)
    (r' : Fin (p.rows + 1)) (c' : Fin (p.cols + 2)) (a b : Annot α R t)
    (h1 : (canonicalAnnot p R t).bordered ⟨r'.val, by dsimp only [canonicalAnnot]; omega⟩ c' =
      some a)
    (h2 : (canonicalAnnot p R t).bordered ⟨r'.val + 1, by dsimp only [canonicalAnnot]; omega⟩ c' =
      some b) : VertOk R t a b := by
  obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 h1
  obtain ⟨hr2, _, rfl⟩ := bordered_eq_some_iff.1 h2
  dsimp only [canonicalAnnot] at hr1 hc1 hr2 ⊢
  have hidx : r'.val - 1 + 1 = r'.val + 1 - 1 := by omega
  refine ⟨fun dr dc => view_shift_row p R
      (x₁ := ⟨⟨r'.val - 1, by omega⟩, ⟨c'.val - 1, by omega⟩⟩)
      (x₂ := ⟨⟨r'.val + 1 - 1, by omega⟩, ⟨c'.val - 1, by omega⟩⟩) hidx rfl dr dc, ?_⟩
  simpa [hidx] using rectPrefixProfile_succ p R t (r'.val - 1) (by omega) ⟨c'.val - 1, by omega⟩

private theorem canonicalAnnot_horiz (p : Picture α) (R t : ℕ)
    (r' : Fin (p.rows + 2)) (c' : Fin (p.cols + 1)) (a b : Annot α R t)
    (h1 : (canonicalAnnot p R t).bordered r' ⟨c'.val, by dsimp only [canonicalAnnot]; omega⟩ =
      some a)
    (h2 : (canonicalAnnot p R t).bordered r' ⟨c'.val + 1, by dsimp only [canonicalAnnot]; omega⟩ =
      some b) : HorizOk R t a b := by
  obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 h1
  obtain ⟨_, hc2, rfl⟩ := bordered_eq_some_iff.1 h2
  dsimp only [canonicalAnnot] at hr1 hc1 hc2 ⊢
  have hidx : c'.val - 1 + 1 = c'.val + 1 - 1 := by omega
  refine ⟨fun dr dc => view_shift_col p R
      (x₁ := ⟨⟨r'.val - 1, by omega⟩, ⟨c'.val - 1, by omega⟩⟩)
      (x₂ := ⟨⟨r'.val - 1, by omega⟩, ⟨c'.val + 1 - 1, by omega⟩⟩) rfl hidx dr dc, ?_⟩
  simpa [hidx] using rowPrefixProfile_succ p R t ⟨r'.val - 1, by omega⟩ (c'.val - 1) (by omega)

/-- Every nonempty picture `p` whose profile lies in `Accept` has a canonical local lift under
`foTiles R t Accept`. -/
private theorem isLocal_canonicalAnnot {R t : ℕ} {Accept : Set (Profile α R t)}
    {p : Picture α} (hp : p.IsNonempty) (hacc : p.profile R t ∈ Accept) :
    (canonicalAnnot p R t).IsLocal (foTiles R t Accept) := by
  intro r c
  have hcell : ∀ {r' c' a}, (canonicalAnnot p R t).bordered r' c' = some a → CellOk R t a := by
    intro r' c' a ha
    obtain ⟨_, _, rfl⟩ := bordered_eq_some_iff.1 ha
    exact view_center p R _
  have hbot : ∀ (r' : Fin (p.rows + 1)) (c' : Fin (p.cols + 2)) a,
      (canonicalAnnot p R t).bordered ⟨r'.val, by dsimp only [canonicalAnnot]; omega⟩ c' = some a →
      (canonicalAnnot p R t).bordered ⟨r'.val + 1, by dsimp only [canonicalAnnot]; omega⟩ c' =
        none →
      BotOk R t a := by
    intro r' c' a h1 h2
    obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 h1
    have h2' := bordered_eq_none_iff.1 h2
    dsimp only [canonicalAnnot] at hr1 hc1 h2' ⊢
    exact fun dr dc hdr => view_bottom_none p R _ (by dsimp only; omega) dr dc hdr
  have hright : ∀ (r' : Fin (p.rows + 2)) (c' : Fin (p.cols + 1)) a,
      (canonicalAnnot p R t).bordered r' ⟨c'.val, by dsimp only [canonicalAnnot]; omega⟩ = some a →
      (canonicalAnnot p R t).bordered r' ⟨c'.val + 1, by dsimp only [canonicalAnnot]; omega⟩ =
        none →
      RightOk R t a := by
    intro r' c' a h1 h2
    obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 h1
    have h2' := bordered_eq_none_iff.1 h2
    dsimp only [canonicalAnnot] at hr1 hc1 h2' ⊢
    exact fun dr dc hdc => view_right_none p R _ (by dsimp only; omega) dr dc hdc
  have hbr : ∀ a, (canonicalAnnot p R t).window r c = ⟨some a, none, none, none⟩ →
      a.totSum ∈ Accept := by
    intro a hwin
    have htl' : (canonicalAnnot p R t).bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = some a :=
      congrArg Tile.topLeft hwin
    have htr' : (canonicalAnnot p R t).bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ = none :=
      congrArg Tile.topRight hwin
    have hbl' : (canonicalAnnot p R t).bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ = none :=
      congrArg Tile.bottomLeft hwin
    obtain ⟨hr1, hc1, rfl⟩ := bordered_eq_some_iff.1 htl'
    have htr := bordered_eq_none_iff.1 htr'
    have hbl := bordered_eq_none_iff.1 hbl'
    dsimp only [canonicalAnnot] at hr1 hc1 htr hbl ⊢
    have hrEq : (⟨r.val - 1, by omega⟩ : Fin p.rows) =
        ⟨p.rows - 1, Nat.sub_lt hp.1 Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
    have hcEq : (⟨c.val - 1, by omega⟩ : Fin p.cols) =
        ⟨p.cols - 1, Nat.sub_lt hp.2 Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
    simpa [hrEq, hcEq, rectPrefixProfile_last p R t hp] using hacc
  let r0 : Fin (p.rows + 2) := ⟨r.val, by dsimp only [canonicalAnnot]; omega⟩
  let r1 : Fin (p.rows + 2) := ⟨r.val + 1, by dsimp only [canonicalAnnot]; omega⟩
  let c0 : Fin (p.cols + 2) := ⟨c.val, by dsimp only [canonicalAnnot]; omega⟩
  let c1 : Fin (p.cols + 2) := ⟨c.val + 1, by dsimp only [canonicalAnnot]; omega⟩
  exact ⟨window_ne_allBorder_of_isNonempty (p := canonicalAnnot p R t) hp r c,
    fun _ h => by dsimp only [window] at h; exact hcell h,
    fun _ h => by dsimp only [window] at h; exact hcell h,
    fun _ h => by dsimp only [window] at h; exact hcell h,
    fun _ h => by dsimp only [window] at h; exact hcell h,
    canonicalAnnot_top p R t r c0, canonicalAnnot_top p R t r c1, hbot r c0, hbot r c1,
    canonicalAnnot_left p R t r0 c, canonicalAnnot_left p R t r1 c, hright r0 c, hright r1 c,
    canonicalAnnot_vert p R t r c0, canonicalAnnot_vert p R t r c1,
    canonicalAnnot_horiz p R t r0 c, canonicalAnnot_horiz p R t r1 c, hbr⟩

/-- Every first-order definable picture language over a finite alphabet is recognizable by a tiling
system (`FO ⊆ REC`). -/
theorem FODefinable.isRecognizable [Finite α] {L : Set (Picture α)} (hL : FODefinable L) :
    IsRecognizable L := by
  obtain ⟨ψ, hψ⟩ := hL
  set n := FO.quantifierRank ψ
  set R := (3 ^ n - 1) / 2
  set B := (4 * R + 3) ^ 2
  set t := n * B + 1
  let Accept : Set (Profile α R t) :=
    {μ | ∃ p' : Picture α, p'.IsNonempty ∧ p'.profile R t = μ ∧ p'.Pos ⊨ ψ}
  let T : TilingSystem α (Annot α R t) := { tiles := foTiles R t Accept, proj := Annot.letter }
  refine T.isRecognizable.of_eq_on_isNonempty (fun p hp => ?_) (fun p₁ p₂ h₁ h₂ => ?_)
  · rw [hψ p, TilingSystem.mem_language]
    constructor
    · rintro ⟨q, hloc, rfl⟩
      have hqne : q.IsNonempty := hp
      have hrpos : 0 < q.rows := hqne.1
      have hcpos : 0 < q.cols := hqne.2
      have hw := hloc ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩
      let rLast : Fin q.rows := ⟨q.rows - 1, by omega⟩
      let cLast : Fin q.cols := ⟨q.cols - 1, by omega⟩
      have hwin : q.window ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩ =
          ⟨some (q.entry rLast cLast), none, none, none⟩ :=
        window_eq' (bordered_at' (r := rLast) (c := cLast) (by dsimp [rLast]; omega)
            (by dsimp [cLast]; omega))
          (q.bordered_right _) (q.bordered_bottom _) (q.bordered_bottom _)
      have hmem : (q.entry rLast cLast).totSum ∈ Accept := hw.accept_br _ hwin
      have htot : (q.entry rLast cLast).totSum = (q.map Annot.letter).profile R t := by
        rw [totSum_eq_rectPrefixProfile hloc cLast rLast.val rLast.isLt]
        exact rectPrefixProfile_last (q.map Annot.letter) R t hqne
      rw [htot] at hmem
      obtain ⟨p', hp', hprof, hsat⟩ := hmem
      exact (realize_sentence_iff_of_profile_eq ψ hqne hp' hprof.symm).2 hsat
    · intro hsat
      have hacc : p.profile R t ∈ Accept := ⟨p, hp, rfl, hsat⟩
      exact ⟨canonicalAnnot p R t, isLocal_canonicalAnnot hp hacc,
        Picture.ext rfl rfl fun _ _ => rfl⟩
  · rw [hψ p₁, hψ p₂]
    exact StrongHomClass.realize_sentence (posEquivOfNotIsNonempty h₁ h₂) ψ

end FOToRec

/-! ### Main Theorem: `REC = EMSO` ([GiammarresiRestivo1997, §8.2, Theorem 8.2]) -/

/-- **Existential MSO-definable picture languages over a finite alphabet are tiling-recognizable**
(`EMSO ⊆ REC`, second direction of [GiammarresiRestivo1997, Theorem 8.2]). -/
theorem EMSODefinable.isRecognizable {α : Type u} [Finite α] {L : Set (Picture α)}
    (hL : EMSODefinable L) : IsRecognizable L := by
  obtain ⟨Φ, hmon, hΦ⟩ := hL
  obtain ⟨ψ, hψ⟩ := exists_foSentence_map_fst Φ hmon
  have hfo : FODefinable {q : Picture (α × (Φ.Var → Bool)) | q.Pos ⊨ ψ} :=
    ⟨ψ, fun _ => Iff.rfl⟩
  have hrec := hfo.isRecognizable.map Prod.fst
  have hEq : Picture.map Prod.fst '' {q : Picture (α × (Φ.Var → Bool)) | q.Pos ⊨ ψ} = L := by
    ext p
    rw [hΦ p, hψ p]
    rfl
  rwa [hEq] at hrec

/-- **Giammarresi–Restivo–Seibert–Thomas theorem (`REC = EMSO`)**
([GiammarresiRestivo1997, §8.2, Theorem 8.2], [GiammarresiRestivoSeibertThomas1996]):
over a finite alphabet `α`, a picture language is recognizable by a finite tiling system if and
only if it is definable by a monadic existential second-order sentence over the picture signature
`{S₁, S₂, (P_a)_{a ∈ α}}`. -/
theorem isRecognizable_iff_emsoDefinable {α : Type u} [Finite α] {L : Set (Picture α)} :
    IsRecognizable L ↔ EMSODefinable L :=
  ⟨IsRecognizable.emsoDefinable, EMSODefinable.isRecognizable⟩

/-! ### Concrete finite picture language exercising both translations -/

section ConcreteExample

/-- The `2 × 2` Boolean checkerboard picture `[[true, false], [false, true]]`. -/
private def checker2x2 : Picture Bool where
  rows := 2
  cols := 2
  entry r c := decide (r = c)

/-- A `1 × 1` Boolean picture containing `true`. -/
private def singleTrue : Picture Bool where
  rows := 1
  cols := 1
  entry _ _ := true

/-- The `2 × 2` all-`true` Boolean picture. -/
private def allTrue2x2 : Picture Bool where
  rows := 2
  cols := 2
  entry _ _ := true

/-- Direct tiling system recognizing the singleton language `{checker2x2}` using its `2 × 2`
bordered tile set `checker2x2.tileSet`. -/
private def checkerTiling : TilingSystem Bool Bool where
  tiles := checker2x2.tileSet
  proj := id

private theorem allTrue2x2_ne_checker2x2 : allTrue2x2 ≠ checker2x2 := by
  intro h
  have h01 := congrArg (fun p : Picture Bool =>
    if hm : 0 < p.rows ∧ 1 < p.cols then some (p.entry ⟨0, hm.1⟩ ⟨1, hm.2⟩) else none) h
  simp [allTrue2x2, checker2x2] at h01

/-- Explicit enumeration of the nine `2 × 2` bordered tiles of `checker2x2`. -/
private theorem mem_checker_tileSet {τ : Tile Bool} (h : τ ∈ checker2x2.tileSet) :
    τ = ⟨none, none, none, some true⟩ ∨
    τ = ⟨none, none, some true, some false⟩ ∨
    τ = ⟨none, none, some false, none⟩ ∨
    τ = ⟨none, some true, none, some false⟩ ∨
    τ = ⟨some true, some false, some false, some true⟩ ∨
    τ = ⟨some false, none, some true, none⟩ ∨
    τ = ⟨none, some false, none, none⟩ ∨
    τ = ⟨some false, some true, none, none⟩ ∨
    τ = ⟨some true, none, none, none⟩ := by
  obtain ⟨r, c, rfl⟩ := h
  fin_cases r <;> fin_cases c <;> simp [window, bordered, checker2x2]

private theorem checkerTiling_language : checkerTiling.language = {checker2x2} := by
  ext p
  rw [TilingSystem.mem_language, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hloc, rfl⟩
    change q = checker2x2
    have hne : q.IsNonempty := by
      by_contra hnot
      have hall := (isLocal_of_not_isNonempty hnot).1 hloc
      exact (allBorder_mem_tileSet_iff checker2x2).1 hall ⟨by decide, by decide⟩
    obtain ⟨hrpos, hcpos⟩ := hne
    have h00 : q.entry ⟨0, hrpos⟩ ⟨0, hcpos⟩ = true := by
      have hq : q.window ⟨0, by omega⟩ ⟨0, by omega⟩ =
          ⟨none, none, none, some (q.entry ⟨0, hrpos⟩ ⟨0, hcpos⟩)⟩ :=
        window_eq' (q.bordered_top _) (q.bordered_top _) (q.bordered_left _)
          (q.bordered_interior ⟨0, hrpos⟩ ⟨0, hcpos⟩)
      have hm := mem_checker_tileSet (hloc ⟨0, by omega⟩ ⟨0, by omega⟩)
      rw [hq] at hm
      simpa using hm
    have hlastR : q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hcpos⟩ = false := by
      have hq : q.window ⟨q.rows, by omega⟩ ⟨0, by omega⟩ =
          ⟨none, some (q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hcpos⟩), none, none⟩ :=
        window_eq' (q.bordered_left _) (bordered_at' (by dsimp only; omega) rfl)
          (q.bordered_bottom _) (q.bordered_bottom _)
      have hm := mem_checker_tileSet (hloc ⟨q.rows, by omega⟩ ⟨0, by omega⟩)
      rw [hq] at hm
      simpa using hm
    have hlastC : q.entry ⟨0, hrpos⟩ ⟨q.cols - 1, by omega⟩ = false := by
      have hq : q.window ⟨0, by omega⟩ ⟨q.cols, by omega⟩ =
          ⟨none, none, some (q.entry ⟨0, hrpos⟩ ⟨q.cols - 1, by omega⟩), none⟩ :=
        window_eq' (q.bordered_top _) (q.bordered_top _)
          (bordered_at' rfl (by dsimp only; omega)) (q.bordered_right _)
      have hm := mem_checker_tileSet (hloc ⟨0, by omega⟩ ⟨q.cols, by omega⟩)
      rw [hq] at hm
      simpa using hm
    have hrows2 : q.rows = 2 := by
      have hne1 : q.rows ≠ 1 := fun h1 => by
        have heq : (⟨q.rows - 1, by omega⟩ : Fin q.rows) = ⟨0, hrpos⟩ := Fin.ext (by omega)
        rw [heq, h00] at hlastR; exact Bool.false_ne_true hlastR.symm
      by_contra hne2
      have h3 : 2 < q.rows := by omega
      have h10 : q.entry ⟨1, by omega⟩ ⟨0, hcpos⟩ = false := by
        have hq : q.window ⟨1, by omega⟩ ⟨0, by omega⟩ =
            ⟨none, some (q.entry ⟨0, hrpos⟩ ⟨0, hcpos⟩), none,
              some (q.entry ⟨1, by omega⟩ ⟨0, hcpos⟩)⟩ :=
          window_eq' (q.bordered_left _) (q.bordered_interior ⟨0, hrpos⟩ ⟨0, hcpos⟩)
            (q.bordered_left _) (q.bordered_interior ⟨1, by omega⟩ ⟨0, hcpos⟩)
        have hm := mem_checker_tileSet (hloc ⟨1, by omega⟩ ⟨0, by omega⟩)
        rw [hq, h00] at hm
        simpa using hm
      have hq : q.window ⟨2, by omega⟩ ⟨0, by omega⟩ =
          ⟨none, some false, none, some (q.entry ⟨2, h3⟩ ⟨0, hcpos⟩)⟩ :=
        window_eq' (q.bordered_left _)
          (h10 ▸ q.bordered_interior ⟨1, by omega⟩ ⟨0, hcpos⟩)
          (q.bordered_left _) (q.bordered_interior ⟨2, h3⟩ ⟨0, hcpos⟩)
      have hm := mem_checker_tileSet (hloc ⟨2, by omega⟩ ⟨0, by omega⟩)
      rw [hq] at hm
      simp at hm
    have hcols2 : q.cols = 2 := by
      have hne1 : q.cols ≠ 1 := fun h1 => by
        have heq : (⟨q.cols - 1, by omega⟩ : Fin q.cols) = ⟨0, hcpos⟩ := Fin.ext (by omega)
        rw [heq, h00] at hlastC; exact Bool.false_ne_true hlastC.symm
      by_contra hne2
      have h3 : 2 < q.cols := by omega
      have h01 : q.entry ⟨0, hrpos⟩ ⟨1, by omega⟩ = false := by
        have hq : q.window ⟨0, by omega⟩ ⟨1, by omega⟩ =
            ⟨none, none, some (q.entry ⟨0, hrpos⟩ ⟨0, hcpos⟩),
              some (q.entry ⟨0, hrpos⟩ ⟨1, by omega⟩)⟩ :=
          window_eq' (q.bordered_top _) (q.bordered_top _)
            (q.bordered_interior ⟨0, hrpos⟩ ⟨0, hcpos⟩)
            (q.bordered_interior ⟨0, hrpos⟩ ⟨1, by omega⟩)
        have hm := mem_checker_tileSet (hloc ⟨0, by omega⟩ ⟨1, by omega⟩)
        rw [hq, h00] at hm
        simpa using hm
      have hq : q.window ⟨0, by omega⟩ ⟨2, by omega⟩ =
          ⟨none, none, some false, some (q.entry ⟨0, hrpos⟩ ⟨2, h3⟩)⟩ :=
        window_eq' (q.bordered_top _) (q.bordered_top _)
          (h01 ▸ q.bordered_interior ⟨0, hrpos⟩ ⟨1, by omega⟩)
          (q.bordered_interior ⟨0, hrpos⟩ ⟨2, h3⟩)
      have hm := mem_checker_tileSet (hloc ⟨0, by omega⟩ ⟨2, by omega⟩)
      rw [hq] at hm
      simp at hm
    have h11 : q.entry ⟨1, by omega⟩ ⟨1, by omega⟩ = true := by
      have hq : q.window ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩ =
          ⟨some (q.entry ⟨1, by omega⟩ ⟨1, by omega⟩), none, none, none⟩ :=
        window_eq' (bordered_at' (by dsimp only; omega) (by dsimp only; omega))
          (q.bordered_right _) (q.bordered_bottom _) (q.bordered_bottom _)
      have hm := mem_checker_tileSet (hloc ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩)
      rw [hq] at hm
      simpa using hm
    refine Picture.ext hrows2 hcols2 fun r c => ?_
    have hr := r.isLt; have hc := c.isLt
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1 <;>
      rcases (by omega : c.val = 0 ∨ c.val = 1) with hc0 | hc1
    · have hr' : r = ⟨0, hrpos⟩ := Fin.ext hr0
      have hc' : c = ⟨0, hcpos⟩ := Fin.ext hc0
      rw [hr', hc', h00]; simp [checker2x2]
    · have hr' : r = ⟨0, hrpos⟩ := Fin.ext hr0
      have hc' : c = ⟨q.cols - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hr', hc', hlastC]; simp [checker2x2, hcols2]
    · have hr' : r = ⟨q.rows - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hc' : c = ⟨0, hcpos⟩ := Fin.ext hc0
      rw [hr', hc', hlastR]; simp [checker2x2, hrows2]
    · have hr' : r = ⟨1, by omega⟩ := Fin.ext hr1
      have hc' : c = ⟨1, by omega⟩ := Fin.ext hc1
      rw [hr', hc', h11]; simp [checker2x2]
  · rintro rfl
    exact ⟨checker2x2, fun r c => ⟨r, c, rfl⟩, rfl⟩

/-- Exercise `REC → EMSO` on `{checker2x2}`: the compiled monadic ESO sentence `checkerTiling.toESO`
accepts `checker2x2` and rejects the empty `0 × 0` picture, `singleTrue`, and `allTrue2x2`. -/
private example :
    checkerTiling.toESO.IsMonadic ∧
    checkerTiling.toESO.Realize checker2x2.Pos ∧
    ¬ checkerTiling.toESO.Realize (Picture.empty Bool).Pos ∧
    ¬ checkerTiling.toESO.Realize singleTrue.Pos ∧
    ¬ checkerTiling.toESO.Realize allTrue2x2.Pos := by
  refine ⟨checkerTiling.isMonadic_toESO, ?_, ?_, ?_, ?_⟩
  · rw [checkerTiling.realize_toESO, checkerTiling_language]
    rfl
  · rw [checkerTiling.realize_toESO, checkerTiling_language, Set.mem_singleton_iff]
    intro h
    have := congrArg Picture.rows h
    simp [Picture.empty, checker2x2] at this
  · rw [checkerTiling.realize_toESO, checkerTiling_language, Set.mem_singleton_iff]
    intro h
    have := congrArg Picture.rows h
    simp [singleTrue, checker2x2] at this
  · rw [checkerTiling.realize_toESO, checkerTiling_language, Set.mem_singleton_iff]
    exact allTrue2x2_ne_checker2x2

/-- Direct FO sentence defining the finite picture language `{checker2x2}`: there exist four
positions forming a `2 × 2` square with labels `(true, false, false, true)` such that every
position in the picture equals one of those four. -/
private noncomputable def checkerFOSentence : (Picture.language Bool).Sentence :=
  FO.closeEx (Fin 4)
    (FO.rel₂ .succCol 0 1 ⊓ FO.rel₂ .succRow 0 2 ⊓ FO.rel₂ .succCol 2 3 ⊓
      FO.rel₁ (.label true) 0 ⊓ FO.rel₁ (.label false) 1 ⊓
      FO.rel₁ (.label false) 2 ⊓ FO.rel₁ (.label true) 3 ⊓
      Formula.iAlls (Fin 1)
        (FO.varEq (.inr 0) (.inl 0) ⊔ FO.varEq (.inr 0) (.inl 1) ⊔
          FO.varEq (.inr 0) (.inl 2) ⊔ FO.varEq (.inr 0) (.inl 3)))

private theorem realize_checkerFOSentence (p : Picture Bool) :
    p.Pos ⊨ checkerFOSentence ↔ p = checker2x2 := by
  have hiff : p.Pos ⊨ checkerFOSentence ↔
      ∃ v : Fin 4 → p.Pos,
        ((((((((v 0).row = (v 1).row ∧ (v 0).col.val + 1 = (v 1).col.val) ∧
          ((v 0).row.val + 1 = (v 2).row.val ∧ (v 0).col = (v 2).col)) ∧
          ((v 2).row = (v 3).row ∧ (v 2).col.val + 1 = (v 3).col.val)) ∧
          p.entry (v 0).row (v 0).col = true) ∧
          p.entry (v 1).row (v 1).col = false) ∧
          p.entry (v 2).row (v 2).col = false) ∧
          p.entry (v 3).row (v 3).col = true) ∧
          ∀ w : Fin 1 → p.Pos, ((w 0 = v 0 ∨ w 0 = v 1) ∨ w 0 = v 2) ∨ w 0 = v 3 := by
    unfold checkerFOSentence
    rw [FO.realize_closeEx]
    simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_sup, FO.realize_varEq,
      Sum.elim_inr, Sum.elim_inl]
    exact Iff.rfl
  rw [hiff]
  constructor
  · rintro ⟨v, ⟨⟨⟨⟨⟨⟨⟨hr01, hc01⟩, ⟨hr02, hc02⟩⟩, ⟨hr23, hc23⟩⟩, he0⟩, he1⟩, he2⟩, he3⟩, hall⟩
    have hr1 : (v 1).row.val = (v 0).row.val := congrArg Fin.val hr01.symm
    have hc2 : (v 2).col.val = (v 0).col.val := congrArg Fin.val hc02.symm
    have hr3 : (v 3).row.val = (v 2).row.val := congrArg Fin.val hr23.symm
    have hall' : ∀ x : p.Pos, ((x = v 0 ∨ x = v 1) ∨ x = v 2) ∨ x = v 3 :=
      fun x => hall (fun _ => x)
    have hrow0 : (v 0).row.val = 0 := by
      by_contra hne
      rcases hall' ⟨⟨0, by have := (v 0).row.isLt; omega⟩, (v 0).col⟩ with ((h | h) | h) | h <;>
        have hr := congrArg (fun x : p.Pos => x.row.val) h <;> dsimp only at hr <;> omega
    have hcol0 : (v 0).col.val = 0 := by
      by_contra hne
      rcases hall' ⟨(v 0).row, ⟨0, by have := (v 0).col.isLt; omega⟩⟩ with ((h | h) | h) | h <;>
        have hc := congrArg (fun x : p.Pos => x.col.val) h <;> dsimp only at hc <;> omega
    have hrows2 : p.rows = 2 := by
      have hge : 2 ≤ p.rows := by have := (v 2).row.isLt; omega
      by_contra hne
      rcases hall' ⟨⟨2, by omega⟩, (v 0).col⟩ with ((h | h) | h) | h <;>
        have hr := congrArg (fun x : p.Pos => x.row.val) h <;> dsimp only at hr <;> omega
    have hcols2 : p.cols = 2 := by
      have hge : 2 ≤ p.cols := by have := (v 1).col.isLt; omega
      by_contra hne
      rcases hall' ⟨(v 0).row, ⟨2, by omega⟩⟩ with ((h | h) | h) | h <;>
        have hc := congrArg (fun x : p.Pos => x.col.val) h <;> dsimp only at hc <;> omega
    refine Picture.ext hrows2 hcols2 fun r c => ?_
    have hr := r.isLt; have hc := c.isLt
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1' <;>
      rcases (by omega : c.val = 0 ∨ c.val = 1) with hc0 | hc1'
    · rw [show r = (v 0).row from Fin.ext (by omega),
        show c = (v 0).col from Fin.ext (by omega), he0]
      simp [checker2x2, Fin.ext_iff, hrow0, hcol0]
    · rw [show r = (v 1).row from Fin.ext (by omega),
        show c = (v 1).col from Fin.ext (by omega), he1]
      symm
      simp only [checker2x2, decide_eq_false_iff_not, Fin.ext_iff, Fin.val_cast]
      omega
    · rw [show r = (v 2).row from Fin.ext (by omega),
        show c = (v 2).col from Fin.ext (by omega), he2]
      symm
      simp only [checker2x2, decide_eq_false_iff_not, Fin.ext_iff, Fin.val_cast]
      omega
    · rw [show r = (v 3).row from Fin.ext (by omega),
        show c = (v 3).col from Fin.ext (by omega), he3]
      symm
      simp only [checker2x2, decide_eq_true_eq, Fin.ext_iff, Fin.val_cast]
      omega
  · rintro rfl
    let p00 : checker2x2.Pos := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let p01 : checker2x2.Pos := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    let p10 : checker2x2.Pos := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    let p11 : checker2x2.Pos := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
    refine ⟨![p00, p01, p10, p11],
      ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩⟩
    intro w
    rcases hw : w 0 with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> simp [p00, p01, p10, p11]

/-- Exercise `EMSO → REC` on `{checker2x2}`: starting from the direct EMSO (FO) definition
`checkerFOSentence`, `EMSODefinable.isRecognizable` produces a finite tiling system recognizing
`checker2x2` and rejecting the empty `0 × 0` picture, `singleTrue`, and `allTrue2x2`. -/
private example :
    ∃ (Γ : Type) (T : TilingSystem Bool Γ),
      checker2x2 ∈ T.language ∧
      Picture.empty Bool ∉ T.language ∧
      singleTrue ∉ T.language ∧
      allTrue2x2 ∉ T.language := by
  have hemso : EMSODefinable ({checker2x2} : Set (Picture Bool)) :=
    FODefinable.emsoDefinable ⟨checkerFOSentence, fun p => (realize_checkerFOSentence p).symm⟩
  obtain ⟨Γ, T, hT⟩ := hemso.isRecognizable
  refine ⟨Γ, T, ?_, ?_, ?_, ?_⟩
  · rw [hT]; rfl
  · rw [hT, Set.mem_singleton_iff]
    intro h
    have := congrArg Picture.rows h
    simp [Picture.empty, checker2x2] at this
  · rw [hT, Set.mem_singleton_iff]
    intro h
    have := congrArg Picture.rows h
    simp [singleTrue, checker2x2] at this
  · rw [hT, Set.mem_singleton_iff]
    exact allTrue2x2_ne_checker2x2

end ConcreteExample

end Cslib.Picture
