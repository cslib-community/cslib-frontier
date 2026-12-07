/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula.TopDown
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.RoundProtocol
public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Two-Way Bounded-Round Karchmer–Wigderson Characterization (`KWRoundProtocol` ↔ `AltFormula`)

This file proves the converse of `CslibFrontier/Computability/Circuit/Boolean/AltFormula/TopDown`
and establishes the two-way bounded-alternation Karchmer–Wigderson characterization for both general
and monotone alternating formulas [KarchmerWigderson1990, KushilevitzNisan1997, Korten2026].

## Main definitions

* `Cslib.Circuits.Boolean.AltFormula.IsMonotone`: predicate stating that every leaf literal of an
  alternating formula is positive `(i, true)`.
* `Cslib.Communication.RoundProtocol.SolvesMonotoneKW`: monotone Karchmer–Wigderson soundness in
  Korten's polarity (`f x = false` on Alice, `f y = true` on Bob, outputting `i` with
  `ExceedsAt y x i`, i.e. `y i = true ∧ x i = false`).
* `Cslib.Communication.RoundProtocol.mapAlphabet`: transport a `RoundProtocol` across an alphabet
  equivalence.
* `Cslib.Communication.RoundProtocol.rootOp`, `Cslib.Communication.RoundProtocol.toAltOp`,
  `Cslib.Communication.RoundProtocol.toAltFormula`: compile any `(d + 1)`-round `KWRoundProtocol`
  over a finite alphabet `M` into an exact-depth `AltFormula n (d + 1)`, collapsing consecutive
  same-speaker rounds without increasing depth.

## Main results

* `Cslib.Circuits.Boolean.AltFormula.kwProtocol_solvesMonotone`: a monotone alternating formula's
  `AltFormula.kwProtocol` solves the monotone Karchmer–Wigderson game.
* `Cslib.Communication.RoundProtocol.eval_toAltFormula_eq`: exact evaluation of `toAltFormula`.
* `Cslib.Communication.RoundProtocol.size_toAltFormula_le`: size upper bound
  `(P.toAltFormula f).size ≤ (d + 1) * (Fintype.card M + 1) ^ (d + 1)`.
* `Cslib.Communication.RoundProtocol.isMonotone_toAltFormula`: monotone protocols compile to
  positive-literal alternating formulas.
* `Cslib.Communication.exists_kwRoundProtocol_of_altFormula`,
  `Cslib.Communication.exists_altFormula_of_kwRoundProtocol`: quantitative two-way bounded-round KW
  characterization (general).
* `Cslib.Communication.exists_monotone_kwRoundProtocol_of_altFormula`,
  `Cslib.Communication.exists_monotone_altFormula_of_kwRoundProtocol`,
  `Cslib.Communication.exists_monotone_altFormula_iff_exists_monotone_kwRoundProtocol`: quantitative
  and existential two-way bounded-round monotone KW characterization.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
-/

public section

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.AltFormula Cslib.Logic.PL

/-! ### Section 1: Monotone alternating formulas and forward monotone KW protocol -/

namespace Cslib.Circuits.Boolean.AltFormula

variable {n : ℕ}

/-- An alternating formula is **monotone** when every leaf literal is positive `(i, true)`. -/
@[expose] def IsMonotone : {d : ℕ} → AltFormula n d → Prop
  | 0, l => l.2 = true
  | _ + 1, fs => ∀ g ∈ fs, IsMonotone g

@[simp] theorem isMonotone_zero (l : AltFormula n 0) : IsMonotone l ↔ l.2 = true :=
  Iff.rfl

@[simp] theorem isMonotone_succ {d : ℕ} (fs : AltFormula n (d + 1)) :
    IsMonotone fs ↔ ∀ g ∈ fs, IsMonotone g :=
  Iff.rfl

/-- Evaluating a monotone alternating formula yields a monotone Boolean function. -/
theorem monotone_eval_of_isMonotone {d : ℕ} {f : AltFormula n d} (hf : f.IsMonotone) (op : AltOp) :
    Monotone (eval op f) := by
  induction d generalizing op with
  | zero =>
    intro x y hxy
    have hf' : f.2 = true := hf
    simp only [eval, Literal.eval, hf', beq_true]
    exact hxy f.1
  | succ d ih =>
    intro x y hxy
    cases op with
    | and =>
      simp only [eval, Bool.le_iff_imp, List.all_eq_true]
      intro hall g hg
      exact Bool.le_iff_imp.mp (ih (hf g hg) .or hxy) (hall g hg)
    | or =>
      simp only [eval, Bool.le_iff_imp, List.any_eq_true]
      rintro ⟨g, hg, hgx⟩
      exact ⟨g, hg, Bool.le_iff_imp.mp (ih (hf g hg) .and hxy) hgx⟩

end Cslib.Circuits.Boolean.AltFormula

namespace Cslib.Communication

namespace RoundProtocol

variable {X Y M M' Z ι : Type*}

/-- Transport a `RoundProtocol` across an equivalence of message alphabets. -/
@[expose] def mapAlphabet (e : M ≃ M') :
    {d : ℕ} → RoundProtocol X Y M Z d → RoundProtocol X Y M' Z d
  | _, .output z => .output z
  | _, .alice send next => .alice (e ∘ send) fun m' => (next (e.symm m')).mapAlphabet e
  | _, .bob send next => .bob (e ∘ send) fun m' => (next (e.symm m')).mapAlphabet e

/-- Transporting the message alphabet preserves the output on every pair of inputs. -/
@[simp] theorem run_mapAlphabet (e : M ≃ M') :
    ∀ {d : ℕ} (P : RoundProtocol X Y M Z d) (x : X) (y : Y),
      (P.mapAlphabet e).run x y = P.run x y
  | _, .output _, _, _ => rfl
  | _, .alice send next, x, y => by
    simp only [mapAlphabet, run_alice, Function.comp_apply, e.symm_apply_apply]
    exact run_mapAlphabet e (next (send x)) x y
  | _, .bob send next, x, y => by
    simp only [mapAlphabet, run_bob, Function.comp_apply, e.symm_apply_apply]
    exact run_mapAlphabet e (next (send y)) x y

/-- Monotone Karchmer–Wigderson soundness in Korten's convention: Alice holds `x` with
`f x = false`, Bob holds `y` with `f y = true`, and the protocol outputs `i` with
`y i = true` and `x i = false` (`ExceedsAt y x i`). -/
@[expose] def SolvesMonotoneKW {d : ℕ} (P : KWRoundProtocol ι M d) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x y, f x = false → f y = true → ExceedsAt y x (P.run x y)

theorem solvesMonotoneKW_iff_solves {d : ℕ} {P : KWRoundProtocol ι M d} {f : (ι → Bool) → Bool} :
    P.SolvesMonotoneKW f ↔ P.Solves (fun x y i => ExceedsAt y x i) {x | f x = false}
      {y | f y = true} :=
  ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

/-- Every monotone Karchmer–Wigderson protocol also solves the non-monotone KW game. -/
theorem SolvesMonotoneKW.solvesKW {d : ℕ} {P : KWRoundProtocol ι M d} {f : (ι → Bool) → Bool}
    (h : P.SolvesMonotoneKW f) : P.SolvesKW f := by
  intro x y hx hy
  obtain ⟨hyi, hxi⟩ := h x y hx hy
  simp [DiffersAt, hxi, hyi]

theorem SolvesKW.mapAlphabet {d : ℕ} {P : KWRoundProtocol ι M d} {f : (ι → Bool) → Bool}
    (h : P.SolvesKW f) (e : M ≃ M') : (P.mapAlphabet e).SolvesKW f := by
  intro x y hx hy
  rw [run_mapAlphabet]
  exact h x y hx hy

theorem SolvesMonotoneKW.mapAlphabet {d : ℕ} {P : KWRoundProtocol ι M d} {f : (ι → Bool) → Bool}
    (h : P.SolvesMonotoneKW f) (e : M ≃ M') : (P.mapAlphabet e).SolvesMonotoneKW f := by
  intro x y hx hy
  rw [run_mapAlphabet]
  exact h x y hx hy

end RoundProtocol

end Cslib.Communication

namespace Cslib.Circuits.Boolean.AltFormula

open Cslib.Communication

variable {n : ℕ}

private theorem exists_child_eq_witness' {d : ℕ} (op : AltOp) (fs : List (AltFormula n d))
    {z : BitString n} (hz : eval (d := d + 1) op fs z = witness op) :
    ∃ j : Fin fs.length, eval op.dual (fs.get j) z = witness op := by
  have ⟨g, hg, hgz⟩ : ∃ g ∈ fs, eval op.dual g z = witness op := by
    cases op <;>
      simpa only [eval, witness, AltOp.dual, List.all_eq_false, List.any_eq_true,
        Bool.not_eq_true] using hz
  obtain ⟨j, rfl⟩ := List.get_of_mem hg
  exact ⟨j, hgz⟩

private theorem eval_child_eq_not_witness' {d : ℕ} (op : AltOp) (fs : List (AltFormula n d))
    {z : BitString n} (hz : eval (d := d + 1) op fs z = !witness op) :
    ∀ g ∈ fs, eval op.dual g z = !witness op := by
  cases op <;>
    simpa only [eval, witness, AltOp.dual, Bool.not_false, Bool.not_true, List.all_eq_true,
      List.any_eq_false, Bool.not_eq_true] using hz

/-- **Monotone forward KW protocol**: if `f` is a monotone alternating formula of size at most `S`,
Alice's input makes it `false`, and Bob's makes it `true`, then `AltFormula.kwProtocol` outputs a
coordinate `i` with `y i = true` and `x i = false` (`ExceedsAt y x i`). -/
theorem kwProtocol_solvesMonotone_aux (S : ℕ) (i₀ : Fin n) :
    ∀ {d : ℕ} (op : AltOp) (f : AltFormula n d),
      f.IsMonotone → size f ≤ S → ∀ (x y : BitString n),
        eval op f x = false → eval op f y = true →
        ExceedsAt y x ((kwProtocol S i₀ op f false).run x y)
  | 0, _, l, hmon, _, x, y, hx, hy => by
    simp only [kwProtocol, RoundProtocol.run]
    have hpos : l.2 = true := hmon
    simp only [eval, Literal.eval, hpos, beq_true] at hx hy
    exact ⟨hy, hx⟩
  | 1, op, ls, hmon, _, x, y, hx, hy => by
    cases op with
    | and =>
      rw [kwProtocol, RoundProtocol.run_speak]
      simp only [speaker, witness, Bool.false_eq_true, ↓reduceIte, RoundProtocol.run]
      obtain ⟨hl_mem, hl_x⟩ := childLiteral_spec (i₀ := i₀) (b := false) (by
        obtain ⟨j, hj⟩ := exists_child_eq_witness' .and ls hx
        exact ⟨ls.get j, List.get_mem ls j, hj⟩)
      have hl_y := eval_child_eq_not_witness' .and ls hy _ hl_mem
      have hpos : (childLiteral i₀ ls false x).2 = true := hmon _ hl_mem
      simp only [eval, Literal.eval, witness, Bool.not_false, hpos, beq_true] at hl_x hl_y
      exact ⟨hl_y, hl_x⟩
    | or =>
      rw [kwProtocol, RoundProtocol.run_speak]
      simp only [speaker, witness, Bool.not_false, ↓reduceIte, RoundProtocol.run]
      obtain ⟨hl_mem, hl_y⟩ := childLiteral_spec (i₀ := i₀) (b := true) (by
        obtain ⟨j, hj⟩ := exists_child_eq_witness' .or ls hy
        exact ⟨ls.get j, List.get_mem ls j, hj⟩)
      have hl_x := eval_child_eq_not_witness' .or ls hx _ hl_mem
      have hpos : (childLiteral i₀ ls true y).2 = true := hmon _ hl_mem
      simp only [eval, Literal.eval, witness, Bool.not_true, hpos, beq_true] at hl_x hl_y
      exact ⟨hl_y, hl_x⟩
  | d + 2, op, fs, hmon, hS, x, y, hx, hy => by
    have hsize : 1 + (fs.map size).sum = size (d := d + 2) fs := rfl
    have hlen : fs.length ≤ S := by
      have h1 : fs.length ≤ (fs.map size).sum := by
        simpa using List.length_le_sum_of_one_le (fs.map size) fun a ha => by
          obtain ⟨g, -, rfl⟩ := List.mem_map.1 ha
          exact one_le_size g
      omega
    have hchild (j : Fin fs.length) : size (fs.get j) ≤ S := by
      have h1 : size (fs.get j) ≤ (fs.map size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem fs j))
      omega
    have hmin {j : Fin fs.length} {m : ℕ} (hm : m = j) : min m S = j := by
      rw [hm]
      exact min_eq_left (by omega)
    cases op with
    | and =>
      have hsp : speaker .and false = false := rfl
      rw [kwProtocol, RoundProtocol.run_speak, hsp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, hjx⟩ := childIndex_spec (exists_child_eq_witness' .and fs hx)
      have hjy := eval_child_eq_not_witness' .and fs hy _ (List.get_mem fs j)
      have hm : min (childIndex AltOp.and.dual fs (witness AltOp.and) x) S = j := hmin hj
      simp only [hm, j.isLt, ↓reduceDIte]
      exact kwProtocol_solvesMonotone_aux S i₀ .or (fs.get j)
        (hmon _ (List.get_mem fs j)) (hchild j) x y hjx hjy
    | or =>
      have hsp : speaker .or false = true := rfl
      rw [kwProtocol, RoundProtocol.run_speak, hsp]
      simp only [↓reduceIte]
      obtain ⟨j, hj, hjy⟩ := childIndex_spec (exists_child_eq_witness' .or fs hy)
      have hjx := eval_child_eq_not_witness' .or fs hx _ (List.get_mem fs j)
      have hm : min (childIndex AltOp.or.dual fs (witness AltOp.or) y) S = j := hmin hj
      simp only [hm, j.isLt, ↓reduceDIte]
      exact kwProtocol_solvesMonotone_aux S i₀ .and (fs.get j)
        (hmon _ (List.get_mem fs j)) (hchild j) x y hjx hjy

/-- A monotone alternating formula computing `g` yields a monotone KW round protocol for `g`. -/
theorem kwProtocol_solvesMonotone {d : ℕ} {op : AltOp} {f : AltFormula n d}
    {g : BitString n → Bool} (hmon : f.IsMonotone) (hf : ∀ x, eval op f x = g x) (i₀ : Fin n) :
    (kwProtocol (size f) i₀ op f false).SolvesMonotoneKW g := fun x y hx hy =>
  kwProtocol_solvesMonotone_aux (size f) i₀ op f hmon le_rfl x y
    ((hf x).trans hx) ((hf y).trans hy)

end Cslib.Circuits.Boolean.AltFormula

/-! ### Section 2: Compiling a `KWRoundProtocol` into an exact-depth `AltFormula` -/

namespace Cslib.Communication

section PadAndLift

variable {n : ℕ}

/-- Pad an alternating formula by one depth level while preserving its root operation and meaning
(inserting singleton gates above the leaves). -/
private def padOne : {d : ℕ} → AltFormula n d → AltFormula n (d + 1)
  | 0, l => [l]
  | _ + 1, fs => fs.map padOne

/-- Number of literal occurrences (leaves) in an alternating formula. -/
private def leafCount : {d : ℕ} → AltFormula n d → ℕ
  | 0, _ => 1
  | _ + 1, fs => (fs.map leafCount).sum

private theorem eval_padOne : ∀ {d : ℕ} (op : AltOp) (F : AltFormula n d) (x : BitString n),
    AltFormula.eval op (padOne F) x = AltFormula.eval op F x
  | 0, .and, l, x => by simp [padOne, AltFormula.eval]
  | 0, .or, l, x => by simp [padOne, AltFormula.eval]
  | _ + 1, .and, fs, x => by
    change (fs.map padOne).all (fun g => AltFormula.eval .or g x) =
      fs.all (fun g => AltFormula.eval .or g x)
    rw [List.all_map]
    simp only [Function.comp_def, eval_padOne .or]
  | _ + 1, .or, fs, x => by
    change (fs.map padOne).any (fun g => AltFormula.eval .and g x) =
      fs.any (fun g => AltFormula.eval .and g x)
    rw [List.any_map]
    simp only [Function.comp_def, eval_padOne .and]

private theorem leafCount_padOne : ∀ {d : ℕ} (F : AltFormula n d),
    leafCount (padOne F) = leafCount F
  | 0, _ => rfl
  | _ + 1, fs => by
    change ((fs.map padOne).map leafCount).sum = (fs.map leafCount).sum
    rw [List.map_map]
    simp only [Function.comp_def, leafCount_padOne]

private theorem size_padOne : ∀ {d : ℕ} (F : AltFormula n d),
    AltFormula.size (padOne F) = AltFormula.size F + leafCount F
  | 0, _ => rfl
  | d + 1, fs => by
    change 1 + ((fs.map padOne).map AltFormula.size).sum =
      (1 + (fs.map AltFormula.size).sum) + (fs.map leafCount).sum
    rw [List.map_map]
    have hsum : ∀ ls : List (AltFormula n d),
        (ls.map fun g => AltFormula.size (padOne g)).sum =
          (ls.map AltFormula.size).sum + (ls.map leafCount).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, size_padOne g, ih]
        omega
    change 1 + (fs.map fun g => AltFormula.size (padOne g)).sum = _
    rw [hsum fs]
    omega

private theorem isMonotone_padOne : ∀ {d : ℕ} {F : AltFormula n d},
    F.IsMonotone → (padOne F).IsMonotone
  | 0, l, h => by
    intro g hg
    simp only [padOne, List.mem_singleton] at hg
    exact hg ▸ h
  | _ + 1, fs, h => by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact isMonotone_padOne (h g₀ hg₀)

/-- Prepare a depth-`d` child formula with root `childOp` to be spliced into a depth-`(d + 1)`
parent gate with root `parentOp`: if `childOp ≠ parentOp`, emit `[F]`; if `childOp = parentOp`,
collapse the layer by padding `F`'s children via `padOne`. -/
private def liftToChild : {d : ℕ} → AltOp → AltOp → AltFormula n d → List (AltFormula n d)
  | 0, _, _, l => [l]
  | _ + 1, childOp, parentOp, fs => if childOp = parentOp then fs.map padOne else [fs]

private theorem all_eval_liftToChild_and : ∀ {d : ℕ} (childOp : AltOp) (F : AltFormula n d)
    (x : BitString n),
    (liftToChild childOp .and F).all (fun g => AltFormula.eval .or g x) =
      AltFormula.eval childOp F x
  | 0, .and, l, x => by simp [liftToChild, AltFormula.eval]
  | 0, .or, l, x => by simp [liftToChild, AltFormula.eval]
  | _ + 1, .and, fs, x => by
    change (fs.map padOne).all (fun g => AltFormula.eval .or g x) =
      fs.all (fun g => AltFormula.eval .or g x)
    rw [List.all_map]
    simp only [Function.comp_def, eval_padOne .or]
  | _ + 1, .or, fs, x => by
    simp [liftToChild, AltFormula.eval]

private theorem any_eval_liftToChild_or : ∀ {d : ℕ} (childOp : AltOp) (F : AltFormula n d)
    (x : BitString n),
    (liftToChild childOp .or F).any (fun g => AltFormula.eval .and g x) =
      AltFormula.eval childOp F x
  | 0, .and, l, x => by simp [liftToChild, AltFormula.eval]
  | 0, .or, l, x => by simp [liftToChild, AltFormula.eval]
  | _ + 1, .and, fs, x => by
    simp [liftToChild, AltFormula.eval]
  | _ + 1, .or, fs, x => by
    change (fs.map padOne).any (fun g => AltFormula.eval .and g x) =
      fs.any (fun g => AltFormula.eval .and g x)
    rw [List.any_map]
    simp only [Function.comp_def, eval_padOne .and]

private theorem sum_leafCount_liftToChild : ∀ {d : ℕ} (childOp parentOp : AltOp)
    (F : AltFormula n d),
    ((liftToChild childOp parentOp F).map leafCount).sum = leafCount F
  | 0, _, _, _ => by simp [liftToChild, leafCount]
  | _ + 1, childOp, parentOp, fs => by
    dsimp only [liftToChild]
    split_ifs
    · rw [List.map_map]
      simp only [Function.comp_def, leafCount_padOne]
      rfl
    · simp [leafCount]

private theorem sum_size_liftToChild_le : ∀ {d : ℕ} (childOp parentOp : AltOp)
    (F : AltFormula n d),
    ((liftToChild childOp parentOp F).map AltFormula.size).sum ≤
      AltFormula.size F + leafCount F
  | 0, _, _, _ => by simp [liftToChild, AltFormula.size, leafCount]
  | d + 1, childOp, parentOp, fs => by
    dsimp only [liftToChild]
    split_ifs
    · rw [List.map_map]
      have hsum : ∀ ls : List (AltFormula n d),
          (ls.map fun g => AltFormula.size (padOne g)).sum =
            (ls.map AltFormula.size).sum + (ls.map leafCount).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.sum_cons, size_padOne g, ih]
          omega
      change (fs.map fun g => AltFormula.size (padOne g)).sum ≤ _
      rw [hsum fs]
      simp only [AltFormula.size, leafCount]
      omega
    · simp

private theorem isMonotone_liftToChild : ∀ {d : ℕ} (childOp parentOp : AltOp) {F : AltFormula n d},
    F.IsMonotone → ∀ g ∈ liftToChild childOp parentOp F, g.IsMonotone
  | 0, _, _, l, h, g, hg => by
    simp only [liftToChild, List.mem_singleton] at hg
    exact hg ▸ h
  | _ + 1, childOp, parentOp, fs, h, g, hg => by
    dsimp only [liftToChild] at hg
    split_ifs at hg
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact isMonotone_padOne (h g₀ hg₀)
    · simp only [List.mem_singleton] at hg
      exact hg ▸ h

end PadAndLift

namespace RoundProtocol

variable {X Y M Z : Type*}

/-- Natural root operation of a round protocol: conjunction at Alice's turns (and leaves),
disjunction at Bob's turns. -/
def rootOp : {d : ℕ} → RoundProtocol X Y M Z d → AltOp
  | _, .output _ => .and
  | _, .alice _ _ => .and
  | _, .bob _ _ => .or

open Classical in
/-- Internal compiler from a `d`-round `KWRoundProtocol` restricted to reachable input sets `(A, B)`
into an exact-depth `AltFormula n d`. Only branches reachable from `A` (at Alice's turns) or `B`
(at Bob's turns) are retained, keeping both sets nonempty down to every leaf. -/
private noncomputable def toAltFormulaOn {n : ℕ} [Fintype M] :
    {d : ℕ} → KWRoundProtocol (Fin n) M d → Set (BitString n) → Set (BitString n) → AltFormula n d
  | 0, .output i, _, B => (i, decide (∃ y ∈ B, y i = true))
  | d + 1, .output i, A, B =>
      padOne (toAltFormulaOn (.output i : KWRoundProtocol (Fin n) M d) A B)
  | _ + 1, .alice send next, A, B =>
      ((Finset.univ : Finset M).toList.filter fun m => decide (∃ x ∈ A, send x = m)).flatMap
        fun m => liftToChild (next m).rootOp .and
          (toAltFormulaOn (next m) (A ∩ {x | send x = m}) B)
  | _ + 1, .bob send next, A, B =>
      ((Finset.univ : Finset M).toList.filter fun m => decide (∃ y ∈ B, send y = m)).flatMap
        fun m => liftToChild (next m).rootOp .or
          (toAltFormulaOn (next m) A (B ∩ {y | send y = m}))

open Classical in
private theorem eval_toAltFormulaOn {n : ℕ} [Fintype M] :
    ∀ {d : ℕ} (P : KWRoundProtocol (Fin n) M d) {A B : Set (BitString n)},
      A.Nonempty → B.Nonempty → P.Solves DiffersAt A B →
      (∀ x ∈ A, AltFormula.eval P.rootOp (toAltFormulaOn P A B) x = false) ∧
      (∀ y ∈ B, AltFormula.eval P.rootOp (toAltFormulaOn P A B) y = true)
  | 0, .output i, A, B, hA, hB, hP => by
    obtain ⟨x₀, hx₀⟩ := hA
    obtain ⟨y₀, hy₀⟩ := hB
    constructor
    · intro x hx
      simp only [toAltFormulaOn, AltFormula.eval, Literal.eval]
      by_cases h : ∃ y ∈ B, y i = true
      · obtain ⟨y, hy, hyi⟩ := h
        have hdiff : x i ≠ y i := hP x hx y hy
        rw [decide_eq_true (⟨y, hy, hyi⟩ : ∃ y ∈ B, y i = true), beq_true]
        cases hxi : x i <;> simp_all
      · have hne : x i ≠ y₀ i := hP x hx y₀ hy₀
        have hy0f : y₀ i = false := by
          cases hy0 : y₀ i with
          | false => rfl
          | true => exact absurd ⟨y₀, hy₀, hy0⟩ h
        rw [decide_eq_false h]
        cases hxi : x i <;> simp_all
    · intro y hy
      simp only [toAltFormulaOn, AltFormula.eval, Literal.eval]
      by_cases h : ∃ y' ∈ B, y' i = true
      · obtain ⟨y', hy', hy'i⟩ := h
        have hx0f : x₀ i = false := by
          have := hP x₀ hx₀ y' hy'
          cases hx0 : x₀ i <;> simp_all
        have hyi : y i = true := by
          have := hP x₀ hx₀ y hy
          cases hyb : y i <;> simp_all
        rw [decide_eq_true (⟨y', hy', hy'i⟩ : ∃ y' ∈ B, y' i = true), hyi]
        rfl
      · have hyf : y i = false := by
          cases hyb : y i with
          | false => rfl
          | true => exact absurd ⟨y, hy, hyb⟩ h
        rw [decide_eq_false h, hyf]
        rfl
  | d + 1, .output i, A, B, hA, hB, hP => by
    have ih := eval_toAltFormulaOn (.output i : KWRoundProtocol (Fin n) M d) hA hB hP
    simpa only [toAltFormulaOn, rootOp, eval_padOne] using ih
  | d + 1, .alice send next, A, B, _, hB, hP => by
    constructor
    · intro x hx
      simp only [toAltFormulaOn, rootOp, AltFormula.eval, List.all_eq_false, List.mem_flatMap,
        List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      have hsol : (next (send x)).Solves DiffersAt (A ∩ {x' | send x' = send x}) B := by
        intro x' hx' y hy
        have hxeq : send x' = send x := hx'.2
        have h := hP x' hx'.1 y hy
        simpa only [RoundProtocol.run_alice, hxeq] using h
      have hne : (A ∩ {x' | send x' = send x}).Nonempty := ⟨x, hx, rfl⟩
      have ih := (eval_toAltFormulaOn (next (send x)) hne hB hsol).1 x ⟨hx, rfl⟩
      have hall := all_eval_liftToChild_and (next (send x)).rootOp
        (toAltFormulaOn (next (send x)) (A ∩ {x' | send x' = send x}) B) x
      rw [ih, List.all_eq_false] at hall
      obtain ⟨g, hg, hgx⟩ := hall
      exact ⟨g, ⟨send x, ⟨x, hx, rfl⟩, hg⟩, hgx⟩
    · intro y hy
      simp only [toAltFormulaOn, rootOp, AltFormula.eval, List.all_eq_true, List.mem_flatMap,
        List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      rintro g ⟨m, ⟨x', hx', hxm⟩, hg⟩
      have hsol : (next m).Solves DiffersAt (A ∩ {x | send x = m}) B := by
        intro x hx y' hy'
        have hxeq : send x = m := hx.2
        have h := hP x hx.1 y' hy'
        simpa only [RoundProtocol.run_alice, hxeq] using h
      have hne : (A ∩ {x | send x = m}).Nonempty := ⟨x', hx', hxm⟩
      have ih := (eval_toAltFormulaOn (next m) hne hB hsol).2 y hy
      have hall := all_eval_liftToChild_and (next m).rootOp
        (toAltFormulaOn (next m) (A ∩ {x | send x = m}) B) y
      rw [ih, List.all_eq_true] at hall
      exact hall g hg
  | d + 1, .bob send next, A, B, hA, _, hP => by
    constructor
    · intro x hx
      simp only [toAltFormulaOn, rootOp, AltFormula.eval, List.any_eq_false, List.mem_flatMap,
        List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      rintro g ⟨m, ⟨y', hy', hym⟩, hg⟩
      have hsol : (next m).Solves DiffersAt A (B ∩ {y | send y = m}) := by
        intro x' hx' y hy
        have hyeq : send y = m := hy.2
        have h := hP x' hx' y hy.1
        simpa only [RoundProtocol.run_bob, hyeq] using h
      have hne : (B ∩ {y | send y = m}).Nonempty := ⟨y', hy', hym⟩
      have ih := (eval_toAltFormulaOn (next m) hA hne hsol).1 x hx
      have hany := any_eval_liftToChild_or (next m).rootOp
        (toAltFormulaOn (next m) A (B ∩ {y | send y = m})) x
      rw [ih, List.any_eq_false] at hany
      exact hany g hg
    · intro y hy
      simp only [toAltFormulaOn, rootOp, AltFormula.eval, List.any_eq_true, List.mem_flatMap,
        List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      have hsol : (next (send y)).Solves DiffersAt A (B ∩ {y' | send y' = send y}) := by
        intro x hx y' hy'
        have hyeq : send y' = send y := hy'.2
        have h := hP x hx y' hy'.1
        simpa only [RoundProtocol.run_bob, hyeq] using h
      have hne : (B ∩ {y' | send y' = send y}).Nonempty := ⟨y, hy, rfl⟩
      have ih := (eval_toAltFormulaOn (next (send y)) hA hne hsol).2 y ⟨hy, rfl⟩
      have hany := any_eval_liftToChild_or (next (send y)).rootOp
        (toAltFormulaOn (next (send y)) A (B ∩ {y' | send y' = send y})) y
      rw [ih, List.any_eq_true] at hany
      obtain ⟨g, hg, hgy⟩ := hany
      exact ⟨g, ⟨send y, ⟨y, hy, rfl⟩, hg⟩, hgy⟩

private theorem isMonotone_toAltFormulaOn {n : ℕ} [Fintype M] :
    ∀ {d : ℕ} (P : KWRoundProtocol (Fin n) M d) {A B : Set (BitString n)},
      A.Nonempty → B.Nonempty → P.Solves (fun x y i => ExceedsAt y x i) A B →
      (toAltFormulaOn P A B).IsMonotone
  | 0, .output i, A, B, hA, hB, hP => by
    obtain ⟨x₀, hx₀⟩ := hA
    obtain ⟨y₀, hy₀⟩ := hB
    simp only [toAltFormulaOn, isMonotone_zero, decide_eq_true_eq]
    exact ⟨y₀, hy₀, (hP x₀ hx₀ y₀ hy₀).1⟩
  | d + 1, .output i, A, B, hA, hB, hP =>
    isMonotone_padOne (isMonotone_toAltFormulaOn (.output i : KWRoundProtocol (Fin n) M d) hA hB hP)
  | _ + 1, .alice send next, A, B, _, hB, hP => by
    intro g hg
    simp only [toAltFormulaOn, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq] at hg
    obtain ⟨m, ⟨x', hx', hxm⟩, hgm⟩ := hg
    have hsol : (next m).Solves (fun x y i => ExceedsAt y x i) (A ∩ {x | send x = m}) B := by
      intro x hx y hy
      have hxeq : send x = m := hx.2
      have h := hP x hx.1 y hy
      simpa only [RoundProtocol.run_alice, hxeq] using h
    have hne : (A ∩ {x | send x = m}).Nonempty := ⟨x', hx', hxm⟩
    exact isMonotone_liftToChild (next m).rootOp .and
      (isMonotone_toAltFormulaOn (next m) hne hB hsol) g hgm
  | _ + 1, .bob send next, A, B, hA, _, hP => by
    intro g hg
    simp only [toAltFormulaOn, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq] at hg
    obtain ⟨m, ⟨y', hy', hym⟩, hgm⟩ := hg
    have hsol : (next m).Solves (fun x y i => ExceedsAt y x i) A (B ∩ {y | send y = m}) := by
      intro x hx y hy
      have hyeq : send y = m := hy.2
      have h := hP x hx y hy.1
      simpa only [RoundProtocol.run_bob, hyeq] using h
    have hne : (B ∩ {y | send y = m}).Nonempty := ⟨y', hy', hym⟩
    exact isMonotone_liftToChild (next m).rootOp .or
      (isMonotone_toAltFormulaOn (next m) hA hne hsol) g hgm

private theorem list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (w : β → ℕ) :
    ((l.flatMap f).map w).sum = (l.map fun a => ((f a).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem leafCount_and_size_flatMap_le {n d : ℕ} {M : Type*} [Fintype M]
    (L : List M) (hLlen : L.length ≤ Fintype.card M)
    (parentOp : AltOp) (childOp : M → AltOp) (child : M → AltFormula n d)
    (hchild : ∀ m, leafCount (child m) ≤ (Fintype.card M + 1) ^ d ∧
      AltFormula.size (child m) ≤ d * (Fintype.card M + 1) ^ d) :
    leafCount (d := d + 1) (L.flatMap fun m => liftToChild (childOp m) parentOp (child m)) ≤
      (Fintype.card M + 1) ^ (d + 1) ∧
    AltFormula.size (d := d + 1) (L.flatMap fun m => liftToChild (childOp m) parentOp (child m)) ≤
      (d + 1) * (Fintype.card M + 1) ^ (d + 1) := by
  have hpow_pos : 1 ≤ (Fintype.card M + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨?_, ?_⟩
  · simp only [leafCount, list_sum_map_flatMap]
    have h1 : (L.map fun m =>
        ((liftToChild (childOp m) parentOp (child m)).map leafCount).sum).sum ≤
        L.length * (Fintype.card M + 1) ^ d :=
      Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun m _ => by
        rw [sum_leafCount_liftToChild]
        exact (hchild m).1
    calc _ ≤ L.length * (Fintype.card M + 1) ^ d := h1
      _ ≤ Fintype.card M * (Fintype.card M + 1) ^ d := Nat.mul_le_mul_right _ hLlen
      _ ≤ (Fintype.card M + 1) * (Fintype.card M + 1) ^ d :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (Fintype.card M + 1) ^ (d + 1) := by rw [pow_succ']
  · simp only [AltFormula.size, list_sum_map_flatMap]
    have h1 : (L.map fun m =>
        ((liftToChild (childOp m) parentOp (child m)).map AltFormula.size).sum).sum ≤
        L.length * ((d + 1) * (Fintype.card M + 1) ^ d) :=
      Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun m _ => by
        obtain ⟨hmL, hmS⟩ := hchild m
        exact (sum_size_liftToChild_le _ _ _).trans
          ((Nat.add_le_add hmS hmL).trans_eq (by ring))
    have h2 : 1 ≤ (d + 1) * (Fintype.card M + 1) ^ d := Nat.mul_pos (Nat.succ_pos d) hpow_pos
    calc 1 + _ ≤ (d + 1) * (Fintype.card M + 1) ^ d +
            Fintype.card M * ((d + 1) * (Fintype.card M + 1) ^ d) :=
          Nat.add_le_add h2 (h1.trans (Nat.mul_le_mul_right _ hLlen))
      _ = (d + 1) * (Fintype.card M + 1) ^ (d + 1) := by rw [pow_succ']; ring

open Classical in
private theorem leafCount_and_size_toAltFormulaOn_le {n : ℕ} [Fintype M] :
    ∀ {d : ℕ} (P : KWRoundProtocol (Fin n) M d) (A B : Set (BitString n)),
      leafCount (toAltFormulaOn P A B) ≤ (Fintype.card M + 1) ^ d ∧
      AltFormula.size (toAltFormulaOn P A B) ≤ d * (Fintype.card M + 1) ^ d
  | 0, .output _, _, _ => by simp [leafCount, AltFormula.size]
  | d + 1, .output i, A, B => by
    obtain ⟨hL, hS⟩ :=
      leafCount_and_size_toAltFormulaOn_le (.output i : KWRoundProtocol (Fin n) M d) A B
    have hpow : (Fintype.card M + 1) ^ d ≤ (Fintype.card M + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
    refine ⟨?_, ?_⟩
    · rw [toAltFormulaOn, leafCount_padOne]
      exact hL.trans hpow
    · rw [toAltFormulaOn, size_padOne]
      calc AltFormula.size (toAltFormulaOn (.output i : KWRoundProtocol (Fin n) M d) A B) +
            leafCount (toAltFormulaOn (.output i : KWRoundProtocol (Fin n) M d) A B)
          ≤ d * (Fintype.card M + 1) ^ d + (Fintype.card M + 1) ^ d := Nat.add_le_add hS hL
        _ = (d + 1) * (Fintype.card M + 1) ^ d := by ring
        _ ≤ (d + 1) * (Fintype.card M + 1) ^ (d + 1) := Nat.mul_le_mul_left _ hpow
  | _ + 1, .alice send next, A, B =>
    leafCount_and_size_flatMap_le _
      (by
        simpa only [Finset.length_toList, Finset.card_univ] using
          List.length_filter_le (fun m => decide (∃ x ∈ A, send x = m))
            (Finset.univ : Finset M).toList)
      .and (fun m => (next m).rootOp) (fun m => toAltFormulaOn (next m) (A ∩ {x | send x = m}) B)
      fun m => leafCount_and_size_toAltFormulaOn_le (next m) _ B
  | _ + 1, .bob send next, A, B =>
    leafCount_and_size_flatMap_le _
      (by
        simpa only [Finset.length_toList, Finset.card_univ] using
          List.length_filter_le (fun m => decide (∃ y ∈ B, send y = m))
            (Finset.univ : Finset M).toList)
      .or (fun m => (next m).rootOp) (fun m => toAltFormulaOn (next m) A (B ∩ {y | send y = m}))
      fun m => leafCount_and_size_toAltFormulaOn_le (next m) A _

open Classical in
/-- Root operation paired with `RoundProtocol.toAltFormula`: `P.rootOp` when `f` is non-constant,
`.and` for constant `true`, and `.or` for constant `false`. -/
noncomputable def toAltOp {n d : ℕ} (f : BitString n → Bool)
    (P : KWRoundProtocol (Fin n) M (d + 1)) : AltOp :=
  if (∃ x, f x = false) ∧ (∃ y, f y = true) then P.rootOp
  else if ∃ y, f y = true then .and
  else .or

open Classical in
/-- Compile any `(d + 1)`-round `KWRoundProtocol` with finite alphabet `M` into an exact-depth
`AltFormula n (d + 1)`. Consecutive same-speaker rounds are collapsed without increasing depth. -/
noncomputable def toAltFormula {n d : ℕ} [Fintype M] (f : BitString n → Bool)
    (P : KWRoundProtocol (Fin n) M (d + 1)) : AltFormula n (d + 1) :=
  if (∃ x, f x = false) ∧ (∃ y, f y = true) then
    toAltFormulaOn P {x | f x = false} {y | f y = true}
  else []

/-- **Correctness of `toAltFormula`**: if `P` solves `KW(f)`, then `P.toAltFormula f` evaluated at
root `P.toAltOp f` computes `f` on every input `x`. -/
theorem eval_toAltFormula_eq {n d : ℕ} [Fintype M] {f : BitString n → Bool}
    {P : KWRoundProtocol (Fin n) M (d + 1)} (hP : P.SolvesKW f) (x : BitString n) :
    AltFormula.eval (P.toAltOp f) (P.toAltFormula f) x = f x := by
  classical
  unfold toAltOp toAltFormula
  split_ifs with hboth htrue
  · have hA : ({x | f x = false} : Set (BitString n)).Nonempty := hboth.1
    have hB : ({y | f y = true} : Set (BitString n)).Nonempty := hboth.2
    have hev := eval_toAltFormulaOn P hA hB (solvesKW_iff_solves.mp hP)
    cases hfx : f x with
    | false => exact hev.1 x hfx
    | true => exact hev.2 x hfx
  · have hfx : f x = true := by
      cases hx : f x with
      | true => rfl
      | false => exact absurd ⟨⟨x, hx⟩, htrue⟩ hboth
    simp [AltFormula.eval, hfx]
  · have hfx : f x = false := by
      cases hx : f x with
      | false => rfl
      | true => exact absurd ⟨x, hx⟩ htrue
    simp [AltFormula.eval, hfx]

/-- **Size upper bound for `toAltFormula`**: at most `(d + 1) * (|M| + 1) ^ (d + 1)` gates. -/
theorem size_toAltFormula_le {n d : ℕ} [Fintype M] (f : BitString n → Bool)
    (P : KWRoundProtocol (Fin n) M (d + 1)) :
    AltFormula.size (P.toAltFormula f) ≤ (d + 1) * (Fintype.card M + 1) ^ (d + 1) := by
  classical
  unfold toAltFormula
  split_ifs
  · exact (leafCount_and_size_toAltFormulaOn_le P _ _).2
  · have h1 : 1 ≤ (Fintype.card M + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 1 ≤ (d + 1) * (Fintype.card M + 1) ^ (d + 1) :=
      Nat.mul_pos (Nat.succ_pos d) h1
    simpa [AltFormula.size] using h2

/-- **Monotonicity preservation**: if `P` solves the monotone KW game of `f`, then
`P.toAltFormula f` uses only positive literals `(i, true)`. -/
theorem isMonotone_toAltFormula {n d : ℕ} [Fintype M] {f : BitString n → Bool}
    {P : KWRoundProtocol (Fin n) M (d + 1)} (hP : P.SolvesMonotoneKW f) :
    (P.toAltFormula f).IsMonotone := by
  classical
  unfold toAltFormula
  split_ifs with hboth
  · exact isMonotone_toAltFormulaOn P hboth.1 hboth.2 (solvesMonotoneKW_iff_solves.mp hP)
  · simp [AltFormula.IsMonotone]

/-- Every Boolean function admitting a monotone KW round protocol is monotone. -/
theorem monotone_of_solvesMonotoneKW {n d : ℕ} {f : BitString n → Bool}
    {P : KWRoundProtocol (Fin n) M d} (hP : P.SolvesMonotoneKW f) :
    Monotone f := by
  intro x y hxy
  cases hfx : f x with
  | false => exact Bool.false_le _
  | true =>
    cases hfy : f y with
    | true => exact le_rfl
    | false =>
      obtain ⟨hxi, hyi⟩ := hP y x hfy hfx
      have hle := hxy (P.run y x)
      rw [hxi, hyi] at hle
      exact absurd (hle rfl) Bool.false_ne_true

end RoundProtocol

/-! ### Section 3: Quantitative two-way bounded-alternation KW characterizations -/

/-- **Forward bounded-alternation KW (general)**: a depth-`d` alternating formula of size `≤ S`
computing `f` on `n ≥ 1` bits yields a `d`-round `KWRoundProtocol` over `Fin (S + 1 + 2 * n)`. -/
theorem exists_kwRoundProtocol_of_altFormula {n d S : ℕ} [NeZero n] {f : BitString n → Bool}
    {op : AltOp} {F : AltFormula n d} (hF : ∀ x, AltFormula.eval op F x = f x)
    (hS : AltFormula.size F ≤ S) :
    ∃ P : KWRoundProtocol (Fin n) (Fin (S + 1 + 2 * n)) d, P.SolvesKW f := by
  let M := Fin (S + 1) ⊕ Literal (Fin n)
  have hcard : Fintype.card M = S + 1 + 2 * n := by
    simp only [M, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    ring
  let e : M ≃ Fin (S + 1 + 2 * n) := (Fintype.equivFin M).trans (finCongr hcard)
  let P₀ := AltFormula.kwProtocol S ⟨0, NeZero.pos n⟩ op F false
  have hP₀ : P₀.SolvesKW f := fun x y hx hy =>
    AltFormula.kwProtocol_solves S ⟨0, NeZero.pos n⟩ op F hS false x y
      ((hF x).trans hx) ((hF y).trans hy)
  exact ⟨P₀.mapAlphabet e, hP₀.mapAlphabet e⟩

/-- **Backward bounded-alternation KW (general)**: any `d`-round `KWRoundProtocol` (`d ≥ 1`) over a
finite alphabet `M` solving `KW(f)` yields an exact-depth `AltFormula n d` computing `f` of size at
most `d * (|M| + 1) ^ d`. -/
theorem exists_altFormula_of_kwRoundProtocol {n d : ℕ} (hd : 1 ≤ d) {M : Type*} [Fintype M]
    {f : BitString n → Bool} {P : KWRoundProtocol (Fin n) M d} (hP : P.SolvesKW f) :
    ∃ (op : AltOp) (F : AltFormula n d),
      (∀ x, AltFormula.eval op F x = f x) ∧
      AltFormula.size F ≤ d * (Fintype.card M + 1) ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact ⟨P.toAltOp f, P.toAltFormula f, P.eval_toAltFormula_eq hP, P.size_toAltFormula_le f⟩

/-- **Forward bounded-alternation KW (monotone)**: a monotone depth-`d` alternating formula of size
`≤ S` computing `f` on `n ≥ 1` bits yields a `d`-round monotone `KWRoundProtocol` over
`Fin (S + 1 + 2 * n)`. -/
theorem exists_monotone_kwRoundProtocol_of_altFormula {n d S : ℕ} [NeZero n]
    {f : BitString n → Bool} {op : AltOp} {F : AltFormula n d} (hmon : F.IsMonotone)
    (hF : ∀ x, AltFormula.eval op F x = f x) (hS : AltFormula.size F ≤ S) :
    ∃ P : KWRoundProtocol (Fin n) (Fin (S + 1 + 2 * n)) d, P.SolvesMonotoneKW f := by
  let M := Fin (S + 1) ⊕ Literal (Fin n)
  have hcard : Fintype.card M = S + 1 + 2 * n := by
    simp only [M, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    ring
  let e : M ≃ Fin (S + 1 + 2 * n) := (Fintype.equivFin M).trans (finCongr hcard)
  let P₀ := AltFormula.kwProtocol S ⟨0, NeZero.pos n⟩ op F false
  have hP₀ : P₀.SolvesMonotoneKW f := fun x y hx hy =>
    AltFormula.kwProtocol_solvesMonotone_aux S ⟨0, NeZero.pos n⟩ op F hmon hS x y
      ((hF x).trans hx) ((hF y).trans hy)
  exact ⟨P₀.mapAlphabet e, hP₀.mapAlphabet e⟩

/-- **Backward bounded-alternation KW (monotone)**: any `d`-round monotone `KWRoundProtocol`
(`d ≥ 1`) over a finite alphabet `M` solving `KW^{mon}(f)` yields a monotone exact-depth
`AltFormula n d` computing `f` of size at most `d * (|M| + 1) ^ d`. -/
theorem exists_monotone_altFormula_of_kwRoundProtocol {n d : ℕ} (hd : 1 ≤ d) {M : Type*}
    [Fintype M] {f : BitString n → Bool} {P : KWRoundProtocol (Fin n) M d}
    (hP : P.SolvesMonotoneKW f) :
    ∃ (op : AltOp) (F : AltFormula n d),
      F.IsMonotone ∧ (∀ x, AltFormula.eval op F x = f x) ∧
      AltFormula.size F ≤ d * (Fintype.card M + 1) ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact ⟨P.toAltOp f, P.toAltFormula f, P.isMonotone_toAltFormula hP,
    P.eval_toAltFormula_eq hP.solvesKW, P.size_toAltFormula_le f⟩

/-- **Two-Way Bounded-Round Monotone KW Equivalence (polynomial-size/alphabet form)**: for every
fixed `d ≥ 1`, a language is decided on all `n ≥ 1` by monotone depth-`d` alternating formulas of
polynomial size iff its monotone KW game is solved on all `n ≥ 1` by `d`-round protocols with
polynomially bounded finite alphabets. -/
theorem exists_monotone_altFormula_iff_exists_monotone_kwRoundProtocol {d : ℕ} (hd : 1 ≤ d)
    (L : Language Bool) :
    (∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ (n : ℕ), 1 ≤ n →
      ∃ (op : AltOp) (F : AltFormula n d),
        F.IsMonotone ∧ (∀ x, AltFormula.eval op F x = L.slice n x) ∧ AltFormula.size F ≤ s n) ↔
    (∃ m : ℕ → ℕ, PolynomiallyBounded m ∧ ∀ (n : ℕ), 1 ≤ n →
      ∃ P : KWRoundProtocol (Fin n) (Fin (m n)) d, P.SolvesMonotoneKW (L.slice n)) := by
  constructor
  · rintro ⟨s, hs, hF⟩
    refine ⟨fun n => s n + 1 + 2 * n, by fun_prop, fun n hn => ?_⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨op, F, hmon, hev, hsz⟩ := hF n hn
    exact exists_monotone_kwRoundProtocol_of_altFormula hmon hev hsz
  · rintro ⟨m, hm, hP⟩
    refine ⟨fun n => d * (m n + 1) ^ d, by fun_prop, fun n hn => ?_⟩
    obtain ⟨P, hsol⟩ := hP n hn
    obtain ⟨op, F, hmon, hev, hsz⟩ := exists_monotone_altFormula_of_kwRoundProtocol hd hsol
    exact ⟨op, F, hmon, hev, by simpa only [Fintype.card_fin] using hsz⟩

end Cslib.Communication
