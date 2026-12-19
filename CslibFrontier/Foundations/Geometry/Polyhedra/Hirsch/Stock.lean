/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Sizing

/-!
# Hirsch construction: `Stock`

Formalizes the `Stock` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `History`, `Ticket`, `ticket`, `phase`, `east`, `side`, and 7 further entries.

## Main results

* `card_history`, `phase_lt`, `tagged`, `fresh_tag`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Stock` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Dials

variable (u : Dials)

open Classical in
/-- Definition `History` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def History : ℕ → Type
  | 0 => Unit
  | k + 1 => (History k × u.Scale) × u.Bin

open Classical in
instance histories (k : ℕ) : Fintype (u.History k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((u.History k × u.Scale) × u.Bin))

open Classical in
/-- Theorem `card_history` in the `Stock` stage of [OpenAI2026Hirsch]. -/
theorem card_history (k : ℕ) : Fintype.card (u.History k) = (2 ^ u.h * (u.J + 1)) ^ k := by
  induction k with
  | zero =>
    change Fintype.card Unit = 1
    exact Fintype.card_unique
  | succ k ih =>
    change Fintype.card ((u.History k × u.Scale) × u.Bin) = _
    simp [ih, Scale, Bin, pow_succ, mul_assoc]

open Classical in
/-- Definition `Ticket` in the `Stock` stage of [OpenAI2026Hirsch]. -/
abbrev Ticket := Σ k : Fin u.h, (u.History k × u.Scale) × Option u.Bin

open Classical in
/-- Definition `ticket` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def ticket {k : ℕ} (hk : k < u.h) (prev : u.History k) (c : u.Scale)
    (bin : Option u.Bin) : u.Ticket :=
  ⟨⟨k, hk⟩, (prev, c), bin⟩

open Classical in
/-- Definition `phase` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def phase : u.Ticket → ℕ
  | ⟨k, _, bin⟩ => 2 * k.val + if bin.isSome then 1 else 0

open Classical in
/-- Theorem `phase_lt` in the `Stock` stage of [OpenAI2026Hirsch]. -/
theorem phase_lt (a : u.Ticket) : u.phase a < 2 * u.h := by
  rcases a with ⟨k, _, bin⟩
  have := k.isLt
  simp only [phase]
  split <;> omega

open Classical in
/-- Definition `east` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def east : ∀ k, u.History k → Bool
  | 0, _ => true
  | k + 1, ((prev, _), b) => !(u.dir (east k prev) b)

open Classical in
/-- Definition `side` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def side : u.Ticket → Bool
  | ⟨k, (prev, _), _⟩ => u.east k prev

open Classical in
/-- Definition `Cell` in the `Stock` stage of [OpenAI2026Hirsch]. -/
abbrev Cell (I : Type*) := Fin (u.h + 1) × (I ⊕ (Fin u.J × Finset I))

variable {I : Type*} [Fintype I]

open Classical in
/-- Definition `stamp` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def stamp : Stamp (u.Cell I) I where
  age b := b.1
  keys b := b.2.elim (fun i => {i}) Prod.snd
  pin b := b.2.isLeft

open Classical in
/-- Definition `bias` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def bias (b : u.Cell I) : ℝ :=
  match b.2 with
  | .inl _ => if b.1.val = 0 then u.p else u.z
  | .inr (j, s) => Real.exp ((-4 * u.L / price u.t j) * u.rate (b.1.val - 1) ^ s.card)

variable {u} (v : u.Valid)

open Classical in
/-- Definition `Valid.coin` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def Valid.coin : Coins (u.Cell I) where
  bias := u.bias
  pos := by
    rintro ⟨k, i | ⟨j, s⟩⟩
    · simp only [bias]
      split <;> first | exact v.initial | exact v.thin
    · exact Real.exp_pos _
  le_one := by
    rintro ⟨k, i | ⟨j, s⟩⟩
    · simp only [bias]
      split <;> first | exact v.initial_le.trans v.target | exact v.thin_le
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (v.rate_pos _).le _)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [v.lambda]) (by
      linarith [price_low v.tpos j.val, v.tpos])

namespace Valid

open Classical in
/-- Definition `atom` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def atom (k : Fin (u.h + 1)) : (v.coin (I := I)).Raw I where
  bits i := {(k,.inl i)}
  rate := if k.val = 0 then u.p else u.z
  pos := by split <;> first | exact v.initial | exact v.thin
  weight i := by simp [Coins.weight, coin, bias]
  unique i j h := by simp [h]

open Classical in
omit [Fintype I] in
/-- Theorem `tagged` in the `Stock` stage of [OpenAI2026Hirsch]. -/
theorem tagged (k : Fin (u.h + 1)) : u.stamp.Tagged (v.atom (I := I) k) k.val := by
  intro i b hb
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨rfl, le_rfl, rfl⟩

open Classical in
/-- Definition `fresh` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def fresh {k : ℕ} (hk : k < u.h) := v.atom (I := I) ⟨k + 1, by omega⟩

open Classical in
omit [Fintype I] in
/-- Theorem `fresh_tag` in the `Stock` stage of [OpenAI2026Hirsch]. -/
theorem fresh_tag {k : ℕ} (hk : k < u.h) : u.stamp.Fresh (v.fresh (I := I) hk) k :=
  ⟨v.tagged _, fun _ _ hb => by rw [Finset.mem_singleton.mp hb]; rfl⟩

open Classical in
/-- Definition `foil` in the `Stock` stage of [OpenAI2026Hirsch]. -/
def foil {k : ℕ} (hk : k < u.h) {r : ℝ} (he : r = u.rate k) (j : Fin u.J) :
    Foil (v.coin (I := I)) u.stamp (k + 1) r u.L (price u.t j) where
  index s := (⟨k + 1, by omega⟩,.inr (j, s))
  age _ := rfl
  keys _ := rfl
  barrier _ := by simp [stamp]
  bias _ := by simp [coin, bias, he]
  positive := by linarith [price_low v.tpos j.val, v.tpos]
  nonneg := v.lambda

end Valid
end Cslib.Polyhedra.Hirsch.Layer.Dials
