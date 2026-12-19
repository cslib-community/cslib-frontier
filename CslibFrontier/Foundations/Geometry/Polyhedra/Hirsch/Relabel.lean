/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.LocalTests

/-!
# Hirsch construction: `Relabel`

Formalizes the `Relabel` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `cells`, `tables`, `Equivariant`.

## Main results

* `tables_apply`, `tables_id`, `bias_cells`, `Valid.invariant`, `Valid.atom_same`, `weight`, and 4
  further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Relabel` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Dials

variable {I : Type*} (u : Dials) (e : Equiv.Perm I)

open Classical in
/-- Definition `cells` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
def cells : Equiv.Perm (u.Cell I) :=
  (Equiv.refl _).prodCongr (e.sumCongr ((Equiv.refl _).prodCongr e.finsetCongr))

open Classical in
/-- Definition `tables` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
def tables := (u.cells e).arrowCongr (Equiv.refl Bool)

open Classical in
/-- Theorem `tables_apply` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem tables_apply (x : Table (u.Cell I)) (b : u.Cell I) : u.tables e x (u.cells e b) = x b := by
  simp [tables, Equiv.arrowCongr_apply]

open Classical in
/-- Theorem `tables_id` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem tables_id (x : Table (u.Cell I)) : u.tables (Equiv.refl I) x = x := by
  have h : u.cells (Equiv.refl I) = Equiv.refl _ := by
    apply Equiv.ext
    rintro ⟨k, i | ⟨j, s⟩⟩ <;> simp [cells]
  ext
  simp [tables, h]

open Classical in
/-- Theorem `bias_cells` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem bias_cells (b : u.Cell I) : u.bias (u.cells e b) = u.bias b := by
  rcases b with ⟨k, i | ⟨j, s⟩⟩
  · rfl
  · change Real.exp (_ * _ ^ (s.map e.toEmbedding).card) = _
    rw [Finset.card_map]
    rfl

variable [Fintype I] {u} (v : u.Valid)

open Classical in
/-- Theorem `Valid.invariant` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem Valid.invariant (E : Table (u.Cell I) → Prop) :
    v.coin.law.prob (fun x => E (u.tables e x)) = v.coin.law.prob E := by
  apply Law.preserve
  intro x
  change (∏ b, (v.coin.bit b).mass (u.tables e x b)) = ∏ b, (v.coin.bit b).mass (x b)
  rw [← Equiv.prod_comp (u.cells e)]
  simp only [tables_apply, Coins.bit, Valid.coin, bias_cells]

open Classical in
/-- Theorem `Valid.atom_same` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem Valid.atom_same (k : Fin (u.h + 1)) (i : I) (x : Table (u.Cell I)) :
    i ∈ (v.atom k).pins.success x ↔ e i ∈ (v.atom k).pins.success (u.tables e x) := by
  simp only [Coins.Raw.mem, Valid.atom, Coins.All, Finset.mem_singleton, forall_eq]
  exact iff_of_eq (congrArg (· = true) (u.tables_apply e x (k,.inl i)).symm)

end Cslib.Polyhedra.Hirsch.Layer.Dials

namespace Cslib.Polyhedra.Hirsch.Layer.Pins

variable {I Ω : Type*} [Fintype Ω] {p : Law Ω} {pins pins' : Pins p I}
  {e : Equiv.Perm I} {f : Equiv.Perm Ω}

open Classical in
/-- `Equivariant` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
structure Equivariant (pins pins' : Pins p I) (e : Equiv.Perm I) (f : Equiv.Perm Ω) : Prop where
  /-- Field `rate` of `Equivariant`. -/
  rate : pins.rate = pins'.rate
  /-- Field `law` of `Equivariant`. -/
  law : ∀ E, p.prob (fun x => E (f x)) = p.prob E
  /-- Field `success` of `Equivariant`. -/
  success : ∀ i x, i ∈ pins.success x ↔ e i ∈ pins'.success (f x)

namespace Equivariant

variable (h : pins.Equivariant pins' e f)
include h

open Classical in
/-- Theorem `weight` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem weight (s : Finset I) : pins.weight s = pins'.weight (e.finsetCongr s) := by
  simp [Pins.weight, h.rate]

open Classical in
/-- Theorem `mass` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem mass (B : Finset (Finset I)) : pins.mass B = pins'.mass (e.finsetCongr.finsetCongr B) := by
  simp only [Pins.mass, Equiv.finsetCongr_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => h.weight s

open Classical in
/-- Theorem `subset` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem subset (s : Finset I) (x : Ω) :
    s ⊆ pins.success x ↔ e.finsetCongr s ⊆ pins'.success (f x) := by
  constructor
  · intro h' j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (h.success _ _).mp (h' hi)
  · exact fun hh i hi => (h.success _ _).mpr (hh (by simpa using hi))

open Classical in
/-- Theorem `given` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem given {E E' : Ω → Prop} (he : ∀ x, E x ↔ E' (f x)) (s : Finset I) :
    pins.given E s = pins'.given E' (e.finsetCongr s) := by
  unfold Pins.given Pins.joint
  rw [h.weight, ← h.law (fun x => E' x ∧ e.finsetCongr s ⊆ pins'.success x)]
  exact congrArg (· / _) (p.eq_prob fun x => and_congr (he x) (h.subset s x))

open Classical in
/-- Theorem `screen` in the `Relabel` stage of [OpenAI2026Hirsch]. -/
theorem screen {K : ℕ} (t : Thresholds K) {E E' : Ω → Prop} (he : ∀ x, E x ↔ E' (f x)) (x : Ω) :
    pins.Screen t E x ↔ pins'.Screen t E' (f x) := by
  unfold Screen Compatible
  rw [he x]
  apply and_congr_right
  intro _
  constructor
  · intro hh s hs hk
    obtain ⟨s, rfl⟩ := e.finsetCongr.surjective s
    have card : (e.finsetCongr s).card = s.card := Finset.card_map _
    rw [card, ← h.given he]
    exact hh _ ((h.subset _ x).mpr hs) (card ▸ hk)
  · intro hh s hs hk
    have card : (e.finsetCongr s).card = s.card := Finset.card_map _
    rw [h.given he s, ← card]
    exact hh _ ((h.subset _ x).mp hs) (card.symm ▸ hk)

end Equivariant
end Cslib.Polyhedra.Hirsch.Layer.Pins
