/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LayeredBound
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Making threshold circuits layered

This module removes the hypothesis "layered" from Corollary 4 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997]. A leveled circuit of depth `d` becomes
a layered one (`LeveledCircuit.layer`) on the slots `(gate j or variable x) × level ℓ ≤ d`
(`LeveledCircuit.Slot`):

* the slot `(j, level j)` is the gate `j` itself, reading the slots one level below;
* a slot `(j, ℓ)` with `ℓ > level j` copies gate `j`, and a slot `(x, ℓ)` with `ℓ ≥ 1` copies the
  variable `x`; copies have weight and threshold `c > 0` and exist only where some gate above
  level `ℓ` reads `j` or `x` (`LeveledCircuit.NeedsGate`, `LeveledCircuit.NeedsInput`).

Every active slot computes the value of its gate or variable (`LeveledCircuit.eval_layer`), and the
layered circuit has at most `d + 2` times as many wires (`LeveledCircuit.wires_layer_le`). The
original states that the conversion costs a factor `d` in the number of wires and does not carry
it out.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.layer`: the layered circuit.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.isLayered_layer`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.eval_layer`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.wires_layer_le`: the construction
  is layered, keeps the gate values and multiplies the wires by at most `d + 2`.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.parity_wire_bound_general`: Corollary 4 for
  leveled circuits that need not be layered.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 6][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [IsOrderedAddMonoid R] in
/-- A copy gate with weight and threshold `c > 0` passes its input through. -/
private theorem decide_copy {c : R} (hc : 0 < c) (y : Bool) :
    decide (c ≤ (if y then c else 0)) = y := by
  cases y <;> simp [not_le.2 hc]

namespace LeveledCircuit

variable (C : LeveledCircuit n R) (d : ℕ) (c : R)

/-- Some gate above level `m` reads gate `j`. -/
@[expose] def NeedsGate (j : Fin C.N) (m : ℕ) : Prop := ∃ i, C.v i j ≠ 0 ∧ m < C.level i
/-- Some gate above level `m` reads the variable `x`. -/
@[expose] def NeedsInput (x : Fin n) (m : ℕ) : Prop := ∃ i, C.w i x ≠ 0 ∧ m < C.level i

variable {C} in
private theorem NeedsGate.mono {j : Fin C.N} {m m' : ℕ} (h : C.NeedsGate j m)
    (hm : m' ≤ m) : C.NeedsGate j m' :=
  let ⟨i, h1, h2⟩ := h; ⟨i, h1, by omega⟩

variable {C} in
private theorem NeedsInput.mono {x : Fin n} {m m' : ℕ} (h : C.NeedsInput x m)
    (hm : m' ≤ m) : C.NeedsInput x m' :=
  let ⟨i, h1, h2⟩ := h; ⟨i, h1, by omega⟩

/-- The slots of the layered circuit: a gate or a variable together with a level `≤ d`. -/
abbrev Slot := (Fin C.N ⊕ Fin n) × Fin (d + 1)

/-- The level of a slot; slots that are never used get level one. -/
@[expose] def slotLevel : C.Slot d → ℕ
  | (Sum.inl j, ℓ) => if C.level j ≤ ℓ.val then ℓ.val else 1
  | (Sum.inr _, ℓ) => if 1 ≤ ℓ.val then ℓ.val else 1

open Classical in
/-- The input weights of a slot: gates of level one keep theirs, and the copies of a variable on
level one read it with weight `c`. -/
@[expose] noncomputable def slotW : C.Slot d → Fin n → R
  | (Sum.inl j, ℓ), x => if ℓ.val = C.level j ∧ C.level j = 1 then C.w j x else 0
  | (Sum.inr y, ℓ), x => if ℓ.val = 1 ∧ x = y ∧ C.NeedsInput y 1 then c else 0

open Classical in
/-- The weights between slots: a gate reads the slots of its inputs one level below, and a copy
reads the slot of its gate or variable one level below with weight `c`. -/
@[expose] noncomputable def slotV : C.Slot d → C.Slot d → R
  | (Sum.inl j, ℓ), (Sum.inl i, ℓ') =>
      if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val then C.v j i
      else if i = j ∧ C.level j < ℓ.val ∧ C.NeedsGate j ℓ.val ∧ ℓ'.val + 1 = ℓ.val then c else 0
  | (Sum.inl j, ℓ),
      (Sum.inr x, ℓ') => if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val then C.w j x else 0
  | (Sum.inr _, _), (Sum.inl _, _) => 0
  | (Sum.inr y, ℓ), (Sum.inr x, ℓ') =>
      if x = y ∧ 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val ∧ ℓ'.val + 1 = ℓ.val then c else 0

/-- The thresholds of the slots: gates keep theirs, copies get threshold `c`. -/
@[expose] def slotB : C.Slot d → R
  | (Sum.inl j, ℓ) => if ℓ.val = C.level j then C.b j else c
  | (Sum.inr _, _) => c

/-- Slots have level at least one. -/
theorem one_le_slotLevel (s : C.Slot d) : 1 ≤ C.slotLevel d s := by
  rcases s with ⟨j | y, ℓ⟩
  · have := C.one_le_level j; simp only [slotLevel]; split_ifs <;> omega
  · simp only [slotLevel]; split_ifs <;> omega

/-- Slots have level at most `d`. -/
theorem slotLevel_le (hd1 : 1 ≤ d) (s : C.Slot d) : C.slotLevel d s ≤ d := by
  rcases s with ⟨j | y, ℓ⟩ <;> (have := ℓ.isLt; simp only [slotLevel]; split_ifs <;> omega)

/-- Only slots of level one read inputs. -/
theorem slotLevel_of_slotW_ne_zero (s : C.Slot d) (x : Fin n)
    (h : C.slotW d c s x ≠ 0) : C.slotLevel d s = 1 := by
  rcases s with ⟨j | y, ℓ⟩
  · simp only [slotW] at h
    split_ifs at h with h1
    · simp only [slotLevel]; split_ifs <;> omega
    · exact absurd rfl h
  · simp only [slotW] at h
    split_ifs at h with h1
    · simp only [slotLevel]; split_ifs <;> omega
    · exact absurd rfl h

/-- Wires between slots join neighboring levels. -/
theorem slotLevel_of_slotV_ne_zero (s t : C.Slot d)
    (h : C.slotV d c s t ≠ 0) : C.slotLevel d s = C.slotLevel d t + 1 := by
  rcases s with ⟨j | y, ℓ⟩ <;> rcases t with ⟨i | x, ℓ'⟩
  · simp only [slotV] at h
    split_ifs at h with h1 h2
    · have hlt : C.level i < C.level j := by
        by_contra h3; exact h (C.v_eq_zero j i h3)
      simp only [slotLevel]; split_ifs <;> omega
    · obtain ⟨rfl, h3, -, h4⟩ := h2
      have := C.one_le_level i
      simp only [slotLevel]; split_ifs <;> omega
    · exact absurd rfl h
  · simp only [slotV] at h
    split_ifs at h with h1
    · have := C.one_le_level j
      simp only [slotLevel]; split_ifs <;> omega
    · exact absurd rfl h
  · simp [slotV] at h
  · simp only [slotV] at h
    split_ifs at h with h1
    · simp only [slotLevel]; split_ifs <;> omega
    · exact absurd rfl h

/-- The numbering of the slots. -/
@[expose] def slotEquiv : C.Slot d ≃ Fin ((C.N + n) * (d + 1)) :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- The layered circuit on the slots. -/
@[expose, reducible] noncomputable def layer : LeveledCircuit n R where
  N := (C.N + n) * (d + 1)
  level j := C.slotLevel d ((C.slotEquiv d).symm j)
  one_le_level j := C.one_le_slotLevel d _
  w j := C.slotW d c ((C.slotEquiv d).symm j)
  v j i := C.slotV d c ((C.slotEquiv d).symm j) ((C.slotEquiv d).symm i)
  b j := C.slotB d c ((C.slotEquiv d).symm j)
  v_eq_zero j i h := by
    by_contra hne
    apply h
    have := C.slotLevel_of_slotV_ne_zero d c _ _ hne
    omega


/-- The circuit on the slots is layered. -/
theorem isLayered_layer : (C.layer d c).IsLayered :=
  ⟨fun _ x h => C.slotLevel_of_slotW_ne_zero d c _ x h,
    fun _ _ h => C.slotLevel_of_slotV_ne_zero d c _ _ h⟩

private theorem sum_layer {M : Type*} [AddCommMonoid M] (g : Fin (C.layer d c).N → M) :
    ∑ j, g j = ∑ t, g (C.slotEquiv d t) := (Equiv.sum_comp (C.slotEquiv d) g).symm

/-- The slots that matter: the gates themselves and the copies that some gate above reads. -/
@[expose] def Active : C.Slot d → Prop
  | (Sum.inl j, ℓ) => ℓ.val = C.level j ∨ (C.level j < ℓ.val ∧ C.NeedsGate j ℓ.val)
  | (Sum.inr x, ℓ) => 1 ≤ ℓ.val ∧ C.NeedsInput x ℓ.val

/-- The value a slot should compute: the value of its gate or variable. -/
@[expose] def slotValue (α : BitString n) : C.Slot d → Bool
  | (Sum.inl j, _) => C.eval α j
  | (Sum.inr x, _) => α x

private theorem sum_slot {M : Type*} [AddCommMonoid M] (g : C.Slot d → M) :
    ∑ t, g t = ∑ i, ∑ ℓ, g (Sum.inl i, ℓ) + ∑ x, ∑ ℓ, g (Sum.inr x, ℓ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]

variable {c}

/-- Every active slot of the layered circuit computes the value of its gate or variable. -/
theorem eval_layer (hc : 0 < c) (α : BitString n) : ∀ m, ∀ s, C.slotLevel d s = m → C.Active d s →
    (C.layer d c).eval α (C.slotEquiv d s) = C.slotValue d α s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s hs ha
  rw [(C.layer d c).eval_gate α (C.slotEquiv d s)]
  unfold gateValue
  simp only [Equiv.symm_apply_apply]
  rw [sum_layer]
  simp only [Equiv.symm_apply_apply]
  rw [sum_slot]
  rcases s with ⟨j | y, ℓ⟩
  · rcases ha with hr | ⟨hlt, hn⟩
    · by_cases h1 : C.level j = 1
      · rw [show C.slotValue d α (Sum.inl j, ℓ) = C.eval α j from rfl, C.eval_of_level_one α h1]
        unfold gateValue
        have hW : ∀ x, C.slotW d c (Sum.inl j, ℓ) x = C.w j x := by
          intro x; simp [slotW, hr, h1]
        have hV1 : ∀ i ℓ', C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓ') = 0 := by
          intro i ℓ'; simp only [slotV]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hV2 : ∀ x ℓ', C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓ') = 0 := by
          intro x ℓ'; simp only [slotV]; rw [ite_eq_right (by omega)]
        simp [hW, hV1, hV2, slotB, hr]
      · have h2 : 2 ≤ ℓ.val := by have := C.one_le_level j; omega
        let ℓm : Fin (d + 1) := ⟨ℓ.val - 1, by have := ℓ.isLt; omega⟩
        have hℓm : ℓm.val + 1 = ℓ.val := by simp only [ℓm]; omega
        have hsl : C.slotLevel d (Sum.inl j, ℓ) = ℓ.val := by
          simp only [slotLevel]; rw [ite_eq_left (by omega)]
        have hW : ∀ x, C.slotW d c (Sum.inl j, ℓ) x = 0 := by
          intro x; simp only [slotW]; rw [ite_eq_right (by omega)]
        have eI : ∀ i, ∑ ℓ', (if (C.layer d c).eval α (C.slotEquiv d (Sum.inl i, ℓ')) then
            C.slotV d c (Sum.inl j, ℓ)
                (Sum.inl i, ℓ') else 0) = if C.eval α i then C.v j i else 0 := by
          intro i
          rw [Finset.sum_eq_single ℓm]
          · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓm) = C.v j i := by
              simp only [slotV]; rw [ite_eq_left ⟨hr, h2, hℓm⟩]
            rw [hv]
            by_cases hvz : C.v j i = 0
            · simp [hvz]
            · have hlt : C.level i < C.level j := by
                by_contra h3; exact hvz (C.v_eq_zero j i h3)
              have hsL : C.slotLevel d (Sum.inl i, ℓm) = ℓm.val := by
                simp only [slotLevel]; rw [ite_eq_left (by omega)]
              have hak : C.Active d (Sum.inl i, ℓm) := by
                rcases Nat.lt_or_ge (C.level i) ℓm.val with h4 | h4
                · exact Or.inr ⟨h4, ⟨j, hvz, by omega⟩⟩
                · exact Or.inl (by omega)
              rw [ih _ (by omega) _ hsL hak]
              rfl
          · intro b _ hb
            have : C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, b) = 0 := by
              simp only [slotV]
              rw [ite_eq_right, ite_eq_right (by omega)]
              rintro ⟨_, _, h5⟩; exact hb (Fin.ext (by simp only [ℓm]; omega))
            simp [this]
          · simp
        have eX : ∀ x, ∑ ℓ', (if (C.layer d c).eval α (C.slotEquiv d (Sum.inr x, ℓ')) then
            C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓ') else 0) = if α x then C.w j x else 0 := by
          intro x
          rw [Finset.sum_eq_single ℓm]
          · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓm) = C.w j x := by
              simp only [slotV]; rw [ite_eq_left ⟨hr, h2, hℓm⟩]
            rw [hv]
            by_cases hwz : C.w j x = 0
            · simp [hwz]
            · have hsL : C.slotLevel d (Sum.inr x, ℓm) = ℓm.val := by
                simp only [slotLevel]; rw [ite_eq_left (by omega)]
              have hak : C.Active d (Sum.inr x, ℓm) := ⟨by omega, ⟨j, hwz, by omega⟩⟩
              rw [ih _ (by omega) _ hsL hak]
              rfl
          · intro b _ hb
            have : C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, b) = 0 := by
              simp only [slotV]
              rw [ite_eq_right]
              rintro ⟨_, _, h5⟩; exact hb (Fin.ext (by simp only [ℓm]; omega))
            simp [this]
          · simp
        simp only [hW, eI, eX, ite_self, sum_const_zero, zero_add]
        rw [show C.slotValue d α (Sum.inl j, ℓ) = C.eval α j from rfl, C.eval_gate α j]
        unfold gateValue
        simp only [slotB, ite_eq_left hr]
        rw [add_comm]
    · -- a copy of a gate
      have hne : ℓ.val ≠ C.level j := by omega
      let ℓm : Fin (d + 1) := ⟨ℓ.val - 1, by have := ℓ.isLt; omega⟩
      have hℓm : ℓm.val + 1 = ℓ.val := by simp only [ℓm]; have := C.one_le_level j; omega
      have hW : ∀ x, C.slotW d c (Sum.inl j, ℓ) x = 0 := by
        intro x; simp only [slotW]; rw [ite_eq_right (by omega)]
      have hV2 : ∀ x ℓ', C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓ') = 0 := by
        intro x ℓ'; simp only [slotV]; rw [ite_eq_right (by omega)]
      have eI : ∑ i, ∑ ℓ', (if (C.layer d c).eval α (C.slotEquiv d (Sum.inl i, ℓ')) then
          C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓ') else 0) = if C.eval α j then c else 0 := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single ℓm]
          · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inl j, ℓm) = c := by
              simp only [slotV]; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hlt, hn, hℓm⟩]
            rw [hv]
            have hsL : C.slotLevel d (Sum.inl j, ℓm) = ℓm.val := by
              simp only [slotLevel]; rw [ite_eq_left (by omega)]
            have hak : C.Active d (Sum.inl j, ℓm) := by
              rcases Nat.lt_or_ge (C.level j) ℓm.val with h4 | h4
              · exact Or.inr ⟨h4, NeedsGate.mono hn (by omega)⟩
              · exact Or.inl (by omega)
            have hsl : C.slotLevel d (Sum.inl j, ℓ) = ℓ.val := by
              simp only [slotLevel]; rw [ite_eq_left (by omega)]
            rw [ih _ (by omega) _ hsL hak]
            rfl
          · intro b _ hb
            have : C.slotV d c (Sum.inl j, ℓ) (Sum.inl j, b) = 0 := by
              simp only [slotV]
              rw [ite_eq_right (by omega), ite_eq_right]
              rintro ⟨_, _, _, h5⟩; exact hb (Fin.ext (by simp only [ℓm]; omega))
            simp [this]
          · simp
        · intro i _ hi
          apply sum_eq_zero; intro b _
          have : C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, b) = 0 := by
            simp only [slotV]
            rw [ite_eq_right (by omega), ite_eq_right]
            rintro ⟨h5, _⟩; exact hi h5
          simp [this]
        · simp
      simp only [hW, hV2, eI, ite_self, sum_const_zero, zero_add, add_zero]
      simp only [slotB, ite_eq_right hne]
      exact decide_copy hc _
  · -- a copy of a variable
    obtain ⟨hl1, hn⟩ := ha
    have hV1 : ∀ i ℓ', C.slotV d c (Sum.inr y, ℓ) (Sum.inl i, ℓ') = 0 := by
      intro i ℓ'; simp [slotV]
    by_cases h1 : ℓ.val = 1
    · have hW : ∀ x, C.slotW d c (Sum.inr y, ℓ) x = if x = y then c else 0 := by
        intro x; simp only [slotW]
        by_cases hx : x = y
        · rw [ite_eq_left ⟨h1, hx, h1 ▸ hn⟩, ite_eq_left hx]
        · rw [ite_eq_right (fun ⟨_, h, _⟩ => hx h), ite_eq_right hx]
      have hV2 : ∀ x ℓ', C.slotV d c (Sum.inr y, ℓ) (Sum.inr x, ℓ') = 0 := by
        intro x ℓ'; simp only [slotV]; rw [ite_eq_right (by omega)]
      have eW : ∑ x, (if α x then C.slotW d c (Sum.inr y, ℓ) x else 0) = if α y then c else 0 := by
        simp only [hW]
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      simp only [hV1, hV2, eW, ite_self, sum_const_zero, add_zero]
      exact decide_copy hc _
    · let ℓm : Fin (d + 1) := ⟨ℓ.val - 1, by have := ℓ.isLt; omega⟩
      have hℓm : ℓm.val + 1 = ℓ.val := by simp only [ℓm]; omega
      have hW : ∀ x, C.slotW d c (Sum.inr y, ℓ) x = 0 := by
        intro x; simp only [slotW]; rw [ite_eq_right (by omega)]
      have eX : ∑ x, ∑ ℓ', (if (C.layer d c).eval α (C.slotEquiv d (Sum.inr x, ℓ')) then
          C.slotV d c (Sum.inr y, ℓ) (Sum.inr x, ℓ') else 0) = if α y then c else 0 := by
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single ℓm]
          · have hv : C.slotV d c (Sum.inr y, ℓ) (Sum.inr y, ℓm) = c := by
              simp only [slotV]; rw [ite_eq_left ⟨rfl, by omega, hn, hℓm⟩]
            rw [hv]
            have hsL : C.slotLevel d (Sum.inr y, ℓm) = ℓm.val := by
              simp only [slotLevel]; rw [ite_eq_left (by omega)]
            have hak : C.Active d (Sum.inr y, ℓm) := ⟨by omega, NeedsInput.mono hn (by omega)⟩
            have hsl : C.slotLevel d (Sum.inr y, ℓ) = ℓ.val := by
              simp only [slotLevel]; rw [ite_eq_left hl1]
            rw [ih _ (by omega) _ hsL hak]
            rfl
          · intro b _ hb
            have : C.slotV d c (Sum.inr y, ℓ) (Sum.inr y, b) = 0 := by
              simp only [slotV]
              rw [ite_eq_right]
              rintro ⟨_, _, _, h5⟩; exact hb (Fin.ext (by simp only [ℓm]; omega))
            simp [this]
          · simp
        · intro x _ hx
          apply sum_eq_zero; intro b _
          have : C.slotV d c (Sum.inr y, ℓ) (Sum.inr x, b) = 0 := by
            simp only [slotV]
            rw [ite_eq_right]
            rintro ⟨h5, _⟩; exact hx h5
          simp [this]
        · simp
      simp only [hW, hV1, eX, ite_self, sum_const_zero, zero_add]
      exact decide_copy hc _


/-! ### The wires of the layered circuit -/

variable (c)

private theorem sum_ite_succ_eq_le (m a : ℕ) : ∑ ℓ' : Fin (d + 1),
    (if ℓ'.val + 1 = m then a else 0) ≤ a := by
  rw [← Finset.sum_filter, sum_const, smul_eq_mul]
  have : (univ.filter (fun ℓ' : Fin (d + 1) => ℓ'.val + 1 = m)).card ≤ 1 := by
    apply card_le_one.2
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact Fin.ext (by omega)
  calc _ ≤ 1 * a := Nat.mul_le_mul_right _ this
    _ = a := one_mul a

/-- The number of gates reading the variable `x`. -/
private def readers (x : Fin n) : ℕ := (univ.filter (fun i => C.w i x ≠ 0)).card

/-- The number of wires into gate `j`. -/
private def gateFanIn (j : Fin C.N) : ℕ :=
  (univ.filter (fun x => C.w j x ≠ 0)).card + (univ.filter (fun i => C.v j i ≠ 0)).card

variable {C} in
private theorem one_le_fanout {j : Fin C.N} {m : ℕ} (h : C.NeedsGate j m) : 1 ≤ C.fanout j := by
  obtain ⟨i, hi, _⟩ := h
  exact card_pos.2 ⟨i, by simp [hi]⟩

variable {C} in
private theorem one_le_readers {x : Fin n} {m : ℕ} (h : C.NeedsInput x m) : 1 ≤ C.readers x := by
  obtain ⟨i, hi, _⟩ := h
  exact card_pos.2 ⟨i, by simp [hi]⟩

private theorem sum_readers : ∑ x, C.readers x = C.inputWires univ := by
  unfold readers inputWires
  simp only [card_filter]
  exact sum_comm

open Classical in
private theorem wires_slot_gate_le (j : Fin C.N) (ℓ : Fin (d + 1)) :
    (univ.filter (fun x => C.slotW d c (Sum.inl j, ℓ) x ≠ 0)).card +
      (univ.filter (fun t => C.slotV d c (Sum.inl j, ℓ) t ≠ 0)).card
      ≤ (if ℓ.val = C.level j then C.gateFanIn j else 0) +
        (if C.NeedsGate j ℓ.val then 1 else 0) := by
  rw [card_filter, card_filter, sum_slot]
  set nW := (univ.filter (fun x => C.w j x ≠ 0)).card
  set nV := (univ.filter (fun i => C.v j i ≠ 0)).card
  have a1 : ∑ x, (if C.slotW d c (Sum.inl j, ℓ) x ≠ 0 then 1 else 0)
      ≤ if ℓ.val = C.level j ∧ C.level j = 1 then nW else 0 := by
    by_cases hq : ℓ.val = C.level j ∧ C.level j = 1
    · simp only [slotW, ite_eq_left hq, nW, card_filter]; exact le_refl _
    · simp [slotW, hq]
  have a2 : ∑ i, ∑ ℓ', (if C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓ') ≠ 0 then 1 else 0)
      ≤ (if ℓ.val = C.level j ∧ 2 ≤ ℓ.val then nV else 0) +
          (if C.NeedsGate j ℓ.val then 1 else 0) := by
    calc _ ≤ ∑ i, ∑ ℓ' : Fin (d + 1), (if ℓ'.val + 1 = ℓ.val then
            ((if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.v j i ≠ 0 then 1 else 0) +
              (if i = j ∧ C.NeedsGate j ℓ.val then 1 else 0)) else 0) := by
          apply sum_le_sum; intro i _; apply sum_le_sum; intro ℓ' _
          by_cases h1 : ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val
          · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓ') = C.v j i := by
              simp only [slotV]; rw [ite_eq_left h1]
            simp only [hv]
            obtain ⟨h1a, h1b, h1c⟩ := h1
            rw [ite_eq_left h1c]
            by_cases hvz : C.v j i = 0
            · simp [hvz]
            · rw [ite_eq_left (⟨h1a, h1b,
                hvz⟩ : ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.v j i ≠ 0)]; split_ifs <;> omega
          · by_cases h2 : i = j ∧ C.level j < ℓ.val ∧ C.NeedsGate j ℓ.val ∧ ℓ'.val + 1 = ℓ.val
            · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓ') = c := by
                simp only [slotV]; rw [ite_eq_right h1, ite_eq_left h2]
              simp only [hv]
              obtain ⟨h2a, -, h2c, h2d⟩ := h2
              rw [ite_eq_left h2d, ite_eq_left (⟨h2a, h2c⟩ : i = j ∧ C.NeedsGate j ℓ.val)]
              split_ifs <;> omega
            · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inl i, ℓ') = 0 := by
                simp only [slotV]; rw [ite_eq_right h1, ite_eq_right h2]
              simp [hv]
      _ ≤ ∑ i, ((if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.v j i ≠ 0 then 1 else 0) +
              (if i = j ∧ C.NeedsGate j ℓ.val then 1 else 0)) :=
          sum_le_sum (fun i _ => sum_ite_succ_eq_le d _ _)
      _ ≤ _ := by
          rw [sum_add_distrib]
          apply Nat.add_le_add
          · by_cases hq : ℓ.val = C.level j ∧ 2 ≤ ℓ.val
            · rw [ite_eq_left hq, show nV = ∑ i,
                (if C.v j i ≠ 0 then 1 else 0) from card_filter _ _]
              apply le_of_eq; apply sum_congr rfl; intro i _
              by_cases hv : C.v j i = 0
              · rw [ite_eq_right (fun ⟨_, _, h⟩ => h hv), ite_eq_right (not_not.2 hv)]
              · rw [ite_eq_left ⟨hq.1, hq.2, hv⟩, ite_eq_left hv]
            · have : ∀ i,
                ¬ (ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.v j i ≠ 0) := fun _ ⟨ha, hb, _⟩ => hq ⟨ha, hb⟩
              simp [this, hq]
          · by_cases hn : C.NeedsGate j ℓ.val <;> simp [hn]
  have a3 : ∑ x, ∑ ℓ', (if C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓ') ≠ 0 then 1 else 0)
      ≤ if ℓ.val = C.level j ∧ 2 ≤ ℓ.val then nW else 0 := by
    calc _ ≤ ∑ x, ∑ ℓ' : Fin (d + 1), (if ℓ'.val + 1 = ℓ.val then
            (if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.w j x ≠ 0 then 1 else 0) else 0) := by
          apply sum_le_sum; intro x _; apply sum_le_sum; intro ℓ' _
          by_cases h1 : ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ ℓ'.val + 1 = ℓ.val
          · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓ') = C.w j x := by
              simp only [slotV]; rw [ite_eq_left h1]
            simp only [hv]
            obtain ⟨h1a, h1b, h1c⟩ := h1
            rw [ite_eq_left h1c]
            by_cases hw : C.w j x = 0
            · simp [hw]
            · rw [ite_eq_left (⟨h1a, h1b,
                hw⟩ : ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.w j x ≠ 0)]; split_ifs <;> omega
          · have hv : C.slotV d c (Sum.inl j, ℓ) (Sum.inr x, ℓ') = 0 := by
              simp only [slotV]; rw [ite_eq_right h1]
            simp [hv]
      _ ≤ ∑ x, (if ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.w j x ≠ 0 then 1 else 0) :=
          sum_le_sum (fun x _ => sum_ite_succ_eq_le d _ _)
      _ ≤ _ := by
          by_cases hq : ℓ.val = C.level j ∧ 2 ≤ ℓ.val
          · rw [ite_eq_left hq, show nW = ∑ x, (if C.w j x ≠ 0 then 1 else 0) from card_filter _ _]
            apply le_of_eq; apply sum_congr rfl; intro x _
            by_cases hw : C.w j x = 0
            · rw [ite_eq_right (fun ⟨_, _, h⟩ => h hw), ite_eq_right (not_not.2 hw)]
            · rw [ite_eq_left ⟨hq.1, hq.2, hw⟩, ite_eq_left hw]
          · have : ∀ x,
              ¬ (ℓ.val = C.level j ∧ 2 ≤ ℓ.val ∧ C.w j x ≠ 0) := fun _ ⟨ha, hb, _⟩ => hq ⟨ha, hb⟩
            simp [this, hq]
  have hwj : C.gateFanIn j = nW + nV := rfl
  calc _ ≤ (if ℓ.val = C.level j ∧ C.level j = 1 then nW else 0) +
        ((if ℓ.val = C.level j ∧ 2 ≤ ℓ.val then nV else 0) +
            (if C.NeedsGate j ℓ.val then 1 else 0) +
          (if ℓ.val = C.level j ∧ 2 ≤ ℓ.val then nW else 0)) :=
        Nat.add_le_add a1 (Nat.add_le_add a2 a3)
    _ ≤ _ := by
        rw [hwj]
        have := C.one_le_level j
        split_ifs <;> omega

open Classical in
private theorem wires_slot_input_le (y : Fin n) (ℓ : Fin (d + 1)) :
    (univ.filter (fun x => C.slotW d c (Sum.inr y, ℓ) x ≠ 0)).card +
      (univ.filter (fun t => C.slotV d c (Sum.inr y, ℓ) t ≠ 0)).card ≤ C.readers y := by
  rw [card_filter, card_filter, sum_slot]
  have a1 : ∑ x, (if C.slotW d c (Sum.inr y, ℓ) x ≠ 0 then 1 else 0)
      ≤ if ℓ.val = 1 ∧ C.NeedsInput y 1 then 1 else 0 := by
    calc _ ≤ ∑ x, (if x = y then (if ℓ.val = 1 ∧ C.NeedsInput y 1 then 1 else 0) else 0) := by
          apply sum_le_sum; intro x _
          by_cases h1 : ℓ.val = 1 ∧ x = y ∧ C.NeedsInput y 1
          · have hv : C.slotW d c (Sum.inr y, ℓ) x = c := by simp only [slotW]; rw [ite_eq_left h1]
            simp only [hv]
            obtain ⟨h1a, h1b, h1c⟩ := h1
            rw [ite_eq_left h1b, ite_eq_left (⟨h1a, h1c⟩ : ℓ.val = 1 ∧ C.NeedsInput y 1)]
            split_ifs <;> omega
          · have hv : C.slotW d c (Sum.inr y, ℓ) x = 0 := by simp only [slotW]; rw [ite_eq_right h1]
            simp [hv]
      _ = _ := by simp
  have a2 : ∑ i, ∑ ℓ', (if C.slotV d c (Sum.inr y, ℓ) (Sum.inl i, ℓ') ≠ 0 then 1 else 0) = 0 := by
    simp [slotV]
  have a3 : ∑ x, ∑ ℓ', (if C.slotV d c (Sum.inr y, ℓ) (Sum.inr x, ℓ') ≠ 0 then 1 else 0)
      ≤ if 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val then 1 else 0 := by
    calc _ ≤ ∑ x, ∑ ℓ' : Fin (d + 1), (if ℓ'.val + 1 = ℓ.val then
            (if x = y then (if 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val then 1 else 0) else 0) else 0) := by
          apply sum_le_sum; intro x _; apply sum_le_sum; intro ℓ' _
          by_cases h1 : x = y ∧ 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val ∧ ℓ'.val + 1 = ℓ.val
          · have hv : C.slotV d c (Sum.inr y, ℓ) (Sum.inr x, ℓ') = c := by
              simp only [slotV]; rw [ite_eq_left h1]
            simp only [hv]
            obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
            rw [ite_eq_left h1d, ite_eq_left h1a,
              ite_eq_left (⟨h1b, h1c⟩ : 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val)]
            split_ifs <;> omega
          · have hv : C.slotV d c (Sum.inr y, ℓ) (Sum.inr x, ℓ') = 0 := by
              simp only [slotV]; rw [ite_eq_right h1]
            simp [hv]
      _ ≤ ∑ x, (if x = y then (if 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val then 1 else 0) else 0) :=
          sum_le_sum (fun x _ => sum_ite_succ_eq_le d _ _)
      _ = _ := by simp
  have r1 : (if ℓ.val = 1 ∧ C.NeedsInput y 1 then 1 else 0) ≤ C.readers y *
      (if ℓ.val = 1 then 1 else 0) := by
    by_cases h1 : ℓ.val = 1 ∧ C.NeedsInput y 1
    · rw [ite_eq_left h1, ite_eq_left h1.1, mul_one]; exact one_le_readers h1.2
    · rw [ite_eq_right h1]; exact Nat.zero_le _
  have r2 : (if 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val then 1 else 0) ≤ C.readers y *
      (if 2 ≤ ℓ.val then 1 else 0) := by
    by_cases h1 : 2 ≤ ℓ.val ∧ C.NeedsInput y ℓ.val
    · rw [ite_eq_left h1, ite_eq_left h1.1, mul_one]; exact one_le_readers h1.2
    · rw [ite_eq_right h1]; exact Nat.zero_le _
  rw [a2, zero_add]
  calc _ ≤ C.readers y * (if ℓ.val = 1 then 1 else 0) + C.readers y *
      (if 2 ≤ ℓ.val then 1 else 0) :=
        Nat.add_le_add (a1.trans r1) (a3.trans r2)
    _ ≤ C.readers y := by
        rw [← mul_add]
        calc C.readers y * _ ≤ C.readers y * 1 := Nat.mul_le_mul_left _ (by split_ifs <;> omega)
          _ = C.readers y := mul_one _

open Classical in
/-- The layered circuit has at most `d + 2` times as many wires. -/
theorem wires_layer_le (hd : ∀ j, C.level j ≤ d) :
    (C.layer d c).wires univ ≤ (d + 2) * C.wires univ := by
  unfold wires
  rw [sum_layer]
  simp only [Equiv.symm_apply_apply]
  have hc : ∀ t,
      (univ.filter (fun i : Fin (C.layer d c).N => C.slotV d c t ((C.slotEquiv d).symm i) ≠ 0)).card
      = (univ.filter (fun t' => C.slotV d c t t' ≠ 0)).card := by
    intro t
    rw [card_filter, card_filter, sum_layer]
    simp only [Equiv.symm_apply_apply]
  simp only [hc]
  rw [sum_slot]
  have hG : ∀ j, ∑ ℓ : Fin (d + 1), ((if ℓ.val = C.level j then C.gateFanIn j else 0) +
      (if C.NeedsGate j ℓ.val then 1 else 0)) ≤ C.gateFanIn j + (d + 1) * C.fanout j := by
    intro j
    classical
    rw [sum_add_distrib]
    apply Nat.add_le_add
    · rw [Finset.sum_eq_single ⟨C.level j, by have := hd j; omega⟩]
      · simp
      · intro b _ hb; rw [ite_eq_right]; intro h; exact hb (Fin.ext h)
      · simp
    · calc _ ≤ ∑ _ℓ : Fin (d + 1), C.fanout j := by
            apply sum_le_sum; intro ℓ _
            split_ifs with h
            · exact one_le_fanout h
            · exact Nat.zero_le _
        _ = _ := by simp
  have hX : ∀ y, ∑ ℓ : Fin (d + 1),
      ((univ.filter (fun x => C.slotW d c (Sum.inr y, ℓ) x ≠ 0)).card +
      (univ.filter (fun t => C.slotV d c (Sum.inr y, ℓ) t ≠ 0)).card) ≤ (d + 1) * C.readers y := by
    intro y
    calc _ ≤ ∑ _ℓ : Fin (d + 1),
        C.readers y := sum_le_sum (fun ℓ _ => C.wires_slot_input_le d c y ℓ)
      _ = _ := by simp
  classical
  calc _ ≤ ∑ j, (C.gateFanIn j + (d + 1) * C.fanout j) + ∑ y, (d + 1) * C.readers y := by
        apply Nat.add_le_add
        · apply sum_le_sum; intro j _
          exact (sum_le_sum (fun ℓ _ => C.wires_slot_gate_le d c j ℓ)).trans (hG j)
        · exact sum_le_sum (fun y _ => hX y)
    _ = C.wires univ + (d + 1) * C.gateWires + (d + 1) * C.inputWires univ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_fanout, sum_readers]
        rfl
    _ = (d + 2) * C.wires univ := by
        rw [wires_eq_add]; ring

end LeveledCircuit

/-- **Corollary 4** [Impagliazzo, Paturi and Saks, Corollary 4] for leveled circuits that need not
be layered: a leveled threshold circuit of depth `d ≥ 1` with at most `n K` wires (`K ≥ 1`)
computing parity has `n ≤ c_d · ((d + 2) K)^(ν_d - 1)`. -/
theorem parity_wire_bound_general (C : LeveledCircuit n R) (out : Fin C.N) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : ∀ j, C.level j ≤ d) (K : ℕ) (hK : 1 ≤ K)
    (hw : C.wires univ ≤ n * K) (hpar : ∀ α, C.eval α out = parity n α) :
    n ≤ (layerConst (d - 1)).2 * ((d + 2) * K) ^ (depthExponent d - 1) := by
  by_cases hR : ∃ c : R, 0 < c
  · obtain ⟨c, hc⟩ := hR
    let s : C.Slot d := (Sum.inl out, ⟨C.level out, by have := hd out; omega⟩)
    have hw' : (C.layer d c).wires univ ≤ n * ((d + 2) * K) :=
      calc (C.layer d c).wires univ ≤ (d + 2) * C.wires univ := C.wires_layer_le d c hd
        _ ≤ (d + 2) * (n * K) := Nat.mul_le_mul_left _ hw
        _ = n * ((d + 2) * K) := by ring
    have hpar' : ∀ α, (C.layer d c).eval α (C.slotEquiv d s) = parity n α := by
      intro α
      rw [C.eval_layer d hc α _ s rfl (Or.inl rfl)]
      exact hpar α
    exact parity_wire_bound_of_isLayered (C.layer d c) (C.slotEquiv d s) d hd1
      (fun j => C.slotLevel_le d hd1 _) (C.isLayered_layer d c) ((d + 2) * K)
      (Nat.mul_pos (by omega) hK) hw' hpar'
  · -- without positive elements all weights vanish and every gate is constant
    have h0 : ∀ r : R, r = 0 := by
      intro r
      rcases lt_trichotomy r 0 with h | h | h
      · exact absurd ⟨-r, neg_pos.2 h⟩ hR
      · exact h
      · exact absurd ⟨r, h⟩ hR
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]; exact Nat.zero_le _
    exfalso
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    apply not_constOn_parity (fun _ => false) hne
    intro α α' _ _
    rw [← hpar, ← hpar, C.eval_gate α out, C.eval_gate α' out]
    unfold gateValue
    rw [h0 (_ + _), h0 (_ + _)]

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
