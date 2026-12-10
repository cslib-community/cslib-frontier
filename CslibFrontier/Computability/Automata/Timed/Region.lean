/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Timed.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Logic.Relation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! # Alur–Dill clock regions and time-abstract bisimulation

This module formalizes Alur–Dill clock-region equivalence (`RegionEquiv`) and time-abstract
bisimulation for diagonal-free timed safety automata with natural-number clock ceilings
`M : Clock → ℕ` and arbitrary continuously-checked location invariants, extending the
invariant-free clock-region equivalence of [AlurDill1994] (Definition 4.3, Section 4) to timed
safety automata following [Alur1999] (Section 3).

Two clock valuations `v` and `w` are region-equivalent (`RegionEquiv M v w`) when:
1. For every clock `c`, either both exceed `M c` or both are at most `M c` with the same integer
   part `⌊(v c : ℝ)⌋₊ = ⌊(w c : ℝ)⌋₊`.
2. For every active clock (`v c ≤ M c`), `v c` is an integer iff `w c` is an integer.
3. For every pair of active clocks `c₁, c₂`, their fractional parts have the same weak order
   `Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ) ↔ Int.fract (w c₁ : ℝ) ≤ Int.fract (w c₂ : ℝ)`.

We pair `RegionEquiv` with a computable finite representation `RegionState M` (recording the
capped integer part, zero-fraction flag, and fractional preorder matrix), prove
`RegionState.ofVal M v = RegionState.ofVal M w ↔ RegionEquiv M v w`, and define computable
constraint evaluation (`RegionState.satConstraint`), clock reset (`RegionState.reset`), and
immediate time successor (`RegionState.timeSucc`).

## Main definitions

- `RegionEquiv`: the Alur–Dill clock-region equivalence relation.
- `ConfigRegionEquiv`: location-preserving region equivalence on configurations.
- `RegionState`: computable finite representation of clock regions, with `Fintype` and
  `DecidableEq` instances.
- `RegionState.ofVal`, `RegionState.zero`, `RegionState.satConstraint`, `RegionState.reset`,
  `RegionState.timeSucc`: mapping from valuations and computable region operations.

## Main results

- `RegionEquiv.equivalence`: `RegionEquiv M` is an equivalence relation.
- `RegionEquiv.sat_iff`: region-equivalent valuations satisfy the same `M`-bounded constraints.
- `RegionEquiv.reset`: region equivalence is preserved by clock resets.
- `RegionState.ofVal_eq_iff`: `RegionState.ofVal M` is a complete invariant for `RegionEquiv M`.
- `RegionState.exists_delay_timeSucc`: every region has a concrete delay realizing `timeSucc`
  whose intermediate valuations stay in the source or target region.
- `RegionState.delay_to_timeSucc_chain`: every invariant-preserving continuous delay decomposes
  into finitely many invariant-preserving `timeSucc` steps.
- `TimedAutomaton.configRegionEquiv_isBisimulation`: `ConfigRegionEquiv M` is a `Cslib.LTS`
  time-abstract bisimulation on `A.toAbstractLTS`.

## References

* [R. Alur and D. L. Dill, *A theory of timed automata*][AlurDill1994]
* [R. Alur, *Timed Automata*][Alur1999]
-/

public section

namespace Cslib.Automata

private theorem floor_add_fract (x : NNReal) :
    (⌊(x : ℝ)⌋₊ : ℝ) + Int.fract (x : ℝ) = (x : ℝ) := by
  rw [Int.fract, ← Int.natCast_floor_eq_floor x.coe_nonneg]
  push_cast
  ring

private theorem floor_le_of_le_natCast {x : NNReal} {k : ℕ} (h : x ≤ (k : NNReal)) :
    ⌊(x : ℝ)⌋₊ ≤ k := by
  simpa using Nat.floor_mono (NNReal.coe_le_coe.mpr h)

private theorem lt_natCast_iff_floor_lt (x : NNReal) (k : ℕ) :
    x < (k : NNReal) ↔ ⌊(x : ℝ)⌋₊ < k := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, Nat.floor_lt x.coe_nonneg]

private theorem natCast_le_iff_le_floor (x : NNReal) (k : ℕ) :
    (k : NNReal) ≤ x ↔ k ≤ ⌊(x : ℝ)⌋₊ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Nat.le_floor_iff x.coe_nonneg]

private theorem eq_natCast_iff (x : NNReal) (k : ℕ) :
    x = (k : NNReal) ↔ ⌊(x : ℝ)⌋₊ = k ∧ Int.fract (x : ℝ) = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hf, hz⟩
    have hx := floor_add_fract x
    rw [hf, hz, add_zero] at hx
    exact NNReal.coe_injective (by simpa using hx.symm)

private theorem le_natCast_iff (x : NNReal) (k : ℕ) :
    x ≤ (k : NNReal) ↔ ⌊(x : ℝ)⌋₊ < k ∨ (⌊(x : ℝ)⌋₊ = k ∧ Int.fract (x : ℝ) = 0) := by
  rw [le_iff_lt_or_eq, lt_natCast_iff_floor_lt, eq_natCast_iff]

private theorem natCast_lt_iff (x : NNReal) (k : ℕ) :
    (k : NNReal) < x ↔ k < ⌊(x : ℝ)⌋₊ ∨ (⌊(x : ℝ)⌋₊ = k ∧ Int.fract (x : ℝ) ≠ 0) := by
  constructor
  · intro h
    have hle : k ≤ ⌊(x : ℝ)⌋₊ := (natCast_le_iff_le_floor x k).mp h.le
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inl hlt
    · refine Or.inr ⟨rfl, fun hz => ?_⟩
      exact h.ne' ((eq_natCast_iff x ⌊(x : ℝ)⌋₊).mpr ⟨rfl, hz⟩)
  · rintro (hlt | ⟨rfl, hnz⟩)
    · rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
      cast_linarith [Nat.floor_le x.coe_nonneg]
    · have hpos : 0 < Int.fract (x : ℝ) :=
        lt_of_le_of_ne (Int.fract_nonneg (x : ℝ)) (Ne.symm hnz)
      rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
      linarith [floor_add_fract x]

private theorem floor_add_of_fract_add_lt_one {x d : NNReal}
    (h : Int.fract (x : ℝ) + (d : ℝ) < 1) :
    ⌊((x + d : NNReal) : ℝ)⌋₊ = ⌊(x : ℝ)⌋₊ := by
  rw [Nat.floor_eq_iff (NNReal.coe_nonneg _), NNReal.coe_add]
  have hx := floor_add_fract x
  have hfn := Int.fract_nonneg (x : ℝ)
  have hdn : (0 : ℝ) ≤ d := d.coe_nonneg
  constructor <;> cast_linarith

private theorem fract_add_of_fract_add_lt_one {x d : NNReal}
    (h : Int.fract (x : ℝ) + (d : ℝ) < 1) :
    Int.fract ((x + d : NNReal) : ℝ) = Int.fract (x : ℝ) + (d : ℝ) := by
  have h1 : Int.fract ((x + d : NNReal) : ℝ) =
      ((x + d : NNReal) : ℝ) - (⌊((x + d : NNReal) : ℝ)⌋₊ : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor (NNReal.coe_nonneg _)]
    simp
  have hx := floor_add_fract x
  rw [h1, floor_add_of_fract_add_lt_one h, NNReal.coe_add]
  linarith

private theorem floor_add_of_one_le_fract_add {x d : NNReal}
    (h1 : 1 ≤ Int.fract (x : ℝ) + (d : ℝ)) (h2 : Int.fract (x : ℝ) + (d : ℝ) < 2) :
    ⌊((x + d : NNReal) : ℝ)⌋₊ = ⌊(x : ℝ)⌋₊ + 1 := by
  rw [Nat.floor_eq_iff (NNReal.coe_nonneg _), NNReal.coe_add]
  have hx := floor_add_fract x
  constructor <;> cast_linarith

private theorem fract_add_of_one_le_fract_add {x d : NNReal}
    (h1 : 1 ≤ Int.fract (x : ℝ) + (d : ℝ)) (h2 : Int.fract (x : ℝ) + (d : ℝ) < 2) :
    Int.fract ((x + d : NNReal) : ℝ) = Int.fract (x : ℝ) + (d : ℝ) - 1 := by
  have h3 : Int.fract ((x + d : NNReal) : ℝ) =
      ((x + d : NNReal) : ℝ) - (⌊((x + d : NNReal) : ℝ)⌋₊ : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor (NNReal.coe_nonneg _)]
    simp
  have hx := floor_add_fract x
  rw [h3, floor_add_of_one_le_fract_add h1 h2, NNReal.coe_add]
  cast_linarith

/-- Alur–Dill clock-region equivalence with respect to clock ceilings `M : Clock → ℕ`,
following [AlurDill1994] (Definition 4.3). -/
structure RegionEquiv {Clock : Type*} (M : Clock → ℕ) (v w : Valuation Clock) : Prop where
  /-- Every clock either exceeds its ceiling in both valuations or lies at most its ceiling with
  the same integer part. -/
  int_eq : ∀ c,
    ((M c : NNReal) < v c ∧ (M c : NNReal) < w c) ∨
      (v c ≤ (M c : NNReal) ∧ w c ≤ (M c : NNReal) ∧ ⌊(v c : ℝ)⌋₊ = ⌊(w c : ℝ)⌋₊)
  /-- Active clocks agree on having zero fractional part. -/
  zero_iff : ∀ c, v c ≤ (M c : NNReal) →
    (Int.fract (v c : ℝ) = 0 ↔ Int.fract (w c : ℝ) = 0)
  /-- Pairs of active clocks agree on the weak ordering of their fractional parts. -/
  frac_le_iff : ∀ c₁ c₂, v c₁ ≤ (M c₁ : NNReal) → v c₂ ≤ (M c₂ : NNReal) →
    (Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ) ↔
      Int.fract (w c₁ : ℝ) ≤ Int.fract (w c₂ : ℝ))

namespace RegionEquiv

variable {Clock : Type*} {M : Clock → ℕ}

theorem le_ceiling_iff {v w : Valuation Clock} (h : RegionEquiv M v w) (c : Clock) :
    v c ≤ (M c : NNReal) ↔ w c ≤ (M c : NNReal) := by
  rcases h.int_eq c with ⟨hv, hw⟩ | ⟨hv, hw, _⟩
  · exact ⟨fun h' => absurd h' (not_le.mpr hv), fun h' => absurd h' (not_le.mpr hw)⟩
  · exact ⟨fun _ => hw, fun _ => hv⟩

theorem refl (v : Valuation Clock) : RegionEquiv M v v where
  int_eq c := by
    by_cases h : v c ≤ (M c : NNReal)
    · exact Or.inr ⟨h, h, rfl⟩
    · exact Or.inl ⟨lt_of_not_ge h, lt_of_not_ge h⟩
  zero_iff _ _ := Iff.rfl
  frac_le_iff _ _ _ _ := Iff.rfl

theorem symm {v w : Valuation Clock} (h : RegionEquiv M v w) : RegionEquiv M w v where
  int_eq c := by
    rcases h.int_eq c with ⟨hv, hw⟩ | ⟨hv, hw, hfl⟩
    · exact Or.inl ⟨hw, hv⟩
    · exact Or.inr ⟨hw, hv, hfl.symm⟩
  zero_iff c hw := (h.zero_iff c ((h.le_ceiling_iff c).mpr hw)).symm
  frac_le_iff c₁ c₂ hw₁ hw₂ :=
    (h.frac_le_iff c₁ c₂ ((h.le_ceiling_iff c₁).mpr hw₁) ((h.le_ceiling_iff c₂).mpr hw₂)).symm

theorem trans {u v w : Valuation Clock}
    (h₁ : RegionEquiv M u v) (h₂ : RegionEquiv M v w) : RegionEquiv M u w where
  int_eq c := by
    rcases h₁.int_eq c with ⟨hu, hv⟩ | ⟨hu, hv, hfl₁⟩
    · rcases h₂.int_eq c with ⟨_, hw⟩ | ⟨hv', _, _⟩
      · exact Or.inl ⟨hu, hw⟩
      · exact absurd hv' (not_le.mpr hv)
    · rcases h₂.int_eq c with ⟨hv', _⟩ | ⟨_, hw, hfl₂⟩
      · exact absurd hv (not_le.mpr hv')
      · exact Or.inr ⟨hu, hw, hfl₁.trans hfl₂⟩
  zero_iff c hu :=
    (h₁.zero_iff c hu).trans (h₂.zero_iff c ((h₁.le_ceiling_iff c).mp hu))
  frac_le_iff c₁ c₂ hu₁ hu₂ :=
    (h₁.frac_le_iff c₁ c₂ hu₁ hu₂).trans
      (h₂.frac_le_iff c₁ c₂ ((h₁.le_ceiling_iff c₁).mp hu₁) ((h₁.le_ceiling_iff c₂).mp hu₂))

/-- `RegionEquiv M` is an equivalence relation on clock valuations. -/
theorem equivalence (M : Clock → ℕ) : Equivalence (RegionEquiv M) :=
  ⟨refl, symm, trans⟩

/-- Region-equivalent valuations agree on every `M`-bounded clock constraint. -/
theorem sat_iff {v w : Valuation Clock} (h : RegionEquiv M v w)
    {φ : ClockConstraint Clock} (hφ : φ.BoundedBy M) :
    φ.sat v ↔ φ.sat w := by
  induction φ with
  | tt => exact Iff.rfl
  | atom c op k =>
    have hk : k ≤ M c := hφ
    have hkn : (k : NNReal) ≤ (M c : NNReal) := Nat.cast_le.mpr hk
    rcases h.int_eq c with ⟨hv, hw⟩ | ⟨hv, hw, hfl⟩
    · have hkv : (k : NNReal) < v c := lt_of_le_of_lt hkn hv
      have hkw : (k : NNReal) < w c := lt_of_le_of_lt hkn hw
      cases op with
      | lt => simp [ClockConstraint.sat, ClockOp.eval, not_lt.mpr hkv.le, not_lt.mpr hkw.le]
      | le => simp [ClockConstraint.sat, ClockOp.eval, not_le.mpr hkv, not_le.mpr hkw]
      | eq => simp [ClockConstraint.sat, ClockOp.eval, hkv.ne', hkw.ne']
      | ge => simp [ClockConstraint.sat, ClockOp.eval, hkv.le, hkw.le]
      | gt => simp [ClockConstraint.sat, ClockOp.eval, hkv, hkw]
    · have hz := h.zero_iff c hv
      cases op with
      | lt =>
        simp only [ClockConstraint.sat, ClockOp.eval, lt_natCast_iff_floor_lt, hfl]
      | le =>
        simp only [ClockConstraint.sat, ClockOp.eval, le_natCast_iff, hfl, hz]
      | eq =>
        simp only [ClockConstraint.sat, ClockOp.eval, eq_natCast_iff, hfl, hz]
      | ge =>
        simp only [ClockConstraint.sat, ClockOp.eval, natCast_le_iff_le_floor, hfl]
      | gt =>
        simp only [ClockConstraint.sat, ClockOp.eval, natCast_lt_iff, hfl, not_congr hz]
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ hφ.1) (ihψ hφ.2)

/-- Region equivalence is preserved under resetting any finite set of clocks. -/
theorem reset [DecidableEq Clock] {v w : Valuation Clock} (h : RegionEquiv M v w)
    (R : Finset Clock) : RegionEquiv M (v.reset R) (w.reset R) where
  int_eq c := by
    by_cases hc : c ∈ R
    · simp [Valuation.reset_apply, hc]
    · simp only [Valuation.reset_apply, hc, ↓reduceIte]
      exact h.int_eq c
  zero_iff c hv := by
    by_cases hc : c ∈ R
    · simp [Valuation.reset_apply, hc]
    · simp only [Valuation.reset_apply, hc, ↓reduceIte] at hv ⊢
      exact h.zero_iff c hv
  frac_le_iff c₁ c₂ hv₁ hv₂ := by
    by_cases h₁ : c₁ ∈ R <;> by_cases h₂ : c₂ ∈ R
    · simp [Valuation.reset_apply, h₁, h₂]
    · simp [Valuation.reset_apply, h₁, h₂, Int.fract_nonneg]
    · simp only [Valuation.reset_apply, h₁, h₂, ↓reduceIte, NNReal.coe_zero,
        Int.fract_zero] at hv₁ ⊢
      have hle_zero : ∀ x : NNReal, Int.fract (x : ℝ) ≤ 0 ↔ Int.fract (x : ℝ) = 0 :=
        fun x => ⟨fun hle => le_antisymm hle (Int.fract_nonneg (x : ℝ)), fun heq => heq.le⟩
      rw [hle_zero, hle_zero]
      exact h.zero_iff c₁ hv₁
    · simp only [Valuation.reset_apply, h₁, h₂, ↓reduceIte] at hv₁ hv₂ ⊢
      exact h.frac_le_iff c₁ c₂ hv₁ hv₂

end RegionEquiv

/-- Location-preserving region equivalence on timed automaton configurations. -/
@[expose] def ConfigRegionEquiv {Loc Clock : Type*} (M : Clock → ℕ)
    (c₁ c₂ : TimedAutomaton.Config Loc Clock) : Prop :=
  c₁.loc = c₂.loc ∧ RegionEquiv M c₁.val c₂.val

/-- Computable finite representation of an Alur–Dill clock region for ceiling `M : Clock → ℕ`.
For each clock `c`, `intPart c` stores `⌊v c⌋₊` (in `0 .. M c`) if `v c ≤ M c`, or `M c + 1`
if `v c > M c`. -/
@[ext]
structure RegionState {Clock : Type*} (M : Clock → ℕ) where
  /-- Capped integer part: `≤ M c` for active clocks, `M c + 1` when `v c > M c`. -/
  intPart : (c : Clock) → Fin (M c + 2)
  /-- Whether `c` is active and has zero fractional part. -/
  isZero : Clock → Bool
  /-- Weak ordering of fractional parts on active clocks (`false` if either clock exceeds `M`). -/
  fracLe : Clock → Clock → Bool

namespace RegionState

variable {Clock : Type*} {M : Clock → ℕ}

/-- Equivalence between `RegionState M` and its underlying product of finite-domain functions. -/
@[expose] def equivProd (M : Clock → ℕ) :
    RegionState M ≃ ((c : Clock) → Fin (M c + 2)) × (Clock → Bool) × (Clock → Clock → Bool) where
  toFun r := (r.intPart, r.isZero, r.fracLe)
  invFun := fun (ip, iz, fl) => ⟨ip, iz, fl⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype Clock] [DecidableEq Clock] : Fintype (RegionState M) :=
  Fintype.ofEquiv _ (equivProd M).symm

instance [Fintype Clock] : DecidableEq (RegionState M) :=
  (equivProd M).decidableEq

/-- The region containing the all-zero clock valuation. -/
@[expose] def zero (M : Clock → ℕ) : RegionState M where
  intPart _ := ⟨0, Nat.succ_pos _⟩
  isZero _ := true
  fracLe _ _ := true

/-- Map a real clock valuation `v` to its canonical `RegionState M`. -/
noncomputable def ofVal (M : Clock → ℕ) (v : Valuation Clock) : RegionState M where
  intPart c :=
    if h : v c ≤ (M c : NNReal) then
      ⟨⌊(v c : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.le_succ_of_le (floor_le_of_le_natCast h))⟩
    else
      ⟨M c + 1, Nat.lt_succ_self _⟩
  isZero c :=
    letI := Classical.propDecidable
    decide (v c ≤ (M c : NNReal) ∧ Int.fract (v c : ℝ) = 0)
  fracLe c₁ c₂ :=
    letI := Classical.propDecidable
    decide (v c₁ ≤ (M c₁ : NNReal) ∧ v c₂ ≤ (M c₂ : NNReal) ∧
      Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ))

theorem ofVal_intPart_le_iff (v : Valuation Clock) (c : Clock) :
    ((ofVal M v).intPart c).val ≤ M c ↔ v c ≤ (M c : NNReal) := by
  unfold ofVal
  by_cases h : v c ≤ (M c : NNReal)
  · simp [h, floor_le_of_le_natCast h]
  · simp [h]

theorem ofVal_intPart_eq_floor {v : Valuation Clock} {c : Clock} (h : v c ≤ (M c : NNReal)) :
    ((ofVal M v).intPart c).val = ⌊(v c : ℝ)⌋₊ := by
  simp [ofVal, h]

theorem ofVal_intPart_eq_top {v : Valuation Clock} {c : Clock} (h : (M c : NNReal) < v c) :
    ((ofVal M v).intPart c).val = M c + 1 := by
  have hnl : ¬ v c ≤ (M c : NNReal) := not_le.mpr h
  simp [ofVal, hnl]

theorem ofVal_isZero_eq_true_iff (v : Valuation Clock) (c : Clock) :
    (ofVal M v).isZero c = true ↔ v c ≤ (M c : NNReal) ∧ Int.fract (v c : ℝ) = 0 := by
  classical
  simp [ofVal]

theorem ofVal_fracLe_eq_true_iff (v : Valuation Clock) (c₁ c₂ : Clock) :
    (ofVal M v).fracLe c₁ c₂ = true ↔
      v c₁ ≤ (M c₁ : NNReal) ∧ v c₂ ≤ (M c₂ : NNReal) ∧
        Int.fract (v c₁ : ℝ) ≤ Int.fract (v c₂ : ℝ) := by
  classical
  simp [ofVal]

/-- Two clock valuations map to the same `RegionState M` iff they are region-equivalent. -/
theorem ofVal_eq_iff (v w : Valuation Clock) :
    ofVal M v = ofVal M w ↔ RegionEquiv M v w := by
  constructor
  · intro heq
    refine ⟨fun c => ?_, fun c hv => ?_, fun c₁ c₂ hv₁ hv₂ => ?_⟩
    · by_cases hv : v c ≤ (M c : NNReal)
      · have hw : w c ≤ (M c : NNReal) := by
          rw [← ofVal_intPart_le_iff (M := M), ← heq, ofVal_intPart_le_iff]
          exact hv
        have hfl : ⌊(v c : ℝ)⌋₊ = ⌊(w c : ℝ)⌋₊ := by
          have := congrArg (fun r => (r.intPart c).val) heq
          rwa [ofVal_intPart_eq_floor hv, ofVal_intPart_eq_floor hw] at this
        exact Or.inr ⟨hv, hw, hfl⟩
      · have hw : ¬ w c ≤ (M c : NNReal) := by
          rw [← ofVal_intPart_le_iff (M := M), ← heq, ofVal_intPart_le_iff]
          exact hv
        exact Or.inl ⟨lt_of_not_ge hv, lt_of_not_ge hw⟩
    · have hw : w c ≤ (M c : NNReal) := by
        rw [← ofVal_intPart_le_iff (M := M), ← heq, ofVal_intPart_le_iff]
        exact hv
      have hiz : (ofVal M v).isZero c = true ↔ (ofVal M w).isZero c = true := by rw [heq]
      rw [ofVal_isZero_eq_true_iff, ofVal_isZero_eq_true_iff] at hiz
      exact ⟨fun h => (hiz.mp ⟨hv, h⟩).2, fun h => (hiz.mpr ⟨hw, h⟩).2⟩
    · have hw₁ : w c₁ ≤ (M c₁ : NNReal) := by
        rw [← ofVal_intPart_le_iff (M := M), ← heq, ofVal_intPart_le_iff]
        exact hv₁
      have hw₂ : w c₂ ≤ (M c₂ : NNReal) := by
        rw [← ofVal_intPart_le_iff (M := M), ← heq, ofVal_intPart_le_iff]
        exact hv₂
      have hfl : (ofVal M v).fracLe c₁ c₂ = true ↔ (ofVal M w).fracLe c₁ c₂ = true := by rw [heq]
      rw [ofVal_fracLe_eq_true_iff, ofVal_fracLe_eq_true_iff] at hfl
      exact ⟨fun h => (hfl.mp ⟨hv₁, hv₂, h⟩).2.2, fun h => (hfl.mpr ⟨hw₁, hw₂, h⟩).2.2⟩
  · intro h
    ext c c₂
    · rcases h.int_eq c with ⟨hv, hw⟩ | ⟨hv, hw, hfl⟩
      · rw [ofVal_intPart_eq_top hv, ofVal_intPart_eq_top hw]
      · rw [ofVal_intPart_eq_floor hv, ofVal_intPart_eq_floor hw, hfl]
    · refine Bool.eq_iff_iff.mpr ?_
      rw [ofVal_isZero_eq_true_iff, ofVal_isZero_eq_true_iff]
      constructor
      · rintro ⟨hv, hz⟩
        exact ⟨(h.le_ceiling_iff c).mp hv, (h.zero_iff c hv).mp hz⟩
      · rintro ⟨hw, hz⟩
        have hv := (h.le_ceiling_iff c).mpr hw
        exact ⟨hv, (h.zero_iff c hv).mpr hz⟩
    · refine Bool.eq_iff_iff.mpr ?_
      rw [ofVal_fracLe_eq_true_iff, ofVal_fracLe_eq_true_iff]
      constructor
      · rintro ⟨hv₁, hv₂, hle⟩
        exact ⟨(h.le_ceiling_iff c).mp hv₁, (h.le_ceiling_iff c₂).mp hv₂,
          (h.frac_le_iff c c₂ hv₁ hv₂).mp hle⟩
      · rintro ⟨hw₁, hw₂, hle⟩
        have hv₁ := (h.le_ceiling_iff c).mpr hw₁
        have hv₂ := (h.le_ceiling_iff c₂).mpr hw₂
        exact ⟨hv₁, hv₂, (h.frac_le_iff c c₂ hv₁ hv₂).mpr hle⟩

@[simp]
theorem ofVal_zero : ofVal M (Valuation.zero : Valuation Clock) = zero M := by
  ext c c₂
  · simp [ofVal, zero]
  · classical simp [ofVal, zero]
  · classical simp [ofVal, zero]

/-- Computably evaluate an atomic clock comparison `c op k` on a `RegionState M`. -/
@[expose] def satOp (r : RegionState M) (c : Clock) (op : ClockOp) (k : ℕ) : Bool :=
  let ip := (r.intPart c).val
  let z := r.isZero c
  match op with
  | .lt => decide (ip < k)
  | .le => decide (ip < k ∨ (ip = k ∧ z = true))
  | .eq => decide (ip = k ∧ z = true)
  | .ge => decide (k ≤ ip)
  | .gt => decide (k < ip ∨ (ip = k ∧ z = false))

/-- Computably evaluate a clock constraint on a `RegionState M`. -/
@[expose] def satConstraint (r : RegionState M) : ClockConstraint Clock → Bool
  | .tt => true
  | .atom c op k => r.satOp c op k
  | .and φ ψ => r.satConstraint φ && r.satConstraint ψ

/-- `satConstraint` on `ofVal M v` agrees with `ClockConstraint.sat v` for every `M`-bounded
constraint. -/
theorem satConstraint_ofVal_iff (v : Valuation Clock) {φ : ClockConstraint Clock}
    (hφ : φ.BoundedBy M) :
    (ofVal M v).satConstraint φ = true ↔ φ.sat v := by
  induction φ with
  | tt => simp [satConstraint]
  | atom c op k =>
    have hk : k ≤ M c := hφ
    have hkn : (k : NNReal) ≤ (M c : NNReal) := Nat.cast_le.mpr hk
    by_cases hv : v c ≤ (M c : NNReal)
    · have hip : ((ofVal M v).intPart c).val = ⌊(v c : ℝ)⌋₊ := ofVal_intPart_eq_floor hv
      have hz : (ofVal M v).isZero c = true ↔ Int.fract (v c : ℝ) = 0 := by
        rw [ofVal_isZero_eq_true_iff]
        exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      have hzf : (ofVal M v).isZero c = false ↔ Int.fract (v c : ℝ) ≠ 0 := by
        rw [← Bool.not_eq_true, hz]
      cases op with
      | lt => simp [satConstraint, satOp, hip, ClockOp.eval, lt_natCast_iff_floor_lt]
      | le => simp [satConstraint, satOp, hip, hz, ClockOp.eval, le_natCast_iff]
      | eq => simp [satConstraint, satOp, hip, hz, ClockOp.eval, eq_natCast_iff]
      | ge => simp [satConstraint, satOp, hip, ClockOp.eval, natCast_le_iff_le_floor]
      | gt => simp [satConstraint, satOp, hip, hzf, ClockOp.eval, natCast_lt_iff]
    · have hvgt : (M c : NNReal) < v c := lt_of_not_ge hv
      have hkv : (k : NNReal) < v c := lt_of_le_of_lt hkn hvgt
      have hip : ((ofVal M v).intPart c).val = M c + 1 := ofVal_intPart_eq_top hvgt
      have hzf : (ofVal M v).isZero c = false := by
        rw [← Bool.not_eq_true, ofVal_isZero_eq_true_iff]
        exact fun h => hv h.1
      cases op with
      | lt =>
        simp only [satConstraint, satOp, hip, ClockConstraint.sat, ClockOp.eval, decide_eq_true_eq]
        exact ⟨fun h => absurd h (by omega), fun h => absurd h (not_lt.mpr hkv.le)⟩
      | le =>
        simp only [satConstraint, satOp, hip, hzf, ClockConstraint.sat, ClockOp.eval,
          decide_eq_true_eq]
        exact ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> omega,
          fun h => absurd h (not_le.mpr hkv)⟩
      | eq =>
        simp only [satConstraint, satOp, hip, hzf, ClockConstraint.sat, ClockOp.eval,
          decide_eq_true_eq]
        exact ⟨fun h => by omega, fun h => absurd h hkv.ne'⟩
      | ge =>
        simp only [satConstraint, satOp, hip, ClockConstraint.sat, ClockOp.eval, decide_eq_true_eq]
        exact ⟨fun _ => hkv.le, fun _ => by omega⟩
      | gt =>
        simp only [satConstraint, satOp, hip, hzf, ClockConstraint.sat, ClockOp.eval,
          decide_eq_true_eq]
        exact ⟨fun _ => hkv, fun _ => Or.inl (by omega)⟩
  | and φ ψ ihφ ihψ =>
    simp [satConstraint, ihφ hφ.1, ihψ hφ.2]

/-- Computably reset clocks `R` to `0` on a `RegionState M`. -/
@[expose] def reset [DecidableEq Clock] (r : RegionState M) (R : Finset Clock) :
    RegionState M where
  intPart c := if c ∈ R then ⟨0, Nat.succ_pos _⟩ else r.intPart c
  isZero c := if c ∈ R then true else r.isZero c
  fracLe c₁ c₂ :=
    if c₁ ∈ R then
      if c₂ ∈ R then true else decide ((r.intPart c₂).val ≤ M c₂)
    else if c₂ ∈ R then
      r.isZero c₁
    else
      r.fracLe c₁ c₂

/-- `RegionState.reset` commutes with `ofVal`. -/
theorem ofVal_reset [DecidableEq Clock] (v : Valuation Clock) (R : Finset Clock) :
    ofVal M (v.reset R) = (ofVal M v).reset R := by
  ext c c₂
  · by_cases hc : c ∈ R
    · simp [ofVal, reset, Valuation.reset_apply, hc]
    · simp [ofVal, reset, Valuation.reset_apply, hc]
  · refine Bool.eq_iff_iff.mpr ?_
    by_cases hc : c ∈ R
    · simp [ofVal_isZero_eq_true_iff, reset, Valuation.reset_apply, hc]
    · simp [ofVal_isZero_eq_true_iff, reset, Valuation.reset_apply, hc]
  · refine Bool.eq_iff_iff.mpr ?_
    rw [ofVal_fracLe_eq_true_iff]
    by_cases h₁ : c ∈ R <;> by_cases h₂ : c₂ ∈ R
    · simp [reset, Valuation.reset_apply, h₁, h₂]
    · simp [reset, Valuation.reset_apply, h₁, h₂, ofVal_intPart_le_iff, Int.fract_nonneg]
    · simp only [reset, Valuation.reset_apply, h₁, h₂, ↓reduceIte, zero_le, NNReal.coe_zero,
        Int.fract_zero, true_and, ofVal_isZero_eq_true_iff]
      exact ⟨fun ⟨hle, hfz⟩ => ⟨hle, le_antisymm hfz (Int.fract_nonneg _)⟩,
        fun ⟨hle, hz⟩ => ⟨hle, hz.le⟩⟩
    · simp [reset, Valuation.reset_apply, h₁, h₂, ofVal_fracLe_eq_true_iff]

/-- Whether clock `c` is active (at most its ceiling `M c`) in region `r`. -/
@[expose] def isActive (r : RegionState M) (c : Clock) : Bool :=
  decide ((r.intPart c).val ≤ M c)

/-- Whether at least one active clock has fractional part `0` in region `r`. -/
@[expose] def hasZero [Fintype Clock] (r : RegionState M) : Bool :=
  decide (∃ c : Clock, r.isActive c = true ∧ r.isZero c = true)

/-- Whether clock `c` has maximal fractional part among all active clocks in region `r`. -/
@[expose] def isMaxActive [Fintype Clock] (r : RegionState M) (c : Clock) : Bool :=
  r.isActive c && decide (∀ c' : Clock, r.isActive c' = true → r.fracLe c' c = true)

/-- Immediate Alur–Dill time-successor region of `r`:
- If some active clock has zero fractional part (`r.hasZero`), an infinitesimal delay pushes all
  clocks at `M c` above ceiling and moves all other zero-fraction clocks strictly below all
  previously positive fractional parts.
- Otherwise, advancing until the maximal active clock(s) reach the next integer increments their
  integer parts and sets their fractional parts to `0`. -/
@[expose] def timeSucc [Fintype Clock] (r : RegionState M) : RegionState M :=
  if r.hasZero then
    { intPart := fun c =>
        if (r.intPart c).val = M c then ⟨M c + 1, Nat.lt_succ_self _⟩ else r.intPart c
      isZero := fun _ => false
      fracLe := fun c₁ c₂ =>
        decide ((r.intPart c₁).val < M c₁) &&
        decide ((r.intPart c₂).val < M c₂) &&
        r.fracLe c₁ c₂ }
  else
    { intPart := fun c =>
        if r.isMaxActive c then
          ⟨min ((r.intPart c).val + 1) (M c + 1), by omega⟩
        else
          r.intPart c
      isZero := fun c => r.isMaxActive c
      fracLe := fun c₁ c₂ =>
        r.isActive c₁ && r.isActive c₂ &&
        if r.isMaxActive c₁ then true
        else if r.isMaxActive c₂ then false
        else r.fracLe c₁ c₂ }

/-! ### Soundness and completeness of `timeSucc` -/

private theorem ofVal_isActive_iff (v : Valuation Clock) (c : Clock) :
    (ofVal M v).isActive c = true ↔ v c ≤ (M c : NNReal) := by
  simp [isActive, ofVal_intPart_le_iff]

private theorem ofVal_hasZero_iff [Fintype Clock] (v : Valuation Clock) :
    (ofVal M v).hasZero = true ↔ ∃ c : Clock, v c ≤ (M c : NNReal) ∧ Int.fract (v c : ℝ) = 0 := by
  simp only [hasZero, decide_eq_true_eq, ofVal_isActive_iff, ofVal_isZero_eq_true_iff]
  exact ⟨fun ⟨c, h1, _, h2⟩ => ⟨c, h1, h2⟩, fun ⟨c, h1, h2⟩ => ⟨c, h1, h1, h2⟩⟩

private theorem ofVal_isMaxActive_iff [Fintype Clock] (v : Valuation Clock) (c : Clock) :
    (ofVal M v).isMaxActive c = true ↔
      v c ≤ (M c : NNReal) ∧
        ∀ c' : Clock, v c' ≤ (M c' : NNReal) → Int.fract (v c' : ℝ) ≤ Int.fract (v c : ℝ) := by
  simp only [isMaxActive, Bool.and_eq_true, decide_eq_true_eq, ofVal_isActive_iff,
    ofVal_fracLe_eq_true_iff]
  exact ⟨fun ⟨hc, hall⟩ => ⟨hc, fun c' hc' => (hall c' hc').2.2⟩,
    fun ⟨hc, hall⟩ => ⟨hc, fun c' hc' => ⟨hc', hc, hall c' hc'⟩⟩⟩

/-- Helper: when `hasZero` holds, any tiny positive delay `0 < t < 1` that keeps all active
positive-fraction clocks strictly below their next integer lands directly in `timeSucc`. -/
private theorem ofVal_delay_eq_timeSucc_of_hasZero [Fintype Clock]
    {v : Valuation Clock} (hz : (ofVal M v).hasZero = true)
    {t : NNReal} (ht_pos : 0 < (t : ℝ)) (ht_lt : (t : ℝ) < 1)
    (ht_small : ∀ c : Clock, v c ≤ (M c : NNReal) →
      0 < Int.fract (v c : ℝ) → Int.fract (v c : ℝ) + (t : ℝ) < 1) :
    ofVal M (v.delay t) = (ofVal M v).timeSucc := by
  have hsmall_all : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (t : ℝ) < 1 := by
    intro c hc
    rcases eq_or_lt_of_le (Int.fract_nonneg (v c : ℝ)) with h0 | hpos
    · rw [← h0, zero_add]; exact ht_lt
    · exact ht_small c hc hpos
  have hfl_eq : ∀ c : Clock, v c ≤ (M c : NNReal) →
      ⌊((v c + t : NNReal) : ℝ)⌋₊ = ⌊(v c : ℝ)⌋₊ :=
    fun c hc => floor_add_of_fract_add_lt_one (hsmall_all c hc)
  have hfr_eq : ∀ c : Clock, v c ≤ (M c : NNReal) →
      Int.fract ((v c + t : NNReal) : ℝ) = Int.fract (v c : ℝ) + (t : ℝ) :=
    fun c hc => fract_add_of_fract_add_lt_one (hsmall_all c hc)
  have hstay_iff : ∀ c : Clock, v c + t ≤ (M c : NNReal) ↔
      v c ≤ (M c : NNReal) ∧ ⌊(v c : ℝ)⌋₊ < M c := by
    intro c
    constructor
    · intro hle
      have hvc : v c ≤ (M c : NNReal) := le_trans le_self_add hle
      refine ⟨hvc, ?_⟩
      have hfl := hfl_eq c hvc
      have hfr := hfr_eq c hvc
      have hfr_pos : 0 < Int.fract ((v c + t : NNReal) : ℝ) := by
        linarith [Int.fract_nonneg (v c : ℝ)]
      rcases (le_natCast_iff (v c + t) (M c)).mp hle with hlt | ⟨_, h0⟩
      · rwa [hfl] at hlt
      · linarith
    · rintro ⟨hvc, hflt⟩
      rw [le_natCast_iff, hfl_eq c hvc]
      exact Or.inl hflt
  have hlt_iff : ∀ c : Clock, ((ofVal M v).intPart c).val < M c ↔
      v c ≤ (M c : NNReal) ∧ ⌊(v c : ℝ)⌋₊ < M c := by
    intro c
    by_cases hc : v c ≤ (M c : NNReal)
    · simp [ofVal_intPart_eq_floor hc, hc]
    · have htop := ofVal_intPart_eq_top (lt_of_not_ge hc)
      simp [htop, hc]
  ext c₁ c₂
  · simp only [timeSucc, hz, ↓reduceIte]
    by_cases hstay : v c₁ + t ≤ (M c₁ : NNReal)
    · obtain ⟨hvc, hflt⟩ := (hstay_iff c₁).mp hstay
      have hne : ((ofVal M v).intPart c₁).val ≠ M c₁ := by
        rw [ofVal_intPart_eq_floor hvc]; omega
      simp only [hne, ↓reduceIte]
      rw [ofVal_intPart_eq_floor hstay, ofVal_intPart_eq_floor hvc, Valuation.delay_apply,
        hfl_eq c₁ hvc]
    · rw [ofVal_intPart_eq_top (lt_of_not_ge hstay)]
      by_cases hvc : v c₁ ≤ (M c₁ : NNReal)
      · have hnotlt : ¬ ⌊(v c₁ : ℝ)⌋₊ < M c₁ := fun hlt => hstay ((hstay_iff c₁).mpr ⟨hvc, hlt⟩)
        have hfeq : ⌊(v c₁ : ℝ)⌋₊ = M c₁ :=
          le_antisymm (floor_le_of_le_natCast hvc) (not_lt.mp hnotlt)
        simp [ofVal_intPart_eq_floor hvc, hfeq]
      · have htop := ofVal_intPart_eq_top (lt_of_not_ge hvc)
        simp [htop]
  · simp only [timeSucc, hz, ↓reduceIte]
    rw [Bool.eq_false_iff, ne_eq, ofVal_isZero_eq_true_iff]
    rintro ⟨hstay, hfz⟩
    obtain ⟨hvc, _⟩ := (hstay_iff c₁).mp hstay
    have hfr := hfr_eq c₁ hvc
    have hfn := Int.fract_nonneg (v c₁ : ℝ)
    simp only [Valuation.delay_apply] at hfz
    linarith
  · simp only [timeSucc, hz, ↓reduceIte]
    refine Bool.eq_iff_iff.mpr ?_
    rw [ofVal_fracLe_eq_true_iff]
    simp only [Valuation.delay_apply, Bool.and_eq_true, decide_eq_true_eq, hstay_iff, hlt_iff,
      ofVal_fracLe_eq_true_iff]
    constructor
    · rintro ⟨⟨hvc₁, hlt₁⟩, ⟨hvc₂, hlt₂⟩, hfrle⟩
      rw [hfr_eq c₁ hvc₁, hfr_eq c₂ hvc₂, add_le_add_iff_right] at hfrle
      exact ⟨⟨⟨hvc₁, hlt₁⟩, ⟨hvc₂, hlt₂⟩⟩, hvc₁, hvc₂, hfrle⟩
    · rintro ⟨⟨⟨hvc₁, hlt₁⟩, ⟨hvc₂, hlt₂⟩⟩, _, _, hfrle⟩
      refine ⟨⟨hvc₁, hlt₁⟩, ⟨hvc₂, hlt₂⟩, ?_⟩
      rw [hfr_eq c₁ hvc₁, hfr_eq c₂ hvc₂]
      exact add_le_add_left hfrle _

private theorem fract_pos_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false)
    {c : Clock} (hc : v c ≤ (M c : NNReal)) :
    0 < Int.fract (v c : ℝ) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_
  have hz : (ofVal M v).hasZero = true :=
    (ofVal_hasZero_iff (M := M) v).mpr ⟨c, hc, h0.symm⟩
  rw [hnz] at hz
  cases hz

private theorem floor_lt_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false)
    {c : Clock} (hc : v c ≤ (M c : NNReal)) :
    ⌊(v c : ℝ)⌋₊ < M c := by
  rcases (le_natCast_iff (v c) (M c)).mp hc with hlt | ⟨_, h0⟩
  · exact hlt
  · linarith [fract_pos_of_not_hasZero hnz hc]

private theorem active_add_iff_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false) {δ : NNReal}
    (hδ_le : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (δ : ℝ) ≤ 1)
    (c : Clock) :
    v c + δ ≤ (M c : NNReal) ↔ v c ≤ (M c : NNReal) := by
  constructor
  · exact fun h => le_trans le_self_add h
  · intro hc
    have hlt := floor_lt_of_not_hasZero hnz hc
    rcases lt_or_eq_of_le (hδ_le c hc) with hlt' | heq
    · rw [le_natCast_iff, floor_add_of_fract_add_lt_one hlt']
      exact Or.inl hlt
    · have h2 : Int.fract (v c : ℝ) + (δ : ℝ) < 2 := by linarith [Int.fract_lt_one (v c : ℝ)]
      rw [le_natCast_iff, floor_add_of_one_le_fract_add heq.ge h2,
        fract_add_of_one_le_fract_add heq.ge h2]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt'' | heq'
      · exact Or.inl hlt''
      · exact Or.inr ⟨heq', by linarith⟩

private theorem ofVal_delay_eq_of_no_active
    {v : Valuation Clock} (hno_act : ∀ c : Clock, ¬ v c ≤ (M c : NNReal)) (d : NNReal) :
    ofVal M (v.delay d) = ofVal M v := by
  rw [ofVal_eq_iff]
  refine ⟨fun c => Or.inl ⟨lt_of_not_ge (fun h => hno_act c (le_trans le_self_add h)),
    lt_of_not_ge (hno_act c)⟩,
    fun c hc => absurd (le_trans le_self_add hc) (hno_act c),
    fun c₁ _ hc₁ _ => absurd (le_trans le_self_add hc₁) (hno_act c₁)⟩

private theorem ofVal_delay_eq_self_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false)
    {t : NNReal} (ht : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (t : ℝ) < 1) :
    ofVal M (v.delay t) = ofVal M v := by
  have hact_iff := active_add_iff_of_not_hasZero hnz fun c hc => (ht c hc).le
  rw [ofVal_eq_iff]
  refine ⟨fun c => ?_, fun c hc => ?_, fun c₁ c₂ hc₁ hc₂ => ?_⟩
  · by_cases hc : v c ≤ (M c : NNReal)
    · exact Or.inr ⟨(hact_iff c).mpr hc, hc, floor_add_of_fract_add_lt_one (ht c hc)⟩
    · have hc' : ¬ v c + t ≤ (M c : NNReal) := fun h => hc ((hact_iff c).mp h)
      exact Or.inl ⟨lt_of_not_ge hc', lt_of_not_ge hc⟩
  · have hc₀ : v c ≤ (M c : NNReal) := (hact_iff c).mp hc
    have hfr := fract_add_of_fract_add_lt_one (ht c hc₀)
    have hpos := fract_pos_of_not_hasZero hnz hc₀
    have htn : (0 : ℝ) ≤ t := t.coe_nonneg
    simp only [Valuation.delay_apply]
    constructor <;> intro h <;> linarith
  · have hc₁₀ : v c₁ ≤ (M c₁ : NNReal) := (hact_iff c₁).mp hc₁
    have hc₂₀ : v c₂ ≤ (M c₂ : NNReal) := (hact_iff c₂).mp hc₂
    simp only [Valuation.delay_apply, fract_add_of_fract_add_lt_one (ht c₁ hc₁₀),
      fract_add_of_fract_add_lt_one (ht c₂ hc₂₀)]
    constructor <;> intro h <;> linarith

/-- Helper: when `hasZero` is false and `δ = 1 - m` where `m` is the maximum fractional part of
all active clocks, `v.delay δ` lands in `timeSucc (ofVal M v)`. -/
private theorem ofVal_delay_eq_timeSucc_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false) {δ : NNReal}
    (hδ_le : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (δ : ℝ) ≤ 1)
    (hδ_max : ∀ c : Clock, v c ≤ (M c : NNReal) →
      (Int.fract (v c : ℝ) + (δ : ℝ) = 1 ↔ (ofVal M v).isMaxActive c = true)) :
    ofVal M (v.delay δ) = (ofVal M v).timeSucc := by
  have hact_iff := active_add_iff_of_not_hasZero hnz hδ_le
  have hfr : ∀ c : Clock, v c ≤ (M c : NNReal) →
      Int.fract ((v c + δ : NNReal) : ℝ) =
        if (ofVal M v).isMaxActive c then 0 else Int.fract (v c : ℝ) + (δ : ℝ) := by
    intro c hc
    by_cases hm : (ofVal M v).isMaxActive c = true
    · have heq := (hδ_max c hc).mpr hm
      have h2 : Int.fract (v c : ℝ) + (δ : ℝ) < 2 := by linarith
      simp only [hm, ↓reduceIte, fract_add_of_one_le_fract_add heq.ge h2]
      linarith
    · have hlt := lt_of_le_of_ne (hδ_le c hc) fun h => hm ((hδ_max c hc).mp h)
      have hmf : (ofVal M v).isMaxActive c = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, fract_add_of_fract_add_lt_one hlt]
  ext c₁ c₂
  · simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : v c₁ ≤ (M c₁ : NNReal)
    · rw [ofVal_intPart_eq_floor ((hact_iff c₁).mpr hc), Valuation.delay_apply]
      by_cases hm : (ofVal M v).isMaxActive c₁ = true
      · have heq := (hδ_max c₁ hc).mpr hm
        have hfl := floor_add_of_one_le_fract_add heq.ge (by linarith)
        have hlt := floor_lt_of_not_hasZero hnz hc
        simp only [hm, ↓reduceIte, ofVal_intPart_eq_floor hc, hfl]; omega
      · have hlt := lt_of_le_of_ne (hδ_le c₁ hc) fun h => hm ((hδ_max c₁ hc).mp h)
        have hmf : (ofVal M v).isMaxActive c₁ = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, ofVal_intPart_eq_floor hc,
          floor_add_of_fract_add_lt_one hlt]
    · have hnm : (ofVal M v).isMaxActive c₁ = false := by
        rw [Bool.eq_false_iff, ne_eq, ofVal_isMaxActive_iff]
        exact fun h => hc h.1
      simp only [hnm, Bool.false_eq_true, ↓reduceIte]
      rw [ofVal_intPart_eq_top (lt_of_not_ge (fun h => hc ((hact_iff c₁).mp h))),
        ofVal_intPart_eq_top (lt_of_not_ge hc)]
  · simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
    refine Bool.eq_iff_iff.mpr ?_
    rw [ofVal_isZero_eq_true_iff]
    simp only [Valuation.delay_apply, hact_iff]
    by_cases hc : v c₁ ≤ (M c₁ : NNReal)
    · rw [hfr c₁ hc]
      by_cases hm : (ofVal M v).isMaxActive c₁ = true
      · simp [hc, hm]
      · have hpos := fract_pos_of_not_hasZero hnz hc
        have hdn : (0 : ℝ) ≤ δ := δ.coe_nonneg
        simp only [hm, Bool.false_eq_true, ↓reduceIte, hc, true_and, iff_false]
        linarith
    · exact iff_of_false (fun h => hc h.1) fun hm => hc ((ofVal_isMaxActive_iff v c₁).mp hm).1
  · simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
    refine Bool.eq_iff_iff.mpr ?_
    rw [ofVal_fracLe_eq_true_iff]
    simp only [Valuation.delay_apply, hact_iff, Bool.and_eq_true, ofVal_isActive_iff]
    by_cases hc₁ : v c₁ ≤ (M c₁ : NNReal) <;> by_cases hc₂ : v c₂ ≤ (M c₂ : NNReal)
    · rw [hfr c₁ hc₁, hfr c₂ hc₂]
      by_cases hm₁ : (ofVal M v).isMaxActive c₁ = true <;>
        by_cases hm₂ : (ofVal M v).isMaxActive c₂ = true
      · simp [hc₁, hc₂, hm₁, hm₂]
      · simp [hc₁, hc₂, hm₁, hm₂, Int.fract_nonneg (v c₂ : ℝ), δ.coe_nonneg, add_nonneg]
      · have hpos := fract_pos_of_not_hasZero hnz hc₁
        have hdn : (0 : ℝ) ≤ δ := δ.coe_nonneg
        simp only [hc₁, hc₂, hm₁, hm₂, Bool.false_eq_true, ↓reduceIte, true_and]
        exact iff_of_false (fun h => by linarith) fun h => by cases h
      · simp only [hc₁, hc₂, hm₁, hm₂, Bool.false_eq_true, ↓reduceIte, true_and,
          ofVal_fracLe_eq_true_iff]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
    · simp [hc₁, hc₂]
    · simp [hc₁, hc₂]
    · simp [hc₁, hc₂]

/-- Every clock valuation admits a concrete delay `δ` landing in `(ofVal M v).timeSucc` such that
every intermediate instant `t ≤ δ` lies in either `ofVal M v` or `(ofVal M v).timeSucc`. -/
private theorem exists_small_delay_of_hasZero [Finite Clock] (v : Valuation Clock) :
    ∃ δ : NNReal, 0 < (δ : ℝ) ∧ (δ : ℝ) < 1 ∧
      ∀ c : Clock, v c ≤ (M c : NNReal) →
        0 < Int.fract (v c : ℝ) → Int.fract (v c : ℝ) + (δ : ℝ) < 1 := by
  classical
  let := Fintype.ofFinite Clock
  let S : Finset Clock :=
    Finset.univ.filter (fun c => v c ≤ (M c : NNReal) ∧ 0 < Int.fract (v c : ℝ))
  by_cases hS : S.Nonempty
  · let m : ℝ := S.sup' hS (fun c => Int.fract (v c : ℝ))
    have hm_lt : m < 1 := (Finset.sup'_lt_iff hS).mpr (fun c _ => Int.fract_lt_one _)
    have hm_nn : 0 ≤ m := by
      obtain ⟨c, hc⟩ := hS
      exact le_trans (Int.fract_nonneg _) (Finset.le_sup' (fun c => Int.fract (v c : ℝ)) hc)
    let δ : NNReal := ⟨(1 - m) / 2, by linarith⟩
    have hδcoe : (δ : ℝ) = (1 - m) / 2 := rfl
    refine ⟨δ, by rw [hδcoe]; linarith, by rw [hδcoe]; linarith, fun c hc hpos => ?_⟩
    have hle : Int.fract (v c : ℝ) ≤ m :=
      Finset.le_sup' (fun c => Int.fract (v c : ℝ)) (by simp [S, hc, hpos])
    rw [hδcoe]
    linarith
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    let δ : NNReal := ⟨1 / 2, by norm_num⟩
    have hδcoe : (δ : ℝ) = 1 / 2 := rfl
    refine ⟨δ, by rw [hδcoe]; norm_num, by rw [hδcoe]; norm_num, fun c hc hpos => ?_⟩
    have hcS : c ∈ S := by simp [S, hc, hpos]
    rw [hSe] at hcS
    exact absurd hcS (Finset.notMem_empty _)

private theorem exists_step_delay_of_not_hasZero [Fintype Clock]
    {v : Valuation Clock} (hnz : (ofVal M v).hasZero = false) :
    (∀ c : Clock, ¬ v c ≤ (M c : NNReal)) ∨
    ∃ δ : NNReal, 0 < (δ : ℝ) ∧
      ofVal M (v.delay δ) = (ofVal M v).timeSucc ∧
      (∀ t : NNReal, t < δ → ofVal M (v.delay t) = ofVal M v) ∧
      ∃ c₀ : Clock, v c₀ ≤ (M c₀ : NNReal) ∧ 0 < Int.fract (v c₀ : ℝ) ∧
        ⌊((v c₀ + δ : NNReal) : ℝ)⌋₊ = ⌊(v c₀ : ℝ)⌋₊ + 1 := by
  classical
  let S : Finset Clock :=
    Finset.univ.filter (fun c => v c ≤ (M c : NNReal) ∧ 0 < Int.fract (v c : ℝ))
  by_cases hS : S.Nonempty
  · right
    let m : ℝ := S.sup' hS (fun c => Int.fract (v c : ℝ))
    have hm_lt : m < 1 := (Finset.sup'_lt_iff hS).mpr (fun c _ => Int.fract_lt_one _)
    have hm_pos : 0 < m := by
      obtain ⟨c, hc⟩ := hS
      have hc' : v c ≤ (M c : NNReal) ∧ 0 < Int.fract (v c : ℝ) := by simpa [S] using hc
      exact lt_of_lt_of_le hc'.2 (Finset.le_sup' (fun c => Int.fract (v c : ℝ)) hc)
    let δ : NNReal := ⟨1 - m, by linarith⟩
    have hδcoe : (δ : ℝ) = 1 - m := rfl
    have hδ_pos : 0 < (δ : ℝ) := by rw [hδcoe]; linarith
    have hle_m : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) ≤ m := fun c hc =>
      Finset.le_sup' (fun c => Int.fract (v c : ℝ))
        (by simp [S, hc, fract_pos_of_not_hasZero hnz hc])
    have hδ_le : ∀ c : Clock, v c ≤ (M c : NNReal) → Int.fract (v c : ℝ) + (δ : ℝ) ≤ 1 := by
      intro c hc; have := hle_m c hc; linarith
    have hδ_max : ∀ c : Clock, v c ≤ (M c : NNReal) →
        (Int.fract (v c : ℝ) + (δ : ℝ) = 1 ↔ (ofVal M v).isMaxActive c = true) := by
      intro c hc
      rw [ofVal_isMaxActive_iff]
      constructor
      · intro heq
        have hcm : Int.fract (v c : ℝ) = m := by linarith
        exact ⟨hc, fun c' hc' => hcm ▸ hle_m c' hc'⟩
      · rintro ⟨_, hall⟩
        have hge : m ≤ Int.fract (v c : ℝ) :=
          (Finset.sup'_le_iff hS (f := fun c => Int.fract (v c : ℝ))).mpr fun c' hc' => by
            have hc'' : v c' ≤ (M c' : NNReal) ∧ 0 < Int.fract (v c' : ℝ) := by simpa [S] using hc'
            exact hall c' hc''.1
        have := hle_m c hc
        linarith
    obtain ⟨c₀, hc₀S, hc₀m⟩ := Finset.exists_mem_eq_sup' hS (fun c => Int.fract (v c : ℝ))
    have hc₀' : v c₀ ≤ (M c₀ : NNReal) ∧ 0 < Int.fract (v c₀ : ℝ) := by simpa [S] using hc₀S
    have hc₀_eq : Int.fract (v c₀ : ℝ) + (δ : ℝ) = 1 := by rw [← hc₀m, hδcoe]; ring
    refine ⟨δ, hδ_pos, ofVal_delay_eq_timeSucc_of_not_hasZero hnz hδ_le hδ_max,
      fun t ht => ofVal_delay_eq_self_of_not_hasZero hnz fun c hc => ?_,
      c₀, hc₀'.1, hc₀'.2, floor_add_of_one_le_fract_add hc₀_eq.ge (by linarith)⟩
    have htr : (t : ℝ) < (δ : ℝ) := NNReal.coe_lt_coe.mpr ht
    have := hle_m c hc
    linarith
  · left
    have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    intro c hc
    have hpos := fract_pos_of_not_hasZero hnz hc
    have hcS : c ∈ S := by simp [S, hc, hpos]
    rw [hSe] at hcS
    exact Finset.notMem_empty _ hcS

theorem exists_delay_timeSucc [Fintype Clock] (v : Valuation Clock) :
    ∃ δ : NNReal,
      ofVal M (v.delay δ) = (ofVal M v).timeSucc ∧
      ∀ t : NNReal, t ≤ δ →
        ofVal M (v.delay t) = ofVal M v ∨ ofVal M (v.delay t) = (ofVal M v).timeSucc := by
  by_cases hz : (ofVal M v).hasZero = true
  · obtain ⟨δ, hδ_pos, hδ_lt, hδ_small⟩ := exists_small_delay_of_hasZero (M := M) v
    have hsmall : ∀ t : NNReal, t ≤ δ → ∀ c : Clock,
        v c ≤ (M c : NNReal) → 0 < Int.fract (v c : ℝ) → Int.fract (v c : ℝ) + (t : ℝ) < 1 :=
      fun t ht c hc hp => lt_of_le_of_lt (add_le_add le_rfl (NNReal.coe_le_coe.mpr ht))
        (hδ_small c hc hp)
    refine ⟨δ, ofVal_delay_eq_timeSucc_of_hasZero hz hδ_pos hδ_lt (hsmall δ le_rfl),
      fun t ht => ?_⟩
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
    · exact Or.inl (by simp)
    · exact Or.inr (ofVal_delay_eq_timeSucc_of_hasZero hz (NNReal.coe_pos.mpr ht_pos)
        (lt_of_le_of_lt (NNReal.coe_le_coe.mpr ht) hδ_lt) (hsmall t ht))
  · have hnz : (ofVal M v).hasZero = false := Bool.eq_false_iff.mpr hz
    rcases exists_step_delay_of_not_hasZero hnz with hno_act | ⟨δ, _, hts, hstay, _⟩
    · have hts_self : (ofVal M v).timeSucc = ofVal M v := by
        ext c c₂
        · simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
          have hnm : (ofVal M v).isMaxActive c = false := by
            rw [Bool.eq_false_iff, ne_eq, ofVal_isMaxActive_iff]
            exact fun h => hno_act c h.1
          simp [hnm]
        · simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
          have hnm : (ofVal M v).isMaxActive c = false := by
            rw [Bool.eq_false_iff, ne_eq, ofVal_isMaxActive_iff]
            exact fun h => hno_act c h.1
          have hiz : (ofVal M v).isZero c = false := by
            rw [Bool.eq_false_iff, ne_eq, ofVal_isZero_eq_true_iff]
            exact fun h => hno_act c h.1
          rw [hnm, hiz]
        · simp only [timeSucc, hnz, Bool.false_eq_true, ↓reduceIte]
          have hna : (ofVal M v).isActive c = false := by
            rw [Bool.eq_false_iff, ne_eq, ofVal_isActive_iff]
            exact hno_act c
          have hfl : (ofVal M v).fracLe c c₂ = false := by
            rw [Bool.eq_false_iff, ne_eq, ofVal_fracLe_eq_true_iff]
            exact fun h => hno_act c h.1
          simp [hna, hfl]
      exact ⟨0, by simp [hts_self], fun t ht => Or.inl (by
        have h0 : t = 0 := le_antisymm ht (zero_le (a := t))
        simp [h0])⟩
    · refine ⟨δ, hts, fun t ht => ?_⟩
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact Or.inl (hstay t hlt)
      · exact Or.inr hts

/-- Monotone clock progress slot `0 .. 2*m + 1`: even values `2k` represent exact integers `k ≤ m`,
odd values `2k + 1` represent open intervals `(k, k + 1)` for `k < m`, and `2m + 1` represents
values strictly exceeding `m`. -/
private noncomputable def clockSlot (m : ℕ) (x : NNReal) : ℕ :=
  letI := Classical.propDecidable
  if x ≤ (m : NNReal) then
    2 * ⌊(x : ℝ)⌋₊ + if Int.fract (x : ℝ) = 0 then 0 else 1
  else
    2 * m + 1

private theorem clockSlot_le (m : ℕ) (x : NNReal) : clockSlot m x ≤ 2 * m + 1 := by
  classical
  unfold clockSlot
  split_ifs with h1 h2
  · have := floor_le_of_le_natCast h1; omega
  · rcases (le_natCast_iff x m).mp h1 with hlt | ⟨_, h0⟩
    · omega
    · exact absurd h0 h2
  · exact le_rfl

private theorem clockSlot_mono (m : ℕ) : Monotone (clockSlot m) := by
  classical
  intro x y hxy
  by_cases hx : x ≤ (m : NNReal)
  · by_cases hy : y ≤ (m : NNReal)
    · unfold clockSlot
      simp only [hx, hy, ↓reduceIte]
      have hfl : ⌊(x : ℝ)⌋₊ ≤ ⌊(y : ℝ)⌋₊ := Nat.floor_mono (NNReal.coe_le_coe.mpr hxy)
      rcases lt_or_eq_of_le hfl with hlt | heq
      · split_ifs <;> omega
      · rw [heq]
        split_ifs with hzx hzy hzy
        · exact le_rfl
        · omega
        · exfalso
          have hpos : 0 < Int.fract (x : ℝ) :=
            lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hzx)
          have hxyr : (x : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.mpr hxy
          have hxfr := floor_add_fract x
          have hyfr := floor_add_fract y
          rw [heq] at hxfr
          linarith
        · exact le_rfl
    · have hle := clockSlot_le m x
      unfold clockSlot at hle ⊢
      simpa [hx, hy] using hle
  · have hy : ¬ y ≤ (m : NNReal) := fun h => hx (le_trans hxy h)
    unfold clockSlot
    simp [hx, hy]

private theorem clockSlot_lt_of_zero_add_pos {m : ℕ} {x t : NNReal}
    (hx : x ≤ (m : NNReal)) (hz : Int.fract (x : ℝ) = 0) (ht : 0 < (t : ℝ)) :
    clockSlot m x < clockSlot m (x + t) := by
  classical
  unfold clockSlot
  simp only [hx, hz, ↓reduceIte, add_zero]
  by_cases hxt : x + t ≤ (m : NNReal)
  · simp only [hxt, ↓reduceIte]
    have hfl : ⌊(x : ℝ)⌋₊ ≤ ⌊((x + t : NNReal) : ℝ)⌋₊ :=
      Nat.floor_mono (NNReal.coe_le_coe.mpr le_self_add)
    rcases lt_or_eq_of_le hfl with hlt | heq
    · split_ifs <;> omega
    · have hnz : Int.fract ((x + t : NNReal) : ℝ) ≠ 0 := by
        intro h0
        have hx1 := floor_add_fract x
        have hx2 := floor_add_fract (x + t)
        rw [hz, add_zero] at hx1
        rw [h0, add_zero, ← heq] at hx2
        have hcoe : ((x + t : NNReal) : ℝ) = (x : ℝ) + (t : ℝ) := NNReal.coe_add x t
        linarith
      simp only [hnz, ↓reduceIte, ← heq]
      omega
  · simp only [hxt, ↓reduceIte]
    have := floor_le_of_le_natCast hx
    omega

private theorem clockSlot_lt_of_floor_succ {m : ℕ} {x δ : NNReal}
    (hx : x ≤ (m : NNReal)) (hpos : 0 < Int.fract (x : ℝ))
    (hfl : ⌊((x + δ : NNReal) : ℝ)⌋₊ = ⌊(x : ℝ)⌋₊ + 1) :
    clockSlot m x < clockSlot m (x + δ) := by
  classical
  unfold clockSlot
  have hnz : Int.fract (x : ℝ) ≠ 0 := hpos.ne'
  simp only [hx, hnz, ↓reduceIte]
  by_cases hxd : x + δ ≤ (m : NNReal)
  · simp only [hxd, ↓reduceIte, hfl]
    split_ifs <;> omega
  · simp only [hxd, ↓reduceIte]
    rcases (le_natCast_iff x m).mp hx with hlt | ⟨_, h0⟩
    · omega
    · exact absurd h0 hnz

private noncomputable def remainingSlots [Fintype Clock] (M : Clock → ℕ) (v : Valuation Clock) :
    ℕ :=
  ∑ c : Clock, (2 * M c + 1 - clockSlot (M c) (v c))

private theorem remainingSlots_lt_of_exists_lt [Fintype Clock]
    {v w : Valuation Clock} (hmono : ∀ c, clockSlot (M c) (v c) ≤ clockSlot (M c) (w c))
    {c₀ : Clock} (hlt : clockSlot (M c₀) (v c₀) < clockSlot (M c₀) (w c₀)) :
    remainingSlots M w < remainingSlots M v := by
  unfold remainingSlots
  refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
  · have := hmono c
    have := clockSlot_le (M c) (w c)
    omega
  · have := clockSlot_le (M c₀) (w c₀)
    omega

/-- Every continuous invariant-preserving delay from `v` by `d` decomposes into a finite chain
of `timeSucc` steps along which the invariant `φ` holds at every region. -/
theorem delay_to_timeSucc_chain [Fintype Clock]
    {φ : ClockConstraint Clock} (hφ : φ.BoundedBy M)
    (v : Valuation Clock) (d : NNReal)
    (hinv : ∀ t : NNReal, t ≤ d → φ.sat (v.delay t)) :
    Relation.ReflTransGen
      (fun r₁ r₂ : RegionState M =>
        r₂ = r₁.timeSucc ∧ r₁.satConstraint φ = true ∧ r₂.satConstraint φ = true)
      (ofVal M v) (ofVal M (v.delay d)) := by
  classical
  suffices ∀ (n : ℕ) (v : Valuation Clock), remainingSlots M v = n →
      ∀ d : NNReal, (∀ t : NNReal, t ≤ d → φ.sat (v.delay t)) →
      Relation.ReflTransGen
        (fun r₁ r₂ : RegionState M =>
          r₂ = r₁.timeSucc ∧ r₁.satConstraint φ = true ∧ r₂.satConstraint φ = true)
        (ofVal M v) (ofVal M (v.delay d)) from
    this (remainingSlots M v) v rfl d hinv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hrem d hinv
    rcases eq_or_lt_of_le (zero_le (a := d)) with rfl | hd_pos
    · rw [Valuation.delay_zero]
    · let step : ∀ (t₁ : NNReal), t₁ ≤ d →
          ofVal M (v.delay t₁) = (ofVal M v).timeSucc →
          (∃ c₀ : Clock, clockSlot (M c₀) (v c₀) < clockSlot (M c₀) ((v.delay t₁) c₀)) →
          Relation.ReflTransGen
            (fun r₁ r₂ : RegionState M =>
              r₂ = r₁.timeSucc ∧ r₁.satConstraint φ = true ∧ r₂.satConstraint φ = true)
            (ofVal M v) (ofVal M (v.delay d)) := fun t₁ ht₁_le_d hstep_eq ⟨c₀, hslot_lt⟩ => by
        have hsat0 : (ofVal M v).satConstraint φ = true := by
          rw [satConstraint_ofVal_iff v hφ]
          simpa using hinv 0 (zero_le (a := d))
        have hsat1 : (ofVal M (v.delay t₁)).satConstraint φ = true := by
          rw [satConstraint_ofVal_iff _ hφ]
          exact hinv t₁ ht₁_le_d
        have hrem_lt : remainingSlots M (v.delay t₁) < n := hrem ▸
          remainingSlots_lt_of_exists_lt (fun c => clockSlot_mono (M c) le_self_add) hslot_lt
        have htail := ih (remainingSlots M (v.delay t₁)) hrem_lt (v.delay t₁) rfl (d - t₁)
          fun t ht => by
            rw [Valuation.delay_add]
            exact hinv (t₁ + t) (by
              have hle : t₁ + t ≤ t₁ + (d - t₁) := add_le_add le_rfl ht
              rwa [add_tsub_cancel_of_le ht₁_le_d] at hle)
        rw [Valuation.delay_add, add_tsub_cancel_of_le ht₁_le_d] at htail
        exact Relation.ReflTransGen.head ⟨hstep_eq, hsat0, hstep_eq ▸ hsat1⟩ htail
      by_cases hz : (ofVal M v).hasZero = true
      · obtain ⟨c₀, hc₀_le, hc₀_z⟩ := (ofVal_hasZero_iff (M := M) v).mp hz
        obtain ⟨δ, hδ_pos, hδ_lt, hδ_small⟩ := exists_small_delay_of_hasZero (M := M) v
        let t₁ : NNReal := min d δ
        have ht₁_pos : 0 < (t₁ : ℝ) := by
          rw [NNReal.coe_pos]
          exact lt_min hd_pos (NNReal.coe_pos.mp hδ_pos)
        have ht₁_le_δ : t₁ ≤ δ := min_le_right d δ
        have hstep_eq : ofVal M (v.delay t₁) = (ofVal M v).timeSucc :=
          ofVal_delay_eq_timeSucc_of_hasZero hz ht₁_pos
            (lt_of_le_of_lt (NNReal.coe_le_coe.mpr ht₁_le_δ) hδ_lt) fun c hc hpos =>
              lt_of_le_of_lt (add_le_add le_rfl (NNReal.coe_le_coe.mpr ht₁_le_δ))
                (hδ_small c hc hpos)
        exact step t₁ (min_le_left d δ) hstep_eq
          ⟨c₀, clockSlot_lt_of_zero_add_pos hc₀_le hc₀_z ht₁_pos⟩
      · have hnz : (ofVal M v).hasZero = false := Bool.eq_false_iff.mpr hz
        rcases exists_step_delay_of_not_hasZero hnz with
            hno_act | ⟨δ, _, hstep_eq, hstay, c₀, hc₀_le, hc₀_pos, hc₀_fl⟩
        · rw [ofVal_delay_eq_of_no_active hno_act d]
        · by_cases hdδ : d < δ
          · rw [hstay d hdδ]
          · exact step δ (not_lt.mp hdδ) hstep_eq
              ⟨c₀, clockSlot_lt_of_floor_succ hc₀_le hc₀_pos hc₀_fl⟩

end RegionState

namespace TimedAutomaton

variable {Loc Act Clock : Type*}

/-- Lift a finite `timeSucc` chain staying inside `A.inv ℓ` to a single concrete delay transition
in `A.toLTS` from any valuation in the starting region. -/
private theorem lift_timeSucc_chain [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M)
    {ℓ : Loc} {r₁ r₂ : RegionState M}
    (hchain : Relation.ReflTransGen
      (fun a b : RegionState M =>
        b = a.timeSucc ∧ a.satConstraint (A.inv ℓ) = true ∧ b.satConstraint (A.inv ℓ) = true)
      r₁ r₂) :
    ∀ w : Valuation Clock, RegionState.ofVal M w = r₁ →
      (A.inv ℓ).sat w →
      ∃ d : NNReal, A.toLTS.Tr ⟨ℓ, w⟩ (.delay d) ⟨ℓ, w.delay d⟩ ∧
        RegionState.ofVal M (w.delay d) = r₂ := by
  induction hchain with
  | refl =>
    intro w hw hinv
    exact ⟨0, by simpa [Valuation.delay_zero] using A.toLTS_delay_zero hinv, by simpa using hw⟩
  | @tail rmid r₂ _ hstep ih =>
    intro w hw hinv
    obtain ⟨d₁, htr₁, hrmid⟩ := ih w hw hinv
    rcases hstep with ⟨rfl, hsat₁, hsat₂⟩
    obtain ⟨δ, hδ_end, hδ_mid⟩ := RegionState.exists_delay_timeSucc (M := M) (w.delay d₁)
    have htr₂ : A.toLTS.Tr ⟨ℓ, w.delay d₁⟩ (.delay δ) ⟨ℓ, (w.delay d₁).delay δ⟩ := by
      refine ⟨rfl, rfl, fun t ht => ?_⟩
      rw [← RegionState.satConstraint_ofVal_iff _ (hM.1 ℓ)]
      rcases hδ_mid t ht with hsame | hnext
      · rwa [hsame, hrmid]
      · rwa [hnext, hrmid]
    refine ⟨d₁ + δ, ?_, ?_⟩
    · simpa [Valuation.delay_add] using A.toLTS_delay_trans htr₁ htr₂
    · rw [← Valuation.delay_add, hδ_end, hrmid]

/-- Delay simulation for region-equivalent valuations under continuous location invariants. -/
theorem regionEquiv_delay_sim [Finite Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M)
    {ℓ : Loc} {v w : Valuation Clock} (heq : RegionEquiv M v w)
    {d : NNReal} (htr : A.toLTS.Tr ⟨ℓ, v⟩ (.delay d) ⟨ℓ, v.delay d⟩) :
    ∃ d' : NNReal,
      A.toLTS.Tr ⟨ℓ, w⟩ (.delay d') ⟨ℓ, w.delay d'⟩ ∧
      RegionEquiv M (v.delay d) (w.delay d') := by
  let _ : Fintype Clock := Fintype.ofFinite Clock
  have hinv_v : ∀ t : NNReal, t ≤ d → (A.inv ℓ).sat (v.delay t) := htr.2.2
  have hchain := RegionState.delay_to_timeSucc_chain (M := M) (hM.1 ℓ) v d hinv_v
  have hinv_w : (A.inv ℓ).sat w :=
    (heq.sat_iff (hM.1 ℓ)).mp (by simpa using hinv_v 0 (zero_le (a := d)))
  have hof : RegionState.ofVal M w = RegionState.ofVal M v :=
    (RegionState.ofVal_eq_iff w v).mpr heq.symm
  obtain ⟨d', htr', hof'⟩ := A.lift_timeSucc_chain hM hchain w hof hinv_w
  exact ⟨d', htr', (RegionState.ofVal_eq_iff _ _).mp hof'.symm⟩

/-- Time-abstract bisimulation for `ConfigRegionEquiv M` on `A.toAbstractLTS` under arbitrary
continuously-checked location invariants, extending the invariant-free clock-region equivalence of
[AlurDill1994] (Section 4) to timed safety automata as in [Alur1999] (Section 3). -/
theorem configRegionEquiv_isBisimulation [Finite Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M) :
    LTS.IsBisimulation A.toAbstractLTS A.toAbstractLTS (ConfigRegionEquiv M) := by
  have sim_step : ∀ {c₁ c₂ c₁' : Config Loc Clock} {μ : AbstractLabel Act},
      ConfigRegionEquiv M c₁ c₂ → A.toAbstractLTS.Tr c₁ μ c₁' →
      ∃ c₂', A.toAbstractLTS.Tr c₂ μ c₂' ∧ ConfigRegionEquiv M c₁' c₂' := by
    intro c₁ c₂ c₁' μ ⟨hloc, hreg⟩ htr
    cases c₁ with | mk ℓ₁ v₁ =>
    cases c₂ with | mk ℓ₂ v₂ =>
    cases c₁' with | mk ℓ₁' v₁' =>
    dsimp only at hloc hreg
    cases hloc
    cases μ with
    | delay =>
      rcases htr with ⟨d, hloc', hval', hinv⟩
      dsimp only at hloc' hval'
      cases hloc'; cases hval'
      obtain ⟨d', htr', hreg'⟩ :=
        A.regionEquiv_delay_sim hM hreg ⟨rfl, rfl, hinv⟩
      exact ⟨⟨ℓ₁, v₂.delay d'⟩, ⟨d', htr'⟩, ⟨rfl, hreg'⟩⟩
    | action a =>
      rcases htr with ⟨e, he, hsrc, hact, hdst, hinv₁, hguard, hval', hinv₂⟩
      dsimp only at hsrc hdst hval'
      cases hval'
      have hreg' : RegionEquiv M (v₁.reset e.resets) (v₂.reset e.resets) := hreg.reset e.resets
      refine ⟨⟨ℓ₁', v₂.reset e.resets⟩,
        ⟨e, he, hsrc, hact, hdst, (hreg.sat_iff (hM.1 ℓ₁)).mp hinv₁,
          (hreg.sat_iff (hM.2 e he)).mp hguard, rfl,
          (hreg'.sat_iff (hM.1 ℓ₁')).mp hinv₂⟩,
        ⟨rfl, hreg'⟩⟩
  intro c₁ c₂ hrel μ
  refine ⟨fun c₁' htr => sim_step hrel htr, fun c₂' htr => ?_⟩
  obtain ⟨c₁', htr', hrel'⟩ := sim_step ⟨hrel.1.symm, hrel.2.symm⟩ htr
  exact ⟨c₁', htr', ⟨hrel'.1.symm, hrel'.2.symm⟩⟩

end TimedAutomaton

end Cslib.Automata
