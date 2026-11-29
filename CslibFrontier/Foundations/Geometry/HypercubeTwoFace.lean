/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Parity
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypercube 2-Face Geometry and Two-Halfspace Covering

Geometric lemmas for closed real halfspaces on the `n`-dimensional Boolean hypercube:

* Parity-consistent restriction: any halfspace containing `(1/2)^n` can be restricted on any set of
  at least two coordinates to satisfy an arbitrary parity constraint while still containing the
  midpoint of the residual subcube.
* 2-face orthogonality: for any two normal vectors `w₁, w₂ ∈ ℝ^n`, there exists a point on a 2-face
  of `[-1, 1]^n` orthogonal to both.
* Two-halfspace covering: if a closed halfspace `H` containing `(1/2)^n` has its `{0, 1}^n` points
  covered by `H₁ ∪ H₂`, then fixing at most two coordinates preserves the midpoint inside either
  `H₁` or `H₂`.

## Main definitions

* `Cslib.Geometry.HypercubeTwoFace.RealHalfspace`: closed real halfspace
  `{x ∈ ℝ^n | ∑ i, w_i x_i ≥ b}`, with `IsGood` (`(1/2)^n ∈ H`) and `midpointVec`.
* `Cslib.Geometry.HypercubeTwoFace.PartialAssign`, `fixSet`, `extendPartial`:
  partial Boolean assignments on `Fin n`.
* `Cslib.Geometry.HypercubeTwoFace.boolVec`, `pm1Vec`, `IsOnTwoFace`: `{0, 1}`
  and `{-1, 1}` hypercube embeddings and 2-face membership.

## Main results

* `Cslib.Geometry.HypercubeTwoFace.exists_consistent_restriction` and
  `exists_consistent_extension`: parity-consistent midpoint-preserving restrictions.
* `Cslib.Geometry.HypercubeTwoFace.exists_orthogonal_on_twoFace`: existence of
  a 2-face point orthogonal to any two vectors in `ℝ^n`.
* `Cslib.Geometry.HypercubeTwoFace.crux_pm1`, `crux_bool`, and
  `crux_bool_restrict`: two-coordinate midpoint preservation under two-halfspace coverings.
-/

public section

namespace Cslib.Geometry.HypercubeTwoFace

open Cslib Cslib.Logic.PL Finset

/-- The `{0, 1}` real indicator vector of a Boolean assignment. -/
@[expose] def boolVec {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else 0

/-- A partial Boolean assignment on `Fin n`, with `none` representing a free coordinate. -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

/-- Coordinates fixed by a partial assignment. -/
@[expose] def fixSet {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isSome

/-- Coordinates left free by a partial assignment. -/
@[expose] def freeSet {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isNone

@[simp] theorem mem_fixSet {n : ℕ} {ρ : PartialAssign n} {i : Fin n} :
    i ∈ fixSet ρ ↔ (ρ i).isSome := by
  simp [fixSet]

@[simp] theorem mem_freeSet {n : ℕ} {ρ : PartialAssign n} {i : Fin n} :
    i ∈ freeSet ρ ↔ ρ i = none := by
  simp [freeSet]

/-- Extending a partial assignment `ρ` on its free coordinates by `τ`. -/
@[expose] def extendPartial {n : ℕ} (ρ τ : PartialAssign n) : PartialAssign n :=
  fun i => match ρ i with
    | some b => some b
    | none => τ i

theorem extendPartial_of_some {n : ℕ} {ρ τ : PartialAssign n} {i : Fin n} {b : Bool}
    (h : ρ i = some b) : extendPartial ρ τ i = some b := by
  simp [extendPartial, h]

theorem extendPartial_of_none {n : ℕ} {ρ τ : PartialAssign n} {i : Fin n}
    (h : ρ i = none) : extendPartial ρ τ i = τ i := by
  simp [extendPartial, h]

/-- A closed real halfspace `{x ∈ ℝ^n | ∑ i, w_i x_i ≥ b}`. -/
@[ext]
structure RealHalfspace (n : ℕ) where
  /-- Normal vector `w ∈ ℝ^n`. -/
  w : Fin n → ℝ
  /-- Threshold `b ∈ ℝ`. -/
  b : ℝ

namespace RealHalfspace

variable {n : ℕ}

/-- Membership of `x ∈ ℝ^n` in the closed halfspace `H`. -/
@[expose] def mem (H : RealHalfspace n) (x : Fin n → ℝ) : Prop :=
  H.b ≤ ∑ i : Fin n, H.w i * x i

/-- A halfspace is good if it contains the hypercube midpoint `(1/2)^n`. -/
@[expose] def IsGood (H : RealHalfspace n) : Prop :=
  H.mem (fun _ => (1 / 2 : ℝ))

/-- Midpoint vector of the subcube cut out by a partial assignment `ρ`. -/
@[expose] noncomputable def midpointVec (ρ : PartialAssign n) : Fin n → ℝ :=
  fun i => match ρ i with
    | some b => if b then 1 else 0
    | none => (1 / 2 : ℝ)

end RealHalfspace

/-! ### Parity-Consistent Midpoint Restrictions -/

/-- Parity-consistent restriction: given a halfspace `H` containing `(1/2)^n`, a set `I` of
at least two coordinates, and a target
parity bit `b`, there exists a partial assignment `ρ` fixing exactly `I` whose parity on `I` is
`b` such that `H ↾ ρ` remains good (`midpointVec ρ ∈ H`). -/
theorem exists_consistent_restriction {n : ℕ} (H : RealHalfspace n) (hgood : H.IsGood)
    {I : Finset (Fin n)} (hI : 2 ≤ I.card) (b : Bool) :
    ∃ ρ : PartialAssign n,
      fixSet ρ = I ∧
      parityOn I (fun i => (ρ i).getD false) = b ∧
      H.mem (RealHalfspace.midpointVec ρ) := by
  classical
  have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨k, hkI, hkmin⟩ := Finset.exists_min_image I (fun i => |H.w i|) hIne
  have herase_ne : (I.erase k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hkI]
    omega
  obtain ⟨j, hj⟩ := herase_ne
  let valRest : Fin n → Bool := fun i => decide (0 ≤ H.w i)
  let bk : Bool := xor b (parityOn (I.erase k) valRest)
  let val : Fin n → Bool := fun i => if i = k then bk else valRest i
  let ρ : PartialAssign n := fun i => if i ∈ I then some (val i) else none
  have hfix : fixSet ρ = I := by
    ext i
    simp [fixSet, ρ]
  have hget : ∀ i ∈ I, (ρ i).getD false = val i := fun i hi => by simp [ρ, hi]
  have hpar : parityOn I (fun i => (ρ i).getD false) = b := by
    have hcongr : parityOn I (fun i => (ρ i).getD false) = parityOn I val := by
      simp only [parityOn]
      have hf : I.filter (fun i => (ρ i).getD false = true) =
          I.filter (fun i => val i = true) :=
        Finset.filter_congr fun i hi => by rw [hget i hi]
      rw [hf]
    rw [hcongr]
    have hsplit : parityOn I val = xor (val k) (parityOn (I.erase k) val) := by
      simp only [parityOn]
      rw [← Finset.insert_erase hkI, Finset.filter_insert]
      have hnotmem : k ∉ (I.erase k).filter fun i => val i = true :=
        fun h => (Finset.notMem_erase k I) (Finset.mem_filter.1 h).1
      cases hv : val k with
      | false => simp
      | true =>
        simp only [↓reduceIte, Finset.card_insert_of_notMem hnotmem, Bool.true_xor]
        rcases Nat.mod_two_eq_zero_or_one ((I.erase k).filter fun i => val i = true).card with
          h | h <;> simp [Nat.add_mod, h]
    have hrest : parityOn (I.erase k) val = parityOn (I.erase k) valRest := by
      simp only [parityOn]
      have hf : (I.erase k).filter (fun i => val i = true) =
          (I.erase k).filter (fun i => valRest i = true) :=
        Finset.filter_congr fun i hi => by
          have hne : i ≠ k := (Finset.mem_erase.1 hi).1
          simp [val, hne]
      rw [hf]
    rw [hsplit, hrest]
    simp [val, bk]
  refine ⟨ρ, hfix, hpar, ?_⟩
  rw [RealHalfspace.mem]
  have hhalf : H.b ≤ ∑ i : Fin n, H.w i * (1 / 2 : ℝ) := hgood
  suffices hdiff : 0 ≤ ∑ i : Fin n, H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) by
    have hrew : ∑ i : Fin n, H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) =
        (∑ i : Fin n, H.w i * RealHalfspace.midpointVec ρ i) -
        ∑ i : Fin n, H.w i * (1 / 2 : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hout : ∑ i : Fin n, H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) =
      ∑ i ∈ I, H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) := by
    refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_).symm
    simp [RealHalfspace.midpointVec, ρ, hi]
  rw [hout, ← Finset.insert_erase hkI, Finset.sum_insert (Finset.notMem_erase k I)]
  have hrest_val : ∀ i ∈ I.erase k,
      H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) = |H.w i| / 2 := by
    intro i hi
    have hiI : i ∈ I := Finset.mem_of_mem_erase hi
    have hne : i ≠ k := (Finset.mem_erase.1 hi).1
    simp only [RealHalfspace.midpointVec, ρ, hiI, ↓reduceIte, val, hne, valRest]
    by_cases hw : 0 ≤ H.w i
    · simp only [hw, decide_true, ↓reduceIte, abs_of_nonneg hw]; ring
    · push Not at hw
      simp only [not_le.2 hw, decide_false, Bool.false_eq_true, ↓reduceIte, abs_of_neg hw]; ring
  have hk_bound : -(|H.w k| / 2) ≤ H.w k * (RealHalfspace.midpointVec ρ k - 1 / 2) := by
    simp only [RealHalfspace.midpointVec, ρ, hkI, ↓reduceIte, val]
    cases bk <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have := neg_abs_le (H.w k); have := le_abs_self (H.w k); linarith
    · have := neg_abs_le (H.w k); have := le_abs_self (H.w k); linarith
  have hsum_ge :
      |H.w j| / 2 ≤ ∑ i ∈ I.erase k, H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) := by
    calc |H.w j| / 2 ≤ ∑ i ∈ I.erase k, |H.w i| / 2 :=
          Finset.single_le_sum (f := fun i => |H.w i| / 2)
            (fun i _ => div_nonneg (abs_nonneg _) (by norm_num)) hj
      _ = ∑ i ∈ I.erase k, H.w i * (RealHalfspace.midpointVec ρ i - 1 / 2) :=
          (Finset.sum_congr rfl hrest_val).symm
  have hkj : |H.w k| ≤ |H.w j| := hkmin j (Finset.mem_of_mem_erase hj)
  linarith

/-- Restricted parity-consistent extension: extending a partial assignment `ρ₀` on
a set `I` disjoint from `fixSet ρ₀` of size `≥ 2` to satisfy a parity constraint while keeping
`midpointVec` inside `H`. -/
theorem exists_consistent_extension {n : ℕ} (H : RealHalfspace n) (ρ₀ : PartialAssign n)
    (hgood : H.mem (RealHalfspace.midpointVec ρ₀))
    {I : Finset (Fin n)} (hdisj : Disjoint I (fixSet ρ₀)) (hI : 2 ≤ I.card) (b : Bool) :
    ∃ τ : PartialAssign n,
      fixSet τ = I ∧
      parityOn I (fun i => (τ i).getD false) = b ∧
      H.mem (RealHalfspace.midpointVec (extendPartial ρ₀ τ)) := by
  classical
  let H' : RealHalfspace n :=
    ⟨fun i => if i ∈ I then H.w i else 0,
      H.b - ∑ i ∈ Finset.univ \ I, H.w i * RealHalfspace.midpointVec ρ₀ i⟩
  have hgood' : H'.IsGood := by
    rw [RealHalfspace.IsGood, RealHalfspace.mem]
    have hsplit : ∑ i : Fin n, H.w i * RealHalfspace.midpointVec ρ₀ i =
        (∑ i ∈ I, H.w i * RealHalfspace.midpointVec ρ₀ i) +
        ∑ i ∈ Finset.univ \ I, H.w i * RealHalfspace.midpointVec ρ₀ i := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ I)]
    have hIhalf : ∀ i ∈ I, RealHalfspace.midpointVec ρ₀ i = 1 / 2 := fun i hi => by
      have hnotfix : i ∉ fixSet ρ₀ := Finset.disjoint_left.1 hdisj hi
      have hnone : ρ₀ i = none := by
        cases h : ρ₀ i
        · rfl
        · exact absurd (by simp [fixSet, h]) hnotfix
      simp [RealHalfspace.midpointVec, hnone]
    have hsumI : ∑ i : Fin n, H'.w i * (1 / 2 : ℝ) =
        ∑ i ∈ I, H.w i * RealHalfspace.midpointVec ρ₀ i := by
      calc ∑ i : Fin n, H'.w i * (1 / 2 : ℝ)
          = ∑ i ∈ I, H'.w i * (1 / 2 : ℝ) := by
            refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_).symm
            simp [H', hi]
        _ = ∑ i ∈ I, H.w i * RealHalfspace.midpointVec ρ₀ i := by
            refine Finset.sum_congr rfl fun i hi => by simp [H', hi, hIhalf i hi]
    dsimp only [H'] at hsumI ⊢
    rw [RealHalfspace.mem] at hgood
    linarith
  obtain ⟨τ, hfix, hpar, hmem'⟩ := exists_consistent_restriction H' hgood' hI b
  refine ⟨τ, hfix, hpar, ?_⟩
  rw [RealHalfspace.mem] at hmem' ⊢
  have hext_in : ∀ i ∈ I,
      RealHalfspace.midpointVec (extendPartial ρ₀ τ) i = RealHalfspace.midpointVec τ i := by
    intro i hi
    have hnotfix : i ∉ fixSet ρ₀ := Finset.disjoint_left.1 hdisj hi
    have hnone : ρ₀ i = none := by
      cases h : ρ₀ i
      · rfl
      · exact absurd (by simp [fixSet, h]) hnotfix
    simp [RealHalfspace.midpointVec, extendPartial, hnone]
  have hext_out : ∀ i ∈ Finset.univ \ I,
      RealHalfspace.midpointVec (extendPartial ρ₀ τ) i = RealHalfspace.midpointVec ρ₀ i := by
    intro i hi
    have hiI : i ∉ I := (Finset.mem_sdiff.1 hi).2
    have hnotfixτ : i ∉ fixSet τ := hfix ▸ hiI
    have hnoneτ : τ i = none := by
      cases h : τ i
      · rfl
      · exact absurd (by simp [fixSet, h]) hnotfixτ
    cases h : ρ₀ i <;> simp [RealHalfspace.midpointVec, extendPartial, h, hnoneτ]
  have hsplit : ∑ i : Fin n, H.w i * RealHalfspace.midpointVec (extendPartial ρ₀ τ) i =
      (∑ i ∈ I, H.w i * RealHalfspace.midpointVec τ i) +
      ∑ i ∈ Finset.univ \ I, H.w i * RealHalfspace.midpointVec ρ₀ i := by
    have hunion : I ∪ Finset.univ \ I = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ I)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union disjoint_sdiff_self_right]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [hext_in i hi]
    · exact Finset.sum_congr rfl fun i hi => by rw [hext_out i hi]
  have hsumH' : ∑ i : Fin n, H'.w i * RealHalfspace.midpointVec τ i =
      ∑ i ∈ I, H.w i * RealHalfspace.midpointVec τ i := by
    refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_).symm.trans ?_
    · simp [H', hi]
    · exact Finset.sum_congr rfl fun i hi => by simp [H', hi]
  rw [hsplit]
  dsimp only [H'] at hmem' hsumH'
  linarith

/-! ### Orthogonal Vector on a 2-Face -/

/-- The `{-1, 1}` real indicator vector of a Boolean assignment. -/
@[expose] def pm1Vec {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else -1

/-- A vector `v ∈ [-1, 1]^n` lies on a 2-face of `[-1, 1]^n` if at
most two of its coordinates lie strictly inside `(-1, 1)`. -/
@[expose] def IsOnTwoFace {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, -1 ≤ v i ∧ v i ≤ 1) ∧
  (Finset.univ.filter fun i : Fin n => v i ≠ 1 ∧ v i ≠ -1).card ≤ 2

/-- Iterative rounding step: given `v ∈ [-1, 1]^n` orthogonal to
`w₁, w₂` with `k` strictly interior coordinates, produce `v'` with at most `2` strictly interior
coordinates. -/
private theorem exists_orthogonal_on_twoFace_aux {n : ℕ} (w₁ w₂ : Fin n → ℝ) :
    ∀ (k : ℕ) (v : Fin n → ℝ),
      (∀ i, -1 ≤ v i ∧ v i ≤ 1) →
      (∑ i, w₁ i * v i = 0) →
      (∑ i, w₂ i * v i = 0) →
      (Finset.univ.filter fun i : Fin n => v i ≠ 1 ∧ v i ≠ -1).card ≤ k →
      ∃ v' : Fin n → ℝ, IsOnTwoFace v' ∧
        (∑ i, w₁ i * v' i = 0) ∧ (∑ i, w₂ i * v' i = 0) := by
  intro k
  induction k with
  | zero =>
    intro v hv hw₁ hw₂ hcard
    exact ⟨v, ⟨hv, by omega⟩, hw₁, hw₂⟩
  | succ k ih =>
    intro v hv hw₁ hw₂ hcard
    classical
    set F : Finset (Fin n) := Finset.univ.filter fun i : Fin n => v i ≠ 1 ∧ v i ≠ -1
    by_cases hle2 : F.card ≤ 2
    · exact ⟨v, ⟨hv, hle2⟩, hw₁, hw₂⟩
    push Not at hle2
    -- Construct a nonzero direction `u` supported on `F` and orthogonal to `w₁, w₂`.
    let L : (F → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun u => ![∑ i : F, w₁ i.val * u i, ∑ i : F, w₂ i.val * u i]
        map_add' := fun u₁ u₂ => by
          ext r
          fin_cases r <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext r
          fin_cases r <;> simp [Finset.mul_sum, mul_left_comm] }
    have hnotinj : ¬ Function.Injective L := by
      intro hinj
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_fin] at hfin
      omega
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      exact hnotinj (LinearMap.ker_eq_bot.1 hbot)
    obtain ⟨u₀, hu₀ker, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let u : Fin n → ℝ := fun i => if h : i ∈ F then u₀ ⟨i, h⟩ else 0
    have hu_out : ∀ i, i ∉ F → u i = 0 := fun i hi => by simp [u, hi]
    have hu_w₁ : ∑ i, w₁ i * u i = 0 := by
      have h0 : L u₀ 0 = 0 := congr_fun (LinearMap.mem_ker.1 hu₀ker) 0
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero] at h0
      calc ∑ i : Fin n, w₁ i * u i = ∑ i ∈ F, w₁ i * u i := by
            refine (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => ?_).symm
            simp [u, hi]
        _ = ∑ i : F, w₁ i.val * u₀ i := by
            rw [← Finset.sum_attach F]
            refine Finset.sum_congr rfl fun i _ => by simp [u, i.property]
        _ = 0 := h0
    have hu_w₂ : ∑ i, w₂ i * u i = 0 := by
      have h1 : L u₀ 1 = 0 := congr_fun (LinearMap.mem_ker.1 hu₀ker) 1
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h1
      calc ∑ i : Fin n, w₂ i * u i = ∑ i ∈ F, w₂ i * u i := by
            refine (Finset.sum_subset (Finset.subset_univ F) fun i _ hi => ?_).symm
            simp [u, hi]
        _ = ∑ i : F, w₂ i.val * u₀ i := by
            rw [← Finset.sum_attach F]
            refine Finset.sum_congr rfl fun i _ => by simp [u, i.property]
        _ = 0 := h1
    let T : Finset (Fin n) := F.filter fun i => u i ≠ 0
    have hTne : T.Nonempty := by
      have hex : ∃ i : F, u₀ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu₀ne (funext hall)
      obtain ⟨⟨j, hjF⟩, hjne⟩ := hex
      exact ⟨j, Finset.mem_filter.2 ⟨hjF, by simpa [u, hjF] using hjne⟩⟩
    let step : Fin n → ℝ := fun i => if 0 < u i then (1 - v i) / u i else (-1 - v i) / u i
    obtain ⟨j₀, hj₀T, hj₀min⟩ := Finset.exists_min_image T step hTne
    set α : ℝ := step j₀
    have hstep_pos : ∀ i ∈ T, 0 < step i := by
      intro i hi
      have hiF : i ∈ F := (Finset.mem_filter.1 hi).1
      have hiu : u i ≠ 0 := (Finset.mem_filter.1 hi).2
      have hvi := hv i
      have hne1 : v i ≠ 1 := (Finset.mem_filter.1 hiF).2.1
      have hnem1 : v i ≠ -1 := (Finset.mem_filter.1 hiF).2.2
      dsimp only [step]
      split_ifs with hpos
      · exact div_pos (by linarith [lt_of_le_of_ne hvi.2 hne1]) hpos
      · have hneg : u i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hiu
        exact div_pos_of_neg_of_neg (by linarith [lt_of_le_of_ne hvi.1 hnem1.symm]) hneg
    have hαpos : 0 < α := hstep_pos j₀ hj₀T
    let v₁ : Fin n → ℝ := fun i => v i + α * u i
    have hv₁_box : ∀ i, -1 ≤ v₁ i ∧ v₁ i ≤ 1 := by
      intro i
      by_cases hiT : i ∈ T
      · have hle : α ≤ step i := hj₀min i hiT
        have hiu : u i ≠ 0 := (Finset.mem_filter.1 hiT).2
        have hvi := hv i
        dsimp only [v₁, step] at hle ⊢
        split_ifs at hle with hpos
        · have hmul : α * u i ≤ 1 - v i := (le_div_iff₀ hpos).1 hle
          have hpos' : 0 ≤ α * u i := mul_nonneg hαpos.le hpos.le
          exact ⟨by linarith, by linarith⟩
        · have hneg : u i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hiu
          have hmul : -1 - v i ≤ α * u i := (le_div_iff_of_neg hneg).1 hle
          have hneg' : α * u i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hαpos.le hneg.le
          exact ⟨by linarith, by linarith⟩
      · have hu0 : u i = 0 := by
          by_cases hiF : i ∈ F
          · by_contra hne
            exact hiT (Finset.mem_filter.2 ⟨hiF, hne⟩)
          · exact hu_out i hiF
        simpa [v₁, hu0] using hv i
    have hv₁_w₁ : ∑ i, w₁ i * v₁ i = 0 := by
      have : ∑ i, w₁ i * v₁ i = (∑ i, w₁ i * v i) + α * ∑ i, w₁ i * u i := by
        simp only [v₁, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw₁, hu_w₁]; ring
    have hv₁_w₂ : ∑ i, w₂ i * v₁ i = 0 := by
      have : ∑ i, w₂ i * v₁ i = (∑ i, w₂ i * v i) + α * ∑ i, w₂ i * u i := by
        simp only [v₁, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw₂, hu_w₂]; ring
    have hF₁_ssub : (Finset.univ.filter fun i : Fin n => v₁ i ≠ 1 ∧ v₁ i ≠ -1) ⊂ F := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j₀, (Finset.mem_filter.1 hj₀T).1, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
        have hju : u j₀ ≠ 0 := (Finset.mem_filter.1 hj₀T).2
        dsimp only [v₁, α, step]
        split_ifs with hpos
        · left
          rw [div_mul_cancel₀ _ hju]
          ring
        · right
          rw [div_mul_cancel₀ _ hju]
          ring
      · intro i hi
        by_contra hiF
        have hu0 : u i = 0 := hu_out i hiF
        have hv1eq : v₁ i = v i := by simp [v₁, hu0]
        rw [Finset.mem_filter] at hi
        exact hiF (Finset.mem_filter.2 ⟨Finset.mem_univ i, hv1eq ▸ hi.2⟩)
    have hF₁_le : (Finset.univ.filter fun i : Fin n => v₁ i ≠ 1 ∧ v₁ i ≠ -1).card ≤ k := by
      have hlt := Finset.card_lt_card hF₁_ssub
      omega
    exact ih v₁ hv₁_box hv₁_w₁ hv₁_w₂ hF₁_le

/-- For any two vectors
`w₁, w₂ ∈ ℝ^n`, there is a vector `v ∈ [-1, 1]^n` lying on a 2-face of `[-1, 1]^n` that is
orthogonal to both `w₁` and `w₂`. -/
theorem exists_orthogonal_on_twoFace {n : ℕ} (w₁ w₂ : Fin n → ℝ) :
    ∃ v : Fin n → ℝ, IsOnTwoFace v ∧ (∑ i, w₁ i * v i = 0) ∧ (∑ i, w₂ i * v i = 0) :=
  exists_orthogonal_on_twoFace_aux w₁ w₂ n 0
    (fun _ => ⟨by norm_num, by norm_num⟩) (by simp) (by simp)
    (by exact (Finset.card_le_univ _).trans (by simp))

/-! ### Two-Halfspace Covering on the Hypercube -/

/-- Rounding step: if `v` is orthogonal to `H'.w`, `a ∈ H'`, and `a - v` is
supported in `F` with `‖a - v‖_∞ ≤ 1`, then there is a `{-1, 0, 1}` vector `y ∈ H'` supported
in `F`. -/
private theorem exists_pm1_zero_of_diff_bound {n : ℕ} (H' : RealHalfspace n)
    {F : Finset (Fin n)} {a v : Fin n → ℝ}
    (ha : H'.mem a) (horth : ∑ i, H'.w i * v i = 0)
    (hsupp : ∀ i, i ∉ F → a i - v i = 0)
    (hbound : ∀ i, |a i - v i| ≤ 1) :
    ∃ y : Fin n → ℝ,
      (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧
      (Finset.univ.filter fun i : Fin n => y i ≠ 0).card ≤ F.card ∧
      H'.mem y := by
  classical
  let y : Fin n → ℝ := fun i => if i ∈ F then (if 0 ≤ H'.w i then 1 else -1) else 0
  refine ⟨y, fun i => ?_, ?_, ?_⟩
  · dsimp only [y]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · refine Finset.card_le_card fun i hi => ?_
    have hyne : y i ≠ 0 := (Finset.mem_filter.1 hi).2
    by_contra hiF
    exact hyne (by simp [y, hiF])
  · rw [RealHalfspace.mem] at ha ⊢
    have hdiff : ∑ i, H'.w i * (a i - v i) = ∑ i, H'.w i * a i := by
      simp only [mul_sub, Finset.sum_sub_distrib, horth, sub_zero]
    have hle : ∑ i, H'.w i * (a i - v i) ≤ ∑ i, H'.w i * y i := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hiF : i ∈ F
      · have hbi := abs_le.1 (hbound i)
        dsimp only [y]
        rw [ite_eq_left hiF]
        split_ifs with hw
        · nlinarith
        · nlinarith
      · rw [hsupp i hiF]
        simp [y, hiF]
    linarith

/-- Hypercube `{-1, 1}^n` halfspace covering lemma: if `H` is a halfspace
containing `0^n` and `H ∩ {-1, 1}^n ⊆ H₁ ∪ H₂`, then one of `H₁` or `H₂` contains a point
`y ∈ {-1, 0, 1}^n` with at most two nonzero coordinates. -/
theorem crux_pm1 {n : ℕ} (H H₁ H₂ : RealHalfspace n) (hH : H.mem 0)
    (hcover : ∀ σ : Fin n → Bool, H.mem (pm1Vec σ) →
      H₁.mem (pm1Vec σ) ∨ H₂.mem (pm1Vec σ)) :
    ∃ y : Fin n → ℝ,
      (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧
      (Finset.univ.filter fun i : Fin n => y i ≠ 0).card ≤ 2 ∧
      (H₁.mem y ∨ H₂.mem y) := by
  classical
  obtain ⟨v, ⟨hvbox, hvcard⟩, hv1, hv2⟩ := exists_orthogonal_on_twoFace H₁.w H₂.w
  set F : Finset (Fin n) := Finset.univ.filter fun i : Fin n => v i ≠ 1 ∧ v i ≠ -1
  let σ₀ : Fin n → Bool := fun i => decide (0 ≤ v i)
  have hdiff₀_supp : ∀ i, i ∉ F → pm1Vec σ₀ i - v i = 0 := by
    intro i hiF
    have hv1m1 : v i = 1 ∨ v i = -1 := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hiF
      exact hiF
    rcases hv1m1 with h1 | hm1
    · simp [pm1Vec, σ₀, h1]
    · simp [pm1Vec, σ₀, hm1]; norm_num
  have hdiff₀_bound : ∀ i, |pm1Vec σ₀ i - v i| ≤ 1 := by
    intro i
    have hvi := hvbox i
    rw [abs_le]
    by_cases h0 : 0 ≤ v i
    · simp only [pm1Vec, σ₀, h0, decide_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · push Not at h0
      simp only [pm1Vec, σ₀, not_le.2 h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
  have hHb : H.b ≤ 0 := by simpa [RealHalfspace.mem] using hH
  -- Choose either `(σ₀, v)` or `(!σ₀, -v)` so that `pm1Vec σ ∈ H`.
  obtain ⟨σ, v', hHσ, hv'1, hv'2, hsupp, hbound⟩ :
      ∃ (σ : Fin n → Bool) (v' : Fin n → ℝ),
        H.mem (pm1Vec σ) ∧ (∑ i, H₁.w i * v' i = 0) ∧ (∑ i, H₂.w i * v' i = 0) ∧
        (∀ i, i ∉ F → pm1Vec σ i - v' i = 0) ∧ (∀ i, |pm1Vec σ i - v' i| ≤ 1) := by
    by_cases hpos : 0 ≤ ∑ i, H.w i * pm1Vec σ₀ i
    · exact ⟨σ₀, v, le_trans hHb hpos, hv1, hv2, hdiff₀_supp, hdiff₀_bound⟩
    · push Not at hpos
      let σ₁ : Fin n → Bool := fun i => !(σ₀ i)
      have hneg : ∀ i, pm1Vec σ₁ i = -pm1Vec σ₀ i := fun i => by
        cases h : σ₀ i <;> simp [pm1Vec, σ₁, h]
      refine ⟨σ₁, -v, ?_, ?_, ?_, ?_, ?_⟩
      · rw [RealHalfspace.mem]
        have hsum : ∑ i, H.w i * pm1Vec σ₁ i = -(∑ i, H.w i * pm1Vec σ₀ i) := by
          simp_rw [hneg, mul_neg, Finset.sum_neg_distrib]
        linarith
      · simp [mul_neg, Finset.sum_neg_distrib, hv1]
      · simp [mul_neg, Finset.sum_neg_distrib, hv2]
      · intro i hiF
        simp only [hneg, Pi.neg_apply, sub_neg_eq_add]
        have := hdiff₀_supp i hiF
        linarith
      · intro i
        simp only [hneg, Pi.neg_apply, sub_neg_eq_add]
        have hrew : -pm1Vec σ₀ i + v i = -(pm1Vec σ₀ i - v i) := by ring
        rw [hrew, abs_neg]
        exact hdiff₀_bound i
  rcases hcover σ hHσ with h1 | h2
  · obtain ⟨y, hyval, hycard, hy1⟩ :=
      exists_pm1_zero_of_diff_bound H₁ h1 hv'1 hsupp hbound
    exact ⟨y, hyval, hycard.trans hvcard, Or.inl hy1⟩
  · obtain ⟨y, hyval, hycard, hy2⟩ :=
      exists_pm1_zero_of_diff_bound H₂ h2 hv'2 hsupp hbound
    exact ⟨y, hyval, hycard.trans hvcard, Or.inr hy2⟩

/-- Translating a halfspace on `[0, 1]^n` to `[-1, 1]^n` via `x_i = (1 + u_i) / 2`. -/
private noncomputable def halfspaceToPM1 {n : ℕ} (K : RealHalfspace n) : RealHalfspace n :=
  ⟨fun i => K.w i / 2, K.b - ∑ i, K.w i / 2⟩

private theorem mem_halfspaceToPM1_iff {n : ℕ} (K : RealHalfspace n) (u : Fin n → ℝ) :
    (halfspaceToPM1 K).mem u ↔ K.mem (fun i => (1 + u i) / 2) := by
  simp only [halfspaceToPM1, RealHalfspace.mem]
  have hsum : ∑ i : Fin n, K.w i * ((1 + u i) / 2) =
      (∑ i : Fin n, K.w i / 2) + ∑ i : Fin n, K.w i / 2 * u i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Boolean hypercube `{0, 1}^n` halfspace covering lemma: if `H` is a good halfspace
(`(1/2)^n ∈ H`) and `H ∩ {0, 1}^n ⊆ H₁ ∪ H₂`, then there exists a partial assignment `ρ` fixing
at most two coordinates such that either `H₁ ↾ ρ` or `H₂ ↾ ρ` is good. -/
theorem crux_bool {n : ℕ} (H H₁ H₂ : RealHalfspace n) (hgood : H.IsGood)
    (hcover : ∀ σ : Fin n → Bool, H.mem (boolVec σ) →
      H₁.mem (boolVec σ) ∨ H₂.mem (boolVec σ)) :
    ∃ ρ : PartialAssign n,
      (fixSet ρ).card ≤ 2 ∧
      (H₁.mem (RealHalfspace.midpointVec ρ) ∨ H₂.mem (RealHalfspace.midpointVec ρ)) := by
  classical
  have hH0 : (halfspaceToPM1 H).mem 0 := by
    rw [mem_halfspaceToPM1_iff]
    simpa [RealHalfspace.IsGood] using hgood
  have hcov' : ∀ σ : Fin n → Bool, (halfspaceToPM1 H).mem (pm1Vec σ) →
      (halfspaceToPM1 H₁).mem (pm1Vec σ) ∨ (halfspaceToPM1 H₂).mem (pm1Vec σ) := by
    intro σ hσ
    have hvec : (fun i => (1 + pm1Vec σ i) / 2) = boolVec σ := by
      funext i
      cases h : σ i <;> simp [pm1Vec, boolVec, h]
    rw [mem_halfspaceToPM1_iff, hvec] at hσ
    rw [mem_halfspaceToPM1_iff, mem_halfspaceToPM1_iff, hvec]
    exact hcover σ hσ
  obtain ⟨y, hyval, hycard, hymem⟩ :=
    crux_pm1 (halfspaceToPM1 H) (halfspaceToPM1 H₁) (halfspaceToPM1 H₂) hH0 hcov'
  let ρ : PartialAssign n := fun i =>
    if y i = 1 then some true else if y i = -1 then some false else none
  have hmid : RealHalfspace.midpointVec ρ = fun i => (1 + y i) / 2 := by
    funext i
    rcases hyval i with hm1 | h0 | h1
    · simp only [RealHalfspace.midpointVec, ρ, hm1]
      norm_num
    · simp only [RealHalfspace.midpointVec, ρ, h0]
      norm_num
    · simp only [RealHalfspace.midpointVec, ρ, h1]
      norm_num
  have hfix : fixSet ρ = Finset.univ.filter fun i : Fin n => y i ≠ 0 := by
    ext i
    simp only [mem_fixSet, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
    rcases hyval i with hm1 | h0 | h1
    · rw [hm1]; norm_num
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  refine ⟨ρ, hfix ▸ hycard, ?_⟩
  rw [hmid]
  rwa [mem_halfspaceToPM1_iff, mem_halfspaceToPM1_iff] at hymem

/-- Restricted halfspace covering lemma: if `H ↾ ρ₀` is good and `H ∩ {0, 1}^n ⊆ H₁ ∪ H₂` on
extensions of `ρ₀`, then there is a partial assignment `τ` disjoint from `fixSet ρ₀` fixing at
most two coordinates such that either `H₁ ↾ (ρ₀ ∪ τ)` or `H₂ ↾ (ρ₀ ∪ τ)` is good. -/
theorem crux_bool_restrict {n : ℕ} (H H₁ H₂ : RealHalfspace n) (ρ₀ : PartialAssign n)
    (hgood : H.mem (RealHalfspace.midpointVec ρ₀))
    (hcover : ∀ σ : Fin n → Bool,
      (∀ i b, ρ₀ i = some b → σ i = b) →
      H.mem (boolVec σ) → H₁.mem (boolVec σ) ∨ H₂.mem (boolVec σ)) :
    ∃ τ : PartialAssign n,
      Disjoint (fixSet τ) (fixSet ρ₀) ∧
      (fixSet τ).card ≤ 2 ∧
      (H₁.mem (RealHalfspace.midpointVec (extendPartial ρ₀ τ)) ∨
        H₂.mem (RealHalfspace.midpointVec (extendPartial ρ₀ τ))) := by
  classical
  set m : ℕ := (freeSet ρ₀).card
  let e : freeSet ρ₀ ≃ Fin m := (freeSet ρ₀).equivFin
  let restrictH (K : RealHalfspace n) : RealHalfspace m :=
    ⟨fun j => K.w (e.symm j).val,
      K.b - ∑ i ∈ fixSet ρ₀, K.w i * RealHalfspace.midpointVec ρ₀ i⟩
  have hpart : ∀ (K : RealHalfspace n) (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ i ∈ fixSet ρ₀, x i = RealHalfspace.midpointVec ρ₀ i) →
      (∀ j : Fin m, x (e.symm j).val = y j) →
      ((restrictH K).mem y ↔ K.mem x) := by
    intro K x y hfix hfree
    have hdisj : Disjoint (fixSet ρ₀) (freeSet ρ₀) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [mem_fixSet] at h1
      rw [mem_freeSet] at h2
      simp [h2] at h1
    have hunion : fixSet ρ₀ ∪ freeSet ρ₀ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, mem_fixSet, mem_freeSet, Finset.mem_univ, iff_true]
      cases ρ₀ i <;> simp
    have hsplit : ∑ i : Fin n, K.w i * x i =
        (∑ i ∈ fixSet ρ₀, K.w i * RealHalfspace.midpointVec ρ₀ i) +
        ∑ j : Fin m, K.w (e.symm j).val * y j := by
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by rw [hfix i hi]
      · rw [← Finset.sum_attach (freeSet ρ₀)]
        refine (Fintype.sum_equiv e (fun i : freeSet ρ₀ => K.w i.val * x i.val)
          (fun j : Fin m => K.w (e.symm j).val * y j) fun i => ?_)
        have := hfree (e i)
        simp only [Equiv.symm_apply_apply] at this
        rw [this, Equiv.symm_apply_apply]
    simp only [restrictH, RealHalfspace.mem, hsplit]
    constructor <;> intro h <;> linarith
  have hgood' : (restrictH H).IsGood := by
    rw [RealHalfspace.IsGood, hpart H (RealHalfspace.midpointVec ρ₀) _ (fun _ _ => rfl)]
    · exact hgood
    · intro j
      have hnone : ρ₀ (e.symm j).val = none := (mem_freeSet.1 (e.symm j).property)
      simp [RealHalfspace.midpointVec, hnone]
  have hcov' : ∀ σ' : Fin m → Bool, (restrictH H).mem (boolVec σ') →
      (restrictH H₁).mem (boolVec σ') ∨ (restrictH H₂).mem (boolVec σ') := by
    intro σ' hσ'
    let σ : Fin n → Bool := fun i =>
      if h : i ∈ freeSet ρ₀ then σ' (e ⟨i, h⟩) else (ρ₀ i).getD false
    have hfixσ : ∀ i ∈ fixSet ρ₀, boolVec σ i = RealHalfspace.midpointVec ρ₀ i := by
      intro i hi
      cases h : ρ₀ i with
      | none => simp [mem_fixSet, h] at hi
      | some b =>
        cases b <;> simp [boolVec, RealHalfspace.midpointVec, σ, h]
    have hfreeσ : ∀ j : Fin m, boolVec σ (e.symm j).val = boolVec σ' j := by
      intro j
      have hmem : (e.symm j).val ∈ freeSet ρ₀ := (e.symm j).property
      have heq : (⟨(e.symm j).val, hmem⟩ : freeSet ρ₀) = e.symm j := Subtype.ext rfl
      simp only [boolVec, σ, hmem, ↓reduceDIte, heq, Equiv.apply_symm_apply]
    have hσext : ∀ i b, ρ₀ i = some b → σ i = b := fun i b hi => by
      simp [σ, hi]
    rw [hpart H (boolVec σ) (boolVec σ') hfixσ hfreeσ] at hσ'
    rw [hpart H₁ (boolVec σ) (boolVec σ') hfixσ hfreeσ,
      hpart H₂ (boolVec σ) (boolVec σ') hfixσ hfreeσ]
    exact hcover σ hσext hσ'
  obtain ⟨τ', hτ'card, hτ'mem⟩ := crux_bool (restrictH H) (restrictH H₁) (restrictH H₂) hgood' hcov'
  let τ : PartialAssign n := fun i =>
    if h : i ∈ freeSet ρ₀ then τ' (e ⟨i, h⟩) else none
  have hdisj : Disjoint (fixSet τ) (fixSet ρ₀) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hne : ρ₀ i ≠ none := by
      rw [mem_fixSet] at h2
      cases h : ρ₀ i <;> simp_all
    rw [mem_fixSet] at h1
    simp [τ, hne] at h1
  have hτcard : (fixSet τ).card ≤ 2 := by
    have hcard_eq : (fixSet τ').card = (fixSet τ).card := by
      refine Finset.card_nbij (fun j : Fin m => (e.symm j).val) ?_ ?_ ?_
      · intro j hj
        have hmem : (e.symm j).val ∈ freeSet ρ₀ := (e.symm j).property
        rw [Finset.mem_coe, mem_fixSet] at hj ⊢
        simp only [τ, hmem, ↓reduceDIte]
        have heq : (⟨(e.symm j).val, hmem⟩ : freeSet ρ₀) = e.symm j := Subtype.ext rfl
        rw [heq, Equiv.apply_symm_apply]
        exact hj
      · intro a _ b _ hab
        exact e.symm.injective (Subtype.ext hab)
      · intro i hi
        rw [Finset.mem_coe, mem_fixSet] at hi
        have hfree : i ∈ freeSet ρ₀ := by
          by_contra hf
          have hne : ρ₀ i ≠ none := mem_freeSet.not.1 hf
          simp [τ, hne] at hi
        have hnone : ρ₀ i = none := mem_freeSet.1 hfree
        refine ⟨e ⟨i, hfree⟩, ?_, by simp⟩
        rw [Finset.mem_coe, mem_fixSet]
        simpa [τ, hnone] using hi
    omega
  refine ⟨τ, hdisj, hτcard, ?_⟩
  have hfixE : ∀ i ∈ fixSet ρ₀,
      RealHalfspace.midpointVec (extendPartial ρ₀ τ) i = RealHalfspace.midpointVec ρ₀ i := by
    intro i hi
    cases h : ρ₀ i with
    | none => simp [mem_fixSet, h] at hi
    | some b => simp [RealHalfspace.midpointVec, extendPartial, h]
  have hfreeE : ∀ j : Fin m,
      RealHalfspace.midpointVec (extendPartial ρ₀ τ) (e.symm j).val =
        RealHalfspace.midpointVec τ' j := by
    intro j
    have hmem : (e.symm j).val ∈ freeSet ρ₀ := (e.symm j).property
    have hnone : ρ₀ (e.symm j).val = none := mem_freeSet.1 hmem
    have heq : (⟨(e.symm j).val, hmem⟩ : freeSet ρ₀) = e.symm j := Subtype.ext rfl
    simp [RealHalfspace.midpointVec, extendPartial, hnone, τ, heq]
  rw [← hpart H₁ _ _ hfixE hfreeE, ← hpart H₂ _ _ hfixE hfreeE]
  exact hτ'mem


end Cslib.Geometry.HypercubeTwoFace
