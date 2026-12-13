/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.Basic
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.MiddleState
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified-block variational projector bound for depth-2 `QAC⁰` `Fanout_n`

This internal module proves Step 5 (Case 2) of the depth-2 `QAC⁰` lower bound for clean `Fanout_n`
when `n ≥ 3`: once every target wire lies in both `ctrlBlock1 C` and `ctrlBlock2 C`
(`TargetsInCtrlBlocks C`), averaging the target-register projection overlap `case2ProbT` over
`y : Fin n → Bool` yields incompatible upper and lower bounds:

1. **Left-side variational upper bound** (`case2_left_avg`): an elementary `2 × 2` projector
   inequality (`variational_two_by_two_bound`, requiring no matrix square root) bounds each input
   by `2 · √(δ(y)(1 - δ(y)))`; Cauchy–Schwarz and `∑_y δ(y) ≤ 1` give the average upper bound
   `2 · √(2⁻ⁿ · (1 - 2⁻ⁿ))`.
2. **Right-side averaging lower bound** (`case2_right_avg`): choosing `bStar : Bool` with
   non-target `L₂`-weight `sR(bStar) ≤ 1/2` gives the average lower bound
   `1 - 2 · 2⁻ⁿ - 2 · 4⁻ⁿ`.
3. **Contradiction for `n ≥ 3`** (`fanout_case2_contradiction`): for `x = 2⁻ⁿ ≤ 1/8`,
   `(1 - 2x - 2x²)² > 4x(1 - x)`.

## Main results

* `Cslib.Quantum.QAC0Depth2Parity.fanout_case2_contradiction`: no depth-2 `QAC⁰` circuit with
  `n ≥ 3` can cleanly compute `Fanout_n` while placing all target wires in `ctrlBlock1 C` and
  `ctrlBlock2 C`.

## Implementation notes

All projection observables (`case2ProbT`, `case2Qproj`, `case2PS1`), weight abbreviations
(`targetTrueWeight`, `nonTargetTrueWeight`), and local quadratic/Cauchy–Schwarz lemmas are
`private` to this module; only `fanout_case2_contradiction` is exported for the top-level
`QAC0Depth2Parity` driver.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
-/

public section

namespace Cslib.Quantum.QAC0Depth2Parity

open Matrix Finset Cslib.Quantum

/-! ### 1. Local quadratic, Cauchy–Schwarz, and `2 × 2` variational helpers -/

section VariationalHelpers

private lemma cNormSq_linComb {ι : Type*} [Fintype ι] (a b : ℝ) (v w : ι → ℂ) :
    cNormSq (fun i => (a : ℂ) * v i + (b : ℂ) * w i) =
      a ^ 2 * cNormSq v + b ^ 2 * cNormSq w + 2 * a * b * (cInner v w).re := by
  have hC : (cNormSq (fun i => (a : ℂ) * v i + (b : ℂ) * w i) : ℂ) =
      ((a ^ 2 * cNormSq v + b ^ 2 * cNormSq w : ℝ) : ℂ) +
      (a : ℂ) * (b : ℂ) * (cInner v w + star (cInner v w)) := by
    rw [← cInner_self, cInner_linComb, cInner_self, cInner_self, ← star_cInner v w]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  have hr := congrArg Complex.re hC
  have hre : (cInner v w + star (cInner v w)).re = 2 * (cInner v w).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hmul : ((a : ℂ) * (b : ℂ) * (cInner v w + star (cInner v w))).re =
      a * b * (2 * (cInner v w).re) := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, hre]
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re, hmul] at hr
  linarith

private lemma cInner_norm_sq_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖cInner v w‖ ^ 2 ≤ cNormSq v * cNormSq w := by
  have htri : ‖cInner v w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))

private lemma sq_le_mul_of_quad_nonneg {a b r : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a + b + 2 * t * r) : r ^ 2 ≤ a * b := by
  by_cases haz : a = 0
  · have hr : r = 0 := by
      by_contra hrne
      have h1 := h (-(b + 1) / (2 * r))
      have hm : 2 * (-(b + 1) / (2 * r)) * r = -(b + 1) := by field_simp
      rw [haz] at h1
      linarith
    rw [haz, hr]
    norm_num
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hmin := h (-r / a)
    have halg : (-r / a) ^ 2 * a + b + 2 * (-r / a) * r = (a * b - r ^ 2) / a := by
      field_simp
      ring
    rw [halg] at hmin
    have hnum := mul_nonneg hmin (le_of_lt hap)
    rw [div_mul_cancel₀ _ haz] at hnum
    linarith

private lemma sum_mul_sq_univ_bool {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ y : Fin n → Bool, f y) ^ 2 ≤ (2 ^ n : ℝ) * ∑ y : Fin n → Bool, f y ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n → Bool)) (fun _ => (1 : ℝ)) f

private lemma inv_four_pow_eq_sq (n : ℕ) : (4 ^ n : ℝ)⁻¹ = ((2 ^ n : ℝ)⁻¹) ^ 2 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, mul_pow, mul_inv, sq]

private def splitComplSubsetEquiv {N : ℕ} {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    ({q // q ∉ A} → Bool) ≃ ({q // q ∈ B \ A} → Bool) × ({q // q ∉ B} → Bool) where
  toFun zO :=
    (fun q => zO ⟨q.val, (Finset.mem_sdiff.mp q.property).2⟩,
     fun q => zO ⟨q.val, fun ht => q.property (hAB ht)⟩)
  invFun p q :=
    if h : q.val ∈ B then p.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨h, q.property⟩⟩
    else p.2 ⟨q.val, h⟩
  left_inv zO := funext fun q => by by_cases h : q.val ∈ B <;> simp [h]
  right_inv := fun ⟨_, _⟩ => Prod.ext
    (funext fun q => by
      have hq : q.val ∈ B := (Finset.mem_sdiff.mp q.property).1
      simp [hq])
    (funext fun q => by
      have hq : q.val ∉ B := q.property
      simp [hq])

/-- Elementary `2 × 2` variational projector bound (zero matrix square-root needed). -/
private lemma variational_two_by_two_bound {p q r c s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr1 : r ^ 2 ≤ p * q) (hr2 : r ^ 2 ≤ (1 - p) * (1 - q))
    (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    |s ^ 2 * (q - p) + 2 * c * s * r| ≤ s := by
  have h4r : (q - p) ^ 2 + 4 * r ^ 2 ≤ 1 := by
    by_cases hsum : p + q ≤ 1 <;> nlinarith
  have hsq : (s * (q - p) + 2 * c * r) ^ 2 ≤ 1 := by
    have hcs_ineq : (s * (q - p) + 2 * c * r) ^ 2 ≤
        (s ^ 2 + c ^ 2) * ((q - p) ^ 2 + (2 * r) ^ 2) := by
      nlinarith [sq_nonneg (s * (2 * r) - c * (q - p))]
    nlinarith
  have habs : |s * (q - p) + 2 * c * r| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hfac : s ^ 2 * (q - p) + 2 * c * s * r = s * (s * (q - p) + 2 * c * r) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hs0]
  nlinarith

end VariationalHelpers

/-! ### 2. Left-side variational upper bound on `case2ProbT` -/

section LeftAverage

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev targetVec (bStar : Bool) (y : Fin n → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) : ℂ :=
  ∏ q : {q // q ∈ targetSet n a}, rhsAlpha C y bStar q.val (zT q)

private noncomputable def case2ProbT (bStar : Bool) (y : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ zOff : {q // q ∉ targetSet n a} → Bool,
    ‖∑ zT : {q // q ∈ targetSet n a} → Bool,
      star (targetVec C bStar y zT) *
        (phiIn C y b ((splitSubEquiv (targetSet n a)).symm (zT, zOff)) *
          phiOut C y ((splitSubEquiv (targetSet n a)).symm (zT, zOff)))‖ ^ 2

private lemma targetSet_subset_erase_ctrl
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C) :
    targetSet n a ⊆ ctrlBlock1Rest C := fun _ hq => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact inWire_mem_erase_ctrl (hallS1 i)

private noncomputable def case2OffEquiv
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C) :
    ({q // q ∉ targetSet n a} → Bool) ≃
      (Bool × ({q // q ∈ ctrlBlock1Rest C \ targetSet n a} → Bool)) ×
      ({q // q ∉ ctrlBlock1 C} → Bool) :=
  let S₁ := ctrlBlock1 C
  let hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  { toFun := fun zO =>
      ((zO ⟨ctrlWire n a, ctrlWire_notMem_targetSet n a⟩,
        fun q => zO ⟨q.val, (Finset.mem_sdiff.mp q.property).2⟩),
       fun q => zO ⟨q.val, fun ht => q.property (Finset.mem_of_mem_erase (hT_sub_S1' ht))⟩)
    invFun := fun ⟨⟨bc, zR⟩, zO⟩ q =>
      if h1 : q.val = ctrlWire n a then bc
      else if h2 : q.val ∈ S₁ then zR ⟨q.val, Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨h1, h2⟩, q.property⟩⟩
      else zO ⟨q.val, h2⟩
    left_inv := fun zO => funext fun q => by
      by_cases h1 : q.val = ctrlWire n a
      · simp only [h1, ↓reduceDIte]
        exact congrArg zO (Subtype.ext h1.symm)
      · by_cases h2 : q.val ∈ S₁ <;> simp [h1, h2]
    right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext (by simp)
      (funext fun q => by
        have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp q.property).1).1
        have hS : q.val ∈ S₁ := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp q.property).1
        simp [hne, hS]))
      (funext fun q => by
        have hqnot : q.val ∉ S₁ := q.property
        have hne : q.val ≠ ctrlWire n a :=
          fun h => hqnot (h.symm ▸ mem_blockOf C.l1 (ctrlWire n a))
        simp [hne, hqnot]) }

private noncomputable def case2Qproj
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ)
    (zR : {q // q ∈ ctrlBlock1Rest C \ targetSet n a} → Bool) : ℂ :=
  cInner (targetVec C bStar y)
    (fun zT => v ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR)))

private noncomputable def case2PS1
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool)
    (v : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ) : ℝ :=
  cNormSq (case2Qproj C hallS1 bStar y v)

private lemma case2ProbT_inner_split
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) (bc : Bool)
    (zR : {q // q ∈ ctrlBlock1Rest C \ targetSet n a} → Bool)
    (zO : {q // q ∉ ctrlBlock1 C} → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) :
    star (targetVec C bStar y zT) *
      (phiIn C y b ((splitSubEquiv (targetSet n a)).symm
          (zT, (case2OffEquiv C hallS1).symm ((bc, zR), zO))) *
        phiOut C y ((splitSubEquiv (targetSet n a)).symm
          (zT, (case2OffEquiv C hallS1).symm ((bc, zR), zO)))) =
    phiOut C y (fun q => if h : q ∉ ctrlBlock1 C then zO ⟨q, h⟩ else false) *
      (gate1Entry (C.w2 (ctrlWire n a)) bc false * gate1Entry (C.w1 (ctrlWire n a)) false b *
        (star (targetVec C bStar y zT) *
          lhsV0 C y ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR))) +
       gate1Entry (C.w2 (ctrlWire n a)) bc true * gate1Entry (C.w1 (ctrlWire n a)) true b *
        (star (targetVec C bStar y zT) *
          lhsV1 C y
            ((splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)).symm (zT, zR)))) := by
  classical
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
  let Tset := targetSet n a
  let hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  let eqvS1' := splitSubsetEquiv hT_sub_S1'
  let eqvOff := case2OffEquiv C hallS1
  let zz := (splitSubEquiv Tset).symm (zT, eqvOff.symm ((bc, zR), zO))
  have hOut_eq : phiOut C y zz =
      phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false) :=
    phiOut_congr C y fun q hq => by
      have hq' : q ∉ S₁ := hq
      have hqT : q ∉ Tset := fun ht => hq' (Finset.mem_of_mem_erase (hT_sub_S1' ht))
      have hne : q ≠ ctrlWire n a := fun h => hq' (h ▸ mem_blockOf C.l1 (ctrlWire n a))
      simp [zz, splitSubEquiv, hqT, eqvOff, case2OffEquiv, S₁, hne, hq']
  have hc_eq : zz (ctrlWire n a) = bc := by
    have hctrlT : ctrlWire n a ∉ Tset := ctrlWire_notMem_targetSet n a
    simp [zz, splitSubEquiv, hctrlT, eqvOff, case2OffEquiv]
  have hS1'_eq : (fun q : {q // q ∈ S₁'} => zz q.val) = eqvS1'.symm (zT, zR) :=
    funext fun q => by
      have hne := (Finset.mem_erase.mp q.property).1
      have hS := Finset.mem_of_mem_erase q.property
      by_cases hqT : q.val ∈ Tset <;>
        simp [zz, splitSubEquiv, hqT, eqvOff, case2OffEquiv, Tset, hne, hS,
          eqvS1', splitSubsetEquiv]
  change star (targetVec C bStar y zT) * (phiIn C y b zz * phiOut C y zz) = _
  rw [hOut_eq, phiIn_split_ctrl_eq C y b zz, hc_eq, hS1'_eq]
  ring

private lemma case2ProbT_eq_ctrl_convex
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool) :
    case2ProbT C bStar y b =
      ‖gate1Entry (C.w1 (ctrlWire n a)) false b‖ ^ 2 * case2PS1 C hallS1 bStar y (lhsV0 C y) +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true b‖ ^ 2 * case2PS1 C hallS1 bStar y (lhsV1 C y) := by
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
  let Tset := targetSet n a
  let eqvOff := case2OffEquiv C hallS1
  unfold case2ProbT
  rw [← eqvOff.symm.sum_comp, Fintype.sum_prod_type]
  -- Factor `phiOut` outside the `zT`-sum and project onto `lhsV0` and `lhsV1`.
  have hterm : ∀ (p1 : Bool × ({q // q ∈ S₁' \ Tset} → Bool)) (zO : {q // q ∉ S₁} → Bool),
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          (phiIn C y b ((splitSubEquiv Tset).symm (zT, eqvOff.symm (p1, zO))) *
            phiOut C y ((splitSubEquiv Tset).symm (zT, eqvOff.symm (p1, zO))))‖ ^ 2 =
      ‖phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false)‖ ^ 2 *
      ‖gate1Entry (C.w2 (ctrlWire n a)) p1.1 false *
          (gate1Entry (C.w1 (ctrlWire n a)) false b *
            case2Qproj C hallS1 bStar y (lhsV0 C y) p1.2) +
       gate1Entry (C.w2 (ctrlWire n a)) p1.1 true *
          (gate1Entry (C.w1 (ctrlWire n a)) true b *
            case2Qproj C hallS1 bStar y (lhsV1 C y) p1.2)‖ ^ 2 := by
    rintro ⟨bc, zR⟩ zO
    rw [Finset.sum_congr rfl fun zT _ =>
      case2ProbT_inner_split C hallS1 bStar y b bc zR zO zT]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, norm_mul, mul_pow]
    refine congrArg (_ * ·) (congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_)
    dsimp only [case2Qproj, cInner]
    ring
  refine (Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun zO _ => hterm p1 zO).trans ?_
  -- Sum out `zO` (via `phiOut_norm_sq = 1`) and `bc` (via Parseval on `W₂(ctrl)`).
  rw [Finset.sum_comm]
  have hOut1 : ∑ zO : {q // q ∉ S₁} → Bool,
      ‖phiOut C y (fun q => if h : q ∉ S₁ then zO ⟨q, h⟩ else false)‖ ^ 2 = 1 :=
    phiOut_norm_sq C y
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hOut1, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
  have hparseval : ∀ zR : {q // q ∈ S₁' \ Tset} → Bool,
      ∑ bc : Bool,
        ‖gate1Entry (C.w2 (ctrlWire n a)) bc false *
            (gate1Entry (C.w1 (ctrlWire n a)) false b *
              case2Qproj C hallS1 bStar y (lhsV0 C y) zR) +
         gate1Entry (C.w2 (ctrlWire n a)) bc true *
            (gate1Entry (C.w1 (ctrlWire n a)) true b *
              case2Qproj C hallS1 bStar y (lhsV1 C y) zR)‖ ^ 2 =
      ‖gate1Entry (C.w1 (ctrlWire n a)) false b *
          case2Qproj C hallS1 bStar y (lhsV0 C y) zR‖ ^ 2 +
      ‖gate1Entry (C.w1 (ctrlWire n a)) true b *
          case2Qproj C hallS1 bStar y (lhsV1 C y) zR‖ ^ 2 := fun _ =>
    parseval_gate1_single (C.w2 (ctrlWire n a)) _ _
  simp_rw [hparseval, Finset.sum_add_distrib, norm_mul, mul_pow, ← Finset.mul_sum]
  rfl

private lemma case2_diff_le_abs_PS1
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar) ≤
      |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| := by
  rw [case2ProbT_eq_ctrl_convex C hallS1 bStar y bStar,
    case2ProbT_eq_ctrl_convex C hallS1 bStar y (!bStar)]
  have h1 := gate1_unit_vec (C.w1 (ctrlWire n a)) bStar
  have h2 := gate1_unit_vec (C.w1 (ctrlWire n a)) (!bStar)
  have hrew :
      (‖gate1Entry (C.w1 (ctrlWire n a)) false bStar‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV0 C y) +
        ‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV1 C y)) -
      (‖gate1Entry (C.w1 (ctrlWire n a)) false (!bStar)‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV0 C y) +
        ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2 *
          case2PS1 C hallS1 bStar y (lhsV1 C y)) =
      (‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
        ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2) *
      (case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)) := by
    linear_combination case2PS1 C hallS1 bStar y (lhsV0 C y) * h1 -
      case2PS1 C hallS1 bStar y (lhsV0 C y) * h2
  rw [hrew]
  have hcoeff : |‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
      ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;>
      linarith only [h1, h2, sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) false bStar‖,
        sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖,
        sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) false (!bStar)‖,
        sq_nonneg ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖]
  calc _ ≤ |(‖gate1Entry (C.w1 (ctrlWire n a)) true bStar‖ ^ 2 -
          ‖gate1Entry (C.w1 (ctrlWire n a)) true (!bStar)‖ ^ 2) *
        (case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y))| :=
        le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ 1 * |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    _ = _ := one_mul _

private lemma case2PS1_le_cNormSq
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (v : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ) :
    case2PS1 C hallS1 bStar y v ≤ cNormSq v := by
  let eqvS1' := splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)
  have hη_norm : cNormSq (targetVec C bStar y) = 1 :=
    prod_norm_sq_unit (targetSet n a) (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q
  dsimp only [case2PS1, case2Qproj, cNormSq]
  rw [← eqvS1'.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun zR _ => ?_
  have hcs := cInner_norm_sq_le (targetVec C bStar y) (fun zT => v (eqvS1'.symm (zT, zR)))
  rw [hη_norm, one_mul] at hcs
  exact hcs

private lemma case2PS1_linComb
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) (e0 e1 : ({q // q ∈ ctrlBlock1Rest C} → Bool) → ℂ)
    (a0 a1 : ℝ) :
    case2PS1 C hallS1 bStar y (fun u => (a0 : ℂ) * e0 u + (a1 : ℂ) * e1 u) =
      a0 ^ 2 * case2PS1 C hallS1 bStar y e0 + a1 ^ 2 * case2PS1 C hallS1 bStar y e1 +
        2 * a0 * a1 *
          (cInner (case2Qproj C hallS1 bStar y e0) (case2Qproj C hallS1 bStar y e1)).re := by
  have hQp : case2Qproj C hallS1 bStar y (fun u => (a0 : ℂ) * e0 u + (a1 : ℂ) * e1 u) =
      fun zR => (a0 : ℂ) * case2Qproj C hallS1 bStar y e0 zR +
        (a1 : ℂ) * case2Qproj C hallS1 bStar y e1 zR := funext fun zR => by
    dsimp only [case2Qproj, cInner]
    let eqvS1' := splitSubsetEquiv (targetSet_subset_erase_ctrl C hallS1)
    have h1 : ∀ zT,
        star (targetVec C bStar y zT) *
          ((a0 : ℂ) * e0 (eqvS1'.symm (zT, zR)) + (a1 : ℂ) * e1 (eqvS1'.symm (zT, zR))) =
        (a0 : ℂ) * (star (targetVec C bStar y zT) * e0 (eqvS1'.symm (zT, zR))) +
        (a1 : ℂ) * (star (targetVec C bStar y zT) * e1 (eqvS1'.symm (zT, zR))) :=
      fun _ => by ring
    simp_rw [eqvS1'] at h1
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [case2PS1]
  rw [hQp, cNormSq_linComb]

private lemma case2_PS1_diff_le_s
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) {c s : ℝ}
    (hs0 : 0 ≤ s) (hs_ne : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc_def : c = 1 - 2 * lhsDelta C y)
    (hdiff_norm : cNormSq (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) = s ^ 2) :
    |case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y)| ≤ s := by
  let S₁' := ctrlBlock1Rest C
  -- Gram–Schmidt orthonormalize `{lhsV0 C y, lhsV1 C y}` into `{e0, e1}` with `v₁ = c e₀ + s e₁`.
  let e0 : ({q // q ∈ S₁'} → Bool) → ℂ := lhsV0 C y
  let e1 : ({q // q ∈ S₁'} → Bool) → ℂ :=
    fun u => ((s⁻¹ : ℝ) : ℂ) * (lhsV1 C y u - (c : ℂ) * e0 u)
  have hv1_decomp : lhsV1 C y = fun u => (c : ℂ) * e0 u + (s : ℂ) * e1 u := funext fun u => by
    dsimp only [e1]
    have hss : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs_ne, Complex.ofReal_one]
    rw [← mul_assoc, hss, one_mul]
    ring
  have he0_norm : cNormSq e0 = 1 := lhsV0_norm_sq C y
  have he1_norm : cNormSq e1 = 1 := by
    have hsc : cNormSq e1 = (s⁻¹) ^ 2 * cNormSq (fun u => lhsV1 C y u - (c : ℂ) * e0 u) := by
      dsimp only [cNormSq, e1]
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← Finset.mul_sum]
    rw [hsc, hdiff_norm, ← mul_pow, inv_mul_cancel₀ hs_ne, one_pow]
  have he0_e1_orth : cInner e0 e1 = 0 := by
    trans ((s⁻¹ : ℝ) : ℂ) * (cInner e0 (lhsV1 C y) - (c : ℂ) * cInner e0 e0)
    · sum_ring [cInner, e1]
    · dsimp only [e0]
      rw [hc_def, lhsV0_inner_self C y]
      dsimp only [cInner]
      rw [lhsV0_inner_lhsV1 C y]
      ring
  -- Check positivity of the projected and complementary `2 × 2` Gram matrices, then apply bound.
  let p : ℝ := case2PS1 C hallS1 bStar y e0
  let q : ℝ := case2PS1 C hallS1 bStar y e1
  let r : ℝ := (cInner (case2Qproj C hallS1 bStar y e0) (case2Qproj C hallS1 bStar y e1)).re
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 : p ≤ 1 := (case2PS1_le_cNormSq C hallS1 bStar y e0).trans he0_norm.le
  have hq1 : q ≤ 1 := (case2PS1_le_cNormSq C hallS1 bStar y e1).trans he1_norm.le
  have hr1 : r ^ 2 ≤ p * q :=
    sq_le_mul_of_quad_nonneg hp0 fun t => by
      have hnn : 0 ≤ case2PS1 C hallS1 bStar y (fun u => (t : ℂ) * e0 u + ((1 : ℝ) : ℂ) * e1 u) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [case2PS1_linComb] at hnn
      linarith
  have hr2 : r ^ 2 ≤ (1 - p) * (1 - q) := by
    have h := sq_le_mul_of_quad_nonneg (a := 1 - p) (b := 1 - q) (r := -r) (by linarith) fun t => by
      have hb := case2PS1_le_cNormSq C hallS1 bStar y
        (fun u => (t : ℂ) * e0 u + ((1 : ℝ) : ℂ) * e1 u)
      rw [case2PS1_linComb, cNormSq_linComb, he0_norm, he1_norm, he0_e1_orth] at hb
      simp only [Complex.zero_re] at hb
      linarith
    simpa using h
  have hdiff_eq : case2PS1 C hallS1 bStar y (lhsV1 C y) - case2PS1 C hallS1 bStar y (lhsV0 C y) =
      s ^ 2 * (q - p) + 2 * c * s * r := by
    rw [hv1_decomp, case2PS1_linComb]
    change c ^ 2 * p + s ^ 2 * q + 2 * c * s * r - p = _
    linear_combination p * hcs
  rw [hdiff_eq]
  exact variational_two_by_two_bound hp0 hp1 hq0 hq1 hr1 hr2 hs0 hcs

private lemma case2_left_pt
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar) ≤
      2 * Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) := by
  have hdiff_le := case2_diff_le_abs_PS1 C hallS1 bStar y
  let δ : ℝ := lhsDelta C y
  have hδ := lhsDelta_mem_Icc C y
  let c : ℝ := 1 - 2 * δ
  let s : ℝ := 2 * Real.sqrt (δ * (1 - δ))
  have hs0 : 0 ≤ s := by positivity
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq : s ^ 2 = 4 * (δ * (1 - δ)) := by
      dsimp only [s]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hδ.1 (by linarith [hδ.2]))]
      ring
    dsimp only [c]
    linarith
  have hdiff_norm : cNormSq (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) = s ^ 2 := by
    have heq : (fun u => lhsV1 C y u - (c : ℂ) * lhsV0 C y u) =
        (fun u => ((1 : ℝ) : ℂ) * lhsV1 C y u + ((-c : ℝ) : ℂ) * lhsV0 C y u) := by
      funext u
      push_cast
      ring
    rw [heq, cNormSq_linComb]
    have h10 : (cInner (lhsV1 C y) (lhsV0 C y)).re = c := by
      rw [lhsV1_inner_lhsV0, Complex.ofReal_re]
    have h0 : cNormSq (lhsV0 C y) = 1 := lhsV0_norm_sq C y
    have h1 : cNormSq (lhsV1 C y) = 1 := lhsV1_norm_sq C y
    rw [h0, h1, h10]
    linarith
  -- Handle the degenerate collinear case `s = 0` separately from the Gram–Schmidt case `s ≠ 0`.
  by_cases hs_zero : s = 0
  · rw [hs_zero, zero_pow two_ne_zero] at hdiff_norm
    have hv_eq : ∀ u, lhsV1 C y u = (c : ℂ) * lhsV0 C y u := fun u => by
      have hle := Finset.single_le_sum (f := fun u => ‖lhsV1 C y u - (c : ℂ) * lhsV0 C y u‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
      rw [cNormSq] at hdiff_norm
      rw [hdiff_norm] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
    have hc_sq : c ^ 2 = 1 := by
      rw [hs_zero] at hcs
      linarith
    have hPeq : case2PS1 C hallS1 bStar y (lhsV1 C y) = case2PS1 C hallS1 bStar y (lhsV0 C y) :=
      Finset.sum_congr rfl fun zR _ => by
        have hQp : case2Qproj C hallS1 bStar y (lhsV1 C y) zR =
            (c : ℂ) * case2Qproj C hallS1 bStar y (lhsV0 C y) zR := by
          dsimp only [case2Qproj, cInner]
          simp_rw [hv_eq]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hQp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc_sq, one_mul]
    rw [hPeq, sub_self, abs_zero] at hdiff_le
    linarith
  · exact hdiff_le.trans (case2_PS1_diff_le_s C hallS1 bStar y hs0 hs_zero hcs rfl hdiff_norm)

private lemma sum_lhsDelta_le_one
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (hS1_mem : ctrlBlock1 C ∈ C.l1.blocks) :
    ∑ y : Fin n → Bool, lhsDelta C y ≤ 1 := by
  classical
  let S₁' := ctrlBlock1Rest C
  let Tset := targetSet n a
  have hT_sub_S1' := targetSet_subset_erase_ctrl C hallS1
  have hterm : ∀ y : Fin n → Bool,
      lhsDelta C y =
        (∏ i : Fin n, ‖gate1Entry (C.w1 (inWire (a := a) i)) true (y i)‖ ^ 2) *
        (∏ q ∈ S₁' \ Tset, ‖gate1Entry (C.w1 q) true false‖ ^ 2) := fun y => by
    unfold lhsDelta
    rw [ite_eq_left hS1_mem]
    change ∏ q ∈ S₁', ‖gate1Entry (C.w1 q) true (parityInput n a y false q)‖ ^ 2 = _
    rw [← Finset.prod_sdiff hT_sub_S1', mul_comm]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun q hq => ?_)
    · dsimp only [Tset, targetSet]
      rw [Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
      exact Finset.prod_congr rfl fun i _ => by rw [parityInput_inWire]
    · have hnotlt : ¬ q.val < n := fun h => (Finset.mem_sdiff.mp hq).2 (mem_targetSet_iff.mpr h)
      have hval : q.val ≠ n := fun h =>
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1 (Fin.ext h)
      simp [parityInput, hnotlt, hval]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum1 : ∑ y : Fin n → Bool,
      ∏ i : Fin n, ‖gate1Entry (C.w1 (inWire (a := a) i)) true (y i)‖ ^ 2 = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      ‖gate1Entry (C.w1 (inWire (a := a) i)) true b‖ ^ 2)]
    exact Finset.prod_eq_one fun i _ => by
      rw [Fintype.sum_bool, add_comm]
      exact gate1_true_sq_sum _
  rw [hsum1, one_mul]
  exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _

private lemma sum_lhsDelta_quad_le (hn : 3 ≤ n)
    (hsum_delta_le : ∑ y : Fin n → Bool, lhsDelta C y ≤ 1) :
    ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) ≤ 1 - (2 ^ n : ℝ)⁻¹ := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let S := ∑ y : Fin n → Bool, lhsDelta C y
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => (lhsDelta_mem_Icc C y).1
  have hS_step : ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) ≤
      S - S ^ 2 * (2 ^ n : ℝ)⁻¹ := by
    have hrew : ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) =
        S - ∑ y : Fin n → Bool, lhsDelta C y ^ 2 := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 := mul_le_mul_of_nonneg_right (sum_mul_sq_univ_bool (lhsDelta C))
      (inv_nonneg.mpr h2n_pos.le)
    have hcancel : (2 ^ n : ℝ) * (∑ y : Fin n → Bool, lhsDelta C y ^ 2) * (2 ^ n : ℝ)⁻¹ =
        ∑ y : Fin n → Bool, lhsDelta C y ^ 2 := by field_simp
    linarith
  have h2n_ge2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
    have h2 : (2 : ℕ) ≤ 2 ^ n :=
      le_trans (show 2 ≤ 2 ^ 1 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h2
  have hinv : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ h2n_pos (by norm_num)]
    linarith
  have hfac : (1 - (2 ^ n : ℝ)⁻¹) - (S - S ^ 2 * (2 ^ n : ℝ)⁻¹) =
      (1 - S) * (1 - (1 + S) * (2 ^ n : ℝ)⁻¹) := by ring
  have hquad_S : S - S ^ 2 * (2 ^ n : ℝ)⁻¹ ≤ 1 - (2 ^ n : ℝ)⁻¹ := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - S by linarith)
      (show 0 ≤ 1 - (1 + S) * (2 ^ n : ℝ)⁻¹ by nlinarith)]
  exact hS_step.trans hquad_S

private lemma case2_left_avg (hn : 3 ≤ n)
    (hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C)
    (hS1_mem : ctrlBlock1 C ∈ C.l1.blocks) (bStar : Bool) :
    ((2 ^ n : ℝ)⁻¹) * ∑ y : Fin n → Bool,
      (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) ≤
      2 * Real.sqrt ((2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹)) := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by
    have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    exact_mod_cast h1
  have h1 : ∑ y : Fin n → Bool, (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) ≤
      2 * ∑ y : Fin n → Bool, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => case2_left_pt C hallS1 bStar y
  -- Apply Cauchy–Schwarz over `y : Fin n → Bool` and the quadratic bound on `∑ δ(y)(1 - δ(y))`.
  have hcs1 : (∑ y : Fin n → Bool, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))) ^ 2 ≤
      (2 ^ n : ℝ) * ∑ y : Fin n → Bool, lhsDelta C y * (1 - lhsDelta C y) := by
    have h := sum_mul_sq_univ_bool fun y => Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))
    have hsq : ∀ y, Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) ^ 2 =
        lhsDelta C y * (1 - lhsDelta C y) := fun y =>
      Real.sq_sqrt (mul_nonneg (lhsDelta_mem_Icc C y).1 (by linarith [(lhsDelta_mem_Icc C y).2]))
    simpa [hsq] using h
  have hquad := sum_lhsDelta_quad_le C hn (sum_lhsDelta_le_one C hallS1 hS1_mem)
  have hsq_bound : ((2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → Bool,
      Real.sqrt (lhsDelta C y * (1 - lhsDelta C y))) ^ 2 ≤ (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) := by
    rw [mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hcs1 (sq_nonneg ((2 ^ n : ℝ)⁻¹))
    have hsimp : (2 ^ n : ℝ)⁻¹ ^ 2 * ((2 ^ n : ℝ) * ∑ y, lhsDelta C y * (1 - lhsDelta C y)) =
        (2 ^ n : ℝ)⁻¹ * ∑ y, lhsDelta C y * (1 - lhsDelta C y) := by field_simp
    rw [hsimp] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr h2n_pos.le))
  have hsqrt_le : (2 ^ n : ℝ)⁻¹ * ∑ y : Fin n → Bool,
      Real.sqrt (lhsDelta C y * (1 - lhsDelta C y)) ≤
      Real.sqrt ((2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹)) :=
    le_of_sq_le_sq (by
      have h1sub : 0 ≤ 1 - (2 ^ n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h2n_ge1)
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr h2n_pos.le) h1sub)]
      exact hsq_bound)
      (Real.sqrt_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2n_pos.le)
  linarith

end LeftAverage

/-! ### 3. Right-side averaging lower bound and Case 2 contradiction -/

section RightAverage

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev ctrlBlock2NonTarget : Finset (Fin (n + 1 + a)) :=
  ctrlBlock2 C \ targetSet n a

private noncomputable def targetTrueWeight (y : Fin n → Bool) (b : Bool) : ℝ :=
  ∏ q ∈ targetSet n a, ‖rhsAlpha C y b q true‖ ^ 2

private noncomputable def nonTargetTrueWeight (b : Bool) : ℝ :=
  ∏ q ∈ ctrlBlock2NonTarget C, ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2

private noncomputable def case2ZExtRef (zExt : {q // q ∉ ctrlBlock2 C} → Bool) :
    Fin (n + 1 + a) → Bool :=
  fun q => if h : q ∉ ctrlBlock2 C then zExt ⟨q, h⟩ else false

private noncomputable def case2SExt (zExt : {q // q ∉ ctrlBlock2 C} → Bool) : ℂ :=
  ∏ B ∈ C.l2.blocks.filter (· ≠ ctrlBlock2 C), czSign B (case2ZExtRef C zExt)

private lemma targetSet_subset_Dc
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C) :
    targetSet n a ⊆ ctrlBlock2 C := fun _ hq => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact hallDc i

private lemma case2_probT_rhs_inner (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks)
    (bStar : Bool) (y : Fin n → Bool) (b : Bool)
    (zR : {q // q ∈ ctrlBlock2NonTarget C} → Bool)
    (zExt : {q // q ∉ ctrlBlock2 C} → Bool)
    (zT : {q // q ∈ targetSet n a} → Bool) :
    star (targetVec C bStar y zT) *
      (phiIn C y b ((splitSubEquiv (targetSet n a)).symm
          (zT, (splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)).symm (zR, zExt))) *
        phiOut C y ((splitSubEquiv (targetSet n a)).symm
          (zT, (splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)).symm (zR, zExt)))) =
    (case2SExt C zExt * ∏ q : {q // q ∉ ctrlBlock2 C}, rhsAlpha C y b q.val (zExt q)) *
    (star (targetVec C bStar y zT) *
      ((if (∀ q : {q // q ∈ targetSet n a}, zT q = true) ∧
          (∀ q : {q // q ∈ ctrlBlock2NonTarget C}, zR q = true)
        then (-1 : ℂ) else 1) *
        targetVec C b y zT *
        (∏ q : {q // q ∈ ctrlBlock2NonTarget C}, rhsAlpha C y b q.val (zR q)))) := by
  classical
  let Dc := ctrlBlock2 C
  let Tset := targetSet n a
  let R := ctrlBlock2NonTarget C
  have hT_sub_Dc := targetSet_subset_Dc C hallDc
  let eqvDc := splitComplSubsetEquiv hT_sub_Dc
  let zRef := case2ZExtRef C zExt
  let zz := (splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))
  rw [phiIn_mul_phiOut_eq_rhs C hC y b zz]
  -- Split `L₂`-block phases into the control block `Dc` (`zT, zR`) and exterior blocks.
  have hzz_eq : zz = mergeSub Dc zz zRef := funext fun q => by
    by_cases hqD : q ∈ Dc
    · simp [mergeSub, hqD]
    · have hqT : q ∉ Tset := fun ht => hqD (hT_sub_Dc ht)
      simp [mergeSub, hqD, zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, zRef,
        case2ZExtRef]
  have hbl : (∏ B ∈ C.l2.blocks, czSign B zz) =
      (if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
        then (-1 : ℂ) else 1) * case2SExt C zExt := by
    conv_lhs => rw [hzz_eq]
    rw [l2_blocks_split C.l2 (ctrlWire n a) zz zRef, ite_eq_left hDc_mem]
    refine congrArg (· * case2SExt C zExt)
      (if_congr ⟨fun hall => ⟨fun q => ?_, fun q => ?_⟩, ?_⟩ rfl rfl)
    · simpa [zz, splitSubEquiv, q.property] using hall q.val (hT_sub_Dc q.property)
    · have hqT := (Finset.mem_sdiff.mp q.property).2
      have hqD := (Finset.mem_sdiff.mp q.property).1
      simpa [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, hqD] using
        hall q.val hqD
    · rintro ⟨h1, h2⟩ q hqD
      have hqD' : q ∈ Dc := hqD
      by_cases hqT : q ∈ Tset
      · simpa [zz, splitSubEquiv, hqT] using h1 ⟨q, hqT⟩
      · simpa [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, hqD'] using
          h2 ⟨q, Finset.mem_sdiff.mpr ⟨hqD', hqT⟩⟩
  -- Split the `rhsAlpha` product across `Tset`, `R = Dc \ Tset`, and `Dcᶜ`.
  have hpr : (∏ q : Fin (n + 1 + a), rhsAlpha C y b q (zz q)) =
      targetVec C b y zT *
        (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)) *
        (∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)) := by
    rw [prod_split_sub Dc (fun q => rhsAlpha C y b q (zz q))]
    have hDc_part : (∏ q : {q // q ∈ Dc}, rhsAlpha C y b q.val (zz q.val)) =
        targetVec C b y zT * (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)) := by
      rw [Finset.prod_coe_sort Dc (fun q => rhsAlpha C y b q (zz q)),
        ← Finset.prod_sdiff hT_sub_Dc, mul_comm,
        ← Finset.prod_coe_sort Tset, ← Finset.prod_coe_sort R]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun q _ => by simp [zz, splitSubEquiv, q.property])
        (Finset.prod_congr rfl fun q _ => by
          have hqT := (Finset.mem_sdiff.mp q.property).2
          have hqD := (Finset.mem_sdiff.mp q.property).1
          simp [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Tset, hqD])
    rw [hDc_part]
    exact congrArg _ (Finset.prod_congr rfl fun q _ => by
      have hqT : q.val ∉ Tset := fun ht => q.property (hT_sub_Dc ht)
      simp [zz, splitSubEquiv, hqT, eqvDc, splitComplSubsetEquiv, Dc, Tset, q.property])
  rw [hbl, hpr]
  ring

private lemma case2_probT_rhs (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) (bStar : Bool) (y : Fin n → Bool) (b : Bool) :
    case2ProbT C bStar y b =
      ∑ zR : {q // q ∈ ctrlBlock2NonTarget C} → Bool,
        ‖∑ zT : {q // q ∈ targetSet n a} → Bool,
          star (targetVec C bStar y zT) *
            ((if (∀ q : {q // q ∈ targetSet n a}, zT q = true) ∧
                (∀ q : {q // q ∈ ctrlBlock2NonTarget C}, zR q = true)
              then (-1 : ℂ) else 1) *
              targetVec C b y zT *
              (∏ q : {q // q ∈ ctrlBlock2NonTarget C}, rhsAlpha C y b q.val (zR q)))‖ ^ 2 := by
  let Dc := ctrlBlock2 C
  let Tset := targetSet n a
  let R := ctrlBlock2NonTarget C
  let eqvDc := splitComplSubsetEquiv (targetSet_subset_Dc C hallDc)
  unfold case2ProbT
  rw [← eqvDc.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (zR : {q // q ∈ R} → Bool) (zExt : {q // q ∉ Dc} → Bool),
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          (phiIn C y b ((splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))) *
            phiOut C y ((splitSubEquiv Tset).symm (zT, eqvDc.symm (zR, zExt))))‖ ^ 2 =
      ‖∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)‖ ^ 2 *
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            targetVec C b y zT *
            (∏ q : {q // q ∈ R}, rhsAlpha C y b q.val (zR q)))‖ ^ 2 := by
    intro zR zExt
    have hsExt_norm : ‖case2SExt C zExt‖ = 1 := by
      rw [case2SExt, norm_prod]
      exact Finset.prod_eq_one fun _ _ => norm_czSign _ _
    rw [Finset.sum_congr rfl fun zT _ =>
      case2_probT_rhs_inner C hC hallDc hDc_mem bStar y b zR zExt zT]
    rw [← Finset.mul_sum, norm_mul, norm_mul, hsExt_norm, one_mul, mul_pow]
  refine (Finset.sum_congr rfl fun zR _ =>
    Finset.sum_congr rfl fun zExt _ => hterm zR zExt).trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_ext : ∑ zExt : {q // q ∉ Dc} → Bool,
      ‖∏ q : {q // q ∉ Dc}, rhsAlpha C y b q.val (zExt q)‖ ^ 2 = 1 := by
    let e : {q // q ∉ Dc} ≃ {q // q ∈ Dcᶜ} :=
      Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl Bool)).symm.sum_comp]
    refine (Finset.sum_congr rfl fun u _ => ?_).trans
      (prod_norm_sq_unit Dcᶜ (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q)
    congr 2
    exact e.prod_comp fun q => rhsAlpha C y b q.val (u q)
  rw [hsum_ext, one_mul]

private lemma case2_probT_bStar_eq (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y bStar =
      1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
        (1 - targetTrueWeight C y bStar) := by
  classical
  let Tset := targetSet n a
  let R := ctrlBlock2NonTarget C
  let sR := nonTargetTrueWeight C bStar
  let qT := targetTrueWeight C y bStar
  rw [case2_probT_rhs C hC hallDc hDc_mem bStar y bStar]
  -- Evaluate the inner `zT`-sum: it is `1` unless all `zR` are `true`, where it is `1 - 2 qT`.
  have hterm : ∀ zR : {q // q ∈ R} → Bool,
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            targetVec C bStar y zT *
            (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)))‖ ^ 2 =
      ‖∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)‖ ^ 2 -
        if ∀ q : {q // q ∈ R}, zR q = true then
          ‖∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)‖ ^ 2 * (4 * qT * (1 - qT))
        else 0 := fun zR => by
    have hpull : ∀ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            targetVec C bStar y zT *
            (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q))) =
        (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)) *
          (((‖targetVec C bStar y zT‖ ^ 2 : ℝ) : ℂ) +
            if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true) then
              (-2 : ℂ) * ((‖targetVec C bStar y zT‖ ^ 2 : ℝ) : ℂ)
            else 0) := fun zT => by
      have hm : star (targetVec C bStar y zT) * targetVec C bStar y zT =
          ((‖targetVec C bStar y zT‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul_self_eq_norm_sq, Complex.ofReal_pow]
      split_ifs
      · linear_combination -(∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)) * hm
      · linear_combination (∏ q : {q // q ∈ R}, rhsAlpha C y bStar q.val (zR q)) * hm
    simp_rw [hpull, ← Finset.mul_sum, norm_mul, mul_pow, Finset.sum_add_distrib]
    rw [← Complex.ofReal_sum,
      prod_norm_sq_unit Tset (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q,
      Complex.ofReal_one]
    by_cases hzR : ∀ q : {q // q ∈ R}, zR q = true
    · simp only [eq_true hzR, and_true, ↓reduceIte]
      rw [sum_ite_all_true]
      dsimp only [targetVec]
      rw [prod_coe_sort_norm_sq Tset (fun q => rhsAlpha C y bStar q true)]
      have hqT_eq : (∏ q ∈ Tset, ‖rhsAlpha C y bStar q true‖ ^ 2) = qT := rfl
      have heqC : (1 : ℂ) + (-2 : ℂ) * (qT : ℂ) = ((1 - 2 * qT : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hqT_eq, heqC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · simp only [eq_false hzR, and_false, ↓reduceIte]
      simp
  refine (Finset.sum_congr rfl fun zR _ => hterm zR).trans ?_
  rw [Finset.sum_sub_distrib,
    prod_norm_sq_unit R (rhsAlpha C y bStar) fun q _ => rhsAlpha_unit C y bStar q, sum_ite_all_true]
  dsimp only
  rw [prod_coe_sort_norm_sq R (fun q => rhsAlpha C y bStar q true)]
  have hsEq : (∏ q ∈ R, ‖rhsAlpha C y bStar q true‖ ^ 2) = sR :=
    Finset.prod_congr rfl fun q hq => by
      rw [rhsAlpha_indep_y C y bStar true (Finset.mem_sdiff.mp hq).2]
  rw [hsEq]
  ring

private lemma case2_qT_mul_not_le (bStar : Bool) (y : Fin n → Bool) :
    targetTrueWeight C y bStar * targetTrueWeight C y (!bStar) ≤ (4 ^ n : ℝ)⁻¹ := by
  dsimp only [targetTrueWeight, targetSet]
  rw [← Finset.prod_mul_distrib, Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
  calc (∏ i : Fin n, ‖rhsAlpha C y bStar (inWire (a := a) i) true‖ ^ 2 *
          ‖rhsAlpha C y (!bStar) (inWire (a := a) i) true‖ ^ 2)
      ≤ ∏ _i : Fin n, (4 : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          fun i _ => by
            have hsum := rhsAlpha_true_sq_sum C y bStar (q := inWire (a := a) i)
              (Nat.le_of_lt i.isLt)
            nlinarith [sq_nonneg (‖rhsAlpha C y bStar (inWire (a := a) i) true‖ ^ 2 -
              ‖rhsAlpha C y (!bStar) (inWire (a := a) i) true‖ ^ 2)]
    _ = (4 ^ n : ℝ)⁻¹ := by simp

private lemma case2_probT_not_le (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) (bStar : Bool) (y : Fin n → Bool) :
    case2ProbT C bStar y (!bStar) ≤ 4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹ := by
  classical
  let Tset := targetSet n a
  let R := ctrlBlock2NonTarget C
  let sR := nonTargetTrueWeight C (!bStar)
  rw [case2_probT_rhs C hC hallDc hDc_mem bStar y (!bStar)]
  -- Orthogonality on target wire `0` kills the constant term, leaving only the all-ones spike.
  have hterm : ∀ zR : {q // q ∈ R} → Bool,
      ‖∑ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            targetVec C (!bStar) y zT *
            (∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q)))‖ ^ 2 =
      if ∀ q : {q // q ∈ R}, zR q = true then
        4 * ‖∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q)‖ ^ 2 *
          (targetTrueWeight C y bStar * targetTrueWeight C y (!bStar))
      else 0 := fun zR => by
    have hpull : ∀ zT : {q // q ∈ Tset} → Bool,
        star (targetVec C bStar y zT) *
          ((if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true)
            then (-1 : ℂ) else 1) *
            targetVec C (!bStar) y zT *
            (∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q))) =
        (∏ q : {q // q ∈ R}, rhsAlpha C y (!bStar) q.val (zR q)) *
          (star (targetVec C bStar y zT) * targetVec C (!bStar) y zT +
          if (∀ q : {q // q ∈ Tset}, zT q = true) ∧ (∀ q : {q // q ∈ R}, zR q = true) then
            (-2 : ℂ) * (star (targetVec C bStar y zT) * targetVec C (!bStar) y zT) else 0) :=
      fun _ => by split_ifs <;> ring
    simp_rw [hpull, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h0T : inWire (a := a) ⟨0, by omega⟩ ∈ Tset :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    rw [orth_prod_V C h0T y bStar, zero_add]
    by_cases hzR : ∀ q : {q // q ∈ R}, zR q = true
    · simp only [eq_true hzR, and_true, ↓reduceIte]
      rw [sum_ite_all_true]
      dsimp only [targetVec, targetTrueWeight]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_star,
        mul_pow, mul_pow, mul_pow,
        prod_coe_sort_norm_sq Tset (fun q => rhsAlpha C y bStar q true),
        prod_coe_sort_norm_sq Tset (fun q => rhsAlpha C y (!bStar) q true)]
      ring
    · simp only [eq_false hzR, and_false, ↓reduceIte]
      simp
  rw [Finset.sum_congr rfl fun zR _ => hterm zR, sum_ite_all_true]
  dsimp only
  rw [prod_coe_sort_norm_sq R (fun q => rhsAlpha C y (!bStar) q true)]
  have hsEq : (∏ q ∈ R, ‖rhsAlpha C y (!bStar) q true‖ ^ 2) = sR :=
    Finset.prod_congr rfl fun q hq => by
      rw [rhsAlpha_indep_y C y (!bStar) true (Finset.mem_sdiff.mp hq).2]
  rw [hsEq]
  have hqprod := case2_qT_mul_not_le C bStar y
  have hs0 : 0 ≤ sR := Finset.prod_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma case2_sR_sum_le_one :
    nonTargetTrueWeight C false + nonTargetTrueWeight C true ≤ 1 := by
  classical
  let R := ctrlBlock2NonTarget C
  have hctrl_R : ctrlWire n a ∈ R :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (ctrlWire n a), ctrlWire_notMem_targetSet n a⟩
  have hle_ctrl : ∀ b : Bool,
      nonTargetTrueWeight C b ≤ ‖rhsAlpha C (fun _ => false) b (ctrlWire n a) true‖ ^ 2 :=
    fun b => by
    have hrest : (∏ q ∈ R.erase (ctrlWire n a),
        ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => rhsAlpha_norm_sq_le_one _ _ _ _ _
    have hrest0 : 0 ≤ ∏ q ∈ R.erase (ctrlWire n a),
        ‖rhsAlpha C (fun _ => false) b q true‖ ^ 2 :=
      Finset.prod_nonneg fun _ _ => sq_nonneg _
    dsimp only [nonTargetTrueWeight]
    rw [← Finset.mul_prod_erase R _ hctrl_R]
    nlinarith [sq_nonneg ‖rhsAlpha C (fun _ => false) b (ctrlWire n a) true‖]
  have hsum1 := rhsAlpha_true_sq_sum C (fun _ => false) false
    (q := ctrlWire n a) (by simp [ctrlWire])
  simp only [Bool.not_false] at hsum1
  linarith [hle_ctrl false, hle_ctrl true]

private lemma case2_sum_qT_eq_one (bStar : Bool) :
    ∑ y : Fin n → Bool, targetTrueWeight C y bStar = 1 := by
  have heq : ∀ y : Fin n → Bool,
      targetTrueWeight C y bStar =
        ∏ i : Fin n, ‖gate1Entry (star (C.w3 (inWire (a := a) i))) true (y i ^^ bStar)‖ ^ 2 :=
    fun y => by
      dsimp only [targetTrueWeight, targetSet]
      rw [Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
      exact Finset.prod_congr rfl fun i _ => by simp [rhsAlpha, parityInput_inWire]
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    ‖gate1Entry (star (C.w3 (inWire (a := a) i))) true (b ^^ bStar)‖ ^ 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases bStar
  · simp only [Bool.xor_false]
    rw [add_comm]
    exact gate1_true_sq_sum _
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    exact gate1_true_sq_sum _

private lemma case2_right_avg_alg (hn : 3 ≤ n) {s0 s1 q2 : ℝ}
    (hs0_nonneg : 0 ≤ s0) (hs0_le : s0 ≤ (2 : ℝ)⁻¹) (hs1_le : s1 ≤ 1 - s0)
    (hq2_ge : (2 ^ n : ℝ)⁻¹ ≤ q2) :
    1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * (4 ^ n : ℝ)⁻¹ ≤
      1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) - 4 * s1 * (4 ^ n : ℝ)⁻¹ := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h1 : 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) ≤ 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 4 * s1 * (4 ^ n : ℝ)⁻¹ ≤ 4 * (1 - s0) * (4 ^ n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ h2n_pos (by norm_num)]
    have h2n : (2 : ℕ) ≤ 2 ^ n :=
      le_trans (show 2 ≤ 2 ^ 1 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h2n
  have hstep : 1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) - 4 * (1 - s0) * (4 ^ n : ℝ)⁻¹ ≤
      1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - q2) - 4 * s1 * (4 ^ n : ℝ)⁻¹ := by linarith
  rw [inv_four_pow_eq_sq] at hstep ⊢
  have hfac : (1 - 4 * s0 * (2 ^ n : ℝ)⁻¹ * (1 - (2 ^ n : ℝ)⁻¹) -
        4 * (1 - s0) * ((2 ^ n : ℝ)⁻¹) ^ 2) -
      (1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * ((2 ^ n : ℝ)⁻¹) ^ 2) =
      2 * (2 ^ n : ℝ)⁻¹ * (1 - 2 * (2 ^ n : ℝ)⁻¹) * (1 - 2 * s0) +
        2 * ((2 ^ n : ℝ)⁻¹) ^ 2 := by ring
  have hnn : 0 ≤ 2 * (2 ^ n : ℝ)⁻¹ * (1 - 2 * (2 ^ n : ℝ)⁻¹) * (1 - 2 * s0) +
      2 * ((2 ^ n : ℝ)⁻¹) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      (by positivity)
  linarith

private lemma case2_right_avg (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    (hallDc : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock2 C)
    (hDc_mem : ctrlBlock2 C ∈ C.l2.blocks) :
    ∃ bStar : Bool,
      1 - 2 * (2 ^ n : ℝ)⁻¹ - 2 * (4 ^ n : ℝ)⁻¹ ≤
        ((2 ^ n : ℝ)⁻¹) * ∑ y : Fin n → Bool,
          (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) := by
  classical
  -- Choose `bStar` so `nonTargetTrueWeight C bStar ≤ 1/2`.
  have hsR_nonneg : ∀ b, 0 ≤ nonTargetTrueWeight C b := fun _ =>
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hsR_sum_le : nonTargetTrueWeight C false + nonTargetTrueWeight C true ≤ 1 :=
    case2_sR_sum_le_one C
  let bStar : Bool := if nonTargetTrueWeight C false ≤ (2 : ℝ)⁻¹ then false else true
  have hsStar_le : nonTargetTrueWeight C bStar ≤ (2 : ℝ)⁻¹ := by
    dsimp only [bStar]
    split_ifs with h
    · exact h
    · linarith
  have hsb : nonTargetTrueWeight C (!bStar) ≤ 1 - nonTargetTrueWeight C bStar := by
    cases bStar <;> simp only [Bool.not_true, Bool.not_false] <;> linarith [hsR_sum_le]
  refine ⟨bStar, ?_⟩
  -- Average the pointwise bounds for `case2ProbT C bStar y bStar` and `... y (!bStar)`.
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsum_q : ∑ y : Fin n → Bool, targetTrueWeight C y bStar = 1 :=
    case2_sum_qT_eq_one C bStar
  have hsum_q2 : (2 ^ n : ℝ)⁻¹ ≤ ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2 := by
    have h := sum_mul_sq_univ_bool (fun y => targetTrueWeight C y bStar)
    rw [hsum_q, one_pow] at h
    have h2 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr h2n_pos.le)
    have hcancel : (2 ^ n : ℝ) * (∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2) *
        (2 ^ n : ℝ)⁻¹ = ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2 := by field_simp
    linarith
  have hsum_ge : ∑ y : Fin n → Bool,
      (1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
          (1 - targetTrueWeight C y bStar) -
        4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) ≤
      ∑ y : Fin n → Bool, (case2ProbT C bStar y bStar - case2ProbT C bStar y (!bStar)) :=
    Finset.sum_le_sum fun y _ => by
      linarith [case2_probT_bStar_eq C hC hallDc hDc_mem bStar y,
        case2_probT_not_le C hn hC hallDc hDc_mem bStar y]
  have hsum_eval : ∑ y : Fin n → Bool,
      (1 - 4 * nonTargetTrueWeight C bStar * targetTrueWeight C y bStar *
          (1 - targetTrueWeight C y bStar) -
        4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) =
      (2 ^ n : ℝ) - 4 * nonTargetTrueWeight C bStar *
          (1 - ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2) -
        (2 ^ n : ℝ) * (4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹) := by
    have h1eq : (1 : ℝ) - ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2 =
        (∑ y : Fin n → Bool, targetTrueWeight C y bStar) -
          ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2 := by rw [hsum_q]
    rw [h1eq]
    sum_ring [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum_eval] at hsum_ge
  have havg_ge := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h2n_pos.le)
  have hlhs_simp : (2 ^ n : ℝ)⁻¹ *
      ((2 ^ n : ℝ) - 4 * nonTargetTrueWeight C bStar *
          (1 - ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2) -
        (2 ^ n : ℝ) * (4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹)) =
      1 - 4 * nonTargetTrueWeight C bStar * (2 ^ n : ℝ)⁻¹ *
          (1 - ∑ y : Fin n → Bool, targetTrueWeight C y bStar ^ 2) -
        4 * nonTargetTrueWeight C (!bStar) * (4 ^ n : ℝ)⁻¹ := by field_simp
  rw [hlhs_simp] at havg_ge
  exact (case2_right_avg_alg hn (hsR_nonneg bStar) hsStar_le hsb hsum_q2).trans havg_ge

/-- Step 5 of PFGT (Case 2): combining `case2_left_avg` and `case2_right_avg` yields
`(1 - 2x - 2x²)² ≤ 4x(1 - x)` for `x = 2⁻ⁿ ≤ 1/8`, a contradiction for all `n ≥ 3`. -/
theorem fanout_case2_contradiction (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    (htargets : TargetsInCtrlBlocks C) : False := by
  classical
  have hmem_ctrl : ∀ (L : QACLayer (n + 1 + a)),
      (∀ i : Fin n, inWire (a := a) i ∈ blockOf L (ctrlWire n a)) →
      blockOf L (ctrlWire n a) ∈ L.blocks := fun L hall =>
    blockOf_mem_blocks_of_card_gt_one L <| Finset.one_lt_card.mpr
      ⟨ctrlWire n a, mem_blockOf L _, inWire (a := a) ⟨0, by omega⟩, hall _,
        (inWire_ne_ctrlWire _).symm⟩
  obtain ⟨bStar, hRight⟩ :=
    case2_right_avg C hn hC htargets.mem_ctrlBlock2 (hmem_ctrl C.l2 htargets.mem_ctrlBlock2)
  have hLeft :=
    case2_left_avg C hn htargets.mem_ctrlBlock1 (hmem_ctrl C.l1 htargets.mem_ctrlBlock1) bStar
  let x : ℝ := (2 ^ n : ℝ)⁻¹
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hx_le : x ≤ (8 : ℝ)⁻¹ := by
    dsimp only [x]
    rw [inv_le_inv₀ h2n_pos (by norm_num)]
    have : (8 : ℕ) ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    exact_mod_cast this
  rw [inv_four_pow_eq_sq] at hRight
  have havg_sq : (1 - 2 * x - 2 * x ^ 2) ^ 2 ≤ (2 * Real.sqrt (x * (1 - x))) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith [inv_pos.mpr h2n_pos]) (hRight.trans hLeft) 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr h2n_pos.le) (by linarith))] at havg_sq
  nlinarith [sq_nonneg x, inv_pos.mpr h2n_pos]

end RightAverage

end Cslib.Quantum.QAC0Depth2Parity
