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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block unification for depth-2 `QAC⁰` circuits computing `Fanout_n`

This internal module proves Steps 2 and 4 of the Padé–Fenner–Grier–Thierauf (2020) depth-2 `QAC⁰`
lower bound for clean `Fanout_n` when `n ≥ 3`:

1. **Rank-2 product-state dichotomy for `czOn`** (`czSign_factor_dichotomy`): an elementary `2 × 2`
   determinant test shows that if `czSign D · ∏ α` factors across `D = U ⊔ V`, then either some
   coordinate has vanishing `true`-amplitude or all coordinates on one side have vanishing
   `false`-amplitude.
2. **Outside-control target structure** (`fanout_outsideControl_structure`): at most one target
   wire `j` can lie outside the control wire's `L₁`-block `S₁ = ctrlBlock1 C`; moreover, any such
   target must share the control wire's `L₂`-block `Dc = ctrlBlock2 C`, and no target in `S₁` can
   then belong to `Dc`.
3. **Split-`L₂`-block overlap contradiction** (`fanout_case1_contradiction`): when `n ≥ 3`, at
   least two targets lie in `S₁`, giving an input `yStar` with `lhsDelta C yStar ≤ 1/4`. For any
   target `t ∈ S₁` with `blockOf C.l2 t ≠ Dc`, the right-hand reduced overlap vanishes by single-
   qubit orthogonality on `t`, whereas the left-hand bilinear Parseval norm is strictly positive.
4. **Block unification** (`fanout_all_targets_in_ctrlBlocks`): combining Steps 2 and 4 forces
   every target wire into `ctrlBlock1 C ∩ ctrlBlock2 C` (`TargetsInCtrlBlocks C`).

## Main results

* `Cslib.Quantum.QAC0Depth2Parity.fanout_all_targets_in_ctrlBlocks`: for `n ≥ 3`, any depth-2
  `QAC⁰` circuit cleanly computing `Fanout_n` places every target wire in both `ctrlBlock1 C` and
  `ctrlBlock2 C`.

## Implementation notes

All intermediate helpers (`rhsBlock`, `OutsideControlData`, `OutsideControlStructure`, `case1MkZ`)
are `private` to this module; only `fanout_all_targets_in_ctrlBlocks` is exported for the top-level
`QAC0Depth2Parity` driver. Multi-part invariants for outside-control targets are packaged in
`Prop`-valued structures (`OutsideControlWitness`, `OutsideControlData`, `OutsideControlSingle`,
`OutsideControlStructure`) rather than nested conjunctions.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
-/

public section

namespace Cslib.Quantum.QAC0Depth2Parity

open Matrix Finset Cslib.Quantum

/-! ### 1. Rank-2 product-state dichotomy for `czOn` and local helpers -/

section DichotomyHelpers

variable {N : ℕ}

private lemma gate1_true_eq_zero_of_false_eq_zero (u : Gate 1) (b : Bool)
    (h0 : gate1Entry u false b = 0) : gate1Entry u true (!b) = 0 := by
  have hcol := gate1_orth_cols u
  have hunit := gate1_unit_vec u b
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hunit
  have hne : gate1Entry u true b ≠ 0 := fun h => by simp [h] at hunit
  cases b
  · rw [h0, star_zero, zero_mul, zero_add] at hcol
    exact (mul_eq_zero.mp hcol).resolve_left (star_ne_zero.mpr hne)
  · rw [h0, mul_zero, zero_add] at hcol
    exact star_eq_zero.mp ((mul_eq_zero.mp hcol).resolve_right hne)

private lemma prod_mergeSub {M : Type*} [CommMonoid M]
    (S : Finset (Fin N)) (f : Fin N → Bool → M) (u v : Fin N → Bool) :
    (∏ q : Fin N, f q (mergeSub S u v q)) =
      (∏ q ∈ S, f q (u q)) * (∏ q ∈ Sᶜ, f q (v q)) := by
  rw [← Finset.prod_mul_prod_compl S]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun q hq => by rw [mergeSub_mem hq])
    (Finset.prod_congr rfl fun q hq => by rw [mergeSub_not_mem (Finset.mem_compl.mp hq)])

private lemma exists_nonzero_prod_unit (S : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    (hunit : ∀ q ∈ S, ‖α q false‖ ^ 2 + ‖α q true‖ ^ 2 = 1) :
    ∃ z : Fin N → Bool, ∏ q ∈ S, α q (z q) ≠ 0 := by
  have hq : ∀ q ∈ S, ∃ b : Bool, α q b ≠ 0 := fun q hq => by
    by_contra h
    push Not at h
    have h0 := hunit q hq
    simp [h false, h true] at h0
  classical
  refine ⟨fun q => if h : q ∈ S then (hq q h).choose else false,
    Finset.prod_ne_zero_iff.mpr fun q hq' => ?_⟩
  simp only [hq', ↓reduceDIte]
  exact (hq q hq').choose_spec

private lemma prod_sub_eq_extend (V : Finset (Fin N)) (f : Fin N → Bool → ℂ)
    (v : {q // q ∈ V} → Bool) :
    (∏ q : {q // q ∈ V}, f q.val (v q)) =
      ∏ q ∈ V, f q (if h : q ∈ V then v ⟨q, h⟩ else false) := by
  rw [← Finset.prod_coe_sort V]
  exact Finset.prod_congr rfl fun q _ => by simp [q.property]

private lemma czSign_four_point_prod (D : Finset (Fin N)) (α : Fin N → Bool → ℂ)
    {qU qV : Fin N} (hqUV : qU ≠ qV) :
    (∏ q ∈ D, α q (if q = qU ∨ q = qV then false else true)) * (∏ q ∈ D, α q true) =
      (∏ q ∈ D, α q (if q = qU then false else true)) *
        (∏ q ∈ D, α q (if q = qV then false else true)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h1 : q = qU
  · subst h1
    simp [hqUV]
  · by_cases h2 : q = qV
    · subst h2
      simp [Ne.symm hqUV, mul_comm]
    · simp [h1, h2]

/-- Elementary `2 × 2` determinant proof of the rank-2 product-state dichotomy for `czOn`. -/
private lemma czSign_factor_dichotomy {D U V : Finset (Fin N)}
    (hUV : U ∪ V = D) (hdisj : Disjoint U V) (α : Fin N → Bool → ℂ)
    (g h : (Fin N → Bool) → ℂ)
    (hg : ∀ z₁ z₂, (∀ q ∈ U, z₁ q = z₂ q) → g z₁ = g z₂)
    (hh : ∀ z₁ z₂, (∀ q ∈ V, z₁ q = z₂ q) → h z₁ = h z₂)
    (hfac : ∀ z : Fin N → Bool, czSign D z * (∏ q ∈ D, α q (z q)) = g z * h z) :
    (∃ q ∈ U, α q true = 0) ∨ (∃ q ∈ V, α q true = 0) ∨
      (∀ q ∈ U, α q false = 0) ∨ (∀ q ∈ V, α q false = 0) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hU1, hV1, ⟨qU, hqU, hqU0⟩, ⟨qV, hqV, hqV0⟩⟩
  -- Build the four-point `2 × 2` submatrix indexed by toggling `qU ∈ U` and `qV ∈ V`.
  let z11 : Fin N → Bool := fun _ => true
  let z01 : Fin N → Bool := fun q => if q = qU then false else true
  let z10 : Fin N → Bool := fun q => if q = qV then false else true
  let z00 : Fin N → Bool := fun q => if q = qU ∨ q = qV then false else true
  have hqUV : qU ≠ qV := fun heq => Finset.disjoint_left.mp hdisj hqU (heq ▸ hqV)
  have hneV : ∀ q ∈ U, q ≠ qV := fun q hq heq => Finset.disjoint_left.mp hdisj hq (heq ▸ hqV)
  have hneU : ∀ q ∈ V, q ≠ qU := fun q hq heq => Finset.disjoint_right.mp hdisj hq (heq ▸ hqU)
  have hdet : (czSign D z00 * ∏ q ∈ D, α q (z00 q)) * (czSign D z11 * ∏ q ∈ D, α q (z11 q)) =
      (czSign D z01 * ∏ q ∈ D, α q (z01 q)) * (czSign D z10 * ∏ q ∈ D, α q (z10 q)) := by
    rw [hfac, hfac, hfac, hfac,
      hg z00 z01 (fun q hq => by simp [z00, z01, hneV q hq]),
      hg z10 z11 (fun q hq => by simp [z10, z11, hneV q hq]),
      hh z00 z10 (fun q hq => by simp [z00, z10, hneU q hq]),
      hh z01 z11 (fun q hq => by simp [z01, z11, hneU q hq])]
    ring
  -- Three corners have `czSign = 1` while `z11` has `czSign = -1`, contradicting rank 1.
  have hqUD : qU ∈ D := hUV ▸ Finset.mem_union_left V hqU
  have hqVD : qV ∈ D := hUV ▸ Finset.mem_union_right U hqV
  have hs11 : czSign D z11 = -1 := by simp [czSign, z11]
  have hs01 : czSign D z01 = 1 := ite_eq_right fun hall => by
    have hq := hall qU hqUD
    simp [z01] at hq
  have hs10 : czSign D z10 = 1 := ite_eq_right fun hall => by
    have hq := hall qV hqVD
    simp [z10] at hq
  have hs00 : czSign D z00 = 1 := ite_eq_right fun hall => by
    have hq := hall qU hqUD
    simp [z00] at hq
  have hprod := czSign_four_point_prod D α hqUV
  rw [hs00, hs11, hs01, hs10] at hdet
  have hD1 : ∀ q ∈ D, α q true ≠ 0 := fun q hq => by
    rcases Finset.mem_union.mp (hUV.symm ▸ hq) with hq | hq
    · exact hU1 q hq
    · exact hV1 q hq
  have hne0 : (∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => by
      by_cases h1 : q = qU
      · subst h1
        simpa [z00] using hqU0
      · by_cases h2 : q = qV
        · subst h2
          simpa [z00] using hqV0
        · simpa [z00, h1, h2] using hD1 q hq)
      (Finset.prod_ne_zero_iff.mpr fun q hq => hD1 q hq)
  have h2 : (2 : ℂ) * ((∏ q ∈ D, α q (z00 q)) * (∏ q ∈ D, α q (z11 q))) = 0 := by
    linear_combination hprod - hdet
  exact hne0 ((mul_eq_zero.mp h2).resolve_left (by norm_num))

private lemma parseval_gate1_single_conj (u : Gate 1) (a0 a1 : ℂ) :
    ∑ bc : Bool, ‖star (gate1Entry u bc false) * a0 + star (gate1Entry u bc true) * a1‖ ^ 2 =
      ‖a0‖ ^ 2 + ‖a1‖ ^ 2 := by
  have hrew : ∀ bc : Bool,
      ‖star (gate1Entry u bc false) * a0 + star (gate1Entry u bc true) * a1‖ ^ 2 =
      ‖gate1Entry u bc false * star a0 + gate1Entry u bc true * star a1‖ ^ 2 := fun bc => by
    rw [← Complex.norm_conj]
    congr 2
    change star (star (gate1Entry u bc false) * a0 + star (gate1Entry u bc true) * a1) = _
    simp only [star_add, star_mul', star_star]
  simp_rw [hrew, parseval_gate1_single, norm_star]

private lemma parseval_gate1_bilin (u : Gate 1) (A : Bool → Bool → ℂ) :
    ∑ bc0 : Bool, ∑ bc1 : Bool,
        ‖∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s‖ ^ 2 =
      ∑ r : Bool, ∑ s : Bool, ‖A r s‖ ^ 2 := by
  have hstep1 : ∀ bc0 : Bool,
      ∑ bc1 : Bool,
        ‖∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s‖ ^ 2 =
      ‖star (gate1Entry u bc0 false) * A false false +
        star (gate1Entry u bc0 true) * A true false‖ ^ 2 +
      ‖star (gate1Entry u bc0 false) * A false true +
        star (gate1Entry u bc0 true) * A true true‖ ^ 2 := fun bc0 => by
    have heq : ∀ bc1 : Bool,
        (∑ r : Bool, ∑ s : Bool, star (gate1Entry u bc0 r) * gate1Entry u bc1 s * A r s) =
        gate1Entry u bc1 false *
          (star (gate1Entry u bc0 false) * A false false +
            star (gate1Entry u bc0 true) * A true false) +
        gate1Entry u bc1 true *
          (star (gate1Entry u bc0 false) * A false true +
            star (gate1Entry u bc0 true) * A true true) := fun _ => by
      simp only [Fintype.sum_bool]
      ring
    simp_rw [heq]
    exact parseval_gate1_single u _ _
  simp_rw [hstep1, Finset.sum_add_distrib, parseval_gate1_single_conj]
  simp only [Fintype.sum_bool]
  ring

end DichotomyHelpers

/-! ### 2. Step 2 of PFGT: Outside-control block intersection and uniqueness -/

section OutsideControl

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev blockInter (q₀ : Fin (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 q₀ ∩ ctrlBlock1 C

private noncomputable abbrev blockDiff (q₀ : Fin (n + 1 + a)) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 q₀ \ ctrlBlock1 C

private noncomputable def rhsBlock (D : Finset (Fin (n + 1 + a)))
    (y : Fin n → Bool) (b : Bool) (z : Fin (n + 1 + a) → Bool) : ℂ :=
  open Classical in
  (if D ∈ C.l2.blocks then czSign D z else 1) * ∏ q ∈ D, rhsAlpha C y b q (z q)

private lemma rhsBlock_factor_UV (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) :
    ∃ (g h : (Fin (n + 1 + a) → Bool) → ℂ),
      (∀ z₁ z₂, (∀ q ∈ blockInter C q₀, z₁ q = z₂ q) → g z₁ = g z₂) ∧
      (∀ z₁ z₂, (∀ q ∈ blockDiff C q₀, z₁ q = z₂ q) → h z₁ = h z₂) ∧
      (∀ z, rhsBlock C (blockOf C.l2 q₀) y b z = g z * h z) := by
  classical
  let D := blockOf C.l2 q₀
  obtain ⟨zext, hzext⟩ := exists_nonzero_prod_unit Dᶜ (rhsAlpha C y b)
    fun q _ => rhsAlpha_unit C y b q
  let K : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zext) *
    ∏ q ∈ Dᶜ, rhsAlpha C y b q (zext q)
  have hK_ne : K ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun B _ => czSign_ne_zero B zext) hzext
  refine ⟨fun z => K⁻¹ * phiIn C y b (mergeSub D z zext),
    fun z => phiOut C y (mergeSub D z zext), ?_, ?_, ?_⟩
  · intro z₁ z₂ hz
    exact congrArg (K⁻¹ * ·) (phiIn_congr C y b fun q hq => by
      by_cases hqD : q ∈ D
      · simp only [mergeSub, hqD, ↓reduceIte]
        exact hz q (Finset.mem_inter.mpr ⟨hqD, hq⟩)
      · simp [mergeSub, hqD])
  · intro z₁ z₂ hz
    exact phiOut_congr C y fun q hq => by
      by_cases hqD : q ∈ D
      · simp only [mergeSub, hqD, ↓reduceIte]
        exact hz q (Finset.mem_sdiff.mpr ⟨hqD, hq⟩)
      · simp [mergeSub, hqD]
  · intro z
    have hm := phiIn_mul_phiOut_eq_rhs C hC y b (mergeSub D z zext)
    rw [l2_blocks_split C.l2 q₀ z zext, prod_mergeSub] at hm
    have hkey : rhsBlock C D y b z * K =
        phiIn C y b (mergeSub D z zext) * phiOut C y (mergeSub D z zext) := by
      unfold rhsBlock
      simp only [K]
      linear_combination -hm
    change rhsBlock C D y b z =
      K⁻¹ * phiIn C y b (mergeSub D z zext) * phiOut C y (mergeSub D z zext)
    rw [mul_assoc, ← hkey]
    field_simp [hK_ne]

private lemma rhsBlock_mid_split (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    (y : Fin n → Bool) (b : Bool) (zb v : Fin (n + 1 + a) → Bool) :
    phiIn C y b zb * phiOut C y (mergeSub (blockDiff C q₀) v zb) =
      rhsBlock C (blockOf C.l2 q₀) y b (mergeSub (blockInter C q₀) zb v) *
        ((∏ B ∈ C.l2.blocks.filter (· ≠ blockOf C.l2 q₀), czSign B zb) *
          ∏ q ∈ (blockOf C.l2 q₀)ᶜ, rhsAlpha C y b q (zb q)) := by
  classical
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 q₀
  have hmerge_eq : mergeSub (D \ S₁) v zb = mergeSub D (mergeSub (D ∩ S₁) zb v) zb := by
    funext q
    by_cases hqD : q ∈ D <;> by_cases hqS : q ∈ S₁ <;> simp [mergeSub, hqD, hqS]
  have hm := phiIn_mul_phiOut_eq_rhs C hC y b (mergeSub (D \ S₁) v zb)
  rw [phiIn_congr C y b (z₂ := zb) fun q hq =>
    mergeSub_not_mem (fun hv => (Finset.mem_sdiff.mp hv).2 hq)] at hm
  rw [hm, hmerge_eq, l2_blocks_split C.l2 q₀ (mergeSub (D ∩ S₁) zb v) zb, prod_mergeSub]
  unfold rhsBlock
  ring

private lemma rhsBlock_slice_prop (hC : CleanlyComputesFanout n a C) (q₀ : Fin (n + 1 + a))
    {y₁ y₂ : Fin n → Bool} (b₁ b₂ : Bool)
    (hy : ∀ i : Fin n, inWire (a := a) i ∉ ctrlBlock1 C → y₁ i = y₂ i) :
    ∃ (u₁ u₂ : Fin (n + 1 + a) → Bool) (c : ℂ), c ≠ 0 ∧
      (∃ v : Fin (n + 1 + a) → Bool,
        rhsBlock C (blockOf C.l2 q₀) y₁ b₁ (mergeSub (blockInter C q₀) u₁ v) ≠ 0) ∧
      (∀ v : Fin (n + 1 + a) → Bool,
        rhsBlock C (blockOf C.l2 q₀) y₁ b₁ (mergeSub (blockInter C q₀) u₁ v) =
          c * rhsBlock C (blockOf C.l2 q₀) y₂ b₂ (mergeSub (blockInter C q₀) u₂ v)) := by
  classical
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 q₀
  let U := blockInter C q₀
  let V := blockDiff C q₀
  -- Pick nonzero evaluations of `phiIn` and shared `phiOut` to anchor the two slices.
  obtain ⟨zIn1, hzIn1⟩ := phiIn_exists_ne_zero C y₁ b₁
  obtain ⟨zIn2, hzIn2⟩ := phiIn_exists_ne_zero C y₂ b₂
  obtain ⟨zOut, hzOut⟩ := phiOut_exists_ne_zero C y₁
  let zb1 := mergeSub S₁ zIn1 zOut
  let zb2 := mergeSub S₁ zIn2 zOut
  have hφ1 : phiIn C y₁ b₁ zb1 ≠ 0 :=
    (phiIn_congr C y₁ b₁ (z₁ := zb1) (z₂ := zIn1) fun _ hq => mergeSub_mem hq).symm ▸ hzIn1
  have hφ2 : phiIn C y₂ b₂ zb2 ≠ 0 :=
    (phiIn_congr C y₂ b₂ (z₁ := zb2) (z₂ := zIn2) fun _ hq => mergeSub_mem hq).symm ▸ hzIn2
  have hφO1 : phiOut C y₁ zb1 ≠ 0 :=
    (phiOut_congr C y₁ (z₁ := zb1) (z₂ := zOut) fun _ hq => mergeSub_not_mem hq).symm ▸ hzOut
  have hφO_eq : ∀ v, phiOut C y₁ (mergeSub V v zb1) = phiOut C y₂ (mergeSub V v zb2) := fun v => by
    rw [phiOut_congr_y C _ hy]
    refine phiOut_congr C y₂ fun q hq => ?_
    have hqS : q ∉ S₁ := hq
    by_cases hqV : q ∈ V <;> simp [mergeSub, hqV, zb1, zb2, hqS]
  have hV_id : ∀ zI, mergeSub V zOut (mergeSub S₁ zI zOut) = mergeSub S₁ zI zOut := fun zI => by
    funext q
    by_cases hqV : q ∈ V
    · have hqS : q ∉ S₁ := (Finset.mem_sdiff.mp hqV).2
      simp [mergeSub, hqV, hqS]
    · simp [mergeSub, hqV]
  -- Eliminate the shared `phiOut` factor across the two `rhsBlock_mid_split` identities.
  let K1 : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb1) *
    ∏ q ∈ Dᶜ, rhsAlpha C y₁ b₁ q (zb1 q)
  let K2 : ℂ := (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zb2) *
    ∏ q ∈ Dᶜ, rhsAlpha C y₂ b₂ q (zb2 q)
  have hnz1 : rhsBlock C D y₁ b₁ (mergeSub U zb1 zOut) * K1 ≠ 0 := by
    rw [← rhsBlock_mid_split C hC q₀ y₁ b₁ zb1 zOut, hV_id zIn1]
    exact mul_ne_zero hφ1 hφO1
  have hnz2 : rhsBlock C D y₂ b₂ (mergeSub U zb2 zOut) * K2 ≠ 0 := by
    rw [← rhsBlock_mid_split C hC q₀ y₂ b₂ zb2 zOut, hV_id zIn2]
    have hφO2 : phiOut C y₂ zb2 ≠ 0 := by
      have h := hφO_eq zOut
      rw [hV_id zIn1, hV_id zIn2] at h
      rwa [← h]
    exact mul_ne_zero hφ2 hφO2
  let c : ℂ := (phiIn C y₁ b₁ zb1 * K2) * (phiIn C y₂ b₂ zb2 * K1)⁻¹
  have hden : phiIn C y₂ b₂ zb2 * K1 ≠ 0 := mul_ne_zero hφ2 (right_ne_zero_of_mul hnz1)
  refine ⟨zb1, zb2, c,
    mul_ne_zero (mul_ne_zero hφ1 (right_ne_zero_of_mul hnz2)) (inv_ne_zero hden),
    ⟨zOut, left_ne_zero_of_mul hnz1⟩, fun v => ?_⟩
  have hm1 := rhsBlock_mid_split C hC q₀ y₁ b₁ zb1 v
  have hm2 := rhsBlock_mid_split C hC q₀ y₂ b₂ zb2 v
  have hO := hφO_eq v
  have hrel : rhsBlock C D y₁ b₁ (mergeSub U zb1 v) * (phiIn C y₂ b₂ zb2 * K1) =
      rhsBlock C D y₂ b₂ (mergeSub U zb2 v) * (phiIn C y₁ b₁ zb1 * K2) := by
    linear_combination -phiIn C y₂ b₂ zb2 * hm1 + phiIn C y₁ b₁ zb1 * hm2 +
      phiIn C y₁ b₁ zb1 * phiIn C y₂ b₂ zb2 * hO
  dsimp only [c]
  rw [← mul_inv_cancel_right₀ hden (rhsBlock C D y₁ b₁ (mergeSub U zb1 v)), hrel]
  ring

private lemma rhsBlock_eval_V (D S₁ : Finset (Fin (n + 1 + a))) (y : Fin n → Bool) (b : Bool)
    (u v : Fin (n + 1 + a) → Bool) :
    rhsBlock C D y b (mergeSub (D ∩ S₁) u v) =
      (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (u q)) *
      ((if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u q = true then czSign (D \ S₁) v else 1) *
        ∏ q ∈ D \ S₁, rhsAlpha C y b q (v q)) := by
  classical
  have hUV : (D ∩ S₁) ∪ (D \ S₁) = D := by
    ext q
    by_cases h : q ∈ S₁ <;> simp
  have hdisj : Disjoint (D ∩ S₁) (D \ S₁) :=
    Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hprod_split : (∏ q ∈ D, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) =
      (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (u q)) * (∏ q ∈ D \ S₁, rhsAlpha C y b q (v q)) := by
    calc (∏ q ∈ D, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q))
        = (∏ q ∈ D ∩ S₁, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) *
            (∏ q ∈ D \ S₁, rhsAlpha C y b q (mergeSub (D ∩ S₁) u v q)) := by
          rw [← Finset.prod_union hdisj, hUV]
      _ = _ := congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun q hq => by rw [mergeSub_mem hq])
            (Finset.prod_congr rfl fun q hq => by
              rw [mergeSub_not_mem (Finset.disjoint_right.mp hdisj hq)])
  unfold rhsBlock
  rw [hprod_split]
  have hs : (if D ∈ C.l2.blocks then czSign D (mergeSub (D ∩ S₁) u v) else 1) =
      if D ∈ C.l2.blocks ∧ ∀ q ∈ D ∩ S₁, u q = true then czSign (D \ S₁) v else 1 := by
    by_cases hDin : D ∈ C.l2.blocks
    · by_cases hUt : ∀ q ∈ D ∩ S₁, u q = true
      · rw [ite_eq_left hDin, ite_eq_left ⟨hDin, hUt⟩]
        refine if_congr ⟨fun h q hqV => ?_, fun h q hq => ?_⟩ rfl rfl
        · simpa [mergeSub, Finset.disjoint_right.mp hdisj hqV] using
            h q (hUV ▸ Finset.mem_union_right _ hqV)
        · rcases Finset.mem_union.mp (hUV.symm ▸ hq) with hqU | hqV
          · simp [mergeSub, hqU, hUt q hqU]
          · simp [mergeSub, Finset.disjoint_right.mp hdisj hqV, h q hqV]
      · rw [ite_eq_left hDin, ite_eq_right (fun h => hUt h.2)]
        exact ite_eq_right fun hall => hUt fun q hqU => by
          simpa [mergeSub, hqU] using hall q (hUV ▸ Finset.mem_union_left _ hqU)
    · rw [ite_eq_right hDin, ite_eq_right (fun h => hDin h.1)]
  rw [hs]
  ring

private lemma prod_rhsAlpha_inner_self (V : Finset (Fin (n + 1 + a)))
    (y : Fin n → Bool) (b : Bool) :
    (1 : ℂ) = ∑ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) := by
  change (1 : ℂ) = cInner (fun v : {q // q ∈ V} → Bool => ∏ q, rhsAlpha C y b q.val (v q)) _
  rw [cInner_self, cNormSq, prod_norm_sq_unit V (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q,
    Complex.ofReal_one]

private lemma not_prop_prod_V {V : Finset (Fin (n + 1 + a))} {j : Fin n}
    (hjV : inWire (a := a) j ∈ V) (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * ∏ q ∈ V, rhsAlpha C y (!b) q (v q)) : False := by
  have hL := prod_rhsAlpha_inner_self C V y b
  have hrew : ∀ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
      c * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) := fun v => by
    have hv := hprop (fun q => if h : q ∈ V then v ⟨q, h⟩ else false)
    rw [← prod_sub_eq_extend V (rhsAlpha C y b) v,
      ← prod_sub_eq_extend V (rhsAlpha C y (!b)) v] at hv
    conv_lhs =>
      arg 2
      rw [hv]
    ring
  simp_rw [hrew, ← Finset.mul_sum, orth_prod_V C hjV y b, mul_zero] at hL
  exact one_ne_zero hL

private lemma flip_V_inner_eq {V : Finset (Fin (n + 1 + a))} {j : Fin n}
    (hjV : inWire (a := a) j ∈ V) (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * (czSign V v * ∏ q ∈ V, rhsAlpha C y (!b) q (v q))) :
    (1 : ℂ) =
      c * (-2 * ∏ q ∈ V, (star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true)) := by
  rw [prod_rhsAlpha_inner_self C V y b]
  have hrew : ∀ v : {q // q ∈ V} → Bool,
      star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
      c * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
        (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) +
      c * (if ∀ q : {q // q ∈ V}, v q = true then
        (-2 : ℂ) * (star (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) *
          (∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q))) else 0) := fun v => by
    let vv : Fin (n + 1 + a) → Bool := fun q => if h : q ∈ V then v ⟨q, h⟩ else false
    have hcs : czSign V vv = 1 + if ∀ q : {q // q ∈ V}, v q = true then (-2 : ℂ) else 0 := by
      rw [czSign_eq_one_add_neg_two]
      congr 1
      exact if_congr ⟨fun h q => by simpa [vv, q.property] using h q.val q.property,
        fun h q hq => by simp [vv, hq, h ⟨q, hq⟩]⟩ rfl rfl
    have hv_eq : (∏ q : {q // q ∈ V}, rhsAlpha C y b q.val (v q)) =
        c * ((1 + if ∀ q : {q // q ∈ V}, v q = true then (-2 : ℂ) else 0) *
          ∏ q : {q // q ∈ V}, rhsAlpha C y (!b) q.val (v q)) := by
      rw [prod_sub_eq_extend V (rhsAlpha C y b) v, hprop vv, hcs,
        ← prod_sub_eq_extend V (rhsAlpha C y (!b)) v]
    conv_lhs =>
      arg 2
      rw [hv_eq]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, orth_prod_V C hjV y b, mul_zero,
    zero_add, sum_ite_all_true]
  congr 1
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_coe_sort V fun q =>
    star (rhsAlpha C y b q true) * rhsAlpha C y (!b) q true)

private structure FlipVSummary (V : Finset (Fin (n + 1 + a))) (j : Fin n)
    (y : Fin n → Bool) (b : Bool) (c : ℂ) : Prop where
  norm_c : ‖c‖ = 1
  unique_target : ∀ j' : Fin n, inWire (a := a) j' ∈ V → j' = j
  sq_b : ‖rhsAlpha C y b (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹
  sq_not_b : ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹

private lemma flip_V_inner {V : Finset (Fin (n + 1 + a))} {j : Fin n}
    (hjV : inWire (a := a) j ∈ V) (y : Fin n → Bool) (b : Bool) (c : ℂ)
    (hprop : ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ V, rhsAlpha C y b q (v q)) = c * (czSign V v * ∏ q ∈ V, rhsAlpha C y (!b) q (v q))) :
    FlipVSummary C V j y b c := by
  -- Norm preservation fixes `‖c‖ = 1` and turns `flip_V_inner_eq` into a product bound.
  have hnorm : (1 : ℝ) = ‖c‖ ^ 2 * 1 := by
    conv_lhs => rw [← prod_norm_sq_unit V (rhsAlpha C y b) fun q _ => rhsAlpha_unit C y b q]
    conv_rhs => rw [← prod_norm_sq_unit V (rhsAlpha C y (!b)) fun q _ => rhsAlpha_unit C y (!b) q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    let vv : Fin (n + 1 + a) → Bool := fun q => if h : q ∈ V then v ⟨q, h⟩ else false
    rw [prod_sub_eq_extend V (rhsAlpha C y b) v, hprop vv, norm_mul, norm_mul, mul_pow, mul_pow,
      ← prod_sub_eq_extend V (rhsAlpha C y (!b)) v, norm_czSign, one_pow, one_mul]
  have hc1 : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have habs : (1 : ℝ) = 2 * ∏ q ∈ V, (‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖) := by
    have h := congrArg (fun z : ℂ => ‖z‖) (flip_V_inner_eq C hjV y b c hprop)
    simpa [hc1, norm_prod] using h
  -- Active wires contribute at most `1/2` by AM–GM; saturating the product pins `j` uniquely.
  have hle1 : ∀ q ∈ V, ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖ ≤ 1 := fun q _ => by
    have h1 : ‖rhsAlpha C y b q true‖ ≤ 1 := by
      nlinarith [rhsAlpha_norm_sq_le_one C y b true q, norm_nonneg (rhsAlpha C y b q true)]
    have h2 : ‖rhsAlpha C y (!b) q true‖ ≤ 1 := by
      nlinarith [rhsAlpha_norm_sq_le_one C y (!b) true q, norm_nonneg (rhsAlpha C y (!b) q true)]
    nlinarith [norm_nonneg (rhsAlpha C y b q true), norm_nonneg (rhsAlpha C y (!b) q true)]
  have hle_half : ∀ q ∈ V, q.val ≤ n →
      ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖ ≤ (2 : ℝ)⁻¹ := fun q _ hqn => by
    nlinarith [rhsAlpha_true_sq_sum C y b hqn,
      sq_nonneg (‖rhsAlpha C y b q true‖ - ‖rhsAlpha C y (!b) q true‖)]
  have hj_half : ‖rhsAlpha C y b (inWire (a := a) j) true‖ *
      ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ = (2 : ℝ)⁻¹ := by
    have hprod_le : (∏ q ∈ V.erase (inWire (a := a) j),
        ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun q hq => hle1 q (Finset.mem_of_mem_erase hq)
    rw [← Finset.mul_prod_erase V _ hjV] at habs
    have hle := hle_half (inWire (a := a) j) hjV (Nat.le_of_lt j.isLt)
    nlinarith [mul_nonneg (norm_nonneg (rhsAlpha C y b (inWire (a := a) j) true))
      (norm_nonneg (rhsAlpha C y (!b) (inWire (a := a) j) true))]
  have hj_sq : ‖rhsAlpha C y b (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ ∧
      ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
    have hsum := rhsAlpha_true_sq_sum C y b (q := inWire (a := a) j) (Nat.le_of_lt j.isLt)
    have hsqeq : (‖rhsAlpha C y b (inWire (a := a) j) true‖ -
        ‖rhsAlpha C y (!b) (inWire (a := a) j) true‖) ^ 2 = 0 := by nlinarith
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp hsqeq)
    constructor <;> nlinarith
  refine ⟨hc1, fun j' hj'V => ?_, hj_sq.1, hj_sq.2⟩
  by_contra hne
  have hj'er : inWire (a := a) j' ∈ V.erase (inWire (a := a) j) :=
    Finset.mem_erase.mpr ⟨fun h => hne (inWire_injective h), hj'V⟩
  have hrest : (∏ q ∈ (V.erase (inWire (a := a) j)).erase (inWire (a := a) j'),
      ‖rhsAlpha C y b q true‖ * ‖rhsAlpha C y (!b) q true‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun q hq => hle1 q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
  have hle' := hle_half (inWire (a := a) j') hj'V (Nat.le_of_lt j'.isLt)
  rw [← Finset.mul_prod_erase V _ hjV, ← Finset.mul_prod_erase (V.erase _) _ hj'er, hj_half] at habs
  nlinarith [mul_nonneg (norm_nonneg (rhsAlpha C y b (inWire (a := a) j') true))
    (norm_nonneg (rhsAlpha C y (!b) (inWire (a := a) j') true))]

private lemma rhsBlock_slice_ne_zero (D S₁ : Finset (Fin (n + 1 + a)))
    {y₁ y₂ : Fin n → Bool} {b₁ b₂ : Bool} {u₁ u₂ v₀ : Fin (n + 1 + a) → Bool} {c : ℂ}
    (hv₀ : rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v₀) ≠ 0)
    (hrel : rhsBlock C D y₁ b₁ (mergeSub (D ∩ S₁) u₁ v₀) =
      c * rhsBlock C D y₂ b₂ (mergeSub (D ∩ S₁) u₂ v₀)) :
    (∏ q ∈ D ∩ S₁, rhsAlpha C y₁ b₁ q (u₁ q)) ≠ 0 ∧
      (∏ q ∈ D ∩ S₁, rhsAlpha C y₂ b₂ q (u₂ q)) ≠ 0 := by
  rw [rhsBlock_eval_V] at hv₀
  rw [rhsBlock_eval_V, rhsBlock_eval_V] at hrel
  refine ⟨left_ne_zero_of_mul hv₀, fun h0 => ?_⟩
  rw [h0, zero_mul, mul_zero] at hrel
  exact hv₀ hrel

private lemma outsideControl_dichotomy (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (y : Fin n → Bool) (b' : Bool) (hDin : blockOf C.l2 (inWire (a := a) j) ∈ C.l2.blocks) :
    (∃ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b' q true = 0) ∨
      (∃ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b' q true = 0) ∨
      (∀ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b' q false = 0) ∨
      (∀ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b' q false = 0) := by
  classical
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 (inWire (a := a) j)
  have hUV : (D ∩ S₁) ∪ (D \ S₁) = D := by
    ext q
    by_cases h : q ∈ S₁ <;> simp
  have hdisj : Disjoint (D ∩ S₁) (D \ S₁) :=
    Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  obtain ⟨g, h, hg, hh, hfac⟩ := rhsBlock_factor_UV C hC (inWire (a := a) j) y b'
  exact czSign_factor_dichotomy hUV hdisj (rhsAlpha C y b') g h hg hh fun z => by
    have hf := hfac z
    unfold rhsBlock at hf
    rwa [ite_eq_left hDin] at hf

private structure OutsideControlBranch (j : Fin n) (y : Fin n → Bool) (b_on : Bool)
    (c' : ℂ) : Prop where
  unique_in_diff : ∀ j' : Fin n, inWire (a := a) j' ∈ blockDiff C (inWire (a := a) j) → j' = j
  on_false_zero : ∀ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b_on q false = 0
  off_true_zero : ∃ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y (!b_on) q true = 0
  norm_c : ‖c'‖ = 1

private lemma outsideControl_branch (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) (y : Fin n → Bool)
    (hDin : blockOf C.l2 (inWire (a := a) j) ∈ C.l2.blocks)
    (b_on : Bool) (u_on u_off : Fin (n + 1 + a) → Bool) (c' : ℂ)
    (hu_on : ∀ q ∈ blockInter C (inWire (a := a) j), u_on q = true)
    (hu_off : ¬∀ q ∈ blockInter C (inWire (a := a) j), u_off q = true)
    (hUon_ne : (∏ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b_on q (u_on q)) ≠ 0)
    (hUoff_ne : (∏ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y (!b_on) q (u_off q)) ≠ 0)
    (hVprop : ∀ v,
      (∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y (!b_on) q (v q)) =
      c' * (czSign (blockDiff C (inWire (a := a) j)) v *
        ∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b_on q (v q))) :
    OutsideControlBranch C j y b_on c' := by
  classical
  let U := blockInter C (inWire (a := a) j)
  let V := blockDiff C (inWire (a := a) j)
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (inWire (a := a) j), hjS1⟩
  have hflip := flip_V_inner C hjV y (!b_on) c' (by simpa using hVprop)
  -- `flip_V_inner` fixes `‖rhsAlpha C y b' (inWire j) true‖² = 1/2`, so both branches are nonzero.
  have hjV_nz : ∀ b' : Bool, rhsAlpha C y b' (inWire (a := a) j) true ≠ 0 ∧
      rhsAlpha C y b' (inWire (a := a) j) false ≠ 0 := fun b' => by
    have hsq : ‖rhsAlpha C y b' (inWire (a := a) j) true‖ ^ 2 = (2 : ℝ)⁻¹ := by
      have h1 := hflip.sq_b
      have h2 := hflip.sq_not_b
      cases b_on <;> cases b' <;> simp_all
    have hunitj := rhsAlpha_unit C y b' (inWire (a := a) j)
    exact ⟨fun h0 => by simp [h0] at hsq, fun h0 => by simp [h0, hsq] at hunitj⟩
  have hU_all_true : ∀ q ∈ U, rhsAlpha C y b_on q true ≠ 0 := fun q hq =>
    hu_on q hq ▸ (Finset.prod_ne_zero_iff.mp hUon_ne) q hq
  have hV_all_true_on : ∀ q ∈ V, rhsAlpha C y b_on q true ≠ 0 := fun q hq h0 =>
    not_prop_prod_V C hjV y (!b_on) c' fun v => by
      have hcz_id : czSign V v * ∏ r ∈ V, rhsAlpha C y b_on r (v r) =
          ∏ r ∈ V, rhsAlpha C y b_on r (v r) := by
        unfold czSign
        split_ifs with hall
        · rw [Finset.prod_eq_zero hq (by
            rw [hall q hq]
            exact h0), mul_zero]
        · rw [one_mul]
      have hv : ∏ r ∈ V, rhsAlpha C y (!b_on) r (v r) =
          c' * (czSign V v * ∏ r ∈ V, rhsAlpha C y b_on r (v r)) := hVprop v
      simpa [hcz_id] using hv
  -- Apply the rank-2 dichotomy to `b_on` and `!b_on` to pin down the zeros on `U = D ∩ S₁`.
  have hU_on_zero : ∀ q ∈ U, rhsAlpha C y b_on q false = 0 := by
    rcases outsideControl_dichotomy C hC y b_on hDin with ⟨q, hq, h0⟩ | ⟨q, hq, h0⟩ | hU0 | hV0
    · exact absurd h0 (hU_all_true q hq)
    · exact absurd h0 (hV_all_true_on q hq)
    · exact hU0
    · exact absurd (hV0 (inWire (a := a) j) hjV) (hjV_nz b_on).2
  have hU_off_zero : ∃ q ∈ U, rhsAlpha C y (!b_on) q true = 0 := by
    rcases outsideControl_dichotomy C hC y (!b_on) hDin with hU1 | ⟨q, hq, h0⟩ | hU0 | hV0
    · exact hU1
    · exfalso
      have hv_true := hVprop (fun _ => true)
      rw [Finset.prod_eq_zero hq h0] at hv_true
      exact (mul_ne_zero (fun hc0 => by
          have hc := hflip.norm_c
          simp [hc0] at hc)
        (mul_ne_zero (by simp [czSign])
          (Finset.prod_ne_zero_iff.mpr hV_all_true_on))) hv_true.symm
    · exfalso
      push Not at hu_off
      obtain ⟨q, hq, hqf⟩ := hu_off
      have hqf' : u_off q = false := by cases h : u_off q <;> simp_all
      exact (Finset.prod_ne_zero_iff.mp hUoff_ne) q hq (hqf'.symm ▸ hU0 q hq)
    · exact absurd (hV0 (inWire (a := a) j) hjV) (hjV_nz (!b_on)).2
  exact ⟨hflip.unique_target, hU_on_zero, hU_off_zero, hflip.norm_c⟩

private lemma outsideControl_V_prop_of_rel (D S₁ : Finset (Fin (n + 1 + a)))
    (y : Fin n → Bool) (b_off b_on : Bool) (u_off u_on : Fin (n + 1 + a) → Bool) (c : ℂ)
    (hDin : D ∈ C.l2.blocks)
    (hUoff_ne : (∏ q ∈ D ∩ S₁, rhsAlpha C y b_off q (u_off q)) ≠ 0)
    (hoff : ¬∀ q ∈ D ∩ S₁, u_off q = true)
    (hon : ∀ q ∈ D ∩ S₁, u_on q = true)
    (hrel : ∀ v : Fin (n + 1 + a) → Bool,
      rhsBlock C D y b_off (mergeSub (D ∩ S₁) u_off v) =
        c * rhsBlock C D y b_on (mergeSub (D ∩ S₁) u_on v)) :
    ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ D \ S₁, rhsAlpha C y b_off q (v q)) =
        (c * (∏ q ∈ D ∩ S₁, rhsAlpha C y b_on q (u_on q)) *
          (∏ q ∈ D ∩ S₁, rhsAlpha C y b_off q (u_off q))⁻¹) *
        (czSign (D \ S₁) v * ∏ q ∈ D \ S₁, rhsAlpha C y b_on q (v q)) := fun v => by
  have hv := hrel v
  rw [rhsBlock_eval_V, rhsBlock_eval_V, ite_eq_right (fun h => hoff h.2),
    ite_eq_left ⟨hDin, hon⟩, one_mul] at hv
  rw [← mul_inv_cancel_right₀ hUoff_ne (∏ q ∈ D \ S₁, rhsAlpha C y b_off q (v q)),
    mul_comm _ (∏ q ∈ D ∩ S₁, _), hv]
  ring

private structure OutsideControlWitness (j : Fin n) (y : Fin n → Bool) (b_on : Bool) : Prop where
  on_false_zero : ∀ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y b_on q false = 0
  off_true_zero : ∃ q ∈ blockInter C (inWire (a := a) j), rhsAlpha C y (!b_on) q true = 0
  exists_v_prop : ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ v : Fin (n + 1 + a) → Bool,
      (∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y (!b_on) q (v q)) =
        c * (czSign (blockDiff C (inWire (a := a) j)) v *
          ∏ q ∈ blockDiff C (inWire (a := a) j), rhsAlpha C y b_on q (v q))

private structure OutsideControlData (j : Fin n) (y : Fin n → Bool) : Prop where
  block_mem : blockOf C.l2 (inWire (a := a) j) ∈ C.l2.blocks
  unique_in_diff : ∀ j' : Fin n, inWire (a := a) j' ∈ blockDiff C (inWire (a := a) j) → j' = j
  exists_witness : ∃ b_on : Bool, OutsideControlWitness C j y b_on

private lemma outsideControl_main_y (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) (y : Fin n → Bool) :
    OutsideControlData C j y := by
  classical
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 (inWire (a := a) j)
  let U := blockInter C (inWire (a := a) j)
  let V := blockDiff C (inWire (a := a) j)
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (inWire (a := a) j), hjS1⟩
  obtain ⟨u0, u1, c, hc_ne, ⟨v0, hv0⟩, hrel⟩ :=
    rhsBlock_slice_prop C hC (inWire (a := a) j) false true (fun _ _ => rfl)
  obtain ⟨hU0_ne, hU1_ne⟩ := rhsBlock_slice_ne_zero C D S₁ hv0 (hrel v0)
  -- The `CZ` activation status on `U` must differ between `b = false` and `b = true`.
  let on0 : Prop := D ∈ C.l2.blocks ∧ ∀ q ∈ U, u0 q = true
  let on1 : Prop := D ∈ C.l2.blocks ∧ ∀ q ∈ U, u1 q = true
  have hnot_same : ¬(on0 ↔ on1) := fun hiff =>
    not_prop_prod_V C hjV y false
      (c * (∏ q ∈ U, rhsAlpha C y true q (u1 q)) * (∏ q ∈ U, rhsAlpha C y false q (u0 q))⁻¹)
      fun v => by
        have hv := hrel v
        rw [rhsBlock_eval_V, rhsBlock_eval_V] at hv
        by_cases hon0 : on0
        · rw [ite_eq_left hon0, ite_eq_left (hiff.mp hon0)] at hv
          have h1 : (∏ q ∈ U, rhsAlpha C y false q (u0 q)) * (∏ q ∈ V, rhsAlpha C y false q (v q)) =
              c * (∏ q ∈ U, rhsAlpha C y true q (u1 q)) * (∏ q ∈ V, rhsAlpha C y true q (v q)) := by
            linear_combination congrArg (· * czSign V v) hv
              - (∏ q ∈ U, rhsAlpha C y false q (u0 q)) * (∏ q ∈ V, rhsAlpha C y false q (v q)) *
                  czSign_mul_self V v
              + c * (∏ q ∈ U, rhsAlpha C y true q (u1 q)) * (∏ q ∈ V, rhsAlpha C y true q (v q)) *
                  czSign_mul_self V v
          rw [← mul_inv_cancel_right₀ hU0_ne (∏ q ∈ V, rhsAlpha C y false q (v q)),
            mul_comm _ (∏ q ∈ U, _), h1]
          simp only [Bool.not_false]
          ring
        · rw [ite_eq_right hon0, ite_eq_right (fun h => hon0 (hiff.mpr h)), one_mul, one_mul] at hv
          rw [← mul_inv_cancel_right₀ hU0_ne (∏ q ∈ V, rhsAlpha C y false q (v q)),
            mul_comm _ (∏ q ∈ U, _), hv]
          simp only [Bool.not_false]
          ring
  have hDin : D ∈ C.l2.blocks := by
    by_contra hnot
    exact hnot_same ⟨fun h => absurd h.1 hnot, fun h => absurd h.1 hnot⟩
  by_cases hon0 : on0
  · have hon1 : ¬∀ q ∈ U, u1 q = true := fun h => hnot_same ⟨fun _ => ⟨hDin, h⟩, fun _ => hon0⟩
    have hrel_symm : ∀ v, rhsBlock C D y true (mergeSub U u1 v) =
        c⁻¹ * rhsBlock C D y false (mergeSub U u0 v) := fun v => by
      have h2 := congrArg (c⁻¹ * ·) (hrel v)
      rw [inv_mul_cancel_left₀ hc_ne] at h2
      exact h2.symm
    have hVprop := outsideControl_V_prop_of_rel C D S₁ y true false u1 u0 c⁻¹ hDin hU1_ne hon1
      hon0.2 hrel_symm
    have hbr :=
      outsideControl_branch C hC hjS1 y hDin false u0 u1 _ hon0.2 hon1 hU0_ne hU1_ne hVprop
    exact ⟨hDin, hbr.unique_in_diff, false, hbr.on_false_zero, hbr.off_true_zero, _, hbr.norm_c,
      hVprop⟩
  · have hon1 : on1 := by_contra fun h1 =>
      hnot_same ⟨fun h => absurd h hon0, fun h => absurd h h1⟩
    have hoff0 : ¬∀ q ∈ U, u0 q = true := fun h => hon0 ⟨hDin, h⟩
    have hVprop := outsideControl_V_prop_of_rel C D S₁ y false true u0 u1 c hDin hU0_ne hoff0
      hon1.2 hrel
    have hbr :=
      outsideControl_branch C hC hjS1 y hDin true u1 u0 _ hon1.2 hoff0 hU1_ne hU0_ne hVprop
    exact ⟨hDin, hbr.unique_in_diff, true, hbr.on_false_zero, hbr.off_true_zero, _, hbr.norm_c,
      hVprop⟩

private lemma outsideControl_no_target_in_U (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ ctrlBlock1 C) :
    inWire (a := a) t ∉ blockOf C.l2 (inWire (a := a) j) := by
  classical
  intro htD
  let S₁ := ctrlBlock1 C
  let D := blockOf C.l2 (inWire (a := a) j)
  let U := blockInter C (inWire (a := a) j)
  let V := blockDiff C (inWire (a := a) j)
  have hjV : inWire (a := a) j ∈ V :=
    Finset.mem_sdiff.mpr ⟨mem_blockOf C.l2 (inWire (a := a) j), hjS1⟩
  have htU : inWire (a := a) t ∈ U := Finset.mem_inter.mpr ⟨htD, htS1⟩
  -- Flipping input `t ∈ U` switches the `CZ` activation on `U` without changing `y` outside `S₁`.
  let y0 : Fin n → Bool := fun _ => false
  let y1 : Fin n → Bool := Function.update y0 t true
  have hmain0 := outsideControl_main_y C hC hjS1 y0
  obtain ⟨b0, hUon0, _, c0, _, hVprop0⟩ := hmain0.exists_witness
  have ht_b0_f : gate1Entry (star (C.w3 (inWire (a := a) t))) false b0 = 0 := by
    simpa [rhsAlpha, y0] using hUon0 (inWire (a := a) t) htU
  have ht_nb0_t :=
    gate1_true_eq_zero_of_false_eq_zero (star (C.w3 (inWire (a := a) t))) b0 ht_b0_f
  have hy_agree : ∀ i : Fin n, inWire (a := a) i ∉ S₁ → y0 i = y1 i := fun i hi => by
    simp [y1, Function.update_of_ne (fun h : i = t => hi (h ▸ htS1))]
  obtain ⟨u0, u1, c, _, ⟨v0, hv0⟩, hrel⟩ :=
    rhsBlock_slice_prop C hC (inWire (a := a) j) b0 b0 hy_agree
  obtain ⟨hU0_ne, hU1_ne⟩ := rhsBlock_slice_ne_zero C D S₁ hv0 (hrel v0)
  have hu0_all : ∀ q ∈ U, u0 q = true := fun q hq => by
    cases huq : u0 q
    · exact absurd (huq.symm ▸ hUon0 q hq) ((Finset.prod_ne_zero_iff.mp hU0_ne) q hq)
    · rfl
  have hu1_not : ¬∀ q ∈ U, u1 q = true := fun hall => by
    have hne := (Finset.prod_ne_zero_iff.mp hU1_ne) (inWire (a := a) t) htU
    rw [hall _ htU] at hne
    exact hne (by simpa [rhsAlpha, y1, Bool.true_xor] using ht_nb0_t)
  -- The resulting `V`-slice proportionality cancels `czSign V`, contradicting `not_prop_prod_V`.
  have hαV_eq : ∀ q ∈ V, ∀ d : Bool, rhsAlpha C y1 b0 q d = rhsAlpha C y0 b0 q d :=
    fun q hq d => by
      have hqS : q ∉ S₁ := (Finset.mem_sdiff.mp hq).2
      simp only [rhsAlpha, parityInput]
      by_cases hlt : q.val < n
      · simp only [hlt, ↓reduceDIte]
        have hne : (⟨q.val, hlt⟩ : Fin n) ≠ t := fun h =>
          hqS ((show q = inWire (a := a) t from
            Fin.ext (by simpa [inWire] using congrArg Fin.val h)) ▸ htS1)
        simp [y1, Function.update_of_ne hne]
      · simp [hlt]
  let c1 : ℂ := c * (∏ q ∈ U, rhsAlpha C y1 b0 q (u1 q)) *
    (∏ q ∈ U, rhsAlpha C y0 b0 q (u0 q))⁻¹
  have hcz_prop : ∀ v : Fin (n + 1 + a) → Bool,
      czSign V v * (∏ q ∈ V, rhsAlpha C y0 b0 q (v q)) =
        c1 * (∏ q ∈ V, rhsAlpha C y0 b0 q (v q)) := fun v => by
    have hv := hrel v
    rw [rhsBlock_eval_V, rhsBlock_eval_V, ite_eq_left ⟨hmain0.block_mem, hu0_all⟩,
      ite_eq_right (fun h => hu1_not h.2), one_mul,
      Finset.prod_congr rfl fun q hq => hαV_eq q hq (v q)] at hv
    rw [← mul_inv_cancel_right₀ hU0_ne (czSign V v * ∏ q ∈ V, rhsAlpha C y0 b0 q (v q)),
      mul_comm _ (∏ q ∈ U, _), hv]
    dsimp only [c1]
    ring
  exact not_prop_prod_V C hjV y0 (!b0) (c0 * c1) fun v => by
    have hv := hVprop0 v
    rw [hcz_prop v] at hv
    simpa [mul_assoc] using hv

private structure OutsideControlSingle (j : Fin n) : Prop where
  block_eq_ctrl : blockOf C.l2 (inWire (a := a) j) = ctrlBlock2 C
  unique_in_ctrlDiff : ∀ j' : Fin n, inWire (a := a) j' ∈ ctrlBlock2 C \ ctrlBlock1 C → j' = j
  disjoint_in_ctrlBlock2 : ∀ t : Fin n, inWire (a := a) t ∈ ctrlBlock1 C →
    inWire (a := a) t ∉ ctrlBlock2 C

private lemma fanout_outsideControl_single (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hjS1 : inWire (a := a) j ∉ ctrlBlock1 C) : OutsideControlSingle C j := by
  classical
  let D := blockOf C.l2 (inWire (a := a) j)
  have hmain0 := outsideControl_main_y C hC hjS1 (fun _ => false)
  have hno_T1_in_U : ∀ t : Fin n, inWire (a := a) t ∈ ctrlBlock1 C → inWire (a := a) t ∉ D :=
    fun _ htS1 => outsideControl_no_target_in_U C hC hjS1 htS1
  -- The zero-witness wire `q0 ∈ D ∩ S₁` cannot be an ancilla or a target in `S₁`, so `q0 = ctrl`.
  have hctrl_in_D : ctrlWire n a ∈ D := by
    obtain ⟨b0, hUon0, ⟨q0, hq0U, hq0_zero⟩, _⟩ := hmain0.exists_witness
    have hq0_le : q0.val ≤ n := by
      by_contra hgt
      push Not at hgt
      have h1 := hUon0 q0 hq0U
      rw [rhsAlpha_anc C _ _ false hgt] at h1
      rw [rhsAlpha_anc C _ _ true hgt] at hq0_zero
      have hu := rhsAlpha_unit C (fun _ => false) false q0
      simp [h1, hq0_zero] at hu
    have hq0_not_lt : ¬(q0.val < n) := fun hlt => by
      have hq0eq : q0 = inWire (a := a) ⟨q0.val, hlt⟩ := Fin.ext rfl
      exact hno_T1_in_U ⟨q0.val, hlt⟩ (hq0eq ▸ (Finset.mem_inter.mp hq0U).2)
        (hq0eq ▸ (Finset.mem_inter.mp hq0U).1)
    have hq0_ctrl : q0 = ctrlWire n a := by
      apply Fin.ext
      change q0.val = n
      omega
    exact hq0_ctrl ▸ (Finset.mem_inter.mp hq0U).1
  have hD_eq_Dc : D = ctrlBlock2 C := (blockOf_eq_of_mem_blockOf C.l2 hctrl_in_D).symm
  refine ⟨hD_eq_Dc, fun j' hj' => hmain0.unique_in_diff j' (by
    have hV_eq : blockDiff C (inWire (a := a) j) = ctrlBlock2 C \ ctrlBlock1 C := by
      change D \ ctrlBlock1 C = ctrlBlock2 C \ ctrlBlock1 C
      rw [hD_eq_Dc]
    rwa [hV_eq]),
    fun t htS1 => hD_eq_Dc ▸ hno_T1_in_U t htS1⟩

private structure OutsideControlStructure (j : Fin n) : Prop where
  block_eq_ctrl : blockOf C.l2 (inWire (a := a) j) = ctrlBlock2 C
  unique_outside : ∀ j' : Fin n, inWire (a := a) j' ∉ ctrlBlock1 C → j' = j
  disjoint_in_ctrlBlock2 : ∀ t : Fin n, inWire (a := a) t ∈ ctrlBlock1 C →
    inWire (a := a) t ∉ ctrlBlock2 C

private lemma fanout_outsideControl_structure (hC : CleanlyComputesFanout n a C) {j : Fin n}
    (hj : inWire (a := a) j ∉ ctrlBlock1 C) : OutsideControlStructure C j := by
  have h1 := fanout_outsideControl_single C hC hj
  refine ⟨h1.block_eq_ctrl, fun j' hj' => h1.unique_in_ctrlDiff j' (Finset.mem_sdiff.mpr ⟨?_, hj'⟩),
    h1.disjoint_in_ctrlBlock2⟩
  have h2 := fanout_outsideControl_single C hC hj'
  have h3 := mem_blockOf C.l2 (inWire (a := a) j')
  rwa [h2.block_eq_ctrl] at h3

end OutsideControl

/-! ### 3. Step 4 of PFGT: Case 1 split-`L₂`-block overlap contradiction and unification -/

section Case1Overlap

variable {n a : ℕ} (C : Depth2QAC (n + 1 + a))

private noncomputable abbrev case1Inter (t : Fin n) : Finset (Fin (n + 1 + a)) :=
  blockOf C.l2 (inWire (a := a) t) ∩ ctrlBlock1Rest C

private noncomputable abbrev case1Rest (t : Fin n) : Finset (Fin (n + 1 + a)) :=
  ctrlBlock1Rest C \ case1Inter C t

private noncomputable def case1MkZ (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (u : {q // q ∈ ctrlBlock1Rest C} → Bool) : Fin (n + 1 + a) → Bool :=
  fun q =>
    if q = ctrlWire n a then bc
    else if h2 : q ∈ ctrlBlock1Rest C then u ⟨q, h2⟩
    else zOut q

private noncomputable def case1ZRef {t : Fin n} (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) : Fin (n + 1 + a) → Bool :=
  case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (fun _ => false, uR))

private lemma case1MkZ_eq_inU {t : Fin n} (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) (uU : {q // q ∈ case1Inter C t} → Bool)
    (q : {q // q ∈ case1Inter C t}) :
    case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q.val =
      uU q := by
  have hqS' : q.val ∈ ctrlBlock1Rest C := (Finset.mem_inter.mp q.property).2
  have hne : q.val ≠ ctrlWire n a := (Finset.mem_erase.mp hqS').1
  dsimp only [case1MkZ, splitSubsetEquiv, Equiv.coe_fn_symm_mk]
  rw [ite_eq_right hne, dite_eq_left hqS', dite_eq_left q.property]

private lemma case1MkZ_eq_offU {t : Fin n} (zOut : Fin (n + 1 + a) → Bool) (bc : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) (uU₁ uU₂ : {q // q ∈ case1Inter C t} → Bool)
    {q : Fin (n + 1 + a)} (hq : q ∉ case1Inter C t) :
    case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU₁, uR)) q =
      case1MkZ C zOut bc ((splitSubsetEquiv Finset.inter_subset_right).symm (uU₂, uR)) q := by
  by_cases h1 : q = ctrlWire n a
  · simp [case1MkZ, h1]
  · by_cases h2 : q ∈ ctrlBlock1Rest C
    · dsimp only [case1MkZ, splitSubsetEquiv, Equiv.coe_fn_symm_mk]
      rw [ite_eq_right h1, dite_eq_left h2, dite_eq_right hq,
        ite_eq_right h1, dite_eq_left h2, dite_eq_right hq]
    · simp [case1MkZ, h1, h2]

private lemma case1_rhs_term_factor {t : Fin n}
    (htNotDc : blockOf C.l2 (inWire (a := a) t) ≠ ctrlBlock2 C)
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool)
    (uR : {q // q ∈ case1Rest C t} → Bool) (uU : {q // q ∈ case1Inter C t} → Bool) :
    star ((∏ B ∈ C.l2.blocks,
        czSign B (case1MkZ C zOut bc0
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)))) *
      ∏ q : Fin (n + 1 + a),
        rhsAlpha C yStar false q (case1MkZ C zOut bc0
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q)) *
    ((∏ B ∈ C.l2.blocks,
        czSign B (case1MkZ C zOut bc1
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)))) *
      ∏ q : Fin (n + 1 + a),
        rhsAlpha C yStar true q (case1MkZ C zOut bc1
          ((splitSubsetEquiv Finset.inter_subset_right).symm (uU, uR)) q)) =
    (star ((∏ B ∈ C.l2.blocks.filter (· ≠ blockOf C.l2 (inWire (a := a) t)),
          czSign B (case1ZRef C zOut bc0 uR)) *
        ∏ q ∈ (case1Inter C t)ᶜ, rhsAlpha C yStar false q (case1ZRef C zOut bc0 uR q)) *
      ((∏ B ∈ C.l2.blocks.filter (· ≠ blockOf C.l2 (inWire (a := a) t)),
          czSign B (case1ZRef C zOut bc1 uR)) *
        ∏ q ∈ (case1Inter C t)ᶜ, rhsAlpha C yStar true q (case1ZRef C zOut bc1 uR q))) *
    ∏ q : {q // q ∈ case1Inter C t},
      star (rhsAlpha C yStar false q.val (uU q)) * rhsAlpha C yStar true q.val (uU q) := by
  classical
  let S₁' := ctrlBlock1Rest C
  let D := blockOf C.l2 (inWire (a := a) t)
  let U := case1Inter C t
  let eqvU := splitSubsetEquiv (Finset.inter_subset_right : U ⊆ S₁')
  let u0_ref : {q // q ∈ U} → Bool := fun _ => false
  let zRef0 := case1ZRef C zOut bc0 uR
  let zRef1 := case1ZRef C zOut bc1 uR
  let z0 := case1MkZ C zOut bc0 (eqvU.symm (uU, uR))
  let z1 := case1MkZ C zOut bc1 (eqvU.symm (uU, uR))
  -- Because `ctrlWire ∉ D`, the `D`-block `czSign` is identical for `bc0` and `bc1` and cancels.
  have hctrl_not_D : ctrlWire n a ∉ D := fun hmem =>
    htNotDc (blockOf_eq_of_mem_blockOf C.l2 hmem).symm
  have hD_same : czSign D z0 = czSign D z1 := czSign_congr fun q hqD => by
    have hne : q ≠ ctrlWire n a := fun h => hctrl_not_D (h ▸ hqD)
    by_cases h2 : q ∈ S₁' <;> simp [z0, z1, case1MkZ, S₁', hne, h2]
  have hblocks_eq : ∀ bc,
      (∏ B ∈ C.l2.blocks, czSign B (case1MkZ C zOut bc (eqvU.symm (uU, uR)))) =
      (if D ∈ C.l2.blocks then czSign D (case1MkZ C zOut bc (eqvU.symm (uU, uR))) else 1) *
        ∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B (case1ZRef C zOut bc uR) := fun bc => by
    rw [prod_czSign_split_blockOf C.l2 (inWire (a := a) t)]
    refine congrArg _ (Finset.prod_congr rfl fun B hB => czSign_congr fun q hq => ?_)
    have hB' := Finset.mem_filter.mp hB
    have hdisj := (block_eq_or_disjoint_blockOf C.l2 hB'.1 (inWire (a := a) t)).resolve_left hB'.2
    exact case1MkZ_eq_offU C zOut bc uR uU u0_ref fun hu =>
      Finset.disjoint_left.mp hdisj hq (Finset.mem_inter.mp hu).1
  -- Split the `rhsAlpha` product across `U` (depending on `uU`) and `Uᶜ` (depending only on `uR`).
  have hpr_split : ∀ b bc,
      (∏ q : Fin (n + 1 + a), rhsAlpha C yStar b q (case1MkZ C zOut bc (eqvU.symm (uU, uR)) q)) =
      (∏ q : {q // q ∈ U}, rhsAlpha C yStar b q.val (uU q)) *
        (∏ q ∈ Uᶜ, rhsAlpha C yStar b q (case1ZRef C zOut bc uR q)) := fun b bc => by
    rw [← Finset.prod_mul_prod_compl U, ← Finset.prod_coe_sort U]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun q _ => by rw [case1MkZ_eq_inU C zOut bc uR uU q])
      (Finset.prod_congr rfl fun q hq => by
        rw [case1MkZ_eq_offU C zOut bc uR uU u0_ref (Finset.mem_compl.mp hq)]
        rfl)
  rw [hblocks_eq bc0, hblocks_eq bc1, hpr_split false bc0, hpr_split true bc1]
  have hD_cancel : star (if D ∈ C.l2.blocks then czSign D z0 else 1) *
      (if D ∈ C.l2.blocks then czSign D z1 else 1) = 1 := by
    rw [hD_same]
    split_ifs
    · rw [star_czSign, czSign_mul_self]
    · simp
  have hQprod : star (∏ q : {q // q ∈ U}, rhsAlpha C yStar false q.val (uU q)) *
      (∏ q : {q // q ∈ U}, rhsAlpha C yStar true q.val (uU q)) =
      ∏ q : {q // q ∈ U},
        star (rhsAlpha C yStar false q.val (uU q)) * rhsAlpha C yStar true q.val (uU q) := by
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← hQprod]
  simp only [star_mul]
  linear_combination (star (∏ q ∈ Uᶜ, rhsAlpha C yStar false q (zRef0 q)) *
    star (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zRef0) *
    (∏ B ∈ C.l2.blocks.filter (· ≠ D), czSign B zRef1) *
    (∏ q ∈ Uᶜ, rhsAlpha C yStar true q (zRef1 q)) *
    (star (∏ q : {q // q ∈ U}, rhsAlpha C yStar false q.val (uU q)) *
      ∏ q : {q // q ∈ U}, rhsAlpha C yStar true q.val (uU q))) * hD_cancel

private lemma case1_rhs_zero (hC : CleanlyComputesFanout n a C) {t : Fin n}
    (htS1 : inWire (a := a) t ∈ ctrlBlock1 C)
    (htNotDc : blockOf C.l2 (inWire (a := a) t) ≠ ctrlBlock2 C)
    (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool) (bc0 bc1 : Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (phiIn C yStar false (case1MkZ C zOut bc0 u) * phiOut C yStar (case1MkZ C zOut bc0 u)) *
        (phiIn C yStar true (case1MkZ C zOut bc1 u) *
          phiOut C yStar (case1MkZ C zOut bc1 u)) = 0 := by
  classical
  let U := case1Inter C t
  let eqvU := splitSubsetEquiv (Finset.inter_subset_right : U ⊆ ctrlBlock1Rest C)
  simp_rw [phiIn_mul_phiOut_eq_rhs C hC yStar]
  rw [← eqvU.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun uR _ => ?_
  refine (Finset.sum_congr rfl fun uU _ =>
    case1_rhs_term_factor C htNotDc yStar zOut bc0 bc1 uR uU).trans ?_
  rw [← Finset.mul_sum, sum_prod_bool_eq_prod_sum U
    (fun q c => star (rhsAlpha C yStar false q c) * rhsAlpha C yStar true q c)]
  have htU : inWire (a := a) t ∈ U :=
    Finset.mem_inter.mpr ⟨mem_blockOf C.l2 (inWire (a := a) t), inWire_mem_erase_ctrl htS1⟩
  rw [Finset.prod_eq_zero htU (rhsAlpha_orth C yStar false (Nat.le_of_lt t.isLt)), mul_zero]

private lemma case1_lhs_inner_eq (yStar : Fin n → Bool) (zOut : Fin (n + 1 + a) → Bool)
    (bc0 bc1 : Bool) :
    ∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
      star (phiIn C yStar false (case1MkZ C zOut bc0 u) * phiOut C yStar (case1MkZ C zOut bc0 u)) *
        (phiIn C yStar true (case1MkZ C zOut bc1 u) * phiOut C yStar (case1MkZ C zOut bc1 u)) =
    ((‖phiOut C yStar zOut‖ ^ 2 : ℝ) : ℂ) *
      ∑ r : Bool, ∑ s : Bool,
        star (gate1Entry (C.w2 (ctrlWire n a)) bc0 r) *
        gate1Entry (C.w2 (ctrlWire n a)) bc1 s *
        (star (gate1Entry (C.w1 (ctrlWire n a)) r false) *
          gate1Entry (C.w1 (ctrlWire n a)) s true *
          (if r = s then (1 : ℂ) else ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ))) := by
  let S₁' := ctrlBlock1Rest C
  let g0 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r false
  let g1 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r true
  let w2 := fun bc r => gate1Entry (C.w2 (ctrlWire n a)) bc r
  have hΦ_lhs : ∀ b bc u,
      phiIn C yStar b (case1MkZ C zOut bc u) * phiOut C yStar (case1MkZ C zOut bc u) =
      (phiOut C yStar zOut * (gate1Entry (C.w1 (ctrlWire n a)) false b * w2 bc false)) *
        lhsV0 C yStar u +
      (phiOut C yStar zOut * (gate1Entry (C.w1 (ctrlWire n a)) true b * w2 bc true)) *
        lhsV1 C yStar u := fun b bc u => by
    rw [phiOut_congr C yStar (z₂ := zOut) fun q hq => by
      have h1 : q ≠ ctrlWire n a := fun h => hq (h ▸ mem_blockOf C.l1 (ctrlWire n a))
      have h2 : q ∉ ctrlBlock1Rest C := fun h => hq (Finset.mem_of_mem_erase h)
      simp [case1MkZ, h1, h2],
      phiIn_split_ctrl_eq C yStar b (case1MkZ C zOut bc u)]
    have hc_eq : case1MkZ C zOut bc u (ctrlWire n a) = bc := by simp [case1MkZ]
    have hu_eq : (fun q : {q // q ∈ S₁'} => case1MkZ C zOut bc u q.val) = u := funext fun q => by
      simp [case1MkZ, (Finset.mem_erase.mp q.property).1]
    rw [hc_eq, hu_eq]
    ring
  change cInner _ _ = _
  simp_rw [hΦ_lhs]
  rw [cInner_linComb, lhsV0_inner_self, lhsV1_inner_self, lhsV1_inner_lhsV0]
  have hv01 : cInner (lhsV0 C yStar) (lhsV1 C yStar) = ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ) :=
    lhsV0_inner_lhsV1 C yStar
  rw [hv01]
  have hph : star (phiOut C yStar zOut) * phiOut C yStar zOut =
      ((‖phiOut C yStar zOut‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  simp only [star_mul, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  linear_combination
    ((star (g0 false) * star (w2 bc0 false) * (g1 false * w2 bc1 false) +
      star (g0 true) * star (w2 bc0 true) * (g1 true * w2 bc1 true)) +
     (star (g0 false) * star (w2 bc0 false) * (g1 true * w2 bc1 true) +
      star (g0 true) * star (w2 bc0 true) * (g1 false * w2 bc1 false)) *
      ((1 - 2 * lhsDelta C yStar : ℝ) : ℂ)) * hph

private lemma case1_lhs_pos (yStar : Fin n → Bool) (hdelta_le : lhsDelta C yStar ≤ (4 : ℝ)⁻¹)
    (zOut : Fin (n + 1 + a) → Bool) (hzOut : phiOut C yStar zOut ≠ 0) :
    0 < ∑ bc0 : Bool, ∑ bc1 : Bool,
      ‖∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 := by
  let g0 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r false
  let g1 := fun r => gate1Entry (C.w1 (ctrlWire n a)) r true
  let d : ℝ := 1 - 2 * lhsDelta C yStar
  let M : Bool → Bool → ℂ := fun r s => star (g0 r) * g1 s * (if r = s then (1 : ℂ) else (d : ℂ))
  -- Apply bilinear Parseval across `W₂(ctrl)` to strip `W₂` from the squared Frobenius norm.
  have hterm : ∀ bc0 bc1 : Bool,
      ‖∑ u : {q // q ∈ ctrlBlock1Rest C} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 =
      (‖phiOut C yStar zOut‖ ^ 2) ^ 2 *
        ‖∑ r : Bool, ∑ s : Bool,
          star (gate1Entry (C.w2 (ctrlWire n a)) bc0 r) *
          gate1Entry (C.w2 (ctrlWire n a)) bc1 s * M r s‖ ^ 2 := fun bc0 bc1 => by
    rw [case1_lhs_inner_eq C yStar zOut bc0 bc1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  simp_rw [hterm, ← Finset.mul_sum, parseval_gate1_bilin (C.w2 (ctrlWire n a)) M]
  -- Since `lhsDelta ≤ 1/4`, `d² ≥ 1/4` gives `∑ ‖M r s‖² ≥ 1/4`.
  have hM_ge : (4 : ℝ)⁻¹ ≤ ∑ r : Bool, ∑ s : Bool, ‖M r s‖ ^ 2 := by
    have hd_sq : (4 : ℝ)⁻¹ ≤ d ^ 2 := by
      dsimp only [d]
      nlinarith
    have hterm_ge : ∀ r s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2) ≤ ‖M r s‖ ^ 2 :=
      fun r s => by
      simp only [M, norm_mul, norm_star, mul_pow]
      split_ifs
      · simp only [norm_one, one_pow, mul_one]
        nlinarith [sq_nonneg ‖g0 r‖, sq_nonneg ‖g1 s‖]
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := mul_le_mul_of_nonneg_left hd_sq (mul_nonneg (sq_nonneg ‖g0 r‖) (sq_nonneg ‖g1 s‖))
        linarith
    have hsum_ge : ∑ r : Bool, ∑ s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2) ≤
        ∑ r : Bool, ∑ s : Bool, ‖M r s‖ ^ 2 :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hterm_ge r s
    have h1 : (∑ r : Bool, ∑ s : Bool, (4 : ℝ)⁻¹ * (‖g0 r‖ ^ 2 * ‖g1 s‖ ^ 2)) = (4 : ℝ)⁻¹ := by
      simp_rw [← Finset.mul_sum, Fintype.sum_bool, add_comm]
      rw [gate1_unit_vec (C.w1 (ctrlWire n a)) true, mul_one, mul_one,
        gate1_unit_vec (C.w1 (ctrlWire n a)) false, mul_one]
    linarith
  have hph_pos : 0 < (‖phiOut C yStar zOut‖ ^ 2) ^ 2 := by
    have := norm_pos_iff.mpr hzOut
    positivity
  nlinarith

/-- Step 4 of PFGT (Case 1): if `n ≥ 3` and some target `t ∈ T ∩ S₁` lies outside `Dc`,
`case1_lhs_pos` and `case1_rhs_zero` yield an immediate contradiction. -/
private lemma fanout_case1_contradiction (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C)
    {t : Fin n} (htS1 : inWire (a := a) t ∈ ctrlBlock1 C)
    (htNotDc : blockOf C.l2 (inWire (a := a) t) ≠ ctrlBlock2 C) : False := by
  classical
  let S₁ := ctrlBlock1 C
  let S₁' := ctrlBlock1Rest C
  -- At most one target lies outside `S₁`, so `n ≥ 3` provides two distinct targets `i₁, i₂ ∈ S₁'`.
  have hcard_out : (Finset.univ.filter fun i : Fin n => inWire (a := a) i ∉ S₁).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj =>
      (fanout_outsideControl_structure C hC (Finset.mem_filter.mp hj).2).unique_outside i
        (Finset.mem_filter.mp hi).2
  have hcard_in : 1 < (Finset.univ.filter fun i : Fin n => inWire (a := a) i ∈ S₁).card := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => inWire (a := a) i ∈ S₁)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp hcard_in
  have hi1S' : inWire (a := a) i₁ ∈ S₁' := inWire_mem_erase_ctrl (Finset.mem_filter.mp hi₁).2
  have hi2S' : inWire (a := a) i₂ ∈ S₁' := inWire_mem_erase_ctrl (Finset.mem_filter.mp hi₂).2
  -- Choose `yStar` minimizing each target's `true`-weight to `≤ 1/2`, so `lhsDelta C yStar ≤ 1/4`.
  let yStar : Fin n → Bool := fun i =>
    if ‖gate1Entry (C.w1 (inWire (a := a) i)) true false‖ ^ 2 ≤ (2 : ℝ)⁻¹ then false else true
  have hp_le : ∀ i : Fin n,
      ‖gate1Entry (C.w1 (inWire (a := a) i)) true (yStar i)‖ ^ 2 ≤ (2 : ℝ)⁻¹ := fun i => by
    dsimp only [yStar]
    split_ifs with h
    · exact h
    · nlinarith [gate1_true_sq_sum (C.w1 (inWire (a := a) i))]
  have hdelta_le : lhsDelta C yStar ≤ (4 : ℝ)⁻¹ := by
    unfold lhsDelta
    split_ifs
    · have hi2er : inWire (a := a) i₂ ∈ S₁'.erase (inWire (a := a) i₁) :=
        Finset.mem_erase.mpr ⟨fun h => hi12 (inWire_injective h).symm, hi2S'⟩
      change ∏ q ∈ S₁', ‖gate1Entry (C.w1 q) true (parityInput n a yStar false q)‖ ^ 2 ≤ _
      rw [← Finset.mul_prod_erase S₁' _ hi1S', ← Finset.mul_prod_erase (S₁'.erase _) _ hi2er,
        parityInput_inWire, parityInput_inWire]
      have hrest : (∏ q ∈ (S₁'.erase (inWire (a := a) i₁)).erase (inWire (a := a) i₂),
          ‖gate1Entry (C.w1 q) true (parityInput n a yStar false q)‖ ^ 2) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun q _ => gate1_norm_sq_le_one _ _ _
      have h12 : ‖gate1Entry (C.w1 (inWire (a := a) i₁)) true (yStar i₁)‖ ^ 2 *
          ‖gate1Entry (C.w1 (inWire (a := a) i₂)) true (yStar i₂)‖ ^ 2 ≤ (4 : ℝ)⁻¹ :=
        (mul_le_mul (hp_le i₁) (hp_le i₂) (sq_nonneg _) (by norm_num)).trans (by norm_num)
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hrest).trans h12
    · norm_num
  obtain ⟨zOut, hzOut⟩ := phiOut_exists_ne_zero C yStar
  have hpos := case1_lhs_pos C yStar hdelta_le zOut hzOut
  have hzero : ∑ bc0 : Bool, ∑ bc1 : Bool,
      ‖∑ u : {q // q ∈ S₁'} → Bool,
        star (phiIn C yStar false (case1MkZ C zOut bc0 u) *
          phiOut C yStar (case1MkZ C zOut bc0 u)) *
          (phiIn C yStar true (case1MkZ C zOut bc1 u) *
            phiOut C yStar (case1MkZ C zOut bc1 u))‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun bc0 _ => Finset.sum_eq_zero fun bc1 _ => by
      rw [case1_rhs_zero C hC htS1 htNotDc yStar zOut bc0 bc1, norm_zero, zero_pow two_ne_zero]
  linarith

/-- For `n ≥ 3`, any depth-2 `QAC⁰` circuit cleanly computing `Fanout_n` must place every target
wire in both `ctrlBlock1 C` and `ctrlBlock2 C`. -/
theorem fanout_all_targets_in_ctrlBlocks (hn : 3 ≤ n) (hC : CleanlyComputesFanout n a C) :
    TargetsInCtrlBlocks C := by
  have hno_split : ∀ t : Fin n,
      inWire (a := a) t ∈ ctrlBlock1 C → blockOf C.l2 (inWire (a := a) t) = ctrlBlock2 C := by
    intro t htS1
    by_contra htNotDc
    exact fanout_case1_contradiction C hn hC htS1 htNotDc
  have hallS1 : ∀ i : Fin n, inWire (a := a) i ∈ ctrlBlock1 C := by
    intro i
    by_contra hiNotS1
    have hstruct := fanout_outsideControl_structure C hC hiNotS1
    -- Pick a target `t ≠ i` (possible since `n ≥ 3`); uniqueness puts `t ∈ ctrlBlock1 C`.
    obtain ⟨t, hti⟩ : ∃ t : Fin n, t ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have hv := congrArg Fin.val (h.trans h0)
        simp at hv
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have htS1 : inWire (a := a) t ∈ ctrlBlock1 C := by
      by_contra htNot
      exact hti (hstruct.unique_outside t htNot)
    have htDc : inWire (a := a) t ∈ ctrlBlock2 C := by
      have heq := hno_split t htS1
      have hmem := mem_blockOf C.l2 (inWire (a := a) t)
      rwa [heq] at hmem
    exact hstruct.disjoint_in_ctrlBlock2 t htS1 htDc
  refine ⟨hallS1, fun i => ?_⟩
  have heq := hno_split i (hallS1 i)
  have hmem := mem_blockOf C.l2 (inWire (a := a) i)
  rwa [heq] at hmem

end Case1Overlap

end Cslib.Quantum.QAC0Depth2Parity
