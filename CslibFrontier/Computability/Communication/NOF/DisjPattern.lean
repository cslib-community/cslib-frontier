/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.Communication.NOF.Cube
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty NOF disjointness pattern tensor and cube-norm bound

This module defines the `(r + 1)`-party number-on-forehead (NOF) disjointness pattern-tensor input
space (`NOF.DisjInput`, `NOF.disjExtract`) and proves the cylinder-intersection cube-norm bound
(`NOF.abs_sum_cylinderIntersection_disjPattern_le`) of
[Chattopadhyay and Ada][ChattopadhyayAda2008] and [Lee and Shraibman][LeeShraibman2009]:

1. **Pattern tensor (`NOF.DisjInput`, `NOF.disjExtract`):** Player `0` holds `n` blocks of `m ^ r`
   bits `Fin n → (Fin r → Fin m) → Bool`, and each of the remaining `r` players holds a block
   pointer `Fin n → Fin m`, extracting the `n`-bit string `b ↦ x₀ b (v₁ b, ..., v_r b)`.
2. **Cube-norm & Chernoff bound:** Lifting any degree-`< d` orthogonal dual polynomial `ψ` to
   `Φ x = 2 ^ n * ψ (disjExtract x)` yields cube expectation and `2 ^ (r + 1)`-th power
   cylinder-intersection average at most `(1 / 4) ^ d` whenever
   `n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`.

## Main definitions

* `Cslib.Communication.NOF.DisjInput`, `Cslib.Communication.NOF.disjExtract`: the `(r + 1)`-party
  disjointness pattern-tensor input space and projection map.

## Main results

* `Cslib.Communication.NOF.expect_disjExtract`: uniformity of `disjExtract` under the uniform
  distribution on `DisjInput r n m`.
* `Cslib.Communication.NOF.abs_sum_cylinderIntersection_disjPattern_le`: cylinder-intersection
  cube-norm bound on the disjointness pattern tensor [ChattopadhyayAda2008], [LeeShraibman2009].

## References

* [A. Chattopadhyay and A. Ada, *Multiparty Communication Complexity of
  Disjointness*][ChattopadhyayAda2008]
* [T. Lee and A. Shraibman, *Disjointness is Hard in the Multiparty Number-on-the-Forehead
  Model*][LeeShraibman2009]
* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability
open scoped BigOperators

/-! ### The `(r + 1)`-party disjointness pattern tensor and cube-norm bound -/

/-- The `(r + 1)`-party disjointness pattern-tensor input family: player `0` holds an array of bits
`Fin n → (Fin r → Fin m) → Bool` (`n` blocks of `m ^ r` bits), and each of the remaining `r`
players holds a block pointer `Fin n → Fin m` [Chattopadhyay and Ada][ChattopadhyayAda2008],
[Lee and Shraibman][LeeShraibman2009]. -/
@[expose]
def DisjInput (r n m : ℕ) : Fin (r + 1) → Type :=
  Fin.cases (Fin n → (Fin r → Fin m) → Bool) (fun _ => Fin n → Fin m)

instance (r n m : ℕ) (i : Fin (r + 1)) : Fintype (DisjInput r n m i) :=
  Fin.cases (motive := fun i => Fintype (DisjInput r n m i))
    (inferInstanceAs (Fintype (Fin n → (Fin r → Fin m) → Bool)))
    (fun _ => inferInstanceAs (Fintype (Fin n → Fin m))) i

/-- Extract the `n`-bit string `b ↦ x₀ b (v₁ b, ..., v_r b)` from a `DisjInput r n m` tuple. -/
@[expose]
def disjExtract {r n m : ℕ} (x : ∀ i, DisjInput r n m i) : Fin n → Bool :=
  fun b => x 0 b (fun p : Fin r => x p.succ b)

/-- Split `∀ i : Fin (r + 1), DisjInput r n m i` into player `0`'s bit array and the `r` pointer
players' arrays. -/
private def disjSplitEquiv (r n m : ℕ) :
    (∀ i, DisjInput r n m i) ≃
      (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m) where
  toFun x := (x 0, fun p => x p.succ)
  invFun p := Fin.cases p.1 (fun j => p.2 j)
  left_inv x := funext fun i => by induction i using Fin.cases <;> rfl
  right_inv p := rfl

private theorem disjSplitEquiv_symm_zero {r n m : ℕ} (a₀ : Fin n → (Fin r → Fin m) → Bool)
    (a' : Fin r → Fin n → Fin m) :
    (disjSplitEquiv r n m).symm (a₀, a') 0 = a₀ := rfl

private theorem disjSplitEquiv_symm_succ {r n m : ℕ} (a₀ : Fin n → (Fin r → Fin m) → Bool)
    (a' : Fin r → Fin n → Fin m) (p : Fin r) :
    (disjSplitEquiv r n m).symm (a₀, a') p.succ = a' p := rfl

/-- Glue an assignment `w` on `Bad` with an assignment `y` on `Badᶜ`. -/
private def glueBad {n : ℕ} (Bad : Finset (Fin n)) (w : Bad → Bool) (y : ↥Badᶜ → Bool) :
    Fin n → Bool :=
  fun b => if hb : b ∈ Bad then w ⟨b, hb⟩ else y ⟨b, mem_compl.mpr hb⟩

/-- Averaging `2 ^ n * ψ (glueBad Bad w y)` over the uniform random bits `y : ↥Badᶜ → Bool`:
1. vanishes identically when `#Bad < d` and `ψ` is orthogonal to degree `< d`, and
2. has absolute value at most `2 ^ #Bad * ∑ z, |ψ z|`. -/
private theorem expect_good_slice_props {n d : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (Bad : Finset (Fin n)) (w : Bad → Bool) :
    (#Bad < d → 𝔼 y : ↥Badᶜ → Bool, (2 : ℝ) ^ n * ψ (glueBad Bad w y) = 0) ∧
    |𝔼 y : ↥Badᶜ → Bool, (2 : ℝ) ^ n * ψ (glueBad Bad w y)| ≤ (2 : ℝ) ^ #Bad * ∑ z, |ψ z| := by
  classical
  constructor
  · intro hlt
    have hexp (y : ↥Badᶜ → Bool) :
        ψ (glueBad Bad w y) = ∑ S : Finset (Fin n), fourierCoeff ψ S * chi ℝ S (glueBad Bad w y) :=
      (sum_fourierCoeff_mul_chi ψ (glueBad Bad w y)).symm
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hsub : S ⊆ Bad
    · have hcard : #S < d := lt_of_le_of_lt (card_le_card hsub) hlt
      simp [horth S hcard]
    · -- `S` contains a coordinate outside `Bad`, so averaging `chi ℝ S (glueBad Bad w y)` is `0`.
      have hsplit (y : ↥Badᶜ → Bool) :
          chi ℝ S (glueBad Bad w y) =
            (∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (glueBad Bad w y b).toNat) *
            chi ℝ (Finset.univ.filter fun b : ↥Badᶜ => b.val ∈ S) y := by
        have hunion : S = (S \ Bad) ∪ (S ∩ Bad) := (Finset.sdiff_union_inter S Bad).symm
        have hdisj : Disjoint (S \ Bad) (S ∩ Bad) := Finset.disjoint_sdiff_inter S Bad
        conv_lhs => rw [chi, hunion, Finset.prod_union hdisj, mul_comm]
        congr 1
        change ∏ b ∈ S \ Bad, (-1 : ℝ) ^ (glueBad Bad w y b).toNat =
          ∏ b ∈ Finset.univ.filter (fun b : ↥Badᶜ => b.val ∈ S), (-1 : ℝ) ^ (y b).toNat
        refine Finset.prod_bij (fun b hb => ⟨b, mem_compl.mpr (mem_sdiff.mp hb).2⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hb).1⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b hb => ⟨b.val, mem_sdiff.mpr ⟨(mem_filter.mp hb).2, mem_compl.mp b.property⟩, rfl⟩)
          fun b hb => by
            have hnb : b ∉ Bad := (mem_sdiff.mp hb).2
            simp [glueBad, hnb]
      have hconst (y : ↥Badᶜ → Bool) :
          ∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (glueBad Bad w y b).toNat =
            ∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (if hb : b ∈ Bad then (w ⟨b, hb⟩).toNat else 0) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        have hb' : b ∈ Bad := (mem_inter.mp hb).2
        simp [glueBad, hb']
      let T : Finset ↥Badᶜ := Finset.univ.filter fun b : ↥Badᶜ => b.val ∈ S
      have hT_ne : T ≠ ∅ := by
        obtain ⟨b, hbS, hbBad⟩ := Finset.not_subset.mp hsub
        exact Finset.ne_empty_iff_nonempty.mpr ⟨⟨b, mem_compl.mpr hbBad⟩,
          mem_filter.mpr ⟨mem_univ _, hbS⟩⟩
      have hchi0 : 𝔼 y : ↥Badᶜ → Bool, chi ℝ T y = 0 := by
        have h1 := expect_chi_mul_chi T (∅ : Finset ↥Badᶜ)
        simpa [hT_ne] using h1
      have hfac :
          𝔼 y : ↥Badᶜ → Bool, (2 : ℝ) ^ n * (fourierCoeff ψ S * chi ℝ S (glueBad Bad w y)) =
            ((2 : ℝ) ^ n * fourierCoeff ψ S *
              ∏ b ∈ S ∩ Bad, (-1 : ℝ) ^ (if hb : b ∈ Bad then (w ⟨b, hb⟩).toNat else 0)) *
            𝔼 y : ↥Badᶜ → Bool, chi ℝ T y := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [hsplit y, hconst y]
        ring
      rw [hfac, hchi0, mul_zero]
  · -- `|𝔼 y, 2 ^ n * ψ (glueBad Bad w y)| ≤ 2 ^ #Bad * ∑ z, |ψ z|`.
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (↥Badᶜ → Bool) : ℝ) = (2 : ℝ) ^ (n - #Bad) := by
      simp
    have hpow : (2 : ℝ) ^ n / (2 : ℝ) ^ (n - #Bad) = (2 : ℝ) ^ #Bad := by
      rw [div_eq_iff (by positivity), ← pow_add,
        Nat.add_sub_cancel' (by simpa [Fintype.card_fin] using card_le_univ Bad)]
    rw [hcard, ← Finset.mul_sum, mul_div_right_comm, hpow,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ #Bad)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinj : Function.Injective (glueBad Bad w) := by
      intro y₁ y₂ hEq
      funext ⟨b, hb⟩
      have hnb : b ∉ Bad := mem_compl.mp hb
      have := congrFun hEq b
      simpa [glueBad, hnb] using this
    have himg : ∑ y : ↥Badᶜ → Bool, |ψ (glueBad Bad w y)| =
        ∑ z ∈ Finset.univ.image (glueBad Bad w), |ψ z| :=
      (Finset.sum_image (f := fun z => |ψ z|) (fun _ _ _ _ h => hinj h)).symm
    calc |∑ y : ↥Badᶜ → Bool, ψ (glueBad Bad w y)|
        ≤ ∑ y : ↥Badᶜ → Bool, |ψ (glueBad Bad w y)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ Finset.univ.image (glueBad Bad w), |ψ z| := himg
      _ ≤ ∑ z : Fin n → Bool, |ψ z| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

/-- The set of blocks in which two pointer tuples `a', b'` collide for at least one player. -/
private def badBlocks {r n m : ℕ} (a' b' : Fin r → Fin n → Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n => ∃ p : Fin r, a' p b = b' p b

/-- Coordinate splitting equivalence for player `0`'s bit array relative to pointers `a', b'`:
separates the active good-block corner coordinates `(T, b)` (`b ∉ badBlocks a' b'`) from all
remaining coordinates `Uᶜ`. -/
private theorem expect_player0_eq_expect_prod {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (a' b' : Fin r → Fin n → Fin m) :
    let Bad := badBlocks a' b'
    let corner (T : Finset (Fin r)) (b : Fin n) : Fin r → Fin m :=
      fun p => if p ∈ T then b' p b else a' p b
    let U : Finset (Fin n × (Fin r → Fin m)) :=
      Finset.univ.filter fun q => q.1 ∉ Bad ∧ ∃ T : Finset (Fin r), corner T q.1 = q.2
    (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
      ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b))) =
    𝔼 rest : ↥Uᶜ → Bool, ∏ T : Finset (Fin r),
      𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
        ψ (glueBad Bad
          (fun b => rest ⟨(b.val, corner T b.val),
            mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT) := by
  classical
  intro Bad corner U
  have hcorner_inj : ∀ {b : Fin n}, b ∉ Bad → Function.Injective (fun T => corner T b) := by
    intro b hb T₁ T₂ hEq
    ext p
    have hne : a' p b ≠ b' p b := fun heq => hb (mem_filter.mpr ⟨mem_univ b, p, heq⟩)
    have hp := congrFun hEq p
    dsimp only [corner] at hp
    by_cases h1 : p ∈ T₁ <;> by_cases h2 : p ∈ T₂ <;> simp_all
  have hU_mem (T : Finset (Fin r)) (b : ↥Badᶜ) : (b.val, corner T b.val) ∈ U :=
    mem_filter.mpr ⟨mem_univ _, mem_compl.mp b.property, T, rfl⟩
  let eU : (Finset (Fin r) × ↥Badᶜ) ≃ U :=
    Equiv.ofBijective (fun p => ⟨(p.2.val, corner p.1 p.2.val), hU_mem p.1 p.2⟩)
      ⟨fun ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ hEq => by
          have hb' : b₁ = b₂ := Subtype.ext (congrArg (fun q : U => q.val.1) hEq)
          subst hb'
          exact Prod.ext (hcorner_inj (mem_compl.mp b₁.property)
            (congrArg (fun q : U => q.val.2) hEq)) rfl,
       fun ⟨⟨b, v⟩, hq⟩ => by
          obtain ⟨_, hb, T, hT⟩ := mem_filter.mp hq
          exact ⟨(T, ⟨b, mem_compl.mpr hb⟩), Subtype.ext (Prod.ext rfl hT)⟩⟩
  let splitX :
      (Fin n → (Fin r → Fin m) → Bool) ≃ (Finset (Fin r) → ↥Badᶜ → Bool) × (↥Uᶜ → Bool) :=
    { toFun := fun x₀ =>
        (fun T b => x₀ b.val (corner T b.val), fun q => x₀ q.val.1 q.val.2)
      invFun := fun p b v =>
        if hq : (b, v) ∈ U then
          p.1 (eU.symm ⟨(b, v), hq⟩).1 (eU.symm ⟨(b, v), hq⟩).2
        else
          p.2 ⟨(b, v), mem_compl.mpr hq⟩
      left_inv := fun x₀ => by
        funext b v
        by_cases hq : (b, v) ∈ U
        · simp only [dite_eq_left hq]
          have heq :
              ((eU.symm ⟨(b, v), hq⟩).2.val,
                corner (eU.symm ⟨(b, v), hq⟩).1 (eU.symm ⟨(b, v), hq⟩).2.val) = (b, v) :=
            congrArg Subtype.val (eU.apply_symm_apply ⟨(b, v), hq⟩)
          have ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h2, h1]
        · simp [hq]
      right_inv := fun ⟨y, rest⟩ => by
        refine Prod.ext (funext fun T => funext fun b => ?_) (funext fun ⟨⟨b, v⟩, hq⟩ => ?_)
        · have hmem : (b.val, corner T b.val) ∈ U := hU_mem T b
          have he : (⟨(b.val, corner T b.val), hmem⟩ : U) = eU (T, b) := rfl
          simp only [dite_eq_left hmem, he, eU.symm_apply_apply]
        · simp [mem_compl.mp hq] }
  let badVal (rest : ↥Uᶜ → Bool) (T : Finset (Fin r)) (b : Bad) : Bool :=
    rest ⟨(b.val, corner T b.val), mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩
  have hsp := Fintype.expect_equiv splitX
    (fun x₀ => ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b)))
    (fun p => ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (glueBad Bad (badVal p.2 T) (p.1 T)))
    (fun x₀ => Finset.prod_congr rfl fun T _ => by
      congr 2
      funext b
      by_cases hb : b ∈ Bad <;> simp [glueBad, badVal, splitX, hb])
  rw [hsp, Fintype.expect_prod_type, Finset.expect_comm]
  refine Finset.expect_congr rfl fun rest _ => ?_
  exact (Fintype.prod_expect (fun T yT =>
    (2 : ℝ) ^ n * ψ (glueBad Bad (badVal rest T) yT))).symm

/-- Inner cube-expectation bound over player `0`'s bit array for fixed pointers `a', b'`. -/
private theorem sq_expect_player0_le {r n m d : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (a' b' : Fin r → Fin n → Fin m) :
    let corner (T : Finset (Fin r)) (b : Fin n) : Fin r → Fin m :=
      fun p => if p ∈ T then b' p b else a' p b
    (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
      ∏ T : Finset (Fin r), (2 : ℝ) ^ n * ψ (fun b => x₀ b (corner T b))) ^ 2 ≤
      if #(badBlocks a' b') < d then 0 else ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
  classical
  set Bad := badBlocks a' b'
  intro corner
  let U : Finset (Fin n × (Fin r → Fin m)) :=
    Finset.univ.filter fun q => q.1 ∉ Bad ∧ ∃ T : Finset (Fin r), corner T q.1 = q.2
  rw [expect_player0_eq_expect_prod ψ a' b']
  change (𝔼 rest : ↥Uᶜ → Bool, ∏ T : Finset (Fin r),
      𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
        ψ (glueBad Bad
          (fun b => rest ⟨(b.val, corner T b.val),
            mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT)) ^ 2 ≤ _
  split_ifs with hlt
  · rw [Finset.expect_eq_zero fun rest _ =>
      Finset.prod_eq_zero (mem_univ (∅ : Finset (Fin r)))
        ((expect_good_slice_props ψ horth Bad _).1 hlt)]
    simp
  · have hbound (rest : ↥Uᶜ → Bool) :
        |∏ T : Finset (Fin r),
          𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
            ψ (glueBad Bad
              (fun b => rest ⟨(b.val, corner T b.val),
                mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT)| ≤
          ((2 : ℝ) ^ #Bad) ^ (2 ^ r) := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ _T : Finset (Fin r), (2 : ℝ) ^ #Bad := by
            gcongr with T _
            simpa only [hl1, mul_one] using (expect_good_slice_props ψ horth Bad _).2
        _ = ((2 : ℝ) ^ #Bad) ^ (2 ^ r) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have havg :
        |𝔼 rest : ↥Uᶜ → Bool, ∏ T : Finset (Fin r),
          𝔼 yT : ↥Badᶜ → Bool, (2 : ℝ) ^ n *
            ψ (glueBad Bad
              (fun b => rest ⟨(b.val, corner T b.val),
                mem_compl.mpr fun hU => (mem_filter.mp hU).2.1 b.property⟩) yT)| ≤
          ((2 : ℝ) ^ #Bad) ^ (2 ^ r) := by
      rw [Fintype.expect_eq_sum_div_card, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card _))]
      refine (div_le_div_of_nonneg_right
        (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
      rw [← Fintype.expect_eq_sum_div_card]
      exact Finset.expect_le Finset.univ_nonempty fun rest _ => hbound rest
    have hsq := pow_le_pow_left₀ (abs_nonneg _) havg 2
    rw [sq_abs] at hsq
    calc _ ≤ (((2 : ℝ) ^ #Bad) ^ (2 ^ r)) ^ 2 := hsq
      _ = (2 : ℝ) ^ (#Bad * (2 ^ r * 2)) := by rw [← pow_mul, ← pow_mul]
      _ = ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #Bad := by rw [← pow_mul, pow_succ, mul_comm]

private theorem prod_cube_split_player0 {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (a₀ b₀ : Fin n → (Fin r → Fin m) → Bool) (a' b' : Fin r → Fin n → Fin m) :
    (∏ S : Finset (Fin (r + 1)),
      (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise
        ((disjSplitEquiv r n m).symm (b₀, b')) ((disjSplitEquiv r n m).symm (a₀, a'))))) =
    (∏ T : Finset (Fin r), (2 : ℝ) ^ n *
      ψ (fun b => a₀ b (fun p => if p ∈ T then b' p b else a' p b))) *
    (∏ T : Finset (Fin r), (2 : ℝ) ^ n *
      ψ (fun b => b₀ b (fun p => if p ∈ T then b' p b else a' p b))) := by
  classical
  let Φ (x : ∀ i, DisjInput r n m i) : ℝ := (2 : ℝ) ^ n * ψ (disjExtract x)
  let succEmb : Fin r ↪ Fin (r + 1) := ⟨Fin.succ, Fin.succ_injective r⟩
  let liftT : Finset (Fin r) → Finset (Fin (r + 1)) := fun T => T.map succEmb
  let P (flag : Bool) : Finset (Finset (Fin (r + 1))) :=
    Finset.univ.filter fun S => decide ((0 : Fin (r + 1)) ∈ S) = flag
  have huniv : (Finset.univ : Finset (Finset (Fin (r + 1)))) = P false ∪ P true := by
    ext S
    simp [P]
    tauto
  have hdisj : Disjoint (P false) (P true) := Finset.disjoint_left.mpr fun S h0 h1 =>
    Bool.false_ne_true ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
  have hside (flag : Bool) :
      ∏ S ∈ P flag,
          Φ (S.piecewise ((disjSplitEquiv r n m).symm (b₀, b'))
            ((disjSplitEquiv r n m).symm (a₀, a'))) =
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => (if flag then b₀ else a₀) b
            (fun p => if p ∈ T then b' p b else a' p b)) := by
    refine Finset.prod_bij (fun S _ => S.preimage Fin.succ (Fin.succ_injective r).injOn)
      (fun _ _ => mem_univ _)
      (fun S₁ h₁ S₂ h₂ hEq => by
        ext i
        induction i using Fin.cases with
        | zero =>
          exact decide_eq_decide.mp ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
        | succ p => simpa using Finset.ext_iff.mp hEq p)
      (fun T _ => ⟨if flag then insert 0 (liftT T) else liftT T,
        mem_filter.mpr ⟨mem_univ _, by cases flag <;> simp [liftT, succEmb]⟩,
        by ext p; cases flag <;> simp [liftT, succEmb]⟩)
      fun S hS => by
        have h0 : decide ((0 : Fin (r + 1)) ∈ S) = flag := (mem_filter.mp hS).2
        dsimp only [Φ]
        congr 2
        funext b
        simp only [disjExtract, Finset.piecewise]
        cases flag
        · have h0' : (0 : Fin (r + 1)) ∉ S := of_decide_eq_false h0
          simp only [h0', ↓reduceIte, Bool.false_eq_true,
            disjSplitEquiv_symm_zero, disjSplitEquiv_symm_succ]
          congr 1
          funext p
          by_cases hp : p.succ ∈ S <;> simp [hp]
        · have h0' : (0 : Fin (r + 1)) ∈ S := of_decide_eq_true h0
          simp only [h0', ↓reduceIte,
            disjSplitEquiv_symm_zero, disjSplitEquiv_symm_succ]
          congr 1
          funext p
          by_cases hp : p.succ ∈ S <;> simp [hp]
  change (∏ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))),
    Φ (S.piecewise ((disjSplitEquiv r n m).symm (b₀, b'))
      ((disjSplitEquiv r n m).symm (a₀, a')))) = _
  rw [huniv, Finset.prod_union hdisj, hside false, hside true]
  rfl

/-- Split the `(r + 1)`-party cube expectation of `Φ x = 2 ^ n * ψ (disjExtract x)` into the
expectation over pointer pairs `(a', b')` of the squared player-`0` expectation. -/
private theorem cubeExpectation_split_player0 {r n m : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
      ∏ S : Finset (Fin (r + 1)), (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise b a))) =
    𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => x₀ b (fun p => if p ∈ T then b' p b else a' p b))) ^ 2 := by
  classical
  let Φ (x : ∀ i, DisjInput r n m i) : ℝ := (2 : ℝ) ^ n * ψ (disjExtract x)
  have h1 :
      (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
        ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a)) =
      𝔼 p : (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m),
        𝔼 q : (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m),
          ∏ S : Finset (Fin (r + 1)),
            Φ (S.piecewise ((disjSplitEquiv r n m).symm q) ((disjSplitEquiv r n m).symm p)) := by
    rw [Fintype.expect_equiv (disjSplitEquiv r n m)
      (fun a => 𝔼 b, ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a))
      (fun p => 𝔼 q, ∏ S : Finset (Fin (r + 1)),
        Φ (S.piecewise ((disjSplitEquiv r n m).symm q) ((disjSplitEquiv r n m).symm p)))
      (fun a => by
        rw [Fintype.expect_equiv (disjSplitEquiv r n m)
          (fun b => ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a))
          (fun q => ∏ S : Finset (Fin (r + 1)),
            Φ (S.piecewise ((disjSplitEquiv r n m).symm q)
              ((disjSplitEquiv r n m).symm (disjSplitEquiv r n m a))))
          (fun b => by simp)])]
  change (𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
    ∏ S : Finset (Fin (r + 1)), Φ (S.piecewise b a)) = _
  rw [h1, Fintype.expect_prod_type]
  simp_rw [Fintype.expect_prod_type]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a' _ => ?_
  calc _ = 𝔼 b' : Fin r → Fin n → Fin m, 𝔼 a₀, 𝔼 b₀,
          ∏ S : Finset (Fin (r + 1)),
            Φ (S.piecewise ((disjSplitEquiv r n m).symm (b₀, b'))
              ((disjSplitEquiv r n m).symm (a₀, a'))) := by
        simp_rw [Finset.expect_comm (t := (Finset.univ : Finset (Fin r → Fin n → Fin m)))]
    _ = _ := by
        refine Finset.expect_congr rfl fun b' _ => ?_
        simp_rw [Φ, prod_cube_split_player0 ψ, sq]
        rw [Fintype.expect_mul_expect]

/-- Probability that two uniform pointers `u, v : Fin r → Fin m` agree at coordinate `p`
is `1 / m`. -/
private theorem expect_eq_coord_eq_inv {r m : ℕ} (hm : 1 ≤ m) (p : Fin r) :
    (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0) =
      1 / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hinner (u : Fin r → Fin m) :
      (𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0) = 1 / (m : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcnt : ∑ v : Fin r → Fin m, (if u p = v p then (1 : ℝ) else 0) =
        ((m : ℝ) ^ (r - 1)) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      let e : {v : Fin r → Fin m // u p = v p} ≃ ({q : Fin r // q ≠ p} → Fin m) :=
        { toFun := fun v q => v.val q.val
          invFun := fun f =>
            ⟨fun q => if hq : q = p then u p else f ⟨q, hq⟩, by simp⟩
          left_inv := fun ⟨v, hv⟩ => Subtype.ext <| funext fun q => by
            by_cases hq : q = p <;> simp_all
          right_inv := fun f => funext fun ⟨q, hq⟩ => by simp [hq] }
      have hc : #(Finset.univ.filter fun v : Fin r → Fin m => u p = v p) = m ^ (r - 1) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
        have hcard_ne : Fintype.card {q : Fin r // q ≠ p} = r - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        rw [hcard_ne]
      rw [hc, Nat.cast_pow]
    rw [hcnt]
    have hrc : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) p.isLt)
    have htot : (Fintype.card (Fin r → Fin m) : ℝ) = (m : ℝ) ^ (r - 1) * m := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [← pow_succ, Nat.sub_add_cancel hrc]
    rw [htot, div_mul_eq_div_div, div_self (pow_ne_zero _ hm_pos.ne')]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

/-- Exponential moment (Chernoff) bound for the number of bad blocks across `n` independent
pointer-pair draws. -/
private theorem chernoff_bad_blocks_le {r n m d : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α)
    (hge : (n : ℝ) * r * α ≤ (d : ℝ) * m) :
    (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
      ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1) ≤ (3 : ℝ) ^ d := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  -- Factor across the `n` independent blocks via `Equiv.piComm`.
  let swap : (Fin r → Fin n → Fin m) ≃ (Fin n → Fin r → Fin m) := Equiv.piComm _
  have hfac :
      (𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
        ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1) =
      (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if ∃ p : Fin r, u p = v p then α else 1) ^ n := by
    have h1 := Fintype.expect_equiv swap
      (fun a' : Fin r → Fin n → Fin m => 𝔼 b' : Fin r → Fin n → Fin m,
        ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1)
      (fun a'' : Fin n → Fin r → Fin m => 𝔼 b'' : Fin n → Fin r → Fin m,
        ∏ b : Fin n, if ∃ p : Fin r, a'' b p = b'' b p then α else 1)
      (fun a' => Fintype.expect_equiv swap
        (fun b' => ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then α else 1)
        (fun b'' => ∏ b : Fin n, if ∃ p : Fin r, a' p b = b'' b p then α else 1)
        (fun _ => rfl))
    have hprod_ex :
        (𝔼 a'' : Fin n → Fin r → Fin m, 𝔼 b'' : Fin n → Fin r → Fin m,
          ∏ b : Fin n, if ∃ p : Fin r, a'' b p = b'' b p then α else 1) =
        𝔼 ab : (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m),
          ∏ b : Fin n, if ∃ p : Fin r, ab.1 b p = ab.2 b p then α else 1 :=
      (Fintype.expect_prod_type (fun ab : (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m) =>
        ∏ b : Fin n, if ∃ p : Fin r, ab.1 b p = ab.2 b p then α else 1)).symm
    let pairEquiv :
        (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m) ≃
          (Fin n → (Fin r → Fin m) × (Fin r → Fin m)) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
    have h2 := Fintype.expect_equiv pairEquiv
      (fun ab : (Fin n → Fin r → Fin m) × (Fin n → Fin r → Fin m) =>
        ∏ b : Fin n, if ∃ p : Fin r, ab.1 b p = ab.2 b p then α else 1)
      (fun q : Fin n → (Fin r → Fin m) × (Fin r → Fin m) =>
        ∏ b : Fin n, if ∃ p : Fin r, (q b).1 p = (q b).2 p then α else 1)
      (fun _ => rfl)
    rw [h1, hprod_ex, h2, ← Fintype.prod_expect
      (fun (_ : Fin n) (uv : (Fin r → Fin m) × (Fin r → Fin m)) =>
        if ∃ p : Fin r, uv.1 p = uv.2 p then α else 1)]
    simp_rw [Fintype.expect_prod_type]
    simp [Finset.prod_const]
  rw [hfac]
  -- Bound the single-block expectation by `1 + α * r / m ≤ 1 + d / n ≤ exp (d / n)`.
  have hsingle :
      (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
        if ∃ p : Fin r, u p = v p then α else 1) ≤ Real.exp ((d : ℝ) / n) := by
    have hite (u v : Fin r → Fin m) :
        (if ∃ p : Fin r, u p = v p then α else 1) ≤
          1 + α * ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0 := by
      by_cases h : ∃ p : Fin r, u p = v p
      · obtain ⟨p₀, hp₀⟩ := h
        rw [ite_eq_left ⟨p₀, hp₀⟩]
        have hsum_ge : (1 : ℝ) ≤ ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun p : Fin r => if u p = v p then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) (mem_univ p₀)
          simpa [hp₀] using hmem
        nlinarith
      · rw [ite_eq_right h]
        have hsum_nn : 0 ≤ ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
        nlinarith
    have h1 :
        (𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
          if ∃ p : Fin r, u p = v p then α else 1) ≤
        1 + α * ∑ p : Fin r,
          𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0 := by
      calc _ ≤ 𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
              (1 + α * ∑ p : Fin r, if u p = v p then (1 : ℝ) else 0) :=
            Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => hite u v
        _ = 1 + α * ∑ p : Fin r,
              𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m, if u p = v p then (1 : ℝ) else 0 := by
            simp_rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
              ← Finset.mul_expect, Finset.expect_sum_comm]
    simp_rw [expect_eq_coord_eq_inv hm] at h1
    have h2 : 1 + α * ∑ _p : Fin r, (1 / (m : ℝ)) ≤ 1 + (d : ℝ) / n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv : α * ((r : ℝ) * (1 / (m : ℝ))) ≤ (d : ℝ) / n := by
        rw [le_div_iff₀ hn_pos]
        have : α * ((r : ℝ) * (1 / (m : ℝ))) * n = ((n : ℝ) * r * α) / m := by ring
        rw [this, div_le_iff₀ hm_pos]
        exact hge
      linarith
    exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp ((d : ℝ) / n)]))
  have hnn : 0 ≤ 𝔼 u : Fin r → Fin m, 𝔼 v : Fin r → Fin m,
      if ∃ p : Fin r, u p = v p then α else 1 :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> positivity
  calc _ ≤ (Real.exp ((d : ℝ) / n)) ^ n := pow_le_pow_left₀ hnn hsingle n
    _ = Real.exp ((n : ℝ) * ((d : ℝ) / n)) := (Real.exp_natCast_mul n _).symm
    _ = Real.exp d := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hn_ne]
    _ = (Real.exp 1) ^ d := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ (3 : ℝ) ^ d :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))) d

/-- **Chernoff cube-expectation bound for the `(r + 1)`-party disjointness pattern tensor**:
if `ψ` is orthogonal to degree `< d`, `∑ z, |ψ z| = 1`, `1 ≤ n`, `1 ≤ m`, and
`n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`, then the `(r + 1)`-party cube expectation of
`Φ x = 2 ^ n * ψ (disjExtract x)` is at most `(1 / 4) ^ d`. -/
private theorem cubeExpectation_disjPattern_le {r n m d : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m)
    (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) :
    𝔼 a : ∀ i, DisjInput r n m i, 𝔼 b : ∀ i, DisjInput r n m i,
        ∏ S : Finset (Fin (r + 1)),
          (2 : ℝ) ^ n * ψ (disjExtract (S.piecewise b a)) ≤
      (1 / 4 : ℝ) ^ d := by
  rw [cubeExpectation_split_player0]
  have hC_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (r + 1)) := one_le_pow₀ one_le_two
  have hα_ge : (1 : ℝ) ≤ 12 * (2 : ℝ) ^ (2 ^ (r + 1)) := by linarith
  have hgeR : (n : ℝ) * r * (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ≤ (d : ℝ) * m := by
    have h1 : n * r * (12 * 2 ^ (2 ^ (r + 1))) ≤ d * m := by
      linarith [show n * r * (12 * 2 ^ (2 ^ (r + 1))) = n * r * 12 * 2 ^ (2 ^ (r + 1)) by ring]
    cast_linarith
  have hpt (a' b' : Fin r → Fin n → Fin m) :
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool,
        ∏ T : Finset (Fin r), (2 : ℝ) ^ n *
          ψ (fun b => x₀ b (fun p => if p ∈ T then b' p b else a' p b))) ^ 2 ≤
      (12 : ℝ)⁻¹ ^ d *
        ∏ b : Fin n, if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 := by
    have h1 := sq_expect_player0_le (d := d) ψ horth hl1 a' b'
    have hprod :
        (∏ b : Fin n,
          if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1) =
        (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    rw [hprod]
    refine h1.trans ?_
    split_ifs with hlt
    · positivity
    · push Not at hlt
      have h12 : (12 : ℝ) ^ d ≤ (12 : ℝ) ^ #(badBlocks a' b') :=
        pow_le_pow_right₀ (by norm_num) hlt
      have hCeq : (2 : ℝ) ^ (2 ^ (r + 1)) = (12 : ℝ)⁻¹ * (12 * (2 : ℝ) ^ (2 ^ (r + 1))) := by
        ring
      calc ((2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b')
          = (12 : ℝ)⁻¹ ^ #(badBlocks a' b') *
              (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
            rw [← mul_pow, ← hCeq]
        _ ≤ (12 : ℝ)⁻¹ ^ d * (12 * (2 : ℝ) ^ (2 ^ (r + 1))) ^ #(badBlocks a' b') := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [inv_pow, inv_pow]
            exact inv_anti₀ (by positivity) h12
  have hch := chernoff_bad_blocks_le hn hm hα_ge hgeR
  calc _ ≤ 𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
            (12 : ℝ)⁻¹ ^ d *
              ∏ b : Fin n,
                if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 :=
        Finset.expect_le_expect fun a' _ => Finset.expect_le_expect fun b' _ => hpt a' b'
    _ = (12 : ℝ)⁻¹ ^ d * 𝔼 a' : Fin r → Fin n → Fin m, 𝔼 b' : Fin r → Fin n → Fin m,
          ∏ b : Fin n,
            if ∃ p : Fin r, a' p b = b' p b then 12 * (2 : ℝ) ^ (2 ^ (r + 1)) else 1 := by
        simp_rw [← Finset.mul_expect]
    _ ≤ (12 : ℝ)⁻¹ ^ d * (3 : ℝ) ^ d := mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (1 / 4 : ℝ) ^ d := by
        rw [← mul_pow]
        norm_num

/-- Under the uniform distribution on `DisjInput r n m`, the extracted `n`-bit vector
`disjExtract x` is uniformly distributed on `Fin n → Bool`. -/
theorem expect_disjExtract {r n m : ℕ} (hm : 1 ≤ m) (g : (Fin n → Bool) → ℝ) :
    𝔼 x : ∀ i, DisjInput r n m i, g (disjExtract x) = 𝔼 z : Fin n → Bool, g z := by
  classical
  have h1 := Fintype.expect_equiv (disjSplitEquiv r n m)
    (fun x : ∀ i, DisjInput r n m i => g (disjExtract x))
    (fun p : (Fin n → (Fin r → Fin m) → Bool) × (Fin r → Fin n → Fin m) =>
      g (fun b => p.1 b (fun q => p.2 q b)))
    (fun _ => rfl)
  rw [h1, Fintype.expect_prod_type, Finset.expect_comm]
  have hinner (v : Fin r → Fin n → Fin m) :
      (𝔼 x₀ : Fin n → (Fin r → Fin m) → Bool, g (fun b => x₀ b (fun q => v q b))) =
        𝔼 z : Fin n → Bool, g z := by
    let ev : (Fin n → (Fin r → Fin m) → Bool) ≃
        (Fin n → Bool) × (∀ b : Fin n, {t : Fin r → Fin m // t ≠ fun q => v q b} → Bool) :=
      { toFun := fun x₀ => (fun b => x₀ b (fun q => v q b), fun b t => x₀ b t.val)
        invFun := fun p b t => if ht : t = fun q => v q b then p.1 b else p.2 b ⟨t, ht⟩
        left_inv := fun x₀ => funext fun b => funext fun t => by
          by_cases ht : t = fun q => v q b
          · subst ht
            simp
          · simp [ht]
        right_inv := fun ⟨z, rest⟩ => Prod.ext (funext fun b => by simp)
          (funext fun b => funext fun ⟨t, ht⟩ => by simp [ht]) }
    have hev := Fintype.expect_equiv ev
      (fun x₀ : Fin n → (Fin r → Fin m) → Bool => g (fun b => x₀ b (fun q => v q b)))
      (fun p => g p.1) (fun _ => rfl)
    rw [hev, Fintype.expect_prod_type]
    simp [Finset.expect_const]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  simp_rw [hinner]
  exact Finset.expect_const Finset.univ_nonempty _

/-- Cylinder-intersection cube-norm bound on the `(r + 1)`-party disjointness pattern tensor:
lifting a degree-`< d` orthogonal dual polynomial `ψ` with `∑ z, |ψ z| = 1` to
`Φ x = 2 ^ n * ψ (disjExtract x)` bounds the `2 ^ (r + 1)`-th power of every cylinder-intersection
average by `(1 / 4) ^ d` whenever `n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m`. -/
theorem abs_sum_cylinderIntersection_disjPattern_le {r n m d : ℕ}
    (hm : 1 ≤ m)
    (hm_ge : n * r * 12 * 2 ^ (2 ^ (r + 1)) ≤ d * m)
    (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (φ : ∀ i, View (DisjInput r n m) i → Bool) :
    (|(∑ x with x ∈ cylinderIntersection φ, (2 : ℝ) ^ n * ψ (disjExtract x)) /
      (Fintype.card (∀ i, DisjInput r n m i) : ℝ)|) ^ (2 ^ (r + 1)) ≤ (1 / 4 : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hcard : Fintype.card (∀ i, DisjInput r 0 m i) = 1 := by
        rw [Fintype.card_congr (disjSplitEquiv r 0 m)]
        simp
      have hsum : |∑ x with x ∈ cylinderIntersection φ, (2 : ℝ) ^ 0 * ψ (disjExtract x)| ≤ 1 := by
        calc _ ≤ ∑ x with x ∈ cylinderIntersection φ, |(2 : ℝ) ^ 0 * ψ (disjExtract x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : ∀ i, DisjInput r 0 m i, |ψ (disjExtract x)| := by
              simp only [pow_zero, one_mul]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => abs_nonneg _
          _ = 1 := by
              have h1 := expect_disjExtract (r := r) (n := 0) hm (fun z => |ψ z|)
              simp only [Fintype.expect_eq_sum_div_card, hcard, hl1, Fintype.card_fun,
                Fintype.card_fin, pow_zero, Nat.cast_one, div_one] at h1
              exact h1
      rw [hcard, Nat.cast_one, div_one, pow_zero]
      exact pow_le_one₀ (abs_nonneg _) hsum
    · have hψ : ∀ z, ψ z = 0 := fun z => by
        rw [← sum_fourierCoeff_mul_chi ψ z]
        exact Finset.sum_eq_zero fun S _ => by
          rw [horth S (by simpa [Finset.eq_empty_of_isEmpty S] using hd), zero_mul]
      simp only [hψ, mul_zero, Finset.sum_const_zero, zero_div, abs_zero,
        zero_pow (by positivity : 2 ^ (r + 1) ≠ 0)]
      positivity
  · simpa only [Fintype.card_fin] using
      (abs_sum_cylinderIntersection_div_card_pow_le
        (fun x => (2 : ℝ) ^ n * ψ (disjExtract x)) φ).trans
        (cubeExpectation_disjPattern_le hn hm hm_ge ψ horth hl1)

end Cslib.Communication.NOF
