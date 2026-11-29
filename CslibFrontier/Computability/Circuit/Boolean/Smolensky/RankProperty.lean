/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.ConstDepth
public import CslibFrontier.Computability.Circuit.Boolean.Razborov.MiddleSlice
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic

/-!
# The $\mathbb{F}_p$-Rank Natural Property Against Constant-Depth Modular Circuits

Generalizes the $\mathbb{F}_2$-rank natural property over `ZMod 2` to **every prime $p$** over
`ZMod p`, together with an executable Gauss–Jordan rank algorithm modulo $p$:

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.zeroSumMatrixMod`: the `C(|ι|, a) × C(|ι|, a)` signed
  zero-sum matrix over `ZMod p` with `(I, J)` entry
  `∑_{x : x|_{I ∪ J} = 0} (-1)^{weight x} * h x`.
* `Cslib.Circuits.Boolean.Smolensky.rankTestMod`: the $\mathbb{F}_p$-rank property at
  level `a`, requiring `C(n, a) ≤ 2 * rank(zeroSumMatrixMod p a (bitVal (ZMod p) ∘ f))`.
* `Cslib.Circuits.Boolean.Smolensky.rankPropertyMod`: `rankTestMod` evaluated at
  `sliceLevel n`.
* `Cslib.Circuits.Boolean.Smolensky.gjRank`: executable Gauss–Jordan rank algorithm for
  square matrices over `ZMod p`.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.two_pow_two_pow_le_two_mul_ncard_rankTestMod`:
  largeness (`≥ 1/2`) of `rankTestMod p n a` for every prime `p`.
* `Cslib.Circuits.Boolean.Smolensky.rankMod_mul_two_pow_le_size`: Smolensky usefulness
  size–rank bound against constant-depth circuits with `MOD_p` gates.
* `Cslib.Circuits.Boolean.Smolensky.isUseful_constDepthMod_rankPropertyMod`:
  usefulness of `rankPropertyMod p` against polynomial-size constant-depth `MOD_p` circuits.
* `Cslib.Circuits.Boolean.Smolensky.gjRank_eq_rank`: exact correctness of `gjRank p`.
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.Razborov Cslib.Circuits.Boolean.NaturalProof
  Turing.MultiTapeTM Filter
open scoped BigOperators

/-! ### The signed zero-sum matrix over `ZMod p` -/

section MatrixMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **signed zero-sum matrix** of `h : (ι → Bool) → ZMod p` at level `a`: rows and columns
are the `a`-subsets of `ι`, and entry `(I, J)` is
`∑_{x : x|_{I ∪ J} = 0} (-1)^{weight x} * h x`. -/
@[expose] def zeroSumMatrixMod (p : ℕ) (a : ℕ) (h : (ι → Bool) → ZMod p) :
    Matrix {I : Finset ι // #I = a} {I : Finset ι // #I = a} (ZMod p) :=
  Matrix.of fun I J =>
    ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, (-1 : ZMod p) ^ weight x * h x

theorem zeroSumMatrixMod_apply (p a : ℕ) (h : (ι → Bool) → ZMod p) (I J) :
    zeroSumMatrixMod p a h I J =
      ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, (-1 : ZMod p) ^ weight x * h x := by
  unfold zeroSumMatrixMod; rfl

/-- Relation to the subset Möbius transform:
`zeroSumMatrixMod p a h I J = (-1)^{|(I ∪ J)ᶜ|} * subsetMobius h (I ∪ J)ᶜ`. -/
theorem zeroSumMatrixMod_eq_sign_mul_subsetMobius (p a : ℕ) (h : (ι → Bool) → ZMod p) (I J) :
    zeroSumMatrixMod p a h I J =
      (-1 : ZMod p) ^ #(I.val ∪ J.val)ᶜ *
        subsetMobius (fun T => h fun i => decide (i ∈ T)) (I.val ∪ J.val)ᶜ := by
  rw [zeroSumMatrixMod_apply, subsetMobius, mul_sum]
  refine (sum_nbij' (fun x => univ.filter fun i => x i = true) (fun T i => decide (i ∈ T))
    ?_ ?_ ?_ ?_ ?_)
  · intro x hx
    exact mem_powerset.mpr fun i hi => mem_compl.mpr fun hiIJ =>
      Bool.false_ne_true (((mem_filter.mp hx).2 i hiIJ).symm.trans (mem_filter.mp hi).2)
  · intro T hT
    exact mem_filter.mpr ⟨mem_univ _, fun i hiIJ =>
      decide_eq_false fun hiT => (mem_compl.mp (mem_powerset.mp hT hiT)) hiIJ⟩
  · intro x _; funext i; simp
  · intro T _; ext i; simp
  · intro x hx
    set S := (I.val ∪ J.val)ᶜ
    set T := univ.filter fun i => x i = true
    have hTS : T ⊆ S := fun i hi => mem_compl.mpr fun hiIJ =>
      Bool.false_ne_true (((mem_filter.mp hx).2 i hiIJ).symm.trans (mem_filter.mp hi).2)
    have hcard_le : #T ≤ #S := card_le_card hTS
    have hsign : (-1 : ZMod p) ^ #S * (-1 : ZMod p) ^ (#S - #T) = (-1 : ZMod p) ^ #T := by
      have hdecomp : #S = (#S - #T) + #T := (Nat.sub_add_cancel hcard_le).symm
      calc (-1 : ZMod p) ^ #S * (-1 : ZMod p) ^ (#S - #T)
          = (-1 : ZMod p) ^ ((#S - #T) + #T) * (-1 : ZMod p) ^ (#S - #T) := by rw [← hdecomp]
        _ = ((-1 : ZMod p) ^ (#S - #T) * (-1 : ZMod p) ^ (#S - #T)) * (-1 : ZMod p) ^ #T := by
            rw [pow_add]; ring
        _ = ((-1 : ZMod p) * (-1 : ZMod p)) ^ (#S - #T) * (-1 : ZMod p) ^ #T := by rw [← mul_pow]
        _ = (-1 : ZMod p) ^ #T := by simp
    have hfx : (fun i => decide (i ∈ T)) = x := funext fun i => by simp [T]
    have hwt : weight x = #T := rfl
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, hsign, hfx, hwt]

theorem zeroSumMatrixMod_sub (p a : ℕ) (g h : (ι → Bool) → ZMod p) :
    zeroSumMatrixMod p a (g - h) = zeroSumMatrixMod p a g - zeroSumMatrixMod p a h := by
  ext I J
  simp only [zeroSumMatrixMod_apply, Pi.sub_apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

/-- Low-degree functions over `ZMod p` have zero matrix whenever `D + 2 * a < |ι|`. -/
theorem zeroSumMatrixMod_eq_zero_of_mem_lowDegree {p a D : ℕ} {h : (ι → Bool) → ZMod p}
    (hh : h ∈ lowDegree (ZMod p) ι D) (hD : D + 2 * a < Fintype.card ι) :
    zeroSumMatrixMod p a h = 0 := by
  ext I J
  rw [zeroSumMatrixMod_eq_sign_mul_subsetMobius, Matrix.zero_apply]
  have hIJ : #(I.val ∪ J.val) ≤ 2 * a :=
    (card_union_le _ _).trans (by rw [I.property, J.property, two_mul])
  rw [subsetMobius_eq_zero_of_mem_lowDegree hh (by rw [card_compl]; omega), mul_zero]

/-- Support rank bound: over any field `ZMod p`, if `h` vanishes off `E`, then
`(zeroSumMatrixMod p a h).rank ≤ #E`. -/
theorem rank_zeroSumMatrixMod_le_card {p a : ℕ} [Fact p.Prime] {h : (ι → Bool) → ZMod p}
    {E : Finset (ι → Bool)} (hE : ∀ x ∉ E, h x = 0) :
    (zeroSumMatrixMod p a h).rank ≤ #E := by
  let U : Matrix {I : Finset ι // #I = a} E (ZMod p) :=
    Matrix.of fun I x => if ∀ i ∈ I.val, x.val i = false then 1 else 0
  let V : Matrix E {I : Finset ι // #I = a} (ZMod p) :=
    Matrix.of fun x J =>
      if ∀ i ∈ J.val, x.val i = false then (-1 : ZMod p) ^ weight x.val * h x.val else 0
  have hUV : zeroSumMatrixMod p a h = U * V := by
    ext I J
    have hterm : ∀ x : E, U I x * V x J =
        if ∀ i ∈ I.val ∪ J.val, x.val i = false then (-1 : ZMod p) ^ weight x.val *
          h x.val else 0 := by
      intro x
      simp only [U, V, Matrix.of_apply, forall_mem_union]
      split_ifs <;> simp_all
    rw [zeroSumMatrixMod_apply, Matrix.mul_apply, sum_filter, Fintype.sum_congr _ _ hterm,
      sum_coe_sort E fun x => if ∀ i ∈ I.val ∪ J.val, x i = false then
        (-1 : ZMod p) ^ weight x * h x else 0]
    exact (sum_subset (subset_univ E) fun x _ hx => by rw [hE x hx, mul_zero, ite_self]).symm
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans_eq
    (Fintype.card_coe E))

end MatrixMod

/-! ### The $\mathbb{F}_p$-rank test: largeness `≥ 1/2` and Smolensky usefulness -/

variable {n : ℕ}

/-- The $\mathbb{F}_p$-rank test at level `a`: `f : BooleanFunction n` passes when the rank
of `zeroSumMatrixMod p a (bitVal (ZMod p) ∘ f)` is at least `C(n, a) / 2`. -/
@[expose] def rankTestMod (p : ℕ) [Fact p.Prime] (n a : ℕ) : Set (BooleanFunction n) :=
  {f | n.choose a ≤ 2 * (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank}

theorem mem_rankTestMod {p : ℕ} [Fact p.Prime] {a : ℕ} {f : BooleanFunction n} :
    f ∈ rankTestMod p n a ↔
      n.choose a ≤ 2 * (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank :=
  Iff.rfl

private theorem rank_one_finsetLenMod (p : ℕ) [Fact p.Prime] (n a : ℕ) :
    (1 : Matrix {I : Finset (Fin n) // #I = a} {I : Finset (Fin n) // #I = a} (ZMod p)).rank =
      n.choose a := by
  rw [Matrix.rank_one, Fintype.card_finset_len, Fintype.card_fin]

/-- Largeness of the $\mathbb{F}_p$-rank test for every prime `p`: at least half of all
`n`-bit Boolean functions pass `rankTestMod p n a`. -/
theorem two_pow_two_pow_le_two_mul_ncard_rankTestMod (p : ℕ) [Fact p.Prime] (n a : ℕ) :
    2 ^ 2 ^ n ≤ 2 * (rankTestMod p n a).ncard := by
  set g : BooleanFunction n := exactWeight (n - a)
  set φ : BooleanFunction n → BooleanFunction n := fun f x => f x ^^ g x
  have hφ : Function.Involutive φ := fun f => funext fun x => by
    simp only [φ, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hcover (f : BooleanFunction n) : f ∈ rankTestMod p n a ∨ φ f ∈ rankTestMod p n a := by
    let D := zeroSumMatrixMod p a (fun x => bitVal (ZMod p) (f x)) -
      zeroSumMatrixMod p a (fun x => bitVal (ZMod p) (φ f x))
    have hD_sub : D =
      zeroSumMatrixMod p a (fun x => bitVal (ZMod p) (f x) - bitVal (ZMod p) (φ f x)) :=
      (zeroSumMatrixMod_sub p a _ _).symm
    have hkey : ∀ (I J : {I : Finset (Fin n) // #I = a}) (x : BitString n),
        ((∀ i ∈ I.val ∪ J.val, x i = false) ∧ weight x = n - a) ↔
          I = J ∧ x = fun i => decide (i ∉ I.val) := by
      intro I J x
      constructor
      · rintro ⟨hx, hw⟩
        set S := univ.filter fun i => x i = false
        have hSw : #S = n - weight x := by
          simpa using card_filter_eq_false_eq_card_sub_weight x
        have hwle : weight x ≤ n := by simpa using weight_le x
        have haI : a ≤ n := I.property ▸ (by simpa using card_le_univ I.val)
        have hS : #S = a := by omega
        have hI : I.val = S := eq_of_subset_of_card_le
          (fun i hi =>
            mem_filter.mpr ⟨mem_univ i, hx i (mem_union_left _ hi)⟩) (by rw [hS, I.property])
        have hJ : J.val = S := eq_of_subset_of_card_le
          (fun i hi =>
            mem_filter.mpr ⟨mem_univ i, hx i (mem_union_right _ hi)⟩) (by rw [hS, J.property])
        refine ⟨Subtype.ext (hI.trans hJ.symm), funext fun i => ?_⟩
        rw [hI]; cases hxi : x i <;> simp [S, hxi]
      · rintro ⟨rfl, rfl⟩
        refine ⟨fun i hi => by simpa using hi, ?_⟩
        have hfalse : (univ.filter fun i => decide (i ∉ I.val) = false) = I.val := by ext; simp
        have h1 : #(univ.filter fun i => decide (i ∉ I.val) = false) =
          n - weight (fun i => decide (i ∉ I.val)) := by
          simpa using card_filter_eq_false_eq_card_sub_weight fun i => decide (i ∉ I.val)
        have h2 : weight (fun i => decide (i ∉ I.val)) ≤ n := by
          simpa using weight_le fun i => decide (i ∉ I.val)
        rw [hfalse, I.property] at h1
        omega
    have hD_diag : ∀ I J, D I J = if I = J then
        (-1 : ZMod p) ^ (n - a) * (if f (fun i => decide (i ∉ I.val)) then 1 else -1) else 0 := by
      intro I J
      rw [hD_sub, zeroSumMatrixMod_apply]
      rcases eq_or_ne I J with rfl | hIJ
      · simp only [↓reduceIte]
        let xI : BitString n := fun i => decide (i ∉ I.val)
        have hxI := (hkey I I xI).mpr ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single xI]
        · rw [hxI.2]
          congr 1
          have hgI : g xI = true := exactWeight_eq_true_iff.mpr hxI.2
          cases hfx : f xI <;> simp [φ, hgI, hfx]
        · intro x hx hne
          have hx0 : ∀ i ∈ I.val ∪ I.val, x i = false := by
            simpa only [mem_filter, mem_univ, true_and] using hx
          have hgw : g x = false := by
            rw [Bool.eq_false_iff, ne_eq, exactWeight_eq_true_iff]
            intro hw
            exact hne ((hkey I I x).mp ⟨hx0, hw⟩).2
          simp [φ, hgw]
        · intro hnot
          exact absurd (by simpa only [mem_filter, mem_univ, true_and] using hxI.1) hnot
      · simp only [hIJ, ↓reduceIte]
        exact sum_eq_zero fun x hx => by
          have hx0 : ∀ i ∈ I.val ∪ J.val, x i = false := by
            simpa only [mem_filter, mem_univ, true_and] using hx
          have hgw : g x = false := by
            rw [Bool.eq_false_iff, ne_eq, exactWeight_eq_true_iff]
            intro hw
            exact hIJ ((hkey I J x).mp ⟨hx0, hw⟩).1
          simp [φ, hgw]
    have hD_sq : D * D = 1 := by
      ext I J
      rw [Matrix.mul_apply, Finset.sum_eq_single I]
      · rw [hD_diag I I, hD_diag I J]
        simp only [↓reduceIte]
        rcases eq_or_ne I J with rfl | hIJ
        · simp only [↓reduceIte, Matrix.one_apply_eq]
          cases f (fun i => decide (i ∉ I.val)) <;> simp [← mul_pow]
        · simp only [hIJ, ↓reduceIte, Matrix.one_apply_ne hIJ, mul_zero]
      · intro K _ hKI
        rw [hD_diag I K]
        simp only [hKI.symm, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ I) h
    have hrank_full : n.choose a ≤ D.rank := by
      rw [← rank_one_finsetLenMod p n a, ← hD_sq]
      exact Matrix.rank_mul_le_left D D
    have hsub_le : D.rank ≤
        (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank +
        (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (φ f x)).rank :=
      Matrix.rank_sub_le _ _
    simp only [mem_rankTestMod]; omega
  have hcard := (Set.ncard_le_ncard
    (show (Set.univ : Set (BooleanFunction n)) ⊆ rankTestMod p n a ∪ φ ⁻¹' rankTestMod p n a from
      fun f _ => hcover f) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← hφ.image_eq_preimage_symm,
    Set.ncard_image_of_injective _ hφ.injective] at hcard
  omega

/-- Usefulness of `rankTestMod p` against constant-depth `MOD_p` circuits: via Smolensky
approximation over `ZMod p`, if a depth-`d` circuit computes `f` and
`((p - 1) * ℓ)^d + 2 * a < n`, then `rank(M(f)) * 2^ℓ ≤ C.size * 2^n`. -/
theorem rankMod_mul_two_pow_le_size {p : ℕ} [Fact p.Prime] {f : BooleanFunction n}
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) {ℓ a : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ((p - 1) * ℓ) ^ C.depth + 2 * a < n) :
    (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank * 2 ^ ℓ ≤ C.size * 2 ^ n := by
  classical
  obtain ⟨Q, hQ, herr⟩ :=
    Cslib.Circuits.Boolean.Smolensky.exists_lowDegree_approx (R := ZMod p) (p := p) hℓ C
  have heval : ∀ x, C.eval (Unbounded.extInterpretation (modGate p)) x 0 = f x := fun x =>
    congrFun (hC x) 0
  simp only [heval] at herr
  set E := univ.filter fun x => Q x ≠ bitVal (ZMod p) (f x)
  have hsub := zeroSumMatrixMod_sub p a (fun x => bitVal (ZMod p) (f x)) Q
  rw [zeroSumMatrixMod_eq_zero_of_mem_lowDegree hQ (by rwa [Fintype.card_fin]), sub_zero] at hsub
  refine (Nat.mul_le_mul_right _
    (hsub ▸ rank_zeroSumMatrixMod_le_card (E := E) fun x hx => ?_)).trans herr
  simp only [E, mem_filter, mem_univ, true_and, not_not] at hx
  rw [Pi.sub_apply, hx, sub_self]

/-- Size–depth tradeoff for `rankTestMod p` at level `⌈n/2⌉ - s`. -/
theorem two_mul_two_pow_le_size_of_mem_rankTestMod {p : ℕ} [Fact p.Prime] {f : BooleanFunction n}
    {s : ℕ} (hs : 1 ≤ s) (h : 100 * s ^ 2 ≤ n + 1) (hf : f ∈ rankTestMod p n ((n + 1) / 2 - s))
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ((p - 1) * ℓ) ^ C.depth + 2 ≤ 2 * s) : 2 * 2 ^ ℓ ≤ 5 * (n + 1) * C.size := by
  set a := (n + 1) / 2 - s with ha_def
  have hs2 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  set r := (zeroSumMatrixMod p a fun x => bitVal (ZMod p) (f x)).rank
  have hr : r * 2 ^ ℓ ≤ C.size * 2 ^ n := rankMod_mul_two_pow_le_size hC hℓ (by omega)
  have hb := four_mul_two_pow_le_mul_choose_sub hs h
  rw [← ha_def] at hb
  have hf' : n.choose a ≤ 2 * r := mem_rankTestMod.mp hf
  have key : 2 * 2 ^ n * (2 * 2 ^ ℓ) ≤ 2 * 2 ^ n * (5 * (n + 1) * C.size) := by
    calc 2 * 2 ^ n * (2 * 2 ^ ℓ) = 4 * 2 ^ n * 2 ^ ℓ := by ring
      _ ≤ 5 * (n + 1) * n.choose a * 2 ^ ℓ := Nat.mul_le_mul_right _ hb
      _ ≤ 5 * (n + 1) * (2 * r) * 2 ^ ℓ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf')
      _ = 2 * (5 * (n + 1)) * (r * 2 ^ ℓ) := by ring
      _ ≤ 2 * (5 * (n + 1)) * (C.size * 2 ^ n) := Nat.mul_le_mul_left _ hr
      _ = 2 * 2 ^ n * (5 * (n + 1) * C.size) := by ring
  exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- Size–depth tradeoff at `sliceLevel m = ⌈m/2⌉ - ⌊√(m+1)⌋ / 10`. -/
theorem two_mul_two_pow_le_size_of_mem_rankTestMod_sliceLevel {p : ℕ} [Fact p.Prime] {m d ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hm : 100 * (((p - 1) * ℓ) ^ d + 1) ^ 2 ≤ m + 1) {f : BooleanFunction m}
    (hf : f ∈ rankTestMod p m (sliceLevel m)) {C : Circuit Unbounded.extSignature m 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) (hCd : C.depth ≤ d) :
    2 * 2 ^ ℓ ≤ 5 * (m + 1) * C.size := by
  have hp := (Fact.out : p.Prime).two_le
  set g := Nat.sqrt (m + 1) / 10
  have h10 : 10 * g ≤ Nat.sqrt (m + 1) := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ 10
  have hsq : 100 * g ^ 2 ≤ m + 1 :=
    calc 100 * g ^ 2 = (10 * g) ^ 2 := by ring
      _ ≤ Nat.sqrt (m + 1) ^ 2 := Nat.pow_le_pow_left h10 2
      _ ≤ m + 1 := Nat.sqrt_le' (m + 1)
  have hgap : ((p - 1) * ℓ) ^ d + 1 ≤ g := by
    have h1 : 10 * (((p - 1) * ℓ) ^ d + 1) ≤ Nat.sqrt (m + 1) :=
      Nat.le_sqrt'.mpr (by rw [show (10 * (((p - 1) * ℓ) ^ d + 1)) ^ 2 =
        100 * (((p - 1) * ℓ) ^ d + 1) ^ 2 by ring]; exact hm)
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hbase : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  have hdepth : ((p - 1) * ℓ) ^ C.depth ≤ ((p - 1) * ℓ) ^ d := Nat.pow_le_pow_right hbase hCd
  rw [sliceLevel_eq] at hf
  exact two_mul_two_pow_le_size_of_mem_rankTestMod (by omega) hsq hf hC hℓ (by omega)

/-- The $\mathbb{F}_p$-rank property at `sliceLevel`. -/
@[expose] def rankPropertyMod (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (BooleanFunction n) :=
  rankTestMod p n (sliceLevel n)

/-- Exponent parameter for `rankLengthMod`. -/
@[expose] def rankExponentMod (p d x : ℕ) : ℕ :=
  Nat.log 2 x + 4 * d * (Nat.log 2 p + 2) + 8

/-- Explicit polylogarithmic input length `rankLengthMod p d x` at which `rankPropertyMod p`
rejects every constant-depth `MOD_p` circuit of depth `≤ d` and size `≤ 2^x`. -/
@[expose] def rankLengthMod (p d x : ℕ) : ℕ :=
  100 * (((p - 1) * 2 ^ rankExponentMod p d x) ^ d + 1) ^ 2

private theorem rankLengthMod_beats_size {p : ℕ} [Fact p.Prime] (d x : ℕ) :
    5 * (rankLengthMod p d x + 1) * 2 ^ x < 2 * 2 ^ (2 ^ rankExponentMod p d x) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set e := rankExponentMod p d x
  have hp_pow : p - 1 ≤ 2 ^ (Nat.log 2 p + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p; omega
  have hw_le : ((p - 1) * 2 ^ e) ^ d ≤ 2 ^ (d * (Nat.log 2 p + 1 + e)) := by
    calc ((p - 1) * 2 ^ e) ^ d
        ≤ (2 ^ (Nat.log 2 p + 1) * 2 ^ e) ^ d := by gcongr
      _ = (2 ^ (Nat.log 2 p + 1 + e)) ^ d := by rw [← pow_add]
      _ = 2 ^ (d * (Nat.log 2 p + 1 + e)) := by rw [← pow_mul, mul_comm]
  have h100 : 100 * (((p - 1) * 2 ^ e) ^ d + 1) ^ 2 + 1 ≤
      401 * 2 ^ (2 * d * (Nat.log 2 p + 1 + e)) := by
    set w := ((p - 1) * 2 ^ e) ^ d
    have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.two_pow_pos e))
    have h1 : 100 * (w + 1) ^ 2 + 1 ≤ 401 * (w * w) := by nlinarith
    have h2 : w * w ≤ 2 ^ (2 * d * (Nat.log 2 p + 1 + e)) := by
      calc w * w ≤ 2 ^ (d * (Nat.log 2 p + 1 + e)) * 2 ^ (d * (Nat.log 2 p + 1 + e)) :=
            Nat.mul_le_mul hw_le hw_le
        _ = 2 ^ (2 * d * (Nat.log 2 p + 1 + e)) := by rw [← pow_add]; congr 1; ring
    exact h1.trans (Nat.mul_le_mul_left 401 h2)
  have hexp : 10 + 2 * d * (Nat.log 2 p + 1 + e) + x ≤ 2 ^ e := by
    set g := Nat.log 2 x
    set lp := Nat.log 2 p
    have hx : x < 2 ^ (g + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have hg : g + 1 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self.le
    have hdl : 2 * d * (lp + 2) < 2 ^ (2 * d * (lp + 2)) := Nat.lt_two_pow_self
    have he_def : e = (g + 1) + 2 * d * (lp + 2) + 2 * d * (lp + 2) + 7 := by
      dsimp only [e, rankExponentMod, g, lp]; ring
    have h2e : 2 ^ e = 128 * 2 ^ (g + 1) * (2 ^ (2 * d * (lp + 2)) * 2 ^ (2 * d * (lp + 2))) := by
      rw [he_def, pow_add, pow_add, pow_add]; norm_num; ring
    set A := 2 ^ (g + 1)
    set B := 2 ^ (2 * d * (lp + 2))
    have hA : 1 ≤ A := Nat.one_le_two_pow
    have hB : 1 ≤ B := Nat.one_le_two_pow
    have h2dB : 2 * d ≤ B := by
      have : 2 * d ≤ 2 * d * (lp + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hterm1 : 2 * d * (g + 1) ≤ A * (B * B) := by
      have h1 : 2 * d * (g + 1) ≤ B * A := Nat.mul_le_mul h2dB hg
      have h2 : B * A ≤ A * (B * B) := by
        calc B * A = A * B := mul_comm _ _
          _ ≤ A * (B * B) := Nat.mul_le_mul_left A (Nat.le_mul_self B)
      omega
    have hterm2 : 2 * d * (lp + 1) ≤ A * (B * B) := by
      have h1 : 2 * d * (lp + 1) ≤ B := by
        have : 2 * d * (lp + 1) ≤ 2 * d * (lp + 2) := by gcongr; omega
        omega
      have h2 : B ≤ A * (B * B) := by
        calc B ≤ B * B := Nat.le_mul_self B
          _ ≤ A * (B * B) := Nat.le_mul_of_pos_left _ hA
      omega
    have hterm3 : 2 * d * (4 * d * (lp + 2)) ≤ 2 * (A * (B * B)) := by
      have h1 : 2 * d * (4 * d * (lp + 2)) = 2 * ((2 * d) * (2 * d * (lp + 2))) := by ring
      have h2 : (2 * d) * (2 * d * (lp + 2)) ≤ B * B := Nat.mul_le_mul h2dB hdl.le
      have h3 : B * B ≤ A * (B * B) := Nat.le_mul_of_pos_left _ hA
      omega
    have hterm4 : 2 * d * 7 ≤ 7 * (A * (B * B)) := by
      have h1 : B ≤ A * (B * B) := (Nat.le_mul_self B).trans (Nat.le_mul_of_pos_left _ hA)
      omega
    have hterm5 : 10 + x ≤ 11 * (A * (B * B)) := by
      have h1 : 1 ≤ A * (B * B) := Nat.mul_pos hA (Nat.mul_pos hB hB)
      have h2 : A ≤ A * (B * B) := Nat.le_mul_of_pos_right A (Nat.mul_pos hB hB)
      omega
    have hsum : 10 + 2 * d * (lp + 1 + e) + x =
        (10 + x) + 2 * d * (g + 1) + 2 * d * (lp + 1) + 2 * d * (4 * d * (lp + 2)) + 2 * d * 7 := by
      rw [he_def]; ring
    rw [h2e, hsum]
    nlinarith
  calc 5 * (rankLengthMod p d x + 1) * 2 ^ x
      ≤ 5 * (401 * 2 ^ (2 * d * (Nat.log 2 p + 1 + e))) * 2 ^ x := by
        unfold rankLengthMod; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h100)
    _ < 2 ^ 11 * 2 ^ (2 * d * (Nat.log 2 p + 1 + e)) * 2 ^ x := by
        rw [← mul_assoc, mul_assoc (5 * 401), mul_assoc (2 ^ 11)]
        exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (11 + 2 * d * (Nat.log 2 p + 1 + e) + x) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (1 + 2 ^ e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 * 2 ^ (2 ^ e) := by rw [pow_add, pow_one]

/-- Polylogarithmic length bound: for `x ≥ 1`, `rankLengthMod p d x + 1` is `O_{p, d}(x^{2d})`. -/
theorem rankLengthMod_add_one_le {p : ℕ} [Fact p.Prime] {d x : ℕ} (hx : 1 ≤ x) :
    rankLengthMod p d x + 1 ≤
      401 * ((p - 1) * 2 ^ (4 * d * (Nat.log 2 p + 2) + 8)) ^ (2 * d) * x ^ (2 * d) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold rankLengthMod rankExponentMod
  have hlog : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  set c := 4 * d * (Nat.log 2 p + 2) + 8
  have hℓ : (p - 1) * 2 ^ (Nat.log 2 x + c) ≤ ((p - 1) * 2 ^ c) * x := by
    rw [pow_add]
    calc (p - 1) * (2 ^ Nat.log 2 x * 2 ^ c)
        = ((p - 1) * 2 ^ c) * 2 ^ Nat.log 2 x := by ring
      _ ≤ ((p - 1) * 2 ^ c) * x := Nat.mul_le_mul_left _ hlog
  set w := ((p - 1) * 2 ^ (Nat.log 2 x + c)) ^ d
  have hw : 1 ≤ w := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  have hww : w * w ≤ (((p - 1) * 2 ^ c) * x) ^ (2 * d) := by
    rw [← sq, ← pow_mul, mul_comm d 2]
    exact Nat.pow_le_pow_left hℓ _
  have h100 : 100 * (w + 1) ^ 2 + 1 ≤ 401 * (w * w) := by nlinarith
  calc 100 * (w + 1) ^ 2 + 1 ≤ 401 * (w * w) := h100
    _ ≤ 401 * (((p - 1) * 2 ^ c) * x) ^ (2 * d) := Nat.mul_le_mul_left _ hww
    _ = 401 * ((p - 1) * 2 ^ c) ^ (2 * d) * x ^ (2 * d) := by rw [mul_pow, mul_assoc]

/-- Explicit usefulness against constant-depth `MOD_p` circuits: at `rankLengthMod p d x`, no
circuit of depth `≤ d` and size `≤ 2^x` computes a function in `rankPropertyMod p`. -/
theorem notMem_rankPropertyMod_rankLengthMod_of_computes {p : ℕ} [Fact p.Prime] {d x : ℕ}
    {C : Circuit Unbounded.extSignature (rankLengthMod p d x) 1} (hCd : C.depth ≤ d)
    (hCs : C.size ≤ 2 ^ x) {f : BooleanFunction (rankLengthMod p d x)}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) :
    f ∉ rankPropertyMod p (rankLengthMod p d x) := by
  intro hf
  have hℓ : 1 ≤ 2 ^ rankExponentMod p d x := Nat.one_le_two_pow
  have hm : 100 * (((p - 1) * 2 ^ rankExponentMod p d x) ^ d + 1) ^ 2 ≤
    rankLengthMod p d x + 1 := by
    unfold rankLengthMod; omega
  have htrade := two_mul_two_pow_le_size_of_mem_rankTestMod_sliceLevel hℓ hm hf hC hCd
  have hlt := rankLengthMod_beats_size (p := p) d x
  have : 5 * (rankLengthMod p d x + 1) * C.size ≤ 5 * (rankLengthMod p d x + 1) * 2 ^ x := by gcongr
  omega

/-- Usefulness of `rankPropertyMod p` against constant-depth `MOD_p` circuits for every prime `p`.
-/
theorem isUseful_constDepthMod_rankPropertyMod (p : ℕ) [Fact p.Prime] :
    IsUseful (ConstDepth (Unbounded.extInterpretation (modGate p))) (rankPropertyMod p) := by
  refine IsUseful.of_eventually_constDepth (I := Unbounded.extInterpretation (modGate p))
    fun d s hs => ?_
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨c, k, hsk⟩ := polynomiallyBounded_iff_le.mp hs
  have hpoly : PolynomiallyBounded fun ℓ =>
      5 * (100 * (((p - 1) * (ℓ + 1)) ^ (d + 1) + 1) ^ 2 + 1) *
        (c * (100 * (((p - 1) * (ℓ + 1)) ^ (d + 1) + 1) ^ 2 + 1) ^ k) := by
    fun_prop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hpoly.eventually_lt_two_pow.and (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (100 * (((p - 1) * L) ^ (d + 1) + 1) ^ 2 + L)] with
    m hm Cm hCd hCs f hf hCc
  set j := Nat.findGreatest (fun ℓ => 100 * (((p - 1) * ℓ) ^ (d + 1) + 1) ^ 2 ≤ m + 1) m with hj
  have hPL : 100 * (((p - 1) * L) ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by omega
  have hLj : L ≤ j := Nat.le_findGreatest (by omega) hPL
  have hjm : 100 * (((p - 1) * j) ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by
    rw [hj]
    exact Nat.findGreatest_spec (P := fun ℓ => 100 * (((p - 1) * ℓ) ^ (d + 1) + 1) ^ 2 ≤ m + 1)
      (show L ≤ m by omega) hPL
  have hQ : m + 1 ≤ 100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1 := by
    rcases Nat.lt_or_ge j m with hlt | hge
    · have := Nat.findGreatest_is_greatest (P :=
      fun ℓ => 100 * (((p - 1) * ℓ) ^ (d + 1) + 1) ^ 2 ≤ m + 1)
        (n := m) (k := j + 1) (by rw [← hj]; omega) (by omega)
      simp only [not_le] at this; omega
    · have h1 : j + 1 ≤ (p - 1) * (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (p - 1) * (j + 1) ≤ ((p - 1) * (j + 1)) ^ (d + 1) := Nat.le_self_pow (by omega) _
      have h3 : ((p - 1) * (j + 1)) ^ (d + 1) + 1 ≤ (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 :=
        Nat.le_self_pow (by omega) _
      omega
  obtain ⟨hlt, hj1⟩ := hL j hLj
  have htrade := two_mul_two_pow_le_size_of_mem_rankTestMod_sliceLevel hj1 hjm hf hCc
    (hCd.trans (Nat.le_succ d))
  have hsize : Cm.size ≤ c * (100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1) ^ k :=
    hCs.trans ((hsk m).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hQ k)))
  have : 5 * (m + 1) * Cm.size ≤
      5 * (100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1) *
        (c * (100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1) ^ k) := by gcongr
  omega

/-! ### Executable Gauss–Jordan rank algorithm over `ZMod p` -/

/-- Multiplicative inverse of `a % p` in `{0, ..., p - 1}` for prime `p` via Fermat's little
theorem `a^(p - 2) % p`. -/
@[expose] def zmodInvNat (p a : ℕ) : ℕ :=
  (a % p) ^ (p - 2) % p

theorem zmodInvNat_spec {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    ((zmodInvNat p a : ZMod p)) = (a : ZMod p)⁻¹ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
  have hmul : (a : ZMod p) * ((zmodInvNat p a : ℕ) : ZMod p) = 1 := by
    simp only [zmodInvNat, ZMod.natCast_mod, Nat.cast_pow]
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact hfermat
  exact eq_inv_of_mul_eq_one_right hmul

/-- One Gauss–Jordan column step on `(M, r)` at column `col` over `ZMod p`. -/
@[expose] def gjStep (p : ℕ) (st : List (List ℕ) × ℕ) (col : ℕ) : List (List ℕ) × ℕ :=
  let M := st.1
  let r := st.2
  let m := M.length
  let pivOpt := (List.range m).find? fun i =>
    decide (r ≤ i) && decide (((M.getD i []).getD col 0) % p != 0)
  match pivOpt with
  | none => (M, r)
  | some piv =>
    let rowR := M.getD r []
    let rowPiv := M.getD piv []
    let M1 := (List.range m).map fun k =>
      if k == r then rowPiv else if k == piv then rowR else M.getD k []
    let pivotVal := (rowPiv.getD col 0) % p
    let invVal := zmodInvNat p pivotVal
    let normRow := rowPiv.map fun x => (x * invVal) % p
    let M2 := (List.range m).map fun k =>
      if k == r then normRow
      else
        let rowK := M1.getD k []
        let factor := (rowK.getD col 0) % p
        (List.range rowK.length).map fun j =>
          (rowK.getD j 0 + (p - (factor * normRow.getD j 0) % p)) % p
    (M2, r + 1)

/-- Compute the rank of a square `m × m` matrix of naturals modulo `p` via Gauss–Jordan. -/
@[expose] def gjRank (p : ℕ) (M : List (List ℕ)) : ℕ :=
  ((List.range M.length).foldl (gjStep p) (M, 0)).2

/-- Interpret a `List (List ℕ)` of size `m × m` as a `Matrix (Fin m) (Fin m) (ZMod p)`. -/
@[expose] def listToMatrixMod (p m : ℕ) (M : List (List ℕ)) : Matrix (Fin m) (Fin m) (ZMod p) :=
  Matrix.of fun i j => ((M.getD i.val []).getD j.val 0 : ZMod p)

/-- Correctness of `gjRank`: for any prime `p` and `m × m` list matrix `M`, `gjRank p M` equals
`(listToMatrixMod p m M).rank`. -/
theorem gjRank_eq_rank {p m : ℕ} [Fact p.Prime] (M : List (List ℕ))
    (hM : M.length = m) (hrows : ∀ row ∈ M, row.length = m) :
    gjRank p M = (listToMatrixMod p m M).rank := by
  let Inv (c : ℕ) (st : List (List ℕ) × ℕ) : Prop :=
    st.1.length = m ∧
    (∀ row ∈ st.1, row.length = m) ∧
    (listToMatrixMod p m st.1).rank = (listToMatrixMod p m M).rank ∧
    st.2 ≤ c ∧ st.2 ≤ m ∧
    (∃ pivs : Fin st.2 → Fin m,
      (∀ t : Fin st.2, (pivs t).val < c) ∧
      (∀ i : Fin m, ∀ t : Fin st.2,
        listToMatrixMod p m st.1 i (pivs t) = if i.val = t.val then 1 else 0)) ∧
    (∀ i : Fin m, st.2 ≤ i.val → ∀ j : Fin m, j.val < c → listToMatrixMod p m st.1 i j = 0)
  have hbase : Inv 0 (M, 0) :=
    ⟨hM, hrows, rfl, le_rfl, Nat.zero_le m, ⟨Fin.elim0, fun t => t.elim0, fun _ t => t.elim0⟩,
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hstep : ∀ c, c < m → ∀ st, Inv c st → Inv (c + 1) (gjStep p st c) := by
    intro c hc ⟨A, r⟩ ⟨hAlen, hArows, hArank, hrc, hrm, ⟨pivs, hpivs_lt, hpivs_id⟩, hzero⟩
    dsimp only at hAlen hArows hArank hrc hrm hpivs_lt hpivs_id hzero
    dsimp only [gjStep]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    cases hfind : (List.range A.length).find? (fun i =>
        decide (r ≤ i) && decide (((A.getD i []).getD c 0) % p != 0)) with
    | none =>
      dsimp only
      refine ⟨hAlen, hArows, hArank, by omega, hrm,
        ⟨pivs, fun t => (hpivs_lt t).trans (Nat.lt_succ_self c), hpivs_id⟩, ?_⟩
      intro i hi j hj
      dsimp only at hi
      by_cases hjc : j.val < c
      · exact hzero i hi j hjc
      · have hj_eq : j.val = c := by omega
        have hnone := List.find?_eq_none.mp hfind i.val (List.mem_range.mpr (hAlen ▸ i.isLt))
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
          not_not] at hnone
        have hmod0 : ((A.getD i.val []).getD c 0) % p = 0 := hnone hi
        simp only [listToMatrixMod, Matrix.of_apply, hj_eq]
        rw [← ZMod.natCast_mod, hmod0, Nat.cast_zero]
    | some piv =>
      dsimp only
      have hpiv_spec := List.find?_some hfind
      have hpiv_mem := List.mem_of_find?_eq_some hfind
      have hpiv_lt : piv < m := hAlen ▸ List.mem_range.mp hpiv_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hpiv_spec
      rcases hpiv_spec with ⟨hr_le_piv, hpiv_nz⟩
      have hr_lt : r < m := lt_of_le_of_lt hr_le_piv hpiv_lt
      have hpiv_zmod_nz : (((A.getD piv []).getD c 0 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have : ((A.getD piv []).getD c 0) % p = 0 := by
          have := (ZMod.natCast_eq_zero_iff _ p).mp h0
          exact Nat.mod_eq_zero_of_dvd this
        exact hpiv_nz this
      let rowR := A.getD r []
      let rowPiv := A.getD piv []
      let M1 := (List.range A.length).map fun k =>
        if k == r then rowPiv else if k == piv then rowR else A.getD k []
      let pivotVal := (rowPiv.getD c 0) % p
      let invVal := zmodInvNat p pivotVal
      let normRow := rowPiv.map fun x => (x * invVal) % p
      let M2 := (List.range A.length).map fun k =>
        if k == r then normRow
        else
          let rowK := M1.getD k []
          let factor := (rowK.getD c 0) % p
          (List.range rowK.length).map fun j =>
            (rowK.getD j 0 + (p - (factor * normRow.getD j 0) % p)) % p
      have hgetD_len (k : ℕ) (hk : k < m) : (A.getD k []).length = m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hAlen ▸ hk)]
        exact hArows _ (List.getElem_mem _)
      have hM1_len : M1.length = m := by simp [M1, hAlen]
      have hM1_get (k : ℕ) (hk : k < m) : M1.getD k [] =
          if k == r then rowPiv else if k == piv then rowR else A.getD k [] := by
        have hlt : k < M1.length := hM1_len.symm ▸ hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simp [M1]
      have hM1_row_len (k : ℕ) (hk : k < m) : (M1.getD k []).length = m := by
        rw [hM1_get k hk]
        split_ifs <;> exact hgetD_len _ (by assumption)
      have hM2_len : M2.length = m := by simp [M2, hAlen]
      have hM2_rows : ∀ row ∈ M2, row.length = m := by
        intro row hrow
        simp only [M2, List.mem_map, List.mem_range] at hrow
        obtain ⟨k, hk, rfl⟩ := hrow
        split_ifs
        · rw [List.length_map]; exact hgetD_len piv hpiv_lt
        · rw [List.length_map, List.length_range]; exact hM1_row_len k (hAlen ▸ hk)
      let swapPerm : Equiv.Perm (Fin m) := Equiv.swap ⟨r, hr_lt⟩ ⟨piv, hpiv_lt⟩
      have hM1_entry (i j : Fin m) :
          listToMatrixMod p m M1 i j = listToMatrixMod p m A (swapPerm i) j := by
        have hget := hM1_get i.val i.isLt
        simp only [listToMatrixMod, Matrix.of_apply, hget]
        by_cases hir : i = ⟨r, hr_lt⟩
        · subst hir; simp [swapPerm, rowPiv]
        · by_cases hip : i = ⟨piv, hpiv_lt⟩
          · subst hip
            have hne : piv ≠ r := fun h => hir (Fin.ext h)
            simp [swapPerm, rowR, hne, Equiv.swap_apply_right]
          · have hne1 : i.val ≠ r := fun h => hir (Fin.ext h)
            have hne2 : i.val ≠ piv := fun h => hip (Fin.ext h)
            simp [swapPerm, hne1, hne2, Equiv.swap_apply_of_ne_of_ne hir hip]
      have hM1_mat : listToMatrixMod p m M1 = (listToMatrixMod p m A).submatrix swapPerm id := by
        ext i j; exact hM1_entry i j
      have hM1_rank : (listToMatrixMod p m M1).rank = (listToMatrixMod p m A).rank := by
        rw [hM1_mat]
        let P_mat : Matrix (Fin m) (Fin m) (ZMod p) :=
          Matrix.of fun i j => if swapPerm i = j then 1 else 0
        let P_inv : Matrix (Fin m) (Fin m) (ZMod p) :=
          Matrix.of fun i j => if swapPerm.symm i = j then 1 else 0
        have hmul1 : (listToMatrixMod p m A).submatrix swapPerm id =
          P_mat * listToMatrixMod p m A := by
          ext i j; simp [P_mat, Matrix.mul_apply]
        have hPP : P_inv * P_mat = 1 := by
          ext a b
          rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (swapPerm.symm a)]
          · simp [P_inv, P_mat, eq_comm]
          · intro k _ hk; simp [P_inv, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmul2 : P_inv * (P_mat * listToMatrixMod p m A) = listToMatrixMod p m A := by
          rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
        rw [hmul1]
        refine le_antisymm (Matrix.rank_mul_le_right P_mat _) ?_
        conv_lhs => rw [← hmul2]
        exact Matrix.rank_mul_le_right P_inv _
      let aVal : ZMod p := ((rowPiv.getD c 0 : ℕ) : ZMod p)
      have haVal_nz : aVal ≠ 0 := hpiv_zmod_nz
      have haVal_inv : (invVal : ZMod p) = aVal⁻¹ := by
        have h1 : (pivotVal : ZMod p) = aVal := by simp [pivotVal, aVal]
        have hnz : (pivotVal : ZMod p) ≠ 0 := h1.symm ▸ hpiv_zmod_nz
        simpa [invVal, h1] using zmodInvNat_spec (p := p) hnz
      have hnorm_entry (j : Fin m) :
          ((normRow.getD j.val 0 : ℕ) : ZMod p) = aVal⁻¹ * listToMatrixMod p m M1 ⟨r, hr_lt⟩ j := by
        have hget : normRow.getD j.val 0 = (rowPiv.getD j.val 0 * invVal) % p := by
          have hlen : rowPiv.length = m := hgetD_len piv hpiv_lt
          have hlt : j.val < normRow.length := by simp [normRow, hlen, j.isLt]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [normRow, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j.val < rowPiv.length)]
        have hM1r : listToMatrixMod p m M1 ⟨r, hr_lt⟩ j = ((rowPiv.getD j.val 0 : ℕ) : ZMod p) := by
          rw [hM1_entry]; simp [swapPerm, listToMatrixMod, rowPiv]
        rw [hget, hM1r, ZMod.natCast_mod, Nat.cast_mul, haVal_inv, mul_comm]
      have hM2_entry (i j : Fin m) :
          listToMatrixMod p m M2 i j =
            if i.val = r then aVal⁻¹ * listToMatrixMod p m M1 ⟨r, hr_lt⟩ j
            else listToMatrixMod p m M1 i j -
              listToMatrixMod p m M1 i ⟨c, hc⟩ * (aVal⁻¹ * listToMatrixMod p m M1 ⟨r,
                hr_lt⟩ j) := by
        have hgetM2 : M2.getD i.val [] =
            if i.val == r then normRow
            else
              let rowK := M1.getD i.val []
              let factor := (rowK.getD c 0) % p
              (List.range rowK.length).map fun j' =>
                (rowK.getD j' 0 + (p - (factor * normRow.getD j' 0) % p)) % p := by
          have hlt : i.val < M2.length := hM2_len.symm ▸ i.isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [M2]
        simp only [listToMatrixMod, Matrix.of_apply, hgetM2]
        by_cases hir : i.val = r
        · simp only [hir, beq_self_eq_true, ↓reduceIte]
          exact hnorm_entry j
        · simp only [hir, beq_iff_eq, ↓reduceIte]
          have hrowlen : (M1.getD i.val []).length = m := hM1_row_len i.val i.isLt
          have hgetJ : ((List.range (M1.getD i.val []).length).map fun j' =>
              ((M1.getD i.val []).getD j' 0 +
                (p - (((M1.getD i.val []).getD c 0 % p) *
                  normRow.getD j' 0) % p)) % p).getD j.val 0 =
              ((M1.getD i.val []).getD j.val 0 +
                (p - (((M1.getD i.val []).getD c 0 % p) *
                  normRow.getD j.val 0) % p)) % p := by
            have hlt : j.val < ((List.range (M1.getD i.val []).length).map fun j' =>
                ((M1.getD i.val []).getD j' 0 +
                  (p - (((M1.getD i.val []).getD c 0 % p) *
                    normRow.getD j' 0) % p)) % p).length := by
              rw [List.length_map, List.length_range, hrowlen]; exact j.isLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp
          rw [hgetJ, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hp_pos).le,
            ZMod.natCast_self, zero_sub, ← sub_eq_add_neg, ZMod.natCast_mod, Nat.cast_mul,
            ZMod.natCast_mod, hnorm_entry j]
          rfl
      let E : Matrix (Fin m) (Fin m) (ZMod p) :=
        Matrix.of fun i k =>
          if i.val = r then (if k.val = r then aVal⁻¹ else 0)
          else (if k = i then 1 else 0) - (if k.val =
            r then listToMatrixMod p m M1 i ⟨c, hc⟩ * aVal⁻¹ else 0)
      let E_inv : Matrix (Fin m) (Fin m) (ZMod p) :=
        Matrix.of fun i k =>
          if i.val = r then (if k.val = r then aVal else 0)
          else (if k = i then 1 else 0) + (if k.val =
            r then listToMatrixMod p m M1 i ⟨c, hc⟩ else 0)
      have hM2_eq_E : listToMatrixMod p m M2 = E * listToMatrixMod p m M1 := by
        ext i j
        rw [hM2_entry i j, Matrix.mul_apply]
        by_cases hir : i.val = r
        · simp only [hir, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
          · simp [E, hir]
          · intro k _ hkr; have hne : k.val ≠ r := fun h => hkr (Fin.ext h); simp [E, hir, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hir, ↓reduceIte]
          have hsplit : ∀ k : Fin m, E i k * listToMatrixMod p m M1 k j =
              (if k = i then listToMatrixMod p m M1 i j else 0) -
              (if k = ⟨r, hr_lt⟩ then listToMatrixMod p m M1 i ⟨c,
                hc⟩ * (aVal⁻¹ * listToMatrixMod p m M1 ⟨r, hr_lt⟩ j) else 0) := by
            intro k
            dsimp only [E, Matrix.of_apply]
            simp only [hir, ↓reduceIte, sub_mul]
            congr 1
            · by_cases hki : k = i <;> simp [hki]
            · by_cases hkr : k = ⟨r, hr_lt⟩
              · subst hkr; simp [mul_assoc]
              · have hne : k.val ≠ r := fun h => hkr (Fin.ext h)
                simp [hkr, hne]
          rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_sub_distrib]
          simp
      have hEE : E_inv * E = 1 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hir : i.val = r
        · rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
          · dsimp only [E_inv, E, Matrix.of_apply]
            simp only [hir, ↓reduceIte]
            by_cases hjr : j.val = r
            · have hij : i = j := Fin.ext (hir.trans hjr.symm)
              simp only [hjr, hij, ↓reduceIte, mul_inv_cancel₀ haVal_nz]
            · have hij : i ≠ j := fun h => hjr (h ▸ hir)
              simp only [hjr, hij, ↓reduceIte, mul_zero]
          · intro k _ hkr
            have hne : k.val ≠ r := fun h => hkr (Fin.ext h)
            simp [E_inv, hir, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hterm (k : Fin m) : E_inv i k * E k j =
              (if k = i then E i j else 0) +
              (if k = ⟨r, hr_lt⟩ then listToMatrixMod p m M1 i ⟨c, hc⟩ * E ⟨r,
                hr_lt⟩ j else 0) := by
            dsimp only [E_inv, Matrix.of_apply]
            simp only [hir, ↓reduceIte, add_mul]
            congr 1
            · by_cases hki : k = i <;> simp [hki]
            · by_cases hkr : k = ⟨r, hr_lt⟩
              · subst hkr; simp
              · have hne : k.val ≠ r := fun h => hkr (Fin.ext h)
                simp [hkr, hne]
          rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          dsimp only [E, Matrix.of_apply]
          simp only [hir, ↓reduceIte]
          by_cases hjr : j.val = r
          · have hij : i ≠ j := fun h => hir (h ▸ hjr)
            simp only [hjr, hij, hij.symm, ↓reduceIte]; ring
          · simp only [hjr, ↓reduceIte, sub_zero, mul_zero, add_zero, eq_comm]
      have hM2_rank : (listToMatrixMod p m M2).rank = (listToMatrixMod p m M).rank := by
        rw [← hArank, ← hM1_rank, hM2_eq_E]
        refine le_antisymm (Matrix.rank_mul_le_right E _) ?_
        have hback : E_inv * (E * listToMatrixMod p m M1) = listToMatrixMod p m M1 := by
          rw [← Matrix.mul_assoc, hEE, Matrix.one_mul]
        conv_lhs => rw [← hback]
        exact Matrix.rank_mul_le_right E_inv _
      let pivs' : Fin (r + 1) → Fin m := Fin.snoc pivs ⟨c, hc⟩
      have hM1_piv (i : Fin m) (t : Fin r) :
          listToMatrixMod p m M1 i (pivs t) = if i.val = t.val then 1 else 0 := by
        rw [hM1_entry, hpivs_id]
        have htr : t.val < r := t.isLt
        by_cases hir : i = ⟨r, hr_lt⟩
        · subst hir
          simp [swapPerm, show piv ≠ t.val by omega, show r ≠ t.val by omega]
        · by_cases hip : i = ⟨piv, hpiv_lt⟩
          · subst hip
            simp [swapPerm, Equiv.swap_apply_right, show piv ≠ t.val by omega, show r ≠
              t.val by omega]
          · simp [swapPerm, Equiv.swap_apply_of_ne_of_ne hir hip]
      have hM1_r_piv (t : Fin r) : listToMatrixMod p m M1 ⟨r, hr_lt⟩ (pivs t) = 0 := by
        rw [hM1_piv]; simp [show r ≠ t.val by have := t.isLt; omega]
      have hM1_r_zero (j : Fin m) (hj : j.val < c) : listToMatrixMod p m M1 ⟨r, hr_lt⟩ j = 0 := by
        rw [hM1_entry]
        simp only [swapPerm, Equiv.swap_apply_left]
        exact hzero ⟨piv, hpiv_lt⟩ hr_le_piv j hj
      have hM1_r_c : listToMatrixMod p m M1 ⟨r, hr_lt⟩ ⟨c, hc⟩ = aVal := by
        rw [hM1_entry]; simp [swapPerm, listToMatrixMod, aVal, rowPiv]
      change Inv (c + 1) (M2, r + 1)
      refine ⟨hM2_len, hM2_rows, hM2_rank, by omega, by omega,
        ⟨pivs', ?_, ?_⟩, ?_⟩
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · simp [pivs']
        · intro t'; simp only [pivs',
          Fin.snoc_castSucc]; exact (hpivs_lt t').trans (Nat.lt_succ_self c)
      · intro i t
        refine Fin.lastCases ?_ ?_ t
        · simp only [pivs', Fin.snoc_last, Fin.val_last, hM2_entry, hM1_r_c]
          by_cases hir : i.val = r
          · simp only [hir, ↓reduceIte, inv_mul_cancel₀ haVal_nz]
          · simp only [hir, ↓reduceIte, inv_mul_cancel₀ haVal_nz, mul_one, sub_self]
        · intro t'
          simp only [pivs', Fin.snoc_castSucc, Fin.val_castSucc, hM2_entry, hM1_r_piv t', mul_zero,
            sub_zero, hM1_piv i t']
          by_cases hir : i.val = r
          · simp only [hir, ↓reduceIte, show r ≠ t'.val by have := t'.isLt; omega]
          · simp only [hir, ↓reduceIte]
      · intro i hi j hj
        have hne_r : i.val ≠ r := by omega
        rw [hM2_entry i j]
        simp only [hne_r, ↓reduceIte]
        by_cases hjc : j.val < c
        · rw [hM1_r_zero j hjc, mul_zero, mul_zero, sub_zero, hM1_entry]
          have hge : r ≤ (swapPerm i).val := by
            by_cases hip : i = ⟨piv, hpiv_lt⟩
            · subst hip; simp [swapPerm, Equiv.swap_apply_right]
            · have hir : i ≠ ⟨r, hr_lt⟩ := fun h => hne_r (congrArg Fin.val h)
              rw [Equiv.swap_apply_of_ne_of_ne hir hip]; omega
          exact hzero (swapPerm i) hge j hjc
        · have hj_eq : j = ⟨c, hc⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq, hM1_r_c, inv_mul_cancel₀ haVal_nz, mul_one, sub_self]
  have hfold : ∀ k, k ≤ m → Inv k ((List.range k).foldl (gjStep p) (M, 0)) := by
    intro k; induction k with
    | zero => intro _; exact hbase
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep k (by omega) _ (ih (by omega))
  have hfinal := hfold m le_rfl
  rw [← hM] at hfinal
  set st := (List.range M.length).foldl (gjStep p) (M, 0)
  change Inv M.length st at hfinal
  rcases hfinal with ⟨hAlen, -, hArank, -, hrm, ⟨pivs, -, hpivs_id⟩, hzero⟩
  let B := listToMatrixMod p m st.1
  change st.2 = (listToMatrixMod p m M).rank
  rw [← hArank]
  refine le_antisymm ?_ ?_
  · let L : Matrix (Fin st.2) (Fin m) (ZMod p) :=
      Matrix.of fun t i => if i.val = t.val then 1 else 0
    let R : Matrix (Fin m) (Fin st.2) (ZMod p) :=
      Matrix.of fun j t => if j = pivs t then 1 else 0
    have hLBR : L * B * R = (1 : Matrix (Fin st.2) (Fin st.2) (ZMod p)) := by
      ext t₁ t₂
      rw [Matrix.mul_apply, Finset.sum_eq_single (pivs t₂)]
      · simp only [R, Matrix.of_apply, ↓reduceIte, mul_one]
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨t₁.val, lt_of_lt_of_le t₁.isLt hrm⟩]
        · simp only [L, B, Matrix.of_apply, ↓reduceIte, one_mul, Matrix.one_apply, Fin.ext_iff]
          rw [hpivs_id ⟨t₁.val, lt_of_lt_of_le t₁.isLt hrm⟩ t₂]
        · intro k _ hk; have hne : k.val ≠ t₁.val := fun h => hk (Fin.ext h); simp [L, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; simp [R, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : st.2 = (1 : Matrix (Fin st.2) (Fin st.2) (ZMod p)).rank := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [h1, ← hLBR]
    exact (Matrix.rank_mul_le_left (L * B) R).trans (Matrix.rank_mul_le_right L B)
  · let U : Matrix (Fin m) (Fin st.2) (ZMod p) :=
      Matrix.of fun i t => if i.val = t.val then 1 else 0
    let V : Matrix (Fin st.2) (Fin m) (ZMod p) :=
      Matrix.of fun t j => B ⟨t.val, lt_of_lt_of_le t.isLt hrm⟩ j
    have hBUV : B = U * V := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hi : i.val < st.2
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp [U, V]
        · intro t _ ht; have hne : i.val ≠ t.val := fun h => ht (Fin.ext h.symm); simp [U, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : B i j = 0 := hzero i (by omega) j (hM.symm ▸ j.isLt)
        rw [h0]
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        have hne : i.val ≠ t.val := by have := t.isLt; omega
        simp [U, hne]
    change B.rank ≤ st.2
    rw [hBUV]
    exact (Matrix.rank_mul_le_left U V).trans
      ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin _))

end Cslib.Circuits.Boolean.Smolensky
