/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Binary Reed–Muller Affine Primitives, Minimum Distance, Uniformity, and AKKLR Flat Sums

Shared internal foundation for `BinaryReedMullerBKSSZ` and implementation of its first two headline
theorems (`minDist_and_kwise_reedMuller_zmod2`, `mem_reedMuller_zmod2_iff_forall_flatSum`).
-/

public section

namespace Cslib.PropertyTesting.ReedMuller.Internal

open Finset Function Cslib.BitString
open scoped BigOperators

/-! ### `ZMod 2` vector algebra, bit/support equivalences, and dyadic identities -/

/-- Characteristic-2 self-cancellation on `Fin n → ZMod 2`. -/
theorem vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (v i)

/-- Left cancellation `u + (u + v) = v` in `Fin n → ZMod 2`. -/
theorem vec_add_cancel_left {n : ℕ} (u v : Fin n → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, vec_add_self, zero_add]

/-- Two `𝔽₂`-vectors are equal iff their sum is zero. -/
theorem vec_eq_of_add_eq_zero {n : ℕ} {u v : Fin n → ZMod 2} (h : u + v = 0) : u = v :=
  funext fun i => CharTwo.add_eq_zero.mp (congrFun h i)

/-- Product of two integer powers of `2` in `ℝ`. -/
theorem two_zpow_mul_eq {a b c : ℤ} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h]

/-- Product of a natural power and an integer power of `2` in `ℝ`. -/
theorem two_pow_mul_zpow_eq {k : ℕ} {b c : ℤ} (h : (k : ℤ) + b = c) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_natCast (2 : ℝ) k, two_zpow_mul_eq h]

/-- Coordinatewise `AddEquiv` identifying `Fin n → ZMod 2` with `Fin n → Bool` via `bitEquiv`. -/
@[expose] def vecBitEquiv (n : ℕ) : (Fin n → ZMod 2) ≃+ (Fin n → Bool) where
  toFun x i := bitEquiv (x i)
  invFun b i := bitEquiv.symm (b i)
  left_inv x := funext fun i => bitEquiv.symm_apply_apply (x i)
  right_inv b := funext fun i => bitEquiv.apply_symm_apply (b i)
  map_add' x y := funext fun i => map_add bitEquiv (x i) (y i)

/-- `0/1` indicator vector of a coordinate subset `T : Finset (Fin n)`. -/
abbrev setInd {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ T then 1 else 0

/-- Support equivalence `(Fin n → ZMod 2) ≃ Finset (Fin n)` via `vecBitEquiv` and
`BitString.supportEquiv`. -/
@[expose] def supportZMod2Equiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
  (vecBitEquiv n).toEquiv.trans BitString.supportEquiv

/-- Forward characterization of `supportZMod2Equiv` as `{i | x i = 1}`. -/
theorem supportZMod2Equiv_apply {n : ℕ} (x : Fin n → ZMod 2) :
    supportZMod2Equiv n x = univ.filter (fun i => x i = 1) := by
  ext i
  simp [supportZMod2Equiv, vecBitEquiv, bitEquiv]

/-- Rewriting `(vecBitEquiv n).symm` at a subset indicator gives `setInd T`. -/
theorem vecBitEquiv_symm_decide_mem {n : ℕ} (T : Finset (Fin n)) :
    (vecBitEquiv n).symm (fun i => decide (i ∈ T)) = setInd T := by
  funext i
  by_cases hi : i ∈ T <;> simp [vecBitEquiv, setInd, hi]

/-- `setInd` recovers `x` from `supportZMod2Equiv n x`. -/
theorem setInd_supportZMod2Equiv {n : ℕ} (x : Fin n → ZMod 2) :
    setInd (supportZMod2Equiv n x) = x :=
  (vecBitEquiv_symm_decide_mem _).symm.trans ((supportZMod2Equiv n).symm_apply_apply x)

/-- Counting a predicate on `Fin n → Bool` via `(vecBitEquiv n).symm` equals counting on
`Fin n → ZMod 2`. -/
theorem card_filter_vecBitEquiv {n : ℕ} (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] :
    #{x : Fin n → Bool | P ((vecBitEquiv n).symm x)} = #{x : Fin n → ZMod 2 | P x} :=
  card_equiv (vecBitEquiv n).symm.toEquiv fun _ => by
    simp only [mem_filter, mem_univ, true_and, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]

/-- In `ZMod 2`, the subset Möbius transform drops all signs. -/
theorem subsetMobius_zmod2 {ι : Type*} (g : Finset ι → ZMod 2) (S : Finset ι) :
    subsetMobius g S = ∑ T ∈ S.powerset, g T :=
  sum_congr rfl fun _ _ => by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one, one_pow,
      one_mul]

/-! ### Binary Reed–Muller characterization, affine invariance, and derivatives -/

private theorem map_eq_sum_single {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module (ZMod 2) M] (A : (ι → ZMod 2) →ₗ[ZMod 2] M) (y : ι → ZMod 2) :
    A y = ∑ j : ι, y j • A (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_univ y, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  congr 2
  ext k
  simp [Pi.single_apply, eq_comm]

private theorem aeval_bitVal_eq_eval {n : ℕ} (P : MvPolynomial (Fin n) (ZMod 2))
    (b : Fin n → Bool) :
    MvPolynomial.aeval (fun i (y : Fin n → Bool) => bitVal (ZMod 2) (y i)) P b =
      MvPolynomial.eval ((vecBitEquiv n).symm b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp => simp [hp, vecBitEquiv, bitEquiv_symm_apply]

/-- Membership in `Code.reedMuller (ZMod 2) n d` coincides with `BitString.lowDegree` under
`vecBitEquiv`. -/
theorem mem_reedMuller_zmod2_iff_lowDegree {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      (fun b => f ((vecBitEquiv n).symm b)) ∈ lowDegree (ZMod 2) (Fin n) d := by
  rw [Code.mem_reedMuller, lowDegree_eq_map_restrictTotalDegree]
  refine exists_congr fun P => and_congr (MvPolynomial.mem_restrictTotalDegree _ _ _).symm ?_
  change (fun x => MvPolynomial.eval x P) = f ↔
    (fun b => MvPolynomial.aeval (fun i (y : Fin n → Bool) => bitVal (ZMod 2) (y i)) P b) = _
  simp only [aeval_bitVal_eq_eval]
  exact ⟨fun h => funext fun b => congrFun h _,
    fun h => funext fun x => by simpa using congrFun h (vecBitEquiv n x)⟩

/-- A function on `Fin n → ZMod 2` lies in `RM(n, d)` iff its characteristic-2 Möbius sum vanishes
on every subset `S` of cardinality strictly greater than `d`. -/
theorem mem_reedMuller_zmod2_iff_subsetMobius {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      ∀ S : Finset (Fin n), d < #S → (∑ T ∈ S.powerset, f (setInd T)) = 0 := by
  rw [mem_reedMuller_zmod2_iff_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  refine forall_congr' fun _ => imp_congr_right fun _ => ?_
  simp only [subsetMobius_zmod2, vecBitEquiv_symm_decide_mem]

/-- Precomposing a binary Reed–Muller codeword with an affine map preserves degree `≤ d`. -/
theorem comp_affine_mem_reedMuller {n m d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) n d) (x₀ : Fin n → ZMod 2)
    (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (fun y => f (x₀ + A y)) ∈ Code.reedMuller (ZMod 2) m d := by
  obtain ⟨P, hP, rfl⟩ := Code.mem_reedMuller.1 hf
  let L : Fin n → MvPolynomial (Fin m) (ZMod 2) :=
    fun i => MvPolynomial.C (x₀ i) + ∑ j : Fin m, MvPolynomial.C (A (Pi.single j 1) i) *
      MvPolynomial.X j
  refine Code.mem_reedMuller.2 ⟨MvPolynomial.aeval L P, by total_degree, funext fun y => ?_⟩
  change (MvPolynomial.aeval y).comp (MvPolynomial.aeval L) P = MvPolynomial.aeval (x₀ + A y) P
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) P
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.add_apply, L, map_add,
    MvPolynomial.aeval_C, map_sum, map_mul, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  rw [map_eq_sum_single A y]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Precomposing a binary Reed–Muller codeword with a linear map preserves degree `≤ d`. -/
theorem comp_linear_mem_reedMuller {n m d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) n d)
    (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (fun y => f (A y)) ∈ Code.reedMuller (ZMod 2) m d := by
  simpa only [zero_add] using comp_affine_mem_reedMuller hf 0 A

/-- Taking the directional derivative `x ↦ f (x + u) + f x` lowers binary Reed–Muller degree by
one. -/
theorem translate_add_mem_reedMuller {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) n (d + 1)) (u : Fin n → ZMod 2) :
    (fun x => f (x + u) + f x) ∈ Code.reedMuller (ZMod 2) n d := by
  rw [mem_reedMuller_zmod2_iff_lowDegree] at hf ⊢
  let uBool : Fin n → Bool := vecBitEquiv n u
  have hspan (g : (Fin n → Bool) → ZMod 2) (hg : g ∈ lowDegree (ZMod 2) (Fin n) (d + 1)) :
      (fun b => g (b + uBool) + g b) ∈ lowDegree (ZMod 2) (Fin n) d := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨S, hS, rfl⟩
      have hdiff : (fun b => monomial (ZMod 2) S (b + uBool) + monomial (ZMod 2) S b) =
          ∑ T ∈ S.powerset.erase S,
            (∏ i ∈ S \ T, bitVal (ZMod 2) (uBool i)) • monomial (ZMod 2) T := funext fun b => by
        simp only [monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          show ∀ i, bitVal (ZMod 2) ((b + uBool) i) =
            bitVal (ZMod 2) (b i) + bitVal (ZMod 2) (uBool i) from
            fun i => by simp only [← bitEquiv_symm_apply, Pi.add_apply, map_add], prod_add]
        rw [← add_sum_erase _ _ (mem_powerset_self S), Finset.sdiff_self, prod_empty, mul_one,
          add_right_comm, CharTwo.add_self_eq_zero, zero_add]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [hdiff]
      refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
      have hScard : #S ≤ d + 1 := hS
      have := card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 (mem_erase.1 hT).2, (mem_erase.1 hT).1⟩)
      omega
    · simp only [Pi.zero_apply, add_zero]
      exact Submodule.zero_mem (lowDegree (ZMod 2) (Fin n) d)
    · intro _ _ _ _ hx hy
      simpa only [Pi.add_def, Pi.add_apply, add_add_add_comm] using Submodule.add_mem _ hx hy
    · intro c _ _ hx
      simpa only [Pi.smul_def, Pi.smul_apply, smul_eq_mul, mul_add] using
        Submodule.smul_mem _ c hx
  simpa only [uBool, map_add, AddEquiv.symm_apply_apply] using hspan _ hf

/-- Linear insertion of `0` at coordinate `j : Fin (m + 1)`. -/
@[expose] def insertNthZeroLin {m : ℕ} (j : Fin (m + 1)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) where
  toFun z := j.insertNth (α := fun _ => ZMod 2) 0 z
  map_add' _ _ := funext fun i => Fin.succAboveCases j (by simp) (fun _ => by simp) i
  map_smul' _ _ := funext fun i => Fin.succAboveCases j (by simp)
    (fun _ => by simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, RingHom.id_apply]) i

/-! ### Linear combinations, `FlatFrame` extension, and dual-frame equivalences -/

/-- The `𝔽₂`-linear map `c ↦ ∑ j, c j • v j` generated by a family `v`. -/
@[expose] def linComb {n k : ℕ} (v : Fin k → Fin n → ZMod 2) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun c := ∑ j : Fin k, c j • v j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← smul_sum]

/-- Evaluating `linComb v` at the `j`-th standard basis vector returns `v j`. -/
theorem linComb_single {n k : ℕ} (v : Fin k → Fin n → ZMod 2) (j : Fin k) :
    linComb v (Pi.single j (1 : ZMod 2)) = v j := by
  change ∑ l : Fin k, (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) l • v l = v j
  rw [sum_eq_single j (fun _ _ hl => by simp [hl]) (by simp)]
  simp

/-- Applying any linear map or linear equivalence commutes with `linComb`. -/
theorem map_linComb {n m k : ℕ} {F : Type*} [FunLike F (Fin n → ZMod 2) (Fin m → ZMod 2)]
    [LinearMapClass F (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)]
    (T : F) (v : Fin k → Fin n → ZMod 2) (c : Fin k → ZMod 2) :
    T (linComb v c) = linComb (T ∘ v) c := by
  simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Function.comp_apply]

/-- An `n`-frame in `𝔽₂ⁿ` induces a linear automorphism via `linComb`. -/
@[expose] noncomputable def linCombEquiv {n : ℕ} (v : FlatFrame n n) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearEquiv.ofBijective (linComb v.val)
    (Finite.injective_iff_bijective.1 ((injective_iff_map_eq_zero (linComb v.val)).2 v.property))

/-- The vectors of a `FlatFrame` are pairwise distinct. -/
theorem isFlatFrame_injective {n k : ℕ} {a : Fin k → Fin n → ZMod 2} (ha : IsFlatFrame a) :
    Injective a := fun i j hEq => by
  by_contra hij
  have hc : linComb a (Pi.single i 1 + Pi.single j 1) = 0 := by
    rw [map_add, linComb_single, linComb_single, hEq, vec_add_self]
  have h0 := congrFun (ha _ hc) i
  simp [Ne.symm hij] at h0

private theorem isFlatFrame_single_inj {n k : ℕ} {φ : Fin k → Fin n} (hφ : Injective φ) :
    IsFlatFrame (fun j : Fin k => Pi.single (φ j) (1 : ZMod 2)) := fun c hc => funext fun j => by
  have hj := congrFun hc (φ j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hj
  rw [sum_eq_single j
    (fun l _ hlj => by rw [ite_eq_right (fun h => hlj (hφ h).symm), mul_zero]) (by simp)] at hj
  simpa only [↓reduceIte, mul_one, Pi.zero_apply] using hj

/-- Whenever `k ≤ n`, `FlatFrame n k` is nonempty. -/
theorem nonempty_flatFrame {n k : ℕ} (hkn : k ≤ n) : Nonempty (FlatFrame n k) :=
  ⟨⟨fun j => Pi.single (Fin.castLE hkn j) 1, isFlatFrame_single_inj (Fin.castLE_injective hkn)⟩⟩

/-- A single nonzero vector forms a `1`-frame. -/
theorem isFlatFrame_singleton {n : ℕ} {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    IsFlatFrame (fun _ : Fin 1 => a) := fun c hc => funext fun j => by
  fin_cases j
  rw [Fin.sum_univ_one] at hc
  rcases ZMod.eq_zero_or_one (c 0) with h | h
  · exact h
  · exact absurd (by simpa [h] using hc) ha

private theorem isFlatFrame_comp_equiv {n k₁ k₂ : ℕ} {b : Fin k₂ → Fin n → ZMod 2}
    (hb : IsFlatFrame b) (e : Fin k₁ ≃ Fin k₂) : IsFlatFrame (b ∘ e) := fun c hc => by
  have h0 := hb (c ∘ e.symm) ((Fintype.sum_equiv e _ _ fun _ => by simp).symm.trans hc)
  exact funext fun j => by simpa using congrFun h0 (e j)

private theorem exists_extend_flatFrame_in {n r : ℕ} {S : Finset (Fin n → ZMod 2)}
    {a : Fin r → Fin n → ZMod 2} (ha : IsFlatFrame a) :
    ∀ t : ℕ, (∀ m < t, 2 ^ (r + m) < #(insert (0 : Fin n → ZMod 2) S)) →
      ∃ b : Fin (r + t) → Fin n → ZMod 2,
        IsFlatFrame b ∧
        (∀ j : Fin r, b (Fin.castLE (Nat.le_add_right r t) j) = a j) ∧
        (∀ j : Fin t, b (Fin.natAdd r j) ∈ S)
  | 0, _ => ⟨a, ha, fun _ => rfl, fun j => j.elim0⟩
  | t + 1, ht => by
    obtain ⟨b, hb, hba, hbS⟩ := exists_extend_flatFrame_in ha t fun m hm => ht m (by omega)
    let img : Finset (Fin n → ZMod 2) := (univ : Finset (Fin (r + t) → ZMod 2)).image (linComb b)
    have h0img : (0 : Fin n → ZMod 2) ∈ img := mem_image.2 ⟨0, mem_univ _, map_zero _⟩
    have himgCard : #img ≤ 2 ^ (r + t) :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card])
    have hht := ht t (Nat.lt_succ_self t)
    obtain ⟨u, huS', huImg⟩ : ∃ u ∈ insert (0 : Fin n → ZMod 2) S, u ∉ img := by finset_card
    have huS : u ∈ S := (mem_insert.1 huS').resolve_left fun h0 => huImg (h0 ▸ h0img)
    let b' : Fin (r + (t + 1)) → Fin n → ZMod 2 := fun j =>
      if h : j.val < r + t then b ⟨j.val, h⟩ else u
    refine ⟨b', fun c hc => ?_,
      fun j => by
        simp only [b', Fin.val_castLE,
          dite_eq_left (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right r t))]
        exact hba j,
      fun j => by
        dsimp only [b']
        split_ifs with h
        · simp only [Fin.val_natAdd] at h
          exact hbS ⟨j.val, by omega⟩
        · exact huS⟩
    change (∑ j : Fin ((r + t) + 1), c j • b' j) = 0 at hc
    rw [Fin.sum_univ_castSucc] at hc
    have hclast : c (Fin.last (r + t)) = 0 := by
      rcases ZMod.eq_zero_or_one (c (Fin.last (r + t))) with h0 | h1
      · exact h0
      · exact absurd (mem_image.2 ⟨_, mem_univ _, vec_eq_of_add_eq_zero (by
          simpa [b', h1, linComb] using hc)⟩) huImg
    have hsub0 : (∑ j : Fin (r + t), c j.castSucc • b j) = 0 := by simpa [b', hclast] using hc
    exact funext fun j => Fin.lastCases hclast (fun i => congrFun (hb _ hsub0) i) j

/-- Every subset `S` of `𝔽₂ⁿ \ {0}` with `#S ≥ 2 ^ k` contains a `(k + 1)`-frame. -/
theorem exists_flatFrame_of_card_ge_pow {n k : ℕ} {S : Finset (Fin n → ZMod 2)}
    (h0 : (0 : Fin n → ZMod 2) ∉ S) (hcard : 2 ^ k ≤ #S) :
    ∃ a : Fin (k + 1) → Fin n → ZMod 2, (∀ j, a j ∈ S) ∧ IsFlatFrame a := by
  obtain ⟨b, hb, _, hbS⟩ := exists_extend_flatFrame_in (S := S)
    (a := (Fin.elim0 : Fin 0 → Fin n → ZMod 2)) (fun _ _ => funext fun j => j.elim0) (k + 1)
    fun m hm => by
      rw [card_insert_of_notMem h0, zero_add]
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : m ≤ k)
      omega
  let e : Fin (k + 1) ≃ Fin (0 + (k + 1)) := finCongr (zero_add _).symm
  exact ⟨b ∘ e, fun j => by simpa [e] using hbS j, isFlatFrame_comp_equiv hb e⟩

/-- Any `r`-frame in `𝔽₂ⁿ` extends to a basis `n`-frame agreeing with it on the first `r`
indices. -/
theorem exists_extend_flatFrame {n r : ℕ} (hrn : r ≤ n) {a : Fin r → Fin n → ZMod 2}
    (ha : IsFlatFrame a) :
    ∃ b : Fin n → Fin n → ZMod 2, IsFlatFrame b ∧ ∀ j : Fin r, b (Fin.castLE hrn j) = a j := by
  obtain ⟨b, hb, hba, _⟩ := exists_extend_flatFrame_in (S := univ) ha (n - r) fun m hm => by
    rw [insert_eq_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  let eqv : Fin n ≃ Fin (r + (n - r)) := finCongr (by omega)
  exact ⟨b ∘ eqv, isFlatFrame_comp_equiv hb eqv, fun j => by
    simpa only [Function.comp_apply,
      show eqv (Fin.castLE hrn j) = Fin.castLE (Nat.le_add_right r (n - r)) j from Fin.ext rfl]
      using hba j⟩

/-- Any `r`-frame `a` in `𝔽₂ⁿ` induces an automorphism `E` whose first `r` coordinates are the
dot products `x ↦ ∑ i, a j i * x i`. -/
theorem exists_linearEquiv_dot_eq {n r : ℕ} (hrn : r ≤ n) {a : Fin r → Fin n → ZMod 2}
    (ha : IsFlatFrame a) :
    ∃ E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      ∀ (j : Fin r) (x : Fin n → ZMod 2), (E x) (Fin.castLE hrn j) = ∑ i, a j i * x i := by
  obtain ⟨b, hb, hba⟩ := exists_extend_flatFrame hrn ha
  let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x k => ∑ i : Fin n, b k i * x i
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hMinj : Injective M := (injective_iff_map_eq_zero M).2 fun x hx => funext fun i₀ => by
    obtain ⟨c, hc⟩ := (linCombEquiv ⟨b, hb⟩).surjective (Pi.single i₀ (1 : ZMod 2))
    change linComb b c = Pi.single i₀ 1 at hc
    calc x i₀ = ∑ i : Fin n, (linComb b c) i * x i := by
          rw [hc, sum_eq_single i₀ (fun _ _ hb => by simp [hb]) (by simp)]
          simp
      _ = ∑ k : Fin n, c k * (M x k) := by
          sum_ring [linComb, M, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
      _ = 0 := by simp [hx]
  exact ⟨LinearEquiv.ofBijective M (Finite.injective_iff_bijective.1 hMinj), fun j x => by
    change ∑ i, b (Fin.castLE hrn j) i * x i = _
    rw [hba j]⟩

/-- Number of vectors in `Fin n → ZMod 2` whose first `k` coordinates equal `val`. -/
theorem card_filter_prefix_eq {n k : ℕ} (hkn : k ≤ n) (val : ZMod 2) :
    #{y : Fin n → ZMod 2 | ∀ j : Fin k, y (Fin.castLE hkn j) = val} = 2 ^ (n - k) := by
  let P : Finset (Fin n) := (univ : Finset (Fin k)).map (Fin.castLEEmb hkn)
  rw [show (univ.filter fun y : Fin n → ZMod 2 => ∀ j : Fin k, y (Fin.castLE hkn j) = val) =
      univ.filter fun y : Fin n → ZMod 2 => ∀ i ∈ P, y i = val by
    ext y
    simp only [mem_filter, mem_univ, true_and, P, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h _ ⟨j, hj⟩ => hj ▸ h j, fun h j => h _ ⟨j, rfl⟩⟩,
    Fintype.card_filter_forall_mem_eq P (fun _ => val), ZMod.card, card_compl, Fintype.card_fin]
  simp only [P, card_map, card_univ, Fintype.card_fin]

/-! ### Relative distance basics -/

/-- `relDistRM n d f` is bounded above by the relative Hamming distance to any codeword `P`. -/
theorem relDistRM_le_hammingDist {n d : ℕ} {f P : (Fin n → ZMod 2) → ZMod 2}
    (hP : P ∈ Code.reedMuller (ZMod 2) n d) :
    relDistRM n d f ≤ (hammingDist f P : ℝ) / 2 ^ n := by
  classical
  unfold relDistRM
  gcongr
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact Nat.cast_nonneg _

/-- Every function attains its minimum relative Hamming distance to `RM(n, d)` at some codeword. -/
theorem exists_closest_reedMuller {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ P ∈ Code.reedMuller (ZMod 2) n d, relDistRM n d f = (hammingDist f P : ℝ) / 2 ^ n := by
  classical
  obtain ⟨P, hP, hdist⟩ := Nat.sInf_mem
    (⟨hammingDist f 0, 0, Submodule.zero_mem _, rfl⟩ :
      ((fun g => hammingDist f g) '' (Code.reedMuller (ZMod 2) n d : Set _)).Nonempty)
  refine ⟨P, hP, congrArg (· / (2 : ℝ) ^ n) (IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩)⟩
  rintro _ ⟨g, hg, rfl⟩
  dsimp only at hdist
  exact Nat.cast_le.2 (hdist ▸ Nat.sInf_le ⟨g, hg, rfl⟩)

/-- Relative distance to `RM(n, d)` vanishes iff `f` is a codeword. -/
theorem relDistRM_eq_zero_iff {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    relDistRM n d f = 0 ↔ f ∈ Code.reedMuller (ZMod 2) n d := by
  constructor
  · intro h0
    obtain ⟨P, hP, hdist⟩ := exists_closest_reedMuller (n := n) (d := d) f
    have hnum : (hammingDist f P : ℝ) = 0 :=
      (div_eq_zero_iff.1 (h0 ▸ hdist).symm).resolve_right (by positivity)
    rwa [hammingDist_eq_zero.1 (Nat.cast_eq_zero.1 hnum)]
  · intro hf
    obtain ⟨_, _, hdist⟩ := exists_closest_reedMuller (n := n) (d := d) f
    exact le_antisymm ((relDistRM_le_hammingDist hf).trans_eq (by simp)) (hdist ▸ by positivity)

/-! ### Exact minimum distance, duality, and `k`-wise uniformity -/

/-- Every nonzero binary Reed–Muller codeword of degree `d` in `n` variables has Hamming weight at
least `2 ^ (n - d)`. -/
theorem pow_sub_le_hammingNorm_reedMuller {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) n d) (hf0 : f ≠ 0) :
    2 ^ (n - d) ≤ hammingNorm f := by
  induction n generalizing d with
  | zero =>
    rw [Nat.zero_sub, pow_zero]
    exact Nat.one_le_iff_ne_zero.2 (hammingNorm_ne_zero_iff.2 hf0)
  | succ n ih =>
    rcases d with _ | d
    · obtain ⟨P, hP, rfl⟩ := Code.mem_reedMuller.1 hf
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)] at hf0 ⊢
      have hc : P.coeff 0 ≠ 0 := fun h0 => hf0 <| funext fun _ => by simp [h0]
      simp [hammingNorm, hc, ZMod.card]
    · let g₀ : (Fin n → ZMod 2) → ZMod 2 := fun y => f (Fin.cons (0 : ZMod 2) y)
      let g₁ : (Fin n → ZMod 2) → ZMod 2 := fun y => f (Fin.cons (1 : ZMod 2) y)
      have hsplit : hammingNorm f = hammingNorm g₀ + hammingNorm g₁ := by
        simp only [hammingNorm, card_filter]
        rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ZMod 2)
          (fun p => if f (Fin.cons p.1 p.2) ≠ 0 then 1 else 0)
          (fun x => if f x ≠ 0 then 1 else 0) (fun _ => rfl),
          Fintype.sum_prod_type, show (univ : Finset (ZMod 2)) = {0, 1} by decide,
          sum_pair zero_ne_one]
      have hres (h : (Fin (n + 1) → ZMod 2) → ZMod 2) {k : ℕ}
          (hh : h ∈ Code.reedMuller (ZMod 2) (n + 1) k) :
          (fun y : Fin n → ZMod 2 => h (Fin.cons (0 : ZMod 2) y)) ∈
            Code.reedMuller (ZMod 2) n k := by
        simpa only [insertNthZeroLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_zero,
          cast_eq] using comp_linear_mem_reedMuller hh (insertNthZeroLin (0 : Fin (n + 1)))
      by_cases hh0 : g₀ + g₁ = 0
      · have hsame : g₁ = g₀ := funext fun y => (CharTwo.add_eq_zero.1 (congrFun hh0 y)).symm
        have hg0 : g₀ ≠ 0 := fun hg0 => hf0 <| funext fun x => by
          rw [← Fin.cons_self_tail x]
          rcases ZMod.eq_zero_or_one (x 0) with h0 | h0
          · exact h0.symm ▸ congrFun hg0 (Fin.tail x)
          · exact h0.symm ▸ (congrFun hsame (Fin.tail x)).trans (congrFun hg0 (Fin.tail x))
        by_cases hdn : d + 1 ≤ n
        · rw [hsplit, hsame, ← two_mul, show n + 1 - (d + 1) = (n - (d + 1)) + 1 by omega,
            pow_succ, mul_comm]
          exact Nat.mul_le_mul_left 2 (ih (hres f hf) hg0)
        · rw [show n + 1 - (d + 1) = 0 by omega, pow_zero]
          exact Nat.one_le_iff_ne_zero.2 (hammingNorm_ne_zero_iff.2 hf0)
      · have hdiff : (fun y => g₀ y + g₁ y) ∈ Code.reedMuller (ZMod 2) n d := by
          simpa only [show ∀ y : Fin n → ZMod 2,
              Fin.cons (α := fun _ => ZMod 2) (0 : ZMod 2) y + Pi.single 0 (1 : ZMod 2) =
                Fin.cons (α := fun _ => ZMod 2) (1 : ZMod 2) y from
            fun _ => funext fun i => Fin.cases (by simp) (fun _ => by simp) i, add_comm] using
            hres _ (translate_add_mem_reedMuller hf (Pi.single (0 : Fin (n + 1)) (1 : ZMod 2)))
        have hle : hammingNorm (g₀ + g₁) ≤ hammingNorm g₀ + hammingNorm g₁ := by
          rw [show g₀ + g₁ = -g₀ + g₁ from
                congrArg (· + g₁) (funext fun _ => (CharTwo.neg_eq _).symm),
            ← hammingDist_eq_hammingNorm, ← hammingDist_zero_right g₀, ← hammingDist_zero_left]
          exact hammingDist_triangle g₀ 0 g₁
        rw [Nat.succ_sub_succ]
        exact (ih hdiff hh0).trans (hle.trans_eq hsplit.symm)

private theorem dual_reedMuller_zmod2 {n d : ℕ} (hdn : d < n)
    {h : (Fin n → ZMod 2) → ZMod 2}
    (horth : ∀ g ∈ Code.reedMuller (ZMod 2) n d, ∑ x : Fin n → ZMod 2, h x * g x = 0) :
    h ∈ Code.reedMuller (ZMod 2) n (n - d - 1) := by
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro S hS
  have hSc : #Sᶜ ≤ d := by finset_card
  have hind : (∑ x : Fin n → ZMod 2, h x * ∏ i ∈ Sᶜ, (1 + x i)) =
      ∑ T ∈ S.powerset, h (setInd T) := by
    rw [Fintype.sum_equiv (supportZMod2Equiv n) _
      (fun T => h (setInd T) * ∏ i ∈ Sᶜ, (1 + setInd T i)) fun x => by
        rw [setInd_supportZMod2Equiv]]
    have hprod (T : Finset (Fin n)) :
        (∏ i ∈ Sᶜ, (1 + setInd T i)) = if T ∈ S.powerset then 1 else 0 := by
      by_cases hT : T ⊆ S
      · rw [ite_eq_left (mem_powerset.2 hT)]
        exact prod_eq_one fun i hi => by
          simp [setInd, show i ∉ T from fun h => (mem_compl.1 hi) (hT h)]
      · rw [ite_eq_right fun h => hT (mem_powerset.1 h)]
        obtain ⟨i, hiT, hiS⟩ := not_subset.1 hT
        exact prod_eq_zero (mem_compl.2 hiS) (by simp [setInd, hiT, CharTwo.add_self_eq_zero])
    simp only [hprod, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← hind]
  exact horth _ (Code.mem_reedMuller.2
    ⟨∏ i ∈ Sᶜ, (1 + MvPolynomial.X i), by total_degree, funext fun x => by simp [map_prod]⟩)

private theorem kwise_surjective_reedMuller_zmod2 {n d : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : #S < 2 ^ (d + 1)) :
    Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val) := by
  by_cases hdlt : d < n
  · let res : Code.reedMuller (ZMod 2) n d →ₗ[ZMod 2] (S → ZMod 2) :=
      { toFun := fun g x => g.val x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change Surjective res
    by_contra hnsurj
    obtain ⟨φ, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range res)
      (lt_top_iff_ne_top.2 fun htop => hnsurj (LinearMap.range_eq_top.1 htop))
    let h : (Fin n → ZMod 2) → ZMod 2 := fun x => if hx : x ∈ S then φ (Pi.single ⟨x, hx⟩ 1) else 0
    have hh0 : h ≠ 0 := fun hh0 => hφ0 <| LinearMap.ext fun y => by
      rw [map_eq_sum_single φ y, LinearMap.zero_apply]
      exact sum_eq_zero fun x _ => by
        rw [show φ (Pi.single x 1) = 0 by simpa [h, x.property] using congrFun hh0 x.val, smul_zero]
    have horth : ∀ g ∈ Code.reedMuller (ZMod 2) n d, ∑ x : Fin n → ZMod 2, h x * g x = 0 := by
      intro g hg
      have hmem := hφker ⟨⟨g, hg⟩, rfl⟩
      rw [LinearMap.mem_ker, map_eq_sum_single] at hmem
      rw [← sum_subset (subset_univ S) (fun _ _ hxS => by simp [h, hxS]), ← sum_attach S,
        attach_eq_univ]
      exact (sum_congr rfl fun x _ => by simp [h, x.property, res, mul_comm]).trans hmem
    have hdist := pow_sub_le_hammingNorm_reedMuller (dual_reedMuller_zmod2 hdlt horth) hh0
    have hsupp : hammingNorm h ≤ #S := card_le_card fun x hx => by
      by_contra hxS
      simp [h, hxS] at hx
    rw [show n - (n - d - 1) = d + 1 by omega] at hdist
    omega
  · intro y
    refine ⟨⟨fun x => if hx : x ∈ S then y ⟨x, hx⟩ else 0,
      mem_reedMuller_zmod2_iff_lowDegree.2
        (lowDegree_mono (by simpa using (by omega : n ≤ d)) (mem_lowDegree_self _))⟩,
      funext fun x => by simp [x.property]⟩

open scoped Classical in
/-- Implementation of `minDist_and_kwise_reedMuller_zmod2`. -/
theorem minDist_and_kwise_reedMuller_zmod2_impl {n d : ℕ} (hdn : d ≤ n) :
    Code.minDist (Code.reedMuller (ZMod 2) n d : Set ((Fin n → ZMod 2) → ZMod 2)) =
      ((2 ^ (n - d) : ℕ) : ℕ∞) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val)) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      ∀ y : S → ZMod 2,
        #{g : Code.reedMuller (ZMod 2) n d | (fun x : S => g.val x.val) = y} * 2 ^ #S =
          Fintype.card (Code.reedMuller (ZMod 2) n d)) := by
  refine ⟨le_antisymm ?_ ((Code.le_minDist_iff_hammingNorm _).2 fun f hf hf0 =>
      Nat.cast_le.2 (pow_sub_le_hammingNorm_reedMuller hf hf0)),
    kwise_surjective_reedMuller_zmod2, fun S hS y => ?_⟩
  · let P : MvPolynomial (Fin n) (ZMod 2) := ∏ i : Fin d, MvPolynomial.X (Fin.castLE hdn i)
    have hnorm : hammingNorm (fun x => MvPolynomial.eval x P) = 2 ^ (n - d) := by
      rw [hammingNorm, show (univ.filter fun x : Fin n → ZMod 2 => MvPolynomial.eval x P ≠ 0) =
          univ.filter fun x : Fin n → ZMod 2 => ∀ j : Fin d, x (Fin.castLE hdn j) = 1 by
        ext x
        simp only [mem_filter, mem_univ, true_and, P, map_prod, MvPolynomial.eval_X,
          prod_ne_zero_iff, ForMathlib.ZMod.ne_zero_iff_eq_one, forall_const],
        card_filter_prefix_eq hdn 1]
    exact (Code.minDist_le_hammingDist
      (Code.eval_mem_reedMuller (by total_degree : P.totalDegree ≤ d)) (Submodule.zero_mem _)
      (hammingNorm_pos_iff.1 (hnorm ▸ pow_pos (by norm_num) _))).trans_eq
      (by rw [hammingDist_zero_right, hnorm])
  · let res : Code.reedMuller (ZMod 2) n d →+ (S → ZMod 2) :=
      { toFun := fun g x => g.val x.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    simpa only [res, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.card_fun, Fintype.card_coe,
      ZMod.card] using AddMonoidHom.card_filter_eq_mul_card_of_surjective res
        (kwise_surjective_reedMuller_zmod2 S hS) y

/-! ### AKKLR `(d + 1)`-flat exact characterization -/

/-- Every binary Reed–Muller codeword of degree `d` has vanishing parity sum over every
`(d + 1)`-dimensional affine flat. -/
theorem flatSum_eq_zero_of_mem_reedMuller {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) n d) (x₀ : Fin n → ZMod 2) (v : FlatFrame n (d + 1)) :
    flatSum f x₀ v.val = 0 := by
  have hmob := (mem_reedMuller_zmod2_iff_subsetMobius.1
    (comp_affine_mem_reedMuller hf x₀ (linComb v.val))) univ (by simp)
  rw [powerset_univ] at hmob
  exact (Fintype.sum_equiv (supportZMod2Equiv (d + 1))
    (fun c => f (x₀ + linComb v.val c)) (fun T => f (x₀ + linComb v.val (setInd T)))
    fun c => by rw [setInd_supportZMod2Equiv]).trans hmob

/-- Implementation of `mem_reedMuller_zmod2_iff_forall_flatSum`. -/
theorem mem_reedMuller_zmod2_iff_forall_flatSum_impl {n d : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      ∀ (x₀ : Fin n → ZMod 2) (v : FlatFrame n (d + 1)), flatSum f x₀ v.val = 0 := by
  refine ⟨flatSum_eq_zero_of_mem_reedMuller, fun hall => ?_⟩
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro S hS
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq (by omega : d + 1 ≤ #S)
  let e : Fin (d + 1) ≃ S₀ := (Fintype.equivFinOfCardEq (by simpa using hS₀card)).symm
  let v : Fin (d + 1) → Fin n → ZMod 2 := fun j => Pi.single (e j).val 1
  have hv_inj : Injective (fun j => (e j).val) := Subtype.val_injective.comp e.injective
  have hlin (c : Fin (d + 1) → ZMod 2) (i : Fin n) :
      linComb v c i = if h : i ∈ S₀ then c (e.symm ⟨i, h⟩) else 0 := by
    simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v, Pi.single_apply]
    by_cases h : i ∈ S₀
    · rw [dite_eq_left h, sum_eq_single (e.symm ⟨i, h⟩)
        (fun j _ hj => by simp [show i ≠ (e j).val from fun heq =>
          hj (e.symm_apply_eq.2 (Subtype.ext heq)).symm]) (by simp)]
      simp
    · rw [dite_eq_right h]
      exact sum_eq_zero fun j _ => by
        simp [show i ≠ (e j).val from fun heq => h (heq ▸ (e j).property)]
  have hsum : (∑ T ∈ S.powerset, f (setInd T)) =
      ∑ p ∈ (S \ S₀).powerset ×ˢ (univ : Finset (Fin (d + 1) → ZMod 2)),
        f (setInd p.1 + linComb v p.2) :=
    sum_nbij' (fun T => (T \ S₀, fun j => if (e j).val ∈ T then 1 else 0))
      (fun p => p.1 ∪ (univ.filter fun j => p.2 j = 1).image fun j => (e j).val)
      (fun _ hT => mem_product.2
        ⟨mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 hT) Subset.rfl), mem_univ _⟩)
      (fun _ hp => mem_powerset.2 (union_subset
        ((mem_powerset.1 (mem_product.1 hp).1).trans sdiff_subset) fun _ hi => by
          obtain ⟨j, _, rfl⟩ := mem_image.1 hi
          exact hS₀sub (e j).property))
      (fun T _ => by
        ext i
        simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and]
        by_cases hi : i ∈ S₀
        · refine ⟨?_, fun h => Or.inr ⟨e.symm ⟨i, hi⟩, by simp [h], by simp⟩⟩
          rintro (⟨_, hni⟩ | ⟨j, hj, rfl⟩)
          · exact absurd hi hni
          · by_contra h
            simp [h] at hj
        · refine ⟨?_, fun h => Or.inl ⟨h, hi⟩⟩
          rintro (⟨h, _⟩ | ⟨j, _, rfl⟩)
          · exact h
          · exact absurd (e j).property hi)
      (fun p hp => Prod.ext
        (by
          ext i
          have hT₁ := mem_powerset.1 (mem_product.1 hp).1
          simp only [mem_sdiff, mem_union, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨h, hni⟩ => h.resolve_right fun ⟨j, _, hj⟩ => hni (hj ▸ (e j).property),
            fun h => ⟨Or.inl h, (mem_sdiff.1 (hT₁ h)).2⟩⟩)
        (funext fun j => by
          have hT₁ := mem_powerset.1 (mem_product.1 hp).1
          have hnot : (e j).val ∉ p.1 := fun h => (mem_sdiff.1 (hT₁ h)).2 (e j).property
          simp only [mem_union, hnot, false_or, mem_image, mem_filter, mem_univ, true_and,
            hv_inj.eq_iff, exists_eq_right]
          rcases ZMod.eq_zero_or_one (p.2 j) with h | h <;> simp [h]))
      fun T _ => congrArg f <| funext fun i => by
        simp only [Pi.add_apply, hlin, setInd, mem_sdiff]
        by_cases hi : i ∈ S₀ <;> simp [hi]
  rw [hsum, sum_product]
  exact sum_eq_zero fun T₁ _ => hall (setInd T₁) ⟨v, isFlatFrame_single_inj hv_inj⟩

end Cslib.PropertyTesting.ReedMuller.Internal
