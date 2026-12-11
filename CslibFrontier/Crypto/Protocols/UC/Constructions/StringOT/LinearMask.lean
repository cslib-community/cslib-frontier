/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

/-!
# Linear-Algebraic Masking, Disjoint-Support Bound, and Kernel Closeness for String OT

Internal algebraic and probabilistic support for the unconditional UC realization of fixed-length
string OT (`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/Realize.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOT.branchMat`: systematic `l × (2l + M)` binary matrices
  `[I_l | H | 0]` (`false`) and `[0 | H | I_l]` (`true`).
* `Cslib.Crypto.Protocols.UC.StringOT.IsSurjOn`: full-row-rank condition on unrevealed coordinates.
* `Cslib.Crypto.Protocols.UC.StringOT.GoodMatrices`: disjoint-support non-collapsing property for
  `(H₀, H₁)`.
* `Cslib.Crypto.Protocols.UC.StringOT.affSet`, `fibSet`, `sampleFinset`: affine cosets, linear
  fibers, and unit-cost uniform sampling on nonempty finite sets.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOT.branchMask_ofFn`, `maskMsg_ofFn`: exact agreement between
  `branchMask` / `maskMsg` and matrix multiplication by `branchMat`.
* `Cslib.Crypto.Protocols.UC.StringOT.isSurjOn_branchMat_empty`, `isSurjOn_iff_forall_ne_zero`,
  `goodMatrices_implies_surj`, `prob_not_goodMatrices_le`: rank criterion and `2^{-(κ + 1)}`
  failure probability bound for `M = 6l + 3(κ + 1)`.
* `Cslib.Crypto.Protocols.UC.StringOT.uniform_affSet_eq_bind_fibSet`,
  `uniform_fibSet_eq_bind_insert`, `uniform_affSet_eq_bind_insert`, `uniform_mask_disintegrate`:
  exact coset and fiber disintegration laws.
* `Cslib.Crypto.Protocols.UC.StringOT.closeTo_eval_run_kernel`, `closeTo_step_of_exact`,
  `closeTo_bind_split_event`, `advantage_le_of_closeTo`: budgeted kernel statistical closeness.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOT

open Cslib.BitString
open Cslib.BitString.LinearHash
open Cslib.Probability
open scoped Matrix NNReal ENNReal

/-! ### Boolean-ring isomorphism to `ZMod 2` and systematic branch matrices -/

/-- Ring isomorphism between the Boolean ring `Bool` and `ZMod 2`. -/
private def boolEquivZMod2 : Bool ≃+* ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl
  map_mul' a b := by cases a <;> cases b <;> decide
  map_add' a b := by cases a <;> cases b <;> decide

private theorem boolEquivZMod2_eq_zero_iff (b : Bool) : boolEquivZMod2 b = 0 ↔ b = false := by
  cases b <;> decide

/-- Systematic branch matrix `[I_l | H | 0]` (`false`) or `[0 | H | I_l]` (`true`). -/
@[expose] def branchMat (b : Bool) (l M : ℕ) (H : Fin l → BitString M) :
    Fin l → BitString (2 * l + M) := fun j i =>
  if _ : i.val < l then
    if !b then decide (j.val = i.val) else false
  else if _ : i.val < l + M then
    H j ⟨i.val - l, by omega⟩
  else
    if b then decide (j.val = i.val - (l + M)) else false

theorem branchMat_mid (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (j : Fin l) (t : Fin M) :
    branchMat b l M H j ⟨l + t.val, by omega⟩ = H j t := by
  have h1 : ¬ (l + t.val < l) := by omega
  have h2 : l + t.val < l + M := by omega
  simp only [branchMat, h1, h2, ↓reduceDIte]
  congr 1
  ext
  simp

private theorem ofList_branchHead_ofFn (b : Bool) (l M : ℕ) (r : BitString (2 * l + M)) :
    ofList l (branchHead b l M (List.ofFn r)) =
      fun j : Fin l => if b then r ⟨l + M + j.val, by omega⟩ else r ⟨j.val, by omega⟩ := by
  funext j
  cases b
  · have hlt : j.val < 2 * l + M := by omega
    simp [branchHead, ofList, List.getD_eq_getElem?_getD, j.isLt, hlt]
  · have hlt : j.val < (((List.ofFn r).drop (l + M)).take l).length := by
      simp
      omega
    simp only [branchHead, ↓reduceIte, ofList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_take, List.getElem_drop,
      List.getElem_ofFn]

private theorem branchMid_ofFn (l M : ℕ) (r : BitString (2 * l + M)) :
    branchMid l M (List.ofFn r) = List.ofFn (fun t : Fin M => r ⟨l + t.val, by omega⟩) := by
  refine List.ext_getElem (by simp [branchMid]; omega) fun i hi _ => ?_
  simp [branchMid]

private theorem branchMat_dotProduct_split (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (r : BitString (2 * l + M)) (j : Fin l) :
    branchMat b l M H j ⬝ᵥ r =
      (∑ i : Fin l, branchMat b l M H j ⟨i.val, by omega⟩ * r ⟨i.val, by omega⟩) +
      (∑ t : Fin M, H j t * r ⟨l + t.val, by omega⟩) +
      (∑ i : Fin l, branchMat b l M H j ⟨l + M + i.val, by omega⟩ *
        r ⟨l + M + i.val, by omega⟩) := by
  let e : Fin ((l + M) + l) ≃ Fin (2 * l + M) := finCongr (by omega)
  rw [dotProduct, ← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : e (Fin.castAdd l (Fin.natAdd l t)) = ⟨l + t.val, by omega⟩ := Fin.ext rfl
  rw [he, branchMat_mid]

private theorem branchMat_dotProduct (b : Bool) (l M : ℕ) (H : Fin l → BitString M)
    (r : BitString (2 * l + M)) (j : Fin l) :
    branchMat b l M H j ⬝ᵥ r =
      (if b then r ⟨l + M + j.val, by omega⟩ else r ⟨j.val, by omega⟩) +
        H j ⬝ᵥ (fun t : Fin M => r ⟨l + t.val, by omega⟩) := by
  rw [branchMat_dotProduct_split]
  have hleft : (∑ i : Fin l, branchMat b l M H j ⟨i.val, by omega⟩ * r ⟨i.val, by omega⟩) =
      if !b then r ⟨j.val, by omega⟩ else false := by
    cases b
    · rw [Finset.sum_eq_single j]
      · simp [branchMat, j.isLt, Bool.mul_eq_and]
      · intro i _ hij
        have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [branchMat, i.isLt, hne, Bool.mul_eq_and, Bool.zero_eq_false]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · simp [branchMat, Bool.mul_eq_and]
  have hright : (∑ i : Fin l, branchMat b l M H j ⟨l + M + i.val, by omega⟩ *
      r ⟨l + M + i.val, by omega⟩) = if b then r ⟨l + M + j.val, by omega⟩ else false := by
    cases b
    · refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : ¬ (l + M + i.val < l) := by omega
      have h2 : ¬ (l + M + i.val < l + M) := by omega
      simp [branchMat, h1, h2, Bool.mul_eq_and, Bool.zero_eq_false]
    · rw [Finset.sum_eq_single j]
      · have h1 : ¬ (l + M + j.val < l) := by omega
        have h2 : ¬ (l + M + j.val < l + M) := by omega
        have hsub : l + M + j.val - (l + M) = j.val := by omega
        simp [branchMat, h1, h2, hsub, Bool.mul_eq_and]
      · intro i _ hij
        have h1 : ¬ (l + M + i.val < l) := by omega
        have h2 : ¬ (l + M + i.val < l + M) := by omega
        have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [branchMat, h1, h2, hne, Bool.mul_eq_and, Bool.zero_eq_false]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  rw [hleft, hright]
  cases b <;> simp [dotProduct, add_comm, Bool.zero_eq_false]

/-- `branchMask` on `List.ofFn r` equals `LinearHash.hash` of `branchMat`. -/
theorem branchMask_ofFn (b : Bool) (l M : ℕ) (seed : List Bool)
    (r : BitString (2 * l + M)) :
    branchMask b l M seed (List.ofFn r) =
      List.ofFn (LinearHash.hash (branchMat b l M (block (ofList (l * M) seed))) r) := by
  unfold branchMask
  rw [branchMid_ofFn, wordHash_eq_ofFn, listXor_pair, ofList_ofFn, ofList_branchHead_ofFn]
  congr 1
  funext j
  exact (branchMat_dotProduct b l M (block (ofList (l * M) seed)) r j).symm

/-- `maskMsg` on `List.ofFn r` equals `ofList l m + hash (branchMat ...) r`. -/
theorem maskMsg_ofFn (b : Bool) (l M : ℕ) (m seed : List Bool)
    (r : BitString (2 * l + M)) :
    maskMsg b l M m seed (List.ofFn r) =
      List.ofFn (ofList l m +
        LinearHash.hash (branchMat b l M (block (ofList (l * M) seed))) r) := by
  unfold maskMsg
  rw [branchMask_ofFn, listXor_pair, ofList_ofFn]

/-! ### Full-row-rank surjectivity on unrevealed coordinates -/

/-- Zero out the revealed coordinates `S` of a bit vector. -/
@[expose] def maskAt {N : ℕ} (S : Finset (Fin N)) (x : BitString N) : BitString N :=
  fun i => if i ∈ S then false else x i

/-- `A` is surjective when restricted to the unrevealed coordinates `Sᶜ`. -/
@[expose] def IsSurjOn {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) : Prop :=
  Function.Surjective fun x : BitString N => LinearHash.hash A (maskAt S x)

theorem isSurjOn_antitone {l N : ℕ} {A : Fin l → BitString N} {S T : Finset (Fin N)}
    (hST : S ⊆ T) (hT : IsSurjOn A T) : IsSurjOn A S := fun y => by
  obtain ⟨x, hx⟩ := hT y
  refine ⟨maskAt T x, ?_⟩
  dsimp only at hx ⊢
  have hmask : maskAt S (maskAt T x) = maskAt T x := by
    funext i
    by_cases hiT : i ∈ T
    · simp [maskAt, hiT]
    · have hiS : i ∉ S := fun h => hiT (hST h)
      simp [maskAt, hiS, hiT]
  rw [hmask, hx]

/-- On `S = ∅`, both systematic branch matrices are surjective for every hash key `H`. -/
theorem isSurjOn_branchMat_empty (b : Bool) (l M : ℕ) (H : Fin l → BitString M) :
    IsSurjOn (branchMat b l M H) ∅ := fun y => by
  let x : BitString (2 * l + M) := fun i =>
    if h1 : i.val < l then if !b then y ⟨i.val, h1⟩ else false
    else if _ : i.val < l + M then false
    else if b then y ⟨i.val - (l + M), by omega⟩ else false
  refine ⟨x, funext fun j => ?_⟩
  dsimp only
  have hmask : maskAt (∅ : Finset (Fin (2 * l + M))) x = x := funext fun i => by simp [maskAt]
  rw [hmask, LinearHash.hash, branchMat_dotProduct]
  have hmid : H j ⬝ᵥ (fun t : Fin M => x ⟨l + t.val, by omega⟩) = false := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 : ¬ (l + t.val < l) := by omega
    have h2 : l + t.val < l + M := by omega
    simp [x, h1, h2, Bool.mul_eq_and, Bool.zero_eq_false]
  rw [hmid, Bool.zero_eq_false.symm, add_zero]
  cases b
  · simp [x, j.isLt]
  · have h1 : ¬ (l + M + j.val < l) := by omega
    have h2 : ¬ (l + M + j.val < l + M) := by omega
    simp [x, h1, h2]

private def restrictedZMod2Mat {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) :
    Matrix (Fin l) (Fin N) (ZMod 2) :=
  Matrix.of fun j i => if i ∈ S then 0 else boolEquivZMod2 (A j i)

private theorem isSurjOn_iff_surj_mulVecLin {l N : ℕ} (A : Fin l → BitString N)
    (S : Finset (Fin N)) :
    IsSurjOn A S ↔ Function.Surjective (restrictedZMod2Mat A S).mulVecLin := by
  have hmul (x : BitString N) :
      boolEquivZMod2 ∘ LinearHash.hash A (maskAt S x) =
        (restrictedZMod2Mat A S).mulVec (boolEquivZMod2 ∘ x) := by
    funext j
    simp only [Function.comp_apply, LinearHash.hash, dotProduct, Matrix.mulVec,
      restrictedZMod2Mat, Matrix.of_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [maskAt, hi, boolEquivZMod2]
    · simp [maskAt, hi]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (boolEquivZMod2.symm ∘ y)
    dsimp only at hx
    refine ⟨boolEquivZMod2 ∘ x, ?_⟩
    change (restrictedZMod2Mat A S).mulVec (boolEquivZMod2 ∘ x) = y
    rw [← hmul x, hx]
    funext j
    simp
  · intro h y
    obtain ⟨x, hx⟩ := h (boolEquivZMod2 ∘ y)
    refine ⟨boolEquivZMod2.symm ∘ x, funext fun j => ?_⟩
    dsimp only
    apply boolEquivZMod2.injective
    have hxj := congrFun (hmul (boolEquivZMod2.symm ∘ x)) j
    have hcomp : boolEquivZMod2 ∘ (boolEquivZMod2.symm ∘ x) = x := by
      funext i
      simp
    rw [hcomp] at hxj
    exact hxj.trans (congrFun hx j)

private theorem surj_mulVecLin_iff_ker_transpose_bot {l N : ℕ}
    (M : Matrix (Fin l) (Fin N) (ZMod 2)) :
    Function.Surjective M.mulVecLin ↔ LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Function.Surjective M.mulVecLin ↔
      Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = l := by
    constructor
    · intro h
      rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_fin_fun]
    · intro h
      exact LinearMap.range_eq_top.mp
        (Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]))
  have h2 : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have h3 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  simp only [Module.finrank_fin_fun] at h3
  rw [h1, h2]
  constructor
  · intro hr
    have hk : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hk
  · intro hk
    rw [hk, finrank_bot, add_zero] at h3
    exact h3

/-- Rank criterion over `GF(2)`: `A` is surjective outside `S` iff every nonzero row combination
has a `true` entry outside `S`. -/
theorem isSurjOn_iff_forall_ne_zero {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) :
    IsSurjOn A S ↔ ∀ u : BitString l, u ≠ 0 → ∃ i : Fin N, i ∉ S ∧ (∑ j, u j * A j i) = true := by
  rw [isSurjOn_iff_surj_mulVecLin, surj_mulVecLin_iff_ker_transpose_bot]
  constructor
  · intro hker u hu
    have hu' : boolEquivZMod2 ∘ u ≠ 0 := fun h => hu <| funext fun j =>
      (boolEquivZMod2_eq_zero_iff (u j)).mp (congrFun h j)
    have hne : (restrictedZMod2Mat A S)ᵀ.mulVec (boolEquivZMod2 ∘ u) ≠ 0 := fun h =>
      hu' ((Submodule.eq_bot_iff _).mp hker (boolEquivZMod2 ∘ u) h)
    obtain ⟨i, hi⟩ : ∃ i : Fin N, (restrictedZMod2Mat A S)ᵀ.mulVec (boolEquivZMod2 ∘ u) i ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have hiS : i ∉ S := fun hmem => hi (by
      simp [Matrix.mulVec, dotProduct, restrictedZMod2Mat, hmem])
    refine ⟨i, hiS, ?_⟩
    have hval : (restrictedZMod2Mat A S)ᵀ.mulVec (boolEquivZMod2 ∘ u) i =
        boolEquivZMod2 (∑ j, u j * A j i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, restrictedZMod2Mat,
        Matrix.of_apply, hiS, ↓reduceIte, Function.comp_apply, map_sum, map_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hval] at hi
    cases hsum : (∑ j, u j * A j i)
    · exfalso
      rw [hsum] at hi
      exact hi rfl
    · rfl
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    let u : BitString l := boolEquivZMod2.symm ∘ v
    have hu0 : u ≠ 0 := fun hu => hv0 <| funext fun j => by
      have hj := congrFun hu j
      have hz : boolEquivZMod2 (u j) = 0 := by
        rw [hj]
        rfl
      simpa [u] using hz
    obtain ⟨i, hiS, hi1⟩ := h u hu0
    have hvi : (restrictedZMod2Mat A S)ᵀ.mulVec v i = 0 := congrFun hv i
    have hval : (restrictedZMod2Mat A S)ᵀ.mulVec v i = boolEquivZMod2 (∑ j, u j * A j i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, restrictedZMod2Mat,
        Matrix.of_apply, hiS, ↓reduceIte, map_sum, map_mul, u, Function.comp_apply,
        RingEquiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hval, hi1] at hvi
    exact absurd hvi (by decide)

/-! ### Disjoint-support non-collapsing matrices and `2^{-(κ + 1)}` failure bound -/

/-- Every pair of nonzero linear combinations of rows of `(H₀, H₁)` shares at least one coordinate
where both evaluate to `true`. -/
@[expose] def GoodMatrices {l M : ℕ} (H₀ H₁ : Fin l → BitString M) : Prop :=
  ∀ u v : BitString l, u ≠ 0 → v ≠ 0 →
    ∃ t : Fin M, (∑ j, u j * H₀ j t) = true ∧ (∑ j, v j * H₁ j t) = true

/-- Under `GoodMatrices H₀ H₁`, for any disjoint revealed sets `S₀, S₁`, at least one branch
matrix remains surjective on its unrevealed coordinates. -/
theorem goodMatrices_implies_surj {l M : ℕ} {H₀ H₁ : Fin l → BitString M}
    (hgood : GoodMatrices H₀ H₁) {S₀ S₁ : Finset (Fin (2 * l + M))} (hdisj : Disjoint S₀ S₁) :
    IsSurjOn (branchMat false l M H₀) S₀ ∨ IsSurjOn (branchMat true l M H₁) S₁ := by
  by_contra hnot
  push Not at hnot
  rw [isSurjOn_iff_forall_ne_zero, isSurjOn_iff_forall_ne_zero] at hnot
  push Not at hnot
  obtain ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩ := hnot
  obtain ⟨t, ht0, ht1⟩ := hgood u v hu hv
  let idx : Fin (2 * l + M) := ⟨l + t.val, by omega⟩
  have h0 : idx ∈ S₀ := by
    by_contra hmem
    have hfalse := huS idx hmem
    have heq : (∑ j, u j * branchMat false l M H₀ j idx) = ∑ j, u j * H₀ j t :=
      Finset.sum_congr rfl fun j _ => by rw [branchMat_mid]
    rw [heq, ht0] at hfalse
    exact hfalse rfl
  have h1 : idx ∈ S₁ := by
    by_contra hmem
    have hfalse := hvS idx hmem
    have heq : (∑ j, v j * branchMat true l M H₁ j idx) = ∑ j, v j * H₁ j t :=
      Finset.sum_congr rfl fun j _ => by rw [branchMat_mid]
    rw [heq, ht1] at hfalse
    exact hfalse rfl
  exact Finset.disjoint_left.mp hdisj h0 h1

private theorem card_disjoint_bitPair (M : ℕ) :
    (Finset.univ.filter fun p : BitString M × BitString M =>
      ∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true)).card = 3 ^ M := by
  let Valid := {ab : Bool × Bool // ¬ (ab.1 = true ∧ ab.2 = true)}
  have hcardV : Fintype.card Valid = 3 := by decide
  let e : {p : BitString M × BitString M //
      ∀ t : Fin M, ¬ (p.1 t = true ∧ p.2 t = true)} ≃ (Fin M → Valid) :=
    { toFun p t := ⟨(p.val.1 t, p.val.2 t), p.prop t⟩
      invFun f := ⟨(fun t => (f t).val.1, fun t => (f t).val.2), fun t => (f t).prop⟩
      left_inv p := by ext t <;> rfl
      right_inv f := by ext t <;> rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype] at hcard
  simpa only [Fintype.card_fun, hcardV, Fintype.card_fin] using hcard

private theorem prob_pair_disjoint_fixed {l M : ℕ} (u v : BitString l)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))).toOuterMeasure
      {p | ∀ t : Fin M, ¬ ((∑ j, u j * p.1 j t) = true ∧ (∑ j, v j * p.2 j t) = true)} =
      ((3 : ℝ≥0∞) / 4) ^ M := by
  let Φ : ((Fin l → BitString M) × (Fin l → BitString M)) →+ (BitString M × BitString M) :=
    { toFun p := (fun t => ∑ j, u j * p.1 j t, fun t => ∑ j, v j * p.2 j t)
      map_zero' := by ext t <;> simp
      map_add' p q := by ext t <;> simp [mul_add, Finset.sum_add_distrib] }
  have hex (w : BitString l) (hw : w ≠ 0) : ∃ j, w j = true := by
    by_contra! h
    exact hw (funext fun j => Bool.eq_false_iff.mpr (h j))
  obtain ⟨j₀, hj₀⟩ := hex u hu
  obtain ⟨j₁, hj₁⟩ := hex v hv
  have hsum (w : BitString l) (j' : Fin l) (hj' : w j' = true) (c : Bool) :
      (∑ j, w j * (if j = j' then c else false)) = c := by
    rw [Finset.sum_eq_single j']
    · simp [hj', Bool.mul_eq_and]
    · intro j _ hne
      simp [hne, Bool.mul_eq_and, Bool.zero_eq_false]
    · intro h
      exact absurd (Finset.mem_univ j') h
  have hsurj : Function.Surjective Φ := fun ⟨a, b⟩ =>
    ⟨(fun j t => if j = j₀ then a t else false, fun j t => if j = j₁ then b t else false),
      Prod.ext (funext fun t => hsum u j₀ hj₀ (a t)) (funext fun t => hsum v j₁ hj₁ (b t))⟩
  let S : Set (BitString M × BitString M) := {q | ∀ t : Fin M, ¬ (q.1 t = true ∧ q.2 t = true)}
  rw [show {p | ∀ t : Fin M, ¬ ((∑ j, u j * p.1 j t) = true ∧ (∑ j, v j * p.2 j t) = true)} =
      Φ ⁻¹' S from rfl, ← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_map_addHom Φ hsurj, PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, S, Set.mem_ofPred_eq]
  rw [show (Finset.univ.filter fun q : BitString M × BitString M =>
      ∀ t : Fin M, ¬ (q.1 t = true ∧ q.2 t = true)).card = 3 ^ M from card_disjoint_bitPair M,
    show (Fintype.card (BitString M × BitString M) : ℝ≥0∞) = (4 : ℝ≥0∞) ^ M by
      exact_mod_cast (by simp [Fintype.card_prod, ← mul_pow] :
        Fintype.card (BitString M × BitString M) = 4 ^ M),
    ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow, mul_comm]
  norm_cast

private theorem prob_not_goodMatrices_fintype_le (l κ : ℕ) :
    let M := 6 * l + 3 * (κ + 1)
    (PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))).toOuterMeasure
        {p | ¬ GoodMatrices p.1 p.2} ≤ (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  intro M
  let μ := PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))
  let Q := {q : BitString l × BitString l // q.1 ≠ 0 ∧ q.2 ≠ 0}
  let E (q : Q) : Set ((Fin l → BitString M) × (Fin l → BitString M)) :=
    {p | ∀ t : Fin M, ¬ ((∑ j, q.val.1 j * p.1 j t) = true ∧ (∑ j, q.val.2 j * p.2 j t) = true)}
  have hsub : {p : (Fin l → BitString M) × (Fin l → BitString M) | ¬ GoodMatrices p.1 p.2} ⊆
      ⋃ q : Q, E q := fun p hp => by
    unfold GoodMatrices at hp
    push Not at hp
    obtain ⟨u, v, hu, hv, h⟩ := hp
    exact Set.mem_iUnion.mpr ⟨⟨(u, v), hu, hv⟩, fun t ⟨h1, h2⟩ => h t h1 h2⟩
  have h1 : (4 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ 6 ≤ 1 := by
    have hq : ((4 : ℝ≥0) * ((3 : ℝ≥0) / 4) ^ 6 : ℝ≥0) ≤ 1 :=
      NNReal.coe_le_coe.mp (by norm_num [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div])
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_one] using ENNReal.coe_le_coe.mpr hq
  have h2 : ((3 : ℝ≥0∞) / 4) ^ 3 ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hq : (((3 : ℝ≥0) / 4) ^ 3 : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹ :=
      NNReal.coe_le_coe.mp (by norm_num [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_inv])
    simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr hq
  have hcast : (Fintype.card Q : ℝ≥0∞) ≤ (4 : ℝ≥0∞) ^ l := by
    have hcard : Fintype.card Q ≤ 4 ^ l := (Fintype.card_subtype_le _).trans_eq
      (by simp [Fintype.card_prod, ← mul_pow])
    exact_mod_cast hcard
  calc μ.toOuterMeasure {p | ¬ GoodMatrices p.1 p.2}
      ≤ μ.toOuterMeasure (⋃ q : Q, E q) := μ.toOuterMeasure.mono hsub
    _ ≤ ∑' q : Q, μ.toOuterMeasure (E q) := MeasureTheory.measure_iUnion_le _
    _ = (Fintype.card Q : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ M := by
        rw [tsum_fintype, Finset.sum_congr rfl fun q _ =>
          prob_pair_disjoint_fixed q.val.1 q.val.2 q.prop.1 q.prop.2]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ≥0∞) ^ l * ((3 : ℝ≥0∞) / 4) ^ M := by gcongr
    _ = (4 * ((3 : ℝ≥0∞) / 4) ^ 6) ^ l * (((3 : ℝ≥0∞) / 4) ^ 3) ^ (κ + 1) := by
        rw [pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
    _ ≤ 1 ^ l * ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1) := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by rw [one_pow, one_mul]

/-- Uniform independent `(seed0, seed1)` of length `l * (6 * l + 3 * (κ + 1))` fail
`GoodMatrices` with probability at most `2^{-(κ + 1)}`. -/
theorem prob_not_goodMatrices_le (l κ : ℕ) :
    let M := 6 * l + 3 * (κ + 1)
    ((uniformList (l * M)).bind fun s0 =>
      (uniformList (l * M)).map fun s1 => (s0, s1)).toOuterMeasure
        {p | ¬ GoodMatrices (block (ofList (l * M) p.1)) (block (ofList (l * M) p.2))} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  intro M
  let μ := PMF.uniformOfFintype ((Fin l → BitString M) × (Fin l → BitString M))
  have h1 : uniformList (l * M) =
      (PMF.uniformOfFintype (Fin l → BitString M)).map
        (fun H => List.ofFn (blocksEquiv.symm H)) := by
    unfold uniformList
    rw [← PMF.uniformOfFintype_map_equiv blocksEquiv.symm, PMF.map_comp]
    rfl
  have hlaw : (uniformList (l * M)).bind (fun s0 => (uniformList (l * M)).map fun s1 => (s0, s1)) =
      μ.map fun p => (List.ofFn (blocksEquiv.symm p.1), List.ofFn (blocksEquiv.symm p.2)) := by
    rw [h1, show μ = _ from (PMF.uniformOfFintype_prod _ _).symm]
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  have hpre : (fun p : (Fin l → BitString M) × (Fin l → BitString M) =>
      (List.ofFn (blocksEquiv.symm p.1), List.ofFn (blocksEquiv.symm p.2))) ⁻¹'
      {p | ¬ GoodMatrices (block (ofList (l * M) p.1)) (block (ofList (l * M) p.2))} =
      {p | ¬ GoodMatrices p.1 p.2} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ofList_ofFn, block_blocksEquiv_symm]
  rw [hpre]
  exact prob_not_goodMatrices_fintype_le l κ

/-! ### Affine coset and linear fiber disintegration -/

/-- All `N`-bit vectors agreeing with `k` on revealed indices `S`. -/
@[expose] def affSet {N : ℕ} (S : Finset (Fin N)) (k : BitString N) : Finset (BitString N) :=
  Finset.univ.filter fun r => ∀ i ∈ S, r i = k i

theorem affSet_nonempty {N : ℕ} (S : Finset (Fin N)) (k : BitString N) :
    (affSet S k).Nonempty :=
  ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun _ _ => rfl⟩⟩

theorem affSet_empty {N : ℕ} (k : BitString N) : affSet ∅ k = Finset.univ := by
  ext r
  simp [affSet]

/-- All `N`-bit vectors in `affSet S k` whose `A`-hash equals `y`. -/
@[expose] def fibSet {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) (k : BitString N)
    (y : BitString l) : Finset (BitString N) :=
  (affSet S k).filter fun r => LinearHash.hash A r = y

private def kerSet {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) :
    Finset (BitString N) :=
  fibSet A S 0 0

private theorem kerSet_nonempty {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N)) :
    (kerSet A S).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun _ _ => rfl⟩, ?_⟩⟩
  funext j
  simp [LinearHash.hash, dotProduct]

theorem hash_add {l N : ℕ} (A : Fin l → BitString N) (x y : BitString N) :
    LinearHash.hash A (x + y) = LinearHash.hash A x + LinearHash.hash A y := by
  funext j
  simp [LinearHash.hash, dotProduct_add]

theorem add_self_bitString {N : ℕ} (x : BitString N) : x + x = 0 := by
  funext i
  exact Bool.xor_self (x i)

private theorem card_fibSet_eq_card_kerSet {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} (hsurj : IsSurjOn A S) (k : BitString N) (y : BitString l) :
    (fibSet A S k y).card = (kerSet A S).card := by
  obtain ⟨x₀, hx₀⟩ := hsurj (y + LinearHash.hash A k)
  dsimp only at hx₀
  let r₀ : BitString N := k + maskAt S x₀
  have hr₀_aff : r₀ ∈ affSet S k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp [r₀, maskAt, hi, Bool.add_eq_xor]
  have hr₀_hash : LinearHash.hash A r₀ = y := by
    rw [show r₀ = k + maskAt S x₀ from rfl, hash_add, hx₀, add_comm y, ← add_assoc,
      add_self_bitString, zero_add]
  refine Finset.card_bij (fun r _ => r + r₀) (fun r hr => ?_) (fun r₁ _ r₂ _ h => ?_)
    (fun z hz => ?_)
  · simp only [fibSet, affSet, kerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · have h1 := hr.1 i hi
      have h2 := (Finset.mem_filter.mp hr₀_aff).2 i hi
      simp [Pi.add_apply, h1, h2, Bool.add_eq_xor, Bool.zero_eq_false]
    · rw [hash_add, hr.2, hr₀_hash, add_self_bitString]
  · have h' := congrArg (· + r₀) h
    simpa only [add_assoc, add_self_bitString, add_zero] using h'
  · refine ⟨z + r₀, ?_, ?_⟩
    · simp only [fibSet, affSet, kerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨fun i hi => ?_, ?_⟩
      · have h1 := hz.1 i hi
        have h2 := (Finset.mem_filter.mp hr₀_aff).2 i hi
        simp [Pi.add_apply, h1, h2]
      · rw [hash_add, hz.2, hr₀_hash, zero_add]
    · simp only [add_assoc, add_self_bitString, add_zero]

theorem fibSet_nonempty {l N : ℕ} {A : Fin l → BitString N} {S : Finset (Fin N)}
    (hsurj : IsSurjOn A S) (k : BitString N) (y : BitString l) :
    (fibSet A S k y).Nonempty :=
  Finset.card_pos.mp <| by
    rw [card_fibSet_eq_card_kerSet hsurj]
    exact (kerSet_nonempty A S).card_pos

private theorem uniformOfFinset_bind_fibers {α β : Type*} [DecidableEq β]
    [Fintype β] [Nonempty β] (A : Finset α) (hA : A.Nonempty) (f : α → β) (c : ℕ) (hc : 0 < c)
    (hfib : ∀ b : β, (A.filter fun a => f a = b).card = c) :
    PMF.uniformOfFinset A hA =
      (PMF.uniformOfFintype β).bind fun b =>
        PMF.uniformOfFinset (A.filter fun a => f a = b)
          (Finset.card_pos.mp (by rw [hfib b]; exact hc)) := by
  have hcard : A.card = Fintype.card β * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    simp [hfib]
  ext a
  rw [PMF.uniformOfFinset_apply, PMF.bind_apply, tsum_eq_single (f a)]
  · rw [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, hfib, hcard, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
    by_cases ha : a ∈ A
    · simp [ha]
    · simp [ha]
  · intro b hb
    have hnot : a ∉ A.filter (fun x => f x = b) := by
      simp [Ne.symm hb]
    simp [PMF.uniformOfFinset_apply, hnot]

/-- Disintegration of `uniformOfFinset (affSet S k)` by `LinearHash.hash A`. -/
theorem uniform_affSet_eq_bind_fibSet {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} (hsurj : IsSurjOn A S) (k : BitString N) :
    PMF.uniformOfFinset (affSet S k) (affSet_nonempty S k) =
      (PMF.uniformOfFintype (BitString l)).bind fun y =>
        PMF.uniformOfFinset (fibSet A S k y) (fibSet_nonempty hsurj k y) :=
  uniformOfFinset_bind_fibers (affSet S k) (affSet_nonempty S k) (LinearHash.hash A)
    (kerSet A S).card (kerSet_nonempty A S).card_pos (card_fibSet_eq_card_kerSet hsurj k)

private theorem filter_fibSet_eq_insert {l N : ℕ} (A : Fin l → BitString N) (S : Finset (Fin N))
    (k : BitString N) (y : BitString l) (idx : Fin N) (hidx : idx ∉ S) (bit : Bool) :
    (fibSet A S k y).filter (fun r => r idx = bit) =
      fibSet A (insert idx S) (Function.update k idx bit) y := by
  ext r
  simp only [fibSet, affSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hk, hh⟩, hbit⟩
    refine ⟨fun i hi => ?_, hh⟩
    rcases hi with rfl | hi
    · simpa using hbit
    · have hne : i ≠ idx := fun h => hidx (h ▸ hi)
      simp [Function.update_of_ne hne, hk i hi]
  · rintro ⟨hk, hh⟩
    refine ⟨⟨fun i hi => ?_, hh⟩, ?_⟩
    · have hne : i ≠ idx := fun h => hidx (h ▸ hi)
      simpa [Function.update_of_ne hne] using hk i (Or.inr hi)
    · simpa using hk idx (Or.inl rfl)

/-- Disintegration of `uniformOfFinset (fibSet A S k y)` by revealing one coordinate `idx ∉ S`. -/
theorem uniform_fibSet_eq_bind_insert {l N : ℕ} {A : Fin l → BitString N}
    {S : Finset (Fin N)} {idx : Fin N} (hidx : idx ∉ S) (hsurj : IsSurjOn A (insert idx S))
    (k : BitString N) (y : BitString l) :
    PMF.uniformOfFinset (fibSet A S k y)
        (fibSet_nonempty (isSurjOn_antitone (Finset.subset_insert idx S) hsurj) k y) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        PMF.uniformOfFinset (fibSet A (insert idx S) (Function.update k idx bit) y)
          (fibSet_nonempty hsurj _ y) := by
  have h1 := uniformOfFinset_bind_fibers (fibSet A S k y)
    (fibSet_nonempty (isSurjOn_antitone (Finset.subset_insert idx S) hsurj) k y)
    (fun r => r idx) (kerSet A (insert idx S)).card
    (kerSet_nonempty A (insert idx S)).card_pos (fun bit => by
      rw [filter_fibSet_eq_insert A S k y idx hidx bit]
      exact card_fibSet_eq_card_kerSet hsurj _ y)
  refine h1.trans (Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_)
  congr 1
  exact filter_fibSet_eq_insert A S k y idx hidx bit

/-- Disintegration of `uniformOfFinset (affSet S k)` by revealing one coordinate `idx ∉ S`. -/
theorem uniform_affSet_eq_bind_insert {N : ℕ} {S : Finset (Fin N)} {idx : Fin N}
    (hidx : idx ∉ S) (k : BitString N) :
    PMF.uniformOfFinset (affSet S k) (affSet_nonempty S k) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        PMF.uniformOfFinset (affSet (insert idx S) (Function.update k idx bit))
          (affSet_nonempty _ _) := by
  let A0 : Fin 0 → BitString N := Fin.elim0
  have hsurj : IsSurjOn A0 (insert idx S) := fun _ => ⟨0, funext fun j => Fin.elim0 j⟩
  have hfib (T : Finset (Fin N)) (v : BitString N) : fibSet A0 T v 0 = affSet T v := by
    ext r
    simp [fibSet, Subsingleton.elim (LinearHash.hash A0 r) 0]
  have h := uniform_fibSet_eq_bind_insert (A := A0) hidx hsurj k 0
  simpa only [hfib] using h

/-- Exact disintegration of masked ciphertext `maskMsg b l M m seed (List.ofFn r)` into uniform
`ct ~ uniformList l` and conditional preimage `r ~ fibSet A S k (ofList l ct + ofList l m)`. -/
theorem uniform_mask_disintegrate {l M : ℕ} (b : Bool) (m seed : List Bool)
    {S : Finset (Fin (2 * l + M))} {k : BitString (2 * l + M)}
    (hsurj : IsSurjOn (branchMat b l M (block (ofList (l * M) seed))) S)
    {β : Type*} (f : List Bool → BitString (2 * l + M) → PMF β) :
    (PMF.uniformOfFinset (affSet S k) (affSet_nonempty S k)).bind
      (fun r => f (maskMsg b l M m seed (List.ofFn r)) r) =
    (uniformList l).bind fun ct =>
      (PMF.uniformOfFinset
        (fibSet (branchMat b l M (block (ofList (l * M) seed))) S k
          (ofList l ct + ofList l m))
        (fibSet_nonempty hsurj k _)).bind (fun r => f ct r) := by
  let A := branchMat b l M (block (ofList (l * M) seed))
  rw [uniform_affSet_eq_bind_fibSet hsurj k, PMF.bind_bind]
  have h1 : ((PMF.uniformOfFintype (BitString l)).bind fun y =>
      (PMF.uniformOfFinset (fibSet A S k y) (fibSet_nonempty hsurj k y)).bind
        fun r => f (maskMsg b l M m seed (List.ofFn r)) r) =
      (PMF.uniformOfFintype (BitString l)).bind fun y =>
        (PMF.uniformOfFinset (fibSet A S k y) (fibSet_nonempty hsurj k y)).bind
          fun r => f (List.ofFn (ofList l m + y)) r := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun y _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hr' : r ∈ fibSet A S k y := by
      by_contra hnot
      simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, hnot] at hr
    have hhash : LinearHash.hash A r = y := (Finset.mem_filter.mp hr').2
    rw [maskMsg_ofFn, hhash]
  rw [h1, ← Probability.PMF.uniformOfFintype_bind_add_left (ofList l m), uniformList, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
  have hcancel : ofList l m + (ofList l m + ct) = ct := by
    rw [← add_assoc, add_self_bitString, zero_add]
  have hcomm : ofList l (List.ofFn ct) + ofList l m = ofList l m + ct := by
    rw [ofList_ofFn, add_comm]
  dsimp only [Function.comp_apply]
  rw [hcancel, hcomm]

/-- Sample uniformly from a nonempty finite set in one `ProbComp` query. -/
@[expose] noncomputable def sampleFinset {α : Type} [Fintype α]
    (A : Finset α) (hA : A.Nonempty) : ProbComp α :=
  Subtype.val <$> @ProbComp.uniform {x // x ∈ A} _ hA.to_subtype

theorem eval_sampleFinset {α : Type} [Fintype α]
    (A : Finset α) (hA : A.Nonempty) :
    (sampleFinset A hA).eval = PMF.uniformOfFinset A hA := by
  have hneInst : Nonempty {x // x ∈ A} := hA.to_subtype
  unfold sampleFinset
  rw [ProbComp.eval_map, @ProbComp.eval_uniform _ _ hneInst]
  ext a
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  by_cases ha : a ∈ A
  · rw [tsum_eq_single (⟨a, ha⟩ : {x // x ∈ A})]
    · simp [PMF.uniformOfFintype_apply, ha]
    · intro x hx
      have hne : a ≠ x.val := fun h => hx (Subtype.ext h.symm)
      simp [hne]
  · simp only [ha, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    have hne : a ≠ x.val := fun h => ha (h ▸ x.prop)
    simp [hne]

theorem sampleFinset_isQueryBounded {α : Type} [Fintype α]
    (A : Finset α) (hA : A.Nonempty) :
    OracleComp.IsQueryBounded (sampleFinset A hA) 1 := by
  have _ : Nonempty {x // x ∈ A} := hA.to_subtype
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))

/-! ### Budgeted kernel statistical closeness for closed machine runs -/

theorem closeTo_closeEval_runFrom_kernel
    {ιE : Type} {E : ιE → Type} {α β : Type}
    (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (budget : M₂.State → ℝ≥0∞)
    (prog : ProbOracleComp E α) (s : M₂.State) (hs : Inv s)
    (f : α × M₁.State → PMF β) (g : α × M₂.State → PMF β)
    (hfg : ∀ a s', Inv s' → CloseTo ((μ s').bind fun t => f (a, t)) (g (a, s')) (budget s'))
    (hstep : ∀ (q : ιE) (s' : M₂.State)
      (k₁ : E q × M₁.State → PMF β) (k₂ : E q × M₂.State → PMF β), Inv s' →
      (∀ r s'', Inv s'' →
        CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) →
      CloseTo ((μ s').bind fun t => (Machine.closeEval ((M₁.handle q).run t)).bind k₁)
        ((Machine.closeEval ((M₂.handle q).run s')).bind k₂) (budget s')) :
    CloseTo ((μ s).bind fun t => (Machine.closeEval (M₁.runFrom prog t)).bind f)
      ((Machine.closeEval (M₂.runFrom prog s)).bind g) (budget s) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
    exact hfg a s hs
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    have hl : ((μ s).bind fun t =>
          (Machine.closeEval (M₁.runFrom (OracleComp.query q >>= cont) t)).bind f) =
        (μ s).bind fun t => (Machine.closeEval (M₁.runFrom (OracleComp.query q) t)).bind fun p =>
          (Machine.closeEval (M₁.runFrom (cont p.1) p.2)).bind f := by
      congr 1
      funext t
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.bind_bind]
    have hr : ((Machine.closeEval (M₂.runFrom (OracleComp.query q >>= cont) s)).bind g) =
        (Machine.closeEval (M₂.runFrom (OracleComp.query q) s)).bind fun p =>
          (Machine.closeEval (M₂.runFrom (cont p.1) p.2)).bind g := by
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.bind_bind]
    rw [hl, hr]
    rcases q with k | q
    · have hl1 (t : M₁.State) :
          Machine.closeEval (M₁.runFrom (OracleComp.query (Sum.inl k)) t) =
            (PMF.uniformOfFintype (Fin (k + 1))).map fun a => (a, t) := by
        rw [Machine.runFrom_query_inl, Machine.closeEval_map, Machine.closeEval_sample,
          ProbComp.eval_unifFin]
      have hr1 : Machine.closeEval (M₂.runFrom (OracleComp.query (Sum.inl k)) s) =
          (PMF.uniformOfFintype (Fin (k + 1))).map fun a => (a, s) := by
        rw [Machine.runFrom_query_inl, Machine.closeEval_map, Machine.closeEval_sample,
          ProbComp.eval_unifFin]
      have hl' : ((μ s).bind fun t =>
          (Machine.closeEval (M₁.runFrom (OracleComp.query (Sum.inl k)) t)).bind fun p =>
            (Machine.closeEval (M₁.runFrom (cont p.1) p.2)).bind f) =
          (PMF.uniformOfFintype (Fin (k + 1))).bind fun a =>
            (μ s).bind fun t => (Machine.closeEval (M₁.runFrom (cont a) t)).bind f := by
        simp only [hl1, PMF.bind_map]
        pmf_swap
      have hr' : ((Machine.closeEval (M₂.runFrom (OracleComp.query (Sum.inl k)) s)).bind fun p =>
            (Machine.closeEval (M₂.runFrom (cont p.1) p.2)).bind g) =
          (PMF.uniformOfFintype (Fin (k + 1))).bind fun a =>
            (Machine.closeEval (M₂.runFrom (cont a) s)).bind g := by
        rw [hr1, PMF.bind_map]
        rfl
      rw [hl', hr']
      exact CloseTo.bind_right _ fun a _ => ih a s hs
    · have hq1 (t : M₁.State) :
          M₁.runFrom (OracleComp.query (Sum.inr q)) t = (M₁.handle q).run t :=
        Machine.runFrom_query M₁ q t
      have hq2 : M₂.runFrom (OracleComp.query (Sum.inr q)) s = (M₂.handle q).run s :=
        Machine.runFrom_query M₂ q s
      simp only [hq1, hq2]
      exact hstep q s _ _ hs fun r s'' hs'' => ih r s'' hs''

theorem closeTo_eval_run_kernel
    {ιE : Type} {E : ιE → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (budget : M₂.State → ℝ≥0∞) (δ : ℝ≥0∞) (prog : ProbOracleComp E α)
    (hinit : M₁.init.eval = M₂.init.eval.bind μ)
    (hInv : ∀ s ∈ M₂.init.eval.support, Inv s ∧ budget s ≤ δ)
    (hstep : ∀ (q : ιE) (s' : M₂.State)
      (k₁ : E q × M₁.State → PMF α) (k₂ : E q × M₂.State → PMF α), Inv s' →
      (∀ r s'', Inv s'' →
        CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) →
      CloseTo ((μ s').bind fun t => (Machine.closeEval ((M₁.handle q).run t)).bind k₁)
        ((Machine.closeEval ((M₂.handle q).run s')).bind k₂) (budget s')) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval δ := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_bind]
  refine CloseTo.bind_right _ fun s hs => ?_
  obtain ⟨hI, hle⟩ := hInv s hs
  have h := closeTo_closeEval_runFrom_kernel M₁ M₂ Inv μ budget prog s hI
    (PMF.pure ∘ Prod.fst) (PMF.pure ∘ Prod.fst)
    (fun a s' _ => by
      dsimp only [Function.comp_apply]
      rw [PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le)
    hstep
  exact h.mono hle

theorem closeTo_step_of_exact
    {ιE : Type} {E : ιE → Type} {β : Type}
    {M₁ M₂ : Machine OracleSpec.empty E} {Inv : M₂.State → Prop} {μ : M₂.State → PMF M₁.State}
    {budget : M₂.State → ℝ≥0∞} {q : ιE} {s' : M₂.State}
    {k₁ : E q × M₁.State → PMF β} {k₂ : E q × M₂.State → PMF β}
    (heq : (μ s').bind (fun t => Machine.closeEval ((M₁.handle q).run t)) =
      (Machine.closeEval ((M₂.handle q).run s')).bind fun y => (μ y.2).map (y.1, ·))
    (hkeep : ∀ y ∈ (Machine.closeEval ((M₂.handle q).run s')).support,
      Inv y.2 ∧ budget y.2 ≤ budget s')
    (hk : ∀ r s'', Inv s'' →
      CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) :
    CloseTo ((μ s').bind fun t => (Machine.closeEval ((M₁.handle q).run t)).bind k₁)
      ((Machine.closeEval ((M₂.handle q).run s')).bind k₂) (budget s') := by
  rw [← PMF.bind_bind, heq, PMF.bind_bind]
  refine CloseTo.bind_right _ fun y hy => ?_
  rw [PMF.bind_map]
  obtain ⟨hI, hle⟩ := hkeep y hy
  exact (hk y.1 y.2 hI).mono hle

theorem closeTo_bind_split_event {γ β : Type*} (p : PMF γ) (Good : Set γ)
    {f g : γ → PMF β} (hgood : ∀ x ∈ Good, CloseTo (f x) (g x) 0) :
    CloseTo (p.bind f) (p.bind g) (p.toOuterMeasure Goodᶜ) := fun E => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ Good
  · have hfg := hgood x hx E
    rw [add_zero] at hfg
    simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
    exact mul_le_mul_right hfg (p x)
  · simp only [Set.indicator_of_mem (Set.mem_compl hx)]
    calc p x * (f x).toOuterMeasure E
        ≤ p x * 1 := mul_le_mul_right (PMF.toOuterMeasure_le_one (f x) E) (p x)
      _ = p x := mul_one _
      _ ≤ p x * (g x).toOuterMeasure E + p x := le_add_self

theorem advantage_le_of_closeTo {g₁ g₂ : Game} {ε : ℝ≥0}
    (h : CloseTo g₁ g₂ (ε : ℝ≥0∞)) : Game.advantage g₁ g₂ ≤ ε := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  have h1 : (g₁.succProbability : ℝ) = (g₁.toOuterMeasure {true}).toReal := by
    simp [Game.succProbability]
  have h2 : (g₂.succProbability : ℝ) = (g₂.toOuterMeasure {true}).toReal := by
    simp [Game.succProbability]
  rw [h1, h2]
  have hreal : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  rw [hreal] at h
  exact h.abs_toReal_sub_le ε.coe_nonneg {true}

end Cslib.Crypto.Protocols.UC.StringOT
