/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring

/-!
# Exact depth-2 `LIN_F ∘ ARB` wire complexity of shift, convolution, and multiplication

This module defines the depth-2 `LIN_F ∘ ARB` circuit model over an arbitrary field `F` — where
middle-layer gates compute arbitrary `F`-valued functions of their incoming Boolean wires and
output gates compute `F`-affine functions of their incoming wires (allowing direct `A → Y` and
`B → Y` wires) — and proves single-wire-exact wire complexity bounds via the 4-point discrete
mixed partial derivative `∂²_{a_i, b_s}`:

## Main definitions

* `Cslib.Circuits.Boolean.IntegerMultWireLB.Depth2LinArb`: depth-2 `LIN_F ∘ ARB` circuit over an
  arbitrary field `F`, with evaluation (`evalM`, `evalY`), total wire count (`wireCount`), and
  computation predicates (`ComputesOneHotShift`, `ComputesConv`, `ComputesMult`).

## Main results

* `Cslib.Circuits.Boolean.IntegerMultWireLB.depth2_linArb_oneHotShift_lb` (Theorem 6.1): exact
  wire lower bound `2 * n ^ 2 + 2 * n - 1 ≤ C.wireCount` over any field `F` for `SHIFT_n^{one-hot}`
  (and hence `CONV_n`).
* `Cslib.Circuits.Boolean.IntegerMultWireLB.exists_depth2_linArb_conv_exact` (Proposition 6.2):
  matching depth-2 `LIN_F ∘ ARB` construction for `CONV_n` over any field `F` achieving wire count
  `2 * n ^ 2 + 2 * n - 1`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.depth2_linArb_mult_lb` (Theorem 6.3): wire lower bound
  `2 * n ^ 2 + 2 * n ≤ C.wireCount` over any field `F` for `MULT_n`.
-/

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB

open Finset Cslib

/-! ## Depth-2 `LIN_F ∘ ARB` Circuit Model -/

/-- Depth-2 `LIN_F ∘ ARB` circuit over an arbitrary field `F`: middle gates compute arbitrary
`F`-valued functions of their incoming Boolean wires, and output gates compute `F`-affine
functions of their incoming wires (including direct `A → Y` and `B → Y` wires). -/
structure Depth2LinArb (F : Type*) [Field F] (n m : ℕ) where
  /-- Number of middle-layer arbitrary gates. -/
  numMiddle : ℕ
  /-- Incoming `A`-input wires for each middle gate. -/
  inAM : Fin numMiddle → Finset (Fin n)
  /-- Incoming `B`-input wires for each middle gate. -/
  inBM : Fin numMiddle → Finset (Fin n)
  /-- Arbitrary `F`-valued gate function at each middle gate. -/
  gateM : ∀ v : Fin numMiddle, (inAM v → Bool) → (inBM v → Bool) → F
  /-- Direct `A`-input wires entering each output gate. -/
  inAY : Fin m → Finset (Fin n)
  /-- Direct `B`-input wires entering each output gate. -/
  inBY : Fin m → Finset (Fin n)
  /-- Middle-layer wires entering each output gate. -/
  inMY : Fin m → Finset (Fin numMiddle)
  /-- Affine bias term at each output gate. -/
  biasY : Fin m → F
  /-- Affine weights on direct `A`-input wires at each output gate. -/
  coeffA : ∀ j : Fin m, inAY j → F
  /-- Affine weights on direct `B`-input wires at each output gate. -/
  coeffB : ∀ j : Fin m, inBY j → F
  /-- Affine weights on middle-layer wires at each output gate. -/
  coeffM : ∀ j : Fin m, inMY j → F

namespace Depth2LinArb

/-- Value computed by middle gate `v` on input `(a, b)`. -/
@[expose] def evalM {F : Type*} [Field F] {n m : ℕ} (C : Depth2LinArb F n m)
    (a b : BitString n) (v : Fin C.numMiddle) : F :=
  C.gateM v (fun i => a i.val) (fun s => b s.val)

/-- Value computed by `F`-affine output gate `j` on input `(a, b)`. -/
@[expose] def evalY {F : Type*} [Field F] {n m : ℕ} (C : Depth2LinArb F n m)
    (a b : BitString n) (j : Fin m) : F :=
  C.biasY j
    + ∑ i : C.inAY j, C.coeffA j i * (if a i.val then 1 else 0)
    + ∑ s : C.inBY j, C.coeffB j s * (if b s.val then 1 else 0)
    + ∑ v : C.inMY j, C.coeffM j v * C.evalM a b v.val

/-- Total wire count of a depth-2 `LIN_F ∘ ARB` circuit. -/
@[expose] def wireCount {F : Type*} [Field F] {n m : ℕ} (C : Depth2LinArb F n m) : ℕ :=
  (∑ v : Fin C.numMiddle, ((C.inAM v).card + (C.inBM v).card)) +
  (∑ j : Fin m, ((C.inAY j).card + (C.inBY j).card + (C.inMY j).card))

/-- `C` computes `SHIFT_n^{one-hot}` into `{0_F, 1_F} ⊆ F` on its first `2n - 1` outputs. -/
@[expose] def ComputesOneHotShift {F : Type*} [Field F] {n m : ℕ}
    (C : Depth2LinArb F n m) : Prop :=
  ∃ hm : 2 * n - 1 ≤ m,
    (∀ a (j : Fin (2 * n - 1)),
      C.evalY a (fun _ => false) ⟨j.val, by omega⟩ = 0) ∧
    (∀ a (s : Fin n) (j : Fin (2 * n - 1)),
      C.evalY a (Pi.single s true) ⟨j.val, by omega⟩ =
        if h : s.val ≤ j.val ∧ j.val < s.val + n then
          (if a ⟨j.val - s.val, by omega⟩ then 1 else 0)
        else 0)

/-- `C` computes `CONV_n` into `{0_F, 1_F} ⊆ F`. -/
@[expose] def ComputesConv {F : Type*} [Field F] {n : ℕ}
    (C : Depth2LinArb F n (2 * n - 1)) : Prop :=
  ∀ a b j, C.evalY a b j = if convBits n a b j then 1 else 0

/-- `C` computes `MULT_n` into `{0_F, 1_F} ⊆ F`. -/
@[expose] def ComputesMult {F : Type*} [Field F] {n : ℕ}
    (C : Depth2LinArb F n (2 * n)) : Prop :=
  ∀ a b j, C.evalY a b j = if multBits n a b j then 1 else 0

/-- Every depth-2 `LIN_F ∘ ARB` circuit computing `MULT_n` computes `SHIFT_n^{one-hot}`. -/
theorem computesMult_imp_oneHotShift {F : Type*} [Field F] {n : ℕ}
    {C : Depth2LinArb F n (2 * n)} (hcomp : C.ComputesMult) :
    C.ComputesOneHotShift := by
  refine ⟨by omega, fun a j => ?_, fun a s j => ?_⟩
  · rw [hcomp a (fun _ => false) ⟨j.val, by omega⟩]
    simp [multBits, BitString.val_equivFin_false]
  · rw [hcomp a (Pi.single s true) ⟨j.val, by omega⟩, multBits_oneHot]
    by_cases h : s.val ≤ j.val ∧ j.val < s.val + n <;> simp [h]

/-- Every depth-2 `LIN_F ∘ ARB` circuit computing `CONV_n` computes `SHIFT_n^{one-hot}`. -/
theorem computesConv_imp_oneHotShift {F : Type*} [Field F] {n : ℕ}
    {C : Depth2LinArb F n (2 * n - 1)} (hcomp : C.ComputesConv) :
    C.ComputesOneHotShift := by
  refine ⟨le_rfl, fun a j => ?_, fun a s j => ?_⟩
  · rw [hcomp a (fun _ => false) j, convBits_false]
    simp
  · rw [hcomp a (Pi.single s true) j, convBits_oneHot]
    by_cases h : s.val ≤ j.val ∧ j.val < s.val + n <;> simp [h]

end Depth2LinArb

/-! ## Discrete Mixed Partial Derivative Helpers -/

/-- 4-point discrete mixed partial derivative over a field `F`. -/
private def mixedDiff {F : Type*} [Field F] {n : ℕ}
    (f : BitString n → BitString n → F) (i s : Fin n) : F :=
  f (Pi.single i true) (Pi.single s true) - f (Pi.single i true) (fun _ => false) -
    f (fun _ => false) (Pi.single s true) + f (fun _ => false) (fun _ => false)

private theorem mixedDiff_const {F : Type*} [Field F] {n : ℕ} (c : F) (i s : Fin n) :
    mixedDiff (fun _ _ => c) i s = 0 := by
  unfold mixedDiff; ring

private theorem mixedDiff_of_indepB {F : Type*} [Field F] {n : ℕ}
    (f : BitString n → F) (i s : Fin n) :
    mixedDiff (fun a _ => f a) i s = 0 := by
  unfold mixedDiff; ring

private theorem mixedDiff_of_indepA {F : Type*} [Field F] {n : ℕ}
    (f : BitString n → F) (i s : Fin n) :
    mixedDiff (fun _ b => f b) i s = 0 := by
  unfold mixedDiff; ring

private theorem mixedDiff_add {F : Type*} [Field F] {n : ℕ}
    (f g : BitString n → BitString n → F) (i s : Fin n) :
    mixedDiff (fun a b => f a b + g a b) i s = mixedDiff f i s + mixedDiff g i s := by
  unfold mixedDiff; ring

private theorem mixedDiff_mul_const {F : Type*} [Field F] {n : ℕ}
    (c : F) (f : BitString n → BitString n → F) (i s : Fin n) :
    mixedDiff (fun a b => c * f a b) i s = c * mixedDiff f i s := by
  unfold mixedDiff; ring

private theorem mixedDiff_sum {F : Type*} [Field F] {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → BitString n → BitString n → F) (i s : Fin n) :
    mixedDiff (fun a b => ∑ x ∈ S, f x a b) i s = ∑ x ∈ S, mixedDiff (f x) i s := by
  unfold mixedDiff
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem single_restrict_eq_false {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) :
    (fun x : S => (Pi.single i true : BitString n) x.val) = (fun _ : S => false) := by
  funext x
  have hne : x.val ≠ i := fun heq => hi (heq ▸ x.property)
  rw [Pi.single_eq_of_ne hne]
  rfl

private theorem evalM_mixedDiff_zero_of_not_mem_inA {F : Type*} [Field F] {n m : ℕ}
    (C : Depth2LinArb F n m) (v : Fin C.numMiddle) {i s : Fin n} (hi : i ∉ C.inAM v) :
    mixedDiff (fun a b => C.evalM a b v) i s = 0 := by
  unfold mixedDiff Depth2LinArb.evalM
  dsimp only []
  rw [single_restrict_eq_false hi]; ring

private theorem evalM_mixedDiff_zero_of_not_mem_inB {F : Type*} [Field F] {n m : ℕ}
    (C : Depth2LinArb F n m) (v : Fin C.numMiddle) {i s : Fin n} (hs : s ∉ C.inBM v) :
    mixedDiff (fun a b => C.evalM a b v) i s = 0 := by
  unfold mixedDiff Depth2LinArb.evalM
  dsimp only []
  rw [single_restrict_eq_false hs]; ring

private theorem evalY_mixedDiff {F : Type*} [Field F] {n m : ℕ}
    (C : Depth2LinArb F n m) (j : Fin m) (i s : Fin n) :
    mixedDiff (fun a b => C.evalY a b j) i s =
      ∑ v : C.inMY j, C.coeffM j v * mixedDiff (fun a b => C.evalM a b v.val) i s := by
  unfold Depth2LinArb.evalY
  rw [mixedDiff_add, mixedDiff_add, mixedDiff_add,
    mixedDiff_const, mixedDiff_of_indepB, mixedDiff_of_indepA]
  simp only [zero_add]
  rw [mixedDiff_sum]
  exact Finset.sum_congr rfl fun v _ => mixedDiff_mul_const _ _ i s

private theorem oneHotShift_mixedDiff {F : Type*} [Field F] {n m : ℕ}
    (C : Depth2LinArb F n m) (hcomp : C.ComputesOneHotShift) (hm : 2 * n - 1 ≤ m)
    (i s : Fin n) (j : Fin (2 * n - 1)) :
    mixedDiff (fun a b => C.evalY a b ⟨j.val, by omega⟩) i s =
      if j.val = i.val + s.val then 1 else 0 := by
  rcases hcomp with ⟨_, hzero, hshift⟩
  unfold mixedDiff
  dsimp only []
  rw [hzero (Pi.single i true) j, hzero (fun _ => false) j,
    hshift (Pi.single i true) s j, hshift (fun _ => false) s j]
  by_cases hcond : s.val ≤ j.val ∧ j.val < s.val + n
  · rw [dite_eq_left hcond, dite_eq_left hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero]
    have hiff : (⟨j.val - s.val, by omega⟩ : Fin n) = i ↔ j.val = i.val + s.val := by
      constructor
      · intro h
        have := congr_arg Fin.val h
        simp only at this
        omega
      · intro h
        exact Fin.ext (by simp only; omega)
    by_cases heq : j.val = i.val + s.val
    · rw [hiff.mpr heq, Pi.single_eq_same]
      simp [heq]
    · have hne : (⟨j.val - s.val, by omega⟩ : Fin n) ≠ i := mt hiff.mp heq
      rw [Pi.single_eq_of_ne hne]
      change (if false = true then (1 : F) else 0) = if j.val = i.val + s.val then 1 else 0
      simp [heq]
  · rw [dite_eq_right (fun h => hcond h), dite_eq_right (fun h => hcond h)]
    have hne : j.val ≠ i.val + s.val := by have := i.isLt; omega
    simp [hne]

private theorem sum_subtype_mul_eq_sum_univ {F : Type*} [Field F]
    {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : S → F) (g : α → F) :
    (∑ v : S, f v * g v.val) = ∑ v : α, g v * (if hv : v ∈ S then f ⟨v, hv⟩ else 0) := by
  calc (∑ v : S, f v * g v.val)
      = ∑ v ∈ S.attach, f v * g v.val := rfl
    _ = ∑ v ∈ S.attach, g v.val * (if hv : v.val ∈ S then f ⟨v.val, hv⟩ else 0) :=
        Finset.sum_congr rfl fun v _ => by simp only [v.property, ↓reduceDIte]; exact mul_comm _ _
    _ = ∑ v ∈ S, g v * (if hv : v ∈ S then f ⟨v, hv⟩ else 0) :=
        Finset.sum_attach S (fun v => g v * (if hv : v ∈ S then f ⟨v, hv⟩ else 0))
    _ = ∑ v : α, g v * (if hv : v ∈ S then f ⟨v, hv⟩ else 0) :=
        Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by simp [hv]

/-- If `ι`-many linearly independent vectors lie in the span of `g '' S`, then `|ι| ≤ |S|`. -/
private theorem card_le_of_linearIndependent_subset_span
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] {κ : Type*}
    (v : ι → V) (hli : LinearIndependent F v)
    (S : Finset κ) (g : κ → V)
    (hspan : ∀ t : ι, v t ∈ Submodule.span F (g '' (S : Set κ))) :
    Fintype.card ι ≤ S.card := by
  let g' : S → V := fun x => g x.val
  let L : (S → F) →ₗ[F] V := Fintype.linearCombination F g'
  have hrange : LinearMap.range L = Submodule.span F (g '' (S : Set κ)) := by
    rw [Fintype.range_linearCombination]
    congr 1
    ext x
    simp [g']
  let W := LinearMap.range L
  have hspan' : ∀ t : ι, v t ∈ W := fun t => by
    dsimp only [W]
    rw [hrange]
    exact hspan t
  let v' : ι → W := fun t => ⟨v t, hspan' t⟩
  have hli' : LinearIndependent F v' := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    have hval := congr_arg Subtype.val hc
    simpa [v'] using hval
  have h1 : Fintype.card ι ≤ Module.finrank F W := hli'.fintype_card_le_finrank
  have h2 : Module.finrank F W ≤ Module.finrank F (S → F) := LinearMap.finrank_range_le L
  rw [Module.finrank_pi, Fintype.card_coe] at h2
  exact le_trans h1 h2

/-- Common linear-rank argument for both `A → M` and `B → M` wire lower bounds: if every middle
gate outside `inX` has vanishing mixed derivative along the chosen input side (`swap = false` for
`A`, `swap = true` for `B`), then `inX` carries at least `n ^ 2` wires. -/
private theorem sum_card_ge_sq_of_mixedDiff {F : Type*} [Field F] {n m : ℕ}
    (C : Depth2LinArb F n m) (hcomp : C.ComputesOneHotShift) (hm : 2 * n - 1 ≤ m)
    (inX : Fin C.numMiddle → Finset (Fin n)) (swap : Bool)
    (hzero : ∀ (k t : Fin n) v, k ∉ inX v →
      mixedDiff (fun a b => C.evalM a b v)
        (cond swap t k) (cond swap k t) = 0) :
    n ^ 2 ≤ ∑ v : Fin C.numMiddle, (inX v).card := by
  let W_vec : Fin C.numMiddle → (Fin (2 * n - 1) → F) := fun v j =>
    if hv : v ∈ C.inMY ⟨j.val, by omega⟩ then C.coeffM ⟨j.val, by omega⟩ ⟨v, hv⟩ else 0
  have hdeg : ∀ k : Fin n,
      n ≤ (Finset.univ.filter (fun v : Fin C.numMiddle => k ∈ inX v)).card := by
    intro k
    let S_k := Finset.univ.filter (fun v : Fin C.numMiddle => k ∈ inX v)
    let T_vec : Fin n → (Fin (2 * n - 1) → F) := fun t j =>
      if j.val = k.val + t.val then 1 else 0
    have hli : LinearIndependent F T_vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc t₀
      have hcoord := congr_fun hc ⟨k.val + t₀.val, by have := k.isLt; have := t₀.isLt; omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single t₀] at hcoord
      · simpa [T_vec] using hcoord
      · intro t _ ht
        simp only [T_vec]
        have hne : t₀.val ≠ t.val := fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ t₀) h
    have hspan : ∀ t : Fin n,
        T_vec t ∈ Submodule.span F (W_vec '' (S_k : Set (Fin C.numMiddle))) := by
      intro t
      let μ : Fin C.numMiddle → F := fun v =>
        mixedDiff (fun a b => C.evalM a b v) (cond swap t k) (cond swap k t)
      have heq : T_vec t = ∑ v ∈ S_k, μ v • W_vec v := by
        funext j
        have hmatch :
            (∑ v : C.inMY ⟨j.val, by omega⟩, C.coeffM ⟨j.val, by omega⟩ v * μ v.val) =
              T_vec t j := by
          dsimp only [μ, T_vec]
          cases swap
          · simp only [Bool.cond_false]
            rw [← evalY_mixedDiff, oneHotShift_mixedDiff C hcomp hm k t j]
          · simp only [Bool.cond_true]
            rw [← evalY_mixedDiff, oneHotShift_mixedDiff C hcomp hm t k j, add_comm k.val t.val]
        rw [← hmatch]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_subtype_mul_eq_sum_univ (C.inMY ⟨j.val, by omega⟩) (C.coeffM ⟨j.val, by omega⟩) μ]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        have hnot : k ∉ inX v := fun hmem => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem⟩)
        dsimp only [μ]
        rw [hzero k t v hnot, zero_mul]
      rw [heq]
      refine Submodule.sum_mem _ fun v hv => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
    simpa [Fintype.card_fin] using
      card_le_of_linearIndependent_subset_span T_vec hli S_k W_vec hspan
  rw [← sum_card_filter_mem_eq_sum_card Finset.univ inX]
  calc n ^ 2 = ∑ _k : Fin n, n := by simp [sq]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hdeg k

/-! ## Exact Complexity Theorems (Section 6) -/

/-- Theorem 6.1: Exact depth-2 `LIN_F ∘ ARB` wire lower bound `2 n² + 2 n - 1` over any field `F`
for `SHIFT_n^{one-hot}` (and hence `CONV_n`). -/
theorem depth2_linArb_oneHotShift_lb
    (F : Type*) [Field F] {n m : ℕ} (hn : 2 ≤ n)
    (C : Depth2LinArb F n m) (hcomp : C.ComputesOneHotShift) :
    2 * n ^ 2 + 2 * n - 1 ≤ C.wireCount := by
  have hm : 2 * n - 1 ≤ m := by
    rcases hcomp with ⟨hm, _, _⟩
    exact hm
  have hWAM : n ^ 2 ≤ ∑ v : Fin C.numMiddle, (C.inAM v).card :=
    sum_card_ge_sq_of_mixedDiff C hcomp hm C.inAM false fun _ _ v h =>
      evalM_mixedDiff_zero_of_not_mem_inA C v h
  have hWBM : n ^ 2 ≤ ∑ v : Fin C.numMiddle, (C.inBM v).card :=
    sum_card_ge_sq_of_mixedDiff C hcomp hm C.inBM true fun _ _ v h =>
      evalM_mixedDiff_zero_of_not_mem_inB C v h
  have hdegY : ∀ j : Fin (2 * n - 1), 1 ≤ (C.inMY ⟨j.val, by omega⟩).card := by
    intro j
    let i : Fin n := ⟨min j.val (n - 1), by omega⟩
    let s : Fin n := ⟨j.val - min j.val (n - 1), by omega⟩
    have hsum : j.val = i.val + s.val := by simp only [i, s]; omega
    have hmd := oneHotShift_mixedDiff C hcomp hm i s j
    rw [evalY_mixedDiff] at hmd
    simp only [hsum, ↓reduceIte] at hmd
    by_contra h0
    have hemp : C.inMY ⟨j.val, by omega⟩ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hzero_sum : (∑ v : C.inMY ⟨j.val, by omega⟩,
        C.coeffM ⟨j.val, by omega⟩ v * mixedDiff (fun a b => C.evalM a b v.val) i s) = 0 :=
      Finset.sum_eq_zero fun v _ =>
        absurd ((Finset.ext_iff.mp hemp v.val).mp v.property) (Finset.notMem_empty _)
    rw [hzero_sum] at hmd
    exact zero_ne_one hmd
  have hWMY : 2 * n - 1 ≤ ∑ j : Fin m, (C.inMY j).card := by
    let emb : Fin (2 * n - 1) ↪ Fin m :=
      ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
    calc 2 * n - 1 = ∑ _j : Fin (2 * n - 1), 1 := by simp
      _ ≤ ∑ j : Fin (2 * n - 1), (C.inMY (emb j)).card := Finset.sum_le_sum fun j _ => hdegY j
      _ = ∑ j ∈ Finset.univ.map emb, (C.inMY j).card :=
          (Finset.sum_map Finset.univ emb (fun j => (C.inMY j).card)).symm
      _ ≤ ∑ j : Fin m, (C.inMY j).card := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  unfold Depth2LinArb.wireCount
  have hMsum : (∑ v : Fin C.numMiddle, (C.inAM v).card) +
      (∑ v : Fin C.numMiddle, (C.inBM v).card) =
      ∑ v : Fin C.numMiddle, ((C.inAM v).card + (C.inBM v).card) :=
    Finset.sum_add_distrib.symm
  have hYsum : ∑ j : Fin m, (C.inMY j).card ≤
      ∑ j : Fin m, ((C.inAY j).card + (C.inBY j).card + (C.inMY j).card) :=
    Finset.sum_le_sum fun _ _ => by omega
  omega

/-- Proposition 6.2: Matching single-wire-exact depth-2 `LIN_F ∘ ARB` circuit for `CONV_n`
over any field `F` achieving wire count `2 n² + 2 n - 1`. -/
theorem exists_depth2_linArb_conv_exact
    (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Depth2LinArb F n (2 * n - 1),
      C.ComputesConv ∧ C.wireCount = 2 * n ^ 2 + 2 * n - 1 := by
  let inA_fn : Fin (2 * n - 1) → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun i : Fin n => i.val ≤ j.val ∧ j.val < i.val + n)
  let C : Depth2LinArb F n (2 * n - 1) :=
    { numMiddle := 2 * n - 1
      inAM := inA_fn
      inBM := inA_fn
      gateM := fun j fA fB =>
        let a' : BitString n := fun i => if h : i ∈ inA_fn j then fA ⟨i, h⟩ else false
        let b' : BitString n := fun s => if h : s ∈ inA_fn j then fB ⟨s, h⟩ else false
        if convBits n a' b' j then 1 else 0
      inAY := fun _ => ∅
      inBY := fun _ => ∅
      inMY := fun j => {j}
      biasY := fun _ => 0
      coeffA := fun _ _ => 0
      coeffB := fun _ _ => 0
      coeffM := fun _ _ => 1 }
  refine ⟨C, ?_, ?_⟩
  · intro a b j
    unfold Depth2LinArb.evalY Depth2LinArb.evalM
    simp only [C, zero_mul, Finset.sum_const_zero, zero_add, one_mul, dite_eq_ite]
    have hM1 : (∑ v : ({j} : Finset (Fin (2 * n - 1))),
        if convBits n
          (fun i => if i ∈ inA_fn v.val then a i else false)
          (fun s => if s ∈ inA_fn v.val then b s else false) v.val then (1 : F) else 0) =
        if convBits n
          (fun i => if i ∈ inA_fn j then a i else false)
          (fun s => if s ∈ inA_fn j then b s else false) j then 1 else 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach ({j} : Finset (Fin (2 * n - 1))) (fun v =>
        if convBits n
          (fun i => if i ∈ inA_fn v then a i else false)
          (fun s => if s ∈ inA_fn v then b s else false) v then (1 : F) else 0),
        Finset.sum_singleton]
    rw [hM1]
    have hfilt : Finset.univ.filter (fun p : Fin n × Fin n =>
        p.fst.val + p.snd.val = j.val ∧
          (if p.fst ∈ inA_fn j then a p.fst else false) = true ∧
          (if p.snd ∈ inA_fn j then b p.snd else false) = true) =
      Finset.univ.filter (fun p : Fin n × Fin n =>
        p.fst.val + p.snd.val = j.val ∧ a p.fst = true ∧ b p.snd = true) := by
      ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hsum => ?_
      have hp1 : p1 ∈ inA_fn j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by have := p2.isLt; omega⟩
      have hp2 : p2 ∈ inA_fn j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by have := p1.isLt; omega⟩
      simp [hp1, hp2]
    unfold convBits
    rw [hfilt]
  · have hsum_inA : ∑ j : Fin (2 * n - 1), (inA_fn j).card = n ^ 2 := by
      dsimp only [inA_fn]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hper_i : ∀ i : Fin n,
          (∑ j : Fin (2 * n - 1), if i.val ≤ j.val ∧ j.val < i.val + n then 1 else 0) = n := by
        intro i
        rw [← Finset.card_filter]
        trans (Finset.univ : Finset (Fin n)).card
        · apply Finset.card_bij (fun (j : Fin (2 * n - 1)) hj =>
            (⟨j.val - i.val, by have := (Finset.mem_filter.mp hj).right; omega⟩ : Fin n))
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_filter.mp hj₁).right
            have h2 := (Finset.mem_filter.mp hj₂).right
            have hv := congr_arg Fin.val h
            simp only at hv
            exact Fin.ext (by omega)
          · intro s _
            refine ⟨⟨i.val + s.val, by have := i.isLt; have := s.isLt; omega⟩, ?_,
              Fin.ext (by simp only; omega)⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp only; omega, by have := s.isLt; simp only; omega⟩
        · simp
      simp_rw [hper_i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    unfold Depth2LinArb.wireCount
    dsimp only [C]
    rw [Finset.sum_add_distrib, hsum_inA]
    simp only [Finset.card_empty, Finset.card_singleton, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- Theorem 6.3: Depth-2 `LIN_F ∘ ARB` wire lower bound `2 n² + 2 n` over any field `F`
for `MULT_n`. -/
theorem depth2_linArb_mult_lb
    (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n)
    (C : Depth2LinArb F n (2 * n)) (hcomp : C.ComputesMult) :
    2 * n ^ 2 + 2 * n ≤ C.wireCount := by
  have hshift := C.computesMult_imp_oneHotShift hcomp
  let jtop : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have htop_ge1 : 1 ≤ (C.inMY jtop).card := by
    by_contra h0
    have hemp : C.inMY jtop = ∅ := Finset.card_eq_zero.mp (by omega)
    have hnoM : ∀ a b, C.evalY a b jtop =
        C.biasY jtop
        + ∑ i : C.inAY jtop, C.coeffA jtop i * (if a i.val then 1 else 0)
        + ∑ s : C.inBY jtop, C.coeffB jtop s * (if b s.val then 1 else 0) := by
      intro a b
      unfold Depth2LinArb.evalY
      have hzero : (∑ v : C.inMY jtop, C.coeffM jtop v * C.evalM a b v.val) = 0 :=
        Finset.sum_eq_zero fun v _ =>
          absurd ((Finset.ext_iff.mp hemp v.val).mp v.property) (Finset.notMem_empty _)
      rw [hzero, add_zero]
    have hbias : C.biasY jtop = 0 := by
      have h := hcomp (fun _ => false) (fun _ => false) jtop
      rw [hnoM] at h
      simpa [multBits, BitString.val_equivFin_false] using h
    have hsum_single : ∀ {S : Finset (Fin n)} (coeff : S → F) (x : S),
        (∑ y : S, coeff y * (if (Pi.single x.val true : BitString n) y.val then (1 : F) else 0)) =
          coeff x := by
      intro S coeff x
      rw [Finset.sum_eq_single x]
      · simp [Pi.single_eq_same]
      · intro y _ hy
        have hne : y.val ≠ x.val := fun heq => hy (Subtype.ext heq)
        simp [Pi.single_eq_of_ne hne]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    have hcA : ∀ i : C.inAY jtop, C.coeffA jtop i = 0 := fun i => by
      have h := hcomp (Pi.single i.val true) (fun _ => false) jtop
      rw [hnoM, hbias, hsum_single] at h
      simpa [multBits, BitString.val_equivFin_false] using h
    have hcB : ∀ s : C.inBY jtop, C.coeffB jtop s = 0 := fun s => by
      have h := hcomp (fun _ => false) (Pi.single s.val true) jtop
      rw [hnoM, hbias, hsum_single] at h
      simpa [multBits, BitString.val_equivFin_false] using h
    have h11 := hcomp (fun _ => true) (fun _ => true) jtop
    rw [hnoM, hbias] at h11
    have hsumA : (∑ i : C.inAY jtop, C.coeffA jtop i * (if true then (1 : F) else 0)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hcA i, zero_mul]
    have hsumB : (∑ s : C.inBY jtop, C.coeffB jtop s * (if true then (1 : F) else 0)) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hcB s, zero_mul]
    rw [hsumA, hsumB] at h11
    simp only [add_zero] at h11
    rw [multBits_allOnes_top hn] at h11
    simp only [↓reduceIte] at h11
    exact zero_ne_one h11
  let C' : Depth2LinArb F n (2 * n - 1) :=
    { numMiddle := C.numMiddle
      inAM := C.inAM
      inBM := C.inBM
      gateM := C.gateM
      inAY := fun j => C.inAY ⟨j.val, by omega⟩
      inBY := fun j => C.inBY ⟨j.val, by omega⟩
      inMY := fun j => C.inMY ⟨j.val, by omega⟩
      biasY := fun j => C.biasY ⟨j.val, by omega⟩
      coeffA := fun j => C.coeffA ⟨j.val, by omega⟩
      coeffB := fun j => C.coeffB ⟨j.val, by omega⟩
      coeffM := fun j => C.coeffM ⟨j.val, by omega⟩ }
  have hC'_shift : C'.ComputesOneHotShift := by
    rcases hshift with ⟨_, hz, hs⟩
    exact ⟨le_rfl, fun a j => hz a j, fun a s j => hs a s j⟩
  have hlb' := depth2_linArb_oneHotShift_lb F hn C' hC'_shift
  have hY_split : (∑ j : Fin (2 * n), ((C.inAY j).card + (C.inBY j).card + (C.inMY j).card)) =
      (∑ j : Fin (2 * n - 1), ((C'.inAY j).card + (C'.inBY j).card + (C'.inMY j).card)) +
      ((C.inAY jtop).card + (C.inBY jtop).card + (C.inMY jtop).card) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    let e : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr h2n.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    congr 1
  have hwire_split : C.wireCount = C'.wireCount +
      ((C.inAY jtop).card + (C.inBY jtop).card + (C.inMY jtop).card) := by
    unfold Depth2LinArb.wireCount
    rw [hY_split]
    dsimp only [C']
    omega
  omega

end Cslib.Circuits.Boolean.IntegerMultWireLB
