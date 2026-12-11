/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Communication.KRWUniversal
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Universal-relation composition: carrier equivalence, leaf-cost model, and averaging

This module provides the shared infrastructure for unconditional KRW universal-relation and
function-with-universal composition lower bounds:

1. **Two-level carrier equivalence (`krwIterInputPairEquiv`, `krwIterOutputPairEquiv`,
   `ecomplexity_krwIterUniversalRel_pair_eq`)**: identifies `KRWIterUniversalRel [m, n]` with
   `KRWUniversalCompose m n`, equating their deterministic communication complexities.
2. **Protocol leaf-cost model (`Protocol.relLeafCost`)**: `ℕ`-valued minimum protocol leaf count
   for solving a relation `R` on `A' × B'` (zero when either side is empty), with swap symmetry,
   union subadditivity, and structural pullback across a protocol's leaves
   (`Protocol.relLeafCost_le_sum_leaves`).
3. **Submatrix splicing and leaf-bit averaging (`krwSplitSubMatrix`, `krwSplice`,
   `two_pow_mul_relLeafCost_le_of_leaf_bit_bound`)**:
   coordinate peeling on partial inner matrices `S → BitString n` and lifting per-bit leaf-slice
   bounds to global leaf-cost lower bounds.

## Main definitions

* `Cslib.Communication.krwIterInputPairEquiv`, `.krwIterOutputPairEquiv`: explicit carrier
  equivalences between `KRWIterInput [m, n]` / `KRWIterOutput [m, n]` and
  `BitString m × (Fin m → BitString n)` / `Fin m × Fin n`.
* `Cslib.Communication.Protocol.relLeafCost`: `ℕ`-valued minimum protocol leaf count on a
  rectangle `A' × B'`.
* `Cslib.Communication.krwSplitSubMatrix`, `.krwSplice`: coordinate-peeling equivalence and
  background splicing on inner-block matrices.

## Main results

* `Cslib.Communication.ecomplexity_krwIterUniversalRel_pair_eq`:
  `CC(KRWIterUniversalRel [m, n]) = CC(KRWUniversalCompose m n)`.
* `Cslib.Communication.Protocol.relLeafCost_le_sum_leaves`: leaf-partition subadditivity of
  `Protocol.relLeafCost`.
* `Cslib.Communication.two_pow_mul_relLeafCost_le_of_leaf_bit_bound`: leaf-bit averaging bound.
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString

/-! ### Exact carrier equivalence `KRWIterUniversalRel [m, n] ↔ KRWUniversalCompose` -/

section CarrierEquiv

private theorem krwIterInputSingleton_eta {n : ℕ} (a : KRWIterInput [n]) :
    KRWIterInput.cons (match a with | .cons x _ => x) (fun _ => .nil) = a := by
  cases a with
  | cons x sub =>
    congr 1
    funext i
    cases sub i
    rfl

/-- Explicit input equivalence between two-level `KRWIterInput [m, n]` and the flat pair
`BitString m × (Fin m → BitString n)` used by `KRWUniversalCompose m n`. -/
def krwIterInputPairEquiv (m n : ℕ) :
    KRWIterInput [m, n] ≃ BitString m × (Fin m → BitString n) where
  toFun
    | .cons u X => (u, fun i => match X i with | .cons x _ => x)
  invFun p := .cons p.1 fun i => .cons (p.2 i) fun _ => .nil
  left_inv a := by
    cases a with
    | cons u X =>
      dsimp only
      congr 1
      funext i
      exact krwIterInputSingleton_eta (X i)
  right_inv p := by
    rcases p with ⟨u, X⟩
    rfl

@[simp] theorem krwIterInputPairEquiv_apply {m n : ℕ}
    (u : BitString m) (X : Fin m → KRWIterInput [n]) :
    krwIterInputPairEquiv m n (.cons u X) = (u, fun i => match X i with | .cons x _ => x) := by
  rfl

@[simp] theorem krwIterInputPairEquiv_symm_apply {m n : ℕ}
    (p : BitString m × (Fin m → BitString n)) :
    (krwIterInputPairEquiv m n).symm p = .cons p.1 fun i => .cons (p.2 i) fun _ => .nil := by
  rfl

/-- Explicit output equivalence between two-level `KRWIterOutput [m, n]` and `Fin m × Fin n`. -/
def krwIterOutputPairEquiv (m n : ℕ) :
    KRWIterOutput [m, n] ≃ Fin m × Fin n where
  toFun
    | .cons i (.cons j .nil) => (i, j)
  invFun p := .cons p.1 (.cons p.2 .nil)
  left_inv
    | .cons _ (.cons _ .nil) => rfl
  right_inv _ := rfl

@[simp] theorem krwIterOutputPairEquiv_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    krwIterOutputPairEquiv m n (.cons i (.cons j .nil)) = (i, j) := by
  rfl

@[simp] theorem krwIterOutputPairEquiv_symm_apply {m n : ℕ} (p : Fin m × Fin n) :
    (krwIterOutputPairEquiv m n).symm p = .cons p.1 (.cons p.2 .nil) := by
  rfl

/-- Two-level `KRWIterUniversalRel [m, n]` coincides with `KRWUniversalCompose m n` under the
explicit carrier equivalences `krwIterInputPairEquiv` and `krwIterOutputPairEquiv`. -/
theorem krwIterUniversalRel_pair_iff {m n : ℕ}
    (a b : KRWIterInput [m, n]) (out : KRWIterOutput [m, n]) :
    KRWIterUniversalRel [m, n] a b out ↔
      KRWUniversalCompose m n (krwIterInputPairEquiv m n a) (krwIterInputPairEquiv m n b)
        (krwIterOutputPairEquiv m n out) := by
  cases a with
  | cons u X =>
    cases b with
    | cons v Y =>
      cases out with
      | cons i rest =>
        cases rest with
        | cons j rest' =>
          cases rest'
          have hsub : ∀ r : Fin m,
              KRWConsistent (X r) (Y r) ↔
                (match X r with | .cons x _ => x) ≠ (match Y r with | .cons y _ => y) := fun r => by
            cases hXr : X r with
            | cons x subX =>
              cases hYr : Y r with
              | cons y subY =>
                simp only [krwConsistent_cons, and_iff_left_iff_imp]
                intro _ _ _
                cases subX _
                cases subY _
                exact krwConsistent_nil
          have hans : KRWIterAnswer (X i) (Y i) (.cons j .nil) ↔
              DiffersAt (match X i with | .cons x _ => x)
                (match Y i with | .cons y _ => y) j := by
            cases hXi : X i with
            | cons x subX =>
              cases hYi : Y i with
              | cons y subY =>
                simp only [krwIterAnswer_singleton]
          simp only [krwIterUniversalRel_iff, krwConsistent_cons, krwIterAnswer_cons_cons,
            krwUniversalCompose_iff, krwIterInputPairEquiv, krwIterOutputPairEquiv_apply,
            Equiv.coe_fn_mk, hsub, hans]

/-- **Exact two-level complexity equivalence:** `KRWIterUniversalRel [m, n]` and
`KRWUniversalCompose m n` have the exact same deterministic communication complexity. -/
theorem ecomplexity_krwIterUniversalRel_pair_eq (m n : ℕ) :
    Protocol.ecomplexity (KRWIterUniversalRel [m, n]) Set.univ Set.univ =
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  refine le_antisymm ?_ ?_
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    let q := (p.comap (krwIterInputPairEquiv m n) (krwIterInputPairEquiv m n)).map
      (krwIterOutputPairEquiv m n).symm
    have hq : q.Solves (KRWIterUniversalRel [m, n]) Set.univ Set.univ := by
      intro a _ b _
      rw [krwIterUniversalRel_pair_iff]
      simp only [q, Protocol.run_map, Protocol.run_comap, Equiv.apply_symm_apply]
      exact hp _ (Set.mem_univ _) _ (Set.mem_univ _)
    exact (Protocol.ecomplexity_le_depth hq).trans (by
      simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    let q := (p.comap (krwIterInputPairEquiv m n).symm (krwIterInputPairEquiv m n).symm).map
      (krwIterOutputPairEquiv m n)
    have hq : q.Solves (KRWUniversalCompose m n) Set.univ Set.univ := by
      intro a _ b _
      have h := (krwIterUniversalRel_pair_iff ((krwIterInputPairEquiv m n).symm a)
        ((krwIterInputPairEquiv m n).symm b) (p.run ((krwIterInputPairEquiv m n).symm a)
          ((krwIterInputPairEquiv m n).symm b))).mp
        (hp _ (Set.mem_univ _) _ (Set.mem_univ _))
      simp only [Equiv.apply_symm_apply] at h
      simpa only [q, Protocol.run_map, Protocol.run_comap] using h
    exact (Protocol.ecomplexity_le_depth hq).trans (by
      simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])

/-- Exact base-2 ceiling logarithm of `a * 2 ^ k` for `1 ≤ a`. -/
theorem clog_two_mul_two_pow {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    Nat.clog 2 (a * 2 ^ k) = Nat.clog 2 a + k := by
  refine le_antisymm (by nat_log) ?_
  rcases Nat.eq_zero_or_pos (Nat.clog 2 a) with hca0 | hca_pos
  · have hle : 2 ^ k ≤ a * 2 ^ k := Nat.le_mul_of_pos_left _ ha
    have hk : k ≤ Nat.clog 2 (a * 2 ^ k) := by
      have h1 : a * 2 ^ k ≤ 2 ^ Nat.clog 2 (a * 2 ^ k) := by nat_log
      have h2 : 2 ^ k ≤ 2 ^ Nat.clog 2 (a * 2 ^ k) := hle.trans h1
      nat_log
    omega
  · have ha_gt : 2 ^ (Nat.clog 2 a - 1) < a := by nat_log
    have hlt2 : 2 ^ (Nat.clog 2 a - 1) * 2 ^ k < a * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_right ha_gt Nat.one_le_two_pow
    have hlt3 : 2 ^ (Nat.clog 2 a + k - 1) < a * 2 ^ k := by
      have heq : Nat.clog 2 a + k - 1 = (Nat.clog 2 a - 1) + k := by omega
      rwa [heq, pow_add]
    nat_log

end CarrierEquiv

/-! ### Protocol leaf-cost model -/

namespace Protocol

open Classical in
/-- `ℕ`-valued minimum protocol leaf count for solving `R` on `A' × B'`, vanishing whenever either
`A'` or `B'` is empty. -/
@[expose] noncomputable def relLeafCost {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A' : Set X) (B' : Set Y) : ℕ :=
  if A' = ∅ ∨ B' = ∅ then 0 else (minLeafCount R A' B').toNat

/-- `relLeafCost` vanishes when Alice's domain is empty. -/
theorem relLeafCost_empty_left {X Y Z : Type*} (R : X → Y → Z → Prop) (B' : Set Y) :
    relLeafCost R ∅ B' = 0 := by
  classical rw [relLeafCost, ite_eq_left (Or.inl rfl)]

/-- `relLeafCost` vanishes when Bob's domain is empty. -/
theorem relLeafCost_empty_right {X Y Z : Type*} (R : X → Y → Z → Prop) (A' : Set X) :
    relLeafCost R A' ∅ = 0 := by
  classical rw [relLeafCost, ite_eq_left (Or.inr rfl)]

/-- On a nonempty rectangle, `relLeafCost` equals `(minLeafCount R A' B').toNat`. -/
theorem relLeafCost_of_nonempty {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A' : Set X} {B' : Set Y} (hA : A'.Nonempty) (hB : B'.Nonempty) :
    relLeafCost R A' B' = (minLeafCount R A' B').toNat := by
  classical
  have hne : ¬ (A' = ∅ ∨ B' = ∅) := by
    rintro (rfl | rfl)
    · exact Set.not_nonempty_empty hA
    · exact Set.not_nonempty_empty hB
  rw [relLeafCost, ite_eq_right hne]

/-- Any protocol solving `R` on `A' × B'` upper-bounds `relLeafCost R A' B'`. -/
theorem relLeafCost_le_leafCount {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A' : Set X} {B' : Set Y} {p : Protocol X Y Z} (hp : p.Solves R A' B') :
    relLeafCost R A' B' ≤ p.leafCount := by
  classical
  by_cases h : A' = ∅ ∨ B' = ∅
  · rw [relLeafCost, ite_eq_left h]
    exact Nat.zero_le _
  · rw [relLeafCost, ite_eq_right h]
    have hle : minLeafCount R A' B' ≤ p.leafCount := minLeafCount_le_leafCount hp
    have hne : minLeafCount R A' B' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    rw [← ENat.natCast_toNat hne] at hle
    exact Nat.cast_le.mp hle

/-- A constant output protocol solving `R` on `A' × B'` bounds `relLeafCost` by `1`. -/
theorem relLeafCost_le_one_of_output {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A' : Set X} {B' : Set Y} (z : Z) (h : ∀ u ∈ A', ∀ v ∈ B', R u v z) :
    relLeafCost R A' B' ≤ 1 :=
  relLeafCost_le_leafCount (p := output z) h

private theorem exists_solves_leafCount_eq_relLeafCost {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A' : Set X} {B' : Set Y}
    (hsol : ∃ p : Protocol X Y Z, p.Solves R A' B')
    (hA : A'.Nonempty) (hB : B'.Nonempty) :
    ∃ p : Protocol X Y Z, p.Solves R A' B' ∧ p.leafCount = relLeafCost R A' B' := by
  obtain ⟨p₀, hp₀⟩ := hsol
  have hne_top : minLeafCount R A' B' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (minLeafCount_le_leafCount hp₀)
  obtain ⟨p, hp, hcnt⟩ := exists_solves_leafCount_eq_minLeafCount hne_top
  refine ⟨p, hp, ?_⟩
  rw [relLeafCost_of_nonempty hA hB, ← hcnt, ENat.toNat_natCast]

private theorem minLeafCount_le_swap {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A' : Set X) (B' : Set Y) :
    minLeafCount R A' B' ≤ minLeafCount (fun y x z => R x y z) B' A' := by
  refine le_minLeafCount_iff.mpr fun p hp => ?_
  have hswap : p.swapPlayers.Solves R A' B' := fun u hu v hv => by
    rw [run_swapPlayers]
    exact hp v hv u hu
  exact (minLeafCount_le_leafCount hswap).trans_eq (by rw [leafCount_swapPlayers])

private theorem minLeafCount_swap {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A' : Set X) (B' : Set Y) :
    minLeafCount R A' B' = minLeafCount (fun y x z => R x y z) B' A' :=
  le_antisymm (minLeafCount_le_swap R A' B') (minLeafCount_le_swap (fun y x z => R x y z) B' A')

/-- Exchanging Alice and Bob preserves `relLeafCost`. -/
theorem relLeafCost_swap {X Y Z : Type*} (R : X → Y → Z → Prop) (A' : Set X) (B' : Set Y) :
    relLeafCost R A' B' = relLeafCost (fun y x z => R x y z) B' A' := by
  classical
  rw [relLeafCost, relLeafCost, minLeafCount_swap]
  simp only [or_comm]

/-- Left-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_union_left {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A₁ A₂ : Set X} {B' : Set Y}
    (hsol : ∃ p : Protocol X Y Z, p.Solves R (A₁ ∪ A₂) B') :
    relLeafCost R (A₁ ∪ A₂) B' ≤ relLeafCost R A₁ B' + relLeafCost R A₂ B' := by
  classical
  obtain ⟨p₀, hp₀⟩ := hsol
  rcases Set.eq_empty_or_nonempty B' with rfl | hB
  · simp [relLeafCost_empty_right]
  rcases Set.eq_empty_or_nonempty A₁ with rfl | hA₁
  · simp [relLeafCost_empty_left]
  rcases Set.eq_empty_or_nonempty A₂ with rfl | hA₂
  · simp [relLeafCost_empty_left]
  obtain ⟨p₁, hp₁, hcnt₁⟩ := exists_solves_leafCount_eq_relLeafCost
    ⟨p₀, fun u hu => hp₀ u (Or.inl hu)⟩ hA₁ hB
  obtain ⟨p₂, hp₂, hcnt₂⟩ := exists_solves_leafCount_eq_relLeafCost
    ⟨p₀, fun u hu => hp₀ u (Or.inr hu)⟩ hA₂ hB
  have hq : (alice (fun u => decide (u ∉ A₁)) p₁ p₂).Solves R (A₁ ∪ A₂) B' :=
    fun u hu v hv => by
    simp only [run_alice]
    by_cases hu₁ : u ∈ A₁
    · simp only [hu₁, not_true_eq_false, decide_false, Bool.cond_false]
      exact hp₁ u hu₁ v hv
    · simp only [hu₁, not_false_eq_true, decide_true, Bool.cond_true]
      exact hp₂ u (hu.resolve_left hu₁) v hv
  rw [← hcnt₁, ← hcnt₂]
  exact relLeafCost_le_leafCount hq

/-- Right-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_union_right {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A' : Set X} {B₁ B₂ : Set Y}
    (hsol : ∃ p : Protocol X Y Z, p.Solves R A' (B₁ ∪ B₂)) :
    relLeafCost R A' (B₁ ∪ B₂) ≤ relLeafCost R A' B₁ + relLeafCost R A' B₂ := by
  obtain ⟨p, hp⟩ := hsol
  have hsolU : ∃ q : Protocol Y X Z, q.Solves (fun y x z => R x y z) (B₁ ∪ B₂) A' := by
    refine ⟨p.swapPlayers, fun v hv u hu => ?_⟩
    rw [run_swapPlayers]
    exact hp u hu v hv
  rw [relLeafCost_swap R A' (B₁ ∪ B₂), relLeafCost_swap R A' B₁, relLeafCost_swap R A' B₂]
  exact relLeafCost_union_left hsolU

/-- Finite left-union subadditivity of `relLeafCost`. -/
theorem relLeafCost_biUnion_left {X Y Z ι : Type*} {R : X → Y → Z → Prop}
    (S : Finset ι) (A : ι → Set X) (B' : Set Y)
    (hsol : ∃ p : Protocol X Y Z, p.Solves R (⋃ i ∈ S, A i) B') :
    relLeafCost R (⋃ i ∈ S, A i) B' ≤ ∑ i ∈ S, relLeafCost R (A i) B' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      relLeafCost_empty_left, Finset.sum_empty, le_rfl]
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext u
      simp
    rw [hunion] at hsol ⊢
    rw [Finset.sum_insert ha]
    obtain ⟨p, hp⟩ := hsol
    exact (relLeafCost_union_left ⟨p, hp⟩).trans
      (Nat.add_le_add_left (ih ⟨p, fun u hu v hv => hp u (Or.inr hu) v hv⟩) _)

private theorem set_eq_inter_false_union_true {α : Type*} (S : Set α) (g : α → Bool) :
    S = (S ∩ {a | g a = false}) ∪ (S ∩ {a | g a = true}) := by
  ext a
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  cases g a <;> simp

private theorem set_inter_preimage_inter {α β : Type*} (S : Set α) (f : α → β)
    (T₁ T₂ : Set β) :
    S ∩ {a | f a ∈ T₁ ∩ T₂} = (S ∩ {a | f a ∈ T₁}) ∩ {a | f a ∈ T₂} := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- Shared left-side branching step for `relLeafCost_le_sum_leaves` (reused for Bob's step via
`relLeafCost_swap`). -/
private theorem relLeafCost_le_sum_split_left {X Y Z X' : Type*} {R : X → Y → Z → Prop}
    {k₀ k₁ : ℕ} {A₀ : Set X} {B₀ : Set Y} (fX : X → X') (send : X' → Bool)
    {A : Fin (k₀ + k₁) → Set X} {B : Fin (k₀ + k₁) → Set Y}
    (LA₀ : Fin k₀ → Set X') (LA₁ : Fin k₁ → Set X')
    (B₀s : Fin k₀ → Set Y) (B₁s : Fin k₁ → Set Y)
    (hsol : ∃ q : Protocol X Y Z, q.Solves R A₀ B₀)
    (hA0 : ∀ i, A (Fin.castAdd k₁ i) = A₀ ∩ {u | fX u ∈ {x | send x = false} ∩ LA₀ i})
    (hB0 : ∀ i, B (Fin.castAdd k₁ i) = B₀s i)
    (hA1 : ∀ i, A (Fin.natAdd k₀ i) = A₀ ∩ {u | fX u ∈ {x | send x = true} ∩ LA₁ i})
    (hB1 : ∀ i, B (Fin.natAdd k₀ i) = B₁s i)
    (hih₀ : relLeafCost R (A₀ ∩ {u | send (fX u) = false}) B₀ ≤
      ∑ i : Fin k₀,
        relLeafCost R ((A₀ ∩ {u | send (fX u) = false}) ∩ {u | fX u ∈ LA₀ i}) (B₀s i))
    (hih₁ : relLeafCost R (A₀ ∩ {u | send (fX u) = true}) B₀ ≤
      ∑ i : Fin k₁,
        relLeafCost R ((A₀ ∩ {u | send (fX u) = true}) ∩ {u | fX u ∈ LA₁ i}) (B₁s i)) :
    relLeafCost R A₀ B₀ ≤ ∑ i : Fin (k₀ + k₁), relLeafCost R (A i) (B i) := by
  have h1 : relLeafCost R A₀ B₀ ≤
      relLeafCost R (A₀ ∩ {u | send (fX u) = false}) B₀ +
      relLeafCost R (A₀ ∩ {u | send (fX u) = true}) B₀ := by
    have hsplit := set_eq_inter_false_union_true A₀ (send ∘ fX)
    calc relLeafCost R A₀ B₀
        = relLeafCost R
            (A₀ ∩ {a | (send ∘ fX) a = false} ∪ A₀ ∩ {a | (send ∘ fX) a = true}) B₀ := by
          rw [← hsplit]
      _ ≤ relLeafCost R (A₀ ∩ {u | send (fX u) = false}) B₀ +
          relLeafCost R (A₀ ∩ {u | send (fX u) = true}) B₀ :=
        relLeafCost_union_left (hsplit ▸ hsol)
  rw [Fin.sum_univ_add]
  have hs0 : ∑ i : Fin k₀, relLeafCost R (A (Fin.castAdd k₁ i)) (B (Fin.castAdd k₁ i)) =
      ∑ i : Fin k₀,
        relLeafCost R ((A₀ ∩ {u | send (fX u) = false}) ∩ {u | fX u ∈ LA₀ i}) (B₀s i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hA0 i, hB0 i, set_inter_preimage_inter]
      rfl
  have hs1 : ∑ i : Fin k₁, relLeafCost R (A (Fin.natAdd k₀ i)) (B (Fin.natAdd k₀ i)) =
      ∑ i : Fin k₁,
        relLeafCost R ((A₀ ∩ {u | send (fX u) = true}) ∩ {u | fX u ∈ LA₁ i}) (B₁s i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hA1 i, hB1 i, set_inter_preimage_inter]
      rfl
  rw [hs0, hs1]
  exact h1.trans (Nat.add_le_add hih₀ hih₁)

/-- Structural induction on a protocol `p`: `relLeafCost` on `A₀ × B₀` is bounded by the sum of
`relLeafCost` across all leaf rectangles of `p` pulled back along `(fX, fY)`. -/
theorem relLeafCost_le_sum_leaves {X Y Z X' Y' Z' : Type*}
    {R : X → Y → Z → Prop}
    (p : Protocol X' Y' Z') (fX : X → X') (fY : Y → Y')
    (A₀ : Set X) (B₀ : Set Y) (hsol : ∃ q : Protocol X Y Z, q.Solves R A₀ B₀) :
    relLeafCost R A₀ B₀ ≤
      ∑ i : Fin p.leafCount,
        relLeafCost R (A₀ ∩ {u | fX u ∈ p.leafAlice i})
          (B₀ ∩ {v | fY v ∈ p.leafBob i}) := by
  obtain ⟨q, hq⟩ := hsol
  induction p generalizing A₀ B₀ with
  | output _ =>
    change relLeafCost R A₀ B₀ ≤
      ∑ _ : Fin 1, relLeafCost R (A₀ ∩ Set.univ) (B₀ ∩ Set.univ)
    rw [Fin.sum_univ_one, Set.inter_univ, Set.inter_univ]
  | alice send p₀ p₁ ih₀ ih₁ =>
    exact relLeafCost_le_sum_split_left fX send p₀.leafAlice p₁.leafAlice
      (fun i => B₀ ∩ {v | fY v ∈ p₀.leafBob i}) (fun i => B₀ ∩ {v | fY v ∈ p₁.leafBob i})
      ⟨q, hq⟩
      (fun i => by simp only [leafAlice_alice_castAdd])
      (fun i => by simp only [leafBob_alice_castAdd])
      (fun i => by simp only [leafAlice_alice_natAdd])
      (fun i => by simp only [leafBob_alice_natAdd])
      (ih₀ _ B₀ fun u hu v hv => hq u hu.1 v hv)
      (ih₁ _ B₀ fun u hu v hv => hq u hu.1 v hv)
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hq_swap : q.swapPlayers.Solves (fun y x z => R x y z) B₀ A₀ := fun v hv u hu => by
      rw [run_swapPlayers]
      exact hq u hu v hv
    rw [relLeafCost_swap R A₀ B₀]
    simp_rw [relLeafCost_swap R]
    exact relLeafCost_le_sum_split_left fY send p₀.leafBob p₁.leafBob
      (fun i => A₀ ∩ {u | fX u ∈ p₀.leafAlice i}) (fun i => A₀ ∩ {u | fX u ∈ p₁.leafAlice i})
      ⟨q.swapPlayers, hq_swap⟩
      (fun i => by simp only [leafBob_bob_castAdd])
      (fun i => by simp only [leafAlice_bob_castAdd])
      (fun i => by simp only [leafBob_bob_natAdd])
      (fun i => by simp only [leafAlice_bob_natAdd])
      (by
        rw [← relLeafCost_swap R]
        simp_rw [← relLeafCost_swap R]
        exact ih₀ A₀ _ fun u hu v hv => hq u hu v hv.1)
      (by
        rw [← relLeafCost_swap R]
        simp_rw [← relLeafCost_swap R]
        exact ih₁ A₀ _ fun u hu v hv => hq u hu v hv.1)

end Protocol

/-! ### Submatrix splicing and leaf-bit averaging -/

section SplicingAndAveraging

/-- Splitting equivalence peeling coordinate `i ∈ S` off `S → BitString n`. -/
@[expose] def krwSplitSubMatrix {m n : ℕ} {S : Finset (Fin m)} (i : Fin m) (hiS : i ∈ S) :
    ({j : Fin m // j ∈ S} → BitString n) ≃
      BitString n × ({j : Fin m // j ∈ S.erase i} → BitString n) where
  toFun W := (W ⟨i, hiS⟩, fun j => W ⟨j.val, Finset.mem_of_mem_erase j.property⟩)
  invFun p j :=
    if hji : j.val = i then p.1
    else p.2 ⟨j.val, Finset.mem_erase.mpr ⟨hji, j.property⟩⟩
  left_inv W := by
    funext ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  right_inv := fun ⟨x, W'⟩ => by
    refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
    simp [Finset.ne_of_mem_erase hj]

/-- Splice a partial assignment `W` on `S` with background matrix `z` outside `S`. -/
@[expose] def krwSplice {m n : ℕ} (S : Finset (Fin m)) (z : Fin m → BitString n)
    (W : {j : Fin m // j ∈ S} → BitString n) : Fin m → BitString n :=
  fun j => if hj : j ∈ S then W ⟨j, hj⟩ else z j

/-- Splicing after peeling coordinate `i` off `S` equals splicing on `S.erase i` over the
updated background matrix `Function.update z i x`. -/
theorem krwSplice_splitSubMatrix_symm {m n : ℕ} {S : Finset (Fin m)} {i : Fin m}
    (hiS : i ∈ S) (z : Fin m → BitString n) (x : BitString n)
    (W' : {j : Fin m // j ∈ S.erase i} → BitString n) :
    krwSplice S z ((krwSplitSubMatrix i hiS).symm (x, W')) =
      krwSplice (S.erase i) (Function.update z i x) W' := by
  funext j
  dsimp only [krwSplice, krwSplitSubMatrix, Equiv.coe_fn_symm_mk]
  by_cases hji : j = i
  · subst hji
    simp only [hiS, ↓reduceDIte, Finset.notMem_erase, Function.update_self]
  · by_cases hjS : j ∈ S
    · have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hjS⟩
      simp only [hjS, hji, ↓reduceDIte, hje]
    · have hje : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
      simp only [hjS, hje, ↓reduceDIte, Function.update_of_ne hji]

/-- Abstract averaging of a subadditive rectangle cost `cost` across an `L`-piece rectangle cover
`(alice, bob, out)` by splitting each piece on the single bit `W (out r).1 (out r).2 ∈ {false,
true}`: a per-bit piece bound `C * (2 ^ n) ^ m` lifts to `2 ^ n * cost A₀ B₀ ≤ 2 * C * L`. -/
private theorem two_pow_mul_cost_le_of_bit_bound {m n : ℕ}
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (A₀ B₀ : Set (BitString m))
    (L : ℕ)
    (alice bob : Fin L → Set (BitString m × (Fin m → BitString n)))
    (out : Fin L → Fin m × Fin n)
    (hcover : ∀ W : Fin m → BitString n,
      cost A₀ B₀ ≤ ∑ r : Fin L,
        cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}))
    (C : ℕ)
    (hbit : ∀ (r : Fin L) (c : Bool),
      2 ^ n * ∑ W : Fin m → BitString n,
        cost
          {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = c}
          {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = c} ≤
        C * (2 ^ n) ^ m) :
    2 ^ n * cost A₀ B₀ ≤ 2 * C * L := by
  let Abit (r : Fin L) (c : Bool) (W : Fin m → BitString n) : Set (BitString m) :=
    {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = c}
  let Bbit (r : Fin L) (c : Bool) (W : Fin m → BitString n) : Set (BitString m) :=
    {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = c}
  have hpiece (r : Fin L) :
      2 ^ n * ∑ W : Fin m → BitString n,
        cost (A₀ ∩ {u | (u, W) ∈ alice r})
          (B₀ ∩ {v | (v, W) ∈ bob r}) ≤ 2 * C * (2 ^ n) ^ m := by
    have hsplitW (W : Fin m → BitString n) :
        cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) ≤
          cost (Abit r false W) (Bbit r false W) + cost (Abit r true W) (Bbit r true W) := by
      have hEq (c : Bool) (hW : W (out r).1 (out r).2 = c) :
          cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) =
            cost (Abit r c W) (Bbit r c W) := by
        congr 1
        · ext u
          simp only [Abit, Set.mem_inter_iff, Set.mem_ofPred_eq, hW, and_true]
        · ext v
          simp only [Bbit, Set.mem_inter_iff, Set.mem_ofPred_eq, hW, and_true]
      rcases Bool.eq_false_or_eq_true (W (out r).1 (out r).2) with hW | hW
      · rw [hEq true hW]
        exact Nat.le_add_left _ _
      · rw [hEq false hW]
        exact Nat.le_add_right _ _
    calc 2 ^ n * ∑ W : Fin m → BitString n,
          cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r})
        ≤ 2 ^ n * ∑ W : Fin m → BitString n,
            (cost (Abit r false W) (Bbit r false W) + cost (Abit r true W) (Bbit r true W)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hsplitW W)
      _ = 2 ^ n * ∑ W : Fin m → BitString n, cost (Abit r false W) (Bbit r false W) +
          2 ^ n * ∑ W : Fin m → BitString n, cost (Abit r true W) (Bbit r true W) := by
          rw [Finset.sum_add_distrib, Nat.mul_add]
      _ ≤ C * (2 ^ n) ^ m + C * (2 ^ n) ^ m := Nat.add_le_add (hbit r false) (hbit r true)
      _ = 2 * C * (2 ^ n) ^ m := by ring
  have htot : (2 ^ n) ^ m * (2 ^ n * cost A₀ B₀) ≤ (2 ^ n) ^ m * (2 * C * L) := by
    calc (2 ^ n) ^ m * (2 ^ n * cost A₀ B₀)
        = 2 ^ n * ∑ _W : Fin m → BitString n, cost A₀ B₀ := by
          sum_ring [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ 2 ^ n * ∑ W : Fin m → BitString n, ∑ r : Fin L,
            cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hcover W)
      _ = ∑ r : Fin L, 2 ^ n * ∑ W : Fin m → BitString n,
            cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _r : Fin L, 2 * C * (2 ^ n) ^ m := Finset.sum_le_sum fun r _ => hpiece r
      _ = (2 ^ n) ^ m * (2 * C * L) := by sum_ring [Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_left htot (pow_pos Nat.one_le_two_pow m)

/-- Averaging `relLeafCost` across all leaf rectangles of a protocol `p` and splitting each leaf on
its output bit `W out.1 out.2 ∈ {false, true}` lifts a per-bit leaf-completion bound `C * (2^n)^m`
to `2 ^ n * relLeafCost R A₀ B₀ ≤ 2 * C * p.leafCount`. -/
theorem two_pow_mul_relLeafCost_le_of_leaf_bit_bound {m n : ℕ} {Z : Type*}
    {R : BitString m → BitString m → Z → Prop}
    (p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n))
    (A₀ B₀ : Set (BitString m))
    (hsol : ∃ q : Protocol (BitString m) (BitString m) Z, q.Solves R A₀ B₀)
    (C : ℕ)
    (hbit : ∀ (r : Fin p.leafCount) (c : Bool),
      2 ^ n * ∑ W : Fin m → BitString n,
        Protocol.relLeafCost R
          {u | u ∈ A₀ ∧ (u, W) ∈ p.leafAlice r ∧ W (p.leafOutput r).1 (p.leafOutput r).2 = c}
          {v | v ∈ B₀ ∧ (v, W) ∈ p.leafBob r ∧ W (p.leafOutput r).1 (p.leafOutput r).2 = c} ≤
        C * (2 ^ n) ^ m) :
    2 ^ n * Protocol.relLeafCost R A₀ B₀ ≤ 2 * C * p.leafCount :=
  two_pow_mul_cost_le_of_bit_bound (Protocol.relLeafCost R) A₀ B₀ p.leafCount
    p.leafAlice p.leafBob p.leafOutput
    (fun W => Protocol.relLeafCost_le_sum_leaves p (·, W) (·, W) A₀ B₀ hsol) C hbit

end SplicingAndAveraging

end Cslib.Communication
