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
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.UniversalComposition.CostModel
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional GMWW17 / Koroth–Meir and EIRS01 / Håstad–Wigderson composition lower bounds

This module proves unconditional protocol leaf-count and communication-depth lower bounds for
`KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`), `KRWUniversalCompose m n` (`U_m ⋄_{KRW} U_n`),
and `KRWIterUniversalRel [m, n]`
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017,
KorothMeir2018].

## Main results

* `Cslib.Communication.two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose`,
  `.two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose`:
  `2 ^ n * formulaSize f ≤ 4 * m * p.leafCount` for every protocol solving
  `KWUniversalCompose f n` [GavinskyMeirWeinsteinWigderson2017, KorothMeir2018].
* `Cslib.Communication.clog_formulaSize_add_le_ecomplexity_kwUniversalCompose`,
  `.formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose`,
  `.exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose`:
  `log₂ L(f) + n - O(log m)`, Spira `D(f)/4 + n - O(log m)`, and Shannon-hard slope-1
  `D(f) + n - O(log m)` depth lower bounds [Spira1971].
* `Cslib.Communication.exists_add_le_ecomplexity_krwUniversalCompose`,
  `.exists_add_le_ecomplexity_krwIterUniversalRel_pair`: unconditional `m + n - O(log m)` lower
  bounds on `KRWUniversalCompose m n` and `KRWIterUniversalRel [m, n]`
  [EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993].

## References

* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication complexity towards lower
  bounds on circuit depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward Better Formula Lower Bounds: The
  Composition of a Function and a Universal Relation*][GavinskyMeirWeinsteinWigderson2017]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
* [S. Koroth and O. Meir, *Improved Composition Theorems for Functions and
  Relations*][KorothMeir2018]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.BooleanFunction Cslib.Circuits Cslib.Circuits.Boolean
open scoped Cslib.Circuits

section GMWWComposition

namespace Protocol

open Classical in
/-- Internal `ℕ`-valued minimum protocol leaf count for solving `R` on `A' × B'`, vanishing
whenever either `A'` or `B'` is empty. -/
private noncomputable def relLeafCost {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A' : Set X) (B' : Set Y) : ℕ :=
  if A' = ∅ ∨ B' = ∅ then 0 else (minLeafCount R A' B').toNat

private theorem relLeafCost_empty_left {X Y Z : Type*} (R : X → Y → Z → Prop) (B' : Set Y) :
    relLeafCost R ∅ B' = 0 := by
  classical rw [relLeafCost, ite_eq_left (Or.inl rfl)]

private theorem relLeafCost_empty_right {X Y Z : Type*} (R : X → Y → Z → Prop) (A' : Set X) :
    relLeafCost R A' ∅ = 0 := by
  classical rw [relLeafCost, ite_eq_left (Or.inr rfl)]

private theorem relLeafCost_of_nonempty {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A' : Set X} {B' : Set Y} (hA : A'.Nonempty) (hB : B'.Nonempty) :
    relLeafCost R A' B' = (minLeafCount R A' B').toNat := by
  classical
  have hne : ¬ (A' = ∅ ∨ B' = ∅) := by
    rintro (rfl | rfl)
    · exact Set.not_nonempty_empty hA
    · exact Set.not_nonempty_empty hB
  rw [relLeafCost, ite_eq_right hne]

private theorem relLeafCost_le_leafCount {X Y Z : Type*} {R : X → Y → Z → Prop}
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

private theorem relLeafCost_le_one_of_output {X Y Z : Type*} {R : X → Y → Z → Prop}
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

private theorem relLeafCost_swap {X Y Z : Type*} (R : X → Y → Z → Prop) (A' : Set X) (B' : Set Y) :
    relLeafCost R A' B' = relLeafCost (fun y x z => R x y z) B' A' := by
  classical
  rw [relLeafCost, relLeafCost, minLeafCount_swap]
  simp only [or_comm]

private theorem relLeafCost_union_left {X Y Z : Type*} {R : X → Y → Z → Prop}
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

private theorem relLeafCost_union_right {X Y Z : Type*} {R : X → Y → Z → Prop}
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

private theorem relLeafCost_biUnion_left {X Y Z ι : Type*} {R : X → Y → Z → Prop}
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
private theorem relLeafCost_le_sum_leaves {X Y Z X' Y' Z' : Type*}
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

/-- Averaging `relLeafCost` across all leaf rectangles of a protocol `p` and splitting each leaf on
its output bit `W out.1 out.2 ∈ {false, true}` lifts a per-bit leaf-completion bound `C * (2^n)^m`
to `2 ^ n * relLeafCost R A₀ B₀ ≤ 2 * C * p.leafCount`. -/
private theorem two_pow_mul_relLeafCost_le_of_leaf_bit_bound {m n : ℕ} {Z : Type*}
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

private theorem krw_bool_eq_of_ne {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Shared coordinate-splitting step for recursive `krwSplice` slice sums over an abstract cost
functional `cost`: fixing coordinate `i ∈ S` to `b₀.2 i` splits Bob's slice into `Bhit` (cost `≤ 1`)
and `Brec` (bounded by `R * (2 ^ n) ^ k`). -/
private theorem sum_krwSplice_coord_step {m n k R : ℕ} {S : Finset (Fin m)} (hcard : S.card = k + 1)
    {i : Fin m} (hiS : i ∈ S)
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (h_empty_left : ∀ B', cost ∅ B' = 0)
    (A B : Set (BitString m × (Fin m → BitString n)))
    (b₀ : BitString m × (Fin m → BitString n)) (z : Fin m → BitString n)
    (h_step : ∀ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
      cost {u | (u, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
              {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
           {v | (v, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈ B} ≤
        1 + cost {u | (u, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
                {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
             {v | (v, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
                {b ∈ B | b.1 i ≠ b₀.1 i}})
    (hIH : 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
      cost {u | (u, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
              {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
           {v | (v, krwSplice (S.erase i) (Function.update z i (b₀.2 i)) W') ∈
              {b ∈ B | b.1 i ≠ b₀.1 i}} ≤ R * (2 ^ n) ^ k) :
    2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
      cost {u | (u, krwSplice S z W) ∈ {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}}
           {v | (v, krwSplice S z W) ∈ B} ≤
      (2 ^ n + R) * (2 ^ n) ^ k := by
  let Ai : Set (BitString m × (Fin m → BitString n)) :=
    {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}
  let Brec : Set (BitString m × (Fin m → BitString n)) := {b ∈ B | b.1 i ≠ b₀.1 i}
  let z' : Fin m → BitString n := Function.update z i (b₀.2 i)
  have hcard_erase : (S.erase i).card = k := by
    rw [Finset.card_erase_of_mem hiS, hcard, Nat.add_sub_cancel]
  have hcard_W' : (Finset.univ : Finset ({j : Fin m // j ∈ S.erase i} → BitString n)).card =
      (2 ^ n) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_coe, hcard_erase]
  rw [← Equiv.sum_comp (krwSplitSubMatrix i hiS).symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (b₀.2 i)]
  · calc 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
          cost
            {u | (u, krwSplice S z ((krwSplitSubMatrix i hiS).symm (b₀.2 i, W'))) ∈ Ai}
            {v | (v, krwSplice S z ((krwSplitSubMatrix i hiS).symm (b₀.2 i, W'))) ∈ B}
        = 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
            cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai}
              {v | (v, krwSplice (S.erase i) z' W') ∈ B} := by
            simp_rw [krwSplice_splitSubMatrix_symm hiS]
            rfl
      _ ≤ 2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
            (1 + cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai}
              {v | (v, krwSplice (S.erase i) z' W') ∈ Brec}) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W' _ => h_step W')
      _ = 2 ^ n * (2 ^ n) ^ k +
            2 ^ n * ∑ W' : {j : Fin m // j ∈ S.erase i} → BitString n,
              cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai}
                {v | (v, krwSplice (S.erase i) z' W') ∈ Brec} := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard_W',
              Nat.mul_add]
      _ ≤ 2 ^ n * (2 ^ n) ^ k + R * (2 ^ n) ^ k := Nat.add_le_add_left hIH _
      _ = (2 ^ n + R) * (2 ^ n) ^ k := by ring
  · intro x _ hxne
    refine Finset.sum_eq_zero fun W' _ => ?_
    have hempty :
        {u | (u, krwSplice S z ((krwSplitSubMatrix i hiS).symm (x, W'))) ∈ Ai} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Ai, krwSplice,
        krwSplitSubMatrix, Equiv.coe_fn_symm_mk, hiS, ↓reduceDIte]
      exact fun h => hxne h.2.2
    rw [hempty]
    exact h_empty_left _
  · exact fun hnot => False.elim (hnot (Finset.mem_univ _))

/-- **Abstract GMWW17 / Koroth–Meir recursive slice-sum bound (pure `ℕ`):**
for any subadditive rectangle cost `cost` on disjoint subsets of `BitString m`, if `2 * m ≤ 2 ^ n`
and every `(a, b) ∈ A × B` shares a differing active coordinate `i ∈ S` with `a.2 i = b.2 i`, then
`2 ^ n * ∑ W, cost (A^{W, z}) (B^{W, z}) ≤ 2 * m * (2 ^ n) ^ #S`. -/
private theorem sum_krwCost_le_of_forall_exists_eq_on {m n : ℕ} (h2m : 2 * m ≤ 2 ^ n)
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (h_empty_left : ∀ B', cost ∅ B' = 0)
    (h_empty_right : ∀ A', cost A' ∅ = 0)
    (h_single : ∀ (i : Fin m) (A' B' : Set (BitString m)),
      (∀ u ∈ A', ∀ v ∈ B', u i ≠ v i) → cost A' B' ≤ 1)
    (h_union_right : ∀ A' B₁ B₂, Disjoint A' (B₁ ∪ B₂) →
      cost A' (B₁ ∪ B₂) ≤ cost A' B₁ + cost A' B₂)
    (h_biUnion_left : ∀ (S : Finset (Fin m)) (As : Fin m → Set (BitString m))
      (B' : Set (BitString m)), Disjoint (⋃ i ∈ S, As i) B' →
      cost (⋃ i ∈ S, As i) B' ≤ ∑ i ∈ S, cost (As i) B') :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∀ (A B : Set (BitString m × (Fin m → BitString n))),
        (∀ a ∈ A, ∀ b ∈ B, ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
        ∀ (z : Fin m → BitString n),
          2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            cost {u : BitString m | (u, krwSplice S z W) ∈ A}
              {v : BitString m | (v, krwSplice S z W) ∈ B} ≤
            2 * m * (2 ^ n) ^ k
  | 0, S, hcard, A, B, hAB, z => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hzero (W : {i : Fin m // i ∈ (∅ : Finset (Fin m))} → BitString n) :
        cost {u | (u, krwSplice ∅ z W) ∈ A} {v | (v, krwSplice ∅ z W) ∈ B} = 0 := by
      by_cases hA : {u | (u, krwSplice ∅ z W) ∈ A} = ∅
      · rw [hA]
        exact h_empty_left _
      · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hA
        have hB : {v | (v, krwSplice ∅ z W) ∈ B} = ∅ := Set.eq_empty_of_forall_notMem fun v hv =>
          let ⟨i, hi, _⟩ := hAB _ hu _ hv
          Finset.notMem_empty i hi
        rw [hB]
        exact h_empty_right _
    simp only [hzero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_le]
  | k + 1, S, hcard, A, B, hAB, z => by
    classical
    by_cases hBempty : B = ∅
    · subst hBempty
      simp only [Set.mem_empty_iff_false, Set.ofPred_false, h_empty_right, Finset.sum_const_zero,
        Nat.mul_zero, Nat.zero_le]
    obtain ⟨b₀, hb₀⟩ := Set.ne_empty_iff_nonempty.mp hBempty
    let Ai (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {a ∈ A | a.1 i ≠ b₀.1 i ∧ a.2 i = b₀.2 i}
    let Bhit (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {b ∈ B | b.1 i = b₀.1 i}
    let Brec (i : Fin m) : Set (BitString m × (Fin m → BitString n)) :=
      {b ∈ B | b.1 i ≠ b₀.1 i}
    have hdisj_W (W : Fin m → BitString n) :
        Disjoint {u : BitString m | (u, W) ∈ A} {v : BitString m | (v, W) ∈ B} :=
      Set.disjoint_left.mpr fun u huA huB => by
        obtain ⟨_, _, hne, _⟩ := hAB (u, W) huA (u, W) huB
        exact hne rfl
    have hcover (W : {i : Fin m // i ∈ S} → BitString n) :
        {u : BitString m | (u, krwSplice S z W) ∈ A} =
          ⋃ i ∈ S, {u : BitString m | (u, krwSplice S z W) ∈ Ai i} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ai]
      exact ⟨fun huA => let ⟨i, hiS, hne, heq⟩ := hAB (u, krwSplice S z W) huA b₀ hb₀
        ⟨i, hiS, huA, hne, heq⟩, fun ⟨_, _, huA, _, _⟩ => huA⟩
    have hstep1 (W : {i : Fin m // i ∈ S} → BitString n) :
        cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ B} ≤
          ∑ i ∈ S, cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} := by
      rw [hcover W]
      exact h_biUnion_left S _ _ (hcover W ▸ hdisj_W (krwSplice S z W))
    have hcoord (i : Fin m) (hiS : i ∈ S) :
        2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} ≤
          (2 ^ n + 2 * m) * (2 ^ n) ^ k := by
      let z' : Fin m → BitString n := Function.update z i (b₀.2 i)
      have hcard_erase : (S.erase i).card = k := by
        rw [Finset.card_erase_of_mem hiS, hcard, Nat.add_sub_cancel]
      have hAB_rec : ∀ a ∈ Ai i, ∀ b ∈ Brec i,
          ∃ j ∈ S.erase i, a.1 j ≠ b.1 j ∧ a.2 j = b.2 j := fun a ha b hb => by
        obtain ⟨j, hjS, hne, heq⟩ := hAB a ha.1 b hb.1
        refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjS⟩, hne, heq⟩
        rintro rfl
        exact hne (krw_bool_eq_of_ne ha.2.1 hb.2)
      refine sum_krwSplice_coord_step hcard hiS cost h_empty_left A B b₀ z (fun W' => ?_)
        (sum_krwCost_le_of_forall_exists_eq_on h2m cost h_empty_left h_empty_right h_single
          h_union_right h_biUnion_left k (S.erase i) hcard_erase (Ai i) (Brec i) hAB_rec z')
      have hBsplit : {v | (v, krwSplice (S.erase i) z' W') ∈ B} =
          {v | (v, krwSplice (S.erase i) z' W') ∈ Bhit i} ∪
          {v | (v, krwSplice (S.erase i) z' W') ∈ Brec i} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_union, Bhit, Brec]
        by_cases hv : v i = b₀.1 i <;> simp [hv]
      have hhit_le : cost {u | (u, krwSplice (S.erase i) z' W') ∈ Ai i}
          {v | (v, krwSplice (S.erase i) z' W') ∈ Bhit i} ≤ 1 :=
        h_single i _ _ fun u hu v hv => by
          have hvi : v i = b₀.1 i := hv.2
          rw [hvi]
          exact hu.2.1
      rw [hBsplit]
      exact (h_union_right _ _ _ (hBsplit ▸ (hdisj_W _).mono_left fun _ hu => hu.1)).trans
        (Nat.add_le_add_right hhit_le _)
    have hS_le : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    calc 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
          cost {u | (u, krwSplice S z W) ∈ A} {v | (v, krwSplice S z W) ∈ B}
        ≤ 2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            ∑ i ∈ S, cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hstep1 W)
      _ = ∑ i ∈ S, 2 ^ n * ∑ W : {j : Fin m // j ∈ S} → BitString n,
            cost {u | (u, krwSplice S z W) ∈ Ai i} {v | (v, krwSplice S z W) ∈ B} := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _i ∈ S, (2 ^ n + 2 * m) * (2 ^ n) ^ k := Finset.sum_le_sum fun i hi => hcoord i hi
      _ = S.card * ((2 ^ n + 2 * m) * (2 ^ n) ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * ((2 ^ n + 2 ^ n) * (2 ^ n) ^ k) :=
          Nat.mul_le_mul hS_le (Nat.mul_le_mul_right _ (Nat.add_le_add_left h2m _))
      _ = 2 * m * (2 ^ n) ^ (k + 1) := by
          rw [pow_succ]
          ring

private noncomputable abbrev kwLeafCost {m : ℕ} (A' B' : Set (BitString m)) : ℕ :=
  Protocol.relLeafCost DiffersAt A' B'

private theorem exists_differsAt_protocol {m : ℕ} (hm : 1 ≤ m) {A' B' : Set (BitString m)}
    (hdisj : Disjoint A' B') :
    ∃ p : KWProtocol (Fin m), p.Solves DiffersAt A' B' :=
  ⟨universalRelUpperProtocol m hm, fun x hx y hy =>
    (universalRel_iff.mp (solves_universalRelUpperProtocol hm x (Set.mem_univ _)
      y (Set.mem_univ _))) (fun hxy => hdisj.le_bot ⟨hx, hxy ▸ hy⟩)⟩

/-- **Core GMWW17 / Koroth–Meir recursive leaf-completion bound (pure `ℕ`):**
if `1 ≤ m`, `2 * m ≤ 2 ^ n`, and every pair `(a, b) ∈ A × B` shares a differing active
outer coordinate `i ∈ S` with equal inner block `a.2 i = b.2 i`, then summing `kwLeafCost` over
all `(2 ^ n) ^ #S` assignments `W` on `S` satisfies
`2 ^ n * ∑ W, kwLeafCost (A^{W, z}) (B^{W, z}) ≤ 2 * m * (2 ^ n) ^ #S`. -/
private theorem sum_kwLeafCost_le_of_forall_exists_eq_on {m n : ℕ} (hm : 1 ≤ m)
    (h2m : 2 * m ≤ 2 ^ n) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∀ (A B : Set (BitString m × (Fin m → BitString n))),
        (∀ a ∈ A, ∀ b ∈ B, ∃ i ∈ S, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
        ∀ (z : Fin m → BitString n),
          2 ^ n * ∑ W : {i : Fin m // i ∈ S} → BitString n,
            kwLeafCost {u : BitString m | (u, krwSplice S z W) ∈ A}
              {v : BitString m | (v, krwSplice S z W) ∈ B} ≤
            2 * m * (2 ^ n) ^ k :=
  sum_krwCost_le_of_forall_exists_eq_on h2m kwLeafCost
    (Protocol.relLeafCost_empty_left _)
    (Protocol.relLeafCost_empty_right _)
    (fun i _ _ h => Protocol.relLeafCost_le_one_of_output i fun u hu v hv =>
      differsAt_iff.mpr (h u hu v hv))
    (fun _ _ _ hdisj => Protocol.relLeafCost_union_right (exists_differsAt_protocol hm hdisj))
    (fun S _ _ hdisj => Protocol.relLeafCost_biUnion_left S _ _
      (exists_differsAt_protocol hm hdisj))

private theorem one_le_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Function.Surjective f) : 1 ≤ m := by
  by_contra hm0
  have hm : m = 0 := by omega
  subst hm
  obtain ⟨x, hx⟩ := hf true
  obtain ⟨y, hy⟩ := hf false
  exact Bool.noConfusion (hx.symm.trans ((Subsingleton.elim x y) ▸ hy))

/-- **Unconditional GMWW17 / Koroth–Meir Protocol Leaf-Count Composition Theorem**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for every `m, n : ℕ`,
every `f : BooleanFunction m`, and every deterministic protocol `p` solving
`KWUniversalCompose f n` (`KW_f ⋄_{KRW} U_n`), `2 ^ n * formulaSize f ≤ 4 * m * p.leafCount`. -/
theorem two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose {m n : ℕ}
    {f : BooleanFunction m}
    {p : Protocol (BitString m × (Fin m → BitString n)) (BitString m × (Fin m → BitString n))
      (Fin m × Fin n)}
    (hp : p.Solves (KWUniversalCompose f n) Set.univ Set.univ) :
    2 ^ n * formulaSize f ≤ 4 * m * p.leafCount := by
  classical
  by_cases hf : Function.Surjective f
  · have hm : 1 ≤ m := one_le_of_surjective hf
    have : NeZero m := ⟨by omega⟩
    by_cases h2m : 2 * m ≤ 2 ^ n
    · let A₀ : Set (BitString m) := {x | f x = true}
      let B₀ : Set (BitString m) := {y | f y = false}
      have hdisj : Disjoint A₀ B₀ := Set.disjoint_left.mpr fun x hx hy =>
        Bool.noConfusion (hx.symm.trans hy)
      have hfs_eq : formulaSize f = kwLeafCost A₀ B₀ := by
        obtain ⟨x₀, hx₀⟩ := hf true
        obtain ⟨y₀, hy₀⟩ := hf false
        rw [kwLeafCost, Protocol.relLeafCost_of_nonempty ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩,
          ← formulaSize_eq_minLeafCount hf, ENat.toNat_natCast]
      rw [hfs_eq, show 4 * m = 2 * (2 * m) by ring]
      refine two_pow_mul_relLeafCost_le_of_leaf_bit_bound p A₀ B₀
        (exists_differsAt_protocol hm hdisj) (2 * m) fun r c => ?_
      let out := p.leafOutput r
      let Ar : Set (BitString m × (Fin m → BitString n)) :=
        {a | a.1 ∈ A₀ ∧ a ∈ p.leafAlice r ∧ a.2 out.1 out.2 = c}
      let Br : Set (BitString m × (Fin m → BitString n)) :=
        {b | b.1 ∈ B₀ ∧ b ∈ p.leafBob r ∧ b.2 out.1 out.2 = c}
      have hAB : ∀ a ∈ Ar, ∀ b ∈ Br,
          ∃ i ∈ (Finset.univ : Finset (Fin m)), a.1 i ≠ b.1 i ∧ a.2 i = b.2 i := by
        intro a ha b hb
        by_contra hnone
        push Not at hnone
        have hres := hp.solves_leafOutput r a ⟨Set.mem_univ _, ha.2.1⟩ b ⟨Set.mem_univ _, hb.2.1⟩
        exact (kwUniversalCompose_iff.mp hres)
          ⟨ha.1, hb.1, fun i hi => hnone i (Finset.mem_univ i) hi⟩ (ha.2.2.trans hb.2.2.symm)
      let eUniv : ({i : Fin m // i ∈ (Finset.univ : Finset (Fin m))} → BitString n) ≃
          (Fin m → BitString n) :=
        { toFun := fun W j => W ⟨j, Finset.mem_univ j⟩, invFun := fun W j => W j.val,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hbound := sum_kwLeafCost_le_of_forall_exists_eq_on hm h2m m Finset.univ
        (by rw [Finset.card_univ, Fintype.card_fin]) Ar Br hAB (fun _ _ => false)
      rw [← Equiv.sum_comp eUniv]
      refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => ?_)) hbound
      have hfeq : krwSplice Finset.univ (fun _ _ => false) W = eUniv W :=
        funext fun j => by
          simp only [krwSplice, Finset.mem_univ, ↓reduceDIte, eUniv, Equiv.coe_fn_mk]
      rw [hfeq]
      exact le_rfl
    · obtain ⟨q, hq, _, hcnt⟩ := exists_kwProtocol_of_kwUniversalCompose hp
      have hfs_le : formulaSize f ≤ p.leafCount := Nat.cast_le.mp <| by
        rw [formulaSize_eq_minLeafCount hf, ← hcnt]
        exact Protocol.minLeafCount_le_leafCount hq
      exact Nat.mul_le_mul (by omega : 2 ^ n ≤ 4 * m) hfs_le
  · simp only [formulaSize_eq_zero_of_not_surjective hf, Nat.mul_zero, Nat.zero_le]

/-- **Unconditional GMWW17 / Koroth–Meir `minLeafCount` Lower Bound**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for every `m, n : ℕ`
and `f : BooleanFunction m`,
`2 ^ n * formulaSize f ≤ 4 * m * minLeafCount (KWUniversalCompose f n) Set.univ Set.univ`. -/
theorem two_pow_mul_formulaSize_le_mul_minLeafCount_kwUniversalCompose {m n : ℕ}
    (f : BooleanFunction m) :
    ((2 ^ n * formulaSize f : ℕ) : ℕ∞) ≤
      (4 * m : ℕ) * Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ := by
  by_cases hf : Function.Surjective f
  · have hm : 1 ≤ m := one_le_of_surjective hf
    by_cases htop : Protocol.minLeafCount (KWUniversalCompose f n) Set.univ Set.univ = ⊤
    · have hne : ((4 * m : ℕ) : ℕ∞) ≠ 0 := by exact_mod_cast (show 4 * m ≠ 0 by omega)
      rw [htop, ENat.mul_top hne]
      exact le_top
    · obtain ⟨p, hp, hcnt⟩ := Protocol.exists_solves_leafCount_eq_minLeafCount htop
      rw [← hcnt]
      exact_mod_cast two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hp
  · simp only [formulaSize_eq_zero_of_not_surjective hf, Nat.mul_zero, Nat.cast_zero, zero_le]

/-- **Unconditional GMWW17 / Koroth–Meir Communication Depth Composition Theorem (all `m, n`)**
[GavinskyMeirWeinsteinWigderson2017, KorothMeir2018]: for **every** `m, n : ℕ` and **every**
surjective (non-constant) Boolean function `f : BooleanFunction m`,
`Nat.clog 2 (formulaSize f) + n ≤ CC(KW_f ⋄_{KRW} U_n) + Nat.clog 2 (4 * m) + 1`. -/
theorem clog_formulaSize_add_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) :
    ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞) := by
  have hm : 1 ≤ m := one_le_of_surjective hf
  rw [Protocol.ecomplexity, ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  dsimp only
  norm_cast
  have hleaf := two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hp
  have hpow_le : 2 ^ n * formulaSize f ≤ 2 ^ (Nat.clog 2 (4 * m) + p.depth) := by
    have := p.leafCount_le_two_pow_depth
    nat_log
  have hfs_pos : 1 ≤ formulaSize f := by
    have : NeZero m := ⟨by omega⟩
    have h1 : ((1 : ℕ) : ℕ∞) ≤ (formulaSize f : ℕ∞) := by
      rw [formulaSize_eq_minLeafCount hf, Protocol.le_minLeafCount_iff]
      intro q _
      exact Nat.cast_le.mpr q.leafCount_pos
    exact Nat.cast_le.mp h1
  have hclog : Nat.clog 2 (formulaSize f) + n ≤ Nat.clog 2 (4 * m) + p.depth := by
    rw [← Nat.clog_mul_base_pow one_lt_two (Nat.one_le_iff_ne_zero.mp hfs_pos) n]
    exact Nat.clog_le_of_le_pow (by rwa [mul_comm])
  omega

/-- **Unconditional general-`f` formula-depth composition (`D(f)/4 + n - O(log m)`):** combining
`clog_formulaSize_add_le_ecomplexity_kwUniversalCompose` with Spira's balancing theorem
(`formulaDepth f ≤ 4 * Nat.clog 2 (formulaSize f)`) [Spira1971] gives full linear `+ n` alongside
`D(f) / 4` for **every** surjective Boolean function `f : BooleanFunction m` and **every**
`n ≥ 1` (upgrading `KRWUniversal.lean`'s elementary `max (formulaDepth f) n` envelope). -/
theorem formulaDepth_div_four_add_le_ecomplexity_kwUniversalCompose {m n : ℕ}
    (hn : 1 ≤ n) {f : BooleanFunction m} (hf : Function.Surjective f) :
    (formulaDepth f : ℝ) / 4 + (n : ℝ) ≤
      ((Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat : ℝ) +
        ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℝ) := by
  have hm : 1 ≤ m := one_le_of_surjective hf
  have hne : Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ecomplexity_kwUniversalCompose_le hm hn f)
  have hgmww := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (n := n) hf
  rw [← ENat.natCast_toNat hne, ← Nat.cast_add] at hgmww
  have hnat : Nat.clog 2 (formulaSize f) + n ≤
      (Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ).toNat +
        (Nat.clog 2 (4 * m) + 1) := Nat.cast_le.mp hgmww
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  have hspira : formulaDepth f ≤ 4 * Nat.clog 2 (formulaSize f) := by
    rw [← hL]
    exact formulaDepth_le_four_mul_clog hF
  cast_linarith [hnat, hspira]

private theorem three_mul_le_two_pow_pred {m : ℕ} (hm : 6 ≤ m) : 3 * m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    omega

private theorem surjective_of_two_pow_lt_three_mul_formulaSize {m : ℕ} (hm6 : 6 ≤ m)
    {f : BooleanFunction m} (hf : 2 ^ m < 3 * m * formulaSize f) : Function.Surjective f := by
  have h3m_le : 3 * m ≤ 2 ^ (m - 1) := three_mul_le_two_pow_pred hm6
  have hfs_ge2 : 2 ≤ formulaSize f := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    nlinarith
  have hfd_pos : 0 < formulaDepth f := by
    obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_le_two_pow_formulaDepth f
    have h2le : 2 ≤ 2 ^ formulaDepth f := hfs_ge2.trans ((formulaSize_le hF).trans hL)
    by_contra h0
    have hfd0 : formulaDepth f = 0 := by omega
    rw [hfd0, pow_zero] at h2le
    omega
  exact surjective_of_pos_formulaDepth hfd_pos

/-- **Shannon-hard slope-`1` `KW_f ⋄_{KRW} U_n` lower bound (`D(f) + n - O(log m)`):**
for all sufficiently large `m`, there exists a Shannon-hard surjective `f : BooleanFunction m`
satisfying `formulaDepth f + n ≤ CC(KW_f ⋄_{KRW} U_n) + O(log m)` for **every** `n : ℕ`. -/
theorem exists_hard_function_formulaDepth_add_le_ecomplexity_kwUniversalCompose :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ f : BooleanFunction m,
      Function.Surjective f ∧
      2 ^ m < 3 * m * formulaSize f ∧
      m ≤ formulaDepth f + Nat.clog 2 (3 * m) ∧
      ∀ n : ℕ,
        ((formulaDepth f + n : ℕ) : ℕ∞) ≤
          Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
            ((Nat.clog 2 (3 * m) + Nat.clog 2 m + Nat.clog 2 (4 * m) + 2 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨max B 6, fun m hm => ?_⟩
  have hmB : B ≤ m := (le_max_left B 6).trans hm
  have hm6 : 6 ≤ m := (le_max_right B 6).trans hm
  obtain ⟨f, hf⟩ := hB m hmB
  have hclog_fs : m ≤ Nat.clog 2 (formulaSize f) + Nat.clog 2 (3 * m) := by
    have h3 : 3 * m * formulaSize f ≤ 2 ^ (Nat.clog 2 (3 * m) + Nat.clog 2 (formulaSize f)) := by
      nat_log
    have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp (hf.trans_le h3)
    omega
  have hclog_le_fd : Nat.clog 2 (formulaSize f) ≤ formulaDepth f := by
    obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_le_two_pow_formulaDepth f
    exact Nat.clog_le_of_le_pow ((formulaSize_le hF).trans hL)
  have hfd_ge : m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by omega
  have hsurj : Function.Surjective f := surjective_of_two_pow_lt_three_mul_formulaSize hm6 hf
  have hfd_ub : formulaDepth f ≤ m + Nat.clog 2 m := by
    have h1 : formulaDepth f ≤ m - 1 + Nat.clog 2 m := Nat.cast_le.mp
      ((formulaDepth_le_ecomplexity_universalRel f).trans (ecomplexity_universalRel_le (by omega)))
    omega
  refine ⟨f, hsurj, hf, hfd_ge, fun n => ?_⟩
  have hgmww := clog_formulaSize_add_le_ecomplexity_kwUniversalCompose (n := n) hsurj
  have hgap : formulaDepth f + n ≤
      (Nat.clog 2 (formulaSize f) + n) + (Nat.clog 2 (3 * m) + Nat.clog 2 m) := by omega
  calc ((formulaDepth f + n : ℕ) : ℕ∞)
      ≤ (((Nat.clog 2 (formulaSize f) + n) + (Nat.clog 2 (3 * m) + Nat.clog 2 m) : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr hgap
    _ = ((Nat.clog 2 (formulaSize f) + n : ℕ) : ℕ∞) +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m : ℕ) : ℕ∞) := Nat.cast_add _ _
    _ ≤ (Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
          ((Nat.clog 2 (4 * m) + 1 : ℕ) : ℕ∞)) +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m : ℕ) : ℕ∞) := add_le_add hgmww le_rfl
    _ ≤ Protocol.ecomplexity (KWUniversalCompose f n) Set.univ Set.univ +
          ((Nat.clog 2 (3 * m) + Nat.clog 2 m + Nat.clog 2 (4 * m) + 2 : ℕ) : ℕ∞) := by
          rw [add_assoc]
          refine add_le_add le_rfl ?_
          norm_cast
          omega

/-- **Unconditional EIRS01 / Håstad–Wigderson Universal-Relation Composition Lower Bound**
[EdmondsImpagliazzoRudichSgall2001, HastadWigderson1993, GavinskyMeirWeinsteinWigderson2017]:
for all sufficiently large `m` and all `n : ℕ`,
`m + n ≤ CC(U_m ⋄_{KRW} U_n) + Nat.clog 2 (12 * m ^ 2) + 1`. -/
theorem exists_add_le_ecomplexity_krwUniversalCompose :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ n : ℕ,
      ((m + n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ +
          ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  refine ⟨B, fun m hm n => ?_⟩
  obtain ⟨f, hf⟩ := hB m hm
  rw [Protocol.ecomplexity, ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  dsimp only
  norm_cast
  have hpkw : p.Solves (KWUniversalCompose f n) Set.univ Set.univ := fun a _ b _ =>
    kwUniversalCompose_iff.mpr fun ⟨ha, hb, hcons⟩ =>
      krwUniversalCompose_iff.mp (hp a (Set.mem_univ _) b (Set.mem_univ _))
        ⟨fun heq => Bool.noConfusion (ha.symm.trans (heq ▸ hb)), hcons⟩
  have hleaf := two_pow_mul_formulaSize_le_mul_leafCount_kwUniversalCompose hpkw
  have hlt : 2 ^ (m + n) < 2 ^ (Nat.clog 2 (12 * m ^ 2) + p.depth) := by
    rw [pow_add, pow_add]
    calc 2 ^ m * 2 ^ n
        < (3 * m * formulaSize f) * 2 ^ n := Nat.mul_lt_mul_of_pos_right hf Nat.one_le_two_pow
      _ = 3 * m * (2 ^ n * formulaSize f) := by ring
      _ ≤ 3 * m * (4 * m * p.leafCount) := Nat.mul_le_mul_left _ hleaf
      _ = 12 * m ^ 2 * p.leafCount := by ring
      _ ≤ 2 ^ Nat.clog 2 (12 * m ^ 2) * 2 ^ p.depth :=
          Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) p.leafCount_le_two_pow_depth
  have hexp := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  omega

/-- **Unconditional two-level `KRWIterUniversalRel [m, n]` lower bound:** transfers
`exists_add_le_ecomplexity_krwUniversalCompose` verbatim through
`ecomplexity_krwIterUniversalRel_pair_eq`. -/
theorem exists_add_le_ecomplexity_krwIterUniversalRel_pair :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ n : ℕ,
      ((m + n : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (KRWIterUniversalRel [m, n]) Set.univ Set.univ +
          ((Nat.clog 2 (12 * m ^ 2) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨M₀, hM₀⟩ := exists_add_le_ecomplexity_krwUniversalCompose
  refine ⟨M₀, fun m hm n => ?_⟩
  rw [ecomplexity_krwIterUniversalRel_pair_eq]
  exact hM₀ m hm n

end GMWWComposition

end Cslib.Communication
