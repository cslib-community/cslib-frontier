/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Foundations.Combinatorics.Expander.AffinePlane
public import CslibFrontier.Foundations.Data.Code.HammingBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced-rectangle alphabet barrier and affine-plane / BCH read-`k` lower bounds

This module complements `CslibFrontier.Computability.BranchingProgram.ReadK` and
`CslibFrontier.Computability.BranchingProgram.TimeSpace` with four results on balanced rectangles,
syntactic read-`k` branching programs, and oblivious multi-read time–space tradeoffs:

1. **Universal single-`BalancedRectangle` alphabet barrier
   (`exists_balancedRectangle_subset_card_le`):** Every finite set `W : Finset (Fin m → α)`
   (`2 * s' ≤ m`) unconditionally contains an `s'`-balanced rectangle of size at least
   `#W / |α| ^ (2 * s')` (obtained by taking the heaviest restriction fiber on `2 * s'` fixed
   coordinates). Consequently, any single-`BalancedRectangle` time–space argument paying the
   foot-sampling factor `(m / s') ^ (2 * s')` is strictly vacuous unless `|α| > m / s'`—in
   particular vacuous for `α = Bool` at every `k ≥ 1`. Non-oblivious Boolean lower bounds beyond
   the single-rectangle barrier remain open.
2. **`k`-independent affine-plane expander quadratic form (`affinePlaneQuadForm`,
   `affinePlaneQuadForm_readK_nbp_log_lower_bound`,
   `affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound`):** Taking the degree-`2` Boolean
   form over `𝔽₂` defined by the edges of the Reingold–Vadhan–Wigderson affine-plane expander
   `RotationMap.affinePlane (ZMod p)` [ReingoldVadhanWigderson2002] on `Fin (p ^ 2)` yields a
   single `k`-independent explicit computable Boolean function (with no formalized complexity-class
   membership certificate here) satisfying:
   * `Nat.log 2 (p / (S + 1)) ≤ 4 * k + 9` for every syntactic read-`k` `NBP` of wire count
     `P.wireCount + 1 ≤ 2 ^ S` (superlinear at `k = 1` for `p ≥ 2 ^ 20`, `m = p ^ 2 ≥ 2 ^ 40`,
     forcing `p ^ 2 < P.wireCount`),
   * `p ^ 2 * Nat.log 2 (p / (S + 1)) ≤ 16 * T + 23 * p ^ 2` for every oblivious deterministic
     branching program of time `T` and size `P.size ≤ 2 ^ S` (superlinear `p ^ 2 < T` at
     `p ≥ 2 ^ 47`, `m = p ^ 2 ≥ 2 ^ 94` for `S = 2 * log₂ p`, and at `p ≥ 2 ^ 48`,
     `m = p ^ 2 ≥ 2 ^ 96` for `S ≤ 200`).
3. **Singly exponential expander walk powering (`logExpanderWalkPower`,
   `spectralExpansion_arithmeticExpander_pow_logExpanderWalkPower_le`,
   `expanderWalkQuadForm_logPower_readK_nbp_lower_bound`,
   `expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound`):** Grouping the spectral gap
   `9 / (400 * 257 ^ 16)` of `RotationMap.arithmeticExpander m` into blocks of length
   `45 * 257 ^ 16` halves the spectral expansion per block, reducing the walk power from
   `O(4 ^ k)` to `O(k)` and the degree constant `D_k` from doubly exponential to singly
   exponential in `k`.
4. **Binary primitive narrow-sense BCH codes (`bchCode`, `pow_le_card_bchCode_mul`,
   `two_mul_lt_minDist_bchCode`,
   `BalancedRectangle.card_mul_sq_sum_choose_le_of_two_mul_lt_minDist`,
   `bchCode_readK_nbp_lower_bound`, `bchCode_readK_nbp_exp_lower_bound`):** Following
   [Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993] and
   [MacWilliams and Sloane][MacWilliamsSloane1977], combining the Hamming bound
   (`Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist`) [Hamming1950] on each rectangle
   slice with the BCH dimension and designed-distance bounds yields an unconditional read-`k` NBP
   lower bound beating input length `m = 2 ^ d - 1` at `d = 29, a = 7, k = 1`
   (`2 ^ 32 ≤ P.wireCount + 1`) and remaining exponential up to `k < (1 / 4) * log₂ m`
   (`4 * k + 2 * a + 11 ≤ d`).

## Main definitions

* `Cslib.BranchingPrograms.affinePlaneQuadForm`: explicit computable degree-`2` Boolean quadratic
  form of `RotationMap.affinePlane (ZMod p)` on `Fin (p ^ 2)`.
* `Cslib.BranchingPrograms.logExpanderWalkPower`: linear-in-`r` walk power `r * (45 * 257 ^ 16)`
  halving the spectral expansion of `RotationMap.arithmeticExpander` at each step.
* `Cslib.BranchingPrograms.bchCode`: binary primitive narrow-sense BCH code of length `2 ^ d - 1`
  and designed distance `2 * t + 1` over `GaloisField 2 d`.

## Main results

* `Cslib.BranchingPrograms.exists_balancedRectangle_subset_card_le`: universal single-rectangle
  alphabet barrier.
* `Cslib.BranchingPrograms.affinePlaneQuadForm_readK_nbp_log_lower_bound`: `k`-independent
  read-`k` NBP lower bound on `affinePlaneQuadForm p`.
* `Cslib.BranchingPrograms.affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound`:
  `k`-independent oblivious branching-program time–space tradeoff on `affinePlaneQuadForm p`.
* `Cslib.BranchingPrograms.spectralExpansion_arithmeticExpander_pow_logExpanderWalkPower_le`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_logPower_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound`:
  singly exponential walk-powering decay and branching-program lower bounds.
* `Cslib.BranchingPrograms.pow_le_card_bchCode_mul`,
  `Cslib.BranchingPrograms.two_mul_lt_minDist_bchCode`,
  `Cslib.BranchingPrograms.BalancedRectangle.card_mul_sq_sum_choose_le_of_two_mul_lt_minDist`,
  `Cslib.BranchingPrograms.bchCode_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.bchCode_readK_nbp_exp_lower_bound`: binary BCH code parameters and
  syntactic read-`k` NBP lower bounds.

## References

* [L. Babai, N. Nisan, M. Szegedy, *Multiparty Protocols, Pseudorandom Generators for Logspace,
  and Time-Space Trade-offs*][BabaiNisanSzegedy1992]
* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [R. W. Hamming, *Error detecting and error correcting codes*][Hamming1950]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString Cslib.RotationMap
open scoped BigOperators

/-! ### Section 1: Universal single-`BalancedRectangle` alphabet barrier -/

/-- **Universal single-`BalancedRectangle` alphabet barrier**: every finite set
`W : Finset (Fin m → α)` (`2 * s' ≤ m`) contains an `s'`-balanced rectangle `R` with
`R.left.card = s'`, `R.right.card = s'`, `R.toSet ⊆ W`, and
`W.card ≤ Fintype.card α ^ (2 * s') * R.toSet.ncard`.

Consequently, any single-`BalancedRectangle` lower bound paying the foot-sampling factor
`(m / s') ^ (2 * s')` (as in `BranchingProgram.exists_balancedRectangle_of_runsInTime`) is
strictly vacuous unless `Fintype.card α > m / s'`, and in particular vacuous for `α = Bool` at
all `k ≥ 1`. Non-oblivious Boolean bounds beyond this single-rectangle barrier remain open. -/
theorem exists_balancedRectangle_subset_card_le {α : Type*} [Fintype α] {m s' : ℕ}
    (hs : 2 * s' ≤ m) (W : Finset (Fin m → α)) :
    ∃ R : BalancedRectangle m α s', R.left.card = s' ∧ R.right.card = s' ∧
      R.toSet ⊆ (W : Set (Fin m → α)) ∧
      W.card ≤ Fintype.card α ^ (2 * s') * R.toSet.ncard := by
  classical
  let A : Finset (Fin m) := univ.filter fun i : Fin m => i.val < s'
  let B : Finset (Fin m) := univ.filter fun i : Fin m => s' ≤ i.val ∧ i.val < 2 * s'
  have hA : A.card = s' := by
    have hbij : A.card = (univ : Finset (Fin s')).card :=
      card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => by
          have hv := congrArg Fin.val h
          exact Fin.ext hv)
        (fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
    simpa only [card_univ, Fintype.card_fin] using hbij
  have hB : B.card = s' := by
    have hbij : B.card = (univ : Finset (Fin s')).card :=
      card_bij (fun i hi => ⟨i.val - s', by have := (mem_filter.mp hi).2; omega⟩)
        (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have ha' := (mem_filter.mp ha).2
          have hb' := (mem_filter.mp hb).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨s' + j.val, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    simpa only [card_univ, Fintype.card_fin] using hbij
  have hAB : Disjoint A B := disjoint_left.mpr fun i hiA hiB => by
    have := (mem_filter.mp hiA).2
    have := (mem_filter.mp hiB).2
    omega
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · refine ⟨⟨A, B, hAB, hA.ge, hB.ge, fun _ => False, fun _ => False,
        fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩, hA, hB, ?_, ?_⟩
    · intro _ hx
      exact False.elim hx.1
    · simp
  · let U : Finset (Fin m) := A ∪ B
    have hU : U.card = 2 * s' := by
      rw [card_union_of_disjoint hAB, hA, hB, two_mul]
    let res : (Fin m → α) → (U → α) := fun x u => x u.val
    have hne : (univ : Finset (U → α)).Nonempty := ⟨res x₀, mem_univ _⟩
    obtain ⟨v, _, hv_max⟩ := exists_max_image (univ : Finset (U → α))
      (fun v => (W.filter fun x => res x = v).card) hne
    have hW_le : W.card ≤ Fintype.card α ^ (2 * s') * (W.filter fun x => res x = v).card := by
      have hsum : W.card = ∑ u : U → α, (W.filter fun x => res x = u).card := by
        have h := sum_fiberwise_of_maps_to (s := W) (t := univ) (g := res)
          (f := fun _ => (1 : ℕ)) (fun _ _ => mem_univ _)
        simpa only [sum_const, smul_eq_mul, mul_one] using h.symm
      calc W.card = ∑ u : U → α, (W.filter fun x => res x = u).card := hsum
        _ ≤ ∑ _u : U → α, (W.filter fun x => res x = v).card :=
            sum_le_sum fun u _ => hv_max u (mem_univ u)
        _ = Fintype.card (U → α) * (W.filter fun x => res x = v).card := by
            simp only [sum_const, card_univ, smul_eq_mul]
        _ = Fintype.card α ^ (2 * s') * (W.filter fun x => res x = v).card := by
            rw [Fintype.card_fun, Fintype.card_coe, hU]
    let patch : (Fin m → α) → (Fin m → α) := fun x i =>
      if h : i ∈ B then v ⟨i, mem_union_right A h⟩ else x i
    let R : BalancedRectangle m α s' :=
      { left := A
        right := B
        disjoint := hAB
        card_left := hA.ge
        card_right := hB.ge
        predLeft := fun x =>
          (∀ i : A, x i.val = v ⟨i.val, mem_union_left B i.property⟩) ∧ patch x ∈ W
        predRight := fun x =>
          ∀ j : B, x j.val = v ⟨j.val, mem_union_right A j.property⟩
        indepLeft := fun x y hxy => by
          have hpatch : patch x = patch y := funext fun i => by
            dsimp only [patch]
            by_cases hi : i ∈ B
            · rw [dite_eq_left hi, dite_eq_left hi]
            · rw [dite_eq_right hi, dite_eq_right hi, hxy i hi]
          have hAeq : ∀ i : A, x i.val = y i.val :=
            fun i => hxy i.val (disjoint_left.mp hAB i.property)
          simp only [hpatch, hAeq]
        indepRight := fun x y hxy => by
          have hBeq : ∀ j : B, x j.val = y j.val :=
            fun j => hxy j.val (disjoint_right.mp hAB j.property)
          simp only [hBeq] }
    have hR_eq : R.toSet = ((W.filter fun x => res x = v) : Set (Fin m → α)) := by
      ext x
      simp only [BalancedRectangle.toSet, R, Set.mem_ofPred_eq, mem_coe, mem_filter]
      constructor
      · rintro ⟨⟨hxA, hpxW⟩, hxB⟩
        have hpx : patch x = x := funext fun i => by
          dsimp only [patch]
          by_cases hi : i ∈ B
          · rw [dite_eq_left hi]
            exact (hxB ⟨i, hi⟩).symm
          · rw [dite_eq_right hi]
        refine ⟨hpx ▸ hpxW, funext fun u => ?_⟩
        rcases mem_union.mp u.property with huA | huB
        · exact hxA ⟨u.val, huA⟩
        · exact hxB ⟨u.val, huB⟩
      · rintro ⟨hxW, hres⟩
        have hxA : ∀ i : A, x i.val = v ⟨i.val, mem_union_left B i.property⟩ :=
          fun i => congrFun hres ⟨i.val, mem_union_left B i.property⟩
        have hxB : ∀ j : B, x j.val = v ⟨j.val, mem_union_right A j.property⟩ :=
          fun j => congrFun hres ⟨j.val, mem_union_right A j.property⟩
        have hpx : patch x = x := funext fun i => by
          dsimp only [patch]
          by_cases hi : i ∈ B
          · rw [dite_eq_left hi]
            exact (hxB ⟨i, hi⟩).symm
          · rw [dite_eq_right hi]
        exact ⟨⟨hxA, hpx.symm ▸ hxW⟩, hxB⟩
    refine ⟨R, hA, hB, ?_, ?_⟩
    · rw [hR_eq]
      exact coe_subset.mpr (filter_subset _ W)
    · rw [hR_eq, Set.ncard_coe_finset]
      exact hW_le

/-! ### Section 2: `k`-independent affine-plane expander quadratic form -/

/-- Explicit computable degree-`2` Boolean quadratic form over `𝔽₂` of the
Reingold–Vadhan–Wigderson affine-plane expander `RotationMap.affinePlane (ZMod p)`
[ReingoldVadhanWigderson2002] on `Fin (p ^ 2)` (`i ↦ ((i / p : ZMod p), (i % p : ZMod p))`),
summing `x u && x v` modulo `2` over unordered distinct adjacent pairs `u < v`. -/
@[expose]
def affinePlaneQuadForm (p : ℕ) (x : Fin (p ^ 2) → Bool) : Bool :=
  let row (i : Fin (p ^ 2)) : ZMod p := (i.val / p : ℕ)
  let col (i : Fin (p ^ 2)) : ZMod p := (i.val % p : ℕ)
  (#(univ.filter fun uv : Fin (p ^ 2) × Fin (p ^ 2) =>
    uv.1 < uv.2 ∧ x uv.1 = true ∧ x uv.2 = true ∧
    col uv.2 = row uv.1 * row uv.2 - col uv.1)).testBit 0

/-- Direct unfolding specification for `affinePlaneQuadForm`. -/
@[simp]
theorem affinePlaneQuadForm_apply (p : ℕ) (x : Fin (p ^ 2) → Bool) :
    affinePlaneQuadForm p x =
      (#(univ.filter fun uv : Fin (p ^ 2) × Fin (p ^ 2) =>
        uv.1 < uv.2 ∧ x uv.1 = true ∧ x uv.2 = true ∧
        ((uv.2.val % p : ℕ) : ZMod p) =
          ((uv.1.val / p : ℕ) : ZMod p) * ((uv.2.val / p : ℕ) : ZMod p) -
            ((uv.1.val % p : ℕ) : ZMod p))).testBit 0 :=
  rfl

/-- Explicit bijection between `ZMod p × ZMod p` and `Fin (p ^ 2)` for prime `p`. -/
private def affinePlaneEquiv (p : ℕ) [Fact p.Prime] : ZMod p × ZMod p ≃ Fin (p ^ 2) where
  toFun ab := ⟨ab.1.val * p + ab.2.val, by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have ha : ab.1.val < p := ZMod.val_lt ab.1
    have hb : ab.2.val < p := ZMod.val_lt ab.2
    have hsq : p ^ 2 = p * p := sq p
    nlinarith⟩
  invFun i := (((i.val / p : ℕ) : ZMod p), ((i.val % p : ℕ) : ZMod p))
  left_inv ab := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hb : ab.2.val < p := ZMod.val_lt ab.2
    refine Prod.ext ?_ ?_
    · change (((ab.1.val * p + ab.2.val) / p : ℕ) : ZMod p) = ab.1
      rw [mul_comm ab.1.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt hb, add_zero,
        ZMod.natCast_zmod_val]
    · change (((ab.1.val * p + ab.2.val) % p : ℕ) : ZMod p) = ab.2
      rw [mul_comm ab.1.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, ZMod.natCast_zmod_val]
  right_inv i := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hdiv : i.val / p < p := by
      have hi : i.val < p * p := by simpa only [sq] using i.isLt
      exact Nat.div_lt_of_lt_mul hi
    have hmod : i.val % p < p := Nat.mod_lt i.val hp
    ext
    simp only [ZMod.val_natCast_of_lt hdiv, ZMod.val_natCast_of_lt hmod]
    have hdm := Nat.div_add_mod i.val p
    linarith

/-- Reindexed affine-plane rotation map on `Fin (p ^ 2)`. -/
def affinePlaneRotMap (p : ℕ) [Fact p.Prime] : RotationMap (Fin (p ^ 2)) (ZMod p) :=
  (RotationMap.affinePlane (ZMod p)).reindex (affinePlaneEquiv p)

/-- Adjacency characterization for `(affinePlaneRotMap p).toSimpleGraph`. -/
private theorem affinePlaneRotMap_toSimpleGraph_adj {p : ℕ} [Fact p.Prime]
    (u v : Fin (p ^ 2)) :
    (affinePlaneRotMap p).toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ((v.val % p : ℕ) : ZMod p) =
        ((u.val / p : ℕ) : ZMod p) * ((v.val / p : ℕ) : ZMod p) - ((u.val % p : ℕ) : ZMod p) := by
  simp only [RotationMap.toSimpleGraph_adj, affinePlaneRotMap, RotationMap.neighbor_reindex]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg (affinePlaneEquiv p).symm hc
    rw [Equiv.symm_apply_apply] at h
    have h1 : c = ((v.val / p : ℕ) : ZMod p) := congrArg Prod.fst h
    have h2 : ((u.val / p : ℕ) : ZMod p) * c - ((u.val % p : ℕ) : ZMod p) =
        ((v.val % p : ℕ) : ZMod p) := congrArg Prod.snd h
    rw [← h1]
    exact h2.symm
  · intro heq
    refine ⟨((v.val / p : ℕ) : ZMod p), ?_⟩
    apply (affinePlaneEquiv p).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Prod.ext rfl heq.symm

/-- `affinePlaneQuadForm p` coincides with `BitString.quadForm` of the strictly upper-triangular
adjacency matrix of `(affinePlaneRotMap p).toSimpleGraph`. -/
theorem affinePlaneQuadForm_eq_quadForm {p : ℕ} [Fact p.Prime]
    (x : Fin (p ^ 2) → Bool) :
    affinePlaneQuadForm p x =
      BitString.quadForm (upperHalfAdjMatrix (affinePlaneRotMap p).toSimpleGraph) x := by
  let H := (affinePlaneRotMap p).toSimpleGraph
  let Q := upperHalfAdjMatrix H
  let S : Finset (Fin (p ^ 2) × Fin (p ^ 2)) :=
    univ.filter fun uv =>
      uv.1 < uv.2 ∧ x uv.1 = true ∧ x uv.2 = true ∧
      ((uv.2.val % p : ℕ) : ZMod p) =
        ((uv.1.val / p : ℕ) : ZMod p) * ((uv.2.val / p : ℕ) : ZMod p) -
          ((uv.1.val % p : ℕ) : ZMod p)
  have hdot :
      (fun i => bitVal (ZMod 2) (x i)) ⬝ᵥ Q *ᵥ (fun i => bitVal (ZMod 2) (x i)) =
        (#S : ZMod 2) := by
    have hsum :
        (fun i => bitVal (ZMod 2) (x i)) ⬝ᵥ Q *ᵥ (fun i => bitVal (ZMod 2) (x i)) =
          ∑ uv : Fin (p ^ 2) × Fin (p ^ 2),
            bitVal (ZMod 2) (x uv.1) * Q uv.1 uv.2 * bitVal (ZMod 2) (x uv.2) := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [hsum, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun uv _ => ?_
    have hadj_iff : (uv.1 < uv.2 ∧ H.Adj uv.1 uv.2) ↔
        (uv.1 < uv.2 ∧ ((uv.2.val % p : ℕ) : ZMod p) =
          ((uv.1.val / p : ℕ) : ZMod p) * ((uv.2.val / p : ℕ) : ZMod p) -
            ((uv.1.val % p : ℕ) : ZMod p)) := by
      refine and_congr_right fun hlt => ?_
      rw [affinePlaneRotMap_toSimpleGraph_adj]
      exact ⟨And.right, fun h => ⟨ne_of_lt hlt, h⟩⟩
    dsimp only [Q, upperHalfAdjMatrix, Matrix.of_apply]
    by_cases h1 : uv.1 < uv.2 ∧ H.Adj uv.1 uv.2
    · have h1' := hadj_iff.mp h1
      cases hx1 : x uv.1 <;> cases hx2 : x uv.2 <;>
        simp only [h1, h1'.2, ↓reduceIte, bitVal, mul_one, mul_zero,
          and_true, and_false, Nat.cast_one, Nat.cast_zero, Bool.false_eq_true]
    · have h1' : ¬ (uv.1 < uv.2 ∧ ((uv.2.val % p : ℕ) : ZMod p) =
          ((uv.1.val / p : ℕ) : ZMod p) * ((uv.2.val / p : ℕ) : ZMod p) -
            ((uv.1.val % p : ℕ) : ZMod p)) := mt hadj_iff.mpr h1
      have hcond : ¬ (uv.1 < uv.2 ∧ x uv.1 = true ∧ x uv.2 = true ∧
          ((uv.2.val % p : ℕ) : ZMod p) =
            ((uv.1.val / p : ℕ) : ZMod p) * ((uv.2.val / p : ℕ) : ZMod p) -
              ((uv.1.val % p : ℕ) : ZMod p)) := fun h => h1' ⟨h.1, h.2.2.2⟩
      simp only [h1, hcond, ↓reduceIte, mul_zero, zero_mul, Nat.cast_zero]
  rw [affinePlaneQuadForm_apply, BitString.quadForm, hdot]
  have hbit : ∀ n : ℕ, n.testBit 0 = decide ((n : ZMod 2) = 1) := fun n => by
    rw [Nat.testBit_zero]
    have hmod : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
      rw [← ZMod.natCast_mod n 2]
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  exact hbit #S

/-- Block-rank lower bound `s / (2 * p)` for the affine-plane expander on `Fin (p ^ 2)` whenever
`2 * p ^ 3 ≤ s ^ 2`. -/
theorem blockRank_affinePlaneRotMap_ge {p s : ℕ} [Fact p.Prime]
    (A B : Finset (Fin (p ^ 2))) (hAB : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card)
    (hs : 2 * p ^ 3 ≤ s ^ 2) :
    s / (2 * p) ≤
      (((affinePlaneRotMap p).toSimpleGraph.adjMatrix (ZMod 2)).blockRank
        (↑A : Set (Fin (p ^ 2))) (↑B : Set (Fin (p ^ 2)))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpow1_adj : ∀ u v : Fin (p ^ 2),
      ((affinePlaneRotMap p).pow 1).toSimpleGraph.Adj u v ↔
        (affinePlaneRotMap p).toSimpleGraph.Adj u v := by
    intro u v
    simp only [RotationMap.toSimpleGraph_adj]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f 0, by simpa only [RotationMap.neighbor_pow_succ, RotationMap.neighbor_pow_zero]
        using hf⟩
    · rintro ⟨c, hc⟩
      exact ⟨fun _ => c, by simpa only [RotationMap.neighbor_pow_succ,
        RotationMap.neighbor_pow_zero] using hc⟩
  have hadj_mat_eq :
      ((affinePlaneRotMap p).pow 1).toSimpleGraph.adjMatrix (ZMod 2) =
        (affinePlaneRotMap p).toSimpleGraph.adjMatrix (ZMod 2) := by
    ext u v
    simp only [SimpleGraph.adjMatrix_apply, hpow1_adj]
  have hspec_le : (affinePlaneRotMap p).spectralExpansion ≤ Real.sqrt (1 / (p : ℝ)) := by
    rw [affinePlaneRotMap, RotationMap.spectralExpansion_reindex]
    simpa only [ZMod.card] using RotationMap.spectralExpansion_affinePlane_le (ZMod p)
  have hspec :
      (affinePlaneRotMap p).spectralExpansion ^ (2 * 1) * ((p ^ 2 : ℕ) : ℝ) ^ 2 ≤
        (s : ℝ) ^ 2 / 2 := by
    have hsq : (affinePlaneRotMap p).spectralExpansion ^ 2 ≤ 1 / (p : ℝ) := by
      have h1 := pow_le_pow_left₀ (affinePlaneRotMap p).spectralExpansion_nonneg hspec_le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hsR : 2 * (p : ℝ) ^ 3 ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs
    calc (affinePlaneRotMap p).spectralExpansion ^ (2 * 1) * ((p ^ 2 : ℕ) : ℝ) ^ 2
        = (affinePlaneRotMap p).spectralExpansion ^ 2 * (p : ℝ) ^ 4 := by
            push_cast; ring
      _ ≤ (1 / (p : ℝ)) * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (p : ℝ) ^ 3 := by field_simp
      _ ≤ (s : ℝ) ^ 2 / 2 := by linarith
  have hbr := blockRank_toSimpleGraph_pow_ge (affinePlaneRotMap p) A B hAB hA hB hspec
  rw [hadj_mat_eq, pow_one, ZMod.card] at hbr
  exact hbr

/-- Shared division-to-square threshold for `s = p ^ 2 / D`: if `2 * D ^ 2 < p`, then
`2 * p ^ 3 ≤ (p ^ 2 / D) ^ 2`. -/
theorem two_mul_cube_le_sq_div {p D : ℕ} (hD : 0 < D) (hpD : 2 * D ^ 2 < p) :
    2 * p ^ 3 ≤ (p ^ 2 / D) ^ 2 := by
  have h2D_le_p : 2 * D ≤ p := by nlinarith
  have hdiv := Nat.div_add_mod (p ^ 2) D
  have hmod : p ^ 2 % D < D := Nat.mod_lt _ hD
  have hDs : p ^ 2 ≤ D * (p ^ 2 / D) + D := by omega
  have hDs_sq : (p ^ 2 - D) ^ 2 ≤ (D * (p ^ 2 / D)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hD_le_p2 : D ≤ p ^ 2 := by nlinarith
  have hsub_sq : 2 * D ^ 2 * p ^ 3 ≤ (p ^ 2 - D) ^ 2 := by
    have hdiff : (p ^ 2 - D) ^ 2 + 2 * D * p ^ 2 = p ^ 4 + D ^ 2 := by
      zify [hD_le_p2]
      ring
    have hp4 : 2 * D ^ 2 * p ^ 3 + p ^ 3 ≤ p ^ 4 := by
      have hp1 : 2 * D ^ 2 + 1 ≤ p := hpD
      have hmul := Nat.mul_le_mul_right (p ^ 3) hp1
      nlinarith
    have h2Dp2 : 2 * D * p ^ 2 ≤ p ^ 3 := by nlinarith
    nlinarith
  have hD2_pos : 0 < D ^ 2 := pow_pos hD 2
  have hfinal : D ^ 2 * (2 * p ^ 3) ≤ D ^ 2 * (p ^ 2 / D) ^ 2 := by
    calc D ^ 2 * (2 * p ^ 3) = 2 * D ^ 2 * p ^ 3 := by ring
      _ ≤ (p ^ 2 - D) ^ 2 := hsub_sq
      _ ≤ (D * (p ^ 2 / D)) ^ 2 := hDs_sq
      _ = D ^ 2 * (p ^ 2 / D) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hfinal hD2_pos

/-- **`k`-independent read-`k` NBP lower bound on `affinePlaneQuadForm p`**: for every prime `p`,
every syntactic read-`k` (`1 ≤ k`) Boolean `NBP` computing `affinePlaneQuadForm p` on `p ^ 2` bits
with `P.wireCount + 1 ≤ 2 ^ S` satisfies `Nat.log 2 (p / (S + 1)) ≤ 4 * k + 9`.

Unlike `expanderWalkQuadForm_readK_nbp_lower_bound`, the target function `affinePlaneQuadForm p`
does not depend on `k`; at `k = 1` the bound is superlinear (`p ^ 2 < P.wireCount`) for every
prime `p ≥ 2 ^ 20` (`m = p ^ 2 ≥ 2 ^ 40`). -/
theorem affinePlaneQuadForm_readK_nbp_log_lower_bound {p n k S : ℕ} [Fact p.Prime]
    (P : NBP (Fin (p ^ 2)) Bool n) (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hS : P.wireCount + 1 ≤ 2 ^ S)
    (hcomp : ∀ x, P.Accepts x ↔ affinePlaneQuadForm p x = true) :
    Nat.log 2 (p / (S + 1)) ≤ 4 * k + 9 := by
  by_cases hp_le : p ≤ 2 ^ (4 * k + 9)
  · have hq : p / (S + 1) ≤ 2 ^ (4 * k + 9) := (Nat.div_le_self p (S + 1)).trans hp_le
    exact (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])
  · have hp_gt : 2 ^ (4 * k + 9) < p := Nat.lt_of_not_ge hp_le
    set D : ℕ := 16 * 4 ^ k
    have hD_pos : 0 < D := by positivity
    have h2D2 : 2 * D ^ 2 = 2 ^ (4 * k + 9) := by
      dsimp only [D]
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4]
      calc 2 * (16 * 2 ^ (2 * k)) ^ 2 = 2 * 256 * (2 ^ (2 * k)) ^ 2 := by ring
        _ = 2 ^ 9 * 2 ^ (4 * k) := by rw [← pow_mul]; norm_num; ring_nf
        _ = 2 ^ (4 * k + 9) := by rw [← pow_add]; congr 1; omega
    have hpD : 2 * D ^ 2 < p := by rw [h2D2]; exact hp_gt
    have hs_sq : 2 * p ^ 3 ≤ (p ^ 2 / D) ^ 2 := two_mul_cube_le_sq_div hD_pos hpD
    have hk2_le : k ^ 2 ≤ 4 ^ k := by
      have hk1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk1 2
        _ = 4 ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hm_le : 64 * k ^ 2 * 4 ^ k ≤ p ^ 2 := by
      have h1 : 64 * k ^ 2 * 4 ^ k ≤ 2 ^ (4 * k + 6) := by
        have h4 : 4 ^ k * 4 ^ k = 2 ^ (4 * k) := by
          rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 1; omega
        calc 64 * k ^ 2 * 4 ^ k ≤ 64 * 4 ^ k * 4 ^ k := by
              have := Nat.mul_le_mul_left 64 hk2_le
              exact Nat.mul_le_mul_right (4 ^ k) this
          _ = 2 ^ 6 * (4 ^ k * 4 ^ k) := by ring
          _ = 2 ^ 6 * 2 ^ (4 * k) := by rw [h4]
          _ = 2 ^ (4 * k + 6) := by rw [← pow_add]; congr 1; omega
      have h2 : 2 ^ (4 * k + 6) ≤ 2 ^ (4 * k + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by omega) p
      omega
    have hr_eq : p ^ 2 / D / (2 * p) = p / (2 * D) := by
      rw [Nat.div_div_eq_div_mul, sq]
      have hcomm : D * (2 * p) = p * (2 * D) := by ring
      rw [hcomm, Nat.mul_div_mul_left _ _ (Fact.out : p.Prime).pos]
    have h2D_le_p : 2 * D ≤ p := by
      have h1 : 2 * D ≤ 2 * D ^ 2 := by nlinarith
      omega
    have hr_pos : 1 ≤ p ^ 2 / D / (2 * p) := by
      rw [hr_eq]
      exact Nat.div_pos h2D_le_p (by positivity)
    have hcomp' : ∀ x, P.Accepts x ↔
        BitString.quadForm (upperHalfAdjMatrix (affinePlaneRotMap p).toSimpleGraph) x = true :=
      fun x => by rw [← affinePlaneQuadForm_eq_quadForm x]; exact hcomp x
    have hlb := quadForm_readK_nbp_lower_bound
      (upperHalfAdjMatrix (affinePlaneRotMap p).toSimpleGraph) P hk hread hm_le hr_pos
      (fun A B hAB hA hB => by
        rw [upperHalfAdjMatrix_add_transpose]
        exact blockRank_affinePlaneRotMap_ge A B hAB hA hB hs_sq) hcomp'
    rw [hr_eq] at hlb
    have h2pow : 2 ^ (p / (2 * D)) ≤ 2 ^ (4 * k ^ 2 * S + 2) := by
      calc 2 ^ (p / (2 * D)) ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) := hlb
        _ ≤ 2 ^ 2 * (2 ^ S) ^ (4 * k ^ 2) :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS _)
        _ = 2 ^ (4 * k ^ 2 * S + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hr_le : p / (2 * D) ≤ 4 * k ^ 2 * S + 2 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow
    have hp_bound : p ≤ (S + 1) * 2 ^ (4 * k + 9) := by
      have hdiv := Nat.div_add_mod p (2 * D)
      have hmod : p % (2 * D) < 2 * D := Nat.mod_lt p (by positivity)
      have hp_lt : p ≤ 2 * D * (4 * k ^ 2 * S + 3) := by
        have hmul := Nat.mul_le_mul_left (2 * D) hr_le
        have hstep : 2 * D * (4 * k ^ 2 * S + 3) = 2 * D * (4 * k ^ 2 * S + 2) + 2 * D := by ring
        omega
      have hlin : 4 * k ^ 2 * S + 3 ≤ 4 * k ^ 2 * (S + 1) := by nlinarith
      have hcoeff : 2 * D * (4 * k ^ 2) ≤ 2 ^ (4 * k + 9) := by
        dsimp only [D]
        have h4 : 4 ^ k * 4 ^ k = 2 ^ (4 * k) := by
          rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 1; omega
        calc 2 * (16 * 4 ^ k) * (4 * k ^ 2) = 128 * 4 ^ k * k ^ 2 := by ring
          _ ≤ 128 * 4 ^ k * 4 ^ k := Nat.mul_le_mul_left _ hk2_le
          _ = 2 ^ 7 * (4 ^ k * 4 ^ k) := by ring
          _ = 2 ^ (4 * k + 7) := by rw [h4, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (4 * k + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      calc p ≤ 2 * D * (4 * k ^ 2 * S + 3) := hp_lt
        _ ≤ 2 * D * (4 * k ^ 2 * (S + 1)) := Nat.mul_le_mul_left _ hlin
        _ = (S + 1) * (2 * D * (4 * k ^ 2)) := by ring
        _ ≤ (S + 1) * 2 ^ (4 * k + 9) := Nat.mul_le_mul_left _ hcoeff
    have hq : p / (S + 1) ≤ 2 ^ (4 * k + 9) := Nat.div_le_of_le_mul hp_bound
    exact (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])

/-- **`k`-independent oblivious multi-read branching-program time–space tradeoff on
`affinePlaneQuadForm p`**: for every prime `p`, every oblivious deterministic Boolean branching
program computing `affinePlaneQuadForm p` on `p ^ 2` bits in time `T` with `P.size ≤ 2 ^ S`
satisfies `p ^ 2 * Nat.log 2 (p / (S + 1)) ≤ 16 * T + 23 * p ^ 2`.

Unlike `expanderWalkQuadForm_oblivious_timeSpace_lower_bound`, the target function is independent
of `T` and `S`; the tradeoff forces superlinear time `p ^ 2 < T` at `p ≥ 2 ^ 47`
(`m = p ^ 2 ≥ 2 ^ 94`) for `S = 2 * log₂ p`, and at `p ≥ 2 ^ 48` (`m = p ^ 2 ≥ 2 ^ 96`) for
`S ≤ 200`. -/
theorem affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound {p T S : ℕ} [Fact p.Prime]
    (P : BranchingProgram (Fin (p ^ 2)) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = affinePlaneQuadForm p x) :
    p ^ 2 * Nat.log 2 (p / (S + 1)) ≤ 16 * T + 23 * p ^ 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hm_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  set k : ℕ := T / p ^ 2 + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hT : T ≤ k * p ^ 2 := by
    have hdiv := Nat.div_add_mod T (p ^ 2)
    have hmod : T % p ^ 2 < p ^ 2 := Nat.mod_lt T hm_pos
    have hmul : k * p ^ 2 = p ^ 2 * (T / p ^ 2) + p ^ 2 := by dsimp only [k]; ring
    omega
  have hlog : Nat.log 2 (p / (S + 1)) ≤ 16 * k + 7 := by
    by_cases hp_le : p ≤ 2 ^ (16 * k + 7)
    · have hq : p / (S + 1) ≤ 2 ^ (16 * k + 7) := (Nat.div_le_self p (S + 1)).trans hp_le
      exact (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])
    · have hp_gt : 2 ^ (16 * k + 7) < p := Nat.lt_of_not_ge hp_le
      set D : ℕ := 8 * 256 ^ k
      have hD_pos : 0 < D := Nat.mul_pos (by omega) (pow_pos (by omega) k)
      have h256 : 256 ^ k = 2 ^ (8 * k) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
      have h2D2 : 2 * D ^ 2 = 2 ^ (16 * k + 7) := by
        dsimp only [D]
        rw [h256]
        calc 2 * (8 * 2 ^ (8 * k)) ^ 2 = 2 ^ 7 * (2 ^ (8 * k)) ^ 2 := by ring
          _ = 2 ^ 7 * 2 ^ (16 * k) := by rw [← pow_mul]; congr 2; omega
          _ = 2 ^ (16 * k + 7) := by rw [← pow_add]; congr 1; omega
      have hpD : 2 * D ^ 2 < p := by rw [h2D2]; exact hp_gt
      have hs_sq : 2 * p ^ 3 ≤ (p ^ 2 / D) ^ 2 := two_mul_cube_le_sq_div hD_pos hpD
      have hk2_le : k ^ 2 ≤ 2 ^ (2 * k) := by
        have hk1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk1 2
          _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have hm_le : 32 * k ≤ p ^ 2 := by
        have h1 : 32 * k ≤ 2 ^ (16 * k + 7) := by
          have hk1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          have h2 : 32 * 2 ^ k ≤ 2 ^ (16 * k + 7) := by
            calc 32 * 2 ^ k = 2 ^ (k + 5) := by
                  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
              _ ≤ 2 ^ (16 * k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by omega) p
        omega
      have hr_eq : p ^ 2 / D / (2 * p) = p / (2 * D) := by
        rw [Nat.div_div_eq_div_mul, sq]
        have hcomm : D * (2 * p) = p * (2 * D) := by ring
        rw [hcomm, Nat.mul_div_mul_left _ _ hp_pos]
      have h2D_le_p : 2 * D ≤ p := by
        have h1 : 2 * D ≤ 2 * D ^ 2 := by nlinarith
        omega
      have hr_pos : 1 ≤ p ^ 2 / D / (2 * p) := by
        rw [hr_eq]
        exact Nat.div_pos h2D_le_p (Nat.mul_pos (by omega) hD_pos)
      have hP' : ∀ x, P.eval x =
          BitString.quadForm (upperHalfAdjMatrix (affinePlaneRotMap p).toSimpleGraph) x :=
        fun x => (hP x).trans (affinePlaneQuadForm_eq_quadForm x)
      have hlb := quadForm_oblivious_timeSpace_lower_bound
        (upperHalfAdjMatrix (affinePlaneRotMap p).toSimpleGraph) hk hm_le hr_pos
        (fun A B hAB hA hB => by
          rw [upperHalfAdjMatrix_add_transpose]
          exact blockRank_affinePlaneRotMap_ge A B hAB hA hB hs_sq)
        P hrun hobl hT hP'
      rw [hr_eq] at hlb
      have h2pow : 2 ^ (p / (2 * D)) ≤ 2 ^ ((32 * k ^ 2 + 1) * S + 2) := by
        calc 2 ^ (p / (2 * D)) ≤ 4 * P.size ^ (32 * k ^ 2 + 1) := hlb
          _ ≤ 2 ^ 2 * (2 ^ S) ^ (32 * k ^ 2 + 1) :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS _)
          _ = 2 ^ ((32 * k ^ 2 + 1) * S + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hr_le : p / (2 * D) ≤ (32 * k ^ 2 + 1) * S + 2 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow
      have hp_bound : p ≤ (S + 1) * 2 ^ (16 * k + 7) := by
        have hdiv := Nat.div_add_mod p (2 * D)
        have hmod : p % (2 * D) < 2 * D := Nat.mod_lt p (Nat.mul_pos (by omega) hD_pos)
        have hp_lt : p ≤ 2 * D * ((32 * k ^ 2 + 1) * S + 3) := by
          have hmul := Nat.mul_le_mul_left (2 * D) hr_le
          have hstep : 2 * D * ((32 * k ^ 2 + 1) * S + 3) =
              2 * D * ((32 * k ^ 2 + 1) * S + 2) + 2 * D := by ring
          omega
        have hlin : (32 * k ^ 2 + 1) * S + 3 ≤ 64 * k ^ 2 * (S + 1) := by
          have hk2 : 1 ≤ k ^ 2 := by nlinarith
          nlinarith
        have hcoeff : 2 * D * (64 * k ^ 2) ≤ 2 ^ (16 * k + 7) := by
          dsimp only [D]
          rw [h256]
          calc 2 * (8 * 2 ^ (8 * k)) * (64 * k ^ 2) = 1024 * 2 ^ (8 * k) * k ^ 2 := by ring
            _ ≤ 1024 * 2 ^ (8 * k) * 2 ^ (2 * k) := Nat.mul_le_mul_left _ hk2_le
            _ = 2 ^ 10 * 2 ^ (8 * k) * 2 ^ (2 * k) := by norm_num
            _ = 2 ^ (10 * k + 10) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (16 * k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
        calc p ≤ 2 * D * ((32 * k ^ 2 + 1) * S + 3) := hp_lt
          _ ≤ 2 * D * (64 * k ^ 2 * (S + 1)) := Nat.mul_le_mul_left _ hlin
          _ = (S + 1) * (2 * D * (64 * k ^ 2)) := by ring
          _ ≤ (S + 1) * 2 ^ (16 * k + 7) := Nat.mul_le_mul_left _ hcoeff
      have hq : p / (S + 1) ≤ 2 ^ (16 * k + 7) := Nat.div_le_of_le_mul hp_bound
      exact (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])
  have hmul_div : p ^ 2 * (T / p ^ 2) ≤ T := Nat.mul_div_le T (p ^ 2)
  calc p ^ 2 * Nat.log 2 (p / (S + 1))
      ≤ p ^ 2 * (16 * k + 7) := Nat.mul_le_mul_left (p ^ 2) hlog
    _ = 16 * (p ^ 2 * (T / p ^ 2)) + 23 * p ^ 2 := by dsimp only [k]; ring
    _ ≤ 16 * T + 23 * p ^ 2 := by omega

/-! ### Section 3: Singly exponential expander walk powering -/

/-- Linear-in-`r` walk power `r * (45 * 257 ^ 16)` for `RotationMap.arithmeticExpander`: each
block of `45 * 257 ^ 16` steps halves the spectral expansion, reducing the walk length from
`O(4 ^ k)` (`expanderWalkPower`) to `O(k)` and the degree constant `D_k` from doubly exponential
to singly exponential in `k`. -/
@[expose]
def logExpanderWalkPower (r : ℕ) : ℕ :=
  r * (45 * 257 ^ 16)

/-- **Singly exponential spectral decay for `arithmeticExpander m`**: powering by
`logExpanderWalkPower r` reduces `spectralExpansion` by at least a factor of `2 ^ r`. -/
theorem spectralExpansion_arithmeticExpander_pow_logExpanderWalkPower_le (m r : ℕ) :
    (RotationMap.arithmeticExpander m).spectralExpansion ^ logExpanderWalkPower r *
      (2 : ℝ) ^ r ≤ 1 := by
  set ε : ℝ := 9 / (400 * (257 : ℝ) ^ 16)
  set B : ℕ := 45 * 257 ^ 16
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 := by
    dsimp only [ε]
    have h257 : (1 : ℝ) ≤ (257 : ℝ) ^ 16 := one_le_pow₀ (by norm_num)
    rw [div_lt_one (by positivity)]
    linarith
  have hprod : (1 - ε) ^ B * (1 + ε) ^ B ≤ 1 := by
    rw [← mul_pow]
    have hnn : 0 ≤ (1 - ε) * (1 + ε) := by nlinarith
    have hle : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    exact (pow_le_pow_left₀ hnn hle B).trans (one_pow B).le
  have hbern : (2 : ℝ) ≤ (1 + ε) ^ B := by
    have h1 : 1 + (B : ℝ) * ε ≤ (1 + ε) ^ B := one_add_mul_le_pow (by linarith) B
    have hBε : (1 : ℝ) ≤ (B : ℝ) * ε := by
      have h257_ne : ((257 : ℝ) ^ 16) ≠ 0 := by positivity
      have hBcast : (B : ℝ) = 45 * (257 : ℝ) ^ 16 := by
        simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hBcast]
      dsimp only [ε]
      field_simp [h257_ne]
      norm_num
    exact le_trans (by linarith only [hBε]) h1
  have h1_sub : 0 ≤ 1 - ε := sub_nonneg.mpr hε_lt.le
  have hblock : (1 - ε) ^ B * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbern (pow_nonneg h1_sub B)).trans hprod
  have hspec_block : (RotationMap.arithmeticExpander m).spectralExpansion ^ B * 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
        ((RotationMap.spectralExpansion_arithmeticExpander_le m).trans (by norm_num [ε])) B)
      (by norm_num)).trans hblock
  have hpow := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg B)
      (by norm_num)) hspec_block r
  rw [mul_pow, ← pow_mul, mul_comm B r, one_pow] at hpow
  exact hpow

/-- Shared spectral-to-mixing check for `s = m / D` (`s ≥ 3`) when `2 * D = 2 ^ r`:
`λ ^ (2 * logExpanderWalkPower r) * m ^ 2 ≤ s ^ 2 / 2`. -/
private theorem arithmeticExpander_logPower_mixing {m D r : ℕ} (hD : 0 < D)
    (hDr : 2 * D = 2 ^ r) (hs3 : 3 ≤ m / D) :
    (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * logExpanderWalkPower r) *
      (m : ℝ) ^ 2 ≤ ((m / D : ℕ) : ℝ) ^ 2 / 2 := by
  set s := m / D
  have hm_lt : m ≤ D * (s + 1) := (Nat.lt_mul_div_succ m hD).le
  have hs_sq : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
  have hm_sq_nat : 2 * m ^ 2 ≤ (2 * D) ^ 2 * s ^ 2 := by
    have h1 : m ^ 2 ≤ (D * (s + 1)) ^ 2 := Nat.pow_le_pow_left hm_lt 2
    calc 2 * m ^ 2 ≤ 2 * (D * (s + 1)) ^ 2 := Nat.mul_le_mul_left 2 h1
      _ = 2 * D ^ 2 * (s + 1) ^ 2 := by ring
      _ ≤ 2 * D ^ 2 * (2 * s ^ 2) := Nat.mul_le_mul_left _ hs_sq
      _ = (2 * D) ^ 2 * s ^ 2 := by ring
  have hm_sq : (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ r) ^ 2 * ((s : ℝ) ^ 2 / 2) := by
    have hR : 2 * (m : ℝ) ^ 2 ≤ ((2 * D : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ 2 := by exact_mod_cast hm_sq_nat
    rw [hDr, Nat.cast_pow, Nat.cast_ofNat] at hR
    linarith
  have hdec := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _)
      (by positivity))
    (spectralExpansion_arithmeticExpander_pow_logExpanderWalkPower_le m r) 2
  rw [mul_pow, ← pow_mul, mul_comm (logExpanderWalkPower r) 2, one_pow] at hdec
  calc (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * logExpanderWalkPower r) *
        (m : ℝ) ^ 2
      ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * logExpanderWalkPower r) *
          (((2 : ℝ) ^ r) ^ 2 * ((s : ℝ) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm_sq
          (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _)
    _ = ((RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * logExpanderWalkPower r) *
          ((2 : ℝ) ^ r) ^ 2) * ((s : ℝ) ^ 2 / 2) := by ring
    _ ≤ 1 * ((s : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_right hdec (by positivity)
    _ = (s : ℝ) ^ 2 / 2 := one_mul _

/-- Helper: `3 ≤ 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower r` whenever `1 ≤ r`. -/
private theorem three_le_logPower_degree {r : ℕ} (hr : 1 ≤ r) :
    3 ≤ 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower r := by
  have ht : 1 ≤ logExpanderWalkPower r :=
    Nat.mul_pos hr (Nat.mul_pos (by omega) (pow_pos (by omega) 16))
  have hbase : 2 ≤ 2 * 257 ^ 12 := Nat.le_mul_of_pos_right 2 (pow_pos (by omega) 12)
  have hpow : 2 ≤ (2 * 257 ^ 12) ^ logExpanderWalkPower r :=
    hbase.trans (Nat.le_self_pow (by omega) _)
  omega

/-- **Singly exponential read-`k` NBP lower bound on `expanderWalkQuadForm`**: replaces
`expanderWalkPower k` (`O(4 ^ k)`) by `logExpanderWalkPower (2 * k + 5)` (`O(k)`), improving the
degree constant `D_k = 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (2 * k + 5)` from doubly
exponential to singly exponential in `k`. -/
theorem expanderWalkQuadForm_logPower_readK_nbp_lower_bound
    {m n k : ℕ} (P : NBP (Fin m) Bool n)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hm_rank : 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (2 * k + 5)) ≤ m)
    (hcomp : ∀ x, P.Accepts x ↔
      expanderWalkQuadForm m (logExpanderWalkPower (2 * k + 5)) x = true) :
    2 ^ (m / (16 * 4 ^ k) / (2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (2 * k + 5))) ≤
      4 * (P.wireCount + 1) ^ (4 * k ^ 2) := by
  set t := logExpanderWalkPower (2 * k + 5)
  set Dk := 2 * (2 * 257 ^ 12) ^ t
  set s := m / (16 * 4 ^ k)
  have hDk_ge3 : 3 ≤ Dk := three_le_logPower_degree (by omega)
  have h16_pos : 0 < 16 * 4 ^ k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hs_ge_Dk : Dk ≤ s := (Nat.le_div_iff_mul_le h16_pos).mpr (by linarith)
  have hr_pos : 1 ≤ s / Dk := Nat.div_pos hs_ge_Dk (by omega)
  have hcardD : Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hDr : 2 * (16 * 4 ^ k) = 2 ^ (2 * k + 5) := by
    have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    calc 2 * (16 * 2 ^ (2 * k)) = 2 ^ 5 * 2 ^ (2 * k) := by ring
      _ = 2 ^ (2 * k + 5) := by rw [← pow_add, add_comm]
  have hspec := arithmeticExpander_logPower_mixing (m := m) h16_pos hDr (hDk_ge3.trans hs_ge_Dk)
  refine quadForm_readK_nbp_lower_bound (expanderWalkQuadMatrix m t) P hk hread hm hr_pos ?_ hcomp
  intro A B hAB hA hB
  rw [expanderWalkQuadMatrix, upperHalfAdjMatrix_add_transpose]
  simpa only [hcardD] using
    blockRank_toSimpleGraph_pow_ge (RotationMap.arithmeticExpander m) A B hAB hA hB hspec

/-- **Singly exponential oblivious multi-read branching-program time–space lower bound on
`expanderWalkQuadForm`**: replaces `expanderWalkPower (4 * k)` by `logExpanderWalkPower (8 * k + 4)`
(requiring `s ≥ 3`, which follows automatically from `hm_D`), improving `D_k` from doubly
exponential to singly exponential in `k`. -/
theorem expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound
    {m T k : ℕ} (hk : 1 ≤ k) (hm_k : 32 * k ≤ m)
    (hm_D : 8 * 256 ^ k * (2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (8 * k + 4)) ≤ m)
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = expanderWalkQuadForm m (logExpanderWalkPower (8 * k + 4)) x) :
    2 ^ (m / (8 * 256 ^ k) / (2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (8 * k + 4))) ≤
      4 * P.size ^ (32 * k ^ 2 + 1) := by
  set t := logExpanderWalkPower (8 * k + 4)
  set Dk := 2 * (2 * 257 ^ 12) ^ t
  set s := m / (8 * 256 ^ k)
  have hDk_ge3 : 3 ≤ Dk := three_le_logPower_degree (by omega)
  have h8_pos : 0 < 8 * 256 ^ k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hs_ge_Dk : Dk ≤ s := (Nat.le_div_iff_mul_le h8_pos).mpr (by linarith)
  have hr_pos : 1 ≤ s / Dk := Nat.div_pos hs_ge_Dk (by omega)
  have hcardD : Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hDr : 2 * (8 * 256 ^ k) = 2 ^ (8 * k + 4) := by
    have h256 : 256 ^ k = 2 ^ (8 * k) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    rw [h256]
    calc 2 * (8 * 2 ^ (8 * k)) = 2 ^ 4 * 2 ^ (8 * k) := by ring
      _ = 2 ^ (8 * k + 4) := by rw [← pow_add, add_comm]
  have hspec := arithmeticExpander_logPower_mixing (m := m) h8_pos hDr (hDk_ge3.trans hs_ge_Dk)
  refine quadForm_oblivious_timeSpace_lower_bound (expanderWalkQuadMatrix m t) hk hm_k hr_pos
    ?_ P hrun hobl hT hP
  intro A B hAB hA hB
  rw [expanderWalkQuadMatrix, upperHalfAdjMatrix_add_transpose]
  simpa only [hcardD] using
    blockRank_toSimpleGraph_pow_ge (RotationMap.arithmeticExpander m) A B hAB hA hB hspec

/-! ### Section 4: Binary primitive narrow-sense BCH codes and read-`k` NBP lower bounds -/

/-- Every element of `ZMod 2` is `0` or `1`. -/
private theorem zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  decide +revert

/-- The binary primitive narrow-sense BCH code of block length `2 ^ d - 1` and designed distance
`2 * t + 1` over `GaloisField 2 d` [MacWilliamsSloane1977]: the set of binary words `x` whose
associated polynomial vanishes at `α ^ (2 * r + 1)` for all `r : Fin t` (where `α` is a fixed
multiplicative generator of `(GaloisField 2 d)ˣ`), and hence by Frobenius squaring in
characteristic `2` vanishes at `α ^ j` for all `1 ≤ j ≤ 2 * t`. -/
@[expose]
noncomputable def bchCode (d t : ℕ) : Set (Fin (2 ^ d - 1) → Bool) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let α : GaloisField 2 d :=
    ((IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)).choose : GaloisField 2 d)
  {x | ∀ r : Fin t,
    ∑ i : Fin (2 ^ d - 1), (if x i then α ^ ((2 * r.val + 1) * i.val) else 0) = 0}

/-- Direct unfolding specification for membership in `bchCode d t`. -/
@[simp]
theorem mem_bchCode_iff (d t : ℕ) (x : Fin (2 ^ d - 1) → Bool) :
    x ∈ bchCode d t ↔
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let α : GaloisField 2 d :=
        ((IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)).choose : GaloisField 2 d)
      ∀ r : Fin t,
        ∑ i : Fin (2 ^ d - 1), (if x i then α ^ ((2 * r.val + 1) * i.val) else 0) = 0 :=
  Iff.rfl

/-- **BCH dimension / cardinality lower bound**: the binary BCH code `bchCode d t` (`1 ≤ d`)
satisfies `2 ^ (2 ^ d - 1) ≤ (bchCode d t).ncard * 2 ^ (d * t)`, i.e., it imposes at most `d * t`
binary parity checks. -/
theorem pow_le_card_bchCode_mul {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    2 ^ (2 ^ d - 1) ≤ (bchCode d t).ncard * 2 ^ (d * t) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  let g : (GaloisField 2 d)ˣ := (IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)).choose
  let α : GaloisField 2 d := (g : GaloisField 2 d)
  let syn : (Fin (2 ^ d - 1) → ZMod 2) →ₗ[ZMod 2] (Fin t → GaloisField 2 d) :=
    { toFun := fun v r =>
        ∑ i : Fin (2 ^ d - 1), algebraMap (ZMod 2) (GaloisField 2 d) (v i) *
          α ^ ((2 * r.val + 1) * i.val)
      map_add' := fun u v => funext fun r => by
        simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
      map_smul' := fun c v => funext fun r => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def,
          map_mul, mul_assoc, ← mul_sum] }
  have hker_eq : (bchCode d t).ncard = Fintype.card (LinearMap.ker syn) := by
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨fun i => bitVal (ZMod 2) (x.val i), by
          rw [LinearMap.mem_ker]
          funext r
          have hx := (mem_bchCode_iff d t x.val).mp (Set.mem_toFinset.mp x.property) r
          have hterm (i : Fin (2 ^ d - 1)) :
              algebraMap (ZMod 2) (GaloisField 2 d) (bitVal (ZMod 2) (x.val i)) *
                α ^ ((2 * r.val + 1) * i.val) =
                if x.val i then α ^ ((2 * r.val + 1) * i.val) else 0 := by
            cases x.val i <;> simp [bitVal]
          simpa only [syn, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hterm] using hx⟩
        invFun := fun v => ⟨fun i => bitEquiv (v.val i), Set.mem_toFinset.mpr (by
          rw [mem_bchCode_iff]
          dsimp only
          intro r
          have hv := congrFun (LinearMap.mem_ker.mp v.property) r
          have hterm (i : Fin (2 ^ d - 1)) :
              (if bitEquiv (v.val i) = true then α ^ ((2 * r.val + 1) * i.val) else 0) =
                algebraMap (ZMod 2) (GaloisField 2 d) (v.val i) *
                  α ^ ((2 * r.val + 1) * i.val) := by
            rcases zmod_two_eq_zero_or_one (v.val i) with h | h <;> simp [h, bitEquiv]
          simpa only [syn, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hterm, α, g] using hv)⟩
        left_inv := fun x => Subtype.ext (funext fun i => by
          change bitEquiv (bitVal (ZMod 2) (x.val i)) = x.val i
          cases x.val i <;> decide)
        right_inv := fun v => Subtype.ext (funext fun i => by
          rcases zmod_two_eq_zero_or_one (v.val i) with h | h <;> simp [h, bitEquiv, bitVal]) }
  have hrn := LinearMap.finrank_range_add_finrank_ker syn
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range syn) ≤ d * t := by
    calc Module.finrank (ZMod 2) (LinearMap.range syn)
        ≤ Module.finrank (ZMod 2) (Fin t → GaloisField 2 d) := Submodule.finrank_le _
      _ = t * d := by
          rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
            GaloisField.finrank 2 (by omega)]
      _ = d * t := mul_comm t d
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  rw [hker_eq, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **BCH designed-distance bound**: every two distinct codewords of `bchCode d t` (`1 ≤ d`) have
Hamming distance strictly greater than `2 * t`, i.e., `2 * t < Cslib.Code.minDist (bchCode d t)`. -/
theorem two_mul_lt_minDist_bchCode {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    2 * (t : ℕ∞) < Cslib.Code.minDist (bchCode d t) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  let g : (GaloisField 2 d)ˣ := (IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)).choose
  have hg_gen : ∀ u : (GaloisField 2 d)ˣ, u ∈ Subgroup.zpowers g :=
    (IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)).choose_spec
  let α : GaloisField 2 d := (g : GaloisField 2 d)
  have hα_ne : α ≠ 0 := g.ne_zero
  -- `g` has order `2 ^ d - 1`, so `i ↦ α ^ i.val` is injective on `Fin (2 ^ d - 1)`.
  have hcard_units : Fintype.card (GaloisField 2 d)ˣ = 2 ^ d - 1 := by
    have hcardF : Fintype.card (GaloisField 2 d) = 2 ^ d := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 d (by omega)
    rw [Fintype.card_units, hcardF]
  have hord : orderOf g = 2 ^ d - 1 := by
    rw [← hcard_units, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg_gen]
  have hinj : Function.Injective (fun i : Fin (2 ^ d - 1) => α ^ i.val) := by
    intro i j hij
    have hu : g ^ i.val = g ^ j.val :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using hij)
    rcases le_total i.val j.val with hle | hle
    · have h1 : g ^ (j.val - i.val) = 1 := by
        have hadd : g ^ i.val * g ^ (j.val - i.val) = g ^ i.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hu]
        exact mul_left_cancel hadd
      have hdvd : orderOf g ∣ j.val - i.val := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have h0 : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
    · have h1 : g ^ (i.val - j.val) = 1 := by
        have hadd : g ^ j.val * g ^ (i.val - j.val) = g ^ j.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hu]
        exact mul_left_cancel hadd
      have hdvd : orderOf g ∣ i.val - j.val := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have h0 : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
  -- Show `2 * t + 1 ≤ minDist`, i.e., distinct codewords differ in at least `2 * t + 1` positions.
  rw [show (2 : ℕ∞) * (t : ℕ∞) = ((2 * t : ℕ) : ℕ∞) by norm_cast,
    ← ENat.natCast_add_one_le_iff,
    show (((2 * t : ℕ) : ℕ∞) + 1) = ((2 * t + 1 : ℕ) : ℕ∞) by norm_cast,
    Cslib.Code.le_minDist_iff]
  intro x hx y hy hxy
  norm_cast
  let S : Finset (Fin (2 ^ d - 1)) := univ.filter fun i => x i ≠ y i
  have hS_card : hammingDist x y = S.card := rfl
  rw [hS_card]
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hxy
    funext i
    by_contra hi
    have : i ∈ S := mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [h] at this
    exact notMem_empty i this
  -- Every `j ∈ {1, ..., 2 * t}` satisfies `∑ i ∈ S, α ^ (j * i.val) = 0` via Frobenius squaring.
  have hchar2 (z : GaloisField 2 d) : z + z = 0 := by
    have h2 : (2 : GaloisField 2 d) = 0 := CharP.cast_eq_zero (GaloisField 2 d) 2
    calc z + z = (2 : GaloisField 2 d) * z := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hodd_sum (r : Fin t) : ∑ i ∈ S, α ^ ((2 * r.val + 1) * i.val) = 0 := by
    have hx_r : ∑ i : Fin (2 ^ d - 1), (if x i then α ^ ((2 * r.val + 1) * i.val) else 0) = 0 :=
      (mem_bchCode_iff d t x).mp hx r
    have hy_r : ∑ i : Fin (2 ^ d - 1), (if y i then α ^ ((2 * r.val + 1) * i.val) else 0) = 0 :=
      (mem_bchCode_iff d t y).mp hy r
    have hadd :
        (∑ i : Fin (2 ^ d - 1), (if x i then α ^ ((2 * r.val + 1) * i.val) else 0)) +
          (∑ i : Fin (2 ^ d - 1), (if y i then α ^ ((2 * r.val + 1) * i.val) else 0)) =
          ∑ i ∈ S, α ^ ((2 * r.val + 1) * i.val) := by
      rw [← sum_add_distrib]
      simp only [S, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      cases x i <;> cases y i <;> simp [hchar2]
    rw [← hadd, hx_r, hy_r, add_zero]
  have hall_sum : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * t → ∑ i ∈ S, α ^ (j * i.val) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj1 hjt
      by_cases heven : j % 2 = 0
      · set q := j / 2
        have hj2q : j = 2 * q := by omega
        have hq_sum : ∑ i ∈ S, α ^ (q * i.val) = 0 := ih q (by omega) (by omega) (by omega)
        have hfrob :
            (∑ i ∈ S, α ^ (q * i.val)) ^ 2 = ∑ i ∈ S, α ^ (j * i.val) := by
          rw [sq, sum_mul_sum]
          have hpair :
              ∑ a ∈ S, ∑ b ∈ S, α ^ (q * a.val) * α ^ (q * b.val) =
                ∑ a ∈ S, α ^ (q * a.val) * α ^ (q * a.val) := by
            have hsplit : ∀ a ∈ S,
                ∑ b ∈ S, α ^ (q * a.val) * α ^ (q * b.val) =
                  α ^ (q * a.val) * α ^ (q * a.val) +
                    ∑ b ∈ S.erase a, α ^ (q * a.val) * α ^ (q * b.val) :=
              fun a ha => (add_sum_erase S _ ha).symm
            rw [sum_congr rfl hsplit, sum_add_distrib]
            suffices h0 : ∑ a ∈ S, ∑ b ∈ S.erase a, α ^ (q * a.val) * α ^ (q * b.val) = 0 by
              rw [h0, add_zero]
            have hlt :
                ∑ a ∈ S, ∑ b ∈ S.erase a, α ^ (q * a.val) * α ^ (q * b.val) =
                  (∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b),
                    α ^ (q * a.val) * α ^ (q * b.val)) +
                  (∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a),
                    α ^ (q * a.val) * α ^ (q * b.val)) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun a _ => ?_
              have hunion : S.erase a =
                  S.filter (fun b => a < b) ∪ S.filter (fun b => b < a) := by
                ext b
                simp only [mem_erase, mem_union, mem_filter]
                exact ⟨fun ⟨hne, hb⟩ => (lt_or_gt_of_ne hne.symm).imp (fun h => ⟨hb, h⟩)
                    (fun h => ⟨hb, h⟩),
                  fun h => h.elim (fun ⟨hb, hlt⟩ => ⟨ne_of_gt hlt, hb⟩)
                    (fun ⟨hb, hgt⟩ => ⟨ne_of_lt hgt, hb⟩)⟩
              have hdisj : Disjoint (S.filter fun b => a < b) (S.filter fun b => b < a) :=
                disjoint_left.mpr fun b h1 h2 => by
                  have := (mem_filter.mp h1).2
                  have := (mem_filter.mp h2).2
                  exact lt_asymm this (mem_filter.mp h1).2
              rw [hunion, sum_union hdisj]
            have hsym :
                ∑ a ∈ S, ∑ b ∈ S.filter (fun b => b < a), α ^ (q * a.val) * α ^ (q * b.val) =
                  ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), α ^ (q * a.val) * α ^ (q * b.val) := by
              simp only [sum_filter]
              rw [sum_comm]
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
              by_cases h : a < b <;> simp [h, mul_comm]
            rw [hlt, hsym, hchar2]
          rw [hpair]
          refine sum_congr rfl fun i _ => ?_
          rw [← pow_add, hj2q]
          congr 1
          ring
        rw [← hfrob, hq_sum, zero_pow (by omega)]
      · have hr_lt : j / 2 < t := by omega
        have hj_eq : 2 * (j / 2) + 1 = j := by omega
        simpa only [hj_eq] using hodd_sum ⟨j / 2, hr_lt⟩
  -- Polynomial annihilation: if `S.card ≤ 2 * t`, `X * ∏_{a ∈ S.erase a₀} (X - α ^ a)` sums to
  -- `0` over `S` yet evaluates to a nonzero element at `a₀` only.
  by_contra hle
  have hS_le : S.card ≤ 2 * t := by omega
  obtain ⟨a₀, ha₀⟩ := hS_ne
  let P : Polynomial (GaloisField 2 d) :=
    Polynomial.X * ∏ a ∈ S.erase a₀, (Polynomial.X - Polynomial.C (α ^ a.val))
  have hP_eval_sum : ∑ i ∈ S, P.eval (α ^ i.val) = 0 := by
    have hcoeff0 : P.coeff 0 = 0 := by
      simp only [P, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    have hdeg : P.natDegree ≤ 2 * t := by
      have hprod_deg : (∏ a ∈ S.erase a₀, (Polynomial.X - Polynomial.C (α ^ a.val))).natDegree ≤
          (S.erase a₀).card := by
        calc (∏ a ∈ S.erase a₀, (Polynomial.X - Polynomial.C (α ^ a.val))).natDegree
            ≤ ∑ a ∈ S.erase a₀, (Polynomial.X - Polynomial.C (α ^ a.val)).natDegree :=
              Polynomial.natDegree_prod_le (S.erase a₀)
                (fun a => Polynomial.X - Polynomial.C (α ^ a.val))
          _ ≤ ∑ _a ∈ S.erase a₀, 1 :=
              sum_le_sum (f := fun (a : Fin (2 ^ d - 1)) =>
                (Polynomial.X - Polynomial.C (α ^ a.val)).natDegree)
                fun (a : Fin (2 ^ d - 1)) _ => (Polynomial.natDegree_X_sub_C (α ^ a.val)).le
          _ = (S.erase a₀).card := by simp only [sum_const, smul_eq_mul, mul_one]
      have hcard_erase : (S.erase a₀).card + 1 = S.card := by
        rw [card_erase_of_mem ha₀]
        have : 1 ≤ S.card := card_pos.mpr ⟨a₀, ha₀⟩
        omega
      calc P.natDegree ≤ Polynomial.X.natDegree +
            (∏ a ∈ S.erase a₀, (Polynomial.X - Polynomial.C (α ^ a.val))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + (S.erase a₀).card := by rw [Polynomial.natDegree_X]; omega
        _ ≤ 2 * t := by omega
    have hpeval (i : Fin (2 ^ d - 1)) :
        P.eval (α ^ i.val) = ∑ j ∈ range (2 * t + 1), P.coeff j * (α ^ i.val) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [sum_congr rfl fun i _ => hpeval i, sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [hcoeff0, zero_mul]
    · have hj_le : j ≤ 2 * t := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow_comm : ∑ i ∈ S, (α ^ i.val) ^ j = ∑ i ∈ S, α ^ (j * i.val) :=
        sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
      rw [hpow_comm, hall_sum j hj_pos hj_le, mul_zero]
  have hP_eval_ne : ∑ i ∈ S, P.eval (α ^ i.val) ≠ 0 := by
    rw [sum_eq_single a₀]
    · simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C]
      refine mul_ne_zero (pow_ne_zero _ hα_ne) (prod_ne_zero_iff.mpr fun a ha => ?_)
      have hne : a ≠ a₀ := (mem_erase.mp ha).1
      exact sub_ne_zero.mpr fun heq => hne (hinj heq).symm
    · intro b hb hba
      simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C]
      have hmem : b ∈ S.erase a₀ := mem_erase.mpr ⟨hba, hb⟩
      rw [prod_eq_zero hmem (sub_self _), mul_zero]
    · intro h
      exact absurd ha₀ h
  exact hP_eval_ne hP_eval_sum

/-- **Hamming-bound upper bound on a balanced rectangle inside any binary code**: if
`C : Set (Fin m → Bool)` has minimum distance strictly exceeding `2 * t`, then every balanced
`s`-rectangle `R` contained in `C` satisfies
`R.toSet.ncard * (∑ j ∈ range (t + 1), s.choose j) ^ 2 ≤ 2 ^ m`. -/
theorem BalancedRectangle.card_mul_sq_sum_choose_le_of_two_mul_lt_minDist
    {m s t : ℕ} (C : Set (Fin m → Bool)) (R : BalancedRectangle m Bool s)
    (hC : 2 * (t : ℕ∞) < Cslib.Code.minDist C) (hsub : R.toSet ⊆ C) :
    R.toSet.ncard * (∑ j ∈ range (t + 1), s.choose j) ^ 2 ≤ 2 ^ m := by
  classical
  set V : ℕ := ∑ j ∈ range (t + 1), s.choose j
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
  have hAB' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub R.disjoint
  let C' : Finset (Fin m) := (A' ∪ B')ᶜ
  have hcards : C'.card + A'.card + B'.card = m := by
    have h1 := card_compl_add_card (A' ∪ B')
    change C'.card + (A' ∪ B').card = Fintype.card (Fin m) at h1
    rw [card_union_of_disjoint hAB', Fintype.card_fin] at h1
    omega
  let glue : (A' → Bool) → (B' → Bool) → (C' → Bool) → (Fin m → Bool) := fun u w z i =>
    if hA : i ∈ A' then u ⟨i, hA⟩
    else if hB : i ∈ B' then w ⟨i, hB⟩
    else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩
  let Pz (z : C' → Bool) : Finset (A' → Bool) :=
    univ.filter fun u => R.predLeft (glue u (fun _ => false) z)
  let Qz (z : C' → Bool) : Finset (B' → Bool) :=
    univ.filter fun w => R.predRight (glue (fun _ => false) w z)
  have hmem_slice (z : C' → Bool) (u : A' → Bool) (w : B' → Bool) :
      glue u w z ∈ R.toSet ↔ u ∈ Pz z ∧ w ∈ Qz z := by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Pz, Qz, mem_filter, mem_univ, true_and]
    refine and_congr ?_ ?_
    · exact R.indepLeft _ _ fun i hiR => by
        have hiB' : i ∉ B' := fun h => hiR (hB'sub h)
        dsimp only [glue]
        by_cases hA : i ∈ A'
        · rw [dite_eq_left hA, dite_eq_left hA]
        · rw [dite_eq_right hA, dite_eq_right hA, dite_eq_right hiB', dite_eq_right hiB']
    · exact R.indepRight _ _ fun i hiL => by
        have hiA' : i ∉ A' := fun h => hiL (hA'sub h)
        dsimp only [glue]
        rw [dite_eq_right hiA', dite_eq_right hiA']
  -- Cardinality of `R.toSet` decomposed by slices `z : C' → Bool`.
  have hcard_R : R.toSet.ncard = ∑ z : C' → Bool, (Pz z).card * (Qz z).card := by
    rw [Set.ncard_eq_toFinset_card']
    have hfib : #R.toSet.toFinset =
        ∑ z : C' → Bool, (R.toSet.toFinset.filter fun x => (fun k : C' => x k.val) = z).card := by
      have h := sum_fiberwise_of_maps_to (s := R.toSet.toFinset) (t := univ)
        (g := fun x (k : C') => x k.val) (f := fun _ => (1 : ℕ)) (fun _ _ => mem_univ _)
      simpa only [sum_const, smul_eq_mul, mul_one] using h.symm
    rw [hfib]
    refine sum_congr rfl fun z _ => ?_
    rw [← card_product]
    refine card_bij (fun x _ => (fun i : A' => x i.val, fun j : B' => x j.val))
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ hEq => ?_) (fun p hp => ?_)
    · have hx' := mem_filter.mp hx
      have hxR : x ∈ R.toSet := Set.mem_toFinset.mp hx'.1
      have hgl : glue (fun i : A' => x i.val) (fun j : B' => x j.val) z = x := funext fun i => by
        dsimp only [glue]
        split_ifs with hA hB
        · rfl
        · rfl
        · exact (congrFun hx'.2 ⟨i, mem_compl.mpr (by simp [hA, hB])⟩).symm
      exact mem_product.mpr ((hmem_slice z _ _).mp (hgl.symm ▸ hxR))
    · have hz1 := (mem_filter.mp hx₁).2
      have hz2 := (mem_filter.mp hx₂).2
      have hAeq := congrArg Prod.fst hEq
      have hBeq := congrArg Prod.snd hEq
      funext i
      by_cases hA : i ∈ A'
      · exact congrFun hAeq ⟨i, hA⟩
      · by_cases hB : i ∈ B'
        · exact congrFun hBeq ⟨i, hB⟩
        · have hiC : i ∈ C' := mem_compl.mpr (by simp [hA, hB])
          exact (congrFun hz1 ⟨i, hiC⟩).trans (congrFun hz2 ⟨i, hiC⟩).symm
    · rcases p with ⟨u, w⟩
      have hpw := mem_product.mp hp
      refine ⟨glue u w z, mem_filter.mpr ⟨Set.mem_toFinset.mpr ((hmem_slice z u w).mpr hpw),
        funext fun k => ?_⟩, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
      · have hk := mem_compl.mp k.property
        rw [mem_union, not_or] at hk
        simp only [glue, dite_eq_right hk.1, dite_eq_right hk.2]
      · simp only [glue, dite_eq_left i.property]
      · have hjA : j.val ∉ A' := disjoint_right.mp hAB' j.property
        simp only [glue, dite_eq_right hjA, dite_eq_left j.property]
  -- Apply the Hamming bound to both factors `Pz z` and `Qz z` on every nonempty slice.
  have hC_ge : ((2 * t + 1 : ℕ) : ℕ∞) ≤ Cslib.Code.minDist C := by
    have h1 : ((2 * t : ℕ) : ℕ∞) < Cslib.Code.minDist C := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hC
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr h1
  have hslice (z : C' → Bool) : (Pz z).card * (Qz z).card * V ^ 2 ≤ 2 ^ s * 2 ^ s := by
    rcases (Pz z).eq_empty_or_nonempty with hPe | ⟨u₀, hu₀⟩
    · simp [hPe]
    rcases (Qz z).eq_empty_or_nonempty with hQe | ⟨w₀, hw₀⟩
    · simp [hQe]
    have hP_dist : 2 * (t : ℕ∞) < Cslib.Code.minDist (↑(Pz z) : Set (A' → Bool)) := by
      rw [show (2 : ℕ∞) * (t : ℕ∞) = ((2 * t : ℕ) : ℕ∞) by norm_cast,
        ← ENat.natCast_add_one_le_iff,
        show (((2 * t : ℕ) : ℕ∞) + 1) = ((2 * t + 1 : ℕ) : ℕ∞) by norm_cast,
        Cslib.Code.le_minDist_iff]
      intro u₁ hu₁ u₂ hu₂ hne
      have h1 : glue u₁ w₀ z ∈ C := hsub ((hmem_slice z u₁ w₀).mpr ⟨hu₁, hw₀⟩)
      have h2 : glue u₂ w₀ z ∈ C := hsub ((hmem_slice z u₂ w₀).mpr ⟨hu₂, hw₀⟩)
      have hne_g : glue u₁ w₀ z ≠ glue u₂ w₀ z := fun h => hne (funext fun i => by
        have := congrFun h i.val
        simpa only [glue, dite_eq_left i.property] using this)
      have hdist_C : 2 * t + 1 ≤ hammingDist (glue u₁ w₀ z) (glue u₂ w₀ z) := by
        exact_mod_cast Cslib.Code.le_minDist_iff.mp hC_ge (glue u₁ w₀ z) h1 (glue u₂ w₀ z) h2 hne_g
      have hdist_eq : hammingDist (glue u₁ w₀ z) (glue u₂ w₀ z) = hammingDist u₁ u₂ := by
        refine card_bij (fun i hi => ⟨i, by
            have hne' := (mem_filter.mp hi).2
            by_contra hA'
            apply hne'
            dsimp only [glue]
            rw [dite_eq_right hA', dite_eq_right hA']⟩)
          (fun i hi => by
            have hne' := (mem_filter.mp hi).2
            have hiA : i ∈ A' := by
              by_contra hA'
              apply hne'
              dsimp only [glue]
              rw [dite_eq_right hA', dite_eq_right hA']
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simpa only [glue, dite_eq_left hiA] using hne')
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i hi => ⟨i.val, mem_filter.mpr ⟨mem_univ _, by
            simpa only [glue, dite_eq_left i.property] using (mem_filter.mp hi).2⟩, rfl⟩)
      rw [← hdist_eq]
      exact_mod_cast hdist_C
    have hQ_dist : 2 * (t : ℕ∞) < Cslib.Code.minDist (↑(Qz z) : Set (B' → Bool)) := by
      rw [show (2 : ℕ∞) * (t : ℕ∞) = ((2 * t : ℕ) : ℕ∞) by norm_cast,
        ← ENat.natCast_add_one_le_iff,
        show (((2 * t : ℕ) : ℕ∞) + 1) = ((2 * t + 1 : ℕ) : ℕ∞) by norm_cast,
        Cslib.Code.le_minDist_iff]
      intro w₁ hw₁ w₂ hw₂ hne
      have h1 : glue u₀ w₁ z ∈ C := hsub ((hmem_slice z u₀ w₁).mpr ⟨hu₀, hw₁⟩)
      have h2 : glue u₀ w₂ z ∈ C := hsub ((hmem_slice z u₀ w₂).mpr ⟨hu₀, hw₂⟩)
      have hne_g : glue u₀ w₁ z ≠ glue u₀ w₂ z := fun h => hne (funext fun j => by
        have hjA : j.val ∉ A' := disjoint_right.mp hAB' j.property
        have := congrFun h j.val
        simpa only [glue, dite_eq_right hjA, dite_eq_left j.property] using this)
      have hdist_C : 2 * t + 1 ≤ hammingDist (glue u₀ w₁ z) (glue u₀ w₂ z) := by
        exact_mod_cast Cslib.Code.le_minDist_iff.mp hC_ge (glue u₀ w₁ z) h1 (glue u₀ w₂ z) h2 hne_g
      have hdist_eq : hammingDist (glue u₀ w₁ z) (glue u₀ w₂ z) = hammingDist w₁ w₂ := by
        refine card_bij (fun i hi => ⟨i, by
            have hne' := (mem_filter.mp hi).2
            by_contra hB'
            apply hne'
            dsimp only [glue]
            by_cases hA : i ∈ A'
            · rw [dite_eq_left hA, dite_eq_left hA]
            · rw [dite_eq_right hA, dite_eq_right hA, dite_eq_right hB', dite_eq_right hB']⟩)
          (fun i hi => by
            have hne' := (mem_filter.mp hi).2
            have hiB : i ∈ B' := by
              by_contra hB'
              apply hne'
              dsimp only [glue]
              by_cases hA : i ∈ A'
              · rw [dite_eq_left hA, dite_eq_left hA]
              · rw [dite_eq_right hA, dite_eq_right hA, dite_eq_right hB', dite_eq_right hB']
            have hiA : i ∉ A' := disjoint_right.mp hAB' hiB
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simpa only [glue, dite_eq_right hiA, dite_eq_left hiB] using hne')
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j hj => ⟨j.val, mem_filter.mpr ⟨mem_univ _, by
            have hjA : j.val ∉ A' := disjoint_right.mp hAB' j.property
            simpa only [glue, dite_eq_right hjA,
                dite_eq_left j.property] using (mem_filter.mp hj).2⟩,
            rfl⟩)
      rw [← hdist_eq]
      exact_mod_cast hdist_C
    have hP_ham := Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist
      (q := 2) (fun _ : A' => Fintype.card_bool) hP_dist
    have hQ_ham := Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist
      (q := 2) (fun _ : B' => Fintype.card_bool) hQ_dist
    simp only [Fintype.card_coe, hA'card, Nat.add_one_sub_one, one_pow, mul_one] at hP_ham
    simp only [Fintype.card_coe, hB'card, Nat.add_one_sub_one, one_pow, mul_one] at hQ_ham
    calc (Pz z).card * (Qz z).card * V ^ 2
        = ((Pz z).card * V) * ((Qz z).card * V) := by ring
      _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hP_ham hQ_ham
  rw [hcard_R, sum_mul]
  calc ∑ z : C' → Bool, (Pz z).card * (Qz z).card * V ^ 2
      ≤ ∑ _z : C' → Bool, (2 ^ s * 2 ^ s) := sum_le_sum fun z _ => hslice z
    _ = Fintype.card (C' → Bool) * (2 ^ s * 2 ^ s) := by
        simp only [sum_const, card_univ, smul_eq_mul]
    _ = 2 ^ C'.card * (2 ^ A'.card * 2 ^ B'.card) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hA'card, hB'card]
    _ = 2 ^ (C'.card + A'.card + B'.card) := by rw [pow_add, pow_add, mul_assoc]
    _ = 2 ^ m := by rw [hcards]

/-- **Unconditional binary BCH code syntactic read-`k` NBP lower bound**
[Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993]: for every `1 ≤ d`, `1 ≤ k`,
`64 * k ^ 2 * 4 ^ k ≤ 2 ^ d - 1`, and every syntactic read-`k` Boolean `NBP` recognizing
`bchCode d t` on `2 ^ d - 1` bits,
`(∑ j ∈ range (t + 1), ((2 ^ d - 1) / (16 * 4 ^ k)).choose j) ^ 2 ≤`
`2 ^ (d * t) * (P.wireCount + 1) ^ (4 * k ^ 2)`.

Superlinear (`2 ^ 29 - 1 < P.wireCount`, in fact `2 ^ 32 ≤ P.wireCount + 1`) at `k = 1`, `d = 29`,
`t = 128` via `bchCode_readK_nbp_exp_lower_bound` (`a = 7`). -/
theorem bchCode_readK_nbp_lower_bound {d t n k : ℕ} (hd : 1 ≤ d)
    (P : NBP (Fin (2 ^ d - 1)) Bool n) (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ 2 ^ d - 1)
    (hcomp : ∀ x, P.Accepts x ↔ x ∈ bchCode d t) :
    (∑ j ∈ range (t + 1), ((2 ^ d - 1) / (16 * 4 ^ k)).choose j) ^ 2 ≤
      2 ^ (d * t) * (P.wireCount + 1) ^ (4 * k ^ 2) := by
  classical
  obtain ⟨cover, hlen, hsub, hcov⟩ := P.exists_balancedRectangle_cover_of_isReadK hk hread hm
  set V : ℕ := ∑ j ∈ range (t + 1), ((2 ^ d - 1) / (16 * 4 ^ k)).choose j
  have hcode_sub : (bchCode d t).toFinset ⊆ cover.toFinset.biUnion fun R => R.toSet.toFinset := by
    intro x hx
    have hxP : P.Accepts x := (hcomp x).mpr (Set.mem_toFinset.mp hx)
    obtain ⟨R, hR, hxR⟩ := hcov x hxP
    exact mem_biUnion.mpr ⟨R, List.mem_toFinset.mpr hR, Set.mem_toFinset.mpr hxR⟩
  have hrect_le : ∀ R ∈ cover, R.toSet.ncard * V ^ 2 ≤ 2 ^ (2 ^ d - 1) := fun R hR =>
    R.card_mul_sq_sum_choose_le_of_two_mul_lt_minDist (bchCode d t)
      (two_mul_lt_minDist_bchCode hd t) (fun x hx => (hcomp x).mp (hsub R hR hx))
  have hcov_mul : (bchCode d t).ncard * V ^ 2 ≤ cover.length * 2 ^ (2 ^ d - 1) := by
    calc (bchCode d t).ncard * V ^ 2
        = #(bchCode d t).toFinset * V ^ 2 := by rw [Set.ncard_eq_toFinset_card']
      _ ≤ #(cover.toFinset.biUnion fun R => R.toSet.toFinset) * V ^ 2 :=
          Nat.mul_le_mul_right _ (card_le_card hcode_sub)
      _ ≤ (∑ R ∈ cover.toFinset, #R.toSet.toFinset) * V ^ 2 :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ R ∈ cover.toFinset, R.toSet.ncard * V ^ 2 := by
          rw [sum_mul]
          refine sum_congr rfl fun R _ => by rw [Set.ncard_eq_toFinset_card']
      _ ≤ ∑ _R ∈ cover.toFinset, 2 ^ (2 ^ d - 1) :=
          sum_le_sum fun R hR => hrect_le R (List.mem_toFinset.mp hR)
      _ = cover.toFinset.card * 2 ^ (2 ^ d - 1) := by simp only [sum_const, smul_eq_mul]
      _ ≤ cover.length * 2 ^ (2 ^ d - 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le cover)
  have hcard_bch := pow_le_card_bchCode_mul hd t
  have hmul :
      2 ^ (2 ^ d - 1) * V ^ 2 ≤
        2 ^ (2 ^ d - 1) * (2 ^ (d * t) * (P.wireCount + 1) ^ (4 * k ^ 2)) := by
    calc 2 ^ (2 ^ d - 1) * V ^ 2
        ≤ ((bchCode d t).ncard * 2 ^ (d * t)) * V ^ 2 := Nat.mul_le_mul_right _ hcard_bch
      _ = ((bchCode d t).ncard * V ^ 2) * 2 ^ (d * t) := by ring
      _ ≤ (cover.length * 2 ^ (2 ^ d - 1)) * 2 ^ (d * t) := Nat.mul_le_mul_right _ hcov_mul
      _ ≤ ((P.wireCount + 1) ^ (4 * k ^ 2) * 2 ^ (2 ^ d - 1)) * 2 ^ (d * t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen)
      _ = 2 ^ (2 ^ d - 1) * (2 ^ (d * t) * (P.wireCount + 1) ^ (4 * k ^ 2)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega : 0 < 2) (2 ^ d - 1))

/-- Elementary binomial lower bound `(s / t) ^ t ≤ s.choose t` for `1 ≤ t ≤ s`. -/
private theorem div_pow_le_choose {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) :
    (s / t) ^ t ≤ s.choose t := by
  have hq_pos : 1 ≤ s / t := Nat.div_pos hts ht
  have hdesc : (s / t) ^ t * t.factorial ≤ s.descFactorial t := by
    have hterm : ∀ i < t, (s / t) * (t - i) ≤ s - i := fun i hi => by
      have hmul : (s / t) * t ≤ s := Nat.div_mul_le_self s t
      have h1 : (s / t) * (t - i) + (s / t) * i = (s / t) * t := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hi.le]
      have h2 : i ≤ (s / t) * i := Nat.le_mul_of_pos_left i hq_pos
      omega
    have hprod : ∏ i ∈ range t, ((s / t) * (t - i)) ≤ ∏ i ∈ range t, (s - i) :=
      prod_le_prod fun i hi => hterm i (mem_range.mp hi)
    have hfact : ∏ i ∈ range t, (t - i) = t.factorial := by
      have h1 : ∏ i ∈ range t, (t - i) = t.descFactorial t :=
        (Nat.descFactorial_eq_prod_range t t).symm
      rw [h1, Nat.descFactorial_self]
    rw [prod_mul_distrib, prod_const, card_range, hfact, ← Nat.descFactorial_eq_prod_range] at hprod
    exact hprod
  have h2 : (s / t) ^ t * t.factorial ≤ s.choose t * t.factorial := by
    have hstep := Nat.descFactorial_eq_factorial_mul_choose s t
    rw [hstep, mul_comm t.factorial (s.choose t)] at hdesc
    exact hdesc
  exact Nat.le_of_mul_le_mul_right h2 (Nat.factorial_pos t)

/-- **Exponential binary BCH read-`k` NBP lower bound up to `k < (1 / 4) * log₂ m`**: whenever
`1 ≤ k` and `4 * k + 2 * a + 11 ≤ d`, every syntactic read-`k` Boolean `NBP` recognizing
`bchCode d (2 ^ a)` on `2 ^ d - 1` bits satisfies
`2 ^ (2 ^ a) ≤ (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem bchCode_readK_nbp_exp_lower_bound {d a n k : ℕ} (hk : 1 ≤ k)
    (hd : 4 * k + 2 * a + 11 ≤ d)
    (P : NBP (Fin (2 ^ d - 1)) Bool n) (hread : P.IsReadK k)
    (hcomp : ∀ x, P.Accepts x ↔ x ∈ bchCode d (2 ^ a)) :
    2 ^ (2 ^ a) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hm : 64 * k ^ 2 * 4 ^ k ≤ 2 ^ d - 1 := by
    have hk2 : k ^ 2 ≤ 4 ^ k := by
      have hk1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk1 2
        _ = 4 ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have h4 : 4 ^ k * 4 ^ k = 2 ^ (4 * k) := by
      rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; omega
    have h1 : 64 * k ^ 2 * 4 ^ k ≤ 2 ^ (4 * k + 6) := by
      calc 64 * k ^ 2 * 4 ^ k ≤ 64 * 4 ^ k * 4 ^ k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hk2)
        _ = 2 ^ 6 * (4 ^ k * 4 ^ k) := by ring
        _ = 2 ^ (4 * k + 6) := by rw [h4, ← pow_add]; congr 1; omega
    have h2 : 2 ^ (4 * k + 6) + 1 ≤ 2 ^ d := by
      have hlt : 2 ^ (4 * k + 6) < 2 ^ d :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      omega
    omega
  set t := 2 ^ a
  set s := (2 ^ d - 1) / (16 * 4 ^ k)
  have ht_pos : 1 ≤ t := Nat.one_le_pow a 2 (by omega)
  have h16_eq : 16 * 4 ^ k = 2 ^ (2 * k + 4) := by
    have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    calc 16 * 2 ^ (2 * k) = 2 ^ 4 * 2 ^ (2 * k) := by norm_num
      _ = 2 ^ (2 * k + 4) := by rw [← pow_add]; congr 1; omega
  have hs_ge : 2 ^ (d - 2 * k - 5) ≤ s := by
    rw [show s = (2 ^ d - 1) / 2 ^ (2 * k + 4) from by dsimp only [s]; rw [h16_eq]]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have hmul : 2 ^ (d - 2 * k - 5) * 2 ^ (2 * k + 4) = 2 ^ (d - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hmul]
    have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hst : t ≤ s := (Nat.pow_le_pow_right (by omega) (by omega)).trans hs_ge
  have hq_ge : 2 ^ (d - 2 * k - 5 - a) ≤ s / t := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have hmul : 2 ^ (d - 2 * k - 5 - a) * 2 ^ a = 2 ^ (d - 2 * k - 5) := by
      rw [← pow_add]; congr 1; omega
    simpa only [t, hmul] using hs_ge
  have hsq_ge : 2 ^ (d + 1) ≤ (s / t) ^ 2 := by
    calc 2 ^ (d + 1) ≤ 2 ^ (2 * (d - 2 * k - 5 - a)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ = (2 ^ (d - 2 * k - 5 - a)) ^ 2 := by rw [pow_mul', mul_comm]
      _ ≤ (s / t) ^ 2 := Nat.pow_le_pow_left hq_ge 2
  have hchoose_le : s.choose t ≤ ∑ j ∈ range (t + 1), s.choose j :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))
  have hlb := bchCode_readK_nbp_lower_bound (t := t) hd1 P hk hread hm hcomp
  have hprod : 2 ^ (d * t) * 2 ^ t ≤ 2 ^ (d * t) * (P.wireCount + 1) ^ (4 * k ^ 2) := by
    calc 2 ^ (d * t) * 2 ^ t = (2 ^ (d + 1)) ^ t := by
          rw [← pow_add, ← pow_mul]; congr 1; ring
      _ ≤ ((s / t) ^ 2) ^ t := Nat.pow_le_pow_left hsq_ge t
      _ = ((s / t) ^ t) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 t]
      _ ≤ (s.choose t) ^ 2 := Nat.pow_le_pow_left (div_pow_le_choose ht_pos hst) 2
      _ ≤ (∑ j ∈ range (t + 1), s.choose j) ^ 2 := Nat.pow_le_pow_left hchoose_le 2
      _ ≤ 2 ^ (d * t) * (P.wireCount + 1) ^ (4 * k ^ 2) := hlb
  exact Nat.le_of_mul_le_mul_left hprod (pow_pos (by omega : 0 < 2) (d * t))

end Cslib.BranchingPrograms

end
