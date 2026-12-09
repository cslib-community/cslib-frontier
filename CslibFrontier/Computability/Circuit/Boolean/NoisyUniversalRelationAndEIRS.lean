/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Seeded Public-Coin `FRPU` Universal Relation and Error-Tolerant `KW_f ⋄ UR_m` Composition

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
error-tolerant communication complexity of `UR_n` and `KW_f ⋄ UR_m`:

1. **Distributional `UR_n` Lower Bounds & `FRPU` `Θ(log n + k)` Noisy Binary Search**
   [FeigeRaghavanPelegUpfal1994]: exact diagonal Cauchy–Schwarz
   (`universalRel_leafCount_lower_bound`) and single-flip leaf-count
   (`universalRel_hammingOne_lower_bound`) lower bounds, matched by a pure-`ℕ` supermartingale
   analysis of `frpuUniversalProtocol` (`depth_frpuUniversalProtocol_le`,
   `frpuUniversalProtocol_error_le`).
2. **Error-Tolerant Single-Flip `log m` Block-Splice Composition & Seeded `KW_f ⋄ UR_m` Bounds:**
   a direct failure-weighted single-flip block-splice leaf-count inequality
   `formulaSize_mul_le_leafCount_add_eirsFailures` at the randomized `m * formulaSize f` scale
   (contributing `+ log₂ m` in depth, tailored to randomized `O(log m + r)` `UR_m` — not the
   deterministic linear-in-`m` `UR ⋄ UR` composition of [EdmondsImpagliazzoRudichSgall2001], and
   distinct from the deterministic `2 ^ m * formulaSize f` composition of
   [GavinskyMeirWeinsteinWigderson2017] in
   `CslibFrontier/Computability/Communication/UniversalCompositionEIRSGMWW.lean`). Averaging over a
   finite seed yields `m * formulaSize f ≤ 2 * L` when `2 * 4 ^ (k - 1) ≤ 2 ^ r` (`r ≥ 2 * k - 1`,
   `seeded_kwUniversalCompose_leaf_lower_bound`) and `2 ^ r ≤ 4 * L` when `r ≤ m`
   (`seeded_kwUniversalCompose_error_lower_bound`) even under two-sided consistency
   `∀ j, u j = v j ↔ x j = y j`, paired with a seeded sequential protocol of depth
   `≤ formulaDepth f + 20 * ⌈log₂ m⌉ + 20 * r` and error `≤ 2 ^ (-(r + 1))` under standard
   one-sided KRW consistency `∀ j, u j ≠ v j → x j ≠ y j`
   (`exists_seeded_kwUniversalCompose_protocol`, matching `Cslib.Communication.KWUniversalCompose`
   in `CslibFrontier/Computability/Communication/KRWUniversal.lean`). In the high-confidence window
   `2 * k - 1 ≤ r ≤ m`, both lower bounds fire simultaneously so the inner cost is `Θ(log m + r)`;
   for `r > m` (with `r ≥ 2 * k - 1`) only the leaf bound fires (since zero-error `UR_m` uses
   `O(m)` bits), and for `r < 2 * k - 1` (with `r ≤ m`) only the error bound fires.

## Main definitions

* `Cslib.Circuits.Boolean.universalRelFailures`: count of distinct pairs on which a protocol fails
  `UniversalRel (Fin n)`.
* `Cslib.Circuits.Boolean.hammingOneFailures`: count of single-bit-flip pairs on which a protocol
  misses the flipped bit.
* `Cslib.Circuits.Boolean.FRPUSeed`: finite public-coin seed type for `2 * ⌈log₂ n⌉ + 2 * k`
  steps of FRPU noisy binary search.
* `Cslib.Circuits.Boolean.frpuUniversalProtocol`: explicit finite-seed public-coin FRPU protocol
  for `UniversalRel (Fin n)`.
* `Cslib.Circuits.Boolean.KWURInput`: Alice/Bob input type for the composed KRW relation
  `KW_f ⋄ UR_m`.
* `Cslib.Circuits.Boolean.eirsBlockSplice`: single-flip block-splice map enforcing two-sided KRW
  consistency on every pair `(u, v)`.
* `Cslib.Circuits.Boolean.eirsFailures`: failure count across all valid two-sided-consistent
  single-flip spliced inputs for `f`.

## Main results

* `Cslib.Circuits.Boolean.universalRel_leafCount_lower_bound`: diagonal Cauchy–Schwarz leaf-count
  lower bound `4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n)`.
* `Cslib.Circuits.Boolean.universalRel_hammingOne_lower_bound`: single-flip leaf-count lower bound
  `n * 2 ^ n ≤ 2 ^ n * p.leafCount + hammingOneFailures p`.
* `Cslib.Circuits.Boolean.depth_frpuUniversalProtocol_le`: worst-case depth bound
  `≤ 20 * Nat.clog 2 n + 20 * k` for `frpuUniversalProtocol`.
* `Cslib.Circuits.Boolean.frpuUniversalProtocol_error_le`: per-pair failure bound `≤ 2 ^ (-(k + 1))`
  over uniform `FRPUSeed n k` for `frpuUniversalProtocol`.
* `Cslib.Circuits.Boolean.formulaSize_mul_le_leafCount_add_eirsFailures`: exact error-tolerant
  single-flip `log m` block-splice leaf-count inequality for `KW_f ⋄ UR_m`.
* `Cslib.Circuits.Boolean.seeded_kwUniversalCompose_leaf_lower_bound`: seeded `KW_f ⋄ UR_m` leaf
  lower bound `m * formulaSize f ≤ 2 * L` under error `≤ 2 ^ (-r)` with `2 * 4 ^ (k - 1) ≤ 2 ^ r`.
* `Cslib.Circuits.Boolean.seeded_kwUniversalCompose_error_lower_bound`: seeded `KW_f ⋄ UR_m` error
  lower bound `2 ^ r ≤ 4 * L` for surjective `f` under error `≤ 2 ^ (-r)` with `r ≤ m`.
* `Cslib.Circuits.Boolean.exists_seeded_kwUniversalCompose_protocol`: seeded `KW_f ⋄ UR_m` upper
  bound of depth `≤ formulaDepth f + 20 * Nat.clog 2 m + 20 * r` and error `≤ 2 ^ (-(r + 1))` under
  one-sided KRW consistency `∀ j, u j ≠ v j → x j ≠ y j`.

## References

* [U. Feige, P. Raghavan, D. Peleg, and E. Upfal, *Computing with noisy
  information*][FeigeRaghavanPelegUpfal1994]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [J. Edmonds, R. Impagliazzo, S. Rudich, and J. Sgall, *Communication complexity towards lower
  bounds on circuit depth*][EdmondsImpagliazzoRudichSgall2001]
* [D. Gavinsky, O. Meir, O. Weinstein, and A. Wigderson, *Toward better formula lower bounds: an
  information complexity approach to the KRW composition
  conjecture*][GavinskyMeirWeinsteinWigderson2017]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Communication Finset

/-! ### 1. Distributional lower bounds for `UniversalRel (Fin n)` -/

/-- Count of distinct pairs `(x, y)` (`x ≠ y`) on which `p` outputs a non-differing index. -/
@[expose] def universalRelFailures {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) : ℕ :=
  ((univ ×ˢ univ).filter fun xy : BitString n × BitString n =>
    xy.1 ≠ xy.2 ∧ xy.1 (p.run xy.1 xy.2) = xy.2 (p.run xy.1 xy.2)).card

/-- Count of single-bit-flip pairs `(x, x ⊕ e_j)` on which `p` misses the flipped bit `j`. -/
@[expose] def hammingOneFailures {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) : ℕ :=
  ((univ ×ˢ univ).filter fun xj : BitString n × Fin n =>
    let y := Function.update xj.1 xj.2 (!xj.1 xj.2)
    xj.1 (p.run xj.1 y) = y (p.run xj.1 y)).card

private theorem two_mul_le_sq_add_sq (u v : ℕ) : 2 * u * v ≤ u ^ 2 + v ^ 2 := by
  rcases le_total u v with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : u ^ 2 + (u + d) ^ 2 = 2 * u * (u + d) + d ^ 2 := by ring
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : (v + d) ^ 2 + v ^ 2 = 2 * (v + d) * v + d ^ 2 := by ring
    omega

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
    have hconst : s.card * f a ^ 2 = ∑ _i ∈ s, f a ^ 2 := by simp
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤ s.card * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
      rw [mul_sum, hconst, ← sum_add_distrib]
      exact sum_le_sum fun i _ => two_mul_le_sq_add_sq (f a) (f i)
    have h1 : (f a + ∑ i ∈ s, f i) ^ 2 =
        f a ^ 2 + 2 * f a * ∑ i ∈ s, f i + (∑ i ∈ s, f i) ^ 2 := by ring
    have h2 : (s.card + 1) * (f a ^ 2 + ∑ i ∈ s, f i ^ 2) =
        f a ^ 2 + (s.card * f a ^ 2 + ∑ i ∈ s, f i ^ 2) + s.card * ∑ i ∈ s, f i ^ 2 := by ring
    omega

private theorem sum_leaf_diag_card {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    open Classical in
    ∑ rb : Fin p.leafCount × Bool,
      (univ.filter fun x : BitString n =>
        x ∈ p.leafAlice rb.1 ∧ x ∈ p.leafBob rb.1 ∧ x (p.leafOutput rb.1) = rb.2).card = 2 ^ n := by
  classical
  let D (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun x => x ∈ p.leafAlice r ∧ x ∈ p.leafBob r ∧ x (p.leafOutput r) = b
  have hleaves := p.sum_eq_sum_leaves (fun x y : BitString n => if x = y then (1 : ℕ) else 0)
  have hlhs : (∑ x : BitString n, ∑ y : BitString n, if x = y then (1 : ℕ) else 0) = 2 ^ n := by
    simp
  rw [hlhs] at hleaves
  rw [hleaves, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  have hsplit : (D r true).card + (D r false).card =
      (univ.filter fun x : BitString n => x ∈ p.leafAlice r ∧ x ∈ p.leafBob r).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [D, mem_union, mem_filter, mem_univ, true_and]
      cases x (p.leafOutput r) <;> simp
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [D, mem_filter, mem_univ, true_and] at h1 h2
      rw [h1.2.2] at h2
      exact Bool.noConfusion h2.2.2
  rw [hsplit, card_filter, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hxa : x ∈ p.leafAlice r
  · simp only [hxa, true_and, ↓reduceIte, sum_filter]
    by_cases hxb : x ∈ p.leafBob r
    · rw [Finset.sum_eq_single x]
      · simp [hxb]
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hx
        exact absurd (mem_univ x) hx
    · rw [Finset.sum_eq_zero]
      · simp [hxb]
      · intro y _
        by_cases hxy : x = y
        · subst hxy
          simp [hxb]
        · simp [hxy]
  · simp [hxa]

private theorem sum_leaf_agree_card {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    open Classical in
    ∑ rb : Fin p.leafCount × Bool,
      (univ.filter fun x : BitString n =>
        x ∈ p.leafAlice rb.1 ∧ x (p.leafOutput rb.1) = rb.2).card *
      (univ.filter fun y : BitString n =>
        y ∈ p.leafBob rb.1 ∧ y (p.leafOutput rb.1) = rb.2).card =
      universalRelFailures p + 2 ^ n := by
  classical
  let A (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun x => x ∈ p.leafAlice r ∧ x (p.leafOutput r) = b
  let B (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun y => y ∈ p.leafBob r ∧ y (p.leafOutput r) = b
  have hleaves := p.sum_eq_sum_leaves
    (fun x y : BitString n => if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0)
  have hlhs :
      (∑ x : BitString n, ∑ y : BitString n,
        if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0) =
        universalRelFailures p + 2 ^ n := by
    have htot :
        (∑ x : BitString n, ∑ y : BitString n,
          if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0) =
          ((univ ×ˢ univ).filter fun xy : BitString n × BitString n =>
            xy.1 (p.run xy.1 xy.2) = xy.2 (p.run xy.1 xy.2)).card := by
      rw [card_filter, Finset.univ_product_univ, Fintype.sum_prod_type]
    rw [htot, universalRelFailures]
    have hdiag :
        ((univ ×ˢ univ).filter fun xy : BitString n × BitString n => xy.1 = xy.2).card =
          2 ^ n := by
      rw [Finset.univ_product_univ, card_filter, Fintype.sum_prod_type]
      simp
    rw [← hdiag, ← card_union_of_disjoint]
    · congr 1
      ext ⟨x, y⟩
      simp only [mem_union, mem_filter, mem_product, mem_univ, and_self, true_and]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [hxy]
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [mem_filter, mem_product, mem_univ, and_self, true_and] at h1 h2
      exact h1.1 h2
  rw [← hlhs, hleaves, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  have hrewrite :
      (∑ x with x ∈ p.leafAlice r, ∑ y with y ∈ p.leafBob r,
        if x (p.run x y) = y (p.run x y) then (1 : ℕ) else 0) =
      ∑ x with x ∈ p.leafAlice r, ∑ y with y ∈ p.leafBob r,
        if x (p.leafOutput r) = y (p.leafOutput r) then (1 : ℕ) else 0 :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      rw [p.run_eq_leafOutput (mem_filter.mp hx).2 (mem_filter.mp hy).2]
  rw [hrewrite]
  have hinner (b : Bool) :
      ∑ x ∈ A r b, ∑ y with y ∈ p.leafBob r,
        (if x (p.leafOutput r) = y (p.leafOutput r) then (1 : ℕ) else 0) =
        (A r b).card * (B r b).card := by
    calc
      ∑ x ∈ A r b, ∑ y with y ∈ p.leafBob r,
          (if x (p.leafOutput r) = y (p.leafOutput r) then (1 : ℕ) else 0)
        = ∑ _x ∈ A r b, (B r b).card := by
            refine sum_congr rfl fun x hx => ?_
            have hxb : x (p.leafOutput r) = b := (mem_filter.mp hx).2.2
            simp only [hxb, B, card_filter, sum_filter]
            refine sum_congr rfl fun y _ => ?_
            by_cases hyb : y ∈ p.leafBob r
            · by_cases hy : y (p.leafOutput r) = b
              · simp [hyb, hy]
              · simp [hyb, hy, Ne.symm hy]
            · simp [hyb]
      _ = (A r b).card * (B r b).card := by simp
  have hA_part :
      (univ.filter fun x : BitString n => x ∈ p.leafAlice r) = A r true ∪ A r false := by
    ext x
    simp only [A, mem_union, mem_filter, mem_univ, true_and]
    cases x (p.leafOutput r) <;> simp
  have hA_disj : Disjoint (A r true) (A r false) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [A, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  rw [hA_part, sum_union hA_disj, hinner true, hinner false]

/-- **Diagonal Cauchy–Schwarz distributional lower bound for `UniversalRel (Fin n)`** (attained with
equality on every `1`-leaf protocol for `n ≥ 1`):
`4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n)`. -/
theorem universalRel_leafCount_lower_bound {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    4 ^ n ≤ 2 * p.leafCount * (universalRelFailures p + 2 ^ n) := by
  classical
  let A (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun x => x ∈ p.leafAlice r ∧ x (p.leafOutput r) = b
  let B (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun y => y ∈ p.leafBob r ∧ y (p.leafOutput r) = b
  let D (r : Fin p.leafCount) (b : Bool) : Finset (BitString n) :=
    univ.filter fun x => x ∈ p.leafAlice r ∧ x ∈ p.leafBob r ∧ x (p.leafOutput r) = b
  have hD_le : ∀ rb : Fin p.leafCount × Bool,
      (D rb.1 rb.2).card ^ 2 ≤ (A rb.1 rb.2).card * (B rb.1 rb.2).card := by
    rintro ⟨r, b⟩
    have hDA : D r b ⊆ A r b := fun x hx => by
      simp only [D, A, mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    have hDB : D r b ⊆ B r b := fun x hx => by
      simp only [D, B, mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.2.1, hx.2.2⟩
    rw [sq]
    exact Nat.mul_le_mul (card_le_card hDA) (card_le_card hDB)
  have hcs := sq_sum_le_card_mul_sum_sq (univ : Finset (Fin p.leafCount × Bool))
    (fun rb => (D rb.1 rb.2).card)
  have hD_sum : ∑ rb : Fin p.leafCount × Bool, (D rb.1 rb.2).card = 2 ^ n := sum_leaf_diag_card p
  have hAB_sum :
      ∑ rb : Fin p.leafCount × Bool, (A rb.1 rb.2).card * (B rb.1 rb.2).card =
        universalRelFailures p + 2 ^ n := sum_leaf_agree_card p
  rw [hD_sum, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcs
  have h4n : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  calc
    4 ^ n = (2 ^ n) ^ 2 := h4n
    _ ≤ p.leafCount * 2 * ∑ rb : Fin p.leafCount × Bool, (D rb.1 rb.2).card ^ 2 := hcs
    _ ≤ p.leafCount * 2 * ∑ rb : Fin p.leafCount × Bool, (A rb.1 rb.2).card * (B rb.1 rb.2).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun rb _ => hD_le rb)
    _ = 2 * p.leafCount * (universalRelFailures p + 2 ^ n) := by
      rw [hAB_sum, Nat.mul_comm p.leafCount 2]

/-- **Single-flip distributional leaf-count lower bound for `UniversalRel (Fin n)`** (attained with
equality on every `1`-leaf protocol for `n ≥ 1`, and implying
`n * 2 ^ n ≤ 2 ^ n * 2 ^ p.depth + hammingOneFailures p` via `Protocol.leafCount_le_two_pow_depth`):
`n * 2 ^ n ≤ 2 ^ n * p.leafCount + hammingOneFailures p`. -/
theorem universalRel_hammingOne_lower_bound {n : ℕ}
    (p : Protocol (BitString n) (BitString n) (Fin n)) :
    n * 2 ^ n ≤ 2 ^ n * p.leafCount + hammingOneFailures p := by
  let good : Finset (BitString n × Fin n) :=
    (univ ×ˢ univ).filter fun xj =>
      let y := Function.update xj.1 xj.2 (!xj.1 xj.2)
      xj.1 (p.run xj.1 y) ≠ y (p.run xj.1 y)
  have htot : good.card + hammingOneFailures p = n * 2 ^ n := by
    rw [hammingOneFailures, ← card_union_of_disjoint]
    · have hunion :
          good ∪ ((univ ×ˢ univ).filter fun xj : BitString n × Fin n =>
            let y := Function.update xj.1 xj.2 (!xj.1 xj.2)
            xj.1 (p.run xj.1 y) = y (p.run xj.1 y)) = univ ×ˢ univ := by
        ext ⟨x, j⟩
        simp only [good, mem_union, mem_filter, mem_product, mem_univ, and_self, true_and]
        exact iff_true_intro (em' _)
      rw [hunion, card_product, card_univ, card_univ, BitString.card, Fintype.card_fin, mul_comm]
    · rw [Finset.disjoint_left]
      intro xj h1 h2
      simp only [good, mem_filter, mem_product, mem_univ, and_self, true_and] at h1 h2
      exact h1 h2
  have hgood_le : good.card ≤ 2 ^ n * p.leafCount := by
    have hsplit :
        good.card = ∑ x : BitString n, (univ.filter fun j : Fin n =>
          let y := Function.update x j (!x j)
          x (p.run x y) ≠ y (p.run x y)).card := by
      simp only [good, Finset.univ_product_univ, card_filter, Fintype.sum_prod_type]
    rw [hsplit]
    calc
      ∑ x : BitString n, (univ.filter fun j : Fin n =>
          let y := Function.update x j (!x j)
          x (p.run x y) ≠ y (p.run x y)).card
        ≤ ∑ _x : BitString n, p.leafCount := by
            refine sum_le_sum fun x _ => ?_
            have hsub : (univ.filter fun j : Fin n =>
                let y := Function.update x j (!x j)
                x (p.run x y) ≠ y (p.run x y)) ⊆
                univ.image p.leafOutput := by
              intro j hj
              simp only [mem_filter, mem_univ, true_and] at hj
              let y := Function.update x j (!x j)
              have hrun_eq : p.run x y = j := by
                by_contra hne
                have hy : y (p.run x y) = x (p.run x y) :=
                  Function.update_of_ne hne (!x j) x
                exact hj hy.symm
              refine mem_image.mpr ⟨p.leaf x y, mem_univ _, ?_⟩
              rw [← p.run_eq_leafOutput_leaf x y, hrun_eq]
            calc
              (univ.filter fun j : Fin n =>
                  let y := Function.update x j (!x j)
                  x (p.run x y) ≠ y (p.run x y)).card
                ≤ (univ.image p.leafOutput).card := card_le_card hsub
              _ ≤ (univ : Finset (Fin p.leafCount)).card := card_image_le
              _ = p.leafCount := by simp
      _ = 2 ^ n * p.leafCount := by simp
  omega

/-! ### 2. Seeded public-coin `FRPU` noisy binary search for `UniversalRel (Fin n)` -/

/-- Finite public-coin seed type for `2 * ⌈log₂ n⌉ + 2 * k` steps of FRPU noisy binary search. -/
abbrev FRPUSeed (n k : ℕ) : Type :=
  Fin (2 * Nat.clog 2 n + 2 * k) → (Fin 4 → BitString (2 ^ Nat.clog 2 n)) ×
    (Fin 4 → BitString (2 ^ Nat.clog 2 n))

/-- Single `4`-bit masked `𝔽₂`-parity equality check on `[lo, lo + len)` (`5` bits total). -/
private def parityCheck4 {n : ℕ} (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n))
    (lo len : ℕ) (kEq kNe : Protocol (BitString n) (BitString n) (Fin n)) :
    Protocol (BitString n) (BitString n) (Fin n) :=
  let hash (z : BitString n) : BitString 4 := fun b =>
    (univ.filter fun j : Fin (2 ^ Nat.clog 2 n) =>
      lo ≤ j.val ∧ j.val < lo + len ∧ masks b j = true ∧
        (if h : j.val < n then z ⟨j.val, h⟩ else false) = true).card % 2 == 1
  Protocol.aliceSend 4 hash fun hA =>
    .bob (fun y => decide (hash y = hA)) kNe kEq

/-- Recursive `rem`-step FRPU noisy binary-search tree walk with confirmation counter `conf`. -/
private def frpuWalk (n k : ℕ) (hn : 1 ≤ n) (seed : FRPUSeed n k) :
    (rem : ℕ) → (rem ≤ 2 * Nat.clog 2 n + 2 * k) → (lvl idx conf : ℕ) →
      Protocol (BitString n) (BitString n) (Fin n)
  | 0, _, _, idx, _ => .output ⟨idx % n, Nat.mod_lt _ hn⟩
  | r + 1, hr, lvl, idx, conf =>
    let t := Nat.clog 2 n
    let step : Fin (2 * t + 2 * k) := ⟨2 * t + 2 * k - (r + 1), by omega⟩
    let len := 2 ^ (t - lvl)
    let lo := idx * len
    let back :=
      if 0 < conf then frpuWalk n k hn seed r (by omega) t idx (conf - 1)
      else if 0 < lvl then frpuWalk n k hn seed r (by omega) (lvl - 1) (idx / 2) 0
      else frpuWalk n k hn seed r (by omega) 0 0 0
    let forward :=
      if lvl ≥ t then frpuWalk n k hn seed r (by omega) t idx (conf + 1)
      else
        parityCheck4 (seed step).2 lo (len / 2)
          (frpuWalk n k hn seed r (by omega) (lvl + 1) (2 * idx + 1) 0)
          (frpuWalk n k hn seed r (by omega) (lvl + 1) (2 * idx) 0)
    parityCheck4 (seed step).1 lo len back forward

/-- **Explicit finite-seed public-coin FRPU noisy binary-search protocol** for
`UniversalRel (Fin n)` (Feige, Raghavan, Peleg, and Upfal, 1994), achieving depth
`≤ 20 * Nat.clog 2 n + 20 * k` (`depth_frpuUniversalProtocol_le`) and per-pair error
`≤ 2 ^ (-(k + 1))` (`frpuUniversalProtocol_error_le`). -/
def frpuUniversalProtocol (n k : ℕ) (hn : 1 ≤ n) (seed : FRPUSeed n k) :
    Protocol (BitString n) (BitString n) (Fin n) :=
  frpuWalk n k hn seed (2 * Nat.clog 2 n + 2 * k) le_rfl 0 0 0

private def padBit {n : ℕ} (z : BitString n) (j : Fin (2 ^ Nat.clog 2 n)) : Bool :=
  if h : j.val < n then z ⟨j.val, h⟩ else false

private def parityHash1 {n : ℕ} (m : BitString (2 ^ Nat.clog 2 n))
    (lo len : ℕ) (z : BitString n) : Bool :=
  (univ.filter fun j : Fin (2 ^ Nat.clog 2 n) =>
    lo ≤ j.val ∧ j.val < lo + len ∧ m j = true ∧ padBit z j = true).card % 2 == 1

private def parityHash4 {n : ℕ} (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n))
    (lo len : ℕ) (z : BitString n) : BitString 4 :=
  fun b => parityHash1 (masks b) lo len z

private theorem depth_parityCheck4_le {n : ℕ}
    (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ)
    (kEq kNe : Protocol (BitString n) (BitString n) (Fin n)) :
    (parityCheck4 masks lo len kEq kNe).depth ≤ max kEq.depth kNe.depth + 5 := by
  change (Protocol.aliceSend 4 (parityHash4 masks lo len) fun hA =>
    Protocol.bob (fun y => decide (parityHash4 masks lo len y = hA)) kNe kEq).depth ≤ _
  have h := Protocol.depth_aliceSend_le (d := max kNe.depth kEq.depth + 1)
    (msg := parityHash4 masks lo len)
    (cont := fun hA =>
      Protocol.bob (fun y => decide (parityHash4 masks lo len y = hA)) kNe kEq)
    (fun _ => by simp)
  omega

private theorem depth_frpuWalk_le {n k : ℕ} (hn : 1 ≤ n) (seed : FRPUSeed n k) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * Nat.clog 2 n + 2 * k) (lvl idx conf : ℕ),
      (frpuWalk n k hn seed rem hr lvl idx conf).depth ≤ 10 * rem
  | 0, _, _, _, _ => by simp [frpuWalk]
  | r + 1, hr, lvl, idx, conf => by
    unfold frpuWalk
    dsimp only
    have hback :
        (if 0 < conf then frpuWalk n k hn seed r (by omega) (Nat.clog 2 n) idx (conf - 1)
          else if 0 < lvl then frpuWalk n k hn seed r (by omega) (lvl - 1) (idx / 2) 0
          else frpuWalk n k hn seed r (by omega) 0 0 0).depth ≤ 10 * r := by
      split_ifs <;> exact depth_frpuWalk_le hn seed r (by omega) _ _ _
    have hfwd :
        (if lvl ≥ Nat.clog 2 n then
            frpuWalk n k hn seed r (by omega) (Nat.clog 2 n) idx (conf + 1)
          else
            parityCheck4
              (seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩).2
              (idx * 2 ^ (Nat.clog 2 n - lvl))
              (2 ^ (Nat.clog 2 n - lvl) / 2)
              (frpuWalk n k hn seed r (by omega) (lvl + 1) (2 * idx + 1) 0)
              (frpuWalk n k hn seed r (by omega) (lvl + 1) (2 * idx) 0)).depth ≤
          10 * r + 5 := by
      split_ifs with hlt
      · exact (depth_frpuWalk_le hn seed r (by omega) _ _ _).trans (by omega)
      · have h1 := depth_frpuWalk_le hn seed r (by omega) (lvl + 1) (2 * idx + 1) 0
        have h2 := depth_frpuWalk_le hn seed r (by omega) (lvl + 1) (2 * idx) 0
        have h3 := depth_parityCheck4_le
          (seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩).2
          (idx * 2 ^ (Nat.clog 2 n - lvl))
          (2 ^ (Nat.clog 2 n - lvl) / 2)
          (frpuWalk n k hn seed r (by omega) (lvl + 1) (2 * idx + 1) 0)
          (frpuWalk n k hn seed r (by omega) (lvl + 1) (2 * idx) 0)
        omega
    refine (depth_parityCheck4_le _ _ _ _ _).trans ?_
    omega

private theorem run_parityCheck4 {n : ℕ}
    (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ)
    (kEq kNe : Protocol (BitString n) (BitString n) (Fin n)) (x y : BitString n) :
    (parityCheck4 masks lo len kEq kNe).run x y =
      if parityHash4 masks lo len x = parityHash4 masks lo len y then
        kEq.run x y
      else
        kNe.run x y := by
  change (Protocol.aliceSend 4 (parityHash4 masks lo len) fun hA =>
    Protocol.bob (fun y => decide (parityHash4 masks lo len y = hA)) kNe kEq).run x y = _
  rw [Protocol.run_aliceSend, Protocol.run_bob]
  by_cases h : parityHash4 masks lo len x = parityHash4 masks lo len y
  · simp [h]
  · simp [h, Ne.symm h]

private def intervalDiffers {n : ℕ} (x y : BitString n) (lo len : ℕ) : Prop :=
  ∃ j : Fin (2 ^ Nat.clog 2 n), lo ≤ j.val ∧ j.val < lo + len ∧ padBit x j ≠ padBit y j

private instance instDecidableIntervalDiffers {n : ℕ} (x y : BitString n) (lo len : ℕ) :
    Decidable (intervalDiffers x y lo len) :=
  Fintype.decidableExistsFintype

private theorem parityHash4_eq_of_not_intervalDiffers {n : ℕ}
    (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ)
    {x y : BitString n} (h : ¬ intervalDiffers x y lo len) :
    parityHash4 masks lo len x = parityHash4 masks lo len y := by
  funext b
  simp only [parityHash4, parityHash1]
  congr 3
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> intro hj
  · have hxy : padBit x j = padBit y j := by
      by_contra hne
      exact h ⟨j, hj.1, hj.2.1, hne⟩
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hxy ▸ hj.2.2.2⟩
  · have hxy : padBit x j = padBit y j := by
      by_contra hne
      exact h ⟨j, hj.1, hj.2.1, hne⟩
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hxy.symm ▸ hj.2.2.2⟩

private theorem parityHash1_update_of_padBit_false {n : ℕ}
    (m : BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ) (z : BitString n)
    {j₀ : Fin (2 ^ Nat.clog 2 n)} (hz : padBit z j₀ = false) :
    parityHash1 (Function.update m j₀ (!m j₀)) lo len z = parityHash1 m lo len z := by
  simp only [parityHash1]
  congr 3
  ext j
  simp only [mem_filter, mem_univ, true_and]
  by_cases hj : j = j₀
  · subst hj
    simp [hz]
  · simp [Function.update_of_ne hj]

private theorem parityHash1_update_of_padBit_true {n : ℕ}
    (m : BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ) (z : BitString n)
    {j₀ : Fin (2 ^ Nat.clog 2 n)} (hlo : lo ≤ j₀.val) (hhi : j₀.val < lo + len)
    (hz : padBit z j₀ = true) :
    parityHash1 (Function.update m j₀ (!m j₀)) lo len z = !(parityHash1 m lo len z) := by
  let S (m' : BitString (2 ^ Nat.clog 2 n)) : Finset (Fin (2 ^ Nat.clog 2 n)) :=
    univ.filter fun j => lo ≤ j.val ∧ j.val < lo + len ∧ m' j = true ∧ padBit z j = true
  have hflip : ∀ c : ℕ, ((c + 1) % 2 == 1) = !(c % 2 == 1) := by
    intro c
    have hc : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
    rcases hc with h | h <;> simp [Nat.add_mod, h]
  cases hm : m j₀
  · have hnot : j₀ ∉ S m := by
      simp [S, hm]
    have hins : S (Function.update m j₀ (!false)) = insert j₀ (S m) := by
      ext j
      simp only [S, mem_insert, mem_filter, mem_univ, true_and]
      by_cases hj : j = j₀
      · subst hj
        simp [hlo, hhi, hm, hz]
      · simp [hj]
    change ((S (Function.update m j₀ (!false))).card % 2 == 1) = !((S m).card % 2 == 1)
    rw [hins, card_insert_of_notMem hnot, hflip]
  · have hnot : j₀ ∉ S (Function.update m j₀ (!true)) := by
      simp [S]
    have hins : S m = insert j₀ (S (Function.update m j₀ (!true))) := by
      ext j
      simp only [S, mem_insert, mem_filter, mem_univ, true_and]
      by_cases hj : j = j₀
      · subst hj
        simp [hlo, hhi, hm, hz]
      · simp [hj]
    change ((S (Function.update m j₀ (!true))).card % 2 == 1) = !((S m).card % 2 == 1)
    rw [hins, card_insert_of_notMem hnot, hflip, Bool.not_not]

private theorem two_mul_card_parityHash1_eq {n : ℕ} (lo len : ℕ)
    {x y : BitString n} (hdiff : intervalDiffers x y lo len) :
    2 * (univ.filter fun m : BitString (2 ^ Nat.clog 2 n) =>
      parityHash1 m lo len x = parityHash1 m lo len y).card =
      Fintype.card (BitString (2 ^ Nat.clog 2 n)) := by
  obtain ⟨j₀, hlo, hhi, hne⟩ := hdiff
  let flip (m : BitString (2 ^ Nat.clog 2 n)) : BitString (2 ^ Nat.clog 2 n) :=
    Function.update m j₀ (!m j₀)
  have hflip_invol : ∀ m, flip (flip m) = m := by
    intro m
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp [flip]
    · simp [flip, Function.update_of_ne hj]
  have hflip_iff : ∀ m,
      (parityHash1 (flip m) lo len x = parityHash1 (flip m) lo len y) ↔
        parityHash1 m lo len x ≠ parityHash1 m lo len y := by
    intro m
    cases hx : padBit x j₀ <;> cases hy : padBit y j₀
    · exact absurd (hx.trans hy.symm) hne
    · rw [parityHash1_update_of_padBit_false m lo len x hx,
        parityHash1_update_of_padBit_true m lo len y hlo hhi hy]
      cases parityHash1 m lo len x <;> cases parityHash1 m lo len y <;> decide
    · rw [parityHash1_update_of_padBit_true m lo len x hlo hhi hx,
        parityHash1_update_of_padBit_false m lo len y hy]
      cases parityHash1 m lo len x <;> cases parityHash1 m lo len y <;> decide
    · exact absurd (hx.trans hy.symm) hne
  let S_eq := univ.filter fun m : BitString (2 ^ Nat.clog 2 n) =>
    parityHash1 m lo len x = parityHash1 m lo len y
  let S_ne := univ.filter fun m : BitString (2 ^ Nat.clog 2 n) =>
    parityHash1 m lo len x ≠ parityHash1 m lo len y
  have hcard_eq : S_eq.card = S_ne.card := by
    refine Finset.card_bij (fun m _ => flip m) ?_ ?_ ?_
    · intro m hm
      simp only [S_eq, S_ne, mem_filter, mem_univ, true_and] at hm ⊢
      intro hcontra
      exact ((hflip_iff m).mp hcontra) hm
    · intro m₁ _ m₂ _ h
      have := congrArg flip h
      simpa only [hflip_invol] using this
    · intro m hm
      refine ⟨flip m, ?_, hflip_invol m⟩
      simp only [S_eq, S_ne, mem_filter, mem_univ, true_and] at hm ⊢
      exact (hflip_iff m).mpr hm
  have hsum : S_eq.card + S_ne.card = Fintype.card (BitString (2 ^ Nat.clog 2 n)) := by
    rw [← card_union_of_disjoint]
    · have hunion : S_eq ∪ S_ne = univ := by
        ext m
        simp only [S_eq, S_ne, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact em _
      rw [hunion, card_univ]
    · rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [S_eq, S_ne, mem_filter, mem_univ, true_and] at h1 h2
      exact h2 h1
  change 2 * S_eq.card = _
  omega

private theorem sixteen_mul_card_parityHash4_eq {n : ℕ} (lo len : ℕ)
    {x y : BitString n} (hdiff : intervalDiffers x y lo len) :
    16 * (univ.filter fun masks : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
      parityHash4 masks lo len x = parityHash4 masks lo len y).card =
      Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n)) := by
  let S1 := univ.filter fun m : BitString (2 ^ Nat.clog 2 n) =>
    parityHash1 m lo len x = parityHash1 m lo len y
  have hpi :
      (univ.filter fun masks : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
        parityHash4 masks lo len x = parityHash4 masks lo len y) =
        Fintype.piFinset (fun _ : Fin 4 => S1) := by
    ext masks
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S1, parityHash4, funext_iff]
  rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have h1 := two_mul_card_parityHash1_eq lo len hdiff
  rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
  calc
    16 * S1.card ^ 4 = (2 * S1.card) ^ 4 := by ring
    _ = Fintype.card (BitString (2 ^ Nat.clog 2 n)) ^ 4 := by rw [h1]

private structure FRPUState where
  lvl : ℕ
  idx : ℕ
  conf : ℕ

private abbrev FRPUStepSeed (t : ℕ) : Type :=
  (Fin 4 → BitString (2 ^ t)) × (Fin 4 → BitString (2 ^ t))

private def FRPUState.Valid (t T rem : ℕ) (st : FRPUState) : Prop :=
  st.lvl ≤ t ∧ st.idx < 2 ^ st.lvl ∧ (0 < st.conf → st.lvl = t) ∧
    st.lvl + st.conf + rem ≤ T

private def FRPUState.good {n : ℕ} (x y : BitString n) (st : FRPUState) : Prop :=
  intervalDiffers x y (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl))

private instance instDecidableFRPUStateGood {n : ℕ} (x y : BitString n) (st : FRPUState) :
    Decidable (st.good x y) :=
  instDecidableIntervalDiffers x y _ _

private def frpuStep {n : ℕ} (x y : BitString n)
    (u : FRPUStepSeed (Nat.clog 2 n)) (st : FRPUState) : FRPUState :=
  let t := Nat.clog 2 n
  let len := 2 ^ (t - st.lvl)
  let lo := st.idx * len
  if parityHash4 u.1 lo len x = parityHash4 u.1 lo len y then
    if 0 < st.conf then ⟨t, st.idx, st.conf - 1⟩
    else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
    else ⟨0, 0, 0⟩
  else if st.lvl ≥ t then
    ⟨t, st.idx, st.conf + 1⟩
  else if parityHash4 u.2 lo (len / 2) x = parityHash4 u.2 lo (len / 2) y then
    ⟨st.lvl + 1, 2 * st.idx + 1, 0⟩
  else
    ⟨st.lvl + 1, 2 * st.idx, 0⟩

private def frpuFinalState {n : ℕ} (x y : BitString n) :
    (rem : ℕ) → (Fin rem → FRPUStepSeed (Nat.clog 2 n)) → FRPUState → FRPUState
  | 0, _, st => st
  | r + 1, s, st => frpuFinalState x y r (Fin.tail s) (frpuStep x y (s 0) st)

private theorem run_frpuWalk_eq_finalState {n k : ℕ} (hn : 1 ≤ n)
    (seed : FRPUSeed n k) (x y : BitString n) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * Nat.clog 2 n + 2 * k) (st : FRPUState),
      (frpuWalk n k hn seed rem hr st.lvl st.idx st.conf).run x y =
        ⟨(frpuFinalState x y rem
            (fun j => seed ⟨2 * Nat.clog 2 n + 2 * k - rem + j.val, by omega⟩) st).idx % n,
          Nat.mod_lt _ hn⟩
  | 0, _, st => rfl
  | r + 1, hr, st => by
    unfold frpuWalk
    dsimp only
    rw [run_parityCheck4]
    have htail :
        Fin.tail (fun j : Fin (r + 1) =>
          seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1) + j.val, by omega⟩) =
        fun j : Fin r =>
          seed ⟨2 * Nat.clog 2 n + 2 * k - r + j.val, by omega⟩ := by
      funext j
      simp only [Fin.tail, Fin.val_succ]
      congr 1
      ext
      dsimp only
      omega
    have h0 :
        (fun j : Fin (r + 1) =>
          seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1) + j.val, by omega⟩) 0 =
        seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩ := rfl
    by_cases h1 :
        parityHash4 (seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩).1
          (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl)) x =
        parityHash4 (seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩).1
          (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl)) y
    · simp only [h1, ↓reduceIte, frpuFinalState, htail, h0, frpuStep]
      by_cases hc : 0 < st.conf
      · simp only [hc, ↓reduceIte]
        exact run_frpuWalk_eq_finalState hn seed x y r (by omega)
          ⟨Nat.clog 2 n, st.idx, st.conf - 1⟩
      · simp only [hc, ↓reduceIte]
        by_cases hpos : 0 < st.lvl
        · simp only [hpos, ↓reduceIte]
          exact run_frpuWalk_eq_finalState hn seed x y r (by omega)
            ⟨st.lvl - 1, st.idx / 2, 0⟩
        · simp only [hpos, ↓reduceIte]
          exact run_frpuWalk_eq_finalState hn seed x y r (by omega) ⟨0, 0, 0⟩
    · simp only [h1, ↓reduceIte, frpuFinalState, htail, h0, frpuStep]
      by_cases hge : st.lvl ≥ Nat.clog 2 n
      · simp only [hge, ↓reduceIte]
        exact run_frpuWalk_eq_finalState hn seed x y r (by omega)
          ⟨Nat.clog 2 n, st.idx, st.conf + 1⟩
      · simp only [hge, ↓reduceIte, run_parityCheck4]
        by_cases h2 :
            parityHash4 (seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩).2
              (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl) / 2) x =
            parityHash4 (seed ⟨2 * Nat.clog 2 n + 2 * k - (r + 1), by omega⟩).2
              (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl) / 2) y
        · simp only [h2, ↓reduceIte]
          exact run_frpuWalk_eq_finalState hn seed x y r (by omega)
            ⟨st.lvl + 1, 2 * st.idx + 1, 0⟩
        · simp only [h2, ↓reduceIte]
          exact run_frpuWalk_eq_finalState hn seed x y r (by omega)
            ⟨st.lvl + 1, 2 * st.idx, 0⟩

private theorem frpuStep_valid {n T r : ℕ} {x y : BitString n}
    (u : FRPUStepSeed (Nat.clog 2 n)) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) :
    (frpuStep x y u st).Valid (Nat.clog 2 n) T r := by
  obtain ⟨hlvl, hidx, hconf, hsum⟩ := hv
  unfold frpuStep
  dsimp only
  by_cases h1 :
      parityHash4 u.1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl)) x =
      parityHash4 u.1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl)) y
  · simp only [h1, ↓reduceIte]
    by_cases hc : 0 < st.conf
    · simp only [hc, ↓reduceIte, FRPUState.Valid]
      have ht := hconf hc
      refine ⟨le_rfl, ?_, fun _ => trivial, by omega⟩
      rwa [← ht]
    · simp only [hc, ↓reduceIte]
      by_cases hpos : 0 < st.lvl
      · simp only [hpos, ↓reduceIte, FRPUState.Valid]
        refine ⟨by omega, ?_, fun h => absurd h (Nat.lt_irrefl 0), by omega⟩
        have hpow : 2 ^ st.lvl = 2 * 2 ^ (st.lvl - 1) := by
          have : st.lvl = (st.lvl - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        omega
      · simp only [hpos, ↓reduceIte, FRPUState.Valid]
        exact ⟨Nat.zero_le _, by simp, fun h => absurd h (Nat.lt_irrefl 0), by omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases hge : st.lvl ≥ Nat.clog 2 n
    · simp only [hge, ↓reduceIte, FRPUState.Valid]
      have ht : st.lvl = Nat.clog 2 n := by omega
      refine ⟨le_rfl, ?_, fun _ => trivial, by omega⟩
      rwa [← ht]
    · simp only [hge, ↓reduceIte]
      have hc0 : st.conf = 0 := by
        by_contra hne
        exact hge (le_of_eq (hconf (Nat.pos_of_ne_zero hne)).symm)
      by_cases h2 :
          parityHash4 u.2 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
            (2 ^ (Nat.clog 2 n - st.lvl) / 2) x =
          parityHash4 u.2 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
            (2 ^ (Nat.clog 2 n - st.lvl) / 2) y <;>
        · simp only [h2, ↓reduceIte, FRPUState.Valid]
          refine ⟨by omega, ?_, fun h => absurd h (Nat.lt_irrefl 0), by omega⟩
          rw [pow_succ, mul_comm]
          omega

private def deepestGood {n : ℕ} (x y : BitString n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | lvl + 1, idx =>
    if intervalDiffers x y (idx * 2 ^ (Nat.clog 2 n - (lvl + 1)))
        (2 ^ (Nat.clog 2 n - (lvl + 1))) then
      lvl + 1
    else
      deepestGood x y lvl (idx / 2)

private theorem deepestGood_le {n : ℕ} (x y : BitString n) :
    ∀ lvl idx, deepestGood x y lvl idx ≤ lvl
  | 0, _ => le_rfl
  | lvl + 1, idx => by
    unfold deepestGood
    split_ifs
    · exact le_rfl
    · exact (deepestGood_le x y lvl (idx / 2)).trans (Nat.le_succ _)

private theorem deepestGood_eq_of_good {n : ℕ} {x y : BitString n} {st : FRPUState}
    (hg : st.good x y) : deepestGood x y st.lvl st.idx = st.lvl := by
  cases h : st.lvl with
  | zero => rfl
  | succ l =>
    unfold deepestGood
    have hg' : intervalDiffers x y (st.idx * 2 ^ (Nat.clog 2 n - (l + 1)))
        (2 ^ (Nat.clog 2 n - (l + 1))) := by
      simpa only [FRPUState.good, h] using hg
    simp [hg']

private theorem root_good_of_ne {n : ℕ} {x y : BitString n} (hne : x ≠ y) :
    (FRPUState.mk 0 0 0).good x y := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, by simp, ?_, ?_⟩
  · simp [lt_of_lt_of_le i.isLt hle]
  · simp [padBit, i.isLt, hi]

private theorem parent_good_of_good {n : ℕ} {x y : BitString n} {lvl idx : ℕ}
    (hlvl : lvl ≤ Nat.clog 2 n) (hpos : 0 < lvl)
    (hg : intervalDiffers x y (idx * 2 ^ (Nat.clog 2 n - lvl)) (2 ^ (Nat.clog 2 n - lvl))) :
    intervalDiffers x y
      ((idx / 2) * 2 ^ (Nat.clog 2 n - (lvl - 1))) (2 ^ (Nat.clog 2 n - (lvl - 1))) := by
  obtain ⟨j, hlo, hhi, hne⟩ := hg
  have hpow : 2 ^ (Nat.clog 2 n - (lvl - 1)) = 2 * 2 ^ (Nat.clog 2 n - lvl) := by
    have : Nat.clog 2 n - (lvl - 1) = (Nat.clog 2 n - lvl) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  refine ⟨j, ?_, ?_, hne⟩
  · rw [hpow, ← mul_assoc]
    have h1 : (idx / 2) * 2 ≤ idx := Nat.div_mul_le_self idx 2
    exact (Nat.mul_le_mul_right _ h1).trans hlo
  · rw [hpow]
    have h2 : idx + 1 ≤ (idx / 2 + 1) * 2 := by omega
    have h3 : idx * 2 ^ (Nat.clog 2 n - lvl) + 2 ^ (Nat.clog 2 n - lvl) =
        (idx + 1) * 2 ^ (Nat.clog 2 n - lvl) := by ring
    have h4 : (idx / 2) * (2 * 2 ^ (Nat.clog 2 n - lvl)) + 2 * 2 ^ (Nat.clog 2 n - lvl) =
        (idx / 2 + 1) * 2 * 2 ^ (Nat.clog 2 n - lvl) := by ring
    rw [h3] at hhi
    rw [h4]
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ h2)

private theorem right_child_good_of_left_bad {n : ℕ} {x y : BitString n} {lvl idx : ℕ}
    (hlt : lvl < Nat.clog 2 n)
    (hg : intervalDiffers x y (idx * 2 ^ (Nat.clog 2 n - lvl)) (2 ^ (Nat.clog 2 n - lvl)))
    (hleft : ¬ intervalDiffers x y
      ((2 * idx) * 2 ^ (Nat.clog 2 n - (lvl + 1))) (2 ^ (Nat.clog 2 n - (lvl + 1)))) :
    intervalDiffers x y
      ((2 * idx + 1) * 2 ^ (Nat.clog 2 n - (lvl + 1))) (2 ^ (Nat.clog 2 n - (lvl + 1))) := by
  obtain ⟨j, hlo, hhi, hne⟩ := hg
  have hpow : 2 ^ (Nat.clog 2 n - lvl) = 2 * 2 ^ (Nat.clog 2 n - (lvl + 1)) := by
    have : Nat.clog 2 n - lvl = (Nat.clog 2 n - (lvl + 1)) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  set half := 2 ^ (Nat.clog 2 n - (lvl + 1))
  rw [hpow] at hlo hhi
  have hge : (2 * idx + 1) * half ≤ j.val := by
    by_contra hlt'
    apply hleft
    refine ⟨j, ?_, ?_, hne⟩
    · have : 2 * idx * half = idx * (2 * half) := by ring
      omega
    · have : 2 * idx * half + half = (2 * idx + 1) * half := by ring
      omega
  refine ⟨j, hge, ?_, hne⟩
  have : (2 * idx + 1) * half + half = idx * (2 * half) + 2 * half := by ring
  omega

private def frpuDeficit {n : ℕ} (T : ℕ) (x y : BitString n) (st : FRPUState) : ℕ :=
  if st.good x y then
    T - st.lvl - st.conf
  else
    T - 2 * deepestGood x y st.lvl st.idx + st.lvl + st.conf

private theorem bad_lvl_pos_and_deepestGood_step {n : ℕ} {x y : BitString n}
    (hne : x ≠ y) {st : FRPUState} (hidx : st.idx < 2 ^ st.lvl) (hbad : ¬ st.good x y) :
    0 < st.lvl ∧ deepestGood x y st.lvl st.idx = deepestGood x y (st.lvl - 1) (st.idx / 2) := by
  have hpos : 0 < st.lvl := by
    by_contra h0
    have hl0 : st.lvl = 0 := by omega
    have hi0 : st.idx = 0 := by rw [hl0, pow_zero] at hidx; omega
    apply hbad
    simpa only [FRPUState.good, hl0, hi0] using root_good_of_ne hne
  refine ⟨hpos, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, st.lvl = l + 1 := ⟨st.lvl - 1, by omega⟩
  have hbad' : ¬ intervalDiffers x y (st.idx * 2 ^ (Nat.clog 2 n - (l + 1)))
      (2 ^ (Nat.clog 2 n - (l + 1))) := by
    simpa only [FRPUState.good, hl] using hbad
  simp only [hl, Nat.add_sub_cancel, deepestGood, hbad', ↓reduceIte]

private theorem frpuDeficit_pos {n T r : ℕ} {x y : BitString n} (hne : x ≠ y)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) :
    1 ≤ frpuDeficit T x y st := by
  obtain ⟨hlvl, hidx, _, hsum⟩ := hv
  unfold frpuDeficit
  split_ifs with hg
  · omega
  · have hpos := (bad_lvl_pos_and_deepestGood_step hne hidx hg).1
    have hdg : deepestGood x y st.lvl st.idx ≤ st.lvl := deepestGood_le x y st.lvl st.idx
    omega

private theorem frpuDeficit_back_of_good {n T r : ℕ} {x y : BitString n} (hne : x ≠ y)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y) :
    frpuDeficit T x y
      (if 0 < st.conf then ⟨Nat.clog 2 n, st.idx, st.conf - 1⟩
       else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
       else ⟨0, 0, 0⟩) ≤ frpuDeficit T x y st + 1 := by
  obtain ⟨hlvl, _, hconf, hsum⟩ := hv
  split_ifs with hc hpos
  · have ht : st.lvl = Nat.clog 2 n := hconf hc
    have hg' : (FRPUState.mk (Nat.clog 2 n) st.idx (st.conf - 1)).good x y := by
      simpa only [FRPUState.good, ht] using hg
    simp only [frpuDeficit, hg, hg', ↓reduceIte]
    omega
  · have hg' : (FRPUState.mk (st.lvl - 1) (st.idx / 2) 0).good x y :=
      parent_good_of_good hlvl hpos hg
    simp only [frpuDeficit, hg, hg', ↓reduceIte]
    omega
  · have hg' : (FRPUState.mk 0 0 0).good x y := root_good_of_ne hne
    simp only [frpuDeficit, hg, hg', ↓reduceIte]
    omega

private theorem frpuDeficit_back_of_bad {n T r : ℕ} {x y : BitString n} (hne : x ≠ y)
    (hT : 2 * Nat.clog 2 n ≤ T)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hbad : ¬ st.good x y) :
    frpuDeficit T x y
      (if 0 < st.conf then ⟨Nat.clog 2 n, st.idx, st.conf - 1⟩
       else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
       else ⟨0, 0, 0⟩) + 1 = frpuDeficit T x y st := by
  obtain ⟨hlvl, hidx, hconf, _⟩ := hv
  obtain ⟨hpos, hdg_step⟩ := bad_lvl_pos_and_deepestGood_step hne hidx hbad
  have hdg_le : deepestGood x y (st.lvl - 1) (st.idx / 2) ≤ st.lvl - 1 :=
    deepestGood_le x y (st.lvl - 1) (st.idx / 2)
  by_cases hc : 0 < st.conf
  · simp only [hc, ↓reduceIte]
    have ht : st.lvl = Nat.clog 2 n := hconf hc
    have hbad' : ¬ (FRPUState.mk (Nat.clog 2 n) st.idx (st.conf - 1)).good x y := by
      simpa only [FRPUState.good, ht] using hbad
    simp only [frpuDeficit, hbad, hbad', ↓reduceIte, ht]
    omega
  · simp only [hc, hpos, ↓reduceIte]
    have hc0 : st.conf = 0 := by omega
    by_cases hpg : (FRPUState.mk (st.lvl - 1) (st.idx / 2) 0).good x y
    · have hdg_eq : deepestGood x y (st.lvl - 1) (st.idx / 2) = st.lvl - 1 :=
        deepestGood_eq_of_good hpg
      simp only [frpuDeficit, hbad, hpg, ↓reduceIte, hdg_step, hdg_eq, hc0]
      omega
    · simp only [frpuDeficit, hbad, hpg, ↓reduceIte, hdg_step, hc0]
      omega

private theorem frpuDeficit_child_of_good {n T r : ℕ} {x y : BitString n}
    (hT : 2 * Nat.clog 2 n ≤ T)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y)
    (hlt : st.lvl < Nat.clog 2 n) {c : ℕ} (hc : c / 2 = st.idx) :
    ((FRPUState.mk (st.lvl + 1) c 0).good x y →
        frpuDeficit T x y ⟨st.lvl + 1, c, 0⟩ + 1 = frpuDeficit T x y st) ∧
      frpuDeficit T x y ⟨st.lvl + 1, c, 0⟩ ≤ frpuDeficit T x y st + 1 := by
  obtain ⟨hlvl, _, hconf, hsum⟩ := hv
  have hconf0 : st.conf = 0 := by
    by_contra hne
    have := hconf (Nat.pos_of_ne_zero hne)
    omega
  have hdg_st : deepestGood x y st.lvl st.idx = st.lvl := deepestGood_eq_of_good hg
  constructor
  · intro hcg
    simp only [frpuDeficit, hg, hcg, ↓reduceIte, hconf0]
    omega
  · by_cases hcg : (FRPUState.mk (st.lvl + 1) c 0).good x y
    · simp only [frpuDeficit, hg, hcg, ↓reduceIte, hconf0]
      omega
    · have hdg_c : deepestGood x y (st.lvl + 1) c = st.lvl := by
        unfold deepestGood
        have hcg' : ¬ intervalDiffers x y (c * 2 ^ (Nat.clog 2 n - (st.lvl + 1)))
            (2 ^ (Nat.clog 2 n - (st.lvl + 1))) := hcg
        simp only [hcg', ↓reduceIte, hc, hdg_st]
      simp only [frpuDeficit, hg, hcg, ↓reduceIte, hdg_c, hconf0]
      omega

private theorem frpuStep_eq_back {n : ℕ} {x y : BitString n}
    {m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n)}
    (m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n)) {st : FRPUState}
    (h1 : parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl)) x =
      parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl)) y) :
    frpuStep x y (m1, m2) st =
      if 0 < st.conf then ⟨Nat.clog 2 n, st.idx, st.conf - 1⟩
      else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
      else ⟨0, 0, 0⟩ := by
  simp only [frpuStep, h1, ↓reduceIte]

private theorem frpuStep_eq_conf_succ {n : ℕ} {x y : BitString n}
    {m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n)}
    (m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n)) {st : FRPUState}
    (h1 : parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl)) x ≠
      parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl)) y)
    (hge : st.lvl ≥ Nat.clog 2 n) :
    frpuStep x y (m1, m2) st = ⟨Nat.clog 2 n, st.idx, st.conf + 1⟩ := by
  simp only [frpuStep, h1, hge, ↓reduceIte]

private theorem frpuStep_eq_right {n : ℕ} {x y : BitString n}
    {m1 m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n)} {st : FRPUState}
    (h1 : parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl)) x ≠
      parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl)) y)
    (hge : ¬ st.lvl ≥ Nat.clog 2 n)
    (h2 : parityHash4 m2 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl) / 2) x =
      parityHash4 m2 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl) / 2) y) :
    frpuStep x y (m1, m2) st = ⟨st.lvl + 1, 2 * st.idx + 1, 0⟩ := by
  simp only [frpuStep, h1, hge, h2, ↓reduceIte]

private theorem frpuStep_eq_left {n : ℕ} {x y : BitString n}
    {m1 m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n)} {st : FRPUState}
    (h1 : parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl)) x ≠
      parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl)) y)
    (hge : ¬ st.lvl ≥ Nat.clog 2 n)
    (h2 : parityHash4 m2 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl) / 2) x ≠
      parityHash4 m2 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl) / 2) y) :
    frpuStep x y (m1, m2) st = ⟨st.lvl + 1, 2 * st.idx, 0⟩ := by
  simp only [frpuStep, h1, hge, h2, ↓reduceIte]

private theorem one_step_good_inner_left_good {n T r : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y)
    (hlt : st.lvl < Nat.clog 2 n) (hlg : (FRPUState.mk (st.lvl + 1) (2 * st.idx) 0).good x y)
    {m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n)}
    (hne1 : parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl)) x ≠
      parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl)) y) :
    16 * ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤
      19 * Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n)) *
        2 ^ (frpuDeficit T x y st - 1) := by
  have hge : ¬ st.lvl ≥ Nat.clog 2 n := by omega
  have hDpos : 1 ≤ frpuDeficit T x y st := frpuDeficit_pos hne hv
  set E := frpuDeficit T x y st - 1
  have hD_eq : frpuDeficit T x y st = E + 1 := by omega
  have hpowD1 : 2 ^ (frpuDeficit T x y st + 1) = 4 * 2 ^ E := by
    rw [hD_eq, pow_succ, pow_succ]
    ring
  set M4 := Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n))
  have hpow2 : 2 ^ (Nat.clog 2 n - st.lvl) / 2 = 2 ^ (Nat.clog 2 n - (st.lvl + 1)) := by
    have : Nat.clog 2 n - st.lvl = (Nat.clog 2 n - (st.lvl + 1)) + 1 := by omega
    rw [this, pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have hlo2 : st.idx * 2 ^ (Nat.clog 2 n - st.lvl) =
      (2 * st.idx) * 2 ^ (Nat.clog 2 n - (st.lvl + 1)) := by
    have : Nat.clog 2 n - st.lvl = (Nat.clog 2 n - (st.lvl + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hright_child := frpuDeficit_child_of_good hT hv hg hlt (c := 2 * st.idx + 1) (by omega)
  have hleft_child := frpuDeficit_child_of_good hT hv hg hlt (c := 2 * st.idx) (by omega)
  have hldef : frpuDeficit T x y ⟨st.lvl + 1, 2 * st.idx, 0⟩ = E := by
    have := hleft_child.1 hlg
    omega
  have hrdef : 2 ^ frpuDeficit T x y ⟨st.lvl + 1, 2 * st.idx + 1, 0⟩ ≤ 4 * 2 ^ E := by
    rw [← hpowD1]
    exact Nat.pow_le_pow_right (by decide) hright_child.2
  let lo := st.idx * 2 ^ (Nat.clog 2 n - st.lvl)
  let half := 2 ^ (Nat.clog 2 n - st.lvl) / 2
  let S2 := univ.filter fun m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
    parityHash4 m2 lo half x = parityHash4 m2 lo half y
  have hS2 : 16 * S2.card = M4 := by
    have hlg' : intervalDiffers x y lo half := by
      simpa only [FRPUState.good, lo, half, hlo2, hpow2] using hlg
    exact sixteen_mul_card_parityHash4_eq _ _ hlg'
  have hS2c : S2.card + S2ᶜ.card = M4 := card_add_card_compl S2
  have hinner2 :
      ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤
        S2.card * (4 * 2 ^ E) + S2ᶜ.card * 2 ^ E := by
    rw [← sum_add_sum_compl S2]
    refine Nat.add_le_add ?_ ?_
    · calc
        ∑ m2 ∈ S2, 2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)
          ≤ ∑ _m2 ∈ S2, 4 * 2 ^ E := by
              refine sum_le_sum fun m2 hm2 => ?_
              rw [frpuStep_eq_right hne1 hge (mem_filter.mp hm2).2]
              exact hrdef
        _ = S2.card * (4 * 2 ^ E) := by rw [sum_const, smul_eq_mul]
    · refine le_of_eq ?_
      calc
        ∑ m2 ∈ S2ᶜ, 2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)
          = ∑ _m2 ∈ S2ᶜ, 2 ^ E := by
              refine sum_congr rfl fun m2 hm2 => ?_
              have hne2 : parityHash4 m2 lo half x ≠ parityHash4 m2 lo half y := by
                simpa only [S2, mem_compl, mem_filter, mem_univ, true_and] using hm2
              rw [frpuStep_eq_left hne1 hge hne2, hldef]
        _ = S2ᶜ.card * 2 ^ E := by rw [sum_const, smul_eq_mul]
  have h16c : 16 * S2ᶜ.card = 15 * M4 := by omega
  calc
    16 * ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)
      ≤ 16 * (S2.card * (4 * 2 ^ E) + S2ᶜ.card * 2 ^ E) := Nat.mul_le_mul_left 16 hinner2
    _ = (16 * S2.card) * (4 * 2 ^ E) + (16 * S2ᶜ.card) * 2 ^ E := by ring
    _ = M4 * (4 * 2 ^ E) + (15 * M4) * 2 ^ E := by rw [hS2, h16c]
    _ = 19 * M4 * 2 ^ E := by ring

private theorem one_step_good_inner {n T r : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y)
    {m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n)}
    (hne1 : parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
      (2 ^ (Nat.clog 2 n - st.lvl)) x ≠
      parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
        (2 ^ (Nat.clog 2 n - st.lvl)) y) :
    16 * ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤
      19 * Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n)) *
        2 ^ (frpuDeficit T x y st - 1) := by
  have hDpos : 1 ≤ frpuDeficit T x y st := frpuDeficit_pos hne hv
  set E := frpuDeficit T x y st - 1
  set M4 := Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n))
  have hconst_bound :
      (∀ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        frpuDeficit T x y (frpuStep x y (m1, m2) st) = E) →
      16 * ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤ 19 * M4 * 2 ^ E := by
    intro hconst
    have hsum :
        ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) = M4 * 2 ^ E := by
      rw [sum_congr rfl fun m2 _ => congrArg (2 ^ ·) (hconst m2), sum_const, card_univ,
        smul_eq_mul]
    rw [hsum]
    calc
      16 * (M4 * 2 ^ E) = 16 * M4 * 2 ^ E := by ring
      _ ≤ 19 * M4 * 2 ^ E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  by_cases hge : st.lvl ≥ Nat.clog 2 n
  · have hlt_eq : st.lvl = Nat.clog 2 n := by have := hv.1; omega
    have hgf : (FRPUState.mk (Nat.clog 2 n) st.idx (st.conf + 1)).good x y := by
      simpa only [FRPUState.good, hlt_eq] using hg
    have hdef : frpuDeficit T x y ⟨Nat.clog 2 n, st.idx, st.conf + 1⟩ = E := by
      have := hv.2.2.2
      have h1 : frpuDeficit T x y st = T - Nat.clog 2 n - st.conf := by
        simp only [frpuDeficit, hg, ↓reduceIte, hlt_eq]
      have h2 : frpuDeficit T x y ⟨Nat.clog 2 n, st.idx, st.conf + 1⟩ =
          T - Nat.clog 2 n - (st.conf + 1) := by
        simp only [frpuDeficit, hgf, ↓reduceIte]
      omega
    exact hconst_bound fun m2 => by rw [frpuStep_eq_conf_succ m2 hne1 hge, hdef]
  · have hlt : st.lvl < Nat.clog 2 n := by omega
    by_cases hlg : (FRPUState.mk (st.lvl + 1) (2 * st.idx) 0).good x y
    · exact one_step_good_inner_left_good hne hT hv hg hlt hlg hne1
    · have hpow2 : 2 ^ (Nat.clog 2 n - st.lvl) / 2 = 2 ^ (Nat.clog 2 n - (st.lvl + 1)) := by
        have : Nat.clog 2 n - st.lvl = (Nat.clog 2 n - (st.lvl + 1)) + 1 := by omega
        rw [this, pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      have hlo2 : st.idx * 2 ^ (Nat.clog 2 n - st.lvl) =
          (2 * st.idx) * 2 ^ (Nat.clog 2 n - (st.lvl + 1)) := by
        have : Nat.clog 2 n - st.lvl = (Nat.clog 2 n - (st.lvl + 1)) + 1 := by omega
        rw [this, pow_succ]
        ring
      have hright_child := frpuDeficit_child_of_good hT hv hg hlt (c := 2 * st.idx + 1) (by omega)
      have hrg : (FRPUState.mk (st.lvl + 1) (2 * st.idx + 1) 0).good x y :=
        right_child_good_of_left_bad hlt hg hlg
      have hrdef : frpuDeficit T x y ⟨st.lvl + 1, 2 * st.idx + 1, 0⟩ = E := by
        have := hright_child.1 hrg
        omega
      have hnot2 : ¬ intervalDiffers x y (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
          (2 ^ (Nat.clog 2 n - st.lvl) / 2) := by
        simpa only [FRPUState.good, hlo2, hpow2] using hlg
      exact hconst_bound fun m2 => by
        have heq2 := parityHash4_eq_of_not_intervalDiffers m2 _ _ hnot2
        rw [frpuStep_eq_right hne1 hge heq2, hrdef]

private theorem one_step_supermartingale_good {n T r : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y) :
    16 * ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st) ≤
      11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed (Nat.clog 2 n)) := by
  have hDpos : 1 ≤ frpuDeficit T x y st := frpuDeficit_pos hne hv
  set E := frpuDeficit T x y st - 1
  have hD_eq : frpuDeficit T x y st = E + 1 := by omega
  have hpowD : 2 ^ frpuDeficit T x y st = 2 * 2 ^ E := by rw [hD_eq, pow_succ, mul_comm]
  have hpowD1 : 2 ^ (frpuDeficit T x y st + 1) = 4 * 2 ^ E := by
    rw [hD_eq, pow_succ, pow_succ]
    ring
  set M4 := Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n))
  have hcardSeed : Fintype.card (FRPUStepSeed (Nat.clog 2 n)) = M4 * M4 := Fintype.card_prod _ _
  let backSt : FRPUState :=
    if 0 < st.conf then ⟨Nat.clog 2 n, st.idx, st.conf - 1⟩
    else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
    else ⟨0, 0, 0⟩
  let S1 := univ.filter fun m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
    parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl)) x =
    parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl)) (2 ^ (Nat.clog 2 n - st.lvl)) y
  have hS1 : 16 * S1.card = M4 := sixteen_mul_card_parityHash4_eq _ _ hg
  have hback_le : 2 ^ frpuDeficit T x y backSt ≤ 4 * 2 ^ E := by
    rw [← hpowD1]
    exact Nat.pow_le_pow_right (by decide) (frpuDeficit_back_of_good hne hv hg)
  have hsplit1 :
      ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st) =
        ∑ m1 ∈ S1, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
            2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) +
        ∑ m1 ∈ S1ᶜ, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
            2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) := by
    rw [Fintype.sum_prod_type, ← sum_add_sum_compl S1]
  have hterm_eq :
      ∑ m1 ∈ S1, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤
        S1.card * (M4 * (4 * 2 ^ E)) := by
    calc
      ∑ m1 ∈ S1, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)
        ≤ ∑ _m1 ∈ S1, ∑ _m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n), 4 * 2 ^ E := by
            refine sum_le_sum fun m1 hm1 => sum_le_sum fun m2 _ => ?_
            rw [frpuStep_eq_back m2 (mem_filter.mp hm1).2]
            exact hback_le
      _ = S1.card * (M4 * (4 * 2 ^ E)) := by
            rw [sum_const, smul_eq_mul, sum_const, card_univ, smul_eq_mul]
  have hterm_ne :
      16 * ∑ m1 ∈ S1ᶜ, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤
        S1ᶜ.card * (19 * M4 * 2 ^ E) := by
    rw [mul_sum]
    calc
      ∑ m1 ∈ S1ᶜ, 16 * ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)
        ≤ ∑ _m1 ∈ S1ᶜ, 19 * M4 * 2 ^ E := by
            refine sum_le_sum fun m1 hm1 => ?_
            have hne1 :
                parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
                  (2 ^ (Nat.clog 2 n - st.lvl)) x ≠
                parityHash4 m1 (st.idx * 2 ^ (Nat.clog 2 n - st.lvl))
                  (2 ^ (Nat.clog 2 n - st.lvl)) y := by
              simpa only [S1, mem_compl, mem_filter, mem_univ, true_and] using hm1
            exact one_step_good_inner hne hT hv hg hne1
      _ = S1ᶜ.card * (19 * M4 * 2 ^ E) := by rw [sum_const, smul_eq_mul]
  have hS1c_sum : S1.card + S1ᶜ.card = M4 := card_add_card_compl S1
  have h16c1 : 16 * S1ᶜ.card = 15 * M4 := by omega
  have h256 :
      16 * (16 * ∑ u : FRPUStepSeed (Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuStep x y u st)) ≤
        16 * (11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) := by
    calc
      16 * (16 * ∑ u : FRPUStepSeed (Nat.clog 2 n),
            2 ^ frpuDeficit T x y (frpuStep x y u st))
        = 16 * (16 * ∑ m1 ∈ S1, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
              2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)) +
          16 * (16 * ∑ m1 ∈ S1ᶜ, ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
              2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)) := by
            rw [hsplit1]
            ring
      _ ≤ 16 * (16 * (S1.card * (M4 * (4 * 2 ^ E)))) +
          16 * (S1ᶜ.card * (19 * M4 * 2 ^ E)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hterm_eq))
              (Nat.mul_le_mul_left _ hterm_ne)
      _ = 16 * ((16 * S1.card) * (M4 * (4 * 2 ^ E))) +
          (16 * S1ᶜ.card) * (19 * M4 * 2 ^ E) := by ring
      _ = 16 * (M4 * (M4 * (4 * 2 ^ E))) + (15 * M4) * (19 * M4 * 2 ^ E) := by rw [hS1, h16c1]
      _ = 349 * (M4 * M4 * 2 ^ E) := by ring
      _ ≤ 352 * (M4 * M4 * 2 ^ E) := Nat.mul_le_mul_right _ (by decide)
      _ = 16 * (11 * (2 * 2 ^ E) * (M4 * M4)) := by ring
      _ = 16 * (11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) := by
            rw [hpowD, hcardSeed]
  exact Nat.le_of_mul_le_mul_left h256 (by decide)

private theorem one_step_supermartingale {n T r : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) :
    16 * ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st) ≤
      11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed (Nat.clog 2 n)) := by
  by_cases hg : st.good x y
  · exact one_step_supermartingale_good hne hT hv hg
  · have hDpos : 1 ≤ frpuDeficit T x y st := frpuDeficit_pos hne hv
    set E := frpuDeficit T x y st - 1
    have hD_eq : frpuDeficit T x y st = E + 1 := by omega
    have hpowD : 2 ^ frpuDeficit T x y st = 2 * 2 ^ E := by rw [hD_eq, pow_succ, mul_comm]
    let backSt : FRPUState :=
      if 0 < st.conf then ⟨Nat.clog 2 n, st.idx, st.conf - 1⟩
      else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
      else ⟨0, 0, 0⟩
    have hback_eq : frpuDeficit T x y backSt = E := by
      have hbd := frpuDeficit_back_of_bad hne hT hv hg
      change frpuDeficit T x y backSt + 1 = frpuDeficit T x y st at hbd
      omega
    have hsum_bad :
        ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st) =
          Fintype.card (FRPUStepSeed (Nat.clog 2 n)) * 2 ^ E := by
      calc
        ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st)
          = ∑ _u : FRPUStepSeed (Nat.clog 2 n), 2 ^ E := by
              refine sum_congr rfl fun ⟨m1, m2⟩ _ => ?_
              have heq := parityHash4_eq_of_not_intervalDiffers m1 _ _ hg
              rw [frpuStep_eq_back m2 heq]
              exact congrArg (2 ^ ·) hback_eq
        _ = Fintype.card (FRPUStepSeed (Nat.clog 2 n)) * 2 ^ E := by
              rw [sum_const, card_univ, smul_eq_mul]
    rw [hsum_bad, hpowD]
    calc
      16 * (Fintype.card (FRPUStepSeed (Nat.clog 2 n)) * 2 ^ E) =
          16 * (2 ^ E * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) := by ring
      _ ≤ 22 * (2 ^ E * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 11 * (2 * 2 ^ E) * Fintype.card (FRPUStepSeed (Nat.clog 2 n)) := by ring

private theorem multi_step_supermartingale {n T : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) :
    ∀ (rem : ℕ) (st : FRPUState),
      st.Valid (Nat.clog 2 n) T rem →
      16 ^ rem * ∑ s : Fin rem → FRPUStepSeed (Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuFinalState x y rem s st) ≤
        11 ^ rem * 2 ^ frpuDeficit T x y st *
          Fintype.card (Fin rem → FRPUStepSeed (Nat.clog 2 n))
  | 0, st, _ => by
    simp [frpuFinalState]
  | r + 1, st, hv => by
    set t := Nat.clog 2 n
    let e : FRPUStepSeed t × (Fin r → FRPUStepSeed t) ≃ (Fin (r + 1) → FRPUStepSeed t) :=
      Fin.consEquiv (fun _ => FRPUStepSeed t)
    have hsum_split :
        ∑ s : Fin (r + 1) → FRPUStepSeed t,
            2 ^ frpuDeficit T x y (frpuFinalState x y (r + 1) s st) =
          ∑ u : FRPUStepSeed t, ∑ s' : Fin r → FRPUStepSeed t,
            2 ^ frpuDeficit T x y (frpuFinalState x y r s' (frpuStep x y u st)) := by
      rw [← Fintype.sum_equiv e (fun p => 2 ^ frpuDeficit T x y
            (frpuFinalState x y r p.2 (frpuStep x y p.1 st)))
            (fun s => 2 ^ frpuDeficit T x y (frpuFinalState x y (r + 1) s st))
            (fun p => by simp [e, frpuFinalState]),
          Fintype.sum_prod_type]
    have hcard_split :
        Fintype.card (Fin (r + 1) → FRPUStepSeed t) =
          Fintype.card (FRPUStepSeed t) * Fintype.card (Fin r → FRPUStepSeed t) := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr e).symm
    rw [hsum_split, hcard_split, pow_succ, pow_succ]
    calc
      16 ^ r * 16 * ∑ u : FRPUStepSeed t, ∑ s' : Fin r → FRPUStepSeed t,
          2 ^ frpuDeficit T x y (frpuFinalState x y r s' (frpuStep x y u st))
        = 16 * ∑ u : FRPUStepSeed t, 16 ^ r * ∑ s' : Fin r → FRPUStepSeed t,
            2 ^ frpuDeficit T x y (frpuFinalState x y r s' (frpuStep x y u st)) := by
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun u _ => by ring
      _ ≤ 16 * ∑ u : FRPUStepSeed t,
            11 ^ r * 2 ^ frpuDeficit T x y (frpuStep x y u st) *
              Fintype.card (Fin r → FRPUStepSeed t) := by
              refine Nat.mul_le_mul_left 16 (sum_le_sum fun u _ => ?_)
              exact multi_step_supermartingale hne hT r (frpuStep x y u st) (frpuStep_valid u hv)
      _ = 11 ^ r * Fintype.card (Fin r → FRPUStepSeed t) *
            (16 * ∑ u : FRPUStepSeed t, 2 ^ frpuDeficit T x y (frpuStep x y u st)) := by
              rw [mul_sum, mul_sum, mul_sum]
              refine sum_congr rfl fun u _ => by ring
      _ ≤ 11 ^ r * Fintype.card (Fin r → FRPUStepSeed t) *
            (11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed t)) :=
              Nat.mul_le_mul_left _ (one_step_supermartingale hne hT hv)
      _ = 11 ^ r * 11 * 2 ^ frpuDeficit T x y st *
            (Fintype.card (FRPUStepSeed t) * Fintype.card (Fin r → FRPUStepSeed t)) := by ring

private theorem deficit_ge_of_fail {n k : ℕ} (hn : 1 ≤ n) {x y : BitString n}
    (hne : x ≠ y) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) (2 * Nat.clog 2 n + 2 * k) 0)
    (hfail : x ⟨st.idx % n, Nat.mod_lt _ hn⟩ = y ⟨st.idx % n, Nat.mod_lt _ hn⟩) :
    Nat.clog 2 n + 2 * k + 1 ≤ frpuDeficit (2 * Nat.clog 2 n + 2 * k) x y st := by
  obtain ⟨hlvl, hidx, hconf, _⟩ := hv
  let t := Nat.clog 2 n
  unfold frpuDeficit
  split_ifs with hg
  · have hlt : st.lvl < t := by
      by_contra hge
      have ht : st.lvl = t := by omega
      obtain ⟨j, hlo, hhi, hjne⟩ := hg
      have hj : j.val = st.idx := by
        simp only [ht, t, Nat.sub_self, pow_zero, mul_one] at hlo hhi
        omega
      have hjn : j.val < n := by
        by_contra hge'
        have hx0 : padBit x j = false := by simp [padBit, hge']
        have hy0 : padBit y j = false := by simp [padBit, hge']
        exact hjne (hx0.trans hy0.symm)
      have hidxn : st.idx < n := hj ▸ hjn
      have hmod : st.idx % n = st.idx := Nat.mod_eq_of_lt hidxn
      have hx : padBit x j = x ⟨st.idx % n, Nat.mod_lt _ hn⟩ := by
        simp only [padBit, hjn, ↓reduceDIte]
        congr 1
        ext
        simp [hj, hmod]
      have hy : padBit y j = y ⟨st.idx % n, Nat.mod_lt _ hn⟩ := by
        simp only [padBit, hjn, ↓reduceDIte]
        congr 1
        ext
        simp [hj, hmod]
      exact hjne (hx.trans (hfail.trans hy.symm))
    have hc0 : st.conf = 0 := by
      by_contra hc
      exact absurd (hconf (Nat.pos_of_ne_zero hc)) (Nat.ne_of_lt hlt)
    omega
  · obtain ⟨hpos, hstep⟩ := bad_lvl_pos_and_deepestGood_step hne hidx hg
    have hdg_le := deepestGood_le x y (st.lvl - 1) (st.idx / 2)
    omega

/-- **Worst-case depth bound for `frpuUniversalProtocol`:** for every seed `s : FRPUSeed n k` and
`n ≥ 1`, `(frpuUniversalProtocol n k hn s).depth ≤ 20 * Nat.clog 2 n + 20 * k` (at most `10` bits
across each of the `2 * ⌈log₂ n⌉ + 2 * k` noisy tree-walk steps). -/
theorem depth_frpuUniversalProtocol_le {n k : ℕ} (hn : 1 ≤ n) (s : FRPUSeed n k) :
    (frpuUniversalProtocol n k hn s).depth ≤ 20 * Nat.clog 2 n + 20 * k := by
  have h := depth_frpuWalk_le hn s (2 * Nat.clog 2 n + 2 * k) le_rfl 0 0 0
  unfold frpuUniversalProtocol
  omega

/-- **All-regime per-pair error bound for `frpuUniversalProtocol`:** for every `n ≥ 1`, confidence
parameter `k : ℕ`, and distinct pair `x ≠ y` in `BitString n`, `frpuUniversalProtocol n k hn s`
outputs a non-differing bit on at most a `2 ^ (-(k + 1))` fraction of seeds `FRPUSeed n k`. -/
theorem frpuUniversalProtocol_error_le {n k : ℕ} (hn : 1 ≤ n) {x y : BitString n} (hne : x ≠ y) :
    2 ^ (k + 1) * (univ.filter fun s : FRPUSeed n k =>
      let i := (frpuUniversalProtocol n k hn s).run x y
      x i = y i).card ≤ Fintype.card (FRPUSeed n k) := by
  set t := Nat.clog 2 n
  set T := 2 * t + 2 * k
  have hv0 : (FRPUState.mk 0 0 0).Valid t T T :=
    ⟨Nat.zero_le _, by simp, fun h => absurd h (Nat.lt_irrefl 0), by simp⟩
  have hmart := multi_step_supermartingale (T := T) hne (by omega) T ⟨0, 0, 0⟩ hv0
  have hdef0 : frpuDeficit T x y ⟨0, 0, 0⟩ = T := by
    simp [frpuDeficit, root_good_of_ne hne]
  rw [hdef0] at hmart
  have hvalid_final : ∀ s : FRPUSeed n k, (frpuFinalState x y T s ⟨0, 0, 0⟩).Valid t T 0 := by
    intro s
    have hgen : ∀ (rem : ℕ) (s' : Fin rem → FRPUStepSeed t) (st : FRPUState),
        st.Valid t T rem → (frpuFinalState x y rem s' st).Valid t T 0 := by
      intro rem
      induction rem with
      | zero => intro _ _ hv; exact hv
      | succ r ih =>
        intro s' st hv
        exact ih (Fin.tail s') (frpuStep x y (s' 0) st) (frpuStep_valid (s' 0) hv)
    exact hgen T s ⟨0, 0, 0⟩ hv0
  let F := univ.filter fun s : FRPUSeed n k =>
    let i := (frpuUniversalProtocol n k hn s).run x y
    x i = y i
  have hmarkov : F.card * 2 ^ (t + 2 * k + 1) ≤
      ∑ s : FRPUSeed n k, 2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩) := by
    calc
      F.card * 2 ^ (t + 2 * k + 1) = ∑ _s ∈ F, 2 ^ (t + 2 * k + 1) := by simp
      _ ≤ ∑ s ∈ F, 2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩) := by
          refine sum_le_sum fun s hs => ?_
          have hfail : x ((frpuUniversalProtocol n k hn s).run x y) =
              y ((frpuUniversalProtocol n k hn s).run x y) := (mem_filter.mp hs).2
          have hrun : (frpuUniversalProtocol n k hn s).run x y =
              ⟨(frpuFinalState x y T s ⟨0, 0, 0⟩).idx % n, Nat.mod_lt _ hn⟩ := by
            have h := run_frpuWalk_eq_finalState hn s x y T le_rfl ⟨0, 0, 0⟩
            have hs_eq :
                (fun j : Fin T => s ⟨2 * Nat.clog 2 n + 2 * k - T + j.val, by omega⟩) = s := by
              funext j
              congr 1
              ext
              dsimp only
              omega
            simpa only [frpuUniversalProtocol, T, t, hs_eq] using h
          rw [hrun] at hfail
          exact Nat.pow_le_pow_right (by decide)
            (deficit_ge_of_fail hn hne (hvalid_final s) hfail)
      _ ≤ ∑ s : FRPUSeed n k, 2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩) :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hconst : 2 ^ (k + 1) * (11 ^ T * 2 ^ T) ≤ 16 ^ T * 2 ^ (t + 2 * k + 1) := by
    have h242 : 242 ^ (t + k) ≤ 256 ^ (t + k) :=
      Nat.pow_le_pow_left (by decide) (t + k)
    have hlhs : 2 ^ (k + 1) * (11 ^ T * 2 ^ T) =
        242 ^ (t + k) * 2 ^ (t + 2 * k + 1) := by
      have hT' : T = 2 * (t + k) := by omega
      rw [hT', pow_mul, pow_mul]
      have h2e : (2 ^ 2) ^ (t + k) = 2 ^ (t + k) * 2 ^ (t + k) := by
        rw [← mul_pow]
        rfl
      have h242' : (242 : ℕ) = 11 ^ 2 * 2 := by decide
      rw [h242', mul_pow, h2e]
      have hpow : 2 ^ (k + 1) * 2 ^ (t + k) = 2 ^ (t + 2 * k + 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        2 ^ (k + 1) * ((11 ^ 2) ^ (t + k) * (2 ^ (t + k) * 2 ^ (t + k)))
          = (11 ^ 2) ^ (t + k) * 2 ^ (t + k) * (2 ^ (k + 1) * 2 ^ (t + k)) := by ring
        _ = (11 ^ 2) ^ (t + k) * 2 ^ (t + k) * 2 ^ (t + 2 * k + 1) := by rw [hpow]
    have hrhs : 16 ^ T * 2 ^ (t + 2 * k + 1) = 256 ^ (t + k) * 2 ^ (t + 2 * k + 1) := by
      have hT' : T = 2 * (t + k) := by omega
      have h256 : (256 : ℕ) = 16 ^ 2 := by decide
      rw [hT', pow_mul, h256]
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_right _ h242
  have hmul :
      (16 ^ T * 2 ^ (t + 2 * k + 1)) * (2 ^ (k + 1) * F.card) ≤
        (16 ^ T * 2 ^ (t + 2 * k + 1)) * Fintype.card (FRPUSeed n k) := by
    calc
      (16 ^ T * 2 ^ (t + 2 * k + 1)) * (2 ^ (k + 1) * F.card)
        = 2 ^ (k + 1) * (16 ^ T * (F.card * 2 ^ (t + 2 * k + 1))) := by ring
      _ ≤ 2 ^ (k + 1) * (16 ^ T * ∑ s : FRPUSeed n k,
            2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmarkov)
      _ ≤ 2 ^ (k + 1) * (11 ^ T * 2 ^ T * Fintype.card (FRPUSeed n k)) :=
          Nat.mul_le_mul_left _ hmart
      _ = (2 ^ (k + 1) * (11 ^ T * 2 ^ T)) * Fintype.card (FRPUSeed n k) := by ring
      _ ≤ (16 ^ T * 2 ^ (t + 2 * k + 1)) * Fintype.card (FRPUSeed n k) :=
          Nat.mul_le_mul_right _ hconst
  exact Nat.le_of_mul_le_mul_left hmul
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-! ### 3. Error-tolerant single-flip `log m` block-splice composition -/

/-- Alice/Bob input type for the composed KRW relation `KW_f ⋄ UR_m`. -/
abbrev KWURInput (k m : ℕ) : Type := BitString k × (Fin k → BitString m)

/-- Single-flip block-splice map assigning block `j` to `z j ⊕ e_{δ j}` when `u j = true` and `z j`
when `u j = false`, enforcing two-sided KRW consistency `u j = v j ↔ x j = y j` on all `(u, v)`. -/
@[expose] def eirsBlockSplice {k m : ℕ} (u : BitString k) (z : Fin k → BitString m)
    (δ : Fin k → Fin m) : Fin k → BitString m :=
  fun j => if u j then Function.update (z j) (δ j) (!(z j (δ j))) else z j

/-- Failure count of `p` across all valid two-sided-consistent single-flip spliced inputs
`((u, eirsBlockSplice u z δ), (v, eirsBlockSplice v z δ))` with `f u = true` and `f v = false`. -/
@[expose] def eirsFailures {k m : ℕ} (f : BooleanFunction k)
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m)) : ℕ :=
  (((univ.filter fun uv : BitString k × BitString k => f uv.1 = true ∧ f uv.2 = false) ×ˢ
    (univ : Finset ((Fin k → BitString m) × (Fin k → Fin m)))).filter fun ⟨⟨u, v⟩, ⟨z, δ⟩⟩ =>
      let ax := eirsBlockSplice u z δ
      let by_ := eirsBlockSplice v z δ
      let out := p.run (u, ax) (v, by_)
      ¬ (u out.1 ≠ v out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2)).card

private def matchingLeafCount {X Y Z : Type*} (P : Z → Prop) [DecidablePred P] :
    Protocol X Y Z → ℕ
  | .output z => if P z then 1 else 0
  | .alice _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁
  | .bob _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁

private theorem leafSize_kwFormula_comap_map_le {k m : ℕ}
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (fA fB : BitString k → KWURInput k m) (A B : Set (BitString k))
    (P : Fin k × Fin m → Prop) [DecidablePred P]
    (hP : ∀ u ∈ A, ∀ v ∈ B, P (p.run (fA u) (fB v))) :
    (((p.comap fA fB).map Prod.fst).kwFormula A B).leafSize ≤ matchingLeafCount P p := by
  induction p generalizing A B with
  | output out =>
    simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, matchingLeafCount]
    by_cases hA : A = ∅
    · simp [hA]
    · by_cases hB : B = ∅
      · simp [hA, hB]
      · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hA
        obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hB
        have hout : P out := hP u hu v hv
        simp only [hout, ↓reduceIte]
        split_ifs <;> simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, Formula.leafSize_or,
      matchingLeafCount]
    refine Nat.add_le_add
      (ih₀ _ _ fun u ⟨huA, hus⟩ v hvB => ?_) (ih₁ _ _ fun u ⟨huA, hus⟩ v hvB => ?_) <;>
      simpa only [Protocol.run_alice, hus, Bool.cond_false, Bool.cond_true] using hP u huA v hvB
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.map, Protocol.kwFormula, Formula.leafSize_and,
      matchingLeafCount]
    refine Nat.add_le_add
      (ih₀ _ _ fun u huA v ⟨hvB, hvs⟩ => ?_) (ih₁ _ _ fun u huA v ⟨hvB, hvs⟩ => ?_) <;>
      simpa only [Protocol.run_bob, hvs, Bool.cond_false, Bool.cond_true] using hP u huA v hvB

private theorem eirsBlockSplice_eq_of_ne_delta {k m : ℕ} (u : BitString k)
    (z : Fin k → BitString m) (δ : Fin k → Fin m) (j : Fin k) {b : Fin m}
    (hb : b ≠ δ j) :
    eirsBlockSplice u z δ j b = z j b := by
  unfold eirsBlockSplice
  cases u j
  · simp
  · simp [Function.update_of_ne hb]

private theorem eirsBlockSplice_consistent {k m : ℕ} (u v : BitString k)
    (z : Fin k → BitString m) (δ : Fin k → Fin m) (j : Fin k) :
    u j = v j ↔ eirsBlockSplice u z δ j = eirsBlockSplice v z δ j := by
  constructor
  · intro h
    simp [eirsBlockSplice, h]
  · intro h
    have hb := congrFun h (δ j)
    unfold eirsBlockSplice at hb
    cases hu : u j <;> cases hv : v j
    · rfl
    · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, Function.update_self] at hb
      exact absurd hb (by cases z j (δ j) <;> decide)
    · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, Function.update_self] at hb
      exact absurd hb (by cases z j (δ j) <;> decide)
    · rfl

private theorem card_filter_delta_eq {k m : ℕ} [NeZero k] (i : Fin k) (b : Fin m) :
    (univ.filter fun zδ : (Fin k → BitString m) × (Fin k → Fin m) =>
      zδ.2 i = b).card = 2 ^ m * (m * 2 ^ m) ^ (k - 1) := by
  have hprod :
      (univ.filter fun zδ : (Fin k → BitString m) × (Fin k → Fin m) => zδ.2 i = b) =
        (univ : Finset (Fin k → BitString m)) ×ˢ
        (univ.filter fun δ : Fin k → Fin m => δ i = b) := by
    ext ⟨z, δ⟩
    simp
  rw [hprod, card_product, card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
  have hpi :
      (univ.filter fun δ : Fin k → Fin m => δ i = b) =
        Fintype.piFinset (fun j : Fin k => if j = i then {b} else (univ : Finset (Fin m))) := by
    ext δ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj; simp [h]
      · exact mem_univ _
    · intro h
      have := h i
      simpa using this
  rw [hpi, Fintype.card_piFinset]
  have hprod_delta :
      (∏ j : Fin k, (if j = i then ({b} : Finset (Fin m)) else univ).card) = m ^ (k - 1) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    simp only [↓reduceIte, card_singleton, one_mul]
    have hrest :
        ∏ j ∈ univ.erase i, (if j = i then ({b} : Finset (Fin m)) else univ).card =
          ∏ _j ∈ univ.erase i, m := by
      refine prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (mem_erase.mp hj).1
      simp [hne]
    rw [hrest, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hprod_delta]
  have hk : k = (k - 1) + 1 := by have := NeZero.pos k; omega
  have hbm : Fintype.card (BitString m) = 2 ^ m := BitString.card
  have hpow : (2 ^ m) ^ k = (2 ^ m) ^ (k - 1) * 2 ^ m := by
    rw [← pow_succ, ← hk]
  rw [hbm, hpow, mul_pow]
  ring

private theorem sum_matchingLeafCount_delta {k m : ℕ} [NeZero k]
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m)) :
    ∑ zδ : (Fin k → BitString m) × (Fin k → Fin m),
        matchingLeafCount (fun out => out.2 = zδ.2 out.1) p =
      2 ^ m * (m * 2 ^ m) ^ (k - 1) * p.leafCount := by
  induction p with
  | output out =>
    simp only [matchingLeafCount, Protocol.leafCount_output, mul_one, ← card_filter]
    simpa only [eq_comm] using card_filter_delta_eq out.1 out.2
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [matchingLeafCount, Protocol.leafCount_alice, Protocol.leafCount_bob,
      sum_add_distrib, ih₀, ih₁, Nat.mul_add]

/-- **Error-tolerant single-flip `log m` block-splice composition inequality for `KW_f ⋄ UR_m`:**
for every `k ≥ 1`, `m : ℕ`, `f : BooleanFunction k`, and protocol `p` (even with nonzero error),
`formulaSize f * (m * 2 ^ m) ^ k ≤ 2 ^ m * (m * 2 ^ m) ^ (k - 1) * p.leafCount +
 formulaSize f * eirsFailures f p` (equivalently `m * formulaSize f ≤ p.leafCount` at zero error).
This gives the randomized `log₂ m` block-splice scale matching `O(log m + r)` noisy `UR_m` (not the
deterministic linear-in-`m` `UR ⋄ UR` composition of [EdmondsImpagliazzoRudichSgall2001], and
distinct from the deterministic `2 ^ m * formulaSize f` composition of
[GavinskyMeirWeinsteinWigderson2017] in
`CslibFrontier/Computability/Communication/UniversalCompositionEIRSGMWW.lean`). -/
theorem formulaSize_mul_le_leafCount_add_eirsFailures {k m : ℕ} [NeZero k]
    (f : BooleanFunction k)
    (p : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m)) :
    formulaSize f * (m * 2 ^ m) ^ k ≤
      2 ^ m * (m * 2 ^ m) ^ (k - 1) * p.leafCount + formulaSize f * eirsFailures f p := by
  let U := (Fin k → BitString m) × (Fin k → Fin m)
  let AB : Finset (BitString k × BitString k) :=
    univ.filter fun uv => f uv.1 = true ∧ f uv.2 = false
  let failOf (zδ : U) : ℕ :=
    (AB.filter fun uv =>
      let ax := eirsBlockSplice uv.1 zδ.1 zδ.2
      let by_ := eirsBlockSplice uv.2 zδ.1 zδ.2
      let out := p.run (uv.1, ax) (uv.2, by_)
      ¬ (uv.1 out.1 ≠ uv.2 out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2)).card
  have hpoint : ∀ zδ : U,
      formulaSize f ≤
        matchingLeafCount (fun out => out.2 = zδ.2 out.1) p + formulaSize f * failOf zδ := by
    intro ⟨z, δ⟩
    by_cases hfail : failOf (z, δ) = 0
    · rw [hfail, mul_zero, add_zero]
      have hok : ∀ u v : BitString k, f u = true → f v = false →
          let ax := eirsBlockSplice u z δ
          let by_ := eirsBlockSplice v z δ
          let out := p.run (u, ax) (v, by_)
          u out.1 ≠ v out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2 := by
        intro u v hu hv
        by_contra hbad
        have hmem : (u, v) ∈ AB.filter fun uv =>
            let ax := eirsBlockSplice uv.1 z δ
            let by_ := eirsBlockSplice uv.2 z δ
            let out := p.run (uv.1, ax) (uv.2, by_)
            ¬ (uv.1 out.1 ≠ uv.2 out.1 ∧ ax out.1 out.2 ≠ by_ out.1 out.2) := by
          simp only [AB, mem_filter, mem_univ, true_and]
          exact ⟨⟨hu, hv⟩, hbad⟩
        have hpos : 0 < failOf (z, δ) := card_pos.mpr ⟨(u, v), hmem⟩
        omega
      let fA : BitString k → KWURInput k m := fun u => (u, eirsBlockSplice u z δ)
      let fB : BitString k → KWURInput k m := fun v => (v, eirsBlockSplice v z δ)
      let p' : KWProtocol (Fin k) := (p.comap fA fB).map Prod.fst
      have hsolves : p'.Solves DiffersAt {u | f u = true} {v | f v = false} := by
        intro u hu v hv
        simp only [p', Protocol.run_map, Protocol.run_comap, fA, fB, DiffersAt]
        exact (hok u v hu hv).1
      have hcomp : (p'.kwFormula {u | f u = true} {v | f v = false}).Computes interpretation f := by
        intro u
        cases hfu : f u
        · exact Protocol.eval_kwFormula_of_mem_right hsolves hfu
        · exact Protocol.eval_kwFormula_of_mem_left hsolves hfu
      refine (formulaSize_le hcomp).trans ?_
      refine leafSize_kwFormula_comap_map_le p fA fB {u | f u = true} {v | f v = false}
        (fun out => out.2 = δ out.1) fun u hu v hv => ?_
      have hbit := (hok u v hu hv).2
      by_contra hne
      rw [eirsBlockSplice_eq_of_ne_delta u z δ _ hne,
        eirsBlockSplice_eq_of_ne_delta v z δ _ hne] at hbit
      exact hbit rfl
    · have h1 : 1 ≤ failOf (z, δ) := Nat.pos_of_ne_zero hfail
      exact le_add_of_le_right (Nat.le_mul_of_pos_right _ h1)
  have hcardU : Fintype.card U = (m * 2 ^ m) ^ k := by
    simp only [U, Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
      Fintype.card_bool]
    rw [mul_pow, mul_comm]
  have hsum_fail : ∑ zδ : U, failOf zδ = eirsFailures f p := by
    simp only [eirsFailures, failOf, card_filter, AB]
    rw [sum_product_right]
  have hsum := sum_le_sum fun zδ (_ : zδ ∈ (univ : Finset U)) => hpoint zδ
  rwa [sum_const, card_univ, hcardU, smul_eq_mul, mul_comm, sum_add_distrib,
    sum_matchingLeafCount_delta, ← mul_sum, hsum_fail] at hsum

/-! ### 4. Seeded public-coin lower and upper bounds for `KW_f ⋄ UR_m` -/

private theorem exists_sensitive_pair {k : ℕ} {f : BooleanFunction k}
    (hf : Function.Surjective f) :
    ∃ (u v : BitString k) (j₀ : Fin k),
      f u = true ∧ f v = false ∧ u j₀ ≠ v j₀ ∧ ∀ j : Fin k, j ≠ j₀ → u j = v j := by
  obtain ⟨u₁, hu₁⟩ := hf true
  obtain ⟨v₁, hv₁⟩ := hf false
  let w : ℕ → BitString k := fun t i => if i.val < t then v₁ i else u₁ i
  have hw0 : w 0 = u₁ := by
    funext i
    simp [w]
  have hwk : w k = v₁ := by
    funext i
    simp [w, i.isLt]
  have hex : ∀ t ≤ k, f (w t) = false → ∃ s < t, f (w s) = true ∧ f (w (s + 1)) = false := by
    intro t
    induction t with
    | zero =>
      intro _ hf0
      rw [hw0, hu₁] at hf0
      exact Bool.noConfusion hf0
    | succ t ih =>
      intro ht hft
      cases h : f (w t)
      · obtain ⟨s, hs, h1, h2⟩ := ih (by omega) h
        exact ⟨s, by omega, h1, h2⟩
      · exact ⟨t, Nat.lt_succ_self t, h, hft⟩
  obtain ⟨s, hs, hfs, hfs1⟩ := hex k le_rfl (by rwa [hwk])
  refine ⟨w s, w (s + 1), ⟨s, hs⟩, hfs, hfs1, ?_, ?_⟩
  · intro heq
    have hweq : w s = w (s + 1) := by
      funext j
      by_cases hj : j.val = s
      · have hj' : j = ⟨s, hs⟩ := Fin.ext hj
        rw [hj']
        exact heq
      · simp only [w]
        have hiff : (j.val < s) ↔ (j.val < s + 1) := by omega
        by_cases hlt : j.val < s
        · simp [hlt, hiff.mp hlt]
        · simp [hlt, mt hiff.mpr hlt]
    rw [hweq, hfs1] at hfs
    exact Bool.noConfusion hfs
  · intro j hj
    have hjv : j.val ≠ s := fun h => hj (Fin.ext h)
    simp only [w]
    have hiff : (j.val < s) ↔ (j.val < s + 1) := by omega
    by_cases hlt : j.val < s
    · simp [hlt, hiff.mp hlt]
    · simp [hlt, mt hiff.mpr hlt]

/-- AM–GM bound on `true`/`false` input pairs of any `k`-bit Boolean function (`k ≥ 1`). -/
private theorem card_true_false_pairs_le_four_pow {k : ℕ} [NeZero k] (f : BooleanFunction k) :
    (univ.filter fun uv : BitString k × BitString k => f uv.1 = true ∧ f uv.2 = false).card ≤
      4 ^ (k - 1) := by
  let A := univ.filter fun u : BitString k => f u = true
  let B := univ.filter fun v : BitString k => f v = false
  have hAB_prod :
      (univ.filter fun uv : BitString k × BitString k => f uv.1 = true ∧ f uv.2 = false) =
        A ×ˢ B := by
    ext ⟨u, v⟩
    simp [A, B]
  have hsum_AB : A.card + B.card = 2 ^ k := by
    rw [← card_union_of_disjoint]
    · have hunion : A ∪ B = univ := by
        ext u
        simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases f u <;> simp
      rw [hunion, card_univ, BitString.card]
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [A, B, mem_filter, mem_univ, true_and] at h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
  have h4ab : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
    have h := two_mul_le_sq_add_sq A.card B.card
    have h1 : (A.card + B.card) ^ 2 = A.card ^ 2 + B.card ^ 2 + 2 * A.card * B.card := by ring
    have h2 : 4 * (A.card * B.card) = 2 * A.card * B.card + 2 * A.card * B.card := by ring
    omega
  have hk : k = (k - 1) + 1 := by
    have := NeZero.pos k
    omega
  have h4k : (2 ^ k) ^ 2 = 4 * 4 ^ (k - 1) := by
    calc
      (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      _ = 4 * 4 ^ (k - 1) := by conv_lhs => rw [hk, pow_succ, mul_comm]
  rw [hAB_prod, card_product]
  rw [hsum_AB, h4k] at h4ab
  exact Nat.le_of_mul_le_mul_left h4ab (by decide)

private theorem sum_eirsFailures_le_of_per_input_err {k m r : ℕ} [NeZero k]
    (f : BooleanFunction k) {S : Type*} [Fintype S]
    (ps : S → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (herr : ∀ u v : BitString k, f u = true → f v = false →
      ∀ x y : Fin k → BitString m, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun s : S =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card S)
    (hr : 2 * 4 ^ (k - 1) ≤ 2 ^ r) :
    2 * ∑ s : S, eirsFailures f (ps s) ≤ (m * 2 ^ m) ^ k * Fintype.card S := by
  let AB : Finset (BitString k × BitString k) :=
    univ.filter fun uv => f uv.1 = true ∧ f uv.2 = false
  let U := (Fin k → BitString m) × (Fin k → Fin m)
  have hcardU : Fintype.card U = (m * 2 ^ m) ^ k := by
    simp only [U, Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
      Fintype.card_bool]
    rw [mul_pow, mul_comm]
  have herr_sum :
      2 ^ r * ∑ s : S, eirsFailures f (ps s) ≤ AB.card * (m * 2 ^ m) ^ k * Fintype.card S := by
    simp only [eirsFailures, card_filter]
    rw [sum_comm, mul_sum]
    calc
      ∑ q ∈ AB ×ˢ (univ : Finset U),
          2 ^ r * ∑ s : S,
            (if ¬ (q.1.1 ((ps s).run (q.1.1, eirsBlockSplice q.1.1 q.2.1 q.2.2)
                  (q.1.2, eirsBlockSplice q.1.2 q.2.1 q.2.2)).1 ≠
                q.1.2 ((ps s).run (q.1.1, eirsBlockSplice q.1.1 q.2.1 q.2.2)
                  (q.1.2, eirsBlockSplice q.1.2 q.2.1 q.2.2)).1 ∧
              eirsBlockSplice q.1.1 q.2.1 q.2.2
                  ((ps s).run (q.1.1, eirsBlockSplice q.1.1 q.2.1 q.2.2)
                    (q.1.2, eirsBlockSplice q.1.2 q.2.1 q.2.2)).1
                  ((ps s).run (q.1.1, eirsBlockSplice q.1.1 q.2.1 q.2.2)
                    (q.1.2, eirsBlockSplice q.1.2 q.2.1 q.2.2)).2 ≠
              eirsBlockSplice q.1.2 q.2.1 q.2.2
                  ((ps s).run (q.1.1, eirsBlockSplice q.1.1 q.2.1 q.2.2)
                    (q.1.2, eirsBlockSplice q.1.2 q.2.1 q.2.2)).1
                  ((ps s).run (q.1.1, eirsBlockSplice q.1.1 q.2.1 q.2.2)
                    (q.1.2, eirsBlockSplice q.1.2 q.2.1 q.2.2)).2)
              then (1 : ℕ) else 0)
        ≤ ∑ _q ∈ AB ×ˢ (univ : Finset U), Fintype.card S := by
            refine sum_le_sum fun ⟨⟨u, v⟩, ⟨z, δ⟩⟩ hq => ?_
            have huv : f u = true ∧ f v = false := (mem_filter.mp (mem_product.mp hq).1).2
            simpa only [card_filter] using
              herr u v huv.1 huv.2 (eirsBlockSplice u z δ) (eirsBlockSplice v z δ)
                (eirsBlockSplice_consistent u v z δ)
      _ = AB.card * (m * 2 ^ m) ^ k * Fintype.card S := by
            rw [sum_const, smul_eq_mul, card_product, card_univ, hcardU]
  have hstep :
      4 ^ (k - 1) * (2 * ∑ s : S, eirsFailures f (ps s)) ≤
        4 ^ (k - 1) * ((m * 2 ^ m) ^ k * Fintype.card S) := by
    calc
      4 ^ (k - 1) * (2 * ∑ s : S, eirsFailures f (ps s))
        = (2 * 4 ^ (k - 1)) * ∑ s : S, eirsFailures f (ps s) := by ring
      _ ≤ 2 ^ r * ∑ s : S, eirsFailures f (ps s) := Nat.mul_le_mul_right _ hr
      _ ≤ AB.card * (m * 2 ^ m) ^ k * Fintype.card S := herr_sum
      _ ≤ 4 ^ (k - 1) * (m * 2 ^ m) ^ k * Fintype.card S :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_true_false_pairs_le_four_pow f))
      _ = 4 ^ (k - 1) * ((m * 2 ^ m) ^ k * Fintype.card S) := by ring
  exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by decide))

/-- **Seeded public-coin leaf-count lower bound for `KW_f ⋄ UR_m`:** under the confidence threshold
`2 * 4 ^ (k - 1) ≤ 2 ^ r` (i.e. `r ≥ 2 * k - 1`), any finite-seed protocol family `ps` with
`≤ L` leaves per seed and per-input error `≤ 2 ^ (-r)` on two-sided-consistent inputs
(`∀ j, u j = v j ↔ x j = y j`) satisfies `m * formulaSize f ≤ 2 * L` (hence
`m * formulaSize f ≤ 2 * 2 ^ d` when every seed has depth `≤ d`). Combined with
`seeded_kwUniversalCompose_error_lower_bound` (`r ≤ m`) and
`exists_seeded_kwUniversalCompose_protocol`, the inner cost is `Θ(log m + r)` throughout
`2 * k - 1 ≤ r ≤ m`; when `r > m` (with `r ≥ 2 * k - 1`) this leaf bound continues to hold while
the error bound saturates. -/
theorem seeded_kwUniversalCompose_leaf_lower_bound {k m r L : ℕ} [NeZero k]
    (f : BooleanFunction k) {S : Type*} [Fintype S] [Nonempty S]
    (ps : S → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (hleaf : ∀ s, (ps s).leafCount ≤ L)
    (herr : ∀ u v : BitString k, f u = true → f v = false →
      ∀ x y : Fin k → BitString m, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun s : S =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card S)
    (hr : 2 * 4 ^ (k - 1) ≤ 2 ^ r) :
    m * formulaSize f ≤ 2 * L := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  have hSpos : 0 < Fintype.card S := Fintype.card_pos
  have h2fail := sum_eirsFailures_le_of_per_input_err f ps herr hr
  have heach : ∀ s : S,
      formulaSize f * (m * 2 ^ m) ^ k ≤
        2 ^ m * (m * 2 ^ m) ^ (k - 1) * L + formulaSize f * eirsFailures f (ps s) := fun s =>
    (formulaSize_mul_le_leafCount_add_eirsFailures f (ps s)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hleaf s)) _)
  have havg := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) => heach s
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← mul_sum] at havg
  have h2avg :
      2 * (Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k)) ≤
        2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) +
          formulaSize f * ((m * 2 ^ m) ^ k * Fintype.card S) := by
    calc
      2 * (Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k))
        ≤ 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L) +
            formulaSize f * ∑ s : S, eirsFailures f (ps s)) := Nat.mul_le_mul_left 2 havg
      _ = 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) +
            formulaSize f * (2 * ∑ s : S, eirsFailures f (ps s)) := by ring
      _ ≤ 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) +
            formulaSize f * ((m * 2 ^ m) ^ k * Fintype.card S) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h2fail) _
  have hsub :
      Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k) ≤
        2 * Fintype.card S * 2 ^ m * (m * 2 ^ m) ^ (k - 1) * L := by
    have h1 : formulaSize f * ((m * 2 ^ m) ^ k * Fintype.card S) =
        Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k) := by ring
    have h2 : 2 * (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1) * L)) =
        2 * Fintype.card S * 2 ^ m * (m * 2 ^ m) ^ (k - 1) * L := by ring
    omega
  have hk : k = (k - 1) + 1 := by
    have := NeZero.pos k
    omega
  have hpow : (m * 2 ^ m) ^ k = m * (2 ^ m * (m * 2 ^ m) ^ (k - 1)) := by
    conv_lhs => rw [hk, pow_succ]
    ring
  have hfactor_pos : 0 < Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1)) :=
    Nat.mul_pos hSpos
      (Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.pow_pos (Nat.mul_pos hmpos (Nat.pow_pos (by decide)))))
  have hmul_cancel :
      (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1))) * (m * formulaSize f) ≤
        (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1))) * (2 * L) := by
    calc
      (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1))) * (m * formulaSize f)
        = Fintype.card S * (formulaSize f * (m * (2 ^ m * (m * 2 ^ m) ^ (k - 1)))) := by ring
      _ = Fintype.card S * (formulaSize f * (m * 2 ^ m) ^ k) := by rw [← hpow]
      _ ≤ 2 * Fintype.card S * 2 ^ m * (m * 2 ^ m) ^ (k - 1) * L := hsub
      _ = (Fintype.card S * (2 ^ m * (m * 2 ^ m) ^ (k - 1))) * (2 * L) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_cancel hfactor_pos

/-- **Seeded public-coin error-parameter lower bound for `KW_f ⋄ UR_m`:** for any surjective
`f : BooleanFunction k` and `r ≤ m`, any finite-seed protocol family `ps` with `≤ L` leaves per
seed and per-input error `≤ 2 ^ (-r)` on two-sided-consistent inputs
(`∀ j, u j = v j ↔ x j = y j`) satisfies `2 ^ r ≤ 4 * L` (hence `2 ^ r ≤ 4 * 2 ^ d` when every
seed has depth `≤ d`), via embedding `UR_m` on a single sensitive coordinate of `f`. This holds
for all `r ≤ m` even below the `r ≥ 2 * k - 1` threshold of
`seeded_kwUniversalCompose_leaf_lower_bound`, and saturates at `r = m` since deterministic `UR_m`
uses `O(m)` bits with zero error. -/
theorem seeded_kwUniversalCompose_error_lower_bound {k m r L : ℕ}
    {f : BooleanFunction k} (hf : Function.Surjective f) {S : Type*} [Fintype S] [Nonempty S]
    (ps : S → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m))
    (hleaf : ∀ s, (ps s).leafCount ≤ L)
    (herr : ∀ u v : BitString k, f u = true → f v = false →
      ∀ x y : Fin k → BitString m, (∀ j, u j = v j ↔ x j = y j) →
        2 ^ r * (univ.filter fun s : S =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤ Fintype.card S)
    (hrm : r ≤ m) :
    2 ^ r ≤ 4 * L := by
  have hSpos : 0 < Fintype.card S := Fintype.card_pos
  obtain ⟨u₀, v₀, j₀, hu₀, hv₀, hj₀, hagree⟩ := exists_sensitive_pair hf
  let embedA (a : BitString m) : KWURInput k m :=
    (u₀, fun j => if j = j₀ then a else fun _ => false)
  let embedB (b : BitString m) : KWURInput k m :=
    (v₀, fun j => if j = j₀ then b else fun _ => false)
  let qs (s : S) : Protocol (BitString m) (BitString m) (Fin m) :=
    ((ps s).comap embedA embedB).map Prod.snd
  have hq_fail : ∀ (s : S) (a b : BitString m), a ≠ b →
      a ((qs s).run a b) = b ((qs s).run a b) →
      let out := (ps s).run (embedA a) (embedB b)
      ¬ (u₀ out.1 ≠ v₀ out.1 ∧ (embedA a).2 out.1 out.2 ≠ (embedB b).2 out.1 out.2) := by
    intro s a b _ hfa
    dsimp only
    rintro ⟨huv, hbit⟩
    have hi : ((ps s).run (embedA a) (embedB b)).1 = j₀ := by
      by_contra hne
      exact huv (hagree _ hne)
    have hrun : (qs s).run a b = ((ps s).run (embedA a) (embedB b)).2 := by
      simp [qs]
    rw [hrun] at hfa
    simp only [embedA, embedB, hi, ↓reduceIte] at hbit
    exact hbit hfa
  have hq_err_sum :
      2 ^ r * ∑ s : S, universalRelFailures (qs s) ≤ 4 ^ m * Fintype.card S := by
    simp only [universalRelFailures, card_filter]
    rw [sum_comm, mul_sum]
    calc
      ∑ ab ∈ (univ : Finset (BitString m)) ×ˢ (univ : Finset (BitString m)),
          2 ^ r * ∑ s : S,
            (if ab.1 ≠ ab.2 ∧ ab.1 ((qs s).run ab.1 ab.2) = ab.2 ((qs s).run ab.1 ab.2)
              then (1 : ℕ) else 0)
        ≤ ∑ _ab ∈ (univ : Finset (BitString m)) ×ˢ (univ : Finset (BitString m)),
            Fintype.card S := by
            refine sum_le_sum fun ⟨a, b⟩ _ => ?_
            by_cases hab : a = b
            · subst hab
              simp
            · have hcons : ∀ j : Fin k, u₀ j = v₀ j ↔
                  (embedA a).2 j = (embedB b).2 j := by
                intro j
                by_cases hj : j = j₀
                · subst hj
                  simp [embedA, embedB, hj₀, hab]
                · simp [embedA, embedB, hj, hagree j hj]
              have hsub :
                  (univ.filter fun s : S =>
                    a ≠ b ∧ a ((qs s).run a b) = b ((qs s).run a b)) ⊆
                  (univ.filter fun s : S =>
                    let out := (ps s).run (embedA a) (embedB b)
                    ¬ (u₀ out.1 ≠ v₀ out.1 ∧
                      (embedA a).2 out.1 out.2 ≠ (embedB b).2 out.1 out.2)) := by
                intro s hs
                simp only [mem_filter, mem_univ, true_and] at hs ⊢
                exact hq_fail s a b hs.1 hs.2
              have hle := herr u₀ v₀ hu₀ hv₀ (embedA a).2 (embedB b).2 hcons
              simpa only [card_filter] using
                (Nat.mul_le_mul_left (2 ^ r) (card_le_card hsub)).trans hle
      _ = 4 ^ m * Fintype.card S := by
            rw [sum_const, smul_eq_mul, card_product, card_univ, BitString.card]
            have h4m : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; rfl
            rw [h4m]
  have hcs_each : ∀ s : S,
      4 ^ m ≤ 2 * L * (universalRelFailures (qs s) + 2 ^ m) := by
    intro s
    have hqs_leaf : (qs s).leafCount ≤ L := by
      simpa only [qs, Protocol.leafCount_map, Protocol.leafCount_comap] using hleaf s
    exact (universalRel_leafCount_lower_bound (qs s)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hqs_leaf))
  have hcs_avg := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) => hcs_each s
  rw [sum_const, card_univ, smul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul] at hcs_avg
  have h2rm : 2 ^ r * 2 ^ m ≤ 4 ^ m := by
    have hle : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrm
    have h4m : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; rfl
    exact (Nat.mul_le_mul_right (2 ^ m) hle).trans_eq h4m
  have hfinal :
      (Fintype.card S * 4 ^ m) * 2 ^ r ≤ (Fintype.card S * 4 ^ m) * (4 * L) := by
    calc
      (Fintype.card S * 4 ^ m) * 2 ^ r
        = 2 ^ r * (Fintype.card S * 4 ^ m) := by ring
      _ ≤ 2 ^ r * (2 * L *
            ((∑ s : S, universalRelFailures (qs s)) + Fintype.card S * 2 ^ m)) :=
          Nat.mul_le_mul_left _ hcs_avg
      _ = 2 * L * (2 ^ r * (∑ s : S, universalRelFailures (qs s)) +
            Fintype.card S * (2 ^ r * 2 ^ m)) := by ring
      _ ≤ 2 * L * (4 ^ m * Fintype.card S + Fintype.card S * 4 ^ m) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hq_err_sum (Nat.mul_le_mul_left _ h2rm))
      _ = (Fintype.card S * 4 ^ m) * (4 * L) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.mul_pos hSpos (Nat.pow_pos (by decide)))

/-- **Seeded public-coin upper bound for `KW_f ⋄ UR_m` under one-sided KRW consistency:** composing
a depth-optimal `KW_f` protocol with `frpuUniversalProtocol m r hm` via `Protocol.bind` achieves
depth `≤ formulaDepth f + 20 * Nat.clog 2 m + 20 * r` and per-input error `≤ 2 ^ (-(r + 1))` on all
inputs satisfying standard one-sided KRW consistency `∀ j, u j ≠ v j → x j ≠ y j` (matching
`Cslib.Communication.KWUniversalCompose` in
`CslibFrontier/Computability/Communication/KRWUniversal.lean`), matching the inner `Θ(log m + r)`
lower bounds of `seeded_kwUniversalCompose_leaf_lower_bound` and
`seeded_kwUniversalCompose_error_lower_bound` throughout `2 * k - 1 ≤ r ≤ m`. -/
theorem exists_seeded_kwUniversalCompose_protocol {k m r : ℕ} [NeZero k] (hm : 1 ≤ m)
    (f : BooleanFunction k) :
    ∃ ps : FRPUSeed m r → Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m),
      (∀ s, (ps s).depth ≤ formulaDepth f + 20 * Nat.clog 2 m + 20 * r) ∧
      ∀ u v : BitString k, f u = true → f v = false →
        ∀ x y : Fin k → BitString m, (∀ j, u j ≠ v j → x j ≠ y j) →
          2 ^ (r + 1) * (univ.filter fun s : FRPUSeed m r =>
            let out := (ps s).run (u, x) (v, y)
            ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)).card ≤
              Fintype.card (FRPUSeed m r) := by
  obtain ⟨F, hF, hFd⟩ := exists_computes_depthWith_eq_formulaDepth f
  obtain ⟨pKW, hpKW, hpKWd⟩ := exists_kwProtocol_of_computes hF
  let ps (s : FRPUSeed m r) : Protocol (KWURInput k m) (KWURInput k m) (Fin k × Fin m) :=
    (pKW.comap Prod.fst Prod.fst).bind fun j =>
      ((frpuUniversalProtocol m r hm s).comap (fun ax => ax.2 j) (fun by_ => by_.2 j)).map (j, ·)
  refine ⟨ps, fun s => ?_, fun u v hu hv x y hcons => ?_⟩
  · have hfrpu := depth_frpuUniversalProtocol_le (n := m) (k := r) hm s
    have hb : (ps s).depth ≤ (pKW.comap Prod.fst Prod.fst).depth + (20 * Nat.clog 2 m + 20 * r) :=
      Protocol.depth_bind_le fun j => by
        simpa only [Protocol.depth_map, Protocol.depth_comap] using hfrpu
    simp only [Protocol.depth_comap] at hb
    omega
  · let j : Fin k := pKW.run u v
    have huj : u j ≠ v j := hpKW u hu v hv
    have hfrpu := frpuUniversalProtocol_error_le (n := m) (k := r) hm (hcons j huj)
    have hfilter :
        (univ.filter fun s : FRPUSeed m r =>
          let out := (ps s).run (u, x) (v, y)
          ¬ (u out.1 ≠ v out.1 ∧ x out.1 out.2 ≠ y out.1 out.2)) =
        (univ.filter fun s : FRPUSeed m r =>
          let i := (frpuUniversalProtocol m r hm s).run (x j) (y j)
          x j i = y j i) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, ps, Protocol.run_bind, Protocol.run_map,
        Protocol.run_comap]
      change ¬ (u j ≠ v j ∧ x j ((frpuUniversalProtocol m r hm s).run (x j) (y j)) ≠
        y j ((frpuUniversalProtocol m r hm s).run (x j) (y j))) ↔ _
      exact ⟨fun h => by by_contra hne; exact h ⟨huj, hne⟩, fun heq h => h.2 heq⟩
    rw [hfilter]
    exact hfrpu

end Cslib.Circuits.Boolean
