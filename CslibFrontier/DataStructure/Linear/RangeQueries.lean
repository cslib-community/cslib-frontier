/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Linear.Success
public import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Prod

/-!
# Adaptive recovery of disjoint block sums

The raw array has coordinates `I × J`; each block has `Nat.card J` entries. The requested
answer is the sum of every block. Reading fewer than all entries of a block leaves its sum
free, independently of the sums of other unfinished blocks. Thus at most `t` raw-coordinate
probes leave at least `Nat.card I - t / Nat.card J` independent field elements hidden.

The adaptive counting theorem then bounds the fraction of inputs on which all sums are
recovered. Arbitrary input-dependent advice is charged by its alphabet size. The counting
argument counts whole field elements and requires nonempty blocks; it does not charge local
computation or claim a machine running-time bound.

## Main definitions

* `Cslib.DataStructure.Linear.blockSums`: the linear map taking all disjoint block sums.

## Main results

* `Cslib.DataStructure.Linear.pow_sub_div_le_card_residualSpace_blockSums`: at most `t` raw
  probes leave at least `q ^ (k - t / ℓ)` possible changes to the vector of block sums.
* `Cslib.DataStructure.Linear.card_blockSums_success_mul_le`: the adaptive block-sum bound.
* `Cslib.DataStructure.Linear.card_blockSums_success_advice_mul_le`: the bound with arbitrary
  finite input-dependent advice.

The block construction and its reduction to residual-space cardinality are developed here;
the general adaptive linear-storage framework is documented in the imported modules.
-/

public section

namespace Cslib.DataStructure.Linear

open OracleComp

variable {K I J : Type} [Field K] [Fintype J]

/-- The vector of sums of the disjoint blocks of an array indexed by `I × J`. -/
def blockSums : ((I × J) → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i => ∑ j, LinearMap.proj (i, j)

@[simp]
theorem blockSums_apply (x : (I × J) → K) (i : I) :
    blockSums x i = ∑ j, x (i, j) := by
  simp [blockSums]

variable [Fintype I] [DecidableEq I] [DecidableEq J]

private def completeBlocks (S : Finset (I × J)) : Finset I :=
  Finset.univ.filter fun i => ∀ j, (i, j) ∈ S

private theorem completeBlocks_card_mul_le (S : Finset (I × J)) :
    (completeBlocks S).card * Nat.card J ≤ S.card := by
  have hsub : completeBlocks S ×ˢ (Finset.univ : Finset J) ⊆ S := by
    intro c hc
    have hi := (Finset.mem_product.mp hc).1
    exact (Finset.mem_filter.mp hi).2 c.2
  simpa only [Finset.card_product, Finset.card_univ, Nat.card_eq_fintype_card] using
    Finset.card_le_card hsub

private theorem pow_unfinished_le_card_residualSpace [Finite K] (S : Finset (I × J)) :
    Nat.card K ^ (Nat.card I - (completeBlocks S).card) ≤
      Nat.card (residualSpace (fun c : I × J => LinearMap.proj c)
        (blockSums (K := K)) S) := by
  classical
  let U : Finset I := Finset.univ \ completeBlocks S
  have hUcard : U.card = Nat.card I - (completeBlocks S).card := by
    simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ (completeBlocks S))]
  have hmissing : ∀ i : U, ∃ j : J, (i.val, j) ∉ S := by
    intro i
    have hi := (Finset.mem_sdiff.mp i.property).2
    simpa only [completeBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] using hi
  let missing (i : U) : J := Classical.choose (hmissing i)
  have hmissing' (i : U) : (i.val, missing i) ∉ S := Classical.choose_spec (hmissing i)
  let place (z : U → K) (c : I × J) : K :=
    if hi : c.1 ∈ U then
      if c.2 = missing ⟨c.1, hi⟩ then z ⟨c.1, hi⟩ else 0
    else 0
  have hplace (z : U → K) (i : U) : blockSums (place z) i.val = z i := by
    simp [place, i.property]
  have hzero (z : U → K) (c : I × J) (hc : c ∈ S) : place z c = 0 := by
    by_cases hi : c.1 ∈ U
    · have hj : c.2 ≠ missing ⟨c.1, hi⟩ := by
        intro heq
        apply hmissing' ⟨c.1, hi⟩
        simpa only [← heq, Prod.eta] using hc
      simp [place, hi, hj]
    · simp [place, hi]
  let embed : (U → K) → residualSpace (fun c : I × J => LinearMap.proj c)
      (blockSums (K := K)) S := fun z =>
    ⟨blockSums (place z), by
      rw [mem_residualSpace]
      exact ⟨place z, fun c hc => hzero z c hc, rfl⟩⟩
  have hinj : Function.Injective embed := by
    intro z z' hz
    funext i
    have hi := congrFun (congrArg Subtype.val hz) i.val
    change blockSums (place z) i.val = blockSums (place z') i.val at hi
    simpa only [hplace] using hi
  have hcard := Nat.card_le_card_of_injective embed hinj
  simpa only [Nat.card_fun, Nat.card_eq_finsetCard, hUcard] using hcard

omit [Fintype I] [DecidableEq I] [DecidableEq J]

variable [Finite I]

/-- An array with `k` disjoint blocks of `ℓ > 0` field elements retains at least
`q ^ (k - t / ℓ)` possible changes to its block sums after reading at most `t` raw entries.
An unfinished block supplies one independently assignable sum. -/
theorem pow_sub_div_le_card_residualSpace_blockSums [Finite K] [Nonempty J]
    (S : Finset (I × J)) {t : ℕ} (hS : S.card ≤ t) :
    Nat.card K ^ (Nat.card I - t / Nat.card J) ≤
      Nat.card (residualSpace (fun c : I × J => LinearMap.proj c)
        (blockSums (K := K)) S) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hcomplete : (completeBlocks S).card ≤ t / Nat.card J :=
    (Nat.le_div_iff_mul_le (Nat.card_pos (α := J))).2
      ((completeBlocks_card_mul_le S).trans hS)
  exact (Nat.pow_le_pow_right (Nat.card_pos (α := K))
    (Nat.sub_le_sub_left hcomplete (Nat.card I))).trans
      (pow_unfinished_le_card_residualSpace S)

/-- Recovering all `k` disjoint block sums using at most `t` raw-coordinate reads succeeds
on at most a `1 / q ^ (k - t / ℓ)` fraction of uniform inputs. The displayed natural-number
inequality avoids division and counts every adaptive execution, including repeated reads. -/
theorem card_blockSums_success_mul_le [Finite K] [Nonempty J]
    (program : OracleComp (fun _ : I × J => K) (I → K)) {t : ℕ}
    (hquery : ∀ x : (I × J) → K, (queriesWith (fun c => x c) program).length ≤ t) :
    Nat.card K ^ (Nat.card I - t / Nat.card J) *
      Nat.card {x : (I × J) → K //
        interpret (m := Id) (fun c => x c) program = blockSums x} ≤
      Nat.card K ^ (Nat.card I * Nat.card J) := by
  classical
  have h := card_success_mul_le (fun c : I × J => LinearMap.proj c)
    (blockSums (K := K)) program hquery
    (fun S hS => pow_sub_div_le_card_residualSpace_blockSums S hS)
  simpa only [LinearMap.proj_apply, Nat.card_fun, Nat.card_prod] using h

/-- Giving arbitrary input-dependent advice from a finite alphabet `H` multiplies the
block-sum success bound by at most `Nat.card H`. Every fixed advice value selects a decoder
that respects the raw-coordinate query budget on all inputs. -/
theorem card_blockSums_success_advice_mul_le [Finite K] [Nonempty J]
    {H : Type} [Finite H] (program : H → OracleComp (fun _ : I × J => K) (I → K))
    (advice : ((I × J) → K) → H) {t : ℕ}
    (hquery : ∀ h (x : (I × J) → K),
      (queriesWith (fun c => x c) (program h)).length ≤ t) :
    Nat.card K ^ (Nat.card I - t / Nat.card J) *
      Nat.card {x : (I × J) → K //
        interpret (m := Id) (fun c => x c) (program (advice x)) = blockSums x} ≤
      Nat.card H * Nat.card K ^ (Nat.card I * Nat.card J) := by
  classical
  have h := card_success_advice_mul_le (fun c : I × J => LinearMap.proj c)
    (blockSums (K := K)) program advice hquery
    (fun S hS => pow_sub_div_le_card_residualSpace_blockSums S hS)
  simpa only [LinearMap.proj_apply, Nat.card_fun, Nat.card_prod] using h

end Cslib.DataStructure.Linear
