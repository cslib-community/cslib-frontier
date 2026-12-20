/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.IncidenceBranching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Sparse input normalization for Lemma D.2

Sorting the variables of each monomial and removing repeated variables preserves its Boolean
value. Equal normalized monomials cancel in pairs. Under the source bounds the bit length of
the supplied lists and unary number of variables is polynomial in the number of variables.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.IncidenceBranching.normalizeEquation` sorts and deduplicates
  each monomial before cancelling repeated monomials modulo two.

## Main results

* `Cslib.Complexity.SubexponentialSAT.IncidenceBranching.rootCount_normalizeEquation` proves
  that normalization preserves the number of common zeros.
* `Cslib.Complexity.SubexponentialSAT.IncidenceBranching.exists_sparseInputLength_le` charges the
  encoded listing to a polynomial in its declared variable count.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.IncidenceBranching

open Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

/-- Multilinearize each listed monomial and cancel repeated monomials modulo two. -/
@[expose] def normalizeEquation (eq : List (List ℕ)) : List (List ℕ) :=
  reduceEquation (eq.map sortDedup)

/-- Preparing a sparse system for the branch solver keeps the declared variable count. -/
theorem normalizeSystem_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => (p.1, p.2.map normalizeEquation))
      (encProd encUnary encSparseSystem) (encProd encUnary encSparseSystem) :=
  (fst encUnary encSparseSystem).prod
    ((computableInPolyTime_reduceEquation.comp computableInPolyTime_sortDedup.map).map.comp
      (snd encUnary encSparseSystem))

theorem evalMonomialList_normalizeEquation (eq : List (List ℕ)) (σ : ℕ → Bool) :
    evalMonomialList (normalizeEquation eq) σ = evalMonomialList eq σ := by
  rw [normalizeEquation, evalMonomialList_reduceEquation]
  induction eq with
  | nil => rfl
  | cons m eq ih =>
    rw [List.map_cons, evalMonomialList_cons, evalMonomialList_cons, ih]
    have hall : (sortDedup m).all σ = m.all σ := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, mem_sortDedup]
    rw [hall]

/-- The raw and normalized lists have exactly the same zeros. -/
theorem rootCount_normalizeEquation (n : ℕ) (sys : List (List (List ℕ))) :
    HeavyBranchFold.rootCount n (sys.map normalizeEquation) = HeavyBranchFold.rootCount n sys := by
  unfold HeavyBranchFold.rootCount
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalSystem_eq_true_iff,
    List.forall_mem_map, evalMonomialList_normalizeEquation]

/-- Normalization preserves all input bounds and produces canonical equations. -/
theorem isSparseSystem_normalizeEquation {k c n : ℕ} {sys : List (List (List ℕ))}
    (hv : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) (hl : sys.length ≤ c * n)
    (hm : ∀ eq ∈ sys, eq.length ≤ Nat.clog 2 n ^ c)
    (hd : ∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k) :
    IsSparseSystem k c n (sys.map normalizeEquation) := by
  have hmem (eq : List (List ℕ)) {m} (h : m ∈ normalizeEquation eq) :
      ∃ u ∈ eq, sortDedup u = m := List.mem_map.mp (mem_of_mem_reduceEquation h)
  constructor
  · simp only [List.forall_mem_map]
    intro eq he m h
    obtain ⟨u, hu, rfl⟩ := hmem eq h
    exact fun v h => hv eq he u hu v (mem_sortDedup.mp h)
  · simp only [List.forall_mem_map]
    refine fun eq _ => ⟨nodup_reduceEquation _, fun m h => ?_⟩
    obtain ⟨u, _, rfl⟩ := hmem eq h
    exact isCanonicalMonomial_sortDedup u
  · simpa using hl
  · simp only [List.forall_mem_map]
    exact fun eq he => (length_reduceEquation_le _).trans (by simpa using hm eq he)
  · simp only [List.forall_mem_map]
    intro eq he m h
    obtain ⟨u, hu, rfl⟩ := hmem eq h
    exact (length_sortDedup_le u).trans (hd eq he u hu)

/-- Under the listing bounds, one polynomial in the variable count bounds the encoded
length uniformly over every sparse input. -/
theorem exists_sparseInputLength_le (k c : ℕ) : ∃ p : ℕ → ℕ, Cslib.PolynomiallyBounded p ∧
    ∀ (n : ℕ) (sys : List (List (List ℕ))),
      (∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) → sys.length ≤ c * n →
      (∀ eq ∈ sys, eq.length ≤ Nat.clog 2 n ^ c) →
      (∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k) →
      (encProd encUnary encSparseSystem (n, sys)).length ≤ p n := by
  let M (n : ℕ) := k * (2 * (n + 1) + 1)
  let Q (n : ℕ) := n ^ c * (2 * M n + 1)
  let L (n : ℕ) := 2 * n + 1 + c * n * (2 * Q n + 1)
  refine ⟨L, ?_, fun n sys hv hl hq hm => ?_⟩
  · dsimp [L, Q, M]
    growth_poly
  · rw [length_encProd]
    simp only [encUnary_apply, List.length_replicate]
    apply Nat.add_le_add_left
    refine (length_encList_le _ _ (b := Q n) fun eq he => ?_).trans
      (Nat.mul_le_mul_right _ hl)
    have hclog : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
    refine (length_encList_le _ _ (b := M n) fun m h => ?_).trans
      (Nat.mul_le_mul_right _ ((hq eq he).trans (Nat.pow_le_pow_left hclog _)))
    exact (length_encList_le _ _ (fun v h' => length_encNat_le_of_le_two_pow
      ((hv eq he m h v h').le.trans Nat.lt_two_pow_self.le))).trans
      (Nat.mul_le_mul_right _ (hm eq he m h))

end Cslib.Complexity.SubexponentialSAT.IncidenceBranching
