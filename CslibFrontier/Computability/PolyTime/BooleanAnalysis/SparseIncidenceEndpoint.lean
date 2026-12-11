/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkSize
public import CslibFrontier.Computability.GenericRAM.Native.HeavyBranchFold
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.IncidenceSparseCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.IncidenceSparseInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope

/-!
# Counting sparse polynomial systems by contraction

Lemma D.2 of [OpenAI2026ETH] counts common zeros from the supplied monomial lists,
allowing repeated variables within monomials and cancellation of equal monomials over
`𝔽₂`. The resource bounds use the declared number of variables.

## Main results

* `Cslib.Complexity.SubexponentialSAT.IncidenceBranching.exists_sparsePolynomialCounter`
  gives a deterministic native counter in time `poly(n) 2 ^ O(n log log n / √log n)`
  and polynomial workspace at fixed degree and sparsity exponent.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.IncidenceBranching

open Cslib.Circuits.Frontier.IncidenceNetwork Cslib.GenericRAM Turing.MultiTapeTM

/-- **Counting sparse polynomial systems by contraction (Lemma D.2).** At fixed degree `k`
and sparsity exponent `c`, one deterministic machine counts the common zeros of all sparse
multivariate `𝔽₂` listings satisfying the bounds. Its space is polynomial in the number of
declared variables and its time is a polynomial times `2 ^ O(n log log n / √log n)`. -/
theorem exists_sparsePolynomialCounter (k c : ℕ) :
    ∃ (f : ℕ × List (List (List ℕ)) → ℕ)
      (cs : NativeCertificate f (encProd encUnary encSparseSystem) encNat) (A : ℕ),
      ∀ (n : ℕ) (sys : List (List (List ℕ))),
        (∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) → sys.length ≤ c * n →
        (∀ eq ∈ sys, eq.length ≤ Nat.clog 2 n ^ c) →
        (∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k) →
        f (n, sys) = HeavyBranchFold.rootCount n sys ∧
          cs.time (n, sys) ≤ A * (n + 1) ^ A *
            2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt) ∧
          cs.space (n, sys) ≤ A * (n + 1) ^ A := by
  obtain ⟨g, run, a, hrun⟩ := exists_sparseIncidenceCounter k c
  let prep := NativeCertificate.ofPolyTime normalizeSystem_polyTime
  obtain ⟨p, hp, mp, hprep⟩ := exists_mono_poly_cert normalizeSystem_polyTime
  obtain ⟨L, hL, hlen⟩ := exists_sparseInputLength_le k c
  have hpoly : PolyBounded id (fun n => p (L n) + a * (L n + 1) ^ a) := by
    growth_poly
  obtain ⟨b, hb⟩ := hpoly.exists_le_succ_pow
  let A := max a b
  refine ⟨_, run.comp prep, A, fun n sys hv hl hm hd => ?_⟩
  let sys' := sys.map normalizeEquation
  have h' : IsSparseSystem k c n sys' := isSparseSystem_normalizeEquation hv hl hm hd
  obtain ⟨hcount, ht, hs⟩ := hrun n sys' h'
  have hlen' := hlen n sys' h'.vars_lt h'.length_le h'.monomials_le h'.degree_le
  have hlen₀ := hlen n sys hv hl hm hd
  obtain ⟨htp, hsp⟩ := hprep (n, sys)
  have hpre := mp hlen₀
  have hexp : 2 ^ (a * sizeParam n / (Nat.log 2 n).sqrt) ≤
      2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt) :=
    Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (le_max_left ..)))
  have hpost := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right hlen' 1) a)
  have hsize := hb A (le_max_right ..) n
  refine ⟨hcount.trans (rootCount_normalizeEquation n sys), ?_, ?_⟩
  · let B := 2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt)
    have hB : 0 < B := Nat.two_pow_pos _
    calc
      _ ≤ p (L n) + a * (L n + 1) ^ a * B :=
        Nat.add_le_add (htp.trans hpre) (ht.trans (Nat.mul_le_mul hpost hexp))
      _ ≤ (p (L n) + a * (L n + 1) ^ a) * B := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hB) _
      _ ≤ _ := Nat.mul_le_mul_right _ hsize
  · exact (Nat.add_le_add (hsp.trans hpre) (hs.trans hpost)).trans hsize

end Cslib.Complexity.SubexponentialSAT.IncidenceBranching
