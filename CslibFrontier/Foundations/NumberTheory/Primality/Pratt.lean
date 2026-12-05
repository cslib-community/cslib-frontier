/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

/-!
# Pratt primality certificates

A Pratt certificate proves that a number is prime by Lucas's converse of Fermat's theorem
(Mathlib's `lucas_primality`): `p` is prime if some `a` has `a ^ (p - 1) = 1 (mod p)` and
`a ^ ((p - 1) / q) ≠ 1 (mod p)` for every prime `q` dividing `p - 1`. The prime factors of
`p - 1` are certified the same way, recursively. Pratt gives his rules for such proofs on p. 215
of his paper; Theorems 1 and 2 (pp. 216-217) together show that the rules are sound and complete
and that the proofs have polynomial size.

Here a certificate is a list of steps (`Cslib.Pratt.Step`), each a number with its witness `a`
and the prime factorization of `p - 1` (with multiplicity). This step format is a variant of
Pratt's rules, not his system itself: each step carries the whole factorization of `p - 1` at
once, checked by multiplying it out. A step may use as factors only the
numbers of earlier steps, and the factorization is checked by multiplying it out, so every prime
divisor of `p - 1` occurs in it. The checker (`Cslib.Pratt.check`) uses only `Nat.powMod`,
products and comparisons, so `decide +kernel` evaluates it with GMP arithmetic. The step for `2`
has the witness `1` and no factors.

## Main definitions

* `Cslib.Pratt.Step`, `Cslib.Pratt.Step.check`, `Cslib.Pratt.check`, `Cslib.Pratt.Certifies`.

## Main results

* `Cslib.Pratt.prime_of_check`, `Cslib.Pratt.prime_of_certifies`: the numbers of a valid
  certificate are prime.

## References

* [V. R. Pratt, *Every prime has a succinct certificate*, rules p. 215, Theorems 1-2,
  pp. 216-217][Pratt1975]
-/

@[expose] public section

namespace Cslib.Pratt

/-- One step of a Pratt certificate: a number `prime` claimed prime, a `witness` of order
`prime - 1` modulo `prime`, and the prime factors of `prime - 1`, with multiplicity. -/
structure Step where
  /-- The number certified prime. -/
  prime : ℕ
  /-- An element of multiplicative order `prime - 1` modulo `prime`. -/
  witness : ℕ
  /-- The prime factors of `prime - 1`, with multiplicity. -/
  factors : List ℕ
  deriving DecidableEq, Repr

/-- **The check of one step**, given the numbers `known` certified prime by earlier steps: every
factor is known, the factors multiply to `prime - 1`, the witness has
`witness ^ (prime - 1) = 1` and `witness ^ ((prime - 1) / q) ≠ 1` modulo `prime` for every
factor `q`. -/
def Step.check (known : List ℕ) (s : Step) : Bool :=
  s.factors.all known.contains && s.factors.prod == s.prime - 1 &&
    Nat.powMod s.witness (s.prime - 1) s.prime == 1 &&
    s.factors.all fun q => Nat.powMod s.witness ((s.prime - 1) / q) s.prime != 1

/-- The check of the steps, in order, after the steps that certified `known`. -/
def checkFrom : List ℕ → List Step → Bool
  | _, [] => true
  | known, s :: ss => s.check known && checkFrom (s.prime :: known) ss

/-- **A valid certificate**: every step checks, with the earlier steps' numbers known. -/
def check (cert : List Step) : Bool := checkFrom [] cert

/-- **`cert` certifies `p`**: it is valid and has a step for `p`. -/
def Certifies (cert : List Step) (p : ℕ) : Bool := check cert && cert.any (·.prime == p)

/-- A step that checks against known primes certifies a prime. -/
theorem Step.prime_of_check {known : List ℕ} (hk : ∀ q ∈ known, q.Prime) {s : Step}
    (h : s.check known = true) : s.prime.Prime := by
  simp only [Step.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hknown, hprod⟩, hpow⟩, hne⟩ := h
  have hfp : ∀ r ∈ s.factors, r.Prime := fun r hr => hk r (hknown r hr)
  have hp1 : 1 ≤ s.prime - 1 := by
    rw [← hprod]
    exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero fun h0 => Nat.not_prime_zero (hfp 0 h0))
  refine lucas_primality s.prime (s.witness : ZMod s.prime) ?_ fun q hq hqd => ?_
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def, hpow, Nat.cast_one]
  · rw [← hprod] at hqd
    have hr := mem_list_primes_of_dvd_prod (Nat.prime_iff.1 hq)
      (fun r hr => Nat.prime_iff.1 (hfp r hr)) hqd
    intro h1
    have h2 : ((s.witness ^ ((s.prime - 1) / q) : ℕ) : ZMod s.prime) =
        ((1 : ℕ) : ZMod s.prime) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact h1
    rw [ZMod.natCast_eq_natCast_iff', ← Nat.powMod_def, Nat.one_mod_eq_one.2 (by omega)] at h2
    exact hne q hr h2

private theorem prime_of_checkFrom (cert : List Step) : ∀ known : List ℕ,
    (∀ q ∈ known, q.Prime) → checkFrom known cert = true → ∀ s ∈ cert, s.prime.Prime := by
  induction cert with
  | nil => simp
  | cons s ss ih =>
    intro known hk h
    rw [checkFrom, Bool.and_eq_true] at h
    have hs := Step.prime_of_check hk h.1
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hs
    · exact ih _ (by simpa [hs] using hk) h.2 t ht

/-- **Soundness of Pratt certificates**: every step of a valid certificate is prime. -/
theorem prime_of_check {cert : List Step} (h : check cert = true) {s : Step} (hs : s ∈ cert) :
    s.prime.Prime :=
  prime_of_checkFrom cert [] (by simp) h s hs

/-- A number certified by a valid certificate is prime. -/
theorem prime_of_certifies {cert : List Step} {p : ℕ} (h : Certifies cert p = true) : p.Prime := by
  rw [Certifies, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨s, hs, hsp⟩ := h.2
  rw [← beq_iff_eq.1 hsp]
  exact prime_of_check h.1 hs

end Cslib.Pratt
