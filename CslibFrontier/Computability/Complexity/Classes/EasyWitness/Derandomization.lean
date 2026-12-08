/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEVerifier
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.DerandomizerAgree
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.DerandomizerSize
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardTable
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.MAVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.UniformSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen

/-!
# Derandomizing Merlin–Arthur with a guessed hard witness

The derandomization step of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Let `V` be a
verifier of a language in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`), with witnesses of
length `ℓ x`. Suppose that `NEXP ⊆ P/poly` and that, for every `c`, some instance `x` has a witness
that `V` accepts, but none made of the first `ℓ x` bits of the truth table of a function with at
most `c (|x| + 1) ^ c` gates. Then every language `K` in `MA` has circuits of size `C (n + 1) ^ c₀`
at infinitely many lengths `n`, with `c₀` the uniform exponent for `NE`
(`Cslib.Complexity.EasyWitness.exists_uniform_size_NE_of_NEXP_subset_PPoly`).

The proof guesses a hard instance `x` and a truth table whose first `ℓ x` bits are an accepted
witness, which is hard because `x` has no easy witness, and runs Arthur against all seeds of the
Nisan–Wigderson generator of the table. The resulting language, of
`Cslib.Complexity.EasyWitness.derandomizer`, is in `NE`, so has circuits of size `C' N ^ c₀`;
fixing the prefix `delimit x` gives circuits for `K` at length `n = (|x| + 1) ^ 2`, as often as
there are hard instances, that is, at unboundedly many lengths.

## Main results

* `Cslib.Complexity.EasyWitness.frequently_small_of_hardWitnesses`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Crypto.PRG.NisanWigderson Finset

public section

namespace Cslib.Complexity.EasyWitness.Derandomizer

variable (V : NEVerifier) (q p S : Polynomial ℕ) {U : List Bool × List Bool → Bool}

/-- **The hardness needed is polynomial.** The size of the circuits that the generator of a table
must be hard against is at most `c₁ (|x| + 1) ^ c₁`, when `|z| = (|x| + 1) ^ 2`. -/
private theorem exists_hardness_bound (cG : ℕ) :
    ∃ c₁ : ℕ, ∀ x z : List Bool, z.length = (x.length + 1) ^ 2 →
      cG * (Nat.clog 2 (V.witnessLen x) + S.eval z.length + p.eval z.length + 1) ^ cG ≤
        c₁ * (x.length + 1) ^ c₁ := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  have hF : PolynomiallyBounded fun n : ℕ =>
      cG * (B * (n + 1) + S.eval ((n + 1) ^ 2) + p.eval ((n + 1) ^ 2) + 1) ^ cG := by fun_prop
  obtain ⟨C, d, hCd⟩ := polynomiallyBounded_iff_le.mp hF
  refine ⟨max C d, fun x z hz => ?_⟩
  have hb : Nat.clog 2 (V.witnessLen x) ≤ B * (x.length + 1) :=
    Nat.clog_le_of_le_pow (by have := hB x; omega)
  rw [hz]
  calc cG * (Nat.clog 2 (V.witnessLen x) + S.eval ((x.length + 1) ^ 2) +
        p.eval ((x.length + 1) ^ 2) + 1) ^ cG
      ≤ cG * (B * (x.length + 1) + S.eval ((x.length + 1) ^ 2) +
        p.eval ((x.length + 1) ^ 2) + 1) ^ cG :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ C * (x.length + 1) ^ d := hCd _
    _ ≤ max C d * (x.length + 1) ^ max C d :=
        Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- **Agreement on a hard instance.** For `w = delimit x ++ z` with `|z| = (|x| + 1) ^ 2` and an
instance `x` that has an accepted witness but none that is the truth table of a function hard
enough for the generator, the exponential-time derandomizing language contains `w` exactly when
`z` is in `K`. -/
private theorem mem_language_iff_of_hard {K : Set (List Bool)} {cG : ℕ}
    (hfool : TableGeneratorFools cG) (hMA : IsMerlinArthurVerifier encBits q p U K)
    (hS : ∀ (z : List Bool) (y : Fin (q.eval z.length) → Bool),
      complexity interpretation
        (single fun ρ : BitString (p.eval z.length) => U (z, List.ofFn y ++ List.ofFn ρ)) ≤
        S.eval z.length)
    {x z y₀ : List Bool} (hy₀ : y₀.length = V.witnessLen x) (hVy₀ : V.verify (x, y₀) = true)
    (hz : z.length = (x.length + 1) ^ 2)
    (hhard : ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
      complexity interpretation (single f) ≤
        cG * (Nat.clog 2 (V.witnessLen x) + S.eval z.length + p.eval z.length + 1) ^ cG →
      ¬ V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true) :
    delimit x ++ z ∈ (derandomizer V q p S U).language ↔ z ∈ K := by
  obtain ⟨w, hw⟩ : ∃ w, w = delimit x ++ z := ⟨_, rfl⟩
  have hw1 : undelimit w = x := hw ▸ undelimit_delimit_append _ _
  have hw2 : dropDelimited w = z := hw ▸ dropDelimited_delimit_append _ _
  rw [← hw]
  subst hw1 hw2
  set A := derandomizer V q p S U
  have hok : A.domain w = true := decide_eq_true hz
  refine A.mem_language_iff hfool hok le_rfl (fun π => hS _ π)
    (fun T hT hchk => lt_complexity_tableFunction_of_take
      (P := fun t => V.verify (undelimit w, t) = true) hhard hT hchk) ?_
    (fun hzK => (hMA _).1 hzK) (fun hzK π => boundedErrorAt_false_iff.mp ((hMA _).2 hzK π))
  obtain ⟨T, hT, hTy⟩ := exists_take_eq hy₀
  refine ⟨T, hT, ?_⟩
  change V.verify (undelimit w, T.take (V.witnessLen (undelimit w))) = true
  rw [hTy]
  exact hVy₀

end Cslib.Complexity.EasyWitness.Derandomizer

namespace Cslib.Complexity.EasyWitness

/-- **Derandomizing Merlin–Arthur with a guessed hard witness** [Impagliazzo, Kabanets and
Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. If `NEXP ⊆ P/poly` and, for every `c`, some
instance `x` has a witness that the verifier `V` of a language in `NE` accepts, but none made of the
first `ℓ x` bits of the truth table of a function with at most `c (|x| + 1) ^ c` gates, then there
is an exponent `c₀` such that every language in `MA` has circuits of size `C (n + 1) ^ c₀` at
infinitely many lengths `n`. -/
theorem frequently_small_of_hardWitnesses
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    (V : NEVerifier)
    (hfail : ∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
      ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c →
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true) :
    ∃ c₀ : ℕ, ∀ K : Language Bool, (K : Set (List Bool)) ∈ MA encBits →
      ∃ C : ℕ, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        complexity interpretation (single (K.slice n)) ≤ C * (n + 1) ^ c₀ := by
  obtain ⟨c₀, hc₀⟩ := exists_uniform_size_NE_of_NEXP_subset_PPoly hN
  refine ⟨c₀, fun K hK => ?_⟩
  obtain ⟨q, p, U, hU, hMA⟩ := hK
  obtain ⟨S, hS⟩ := exists_complexity_test_le (q := q) (p := p) hU
  obtain ⟨cG, hfool⟩ := exists_tableGenerator_fools
  obtain ⟨c₁, hc₁⟩ := Derandomizer.exists_hardness_bound V p S cG
  obtain ⟨C', hC'⟩ := hc₀ _ (Derandomizer.language_mem_NE V q p S U hU)
  refine ⟨C' * 3 ^ c₀ + 2, fun N₀ => ?_⟩
  obtain ⟨x, ⟨y₀, hy₀, hVy₀⟩, hxN, hxhard⟩ := exists_large_hard
    (H := {x | ∃ y, y.length = V.witnessLen x ∧ V.verify (x, y) = true})
    (E := fun x s => ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
      complexity interpretation (single f) ≤ s ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true)
    (fun x ⟨y, hy, hVy⟩ => by
      obtain ⟨T, hT, hTy⟩ := exists_take_eq hy
      refine ⟨_, MCSP.tableFunction _ T, le_rfl, ?_⟩
      rw [MCSP.ofFn_truthTable_tableFunction hT, hTy]
      exact hVy)
    (fun _ _ _ hs ⟨f, hf, hfV⟩ => ⟨f, hf.trans hs, hfV⟩)
    (s := fun c x => c * (x.length + 1) ^ c) (fun c x => Nat.le_mul_of_pos_right _ (by positivity))
    (fun c c' x hc => Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hc))
    (fun c => by
      obtain ⟨x, y, hy, hVy, hx⟩ := hfail c
      exact ⟨x, ⟨y, hy, hVy⟩, fun ⟨f, hf, hfV⟩ => hx f hf hfV⟩) c₁ N₀
  set m := x.length with hm
  set n := (m + 1) ^ 2 with hn
  have hmn : m + 1 ≤ n := Nat.le_self_pow (by norm_num) _
  refine ⟨n, by omega, ?_⟩
  have h := complexity_slice_le_of_prefix_of_le (L := K) (n := n) (a := 3) (K := 1) (delimit x)
    (fun z hz => (Derandomizer.mem_language_iff_of_hard V q p S hfool hMA hS hy₀ hVy₀ hz
      fun f hf hfV => hxhard ⟨f, hf.trans (hc₁ x z hz), hfV⟩).symm) hC'
    (by rw [pow_one]; enc_len)
  rwa [one_mul] at h

end Cslib.Complexity.EasyWitness
