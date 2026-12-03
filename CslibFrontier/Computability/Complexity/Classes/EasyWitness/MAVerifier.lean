/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution

/-!
# Merlin–Arthur verifiers have small tests

Arthur's test of a fixed proof, a Boolean function of his random string, has polynomially many
gates, uniformly in the instance and the proof
(`Cslib.Complexity.EasyWitness.exists_complexity_test_le`). This is the size of the test that the
pseudorandom generator of the derandomization step of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002] has to fool.

## Main results

* `Cslib.Complexity.EasyWitness.exists_complexity_test_le`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Finset

public section

namespace Cslib.Complexity.EasyWitness

/-- The size bound of `exists_complexity_test_le` for an instance of length `n`. -/
private theorem complexity_test_le_aux {q p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    {L : Language Bool} (hVL : ∀ a, V a = true ↔ encProd encBits encBits a ∈ L) {c : ℕ}
    (hc : L ∈ SIZE fun n => c * (n + 1) ^ c) (n : ℕ) (z : List Bool) (hzn : z.length = n)
    (y : Fin (q.eval n) → Bool) :
    complexity interpretation
      (single fun ρ : BitString (p.eval n) => V (z, List.ofFn y ++ List.ofFn ρ)) ≤
      c * (2 * n + 2 + q.eval n + p.eval n) ^ c + 6 := by
  have hz : encBits z = List.ofFn (BitString.ofList n z) := by
    rw [BitString.ofFn_ofList hzn]
    rfl
  have h1 : (fun ρ : BitString (p.eval n) => V (z, List.ofFn y ++ List.ofFn ρ)) =
      fun ρ => framedSlice L n (q.eval n + p.eval n)
        (substitute (prependInputs (BitString.ofList n z))
          (substitute (prependInputs y) ρ)) := by
    funext ρ
    rw [substitute_prependInputs, substitute_prependInputs, Bool.eq_iff_iff]
    exact verifier_eq_true_iff hVL hz _ (Fin.append y ρ) (List.ofFn_fin_append y ρ).symm
  have hF : complexity interpretation (single (framedSlice L n (q.eval n + p.eval n))) ≤
      c * (2 * n + 2 + q.eval n + p.eval n) ^ c + 2 := by
    have h2 := complexity_substitute_le (frameWiring n (q.eval n + p.eval n))
      (L.slice (2 * n + 1 + (q.eval n + p.eval n)))
    have h3 : complexity interpretation (single (L.slice (2 * n + 1 + (q.eval n + p.eval n)))) ≤
        c * (2 * n + 1 + (q.eval n + p.eval n) + 1) ^ c := hc _
    have h4 : 2 * n + 1 + (q.eval n + p.eval n) + 1 = 2 * n + 2 + q.eval n + p.eval n := by
      omega
    rw [h4] at h3
    exact h2.trans (Nat.add_le_add_right h3 2)
  rw [h1]
  have h5 := complexity_substitute_le (prependInputs y : Fin (q.eval n + p.eval n) → _)
    (fun x => framedSlice L n (q.eval n + p.eval n)
      (substitute (prependInputs (BitString.ofList n z)) x))
  have h6 := complexity_substitute_le
    (prependInputs (BitString.ofList n z) : Fin (n + (q.eval n + p.eval n)) → _)
    (framedSlice L n (q.eval n + p.eval n))
  exact h5.trans ((Nat.add_le_add_right h6 2).trans (by omega))

/-- **Arthur's tests are small.** For a polynomial-time verifier there is a polynomial `S` such
that, for every instance `z` and every proof `y`, the Boolean function of the random string
`ρ ↦ V (z, y ++ ρ)` has circuit complexity at most `S (|z|)`: the circuit for the verifier on
inputs of the given length has polynomial size, and fixing the instance and the proof as constants
costs two gates each. -/
theorem exists_complexity_test_le {q p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    ∃ S : Polynomial ℕ, ∀ (z : List Bool) (y : Fin (q.eval z.length) → Bool),
      complexity interpretation
        (single fun ρ : BitString (p.eval z.length) => V (z, List.ofFn y ++ List.ofFn ρ)) ≤
        S.eval z.length := by
  obtain ⟨L, hL, hVL⟩ := PPoly.exists_of_polyTime hV
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨Polynomial.C c * (2 * Polynomial.X + 2 + q + p) ^ c + 6, fun z y => ?_⟩
  have := complexity_test_le_aux (p := p) hVL hc z.length z rfl y
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat] using this

end Cslib.Complexity.EasyWitness
