/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.StrictVerifier
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# `NP` is closed under polynomially many conjunctions

If `Z ⊆ α × ℕ` is in `NP` and `n a` is a polynomial-time length in unary, then
`{a | ∀ i < n a, (a, i) ∈ Z}` is in `NP`: a certificate is a list of one certificate for each
`i < n a` (`Cslib.Complexity.mem_NP_forall_lt`). This is the closure used to check the answers to
polynomially many questions at once, as in [Fortnow2026, proof of Theorem 19].

## Main results

* `Cslib.Complexity.mem_NP_forall_lt`: the bounded universal quantifier over an `NP` predicate.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- The check of a list of certificates, one for each `i < n a`. -/
private def forallCheck (n : α → ℕ) (V' : (α × ℕ) × List Bool → Bool)
    (q : α × List (List Bool)) : Bool :=
  decide (q.2.length = n q.1) && q.2.zipIdx.all fun cw => V' ((q.1, cw.2), cw.1)

private theorem forallCheck_polyTime {n : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    {V' : (α × ℕ) × List Bool → Bool}
    (hV' : ComputableInPolyTime V' (encProd (encProd enc encUnary) encBits) encBool) :
    ComputableInPolyTime (forallCheck n V') (encProd enc (encList encBits)) encBool := by
  unfold forallCheck
  have := hn
  have := hV'
  polytime

/-- **`NP` is closed under polynomially many conjunctions.** If `Z` is in `NP` and `n a` is
computable in polynomial time in unary, the instances `a` with `(a, i) ∈ Z` for every `i < n a`
form a problem in `NP`: a certificate is the list of the certificates for the `i < n a`. -/
theorem mem_NP_forall_lt {Z : Set (α × ℕ)} (hZ : Z ∈ NP (encProd enc encUnary)) {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    {a | ∀ i < n a, (a, i) ∈ Z} ∈ NP enc := by
  obtain ⟨p, V, hV, hZV⟩ := mem_NP.mp hZ
  have hV' := computableInPolyTime_strictVerifier (encProd enc encUnary) p hV
  have hZ' : ∀ z, z ∈ Z ↔ ∃ w, strictVerifier (encProd enc encUnary) p V (z, w) = true :=
    fun z => by simpa only [strictVerifier_eq_true_iff] using hZV z
  obtain ⟨c, d, hcd⟩ := hn.polyBounded_length.exists_le
  let Nq : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let Bq : Polynomial ℕ := p.comp (2 * Polynomial.X + 1 + Nq)
  have hNq : ∀ a, n a ≤ Nq.eval (enc a).length := fun a => by
    have := hcd a
    simpa [Nq, encUnary_apply] using this
  refine mem_NP_of_check (p := Nq * (2 * Bq + 1)) (Decoder.list Decoder.bits)
    (check := forallCheck n (strictVerifier (encProd enc encUnary) p V))
    (forallCheck_polyTime hn hV') ?_ ?_
  · intro a cs hcs
    simp only [forallCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcs
    intro i hi
    have hi' : i < cs.length := hcs.1 ▸ hi
    refine (hZ' _).mpr ⟨cs[i], ?_⟩
    exact hcs.2 (cs[i], i) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hi']))
  · intro a ha
    have h : ∀ i, ∃ w : List Bool, i < n a →
        strictVerifier (encProd enc encUnary) p V ((a, i), w) = true := fun i => by
      by_cases hi : i < n a
      · obtain ⟨w, hw⟩ := (hZ' _).mp (ha i hi)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨[], fun h => absurd h hi⟩
    choose w hw using h
    refine ⟨(List.range (n a)).map w, ?_, ?_⟩
    · simp only [forallCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨by simp, ?_⟩
      rintro ⟨x, i⟩ hmem
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
      obtain ⟨hi, hx⟩ := hmem
      have hi' : i < n a := by simpa using hi
      simp only [List.getElem_map, List.getElem_range] at hx
      subst hx
      exact hw i hi'
    · have hb : ∀ c ∈ (List.range (n a)).map w, (encBits c).length ≤ Bq.eval (enc a).length := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        have hi' : i < n a := List.mem_range.mp hi
        have hlen := length_eq_of_strictVerifier_eq_true (hw i hi')
        simp only [encBits_apply, hlen, Bq, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        refine p.eval_mono ?_
        have := hNq a
        enc_len
      refine (length_encList_le encBits _ hb).trans ?_
      simp only [List.length_map, List.length_range, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul (hNq a) le_rfl

end Cslib.Complexity
