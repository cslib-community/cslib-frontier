/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# The witness language of a succinct reduction with a polynomial-time clause function

For a succinct 3-CNF reduction `R` with a polynomial-time clause function
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`), the canonical witness bits of the
formula of `x` form a language in `E ^ NP` on the words `delimit x ++ y`: the clauses are written
out in time `2 ^ (|x| + O(log |x|))` by padding the polynomial-time clause function
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`), and the witness bits are
those of the `SAT` self-reduction
(`Cslib.Complexity.preimage_witnessBit_mem_ENP_of_computableInO_pad`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage`: the words
  `delimit x ++ y` whose witness bit at the variable `y` of the formula of `x` is `true`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage_mem_ENP`: the
  witness language is in `E ^ NP`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1, Section 5.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity Cslib.Logic.PL

variable {H : Set (List Bool)} (R : PolySuccinctReduction H)

/-- The witness-bit query of a word `delimit x ++ y`: the formula of `x` and the variable numbered
by `y`. -/
private def witnessQuery (w : List Bool) : CNF ℕ × ℕ :=
  (R.formula (undelimit w), Cslib.BitString.binaryValue (dropDelimited w))

/-- **The witness language** of the reduction: the words `delimit x ++ y` such that the witness bit
(`Cslib.Complexity.SAT.witnessBit`) of the variable `y` in the formula of `x` is `true`. A word `w`
is read as `undelimit w` and `dropDelimited w`, which are total, so a word that is not of the form
`delimit x ++ y` is also assigned a query. -/
def witnessLanguage : Language Bool :=
  {w | SAT.witnessBit (R.witnessQuery w) = true}

/-- A word `delimit x ++ y`, with `y` the bits of a variable, is in the witness language exactly
when the witness bit of that variable in the formula of `x` is `true`. -/
theorem delimit_append_mem_witnessLanguage_iff (x : List Bool) (v : BitString (R.variableBits x)) :
    delimit x ++ List.ofFn v ∈ R.witnessLanguage ↔
      SAT.witnessBit (R.formula x, Cslib.BitString.binaryValue (List.ofFn v)) = true := by
  change SAT.witnessBit (R.witnessQuery (delimit x ++ List.ofFn v)) = true ↔ _
  simp only [witnessQuery, undelimit_delimit_append, dropDelimited_delimit_append]

/-- On a word padded by `N` in unary, the first `N` clauses of the formula of its instance are
polynomial-time. -/
private theorem computableInPolyTime_paddedQuery :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
      ((List.range p.2).map fun i => R.clause (undelimit p.1, i),
        Cslib.BitString.binaryValue (dropDelimited p.1)))
      (encProd encBits encUnary) (encProd encCNF encNat) := by
  set E := encProd encBits encUnary
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => undelimit p.1) E encBits :=
    ComputableInPolyTime.undelimit.comp (fst _ _)
  have hlist : ComputableInPolyTime (fun p : List Bool × ℕ => List.range p.2) E
      (encList encUnary) := ComputableInPolyTime.range.comp (snd encBits encUnary)
  have hclause : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      R.clause (undelimit q.1.1, q.2)) (encProd E encUnary) (encList (encProd encNat encBool)) :=
    R.clause_polyTime.comp ((hx.comp (fst E encUnary)).prod
      (ComputableInPolyTime.unary_to_binary.comp (snd E encUnary)))
  have hmap := mapWithInput (f := fun (p : List Bool × ℕ) (i : ℕ) =>
    R.clause (undelimit p.1, i)) hlist hclause
  have hvar := ComputableInPolyTime.bitsBinaryValue.comp
    (ComputableInPolyTime.dropDelimited.comp (fst encBits encUnary))
  exact (hmap.prod hvar).of_enc_eq fun _ => rfl

/-- **The witness language is in `E ^ NP`**: on a word `delimit x ++ y`, write out the formula of
`x` in time `2 ^ O(|x|)` by padding the polynomial-time clause function with `2 ^ R.addressBits x`,
then run the `SAT` self-reduction against an `NP` oracle. -/
theorem witnessLanguage_mem_ENP : (R.witnessLanguage : Set (List Bool)) ∈ ENP encBits := by
  have hν : ComputableInPolyTime (fun w => R.addressBits (undelimit w)) encBits encUnary :=
    R.addressBits_polyTime.comp ComputableInPolyTime.undelimit
  obtain ⟨C₀, D₀, hpad⟩ := (R.computableInPolyTime_paddedQuery).exists_computableInO_pad hν
  refine preimage_witnessBit_mem_ENP_of_computableInO_pad
    (ν := fun w => R.addressBits (undelimit w)) (a := 6) (b := 10 + R.slack) (fun w => ?_) hpad
  have h₁ := R.addressBits_le (undelimit w)
  have h₂ := Nat.log_le_self 2 ((undelimit w).length + 2)
  have h₃ := length_undelimit_le w
  change _ ≤ 6 * w.length + (10 + R.slack)
  omega

end Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction
