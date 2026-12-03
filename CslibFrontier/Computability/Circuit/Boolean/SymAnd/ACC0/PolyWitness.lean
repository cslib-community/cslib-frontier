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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# The witness language of a succinct reduction with a polynomial-time clause function

For a succinct 3-CNF reduction `R` with a polynomial-time clause function
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`), the canonical witness bits of the
formula of `x` form a language in `E ^ NP` on the words `delimit x ++ y`, as in
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPNotACC0`: the clauses are written out
in time `2 ^ (|x| + O(log |x|))` by padding the polynomial-time clause function
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`), and the witness bits are
those of the `SAT` self-reduction (`Cslib.Complexity.preimage_witnessBit_mem_ENP`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage`: the words
  `delimit x ++ y` whose witness bit at the variable `y` of the formula of `x` is `true`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage_mem_ENP`: the
  witness language is in `E ^ NP`.
* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`
  `.delimit_append_mem_witnessLanguage_iff`: the words `delimit x ++ y` of the witness language are
  those whose witness bit at `y` is `true`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1, Section 5.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity Cslib.Logic.PL

/-- **A padded witness query defines a language in `E ^ NP`.** Let `Q` map a word to a 3-CNF and one
of its variables, computable within time `C * 2 ^ (D * ν w) * (|w| + 1) ^ D`, as polynomial-time
computation on inputs padded by `2 ^ ν w` is (`ComputableInPolyTime.exists_computableInO_pad`).
If `ν w ≤ |undelimit w| + c * log₂ (|undelimit w| + 2) + c`, the words whose query has witness bit
`true` are in `E ^ NP`: the time is `2 ^ O (|w|)`, and the witness bits are those of the `SAT`
self-reduction (`preimage_witnessBit_mem_ENP`). -/
private theorem witnessBit_mem_ENP_of_computableInO_pad {Q : List Bool → CNF ℕ × ℕ}
    {ν S : List Bool → ℕ} {c C₀ D₀ : ℕ}
    (hν : ∀ w, ν w ≤ (undelimit w).length + c * Nat.log 2 ((undelimit w).length + 2) + c)
    (hpad : ComputableInO Q encBits (encProd encCNF encNat)
      (fun w => C₀ * 2 ^ (D₀ * ν w) * ((encBits w).length + 1) ^ D₀) S) :
    {w | SAT.witnessBit (Q w) = true} ∈ ENP encBits := by
  have hT (w : List Bool) :
      C₀ * 2 ^ (D₀ * ν w) * ((encBits w).length + 1) ^ D₀ ≤
        C₀ * 2 ^ (3 * c * D₀) * (2 ^ (D₀ * (c + 2) * (encBits w).length) + 1) := by
    set n := (encBits w).length
    have hu : (undelimit w).length ≤ n := length_undelimit_le w
    have hq := hν w
    have hlog : Nat.log 2 ((undelimit w).length + 2) ≤ n + 2 :=
      (Nat.log_le_self 2 _).trans (by omega)
    have hqle : ν w ≤ (c + 1) * n + 3 * c := by
      have := Nat.mul_le_mul_left c hlog
      nlinarith
    have h1 : 2 ^ (D₀ * ν w) ≤ 2 ^ (3 * c * D₀) * 2 ^ (D₀ * (c + 1) * n) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h3 : 2 ^ (D₀ * (c + 1) * n) * 2 ^ (D₀ * n) = 2 ^ (D₀ * (c + 2) * n) := by
      rw [← pow_add]
      congr 1
      ring
    calc C₀ * 2 ^ (D₀ * ν w) * (n + 1) ^ D₀
        ≤ C₀ * (2 ^ (3 * c * D₀) * 2 ^ (D₀ * (c + 1) * n)) * 2 ^ (D₀ * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.succ_pow_le_two_pow_mul n D₀)
      _ = C₀ * 2 ^ (3 * c * D₀) * 2 ^ (D₀ * (c + 2) * n) := by rw [← h3]; ring
      _ ≤ C₀ * 2 ^ (3 * c * D₀) * (2 ^ (D₀ * (c + 2) * n) + 1) := by gcongr; omega
  exact preimage_witnessBit_mem_ENP (d := D₀ * (c + 2)) (hpad.mono_time _ hT)

variable {H : Set (List Bool)} (R : PolySuccinctReduction H)

/-- The witness-bit query of a word `delimit x ++ y`: the formula of `x` and the variable numbered
by `y`. -/
private def witnessQuery (w : List Bool) : CNF ℕ × ℕ :=
  (R.formula (undelimit w), Cslib.BitString.binaryValue (dropDelimited w))

/-- **The witness language** of the reduction: the words `delimit x ++ y` such that the witness bit
(`Cslib.Complexity.SAT.witnessBit`) of the variable `y` in the formula of `x` is `true`. -/
def witnessLanguage : Language Bool :=
  {w | SAT.witnessBit (R.witnessQuery w) = true}

/-- A word `delimit x ++ y`, with `y` the bits of a variable, is in the witness language exactly
when the witness bit of that variable in the formula of `x` is `true`. -/
theorem delimit_append_mem_witnessLanguage_iff (x : List Bool) (v : BitString (R.variableBits x)) :
    delimit x ++ List.ofFn v ∈ R.witnessLanguage ↔
      SAT.witnessBit (R.formula x, Cslib.BitString.binaryValue (List.ofFn v)) = true := by
  change SAT.witnessBit (R.witnessQuery (delimit x ++ List.ofFn v)) = true ↔ _
  simp only [witnessQuery, undelimit_delimit_append, dropDelimited_delimit_append]

/-- On a word padded by `N` in unary, the clauses at the indices below `min (2 ^ addressBits x) N`
are polynomial-time: there are at most `N` of them. -/
private theorem computableInPolyTime_paddedQuery :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
      (((List.range p.2).filter fun i => decide (i < 2 ^ R.addressBits (undelimit p.1))).map
        fun i => R.clause (undelimit p.1, i),
        Cslib.BitString.binaryValue (dropDelimited p.1)))
      (encProd encBits encUnary) (encProd encCNF encNat) := by
  set E := encProd encBits encUnary
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => undelimit p.1) E encBits :=
    ComputableInPolyTime.undelimit.comp (fst _ _)
  have hlist : ComputableInPolyTime (fun p : List Bool × ℕ => List.range p.2) E
      (encList encUnary) := ComputableInPolyTime.range.comp (snd encBits encUnary)
  have htest : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      decide (q.2 < 2 ^ R.addressBits (undelimit q.1.1))) (encProd E encUnary) encBool :=
    ComputableInPolyTime.unary_lt_two_pow'
      ((R.addressBits_polyTime.comp (hx.comp (fst E encUnary))))
      (snd E encUnary)
  have hfilter := filterWithInput (test := fun (p : List Bool × ℕ) (i : ℕ) =>
    decide (i < 2 ^ R.addressBits (undelimit p.1))) hlist htest
  have hclause : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      R.clause (undelimit q.1.1, q.2)) (encProd E encUnary) (encList (encProd encNat encBool)) :=
    R.clause_polyTime.comp ((hx.comp (fst E encUnary)).prod
      (ComputableInPolyTime.unary_to_binary.comp (snd E encUnary)))
  have hmap := mapWithInput (f := fun (p : List Bool × ℕ) (i : ℕ) =>
    R.clause (undelimit p.1, i)) hfilter hclause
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
  have heq : (fun w => ((((List.range (2 ^ R.addressBits (undelimit w))).filter fun i =>
        decide (i < 2 ^ R.addressBits (undelimit (w, 2 ^ R.addressBits (undelimit w)).1))).map
        fun i => R.clause (undelimit (w, 2 ^ R.addressBits (undelimit w)).1, i)),
      Cslib.BitString.binaryValue (dropDelimited (w, 2 ^ R.addressBits (undelimit w)).1))) =
      R.witnessQuery := by
    funext w
    simp only [witnessQuery, formula]
    congr 1
    rw [List.filter_eq_self.2 fun i hi => by simpa using List.mem_range.1 hi]
  rw [heq] at hpad
  exact witnessBit_mem_ENP_of_computableInO_pad (ν := fun w => R.addressBits (undelimit w))
    (c := 5 + R.slack) (fun w => R.addressBits_le_mul _) hpad

end Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction
