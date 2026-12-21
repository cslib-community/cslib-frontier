/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Tactic.PolyTime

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
* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.taggedWitnessLanguage`: the tagged
  combination of `witnessLanguage` (tag `false`) and an auxiliary Boolean predicate `g` (tag
  `true`).

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.eval_formula_of_agree_witnessBit`:
  any Boolean function on `R.variableBits x`-bit addresses agreeing with the canonical SAT witness
  bits induces a satisfying assignment of `R.formula x` whenever `x ∈ H`.
* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage_mem_ENP`: the
  witness language is in `E ^ NP`.
* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.taggedWitnessLanguage_mem_ENP`: the
  tagged witness language with any polynomial-time predicate `g` is in `E ^ NP`.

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
  polytime

private theorem addressBits_undelimit_le (w : List Bool) :
    R.addressBits (undelimit w) ≤ 6 * w.length + (10 + R.slack) := by
  have h₁ := R.addressBits_le (undelimit w)
  have h₂ := Nat.log_le_self 2 ((undelimit w).length + 2)
  have h₃ := length_undelimit_le w
  omega

/-- **The witness language is in `E ^ NP`**: on a word `delimit x ++ y`, write out the formula of
`x` in time `2 ^ O(|x|)` by padding the polynomial-time clause function with `2 ^ R.addressBits x`,
then run the `SAT` self-reduction against an `NP` oracle. -/
theorem witnessLanguage_mem_ENP : (R.witnessLanguage : Set (List Bool)) ∈ ENP encBits := by
  have hν : ComputableInPolyTime (fun w => R.addressBits (undelimit w)) encBits encUnary :=
    R.addressBits_polyTime.comp ComputableInPolyTime.undelimit
  obtain ⟨C₀, D₀, hpad⟩ := (R.computableInPolyTime_paddedQuery).exists_computableInO_pad hν
  exact preimage_witnessBit_mem_ENP_of_computableInO_pad
    (ν := fun w => R.addressBits (undelimit w)) (a := 6) (b := 10 + R.slack)
    R.addressBits_undelimit_le hpad

/-- A unit clause `[[(0, b)]]` forces the canonical SAT witness bit of variable `0` to equal `b`. -/
private theorem witnessBit_unitCNF (b : Bool) :
    SAT.witnessBit (([[(0, b)]] : CNF ℕ), 0) = b := by
  have hsat : ([[(0, b)]] : CNF ℕ) ∈ SAT :=
    ⟨fun _ => b, by simp [CNF.eval, Clause.eval, Literal.eval]⟩
  simpa [CNF.eval, Clause.eval, Literal.eval] using SAT.eval_witnessBit hsat

/-- Any Boolean function on `R.variableBits x`-bit variable addresses agreeing with
`SAT.witnessBit (R.formula x, ·)` induces a satisfying assignment of `R.formula x` whenever
`x ∈ H`. -/
theorem eval_formula_of_agree_witnessBit {x : List Bool} (hxH : x ∈ H)
    {f : BitString (R.variableBits x) → Bool}
    (hf : ∀ v : BitString (R.variableBits x),
      f v = true ↔ SAT.witnessBit (R.formula x, Cslib.BitString.binaryValue (List.ofFn v)) = true) :
    (R.formula x).eval
      (fun v => f (Cslib.BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v))) =
      true := by
  rw [← SAT.eval_witnessBit (show R.formula x ∈ SAT from (R.mem_iff x).1 hxH)]
  refine CNF.eval_congr fun v hv => ?_
  obtain ⟨c, hc, b, hvb⟩ := CNF.mem_vars.1 hv
  rw [formula, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  have hlt := R.clause_lt x i _ hvb
  refine Bool.eq_iff_iff.2 ((hf _).trans ?_)
  rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
    Cslib.BitString.binaryValue_binaryWord]

/-- **Tagged witness language**: combines `R.witnessLanguage` on words starting with `false` with
an auxiliary Boolean predicate `g` on words starting with `true`. -/
def taggedWitnessLanguage (g : List Bool → Bool) : Language Bool :=
  {w | if w.headD true then g w.tail = true else w.tail ∈ R.witnessLanguage}

/-- On `false :: (delimit x ++ y)`, `R.taggedWitnessLanguage g` agrees with the canonical witness
bit of variable `y` in `R.formula x`. -/
theorem false_cons_mem_taggedWitnessLanguage_iff (g : List Bool → Bool) (x y : List Bool) :
    false :: (delimit x ++ y) ∈ R.taggedWitnessLanguage g ↔
      SAT.witnessBit (R.formula x, Cslib.BitString.binaryValue y) = true := by
  change (if false then g (delimit x ++ y) = true
    else SAT.witnessBit (R.witnessQuery (delimit x ++ y)) = true) ↔ _
  simp only [Bool.false_eq_true, ↓reduceIte, witnessQuery, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- On `true :: w`, `R.taggedWitnessLanguage g` agrees with `g w`. -/
theorem true_cons_mem_taggedWitnessLanguage_iff (g : List Bool → Bool) (w : List Bool) :
    true :: w ∈ R.taggedWitnessLanguage g ↔ g w = true := by
  change (if true then g w = true else w ∈ R.witnessLanguage) ↔ _
  simp only [↓reduceIte]

/-- **The tagged witness language is in `E ^ NP`** whenever `g` is computable in polynomial time:
pad `R.computableInPolyTime_paddedQuery` by `2 ^ R.addressBits (undelimit w.tail)` and branch on
the leading tag bit. -/
theorem taggedWitnessLanguage_mem_ENP {g : List Bool → Bool}
    (hg : ComputableInPolyTime g encBits encBool) :
    (R.taggedWitnessLanguage g : Set (List Bool)) ∈ ENP encBits := by
  have htail : ComputableInPolyTime (List.tail (α := Bool)) encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.listTail encBool).comp ComputableInPolyTime.bitsToList)
  have hhead : ComputableInPolyTime (fun w : List Bool => w.headD true) encBits encBool :=
    ComputableInPolyTime.listHeadDWithInput ComputableInPolyTime.bitsToList (.const true)
  have hν : ComputableInPolyTime (fun w : List Bool => R.addressBits (undelimit w.tail))
      encBits encUnary := by
    have := R.addressBits_polyTime
    polytime
  have htrue : ComputableInPolyTime
      (fun p : List Bool × ℕ => (([[(0, g p.1.tail)]] : CNF ℕ), 0))
      (encProd encBits encUnary) (encProd encCNF encNat) :=
    (ComputableInPolyTime.ite (encMid := encProd encCNF encNat)
      (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => g p.1.tail)
        (encProd encBits encUnary) encBool)
      (.const (([[(0, true)]] : CNF ℕ), 0))
      (.const (([[(0, false)]] : CNF ℕ), 0))).of_enc_eq fun p => by
      cases g p.1.tail <;> simp
  have hpadded : ComputableInPolyTime (fun p : List Bool × ℕ =>
      if p.1.headD true then (([[(0, g p.1.tail)]] : CNF ℕ), 0)
      else ((List.range p.2).map fun i => R.clause (undelimit p.1.tail, i),
        Cslib.BitString.binaryValue (dropDelimited p.1.tail)))
      (encProd encBits encUnary) (encProd encCNF encNat) :=
    ComputableInPolyTime.ite (by polytime) htrue
      (R.computableInPolyTime_paddedQuery.comp
        (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1.tail, p.2))
          (encProd encBits encUnary) (encProd encBits encUnary)))
  obtain ⟨C₀, D₀, hpad⟩ := hpadded.exists_computableInO_pad hν
  have hset : (R.taggedWitnessLanguage g : Set (List Bool)) =
      {w | SAT.witnessBit (if w.headD true then ([[(0, g w.tail)]], 0)
        else R.witnessQuery w.tail) = true} := by
    ext w
    change (if w.headD true then g w.tail = true
      else SAT.witnessBit (R.witnessQuery w.tail) = true) ↔
      SAT.witnessBit (if w.headD true then ([[(0, g w.tail)]], 0)
        else R.witnessQuery w.tail) = true
    cases w.headD true
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, witnessBit_unitCNF]
  rw [hset]
  refine preimage_witnessBit_mem_ENP_of_computableInO_pad
    (ν := fun w => R.addressBits (undelimit w.tail)) (a := 6) (b := 10 + R.slack) (fun w => ?_)
    hpad
  have h₁ := R.addressBits_undelimit_le w.tail
  have h₂ : w.tail.length ≤ w.length := by simp
  change _ ≤ 6 * w.length + (10 + R.slack)
  omega

end Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction
