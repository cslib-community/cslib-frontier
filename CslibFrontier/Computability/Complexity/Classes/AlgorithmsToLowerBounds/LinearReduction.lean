/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Computability.Language
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Succinct 3-CNF reductions with linear-size De Morgan decoders

A succinct reduction of a language `H` to 3-SAT whose clause map is a fan-in-2 circuit with
`O(|x|)` gates, built from the instance `x` in polynomial time, and whose clause addresses and
variable labels have `O(|x|)` bits. This is the hypothesis that Williams's witness-circuit argument
needs to turn a subexponential circuit-satisfiability algorithm into a lower bound against
linear-size circuits ([Williams2010], proof of Theorem 6.1, printed p. 20).

The module also builds the **witness language** of such a reduction: the words `delimit x ++ y`
whose witness bit at the variable numbered `y` is true in the formula of `x`, where witness bits are
those of the `SAT` self-reduction (`Cslib.Complexity.SAT.witnessBit`). It is in `E ^ NP`
(`LinearReduction.witnessLanguage_mem_ENP`): the formula is written out in time `2 ^ O(|x|)` by
padding the polynomial-time expansion of the decoder with `2 ^ addressBits x`.

Labels (variable numbers) are the little-endian value of their bits (`Cslib.BitString.equivFin`),
the convention of `Cslib.Circuits.Boolean.Tableau.Decoder.litBits`.

**The witness language reads every word, through total functions.** A word `w` is read as
`undelimit w` and `dropDelimited w`, so words that are not `delimit x ++ y` are also assigned a
query: for example `[]` and `delimit []` give the same one. Only on words `delimit x ++ y` with `y`
the bits of a variable is membership the witness bit of that variable
(`delimit_append_mem_witnessLanguage_iff`); the language alone does not characterize well-formed
framed words.

## Main definitions

* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction`: a reduction of `H` with a linear-size
  polynomial-time constructible decoder and linear widths.
* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.expand`: the formula of an instance
  written out, with the variable of an address bit string numbered by its little-endian value.
* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.witnessLanguage`: its witness language.

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.witnessLanguage_mem_ENP`: the witness
  language is in `E ^ NP`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.expand_eq_relabel`,
  `.expand_mem_SAT`: the written-out formula is the succinct 3-CNF with relabeled variables, and is
  satisfiable for an instance of `H`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.delimit_append_mem_witnessLanguage_iff`:
  membership of `delimit x ++ y` in the witness language.
* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.eval_prefixCircuit_witnessLanguage`: a
  circuit for the witness language with `delimit x` hardwired (`Boolean.prefixCircuit`) computes the
  witness bits of `x`.

## References

* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010],
  author's May 4, 2010 version.
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-- **A succinct 3-CNF reduction of `H` with linear-size De Morgan decoders.** For an instance `x`,
a fan-in-2 circuit `decoder x` reads a clause address of `addressBits x` bits and writes the three
literals of that clause: for each literal its variable in `variableBits x` bits, little-endian,
then its sign (the layout of `SuccinctVerifier.toCNF`). The code of the decoder is computable from
`x` in polynomial time, the decoder has `O(|x|)` gates and the address and variable lengths are
`O(|x|)`, and `x ∈ H` exactly when the represented 3-CNF is satisfiable. -/
structure LinearReduction (H : Set (List Bool)) where
  /-- The number of bits of a clause address. -/
  addressBits : List Bool → ℕ
  /-- The number of bits of a variable. -/
  variableBits : List Bool → ℕ
  /-- The decoder: from a clause address, the variables and signs of its three literals. -/
  decoder : (x : List Bool) → Circuit signature (addressBits x) (3 * (variableBits x + 1))
  /-- The constant of the linear bounds. -/
  lin : ℕ
  addressBits_polyTime : ComputableInPolyTime addressBits encBits encUnary
  variableBits_polyTime : ComputableInPolyTime variableBits encBits encUnary
  /-- The code of the decoder is computable in polynomial time from `x`. -/
  decoder_polyTime : ComputableInPolyTime (fun x => (decoder x).code) encBits encCode
  size_decoder_le : ∀ x, (decoder x).size ≤ lin * x.length + lin
  addressBits_le : ∀ x, addressBits x ≤ lin * x.length + lin
  variableBits_le : ∀ x, variableBits x ≤ lin * x.length + lin
  /-- The reduction is correct. -/
  mem_iff : ∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (decoder x)).Satisfiable

/-! ### The witness language -/

/-- Literal `j` of the clause in the decoder outputs `out`, for variables of `r` bits: the variable
numbered by its bits read little-endian, and its sign. -/
private def literalOfOutputs (r : ℕ) (out : List Bool) (j : ℕ) : ℕ × Bool :=
  (ofBits ((out.drop (j * (r + 1))).take r), out.getD (j * (r + 1) + r) false)

/-- The clause in the decoder outputs `out`, for variables of `r` bits. -/
private def clauseOfOutputs (r : ℕ) (out : List Bool) : Clause ℕ :=
  [literalOfOutputs r out 0, literalOfOutputs r out 1, literalOfOutputs r out 2]

namespace LinearReduction

variable {H : Set (List Bool)} (R : LinearReduction H)

/-- The clauses of the formula of `x` at the addresses of `k` bits, variables numbered
little-endian. -/
private def expandUpTo (x : List Bool) (k : ℕ) : CNF ℕ :=
  (Cslib.BitString.enumList k).map fun a => clauseOfOutputs (R.variableBits x)
    (evalCircuitOutputs (R.decoder x).code a)

/-- **The formula of `x` written out**: the clause at every address, the variable numbered by its
bits read little-endian (`Cslib.BitString.equivFin`). -/
def expand (x : List Bool) : CNF ℕ :=
  R.expandUpTo x (R.addressBits x)

/-- The witness-bit query of a word `delimit x ++ y`: the written-out formula of `x` and the
variable numbered by `y`. -/
private def witnessQuery (w : List Bool) : CNF ℕ × ℕ :=
  (R.expand (undelimit w), ofBits (dropDelimited w))

/-- **The witness language** of the reduction: the words `delimit x ++ y` such that the witness bit
(`Cslib.Complexity.SAT.witnessBit`) of the variable `y` in the written-out formula of `x` is
`true`. Every word is read through the total functions `undelimit` and `dropDelimited`, so a word
that is not `delimit x ++ y` also gets a query; see `delimit_append_mem_witnessLanguage_iff` for the
well-formed words. -/
def witnessLanguage : Language Bool :=
  {w | SAT.witnessBit (R.witnessQuery w) = true}

private theorem literalOfOutputs_ofFn {q r : ℕ} (D : Circuit signature q (3 * (r + 1)))
    (x : BitString q) (j : Fin 3) :
    literalOfOutputs r (List.ofFn (D.eval interpretation x)) j =
      ((Cslib.BitString.equivFin r
          (fun i => D.eval interpretation x (SuccinctVerifier.addressWire r j i)) : ℕ),
        D.eval interpretation x (SuccinctVerifier.signWire r j)) := by
  have hj := j.isLt
  have hlt : j.val * (r + 1) + r < 3 * (r + 1) := by
    have := Nat.mul_le_mul_right (r + 1) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  refine Prod.ext ?_ ?_
  · simp only [literalOfOutputs]
    rw [← ofBits_ofFn]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i h₁ h₂
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      rfl
  · simp only [literalOfOutputs]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    rfl

/-- **The written-out formula is the succinct 3-CNF** `toCNF (R.decoder x)` with its variables
relabeled by the little-endian value `Cslib.BitString.equivFin` of its bits. -/
theorem expand_eq_relabel (x : List Bool) :
    R.expand x = (SuccinctVerifier.toCNF (R.decoder x)).relabel
      (Fin.val ∘ Cslib.BitString.equivFin (R.variableBits x)) := by
  rw [expand, expandUpTo, SuccinctVerifier.toCNF, CNF.relabel, Cslib.BitString.enumList_eq_map_ofFn,
    List.map_map, List.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply, evalCircuitOutputs_code, SuccinctVerifier.clause,
    Clause.relabel, List.map_ofFn]
  rw [show clauseOfOutputs (R.variableBits x)
      (List.ofFn ((R.decoder x).eval interpretation v)) =
      List.ofFn fun j : Fin 3 => literalOfOutputs (R.variableBits x)
        (List.ofFn ((R.decoder x).eval interpretation v)) j from rfl]
  congr 1
  funext j
  rw [literalOfOutputs_ofFn]
  rfl

/-- The written-out formula of an instance in `H` is satisfiable. -/
theorem expand_mem_SAT {x : List Bool} (hx : x ∈ H) : R.expand x ∈ SAT := by
  rw [expand_eq_relabel]
  exact (CNF.satisfiable_relabel
    (Fin.val_injective.comp (Cslib.BitString.equivFin _).injective) _).2 ((R.mem_iff x).1 hx)

end LinearReduction

/-- The inputs that `Boolean.prefixCircuit p` supplies, `p` followed by the live bits, as the word
`p ++ x`. -/
private theorem append_prefix_eq_ofList (p : List Bool) {n : ℕ} (x : BitString n) :
    Fin.append (fun i : Fin p.length => p[i.val]) x =
      BitString.ofList (p.length + n) (p ++ List.ofFn x) := by
  rw [BitString.ofList_append rfl (by simp), BitString.ofList_ofFn]
  congr 1
  funext i
  simp [BitString.ofList, List.getD_eq_getElem?_getD]

namespace LinearReduction

variable {H : Set (List Bool)} (R : LinearReduction H)

/-- **Membership in the witness language, for every word**: the witness bit of the variable numbered
by `dropDelimited w` in the written-out formula of `undelimit w`. Both readers are total, so
malformed words get a query too; for well-formed words see
`delimit_append_mem_witnessLanguage_iff`. -/
theorem mem_witnessLanguage_iff (w : List Bool) :
    w ∈ R.witnessLanguage ↔
      SAT.witnessBit (R.expand (undelimit w), ofBits (dropDelimited w)) = true := Iff.rfl

/-- **Membership in the witness language of a word `delimit x ++ y`**, with `y` the bits of a
variable `v`: the witness bit of `v` in the written-out formula of `x` is true. Words that are not
of this form are read through the total functions `undelimit` and `dropDelimited`; for example `[]`
and `delimit []` define the same witness query, so the language alone does not characterize
well-formed framed words. -/
theorem delimit_append_mem_witnessLanguage_iff (x : List Bool) (v : BitString (R.variableBits x)) :
    delimit x ++ List.ofFn v ∈ R.witnessLanguage ↔
      SAT.witnessBit (R.expand x, (Cslib.BitString.equivFin _ v : ℕ)) = true := by
  rw [mem_witnessLanguage_iff]
  simp only [undelimit_delimit_append, dropDelimited_delimit_append, ofBits_ofFn]

/-- **Circuits for the witness language compute witness bits**: hardwiring `delimit x` into a
circuit for the witness language at length `|delimit x| + R.variableBits x` gives a circuit whose
value at a variable `v` is the witness bit of `v` in the written-out formula of `x`. -/
theorem eval_prefixCircuit_witnessLanguage (x : List Bool)
    (C : Circuit signature ((delimit x).length + R.variableBits x) 1)
    (hC : C.Computes interpretation
      (single (R.witnessLanguage.slice ((delimit x).length + R.variableBits x))))
    (v : BitString (R.variableBits x)) :
    (prefixCircuit (delimit x) C).eval interpretation v 0 =
      SAT.witnessBit (R.expand x, (Cslib.BitString.equivFin _ v : ℕ)) := by
  classical
  rw [eval_prefixCircuit, append_prefix_eq_ofList]
  have hU := congrFun (hC (BitString.ofList ((delimit x).length + R.variableBits x)
    (delimit x ++ List.ofFn v))) 0
  rw [hU]
  simp only [single, Language.slice]
  rw [BitString.ofFn_ofList (by simp), Bool.eq_iff_iff, decide_eq_true_eq]
  exact R.delimit_append_mem_witnessLanguage_iff x v

/-! #### The witness language is in `E ^ NP` -/

/-- Literals of decoder outputs are polynomial-time from the variable width in unary and the
outputs. -/
private theorem computableInPolyTime_literalOfOutputs {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {out : α → List Bool} (hr : ComputableInPolyTime r encIn encUnary)
    (hout : ComputableInPolyTime out encIn (encList encBool)) (j : ℕ) :
    ComputableInPolyTime (fun a => literalOfOutputs (r a) (out a) j) encIn
      (encProd encNat encBool) := by
  unfold literalOfOutputs
  have hstart : ComputableInPolyTime (fun a => j * (r a + 1)) encIn encUnary := by fun_prop
  have hbits := ComputableInPolyTime.listToBits.comp
    (listTakeWithInput (listDropWithInput hout hstart) hr)
  have hvar := ComputableInPolyTime.bitsToNat.comp hbits
  have hsign := listGetDWithInput hout (by fun_prop : ComputableInPolyTime
    (fun a => j * (r a + 1) + r a) encIn encUnary) false
  exact hvar.prod hsign

/-- Clauses of decoder outputs are polynomial-time from the variable width in unary and the
outputs. -/
private theorem computableInPolyTime_clauseOfOutputs {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {out : α → List Bool} (hr : ComputableInPolyTime r encIn encUnary)
    (hout : ComputableInPolyTime out encIn (encList encBool)) :
    ComputableInPolyTime (fun a => clauseOfOutputs (r a) (out a)) encIn
      (encList (encProd encNat encBool)) := by
  unfold clauseOfOutputs
  exact cons' (computableInPolyTime_literalOfOutputs hr hout 0)
    (cons' (computableInPolyTime_literalOfOutputs hr hout 1)
      (cons' (computableInPolyTime_literalOfOutputs hr hout 2) (const [])))

/-- On a word padded by `N` in unary, the clauses at the addresses of
`min (R.addressBits x) (log₂ N)` bits are polynomial-time: there are at most `N` of them. For
`N = 0` and `N = 1` the width is `0` and the single address word `[]` is enumerated. -/
private theorem computableInPolyTime_paddedQuery :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
      (R.expandUpTo (undelimit p.1) (min (R.addressBits (undelimit p.1)) (Nat.log 2 p.2)),
        ofBits (dropDelimited p.1)))
      (encProd encBits encUnary) (encProd encCNF encNat) := by
  set E := encProd encBits encUnary
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => undelimit p.1) E encBits :=
    ComputableInPolyTime.undelimit.comp (fst _ _)
  have hcount : ComputableInPolyTime (fun p : List Bool × ℕ =>
      min (R.addressBits (undelimit p.1)) (Nat.log 2 p.2)) E encUnary := by
    have hq := R.addressBits_polyTime.comp hx
    have hlog := ComputableInPolyTime.unary_log_two.comp (snd encBits encUnary)
    fun_prop
  have henum := ComputableInPolyTime.bitsEnumList_of_le_mul_log (c := 1) hcount fun p => by
    have hN : p.2 ≤ (E p).length := by
      simp only [E, length_encProd, encUnary_apply, List.length_replicate]
      omega
    have := Nat.log_mono_right (b := 2) hN
    have := min_le_right (R.addressBits (undelimit p.1)) (Nat.log 2 p.2)
    omega
  have hcode := (R.decoder_polyTime.comp hx).comp (fst E encBits)
  have hr := (R.variableBits_polyTime.comp hx).comp (fst E encBits)
  have hout := ComputableInPolyTime.bitsToList.comp
    (computableInPolyTime_evalCircuitOutputs hcode (snd E encBits))
  have hclause : ComputableInPolyTime (fun pa : (List Bool × ℕ) × List Bool =>
      clauseOfOutputs (R.variableBits (undelimit pa.1.1))
        (evalCircuitOutputs (R.decoder (undelimit pa.1.1)).code pa.2))
      (encProd E encBits) (encList (encProd encNat encBool)) :=
    computableInPolyTime_clauseOfOutputs hr hout
  have hmap := mapWithInput (f := fun (p : List Bool × ℕ) (a : List Bool) =>
    clauseOfOutputs (R.variableBits (undelimit p.1))
      (evalCircuitOutputs (R.decoder (undelimit p.1)).code a))
    henum hclause
  have hvar := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.dropDelimited.comp (fst encBits encUnary))
  exact (hmap.prod hvar).of_enc_eq fun _ => rfl

/-- **The witness language is in `E ^ NP`**: on a word `delimit x ++ y`, write out the formula of
`x` in time `2 ^ O(|x|)` by padding the polynomial-time expansion with `2 ^ R.addressBits x`, then
run the `SAT` self-reduction against an `NP` oracle. -/
theorem witnessLanguage_mem_ENP : (R.witnessLanguage : Set (List Bool)) ∈ ENP encBits := by
  have hν : ComputableInPolyTime (fun w => R.addressBits (undelimit w)) encBits encUnary :=
    R.addressBits_polyTime.comp ComputableInPolyTime.undelimit
  obtain ⟨C₀, D₀, hpad⟩ := (R.computableInPolyTime_paddedQuery).exists_computableInO_pad hν
  have heq : (fun w => (R.expandUpTo (undelimit (w, 2 ^ R.addressBits (undelimit w)).1)
      (min (R.addressBits (undelimit (w, 2 ^ R.addressBits (undelimit w)).1))
        (Nat.log 2 (w, 2 ^ R.addressBits (undelimit w)).2)),
      ofBits (dropDelimited (w, 2 ^ R.addressBits (undelimit w)).1))) =
      R.witnessQuery := by
    funext w
    simp only [witnessQuery, expand, Nat.log_pow Nat.one_lt_two, min_self]
  rw [heq] at hpad
  have hT (w : List Bool) :
      C₀ * 2 ^ (D₀ * R.addressBits (undelimit w)) * ((encBits w).length + 1) ^ D₀ ≤
        (C₀ * 2 ^ (D₀ * R.lin)) * (2 ^ (D₀ * (R.lin + 1) * (encBits w).length) + 1) := by
    set n := (encBits w).length
    have hu : (undelimit w).length ≤ n := length_undelimit_le w
    have hq := R.addressBits_le (undelimit w)
    have hqle : R.addressBits (undelimit w) ≤ R.lin * n + R.lin := by
      have := Nat.mul_le_mul_left R.lin hu
      omega
    have h1 : 2 ^ (D₀ * R.addressBits (undelimit w)) ≤
        2 ^ (D₀ * R.lin) * 2 ^ (D₀ * R.lin * n) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h2 : (n + 1) ^ D₀ ≤ 2 ^ (D₀ * n) := Nat.succ_pow_le_two_pow_mul n D₀
    have h3 : 2 ^ (D₀ * R.lin * n) * 2 ^ (D₀ * n) = 2 ^ (D₀ * (R.lin + 1) * n) := by
      rw [← pow_add]
      congr 1
      ring
    calc C₀ * 2 ^ (D₀ * R.addressBits (undelimit w)) * (n + 1) ^ D₀
        ≤ C₀ * (2 ^ (D₀ * R.lin) * 2 ^ (D₀ * R.lin * n)) * 2 ^ (D₀ * n) := by gcongr
      _ = (C₀ * 2 ^ (D₀ * R.lin)) * 2 ^ (D₀ * (R.lin + 1) * n) := by rw [← h3]; ring
      _ ≤ (C₀ * 2 ^ (D₀ * R.lin)) * (2 ^ (D₀ * (R.lin + 1) * n) + 1) := by gcongr; omega
  exact preimage_witnessBit_mem_ENP (d := D₀ * (R.lin + 1)) (hpad.mono_time _ hT)

end LinearReduction

end Cslib.Complexity.AlgorithmsToLowerBounds
