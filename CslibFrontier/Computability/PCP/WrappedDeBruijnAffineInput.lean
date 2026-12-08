/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
public import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Affine verifier inputs for wrapped coloring

The wrapped coloring domain and its eighteen queries determine the modulus selection and the
field-point prefix in the encoded affine verifier input. The construction takes the terms and
the two subcheck tape widths as inputs.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnAffineInput` assembles the encoded verifier input.

## Main results

* `Cslib.PCP.wrappedDeBruijnAffineInput_domain` identifies the field and the decoded points.
* `Cslib.PCP.wrappedDeBruijnAffineInput_rootWord` shows that the two root decoders agree.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnAffineInput` gives the preparation time bound
  when the explicit domain has polynomial size.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime

/-- Assemble the explicit wrapped coloring domain and affine slots with a supplied term list
and the labeling and quotient check tape widths. The supplied answer degree is the individual
degree bound used for field selection. The field evaluation prefix spans the whole power basis. -/
@[expose]
def wrappedDeBruijnAffineInput (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) : BinaryAffineVerifierInput :=
  let roots := BitString.enumList (clockTail.length + k + 2)
  let slots := List.ofFn (wrappedDeBruijnAffineSlot clockTail k)
  let tail := wrappedDeBruijnVerifierModulusTail slots.length answerDegree roots.length
  ⟨tail, roots, slots, terms, labelingWidth, quotientWidth, tail.length⟩

private theorem wrappedDeBruijnAffineInput_field (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    Irreducible (polyOfBits (input.modulusTail ++ [true])) ∧
      clockTail.length + k + 2 < input.modulusTail.length := by
  intro input
  let rank := clockTail.length + k + 2
  let points := (BitString.enumList rank).length
  have hpoints : 1 < points := by
    simp only [points, BitString.length_enumList]
    exact Nat.one_lt_two_pow (by omega)
  obtain ⟨hmodulus, hcapacity⟩ :=
    wrappedDeBruijnVerifierModulusTail_spec (queries := 18) (degree := answerDegree) hpoints
  have hq : polyOfBits (input.modulusTail ++ [true]) =
      polyOfCode (wrappedDeBruijnVerifierFieldCode 18 answerDegree points) := by
    simpa only [input, wrappedDeBruijnAffineInput, List.length_ofFn] using hmodulus
  rw [hq]
  have hirr :=
    (wrappedDeBruijnVerifierFieldCode_spec (queries := 18) (degree := answerDegree) hpoints).1
  refine ⟨hirr, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
  simpa only [input, wrappedDeBruijnAffineInput, List.length_ofFn, points,
    BitString.length_enumList] using hcapacity

/-- Every prepared root word fits the modulus width. On these words the interpolation decoder
agrees with the full polynomial residue used for the vanishing test. -/
theorem wrappedDeBruijnAffineInput_rootWord (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) (word : List Bool) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    word ∈ input.roots → word.length ≤ input.modulusTail.length ∧
      fieldOfBits (modulusBasis input.modulusTail) word =
        AdjoinRoot.mk (polyOfBits (input.modulusTail ++ [true])) (polyOfBits word) := by
  intro input hword
  have hwidth :=
    (wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth).2
  have hwordWidth : word.length = clockTail.length + k + 2 :=
    BitString.length_of_mem_enumList hword
  have hle : word.length ≤ input.modulusTail.length := hwordWidth.le.trans hwidth.le
  exact ⟨hle, fieldOfBits_modulusBasis_of_length_le _ _ hle⟩

/-- The point prefix has the width of the selected field. With a full clock, the decoded
vanishing list enumerates the vertices and their translate once each. -/
theorem wrappedDeBruijnAffineInput_domain (clockTail : List Bool)
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))] {k : ℕ} (answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ)
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (horder : orderOf g + 1 = 2 ^ clockTail.length) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let roots := input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)
    Irreducible q ∧ input.pointWidth = q.natDegree ∧ roots.Nodup ∧
      {x | x ∈ roots} = Set.range e ∪
        Set.range (fun v => e v + AdjoinRoot.root q ^ (clockTail.length + k + 1)) := by
  intro input q e roots
  obtain ⟨hirr, hcapacity⟩ :=
    wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth
  have hwidth : q.natDegree = input.pointWidth := natDegree_polyOfBits_append_true _
  have hfit : clockTail.length + k + 1 < q.natDegree := by
    rw [hwidth]
    change clockTail.length + k + 1 < input.modulusTail.length
    exact (Nat.lt_succ_self _).trans hcapacity
  refine ⟨hirr, hwidth.symm, ?_⟩
  simpa only [input, wrappedDeBruijnAffineInput, e, roots, natDegree_polyOfBits_append_true] using
    wrappedDeBruijnEmbedding_evaluationDomain_enumList (q := q) (k := k) g
      (by simpa only [natDegree_polyOfBits_append_true] using horder)
      (by simpa only [natDegree_polyOfBits_append_true] using hfit)

/-- The input preparation is polynomial-time in the certified parameters and supplied terms
when the number of wrapped vanishing points is polynomially bounded. The width parameters are
in unary. -/
theorem computableInPolyTime_wrappedDeBruijnAffineInput {I : Type} {enc : I ↪ List Bool}
    {clockTail : I → List Bool} {k answerDegree labelingWidth quotientWidth : I → ℕ}
    {terms : I → List PolynomialTerm}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hdegree : ComputableInPolyTime answerDegree enc encUnary)
    (hterms : ComputableInPolyTime terms enc (encList PolynomialTerm.enc))
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2)) :
    ComputableInPolyTime (fun x => wrappedDeBruijnAffineInput (clockTail x) (k x) (answerDegree x)
      (terms x) (labelingWidth x) (quotientWidth x)) enc BinaryAffineVerifierInput.enc := by
  have hrank := unary_add' (unary_add' (length_bits.comp hclock) hk) (const 2)
  have hroots := bitsEnumList_of_polyBounded hrank hbudget
  have hslots := computableInPolyTime_wrappedDeBruijnAffineSlots hclock hk
  have htail := computableInPolyTime_wrappedDeBruijnVerifierModulusTail
    hslots.length_list' hdegree hroots.length_list'
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots hslots hterms hlabeling hquotient
    (length_bits.comp htail)

end Cslib.PCP
