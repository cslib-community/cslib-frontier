/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
public import CslibFrontier.Computability.PCP.WrappedDeBruijnConstraintTerms
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Affine verifier inputs for wrapped coloring

The wrapped coloring domain and its eighteen queries determine the modulus selection and the
field-point prefix in the encoded affine verifier input. The low-level construction takes the terms
and two subcheck tape widths as inputs. The compiler uses the prepared field and roots to derive
the terms from the supplied alphabet and local predicate.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnAffineInput` assembles the encoded verifier input.
* `Cslib.PCP.wrappedDeBruijnCompiledAffineInput` fills in the terms for the local predicates.

## Main results

* `Cslib.PCP.wrappedDeBruijnAffineInput_domain` identifies the field and the decoded points.
* `Cslib.PCP.wrappedDeBruijnAffineInput_rootWord` shows that the two root decoders agree.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnAffineInput` gives the preparation time bound
  when the explicit domain has polynomial size.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCompiledAffineInput` extends that bound to
  preparation with a polynomial-time local predicate.
* `Cslib.PCP.eval_wrappedDeBruijnCompiledAffineInput_vertex` identifies the two compiled
  equations at each vertex: the local rejection bit and the alphabet membership check.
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
  have hroots := bitsEnumList_of_polyBounded (by polytime) hbudget
  have hslots := computableInPolyTime_wrappedDeBruijnAffineSlots hclock hk
  have htail := computableInPolyTime_wrappedDeBruijnVerifierModulusTail
    hslots.length_list' hdegree hroots.length_list'
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots hslots hterms hlabeling hquotient
    (by polytime)

/-- Prepare the wrapped coloring verifier input from an explicit alphabet, a unary-bound
clock order, and a Boolean local predicate. The field is sized using the alphabet cardinality
as the individual degree bound, and the supplied subcheck tape widths are carried through. -/
def wrappedDeBruijnCompiledAffineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) : BinaryAffineVerifierInput :=
  let input :=
    wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
  let terms :=
    wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet input.roots accepts
  { input with terms := terms }

/-- Use the domain and field laws of the low-level constructor with the compiled terms. -/
theorem wrappedDeBruijnCompiledAffineInput_eq_affineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
    let terms :=
      wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet input.roots accepts
    wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts labelingWidth
      quotientWidth =
      wrappedDeBruijnAffineInput clockTail k alphabet.length terms labelingWidth quotientWidth := by
  simp only [wrappedDeBruijnCompiledAffineInput, wrappedDeBruijnAffineInput]

/-- Full term and input preparation is polynomial-time when the wrapped domain has polynomial
size and the predicate is polynomial-time on unary layer and color indices and the raw payload.
The layer order, payload parameter and subcheck tape widths are unary. -/
theorem computableInPolyTime_wrappedDeBruijnCompiledAffineInput {I : Type}
    {enc : I ↪ List Bool} {clockTail : I → List Bool} {k order labelingWidth quotientWidth : I → ℕ}
    {alphabet : I → List (List Bool)} {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCompiledAffineInput (clockTail x) (k x)
      (order x) (alphabet x) (accepts x) (labelingWidth x) (quotientWidth x))
      enc BinaryAffineVerifierInput.enc := by
  let prepare := fun x => wrappedDeBruijnAffineInput (clockTail x) (k x) (alphabet x).length
    [] (labelingWidth x) (quotientWidth x)
  have hprepare : ComputableInPolyTime prepare enc BinaryAffineVerifierInput.enc :=
    computableInPolyTime_wrappedDeBruijnAffineInput hclock hk halphabet.length_list'
      (const []) hlabeling hquotient hbudget
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime hprepare
  have hroots := BinaryAffineVerifierInput.enc_roots_polyTime hprepare
  have hterms := computableInPolyTime_wrappedDeBruijnConstraintTerms hclock htail horder halphabet
    hroots haccepts
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots
    (BinaryAffineVerifierInput.enc_slots_polyTime hprepare) hterms hlabeling hquotient
    (BinaryAffineVerifierInput.enc_pointWidth_polyTime hprepare)

/-- The field selector supplies an irreducible modulus for every compiled verifier input. -/
theorem irreducible_wrappedDeBruijnCompiledAffineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    Irreducible (polyOfBits (input.modulusTail ++ [true])) := by
  exact (wrappedDeBruijnAffineInput_field clockTail k alphabet.length []
    labelingWidth quotientWidth).1

private theorem mk_polyOfBits_taggedVertex {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true]))) {q : (ZMod 2)[X]} {k : ℕ}
    (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (tag : Bool) :
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail i.val payload
    AdjoinRoot.mk q (polyOfBits (packed ++ [tag])) =
      wrappedDeBruijnEmbedding q g (w, i) +
        if tag then AdjoinRoot.root q ^ (clockTail.length + k + 1) else 0 := by
  intro payload packed
  have hlen : packed.length = clockTail.length + k + 1 := by
    simp [packed, payload, length_wrappedDeBruijnVertexWord, Nat.add_assoc]
  simp only [polyOfBits_append, hlen, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
    wrappedDeBruijnEmbedding, show polyOfBits packed = wrappedDeBruijnPolynomial g (w, i) from
      polyOfBits_wrappedDeBruijnVertexWord g hg w i]
  cases tag <;> simp [polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_false,
    BitString.bitEquiv_symm_true]

private theorem wrappedDeBruijnAffineInput_decodedRoots_injective (clockTail : List Bool)
    (k answerDegree : ℕ) (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth
      quotientWidth
    Function.Injective fun j : Fin input.roots.length =>
      fieldOfBits (modulusBasis input.modulusTail) (input.roots.getD j []) := by
  intro input i j heq
  let B := modulusBasis input.modulusTail
  let width := clockTail.length + k + 2
  have hi : input.roots.getD i [] ∈ input.roots := List.getD_mem [] i.isLt
  have hj : input.roots.getD j [] ∈ input.roots := List.getD_mem [] j.isLt
  have hli : (input.roots.getD i []).length = width := BitString.length_of_mem_enumList hi
  have hlj : (input.roots.getD j []).length = width := BitString.length_of_mem_enumList hj
  have hle := (wrappedDeBruijnAffineInput_rootWord clockTail k answerDegree terms
    labelingWidth quotientWidth _ hi).1
  have hword : input.roots.getD i [] = input.roots.getD j [] := by
    apply List.ext_getElem (hli.trans hlj.symm)
    intro b hbi hbj
    have hbit := congrArg (fun x => B.repr x ⟨b, hbi.trans_le hle⟩) heq
    exact BitString.bitEquiv.symm.injective (by
      simpa only [B, repr_fieldOfBits, Fin.val_mk, List.getD_eq_getElem _ _ hbi,
        List.getD_eq_getElem _ _ hbj] using hbit)
  apply (List.nodup_iff_injective_getElem.mp (BitString.nodup_enumList width))
  change input.roots[i.val] = input.roots[j.val]
  simpa only [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] using hword

/-- With a labeling interpreted as a field function, the compiler's equation at a packed
original vertex is its local rejection bit, provided the three colors are in the decoded
alphabet. The equation at the translated vertex vanishes exactly for an alphabet symbol.
The evaluation uses the verifier's slot order and appends the decoded point after the labels. -/
theorem eval_wrappedDeBruijnCompiledAffineInput_vertex {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true]))) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail i.val payload
    let vertex := (w, i)
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    let neighbors := ![vertex, wrappedDeBruijnSuccessor 0 vertex, wrappedDeBruijnSuccessor 1 vertex]
    ∀ f : AdjoinRoot q → AdjoinRoot q,
      let args (tag : Bool) (j : ℕ) :=
        let word := packed ++ [tag]
        let point := AdjoinRoot.mk q (polyOfBits word)
        let labels := input.slots.map fun slot =>
          f (AdjoinRoot.mk q (polyOfBits (slot.address input.modulusTail word)))
        (labels ++ [point]).getD j 0
      let evaluate (tag : Bool) := MvPolynomial.eval (args tag) (polynomialOfTerms B input.terms)
      ((evaluate true = 0 ↔ f (embed vertex) ∈ alphabet.map (fieldOfBits B))) ∧
      ((Function.Injective fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])) →
        ∀ colors : Fin 3 → Fin alphabet.length,
          (∀ j, f (embed (neighbors j)) = fieldOfBits B (alphabet.getD (colors j) [])) →
          evaluate false = if accepts i.val payload (fun j => (colors j).val) then 0 else 1) := by
  intro input q hq B payload packed vertex embed neighbors f args evaluate
  have hslots : input.slots.length = 18 := List.length_ofFn
  have hmem (tag : Bool) : packed ++ [tag] ∈ input.roots := by
    change packed ++ [tag] ∈ BitString.enumList (clockTail.length + k + 2)
    rw [BitString.mem_enumList]
    simp [packed, payload, length_wrappedDeBruijnVertexWord, Nat.add_assoc]
  have hpoint (tag : Bool) : args tag 18 = fieldOfBits B (packed ++ [tag]) := by
    simp only [args, List.getD_append_singleton, List.length_map, hslots,
      lt_irrefl, ite_false, ite_true]
    exact (wrappedDeBruijnAffineInput_rootWord clockTail k alphabet.length [] labelingWidth
      quotientWidth (packed ++ [tag]) (hmem tag)).2.symm
  have hslice (tag : Bool) :
      evaluate tag = MvPolynomial.eval (args tag) (polynomialOfTerms B
        (if tag then alphabetMembershipTerms input.modulusTail alphabet 1
        else wrappedDeBruijnVertexTerms clockTail input.modulusTail (orderOf g)
          alphabet packed accepts)) :=
    eval_wrappedDeBruijnConstraintTerms clockTail input.modulusTail (orderOf g) alphabet
      input.roots accepts packed tag (hmem tag) (args tag)
      (wrappedDeBruijnAffineInput_decodedRoots_injective clockTail k alphabet.length []
        labelingWidth quotientWidth) (hpoint tag)
  have hquery (tag : Bool) (j : Fin 18) :
      let point := AdjoinRoot.mk q (polyOfBits (packed ++ [tag]))
      args tag j.val = f (match wrappedDeBruijnQueryIndex.symm j with
        | .inl () => point
        | .inr (.inl ()) => point + AdjoinRoot.root q ^ (clockTail.length + k + 1)
        | .inr (.inr c) => AdjoinRoot.root q * point +
          wrappedDeBruijnShift (polyOfBits (clockTail ++ [true])) q k c) := by
    simp only [args, input, wrappedDeBruijnCompiledAffineInput, wrappedDeBruijnAffineInput,
      List.map_ofFn]
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using j.isLt),
      List.getD_ofFn, Function.comp_apply]
    exact congrArg f
      (mk_polyOfBits_wrappedDeBruijnAffineSlot_address clockTail input.modulusTail k j _)
  have htranslate : args true 1 = f (embed vertex) := by
    have h := hquery true (wrappedDeBruijnQueryIndex (.inr (.inl ())))
    dsimp only at h
    rw [Equiv.symm_apply_apply, mk_polyOfBits_taggedVertex g hg w i true] at h
    let _ : CharP (AdjoinRoot q) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot q)).injective 2
    simpa [wrappedDeBruijnQueryIndex_translate, embed, vertex, add_assoc,
      CharTwo.add_self_eq_zero] using h
  refine ⟨?_, ?_⟩
  · rw [hslice]
    simp only [ite_true]
    exact (eval_polynomialOfTerms_alphabetMembershipTerms input.modulusTail alphabet 1
      (args true)).trans (by rw [htranslate])
  · intro hdistinct colors hcolors
    rw [hslice]
    simp only [Bool.false_eq_true, ite_false]
    refine eval_wrappedDeBruijnVertexTerms g hg input.modulusTail alphabet w i accepts colors
      (args false) hdistinct ?_
    intro j
    refine Eq.trans ?_ (hcolors j)
    have hvertex : AdjoinRoot.mk q (polyOfBits (packed ++ [false])) = embed vertex := by
      simpa only [Bool.false_eq_true, ite_false, add_zero] using
        mk_polyOfBits_taggedVertex g hg (q := q) w i false
    have hself := hquery false (wrappedDeBruijnQueryIndex (.inl ()))
    dsimp only at hself
    rw [Equiv.symm_apply_apply, hvertex] at hself
    have hsuccessor (edge : ZMod 2) :
        args false (wrappedDeBruijnQueryIndex (.inr (.inr
          (wrappedDeBruijnShiftIndex g w i edge)))).val =
          f (embed (wrappedDeBruijnSuccessor edge vertex)) := by
      have h := hquery false (wrappedDeBruijnQueryIndex (.inr (.inr
        (wrappedDeBruijnShiftIndex g w i edge))))
      dsimp only at h
      rw [Equiv.symm_apply_apply, hvertex] at h
      exact h.trans (congrArg f (wrappedDeBruijnEmbedding_step g hg w i edge).symm)
    fin_cases j
    · exact hself
    · exact hsuccessor 0
    · exact hsuccessor 1

end Cslib.PCP
