/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.UniformMaximal
public import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Hypercodes and uniform codes are undecidable for recursively enumerable languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] marks the
classes `L_h` of hypercodes and `L_u` of uniform codes as decidable "always" (remark: "always
finite"). By §9, p. 575, the language `L ⊆ X⁺` is given "in some constructive way", and footnote
40 there says it "could be given by a grammar or an acceptor or some other computing device;
which type, does not matter as long as the device can be effectively simulated by one of these".
Unrestricted grammars and Turing machines are such devices, and for the recursively enumerable
languages they present both properties are undecidable.

This module proves that. A recursively enumerable language is presented by a code
`c : Nat.Partrec.Code` as the set of words `w` on whose encoding `c` halts; every r.e. language
has such a code (`rePred_iff_exists_code`). Neither "this language is a hypercode" nor "this
language is a uniform code" is a computable predicate of `c`. Both follow from Rice's theorem
(`Cslib.ForMathlib.ComputablePred.not_computablePred_setOf_dom`): the empty language is a
hypercode and a uniform code, and the words of length `1` or `2` form a language that is neither
(it contains `a` and `a a` for a letter `a`). The argument is original; the chapter gives none.

So "always" holds only for restricted presentations: the regular and context-free cases are
decided in `RegularFinite`, `RegularOutfix` and `ContextFreeHypercode`. The source assumes an
alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; here any nonempty alphabet with a
`Primcodable` structure suffices. On the empty alphabet every language is `∅` or `{ε}`, and both
properties are decidable.

## Main results

* `Cslib.Language.not_computablePred_isHypercode_setOf_dom`,
  `Cslib.Language.not_computablePred_isUniformCode_setOf_dom`: the two undecidability results.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.ForMathlib.ComputablePred (not_computablePred_setOf_dom)

variable {α : Type*} [Primcodable α]

/-- The empty language is r.e. -/
private theorem rePred_mem_empty : REPred (· ∈ (∅ : Set (List α))) :=
  (ComputablePred.of_eq (p := fun _ : List α => False) ⟨inferInstance, Computable.const false⟩
    fun _ => by simp).to_re

/-- The language of the words of length `1` or `2` is r.e. -/
private theorem rePred_mem_length_pos_lt_three :
    REPred (· ∈ {w : List α | 0 < w.length ∧ w.length < 3}) :=
  (Cslib.ForMathlib.ComputablePred.and
    (ComputablePred.nat_lt (Computable.const 0) Computable.list_length)
    (ComputablePred.nat_lt Computable.list_length (Computable.const 3))).to_re

/-- **[JurgensenKonstantinidis1997, Table 9.1, row `L_h`], source corrected.** The table marks
hypercodes as decidable "always". For recursively enumerable languages, given by a code `c` as the
set of words on whose encoding `c` halts, whether the language is a hypercode is undecidable. -/
theorem not_computablePred_isHypercode_setOf_dom [Nonempty α] :
    ¬ComputablePred fun c : Nat.Partrec.Code =>
      IsHypercode {w : List α | (c.eval (Encodable.encode w)).Dom} := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine not_computablePred_setOf_dom rePred_mem_empty rePred_mem_length_pos_lt_three
    (fun _ h => h.elim) fun h => ?_
  have := h [a] (by simp) [a, a] (by simp) (List.singleton_sublist.mpr (by simp))
  simp at this

/-- **[JurgensenKonstantinidis1997, Table 9.1, row `L_u`], source corrected.** The table marks
uniform codes as decidable "always". For recursively enumerable languages, given by a code `c` as
the set of words on whose encoding `c` halts, whether the language is a uniform code is
undecidable. -/
theorem not_computablePred_isUniformCode_setOf_dom [Nonempty α] :
    ¬ComputablePred fun c : Nat.Partrec.Code =>
      IsUniformCode {w : List α | (c.eval (Encodable.encode w)).Dom} := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine not_computablePred_setOf_dom rePred_mem_empty rePred_mem_length_pos_lt_three
    ⟨1, one_pos, fun _ h => h.elim⟩ fun ⟨n, _, h⟩ => ?_
  have h₁ := h [a] (by simp)
  have h₂ := h [a, a] (by simp)
  simp only [List.length_cons] at h₁ h₂
  omega

end Cslib.Language
