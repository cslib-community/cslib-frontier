/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import CslibFrontier.Logics.FirstOrder.Ordered.Reduction
public import CslibFrontier.Logics.FirstOrder.Ordered.String
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reduction
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Diagonal
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# No `R`-complete language under first-order reductions

Every fixed `StringQuery k` has `evalTotal` computable in deterministic logarithmic space
(`StringQuery.computableInLogSpace_evalTotal`), by encoding `w` to `encodeString w`, running the
uncertified domain-counting transducer of `DomainInterpretation.computableInLogSpace_encodedMap`,
and projecting out the unary table. Hence `≤_fo` on bit strings (`StringReduces`) implies `≤ₘᴸ`
and `≤ₘᵖ`.

By `exists_isDecidable_not_polyTimeReducible` (undelayed diagonalization over `transducerIndexed`
composed with a decider in
`CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Diagonal`), for every
decidable `C` there is
a decidable `D` with `¬ D ≤_fo C` (`exists_isDecidable_not_stringReduces`), so `R` has no complete
(or hard decidable) language under `≤_fo` (`not_exists_isDecidable_stringComplete`). In fact,
padding the target to a nontrivial `C'` whose lower `≤ₘᵖ`-cone is closed under finite variations
refutes even `0`-ary queries and eventual `ℓ ≥ n₀` reductions simultaneously for `D`
(`exists_isDecidable_forall_eventually_not_reduces`). For arbitrary total computable reductions
`≤ₘ`, by contrast, `IsDecidable.mappingReducible_of_notMem_mem` applies.

The same diagonalization rules out `≤_fo`-complete decidable ordered queries for general finite
relational vocabularies under certified `Ordered.Reduces`
(`exists_isDecidable_not_reduces_query`), pulling target decidability back along a total decoder
for `encStructure`.

These non-completeness statements are standard diagonalization folklore with no cited named source
theorem (original arrangement reusing the native `FO ⊆ L` transducer in place of a standalone
uniform first-order syntax evaluator).

## Main results

* `Cslib.Logic.FO.Ordered.StringQuery.computableInLogSpace_evalTotal`,
  `.computableInPolyTime_evalTotal`: total query evaluation is logspace and polynomial-time.
* `Cslib.Logic.FO.Ordered.IsStringFOMap.computableInLogSpace`, `StringReduces.logSpaceReducible`,
  `StringReduces.polyTimeReducible`: `≤_fo` implies `≤ₘᴸ` and `≤ₘᵖ` on bit strings.
* `Cslib.Logic.FO.Ordered.exists_isDecidable_forall_eventually_not_reduces`,
  `exists_isDecidable_forall_not_reduces`, `exists_isDecidable_not_stringReduces`: for every
  decidable `C` there is a decidable `D ≰_fo C`.
* `Cslib.Logic.FO.Ordered.not_exists_isDecidable_stringComplete`: `R` has no `≤_fo`-complete
  bit-string language.
* `Cslib.Logic.FO.Ordered.exists_isDecidable_not_reduces_query`: general-vocabulary ordered query
  non-hardness for decidable targets under `Reduces`.
-/

public section

namespace Cslib.Logic.FO.Ordered

open Turing.MultiTapeTM Cslib.Complexity FirstOrder Language

namespace StringQuery

variable {k : ℕ} (I : StringQuery k)

/-- **Total evaluation of a fixed string query is computable in logarithmic space**, hence always
halts uniformly on all inputs (outputting `I(w)` for `|w| ≥ 2` and `[]` for `|w| < 2`). -/
theorem computableInLogSpace_evalTotal :
    ComputableInLogSpace I.evalTotal encBits encBits := by
  have henc : ComputableInLogSpace encodeString encBits encStructure := by
    unfold encodeString encStructure
    fun_prop
  have htab : ComputableInLogSpace (fun a : EncodedStructure => a.2.headD [])
      encStructure encBits := by
    unfold encStructure
    fun_prop
  have heq : I.evalTotal = fun w =>
      (I.toDomainInterpretation.encodedMap stringVocabulary stringVocabulary
        (encodeString w)).2.headD [] := by
    funext w
    rw [I.evalTotal_eq_table w]
    generalize I.toDomainInterpretation.encodedMap stringVocabulary stringVocabulary
      (encodeString w) = a
    rcases a with ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  rw [heq]
  exact htab.comp ((I.toDomainInterpretation.computableInLogSpace_encodedMap _ _).comp henc)

/-- Total evaluation of a fixed string query is polynomial-time computable. -/
theorem computableInPolyTime_evalTotal :
    ComputableInPolyTime I.evalTotal encBits encBits :=
  I.computableInLogSpace_evalTotal.computableInPolyTime

end StringQuery

/-- Every first-order string map is logspace computable (short inputs are handled by constants). -/
theorem IsStringFOMap.computableInLogSpace {f : List Bool → List Bool} (hf : IsStringFOMap f) :
    ComputableInLogSpace f encBits encBits := by
  obtain ⟨_, _, I, hfI⟩ := hf
  have heq : f = fun w =>
      if w.length ≤ 0 then f []
      else if w.length ≤ 1 then if w.headD false then f [true] else f [false]
      else I.evalTotal w := by
    funext w
    rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
    · simp
    · cases b <;> simp
    · have h2 : 2 ≤ (b :: c :: w).length := by simp
      simp [hfI _ h2]
  rw [heq]
  have := I.computableInLogSpace_evalTotal
  fun_prop

/-- `≤_fo` implies `≤ₘᴸ` on bit-string languages. -/
theorem StringReduces.logSpaceReducible {A B : Set (List Bool)} (h : StringReduces A B) :
    LogSpaceReducible encBits encBits A B :=
  let ⟨f, hf, hAB⟩ := h
  ⟨f, hf.computableInLogSpace, hAB⟩

/-- `≤_fo` implies `≤ₘᵖ` on bit-string languages. -/
theorem StringReduces.polyTimeReducible {A B : Set (List Bool)} (h : StringReduces A B) :
    PolyTimeReducible encBits encBits A B :=
  h.logSpaceReducible.polyTimeReducible

/-! ### Diagonalization with finite-variation robustness -/

private theorem finite_symmDiff_of_eventually {A B : Set (List Bool)} {n₀ : ℕ}
    (h : ∀ w : List Bool, n₀ ≤ w.length → (w ∈ A ↔ w ∈ B)) :
    (symmDiff A B).Finite := by
  refine (List.finite_length_le Bool n₀).subset fun w hw => ?_
  change w.length ≤ n₀
  by_contra hc
  have heq := h w (le_of_not_ge hc)
  simp only [Set.mem_symmDiff, heq] at hw
  tauto

/-- Prepending `false` to members of `C` and adding `[true]` yields a decidable target with
`[] ∉ C'` and `[true] ∈ C'` to which `C` `≤ₘᵖ`-reduces. -/
private theorem exists_nontrivial_target {C : Set (List Bool)} (hC : IsDecidable C encBits) :
    ∃ C' : Set (List Bool), IsDecidable C' encBits ∧ PolyTimeReducible encBits encBits C C' ∧
      ([] : List Bool) ∉ C' ∧ [true] ∈ C' := by
  let C' : Set (List Bool) := {w | ∃ u ∈ C, w = false :: u} ∪ {[true]}
  have hCC' : PolyTimeReducible encBits encBits C C' := by
    refine ⟨fun w => false :: w, by fun_prop, fun w => ?_⟩
    simp [C']
  have hdec' : IsDecidable C' encBits := by
    obtain ⟨f, hf, hfC⟩ := hC.exists_isComputable
    have htl : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits := by fun_prop
    have hisF : ComputableInPolyTime
        (fun w : List Bool => decide (w ≠ [] ∧ w.headD true = false)) encBits encBool := by
      polytime
    have hisT : ComputableInPolyTime (fun w : List Bool => decide (w = [true]))
        encBits encBool := by polytime
    refine isDecidable_iff.mpr ⟨_, IsComputable.ite hisF.isComputable
      (hf.comp htl.isComputable) hisT.isComputable, fun w => ?_⟩
    rcases w with _ | ⟨b, u⟩
    · simp [C']
    · cases b <;> simp [C', hfC]
  exact ⟨C', hdec', hCC', by simp [C'], by simp [C']⟩

/-- For every decidable `C`, some decidable `D` is not reducible to `C` by any query `I` (of any
arity, including `0`) even for all sufficiently long strings. -/
theorem exists_isDecidable_forall_eventually_not_reduces {C : Set (List Bool)}
    (hC : IsDecidable C encBits) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧
      ∀ {k : ℕ} (I : StringQuery k) (n₀ : ℕ),
        ∃ w : List Bool, ∃ hw : 2 ≤ w.length,
          n₀ ≤ w.length ∧ ¬(w ∈ D ↔ I.eval w hw ∈ C) := by
  obtain ⟨C', hdec', hCC', h0, h1⟩ := exists_nontrivial_target hC
  obtain ⟨D, hD, hnred⟩ := exists_isDecidable_not_polyTimeReducible hdec'
  refine ⟨D, hD, fun I n₀ => ?_⟩
  by_contra! hc
  have hfin : (symmDiff (I.evalTotal ⁻¹' C) D).Finite :=
    finite_symmDiff_of_eventually (n₀ := n₀ + 2) fun w hw => by
      have h2 : 2 ≤ w.length := by omega
      have hn : n₀ ≤ w.length := by omega
      simpa [I.evalTotal_of_two_le h2] using (hc w h2 hn).symm
  have hpre : PolyTimeReducible encBits encBits (I.evalTotal ⁻¹' C) C' :=
    PolyTimeReducible.trans ⟨I.evalTotal, I.computableInPolyTime_evalTotal, fun _ => Iff.rfl⟩ hCC'
  exact hnred (polyTimeReducible_of_symmDiff_finite_left hpre hfin h0 h1)

/-- For every decidable `C`, some decidable `D` has no query `I` with `I.Reduces D C` on
`ℓ ≥ 2`. -/
theorem exists_isDecidable_forall_not_reduces {C : Set (List Bool)}
    (hC : IsDecidable C encBits) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧
      ∀ {k : ℕ} (I : StringQuery k), ¬I.Reduces D C := by
  obtain ⟨D, hD, hn⟩ := exists_isDecidable_forall_eventually_not_reduces hC
  exact ⟨D, hD, fun I hI => let ⟨w, hw, _, hne⟩ := hn I 0
    hne (hI w hw)⟩

/-- **For every `C ∈ R` there is `D ∈ R` with `D ≰_fo C`.** -/
theorem exists_isDecidable_not_stringReduces {C : Set (List Bool)}
    (hC : IsDecidable C encBits) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧ ¬StringReduces D C :=
  let ⟨D, hD, hn⟩ := exists_isDecidable_not_polyTimeReducible hC
  ⟨D, hD, fun h => hn h.polyTimeReducible⟩

/-- **`R` has no complete language under `≤_fo`.** -/
theorem not_exists_isDecidable_stringComplete :
    ¬∃ C : Set (List Bool), IsDecidable C encBits ∧
      ∀ D : Set (List Bool), IsDecidable D encBits → StringReduces D C := by
  rintro ⟨C, hC, hhard⟩
  obtain ⟨D, hD, hn⟩ := exists_isDecidable_not_stringReduces hC
  exact hn (hhard D hD)

/-! ### General-vocabulary ordered query variant -/

private theorem isDecidable_encodedLanguage_toStringQuery {D : Set (List Bool)}
    (hD : IsDecidable D encBits) :
    IsDecidable ((toStringQuery D).encodedLanguage stringVocabulary) encStructure := by
  obtain ⟨f, hf, hfD⟩ := hD.exists_isComputable
  have hhd : ComputableInPolyTime (fun a : EncodedStructure => a.2.headD [])
      encStructure encBits := by
    unfold encStructure
    fun_prop
  have hok : ComputableInPolyTime
      (fun a : EncodedStructure => stringVocabulary.checkShape a && decide (2 ≤ a.1))
      encStructure encBool := by
    have : ComputableInPolyTime stringVocabulary.checkShape encStructure encBool := by fun_prop
    unfold encStructure at *
    polytime
  have hfalse : IsComputable (fun _ : EncodedStructure => false) encStructure encBool :=
    (ComputableInPolyTime.const (encIn := encStructure) (encOut := encBool) false).isComputable
  refine isDecidable_iff.mpr ⟨_, IsComputable.ite hok.isComputable
    (hf.comp hhd.isComputable) hfalse, fun a => ?_⟩
  simp only [Query.encodedLanguage, Set.mem_ofPred_eq, Function.comp_apply,
    ← stringVocabulary.checkShape_eq_true_iff]
  by_cases hc : stringVocabulary.checkShape a = true ∧ 2 ≤ a.1
  · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, true_and, exists_true_left]
    change toString (decoded stringVocabulary a hc.2) ∈ D ↔ _
    rw [toString_decoded ((stringVocabulary.checkShape_eq_true_iff a).mp hc.1) hc.2, hfD]
  · have : (stringVocabulary.checkShape a && decide (2 ≤ a.1)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hs : stringVocabulary.checkShape a = true
      · exact Or.inr fun h => hc ⟨hs, h⟩
      · exact Or.inl (Bool.eq_false_iff.mpr hs)
    simp only [this, Bool.false_eq_true, ↓reduceIte, iff_false, not_and, not_exists]
    intro hs h2 _
    exact hc ⟨hs, h2⟩

/-- For any finite relational target vocabulary and ordered query `K'` whose encoded language is
decidable, some ordered string query `K` with decidable encoded language does not `≤_fo`-reduce
to `K'` under certified `Ordered.Reduces`. Thus no decidable-encoded query on any vocabulary is
hard for decidable-encoded queries. -/
theorem exists_isDecidable_not_reduces_query {L' : Language} [L'.IsRelational]
    (v' : Vocabulary L') {K' : Query L'}
    (hK' : IsDecidable (K'.encodedLanguage v') encStructure) :
    ∃ K : Query stringLanguage,
      IsDecidable (K.encodedLanguage stringVocabulary) encStructure ∧ ¬Reduces K K' := by
  let dec : Decoder encStructure := Decoder.pair Decoder.unary (Decoder.list Decoder.bits)
  have hcb : IsDecidable (dec.decode ⁻¹' K'.encodedLanguage v') encBits :=
    hK'.of_mappingReducible ⟨dec.decode, dec.computableInPolyTime.isComputable, fun _ => Iff.rfl⟩
  obtain ⟨C', hdec', hCC', h0, h1⟩ := exists_nontrivial_target hcb
  obtain ⟨D, hD, hnred⟩ := exists_isDecidable_not_polyTimeReducible hdec'
  refine ⟨toStringQuery D, isDecidable_encodedLanguage_toStringQuery hD, fun hred => hnred ?_⟩
  have henc : ComputableInPolyTime encodeString encBits encStructure := by
    unfold encodeString encStructure
    fun_prop
  have hid : PolyTimeReducible encStructure encBits (K'.encodedLanguage v')
      (dec.decode ⁻¹' K'.encodedLanguage v') :=
    ⟨encStructure, ComputableInPolyTime.of_eq fun _ => rfl,
      fun _ => by simp only [Set.mem_preimage, dec.decode_enc]⟩
  have hpre : PolyTimeReducible encBits encBits
      (encodeString ⁻¹' (toStringQuery D).encodedLanguage stringVocabulary) C' :=
    (PolyTimeReducible.trans ⟨encodeString, henc, fun _ => Iff.rfl⟩
      ((hred.logSpaceReducible stringVocabulary v').polyTimeReducible.trans hid)).trans hCC'
  have hfin : (symmDiff (encodeString ⁻¹' (toStringQuery D).encodedLanguage stringVocabulary)
      D).Finite :=
    finite_symmDiff_of_eventually (n₀ := 2) fun w hw => by
      simpa using encodeString_mem_encodedLanguage_toStringQuery (A := D) hw
  exact polyTimeReducible_of_symmDiff_finite_left hpre hfin h0 h1

end Cslib.Logic.FO.Ordered
