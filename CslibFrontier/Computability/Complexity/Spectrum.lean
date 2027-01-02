/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Logics.FirstOrder.Spectrum
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Padding.TallyEquiv
import CslibFrontier.Computability.Complexity.Fagin.Converse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# The spectrum theorem: first-order spectra are the sets in `NE`

The spectrum of a first-order sentence is the set of sizes of its finite models. This module proves
that a set of positive integers, written in binary, is a spectrum exactly when it is in
`NE = ⋃ k, NTIME (2 ^ (k * n))` [Fagin, Theorem 6(2), printed p. 53, and p. 59][Fagin1974]. Fagin
writes that J. Bennett was apparently the first to prove it and did not publish the proof, and that
the first published proof is by Jones and Selman (printed p. 58, citing their conference paper
[Jones and Selman][JonesSelman1972]; the journal version is [Jones and Selman][JonesSelman1974]).

It follows that spectra are closed under complement if and only if `NE` is.

The proof reads the theorem off Fagin's theorem for classes of structures. A structure over the
empty vocabulary is determined up to isomorphism by its cardinality, and the structure encoding
`Cslib.Logic.encStructure` writes the cardinality in unary. So Fagin's theorem says that the spectra
are the sets of positive integers in `NP encUnary`, and `NP encUnary = NE encNat`
(`Cslib.Complexity.NP_encUnary_eq_NE_encNat`).

## Conventions

* `Cslib.Logic.FO.IsFOSpectrum` uses finite relational vocabularies, as [the
  survey][DurandJonesMakowskyMore2009] does by default (p. 6). Fagin also allows function symbols
  (printed p. 47). This does not change the class of spectra: a function is replaced by its graph.
* A spectrum contains positive integers only. The set `{0}` is in `NE encNat` and is not a spectrum,
  so the positivity condition cannot be omitted.
* `Cslib.Encoding.encNat` writes a number in binary with the least significant digit first and
  without leading zeros. Fagin writes the most significant digit first; reversing a word takes
  linear time.
* `Cslib.Complexity.NE` bounds every computation path: within the time bound each path halts or gets
  stuck, and a stuck path does not accept. In the paper the bound applies to an accepting
  computation on each accepted word. For the bounds `2 ^ (k * n)` a clock turns the second
  convention into the first.

## Main results

* `Cslib.Logic.FO.isFOSpectrum_iff_mem_NE`: the spectrum theorem.
* `Cslib.Logic.FO.forall_isFOSpectrum_compl_iff`: spectra are closed under complement in the
  positive integers if and only if `NE` is closed under complement.

## References

* [G. Asser, *Das Repräsentantenproblem im Prädikatenkalkül der ersten Stufe mit
  Identität*][Asser1955]
* [A. Durand, N. D. Jones, J. A. Makowsky, M. More, *Fifty years of the spectrum problem: survey
  and new results*][DurandJonesMakowskyMore2009]
* [R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*][Fagin1974]
* [N. D. Jones, A. L. Selman, *Turing Machines and the Spectra of First-Order Formulas with
  Equality*][JonesSelman1972]
* [N. D. Jones, A. L. Selman, *Turing Machines and the Spectra of First-Order
  Formulas*][JonesSelman1974]
-/

public section

open FirstOrder CategoryTheory Turing.MultiTapeTM Cslib.Complexity

namespace Cslib.Logic.FO

/-- The spectrum theorem for unary numbers, which is Fagin's theorem over the empty vocabulary: an
input `⟨n, tables⟩` is well formed when it has no tables, and it encodes the structures with `n`
elements. -/
private theorem isFOSpectrum_iff_mem_NP_encUnary {S : Set ℕ} :
    IsFOSpectrum S ↔ (∀ n ∈ S, 0 < n) ∧ S ∈ NP encUnary := by
  have hiso : IsoClosed {M : Bundled.{0} Language.empty.Structure | Nat.card M ∈ S} :=
    fun M N _ e => by simp only [Set.mem_ofPred_eq, Nat.card_congr e.toEquiv]
  rw [isFOSpectrum_iff_esoDefinable, ESO.definable_iff_queryLanguage_mem_NP Vocabulary.empty hiso]
  have hmem (a : EncodedStructure) : a ∈ Vocabulary.empty.queryLanguage
      {M : Bundled.{0} Language.empty.Structure | Nat.card M ∈ S} ↔
        Vocabulary.empty.checkShape a = true ∧ a.card ∈ S := by
    rw [Vocabulary.mem_queryLanguage, Vocabulary.checkShape_eq_true_iff]
    exact and_congr_right' (by rw [← Nat.card_fin a.card]; rfl)
  refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩
  · refine PolyTimeReducible.mem_NP ⟨fun n => ⟨n, []⟩, by fun_prop, fun n => ?_⟩ h
    simp [hmem, Vocabulary.checkShape_eq_true_iff]
  · have hcard : {a : EncodedStructure | a.card ∈ S} ∈ NP encStructure :=
      PolyTimeReducible.mem_NP ⟨EncodedStructure.card, by fun_prop, fun _ => Iff.rfl⟩ h
    exact mem_NP_of_guard Vocabulary.empty.computableInPolyTime_checkShape hcard hmem

/-- **The spectrum theorem** [Fagin, Theorem 6(2), printed p. 53][Fagin1974],
[Jones and Selman][JonesSelman1974],
[Durand, Jones, Makowsky and More, Theorem 5.5][DurandJonesMakowskyMore2009]: a set of numbers is
the spectrum of a first-order sentence if and only if its elements are positive and it is in `NE`,
for numbers written in binary. -/
theorem isFOSpectrum_iff_mem_NE {S : Set ℕ} :
    IsFOSpectrum S ↔ (∀ n ∈ S, 0 < n) ∧ S ∈ NE encNat := by
  rw [isFOSpectrum_iff_mem_NP_encUnary, NP_encUnary_eq_NE_encNat]

/-- The positivity condition of the spectrum theorem is necessary. -/
private example : ({0} : Set ℕ) ∈ NE encNat ∧ ¬ IsFOSpectrum {0} :=
  ⟨NP_encUnary_eq_NE_encNat ▸ P_subset_NP ⟨fun n => decide (n = 0), by fun_prop, by simp⟩,
    fun h => absurd ((isFOSpectrum_iff_mem_NE.mp h).1 0 rfl) (lt_irrefl 0)⟩

/-- **Spectra are closed under complement if and only if `NE` is** [Fagin, printed p. 58, display
(3)][Fagin1974], [Durand, Jones, Makowsky and More, Corollary 5.6][DurandJonesMakowskyMore2009].
The complement of a spectrum is taken in the positive integers, and the right side is `NE = coNE`
for languages of bit strings.

Whether the left side holds is Asser's problem, posed in [Asser][Asser1955] according to [Fagin,
printed p. 44][Fagin1974]. It is listed as open in [Durand, Jones, Makowsky and More, Open Question
2, p. 7][DurandJonesMakowskyMore2009]. This theorem decides neither side. -/
theorem forall_isFOSpectrum_compl_iff :
    (∀ S, IsFOSpectrum S → IsFOSpectrum {n | 0 < n ∧ n ∉ S}) ↔
      ∀ A : Set (List Bool), A ∈ NE encBits → Aᶜ ∈ NE encBits := by
  have hcode : ComputableInPolyTime tallyCode encBits encNat :=
    (show ComputableInPolyTime (· ++ [true]) encBits encBits by fun_prop).of_enc_eq bits_tallyCode
  have hdrop : ComputableInPolyTime (fun n => n.bits.reverse.tail.reverse) encUnary encBits := by
    polytime
  simp only [List.tail_reverse, List.reverse_reverse] at hdrop
  have hpos (u : List Bool) : 0 < tallyCode u :=
    Nat.pos_of_ne_zero fun h0 => by simpa [h0] using bits_tallyCode u
  -- `tallyCode` is a bijection from words to positive numbers, so it turns spectra into languages.
  have key {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n) :
      IsFOSpectrum S ↔ tallyCode ⁻¹' S ∈ NE encBits := by
    rw [isFOSpectrum_iff_mem_NP_encUnary, and_iff_right hS]
    constructor
    · exact fun h => preimage_mem_NE_of_mem_NP_encUnary (C := 1) h hcode fun u => by
        simpa using (tallyCode_lt u).le
    · intro h
      have hNP := preimage_mem_NP_encUnary_of_mem_NE (C := 1) h hdrop fun n => by
        simp only [encBits_apply, List.length_dropLast, Nat.size_eq_bits_len]; omega
      refine mem_NP_of_guard (c := fun n => decide (0 < n)) (by fun_prop) hNP fun n => ?_
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa using fun h => (hS 0 h).ne rfl
      · obtain ⟨u, hu⟩ := exists_bits_eq_append_true hn.ne'
        obtain rfl : tallyCode u = n := encNat.injective ((bits_tallyCode u).trans hu.symm)
        simp [hn, bits_tallyCode]
  constructor
  · intro h A hA
    have hA' : IsFOSpectrum {n | 0 < n ∧ n.bits.dropLast ∈ A} :=
      (key fun _ => And.left).mpr (by simpa [hpos, bits_tallyCode] using hA)
    simpa [hpos, bits_tallyCode, Set.compl_def] using (key fun _ => And.left).mp (h _ hA')
  · intro h S hS
    refine (key fun _ => And.left).mpr ?_
    simpa [hpos, Set.compl_def] using h _ ((key (isFOSpectrum_iff_mem_NE.mp hS).1).mp hS)

end Cslib.Logic.FO
