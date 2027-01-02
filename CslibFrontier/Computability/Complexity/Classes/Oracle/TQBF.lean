/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Alternation.DeterministicSpace
import CslibFrontier.Computability.Complexity.Problems.TQBF.PrefixScan
import CslibFrontier.Tactic.PolyTime

/-!
# The words of `TQBF`

`TQBF` is a problem on formulas. As an oracle language it is the set `encQBF '' TQBF` of words
encoding true closed formulas, and a decider must handle every word. A word encodes a formula
exactly when its framed tokens decode to the token list of a formula, which is encoded back to the
word (`Cslib.Complexity.TQBF.isCode_iff`). Token lists are decoded by the total decoders of
`Turing.MultiTapeTM.Decoder`, and the token lists of formulas, in prefix order, are recognized by
counting the formulas still expected: a token is expected when the count is positive, consumes one
expected formula and announces as many as it has operands
(`Cslib.Complexity.TQBF.foldl_wfStep_eq_iff`). Both tests are polynomial-time
(`Cslib.Complexity.TQBF.isCode_pt`). The native alternating decider of the word language runs
in linear time (`Cslib.Complexity.image_TQBF_mem_ATIME`), hence the language is in `PSPACE`
by deterministic-space simulation (`Cslib.Complexity.image_TQBF_mem_PSPACE`). It is `PSPACE`-hard
through `encQBF`
(`Cslib.Complexity.image_TQBF_pspaceHard`) [Sipser, Theorem 8.9][Sipser2013].

## Main definitions

* `Cslib.Complexity.TQBF.tokensDecoder`: the total decoder of token lists.
* `Cslib.Complexity.TQBF.wellFormed`: whether a token list is the token list of a formula.
* `Cslib.Complexity.TQBF.isCode`, `Cslib.Complexity.TQBF.decodeQBF`: whether a word encodes a
  formula, and the formula it encodes, `bot` for other words.

## Main results

* `Cslib.Complexity.TQBF.wellFormed_iff`, `Cslib.Complexity.TQBF.isCode_iff`: the tests are
  correct.
* `Cslib.Complexity.TQBF.isCode_pt`, `Cslib.Complexity.TQBF.decodeQBF_pt`: they are
  polynomial-time.
* `Cslib.Complexity.image_TQBF_mem_PSPACE`, `Cslib.Complexity.image_TQBF_pspaceHard`,
  `Cslib.Complexity.image_TQBF_pspaceComplete`: the words of `TQBF` are `PSPACE`-complete.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 8.9][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 4.13][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity.TQBF

open Cslib.Logic.PL _root_.Turing.MultiTapeTM

/-! ### Decoding words -/

private theorem kindIndex_kindOfIndex : ∀ n, kindIndex (kindOfIndex n) = min n 7
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | n + 7 => by simp [kindOfIndex, kindIndex]

/-- Kinds are decoded from the length of the word. -/
def kindDecoder : Decoder encKind where
  decode w := kindOfIndex w.length
  decode_enc k := by cases k <;> rfl
  computable := by
    have h : ComputableInPolyTime (fun w : List Bool => min w.length 7) encBits encUnary :=
      (by fun_prop :
        ComputableInPolyTime (fun w : List Bool => w.length - (w.length - 7)) encBits encUnary)
      |>.of_enc_eq fun w => congrArg encUnary (by omega)
    have hp : ComputableInPolyTime (fun w : List Bool => kindOfIndex w.length)
        encBits encKind := h.of_enc_eq fun w => by
      change encUnary (kindIndex (kindOfIndex w.length)) = _
      rw [kindIndex_kindOfIndex]
    exact hp.exists_degree

/-- Token lists are decoded element by element. -/
def tokensDecoder : Decoder (encList encToken) := .list (.pair kindDecoder .nat)

private theorem wellFormed_pt : ComputableInPolyTime wellFormed
    (encList encToken) encBool := by
  have hok : ComputableInPolyTime tokenOk encToken encBool := by
    refine ComputableInPolyTime.finite_cases (tag := fun t : QBF.Kind × ℕ => t.1)
      (tagEncoding := encKind) (branch := fun k t => match k with
        | .var | .ex | .all => true
        | _ => decide (t.2 = 0)) (ComputableInPolyTime.fst encKind encNat) ?_
    intro k
    cases k <;> first | exact ComputableInPolyTime.const _ | fun_prop
  have harity : ComputableInPolyTime arity encKind encUnary := .of_finite arity
  have hpos : ComputableInPolyTime (fun n : ℕ => decide (n ≠ 0)) encUnary encBool :=
    (ComputableInPolyTime.unary_lt' (.const 0) .id').of_enc_eq
      fun _ => by simp [Nat.pos_iff_ne_zero]
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × (QBF.Kind × ℕ) => wfStep p.1 p.2)
      (encProd (encProd encBool encUnary) encToken) (encProd encBool encUnary) := by
    unfold wfStep
    fun_prop
  have hfold := ComputableInPolyTime.foldl_of_bounded_growth
    (encB := encProd encBool encUnary)
    (encIn := encList encToken) (encL := encList encToken)
    (list := fun ts : List (QBF.Kind × ℕ) => ts) (init := fun _ => (true, 1))
    ComputableInPolyTime.id' (ComputableInPolyTime.const _) hstep (growth := 2)
    (fun state t => by
      simp only [wfStep, length_encProd, encBool_apply, List.length_singleton, encUnary_apply,
        List.length_replicate]
      have : arity t.1 ≤ 2 := by cases t.1 <;> simp [arity]
      omega)
  exact (ComputableInPolyTime.decide_eq' hfold (ComputableInPolyTime.const _)).of_enc_eq
    fun _ => rfl


/-- Whether a word encodes a formula: it decodes to a well-formed token list that is encoded back
to the word. -/
def isCode (w : List Bool) : Bool :=
  wellFormed (tokensDecoder.decode w) && decide (encList encToken (tokensDecoder.decode w) = w)

/-- A word passes `isCode` exactly when it encodes a formula. -/
theorem isCode_iff (w : List Bool) : isCode w = true ↔ ∃ φ, encQBF φ = w := by
  rw [isCode, Bool.and_eq_true, wellFormed_iff, decide_eq_true_iff]
  exact ⟨fun ⟨⟨φ, hφ⟩, he⟩ => ⟨φ, by rw [encQBF_apply, hφ, he]⟩,
    fun ⟨φ, h⟩ => h ▸ ⟨⟨φ, by rw [encQBF_apply, tokensDecoder.decode_enc]⟩,
      by rw [encQBF_apply, tokensDecoder.decode_enc]⟩⟩

/-- Whether a word encodes a formula is decidable in polynomial time. -/
theorem isCode_pt : Turing.MultiTapeTM.ComputableInPolyTime isCode encBits encBool := by
  obtain ⟨d, e, hD⟩ := tokensDecoder.computable
  have hD := hD.computableInPolyTime
  have _ : ComputableInPolyTime (fun w => encList encToken (tokensDecoder.decode w))
      encBits encBits := hD.of_enc_eq fun _ => rfl
  have _ := wellFormed_pt
  polytime [isCode]

/-- The formula a word encodes, or `bot` if it encodes none. -/
noncomputable def decodeQBF : List Bool → QBF ℕ :=
  Function.extend encQBF id (fun _ => .bot)

private theorem encQBF_decodeQBF (w : List Bool) :
    encQBF (decodeQBF w) = if isCode w then w else encQBF .bot := by
  by_cases h : ∃ φ, encQBF φ = w
  · obtain ⟨φ, rfl⟩ := h
    simp [decodeQBF, encQBF.injective.extend_apply, (isCode_iff _).mpr ⟨φ, rfl⟩]
  · simp [decodeQBF, Function.extend_apply' _ _ _ h, mt (isCode_iff w).mp h]

/-- `decodeQBF` is polynomial-time. -/
theorem decodeQBF_pt : Turing.MultiTapeTM.ComputableInPolyTime decodeQBF encBits encQBF :=
  (ComputableInPolyTime.ite' isCode_pt ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encQBF .bot))).of_enc_eq fun w => encQBF_decodeQBF w

theorem decodeQBF_encQBF (φ : QBF ℕ) : decodeQBF (encQBF φ) = φ := by
  simp only [decodeQBF, encQBF.injective.extend_apply, id]

end Cslib.Complexity.TQBF

namespace Cslib.Complexity

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM TQBF

/-- A word is in `encQBF '' TQBF` when it encodes a formula that the evaluator accepts. -/
theorem mem_image_TQBF_iff (w : List Bool) :
    w ∈ encQBF '' TQBF ↔ (isCode w && evaluate (decodeQBF w)) = true := by
  rw [Bool.and_eq_true, isCode_iff, evaluate_eq_true_iff]
  exact ⟨fun ⟨φ, hφ, hw⟩ => ⟨⟨φ, hw⟩, by rwa [← hw, decodeQBF_encQBF]⟩,
    fun ⟨⟨φ, hw⟩, hφ⟩ => ⟨φ, by rwa [← hw, decodeQBF_encQBF] at hφ, hw⟩⟩

/-- **The words encoding true closed formulas are decided within polynomial space**, by simulating
the native alternating linear-time decider in deterministic linear space. -/
theorem image_TQBF_mem_PSPACE : encQBF '' TQBF ∈ PSPACE encBits :=
  DSPACE_subset_PSPACE PolynomiallyBounded.id
    (ATIME_subset_DSPACE_of_le (t := id) (fun _ => le_rfl) image_TQBF_mem_ATIME)

/-- **The words encoding true closed formulas are `PSPACE`-hard**, through the encoding
`encQBF`. -/
theorem image_TQBF_pspaceHard : PSPACEHard encBits (encQBF '' TQBF) :=
  TQBF_pspaceHard.trans ⟨fun φ => encQBF φ, by fun_prop,
    fun φ => encQBF.injective.mem_set_image.symm⟩

/-- **The words encoding true closed formulas are `PSPACE`-complete.** -/
theorem image_TQBF_pspaceComplete : PSPACEComplete encBits (encQBF '' TQBF) :=
  ⟨image_TQBF_mem_PSPACE, image_TQBF_pspaceHard⟩

end Cslib.Complexity
