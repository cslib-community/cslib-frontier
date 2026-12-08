/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Q and paddable degrees

If Q holds, a one-one reduction from a paddable language can be made length increasing
([FennerFortnowNaikRogers2003], 1995 version, Theorem 11: every one-one paddable degree is a one-one
length-increasing degree). For a one-one reduction `f` of `A` to `B` and the padding `pad` of `A`,
the instances `f (pad x (delimit (encA x) ++ u))` for the `2 ^ (n + 2)` words `u` of length `n + 2`,
where `n` is the length of the encoding of `x`, are pairwise distinct, and fewer than `2 ^ (n + 1)`
words have length at most `n`. So one of them is longer than `x`, and Q finds such a `u` in
polynomial time (`Cslib.Complexity.PropositionQ.polyTimeLengthIncreasingOneOneReducible`). The
padding carries the encoding of `x`, which makes the new reduction one-one.

The library's paddability (`Cslib.Complexity.Paddable`) recovers the padding word, while the source
asks that the padding function be invertible in both arguments; carrying `encA x` in the padding
word makes up for the difference. The source's languages are languages of words; here instances are
typed and read back from words by a polynomial-time `Decoder`, as in the library's paddability
results. Q is assumed relative to an oracle in `P`, which includes the unrelativized statement.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.PropositionQ.polyTimeLengthIncreasingOneOneReducible`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- Among the images of the `2 ^ (n + 2)` words of length `n + 2` under an injective map, some has
an encoding longer than `n`. -/
private theorem exists_length_lt_of_injective {φ : List Bool → β}
    (hφ : Function.Injective φ) (n : ℕ) :
    ∃ u, u.length = n + 2 ∧ n < (encB (φ u)).length := by
  classical
  by_contra h
  push Not at h
  obtain ⟨u, hu, u', hu', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := BitString.wordsOfLength (n + 2)) (t := BitString.shortWords n)
    (f := fun u => encB (φ u))
    (by
      rw [BitString.card_wordsOfLength]
      exact (BitString.card_shortWords_lt n).trans (Nat.pow_lt_pow_right (by norm_num)
        (by omega)))
    (fun u hu => BitString.mem_shortWords.2 (h u (BitString.mem_wordsOfLength.1 hu)))
  exact hne (hφ (encB.injective heq))

/-- **Under Q, one-one reductions from paddable languages can be made length increasing**
([FennerFortnowNaikRogers2003], 1995 version, Theorem 11), for Q relative to an oracle in `P`, in
particular without an oracle. -/
theorem PropositionQ.polyTimeLengthIncreasingOneOneReducible {O : Set (List Bool)}
    (hQ : PropositionQ O) (hO : O ∈ P encBits) (D : Decoder encA) (hA : Paddable encA A)
    (h : PolyTimeOneOneReducible encA encB A B) :
    PolyTimeLengthIncreasingOneOneReducible encA encB A B := by
  obtain ⟨pad, unpad, hpad, hunpad, hunpad_pad, hpadA⟩ := hA
  obtain ⟨f, ⟨hf, hfinj⟩, hfAB⟩ := h
  -- The image of `x` padded with `delimit (encA x) ++ u`.
  let img : α → List Bool → β := fun x u => f (pad x (delimit (encA x) ++ u))
  have henc : ComputableInPolyTime (fun x : α => encA x) encA encBits :=
    (ComputableInPolyTime.id' (encIn := encA)).encoding_comp
  have himg : ComputableInPolyTime (fun xu : α × List Bool => img xu.1 xu.2)
      (encProd encA encBits) encB :=
    hf.comp' (hpad.comp' (g := fun xu : α × List Bool => (xu.1, delimit (encA xu.1) ++ xu.2))
      (by fun_prop))
  have himg_inj : ∀ x, Function.Injective (img x) := fun x u u' h => by
    have := congrArg unpad (hfinj h)
    simpa [hunpad_pad] using this
  -- A padding word `u` of length `n + 2` with a long image, at the word `w` read as an instance.
  let R : List Bool → List Bool → Prop := fun w u =>
    u.length = w.length + 2 ∧ w.length < (encB (img (D.decode w) u)).length
  have hR : R ∈ TFNPWithOracle O encBits := by
    refine ⟨⟨⟨Polynomial.X + 2, fun w u h => by simp [h.1]⟩,
      fun wu => decide (wu.2.length = wu.1.length + 2) &&
        decide (wu.1.length < (encB (img (D.decode wu.1) wu.2)).length), ?_,
      fun w u => by simp [R]⟩, fun w => ?_⟩
    · refine ComputableInPolyTime.computableInPolyTimeWithOracle ?_ O
      have hdec := D.computableInPolyTime
      have : ComputableInPolyTime (fun wu : List Bool × List Bool =>
          encB (img (D.decode wu.1) wu.2)) (encProd encBits encBits) encBits :=
        (himg.comp' (g := fun wu : List Bool × List Bool => (D.decode wu.1, wu.2))
          (by fun_prop)).encoding_comp
      fun_prop
    · obtain ⟨u, hu, hlen⟩ := exists_length_lt_of_injective (himg_inj (D.decode w)) w.length
      exact ⟨u, hu, hlen⟩
  obtain ⟨g, hg, hgR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hR.1 hR.2).1
    (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hR)
  have hg' := hg.computableInPolyTime hO
  refine ⟨fun x => img x (g (encA x)), ⟨himg.comp' (g := fun x => (x, g (encA x)))
    (by fun_prop), fun x x' hxx' => ?_, fun x => ?_⟩, fun x => ?_⟩
  · have := congrArg unpad (hfinj hxx')
    simp only [hunpad_pad] at this
    exact encA.injective (Encoding.delimit_append_inj this).1
  · simpa [D.decode_enc] using (hgR (encA x)).2
  · simp only [img]
    rw [← hfAB, hpadA]

end Cslib.Complexity
