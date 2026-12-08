/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.Closure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Images of PSPACE languages

A bounded search for a source word transfers polynomial space along a polynomial-time function.
The function need not be injective and no efficient inverse is assumed. The source-length bound
is required only on accepted source words. This generalizes the application-specific argument in
`lean-canny` at revision `12ea037`, using the existing plain machine interfaces.
## Main results

* `Cslib.Complexity.bounded_image_mem_PSPACE`: polynomially balanced images preserve PSPACE,
  without injectivity or an efficient inverse.
* `Cslib.Complexity.mem_PSPACE_image`: the encodings of the members of a problem in PSPACE form a
  language in PSPACE, when the encoding has a decoder.

-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- The image of a PSPACE language under a polynomial-time function is in PSPACE when accepted
source words have a polynomial-time unary length bound computed from their images. -/
theorem bounded_image_mem_PSPACE {L : Set (List Bool)} {f : List Bool → List Bool}
    (hL : L ∈ PSPACE encBits) (hf : ComputableInPolyTime f encBits encBits)
    {bound : List Bool → ℕ} (hb : ComputableInPolyTime bound encBits encUnary)
    (hbalance : ∀ w ∈ L, w.length ≤ bound (f w)) : f '' L ∈ PSPACE encBits := by
  have hc : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.2)
      (encProd encBits encBits) encBits := .comp .undelimit (.snd _ _)
  have hsource : {p : List Bool × List Bool | undelimit p.2 ∈ L} ∈
      PSPACE (encProd encBits encBits) :=
    PolyTimeReducible.mem_PSPACE ⟨_, hc, fun _ => Iff.rfl⟩ hL
  have heq : {p : List Bool × List Bool | f (undelimit p.2) = p.1} ∈
      P (encProd encBits encBits) :=
    ⟨_, .decide_eq' (hf.comp hc) (.fst _ _), fun _ => by simp⟩
  convert setOf_exists_mem_PSPACE (inter_mem_PSPACE hsource (P_subset_PSPACE heq))
    (by fun_prop : ComputableInPolyTime (fun y => 2 * bound y + 1) encBits encUnary) using 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨?_, fun ⟨w, _, hw, he⟩ => ⟨undelimit w, hw, he⟩⟩
  rintro ⟨w, hw, rfl⟩
  refine ⟨delimit w ++ List.replicate (2 * bound (f w) - 2 * w.length) false, ?_,
    by simpa only [undelimit_delimit_append] using hw, by simp only [undelimit_delimit_append]⟩
  have := hbalance w hw
  simp only [List.length_append, length_delimit, List.length_replicate]
  omega

/-- **Images of problems in `PSPACE`.** The encodings of the members of a problem in `PSPACE` form
a problem in `PSPACE` on words, when the encoding has a decoder: a word is checked to be the
encoding of what it decodes to, and the decoded instance is decided. -/
theorem mem_PSPACE_image {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) {A : Set α}
    (hA : A ∈ PSPACE enc) : enc '' A ∈ PSPACE encBits := by
  have hvalid : {w | enc (D.decode w) = w} ∈ P encBits :=
    ⟨fun w => decide (enc (D.decode w) = w), D.computableInPolyTime.encoding_comp.decide_eq' .id',
      by simp⟩
  have hpre : {w | D.decode w ∈ A} ∈ PSPACE encBits :=
    PolyTimeReducible.mem_PSPACE ⟨D.decode, D.computableInPolyTime, fun _ => Iff.rfl⟩ hA
  convert inter_mem_PSPACE (P_subset_PSPACE hvalid) hpre using 1
  ext w
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp [D.decode_enc, ha]
  · rintro ⟨hw, ha⟩
    exact ⟨D.decode w, ha, hw⟩

end Cslib.Complexity
