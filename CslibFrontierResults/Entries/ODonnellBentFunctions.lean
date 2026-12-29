/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Bent

/-!
# Collected results: bent Boolean functions and Rothaus's degree bound (O'Donnell §6.3, §6.6)
-/

register_result "odonnell-bent-functions" where
  title := "Bent Boolean functions: closure properties, Maiorana–McFarland family, and duality"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definition 6.26, Propositions 6.27–6.29, Exercises 6.17–6.18",
      locator := "arXiv:2105.10386v1, §6.3, printed pp. 151–152, and §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.IsBent.even_card,
    Cslib.BitString.IsBent.isFourierRegular,
    Cslib.BitString.isBent_dotProduct_fstBits_sndBits,
    Cslib.BitString.IsBent.sum_xor,
    Cslib.BitString.IsBent.xor_affine,
    Cslib.BitString.IsBent.comp_units_mulVec,
    Cslib.BitString.IsBent.comp_units_mulVec_add,
    Cslib.BitString.isBent_maioranaMcFarland,
    Cslib.BitString.isBent_maioranaMcFarland_id,
    Cslib.BitString.isBent_dotProduct_perm_xor,
    Cslib.BitString.IsBent.signVal_bentDual,
    Cslib.BitString.IsBent.isBent_bentDual,
    Cslib.BitString.IsBent.bentDual_bentDual
  ]
  scope := "Bent Boolean functions f : (ι → Bool) → Bool over any finite coordinate type ι \
    (Definition 6.26: |F̂(S)| = 2^(-|ι|/2) for all S, which forces |ι| to be even). Covers \
    direct-sum closure on ι ⊕ κ (Proposition 6.27), invariance under negation, character twists, \
    and invertible linear/affine transformations M ∈ GL(ι, 𝔽₂) (Proposition 6.28), the \
    Maiorana–McFarland and permutation-twisted generalized Maiorana–McFarland families on both \
    ι ⊕ ι and BitString (n + n) (Proposition 6.29 and Exercise 6.18), and bent duality \
    bentDual f representing 2^(|ι|/2) F̂ together with involutivity (Exercise 6.17)."

register_result "odonnell-rothaus-bent-degree-bound" where
  title := "Rothaus's bound: bent functions on n > 2 bits have 𝔽₂-degree at most n / 2"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.13",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.IsBent.totalDegree_bitVal_le_half
  ]
  scope := "For every bent Boolean function f : (ι → Bool) → Bool on a finite coordinate type ι \
    with 2 < |ι|, totalDegree (fun x => bitVal R (f x)) ≤ |ι| / 2 over every commutative ring R \
    of characteristic two (including ZMod 2)."
