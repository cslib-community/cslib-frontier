/-
Copyright (c) 2027 James W. E. Kavanagh, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James W. E. Kavanagh, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import CslibFrontier.Computability.Communication.MultiPartition.Collision
import CslibFrontier.Computability.Circuit.NNF.Rectangle

/-!
# Separated words accepted by DNNFs

If a DNNF (`NNF.IsDecomposable`) with `s` nodes on at least two variables accepts every member of
a separated family `X` of words (`MultiPartition.IsSeparated`: pairwise correlation at most
`1 / 64`) and accepts `A` in total, then `|X| ^ 2 ≤ 882 s |A|` (`NNF.sq_card_le_of_isDecomposable`)
[Kavanagh, Lemmas 2 and 3][Kavanagh2026Readers].

The accepted words of a DNNF with `s` nodes are covered by `s` balanced rectangles, each for its own
partition (`NNF.exists_isCover`) [BovaCapelliMengelSlivovsky2016], and the collision lemma
(`MultiPartition.sq_card_le_of_isBalancedRectangle`) applies to any such family of rectangles.
The source obtains the assignment to classes by its own descent, which needs at least eight
variables and at most `2 ^ ⌊D / 4⌋` accepted words; the cover needs neither, since every `∨` gate
of a DNNF is binary and its support is the union of its children's supports.

## Main results

* `Cslib.Circuits.NNF.sq_card_le_of_isDecomposable`: the collision bound for DNNFs.

## References

* [J. W. E. Kavanagh, *Sharp Size Bounds for Exact MCSP in DNNF and Read-Once Nondeterministic
  Branching Programs*][Kavanagh2026Readers]
* [S. Bova, F. Capelli, S. Mengel, F. Slivovsky, *Knowledge compilation meets communication
  complexity*][BovaCapelliMengelSlivovsky2016]
-/

public section

namespace Cslib.Circuits.NNF

open Fintype Cslib.Communication.MultiPartition

variable {ι N X : Type*} [DecidableEq ι] [Fintype ι] [Fintype N] [Fintype X]

/-- **Separated words accepted by DNNFs** [Kavanagh, Lemmas 2 and 3][Kavanagh2026Readers].
If a DNNF on at least two variables accepts every member of a separated family `v`, then
`|X| ^ 2 ≤ 882 s |A|`, where `s` is its number of nodes and `A` its set of accepted words. -/
theorem sq_card_le_of_isDecomposable {C : NNF ι N} (hC : C.IsDecomposable)
    (hn : 2 ≤ card ι) {v : X → ι → Bool} (hsep : IsSeparated v) (hv : ∀ x, C.toFun (v x) = true) :
    card X ^ 2 ≤ 882 * C.size * (Finset.univ.filter fun y => C.toFun y = true).card := by
  have : Nonempty ι := card_pos_iff.1 (by omega)
  obtain ⟨R, hR, hU⟩ := exists_isCover hC hn
  have hsub (j : Fin C.size) : R j ⊆ ↑(Finset.univ.filter fun y => C.toFun y = true) :=
    fun y hy => by
      have h : y ∈ ⋃ j, R j := Set.mem_iUnion_of_mem j hy
      rw [hU] at h
      simpa using h
  refine sq_card_le_of_isBalancedRectangle hsep hR hsub fun x => ?_
  have hx : v x ∈ ⋃ j, R j := by rw [hU]; exact hv x
  exact Set.mem_iUnion.1 hx

end Cslib.Circuits.NNF
