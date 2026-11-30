/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.Protocol

/-!
# Leaves of number-on-forehead protocols

This module specializes `Cslib.Communication.ViewProtocol`'s leaf infrastructure to
number-on-forehead protocols (`NOF.Protocol`, under observation map `NOF.view`). Leaf counts and
`leafCount_le_two_pow_depth` are inherited directly from `ViewProtocol`; here we fix `view :=
NOF.view` for left-to-right leaf indexing (`NOF.Protocol.leaf`), leaf constancy
(`NOF.Protocol.run_eq_of_leaf_eq`), and the **star lemma** (`NOF.Protocol.leaf_eq_of_view_eq`).

## Main definitions

* `Cslib.Communication.NOF.Protocol.leaf`: the leaf reached by an input.

## Main results

* `Cslib.Communication.NOF.Protocol.run_eq_of_leaf_eq`: inputs at the same leaf get the same output.
* `Cslib.Communication.NOF.Protocol.leaf_eq_of_view_eq`: the star lemma.

## References

* [A. K. Chandra, M. L. Furst and R. J. Lipton, *Multi-party protocols*][ChandraFurstLipton1983]
* [A. Rao and A. Yehudayoff, *Communication Complexity and Applications*][RaoYehudayoff2020]
-/

public section

namespace Cslib.Communication.NOF.Protocol

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- The leaf a protocol reaches on the input `x`, numbering the leaves from left to right. -/
@[expose] def leaf (p : Protocol X Z) (x : ∀ i, X i) : Fin p.leafCount :=
  ViewProtocol.leaf view p x

@[simp] theorem leaf_output (z : Z) (x : ∀ i, X i) :
    Protocol.leaf (ViewProtocol.output z) x = ⟨0, Nat.one_pos⟩ :=
  rfl

@[simp] theorem leaf_speak (i : ι) (send : View X i → Bool) (p₀ p₁ : Protocol X Z)
    (x : ∀ i, X i) :
    Protocol.leaf (ViewProtocol.speak i send p₀ p₁) x =
      cond (send (view i x)) (Fin.natAdd p₀.leafCount (p₁.leaf x))
        (Fin.castAdd p₁.leafCount (p₀.leaf x)) :=
  rfl

/-- Two inputs reach the same leaf below a node when the speaker writes the same bit on both and
they reach the same leaf of the branch taken. -/
theorem leaf_speak_eq_iff {i : ι} {send : View X i → Bool} {p₀ p₁ : Protocol X Z}
    {x y : ∀ j, X j} :
    Protocol.leaf (ViewProtocol.speak i send p₀ p₁) x =
      Protocol.leaf (ViewProtocol.speak i send p₀ p₁) y ↔
      (send (view i x) = true ∧ send (view i y) = true ∧ p₁.leaf x = p₁.leaf y) ∨
        (send (view i x) = false ∧ send (view i y) = false ∧ p₀.leaf x = p₀.leaf y) :=
  ViewProtocol.leaf_speak_eq_iff view

/-- **The output is a function of the leaf.** -/
theorem run_eq_of_leaf_eq (p : Protocol X Z) {x y : ∀ i, X i} (h : p.leaf x = p.leaf y) :
    p.run x = p.run y :=
  ViewProtocol.run_eq_of_leaf_eq view p h

/-- **The star lemma.** If, for every player `i`, an input `y i` that player `i` cannot tell apart
from `q` (`view i (y i) = view i q`) reaches the same leaf as every other `y j`, then `q` reaches
that leaf too. -/
theorem leaf_eq_of_view_eq (p : Protocol X Z) {q : ∀ i, X i} {y : ι → ∀ i, X i}
    (hview : ∀ i, view i (y i) = view i q) (hleaf : ∀ i j, p.leaf (y i) = p.leaf (y j)) (i : ι) :
    p.leaf q = p.leaf (y i) :=
  ViewProtocol.leaf_eq_of_view_eq view p hview hleaf i

end Cslib.Communication.NOF.Protocol
