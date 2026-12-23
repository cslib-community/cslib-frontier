/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.DeriveFintype
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# The two kinds of table

In the tables of the positive inputs, one entry is true and the others are independent and uniform
decoys. In the tables of the
negative inputs, each entry is uniform in a set of one or two allowed values.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

/-- A random table that has the true entry `y.2` at the position `y.1`. -/
def tableWith {J Λ : Type} [Finite J] [DecidableEq J] [Finite Λ] [Nonempty Λ] (y : J × Λ) : Law (J
    → Λ) :=
  law fun decoys : J → Λ => Function.update decoys y.1 y.2

/-- The values allowed for an entry: `{⊥}`, `{w}` or `{⊥, w}`. The value `⊥` is written `none`. -/
inductive Allowed (W : Type)
  | empty
  | only (w : W)
  | either (w : W)
  deriving Fintype

/-- A uniformly random allowed value. -/
def Allowed.sample {W : Type} : Allowed W → Law (Option W)
  | .empty => .pure none
  | .only w => .pure (some w)
  | .either w => law fun b : Bool => if b then some w else none

/-- The paper's `μ_W`. For a uniform `w`, it gives `{⊥}` and `{w}` with probability `1/4` each, and
`{⊥, w}` with probability
`1/2`. -/
def allowedLaw (W : Type) [Finite W] [Nonempty W] : Law (Allowed W) :=
  (unif W).bind fun w => law ![.empty, .only w, .either w, .either w]

/-- A random table whose entries are independent allowed values. -/
def tableIn {L W : Type} [Finite L] (y : L → Allowed W) : Law (L → Option W) := .pi fun l =>
    (y l).sample

end MonotoneMatching

end Cslib.CryptoNotes
