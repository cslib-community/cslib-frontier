/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/TuringDegree.lean`)

public import CslibFrontier.Foundations.Computability.KleenePostJump
public import CslibFrontier.Foundations.Computability.RecursiveInSmn

/-!
# The Turing jump

The jump `g'` of an oracle `g : ℕ →. ℕ` is the diagonal halting set relative to `g`: the set of
indices `e` such that the oracle code numbered `e` halts on input `e` relative to `g`. Oracle codes
are `Nat.RecursiveIn.Code`, numbered by `Denumerable.ofNat Code`, and evaluated by `Code.eval g`.

The unrelativized diagonal halting set `∅'` of this library is
`Nat.RecursiveIn.KleenePost.halting`, defined with Mathlib's ordinary codes `Nat.Partrec.Code`.
Since the oracle codes use a different numbering, `jump g` for a computable `g` is not literally
`halting`. The first property of the jump proved here is that `∅'` reduces to every jump,
`halting ≤ᵀ g'`: an ordinary code embeds into the oracle codes (`Code.ofPartrec`), uniformly
and primitive recursively by the s-m-n theorem (`Code.curry`).

## Main definitions

* `Nat.RecursiveIn.jump`: the Turing jump of an oracle.

## Main results

* `Nat.RecursiveIn.halting_le_jump`: `∅' ≤ᵀ g'` for every oracle `g`.

## Implementation notes

The open Mathlib PR [mathlib4#38973](https://github.com/leanprover-community/mathlib4/pull/38973)
proposes a jump for total oracles and its own oracle codes. This definition is for the partial
oracles and codes of `CslibFrontier.Foundations.Computability.RecursiveInCode`; upstreaming must
be reconciled with that PR.
-/

public section

open Encodable Denumerable
open scoped Computability

namespace Nat.RecursiveIn

open Code KleenePost

/-- The Turing jump `g'` of an oracle `g`: the indices `e` such that the oracle code numbered `e`
halts on input `e` relative to `g`. -/
@[expose]
def jump (g : ℕ →. ℕ) : Set ℕ := {e | (eval g (ofNat Code e) e).Dom}

/-- `∅'` reduces to the jump of every oracle: `halting ≤ᵀ g'`, as characteristic functions. An
ordinary code `c` is sent to the oracle code that ignores both its input and the oracle and runs
`c` on `c`; this map is primitive recursive. -/
theorem halting_le_jump (g : ℕ →. ℕ) :
    (fun n => halting.indicator 1 n : ℕ → ℕ) ≤ᵀ (fun n => (jump g).indicator 1 n : ℕ → ℕ) := by
  have hpart : Nat.Partrec fun p : ℕ =>
      Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code p.unpair.1) p.unpair.1 :=
    Partrec.nat_iff.1 <| Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.fst.comp Computable.unpair)
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.1 hpart
  let K : ℕ → ℕ := fun c => encode (curry (ofPartrec d) c)
  have hK : Nat.Primrec K := Primrec.nat_iff.1 <|
    _root_.Primrec.encode.comp (primrec₂_curry.comp (_root_.Primrec.const _) _root_.Primrec.id)
  have hmem : ∀ c, K c ∈ jump g ↔ c ∈ halting := fun c => by
    simp only [jump, halting, Set.mem_ofPred_eq, K, ofNat_encode, eval_curry, eval_ofPartrec, hd,
      unpair_pair]
  refine RecursiveIn.iff_nat.2 <| ((Nat.RecursiveIn.oracle _ rfl).comp hK.recursiveIn).of_eq
    fun c => ?_
  change (Part.some (K c)).bind (fun n => Part.some ((jump g).indicator 1 n)) =
    Part.some (halting.indicator 1 c)
  rw [Part.bind_some]
  by_cases hc : c ∈ halting
  · rw [Set.indicator_of_mem ((hmem c).2 hc), Set.indicator_of_mem hc, Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt (hmem c).1 hc), Set.indicator_of_notMem hc]

end Nat.RecursiveIn
