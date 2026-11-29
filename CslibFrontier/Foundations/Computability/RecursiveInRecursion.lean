/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/RecursiveIn.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.RecursiveInCode
import CslibFrontier.Foundations.Computability.RecursiveInJoin
import CslibFrontier.Foundations.Computability.RecursiveInSmn
import CslibFrontier.Foundations.Computability.RecursiveInUniversalPartial

/-!
# The relativized recursion theorem, uniform in the oracle

Kleene's recursion theorem for oracle codes `Nat.RecursiveIn.Code`: for every computable map
`f` on codes there is a code `c` such that `f c` and `c` compute the same function relative to
**every** oracle `g`, partial oracles included (`Code.fixed_point`). The map `f` is computable
without an oracle, and the fixed point is chosen before the oracle, so one fixed point serves all
oracles. The parameterized form (`Code.fixed_point₂`) gives, for every oracle code `cf`, a code
`c` that computes relative to every `g` what `cf` computes on its own index paired with the input.

The proofs follow Mathlib's `Nat.Partrec.Code.fixed_point` and `Nat.Partrec.Code.fixed_point₂`.
Where Mathlib uses that `Nat.Partrec.Code.eval` is partial recursive, these proofs use one oracle
code that evaluates every oracle code relative to every partial oracle
(`Code.exists_universal_partial`), and Mathlib's `curry` is replaced by the oracle-uniform
`Code.curry`.

## Main results

* `Nat.RecursiveIn.Code.fixed_point`: the relativized recursion theorem, uniform in the oracle.
* `Nat.RecursiveIn.Code.fixed_point₂`: its parameterized form.

## References

* [S. C. Kleene, *Introduction to Metamathematics*][Kleene1952], §66 (the recursion theorem;
  locator recalled from memory, not checked against the book).
-/

public section

open Encodable Denumerable

namespace Nat.RecursiveIn.Code

/-- **The relativized recursion theorem, uniform in the oracle.** For every computable map `f`
on oracle codes there is a code `c` such that `f c` and `c` compute the same function relative to
every oracle `g`, including partial ones. The fixed point does not depend on the oracle. This is
the oracle analogue of Mathlib's `Nat.Partrec.Code.fixed_point` and the relativized form of
Kleene's recursion theorem [Kleene1952]. -/
theorem fixed_point {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, ∀ g : ℕ →. ℕ, eval g (f c) = eval g c := by
  obtain ⟨u, hu⟩ := exists_universal_partial
  -- On `⟨x, y⟩`, run the code that code `x` outputs on input `x`, at `y`.
  let cg : Code := comp u (pair (comp u (pair left left)) right)
  have eg : ∀ g x y, eval g cg (Nat.pair x y) =
      (eval g (ofNat Code x) x).bind fun b => eval g (ofNat Code b) y := by
    intro g x y
    simp [cg, eval, Seq.seq, hu, bind_pfun, PFun.coe_val, Part.bind_some_eq_map, Part.bind_map,
      Part.bind_some]
  let F : ℕ → Code := fun x => f (curry cg x)
  have hF : Computable fun x => encode (F x) :=
    Computable.encode.comp
      (hf.comp (primrec₂_curry.comp (_root_.Primrec.const cg) _root_.Primrec.id).to_comp)
  obtain ⟨cF, eF⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨curry cg (encode (ofPartrec cF)), fun g => funext fun n => ?_⟩
  rw [eval_curry, eg, ofNat_encode, eval_ofPartrec, eF]
  simp [F]

/-- **The parameterized relativized recursion theorem.** For every oracle code `cf` there is a
code `c` that computes, relative to every oracle `g`, what `cf` computes on its own index paired
with the input: `Φ^g_c(n) ≃ Φ^g_{cf}(⟨c, n⟩)`. The fixed point does not depend on the oracle. This
is the oracle analogue of Mathlib's `Nat.Partrec.Code.fixed_point₂`, with the uniform family of
partial functions given by the code `cf`. -/
theorem fixed_point₂ (cf : Code) :
    ∃ c : Code, ∀ (g : ℕ →. ℕ) (n : ℕ), eval g c n = eval g cf (Nat.pair (encode c) n) :=
  (fixed_point (f := fun c => curry cf (encode c))
    (primrec₂_curry.comp (_root_.Primrec.const cf) _root_.Primrec.encode).to_comp).imp
    fun c hc g n => by rw [← hc g, eval_curry]

end Nat.RecursiveIn.Code
