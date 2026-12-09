/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic

/-!
# Checked instances for asymptotic Pedersen VSS binding

Unconditional non-vacuity (with positive `1 / 11` discrete-logarithm extraction probability on an
encoded equivocation) and boundary tests for
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic` over the order-11
Schnorr subgroup `Cslib.Crypto.schnorrGroups` (`p = 23`, `q = 11`, `g = 2`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

private def d23 : schnorrGroups.Desc := ⟨(23, 11, 2), {
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide
}⟩

/-! ### Non-vacuity and positive extraction witness on `d23` (`β = 3`) -/

example :
    ∃ (params : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 5))
      (e : Equivocation (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) (Fin 5)
        params.threshold),
      let ew := encodeEquivocation schnorrGroups d23 params e
      e.Valid params (schnorrGroups.generator d23)
        ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) ∧
      ew.Valid schnorrGroups d23 params.threshold
        ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) ∧
      (1 / 11 : NNReal) ≤ Game.succProbability
        (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
          (vssToDLWord schnorrGroups (fun _ _ => pure ew)) 0) := by
  let params11 : Shamir.Params (ZMod 11) (Fin 5) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  let params : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 5) := params11
  let e : Equivocation (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) (Fin 5)
      params.threshold := equivocation params (3 : ZMod (schnorrGroups.order d23))
  have hβ : (3 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    change (3 : ZMod 11) ≠ 0
    decide
  have hvalid : e.Valid params (schnorrGroups.generator d23)
      ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) :=
    equivocation_valid params (schnorrGroups.generator d23) hβ
  have hew : (encodeEquivocation schnorrGroups d23 params e).Valid schnorrGroups d23
      params.threshold ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) :=
    encodeEquivocation_valid schnorrGroups d23 params hvalid
  refine ⟨params, e, hvalid, hew, ?_⟩
  refine le_trans ?_ (succProbability_bindingGame_le_discreteLogGame schnorrGroups
    (fun _ => PMF.pure d23) (fun _ => params.threshold)
    (fun _ _ => pure (encodeEquivocation schnorrGroups d23 params e)) 0)
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [bindingGame, ProbComp.eval_pure]
  simp only [Bind.bind, Pure.pure, PMF.pure_bind, PMF.bind_apply]
  refine le_trans ?_ (le_tsum (f := _) (3 : ZMod (schnorrGroups.order d23)))
  classical
  simp only [hew, decide_true, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply,
    ZMod.card]
  have hord : schnorrGroups.order d23 = 11 := rfl
  simp [hord]

/-! ### Negative boundary test: duplicate node mod `q` fails `WordEquivocation.Valid` -/

example :
    ∃ (e : WordEquivocation),
      e.first.length = 2 ∧ e.second.length = 2 ∧
      ¬ e.Valid schnorrGroups d23 1 (schnorrGroups.generator d23) := by
  let sDup : WordShare := { node := 1, value := 0, blinding := 0 }
  let sCong : WordShare := { node := 12, value := 0, blinding := 0 }
  let e : WordEquivocation := {
    commitments := List.ofFn fun (_ : Fin 2) => schnorrGroups.encode d23 0
    first := [sDup, sCong]
    second := [sDup, sCong]
  }
  refine ⟨e, rfl, rfl, fun h => ?_⟩
  rcases h.1 with ⟨_, _, ⟨_, hnodup, _⟩, _⟩
  simp only [e, sDup, sCong, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton]
    at hnodup
  exact hnodup.1 (by change (1 : ZMod 11) = (12 : ZMod 11); decide)

/-! ### Zero-node boundary witness: node `0` is admitted by `wordOpeningVerifies` -/

example :
    wordOpeningVerifies schnorrGroups d23 1 (schnorrGroups.generator d23) (fun _ => 0)
      [{ node := 0, value := 0, blinding := 0 }, { node := 1, value := 0, blinding := 0 }] := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true]
    change (0 : ZMod 11) ≠ (1 : ZMod 11)
    decide
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [Shamir.Feldman.evalCommit]
