/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.OTCommitment
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.PolyTime
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.World
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.LinearSolve
import CslibFrontier.Tactic.PPT

/-!
# Tests for OT commitment binding, extraction, equivocation, opening, and sender-program growth

Concrete boundary, sharpness, and counterexample witnesses for:
1. `Accepts`, `doubleOpens`, and `bindingGame` (`k = 0` succeeds with prob `1`; `k = 1` attains
   `1/2`; `mixedSender` at `k = 2` has extraction error `1/2` vs double-opening `1/4`).
2. `extractPairs` (empty, tied, strict majority) and `equivocate` / `equivocatePairs` (duplicated
   slots, honest answer/opening correlation, wrong-parity rejection).
3. `openPairs` rejection across all malformed length, parity, and selected-bit directions.
4. `senderIdeal` / `receiverIdeal` world transitions including zero-round release and withholding.
5. `SenderProgram.PolyTime` state-growth counterexample (`doubling` / `doubling_excluded`):
   polytime individual callbacks can still cause exponential state growth under iteration, showing
   why the per-step additive state-growth hypothesis cannot be dropped.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OTCommitment

open Cslib.Probability Cslib.Crypto.Protocols.MPC OTCommitment Cslib.Crypto.Protocols.Commitment
open scoped ENNReal

/-! ### 1. Acceptance, double-opening sharpness, and extraction gap -/

example : Accepts (fun _ : Fin 2 => true) (fun _ => true) true
    (opening true (fun _ => false)) := by
  intro i
  simp [opening]

example : ¬ Accepts (fun _ : Fin 1 => true) (fun _ => false) true
    (opening true (fun _ => false)) ∧
    ¬ Accepts (fun _ : Fin 1 => true) (fun _ => false) true
      (opening false (fun _ => false)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h 0).2
    simp [opening] at this
  · have := (h 0).1
    simp [opening] at this

private noncomputable def zeroSender : Sender Unit where
  choose _ _ := pure (fun _ => false, ())
  receive _ _ := ()

private def twoOpenings (k : ℕ) : Option (Opening k × Opening k) :=
  some (opening false (fun _ => false), opening true (fun _ => false))

example : doubleOpens (fun _ : Fin 1 => false) (fun _ => false) (twoOpenings 1) = true ∧
    doubleOpens (fun _ : Fin 1 => true) (fun _ => false) (twoOpenings 1) = false := by
  simp [doubleOpens, twoOpenings, Accepts, opening]

-- With `k = 0` calls the attack succeeds with prob 1; with `k = 1` it attains `1/2`.
example : bindingGame zeroSender 0 (pure ()) (fun _ => pure (twoOpenings 0)) true = 1 ∧
    bindingGame zeroSender 1 (pure ()) (fun _ => pure (twoOpenings 1)) true = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨by simp [bindingGame, senderRun, twoOpenings, doubleOpens, Accepts,
    PMF.bind_const, PMF.pure_apply], ?_⟩
  have hgame : bindingGame zeroSender 1 (pure ()) (fun _ => pure (twoOpenings 1)) =
      (PMF.uniformOfFintype (Fin 1 → Bool)).map (fun c => !(c 0)) := by
    simp only [bindingGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      senderRun, zeroSender, transfer_eq, PMF.map]
    congr 1 with c : 1
    cases h : c 0 <;>
      simp [doubleOpens, twoOpenings, Accepts, opening, Fin.forall_fin_one, Fin.cons, h]
    rfl
  rw [hgame, PMF.uniformOfFintype_map_apply]
  have hc : Nat.card {c : Fin 1 → Bool // (!(c 0)) = true} = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hc]
  simp

private noncomputable def mixedSender : Sender Unit where
  choose remaining _ := pure (table (remaining == 0) false, ())
  receive _ _ := ()

private def claimOne (k : ℕ) : Option (Bool × Opening k) :=
  some (true, opening true (fun _ => false))

-- At `k = 2`, `mixedSender` opens to `true` in the real world with prob `1/2`, double-opens with
-- prob `1/4`, and always aborts under the tie-false ideal extractor (`k = 0` also separates them).
example : realOpening mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ()))
      (some true, (), ()) = (2 : ℝ≥0∞)⁻¹ ∧
    (senderIdeal mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ())) .idle).map Prod.fst =
      pure (Phased.Observation.receipt, Phased.Observation.aborted, (), ()) ∧
    bindingGame mixedSender 2 (pure ())
      (fun _ => pure (some (opening false (fun _ => false), opening true (fun _ => false)))) true =
      (2 : ℝ≥0∞)⁻¹ ^ 2 ∧
    realOpening mixedSender 0 (pure ()) (fun _ => pure (claimOne 0, ())) =
      pure (some true, (), ()) ∧
    simulatedOpening mixedSender 0 (pure ()) (fun _ => pure (claimOne 0, ())) =
      pure (none, (), ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hr : realOpening mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ())) =
        (PMF.uniformOfFintype (Fin 2 → Bool)).map
          (fun c => (if c 0 then none else some true, (), ())) := by
      simp only [realOpening, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        senderRun, mixedSender, transfer_eq, PMF.map]
      congr 1 with c : 1
      cases h₀ : c 0 <;> cases h₁ : c 1 <;>
        simp [openResult, claimOne, Accepts, opening, table, Fin.forall_fin_two,
          Fin.cons, Fin.tail, h₀, h₁, fin4ToBoolPair_boolPairToFin4] <;> rfl
    rw [hr, PMF.uniformOfFintype_map_apply]
    have hc : Nat.card {c : Fin 2 → Bool //
        (if c 0 then none else some true, (), ()) = (some true, (), ())} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hc]
    norm_num only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat,
      Nat.reducePow]
    rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 4,
      ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_inv (by norm_num)]
    norm_num
  · rw [senderIdeal_run]
    let ts : Fin 2 → Fin 4 → Bool :=
      Fin.cons (table false false) (Fin.cons (table true false) Fin.elim0)
    have ht : senderTables mixedSender 2 () = pure (ts, ()) := by
      simp only [senderTables_succ, senderTables_zero, mixedSender, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind]
      rfl
    have he : extract ts = false := by decide
    have hresult (c : Fin 2 → Bool) : openResult c
        (fun i => ts i (boolPairToFin4 (false, c i))) (claimOne 2) ≠ some false := by
      simp only [openResult, claimOne]
      split <;> simp
    simp [simulatedOpening, ht, he, hresult, PMF.bind_const]
  · have he : bindingGame mixedSender 2 (pure ())
        (fun _ => pure (some (opening false (fun _ => false), opening true (fun _ => false)))) =
        (PMF.uniformOfFintype (Fin 2 → Bool)).map (fun c => (!(c 0)) && (!(c 1))) := by
      simp only [bindingGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        senderRun, mixedSender, transfer_eq, PMF.map]
      congr 1 with c : 1
      cases h₀ : c 0 <;> cases h₁ : c 1 <;>
        simp [doubleOpens, Accepts, opening, table, Fin.forall_fin_two,
          Fin.cons, Fin.tail, h₀, h₁, fin4ToBoolPair_boolPairToFin4] <;> rfl
    rw [he, PMF.uniformOfFintype_map_apply]
    have hc : Nat.card {c : Fin 2 → Bool // ((!(c 0)) && (!(c 1))) = true} = 1 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hc]
    norm_num [← ENNReal.inv_pow]
  · simp [realOpening, senderRun, openResult, claimOne, Accepts, PMF.bind_const]
  · have he : extract (k := 0) Fin.elim0 = false := by decide
    simp [simulatedOpening, senderTables_zero, he, openResult, claimOne, Accepts, PMF.bind_const]

/-! ### 2. `extractPairs`, `equivocatePairs`, and `openPairs` malformed-length checks -/

example : extractPairs [] = false ∧
    extractPairs [(false, false), (false, true)] = false ∧
    extractPairs [(false, false), (false, true), (true, false)] = true ∧
    equivocatePairs true [(3, false), (2, false)] = [(true, false), (false, true)] ∧
    openPairs [false, true] [true, true] (some (true, [(true, false), (false, true)])) =
      some true ∧
    openPairs [false] [false] (some (true, [(false, false)])) = none ∧
    openPairs [true] [false] (some (true, [(false, true)])) = none ∧
    openPairs [] [false] (some (false, [(false, false)])) = none ∧
    openPairs [false, false] [false] (some (false, [(false, false)])) = none ∧
    openPairs [false] [] (some (false, [(false, false)])) = none ∧
    openPairs [false] [false, false] (some (false, [(false, false)])) = none ∧
    openPairs [false] [false] (some (false, [])) = none ∧
    openPairs [false] [false] (some (false, [(false, false), (false, false)])) = none := by decide

/-! ### 3. Honest answer/opening correlation and zero-round ideal-world transitions -/

private noncomputable def fixedReceiver (j : Fin 4) : Receiver Unit where
  choose _ _ := pure (j, ())
  receive _ _ := pure ()

example (j : Fin 4) :
    ((receiverIdeal (fixedReceiver j) true 1 () (fun _ _ => pure (true, ()))
      (fun τ _ _ observed pairs => pure
        (observed, (τ 0).2, pairs.map (fun o => o 0 (fin4ToBoolPair j).2))) .idle).map
      Prod.fst).map (fun (_, _, _, _, _, out) => out) =
        (PMF.uniformOfFintype Bool).map (fun r =>
          (Phased.Observation.opened true, table true r j, some (table true r j))) := by
  rw [receiverIdeal_eq_real]
  simp only [receiverReal, receiverCommit_zero, receiverCommit_succ, fixedReceiver, transfer_eq,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    ↓reduceIte, PMF.map, PMF.bind_bind, Function.comp_def]
  apply congrArg ((PMF.uniformOfFintype Bool).bind)
  funext r
  fin_cases j <;> cases r <;> rfl

example (b : Bool) :
    ((receiverIdeal (fixedReceiver 3) b 0 () (fun _ _ => pure (true, ()))
      (fun _ _ _ observed _ => pure observed) .idle).map Prod.fst).map
        (fun (_, observed, _, _, _, out) => (observed, out)) = pure (.opened b, .opened b) ∧
    ((receiverIdeal (fixedReceiver 2) b 0 () (fun _ _ => pure (false, true))
      (fun _ _ later observed pairs => pure (later, observed, pairs.isSome)) .idle).map
      Prod.fst).map (fun (_, observed, _, _, _, out) => (observed, out)) =
        pure (.aborted, true, .aborted, false) := by
  rw [receiverIdeal_eq_real, receiverIdeal_eq_real]
  simp [receiverReal, receiverCommit_zero]

/-! ### 4. Per-step additive state-growth counterexample for `SenderProgram.PolyTime` -/

section SenderProgramGrowthCounterexample

open Cslib Turing.MultiTapeTM

-- Efficient individual callbacks can still yield exponential state growth under iteration.
private def doubling (st : List Bool) (_ : Unit) : List Bool := st ++ st

example : ComputableInPolyTime (fun st => doubling st ()) encBits encBits := by
  unfold doubling
  fun_prop

private noncomputable def keepState (_ : ℕ) (st : List Bool) :
    ProbComp ((Fin 4 → Bool) × List Bool) := pure (table false false, st)

example : IsPPTOn (encProd encUnary encBits)
    (encProd (encFinEnum (Fin 4 → Bool)) encBits) (fun p => keepState p.1 p.2) := by
  unfold keepState
  ppt

private theorem doubling_excluded : ¬ ∃ growth : ℕ,
    ∀ k st t middle, (t, middle) ∈ (ProbComp.eval (keepState k st)).support →
      (encBits (doubling middle ())).length ≤ (encBits st).length + growth := by
  rintro ⟨growth, h⟩
  have hg := h 0 (List.replicate (growth + 1) false) (table false false)
    (List.replicate (growth + 1) false) (by simp [keepState])
  simp only [doubling, encBits_apply, List.length_append, List.length_replicate] at hg
  omega

end SenderProgramGrowthCounterexample

section HComLinearSolve

open Cslib Cslib.Crypto.Protocols.UC.HCom Cslib.BitString Turing.MultiTapeTM

example :
    let eqs : List (BitString 2 × Bool) :=
      [(ofList 2 [true, false], true), (ofList 2 [true, false], false)]
    gf2SolveBitString 2 eqs = none ∧ ¬ (linSol 2 eqs).Nonempty ∧
      ProbComp.eval (sampleGF2AffineBitString 2 eqs) = PMF.pure none := by
  intro eqs
  have hnone : gf2SolveBitString 2 eqs = none := rfl
  have hnot : ¬ (linSol 2 eqs).Nonempty := by
    rw [← gf2SolveBitString_isSome_iff_nonempty, hnone]
    decide
  exact ⟨hnone, hnot, eval_sampleGF2AffineBitString_eq_pure_none
    (Finset.not_nonempty_iff_eq_empty.mp hnot)⟩

example :
    let eqs : List (BitString 2 × Bool) :=
      [(ofList 2 [true, false], true), (ofList 2 [true, true], false)]
    (linSol 2 eqs).card = 1 ∧ ofList 2 [true, true] ∈ linSol 2 eqs ∧
      ∃ hne : (linSol 2 eqs).Nonempty,
        ProbComp.eval (sampleLinSol 2 eqs) =
          Cslib.Probability.PMF.uniformOfFinset (linSol 2 eqs) hne := by
  intro eqs
  have hsolve : gf2SolveBitString 2 eqs = some (ofList 2 [true, true], []) := rfl
  have hcard : (linSol 2 eqs).card = 1 := by
    rw [card_linSol_eq_of_gf2SolveBitString hsolve]
    rfl
  have hmem : ofList 2 [true, true] ∈ linSol 2 eqs :=
    (mem_linSol_iff_exists_selector_of_gf2SolveBitString hsolve _).mpr
      ⟨Fin.elim0, by simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]⟩
  have hne : (linSol 2 eqs).Nonempty := ⟨ofList 2 [true, true], hmem⟩
  exact ⟨hcard, hmem, hne, eval_sampleLinSol hne⟩

example :
    let eqs : List (BitString 3 × Bool) := [(ofList 3 [true, false, true], true)]
    let x0 := ofList 3 [true, false, false]
    let b0 := ofList 3 [false, true, false]
    let b1 := ofList 3 [true, false, true]
    gf2SolveBitString 3 eqs = some (x0, [b0, b1]) ∧
      (linSol 3 eqs).card = 4 ∧
      ofList 3 [false, true, true] ∈ linSol 3 eqs ∧
      (∃ _ : (linSol 3 eqs).Nonempty,
        ProbComp.eval (sampleLinSol 3 eqs) (ofList 3 [false, true, true]) = (4 : ℝ≥0∞)⁻¹) := by
  intro eqs x0 b0 b1
  have hsolve : gf2SolveBitString 3 eqs = some (x0, [b0, b1]) := rfl
  have hcard : (linSol 3 eqs).card = 4 := by
    rw [card_linSol_eq_of_gf2SolveBitString hsolve]
    rfl
  have hsum : ofList 3 [false, true, true] =
      x0 + ∑ i : Fin ([b0, b1] : List (BitString 3)).length,
        if (ofList 2 [true, true]) i then ([b0, b1] : List (BitString 3))[i] else 0 := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hmem : ofList 3 [false, true, true] ∈ linSol 3 eqs :=
    (mem_linSol_iff_exists_selector_of_gf2SolveBitString hsolve _).mpr ⟨ofList 2 [true, true], hsum⟩
  have hne : (linSol 3 eqs).Nonempty := ⟨ofList 3 [false, true, true], hmem⟩
  refine ⟨hsolve, hcard, hmem, hne, ?_⟩
  rw [eval_sampleLinSol hne, Cslib.Probability.PMF.uniformOfFinset_apply]
  split_ifs
  rw [hcard]
  norm_num

example :
    let enc := encProd encUnary (encList (encProd encBits encBool))
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => gf2Solve p.1 p.2)
      enc (encSilentOption (encProd encBits (encList encBits))) ∧
    IsPPTOn enc (encSilentOption encBits)
      (fun p : ℕ × List (List Bool × Bool) => sampleGF2Affine p.1 p.2) ∧
    IsPPTOn enc encBits
      (fun p : ℕ × List (List Bool × Bool) => sampleLinSolWord p.1 p.2) := by
  intro enc
  refine ⟨?_, ?_, ?_⟩
  · exact computableInPolyTime_gf2Solve
      (ComputableInPolyTime.fst encUnary (encList (encProd encBits encBool)))
      (ComputableInPolyTime.snd encUnary (encList (encProd encBits encBool)))
  · exact isPPTOn_sampleGF2Affine
      (ComputableInPolyTime.fst encUnary (encList (encProd encBits encBool)))
      (ComputableInPolyTime.snd encUnary (encList (encProd encBits encBool)))
  · exact isPPTOn_sampleLinSolWord
      (ComputableInPolyTime.fst encUnary (encList (encProd encBits encBool)))
      (ComputableInPolyTime.snd encUnary (encList (encProd encBits encBool)))

end HComLinearSolve

end CslibFrontierTests.Crypto.OTCommitment
