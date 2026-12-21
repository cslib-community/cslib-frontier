/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol

/-!
# External-`module` tests for general `n`-party `authGMWProtocol`

Exercises the public surface of `AuthGMWMultiParty/AuthGMWProtocol.lean` from an external `module`
client without `import all`: `n = 3` three-party additive-share circuit correctness across all
eight input triples (`commitInput`, `const`, `not`, `xor`, `and`, `openTo`, and `sync`), boundary
cases `n = 0, 1, 2, 3` and `cap = fun _ => 0`, call-budget bounds, slot-bound/injectivity theorems,
closed single-step evaluation laws under partial corruption `C = {0, 2}`, and end-to-end `UC.exec`
honest execution witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAuthGMWMultiParty

open Cslib Cslib.Crypto.Protocols.UC

/-- External-`module` usability and boundary witness for `authGMWProtocol`: exercises capacities,
slot bounds and injectivity, call-budget bounds (`n = 0, 1, 2, 3`), closed step laws under static
corruption `C = {0, 2}`, and `eval_exec_authGMW_honestProbeEnv` (including `cap = fun _ => 0`). -/
private example (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) (κ : ℕ)
    (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ({0, 2} : Finset (Fin 3))) :
    PolynomiallyBounded (authGMWMultiCap 3 cap) ∧
    PolynomiallyBounded (authGMWPairCap cap) ∧
    mpGMWMultiSlot 3 κ 0 .share < mpGMWMultiStride 3 κ * 1 ∧
    mpGMWPairSlot κ 0 .share < 1 + mpGMWPairStride κ * 1 ∧
    mpGMWMulId 0 .input < 1 + mpGMWPairStride κ * 1 ∧
    (mpGMWMultiSlot 3 κ 0 .share = mpGMWMultiSlot 3 κ 0 .share →
      (0 : ℕ) = 0 ∧ AuthGMWMultiSlot.offset (n := 3) κ .share =
        AuthGMWMultiSlot.offset (n := 3) κ .share) ∧
    (mpGMWPairSlot κ 0 .share = mpGMWPairSlot κ 0 .share →
      (0 : ℕ) = 0 ∧ AuthGMWPairSlot.offset κ .share = AuthGMWPairSlot.offset κ .share) ∧
    (mpGMWSpecIn κ 0).inBounds (1 + mpGMWPairStride κ * 1) = true ∧
    (mpGMWSpecAB κ 0 0 0).inBounds (1 + mpGMWPairStride κ * 1) = true ∧
    (mpGMWSpecBA κ 0 0 0).inBounds (1 + mpGMWPairStride κ * 1) = true ∧
    (mpGMWSpecPad κ 0 0).inBounds (1 + mpGMWPairStride κ * 1) = true ∧
    (∀ n, ∀ j, (authGMWSubFamily n cap j).PolyBounded 1) ∧
    (∀ n, (authGMWHybrid n cap).PolyBounded (Polynomial.C (authGMWHybridBudget n))) ∧
    (∀ n, (authGMWProtocol n cap).PolyBounded (Polynomial.C (authGMWProtocolBudget n))) ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inl (0, .commitInput 0 0 true))).run
      (st, sub)) = PMF.pure (none, (st, sub)) ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inr (.inl (1, .queryWire 0)))).run
      (st, sub)) = PMF.pure (.inl none, (st, sub)) ∧
    (∀ i₀ : Fin 3, ∀ b : Bool,
      (exec (authGMWProtocol 3 (fun _ => 0)) (dummyAdversary 3 _ _) ∅
        (authGMWHonestProbeEnv i₀ b) κ []).eval = PMF.pure true) := by
  refine ⟨authGMWMultiCap_polynomiallyBounded 3 hcap, authGMWPairCap_polynomiallyBounded hcap,
    mpGMWMultiSlot_lt Nat.zero_lt_one trivial, mpGMWPairSlot_lt Nat.zero_lt_one trivial,
    mpGMWMulId_lt Nat.zero_lt_one .input,
    mpGMWMultiSlot_inj (s₁ := .share) (s₂ := .share) trivial trivial,
    mpGMWPairSlot_inj (s₁ := .share) (s₂ := .share) trivial trivial,
    mpGMWSpecIn_inBounds Nat.zero_lt_one,
    mpGMWSpecAB_inBounds Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one,
    mpGMWSpecBA_inBounds Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one,
    mpGMWSpecPad_inBounds Nat.zero_lt_one 0,
    fun n j => authGMWSubFamily_polyBounded n cap j,
    fun n => authGMWHybrid_polyBounded n cap,
    fun n => authGMWProtocol_polyBounded n cap, ?_,
    closeEval_authGMWReal_routedParty 3 cap κ {0, 2} 1 (.queryWire 0) st sub,
    fun i₀ b => eval_exec_authGMW_honestProbeEnv (fun _ => 0) i₀ b κ []⟩
  have h := closeEval_authGMWReal_party 3 cap κ {0, 2} 0 (.commitInput 0 0 true) st sub
  rw [ite_eq_left (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))] at h
  exact h

/-- Three-party (`n = 3`) honest input and `const`/`not` correctness across all input bits:
verifies `commitInput` for all three owners (`0, 1, 2`) and `const true` / `not` via
`honestInputShares_correct` and `honestLinGateShares_correct`. -/
private example (a b c : Bool) :
    let sh0 : Fin 3 → Bool := fun i =>
      if i = 0 then a ^^ xorPeers (0 : Fin 3) (fun j => decide (j = 1)) else decide (i = 1)
    let sh1 : Fin 3 → Bool := fun i =>
      if i = 1 then b ^^ xorPeers (1 : Fin 3) (fun j => decide (j = 2)) else decide (i = 2)
    let sh2 : Fin 3 → Bool := fun i =>
      if i = 2 then c ^^ xorPeers (2 : Fin 3) (fun j => decide (j = 0)) else decide (i = 0)
    let sh3 : Fin 3 → Bool := fun i => mpGMWLocalShare i (fun _ => false) (.const true)
    let sh4 : Fin 3 → Bool := fun i => mpGMWLocalShare i (fun _ => sh2 i) (.not 2)
    xorFin sh0 = a ∧ xorFin sh1 = b ∧ xorFin sh2 = c ∧ xorFin sh3 = true ∧ xorFin sh4 = !c := by
  intro sh0 sh1 sh2 sh3 sh4
  have h0 : xorFin sh0 = a := (honestInputShares_correct 0 0 (0 : Fin 3) a
    (fun j => decide (j = 1)) (fun j _ => some (decide (j = 1)))
    (fun _ _ => rfl) (fun _ _ => rfl)).1
  have h1 : xorFin sh1 = b := (honestInputShares_correct 0 1 (1 : Fin 3) b
    (fun j => decide (j = 2)) (fun j _ => some (decide (j = 2)))
    (fun _ _ => rfl) (fun _ _ => rfl)).1
  have h2 : xorFin sh2 = c := (honestInputShares_correct 0 2 (2 : Fin 3) c
    (fun j => decide (j = 0)) (fun j _ => some (decide (j = 0)))
    (fun _ _ => rfl) (fun _ _ => rfl)).1
  have h3 : xorFin sh3 = true := (honestLinGateShares_correct (n := 3) (by omega) 0 3
    { cap := 7 } (.const true) (fun _ _ h => by cases h) true rfl (fun _ _ => false)
    (fun _ _ h => by cases h) (fun i _ => some (sh3 i)) (fun _ => rfl)
    (fun _ _ hu => by simp [AuthGMWWireOp.deps] at hu)).1
  have h4 : xorFin sh4 = !c := (honestLinGateShares_correct (n := 3) (by omega) 0 4
    { cap := 7, wires := fun u => if u = 2 then some c else none } (.not 2)
    (fun _ _ h => by cases h) (!c) (by simp [AuthGMWState.evalWireOp]) (fun _ => sh2)
    (fun u v hu => by
      dsimp only at hu
      split_ifs at hu
      cases hu
      exact h2)
    (fun i s => some (if s = mpGMWMultiSlot 3 0 4 .share then sh4 i else sh2 i))
    (fun i => by simp [sh4])
    (fun i u hu => by
      have hne : mpGMWMultiSlot 3 0 2 .share ≠ mpGMWMultiSlot 3 0 4 .share := fun heq => by
        have h24 := (mpGMWMultiSlot_inj (n := 3) (κ := 0) (s₁ := .share) (s₂ := .share)
          trivial trivial heq).1
        omega
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      simp [hne])).1
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Three-party (`n = 3`) honest `xor` gate correctness across arbitrary additive input shares via
`honestLinGateShares_correct`. -/
private example (sh0 sh1 : Fin 3 → Bool) :
    let sh5 : Fin 3 → Bool := fun i =>
      mpGMWLocalShare i (fun u => if u = 0 then sh0 i else sh1 i) (.xor 0 1)
    xorFin sh5 = (xorFin sh0 ^^ xorFin sh1) := by
  intro sh5
  exact (honestLinGateShares_correct (n := 3) (by omega) 0 5
    { cap := 7
      wires := fun u => if u = 0 then some (xorFin sh0) else if u = 1 then some (xorFin sh1)
        else none }
    (.xor 0 1) (fun _ _ h => by cases h) (xorFin sh0 ^^ xorFin sh1)
    (by simp [AuthGMWState.evalWireOp]) (fun u => if u = 0 then sh0 else sh1)
    (fun u v hu => by
      dsimp only at hu
      split_ifs at hu with h0' h1'
      · cases hu
        simp [h0']
      · cases hu
        simp [h1'])
    (fun i s =>
      if s = mpGMWMultiSlot 3 0 5 .share then some (sh5 i)
      else if s = mpGMWMultiSlot 3 0 0 .share then some (sh0 i) else some (sh1 i))
    (fun i => by simp [sh5, mpGMWLocalShare])
    (fun i u hu => by
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · have hne : mpGMWMultiSlot 3 0 0 .share ≠ mpGMWMultiSlot 3 0 5 .share := fun heq => by
          have h05 := (mpGMWMultiSlot_inj (n := 3) (κ := 0) (s₁ := .share) (s₂ := .share)
            trivial trivial heq).1
          omega
        simp [hne]
      · have hne1 : mpGMWMultiSlot 3 0 1 .share ≠ mpGMWMultiSlot 3 0 5 .share := fun heq => by
          have h15 := (mpGMWMultiSlot_inj (n := 3) (κ := 0) (s₁ := .share) (s₂ := .share)
            trivial trivial heq).1
          omega
        have hne2 : mpGMWMultiSlot 3 0 1 .share ≠ mpGMWMultiSlot 3 0 0 .share := fun heq => by
          have h10 := (mpGMWMultiSlot_inj (n := 3) (κ := 0) (s₁ := .share) (s₂ := .share)
            trivial trivial heq).1
          omega
        simp [hne1, hne2])).1

/-- Three-party (`n = 3`) honest AND-gate and private `openTo` reconstruction witness across all
additive share assignments and recipients `r : Fin 3`: verifies `honestAndGateShares_correct`,
`xorFin_and_eq_diag_xor_cross`, and `honestOpen_reconstruct_eq`. -/
private example (shA shB : Fin 3 → Bool) (r : Fin 3) :
    let uAB : Fin 3 → Fin 3 → Bool := fun i j =>
      if i < j then true else (true ^^ (shA j && shB i))
    let uBA : Fin 3 → Fin 3 → Bool := fun i j =>
      if i < j then false else (false ^^ (shB j && shA i))
    let cross : Fin 3 → Fin 3 → Bool := fun i j => uAB i j ^^ uBA i j
    let shOut : Fin 3 → Bool := fun i => (shA i && shB i) ^^ xorPeers i (cross i)
    let pad : Fin 3 → Bool := fun j => decide (j = 0)
    let pBits : Fin 3 → ℕ → Option Bool := fun j s =>
      if s = mpGMWPairSlot 0 2 .share then some (shOut j)
      else if s = mpGMWPairSlot 0 2 (.pad (pairRoleOf r j)) then some (pad j) else none
    xorFin shOut = (xorFin shA && xorFin shB) ∧
      (shOut r ^^ xorPeers r fun j =>
        xorBits (pBits j) (mpGMWPairLinOpen 0 2 (pairRoleOf r j)) ^^ pad j) =
        (xorFin shA && xorFin shB) := by
  intro uAB uBA cross shOut pad pBits
  have hand : xorFin shOut = (xorFin shA && xorFin shB) := by
    refine xorFin_and_eq_diag_xor_cross shA shB cross fun i j hij => ?_
    have hng : ¬ j < i := not_lt.mpr (le_of_lt hij)
    simp only [cross, uAB, uBA, hij, hng, ↓reduceIte, Bool.false_xor]
    cases shA i <;> cases shB j <;> cases shB i <;> cases shA j <;> rfl
  have hopen : (shOut r ^^ xorPeers r fun j =>
      xorBits (pBits j) (mpGMWPairLinOpen 0 2 (pairRoleOf r j)) ^^ pad j) =
      (xorFin shA && xorFin shB) := by
    rw [honestOpen_reconstruct_eq 0 2 r shOut pad pBits (fun j _ => by simp [pBits])
      (fun j _ => by
        have hne : mpGMWPairSlot 0 2 (.pad (pairRoleOf r j)) ≠ mpGMWPairSlot 0 2 .share :=
          fun heq => by
            have hoff := (mpGMWPairSlot_inj (κ := 0) (s₁ := .pad (pairRoleOf r j)) (s₂ := .share)
              trivial trivial heq).2
            simp [AuthGMWPairSlot.offset] at hoff
        simp [pBits, hne])]
    exact hand
  exact ⟨hand, hopen⟩

/-- Three-party (`n = 3`) cross-functionality sync check and subroutine-network closed-step
witnesses (`honestSyncCheck_eq`, `closeEval_authGMWReal_subNet_multiHCom`,
`closeEval_authGMWReal_subNet_pairMul`, `closeEval_authGMWReal_net_abort`). -/
private example (bit mask ch : Bool) (k : AuthGMWSyncKind) (cap : ℕ → ℕ) (κ : ℕ)
    (e : Fin (pairCount 3)) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) :
    let mhB : ℕ → Option Bool := fun s =>
      if s = mpGMWMultiSlot 3 κ 0 (k.multiSlot (1 : Fin 3)) then some bit
      else if s = mpGMWMultiSlot 3 κ 0 (.mask (1 : Fin 3) k 0) then some mask else none
    let pB : ℕ → Option Bool := fun s =>
      if s = mpGMWPairSlot κ 0 k.pairSlot then some bit
      else if s = mpGMWPairSlot κ 0 (.mask k 0) then some mask else none
    xorBits mhB (mpGMWSyncCheckIds κ 0 (1 : Fin 3) k 0 ch) = (mask ^^ (ch && bit)) ∧
    xorBits pB (mpGMWPairCheckIds κ 0 k 0 ch) = (mask ^^ (ch && bit)) ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 cap κ ∅)).handle
        (.inr (.inr (.sub 0 (.inr (.queryCommit 0 0)))))).run (st, sub)) =
      (let res := routedPure ∅ MultiHComState.stepInput MultiHComState.stepBackdoor
        (.inr (.queryCommit 0 0)) (sub 0)
      PMF.pure (.inr (.inr ⟨0, res.1⟩), (st, Function.update sub 0 res.2))) ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 cap κ ∅)).handle
        (.inr (.inr (.sub e.succ (.inr (.queryMul 0)))))).run (st, sub)) =
      (((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)).routedStep
          ∅ (.inr (.queryMul 0)) |>.run (sub e.succ)).eval.map
        (fun (r, hm') => (.inr (.inr ⟨e.succ, r⟩), (st, Function.update sub e.succ hm'))) ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 cap κ ∅)).handle
        (.inr (.inr (.outer .abort)))).run (st, sub)) =
      PMF.pure (.inr (.inl .ack),
        ({ st with party := fun i =>
            if i ∈ (∅ : Finset (Fin 3)) then st.party i else { st.party i with aborted := true } },
          sub)) := by
  intro mhB pB
  have hsync := honestSyncCheck_eq (n := 3) κ 0 0 (1 : Fin 3) k bit mask ch mhB pB
    (by simp [mhB])
    (by
      have hne : mpGMWMultiSlot 3 κ 0 (.mask (1 : Fin 3) k 0) ≠
          mpGMWMultiSlot 3 κ 0 (k.multiSlot (1 : Fin 3)) := fun heq => by
        have hoff := (mpGMWMultiSlot_inj (n := 3) (κ := κ) (s₁ := .mask (1 : Fin 3) k 0)
          (s₂ := k.multiSlot (1 : Fin 3)) (Nat.zero_lt_succ κ)
          (by cases k <;> trivial) heq).2
        cases k <;> simp [AuthGMWSyncKind.multiSlot, AuthGMWMultiSlot.offset] at hoff <;> omega
      simp [mhB, hne])
    (by simp [pB])
    (by
      have hne : mpGMWPairSlot κ 0 (.mask k 0) ≠ mpGMWPairSlot κ 0 k.pairSlot := fun heq => by
        have hoff := (mpGMWPairSlot_inj (κ := κ) (s₁ := .mask k 0) (s₂ := k.pairSlot)
          (Nat.zero_lt_succ κ) (by cases k <;> trivial) heq).2
        cases k <;> simp [AuthGMWSyncKind.pairSlot, AuthGMWPairSlot.offset] at hoff <;> omega
      simp [pB, hne])
  exact ⟨hsync.1, hsync.2,
    closeEval_authGMWReal_subNet_multiHCom 3 cap κ ∅ (.inr (.queryCommit 0 0)) st sub,
    closeEval_authGMWReal_subNet_pairMul 3 cap κ ∅ e (.inr (.queryMul 0)) st sub,
    closeEval_authGMWReal_net_abort 3 cap κ ∅ st sub⟩

end CslibFrontierTests.Crypto.UCAuthGMWMultiParty
