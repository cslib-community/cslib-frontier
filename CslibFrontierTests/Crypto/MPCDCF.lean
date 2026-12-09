/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Checked examples for `MPC.DCF` and `MPC.DCF.Privacy`

Concrete non-vacuity, round-trip, boundary, and efficiency-witness checks:

* Non-characteristic-2 group (`ZMod 7`, `-2 ≠ 2`) exact DCF correctness at `x < α`, `x = α`,
  `x > α` (both strict `<` and non-strict `≤`).
* `ZMod (2 ^ 3)` (`ZMod 8`) DCF correctness, exact wire length `35` bits matching
  `uniformDCFKeyWord`, and `decodeDCFKey_encodeDCFKey` round-trip.
* DIF over `ZMod 7` and `ZMod 8`, including top endpoint `b = fun _ => true` (no overflow),
  singleton interval `a = b` recovering `pointFn`, empty interval `a > b` vanishing everywhere,
  and exact wire length `70` bits matching `uniformDIFKeyWord`.
* Zero-depth (`d = 0`) boundary check.
* Non-trivial input-reading `ComputableInPolyTime` generator instantiating `isPPT_dcfHopReduction`.
-/

namespace CslibFrontierTests.Crypto.MPCDCF

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.DCF
open Cslib.Probability Turing.MultiTapeTM

/-- Input-reading toy expansion `s ↦ s ‖ s[0..m) ‖ false ‖ s ‖ s[0..m) ‖ false` (not a PRG). -/
private def toyDCFExp (m : ℕ) (s : List Bool) : List Bool :=
  let pref := (List.range m).map fun i => s.getD i false
  s ++ pref ++ [false] ++ s ++ pref ++ [false]

private def mod7Conv (s : BitString 3) : ZMod 7 :=
  ((equivFin 3 s).val : ZMod 7)

private def mod7Leaf (s : BitString 4) : ZMod 7 :=
  ((equivFin 4 s).val : ZMod 7)

/-- Non-characteristic-2 (`ZMod 7`, `-2 ≠ 2`) DCF correctness for `<` and `≤` at `x < α`, `x = α`,
and `x > α`. -/
example :
    let α : BitString 3 := ![true, false, false]
    let xLt : BitString 3 := ![false, true, true]
    let xGt : BitString 3 := ![true, false, true]
    let β : ZMod 7 := 2
    (-β ≠ β) ∧
      (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
        k ∈ (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 mod7Conv mod7Leaf α β)).support ∧
        dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.1 xLt +
          dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.2 xLt = β ∧
        dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.1 α +
          dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.2 α = 0 ∧
        dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.1 xGt +
          dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.2 xGt = 0) ∧
      (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
        k ∈ (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 mod7Conv mod7Leaf α β)).support ∧
        dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.1 α +
          dcfEval (toyDCFExp 3) mod7Conv mod7Leaf k.2 α = β) := by
  intro α xLt xGt β
  refine ⟨by decide, ?_, ?_⟩
  · obtain ⟨k, hk⟩ :=
      (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 mod7Conv mod7Leaf α β)).support_nonempty
    have hc := dcfEval_add_eq_compFn (toyDCFExp 3) 4 3 3 mod7Conv mod7Leaf α β hk
    exact ⟨k, hk, by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ :=
      (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 mod7Conv mod7Leaf α β)).support_nonempty
    have hc := dcfEval_add_eq_compLeFn (toyDCFExp 3) 4 3 3 mod7Conv mod7Leaf α β hk
    exact ⟨k, hk, by rw [hc]; decide⟩

/-- `ZMod (2 ^ 3)` (`ZMod 8`) DCF correctness, exact wire length `35` bits matching
`uniformDCFKeyWord`, and `decodeDCFKey_encodeDCFKey` round-trip. -/
example :
    let α : BitString 3 := ![true, false, true]
    let xLt : BitString 3 := ![false, true, false]
    let xGt : BitString 3 := ![true, true, false]
    let β : ZMod (2 ^ 3) := 3
    let conv : BitString 3 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    let leaf : BitString 4 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    (-β ≠ β) ∧
      (∃ k : DCFKey 4 3 (ZMod (2 ^ 3)) × DCFKey 4 3 (ZMod (2 ^ 3)),
        k ∈ (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 α β)).support ∧
        (encDCFKey 4 3 3 k.1).length = 35 ∧
        decodeDCFKey 4 3 3 (encodeDCFKey 3 k.1) = k.1 ∧
        dcfEval (toyDCFExp 3) conv leaf k.1 xLt + dcfEval (toyDCFExp 3) conv leaf k.2 xLt = β ∧
        dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 0 ∧
        dcfEval (toyDCFExp 3) conv leaf k.1 xGt + dcfEval (toyDCFExp 3) conv leaf k.2 xGt = 0) ∧
      (∀ w ∈ (ProbComp.eval (uniformDCFKeyWord 3 3 4 false)).support, w.length = 35) := by
  intro α xLt xGt β conv leaf
  refine ⟨by decide, ?_, fun w hw => by
    rw [length_of_mem_support_uniformDCFKeyWord hw]⟩
  obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 α β)).support_nonempty
  have hc := dcfEval_add_eq_compFn (toyDCFExp 3) 4 3 3 conv leaf α β (by rwa [← dcfGenZMod_eq])
  exact ⟨k, hk, by simp [encDCFKey], decodeDCFKey_encodeDCFKey k.1,
    by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩

/-- DIF over `ZMod (2 ^ 3)`: top boundary `b = fun _ => true` (no overflow, exact wire length `70`
matching `uniformDIFKeyWord`), singleton interval `a = b` matching `pointFn`, and empty interval
`a > b` vanishing everywhere. -/
example :
    let a : BitString 3 := ![true, true, false]
    let bTop : BitString 3 := fun _ => true
    let bLow : BitString 3 := ![false, true, true]
    let conv : BitString 3 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    let leaf : BitString 4 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support ∧
      (encDIFKey 4 3 3 k.1).length = 70 ∧
      difEval (toyDCFExp 3) conv leaf k.1 a + difEval (toyDCFExp 3) conv leaf k.2 a = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bTop + difEval (toyDCFExp 3) conv leaf k.2 bTop = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bLow + difEval (toyDCFExp 3) conv leaf k.2 bLow = 0) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support ∧
      ∀ x, difEval (toyDCFExp 3) conv leaf k.1 x +
        difEval (toyDCFExp 3) conv leaf k.2 x = 0) ∧
    (∀ x, intervalFn a a (5 : ZMod (2 ^ 3)) x = pointFn a 5 x) ∧
    (∀ w ∈ (ProbComp.eval (uniformDIFKeyWord 3 3 4 true)).support, w.length = 70) := by
  intro a bTop bLow conv leaf
  refine ⟨?_, ?_, ?_, fun w hw => by rw [length_of_mem_support_uniformDIFKeyWord hw]⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bTop 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, by rw [encDIFKey_apply]; simp, by rw [hi]; decide, by rw [hi]; decide,
      by rw [hi]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bLow 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, fun x => by rw [hi, intervalFn_of_gt (by decide)]⟩
  · intro x
    simp only [intervalFn, pointFn]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      apply h2
      exact List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) (by omega))
    · subst h2
      omega
    · rfl

/-- Depth `d = 0` boundary: `dcfGenAux` evaluates to `β_eq` on the unique `BitString 0` input. -/
example (β_lt β_eq : ZMod 7) :
    let conv : BitString 3 → ZMod 7 := mod7Conv
    let leaf : BitString 4 → ZMod 7 := mod7Leaf
    ∃ k : DCFKey 4 0 (ZMod 7) × DCFKey 4 0 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 β_lt β_eq)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 Fin.elim0 +
        dcfEval (toyDCFExp 3) conv leaf k.2 Fin.elim0 = β_eq := by
  intro conv leaf
  obtain ⟨k, hk⟩ :=
    (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 β_lt β_eq)).support_nonempty
  have hc := dcfEval_add_eq_genCompFn (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 β_lt β_eq hk Fin.elim0
  exact ⟨k, hk, by simpa [genCompFn] using hc⟩

/-- Non-trivial input-reading `ComputableInPolyTime` generator instantiating `isPPT_dcfHopReduction`
across security parameters `lam`. -/
example :
    IsPPT encBits (dcfHopReduction (toyDCFExp 3) 3 (2 : ZMod (2 ^ 3)) 0 2 ![true, false] false 0) :=
  by
  have htoy : ComputableInPolyTime (toyDCFExp 3) encBits encBits := by
    have hfun : toyDCFExp 3 = fun s =>
        s ++ [s.getD 0 false, s.getD 1 false, s.getD 2 false] ++ [false] ++
          s ++ [s.getD 0 false, s.getD 1 false, s.getD 2 false] ++ [false] := by
      funext s
      simp [toyDCFExp, List.range_succ]
    rw [hfun]
    fun_prop
  exact isPPT_dcfHopReduction htoy 3 2 0 2 ![true, false] false 0

end CslibFrontierTests.Crypto.MPCDCF
