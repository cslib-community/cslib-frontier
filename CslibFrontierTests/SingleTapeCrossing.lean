/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.SingleTape.BoundedCrossings
import CslibFrontier.Computability.Machines.Turing.SingleTape.Copy
import CslibFrontier.Computability.Machines.Turing.SingleTape.InnerProduct
import CslibFrontier.Computability.Machines.Turing.SingleTape.Palindrome

/-!
# Tests for single-tape crossing sequences, fooling sets, copy, and inner-product lower bounds

Concrete machine runs and boundary witnesses across:
- `BoundedCrossings` & `Palindrome` (`rightMover`, `stayer` cut-and-paste empty-prefix boundary,
  `stepper` nonempty crossing sequence, `palWord`)
- `Copy` (`xorMachine` false-colored fooling set with distinct rejecting symbols, boundary `0`,
  and unmarked `copy` language boundaries)
- `InnerProduct` (binary language boundaries and `alwaysYes` average lower bound)
-/

namespace CslibFrontierTests.SingleTapeCrossing

section CrossingsAndPalindromes

open Cslib Cslib.Turing SingleTapeTM Relation

private def rightMover : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _
    | some s => (⟨some s, some .right⟩, some ())
    | none => (⟨none, none⟩, none)

private def stayer : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ s := (⟨s, none⟩, none)

private def stepper : SingleTapeTM Bool where
  State := Bool
  q₀ := false
  tr q s := if q then (⟨s, none⟩, none) else (⟨s, some .right⟩, some true)

-- Concrete crossings, shift invariance, cut-and-paste prefix-emptiness boundary (`stayer`),
-- `stepper` nonempty crossing, and `palWord`.
example :
    (rightMover.absInit [true, false]).crossings 1 3 = [some ()] ∧
    (rightMover.absInit [true, false]).crossings 0 3 = [] ∧
    (rightMover.absInit [true, false]).crossings 2 3 = [some ()] ∧
    ((rightMover.absInit [true, false]).run 3).state = none ∧
    ((rightMover.absInit [true, false]).run 3).pos = 2 ∧
    ((rightMover.absInit [true, false]).shift 3).crossings 4 3 = [some ()] ∧
    ((stayer.absInit ([] ++ [false])).run 1).state = none ∧
    ((stayer.absInit ([false] ++ [true])).run 1).state = none ∧
    (stayer.absInit ([] ++ [false])).crossings ([] : List Bool).length 1 =
      (stayer.absInit ([false] ++ [true])).crossings [false].length 1 ∧
    ((stayer.absInit ([] ++ [true])).run (1 + 1)).scanned = some true ∧
    ((stayer.absInit ([] ++ [false])).run 1).scanned = some false ∧
    ((stayer.absInit ([false] ++ [true])).run 1).scanned = some false ∧
    (stepper.absInit [false, true]).crossings 1 2 = [some true] ∧
    (stepper.absInit [false, true]).crossings 2 2 = [] ∧
    palWord 1 [true, false] = [true, false, false, false, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : ((rightMover.absInit ([true] ++ [true])).run (3 + 4)).state = none :=
  (cut_and_paste_run (u₁ := [true]) (v₁ := [false]) (u₂ := [false, true]) (v₂ := [true])
    (t₁ := 3) (t₂ := 4) (by simp) rfl rfl rfl).1

private lemma stepper_decidesByHeadInTime :
    stepper.DecidesByHeadInTime id {w : List Bool | w[1]? = some true} true fun _ => 2 := by
  intro w
  refine ⟨⟨none, (BiTape.mk₁ (w.map id)).moveRight⟩, ?_, rfl, ?_⟩
  · refine RelatesWithinSteps.trans (n₁ := 1) (n₂ := 1)
      (RelatesWithinSteps.single (b := ⟨some true, (BiTape.mk₁ (w.map id)).moveRight⟩) ?_)
      (RelatesWithinSteps.single ?_)
    · simp only [TransitionRelation, step, initCfg, stepper, Bool.false_eq_true, ↓reduceIte,
        BiTape.write_head_self]
      rfl
    · simp [TransitionRelation, stepper, BiTape.write_head_self, BiTape.optionMove]
  · rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> rfl

example : Language.IsRegular ({w : List Bool | w[1]? = some true} : Language Bool) :=
  isRegular_of_crossings_le stepper_decidesByHeadInTime 1 fun w b _ _ => by
    simp only [AbsCfg.crossings]
    split_ifs <;> simp_all [AbsCfg.next, absInit, stepper, moveShift]

end CrossingsAndPalindromes

section FoolingSetAndCopy

open Cslib Cslib.Turing SingleTapeTM Relation

private def bit (b : Bool) : Fin 3 := if b then 1 else 0

private def firstTwoDiffer : Language Bool := {w | match w with
  | x :: y :: _ => x ≠ y
  | _ => False}

private def xorMachine : SingleTapeTM (Fin 3) where
  State := Option Bool
  q₀ := none
  tr q s := match q with
    | none => (⟨s, some .right⟩, some (some (s == some 1)))
    | some b => (⟨if s = some (bit (!b)) then some 2 else s, none⟩, none)

private lemma xorMachine_decides :
    xorMachine.DecidesByHeadInTime bit firstTwoDiffer 2 (fun _ => 2) := by
  intro w
  refine ⟨_, RelatesWithinSteps.trans (n₁ := 1) (n₂ := 1)
    (RelatesWithinSteps.single rfl) (RelatesWithinSteps.single rfl), rfl, ?_⟩
  change _ ↔ match w with | x :: y :: _ => x ≠ y | _ => False
  rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
  · decide
  · cases x <;> decide
  · cases x <;> cases y
    · change (some (0 : Fin 3) = some 2 ↔ false ≠ false); decide
    · change (some (2 : Fin 3) = some 2 ↔ false ≠ true); decide
    · change (some (2 : Fin 3) = some 2 ↔ true ≠ false); decide
    · change (some (1 : Fin 3) = some 2 ↔ true ≠ true); decide

-- False-colored fooling set (`[0, 0]` and `[1, 1]` reject over distinct symbols `0` and `1`),
-- boundary `0` empty prefix, and unmarked `copy` boundaries.
example : ((xorMachine.absInit [0, 0]).run 2).scanned = some 0 ∧
    ((xorMachine.absInit [1, 1]).run 2).scanned = some 1 := by decide

private def diagonal : Finset (Bool × Bool) := {(false, false), (true, true)}

example : (xorMachine.absInit [0, 0]).crossings 1 2 ≠
    (xorMachine.absInit [1, 1]).crossings 1 2 := by
  have hinj := crossings_injOn_of_isFoolingSet xorMachine_decides
    (f := Bool.xor) (z := false) (S := diagonal)
    (by simp [Communication.IsFoolingSet, diagonal])
    (fun x => [x]) [] (fun y => [y])
    (fun x y => by change x ≠ y ↔ Bool.xor x y = true; cases x <;> cases y <;> decide)
    (m := 1) (fun _ _ => rfl) (i := 0) (by simp)
  intro h
  have hp : (false, false) = (true, true) :=
    hinj (by simp [diagonal]) (by simp [diagonal]) h
  exact Bool.false_ne_true (congrArg Prod.fst hp)

example : Set.InjOn (fun _ : Unit × Unit => (xorMachine.absInit []).crossings 0 2)
    (({((), ())} : Finset (Unit × Unit)) : Set (Unit × Unit)) := by
  apply crossings_injOn_of_isFoolingSet xorMachine_decides
    (f := fun _ _ : Unit => false) (z := false) (S := {((), ())})
    (by simp [Communication.IsFoolingSet]) (fun _ => []) [] (fun _ => [])
    (by intro _ _; change False ↔ false = true; decide) (m := 0) (fun _ _ => rfl) (i := 0) (by simp)

example : ([] : List Bool) ∈ Cslib.Language.copy Bool ∧
    [false, true, false, true] ∈ Cslib.Language.copy Bool ∧
    [false] ∉ Cslib.Language.copy Bool ∧
    [false, true, true, false] ∉ Cslib.Language.copy Bool := by
  refine ⟨⟨[], rfl⟩, ⟨[false, true], rfl⟩, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hlen := congrArg List.length hx
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  · change [false, true] ++ [true, false] ∉ Cslib.Language.copy Bool
    rw [Cslib.Language.append_mem_copy_iff (by decide)]
    decide

end FoolingSetAndCopy

section InnerProduct

open Cslib Cslib.Turing SingleTapeTM Matrix

-- Unmarked binary inner-product language boundaries & average count.
example :
    ([] : List Bool) ∉ Cslib.Language.innerProduct ∧
    [true, true] ∈ Cslib.Language.innerProduct ∧
    [true, false] ∉ Cslib.Language.innerProduct ∧
    [true, true, true] ∉ Cslib.Language.innerProduct ∧
    [true, true, true, true] ∉ Cslib.Language.innerProduct ∧
    [true, false, true, false] ∈ Cslib.Language.innerProduct ∧
    [true, false, false, true] ∉ Cslib.Language.innerProduct ∧
    [true] ++ List.replicate 3 false ++ ([true] ++ List.replicate 3 false) ∈
      Cslib.Language.innerProduct ∧
    List.replicate 3 false ++ List.replicate 3 false ∉ Cslib.Language.innerProduct := by
  decide

example : (∑ p : BitString 2 × BitString 2, if p.1 ⬝ᵥ p.2 then (1 : ℕ) else 0) = 6 := by
  decide +kernel

private def alwaysYes : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ _ := (⟨true, none⟩, none)

-- Individual native halting times rule out `alwaysYes` under any global clock `T`.
example (T : ℕ → ℕ) :
    ¬ alwaysYes.DecidesByHeadInTime id Cslib.Language.innerProduct true T := by
  intro hdec
  have hd : Nat.clog 2 (Fintype.card alwaysYes.State + 2) = 2 := by decide
  have hlarge (n : ℕ) (hn : 12 ≤ n) : (2 * n) ^ 2 ≤ 128 := by
    have h := innerProduct_average_lower_bound hdec (n := n) (by rw [hd]; exact hn)
      (fun _ => 1) (fun _ => rfl)
    rw [hd] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one, ← pow_add, ← two_mul] at h
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ (2 * n)) ?_ (by positivity)
    simpa only [show 64 * 2 = 128 from rfl, Nat.mul_comm] using h
  have h := hlarge 12 le_rfl
  norm_num at h

end InnerProduct

end CslibFrontierTests.SingleTapeCrossing
