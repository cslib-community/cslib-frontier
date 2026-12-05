/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.HORS.Concrete
public import CslibFrontier.Crypto.Protocols.LogUp.Concrete
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Security and Boundary Tests for HORS and LogUp

End-to-end instantiations and genuine non-vacuity boundary refutations for
`CslibFrontier/Crypto/Primitives/HORS/Concrete.lean` and
`CslibFrontier/Crypto/Protocols/LogUp/Concrete.lean`:

1. **HORS concrete subset resilience and revealed-key unforgeability:**
   - With-replacement single-target `(4 / 16) ^ 2 = 1 / 16` and `q = 3`-attempt `3 / 16` bounds;
   - Without-replacement single-target `Nat.choose 4 2 / Nat.choose 16 2 = 6 / 120` and `q = 3`
     multi-attempt `18 / 120` bounds;
   - End-to-end injective-key `horsSubsetForgeryGame` unforgeability (`(4 / 8) ^ 2 = 1 / 4`) over
     `ZMod 11` with `fAff x = 2 * x + 1`;
   - Non-vacuity boundary refutations for saturated budget (`r * k = t = 4`), `k = 0`, and a
     `r = 0` constant-map key collision in `horsVerifyForgeryGame`.
2. **Grand-product and LogUp concrete soundness, completeness, and boundaries:**
   - Grand-product `0`-error completeness on equal multisets `([2, 5, 2, 7], [7, 2, 5, 2])` and
     `(3 / 11) ^ 3 = 27 / 1331` concrete soundness on distinct multisets `([1, 2, 2], [1, 1, 2])`;
   - LogUp `0`-error pole-unconstrained completeness, `2 * (3 / 11) = 6 / 11` pole-avoiding
     completeness, `(3 / 11) ^ 2 = 9 / 121` concrete soundness on invalid witness `[2, 9]`, and
     non-vacuous asymptotic `Game.Indistinguishable` recovery as repetition count grows (`k n = n`);
   - Boundary refutations for `deg ≥ |F|` over `ZMod 2`, characteristic wraparound `f.length = 3`
     over `ZMod 3`, `0⁻¹ = 0` pole collision `f = [0], t = []`, and `k = 0`.
-/

namespace CslibFrontierTests.Crypto.ConcretePqSigsLogUp

open Cslib.Crypto Cslib.Crypto.HORS Cslib.Crypto.Protocols.LogUp Cslib.Probability
open scoped NNReal

public section

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

section HORSTests

private def horsF (x : ZMod 11) : ZMod 11 := 2 * x + 1

private def horsSk8 : Fin 8 → ZMod 11 := fun i => (i.val : ZMod 11) + 1

private def horsH16 : Fin 4 → Fin 2 → Fin 16
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![1, 2]
  | 3 => ![2, 4]

private def horsH4Exhaust : Fin 3 → Fin 2 → Fin 4
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![3, 0]

/-- Concrete with-replacement `q = 3` and single-target HORS subset-resilience bounds for
`t = 16, k = 2, r = 2`. -/
example {Resource : Type*}
    {Within : ℕ → Resource → (∀ _ : ℕ, PMF (Fin 2 → Fin 4)) → Prop} :
    Game.SuccWithin (horsTupleSubsetGame (fun _ => 2) (fun _ => 16) (fun _ => 2) (fun _ => horsH16))
        Within (fun _ _ => (1 / 16 : ℝ≥0)) ∧
      Game.SuccWithin
          (horsTupleMultiQueryGame (fun _ => 2) (fun _ => 16) (fun _ => 2) (fun _ => 3)
            (fun _ => horsH16))
          Within (fun _ _ => (3 / 16 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · refine (succWithin_horsTupleSubsetGame (Resource := Resource) (fun _ => 2) (fun _ => 16)
      (fun _ => 2) (fun _ => horsH16) (Within := Within)).mono fun _ _ => ?_
    norm_num
  · refine (succWithin_horsTupleMultiQueryGame (Resource := Resource) (fun _ => 2) (fun _ => 16)
      (fun _ => 2) (fun _ => 3) (fun _ => horsH16) (Within := Within)).mono fun _ _ => ?_
    norm_num

/-- Concrete without-replacement HORS powerset bounds (`6 / 120` single draw, `18 / 120` for
`q = 3` draws) at `t = 16, k = 2, r = 2`. -/
example {Resource : Type*}
    {Within : ℕ → Resource → (∀ _ : ℕ, PMF (Fin 2 → Fin 4)) → Prop} :
    Game.SuccWithin
        (horsPowersetSubsetGame (fun _ => 2) (fun _ => 16) (fun _ => 2) (fun _ => by decide)
          (fun _ => horsH16))
        Within (fun _ _ => (6 / 120 : ℝ≥0)) ∧
      Game.SuccWithin
        (horsPowersetMultiQueryGame (fun _ => 2) (fun _ => 16) (fun _ => 2) (fun _ => 3)
          (fun _ => by decide) (fun _ => horsH16))
        Within (fun _ _ => (18 / 120 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · refine (succWithin_horsPowersetSubsetGame (Resource := Resource) (fun _ => 2) (fun _ => 16)
        (fun _ => 2) (fun _ => by decide) (fun _ => horsH16) (Within := Within)).mono
        fun _ _ => ?_
    rw [show Nat.choose 4 2 = 6 by decide, show Nat.choose 16 2 = 120 by decide]
    norm_num
  · refine (succWithin_horsPowersetMultiQueryGame (Resource := Resource) (fun _ => 2)
        (fun _ => 16) (fun _ => 2) (fun _ => 3) (fun _ => by decide) (fun _ => horsH16)
        (Within := Within)).mono fun _ _ => ?_
    rw [show Nat.choose 4 2 = 6 by decide, show Nat.choose 16 2 = 120 by decide]
    norm_num

/-- End-to-end concrete `horsSubsetForgeryGame` unforgeability (`(4 / 8) ^ 2 = 1 / 4`) under the
injective key map `pkGen horsF horsSk8` over `ZMod 11`. -/
example {Resource : Type*}
    {Within : ℕ → Resource → ((∀ _ : ℕ, PMF (Fin 2 → Fin 4)) ×
      (∀ _ : ℕ, (Fin 2 → Fin 4) → (Fin 2 → Fin 8) → PMF (Fin 2 → ZMod 11))) → Prop} :
    Game.SuccWithin
      (horsSubsetForgeryGame (fun _ => 2) (fun _ => 8) (fun _ => 2) (fun _ => horsF)
        (fun _ => horsSk8) (fun _ m i => ⟨(horsH16 m i).val % 8, Nat.mod_lt _ (by decide)⟩)
        (fun _ => 3))
      Within (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hpk : Function.Injective (pkGen horsF horsSk8) := by
    have hfin : ∀ a b : Fin 8, pkGen horsF horsSk8 a = pkGen horsF horsSk8 b → a.val = b.val := by
      decide
    exact fun a b hab => Fin.ext (hfin a b hab)
  refine (succWithin_horsSubsetForgeryGame (Resource := Resource) (fun _ => 2) (fun _ => 8)
    (fun _ => 2) (fun _ => horsF) (fun _ => horsSk8) (fun _ => hpk)
    (fun _ m i => ⟨(horsH16 m i).val % 8, Nat.mod_lt _ (by decide)⟩)
    (fun _ => 3) (Within := Within)).mono fun _ _ => ?_
  norm_num

/-- Local unconstrained HORS `verify` forgery game used purely to witness failure at `r = 0` when
the one-way map `f` has key collisions (without exporting a broken game in the library). -/
private noncomputable def horsVerifyForgeryGame {M SK PK : ℕ → Type} [∀ n, DecidableEq (M n)]
    [∀ n, DecidableEq (PK n)] (r t k : ℕ → ℕ) [∀ n, NeZero (t n)]
    (f : ∀ n, SK n → PK n) (sk : ∀ n, Fin (t n) → SK n)
    (H : ∀ n, M n → Fin (k n) → Fin (t n)) (mStar : ∀ n, M n)
    (A : (∀ n, PMF (Fin (r n) → M n)) ×
      (∀ n, (Fin (r n) → M n) → (Fin (k n) → Fin (t n)) → PMF (Fin (k n) → SK n)))
    (n : ℕ) : Game :=
  let (chooseMsgs, forgeSig) := A
  (chooseMsgs n).bind fun msgs =>
    (PMF.uniformOfFintype (Fin (k n) → Fin (t n))).bind fun hStar =>
      (forgeSig n msgs hStar).map fun σ =>
        decide (verify (f n) (pkGen (f n) (sk n)) (Function.update (H n) (mStar n) hStar)
          (mStar n) σ)

/-- Boundary refutations for HORS: saturated budget `r * k = t = 4`, `k = 0`, and `r = 0` constant
map key collision in `horsVerifyForgeryGame`. -/
example :
    ¬ Game.SuccWithin
        (horsTupleSubsetGame (fun _ => 2) (fun _ => 4) (fun _ => 2) (fun _ => horsH4Exhaust))
        (fun _ _ A => A 0 = PMF.pure ![0, 1]) (fun _ (_ : Unit) => (99 / 100 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (horsTupleSubsetGame (M := fun _ => Fin 3) (fun _ => 2) (fun _ => 4) (fun _ => 0)
          (fun _ _ => Fin.elim0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (horsVerifyForgeryGame (fun _ => 0) (fun _ => 4) (fun _ => 2)
          (fun _ _ => (0 : ZMod 11)) (fun _ _ => (1 : ZMod 11))
          (fun _ _ _ => 0) (fun _ => 0))
        (fun _ (_ : Unit) A => A.2 0 = fun _ _ => PMF.pure (fun _ => 0))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_succWithin_horsTupleSubsetGame_of_cover (fun _ => 2) (fun _ => 4) (fun _ => 2)
      (fun _ => horsH4Exhaust) _ _ (n₀ := 0) (r₀ := ()) (![0, 1] : Fin 2 → Fin 3) (by decide)
      (fun _ => PMF.pure ![0, 1]) rfl rfl (by norm_num)
  · exact not_succWithin_horsTupleSubsetGame_zero (M := fun _ => Fin 3) (fun _ => 2) (fun _ => 4)
      (fun _ => 0) (fun _ _ => Fin.elim0) _ _ (n₀ := 0) (r₀ := ()) rfl
      (fun _ => PMF.pure ![(0 : Fin 3), 0]) trivial (by norm_num)
  · intro hsucc
    have h1 : Game.succProbability (horsVerifyForgeryGame (fun _ => 0) (fun _ => 4) (fun _ => 2)
        (fun _ _ => (0 : ZMod 11)) (fun _ _ => (1 : ZMod 11)) (fun _ _ _ => 0) (fun _ => 0)
        ⟨fun _ => PMF.pure Fin.elim0, fun _ _ _ => PMF.pure (fun _ => 0)⟩ 0) = 1 := by
      simp [Game.succProbability, horsVerifyForgeryGame, verify, pkGen]
    have hle := hsucc 0 () ⟨fun _ => PMF.pure Fin.elim0, fun _ _ _ => PMF.pure (fun _ => 0)⟩ rfl
    rw [h1] at hle
    exact absurd hle (by norm_num)

end HORSTests

section LogUpTests

/-- Concrete grand-product completeness (`0` error on permuted multisets) and `3`-challenge
soundness (`(3 / 11) ^ 3 = 27 / 1331` on distinct multisets) over `ZMod 11`. -/
example :
    Game.IndistinguishableWithin
        (grandProdVerifyGame (F := fun _ => ZMod 11) (fun _ => 3))
        (fun _ _ => PMF.pure true)
        (fun _ (_ : Unit) P => ∀ n, P.chooseLists n =
          PMF.pure ([2, 5, 2, 7], [7, 2, 5, 2]))
        (fun _ _ => 0) ∧
      Game.SuccWithin
        (grandProdVerifyGame (F := fun _ => ZMod 11) (fun _ => 3))
        (fun _ (_ : Unit) P => ∀ n, P.chooseLists n =
          PMF.pure ([1, 2, 2], [1, 1, 2]))
        (fun _ _ => (27 / 1331 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · refine indistinguishableWithin_grandProdVerifyGame_valid (fun _ => 3) fun n _ P hP a b hab => ?_
    rw [hP n, PMF.mem_support_pure_iff] at hab
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    decide
  · refine (succWithin_grandProdVerifyGame (fun _ => 3) (fun _ (_ : Unit) => 3)
      fun n _ P hP a b hab => ?_).mono fun _ _ => ?_
    · rw [hP n, PMF.mem_support_pure_iff] at hab
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      decide
    · rw [ZMod.card]
      norm_num

/-- Concrete LogUp completeness (`0` error in `logUpEvalGame`, `6 / 11` in `logUpVerifyGame`),
concrete `2`-challenge soundness (`(3 / 11) ^ 2 = 9 / 121`), and non-vacuous asymptotic recovery
over `ZMod 11` with `k n = n`. -/
example :
    Game.IndistinguishableWithin
        (logUpEvalGame (fun _ => 11) (fun _ => 2))
        (fun _ _ => PMF.pure true)
        (fun _ (_ : Unit) P => ∀ n, P.chooseWitness n =
          PMF.pure ⟨[2, 5, 7], [2, 5, 2, 7], ![2, 1, 1]⟩)
        (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (logUpVerifyGame (fun _ => 11) (fun _ => 2))
        (fun _ _ => PMF.pure true)
        (fun _ (_ : Unit) P => ∀ n, P.chooseWitness n =
          PMF.pure ⟨[2, 5, 7], [2, 5, 2, 7], ![2, 1, 1]⟩)
        (fun _ _ => (6 / 11 : ℝ≥0)) ∧
      Game.SuccWithin
        (logUpVerifyGame (fun _ => 11) (fun _ => 2))
        (fun _ (_ : Unit) P => ∀ n, P.chooseWitness n =
          PMF.pure ⟨[2, 5, 7], [2, 9], ![1, 0, 0]⟩)
        (fun _ _ => (9 / 121 : ℝ≥0)) ∧
      Game.Indistinguishable
        (logUpVerifyGame (fun _ => 11) id)
        (fun _ _ => PMF.pure false)
        (fun P => ∀ n, P.chooseWitness n = PMF.pure ⟨[2, 5, 7], [2, 9], ![1, 0, 0]⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine indistinguishableWithin_logUpEvalGame_valid (fun _ => 11) (fun _ => 2)
      fun n _ P hP t f m hm => ?_
    rw [hP n, PMF.mem_support_pure_iff] at hm
    cases hm
    refine ⟨by decide, by decide, fun j => ?_⟩
    fin_cases j <;> rfl
  · refine (indistinguishableWithin_logUpVerifyGame_valid (fun _ => 11) (fun _ => 2)
      (fun _ (_ : Unit) => 3) fun n _ P hP t f m hm => ?_).mono fun _ _ => ?_
    · rw [hP n, PMF.mem_support_pure_iff] at hm
      cases hm
      refine ⟨by decide, by decide, (fun j => by fin_cases j <;> rfl), by decide⟩
    · norm_num
  · refine (succWithin_logUpVerifyGame (fun _ => 11) (fun _ => 2) (fun _ (_ : Unit) => 3)
      fun n _ P hP t f m hm => ?_).mono fun _ _ => ?_
    · rw [hP n, PMF.mem_support_pure_iff] at hm
      cases hm
      refine ⟨by decide, by decide, (fun j => by fin_cases j <;> decide +revert),
        Or.inl ⟨9, by decide, by decide⟩, by decide⟩
    · norm_num
  · refine indistinguishable_logUpVerifyGame (fun _ => 11) id
      (Within := fun _ (_ : Unit) P =>
        ∀ n, P.chooseWitness n = PMF.pure ⟨[2, 5, 7], [2, 9], ![1, 0, 0]⟩)
      (fun _ _ => 3) (fun _ => True)
      (fun n _ P hP t f m hm => by
        rw [hP n, PMF.mem_support_pure_iff] at hm
        cases hm
        exact ⟨by decide, by decide, (fun j => by fin_cases j <;> decide +revert),
          Or.inl ⟨9, by decide, by decide⟩, by decide⟩)
      (fun P hP => ⟨fun _ => (), trivial, fun _ => hP⟩)
      (fun _ _ => ⟨3 / 11, by norm_num, fun _ => by norm_num⟩)
      (fun _ => le_rfl)

/-- Boundary refutations for grand-product (`deg ≥ |F|` over `ZMod 2`) and LogUp (characteristic
wraparound `f.length = 3` over `ZMod 3`, `0⁻¹ = 0` pole collision, and `k = 0`). -/
example :
    ¬ Game.SuccWithin
        (grandProdVerifyGame (F := fun _ => ZMod 2) (fun _ => 4))
        (fun _ (_ : Unit) P => P.chooseLists 0 = PMF.pure ([0, 1], [0, 1, 0, 1]))
        (fun _ _ => (9 / 10 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (logUpVerifyGame (fun _ => 3) (fun _ => 2))
        (fun _ (_ : Unit) P => P.chooseWitness 0 =
          PMF.pure ⟨[], List.replicate 3 (1 : ZMod 3), Fin.elim0⟩)
        (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (logUpEvalGame (fun _ => 11) (fun _ => 1))
        (fun _ (_ : Unit) P => P.chooseWitness 0 = PMF.pure ⟨[], [(0 : ZMod 11)], Fin.elim0⟩)
        (fun _ _ => (0 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (logUpVerifyGame (fun _ => 11) (fun _ => 0))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_succWithin_grandProdVerifyGame_of_card_le (fun _ => 4) _ _ (n₀ := 0) (r₀ := ())
      ⟨fun _ => PMF.pure ([0, 1], [0, 1, 0, 1])⟩ rfl rfl (by norm_num)
  · refine not_succWithin_logUpVerifyGame_of_charWraparound (fun _ => 3) (fun _ => 2) _ _
      (n₀ := 0) (r₀ := ())
      ⟨fun _ => PMF.pure ⟨[], List.replicate 3 (1 : ZMod 3), Fin.elim0⟩⟩ rfl rfl ?_
    norm_num
  · refine not_succWithin_logUpEvalGame_of_pole (fun _ => 11) (fun _ => 1) _ _
      (n₀ := 0) (r₀ := ()) rfl
      ⟨fun _ => PMF.pure ⟨[], [(0 : ZMod 11)], Fin.elim0⟩⟩ rfl rfl ?_
    norm_num
  · exact not_succWithin_logUpVerifyGame_zero (fun _ => 11) (fun _ => 0) _ _
      (n₀ := 0) (r₀ := ()) rfl
      ⟨fun _ => PMF.pure ⟨[], [], Fin.elim0⟩⟩ trivial (by norm_num)

end LogUpTests

end

end CslibFrontierTests.Crypto.ConcretePqSigsLogUp
