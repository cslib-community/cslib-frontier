/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Concrete

/-!
# Concrete tests for PointchevalSandersSig

Finite non-trivial `ZMod 5` and `ZMod 2` witness tests exercising `psScheme_correct`, `0`-error
re-randomization unlinkability and commitment hiding (`Game.IndistinguishableWithin`), `1`-query
EUF/SUF separation (`psRerandSufForger`), `0`-query degenerate-pairing break (`psZeroPairForger`
with `pair ≠ 0` yet `pair g₁ g₂ = 0`), and `q = 2` EUF/SUF equality
(`psSufCmaGame_eq_psEufCmaGame_of_q_eq_two`) from
`CslibFrontier.Crypto.Computational.PointchevalSandersSig.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePointchevalSandersSig

open Cslib
open Cslib.Crypto
open Cslib.Crypto.PointchevalSandersSig
open Cslib.Probability
open scoped NNReal

private def psParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  g₂ := 1
  pair := LinearMap.mul (ZMod q) (ZMod q)

private def psDegenerateParams (q : ℕ) : Params q (ZMod q) (ZMod q) (ZMod q) where
  g₂ := 0
  pair := LinearMap.mul (ZMod q) (ZMod q)

private def boundedSingletonWithin {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type} (qMax : ℕ)
    (F₀ : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) :
    ℕ → Unit →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop :=
  fun n _ A => A = F₀ ∧ ∀ pk, (A n pk).IsQueryBounded qMax

private theorem ps5_nd (a : ZMod 5) (ha : (psParams 5).pair a (psParams 5).g₂ = 0) : a = 0 := by
  dsimp [psParams] at ha
  simpa using ha

private theorem ps5_gen (a : ZMod 5) : ∃ u : ZMod 5, a = u • (1 : ZMod 5) :=
  ⟨a, by simp⟩

private theorem ps2_nd (a : ZMod 2) (ha : (psParams 2).pair a (psParams 2).g₂ = 0) : a = 0 := by
  dsimp [psParams] at ha
  simpa using ha

/-- Primality witness for `ZMod 5` test fixtures. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality witness for `ZMod 2` test fixtures. -/
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem half_lt_one_nnreal : (1 / 2 : ℝ≥0) < 1 := by
  rw [div_lt_one zero_lt_two]
  exact one_lt_two

private theorem ps_scheme_correct_zmod5 :
    (psScheme (r := 1)
      (⟨(1 : ZMod 5), LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5))
      1).Correct :=
  psScheme_correct (psParams 5) (by decide)

private theorem ps_rerand_unlinkability_zmod5 :
    Game.IndistinguishableWithin
      (psRerandUnlinkabilityGame (q := fun _ => 5) (G₁ := fun _ => ZMod 5)
        (fun _ => ⟨(1 : ZMod 5), (0 : ZMod 5)⟩))
      (psRerandUnlinkabilityGame (q := fun _ => 5) (G₁ := fun _ => ZMod 5)
        (fun _ => ⟨(2 : ZMod 5), (0 : ZMod 5)⟩))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  psRerandUnlinkability_indistinguishableWithin (r := fun _ => 1)
    (fun _ => psParams 5) (fun _ => 1)
    (fun _ => ps5_nd) (fun _ => ps5_gen)
    (fun _ => ⟨0, 0⟩) (fun _ => 0)
    (fun _ => ⟨1, 0⟩) (fun _ => ⟨2, 0⟩)
    (fun _ => ⟨by decide, by simp [psParams, Params.publicKey]⟩)
    (fun _ => ⟨by decide, by simp [psParams, Params.publicKey]⟩) _

private theorem ps_commit_hiding_zmod5 :
    Game.IndistinguishableWithin
      (psCommitHidingGame (q := fun _ => 5) (r := fun _ => 1) (G₁ := fun _ => ZMod 5)
        (fun _ => 1) (fun _ => fun _ => 3) (fun _ => fun _ => 0))
      (psCommitHidingGame (q := fun _ => 5) (r := fun _ => 1) (G₁ := fun _ => ZMod 5)
        (fun _ => 1) (fun _ => fun _ => 3) (fun _ => fun _ => 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  psCommitHiding_indistinguishableWithin _ _ _ _ _

private theorem ps_euf_suf_separation_zmod5 :
    psEufCmaGame (q := fun _ => 5) (r := fun _ => 1)
      (fun _ => (⟨1, LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5)))
      (fun _ => 1) psRerandSufForger 0 = PMF.pure false ∧
    (∀ pk, (psRerandSufForger (q := fun _ => 5) (r := fun _ => 1)
      (G₁ := fun _ => ZMod 5) (G₂ := fun _ => ZMod 5) 0 pk).IsQueryBounded 1) ∧
    ¬ Game.SuccWithin
        (psSufCmaGame (q := fun _ => 5) (r := fun _ => 1)
          (fun _ => (⟨1, LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5)))
          (fun _ => 1))
        (boundedSingletonWithin 1 psRerandSufForger)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨psEufCmaGame_psRerandSufForger_eq_pure_false (fun _ => psParams 5) (fun _ => 1) 0,
   isQueryBounded_psRerandSufForger (q := fun _ => 5) (r := fun _ => 1)
     (G₁ := fun _ => ZMod 5) (G₂ := fun _ => ZMod 5) 0,
   not_psSufCma_succWithin_of_rerand (fun _ => psParams 5) (fun _ => 1)
     0 () (by decide) (by decide)
     ⟨rfl, isQueryBounded_psRerandSufForger (q := fun _ => 5) (r := fun _ => 1)
       (G₁ := fun _ => ZMod 5) (G₂ := fun _ => ZMod 5) 0⟩
     half_lt_one_nnreal⟩

private theorem ps_zero_pair_break_zmod5 :
    ¬ Game.SuccWithin
        (psEufCmaGame (q := fun _ => 5) (r := fun _ => 1)
          (fun _ => (⟨0, LinearMap.mul (ZMod 5) (ZMod 5)⟩ : Params 5 (ZMod 5) (ZMod 5) (ZMod 5)))
          (fun _ => 1))
        (boundedSingletonWithin 0 (psZeroPairForger (fun _ => (1 : ZMod 5))))
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_psEufCma_succWithin_of_zeroPair (fun _ => psDegenerateParams 5) (fun _ => 1)
    0 () (by simp [psDegenerateParams]) (by decide)
    ⟨rfl, isQueryBounded_psZeroPairForger (q := fun _ => 5) (r := fun _ => 1)
      (G₁ := fun _ => ZMod 5) (G₂ := fun _ => ZMod 5) (fun _ => 1) 0⟩
    half_lt_one_nnreal

private theorem ps_suf_eq_euf_zmod2 :
    psSufCmaGame (q := fun _ => 2) (r := fun _ => 1)
      (fun _ => (⟨1, LinearMap.mul (ZMod 2) (ZMod 2)⟩ : Params 2 (ZMod 2) (ZMod 2) (ZMod 2)))
      (fun _ => 1) =
    psEufCmaGame (q := fun _ => 2) (r := fun _ => 1)
      (fun _ => (⟨1, LinearMap.mul (ZMod 2) (ZMod 2)⟩ : Params 2 (ZMod 2) (ZMod 2) (ZMod 2)))
      (fun _ => 1) :=
  funext fun A => funext fun n => by
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact psSufCmaGame_eq_psEufCmaGame_of_q_eq_two (P := fun _ => psParams 2) (g₁ := fun _ => 1)
      rfl ps2_nd (fun a => ⟨a, by simp⟩) A

end CslibFrontierTests.Crypto.ConcretePointchevalSandersSig
