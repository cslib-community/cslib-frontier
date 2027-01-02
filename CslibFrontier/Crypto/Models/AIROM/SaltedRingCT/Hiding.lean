/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Defs
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Exact Pedersen Amount Hiding for Salted RingCT

Proves exact information-theoretic hiding (`Game.advantage = 0`) for both single Pedersen amount
commitments (`pedersenHidingGame`) and `k`-output RingCT commitment vectors
(`ringCTAmountHidingGame`) against arbitrary (computationally unbounded) distinguishers whenever
the blinding base `h` is nonzero in a prime-order additive `ZMod q`-module `G` with `|G| = q`.

Also proves matching sharpness witnesses at `h = 0`, where a distinguisher testing `c != 0`
achieves exact advantage `1`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRingCT.pedersenHidingGame`: single-amount Pedersen hiding game.
* `Cslib.Crypto.AIROM.SaltedRingCT.ringCTAmountHidingGame`: `k`-output transaction amount hiding
  game.

## Main results

* `Cslib.Crypto.AIROM.SaltedRingCT.advantage_pedersenHidingGame_eq_zero`: exact single-amount
  hiding (`= 0`) for `h != 0`.
* `Cslib.Crypto.AIROM.SaltedRingCT.advantage_ringCTAmountHidingGame_eq_zero`: exact `k`-output
  amount hiding (`= 0`) for `h != 0`.
* `Cslib.Crypto.AIROM.SaltedRingCT.advantage_pedersenHidingGame_zero_eq_one`,
  `Cslib.Crypto.AIROM.SaltedRingCT.advantage_ringCTAmountHidingGame_zero_eq_one`: sharpness
  witnesses (`= 1`) when `h = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability
open scoped Probability

section Hiding

variable {q k : ℕ} {G : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]

private theorem bijective_pedersenCommit_of_ne_zero [Fintype G] (hCard : Fintype.card G = q)
    (g : G) {h : G} (hh : h ≠ 0) (v : ZMod q) :
    Function.Bijective (fun r : ZMod q => pedersenCommit g h v r) := by
  have hinj : Function.Injective (fun r : ZMod q => pedersenCommit g h v r) := fun _ _ heq =>
    smul_injective_of_ne_zero hh (add_left_cancel heq)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hCard]⟩

private theorem pedersenCommit_uniform_eq_uniform [Fintype G] (hCard : Fintype.card G = q)
    (g : G) {h : G} (hh : h ≠ 0) (v : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => pedersenCommit g h v r) =
      PMF.uniformOfFintype G :=
  Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.ofBijective _ (bijective_pedersenCommit_of_ne_zero hCard g hh v))

private theorem pedersenCommit_vec_uniform_eq_uniform [Fintype G] (hCard : Fintype.card G = q)
    (g : G) {h : G} (hh : h ≠ 0) (v : Fin k → ZMod q) :
    (PMF.uniformOfFintype (Fin k → ZMod q)).map
      (fun r j => pedersenCommit g h (v j) (r j)) =
      PMF.uniformOfFintype (Fin k → G) := by
  let e : Fin k → (ZMod q ≃ G) := fun j =>
    Equiv.ofBijective _ (bijective_pedersenCommit_of_ne_zero hCard g hh (v j))
  exact Probability.PMF.uniformOfFintype_map_equiv (Equiv.piCongrRight e)

/-- Single-amount Pedersen hiding game: samples a uniform blinding scalar `r` in `ZMod q` and
feeds `pedersenCommit g h v r` to distinguisher `D`. -/
@[expose] public noncomputable def pedersenHidingGame (g h : G) (v : ZMod q)
    (D : G → ProbComp Bool) : Game :=
  ProbComp.eval do
    let r ← $ᵗ ZMod q
    D (pedersenCommit g h v r)

/-- Exact single-amount Pedersen hiding: when `|G| = q` and `h != 0`, every distinguisher `D` has
advantage `0` between any two amounts `v0` and `v1`. -/
public theorem advantage_pedersenHidingGame_eq_zero [Fintype G] (hCard : Fintype.card G = q)
    (g : G) {h : G} (hh : h ≠ 0) (v₀ v₁ : ZMod q) (D : G → ProbComp Bool) :
    Game.advantage (pedersenHidingGame g h v₀ D) (pedersenHidingGame g h v₁ D) = 0 := by
  have heq (v : ZMod q) : pedersenHidingGame g h v D =
      (PMF.uniformOfFintype G).bind fun c => ProbComp.eval (D c) := by
    rw [← pedersenCommit_uniform_eq_uniform hCard g hh v, PMF.bind_map]
    simp [pedersenHidingGame, ProbComp.eval_bind, ProbComp.eval_uniform, Function.comp_def]
  rw [heq v₀, heq v₁, Game.advantage_self]

/-- Multi-output RingCT Pedersen amount hiding game: samples independent uniform blinding scalars
`r : Fin k -> ZMod q` and feeds the output commitments `fun j => pedersenCommit g h (v j) (r j)`
to distinguisher `D`. -/
@[expose] public noncomputable def ringCTAmountHidingGame (g h : G) (v : Fin k → ZMod q)
    (D : (Fin k → G) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let r ← $ᵗ (Fin k → ZMod q)
    D (fun j => pedersenCommit g h (v j) (r j))

/-- Exact `k`-output RingCT amount hiding: when `|G| = q` and `h != 0`, every distinguisher `D`
has advantage `0` between any two amount vectors `v0` and `v1`. -/
public theorem advantage_ringCTAmountHidingGame_eq_zero [Fintype G] (hCard : Fintype.card G = q)
    (g : G) {h : G} (hh : h ≠ 0) (v₀ v₁ : Fin k → ZMod q) (D : (Fin k → G) → ProbComp Bool) :
    Game.advantage (ringCTAmountHidingGame g h v₀ D) (ringCTAmountHidingGame g h v₁ D) = 0 := by
  have heq (v : Fin k → ZMod q) : ringCTAmountHidingGame g h v D =
      (PMF.uniformOfFintype (Fin k → G)).bind fun cs => ProbComp.eval (D cs) := by
    rw [← pedersenCommit_vec_uniform_eq_uniform hCard g hh v, PMF.bind_map]
    simp [ringCTAmountHidingGame, ProbComp.eval_bind, ProbComp.eval_uniform, Function.comp_def]
  rw [heq v₀, heq v₁, Game.advantage_self]

/-- Sharpness witness for `pedersenHidingGame`: when `h = 0` and `g != 0`, testing `c != 0`
distinguishes `v0 = 0` from `v1 = 1` with exact advantage `1`. -/
public theorem advantage_pedersenHidingGame_zero_eq_one [DecidableEq G] {g : G} (hg : g ≠ 0) :
    Game.advantage
      (pedersenHidingGame g (0 : G) (0 : ZMod q) (fun c => pure (decide (c ≠ 0))))
      (pedersenHidingGame g (0 : G) (1 : ZMod q) (fun c => pure (decide (c ≠ 0)))) = 1 := by
  have h0 : pedersenHidingGame g (0 : G) (0 : ZMod q) (fun c => pure (decide (c ≠ 0))) =
      PMF.pure false := by
    simp only [pedersenHidingGame, pedersenCommit, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, zero_smul, smul_zero, add_zero, ne_eq, not_true_eq_false, decide_false]
    exact PMF.bind_const _ _
  have h1 : pedersenHidingGame g (0 : G) (1 : ZMod q) (fun c => pure (decide (c ≠ 0))) =
      PMF.pure true := by
    simp only [pedersenHidingGame, pedersenCommit, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, one_smul, smul_zero, add_zero, hg, ne_eq, not_false_eq_true, decide_true]
    exact PMF.bind_const _ _
  rw [h0, h1]
  simp [Game.advantage, Game.succProbability]

/-- Sharpness witness for `ringCTAmountHidingGame`: when `h = 0`, `g != 0`, and `k >= 1`, testing
`cs 0 != 0` distinguishes the all-`0` vector from the all-`1` vector with exact advantage `1`. -/
public theorem advantage_ringCTAmountHidingGame_zero_eq_one [DecidableEq G] [NeZero k]
    {g : G} (hg : g ≠ 0) :
    Game.advantage
      (ringCTAmountHidingGame g (0 : G) (fun _ : Fin k => (0 : ZMod q))
        (fun cs => pure (decide (cs 0 ≠ 0))))
      (ringCTAmountHidingGame g (0 : G) (fun _ : Fin k => (1 : ZMod q))
        (fun cs => pure (decide (cs 0 ≠ 0)))) = 1 := by
  have h0 : ringCTAmountHidingGame g (0 : G) (fun _ : Fin k => (0 : ZMod q))
      (fun cs => pure (decide (cs 0 ≠ 0))) = PMF.pure false := by
    simp only [ringCTAmountHidingGame, pedersenCommit, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, zero_smul, smul_zero, add_zero, ne_eq, not_true_eq_false, decide_false]
    exact PMF.bind_const _ _
  have h1 : ringCTAmountHidingGame g (0 : G) (fun _ : Fin k => (1 : ZMod q))
      (fun cs => pure (decide (cs 0 ≠ 0))) = PMF.pure true := by
    simp only [ringCTAmountHidingGame, pedersenCommit, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, one_smul, smul_zero, add_zero, hg, ne_eq, not_false_eq_true, decide_true]
    exact PMF.bind_const _ _
  rw [h0, h1]
  simp [Game.advantage, Game.succProbability]

end Hiding

private theorem prime_17 : Nat.Prime 17 := by decide

private theorem two_ne_zero_mod_17 : (2 : ZMod 17) ≠ 0 := by decide

private example :
    haveI : Fact (Nat.Prime 17) := ⟨prime_17⟩
    Game.advantage
      (pedersenHidingGame (q := 17) (1 : ZMod 17) (2 : ZMod 17) 3
        (fun c => pure (decide (c = 5))))
      (pedersenHidingGame (q := 17) (1 : ZMod 17) (2 : ZMod 17) 7
        (fun c => pure (decide (c = 5)))) = 0 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  exact advantage_pedersenHidingGame_eq_zero (q := 17) (ZMod.card 17) 1 two_ne_zero_mod_17 3 7 _

private example :
    haveI : Fact (Nat.Prime 17) := ⟨prime_17⟩
    Game.advantage
      (pedersenHidingGame (q := 17) (1 : ZMod 17) (0 : ZMod 17) 0
        (fun c => pure (decide (c ≠ 0))))
      (pedersenHidingGame (q := 17) (1 : ZMod 17) (0 : ZMod 17) 1
        (fun c => pure (decide (c ≠ 0)))) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  exact advantage_pedersenHidingGame_zero_eq_one (q := 17) (by decide)

private example :
    haveI : Fact (Nat.Prime 17) := ⟨prime_17⟩
    Game.advantage
      (ringCTAmountHidingGame (q := 17) (1 : ZMod 17) (0 : ZMod 17)
        (fun _ : Fin 1 => (0 : ZMod 17)) (fun cs => pure (decide (cs 0 ≠ 0))))
      (ringCTAmountHidingGame (q := 17) (1 : ZMod 17) (0 : ZMod 17)
        (fun _ : Fin 1 => (1 : ZMod 17)) (fun cs => pure (decide (cs 0 ≠ 0)))) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  exact advantage_ringCTAmountHidingGame_zero_eq_one (q := 17) (by decide)

end Cslib.Crypto.AIROM.SaltedRingCT
