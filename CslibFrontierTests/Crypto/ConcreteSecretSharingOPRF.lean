/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.OPRF.Concrete
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Concrete
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Concrete
import Mathlib.NumberTheory.LucasLehmer
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Tests of concrete Shamir privacy, Pedersen VSS hiding and binding, and OPRF input hiding

The Shamir and Pedersen tests run over `ZMod p` for a prime `p > 5`, with five parties, threshold
`2` and party `i` at the point `i + 1` (`params`), and are then read at `p = 7` and at the Mersenne
prime `p = 2 ^ 127 - 1`. For Pedersen VSS the group is the additive group of `ZMod p` with
generator `1`.

Every parameter is instantiated and no security hypothesis is assumed: the field, its primality (by
`decide` for `7`, by the Lucas–Lehmer test for `2 ^ 127 - 1`), the parties, the threshold, the
evaluation points with their injectivity, the group and the generator.

1. Shamir: the shares of two parties are indistinguishable with error `0`; the shares of three are
   not (`shamir_private`, `shamir_authorized_refuted`).
2. Pedersen hiding: the view of two parties is indistinguishable with error `1 / p`, and no smaller
   error holds, even for the empty coalition (`pedersen_hiding`, `pedersen_hiding_tight`).
3. Pedersen binding: a dealer that outputs a fixed equivocation, whatever the second base,
   succeeds with probability at most `1 / p` (`pedersen_binding_oblivious`). The discrete-logarithm
   bound that this uses is proved for the solvers that answer a fixed value (`dlog_oblivious`), not
   assumed. For the class of all dealers binding fails: in this group the identity function solves
   the discrete logarithm, and the dealer built from it equivocates with probability at least
   `1 - 1 / p` (`pedersen_binding_unrestricted_refuted`).

The additive group of `ZMod p` is not a group in which the discrete logarithm is hard, and these
tests do not suggest otherwise: they check the statements on explicit parameters.

The OPRF tests are over `ZMod 7` with generator `1`: the masked receiver message is
indistinguishable with error `0` for any two inputs, and the unmasked message is not.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSecretSharingOPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Parameters -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ^ 127 - 1` is prime, by the Lucas–Lehmer test. -/
local instance : Fact (Nat.Prime (2 ^ 127 - 1)) :=
  ⟨lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)⟩

/-- Threshold `2` among five parties over `ZMod p` for a prime `p > 5`, with party `i` at the
point `i + 1`. -/
private def params (p : ℕ) [Fact p.Prime] (hp : 5 < p) : Shamir.Params (ZMod p) (Fin 5) where
  threshold := 2
  threshold_lt_card := by simp
  point i := ((i.val + 1 : ℕ) : ZMod p)
  point_injective i j h := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)
  point_nonzero i := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- The Shamir shares of the coalition `I` for the secret `s`, under `params`. -/
private noncomputable abbrev shamirView (p : ℕ) [Fact p.Prime] (hp : 5 < p) (I : Finset (Fin 5))
    (s : ZMod p) : (ℕ → (I → ZMod p) → ProbComp Bool) → ℕ → Game :=
  Shamir.coalitionViewGame (F := fun _ => ZMod p) (Party := fun _ => Fin 5)
    (fun _ => params p hp) (fun _ => I) fun _ => s

/-- The Pedersen view of the coalition `I` for the secret `s`, under `params`, in the additive
group of `ZMod p` with generator `1`. -/
private noncomputable abbrev pedersenView (p : ℕ) [Fact p.Prime] (hp : 5 < p) (I : Finset (Fin 5))
    (s : ZMod p) :
    (ℕ → ZMod p → Shamir.Pedersen.Dealing (ZMod p) (ZMod p) I (params p hp).threshold →
      ProbComp Bool) → ℕ → Game :=
  Shamir.Pedersen.hidingGame (F := fun _ => ZMod p) (G := fun _ => ZMod p) (Party := fun _ => Fin 5)
    (fun _ => params p hp) (fun _ => 1) (fun _ => I) fun _ => s

/-- The discrete-logarithm experiment in the additive group of `ZMod p` with generator `1`. -/
private noncomputable abbrev dlogFamily (p : ℕ) [Fact p.Prime]
    (B : ℕ → ZMod p → ProbComp (ZMod p)) (κ : ℕ) : Game :=
  (dlExperiment p (1 : ZMod p) (B κ)).eval

/-- The Pedersen binding experiment under `params`, in the same group. -/
private noncomputable abbrev bindingFamily (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (A : ℕ → ZMod p →
      ProbComp (Shamir.Pedersen.Equivocation (ZMod p) (ZMod p) (Fin 5) (params p hp).threshold))
    (κ : ℕ) : Game :=
  (Shamir.Pedersen.bindingExperiment (params p hp) (1 : ZMod p) (A κ)).eval

/-! ### Shamir sharing -/

/-- Two of five parties, threshold `2`: error `0` for any two secrets. -/
private theorem shamir_private (p : ℕ) [Fact p.Prime] (hp : 5 < p) (s₀ s₁ : ZMod p) :
    Game.IndistinguishableWithin (shamirView p hp {0, 1} s₀) (shamirView p hp {0, 1} s₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  Shamir.coalitionView_indistinguishableWithin (F := fun _ => ZMod p) (Party := fun _ => Fin 5) _ _
    (fun _ => show ({0, 1} : Finset (Fin 5)).card ≤ 2 by decide) _ _ _

/-- Three of five parties, threshold `2`: error `0` fails between the secrets `0` and `1`. -/
private theorem shamir_authorized_refuted (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    ¬ Game.IndistinguishableWithin (shamirView p hp {0, 1, 2} 0) (shamirView p hp {0, 1, 2} 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := fun H =>
  not_le.mpr zero_lt_one ((Shamir.advantage_coalitionViewGame_reconstructTest
    (F := fun _ => ZMod p) (Party := fun _ => Fin 5) (fun _ => params p hp)
    (fun _ => {0, 1, 2}) (fun _ => 0) (fun _ => 1) 0
    (show 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card by decide) one_ne_zero).ge.trans
    (H 0 () _ trivial))

/-! ### Pedersen VSS: hiding -/

/-- Two of five parties: error `1 / p` for any two secrets. -/
private theorem pedersen_hiding (p : ℕ) [Fact p.Prime] (hp : 5 < p) (s₀ s₁ : ZMod p) :
    Game.IndistinguishableWithin (pedersenView p hp {0, 1} s₀) (pedersenView p hp {0, 1} s₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (p : ℝ≥0)⁻¹) :=
  (Shamir.Pedersen.hidingGame_indistinguishableWithin (F := fun _ => ZMod p)
    (G := fun _ => ZMod p) (Party := fun _ => Fin 5) (fun _ => params p hp) (fun _ => 1)
    (fun _ => {0, 1}) (fun _ => show ({0, 1} : Finset (Fin 5)).card ≤ 2 by decide)
    (fun _ => s₀) (fun _ => s₁) _).mono fun _ _ => by simp [ZMod.card]

/-- No error below `1 / p` holds between the secrets `0` and `1`, even for the empty coalition. -/
private theorem pedersen_hiding_tight (p : ℕ) [Fact p.Prime] (hp : 5 < p) {ε : ℝ≥0}
    (hε : ε < (p : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (pedersenView p hp ∅ 0) (pedersenView p hp ∅ 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := fun H => by
  have hadv := Shamir.Pedersen.advantage_hidingGame_zeroBaseTest (F := fun _ => ZMod p)
    (G := fun _ => ZMod p) (Party := fun _ => Fin 5) (fun _ => params p hp) (fun _ => 1)
    (fun _ => ∅) (fun _ => 0) (fun _ => 1) 0 one_ne_zero one_ne_zero
  rw [ZMod.card] at hadv
  exact not_le.mpr hε (hadv.ge.trans (H 0 () _ trivial))

/-! ### Pedersen VSS: binding -/

/-- A solver that answers a fixed `c`, whatever the instance, wins the discrete-logarithm
experiment with probability at most `1 / p`. -/
private theorem dlog_oblivious (p : ℕ) [Fact p.Prime] :
    Game.SuccWithin (dlogFamily p)
      (fun κ (_ : Unit) B => ∃ c, ∀ h, (B κ h).eval = PMF.pure c) (fun _ _ => (p : ℝ≥0)⁻¹) := by
  rintro κ _ B ⟨c, hc⟩
  refine le_of_eq ?_
  simp only [dlogFamily, dlExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, hc, PMF.pure_bind, Game.succProbability,
    Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  simp

/-- A dealer that outputs a fixed equivocation, whatever the second base, succeeds with
probability at most `1 / p`. Nothing is assumed: the discrete-logarithm bound is
`dlog_oblivious`. -/
private theorem pedersen_binding_oblivious (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    Game.SuccWithin (bindingFamily p hp)
      (fun κ (_ : Unit) A => ∃ e, ∀ h, (A κ h).eval = PMF.pure e) (fun _ _ => (p : ℝ≥0)⁻¹) := by
  rintro κ r A ⟨e, he⟩
  have hdl := dlog_oblivious p κ r (fun κ h => (fun e => e.dlog (params p hp)) <$> A κ h)
    ⟨e.dlog (params p hp), fun h => by simp [he]⟩
  exact (Shamir.Pedersen.succProbability_bindingExperiment_le (G := ZMod p) (g := 1)
    (params p hp) one_ne_zero (A κ)).trans hdl

/-- In the additive group of `ZMod p` with generator `1`, the identity function solves the
discrete logarithm. -/
private theorem dlAdvantage_pure (p : ℕ) [Fact p.Prime] : dlAdvantage p (1 : ZMod p) pure = 1 := by
  simp [dlAdvantage, dlExperiment, Experiment.succProbability, Game.succProbability]

/-- Binding fails for the class of all dealers and any error below `1 - 1 / p`: the dealer built
from the identity solver equivocates unless the second base is `0`. -/
private theorem pedersen_binding_unrestricted_refuted (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    {ε : ℝ≥0} (hε : ε + (p : ℝ≥0)⁻¹ < 1) :
    ¬ Game.SuccWithin (bindingFamily p hp) (fun _ (_ : Unit) _ => True) (fun _ _ => ε) :=
  fun H => not_le.mpr hε (((dlAdvantage_pure p).ge.trans
    (Shamir.Pedersen.dlAdvantage_le_bindingExperiment_add (params p hp) 1 pure)).trans
    (add_le_add (H 0 () (fun _ h => Shamir.Pedersen.equivocation (params p hp) <$> pure h)
      trivial) le_rfl))

/-! ### The instances `p = 7` and `p = 2 ^ 127 - 1` -/

example (s₀ s₁ : ZMod 7) :
    Game.IndistinguishableWithin (shamirView 7 (by decide) {0, 1} s₀)
      (shamirView 7 (by decide) {0, 1} s₁) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  shamir_private 7 _ s₀ s₁

example :
    ¬ Game.IndistinguishableWithin (shamirView 7 (by decide) {0, 1, 2} 0)
      (shamirView 7 (by decide) {0, 1, 2} 1) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  shamir_authorized_refuted 7 _

example (s₀ s₁ : ZMod 7) :
    Game.IndistinguishableWithin (pedersenView 7 (by decide) {0, 1} s₀)
      (pedersenView 7 (by decide) {0, 1} s₁) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using pedersen_hiding 7 (by decide) s₀ s₁

example :
    ¬ Game.IndistinguishableWithin (pedersenView 7 (by decide) ∅ 0)
      (pedersenView 7 (by decide) ∅ 1) (fun _ (_ : Unit) _ => True) (fun _ _ => (8 : ℝ≥0)⁻¹) :=
  pedersen_hiding_tight 7 _ (by norm_num)

example :
    Game.SuccWithin (bindingFamily 7 (by decide))
      (fun κ (_ : Unit) A => ∃ e, ∀ h, (A κ h).eval = PMF.pure e) (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using pedersen_binding_oblivious 7 (by decide)

example :
    ¬ Game.SuccWithin (bindingFamily 7 (by decide)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  pedersen_binding_unrestricted_refuted 7 _ (by norm_num)

example (s₀ s₁ : ZMod (2 ^ 127 - 1)) :
    Game.IndistinguishableWithin (shamirView (2 ^ 127 - 1) (by norm_num) {0, 1} s₀)
      (shamirView (2 ^ 127 - 1) (by norm_num) {0, 1} s₁) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  shamir_private _ _ s₀ s₁

example :
    ¬ Game.IndistinguishableWithin (shamirView (2 ^ 127 - 1) (by norm_num) {0, 1, 2} 0)
      (shamirView (2 ^ 127 - 1) (by norm_num) {0, 1, 2} 1) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  shamir_authorized_refuted _ _

example (s₀ s₁ : ZMod (2 ^ 127 - 1)) :
    Game.IndistinguishableWithin (pedersenView (2 ^ 127 - 1) (by norm_num) {0, 1} s₀)
      (pedersenView (2 ^ 127 - 1) (by norm_num) {0, 1} s₁) (fun _ (_ : Unit) _ => True)
      (fun _ _ => ((2 ^ 127 - 1 : ℕ) : ℝ≥0)⁻¹) :=
  pedersen_hiding _ _ s₀ s₁

example :
    ¬ Game.IndistinguishableWithin (pedersenView (2 ^ 127 - 1) (by norm_num) ∅ 0)
      (pedersenView (2 ^ 127 - 1) (by norm_num) ∅ 1) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  pedersen_hiding_tight _ _ (by norm_num)

example :
    Game.SuccWithin (bindingFamily (2 ^ 127 - 1) (by norm_num))
      (fun κ (_ : Unit) A => ∃ e, ∀ h, (A κ h).eval = PMF.pure e)
      (fun _ _ => ((2 ^ 127 - 1 : ℕ) : ℝ≥0)⁻¹) :=
  pedersen_binding_oblivious _ _

example :
    ¬ Game.SuccWithin (bindingFamily (2 ^ 127 - 1) (by norm_num)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  pedersen_binding_unrestricted_refuted _ _ (by norm_num)

/-! ### OPRF receiver message -/

/-- The masked message with generator `1`: error `0` for any two inputs. -/
example (h₀ h₁ : ZMod 7) :
    Game.IndistinguishableWithin
      (OPRF.maskedBlindGame (G := fun _ => ZMod 7) (q := fun _ => 7) (fun _ => 1) (fun _ => 1)
        fun _ => h₀)
      (OPRF.maskedBlindGame (G := fun _ => ZMod 7) (q := fun _ => 7) (fun _ => 1) (fun _ => 1)
        fun _ => h₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  OPRF.maskedBlind_indistinguishableWithin (G := fun _ => ZMod 7) (q := fun _ => 7) _
    (fun _ c => ⟨c, by simp⟩) _ _ _ _ _

/-- The unmasked message: error `0` fails between the inputs `0` and `1`. -/
example :
    ¬ Game.IndistinguishableWithin
      (OPRF.blindGame (G := fun _ => ZMod 7) (q := fun _ => 7) fun _ => 0)
      (OPRF.blindGame (G := fun _ => ZMod 7) (q := fun _ => 7) fun _ => 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := fun H =>
  not_le.mpr zero_lt_one ((OPRF.advantage_blindGame_zeroTest (G := fun _ => ZMod 7)
    (q := fun _ => 7) (fun _ => 1) 0 (by decide)).ge.trans (H 0 () OPRF.zeroTest trivial))

end CslibFrontierTests.Crypto.ConcreteSecretSharingOPRF
