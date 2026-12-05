/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete marginal group-key uniformity for Burmester–Desmedt

This module packages `Cslib.Crypto.Protocols.BurmesterDesmedt.map_groupKey_update_uniform` from
`CslibFrontier/Crypto/Protocols/BurmesterDesmedt.lean` as a `0`-error concrete
`Game.IndistinguishableWithin` theorem over any resource predicate `Within`, together with explicit
non-vacuity refutations showing that both non-degeneracy conditions (`g ≠ 0` and
`r (h - 1) + r (h + 1) ≠ 0`) are necessary: when either vanishes (`n > 1`), `groupKeyUpdateDist`
collapses to a point mass and is broken with concrete advantage `1 - (Fintype.card G : ℝ≥0)⁻¹`.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdKeyRealGame`: marginal distribution of `groupKey`
  when party `h` resamples its secret uniformly in `ZMod q`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdKeyIdealGame`: uniform group-element ideal key game.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdKeyUpdate_indistinguishableWithin`: `0`-error concrete
  `Game.IndistinguishableWithin` marginal key uniformity under `r (h - 1) + r (h + 1) ≠ 0` and
  `g ≠ 0`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdKeyUpdate_not_indistinguishableWithin_of_slope_zero`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdKeyUpdate_not_indistinguishableWithin_zeroGen`:
  exact `1 - (Fintype.card G : ℝ≥0)⁻¹` non-vacuity refutations when the affine slope vanishes or
  `g = 0`.

## References

* M. Burmester and Y. Desmedt, *A Secure and Efficient Conference Key Distribution System*,
  EUROCRYPT 1994.
-/

public section

namespace Cslib.Crypto.Protocols.BurmesterDesmedt

open Cslib.Probability
open scoped ENNReal NNReal

variable {q n : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Marginal group-key game when party `h` resamples its secret uniformly over `ZMod q`. -/
@[expose] noncomputable def bdKeyRealGame [NeZero q] [NeZero n] (g : G) (r : ZMod n → ZMod q)
    (h : ZMod n) (adversary : ℕ → G → ProbComp Bool) (sec : ℕ) : Game :=
  Game.withSetup (groupKeyUpdateDist g r h) (adversary sec)

/-- Ideal uniform group-key game over `G`. -/
@[expose] noncomputable def bdKeyIdealGame [Fintype G] [Nonempty G]
    (adversary : ℕ → G → ProbComp Bool) (sec : ℕ) : Game :=
  Game.withSetup (PMF.uniformOfFintype G) (adversary sec)

/-- **Concrete marginal key uniformity for Burmester–Desmedt:** when `q` is prime,
`Fintype.card G = q`, `g ≠ 0`, `1 < n`, and `r (h - 1) + r (h + 1) ≠ 0`, resampling party `h`'s
share yields exact `0` concrete distinguishing advantage from `PMF.uniformOfFintype G` over every
resource predicate `Within`. -/
theorem bdKeyUpdate_indistinguishableWithin [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) [NeZero n] (hn : 1 < n)
    (r : ZMod n → ZMod q) (h : ZMod n) (hr : r (h - 1) + r (h + 1) ≠ 0)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → G → ProbComp Bool) → Prop} :
    Game.IndistinguishableWithin (bdKeyRealGame g r h) (bdKeyIdealGame (G := G)) Within
      fun _ _ => 0 := by
  intro sec res adversary _
  have : Nonempty G := ⟨0⟩
  simp only [bdKeyRealGame, bdKeyIdealGame,
    map_groupKey_update_uniform hcard hg hn r h hr, Game.advantage_self, le_refl]

private theorem groupKeyUpdateDist_eq_pure [NeZero q] [NeZero n] {g : G} {r : ZMod n → ZMod q}
    {h : ZMod n} {k₀ : G} (hk : ∀ s : ZMod q, groupKey g (Function.update r h s) = k₀) :
    groupKeyUpdateDist g r h = PMF.pure k₀ := by
  unfold groupKeyUpdateDist
  rw [show (fun s : ZMod q => groupKey g (Function.update r h s)) = Function.const (ZMod q) k₀
    from funext hk, PMF.map_const]

private theorem advantage_pointMass_vs_uniform [Fintype G] [Nonempty G] [DecidableEq G]
    [NeZero q] [NeZero n] {g : G} {r : ZMod n → ZMod q} {h : ZMod n} {k₀ : G}
    (hk : ∀ s : ZMod q, groupKey g (Function.update r h s) = k₀) (sec : ℕ) :
    Game.advantage
      (bdKeyRealGame g r h (fun _ x => pure (decide (x = k₀))) sec)
      (bdKeyIdealGame (G := G) (fun _ x => pure (decide (x = k₀))) sec) =
      1 - (Fintype.card G : ℝ≥0)⁻¹ := by
  have hreal : bdKeyRealGame g r h (fun _ x => pure (decide (x = k₀))) sec = PMF.pure true := by
    simp [bdKeyRealGame, Game.withSetup, groupKeyUpdateDist_eq_pure hk]
  have hideal :
      Game.succProbability (bdKeyIdealGame (G := G) (fun _ x => pure (decide (x = k₀))) sec) =
        (Fintype.card G : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, bdKeyIdealGame, Game.withSetup]
    simp only [ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero, tsum_ite_eq,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [← NNReal.coe_inj, Game.coe_advantage, hreal, hideal]
  simp only [Game.coe_succProbability, PMF.pure_apply, ite_true, ENNReal.toReal_one]
  have hle' : (Fintype.card G : ℝ≥0)⁻¹ ≤ 1 := by
    have hcard : (1 : ℝ≥0) ≤ Fintype.card G := by
      exact_mod_cast Fintype.card_pos (α := G)
    exact inv_le_one_of_one_le₀ hcard
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle')), NNReal.coe_sub hle', NNReal.coe_one]

/-- **Non-vacuity refutation (neighbor-cancel):** when `1 < n` and `r (h - 1) + r (h + 1) = 0`,
party `h`'s share drops out of `groupKey`, collapsing `groupKeyUpdateDist` to a constant and
refuting concrete uniformity below `1 - (Fintype.card G : ℝ≥0)⁻¹`. -/
theorem bdKeyUpdate_not_indistinguishableWithin_of_slope_zero [NeZero q] [NeZero n] (hn : 1 < n)
    [Fintype G] [Nonempty G] (g : G) (r : ZMod n → ZMod q) (h : ZMod n)
    (hr : r (h - 1) + r (h + 1) = 0) {Resource : Type*} {sec : ℕ} {res : Resource}
    {ε : ℕ → Resource → ℝ≥0} (hsmall : ε sec res < 1 - (Fintype.card G : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (bdKeyRealGame g r h) (bdKeyIdealGame (G := G))
        (fun _ _ _ => True) ε := by
  classical
  let k₀ : G := (∑ k ∈ Finset.univ \ {h, h - 1}, r k * r (k + 1)) • g
  have hk : ∀ s : ZMod q, groupKey g (Function.update r h s) = k₀ := fun s => by
    simp [k₀, groupKey_update_eq hn g r h s, hr]
  intro hind
  have hadv := hind sec res (fun _ x => pure (decide (x = k₀))) trivial
  rw [advantage_pointMass_vs_uniform hk sec] at hadv
  exact hsmall.not_ge hadv

/-- **Non-vacuity refutation (`g = 0`):** when `g = 0`, `groupKey` is identically `0`, refuting
concrete uniformity below `1 - (Fintype.card G : ℝ≥0)⁻¹`. -/
theorem bdKeyUpdate_not_indistinguishableWithin_zeroGen [NeZero q] [NeZero n]
    [Fintype G] [Nonempty G] (r : ZMod n → ZMod q) (h : ZMod n)
    {Resource : Type*} {sec : ℕ} {res : Resource} {ε : ℕ → Resource → ℝ≥0}
    (hsmall : ε sec res < 1 - (Fintype.card G : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (bdKeyRealGame (0 : G) r h) (bdKeyIdealGame (G := G))
        (fun _ _ _ => True) ε := by
  classical
  have hk : ∀ s : ZMod q, groupKey (0 : G) (Function.update r h s) = 0 := fun s => by
    simp [groupKey]
  intro hind
  have hadv := hind sec res (fun _ x => pure (decide (x = 0))) trivial
  rw [advantage_pointMass_vs_uniform hk sec] at hadv
  exact hsmall.not_ge hadv

end Cslib.Crypto.Protocols.BurmesterDesmedt
