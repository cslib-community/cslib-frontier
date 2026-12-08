/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Replacing injected noise by the output of a seeded generator

A side-channel countermeasure injects noise into what an attacker observes. Suppose a statistical
argument bounds the success of an attack by `p(N)` when the noise over all `N` traces is a
uniformly random string `r`. A device that cannot afford that much true randomness draws `r` from
a pseudorandom generator `G`, seeded with `k` bits that are only `δ`-close to uniform (for example
the output of a conditioner). This module proves that the attack then succeeds with probability at
most `p(N) + Adv_G(t') + δ`, where `Adv_G(t')` is the generator's distinguishing advantage against
circuits with `t'` gates and `t'` is the attacker's size plus the cost of simulating the leakage.

The experiment (`leakageGame`) draws the noise `r`, a secret `s` and further independent coins
`c` (the rest of the device's randomness, for example its physical noise), and gives the attacker
the view `leak s c r`. The attacker succeeds when `win s` accepts its output. The view must be
**efficiently samplable given the noise**: for every fixed secret and coins, `leak s c` is
computed by a circuit with at most `cLeak` gates. The noise for all `N` traces is one generator
output, so a design that reseeds must bound the generator's stretch `m` per seed.

The cost model is the library's concrete nonuniform one, as in
`Cslib.Crypto.GGM.secure_truthTableGenerator_booleanFamily`: deterministic tests computed by
De Morgan circuits with at most `t` gates (`Cslib.Crypto.PRG.IsCircuitTest`), and generator
security `G.Secure (IsCircuitTest t') ε` (`Cslib.Crypto.PRG.Generator.Secure`), so `Adv_G(t')` is
the bound `ε`. Attackers are circuits; a randomized attacker is covered by putting its coins in
`c` and copying them into the view, at no gate cost.

## Main definitions

* `Cslib.Crypto.PRG.leakageGame`: the attack experiment for a given law of the noise string.

## Main results

* `Cslib.Crypto.PRG.succProbability_leakageGame_map_le`: **the hybrid reduction**. With
  `r = G(seed)`, the success probability is at most `p(N) + Adv_G(t') + δ`, with
  `t' = cLeak + t + cWin` for an attacker of `t` gates and a success check of `cWin` gates.
* `Cslib.Crypto.PRG.succProbability_leakageGame_add_map_le`: **the XOR combiner**. With
  `r = x + G(seed)` for any `x` independent of the seed (a physical source that is bypassed, or
  chosen by the attacker before the experiment), the same bound holds, with `m` more gates in `t'`.

## Proof

The reduction fixes the secret and the coins and feeds its challenge string to the leakage
circuit, the attacker and the success check. Averaging over the secret and the coins, the
attacker's success with generator output and with uniform noise differ by at most `Adv_G(t')`.
Replacing the uniform seed by a seed at statistical distance `δ` changes the success probability
by at most `δ`, because the whole experiment is a randomized function of the seed. For the XOR
combiner, `x` joins the coins and the leakage circuit adds it to its input; `x + r` is uniform
when `r` is, so the hypothesis on uniform noise is unchanged.

This packaging of the standard hybrid argument is original to this library. It is the
hybrid-reduction item of milestone 4c of cslib-community/cslib-frontier#10769.
-/

@[expose] public section

namespace Cslib.Crypto.PRG

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability.PMF
open scoped NNReal

variable {Secret Coins Noise View Output : Type}

/-- The attack experiment with noise law `noise`: draw the noise `r`, then the secret `s` and the
coins `c`, independently; the attacker sees `leak s c r` and succeeds when `win s` accepts its
output. -/
noncomputable def leakageGame (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → Noise → View) (attacker : View → Output)
    (win : Secret → Output → Bool) (noise : PMF Noise) : Game := do
  let r ← noise
  let s ← secret
  let c ← coins
  return win s (attacker (leak s c r))

section Generic

variable (secret : PMF Secret) (coins : PMF Coins) (leak : Secret → Coins → Noise → View)
  (attacker : View → Output) (win : Secret → Output → Bool)

/-- The experiment as an average, over the secret and the coins, of a deterministic test of the
noise. -/
private theorem leakageGame_eq_bind (noise : PMF Noise) :
    leakageGame secret coins leak attacker win noise = secret.bind fun s => coins.bind fun c =>
      noise.bind fun r => PMF.pure (win s (attacker (leak s c r))) := by
  simp only [leakageGame, monad_bind_eq_bind, monad_pure_eq_pure]
  rw [PMF.bind_comm noise secret]
  congr 1 with s : 1
  exact PMF.bind_comm _ _ _

/-- **Generator hop.** If every reduction obtained by fixing the secret and the coins is
admissible, generator output and uniform noise give success probabilities within `Adv_G`. -/
private theorem advantage_leakageGame_le_of_secure {Seed : Type} [Fintype Seed] [Nonempty Seed]
    [Fintype Noise] [Nonempty Noise] (G : Generator Seed Noise)
    {Admissible : Adversary Noise → Prop} {ε : ℝ≥0} (hG : G.Secure Admissible ε)
    (hreduction : ∀ s c, Admissible fun r => PMF.pure (win s (attacker (leak s c r)))) :
    Game.advantage (leakageGame secret coins leak attacker win G.outputDist)
      (leakageGame secret coins leak attacker win (uniformOfFintype Noise)) ≤ ε := by
  rw [leakageGame_eq_bind, leakageGame_eq_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun s => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun c => ?_
  have h := hG _ (hreduction s c)
  rw [Generator.advantage_eq_game] at h
  exact_mod_cast h

/-- **Seed hop.** The experiment is a randomized function of the seed, so replacing the uniform
seed by any seed law changes its success probability by at most their statistical distance. -/
private theorem abs_succProbability_leakageGame_map_sub_le {Seed : Type} [Fintype Seed]
    [Nonempty Seed] (G : Seed → Noise) (seed : PMF Seed) :
    |(Game.succProbability (leakageGame secret coins leak attacker win (seed.map G)) : ℝ) -
        Game.succProbability
          (leakageGame secret coins leak attacker win ((uniformOfFintype Seed).map G))| ≤
      dist seed (uniformOfFintype Seed) := by
  simp only [Game.coe_succProbability, leakageGame, monad_bind_eq_bind, PMF.bind_map]
  exact abs_bind_apply_toReal_sub_le_dist _ _ _ true

end Generic

variable {k m v o : ℕ}

/-- **The hybrid reduction for injected noise**, against circuits. Let an attacker with `t` gates
succeed with probability at most `p(N)` when the noise string over all `N` traces is uniform.
Draw the noise instead from the generator `G`, on a seed at statistical distance at most `δ` from
uniform. Then the attacker succeeds with probability at most `p(N) + Adv_G(t') + δ`, where
`Adv_G(t')` bounds `G`'s advantage against circuits with `t' = cLeak + t + cWin` gates: the
attacker, the leakage map `leak s c` (at most `cLeak` gates for every secret and coins) and the
success check `win s` (at most `cWin` gates for every secret). -/
theorem succProbability_leakageGame_map_le (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → BitString v) (attacker : BitString v → BitString o)
    (win : Secret → BitString o → Bool) (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) {t cLeak cWin : ℕ} {p δ : ℝ} {ε : ℝ≥0}
    (hattacker : complexity interpretation attacker ≤ t)
    (hleak : ∀ s c, complexity interpretation (leak s c) ≤ cLeak)
    (hwin : ∀ s, complexity interpretation (single (win s)) ≤ cWin)
    (hG : G.Secure (IsCircuitTest (cLeak + t + cWin)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ)
    (hideal : (Game.succProbability (leakageGame secret coins leak attacker win
      (uniformOfFintype (BitString m))) : ℝ) ≤ p) :
    (Game.succProbability (leakageGame secret coins leak attacker win (seed.map G)) : ℝ) ≤
      p + ε + δ := by
  have hreduction (s : Secret) (c : Coins) :
      IsCircuitTest (cLeak + t + cWin) fun r => PMF.pure (win s (attacker (leak s c r))) := by
    refine ⟨fun r => win s (attacker (leak s c r)), ?_, rfl⟩
    refine (complexity_comp_le (attacker ∘ leak s c) (single (win s))).trans ?_
    exact Nat.add_le_add ((complexity_comp_le (leak s c) attacker).trans
      (Nat.add_le_add (hleak s c) hattacker)) (hwin s)
  have hG' := advantage_leakageGame_le_of_secure secret coins leak attacker win G hG hreduction
  have hseed' := abs_succProbability_leakageGame_map_sub_le secret coins leak attacker win G seed
  rw [← NNReal.coe_le_coe, Game.coe_advantage] at hG'
  have hout : G.outputDist = (uniformOfFintype (BitString k)).map G := rfl
  rw [hout] at hG'
  linarith [(abs_le.mp hseed').2, (abs_le.mp hG').2]

/-- Adding an independent mask to the noise moves the mask into the coins and the leakage map. -/
private theorem leakageGame_add (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → View) (attacker : View → Output)
    (win : Secret → Output → Bool) (mask : PMF (BitString m)) (noise : PMF (BitString m)) :
    leakageGame secret coins leak attacker win (do
        let x ← mask
        let r ← noise
        return x + r) =
      leakageGame secret (do
          let c ← coins
          let x ← mask
          return (c, x))
        (fun s cx r => leak s cx.1 (cx.2 + r)) attacker win noise := by
  simp only [leakageGame, monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  rw [PMF.bind_comm mask noise]
  congr 1 with r : 1
  rw [PMF.bind_comm mask secret]
  congr 1 with s : 1
  exact PMF.bind_comm _ _ _

/-- **The XOR combiner.** The hybrid reduction still holds when the noise is `x + G(seed)` for a
mask `x` drawn independently of the seed from any law `mask`: a physical entropy source XORed
onto the generator's output that is bypassed, stuck, or set by the attacker before the
experiment. The hypothesis is the same bound `p(N)` for uniform noise, and `t'` grows by the `m`
gates that add a fixed mask. Only the generator's security is used, never the mask's entropy. -/
theorem succProbability_leakageGame_add_map_le (secret : PMF Secret) (coins : PMF Coins)
    (leak : Secret → Coins → BitString m → BitString v) (attacker : BitString v → BitString o)
    (win : Secret → BitString o → Bool) (G : Generator (BitString k) (BitString m))
    (seed : PMF (BitString k)) (mask : PMF (BitString m)) {t cLeak cWin : ℕ} {p δ : ℝ}
    {ε : ℝ≥0} (hattacker : complexity interpretation attacker ≤ t)
    (hleak : ∀ s c, complexity interpretation (leak s c) ≤ cLeak)
    (hwin : ∀ s, complexity interpretation (single (win s)) ≤ cWin)
    (hG : G.Secure (IsCircuitTest (m + cLeak + t + cWin)) ε)
    (hseed : dist seed (uniformOfFintype (BitString k)) ≤ δ)
    (hideal : (Game.succProbability (leakageGame secret coins leak attacker win
      (uniformOfFintype (BitString m))) : ℝ) ≤ p) :
    (Game.succProbability (leakageGame secret coins leak attacker win (do
        let x ← mask
        let key ← seed
        return x + G key)) : ℝ) ≤ p + ε + δ := by
  have hnoise : (do
      let x ← mask
      let key ← seed
      return x + G key : PMF (BitString m)) = do
        let x ← mask
        let r ← seed.map G
        return x + r := by
    simp only [monad_bind_eq_bind, monad_pure_eq_pure, PMF.bind_map]
    rfl
  have huniform : (uniformOfFintype (BitString m)) = do
      let x ← mask
      let r ← uniformOfFintype (BitString m)
      return x + r := by
    simp only [monad_bind_eq_bind, monad_pure_eq_pure]
    have h (x : BitString m) : (uniformOfFintype (BitString m)).bind
        (fun r => PMF.pure (x + r)) = uniformOfFintype (BitString m) :=
      uniformOfFintype_map_equiv (Equiv.addLeft x)
    simp only [h, PMF.bind_const]
  rw [hnoise, leakageGame_add]
  rw [huniform, leakageGame_add] at hideal
  refine succProbability_leakageGame_map_le _ _ _ attacker win G seed hattacker
    (fun s cx => ?_) hwin hG hseed hideal
  exact (complexity_comp_le (fun r => cx.2 + r) (leak s cx.1)).trans
    (Nat.add_le_add (complexity_add_left_le cx.2) (hleak s cx.1))

end Cslib.Crypto.PRG
