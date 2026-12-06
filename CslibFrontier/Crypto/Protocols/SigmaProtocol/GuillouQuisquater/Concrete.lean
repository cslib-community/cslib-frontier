/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete soundness, HVZK, and sharpness bounds for Guillou–Quisquater Sigma protocols

This module specializes the shared plain-model soundness game `SigmaProtocol.soundGame` and the
2-special soundness transfer `SigmaProtocol.SpecialSoundness.succWithin_soundGame` to the
algebraic Guillou–Quisquater, Fiat–Shamir identification, and Feige–Fiat–Shamir protocols of
`CslibFrontier/Crypto/Protocols/SigmaProtocol/GuillouQuisquater.lean`. It provides concrete
resource-indexed soundness (`Cslib.Crypto.Game.SuccWithin`) and honest-verifier zero-knowledge
(`Cslib.Crypto.Game.IndistinguishableWithin`) theorems, paired with exact `(Fintype.card C)⁻¹`
guessing-prover sharpness bounds and probability-`1` collapsed-challenge breaks.

## Scope

* Positive soundness bounds (`succWithin_gqSoundGame`, `succWithin_gqSoundGame_fin_minFac`,
  `succWithin_gqSoundGame_fin_prime`, `succWithin_fiatShamirIdSoundGame`, `succWithin_ffsSoundGame`)
  apply to **false statements** (`y ∉ language ...`) in fixed finite commutative groups
  (`[CommGroup G] [Fintype G] [DecidableEq G]`).
* In [BonehShoup2023], Section 19.5.5, Guillou–Quisquater is configured with an RSA modulus `N`
  satisfying `Nat.Coprime e (Nat.totient N)`. In that setup every unit in `(ZMod N)ˣ` has a unique
  `e`-th root, so every statement is in the language and false-statement soundness bounds yield no
  direct-attack bound.
* For Feige–Fiat–Shamir (`succWithin_ffsSoundGame`), the soundness hypothesis excludes a square
  root of **every nonempty subset product** `∏ i ∈ S, y i` (`S.Nonempty`), which is strictly
  stronger than excluding square roots of individual coordinates `y i`. Moreover,
  `feigeFiatShamir G k` is a single-round unsigned algebraic specialization (`k`-bit challenge
  vector) of the signed repeated protocol in Feige–Fiat–Shamir, Section 3.
* `gqZeroExpCheatingProver` witnesses a probability-`1` break in the **collapsed-challenge** case
  where the challenge exponent map vanishes identically (`∀ c, ι c = 0`).
* `gqCommit` and `gqSimComp` are `ProbComp` samplers realizing `guillouQuisquater.commit` and
  `gqSimulate` via `ProbComp.uniform G`, with no encoded runtime (`IsPPT` or Word-RAM) claim.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.gqCommit`,
  `Cslib.Crypto.Protocols.SigmaProtocol.gqSimComp`: `ProbComp` uniform commitment and simulator
  samplers realizing `guillouQuisquater` and `gqSimulate`, with no encoded runtime claim.
* `Cslib.Crypto.Protocols.SigmaProtocol.gqHVZKGame`: concrete two-world transcript
  distinguishing game between honest `toInteractiveReduction` executions (`b = false`) and
  `interactiveSim` executions (`b = true`).
* `Cslib.Crypto.Protocols.SigmaProtocol.gqGuessProver`: single-challenge guessing prover achieving
  acceptance probability at least `(Fintype.card C)⁻¹`.
* `Cslib.Crypto.Protocols.SigmaProtocol.gqZeroExpCheatingProver`: constant cheating prover winning
  with probability `1` when the challenge exponent map collapses to `0` (`∀ c, ι c = 0`).

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_gqSoundGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_gqSoundGame_fin_minFac`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_gqSoundGame_fin_prime`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_fiatShamirIdSoundGame`: concrete
  `(Fintype.card C : ℝ≥0)⁻¹` soundness bounds over `SigmaProtocol.soundGame` and arbitrary
  `{Within}` for false statements.
* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_gqHVZK`: `0`-error concrete HVZK
  over arbitrary `{Within}` for every valid `(x, y)` with `x ^ e = y`.
* `Cslib.Crypto.Protocols.SigmaProtocol.inv_card_le_succProbability_gqGuessProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_gqSoundGame_guess`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_gqSoundGame_constIdx`: exact guessing
  sharpness and probability-`1` collapsed-challenge soundness refutations over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_ffsSoundGame`: concrete `(2 : ℝ≥0)⁻¹ ^ k`
  soundness for `feigeFiatShamir G k` over `SigmaProtocol.soundGame`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 19.5.5.
* U. Feige, A. Fiat and A. Shamir, *Zero-Knowledge Proofs of Identity*, J. Cryptology, 1988,
  Section 3.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib.Crypto Interactive Interactive.Spec Probability
open scoped NNReal ENNReal

section GuillouQuisquaterSoundness

variable {G : Type} {C : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [Nonempty C] {e : ℕ} {ι : C → ℕ}

/-- Concrete `1 / |C|` soundness bound in `SigmaProtocol.soundGame` for `guillouQuisquater G e ι`
whenever `e` is coprime to `ι c - ι c'` for all `c ≠ c'` and `y` has no `e`-th root in `G`. -/
theorem succWithin_gqSoundGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit)) → Prop}
    (hcop : ∀ c c' : C, c ≠ c' → Int.gcd e ((ι c : ℤ) - ι c') = 1)
    {y : G} (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ e = y)) :
    Game.SuccWithin ((guillouQuisquater G e ι).soundGame y) Within
      (fun _ _ => (Fintype.card C : ℝ≥0)⁻¹) :=
  (gq_specialSoundness (G := G) e ι hcop).succWithin_soundGame hy

/-- Concrete `1 / m` soundness bound for challenge set `Fin m` with `m ≤ e.minFac`. -/
theorem succWithin_gqSoundGame_fin_minFac {Resource : Type*}
    {m : ℕ} [NeZero m]
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e (fun c : Fin m => (c : ℕ))).interactiveSpec Unit)) → Prop}
    (hm : m ≤ e.minFac)
    {y : G} (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ e = y)) :
    Game.SuccWithin ((guillouQuisquater G e (fun c : Fin m => (c : ℕ))).soundGame y) Within
      (fun _ _ => (m : ℝ≥0)⁻¹) := by
  simpa only [Fintype.card_fin] using
    (gq_specialSoundness_fin_minFac (G := G) e hm).succWithin_soundGame (Within := Within) hy

/-- Concrete `1 / e` soundness bound for prime exponent `e` and challenge set `Fin e`. -/
theorem succWithin_gqSoundGame_fin_prime {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e (fun c : Fin e => (c : ℕ))).interactiveSpec Unit)) → Prop}
    [Fact e.Prime] {y : G}
    (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ e = y)) :
    Game.SuccWithin ((guillouQuisquater G e (fun c : Fin e => (c : ℕ))).soundGame y) Within
      (fun _ _ => (e : ℝ≥0)⁻¹) := by
  simpa only [Fintype.card_fin] using
    (gq_specialSoundness_fin_prime (G := G) e).succWithin_soundGame (Within := Within) hy

/-- Concrete `1 / 2` soundness bound for Fiat–Shamir identification (`e = 2`, `C = Bool`). -/
theorem succWithin_fiatShamirIdSoundGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (fiatShamirId G).interactiveSpec Unit)) → Prop}
    {y : G} (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ 2 = y)) :
    Game.SuccWithin ((fiatShamirId G).soundGame y) Within (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    (fiatShamirId_specialSoundness (G := G)).succWithin_soundGame (Within := Within) hy

end GuillouQuisquaterSoundness

section GuillouQuisquaterHVZK

variable (G : Type) {C : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [Nonempty C] (e : ℕ) (ι : C → ℕ)

/-- `ProbComp` uniform commitment sampler for `guillouQuisquater G e ι` (with no encoded
runtime claim). -/
@[expose] noncomputable def gqCommit (_ _ : G) : ProbComp (G × G) :=
  (fun r : G => (r ^ e, r)) <$> ProbComp.uniform G

/-- `ProbComp` uniform simulator sampler for `guillouQuisquater G e ι` (with no encoded
runtime claim). -/
@[expose] noncomputable def gqSimComp (y : G) (c : C) : ProbComp (G × G) :=
  (fun z : G => (z ^ e / y ^ ι c, z)) <$> ProbComp.uniform G

omit [Fintype C] [Nonempty C] in
theorem commitRealizedBy_gqCommit :
    (guillouQuisquater G e ι).CommitRealizedBy (gqCommit G e) := by
  intro x y
  simp only [gqCommit, guillouQuisquater, ProbComp.eval_map, ProbComp.eval_uniform]

omit [DecidableEq G] [Fintype C] [Nonempty C] in
theorem eval_gqSimComp (y : G) (c : C) :
    ProbComp.eval (gqSimComp G e ι y c) = gqSimulate e ι y c := by
  simp only [gqSimComp, gqSimulate, ProbComp.eval_map, ProbComp.eval_uniform]

/-- Concrete HVZK transcript-distinguishing experiment: `b = false` runs the honest
`toInteractiveReduction` transcript on `(x, y)` and `b = true` runs `interactiveSim`. -/
@[expose] noncomputable def gqHVZKGame (x y : G)
    (D : ℕ → Transcript (guillouQuisquater G e ι).interactiveSpec → ProbComp Bool)
    (b : Bool) (n : ℕ) : Game :=
  let P := guillouQuisquater G e ι
  if b then
    (ProbComp.eval (P.interactiveSim (gqSimComp G e ι) y)).bind fun τ => ProbComp.eval (D n τ)
  else
    ((World.plain.eval ((P.toInteractiveReduction (gqCommit G e)).run y x)).map
      Execution.transcript).bind fun τ => ProbComp.eval (D n τ)

/-- Concrete `0`-error HVZK indistinguishability for `guillouQuisquater G e ι` whenever `x ^ e = y`,
over arbitrary `{Within}`. -/
theorem indistinguishableWithin_gqHVZK {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → Transcript (guillouQuisquater G e ι).interactiveSpec → ProbComp Bool) → Prop}
    {x y : G} (hxy : x ^ e = y) :
    Game.IndistinguishableWithin
      (fun D n => gqHVZKGame G e ι x y D false n)
      (fun D n => gqHVZKGame G e ι x y D true n) Within (fun _ _ => 0) := by
  intro n _ D _
  have hhvzk := (gq_specialHVZK (G := G) e ι).hvzk_zero (commitRealizedBy_gqCommit G e ι)
    (eval_gqSimComp G e ι) y x hxy
  simp only [gqHVZKGame, Bool.false_eq_true, ↓reduceIte]
  exact Game.advantage_bind_le_of_closeTo (hhvzk.mono (le_refl 0)) fun τ => ProbComp.eval (D n τ)

end GuillouQuisquaterHVZK

section GuillouQuisquaterSharpness

variable (G : Type) {C : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [Nonempty C] (e : ℕ) (ι : C → ℕ)

/-- Single-challenge cheating prover for `guillouQuisquater G e ι`: fixes `t = (y ^ ι c₀)⁻¹` and
always responds `z = 1`, succeeding whenever the verifier picks `c = c₀`. -/
@[expose] def gqGuessProver (y : G) (c₀ : C) :
    ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit) :=
  fun _ =>
    pure (show ProbOracleComp OracleSpec.empty
        (G × (C → ProbOracleComp OracleSpec.empty
          (ProbOracleComp OracleSpec.empty (G × Unit)))) from
      pure ((y ^ ι c₀)⁻¹, fun _ => pure (pure ((1 : G), ()))))

/-- `gqGuessProver y c₀` wins `(guillouQuisquater G e ι).soundGame` with probability at least
`(Fintype.card C : ℝ≥0)⁻¹`, matching `succWithin_gqSoundGame`. -/
theorem inv_card_le_succProbability_gqGuessProver (y : G) (c₀ : C) (n : ℕ) :
    (Fintype.card C : ℝ≥0)⁻¹ ≤
      Game.succProbability
        ((guillouQuisquater G e ι).soundGame y (gqGuessProver G e ι y c₀) n) := by
  have hcard : (((Fintype.card C : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = PMF.uniformOfFintype C c₀ := by
    rw [PMF.uniformOfFintype_apply, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_natCast]
  rw [Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), hcard, soundGame, World.plain_eval_execute]
  have hsamplers : (guillouQuisquater G e ι).toInteractiveVerifier.samplers =
      (ProbComp.uniform C, ()) := rfl
  rw [hsamplers]
  simp only [runStrategy, gqGuessProver, plainLaw_bind, plainLaw_sample, plainLaw_pure,
    PMF.pure_bind, ProbComp.eval_uniform, PMF.bind_bind, PMF.map_bind, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ c₀)
  simp only [PMF.map, Function.comp_def, PMF.pure_bind, toInteractiveVerifier_outputOn,
    guillouQuisquater, commitOfTranscript, challengeOfTranscript, responseOfTranscript, one_pow,
    inv_mul_cancel, decide_true, ↓reduceIte, PMF.pure_apply_self, mul_one, le_refl]

/-- Concrete sharpness refutation over arbitrary `{Within}`: no bound strictly smaller than
`(Fintype.card C : ℝ≥0)⁻¹` can hold against `gqGuessProver`. -/
theorem not_succWithin_gqSoundGame_guess {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (y : G) (c₀ : C) {n : ℕ} {r : Resource}
    (hw : Within n r (gqGuessProver G e ι y c₀)) (hlt : ε n r < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin ((guillouQuisquater G e ι).soundGame y) Within ε := by
  intro hsucc
  have h1 := hsucc n r (gqGuessProver G e ι y c₀) hw
  have h2 := inv_card_le_succProbability_gqGuessProver G e ι y c₀ n
  exact not_lt_of_ge (h2.trans h1) hlt

/-- Constant cheating prover `(1, fun _ => pure (1, ()))` for the collapsed-challenge case: when
`∀ c, ι c = 0`, it wins `(guillouQuisquater G e ι).soundGame` with probability `1` for every
`y : G`. -/
@[expose] def gqZeroExpCheatingProver :
    ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit) :=
  fun _ =>
    pure (show ProbOracleComp OracleSpec.empty
        (G × (C → ProbOracleComp OracleSpec.empty
          (ProbOracleComp OracleSpec.empty (G × Unit)))) from
      pure ((1 : G), fun _ => pure (pure ((1 : G), ()))))

theorem succProbability_gqZeroExpCheatingProver_eq_one (hι : ∀ c, ι c = 0) (y : G) (n : ℕ) :
    Game.succProbability
      ((guillouQuisquater G e ι).soundGame y (gqZeroExpCheatingProver G e ι) n) = 1 := by
  have hsamplers : (guillouQuisquater G e ι).toInteractiveVerifier.samplers =
      (ProbComp.uniform C, ()) := rfl
  rw [Game.succProbability, soundGame, World.plain_eval_execute, hsamplers]
  simp only [runStrategy, gqZeroExpCheatingProver, plainLaw_bind, plainLaw_sample,
    plainLaw_pure, PMF.pure_bind, ProbComp.eval_uniform, PMF.bind_bind,
    PMF.map, Function.comp_def, toInteractiveVerifier_outputOn, guillouQuisquater,
    commitOfTranscript, challengeOfTranscript, responseOfTranscript, hι, pow_zero, one_pow,
    mul_one, decide_true, ↓reduceIte, PMF.bind_const, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- In the collapsed-challenge case (`∀ c, ι c = 0`), `gqZeroExpCheatingProver` achieves
acceptance probability `1`, refuting `Game.SuccWithin` over arbitrary `{Within}` whenever
`ε n r < 1`. -/
theorem not_succWithin_gqSoundGame_constIdx {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (hι : ∀ c, ι c = 0) (y : G) {n : ℕ} {r : Resource}
    (hw : Within n r (gqZeroExpCheatingProver G e ι)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin ((guillouQuisquater G e ι).soundGame y) Within ε := by
  intro hsucc
  have hle := hsucc n r (gqZeroExpCheatingProver G e ι) hw
  rw [succProbability_gqZeroExpCheatingProver_eq_one G e ι hι y n] at hle
  exact not_lt_of_ge hle hlt

end GuillouQuisquaterSharpness

section FeigeFiatShamirConcrete

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}

/-- Concrete `(2 : ℝ≥0)⁻¹ ^ k` soundness bound for `feigeFiatShamir G k` over
`SigmaProtocol.soundGame` whenever `y` is not in the subset-product square language of
`feigeFiatShamir_specialSoundness`. -/
theorem succWithin_ffsSoundGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (feigeFiatShamir G k).interactiveSpec Unit)) → Prop}
    {y : Fin k → G}
    (hy : y ∉ Interactive.language (fun (y : Fin k → G) (w : Finset (Fin k) × G) =>
      w.fst.Nonempty ∧ w.snd ^ 2 = ∏ i ∈ w.fst, y i)) :
    Game.SuccWithin ((feigeFiatShamir G k).soundGame y) Within (fun _ _ => (2 : ℝ≥0)⁻¹ ^ k) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, inv_pow] using
    (feigeFiatShamir_specialSoundness (G := G) (k := k)).succWithin_soundGame
      (Within := Within) hy

end FeigeFiatShamirConcrete

end Cslib.Crypto.Protocols.SigmaProtocol
