/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete soundness, HVZK, and sharpness bounds for Guillou–Quisquater Sigma protocols

This module packages the algebraic Guillou–Quisquater, Fiat–Shamir identification, and
Feige–Fiat–Shamir protocols of `CslibFrontier/Crypto/Protocols/SigmaProtocol/GuillouQuisquater.lean`
into concrete resource-indexed soundness (`Cslib.Crypto.Game.SuccWithin`) and honest-verifier
zero-knowledge (`Cslib.Crypto.Game.IndistinguishableWithin`) theorems, paired with exact
`(Fintype.card C)⁻¹` guessing-prover sharpness bounds and probability-`1` non-coprime breaks.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.gqSoundGame`: concrete plain-model soundness experiment for
  `guillouQuisquater G e ι`.
* `Cslib.Crypto.Protocols.SigmaProtocol.gqCommit`,
  `Cslib.Crypto.Protocols.SigmaProtocol.gqSimComp`: computable uniform commitment and simulator
  samplers realizing `guillouQuisquater` and `gqSimulate`.
* `Cslib.Crypto.Protocols.SigmaProtocol.gqHVZKGame`: concrete two-world transcript
  distinguishing game between honest `toInteractiveReduction` executions (`b = false`) and
  `interactiveSim` executions (`b = true`).
* `Cslib.Crypto.Protocols.SigmaProtocol.gqGuessProver`: single-challenge guessing prover achieving
  acceptance probability at least `(Fintype.card C)⁻¹`.
* `Cslib.Crypto.Protocols.SigmaProtocol.gqZeroExpCheatingProver`: constant cheating prover winning
  with probability `1` when the challenge exponent map collapses to `0`.
* `Cslib.Crypto.Protocols.SigmaProtocol.ffsSoundGame`: Feige–Fiat–Shamir concrete soundness
  experiment.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_gqSoundGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_gqSoundGame_fin_minFac`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_gqSoundGame_fin_prime`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_fiatShamirIdSoundGame`: concrete
  `(Fintype.card C : ℝ≥0)⁻¹` soundness bounds over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_gqHVZK`: `0`-error concrete HVZK
  over arbitrary `{Within}` for every valid `(x, y)` with `x ^ e = y`.
* `Cslib.Crypto.Protocols.SigmaProtocol.inv_card_le_succProbability_gqGuessProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_gqSoundGame_guess`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_gqSoundGame_constIdx`: exact guessing
  sharpness and probability-`1` non-coprime soundness refutations over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_ffsSoundGame`: concrete `2 ^ (-k)`
  soundness for Feige–Fiat–Shamir.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib.Crypto Interactive Interactive.Spec Probability
open scoped NNReal ENNReal

section GuillouQuisquaterSoundness

variable (G : Type) {C : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [Nonempty C] (e : ℕ) (ι : C → ℕ)

/-- Concrete soundness game for `guillouQuisquater G e ι` at statement `y`: run prover strategy
`P n` against `toInteractiveVerifier` in the plain model and return whether the verifier accepted.
-/
@[expose] noncomputable def gqSoundGame (y : G)
    (P : ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (guillouQuisquater G e ι).interactiveSpec
        Unit))
    (n : ℕ) : Game :=
  (World.plain.eval ((guillouQuisquater G e ι).toInteractiveVerifier.execute
    (oP := OracleSpec.empty) y (P n))).map
    (fun res => match res.output with | some () => true | none => false)

private theorem toOuterMeasure_gqSoundGame_eq {y : G}
    {P : ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (guillouQuisquater G e ι).interactiveSpec
        Unit)}
    {n : ℕ} :
    (Game.succProbability (gqSoundGame G e ι y P n) : ℝ≥0∞) =
      (World.plain.eval ((guillouQuisquater G e ι).toInteractiveVerifier.execute
        (oP := OracleSpec.empty) y (P n))).toOuterMeasure
        {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ← PMF.toOuterMeasure_apply_singleton, gqSoundGame, PMF.toOuterMeasure_map_apply]
  congr 1
  ext res
  cases h : res.output with
  | none =>
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ,
      true_and, h, Bool.false_eq_true, reduceCtorEq, exists_false]
  | some u =>
    cases u
    exact iff_of_true (by simp only [Set.mem_preimage, Set.mem_singleton_iff, h])
      ⟨(), Set.mem_univ _, h⟩

variable {G e ι}

/-- Concrete `1 / |C|` soundness bound in `gqSoundGame` whenever `e` is coprime to `ι c - ι c'`
for all `c ≠ c'` and `y` has no `e`-th root in `G`. -/
theorem succWithin_gqSoundGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit)) → Prop}
    (hcop : ∀ c c' : C, c ≠ c' → Int.gcd e ((ι c : ℤ) - ι c') = 1)
    {y : G} (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ e = y)) :
    Game.SuccWithin (gqSoundGame G e ι y) Within (fun _ _ => (Fintype.card C : ℝ≥0)⁻¹) := by
  intro n _ P _
  have hsound := (gq_specialSoundness (G := G) e ι hcop).sound Set.univ y hy Unit (P n)
  rw [← toOuterMeasure_gqSoundGame_eq G e ι] at hsound
  have hcast : 1 / (Fintype.card C : ℝ≥0∞) = (((Fintype.card C : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [one_div, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  rw [hcast] at hsound
  exact ENNReal.coe_le_coe.mp hsound

/-- Concrete `1 / m` soundness bound for challenge set `Fin m` with `m ≤ e.minFac`. -/
theorem succWithin_gqSoundGame_fin_minFac {Resource : Type*}
    {m : ℕ} [NeZero m]
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e (fun c : Fin m => (c : ℕ))).interactiveSpec Unit)) → Prop}
    (hm : m ≤ e.minFac)
    {y : G} (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ e = y)) :
    Game.SuccWithin (gqSoundGame G e (fun c : Fin m => (c : ℕ)) y) Within
      (fun _ _ => (m : ℝ≥0)⁻¹) := by
  have h := succWithin_gqSoundGame (G := G) (e := e) (ι := fun c : Fin m => (c : ℕ))
    (Within := Within) (fun c c' hc => ?_) hy
  · simpa only [Fintype.card_fin] using h
  · have hne : ((c : ℕ) : ℤ) - (c' : ℕ) ≠ 0 :=
      sub_ne_zero.mpr fun h0 => hc (Fin.ext (Int.ofNat_inj.mp h0))
    have hlt : (((c : ℕ) : ℤ) - (c' : ℕ)).natAbs < e.minFac := by omega
    exact Nat.gcd_eq_one_of_lt_minFac (Int.natAbs_ne_zero.mpr hne) hlt

/-- Concrete `1 / e` soundness bound for prime exponent `e` and challenge set `Fin e`. -/
theorem succWithin_gqSoundGame_fin_prime {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e (fun c : Fin e => (c : ℕ))).interactiveSpec Unit)) → Prop}
    [Fact e.Prime] {y : G}
    (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ e = y)) :
    Game.SuccWithin (gqSoundGame G e (fun c : Fin e => (c : ℕ)) y) Within
      (fun _ _ => (e : ℝ≥0)⁻¹) :=
  haveI : NeZero e := ⟨Nat.Prime.ne_zero Fact.out⟩
  succWithin_gqSoundGame_fin_minFac (Nat.Prime.minFac_eq Fact.out).ge hy

/-- Concrete `1 / 2` soundness bound for Fiat–Shamir identification (`e = 2`, `C = Bool`). -/
theorem succWithin_fiatShamirIdSoundGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (fiatShamirId G).interactiveSpec Unit)) → Prop}
    {y : G} (hy : y ∉ Interactive.language (fun (y : G) (x : G) => x ^ 2 = y)) :
    Game.SuccWithin (gqSoundGame G 2 Bool.toNat y) Within (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have h := succWithin_gqSoundGame (G := G) (e := 2) (ι := Bool.toNat) (Within := Within)
    (fun c c' hc => by cases c <;> cases c' <;> first | exact absurd rfl hc | rfl) hy
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using h

end GuillouQuisquaterSoundness

section GuillouQuisquaterHVZK

variable (G : Type) {C : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype C] [Nonempty C] (e : ℕ) (ι : C → ℕ)

/-- Computable uniform commitment sampler for `guillouQuisquater G e ι`. -/
@[expose] noncomputable def gqCommit (_ _ : G) : ProbComp (G × G) :=
  (fun r : G => (r ^ e, r)) <$> ProbComp.uniform G

/-- Computable uniform simulator sampler for `guillouQuisquater G e ι`. -/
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

/-- `gqGuessProver y c₀` wins `gqSoundGame` with probability at least `(Fintype.card C : ℝ≥0)⁻¹`,
matching `succWithin_gqSoundGame`. -/
theorem inv_card_le_succProbability_gqGuessProver (y : G) (c₀ : C) (n : ℕ) :
    (Fintype.card C : ℝ≥0)⁻¹ ≤
      Game.succProbability (gqSoundGame G e ι y (gqGuessProver G e ι y c₀) n) := by
  have hex : (World.plain.eval ((guillouQuisquater G e ι).toInteractiveVerifier.execute
      (oP := OracleSpec.empty) y (gqGuessProver G e ι y c₀ n))).toOuterMeasure
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} =
      (PMF.uniformOfFintype C).toOuterMeasure
        {c : C | decide ((1 : G) ^ e = (y ^ ι c₀)⁻¹ * y ^ ι c) = true} := by
    have hsamplers : (guillouQuisquater G e ι).toInteractiveVerifier.samplers =
        (ProbComp.uniform C, ()) := rfl
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [hsamplers, runStrategy, gqGuessProver, plainLaw_bind, plainLaw_sample,
      plainLaw_pure, PMF.pure_bind, ProbComp.eval_uniform, PMF.bind_bind]
    rw [PMF.toOuterMeasure_bind_apply]
    refine (tsum_congr fun c : C => ?_).trans
      (PMF.toOuterMeasure_apply (PMF.uniformOfFintype C)
        {c' : C | decide ((1 : G) ^ e = (y ^ ι c₀)⁻¹ * y ^ ι c') = true}).symm
    rw [PMF.toOuterMeasure_pure_apply]
    by_cases hacc : (1 : G) ^ e = (y ^ ι c₀)⁻¹ * y ^ ι c
    · have hmem : (((y ^ ι c₀)⁻¹, c, (1 : G), ()), ()) ∈
          ((fun r => (r.fst, (guillouQuisquater G e ι).toInteractiveVerifier.outputOn y r.fst,
              r.snd)) ⁻¹'
            {r : Execution (guillouQuisquater G e ι).interactiveSpec Unit Unit |
              ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'}) :=
        ⟨(), Set.mem_univ _, by
          simp only [Execution.output, toInteractiveVerifier_outputOn, guillouQuisquater,
            commitOfTranscript, challengeOfTranscript, responseOfTranscript, decide_eq_true_eq,
            hacc, ↓reduceIte]⟩
      simp only [hmem, ↓reduceIte]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, decide_eq_true_eq, hacc]), mul_one]
    · have hnmem : (((y ^ ι c₀)⁻¹, c, (1 : G), ()), ()) ∉
          ((fun r => (r.fst, (guillouQuisquater G e ι).toInteractiveVerifier.outputOn y r.fst,
              r.snd)) ⁻¹'
            {r : Execution (guillouQuisquater G e ι).interactiveSpec Unit Unit |
              ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'}) := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, true_and,
          Execution.output, toInteractiveVerifier_outputOn, guillouQuisquater,
          commitOfTranscript, challengeOfTranscript, responseOfTranscript, decide_eq_true_eq,
          hacc, ↓reduceIte, reduceCtorEq, exists_false, not_false_eq_true]
      simp only [hnmem, ↓reduceIte]
      rw [Set.indicator_of_notMem
        (by simp only [Set.mem_ofPred_eq, decide_eq_true_eq, hacc, not_false_eq_true]), mul_zero]
  have hmem : c₀ ∈ {c : C | decide ((1 : G) ^ e = (y ^ ι c₀)⁻¹ * y ^ ι c) = true} := by
    simp only [Set.mem_ofPred_eq, one_pow, inv_mul_cancel, decide_true]
  have hle : (PMF.uniformOfFintype C c₀) ≤
      (PMF.uniformOfFintype C).toOuterMeasure
        {c : C | decide ((1 : G) ^ e = (y ^ ι c₀)⁻¹ * y ^ ι c) = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [← ENNReal.coe_le_coe, toOuterMeasure_gqSoundGame_eq G e ι, hex]
  refine le_trans ?_ hle
  rw [PMF.uniformOfFintype_apply, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_natCast]

/-- Concrete sharpness refutation over arbitrary `{Within}`: no bound strictly smaller than
`(Fintype.card C : ℝ≥0)⁻¹` can hold against `gqGuessProver`. -/
theorem not_succWithin_gqSoundGame_guess {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (y : G) (c₀ : C) {n : ℕ} {r : Resource}
    (hw : Within n r (gqGuessProver G e ι y c₀)) (hlt : ε n r < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (gqSoundGame G e ι y) Within ε := by
  intro hsucc
  have h1 := hsucc n r (gqGuessProver G e ι y c₀) hw
  have h2 := inv_card_le_succProbability_gqGuessProver G e ι y c₀ n
  exact not_lt_of_ge (h2.trans h1) hlt

/-- Constant cheating prover `(1, fun _ => pure (1, ()))` for non-coprime/collapsed challenge maps:
when `∀ c, ι c = 0`, it wins `gqSoundGame` with probability `1` for every `y : G`. -/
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
    Game.succProbability (gqSoundGame G e ι y (gqZeroExpCheatingProver G e ι) n) = 1 := by
  have hsamplers : (guillouQuisquater G e ι).toInteractiveVerifier.samplers =
      (ProbComp.uniform C, ()) := rfl
  rw [← ENNReal.coe_inj, ENNReal.coe_one, toOuterMeasure_gqSoundGame_eq G e ι,
    World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [hsamplers, runStrategy, gqZeroExpCheatingProver, plainLaw_bind,
    plainLaw_sample, plainLaw_pure, PMF.pure_bind, ProbComp.eval_uniform, PMF.bind_bind]
  rw [PMF.toOuterMeasure_bind_apply]
  have hmem : ∀ c : C, (((1 : G), c, (1 : G), ()), ()) ∈
      ((fun r => (r.fst, (guillouQuisquater G e ι).toInteractiveVerifier.outputOn y r.fst,
          r.snd)) ⁻¹'
        {r : Execution (guillouQuisquater G e ι).interactiveSpec Unit Unit |
          ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'}) := fun c =>
    ⟨(), Set.mem_univ _, by
      simp only [Execution.output, toInteractiveVerifier_outputOn, guillouQuisquater,
        commitOfTranscript, challengeOfTranscript, responseOfTranscript, hι, pow_zero, one_pow,
        mul_one, decide_true, ↓reduceIte]⟩
  have hpt : ∀ c : C,
      (PMF.pure (((1 : G), c, (1 : G), ()), ())).toOuterMeasure
        ((fun r => (r.fst, (guillouQuisquater G e ι).toInteractiveVerifier.outputOn y r.fst,
            r.snd)) ⁻¹'
          {r : Execution (guillouQuisquater G e ι).interactiveSpec Unit Unit |
            ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'}) = 1 := fun c => by
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hmem c, ↓reduceIte]
  simp only [hpt, mul_one, PMF.tsum_coe]

/-- When the challenge exponent map collapses to `0` (`∀ c, ι c = 0`), `gqZeroExpCheatingProver`
achieves acceptance probability `1`, refuting `Game.SuccWithin` over arbitrary `{Within}` whenever
`ε n r < 1`. -/
theorem not_succWithin_gqSoundGame_constIdx {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (guillouQuisquater G e ι).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (hι : ∀ c, ι c = 0) (y : G) {n : ℕ} {r : Resource}
    (hw : Within n r (gqZeroExpCheatingProver G e ι)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (gqSoundGame G e ι y) Within ε := by
  intro hsucc
  have hle := hsucc n r (gqZeroExpCheatingProver G e ι) hw
  rw [succProbability_gqZeroExpCheatingProver_eq_one G e ι hι y n] at hle
  exact not_lt_of_ge hle hlt

end GuillouQuisquaterSharpness

section FeigeFiatShamirConcrete

variable (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (k : ℕ)

/-- Concrete soundness game for `feigeFiatShamir G k` at vector statement `y : Fin k → G`. -/
@[expose] noncomputable def ffsSoundGame (y : Fin k → G)
    (P : ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (feigeFiatShamir G k).interactiveSpec Unit))
    (n : ℕ) : Game :=
  (World.plain.eval ((feigeFiatShamir G k).toInteractiveVerifier.execute
    (oP := OracleSpec.empty) y (P n))).map
    (fun res => match res.output with | some () => true | none => false)

private theorem toOuterMeasure_ffsSoundGame_eq {y : Fin k → G}
    {P : ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (feigeFiatShamir G k).interactiveSpec Unit)} {n : ℕ} :
    (Game.succProbability (ffsSoundGame G k y P n) : ℝ≥0∞) =
      (World.plain.eval ((feigeFiatShamir G k).toInteractiveVerifier.execute
        (oP := OracleSpec.empty) y (P n))).toOuterMeasure
        {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ← PMF.toOuterMeasure_apply_singleton, ffsSoundGame, PMF.toOuterMeasure_map_apply]
  congr 1
  ext res
  cases h : res.output with
  | none =>
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ,
      true_and, h, Bool.false_eq_true, reduceCtorEq, exists_false]
  | some u =>
    cases u
    exact iff_of_true (by simp only [Set.mem_preimage, Set.mem_singleton_iff, h])
      ⟨(), Set.mem_univ _, h⟩

/-- Concrete `(2 : ℝ≥0)⁻¹ ^ k` soundness bound for `feigeFiatShamir G k` whenever `y` is not in the
subset-product square language of `feigeFiatShamir_specialSoundness`. -/
theorem succWithin_ffsSoundGame {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (feigeFiatShamir G k).interactiveSpec Unit)) → Prop}
    {y : Fin k → G}
    (hy : y ∉ Interactive.language (fun (y : Fin k → G) (w : Finset (Fin k) × G) =>
      w.fst.Nonempty ∧ w.snd ^ 2 = ∏ i ∈ w.fst, y i)) :
    Game.SuccWithin (ffsSoundGame G k y) Within (fun _ _ => (2 : ℝ≥0)⁻¹ ^ k) := by
  intro n _ P _
  have hsound := (feigeFiatShamir_specialSoundness (G := G) (k := k)).sound Set.univ y hy Unit (P n)
  rw [← toOuterMeasure_ffsSoundGame_eq G k] at hsound
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcast : 1 / (Fintype.card (Fin k → Bool) : ℝ≥0∞) =
      (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
    rw [hcard, one_div, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast] at hsound
  exact ENNReal.coe_le_coe.mp hsound

end FeigeFiatShamirConcrete

end Cslib.Crypto.Protocols.SigmaProtocol
