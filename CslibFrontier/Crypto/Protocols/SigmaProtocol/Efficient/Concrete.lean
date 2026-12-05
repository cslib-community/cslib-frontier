/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Verifier
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Guessing
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete security, soundness, and sharpness for efficient Sigma protocols

This module develops concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds,
concrete-to-asymptotic bridges, and tight impossibility/separation attacks for word-encoded and
uniform strict PPT Sigma protocols (`CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient` and
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational`):

1. **Word-level and typed transcript indistinguishability (`Game.IndistinguishableWithin`):**
   - `wordTranscriptRealGame`, `wordTranscriptSimGame`: concrete distinguishing games between an
     encoded honest transcript `(P i).transcript x y c` and a word simulator program
     `program (i, enc.statement i y, enc.challenge i c)`.
   - `wordTranscript_advantage_le`, `wordTranscript_indistinguishableWithin`,
     `wordTranscript_indistinguishableWithin_of_simulator`: concrete advantage and
     `Game.IndistinguishableWithin` bounds over arbitrary `{Within}`, plus
     `Game.Indistinguishable` recovery along `Game.WithinTime` and `Game.WithinTimeUpTo`.
   - `simRejectErrorGame`, `simRejectError_succWithin`: concrete `Game.SuccWithin` acceptance-error
     bounds from `SimulatorRealizedBy.one_sub_le_accepts`.
2. **Concrete Attack Game 20.4 (`chvzkRealGame`, `chvzkSimGame`) and asymptotic recovery:**
   - `chvzk_indistinguishableWithin`, `EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin`:
     concrete Attack Game 20.4 `IndistinguishableWithin` bounds over arbitrary `{Within}`.
   - `WithinCHVZKPoly`, `CHVZKAdversary.IsPPT.exists_withinCHVZKPoly`: explicit polynomial
     step-budget predicate for two-stage Attack Game 20.4 adversaries.
   - `chvzk_computationalSpecialHVZK_of_indistinguishableWithin`,
     `chvzk_computationalSpecialHVZK_of_withinCHVZKPoly`: concrete-to-asymptotic recovery of
     `ComputationalSpecialHVZK` ([BonehShoup2023], Definition 20.6) from `IndistinguishableWithin`.
3. **Concrete verification, guessing sharpness, and PPT word-prover soundness (`Game.SuccWithin`):**
   - `wordVerifyErrorGame`, `wordVerifyError_succWithin`: `0`-error verification agreement for
     `VerifierRealizedBy` / `EfficientVerifier`.
   - `impersonationDirectGame`, `familyGuessingImpersonator`,
     `not_impersonationDirectGame_succWithin_lt_inv_card`: concrete `(M : ℝ≥0)⁻¹` guessing
     soundness lower bound and refutation over arbitrary `{Within}`.
   - `wordGuessingProver`, `isPPT_wordGuessingProver`, `wordAcceptanceGame`,
     `inv_card_sub_le_succProbability_wordAcceptanceGame`,
     `not_wordAcceptanceGame_succWithin_lt_inv_card_sub`,
     `wordAcceptanceGame_wordGuessingProver_eq_inv_card`: certified `MaliciousProver.IsPPT`
     word-level guessing soundness lower bound, refutation, and exact `(Fintype.card (C i))⁻¹`
     equality sharpness.
4. **Certified `IsPPT` broken-simulator and witness-leakage separations:**
   - `wordTargetDistinguisher` (`IsPPT encBool`),
     `not_wordTranscript_indistinguishableWithin_of_eq`: `1`-advantage word-transcript
     distinguishing separations.
   - `verifierCheckAdversary` (`CHVZKAdversary.IsPPT`),
     `not_chvzk_indistinguishableWithin_of_rejecting_sim`: `1`-advantage Attack Game 20.4 break
     for rejecting simulators against an `EfficientVerifier`.
   - `witnessPredAdversary` (`CHVZKAdversary.IsPPT`),
     `not_chvzk_indistinguishableWithin_of_witnessLeak`,
     `not_chvzk_indistinguishableWithin_of_witnessLeak_one`: `≥ 1/2` (against any simulator) and
     `= 1` witness-leakage breaks via polynomial-time transcript predicates.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscriptRealGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscriptSimGame`: concrete word-transcript
  indistinguishability games.
* `Cslib.Crypto.Protocols.SigmaProtocol.simRejectErrorGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordVerifyErrorGame`: concrete simulator-acceptance and
  word-verifier agreement games.
* `Cslib.Crypto.Protocols.SigmaProtocol.WithinCHVZKPoly`: explicit polynomial step-envelope
  predicate for `CHVZKAdversary`.
* `Cslib.Crypto.Protocols.SigmaProtocol.impersonationDirectGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordAcceptanceGame`: concrete direct-impersonation and
  word-acceptance games.
* `Cslib.Crypto.Protocols.SigmaProtocol.wordGuessingProver`: certified strict PPT `MaliciousProver`
  built from a uniform strict PPT word simulator and challenge sampler.
* `Cslib.Crypto.Protocols.SigmaProtocol.wordTargetDistinguisher`,
  `Cslib.Crypto.Protocols.SigmaProtocol.verifierCheckAdversary`,
  `Cslib.Crypto.Protocols.SigmaProtocol.witnessPredAdversary`: certified PPT concrete separation
  adversaries.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscript_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscript_indistinguishableWithin_of_simulator`:
  concrete word-level transcript indistinguishability over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.SigmaProtocol.chvzk_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SigmaProtocol.chvzk_computationalSpecialHVZK_of_withinCHVZKPoly`:
  concrete Attack Game 20.4 bounds and asymptotic `ComputationalSpecialHVZK` recovery.
* `Cslib.Crypto.Protocols.SigmaProtocol.not_impersonationDirectGame_succWithin_lt_inv_card`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordAcceptanceGame_wordGuessingProver_eq_inv_card`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_wordAcceptanceGame_succWithin_lt_inv_card_sub`:
  concrete `(Fintype.card C)⁻¹` guessing soundness sharpness bounds and exactness identities.
* `Cslib.Crypto.Protocols.SigmaProtocol.not_wordTranscript_indistinguishableWithin_of_eq`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_chvzk_indistinguishableWithin_of_rejecting_sim`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_chvzk_indistinguishableWithin_of_witnessLeak`:
  certified PPT broken-simulator and witness-leakage separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Definitions 2.8, 2.9, 19.4, 19.5, 20.6 and Exercise 19.7.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Turing.MultiTapeTM Interactive
open scoped ENNReal NNReal

section WordTranscript

variable {I : Type} {X Y T C Z : I → Type}

/-- Concrete word-level honest-transcript game: sample `(t, z) ← (P i).transcript x y c` and run
`D n` on the framed bit encoding `encProd encBits encBits (enc.commitment i t, enc.response i z)` of
the commitment and response words. -/
noncomputable def wordTranscriptRealGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)) (enc : Encoding I Y T C Z)
    (i : I) (x : X i) (y : Y i) (c : C i) (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game := do
  let tz ← (P i).transcript x y c
  ProbComp.eval (D n (encProd encBits encBits (enc.commitment i tz.1, enc.response i tz.2)))

/-- Concrete word-level simulated-transcript game: run `program (i, enc.statement i y,
enc.challenge i c)` and pass the framed encoded word `encProd encBits encBits w` to `D n`. -/
noncomputable def wordTranscriptSimGame
    (program : I × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (enc : Encoding I Y T C Z) (i : I) (y : Y i) (c : C i)
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game := do
  let w ← ProbComp.eval (program (i, enc.statement i y, enc.challenge i c))
  ProbComp.eval (D n (encProd encBits encBits w))

/-- Statistical distance between `(P i).transcript x y c` and `program` transfers directly to
word-transcript distinguishing advantage against any (possibly unbounded) distinguisher `D`. -/
theorem wordTranscript_advantage_le {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate program δ)
    {i : I} {x : X i} {y : Y i} (hxy : R i x y) (c : C i)
    {ε : ℝ≥0} (hδ : δ i ≤ ε) (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage (wordTranscriptRealGame P enc i x y c D n)
      (wordTranscriptSimGame program enc i y c D n) ≤ ε := by
  have hreal : wordTranscriptRealGame P enc i x y c D n =
      ((simulate i y c).map (Prod.map (enc.commitment i) (enc.response i))).bind
        fun w => ProbComp.eval (D n (encProd encBits encBits w)) := by
    simp only [wordTranscriptRealGame, (hS i).transcript_eq x y hxy c, PMF.monad_bind_eq_bind,
      PMF.bind_map]
    rfl
  rw [hreal]
  exact Game.advantage_bind_le_of_closeTo ((hword i y c).mono hδ) _

/-- Concrete word-transcript `Game.IndistinguishableWithin` over arbitrary `{Within}`. -/
theorem wordTranscript_indistinguishableWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate program δ)
    {i : I} {x : X i} {y : Y i} (hxy : R i x y) (c : C i)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (hδ : ∀ n r, δ i ≤ ε n r) :
    Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
      (wordTranscriptSimGame program enc i y c) Within ε :=
  fun n r D _ => wordTranscript_advantage_le hS hword hxy c (hδ n r) D n

/-- Recover asymptotic `Game.Indistinguishable ... (IsPPT encBool)` for word transcripts from any
`(Game.WithinTimeUpTo encBool auxLen, ε)` bound with negligible `ε` along polynomial clocks. -/
theorem wordTranscript_indistinguishable_isPPT_of_withinTimeUpTo
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {enc : Encoding I Y T C Z}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    {i : I} {x : X i} {y : Y i} {c : C i}
    {auxLen : ℕ → ℕ} (haux : PolynomiallyBounded auxLen) (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
      (wordTranscriptSimGame program enc i y c) (Game.WithinTimeUpTo encBool auxLen) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    Game.Indistinguishable (wordTranscriptRealGame P enc i x y c)
      (wordTranscriptSimGame program enc i y c) (IsPPT encBool) :=
  Game.Indistinguishable.of_timeBounded_upTo auxLen haux ε h hneg

/-- Recover asymptotic `Game.Indistinguishable ... (IsPPT encBool)` from `Game.WithinTime`. -/
theorem wordTranscript_indistinguishable_isPPT_of_withinTime
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {enc : Encoding I Y T C Z}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    {i : I} {x : X i} {y : Y i} {c : C i} (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
      (wordTranscriptSimGame program enc i y c) (Game.WithinTime encBool) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    Game.Indistinguishable (wordTranscriptRealGame P enc i x y c)
      (wordTranscriptSimGame program enc i y c) (IsPPT encBool) :=
  Game.Indistinguishable.of_timeBounded ε h hneg

/-- Every uniform strict PPT typed simulator `sim` realizing `simulate` up to `δ` yields a uniform
strict PPT word program realizing `(P i).transcript` in `Game.IndistinguishableWithin` over
arbitrary `{Within}`. -/
theorem wordTranscript_indistinguishableWithin_of_simulator {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hppt : Simulator.IsPPT enc sim) (hreal : SimulatorRealizedBy simulate sim δ)
    {i : I} {x : X i} {y : Y i} (hxy : R i x y) (c : C i)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (hδ : ∀ n r, δ i ≤ ε n r) :
    ∃ program : I × List Bool × List Bool → ProbComp (List Bool × List Bool),
      IsPPTOn (encSimulatorWordInput enc.index) (encProd encBits encBits) program ∧
      Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
        (wordTranscriptSimGame program enc i y c) Within ε := by
  obtain ⟨program, hprog, hword⟩ := hreal.exists_word hppt
  exact ⟨program, hprog, wordTranscript_indistinguishableWithin hS hword hxy c Within ε hδ⟩

/-- Concrete simulator rejection game: runs `sim i y c`, returns `false` if `(P i).verify` accepts,
and invokes the postprocessor `A` on the rejecting pair otherwise. -/
noncomputable def simRejectErrorGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (sim : Simulator I Y T C Z) (i : I) (y : Y i) (c : C i)
    (A : T i × Z i → ProbComp Bool) (_ : ℕ) : Game := do
  let tz ← ProbComp.eval (sim i y c)
  if (P i).verify y tz.1 c tz.2 then return false else ProbComp.eval (A tz)

/-- A simulator realizing a perfect special HVZK simulator up to `δ i` fails verification with
probability at most `δ i`. -/
theorem simRejectError_succProbability_le {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ) (i : I) (y : Y i) (c : C i)
    {ε : ℝ≥0} (hδ : δ i ≤ ε) (A : T i × Z i → ProbComp Bool) (n : ℕ) :
    Game.succProbability (simRejectErrorGame P sim i y c A n) ≤ ε := by
  have hacc := hreal.one_sub_le_accepts hS i y c
  have hcompl := Probability.PMF.toOuterMeasure_compl_le_one_sub
    (ProbComp.eval (sim i y c)) {tz | (P i).Accepts y tz.1 c tz.2} hacc
  have hsub : (1 : ℝ≥0∞) - (1 - δ i) ≤ δ i :=
    tsub_le_iff_left.mpr <| by simpa [add_comm] using (le_tsub_add : (1 : ℝ≥0∞) ≤ (1 - δ i) + δ i)
  have hnot : (ProbComp.eval (sim i y c)).toOuterMeasure
      {tz | (P i).Accepts y tz.1 c tz.2}ᶜ ≤ ε :=
    hcompl.trans (hsub.trans hδ)
  have hgame : (simRejectErrorGame P sim i y c A n) true ≤
      (ProbComp.eval (sim i y c)).toOuterMeasure {tz | (P i).Accepts y tz.1 c tz.2}ᶜ := by
    simp only [simRejectErrorGame, PMF.monad_bind_eq_bind, PMF.bind_apply,
      PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq,
      SigmaProtocol.Accepts]
    refine tsum_le_tsum fun tz => ?_
    by_cases hacc' : (P i).verify y tz.1 c tz.2 = true
    · simp [hacc']
    · simp only [hacc', Bool.false_eq_true, ↓reduceIte, not_false_eq_true]
      simpa using mul_le_of_le_one_right (by positivity)
        (PMF.coe_le_one (ProbComp.eval (A tz)) true)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  exact hgame.trans hnot

/-- Concrete `Game.SuccWithin` acceptance-error bound for `simRejectErrorGame` over arbitrary
`{Within}`. -/
theorem simRejectError_succWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ) (i : I) (y : Y i) (c : C i)
    (Within : ℕ → Resource → (T i × Z i → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (hδ : ∀ n r, δ i ≤ ε n r) :
    Game.SuccWithin (simRejectErrorGame P sim i y c) Within ε :=
  fun n r A _ => simRejectError_succProbability_le hS hreal i y c (hδ n r) A n

end WordTranscript

section ConcreteCHVZK

variable {I : Type} {X Y T C Z : I → Type} {σ : Type}

/-- Explicit polynomial step-budget predicate for a two-stage Attack Game 20.4 adversary
`CHVZKAdversary`: both `choose` and `guess` run in halting steps bounded by
`r.1 * (encodedLength + 1) ^ r.2`. -/
def WithinCHVZKPoly (enc : Encoding I Y T C Z) (encW : ∀ i, X i ↪ List Bool)
    (encσ : σ ↪ List Bool) (_ : ℕ) (r : ℕ × ℕ) (A : CHVZKAdversary I X Y T C Z σ) : Prop :=
  (∃ Tc, (∀ p : ℕ × I, Tc p ≤ r.1 * ((encProd encUnary enc.index p).length + 1) ^ r.2) ∧
    ComputesInTimeOn (encProd encUnary enc.index) (encProd (encProd encBits encBits) encσ) Tc
      fun (⟨n, i⟩ : ℕ × I) =>
        (fun ⟨⟨x, y⟩, state⟩ => ((encW i x, enc.statement i y), state)) <$> (A n i).choose ()) ∧
  (∃ Tg, (∀ g : CHVZKGuessInput I T C Z σ,
      Tg g ≤ r.1 * ((encCHVZKGuessInput enc encσ g).length + 1) ^ r.2) ∧
    ComputesInTimeOn (encCHVZKGuessInput enc encσ) encBool Tg
      fun g => (A g.secParam g.index).guess g.state (g.commitment, g.challenge, g.response))

/-- Every `CHVZKAdversary.IsPPT` adversary satisfies `WithinCHVZKPoly` for a fixed pair
`(c, d) : ℕ × ℕ` uniformly across all security parameters `n`. -/
theorem CHVZKAdversary.IsPPT.exists_withinCHVZKPoly {enc : Encoding I Y T C Z}
    {encW : ∀ i, X i ↪ List Bool} {encσ : σ ↪ List Bool}
    {A : CHVZKAdversary I X Y T C Z σ} (hA : CHVZKAdversary.IsPPT enc encW encσ A) :
    ∃ r : ℕ × ℕ, ∀ n, WithinCHVZKPoly enc encW encσ n r A := by
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  refine ⟨(max cc cg, max dc dg), fun _ => ⟨⟨Tc, fun p => ?_, hcompC⟩, ⟨Tg, fun g => ?_, hcompG⟩⟩⟩
  · exact (hlec p).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  · exact (hleg g).trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

/-- Concrete Attack Game 20.4 `IndistinguishableWithin` over arbitrary `{Within}` from a
statistical simulator realization `SimulatorRealizedBy simulate sim δ`. -/
theorem chvzk_indistinguishableWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {setup : ℕ → PMF I}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (Within : ℕ → Resource → CHVZKAdversary I X Y T C Z σ → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hδ : ∀ n r, ∀ i ∈ (setup n).support, δ i ≤ ε n r) :
    Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := σ))
      (chvzkSimGame R setup sim (σ := σ)) Within ε :=
  fun n r A _ => hreal.advantage_chvzkGame_le hS (hδ n r) A

/-- Every `EfficientSpecialHVZK` protocol yields a strict PPT simulator with concrete
`Game.IndistinguishableWithin` security in Attack Game 20.4 over arbitrary `{Within}`. -/
theorem EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {δ : I → ℝ≥0∞}
    (h : EfficientSpecialHVZK P R enc simulate δ) (setup : ℕ → PMF I)
    {Resource : Type*} (Within : ℕ → Resource → CHVZKAdversary I X Y T C Z σ → Prop)
    (ε : ℕ → Resource → ℝ≥0) (hδ : ∀ n r, ∀ i ∈ (setup n).support, δ i ≤ ε n r) :
    ∃ sim : Simulator I Y T C Z, Simulator.IsPPT enc sim ∧
      (∀ i y c, 1 - δ i ≤
        (ProbComp.eval (sim i y c)).toOuterMeasure {tz | (P i).Accepts y tz.1 c tz.2}) ∧
      Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := σ))
        (chvzkSimGame R setup sim (σ := σ)) Within ε := by
  obtain ⟨sim, hppt, hreal⟩ := h.realized
  exact ⟨sim, hppt, hreal.one_sub_le_accepts h.specialHVZK,
    chvzk_indistinguishableWithin h.specialHVZK hreal Within ε hδ⟩

/-- **Concrete-to-asymptotic recovery of `ComputationalSpecialHVZK`** ([BonehShoup2023],
Definition 20.6): concrete `Game.IndistinguishableWithin` security in Attack Game 20.4 across
polynomial resource schedules recovers asymptotic `ComputationalSpecialHVZK`. -/
theorem chvzk_computationalSpecialHVZK_of_indistinguishableWithin
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, X i ↪ List Bool}
    {setup : ℕ → PMF I} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hppt : Simulator.IsPPT enc sim)
    (hacc : ∀ i y c, 1 - δ i ≤
      (ProbComp.eval (sim i y c)).toOuterMeasure {tz | (P i).Accepts y tz.1 c tz.2})
    {Resource : Type*}
    (Within : ∀ {τ : Type}, (τ ↪ List Bool) → ℕ → Resource → CHVZKAdversary I X Y T C Z τ → Prop)
    (PolyResource : (ℕ → Resource) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hbound : ∀ {τ : Type} (encτ : τ ↪ List Bool),
      Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := τ))
        (chvzkSimGame R setup sim (σ := τ)) (Within encτ) ε)
    (hsched : ∀ {τ : Type} (encτ : τ ↪ List Bool) (A : CHVZKAdversary I X Y T C Z τ),
      CHVZKAdversary.IsPPT enc encW encτ A →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within encτ n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    ComputationalSpecialHVZK P R enc encW setup sim δ where
  ppt := hppt
  accepts := hacc
  indistinguishable encτ :=
    (hbound encτ).indistinguishable PolyResource (hsched encτ) hneg

/-- Concrete polynomial step-budget `WithinCHVZKPoly` security with negligible error for every fixed
`(c, d) : ℕ × ℕ` implies `ComputationalSpecialHVZK`. -/
theorem chvzk_computationalSpecialHVZK_of_withinCHVZKPoly
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, X i ↪ List Bool}
    {setup : ℕ → PMF I} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hppt : Simulator.IsPPT enc sim)
    (hacc : ∀ i y c, 1 - δ i ≤
      (ProbComp.eval (sim i y c)).toOuterMeasure {tz | (P i).Accepts y tz.1 c tz.2})
    (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hbound : ∀ {τ : Type} (encτ : τ ↪ List Bool),
      Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := τ))
        (chvzkSimGame R setup sim (σ := τ)) (WithinCHVZKPoly enc encW encτ) ε)
    (hneg : ∀ r : ℕ × ℕ, Negligible (fun n => ε n r)) :
    ComputationalSpecialHVZK P R enc encW setup sim δ :=
  chvzk_computationalSpecialHVZK_of_indistinguishableWithin hppt hacc
    (Within := fun encτ => WithinCHVZKPoly enc encW encτ)
    (PolyResource := fun s => ∃ r : ℕ × ℕ, s = fun _ => r) ε hbound
    (fun _ A hA => by
      obtain ⟨r, hr⟩ := hA.exists_withinCHVZKPoly
      exact ⟨fun _ => r, ⟨r, rfl⟩, hr⟩)
    (fun _ ⟨r, hr⟩ => by simpa [hr] using hneg r)

end ConcreteCHVZK

section VerificationAndGuessing

variable {I : Type} {X Y T C Z : I → Type}

/-- Concrete word-verifier discrepancy game: returns `false` when `verWord` agrees with
`(P i).verify` on encoded `(y, t, c, z)`, and passes `(P i).verify y t c z` to `A` otherwise. -/
noncomputable def wordVerifyErrorGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)) (enc : Encoding I Y T C Z)
    (verWord : I × List Bool × List Bool × List Bool × List Bool → Bool)
    (i : I) (y : Y i) (t : T i) (c : C i) (z : Z i)
    (A : Bool → ProbComp Bool) (_ : ℕ) : Game :=
  if verWord (i, enc.statement i y, enc.commitment i t, enc.challenge i c, enc.response i z) ==
      (P i).verify y t c z
  then PMF.pure false
  else ProbComp.eval (A ((P i).verify y t c z))

/-- `VerifierRealizedBy P enc verWord` yields `0`-error concrete `Game.SuccWithin` verification
consistency over arbitrary `{Within}`. -/
theorem wordVerifyError_succWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {enc : Encoding I Y T C Z}
    {verWord : I × List Bool × List Bool × List Bool × List Bool → Bool}
    (hver : VerifierRealizedBy P enc verWord) (i : I) (y : Y i) (t : T i) (c : C i) (z : Z i)
    (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    Game.SuccWithin (wordVerifyErrorGame P enc verWord i y t c z) Within (fun _ _ => 0) := by
  intro _ _ _ _
  simp [wordVerifyErrorGame, hver i y t c z, Game.succProbability]

/-- An `EfficientVerifier` yields a deterministic polynomial-time word verifier with `0`-error
`wordVerifyErrorGame` consistency. -/
theorem EfficientVerifier.exists_wordVerifyError_succWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {enc : Encoding I Y T C Z}
    (h : EfficientVerifier P enc) (i : I) (y : Y i) (t : T i) (c : C i) (z : Z i)
    (Within : ℕ → Resource → (Bool → ProbComp Bool) → Prop) :
    ∃ verWord : I × List Bool × List Bool × List Bool × List Bool → Bool,
      ComputableInPolyTime verWord
        (encProd enc.index (encProd encBits (encProd encBits (encProd encBits encBits))))
        encBool ∧
      Game.SuccWithin (wordVerifyErrorGame P enc verWord i y t c z) Within (fun _ _ => 0) := by
  obtain ⟨verWord, hcomp, hver⟩ := h
  exact ⟨verWord, hcomp, wordVerifyError_succWithin hver i y t c z Within⟩

/-- Indexed family direct-impersonation experiment: sample `i ← setup n` and run `(P i).directAttack
(keyGen i) (A n i)`. -/
noncomputable def impersonationDirectGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (keyGen : ∀ i, PMF (X i × Y i)) (setup : ℕ → PMF I)
    (A : ℕ → (i : I) → Impersonator (Y i) (T i) (C i) (Z i)) (n : ℕ) : Game := do
  let i ← setup n
  (P i).directAttack (keyGen i) (A n i)

/-- Family wrapper lifting a per-index accepting simulator `simulate i` to the direct guessing
impersonator `guessingImpersonator (simulate i)`. -/
noncomputable def familyGuessingImpersonator
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (simulate : ∀ i, Y i → C i → PMF (T i × Z i)) :
    ℕ → (i : I) → Impersonator (Y i) (T i) (C i) (Z i) :=
  fun _ i => guessingImpersonator (simulate i)

/-- **Uniform `(M : ℝ≥0)⁻¹` guessing lower bound** across `setup n` whenever every index `i` in
`(setup n).support` has challenge space cardinality at most `M`. -/
theorem inv_card_le_succProbability_impersonationDirectGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (keyGen : ∀ i, PMF (X i × Y i)) (setup : ℕ → PMF I)
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    (hsim : ∀ i y c, ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    {n M : ℕ} (hM : ∀ i ∈ (setup n).support, Fintype.card (C i) ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability
      (impersonationDirectGame P keyGen setup (familyGuessingImpersonator simulate) n) := by
  obtain ⟨i₀, hi₀⟩ := (setup n).support_nonempty
  have hMnz : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Fintype.card_pos (hM i₀ hi₀))
  have hMnzR : (M : ℝ≥0) ≠ 0 := by exact_mod_cast hMnz
  have hpos : ∀ i ∈ (setup n).support, (M : ℝ≥0∞)⁻¹ ≤
      (P i).directAttack (keyGen i) (guessingImpersonator (simulate i)) true := by
    intro i hi
    have hcard := inv_card_le_succProbability_directAttack_guessingImpersonator (P i)
      (hsim i) (keyGen i)
    have hcnz : (Fintype.card (C i) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hcoe : (Fintype.card (C i) : ℝ≥0∞)⁻¹ ≤
        (P i).directAttack (keyGen i) (guessingImpersonator (simulate i)) true := by
      have h1 := ENNReal.coe_le_coe.mpr hcard
      rwa [Game.coe_succProbability_ennreal, ENNReal.coe_inv hcnz, ENNReal.coe_natCast] at h1
    refine le_trans ?_ hcoe
    rw [ENNReal.inv_le_inv]
    exact_mod_cast hM i hi
  have hbind : (M : ℝ≥0∞)⁻¹ ≤
      (impersonationDirectGame P keyGen setup (familyGuessingImpersonator simulate) n) true := by
    simp only [impersonationDirectGame, familyGuessingImpersonator, PMF.monad_bind_eq_bind]
    exact Probability.PMF.le_bind_apply_on_support _ hpos
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_inv hMnzR,
    ENNReal.coe_natCast]
  exact hbind

/-- Concrete **`(M : ℝ≥0)⁻¹` guessing soundness sharpness refutation** over arbitrary `{Within}`:
no `SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` can hold when `Within` admits
`familyGuessingImpersonator simulate`. -/
theorem not_impersonationDirectGame_succWithin_lt_inv_card {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (keyGen : ∀ i, PMF (X i × Y i)) (setup : ℕ → PMF I)
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    (hsim : ∀ i y c, ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    {Within : ℕ → Resource → (ℕ → (i : I) → Impersonator (Y i) (T i) (C i) (Z i)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ M : ℕ} {r : Resource}
    (hM : ∀ i ∈ (setup κ).support, Fintype.card (C i) ≤ M)
    (hA : Within κ r (familyGuessingImpersonator simulate)) (hlt : ε κ r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (impersonationDirectGame P keyGen setup) Within ε := fun h =>
  not_lt_of_ge ((inv_card_le_succProbability_impersonationDirectGame keyGen setup hsim hM).trans
    (h κ r _ hA)) hlt

/-- Certified word-level guessing prover (`MaliciousProver I`): samples an encoded challenge
word `c ← enc.challenge i <$> sampleChallenge i` and runs the word simulator `wordSim (i, y, c)`
without using any witness; responds with the simulated response regardless of the verifier's
challenge. -/
def wordGuessingProver (enc : Encoding I Y T C Z)
    (sampleChallenge : ∀ i, ProbComp (C i))
    (wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    MaliciousProver I where
  commit i y := do
    let c ← enc.challenge i <$> sampleChallenge i
    wordSim (i, y, c)
  respond _ z _ := pure z

/-- **`wordGuessingProver` is uniform strict PPT** whenever `sampleChallenge` writes encoded
challenges in uniform strict PPT and `wordSim` is uniform strict PPT on
`encSimulatorWordInput enc.index`. -/
theorem isPPT_wordGuessingProver {enc : Encoding I Y T C Z}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    (hchall : IsPPTOn enc.index encBits fun i => enc.challenge i <$> sampleChallenge i)
    (hsim : IsPPTOn (encSimulatorWordInput enc.index) (encProd encBits encBits) wordSim) :
    (wordGuessingProver enc sampleChallenge wordSim).IsPPT enc.index where
  commit := by
    change IsPPTOn (encProd enc.index encBits) (encProd encBits encBits) fun p : I × List Bool => do
      let c ← (fun i => enc.challenge i <$> sampleChallenge i) p.1
      wordSim (p.1, p.2, c)
    ppt
  respond := by
    change IsPPTOn (encProd enc.index (encProd encBits encBits)) encBits
      fun p : I × List Bool × List Bool => pure p.2.1
    fun_prop

/-- Concrete word-acceptance experiment against the honest uniform verifier at `(i, y)`. -/
noncomputable def wordAcceptanceGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] (enc : Encoding I Y T C Z)
    (i : I) (y : Y i) (A : MaliciousProver I) (_ : ℕ) : Game :=
  acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))

private noncomputable def simulatedWordAcceptance [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)) (enc : Encoding I Y T C Z)
    (simulate : ∀ i, Y i → C i → PMF (T i × Z i)) (i : I) (y : Y i) : Game :=
  open Classical in
  (PMF.uniformOfFintype (C i)).bind fun c₀ =>
    ((simulate i y c₀).map (Prod.map (enc.commitment i) (enc.response i))).bind fun tz =>
      (PMF.uniformOfFintype (C i)).bind fun c =>
        PMF.pure (decide (AcceptsWord P enc i y tz.1 c tz.2))

private theorem wordAcceptanceGame_wordGuessingProver_eq [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)) (enc : Encoding I Y T C Z)
    {sampleChallenge : ∀ i, ProbComp (C i)}
    (wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool))
    {i : I} (huni : ProbComp.eval (sampleChallenge i) = PMF.uniformOfFintype (C i))
    (y : Y i) (n : ℕ) :
    wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n =
      open Classical in
      (PMF.uniformOfFintype (C i)).bind fun c₀ =>
        (ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀))).bind fun tz =>
          (PMF.uniformOfFintype (C i)).bind fun c =>
            PMF.pure (decide (AcceptsWord P enc i y tz.1 c tz.2)) := by
  classical
  simp only [pmf_norm, wordAcceptanceGame, acceptanceGame, wordGuessingProver, huni, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]

/-- Under `WordSimulatorRealizedBy enc simulate wordSim δ` and uniform `sampleChallenge`, the
certified PPT `wordGuessingProver` succeeds in `wordAcceptanceGame` with probability at least
`(Fintype.card (C i) : ℝ≥0)⁻¹ - ε` whenever `δ i ≤ ε`. -/
theorem inv_card_sub_le_succProbability_wordAcceptanceGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    (hsim : ∀ i y c, ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {i : I} (huni : ProbComp.eval (sampleChallenge i) = PMF.uniformOfFintype (C i))
    (y : Y i) {ε : ℝ≥0} (hδ : δ i ≤ ε) (n : ℕ) :
    (Fintype.card (C i) : ℝ≥0)⁻¹ - ε ≤ Game.succProbability
      (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) := by
  classical
  have hideal : (Fintype.card (C i) : ℝ≥0∞)⁻¹ ≤
      (simulatedWordAcceptance P enc simulate i y) true := by
    refine Probability.PMF.le_bind_apply_on_support _ fun c₀ _ => ?_
    refine Probability.PMF.le_bind_apply_on_support _ fun w hw => ?_
    obtain ⟨⟨t, z⟩, htz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ c₀)
    have hacc : AcceptsWord P enc i y (enc.commitment i t) c₀ (enc.response i z) :=
      ⟨t, z, rfl, rfl, hsim i y c₀ (t, z) htz⟩
    simp [hacc, Probability.PMF.uniformOfFintype_apply]
  have hclose : CloseTo (simulatedWordAcceptance P enc simulate i y)
      (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) ε := by
    rw [wordAcceptanceGame_wordGuessingProver_eq P enc wordSim huni]
    exact CloseTo.bind_right _ fun c₀ _ => ((hword i y c₀).mono hδ).bind_left _
  have hreal : (Fintype.card (C i) : ℝ≥0∞)⁻¹ ≤
      (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) true +
        ε := by
    have h1 := hclose {true}
    simp only [PMF.toOuterMeasure_apply_singleton] at h1
    exact hideal.trans h1
  rw [tsub_le_iff_right, ← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal]
  have hne : (Fintype.card (C i) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [ENNReal.coe_inv hne] using hreal

/-- Refuting `Game.SuccWithin` below `(Fintype.card (C i) : ℝ≥0)⁻¹ - ε` using the certified strict
PPT `wordGuessingProver` over arbitrary `{Within}`. -/
theorem not_wordAcceptanceGame_succWithin_lt_inv_card_sub {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    (hsim : ∀ i y c, ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {i : I} (huni : ProbComp.eval (sampleChallenge i) = PMF.uniformOfFintype (C i))
    (y : Y i) {errBound : ℝ≥0} (hδ : δ i ≤ errBound)
    {Within : ℕ → Resource → MaliciousProver I → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (wordGuessingProver enc sampleChallenge wordSim))
    (hlt : ε κ r < (Fintype.card (C i) : ℝ≥0)⁻¹ - errBound) :
    ¬ Game.SuccWithin (wordAcceptanceGame P enc i y) Within ε := fun h =>
  not_lt_of_ge ((inv_card_sub_le_succProbability_wordAcceptanceGame hsim hword huni y hδ κ).trans
    (h κ r _ hA)) hlt

/-- **Exact `(Fintype.card (C i) : ℝ≥0)⁻¹` sharpness equality** on the certified strict PPT prover
`wordGuessingProver`: when `wordSim` matches `simulate` exactly (`δ = 0`) and `simulate i y c₀`
only generates `(t, z)` accepted at challenge `c₀`, `wordAcceptanceGame` succeeds with probability
*equal* to `(Fintype.card (C i) : ℝ≥0)⁻¹`. -/
theorem wordAcceptanceGame_wordGuessingProver_eq_inv_card
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {i : I} {y : Y i}
    (huni : ProbComp.eval (sampleChallenge i) = PMF.uniformOfFintype (C i))
    (hexact : ∀ c₀, ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀)) =
      (simulate i y c₀).map (Prod.map (enc.commitment i) (enc.response i)))
    (huniq : ∀ c₀, ∀ tz ∈ (simulate i y c₀).support, ∀ c,
      (P i).Accepts y tz.1 c tz.2 ↔ c = c₀) (n : ℕ) :
    Game.succProbability
        (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) =
      (Fintype.card (C i) : ℝ≥0)⁻¹ := by
  classical
  have hprob : (wordAcceptanceGame P enc i y
      (wordGuessingProver enc sampleChallenge wordSim) n) true = (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by
    rw [wordAcceptanceGame_wordGuessingProver_eq P enc wordSim huni]
    refine Probability.PMF.bind_apply_of_forall _ fun c₀ => ?_
    rw [hexact c₀]
    have hinner : ∀ w ∈ ((simulate i y c₀).map
        (Prod.map (enc.commitment i) (enc.response i))).support,
        ((PMF.uniformOfFintype (C i)).bind fun c =>
          PMF.pure (decide (AcceptsWord P enc i y w.1 c w.2))) true =
          (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by
      intro w hw
      obtain ⟨⟨t, z⟩, htz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)]
      rw [tsum_eq_single c₀]
      · have hacc : AcceptsWord P enc i y (enc.commitment i t) c₀ (enc.response i z) :=
          ⟨t, z, rfl, rfl, (huniq c₀ (t, z) htz c₀).mpr rfl⟩
        simp [hacc, Probability.PMF.uniformOfFintype_apply]
      · intro c hc
        have hnot : ¬ AcceptsWord P enc i y (enc.commitment i t) c (enc.response i z) := by
          rintro ⟨t', z', ht', hz', hacc'⟩
          have ht'' := (enc.commitment i).injective ht'
          have hz'' := (enc.response i).injective hz'
          rw [ht'', hz''] at hacc'
          exact hc ((huniq c₀ (t, z) htz c).mp hacc')
        simp [hnot]
    rw [PMF.bind_apply]
    have hterm : ∀ w,
        ((simulate i y c₀).map (Prod.map (enc.commitment i) (enc.response i))) w *
          ((PMF.uniformOfFintype (C i)).bind fun c =>
            PMF.pure (decide (AcceptsWord P enc i y w.1 c w.2))) true =
          ((simulate i y c₀).map (Prod.map (enc.commitment i) (enc.response i))) w *
            (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by
      intro w
      by_cases hw : w ∈ ((simulate i y c₀).map
          (Prod.map (enc.commitment i) (enc.response i))).support
      · rw [hinner w hw]
      · simp only [PMF.mem_support_iff, not_not] at hw
        rw [hw, zero_mul, zero_mul]
    rw [tsum_congr hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, hprob]
  have hne : (Fintype.card (C i) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv hne, ENNReal.toNNReal_coe]

end VerificationAndGuessing

section Attacks

variable {I : Type} {X Y T C Z : I → Type}

/-- Certified strict PPT word distinguisher comparing the framed transcript word against
`target`. -/
def wordTargetDistinguisher (target : List Bool) : ℕ → List Bool → ProbComp Bool :=
  fun _ w => pure (decide (w = target))

/-- `wordTargetDistinguisher target` is uniform strict PPT (`IsPPT encBool`). -/
theorem isPPT_wordTargetDistinguisher (target : List Bool) :
    IsPPT encBool (wordTargetDistinguisher target) := by
  unfold wordTargetDistinguisher
  ppt

/-- When `(P i).transcript x y c` puts probability `1` on `(t₀, z₀)` and `program` puts probability
`0` on the corresponding word pair, `wordTargetDistinguisher` achieves exact advantage `1`,
refuting `Game.IndistinguishableWithin` over arbitrary `{Within}`. -/
theorem not_wordTranscript_indistinguishableWithin_of_eq {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {enc : Encoding I Y T C Z}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    {i : I} {x : X i} {y : Y i} {c : C i} {t₀ : T i} {z₀ : Z i}
    (hreal : (P i).transcript x y c = PMF.pure (t₀, z₀))
    (hsim : (enc.commitment i t₀, enc.response i z₀) ∉
      (ProbComp.eval (program (i, enc.statement i y, enc.challenge i c))).support)
    {Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hD : Within κ r (wordTargetDistinguisher
      (encProd encBits encBits (enc.commitment i t₀, enc.response i z₀))))
    (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
        (wordTranscriptSimGame program enc i y c) Within ε := by
  set target := encProd encBits encBits (enc.commitment i t₀, enc.response i z₀)
  have h1 : wordTranscriptRealGame P enc i x y c (wordTargetDistinguisher target) κ =
      PMF.pure true := by
    simp [wordTranscriptRealGame, hreal, wordTargetDistinguisher, target]
  have h0 : wordTranscriptSimGame program enc i y c (wordTargetDistinguisher target) κ =
      PMF.pure false := by
    simp only [wordTranscriptSimGame, wordTargetDistinguisher, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw => ?_
    have hne : encProd encBits encBits w ≠ target :=
      (encProd encBits encBits).injective.ne fun heq => hsim (heq ▸ hw)
    exact congrArg PMF.pure (decide_eq_false hne)
  have hadv : Game.advantage
      (wordTranscriptRealGame P enc i x y c (wordTargetDistinguisher target) κ)
      (wordTranscriptSimGame program enc i y c (wordTargetDistinguisher target) κ) = 1 := by
    rw [h1, h0]
    simp [Game.succProbability]
  intro h
  exact not_lt_of_ge (hadv ▸ h κ r _ hD) hlt

/-- Certified Attack Game 20.4 adversary submitting `(x₀, y₀)` and checking the polynomial-time
word verifier `verWord` on the received conversation. -/
def verifierCheckAdversary
    (enc : Encoding I Y T C Z)
    (verWord : I × List Bool × List Bool × List Bool × List Bool → Bool)
    (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i) :
    CHVZKAdversary I X Y T C Z Unit :=
  fun _ i =>
    { choose := fun _ => pure ((x₀ i, y₀ i), ())
      guess := fun _ ⟨t, c, z⟩ =>
        pure (verWord (i, enc.statement i (y₀ i), enc.commitment i t,
          enc.challenge i c, enc.response i z)) }

/-- Whenever `(x₀, y₀)` is computable in polynomial time on encoded indices and `verWord` is
computable in polynomial time, `verifierCheckAdversary` satisfies `CHVZKAdversary.IsPPT`. -/
theorem isPPT_verifierCheckAdversary {enc : Encoding I Y T C Z} {encW : ∀ i, X i ↪ List Bool}
    {verWord : I × List Bool × List Bool × List Bool × List Bool → Bool}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}
    (hx₀ : ComputableInPolyTime (fun p : ℕ × I => encW p.2 (x₀ p.2))
      (encProd encUnary enc.index) encBits)
    (hy₀ : ComputableInPolyTime (fun p : ℕ × I => enc.statement p.2 (y₀ p.2))
      (encProd encUnary enc.index) encBits)
    (hy₀_guess : ComputableInPolyTime (fun i : I => enc.statement i (y₀ i))
      enc.index encBits)
    (hver : ComputableInPolyTime verWord
      (encProd enc.index (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool) :
    CHVZKAdversary.IsPPT enc encW encUnit
      (verifierCheckAdversary enc verWord x₀ y₀) where
  choose := by
    refine (((hx₀.prod hy₀).prod (ComputableInPolyTime.const ())).isPPTOn).congr
      fun ⟨n, i⟩ => congrArg ProbComp.eval ?_
    simp [verifierCheckAdversary]
  guess := by
    have hg : ComputableInPolyTime
        (fun g : CHVZKGuessInput I T C Z Unit => g)
        (encCHVZKGuessInput enc encUnit) (encCHVZKGuessInput enc encUnit) :=
      ComputableInPolyTime.id'
    have hi := encCHVZKGuessInput_index_polyTime enc encUnit hg
    have ht := encCHVZKGuessInput_commitment_polyTime enc encUnit hg
    have hc := encCHVZKGuessInput_challenge_polyTime enc encUnit hg
    have hz := encCHVZKGuessInput_response_polyTime enc encUnit hg
    have hystmt := hy₀_guess.comp hi
    have harg := hi.prod (hystmt.prod (ht.prod (hc.prod hz)))
    refine (hver.comp harg).isPPTOn.congr fun g => congrArg ProbComp.eval ?_
    simp [verifierCheckAdversary]

/-- If `(P i₀)` is `Complete` on `R i₀` and a candidate simulator `sim` rejects at `(i₀, y₀)` with
probability `1`, `verifierCheckAdversary` achieves exact advantage `1` in Attack Game 20.4. -/
theorem advantage_chvzk_verifierCheck_eq_one_of_reject
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {verWord : I × List Bool × List Bool × List Bool × List Bool → Bool}
    (hver : VerifierRealizedBy P enc verWord)
    {i₀ : I} (hcomp : (P i₀).Complete (R i₀))
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} (hxy : R i₀ (x₀ i₀) (y₀ i₀))
    {sim : Simulator I Y T C Z}
    (hrej : ∀ c, ∀ tz ∈ (ProbComp.eval (sim i₀ (y₀ i₀) c)).support,
      ¬ (P i₀).Accepts (y₀ i₀) tz.1 c tz.2) (n : ℕ) :
    Game.advantage
      (chvzkRealGame P R (fun _ => PMF.pure i₀) (verifierCheckAdversary enc verWord x₀ y₀) n)
      (chvzkSimGame R (fun _ => PMF.pure i₀) sim (verifierCheckAdversary enc verWord x₀ y₀) n) =
      1 := by
  have hreal : chvzkRealGame P R (fun _ => PMF.pure i₀)
      (verifierCheckAdversary enc verWord x₀ y₀) n = PMF.pure true := by
    simp only [pmf_norm, chvzkRealGame, chvzkExperiment, verifierCheckAdversary, hxy, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun conv hconv => ?_
    have hacc : (P i₀).verify (y₀ i₀) conv.1 conv.2.1 conv.2.2 = true :=
      hcomp.accepts_of_mem_support_conversation hxy hconv
    simp [hver i₀ (y₀ i₀) conv.1 conv.2.1 conv.2.2, hacc]
  have hsim : chvzkSimGame R (fun _ => PMF.pure i₀) sim
      (verifierCheckAdversary enc verWord x₀ y₀) n = PMF.pure false := by
    simp only [pmf_norm, chvzkSimGame, chvzkExperiment, simulatedConversation,
      verifierCheckAdversary, hxy, ↓reduceIte, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun tz htz => ?_
    have hbad : (P i₀).verify (y₀ i₀) tz.1 c tz.2 = false :=
      Bool.eq_false_iff.mpr (hrej c tz htz)
    simp [hver i₀ (y₀ i₀) tz.1 c tz.2, hbad]
  rw [hreal, hsim]
  simp [Game.succProbability]

/-- Rejecting simulators fail concrete `Game.IndistinguishableWithin` in Attack Game 20.4 for any
`ε κ r < 1` over arbitrary `{Within}` admitting `verifierCheckAdversary`. -/
theorem not_chvzk_indistinguishableWithin_of_rejecting_sim {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {verWord : I × List Bool × List Bool × List Bool × List Bool → Bool}
    (hver : VerifierRealizedBy P enc verWord)
    {i₀ : I} (hcomp : (P i₀).Complete (R i₀))
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} (hxy : R i₀ (x₀ i₀) (y₀ i₀))
    {sim : Simulator I Y T C Z}
    (hrej : ∀ c, ∀ tz ∈ (ProbComp.eval (sim i₀ (y₀ i₀) c)).support,
      ¬ (P i₀).Accepts (y₀ i₀) tz.1 c tz.2)
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (verifierCheckAdversary enc verWord x₀ y₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (chvzkRealGame P R (fun _ => PMF.pure i₀))
        (chvzkSimGame R (fun _ => PMF.pure i₀) sim) Within ε := fun h =>
  not_lt_of_ge ((advantage_chvzk_verifierCheck_eq_one_of_reject hver hcomp hxy hrej κ) ▸
    h κ r _ hA) hlt

/-- Certified Attack Game 20.4 adversary submitting `(x₀, y₀)` and running a polynomial-time
transcript-word predicate `predWord` on `(i, enc.commitment i t, enc.response i z)`. -/
def witnessPredAdversary (enc : Encoding I Y T C Z)
    (predWord : I × List Bool × List Bool → Bool) (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i) :
    CHVZKAdversary I X Y T C Z Unit :=
  fun _ i =>
    { choose := fun _ => pure ((x₀ i, y₀ i), ())
      guess := fun _ ⟨t, _, z⟩ =>
        pure (predWord (i, enc.commitment i t, enc.response i z)) }

/-- Whenever `(x₀, y₀)` and `predWord` are computable in polynomial time, `witnessPredAdversary`
satisfies `CHVZKAdversary.IsPPT`. -/
theorem isPPT_witnessPredAdversary {enc : Encoding I Y T C Z} {encW : ∀ i, X i ↪ List Bool}
    {predWord : I × List Bool × List Bool → Bool} {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}
    (hx₀ : ComputableInPolyTime (fun p : ℕ × I => encW p.2 (x₀ p.2))
      (encProd encUnary enc.index) encBits)
    (hy₀ : ComputableInPolyTime (fun p : ℕ × I => enc.statement p.2 (y₀ p.2))
      (encProd encUnary enc.index) encBits)
    (hpred : ComputableInPolyTime predWord
      (encProd enc.index (encProd encBits encBits)) encBool) :
    CHVZKAdversary.IsPPT enc encW encUnit (witnessPredAdversary enc predWord x₀ y₀) where
  choose := by
    refine (((hx₀.prod hy₀).prod (ComputableInPolyTime.const ())).isPPTOn).congr
      fun ⟨n, i⟩ => congrArg ProbComp.eval ?_
    simp [witnessPredAdversary]
  guess := by
    have hg : ComputableInPolyTime
        (fun g : CHVZKGuessInput I T C Z Unit => g)
        (encCHVZKGuessInput enc encUnit) (encCHVZKGuessInput enc encUnit) :=
      ComputableInPolyTime.id'
    have hi := encCHVZKGuessInput_index_polyTime enc encUnit hg
    have ht := encCHVZKGuessInput_commitment_polyTime enc encUnit hg
    have hz := encCHVZKGuessInput_response_polyTime enc encUnit hg
    refine (hpred.comp (hi.prod (ht.prod hz))).isPPTOn.congr fun g => congrArg ProbComp.eval ?_
    simp [witnessPredAdversary]

private theorem eval_chvzkReal_witnessPred
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool → Bool} {i₀ : I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} (hxy₀ : R i₀ (x₀ i₀) (y₀ i₀)) {b : Bool}
    (hb : ∀ t c z, (t, c, z) ∈ ((P i₀).conversation (x₀ i₀) (y₀ i₀)).support →
      predWord (i₀, enc.commitment i₀ t, enc.response i₀ z) = b) (n : ℕ) :
    chvzkRealGame P R (fun _ => PMF.pure i₀) (witnessPredAdversary enc predWord x₀ y₀) n =
      PMF.pure b := by
  simp only [pmf_norm, chvzkRealGame, chvzkExperiment, witnessPredAdversary, hxy₀, ↓reduceIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨t, c, z⟩ hconv => ?_
  simp [hb t c z hconv]

/-- **Universal witness-leakage separation against every simulator**: if on valid witness pairs
`(x₀ i₀, y₀ i₀)` and `(x₁ i₀, y₀ i₀)` for the *same* statement `y₀ i₀`, honest transcripts satisfy
`predWord = true` and `predWord = false` respectively with probability `1`, then for *every*
simulator `sim`, the two `witnessPredAdversary` attacks sum to at least `1`. -/
theorem advantage_chvzk_witnessLeak_sum_ge_one
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool → Bool} {i₀ : I}
    {x₀ x₁ : ∀ i, X i} {y₀ : ∀ i, Y i}
    (hxy₀ : R i₀ (x₀ i₀) (y₀ i₀)) (hxy₁ : R i₀ (x₁ i₀) (y₀ i₀))
    (h0 : ∀ t c z, (t, c, z) ∈ ((P i₀).conversation (x₀ i₀) (y₀ i₀)).support →
      predWord (i₀, enc.commitment i₀ t, enc.response i₀ z) = true)
    (h1 : ∀ t c z, (t, c, z) ∈ ((P i₀).conversation (x₁ i₀) (y₀ i₀)).support →
      predWord (i₀, enc.commitment i₀ t, enc.response i₀ z) = false)
    (sim : Simulator I Y T C Z) (n : ℕ) :
    1 ≤
      Game.advantage
        (chvzkRealGame P R (fun _ => PMF.pure i₀)
          (witnessPredAdversary enc predWord x₀ y₀) n)
        (chvzkSimGame R (fun _ => PMF.pure i₀) sim
          (witnessPredAdversary enc predWord x₀ y₀) n) +
      Game.advantage
        (chvzkRealGame P R (fun _ => PMF.pure i₀)
          (witnessPredAdversary enc predWord x₁ y₀) n)
        (chvzkSimGame R (fun _ => PMF.pure i₀) sim
          (witnessPredAdversary enc predWord x₁ y₀) n) := by
  have hr₀ := eval_chvzkReal_witnessPred hxy₀ h0 n
  have hr₁ := eval_chvzkReal_witnessPred hxy₁ h1 n
  have hsim :
      chvzkSimGame R (fun _ => PMF.pure i₀) sim (witnessPredAdversary enc predWord x₁ y₀) n =
      chvzkSimGame R (fun _ => PMF.pure i₀) sim (witnessPredAdversary enc predWord x₀ y₀) n := by
    simp only [pmf_norm, chvzkSimGame, chvzkExperiment, witnessPredAdversary, hxy₁, hxy₀,
      ↓reduceIte]
  have htri := Game.advantage_triangle (PMF.pure true)
    (chvzkSimGame R (fun _ => PMF.pure i₀) sim (witnessPredAdversary enc predWord x₀ y₀) n)
    (PMF.pure false)
  have hpure : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.succProbability]
  rw [hpure] at htri
  rw [hr₀, hr₁, hsim, Game.advantage_comm (PMF.pure false)]
  exact htri

/-- Any protocol whose transcripts allow distinguishing two witnesses `x₀, x₁` of `y₀` fails
`Game.IndistinguishableWithin` below `1 / 2` for *every* simulator `sim` over arbitrary `{Within}`
admitting the two `witnessPredAdversary` distinguishers. -/
theorem not_chvzk_indistinguishableWithin_of_witnessLeak {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool → Bool} {i₀ : I}
    {x₀ x₁ : ∀ i, X i} {y₀ : ∀ i, Y i}
    (hxy₀ : R i₀ (x₀ i₀) (y₀ i₀)) (hxy₁ : R i₀ (x₁ i₀) (y₀ i₀))
    (h0 : ∀ t c z, (t, c, z) ∈ ((P i₀).conversation (x₀ i₀) (y₀ i₀)).support →
      predWord (i₀, enc.commitment i₀ t, enc.response i₀ z) = true)
    (h1 : ∀ t c z, (t, c, z) ∈ ((P i₀).conversation (x₁ i₀) (y₀ i₀)).support →
      predWord (i₀, enc.commitment i₀ t, enc.response i₀ z) = false)
    (sim : Simulator I Y T C Z)
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA0 : Within κ r (witnessPredAdversary enc predWord x₀ y₀))
    (hA1 : Within κ r (witnessPredAdversary enc predWord x₁ y₀))
    (hlt : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (chvzkRealGame P R (fun _ => PMF.pure i₀))
        (chvzkSimGame R (fun _ => PMF.pure i₀) sim) Within ε := by
  intro h
  have hsum := advantage_chvzk_witnessLeak_sum_ge_one hxy₀ hxy₁ h0 h1 sim κ
  have hle : (1 : ℝ≥0) ≤ ε κ r + ε κ r :=
    hsum.trans (add_le_add (h κ r _ hA0) (h κ r _ hA1))
  have h2 : (1 : ℝ≥0) < 1 := calc
    (1 : ℝ≥0) ≤ ε κ r + ε κ r := hle
    _ < 1 / 2 + 1 / 2 := add_lt_add hlt hlt
    _ = 1 := by norm_num
  exact lt_irrefl 1 h2

/-- Single-adversary `= 1` advantage witness-leakage break when `sim i₀ (y₀ i₀)` outputs `predWord
= false` with probability `1` while the honest conversation on `(x₀ i₀, y₀ i₀)` outputs `predWord
= true` with probability `1`. -/
theorem not_chvzk_indistinguishableWithin_of_witnessLeak_one {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool → Bool} {i₀ : I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}
    (hxy₀ : R i₀ (x₀ i₀) (y₀ i₀))
    (h0 : ∀ t c z, (t, c, z) ∈ ((P i₀).conversation (x₀ i₀) (y₀ i₀)).support →
      predWord (i₀, enc.commitment i₀ t, enc.response i₀ z) = true)
    {sim : Simulator I Y T C Z}
    (hs : ∀ c, ∀ tz ∈ (ProbComp.eval (sim i₀ (y₀ i₀) c)).support,
      predWord (i₀, enc.commitment i₀ tz.1, enc.response i₀ tz.2) = false)
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (witnessPredAdversary enc predWord x₀ y₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (chvzkRealGame P R (fun _ => PMF.pure i₀))
        (chvzkSimGame R (fun _ => PMF.pure i₀) sim) Within ε := by
  have hr₀ := eval_chvzkReal_witnessPred hxy₀ h0 κ
  have hs₀ : chvzkSimGame R (fun _ => PMF.pure i₀) sim
      (witnessPredAdversary enc predWord x₀ y₀) κ = PMF.pure false := by
    simp only [pmf_norm, chvzkSimGame, chvzkExperiment, simulatedConversation,
      witnessPredAdversary, hxy₀, ↓reduceIte, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun tz htz => ?_
    simp [hs c tz htz]
  have hadv : Game.advantage
      (chvzkRealGame P R (fun _ => PMF.pure i₀) (witnessPredAdversary enc predWord x₀ y₀) κ)
      (chvzkSimGame R (fun _ => PMF.pure i₀) sim (witnessPredAdversary enc predWord x₀ y₀) κ) =
      1 := by
    rw [hr₀, hs₀]
    simp [Game.succProbability]
  intro h
  exact not_lt_of_ge (hadv ▸ h κ r _ hA) hlt

end Attacks

end Cslib.Crypto.Protocols.SigmaProtocol
