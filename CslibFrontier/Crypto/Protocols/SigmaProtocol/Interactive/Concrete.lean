/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Security and Attacks for Interactive Sigma Protocols

Resource-indexed concrete HVZK (`Game.IndistinguishableWithin`) and interactive soundness
(`Game.SuccWithin`) transfers, concrete-to-asymptotic bridges, and sharp challenge-guessing and
honest-prover witnesses for `CslibFrontier/Crypto/Protocols/SigmaProtocol/Interactive.lean`:

1. **Concrete HVZK bounds and breaks**: `interactiveHVZKRealGame` vs. `interactiveHVZKSimGame`
   achieves `Game.IndistinguishableWithin` with error `ε` (`0` when exact) over arbitrary
   `{Within}` (`indistinguishableWithin_interactiveHVZK`,
   `indistinguishableWithin_interactiveHVZK_zero`). For indexed protocol families,
   `interactiveWordHVZKRealGame` vs. `interactiveWordHVZKSimGame` lifts
   `Interactive.SimulatorRealizedBy` (`EfficientSpecialHVZK.efficientHVZK`) to
   `Game.IndistinguishableWithin` and bridges to asymptotic `Game.Indistinguishable`
   (`indistinguishable_interactiveWordHVZK_of_negligible`). Conversely,
   `interactiveAcceptDistinguisher` separates any rejecting simulator from a complete protocol with
   advantage `1` (`not_indistinguishableWithin_interactiveHVZK_of_rejecting_sim`).
2. **Concrete interactive soundness and exact `1 / |C|` vs. `= 1` attacks**: under
   `SpecialSoundness` on any `y ∉ Interactive.language (Function.swap R)`,
   `succWithin_interactiveSoundGame` bounds `interactiveSoundGame` at `(Fintype.card C : ℝ≥0)⁻¹`
   over arbitrary `{Within}`, bridging to asymptotic negligibility when
   `(Fintype.card (CF (idx n)) : ℝ≥0)⁻¹` is negligible
   (`indistinguishable_interactiveSoundGame_of_negligible`). Conversely, both
   `interactiveFixedProver` and `interactiveSimGuessProver` achieve exact probability
   `(Fintype.card C : ℝ≥0)⁻¹`
   (`succProbability_interactiveSoundGame_fixedProver_of_specialSoundness`,
   `succProbability_interactiveSoundGame_simGuessProver`), refuting `Game.SuccWithin` strictly below
   `(Fintype.card C : ℝ≥0)⁻¹` over arbitrary `{Within}`, while `interactiveHonestProver` achieves
   exact probability `1` (`succProbability_interactiveSoundGame_honest`).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.interactiveHVZKRealGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveHVZKSimGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveWordHVZKRealGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveWordHVZKSimGame`: concrete interactive HVZK
  games on transcripts and encoded transcripts.
* `Cslib.Crypto.Protocols.SigmaProtocol.interactiveAcceptDistinguisher`: explicit transcript-
  acceptance distinguisher for HVZK breaks.
* `Cslib.Crypto.Protocols.SigmaProtocol.interactiveSoundGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveFixedProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveSimGuessProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveHonestProver`: concrete soundness experiment,
  `1 / |C|` challenge-guessing cheating provers, and witness-knowing `= 1` honest prover.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_interactiveHVZK`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_interactiveHVZK_zero`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishable_interactiveWordHVZK_of_negligible`:
  concrete interactive HVZK transfers and asymptotic bridge.
* `SigmaProtocol.not_indistinguishableWithin_interactiveHVZK_of_rejecting_sim`: advantage-`1`
  concrete HVZK refutation against rejecting simulators.
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_interactiveSoundGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishable_interactiveSoundGame_of_negligible`:
  concrete `(Fintype.card C : ℝ≥0)⁻¹` soundness bound and asymptotic bridge.
* `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_interactiveSoundGame_fixedProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_interactiveSoundGame_simGuessProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_interactiveSoundGame_honest`: sharp
  `(Fintype.card C : ℝ≥0)⁻¹` cheating-prover and `= 1` honest-prover refutations over arbitrary
  `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Interactive Spec Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Helpers

private theorem toNNReal_inv_natCast (k : ℕ) :
    ((k : ℝ≥0∞)⁻¹).toNNReal = (k : ℝ≥0)⁻¹ := by
  rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end Helpers

section InteractiveHVZK

variable {X Y T C Z : Type} (P : SigmaProtocol X Y T C Z) [Fintype C] [Nonempty C]

/-- Real interactive transcript distinguishing game for `P.toInteractiveReduction sampleCommit`
on `(y, x)`. -/
@[expose] noncomputable def interactiveHVZKRealGame
    (sampleCommit : X → Y → ProbComp (T × P.State)) (y : Y) (x : X)
    (D : Transcript P.interactiveSpec → ProbComp Bool) (_n : ℕ) : Game := do
  let exec ← World.plain.eval ((P.toInteractiveReduction sampleCommit).run y x)
  ProbComp.eval (D exec.1)

/-- Simulated interactive transcript distinguishing game for `P.interactiveSim simComp y`. -/
@[expose] noncomputable def interactiveHVZKSimGame
    (simComp : Y → C → ProbComp (T × Z)) (y : Y)
    (D : Transcript P.interactiveSpec → ProbComp Bool) (_n : ℕ) : Game := do
  let τ ← ProbComp.eval (P.interactiveSim simComp y)
  ProbComp.eval (D τ)

private theorem interactiveHVZKRealGame_eq_bind
    (sampleCommit : X → Y → ProbComp (T × P.State)) (y : Y) (x : X)
    (D : Transcript P.interactiveSpec → ProbComp Bool) (n : ℕ) :
    P.interactiveHVZKRealGame sampleCommit y x D n =
      ((World.plain.eval ((P.toInteractiveReduction sampleCommit).run y x)).map Prod.fst).bind
        fun τ => ProbComp.eval (D τ) := by
  simp only [interactiveHVZKRealGame, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]

variable {P}

/-- **Concrete HVZK transfer from `Reduction.HVZK`**: over any `{Resource}` and `{Within}`,
`ε`-HVZK transfers to `Game.IndistinguishableWithin` with error `ε`. -/
theorem indistinguishableWithin_interactiveHVZK_of_hvzk {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    {simComp : Y → C → ProbComp (T × Z)} {ε : ℝ≥0}
    (hzk : (P.toInteractiveReduction sampleCommit).HVZK (Function.swap R)
      (P.interactiveSim simComp) ε)
    {x : X} {y : Y} (hxy : R x y) {Resource : Type*}
    (Within : ℕ → Resource → (Transcript P.interactiveSpec → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (P.interactiveHVZKRealGame sampleCommit y x)
      (P.interactiveHVZKSimGame simComp y) Within (fun _ _ => ε) := by
  intro n _ D _
  rw [P.interactiveHVZKRealGame_eq_bind sampleCommit y x D n]
  exact Game.advantage_bind_le_of_closeTo (hzk y x hxy) fun τ => ProbComp.eval (D τ)

/-- **Concrete HVZK transfer from `SpecialHVZK`**: if `P` has `SpecialHVZK R simulate`,
`sampleCommit` realizes `P.commit`, and `simComp` is `ε`-close to `simulate`, then the interactive
transcript games are concretely `ε`-indistinguishable over arbitrary `{Within}`. -/
theorem indistinguishableWithin_interactiveHVZK {R : X → Y → Prop}
    {simulate : Y → C → PMF (T × Z)} {sampleCommit : X → Y → ProbComp (T × P.State)}
    {simComp : Y → C → ProbComp (T × Z)} {ε : ℝ≥0}
    (h : P.SpecialHVZK R simulate) (hcommit : P.CommitRealizedBy sampleCommit)
    (hsim : ∀ y c, CloseTo (simulate y c) (ProbComp.eval (simComp y c)) ε)
    {x : X} {y : Y} (hxy : R x y) {Resource : Type*}
    (Within : ℕ → Resource → (Transcript P.interactiveSpec → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (P.interactiveHVZKRealGame sampleCommit y x)
      (P.interactiveHVZKSimGame simComp y) Within (fun _ _ => ε) :=
  indistinguishableWithin_interactiveHVZK_of_hvzk (h.hvzk hcommit hsim) hxy Within

/-- **Perfect concrete HVZK (`0` error)**: exact `simComp` realization gives `0` distinguishing
advantage over arbitrary `{Within}`. -/
theorem indistinguishableWithin_interactiveHVZK_zero {R : X → Y → Prop}
    {simulate : Y → C → PMF (T × Z)} {sampleCommit : X → Y → ProbComp (T × P.State)}
    {simComp : Y → C → ProbComp (T × Z)}
    (h : P.SpecialHVZK R simulate) (hcommit : P.CommitRealizedBy sampleCommit)
    (hsim : ∀ y c, ProbComp.eval (simComp y c) = simulate y c)
    {x : X} {y : Y} (hxy : R x y) {Resource : Type*}
    (Within : ℕ → Resource → (Transcript P.interactiveSpec → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (P.interactiveHVZKRealGame sampleCommit y x)
      (P.interactiveHVZKSimGame simComp y) Within (fun _ _ => 0) :=
  indistinguishableWithin_interactiveHVZK_of_hvzk (h.hvzk_zero hcommit hsim) hxy Within

section Distinguishers

variable (P)

/-- Deterministic transcript-acceptance distinguisher testing `P.verify` on the transcript
projections. -/
@[expose] def interactiveAcceptDistinguisher (y : Y)
    (τ : Transcript P.interactiveSpec) : ProbComp Bool :=
  pure (P.verify y (P.commitOfTranscript τ) (P.challengeOfTranscript τ) (P.responseOfTranscript τ))

variable {P}

/-- On a complete protocol with realized commitments and valid witness `(x, y)`,
`P.interactiveAcceptDistinguisher y` accepts honest transcripts with probability `1`. -/
theorem succProbability_interactiveHVZKRealGame_accept_eq_one {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y) (n : ℕ) :
    Game.succProbability (P.interactiveHVZKRealGame sampleCommit y x
      (P.interactiveAcceptDistinguisher y) n) = 1 := by
  have hgame :
      P.interactiveHVZKRealGame sampleCommit y x (P.interactiveAcceptDistinguisher y) n =
        PMF.pure true := by
    rw [P.interactiveHVZKRealGame_eq_bind sampleCommit y x _ n,
      P.map_fst_eval_toInteractiveReduction_run hcommit y x, PMF.bind_map]
    ext b
    rw [PMF.bind_apply]
    simp only [Function.comp_apply]
    have htsum :
        (∑' tcz : T × C × Z, P.conversation x y tcz *
            (ProbComp.eval (P.interactiveAcceptDistinguisher y
              (P.transcriptOfConversation tcz))) b) =
          ∑' tcz : T × C × Z, P.conversation x y tcz * PMF.pure true b := by
      refine tsum_congr fun tcz => ?_
      by_cases hsupp : tcz ∈ (P.conversation x y).support
      · have hacc : P.verify y tcz.1 tcz.2.1 tcz.2.2 = true :=
          h.accepts_of_mem_support_conversation hxy hsupp
        simp [interactiveAcceptDistinguisher, ProbComp.eval_pure, commitOfTranscript,
          challengeOfTranscript, responseOfTranscript, transcriptOfConversation, hacc]
      · have h0 : P.conversation x y tcz = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
        simp [h0]
    rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp [hgame, Game.succProbability]

/-- If `simComp y c` always emits rejecting transcripts for every `c`, then
`P.interactiveAcceptDistinguisher y` distinguishes real from simulated transcripts with exact
advantage `1`, refuting `Game.IndistinguishableWithin` below `1` over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_interactiveHVZK_of_rejecting_sim {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    {simComp : Y → C → ProbComp (T × Z)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y)
    (hrej : ∀ c, ∀ tz ∈ (ProbComp.eval (simComp y c)).support, ¬ P.Accepts y tz.1 c tz.2)
    {Resource : Type*}
    {Within : ℕ → Resource → (Transcript P.interactiveSpec → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (P.interactiveAcceptDistinguisher y)) (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (P.interactiveHVZKRealGame sampleCommit y x)
      (P.interactiveHVZKSimGame simComp y) Within ε := by
  have hsim0 : P.interactiveHVZKSimGame simComp y (P.interactiveAcceptDistinguisher y) n =
      PMF.pure false := by
    ext b
    simp only [interactiveHVZKSimGame, P.eval_interactiveSim, PMF.monad_bind_eq_bind,
      pmf_norm, PMF.bind_apply]
    have htsum :
        (∑' c : C, (PMF.uniformOfFintype C) c *
            ∑' tz : T × Z, (ProbComp.eval (simComp y c)) tz *
              (ProbComp.eval (P.interactiveAcceptDistinguisher y
                (P.interactiveTranscript tz.1 c tz.2))) b) =
          ∑' c : C, (PMF.uniformOfFintype C) c *
            ∑' tz : T × Z, (ProbComp.eval (simComp y c)) tz * PMF.pure false b := by
      refine tsum_congr fun c => congrArg ((PMF.uniformOfFintype C) c * ·) (tsum_congr fun tz => ?_)
      by_cases hsupp : tz ∈ (ProbComp.eval (simComp y c)).support
      · have hno : P.verify y tz.1 c tz.2 = false :=
          Bool.eq_false_iff.mpr (hrej c tz hsupp)
        simp [interactiveAcceptDistinguisher, ProbComp.eval_pure, hno]
      · have h0 : ProbComp.eval (simComp y c) tz = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
        simp [h0]
    simp only [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  intro hind
  have hadv := hind n res (P.interactiveAcceptDistinguisher y) hD
  have hreal1 := P.succProbability_interactiveHVZKRealGame_accept_eq_one h hcommit hxy n
  have hsim_succ :
      Game.succProbability (P.interactiveHVZKSimGame simComp y
        (P.interactiveAcceptDistinguisher y) n) = 0 := by
    simp [hsim0, Game.succProbability]
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    have hle := NNReal.coe_le_coe.mpr hadv
    rw [Game.coe_advantage, hreal1, hsim_succ] at hle
    norm_num at hle
    exact NNReal.coe_le_coe.mp hle
  exact not_lt_of_ge h1 hε

end Distinguishers

end InteractiveHVZK

section WordFamilyHVZK

variable {I : Type} {XF YF TF CF ZF : I → Type}
  (PF : ∀ i, SigmaProtocol (XF i) (YF i) (TF i) (CF i) (ZF i))
  [∀ i, Fintype (CF i)] [∀ i, Nonempty (CF i)]

/-- Word-level real interactive HVZK game for an indexed protocol family at parameter sequence
`idx : ℕ → I` with valid witness-statement pair `(relX n, relY n)`. -/
@[expose] noncomputable def interactiveWordHVZKRealGame
    (enc : Encoding I YF TF CF ZF)
    (sampleCommit : ∀ i, XF i → YF i → ProbComp (TF i × (PF i).State))
    (idx : ℕ → I) (relX : ∀ n, XF (idx n)) (relY : ∀ n, YF (idx n))
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game := do
  let exec ← World.plain.eval
    (((PF (idx n)).toInteractiveReduction (sampleCommit (idx n))).run (relY n) (relX n))
  ProbComp.eval (D n ((enc.toInteractiveEncoding PF).transcript (idx n) exec.1))

/-- Word-level simulated interactive HVZK game invoking `simWord : I × List Bool → ProbComp (List
Bool)` on `(idx n, enc.statement (idx n) (relY n))`. -/
@[expose] noncomputable def interactiveWordHVZKSimGame
    (enc : Encoding I YF TF CF ZF)
    (simWord : I × List Bool → ProbComp (List Bool))
    (idx : ℕ → I) (relY : ∀ n, YF (idx n))
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game := do
  let w ← ProbComp.eval (simWord (idx n, (enc.toInteractiveEncoding PF).statement (idx n) (relY n)))
  ProbComp.eval (D n w)

/-- **Concrete word-level HVZK transfer**: `EfficientHVZK` on an indexed protocol family yields
`Game.IndistinguishableWithin` between encoded honest and simulated interactive transcripts with
error `fun n _ => εBound n` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_interactiveWordHVZK
    {RF : ∀ i, XF i → YF i → Prop} {enc : Encoding I YF TF CF ZF}
    {sampleCommit : ∀ i, XF i → YF i → ProbComp (TF i × (PF i).State)}
    {Sim : ∀ i, YF i → ProbComp (Transcript (PF i).interactiveSpec)}
    {simWord : I × List Bool → ProbComp (List Bool)}
    {ε δ : I → ℝ≥0∞} {εBound : ℕ → ℝ≥0}
    (hzk : ∀ i, ((PF i).toInteractiveReduction (sampleCommit i)).HVZK (Function.swap (RF i))
      (Sim i) (ε i))
    (hreal : Interactive.SimulatorRealizedBy (enc.toInteractiveEncoding PF) Sim simWord δ)
    (idx : ℕ → I) (relX : ∀ n, XF (idx n)) (relY : ∀ n, YF (idx n))
    (hrel : ∀ n, RF (idx n) (relX n) (relY n))
    (hbound : ∀ n, ε (idx n) + δ (idx n) ≤ εBound n)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (interactiveWordHVZKRealGame PF enc sampleCommit idx relX relY)
      (interactiveWordHVZKSimGame PF enc simWord idx relY) Within (fun n _ => εBound n) := by
  intro n _ D _
  have hclose := (Interactive.SimulatorRealizedBy.closeTo_run hzk hreal (hrel n)).mono (hbound n)
  have hreal_eq :
      interactiveWordHVZKRealGame PF enc sampleCommit idx relX relY D n =
        (((World.plain.eval (((PF (idx n)).toInteractiveReduction (sampleCommit (idx n))).run
            (relY n) (relX n))).map Prod.fst).map
          ((enc.toInteractiveEncoding PF).transcript (idx n))).bind
          fun w => ProbComp.eval (D n w) := by
    simp only [interactiveWordHVZKRealGame, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def]
  rw [hreal_eq]
  exact Game.advantage_bind_le_of_closeTo hclose fun w => ProbComp.eval (D n w)

/-- **Concrete-to-asymptotic word-level HVZK bridge**: if `εBound` is negligible in `n`, the
concrete `Game.IndistinguishableWithin` bound bridges via `Game.IndistinguishableWithin`
to asymptotic `Game.Indistinguishable`. -/
theorem indistinguishable_interactiveWordHVZK_of_negligible
    {RF : ∀ i, XF i → YF i → Prop} {enc : Encoding I YF TF CF ZF}
    {sampleCommit : ∀ i, XF i → YF i → ProbComp (TF i × (PF i).State)}
    {Sim : ∀ i, YF i → ProbComp (Transcript (PF i).interactiveSpec)}
    {simWord : I × List Bool → ProbComp (List Bool)}
    {ε δ : I → ℝ≥0∞} {εBound : ℕ → ℝ≥0}
    (hzk : ∀ i, ((PF i).toInteractiveReduction (sampleCommit i)).HVZK (Function.swap (RF i))
      (Sim i) (ε i))
    (hreal : Interactive.SimulatorRealizedBy (enc.toInteractiveEncoding PF) Sim simWord δ)
    (idx : ℕ → I) (relX : ∀ n, XF (idx n)) (relY : ∀ n, YF (idx n))
    (hrel : ∀ n, RF (idx n) (relX n) (relY n))
    (hbound : ∀ n, ε (idx n) + δ (idx n) ≤ εBound n) (hneg : Negligible εBound)
    (Admissible : (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.Indistinguishable (interactiveWordHVZKRealGame PF enc sampleCommit idx relX relY)
      (interactiveWordHVZKSimGame PF enc simWord idx relY) Admissible :=
  (indistinguishableWithin_interactiveWordHVZK PF hzk hreal idx relX relY hrel hbound
    (Resource := Unit) (fun _ _ _ => True)).indistinguishable
    (fun _ => True) (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩) (fun _ _ => hneg)

end WordFamilyHVZK

section InteractiveSoundness

variable {X Y T C Z : Type} (P : SigmaProtocol X Y T C Z) [Fintype C] [Nonempty C]

/-- Plain-model interactive soundness experiment for `P.toInteractiveVerifier` on statement `y`: a
prover strategy wins when `toInteractiveVerifier` outputs `some ()`. -/
@[expose] noncomputable def interactiveSoundGame (y : Y)
    (A : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit))
    (_n : ℕ) : Game := do
  let exec ← World.plain.eval (P.toInteractiveVerifier.execute y A)
  return decide (exec.output = some ())

/-- **Concrete interactive soundness bound**: under `SpecialSoundness R extract`, on every false
statement `y ∉ Interactive.language (Function.swap R)`, any prover strategy succeeds with
probability at most `(Fintype.card C : ℝ≥0)⁻¹` over arbitrary `{Resource}` and `{Within}`. -/
theorem succWithin_interactiveSoundGame {W : Type} {R : W → Y → Prop}
    {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {Resource : Type*}
    (Within : ℕ → Resource →
      ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) → Prop) :
    Game.SuccWithin (P.interactiveSoundGame y) Within
      (fun _ _ => (Fintype.card C : ℝ≥0)⁻¹) := by
  intro _ _ A _
  have hsound := h.sound Set.univ y hy Unit A
  have htrue : P.interactiveSoundGame y A 0 true ≤
      (((Fintype.card C : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have heq :
        P.interactiveSoundGame y A 0 true =
          (World.plain.eval (P.toInteractiveVerifier.execute y A)).toOuterMeasure
            {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
      simp only [interactiveSoundGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun exec => ?_
      rcases h_out : exec.output with _ | ⟨⟩ <;> simp [h_out]
    rw [heq]
    refine hsound.trans_eq ?_
    simp [one_div]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue).trans_eq (ENNReal.toNNReal_coe _)

/-- Fixed-transcript challenge-guessing cheating prover sending `t₀` and replying `z₀` to every
challenge. -/
@[expose] def interactiveFixedProver (t₀ : T) (z₀ : Z) :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) :=
  pure (show ProbOracleComp OracleSpec.empty
      (T × (C → ProbOracleComp OracleSpec.empty
        (ProbOracleComp OracleSpec.empty (Z × Unit)))) from
    pure (t₀, fun _ =>
      pure (show ProbOracleComp OracleSpec.empty (Z × Unit) from pure (z₀, ()))))

/-- Challenge-guessing cheating prover that samples `(t₀, z₀) ← simComp y c₀`, commits to `t₀`,
and replies with `z₀` regardless of the verifier's challenge. -/
@[expose] def interactiveSimGuessProver (simComp : Y → C → ProbComp (T × Z))
    (y : Y) (c₀ : C) :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) :=
  pure (show ProbOracleComp OracleSpec.empty
      (T × (C → ProbOracleComp OracleSpec.empty
        (ProbOracleComp OracleSpec.empty (Z × Unit)))) from do
    let tz ← ProbOracleComp.sample (simComp y c₀)
    return (tz.1, fun _ =>
      pure (show ProbOracleComp OracleSpec.empty (Z × Unit) from pure (tz.2, ()))))

/-- Honest witness-knowing prover wrapped cleanly into `Unit`-result `ProverStrategy`. -/
@[expose] def interactiveHonestProver
    (sampleCommit : X → Y → ProbComp (T × P.State)) (x : X) (y : Y) :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) :=
  pure (show ProbOracleComp OracleSpec.empty
      (T × (C → ProbOracleComp OracleSpec.empty
        (ProbOracleComp OracleSpec.empty (Z × Unit)))) from do
    let ts ← ProbOracleComp.sample (sampleCommit x y)
    return (ts.1, fun c =>
      pure (show ProbOracleComp OracleSpec.empty (Z × Unit) from
        pure (P.respond x y ts.2 c, ()))))

private theorem eval_execute_interactiveFixedProver (y : Y) (t₀ : T) (z₀ : Z) :
    World.plain.eval (P.toInteractiveVerifier.execute y (P.interactiveFixedProver t₀ z₀)) =
      (PMF.uniformOfFintype C).map fun c =>
        let τ := P.interactiveTranscript t₀ c z₀
        (τ, P.toInteractiveVerifier.outputOn y τ, ()) := by
  rw [World.plain_eval_execute]
  simp only [pmf_norm, interactiveFixedProver, toInteractiveVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, plainLaw_sample, ProbComp.eval_uniform]
  rfl

private theorem eval_execute_interactiveSimGuessProver
    (simComp : Y → C → ProbComp (T × Z)) (y : Y) (c₀ : C) :
    World.plain.eval
        (P.toInteractiveVerifier.execute y (P.interactiveSimGuessProver simComp y c₀)) =
      (ProbComp.eval (simComp y c₀)).bind fun tz =>
        (PMF.uniformOfFintype C).map fun c =>
          let τ := P.interactiveTranscript tz.1 c tz.2
          (τ, P.toInteractiveVerifier.outputOn y τ, ()) := by
  rw [World.plain_eval_execute]
  simp only [pmf_norm, interactiveSimGuessProver, toInteractiveVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, plainLaw_sample, ProbComp.eval_uniform]
  rfl

private theorem eval_execute_interactiveHonestProver
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    (hcommit : P.CommitRealizedBy sampleCommit) (x : X) (y : Y) :
    World.plain.eval
        (P.toInteractiveVerifier.execute y (P.interactiveHonestProver sampleCommit x y)) =
      (P.conversation x y).map fun tcz =>
        let τ := P.transcriptOfConversation tcz
        (τ, P.toInteractiveVerifier.outputOn y τ, ()) := by
  rw [World.plain_eval_execute]
  simp only [pmf_norm, interactiveHonestProver, toInteractiveVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, plainLaw_sample, ProbComp.eval_uniform, hcommit x y, conversation,
    transcriptOfConversation]

private theorem succProbability_interactiveFixedProver_of_unique (y : Y) (t₀ : T) (c₀ : C)
    (z₀ : Z) (hiff : ∀ c, P.Accepts y t₀ c z₀ ↔ c = c₀) (n : ℕ) :
    Game.succProbability (P.interactiveSoundGame y (P.interactiveFixedProver t₀ z₀) n) =
      (Fintype.card C : ℝ≥0)⁻¹ := by
  classical
  have hgame :
      P.interactiveSoundGame y (P.interactiveFixedProver t₀ z₀) n =
        (PMF.uniformOfFintype C).map fun c => decide (c = c₀) := by
    simp only [interactiveSoundGame, P.eval_execute_interactiveFixedProver, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    congr 1 with c
    simp only [Function.comp_apply, toInteractiveVerifier_outputOn]
    by_cases hacc : P.Accepts y t₀ c z₀
    · have hcc₀ : c = c₀ := (hiff c).mp hacc
      subst hcc₀
      have hv : P.verify y t₀ c z₀ = true := hacc
      simp [hv]
    · have hne : c ≠ c₀ := fun hc => hacc ((hiff c).mpr hc)
      have hv : P.verify y t₀ c z₀ = false := Bool.eq_false_iff.mpr hacc
      simp [hv, hne]
  rw [hgame, Game.succProbability, PMF.map_apply,
    tsum_eq_single c₀ fun c hc => by simp [hc]]
  simp [PMF.uniformOfFintype_apply]

/-- **Exact `1 / |C|` challenge-guessing prover attack**: under `SpecialSoundness` on a false
statement `y ∉ Interactive.language (Function.swap R)`, any pair `(t₀, z₀)` accepting at guessed
challenge `c₀` makes `P.interactiveFixedProver t₀ z₀` win with exact probability
`(Fintype.card C : ℝ≥0)⁻¹`. -/
theorem succProbability_interactiveSoundGame_fixedProver_of_specialSoundness
    {W : Type} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {t₀ : T} {c₀ : C} {z₀ : Z} (hacc : P.Accepts y t₀ c₀ z₀) (n : ℕ) :
    Game.succProbability (P.interactiveSoundGame y (P.interactiveFixedProver t₀ z₀) n) =
      (Fintype.card C : ℝ≥0)⁻¹ := by
  refine P.succProbability_interactiveFixedProver_of_unique y t₀ c₀ z₀ (fun c => ?_) n
  refine ⟨fun hc => ?_, fun hc => hc ▸ hacc⟩
  by_contra hne
  exact hy (h.exists_witness hne hc hacc)

/-- **Sharp `1 / |C|` refutation via `interactiveFixedProver`**: over any `{Within}` admitting
`P.interactiveFixedProver t₀ z₀`, `P.interactiveSoundGame y` fails every bound strictly below
`(Fintype.card C : ℝ≥0)⁻¹`. -/
theorem not_succWithin_interactiveSoundGame_fixedProver
    {W : Type} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {t₀ : T} {c₀ : C} {z₀ : Z} (hacc : P.Accepts y t₀ c₀ z₀)
    {Resource : Type*}
    {Within : ℕ → Resource →
      ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (P.interactiveFixedProver t₀ z₀))
    (hε : ε n res < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (P.interactiveSoundGame y) Within ε := by
  intro hsucc
  have hle := hsucc n res (P.interactiveFixedProver t₀ z₀) hA
  rw [P.succProbability_interactiveSoundGame_fixedProver_of_specialSoundness h hy hacc n] at hle
  exact not_lt_of_ge hle hε

/-- **Exact `1 / |C|` simulator-backed guessing attack**: when `simComp y c₀` emits accepting
conversations on `c₀`, `P.interactiveSimGuessProver simComp y c₀` succeeds with exact probability
`(Fintype.card C : ℝ≥0)⁻¹` on any false statement `y`. -/
theorem succProbability_interactiveSoundGame_simGuessProver
    {W : Type} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {simComp : Y → C → ProbComp (T × Z)} {c₀ : C}
    (hacc : ∀ tz ∈ (ProbComp.eval (simComp y c₀)).support, P.Accepts y tz.1 c₀ tz.2) (n : ℕ) :
    Game.succProbability
        (P.interactiveSoundGame y (P.interactiveSimGuessProver simComp y c₀) n) =
      (Fintype.card C : ℝ≥0)⁻¹ := by
  classical
  have htrue :
      P.interactiveSoundGame y (P.interactiveSimGuessProver simComp y c₀) n true =
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
    simp only [interactiveSoundGame, P.eval_execute_interactiveSimGuessProver,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pmf_norm, PMF.bind_apply]
    have hinner : ∀ tz ∈ (ProbComp.eval (simComp y c₀)).support,
        (∑' c : C, (PMF.uniformOfFintype C) c *
            PMF.pure (decide (P.toInteractiveVerifier.outputOn y
              (P.interactiveTranscript tz.1 c tz.2) = some ())) true) =
          (Fintype.card C : ℝ≥0∞)⁻¹ := by
      intro tz htz
      have huniq : ∀ c : C, P.Accepts y tz.1 c tz.2 ↔ c = c₀ := fun c =>
        ⟨fun hc => by by_contra hne; exact hy (h.exists_witness hne hc (hacc tz htz)),
         fun hc => hc ▸ hacc tz htz⟩
      rw [tsum_eq_single c₀]
      · have hv : P.verify y tz.1 c₀ tz.2 = true := (huniq c₀).mpr rfl
        simp [PMF.uniformOfFintype_apply, toInteractiveVerifier_outputOn, hv]
      · intro c hc
        have hv : P.verify y tz.1 c tz.2 = false :=
          Bool.eq_false_iff.mpr fun hc' => hc ((huniq c).mp hc')
        simp [toInteractiveVerifier_outputOn, hv]
    have htsum :
        (∑' tz : T × Z, (ProbComp.eval (simComp y c₀)) tz *
            ∑' c : C, (PMF.uniformOfFintype C) c *
              PMF.pure (decide (P.toInteractiveVerifier.outputOn y
                (P.interactiveTranscript tz.1 c tz.2) = some ())) true) =
          ∑' tz : T × Z, (ProbComp.eval (simComp y c₀)) tz * (Fintype.card C : ℝ≥0∞)⁻¹ := by
      refine tsum_congr fun tz => ?_
      by_cases htz : tz ∈ (ProbComp.eval (simComp y c₀)).support
      · rw [hinner tz htz]
      · have h0 : ProbComp.eval (simComp y c₀) tz = 0 := (PMF.apply_eq_zero_iff _ _).2 htz
        simp [h0]
    rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, htrue, toNNReal_inv_natCast]

/-- **Sharp `1 / |C|` refutation via `interactiveSimGuessProver`**: over any `{Within}` admitting
`P.interactiveSimGuessProver simComp y c₀`, `P.interactiveSoundGame y` fails every bound strictly
below `(Fintype.card C : ℝ≥0)⁻¹`. -/
theorem not_succWithin_interactiveSoundGame_simGuessProver
    {W : Type} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {simComp : Y → C → ProbComp (T × Z)} {c₀ : C}
    (hacc : ∀ tz ∈ (ProbComp.eval (simComp y c₀)).support, P.Accepts y tz.1 c₀ tz.2)
    {Resource : Type*}
    {Within : ℕ → Resource →
      ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (P.interactiveSimGuessProver simComp y c₀))
    (hε : ε n res < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (P.interactiveSoundGame y) Within ε := by
  intro hsucc
  have hle := hsucc n res (P.interactiveSimGuessProver simComp y c₀) hA
  rw [P.succProbability_interactiveSoundGame_simGuessProver h hy hacc n] at hle
  exact not_lt_of_ge hle hε

/-- **Exact `= 1` honest witness-knowing prover**: on a complete protocol with realized
commitment sampler `sampleCommit` and valid witness-statement pair `R x y`,
`P.interactiveHonestProver sampleCommit x y` succeeds with probability `1`. -/
theorem succProbability_interactiveSoundGame_honest {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y) (n : ℕ) :
    Game.succProbability (P.interactiveSoundGame y (P.interactiveHonestProver sampleCommit x y) n) =
      1 := by
  have hgame :
      P.interactiveSoundGame y (P.interactiveHonestProver sampleCommit x y) n = PMF.pure true := by
    ext b
    simp only [interactiveSoundGame, P.eval_execute_interactiveHonestProver hcommit x y,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_apply,
      PMF.bind_apply]
    have htsum :
        (∑' tcz : T × C × Z, P.conversation x y tcz *
            PMF.pure (decide (P.toInteractiveVerifier.outputOn y
              (P.transcriptOfConversation tcz) = some ())) b) =
          ∑' tcz : T × C × Z, P.conversation x y tcz * PMF.pure true b := by
      refine tsum_congr fun tcz => ?_
      by_cases hsupp : tcz ∈ (P.conversation x y).support
      · have hacc : P.verify y tcz.1 tcz.2.1 tcz.2.2 = true :=
          h.accepts_of_mem_support_conversation hxy hsupp
        simp [toInteractiveVerifier_outputOn, commitOfTranscript, challengeOfTranscript,
          responseOfTranscript, transcriptOfConversation, hacc]
      · have h0 : P.conversation x y tcz = 0 := (PMF.apply_eq_zero_iff _ _).2 hsupp
        simp [h0]
    rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp [hgame, Game.succProbability]

/-- **Honest `= 1` witness-prover refutation**: over any `{Within}` admitting
`P.interactiveHonestProver sampleCommit x y`, `P.interactiveSoundGame y` fails every bound `< 1`.
-/
theorem not_succWithin_interactiveSoundGame_honest {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y)
    {Resource : Type*}
    {Within : ℕ → Resource →
      ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (P.interactiveHonestProver sampleCommit x y)) (hε : ε n res < 1) :
    ¬ Game.SuccWithin (P.interactiveSoundGame y) Within ε := by
  intro hsucc
  have hle := hsucc n res (P.interactiveHonestProver sampleCommit x y) hA
  rw [P.succProbability_interactiveSoundGame_honest h hcommit hxy n] at hle
  exact not_lt_of_ge hle hε

end InteractiveSoundness

section InteractiveSoundnessBridge

variable {I : Type} {XF YF TF CF ZF : I → Type}
  (PF : ∀ i, SigmaProtocol (XF i) (YF i) (TF i) (CF i) (ZF i))
  [∀ i, Fintype (CF i)] [∀ i, Nonempty (CF i)]

/-- Indexed interactive soundness game at parameter sequence `idx : ℕ → I` and false statement
`y n : YF (idx n)`. -/
@[expose] noncomputable def indexedInteractiveSoundGame (idx : ℕ → I)
    (y : ∀ n, YF (idx n))
    (A : ∀ n, ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (PF (idx n)).interactiveSpec Unit))
    (n : ℕ) : Game :=
  (PF (idx n)).interactiveSoundGame (y n) (A n) n

/-- **Concrete-to-asymptotic interactive soundness bridge**: if every `PF (idx n)` has
`SpecialSoundness` on `y n ∉ Interactive.language (Function.swap (RF (idx n)))` and
`(Fintype.card (CF (idx n)) : ℝ≥0)⁻¹` is negligible in `n`, then `indexedInteractiveSoundGame`
satisfies `Game.Indistinguishable` against arbitrary prover families. -/
theorem indistinguishable_interactiveSoundGame_of_negligible {WF : I → Type}
    {RF : ∀ i, WF i → YF i → Prop}
    {extract : ∀ i, YF i → TF i → CF i → ZF i → CF i → ZF i → WF i}
    (idx : ℕ → I) (hsound : ∀ n, (PF (idx n)).SpecialSoundness (RF (idx n)) (extract (idx n)))
    (y : ∀ n, YF (idx n))
    (hy : ∀ n, y n ∉ Interactive.language (Function.swap (RF (idx n))))
    (hneg : Negligible fun n => (Fintype.card (CF (idx n)) : ℝ≥0)⁻¹)
    (Admissible :
      (∀ n, ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) (PF (idx n)).interactiveSpec Unit)) →
      Prop) :
    Game.Indistinguishable (indexedInteractiveSoundGame PF idx y) (fun _ _ => PMF.pure false)
      Admissible := by
  refine Game.SuccWithin.indistinguishable_pure_false (Resource := Unit)
    (Within := fun _ _ _ => True)
    (ε := fun n _ => (Fintype.card (CF (idx n)) : ℝ≥0)⁻¹) (fun _ => True) ?_
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩) (fun _ _ => hneg)
  intro n _ A _
  exact (PF (idx n)).succWithin_interactiveSoundGame (hsound n) (hy n)
    (Resource := Unit) (fun _ _ _ => True) n () (A n) trivial

end InteractiveSoundnessBridge

end Cslib.Crypto.Protocols.SigmaProtocol
