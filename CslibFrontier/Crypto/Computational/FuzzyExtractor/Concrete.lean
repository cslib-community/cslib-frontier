/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Encrypt
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith

/-!
# Concrete security, correctness, and reusability for fuzzy extractors

`FuzzyExtractor.ComputationallySecure`, `FuzzyExtractor.WeaklyReusable`, and
`FuzzyExtractor.StronglyReusable` quantify asymptotically over uniform PPT distinguishers and
oracle adversaries. This module supplies their concrete resource-indexed counterparts using
`Game.IndistinguishableWithin` and `Game.SuccWithin`, together with:

* **Concrete decision-LWE and single-enrollment bridges:** direct `Game.IndistinguishableWithin`
  bridges to `DecisionLWEWithErrors`, `DecisionLWE`, `FuzzyExtractor.ComputationallySecure`, and
  fixed-parameter `ComputationallySecureFor`.
* **Reproduction correctness as concrete one-sided `Game.SuccWithin` (`reproduceFailureGame`,
  `setupReproduceFailureGame`)** for general fuzzy extractors, `SecureSketch.sketchAndExtract`,
  `decodeThenExtract`, `commonMatrixFuzzyExtractor`, and `lweEncryptFuzzyExtractor`.
* **Concrete `SketchAndExtract`, uniform-additive, and LWE FMR reductions:** concrete security of
  `SecureSketch.sketchAndExtract` from concrete extractor security on `(extractorRealLaw,
  extractorIdealLaw)`, exact zero distinguishing error for uniform-additive `decodeThenExtract`,
  and concrete decision-LWE indistinguishability transferring to `lweFuzzyExtractor` and bridging
  back to asymptotic `ComputationallySecure`.
* **Concrete weak and strong reusability:** concrete-to-asymptotic bridges to `WeaklyReusable` and
  `StronglyReusable`, single-enrollment security extraction, concrete weak reusability of
  `commonMatrixFuzzyExtractor` (both FMR-relative and LWE-relative), and concrete strong
  reusability of the Section 5 scheme `lweEncryptFuzzyExtractor` (both at a query schedule `Q` and
  for a per-budget query projection).
* **Concrete adversary-executing separations**: refutations of `Game.SuccWithin` /
  `Game.IndistinguishableWithin` for any resource class containing an explicit concrete attacker
  (non-strong-reusability of `commonMatrixFuzzyExtractor` via `commonMatrixStrongAttack`, key
  leakage in `decodeThenExtract` with `ext _ s := s`, and the trivial-decoder correctness barrier).

## Main definitions

* `Cslib.Crypto.FuzzyExtractor.reproduceFailureGame`,
  `Cslib.Crypto.FuzzyExtractor.setupReproduceFailureGame`: Boolean failure games (`true` iff key
  reproduction mismatches), matching `Game.SuccWithin`.
* `Cslib.Crypto.FuzzyExtractor.keyLeakageDistinguisher`: explicit key-comparison distinguisher
  against `decodeThenExtract` when the seed directly exposes the key.

## References

* [Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith, *Fuzzy Extractors: How to Generate Strong Keys
  from Biometrics and Other Noisy Data*][DodisOstrovskyReyzinSmith2008], Section 2.
* [B. Fuller, X. Meng, and L. Reyzin, *Computational Fuzzy Extractors*][FullerMengReyzin2020],
  Section 4.
* [D. Apon, C. Cho, K. Eldefrawy, and J. Katz, *Efficient, Reusable Fuzzy Extractors from
  LWE*][AponChoEldefrawyKatz2017], Sections 2.1–2.2, 3.3, and 5.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section DecisionLWEWithin

/-- General concrete-to-asymptotic bridge from concrete `Game.IndistinguishableWithin` on
`LWE.realGame` / `LWE.randomGame` to `DecisionLWEWithErrors` along any family `PolyResource` of
resource schedules with negligible concrete error. -/
theorem decisionLWEWithErrors_of_indistinguishableWithin {n m w : ℕ → ℕ}
    {errors : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ))}
    {Resource : Type*}
    {Within : ℕ → Resource → LWE.Distinguisher n m w → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (errors κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) Within ε)
    (hsched : ∀ D, LWE.Distinguisher.IsPPT D →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, Within κ (r κ) D)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => ε κ (r κ))) :
    DecisionLWEWithErrors n m w errors :=
  Game.IndistinguishableWithin.indistinguishable PolyResource h hsched hneg

/-- General concrete-to-asymptotic bridge from concrete `Game.IndistinguishableWithin` with
independent coordinate noise `noise κ` to `DecisionLWE`. -/
theorem decisionLWE_of_indistinguishableWithin {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    {Resource : Type*}
    {Within : ℕ → Resource → LWE.Distinguisher n m w → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) Within ε)
    (hsched : ∀ D, LWE.Distinguisher.IsPPT D →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, Within κ (r κ) D)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => ε κ (r κ))) :
    DecisionLWE n m w noise :=
  decisionLWEWithErrors_of_indistinguishableWithin PolyResource h hsched hneg

end DecisionLWEWithin

namespace FuzzyExtractor

/-! ### Single-enrollment concrete security and reproduction correctness -/

section SingleEnrollment

variable {M Key Helper : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]

/-- **Concrete-to-asymptotic security bridge** for single-enrollment fuzzy extractors:
concrete `Game.IndistinguishableWithin` implies `FuzzyExtractor.ComputationallySecure` whenever
every `Admissible` distinguisher admits a schedule in `PolyResource` with negligible concrete
error. -/
theorem computationallySecure_of_indistinguishableWithin {Resource : Type*}
    {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    {sources : Set ((κ : ℕ) → PMF (M κ))}
    {Within : ℕ → Resource → ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {Admissible : ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (fe κ).realGame (source κ) (D κ))
      (fun D κ => (fe κ).idealGame (source κ) (D κ)) Within ε)
    (hsched : ∀ D, Admissible D →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, Within κ (r κ) D)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => ε κ (r κ))) :
    ComputationallySecure fe sources Admissible :=
  fun source hsource => (h source hsource).indistinguishable PolyResource hsched hneg

/-- Extract fixed-parameter `FuzzyExtractor.ComputationallySecureFor` at security parameter `κ`
and resource budget `r` from concrete `Game.IndistinguishableWithin`. -/
theorem computationallySecureFor_of_indistinguishableWithin {Resource : Type*}
    {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    {sources : Set ((κ : ℕ) → PMF (M κ))}
    {Within : ℕ → Resource → ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (fe κ).realGame (source κ) (D κ))
      (fun D κ => (fe κ).idealGame (source κ) (D κ)) Within ε)
    (κ : ℕ) (r : Resource)
    {sourcesAt : Set (PMF (M κ))}
    (hsources : ∀ W ∈ sourcesAt, ∃ source ∈ sources, source κ = W)
    {AdmissibleAt : (Key κ → Helper κ → Experiment) → Prop}
    (hadm : ∀ D, AdmissibleAt D → ∃ Dfam, Within κ r Dfam ∧ Dfam κ = D) :
    ComputationallySecureFor (fe κ) sourcesAt AdmissibleAt (ε κ r) := by
  intro W hW D hD
  obtain ⟨source, hsource, hsrc⟩ := hsources W hW
  obtain ⟨Dfam, hw, hDfam⟩ := hadm D hD
  subst hsrc hDfam
  exact h source hsource κ r Dfam hw

end SingleEnrollment

section ReproductionGames

/-- Complemented reproduction game for concrete one-sided `Game.SuccWithin` bounds: since
`fe.reproduceGame w w'` outputs `true` on matching keys, mapping `Bool.not` yields `true` iff
reproduction fails. -/
@[expose] noncomputable def reproduceFailureGame {M Key Helper : Type} [DecidableEq Key]
    (fe : FuzzyExtractor M Key Helper) (w w' : M) : Game :=
  (fe.reproduceGame w w').map Bool.not

/-- The success probability of `reproduceFailureGame` equals the failure probability of
`reproduceGame`. -/
@[simp] theorem succProbability_reproduceFailureGame {M Key Helper : Type} [DecidableEq Key]
    (fe : FuzzyExtractor M Key Helper) (w w' : M) :
    Game.succProbability (reproduceFailureGame fe w w') =
      Game.failProbability (fe.reproduceGame w w') := by
  simp [reproduceFailureGame, Game.succProbability, Game.failProbability, PMF.map_apply]

/-- Any fuzzy extractor family with `CorrectWithError` at threshold `t κ` and error `δ κ`
satisfies `Game.SuccWithin` with error `δ κ` on `reproduceFailureGame` against every
reading-pair selector within distance `t κ`. -/
theorem succWithin_reproduceFailureGame_of_correctWithError
    {M Key Helper : ℕ → Type} [∀ κ, DecidableEq (Key κ)]
    {Adversary Resource : Type*}
    {fe : (κ : ℕ) → FuzzyExtractor (M κ) (Key κ) (Helper κ)}
    (dis : ∀ κ, M κ → M κ → ℕ) (t : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (hcorr : ∀ κ, (fe κ).CorrectWithError (dis κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, M κ × M κ)
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → dis κ (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin (fun adv κ => reproduceFailureGame (fe κ) (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) := by
  intro κ r adv hw
  rw [succProbability_reproduceFailureGame]
  exact hcorr κ (select adv κ).1 (select adv κ).2 (hWithin κ r adv hw)

/-- Concrete `Game.SuccWithin` reproduction failure bound for `SecureSketch.sketchAndExtract`
from an error-`δ κ` sketch correctness bound. -/
theorem succWithin_reproduceFailureGame_sketchAndExtract
    {M Key Sketch Seed : ℕ → Type} [∀ κ, DecidableEq (M κ)] [∀ κ, DecidableEq (Key κ)]
    [∀ κ, Fintype (Seed κ)] [∀ κ, Nonempty (Seed κ)]
    {Adversary Resource : Type*}
    (ss : (κ : ℕ) → SecureSketch (M κ) (Sketch κ))
    (ext : (κ : ℕ) → M κ → Seed κ → Key κ)
    (dis : ∀ κ, M κ → M κ → ℕ) (t : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (hsketch : ∀ κ w w', dis κ w w' ≤ t κ →
      Game.failProbability ((ss κ).recoverGame w w') ≤ δ κ)
    (select : Adversary → ∀ κ, M κ × M κ)
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → dis κ (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => reproduceFailureGame ((ss κ).sketchAndExtract (ext κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) := by
  intro κ r adv hw
  rw [succProbability_reproduceFailureGame]
  exact ((ss κ).failProbability_reproduceGame_sketchAndExtract_le (ext κ)
    (select adv κ).1 (select adv κ).2).trans
    (hsketch κ (select adv κ).1 (select adv κ).2 (hWithin κ r adv hw))

/-- Concrete `Game.SuccWithin` reproduction failure bound for `decodeThenExtract` from
decoder correctness `DecoderCorrectWithError`. -/
theorem succWithin_reproduceFailureGame_decodeThenExtract
    {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {Seed Key : ℕ → Type} [∀ κ, Fintype (Seed κ)] [∀ κ, Nonempty (Seed κ)]
    [∀ κ, Inhabited (Key κ)] [∀ κ, DecidableEq (Key κ)]
    {Adversary Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (ext : (κ : ℕ) → (Fin (n κ) → ZMod (q κ)) → Seed κ → Key κ)
    {t : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hdec : ∀ κ, DecoderCorrectWithError (decode κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv →
      hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => reproduceFailureGame
        (decodeThenExtract (m κ) (n κ) (q κ) (decode κ) (ext κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_reproduceFailureGame_of_correctWithError
    (fun _ w w' => hammingDist w w') t δ
    (fun κ => correctHammingWithError_decodeThenExtract_of_decoderCorrectWithError (hdec κ) (ext κ))
    select Within hWithin

end ReproductionGames

/-! ### Concrete `SketchAndExtract`, uniform-additive, and LWE FMR reductions -/

section Constructions

/-- Concrete security transfer for `SecureSketch.sketchAndExtract`: if the extractor's real and
ideal helper/key distributions `(extractorRealLaw, extractorIdealLaw)` are concretely
`(Within, ε)`-indistinguishable for every `source ∈ sources`, then `sketchAndExtract` satisfies
`Game.IndistinguishableWithin` with the same `(Within, ε)`. -/
theorem indistinguishableWithin_sketchAndExtract
    {M Key Sketch Seed : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]
    [∀ κ, Fintype (Seed κ)] [∀ κ, Nonempty (Seed κ)] {Resource : Type*}
    (ss : (κ : ℕ) → SecureSketch (M κ) (Sketch κ))
    (ext : (κ : ℕ) → M κ → Seed κ → Key κ)
    (sources : Set ((κ : ℕ) → PMF (M κ)))
    (Within : ℕ → Resource →
      ((κ : ℕ) → Key κ → SketchHelper (Sketch κ) (Seed κ) → Experiment) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hExt : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (SecureSketch.extractorRealLaw (ext κ) ((ss κ).jointSketch (source κ))).bind
        fun (k, h) => ProbComp.eval (D κ k h))
      (fun D κ => (SecureSketch.extractorIdealLaw ((ss κ).jointSketch (source κ))).bind
        fun (k, h) => ProbComp.eval (D κ k h))
      Within ε) :
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => ((ss κ).sketchAndExtract (ext κ)).realGame (source κ) (D κ))
      (fun D κ => ((ss κ).sketchAndExtract (ext κ)).idealGame (source κ) (D κ))
      Within ε := by
  intro source hsource κ r D hw
  rw [← FuzzyExtractor.securityAdvantage,
    (ss κ).securityAdvantage_sketchAndExtract_eq (ext κ) (source κ) (D κ)]
  exact hExt source hsource κ r D hw

/-- When the reading `source κ` is uniform on `Fin (m κ) → ZMod (q κ)`, the additive-key
`decodeThenExtract` construction has zero concrete distinguishing error for every resource predicate
`Within`. -/
theorem indistinguishableWithin_decodeThenExtract_add_uniform
    {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (Within : ℕ → Resource → ((κ : ℕ) → (Fin (n κ) → ZMod (q κ)) →
      DecodeHelper (m κ) (n κ) (q κ) (Fin (n κ) → ZMod (q κ)) → Experiment) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
        fun (s x : Fin (n κ) → ZMod (q κ)) => s + x).realGame
          (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      (fun D κ => (decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
        fun (s x : Fin (n κ) → ZMod (q κ)) => s + x).idealGame
          (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      Within (fun _ _ => 0) := by
  intro κ r D _
  change (decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
      fun (s x : Fin (n κ) → ZMod (q κ)) => s + x).securityAdvantage
    (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ) ≤ 0
  rw [securityAdvantage_decodeThenExtract_add_uniform_eq_zero]

/-- **Concrete security of `lweFuzzyExtractor` from concrete decisional LWE:** if concrete
`Game.IndistinguishableWithin` holds for `LWE.realGame` / `LWE.randomGame` with error distribution
`source`, resource predicate `LWEWithin`, and error surface `εLWE`, and `mapKey`, `mapUniform` map
every `Within κ r D` to `LWEWithin` certificates for `LWEFamily.keyReduction D` and
`LWEFamily.uniformReduction D`, then `lweFuzzyExtractor` is concretely
`(Within, εLWE κ (mapKey κ r) + εLWE κ (mapUniform κ r))`-indistinguishable. -/
theorem indistinguishableWithin_lweFuzzyExtractor_of_lweWithErrors
    {m k l w : ℕ → ℕ}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    {LWERes Resource : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher l m w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    {Within : ℕ → Resource → LWEFamily.Distinguisher m k l w → Prop}
    (mapKey mapUniform : ℕ → Resource → LWERes)
    (hKey : ∀ κ r D, Within κ r D →
      LWEWithin κ (mapKey κ r) (LWEFamily.keyReduction D))
    (hUniform : ∀ κ r D, Within κ r D →
      LWEWithin κ (mapUniform κ r) (LWEFamily.uniformReduction D)) :
    Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).realGame
        (source κ) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).idealGame
        (source κ) (D κ))
      Within (fun κ r => εLWE κ (mapKey κ r) + εLWE κ (mapUniform κ r)) := by
  intro κ r D hw
  have h1 := hLWE κ (mapKey κ r) (LWEFamily.keyReduction D) (hKey κ r D hw)
  have h2 := hLWE κ (mapUniform κ r) (LWEFamily.uniformReduction D) (hUniform κ r D hw)
  have hle : (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).securityAdvantage
      (source κ) (D κ) ≤
      LWE.advantage (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ))) (source κ)
        (LWEFamily.keyReduction D κ) +
      LWE.advantage (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ))) (source κ)
        (LWEFamily.uniformReduction D κ) :=
    securityAdvantage_lweFuzzyExtractor_le (decode κ) (source κ) (D κ)
  exact hle.trans (add_le_add h1 h2)

/-- Concrete-to-asymptotic recovery for `lweFuzzyExtractor`: if concrete decisional LWE holds along
resource schedules `PolyLWERes` with negligible concrete error, then `lweFuzzyExtractor` is
asymptotically `ComputationallySecure` against `LWEFamily.Distinguisher.IsPPT`. -/
theorem computationallySecure_lweFuzzyExtractor_of_lweWithErrorsWithin
    {m k l w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    {LWERes : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher l m w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (PolyLWERes : (ℕ → LWERes) → Prop)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    (hsched : ∀ DLWE, LWE.Distinguisher.IsPPT DLWE →
      ∃ r : ℕ → LWERes, PolyLWERes r ∧ ∀ κ, LWEWithin κ (r κ) DLWE)
    (hneg : ∀ r : ℕ → LWERes, PolyLWERes r → Negligible (fun κ => εLWE κ (r κ))) :
    ComputationallySecure
      (fun κ => lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
      {source} LWEFamily.Distinguisher.IsPPT := by
  rintro s hs D hD
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have h1 := decisionLWEWithErrors_of_indistinguishableWithin PolyLWERes hLWE hsched hneg _
    (LWEFamily.isPPT_keyReduction hm hk hl hw hD)
  have h2 := decisionLWEWithErrors_of_indistinguishableWithin PolyLWERes hLWE hsched hneg _
    (LWEFamily.isPPT_uniformReduction hm hk hl hw hD)
  refine negligible_of_le (h1.add h2) fun κ => ?_
  exact securityAdvantage_lweFuzzyExtractor_le (decode κ) (s κ) (D κ)

end Constructions

/-! ### Concrete weak and strong reusability -/

section ConcreteReusability

/-- Concrete-to-asymptotic bridge for weak reusability against word adversaries. -/
theorem weaklyReusable_of_indistinguishableWithin {PP Key Helper : ℕ → Type}
    [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)] {m w : ℕ → ℕ} {Resource : Type*}
    {setup : (κ : ℕ) → ProbComp (PP κ)}
    {fe : (κ : ℕ) → PP κ → FuzzyExtractor (Fin (m κ) → ZMod (2 ^ w κ)) (Key κ) (Helper κ)}
    {t : ℕ → ℕ} {sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))}
    {encView : (κ : ℕ) → PP κ × Helper κ ↪ List Bool}
    {encHelper : (κ : ℕ) → Helper κ ↪ List Bool}
    {encKey : (κ : ℕ) → Key κ ↪ List Bool}
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {Admissible : WordReuseAdversary → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun A κ => weakReuseRealGame (setup κ) (fe κ) (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (encView κ) (encHelper κ) (encKey κ) κ))
      (fun A κ => weakReuseIdealGame (setup κ) (fe κ) (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (encView κ) (encHelper κ) (encKey κ) κ))
      Within ε)
    (hsched : ∀ A, Admissible A →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, Within κ (r κ) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => ε κ (r κ))) :
    WeaklyReusable setup fe t sources encView encHelper encKey Admissible :=
  fun source hsource => (h source hsource).indistinguishable PolyResource hsched hneg

/-- Concrete-to-asymptotic bridge for strong reusability against word adversaries. -/
theorem stronglyReusable_of_indistinguishableWithin {PP Key Helper : ℕ → Type}
    [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)] {m w : ℕ → ℕ} {Resource : Type*}
    {setup : (κ : ℕ) → ProbComp (PP κ)}
    {fe : (κ : ℕ) → PP κ → FuzzyExtractor (Fin (m κ) → ZMod (2 ^ w κ)) (Key κ) (Helper κ)}
    {t : ℕ → ℕ} {sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))}
    {encView : (κ : ℕ) → PP κ × Helper κ ↪ List Bool}
    {encHelper : (κ : ℕ) → Helper κ ↪ List Bool}
    {encKey : (κ : ℕ) → Key κ ↪ List Bool}
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {Admissible : WordReuseAdversary → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun A κ => strongReuseRealGame (setup κ) (fe κ) (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (encView κ) (encProd (encHelper κ) (encKey κ)) (encKey κ)
          κ))
      (fun A κ => strongReuseIdealGame (setup κ) (fe κ) (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (encView κ) (encProd (encHelper κ) (encKey κ)) (encKey κ)
          κ))
      Within ε)
    (hsched : ∀ A, Admissible A →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ κ, Within κ (r κ) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun κ => ε κ (r κ))) :
    StronglyReusable setup fe t sources encView encHelper encKey Admissible :=
  fun source hsource => (h source hsource).indistinguishable PolyResource hsched hneg

/-- Concrete weak reusability of a parameter-independent scheme `fun _ => fe₀ κ` implies concrete
single-enrollment `Game.IndistinguishableWithin` via the no-query embedding
`WeakReuseAdversary.ofDistinguisher`. -/
theorem indistinguishableWithin_of_weakReuse
    {PP Key Helper : ℕ → Type} [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)]
    {m q : ℕ → ℕ} {Resource : Type*}
    (setup : (κ : ℕ) → ProbComp (PP κ))
    (fe₀ : (κ : ℕ) → FuzzyExtractor (Fin (m κ) → ZMod (q κ)) (Key κ) (Helper κ))
    (t : ℕ → ℕ) (sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (q κ))))
    (ReuseWithin : ℕ → Resource →
      ((κ : ℕ) → WeakReuseAdversary (PP κ) (m κ) (q κ) (Key κ) (Helper κ) (Helper κ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hReuse : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun adv κ => weakReuseRealGame (setup κ) (fun _ => fe₀ κ) (source κ) (t κ) (adv κ))
      (fun adv κ => weakReuseIdealGame (setup κ) (fun _ => fe₀ κ) (source κ) (t κ) (adv κ))
      ReuseWithin ε)
    {SingleWithin : ℕ → Resource → ((κ : ℕ) → Key κ → Helper κ → Experiment) → Prop}
    (hEmbed : ∀ κ r D, SingleWithin κ r D →
      ReuseWithin κ r fun κ => WeakReuseAdversary.ofDistinguisher (D κ)) :
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (fe₀ κ).realGame (source κ) (D κ))
      (fun D κ => (fe₀ κ).idealGame (source κ) (D κ))
      SingleWithin ε := by
  intro source hsource κ r D hw
  rw [← FuzzyExtractor.securityAdvantage,
    ← weakReuseAdvantage_ofDistinguisher_eq_securityAdvantage (setup κ) (fe₀ κ) (source κ) (t κ)
      (D κ)]
  exact hReuse source hsource κ r (fun κ => WeakReuseAdversary.ofDistinguisher (D κ))
    (hEmbed κ r D hw)

/-- Complemented setup-averaged reproduction game matching `Game.SuccWithin`. -/
@[expose] noncomputable def setupReproduceFailureGame {PP : Type} {m q : ℕ} {Key Helper : Type}
    [DecidableEq Key] (setup : ProbComp PP)
    (fe : PP → FuzzyExtractor (Fin m → ZMod q) Key Helper) (w w' : Fin m → ZMod q) : Game :=
  (setupReproduceGame setup fe w w').map Bool.not

/-- The success probability of `setupReproduceFailureGame` equals the failure probability of
`setupReproduceGame`. -/
@[simp] theorem succProbability_setupReproduceFailureGame {PP : Type} {m q : ℕ}
    {Key Helper : Type} [DecidableEq Key] (setup : ProbComp PP)
    (fe : PP → FuzzyExtractor (Fin m → ZMod q) Key Helper) (w w' : Fin m → ZMod q) :
    Game.succProbability (setupReproduceFailureGame setup fe w w') =
      Game.failProbability (setupReproduceGame setup fe w w') := by
  simp [setupReproduceFailureGame, Game.succProbability, Game.failProbability, PMF.map_apply]

/-- Any family satisfying `SetupCorrectHammingWithError` at threshold `t κ` and error `δ κ`
satisfies `Game.SuccWithin` on `setupReproduceFailureGame` for all reading pairs within Hamming
distance `t κ`. -/
theorem succWithin_setupReproduceFailureGame_of_setupCorrect
    {PP : ℕ → Type} {m q : ℕ → ℕ} {Key Helper : ℕ → Type} [∀ κ, DecidableEq (Key κ)]
    {Adversary Resource : Type*}
    {setup : (κ : ℕ) → ProbComp (PP κ)}
    {fe : (κ : ℕ) → PP κ → FuzzyExtractor (Fin (m κ) → ZMod (q κ)) (Key κ) (Helper κ)}
    (t : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (hcorr : ∀ κ, SetupCorrectHammingWithError (setup κ) (fe κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => setupReproduceFailureGame (setup κ) (fe κ) (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) := by
  intro κ r adv hw
  rw [succProbability_setupReproduceFailureGame]
  exact hcorr κ (select adv κ).1 (select adv κ).2 (hWithin κ r adv hw)

/-- Concrete `Game.SuccWithin` setup correctness of `commonMatrixFuzzyExtractor` relative to a
caller-supplied decoder satisfying `DecoderCorrectWithError`. -/
theorem succWithin_setupReproduceFailureGame_commonMatrix
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Adversary Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    {t : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hdec : ∀ κ, DecoderCorrectWithError (decode κ) (t κ) (δ κ))
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => setupReproduceFailureGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_setupReproduceFailureGame_of_setupCorrect t δ
    (fun κ => setupCorrect_commonMatrixFuzzyExtractor_of_decoderCorrectWithError (hdec κ))
    select Within hWithin

/-- Concrete `Game.SuccWithin` setup correctness of `lweEncryptFuzzyExtractor` relative to a
caller-supplied decoder satisfying `DecoderCorrectWithError`, when the encryption error support
stays strictly inside the `[3q / 8, 5q / 8]` threshold margin. -/
theorem succWithin_setupReproduceFailureGame_lweEncrypt
    {m n l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Adversary Resource : Type*}
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (q κ)))
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    {t : ℕ → ℕ} {δ : ℕ → ℝ≥0}
    (hdec : ∀ κ, DecoderCorrectWithError (decode κ) (t κ) (δ κ))
    (herr : ∀ κ, ∀ e ∈ (ProbComp.eval (E κ)).support, ∀ i : Fin (l κ),
      8 * (e i).valMinAbs.natAbs + 4 ≤ q κ)
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (hWithin : ∀ κ r adv, Within κ r adv → hammingDist (select adv κ).1 (select adv κ).2 ≤ t κ) :
    Game.SuccWithin
      (fun adv κ => setupReproduceFailureGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (q κ) (E κ) (decode κ))
        (select adv κ).1 (select adv κ).2)
      Within (fun κ _ => δ κ) :=
  succWithin_setupReproduceFailureGame_of_setupCorrect t δ
    (fun κ => setupCorrect_lweEncryptFuzzyExtractor_of_decoderCorrectWithError (hdec κ) (herr κ))
    select Within hWithin

/-! ### Concrete common-matrix weak reusability and Section 5 strong reusability -/

/-- **Concrete weak reusability of `commonMatrixFuzzyExtractor` from concrete FMR security:**
transfer concrete security of `lweFuzzyExtractor` via `LWEFamily.commonMatrixSimulator` with exact
error preservation (`weakReuseAdvantage_commonMatrixFuzzyExtractor_eq`). -/
theorem weakReuse_indistinguishableWithin_commonMatrix_of_fmr
    {m k l w : ℕ → ℕ} {t : ℕ → ℕ}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    {sources : Set ((κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))}
    {FMRRes Resource : Type*}
    {FMRWithin : ℕ → FMRRes → LWEFamily.Distinguisher m k l w → Prop}
    {εFMR : ℕ → FMRRes → ℝ≥0}
    (hFMR : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).realGame
        (source κ) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)).idealGame
        (source κ) (D κ))
      FMRWithin εFMR)
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    (mapSim : ℕ → Resource → FMRRes)
    (hSim : ∀ κ r A, Within κ r A →
      FMRWithin κ (mapSim κ r) (LWEFamily.commonMatrixSimulator t A)) :
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun A κ => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      (fun A κ => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      Within (fun κ r => εFMR κ (mapSim κ r)) := by
  intro source hsource κ r A hw
  rw [← weakReuseAdvantage,
    weakReuseAdvantage_commonMatrixFuzzyExtractor_eq (decode κ) (source κ) (t κ) _]
  exact hFMR source hsource κ (mapSim κ r) (LWEFamily.commonMatrixSimulator t A) (hSim κ r A hw)

/-- **Concrete weak reusability of `commonMatrixFuzzyExtractor` directly from concrete LWE:**
combines `weakReuseAdvantage_commonMatrixFuzzyExtractor_le` with concrete decisional LWE
indistinguishability. -/
theorem weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors
    {m k l w : ℕ → ℕ} {t : ℕ → ℕ}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    {LWERes Resource : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher l m w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (l κ) → ZMod (2 ^ w κ)))
        (source κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    (mapKey mapUniform : ℕ → Resource → LWERes)
    (hKey : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapKey κ r)
        (LWEFamily.keyReduction (LWEFamily.commonMatrixSimulator (k := k) t A)))
    (hUniform : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapUniform κ r)
        (LWEFamily.uniformReduction (LWEFamily.commonMatrixSimulator (k := k) t A))) :
    Game.IndistinguishableWithin
      (fun A κ => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      (fun A κ => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
        (source κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ))
      Within (fun κ r => εLWE κ (mapKey κ r) + εLWE κ (mapUniform κ r)) := by
  intro κ r A hw
  have h1 := hLWE κ (mapKey κ r) _ (hKey κ r A hw)
  have h2 := hLWE κ (mapUniform κ r) _ (hUniform κ r A hw)
  have hle := weakReuseAdvantage_commonMatrixFuzzyExtractor_le (decode κ) (source κ) (t κ)
    (A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
      (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)) κ)
  exact hle.trans (add_le_add h1 h2)

/-- **Concrete strong reusability of `lweEncryptFuzzyExtractor` at a query schedule `Q`:**
given concrete decisional LWE on `m κ + (Q κ + 1) * l κ` samples, `E κ` distributed as
`χ κ ^ l κ`, a query-count guarantee `(A.query κ view).IsQueryBounded (Q κ)` from `Within κ r A`,
and resource maps `mapReal, mapIdeal` preserving `LWEWithin` for the real and ideal reductions,
`lweEncryptFuzzyExtractor` satisfies concrete strong-reusability `Game.IndistinguishableWithin`
with error `εLWE κ (mapReal κ r) + εLWE κ (mapIdeal κ r)`. -/
theorem strongReuse_indistinguishableWithin_lweEncrypt_of_lwe
    {m n l w : ℕ → ℕ} {t Q : ℕ → ℕ}
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (2 ^ w κ)))
    (hE : ∀ κ, ProbComp.eval (E κ) = PMF.pi fun _ => χ κ)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ))))
    {LWERes Resource : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher n (fun κ => m κ + (Q κ + 1) * l κ) w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (Q κ + 1) * l κ) => χ κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    {Within : ℕ → Resource → WordReuseAdversary → Prop}
    (hQueryBound : ∀ κ r A, Within κ r A → ∀ view, (A.query κ view).IsQueryBounded (Q κ))
    (mapReal mapIdeal : ℕ → Resource → LWERes)
    (hReal : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapReal κ r) fun κ' => encryptRealReduction (t κ') (Q κ')
        (A.toReuseAdversary (m κ') (w κ')
          (encProd (Cslib.Matrix.encBinary (m κ') (n κ') (w κ'))
            (encEncryptHelper (m κ') (n κ') (l κ') (w κ')))
          (encProd (encEncryptHelper (m κ') (n κ') (l κ') (w κ')) (encBitString (l κ')))
          (encBitString (l κ')) κ'))
    (hIdeal : ∀ κ r A, Within κ r A →
      LWEWithin κ (mapIdeal κ r) fun κ' => encryptIdealReduction (t κ') (Q κ')
        (A.toReuseAdversary (m κ') (w κ')
          (encProd (Cslib.Matrix.encBinary (m κ') (n κ') (w κ'))
            (encEncryptHelper (m κ') (n κ') (l κ') (w κ')))
          (encProd (encEncryptHelper (m κ') (n κ') (l κ') (w κ')) (encBitString (l κ')))
          (encBitString (l κ')) κ')) :
    Game.IndistinguishableWithin
      (fun A κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ)
          (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
            (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
          (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
          (encBitString (l κ)) κ))
      (fun A κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ)
          (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
            (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
          (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
          (encBitString (l κ)) κ))
      Within (fun κ r => εLWE κ (mapReal κ r) + εLWE κ (mapIdeal κ r)) := by
  intro κ r A hw
  have h1 := hLWE κ (mapReal κ r) _ (hReal κ r A hw)
  have h2 := hLWE κ (mapIdeal κ r) _ (hIdeal κ r A hw)
  have hle := strongReuseAdvantage_lweEncryptFuzzyExtractor_le (E κ) (decode κ)
    (PMF.pi fun _ => χ κ) (t κ) (Q κ)
    (A.toReuseAdversary (m κ) (w κ)
      (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
        (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
      (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
      (encBitString (l κ)) κ)
    (fun _ _ => OracleCodec.isQueryBounded_adapt _ (hQueryBound κ r A hw _))
  rw [hE, encryptLWEErrorLaw_pi] at hle
  exact hle.trans (add_le_add h1 h2)

/-- **Budget-indexed strong reusability of `lweEncryptFuzzyExtractor`:** when the adversary budget
`r : Resource` itself determines the query cap `queries κ r`, the strong-reusability advantage at
`(κ, r)` is bounded by the concrete `(m κ + (queries κ r + 1) * l κ)`-sample LWE advantages of the
typed real and ideal reductions. -/
theorem strongReuse_indistinguishableWithin_lweEncrypt_of_queryBudget
    {m n l w : ℕ → ℕ} {t : ℕ → ℕ}
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (2 ^ w κ)))
    (hE : ∀ κ, ProbComp.eval (E κ) = PMF.pi fun _ => χ κ)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ))))
    {Resource : Type*}
    (Within : ℕ → Resource → WordReuseAdversary → Prop)
    (queries : ℕ → Resource → ℕ)
    (hQueryBound : ∀ κ r A, Within κ r A →
      ∀ view, (A.query κ view).IsQueryBounded (queries κ r))
    (εReal εIdeal : ℕ → Resource → ℝ≥0)
    (hRealBound : ∀ κ r A, Within κ r A →
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (queries κ r + 1) * l κ) => χ κ)
        (encryptRealReduction (t κ) (queries κ r)
          (A.toReuseAdversary (m κ) (w κ)
            (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
              (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
            (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
            (encBitString (l κ)) κ)) ≤ εReal κ r)
    (hIdealBound : ∀ κ r A, Within κ r A →
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (queries κ r + 1) * l κ) => χ κ)
        (encryptIdealReduction (t κ) (queries κ r)
          (A.toReuseAdversary (m κ) (w κ)
            (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
              (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
            (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
            (encBitString (l κ)) κ)) ≤ εIdeal κ r) :
    Game.IndistinguishableWithin
      (fun A κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ)
          (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
            (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
          (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
          (encBitString (l κ)) κ))
      (fun A κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
        (PMF.pi fun _ => χ κ) (t κ)
        (A.toReuseAdversary (m κ) (w κ)
          (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
            (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
          (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
          (encBitString (l κ)) κ))
      Within (fun κ r => εReal κ r + εIdeal κ r) := by
  intro κ r A hw
  have hle := strongReuseAdvantage_lweEncryptFuzzyExtractor_le (E κ) (decode κ)
    (PMF.pi fun _ => χ κ) (t κ) (queries κ r)
    (A.toReuseAdversary (m κ) (w κ)
      (encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
        (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
      (encProd (encEncryptHelper (m κ) (n κ) (l κ) (w κ)) (encBitString (l κ)))
      (encBitString (l κ)) κ)
    (fun _ _ => OracleCodec.isQueryBounded_adapt _ (hQueryBound κ r A hw _))
  rw [hE, encryptLWEErrorLaw_pi] at hle
  exact hle.trans (add_le_add (hRealBound κ r A hw) (hIdealBound κ r A hw))

/-- Concrete-to-asymptotic bridge for `lweEncryptFuzzyExtractor` from concrete decisional LWE:
recovers `stronglyReusable_lweEncryptFuzzyExtractor` from a concrete LWE indistinguishability bound
along a negligible polynomial schedule `PolyLWERes`. -/
theorem stronglyReusable_lweEncrypt_of_lweWithin
    {m n l w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {t : ℕ → ℕ} (ht : ComputableInPolyTime t encUnary encUnary) (Q : ℕ → ℕ)
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (E : (κ : ℕ) → ProbComp (Fin (l κ) → ZMod (2 ^ w κ)))
    (hE : ∀ κ, ProbComp.eval (E κ) = PMF.pi fun _ => χ κ)
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ))))
    {LWERes : Type*}
    {LWEWithin : ℕ → LWERes → LWE.Distinguisher n (fun κ => m κ + (Q κ + 1) * l κ) w → Prop}
    {εLWE : ℕ → LWERes → ℝ≥0}
    (PolyLWERes : (ℕ → LWERes) → Prop)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + (Q κ + 1) * l κ) => χ κ) (D κ))
      (fun D κ => LWE.randomGame (D κ)) LWEWithin εLWE)
    (hsched : ∀ DLWE, LWE.Distinguisher.IsPPT DLWE →
      ∃ r : ℕ → LWERes, PolyLWERes r ∧ ∀ κ, LWEWithin κ (r κ) DLWE)
    (hneg : ∀ r : ℕ → LWERes, PolyLWERes r → Negligible (fun κ => εLWE κ (r κ))) :
    StronglyReusable
      (fun κ => ProbComp.uniform (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (fun κ => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (E κ) (decode κ))
      t {fun κ => PMF.pi fun _ => χ κ}
      (fun κ => encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
        (encEncryptHelper (m κ) (n κ) (l κ) (w κ)))
      (fun κ => encEncryptHelper (m κ) (n κ) (l κ) (w κ))
      (fun κ => encBitString (l κ))
      (fun A => A.IsPPT ∧ ∀ κ view, (A.query κ view).IsQueryBounded (Q κ)) :=
  stronglyReusable_lweEncryptFuzzyExtractor hm hn hl hw ht Q χ E hE decode
    (decisionLWE_of_indistinguishableWithin PolyLWERes hLWE hsched hneg)

end ConcreteReusability

/-! ### Concrete adversary-executing separations and impossibility bounds -/

section Separations

/-- **Non-strong-reusability separation for `commonMatrixFuzzyExtractor`:** for any resource
class `Within` that admits the 1-query attacker `commonMatrixStrongAttack (decode κ)` at `(κ, r)`
with decoder error `hdec : DecoderCorrectWithError (decode κ) 0 δ`, concrete strong
reusability cannot hold with advantage bound strictly below `1 - δ - 1 / (q κ) ^ k κ`. -/
theorem not_strongReuseWithin_commonMatrix_of_attack
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (W : (κ : ℕ) → PMF (Fin (m κ) → ZMod (q κ))) (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      ((κ : ℕ) → StrongReuseAdversary (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)))
        (m κ) (q κ) (Fin (k κ) → ZMod (q κ)) (Fin (m κ) → ZMod (q κ))
        (Fin (k κ) → ZMod (q κ))) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (κ : ℕ) (r : Resource) {δ : ℝ≥0}
    (hdec : DecoderCorrectWithError (decode κ) 0 δ)
    (hw : Within κ r fun κ' => commonMatrixStrongAttack (decode κ'))
    (hlt : (ε κ r : ℝ) < 1 - (δ : ℝ) - 1 / (q κ : ℝ) ^ k κ) :
    ¬ Game.IndistinguishableWithin
      (fun adv κ' => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin (m κ')) (Fin (k κ' + l κ')) (ZMod (q κ'))))
        (commonMatrixFuzzyExtractor (m κ') (k κ') (l κ') (q κ') (decode κ'))
        (W κ') (t κ') (adv κ'))
      (fun adv κ' => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin (m κ')) (Fin (k κ' + l κ')) (ZMod (q κ'))))
        (commonMatrixFuzzyExtractor (m κ') (k κ') (l κ') (q κ') (decode κ'))
        (W κ') (t κ') (adv κ'))
      Within ε := by
  intro hInd
  have hle : (strongReuseAdvantage
      (ProbComp.uniform (Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ))))
      (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ))
      (W κ) (t κ) (commonMatrixStrongAttack (decode κ)) : ℝ) ≤ ε κ r :=
    NNReal.coe_le_coe.mpr (hInd κ r (fun κ' => commonMatrixStrongAttack (decode κ')) hw)
  have hge := strongReuseAdvantage_commonMatrixStrongAttack_ge hdec (W κ) (t κ)
  linarith

/-- Explicit key-comparison distinguisher against a `decodeThenExtract` construction whose seed
is directly a `Key` element (`Seed = Key`): ignores the matrix and ciphertext and tests `r = s`. -/
@[expose] def keyLeakageDistinguisher {m n q : ℕ} {Key : Type} [DecidableEq Key]
    (r : Key) (h : DecodeHelper m n q Key) : Experiment :=
  return decide (r = h.seed)

/-- For `ext _ s := s` on `Seed = Key`, `keyLeakageDistinguisher` achieves distinguishing advantage
at least `1 - 1 / |Key|` on every source `W`, because it accepts with probability `1` in `realGame`
and `1 / |Key|` in `idealGame`. -/
theorem securityAdvantage_decodeThenExtract_id_ge
    (m n q : ℕ) [NeZero q] (Key : Type) [Fintype Key] [Nonempty Key] [Inhabited Key]
    [DecidableEq Key]
    (decode : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) →
      ProbComp (Option (Fin n → ZMod q)))
    (W : PMF (Fin m → ZMod q)) :
    1 - 1 / (Fintype.card Key : ℝ) ≤
      (decodeThenExtract m n q decode (fun _ (s : Key) => s)).securityAdvantage W
        (keyLeakageDistinguisher (m := m) (n := n) (q := q)) := by
  have hreal : (decodeThenExtract m n q decode (fun _ (s : Key) => s)).realGame W
      keyLeakageDistinguisher true = 1 := by
    simp [pmf_norm, FuzzyExtractor.realGame, Game.withSetup, FuzzyExtractor.realExperiment,
      decodeThenExtract, keyLeakageDistinguisher, ProbComp.eval_uniform, decide_true,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  have hideal : (decodeThenExtract m n q decode (fun _ (s : Key) => s)).idealGame W
      keyLeakageDistinguisher true = ((Fintype.card Key : ℝ≥0∞))⁻¹ := by
    simp only [pmf_norm, FuzzyExtractor.idealGame, Game.withSetup, FuzzyExtractor.idealExperiment,
      decodeThenExtract, keyLeakageDistinguisher, ProbComp.eval_uniform]
    refine PMF.bind_apply_of_forall _ fun _ => PMF.bind_apply_of_forall _ fun _ =>
      PMF.bind_apply_of_forall _ fun _ => PMF.bind_apply_of_forall _ fun _ => ?_
    rw [Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply]
  have hr : (Game.succProbability
      ((decodeThenExtract m n q decode (fun _ (s : Key) => s)).realGame W
        keyLeakageDistinguisher) : ℝ) = 1 := by
    rw [Game.coe_succProbability, hreal]
    simp
  have hi : (Game.succProbability
      ((decodeThenExtract m n q decode (fun _ (s : Key) => s)).idealGame W
        keyLeakageDistinguisher) : ℝ) = 1 / (Fintype.card Key : ℝ) := by
    rw [Game.coe_succProbability, hideal]
    simp [ENNReal.toReal_inv]
  rw [FuzzyExtractor.securityAdvantage, Game.coe_advantage, hr, hi]
  exact le_abs_self _

/-- **Key-leakage separation:** if `ext _ s := s` exposes the key in the public seed of
`decodeThenExtract`, then no concrete resource predicate admitting `keyLeakageDistinguisher` can
certify `Game.IndistinguishableWithin` with error `< 1 - 1 / |Key κ|`. -/
theorem not_indistinguishableWithin_decodeThenExtract_id
    {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Key : ℕ → Type}
    [∀ κ, Fintype (Key κ)] [∀ κ, Nonempty (Key κ)] [∀ κ, Inhabited (Key κ)]
    [∀ κ, DecidableEq (Key κ)]
    {Resource : Type*}
    (decode : (κ : ℕ) → Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (n κ) → ZMod (q κ))))
    (source : (κ : ℕ) → PMF (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource →
      ((κ : ℕ) → Key κ → DecodeHelper (m κ) (n κ) (q κ) (Key κ) → Experiment) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (κ : ℕ) (r : Resource)
    (hw : Within κ r fun _ => keyLeakageDistinguisher)
    (hlt : (ε κ r : ℝ) < 1 - 1 / (Fintype.card (Key κ) : ℝ)) :
    ¬ Game.IndistinguishableWithin
      (fun D κ' => (decodeThenExtract (m κ') (n κ') (q κ') (decode κ')
        (fun _ (s : Key κ') => s)).realGame (source κ') (D κ'))
      (fun D κ' => (decodeThenExtract (m κ') (n κ') (q κ') (decode κ')
        (fun _ (s : Key κ') => s)).idealGame (source κ') (D κ'))
      Within ε := by
  intro hSec
  have hle : ((decodeThenExtract (m κ) (n κ) (q κ) (decode κ)
      (fun _ (s : Key κ) => s)).securityAdvantage (source κ) keyLeakageDistinguisher : ℝ) ≤
      ε κ r :=
    NNReal.coe_le_coe.mpr (hSec κ r (fun _ => keyLeakageDistinguisher) hw)
  have hge := securityAdvantage_decodeThenExtract_id_ge (m κ) (n κ) (q κ) (Key κ)
    (decode κ) (source κ)
  linarith

private theorem reproduceGame_lwe_noneDecoder_apply_true
    (m k l q : ℕ) [NeZero q] (w w' : Fin m → ZMod q) :
    (lweFuzzyExtractor m k l q fun _ _ => pure none).reproduceGame w w' true =
      ((q : ℝ≥0∞) ^ k)⁻¹ := by
  simp only [pmf_norm, FuzzyExtractor.reproduceGame, FuzzyExtractor.reproduceCheck,
    lweFuzzyExtractor, decodeThenExtract, ProbComp.eval_uniform]
  refine PMF.bind_apply_of_forall _ fun _ => ?_
  let e : (Fin k → ZMod q) × (Fin l → ZMod q) ≃ (Fin (k + l) → ZMod q) :=
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun s => (fun i => s (Fin.castAdd l i), fun j => s (Fin.natAdd k j))
      left_inv := fun p => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
      right_inv := fun s => funext fun t =>
        Fin.addCases (fun _ => by simp) (fun _ => by simp) t }
  have hfun (s : Fin (k + l) → ZMod q) :
      ((PMF.uniformOfFintype Unit).bind fun _ =>
        PMF.pure (decide ((default : Fin k → ZMod q) =
          fun i => s (Fin.castAdd l i)))) true =
      if (fun i => s (Fin.castAdd l i)) = default then (1 : ℝ≥0∞) else 0 := by
    rw [PMF.bind_const, PMF.pure_apply]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hfun, PMF.uniformOfFintype_apply]
  rw [← e.sum_comp]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hterm : ∀ p : (Fin k → ZMod q) × (Fin l → ZMod q),
      (Fintype.card (Fin (k + l) → ZMod q) : ℝ≥0∞)⁻¹ *
        (if (fun i => e p (Fin.castAdd l i)) = default then (1 : ℝ≥0∞) else 0) =
      if p.1 = default then ((q : ℝ≥0∞) ^ (k + l))⁻¹ else 0 := by
    rintro ⟨s₁, s₂⟩
    have hL : (fun i => e (s₁, s₂) (Fin.castAdd l i)) = s₁ := funext fun _ => by simp [e]
    rw [hL]
    split_ifs <;> simp [ZMod.card]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hin (s₁ : Fin k → ZMod q) :
      (∑ _ : Fin l → ZMod q, if s₁ = default then ((q : ℝ≥0∞) ^ (k + l))⁻¹ else 0) =
      (Fintype.card (Fin l → ZMod q) : ℝ≥0∞) *
        if s₁ = default then ((q : ℝ≥0∞) ^ (k + l))⁻¹ else 0 := by
    simp [nsmul_eq_mul]
  simp_rw [hin]
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, pow_add]
  have hqnt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  rw [ENNReal.mul_inv (a := (q : ℝ≥0∞) ^ k) (b := (q : ℝ≥0∞) ^ l)
      (Or.inl (pow_ne_zero _ hq0)) (Or.inr (pow_ne_zero l hq0)),
    mul_comm (((q : ℝ≥0∞) ^ k)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero l hq0) (ENNReal.pow_ne_top hqnt), one_mul]

/-- For a failing decoder `fun _ _ => pure none`, `lweFuzzyExtractor` reproduces `default` on
every input, so `reproduceFailureGame` succeeds (reproduction fails) with probability
`1 - 1 / q ^ k` even when `w' = w`. -/
theorem succProbability_reproduceFailureGame_lwe_noneDecoder
    (m k l q : ℕ) [NeZero q] (w w' : Fin m → ZMod q) :
    1 - 1 / (q : ℝ) ^ k ≤
      (Game.succProbability
        (reproduceFailureGame (lweFuzzyExtractor m k l q fun _ _ => pure none) w w') : ℝ) := by
  have hsum : (Game.succProbability
      ((lweFuzzyExtractor m k l q fun _ _ => pure none).reproduceGame w w') : ℝ) +
      (Game.failProbability
        ((lweFuzzyExtractor m k l q fun _ _ => pure none).reproduceGame w w') : ℝ) = 1 := by
    have hs := Game.succProbability_add_failProbability
      ((lweFuzzyExtractor m k l q fun _ _ => pure none).reproduceGame w w')
    exact congrArg ((↑) : ℝ≥0 → ℝ) hs
  have hsucc : (Game.succProbability
      ((lweFuzzyExtractor m k l q fun _ _ => pure none).reproduceGame w w') : ℝ) =
      1 / (q : ℝ) ^ k := by
    rw [Game.coe_succProbability, reproduceGame_lwe_noneDecoder_apply_true]
    simp [ENNReal.toReal_inv]
  rw [succProbability_reproduceFailureGame]
  linarith

/-- **Decoder correctness barrier:** no concrete `Game.SuccWithin` bound strictly below
`1 - 1 / (q κ) ^ k κ` can hold for `lweFuzzyExtractor` with the failing decoder
`fun _ _ => pure none` whenever the resource predicate admits at least one reading pair `(w, w')`
(even at distance `0`). -/
theorem not_succWithin_reproduceFailureGame_lwe_noneDecoder
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Adversary Resource : Type*}
    (select : Adversary → ∀ κ, (Fin (m κ) → ZMod (q κ)) × (Fin (m κ) → ZMod (q κ)))
    (Within : ℕ → Resource → Adversary → Prop)
    (bound : ℕ → Resource → ℝ≥0)
    (κ : ℕ) (r : Resource) (adv : Adversary)
    (hw : Within κ r adv)
    (hlt : (bound κ r : ℝ) < 1 - 1 / (q κ : ℝ) ^ k κ) :
    ¬ Game.SuccWithin
      (fun a κ' => reproduceFailureGame
        (lweFuzzyExtractor (m κ') (k κ') (l κ') (q κ') fun _ _ => pure none)
        (select a κ').1 (select a κ').2)
      Within bound := by
  intro hSucc
  have hle : (Game.succProbability (reproduceFailureGame
      (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) fun _ _ => pure none)
      (select adv κ).1 (select adv κ).2) : ℝ) ≤ bound κ r :=
    NNReal.coe_le_coe.mpr (hSucc κ r adv hw)
  have hge := succProbability_reproduceFailureGame_lwe_noneDecoder
    (m κ) (k κ) (l κ) (q κ) (select adv κ).1 (select adv κ).2
  linarith

end Separations

end FuzzyExtractor

end Cslib.Crypto
