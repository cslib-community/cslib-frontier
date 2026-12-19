/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Linarith

/-!
# Canonical Polynomial Commitment Schemes (`PolyCommit`)

This module provides the canonical Polynomial Commitment Scheme (`PolyCommit`) hub with `commit`,
`openEval`, `verify`, `Complete`, `Binding`, `EvaluationBinding`, `Extractable`, and `Hiding`
(with concrete errors and advantages expressed in `ℝ≥0` via `Cslib.Crypto.Game.advantage` and
`Cslib.Crypto.Game.succProbability`; compare [KateZaveruchaGoldberg2010]).

## Main definitions

* `Cslib.Crypto.Protocols.ZK.PolyOpening`: claimed evaluation paired with an opening proof.
* `Cslib.Crypto.Protocols.ZK.PolyCommit`: canonical polynomial commitment scheme with explicit
  randomness distribution `randDist`.
* `PolyCommit.Complete`, `PolyCommit.Binding`, `PolyCommit.EvaluationBinding`,
  `PolyCommit.BindingError`, `PolyCommit.EvalBindingError`, `PolyCommit.Extractable`,
  `PolyCommit.Hiding`, `PolyCommit.PerfectHiding`: canonical security definitions in `ℝ≥0`.
* `Cslib.Crypto.Protocols.PolyCommitScheme.toZKPolyCommit` and
  `Cslib.Crypto.Protocols.ZK.directPolyCommit`: clean connection hooks to
  `Cslib.Crypto.Protocols.PolyCommitScheme` and `PolyCommitScheme.direct`.

## Main results

* `PolyCommit.EvaluationBinding.eq_eval_of_verify`,
  `PolyCommit.EvaluationBinding.binding_of_eval_inj`: structural uniqueness and binding theorems.
* `PolyCommit.evaluationBinding_of_extractable`: high-probability extraction (`2 * κ < 1`) forces
  exact `EvaluationBinding`.
* `Cslib.Crypto.Protocols.PolyCommitScheme.commitmentBindingGame_toZKPolyCommit`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.evalBindingGame_toZKPolyCommit`: game-level bridges to
  `PolynomialCommitment.Basic`.
* `Cslib.Crypto.Protocols.ZK.constPolyCommit_binding_advantage_one`,
  `Cslib.Crypto.Protocols.ZK.constPolyCommit_evalBinding_advantage_one`: negative attack witnesses
  showing a constant-commitment scheme breaks binding and evaluation binding with exact advantage
  `1`.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped NNReal ENNReal

/-! ### Core structures -/

/-- A polynomial evaluation opening pairing a claimed value `value` with an opening proof. -/
@[ext] structure PolyOpening (Val Proof : Type) where
  /-- Claimed evaluation `p(z)`. -/
  value : Val
  /-- Proof attesting to `value`. -/
  proof : Proof

/-- Canonical Polynomial Commitment Scheme (`PolyCommit`) over polynomials `Poly`, randomness
`Rand`, query points `Point`, evaluation values `Val`, commitments `Comm`, and opening proofs
`Proof`. -/
structure PolyCommit (Poly Rand Point Val Comm Proof : Type) where
  /-- Semantic polynomial evaluation `eval p z`. -/
  eval : Poly → Point → Val
  /-- Admissibility predicate (such as a degree bound) on committed polynomials. -/
  ValidPoly : Poly → Prop
  /-- Distribution of commitment randomness sampled by the randomized `commitLaw`. -/
  randDist : PMF Rand
  /-- Commit to a polynomial using explicit randomness. -/
  commit : Poly → Rand → Comm
  /-- Open a committed polynomial at a point, returning the claimed value and opening proof. -/
  openEval : Poly → Rand → Point → PolyOpening Val Proof
  /-- Deterministic verification of a claimed evaluation `(y, π)` at point `z` against `c`. -/
  verify : Comm → Point → Val → Proof → Bool

namespace PolyCommit

variable {Poly Rand Point Val Comm Proof : Type}
  (S : PolyCommit Poly Rand Point Val Comm Proof)

/-- Randomized commitment distribution obtained by drawing randomness from `S.randDist`. -/
noncomputable def commitLaw (p : Poly) : PMF Comm :=
  S.randDist.map (S.commit p)

/-- Evaluation completeness: every valid polynomial `p`, randomness `r`, and query point `z`
produce an opening whose value equals `eval p z` and is accepted by `verify`. -/
def Complete : Prop :=
  ∀ p r z, S.ValidPoly p →
    (S.openEval p r z).value = S.eval p z ∧
    S.verify (S.commit p r) z (S.openEval p r z).value (S.openEval p r z).proof = true

/-- Perfect commitment binding: no two distinct valid polynomials produce the same commitment. -/
def Binding : Prop :=
  ∀ p₁ r₁ p₂ r₂, S.ValidPoly p₁ → S.ValidPoly p₂ →
    S.commit p₁ r₁ = S.commit p₂ r₂ → p₁ = p₂

/-- Perfect evaluation binding: at any query point `z`, no commitment `c` admits accepted openings
for two distinct values `y₁ ≠ y₂`. -/
def EvaluationBinding : Prop :=
  ∀ c z y₁ π₁ y₂ π₂, S.verify c z y₁ π₁ = true → S.verify c z y₂ π₂ = true → y₁ = y₂

/-- Single-instance commitment-binding game against an adversary outputting a collision. -/
noncomputable def bindingGame [DecidableEq Poly] [DecidableEq Comm] [DecidablePred S.ValidPoly]
    (A : PMF (PolyCommitScheme.CommitmentCollision Poly Rand)) : Game :=
  A.map fun col =>
    decide (S.ValidPoly col.poly₁ ∧ S.ValidPoly col.poly₂ ∧ col.poly₁ ≠ col.poly₂ ∧
      S.commit col.poly₁ col.rand₁ = S.commit col.poly₂ col.rand₂)

/-- Single-instance evaluation-binding game against an adversary outputting a candidate
equivocation. -/
noncomputable def evalBindingGame [DecidableEq Val]
    (A : PMF (PolyCommitScheme.EvalEquivocation Point Val Comm Proof)) : Game :=
  A.map fun eqv =>
    decide (eqv.value₁ ≠ eqv.value₂ ∧
      S.verify eqv.commitment eqv.point eqv.value₁ eqv.proof₁ = true ∧
      S.verify eqv.commitment eqv.point eqv.value₂ eqv.proof₂ = true)

/-- Quantitative commitment-binding bound in `ℝ≥0`: every adversary succeeds in `bindingGame` with
`Game.succProbability` at most `ε`. Model boundary: for an unkeyed single scheme without an
adversary class, computational binding uses the keyed bridge `commitmentBindingGame_toZKPolyCommit`.
-/
def BindingError [DecidableEq Poly] [DecidableEq Comm] [DecidablePred S.ValidPoly]
    (ε : ℝ≥0) : Prop :=
  ∀ A, Game.succProbability (S.bindingGame A) ≤ ε

/-- Quantitative evaluation-binding bound in `ℝ≥0`: every adversary succeeds in `evalBindingGame`
with `Game.succProbability` at most `ε`. Model boundary: for an unkeyed single scheme without an
adversary class, computational evaluation binding uses the keyed bridge
`evalBindingGame_toZKPolyCommit`. -/
def EvalBindingError [DecidableEq Val] (ε : ℝ≥0) : Prop :=
  ∀ A, Game.succProbability (S.evalBindingGame A) ≤ ε

/-- Hiding distinguisher experiment: commit to `p` using `S.randDist` and feed the commitment to
distinguisher `D`. -/
noncomputable def hidingGame (D : Comm → Game) (p : Poly) : Game :=
  (S.commitLaw p).bind D

/-- Commitment hiding with distinguishing advantage at most `ε : ℝ≥0`: for any two valid
polynomials `p₀, p₁`, every distinguisher `D` has `Game.advantage` at most `ε`. -/
def Hiding (ε : ℝ≥0) : Prop :=
  ∀ p₀ p₁, S.ValidPoly p₀ → S.ValidPoly p₁ → ∀ (D : Comm → Game),
    Game.advantage (S.hidingGame D p₀) (S.hidingGame D p₁) ≤ ε

/-- Perfect commitment hiding: every two valid polynomials induce the same commitment law. -/
def PerfectHiding : Prop :=
  ∀ p₀ p₁, S.ValidPoly p₀ → S.ValidPoly p₁ → S.commitLaw p₀ = S.commitLaw p₁

open Classical in
/-- Extraction consistency game for an extractor `E : Comm → PMF (Option Poly)` on commitment `c`
and opening `(z, y, π)`: returns `true` iff `E c` returns a valid polynomial `p` satisfying
`S.eval p z = y` and `S.verify c z y π = true`. -/
noncomputable def extractEvalGame (E : Comm → PMF (Option Poly))
    (c : Comm) (z : Point) (y : Val) (π : Proof) : Game :=
  (E c).map fun op =>
    match op with
    | none => false
    | some p => decide (S.ValidPoly p ∧ S.eval p z = y) && S.verify c z y π

/-- Extractability with failure error at most `κ : ℝ≥0`: for every accepted opening `(c, z, y, π)`,
the straight-line commitment-only extractor `E : Comm → PMF (Option Poly)` outputs a valid
polynomial consistent with `(z, y)` with failure probability (`Game.advantage` from `PMF.pure true`)
at most `κ`. -/
def Extractable (E : Comm → PMF (Option Poly)) (κ : ℝ≥0) : Prop :=
  ∀ c z y π, S.verify c z y π = true →
    Game.advantage (S.extractEvalGame E c z y π) (PMF.pure true) ≤ κ

/-! ### Structural theorems -/

variable {S}

/-- Perfect hiding implies `Hiding` with error `0`. -/
theorem PerfectHiding.hiding (h : S.PerfectHiding) : S.Hiding 0 := by
  intro p₀ p₁ hp₀ hp₁ D
  simp only [hidingGame, h p₀ p₁ hp₀ hp₁, Game.advantage_self, le_refl]

/-- Perfect commitment binding implies zero binding error against every adversary. -/
theorem Binding.bindingError_zero [DecidableEq Poly] [DecidableEq Comm]
    [DecidablePred S.ValidPoly] (hbind : S.Binding) : S.BindingError 0 := by
  intro A
  have hzero : (S.bindingGame A) true = 0 := by
    rw [bindingGame, PMF.map_apply, tsum_eq_zero_iff]
    intro col
    have hf : decide (S.ValidPoly col.poly₁ ∧ S.ValidPoly col.poly₂ ∧ col.poly₁ ≠ col.poly₂ ∧
        S.commit col.poly₁ col.rand₁ = S.commit col.poly₂ col.rand₂) = false :=
      decide_eq_false fun ⟨hp₁, hp₂, hne, hcomm⟩ =>
        hne (hbind col.poly₁ col.rand₁ col.poly₂ col.rand₂ hp₁ hp₂ hcomm)
    simp only [hf, Bool.true_eq_false, ↓reduceIte]
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

/-- Perfect evaluation binding implies zero evaluation-binding error against every adversary. -/
theorem EvaluationBinding.evalBindingError_zero [DecidableEq Val]
    (hbind : S.EvaluationBinding) : S.EvalBindingError 0 := by
  intro A
  have hzero : (S.evalBindingGame A) true = 0 := by
    rw [evalBindingGame, PMF.map_apply, tsum_eq_zero_iff]
    intro eqv
    have hf : decide (eqv.value₁ ≠ eqv.value₂ ∧
        S.verify eqv.commitment eqv.point eqv.value₁ eqv.proof₁ = true ∧
        S.verify eqv.commitment eqv.point eqv.value₂ eqv.proof₂ = true) = false :=
      decide_eq_false fun ⟨hne, hv₁, hv₂⟩ =>
        hne (hbind eqv.commitment eqv.point eqv.value₁ eqv.proof₁ eqv.value₂ eqv.proof₂ hv₁ hv₂)
    simp only [hf, Bool.true_eq_false, ↓reduceIte]
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

/-- Under `Complete` and `EvaluationBinding`, any accepted opening `(y, π)` for an honest
commitment `S.commit p r` to a valid polynomial `p` must have `y = S.eval p z`. -/
theorem EvaluationBinding.eq_eval_of_verify (hbind : S.EvaluationBinding) (hcomp : S.Complete)
    {p : Poly} (hp : S.ValidPoly p) (r : Rand) (z : Point) {y : Val} {π : Proof}
    (hver : S.verify (S.commit p r) z y π = true) :
    y = S.eval p z := by
  have ⟨hval, hacc⟩ := hcomp p r z hp
  rw [hval] at hacc
  exact hbind (S.commit p r) z y π (S.eval p z) (S.openEval p r z).proof hver hacc

/-- Under `Complete` and `EvaluationBinding`, if valid polynomials are uniquely determined by their
evaluations, then commitment `Binding` holds. -/
theorem EvaluationBinding.binding_of_eval_inj (hbind : S.EvaluationBinding) (hcomp : S.Complete)
    (hinj : ∀ p₁ p₂, S.ValidPoly p₁ → S.ValidPoly p₂ →
      (∀ z, S.eval p₁ z = S.eval p₂ z) → p₁ = p₂) :
    S.Binding := by
  intro p₁ r₁ p₂ r₂ hp₁ hp₂ hcomm
  refine hinj p₁ p₂ hp₁ hp₂ fun z => ?_
  have ⟨hval₁, hacc₁⟩ := hcomp p₁ r₁ z hp₁
  rw [hval₁, hcomm] at hacc₁
  exact hbind.eq_eval_of_verify hcomp hp₂ r₂ z hacc₁

/-- **Extractability implies evaluation binding**: whenever an extractor `E` succeeds on every
accepted opening with failure probability at most `κ` satisfying `2 * κ < 1` (i.e. success
probability strictly exceeding `1 / 2`), `S.EvaluationBinding` holds unconditionally. -/
theorem evaluationBinding_of_extractable (E : Comm → PMF (Option Poly)) {κ : ℝ≥0}
    (hκ : 2 * κ < 1)
    (hext : ∀ c z y π, S.verify c z y π = true →
      Game.advantage (S.extractEvalGame E c z y π) (PMF.pure true) ≤ κ) :
    S.EvaluationBinding := by
  classical
  intro c z y₁ π₁ y₂ π₂ hv₁ hv₂
  by_contra hne
  let g₁ := S.extractEvalGame E c z y₁ π₁
  let g₂ := S.extractEvalGame E c z y₂ π₂
  have h1 : g₁.failProbability ≤ κ := by
    simpa only [Game.advantage_pure_true] using hext c z y₁ π₁ hv₁
  have h2 : g₂.failProbability ≤ κ := by
    simpa only [Game.advantage_pure_true] using hext c z y₂ π₂ hv₂
  have hsum_le : g₁ true + g₂ true ≤ 1 := by
    rw [← (E c).tsum_coe]
    simp only [g₁, g₂, extractEvalGame, PMF.map_apply, hv₁, hv₂, Bool.and_true]
    rw [← tsum_add]
    refine tsum_le_tsum fun op => ?_
    cases op with
    | none =>
      simp only [Bool.true_eq_false, ↓reduceIte, add_zero, zero_le]
    | some p =>
      by_cases hp₁ : S.ValidPoly p ∧ S.eval p z = y₁
      · have hp₂ : ¬ (S.ValidPoly p ∧ S.eval p z = y₂) := fun h => hne (hp₁.2.symm.trans h.2)
        simp only [decide_eq_true hp₁, decide_eq_false hp₂, Bool.true_eq_false, ↓reduceIte,
          add_zero, le_refl]
      · by_cases hp₂ : S.ValidPoly p ∧ S.eval p z = y₂
        · simp only [decide_eq_false hp₁, decide_eq_true hp₂, Bool.true_eq_false, ↓reduceIte,
            zero_add, le_refl]
        · simp only [decide_eq_false hp₁, decide_eq_false hp₂, Bool.true_eq_false, ↓reduceIte,
            add_zero, zero_le]
  have hsum_nn : g₁.succProbability + g₂.succProbability ≤ 1 := by
    have hcoe : ((g₁.succProbability + g₂.succProbability : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
      rw [ENNReal.coe_add, Game.succProbability, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      exact hsum_le
    exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_one] using hcoe)
  have hs₁ := congrArg (fun x : ℝ≥0 => (x : ℝ)) (Game.succProbability_add_failProbability g₁)
  have hs₂ := congrArg (fun x : ℝ≥0 => (x : ℝ)) (Game.succProbability_add_failProbability g₂)
  have h1R : (g₁.failProbability : ℝ) ≤ κ := NNReal.coe_le_coe.mpr h1
  have h2R : (g₂.failProbability : ℝ) ≤ κ := NNReal.coe_le_coe.mpr h2
  have hsumR : (g₁.succProbability : ℝ) + g₂.succProbability ≤ 1 := by
    simpa only [NNReal.coe_add, NNReal.coe_one] using NNReal.coe_le_coe.mpr hsum_nn
  have hκR : 2 * (κ : ℝ) < 1 := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one] using NNReal.coe_lt_coe.mpr hκ
  simp only [NNReal.coe_add, NNReal.coe_one] at hs₁ hs₂
  linarith

end PolyCommit

end Cslib.Crypto.Protocols.ZK

/-! ### Connection hooks to `PolynomialCommitment.Basic` -/

namespace Cslib.Crypto.Protocols.PolyCommitScheme

open Cslib.Crypto Cslib.Crypto.Protocols.ZK Cslib.Probability
open scoped NNReal

variable {Poly Rand Point F Commit Proof : Type}

/-- Lift a `PolyCommitScheme` with randomness sampler `randDist` into a canonical
`ZK.PolyCommit`. -/
def toZKPolyCommit (S : PolyCommitScheme Poly Rand Point F Commit Proof)
    (randDist : PMF Rand) : ZK.PolyCommit Poly Rand Point F Commit Proof where
  eval := S.eval
  ValidPoly := S.ValidPoly
  randDist := randDist
  commit := S.commit
  openEval p r z := ⟨(S.openEval p r z).value, (S.openEval p r z).proof⟩
  verify := S.verifyEval

/-- Verification of `S.toZKPolyCommit randDist` equals `S.verifyEval`. -/
@[simp, scoped grind =]
theorem toZKPolyCommit_verify (S : PolyCommitScheme Poly Rand Point F Commit Proof)
    (randDist : PMF Rand) (c : Commit) (z : Point) (y : F) (π : Proof) :
    (S.toZKPolyCommit randDist).verify c z y π = S.verifyEval c z y π :=
  rfl

/-- `EvalComplete` lifts to `ZK.PolyCommit.Complete`. -/
theorem EvalComplete.toZKPolyCommit {S : PolyCommitScheme Poly Rand Point F Commit Proof}
    (randDist : PMF Rand) (hcomp : S.EvalComplete) :
    (S.toZKPolyCommit randDist).Complete :=
  fun p r z hp => hcomp p r z hp

/-- `CommitmentBinding` lifts to `ZK.PolyCommit.Binding`. -/
theorem CommitmentBinding.toZKPolyCommit {S : PolyCommitScheme Poly Rand Point F Commit Proof}
    (randDist : PMF Rand) (hbind : S.CommitmentBinding) :
    (S.toZKPolyCommit randDist).Binding :=
  fun p₁ r₁ p₂ r₂ hp₁ hp₂ hcomm => hbind p₁ r₁ p₂ r₂ hp₁ hp₂ hcomm

/-- `EvaluationBinding` lifts to `ZK.PolyCommit.EvaluationBinding`. -/
theorem EvaluationBinding.toZKPolyCommit {S : PolyCommitScheme Poly Rand Point F Commit Proof}
    (randDist : PMF Rand) (hbind : S.EvaluationBinding) :
    (S.toZKPolyCommit randDist).EvaluationBinding := by
  intro c z y₁ π₁ y₂ π₂ hv₁ hv₂
  rw [toZKPolyCommit_verify] at hv₁ hv₂
  exact hbind c z y₁ π₁ y₂ π₂ hv₁ hv₂

instance {S : PolyCommitScheme Poly Rand Point F Commit Proof} (randDist : PMF Rand)
    [DecidablePred S.ValidPoly] :
    DecidablePred (S.toZKPolyCommit randDist).ValidPoly :=
  inferInstanceAs (DecidablePred S.ValidPoly)

/-- Keyed `commitmentBindingGame` equals averaging `ZK.PolyCommit.bindingGame` over `setup`. -/
theorem commitmentBindingGame_toZKPolyCommit {Key PubKey : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Rand Point F Commit Proof)
    (randDist : PubKey → PMF Rand)
    [DecidableEq Poly] [DecidableEq Commit] [∀ pk, DecidablePred (scheme pk).ValidPoly]
    (adversary : PubKey → ProbComp (CommitmentCollision Poly Rand)) :
    commitmentBindingGame setup pub scheme adversary =
      setup.bind fun k =>
        ((scheme (pub k)).toZKPolyCommit (randDist (pub k))).bindingGame
          (ProbComp.eval (adversary (pub k))) := by
  simp only [commitmentBindingGame, ZK.PolyCommit.bindingGame, toZKPolyCommit,
    isCommitmentCollision, IsCommitmentCollision, PMF.map, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, Function.comp_def]
  refine congrArg (PMF.bind setup) (funext fun k => congrArg (PMF.bind _) (funext fun col => ?_))
  exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)

/-- Keyed `evalBindingGame` equals averaging `ZK.PolyCommit.evalBindingGame` over `setup`. -/
theorem evalBindingGame_toZKPolyCommit {Key PubKey : Type}
    (setup : PMF Key) (pub : Key → PubKey)
    (scheme : PubKey → PolyCommitScheme Poly Rand Point F Commit Proof)
    (randDist : PubKey → PMF Rand) [DecidableEq F]
    (adversary : PubKey → ProbComp (EvalEquivocation Point F Commit Proof)) :
    evalBindingGame setup pub scheme adversary =
      setup.bind fun k =>
        ((scheme (pub k)).toZKPolyCommit (randDist (pub k))).evalBindingGame
          (ProbComp.eval (adversary (pub k))) := by
  simp only [evalBindingGame, ZK.PolyCommit.evalBindingGame, toZKPolyCommit,
    isEvalEquivocation, IsEvalEquivocation, PMF.map, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, Function.comp_def]
  refine congrArg (PMF.bind setup) (funext fun k => congrArg (PMF.bind _) (funext fun eqv => ?_))
  exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)

end Cslib.Crypto.Protocols.PolyCommitScheme

/-! ### Direct instantiation, non-vacuity, and negative attack witnesses -/

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped NNReal

/-- Canonical transparent degree-`d` polynomial commitment lifted from
`PolyCommitScheme.direct`. -/
noncomputable def directPolyCommit (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    PolyCommit (Polynomial F) Unit F F (Polynomial F) Unit :=
  (PolyCommitScheme.direct F d).toZKPolyCommit (PMF.pure ())

instance (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    DecidablePred (directPolyCommit F d).ValidPoly :=
  fun p => inferInstanceAs (Decidable (p.natDegree ≤ d))

/-- `directPolyCommit` satisfies `Complete`, `Binding`, `EvaluationBinding`, and exact
`Extractable` with error `0`. -/
theorem directPolyCommit_secure (F : Type) [CommSemiring F] [DecidableEq F] (d : ℕ) :
    (directPolyCommit F d).Complete ∧
      (directPolyCommit F d).Binding ∧
      (directPolyCommit F d).EvaluationBinding ∧
      (directPolyCommit F d).Extractable (fun c => PMF.pure (some c)) 0 := by
  refine ⟨(PolyCommitScheme.direct_evalComplete F d).toZKPolyCommit _,
    (PolyCommitScheme.direct_commitmentBinding F d).toZKPolyCommit _,
    (PolyCommitScheme.direct_evaluationBinding F d).toZKPolyCommit _, ?_⟩
  intro c z y π hv
  classical
  have hv' : c.natDegree ≤ d ∧ c.eval z = y := by
    simpa only [directPolyCommit, PolyCommitScheme.toZKPolyCommit_verify, PolyCommitScheme.direct,
      decide_eq_true_eq] using hv
  have hgame : (directPolyCommit F d).extractEvalGame (fun c => PMF.pure (some c)) c z y π =
      PMF.pure true := by
    simp only [PolyCommit.extractEvalGame, PMF.pure_map, hv, Bool.and_true]
    refine congrArg PMF.pure ?_
    simp only [decide_eq_true_eq]
    exact hv'
  rw [hgame, Game.advantage_self]

/-- Broken constant-commitment polynomial scheme over `Polynomial (ZMod 2)` (degree `≤ 1`): maps
every polynomial to `()` and accepts every evaluation opening unconditionally. -/
noncomputable def constPolyCommit :
    PolyCommit (Polynomial (ZMod 2)) Unit (ZMod 2) (ZMod 2) Unit Unit where
  eval p z := p.eval z
  ValidPoly p := p.natDegree ≤ 1
  randDist := PMF.pure ()
  commit _ _ := ()
  openEval p _ z := ⟨p.eval z, ()⟩
  verify _ _ _ _ := true

instance : DecidablePred constPolyCommit.ValidPoly :=
  fun p => inferInstanceAs (Decidable (p.natDegree ≤ 1))

/-- Explicit collision adversary outputting distinct degree-`≤ 1` polynomials `0` and `1`. -/
noncomputable def constPolyCollisionAdv :
    PMF (PolyCommitScheme.CommitmentCollision (Polynomial (ZMod 2)) Unit) :=
  PMF.pure ⟨0, (), 1, ()⟩

/-- Explicit equivocation adversary opening `()` at `0` to both `0` and `1`. -/
noncomputable def constPolyEquivocationAdv :
    PMF (PolyCommitScheme.EvalEquivocation (ZMod 2) (ZMod 2) Unit Unit) :=
  PMF.pure ⟨(), 0, 0, (), 1, ()⟩

/-- **Negative attack witness (binding)**: `constPolyCommit` breaks commitment binding with exact
advantage `1`. -/
theorem constPolyCommit_binding_advantage_one :
    Game.advantage (constPolyCommit.bindingGame constPolyCollisionAdv) (PMF.pure false) = 1 := by
  have hcol : constPolyCommit.ValidPoly 0 ∧ constPolyCommit.ValidPoly 1 ∧
      (0 : Polynomial (ZMod 2)) ≠ 1 ∧
      constPolyCommit.commit 0 () = constPolyCommit.commit 1 () :=
    ⟨by simp only [constPolyCommit, Polynomial.natDegree_zero, Nat.zero_le],
      by simp only [constPolyCommit, Polynomial.natDegree_one, Nat.zero_le], zero_ne_one, rfl⟩
  have hgame : constPolyCommit.bindingGame constPolyCollisionAdv = PMF.pure true := by
    rw [PolyCommit.bindingGame, constPolyCollisionAdv, PMF.pure_map, decide_eq_true hcol]
  rw [hgame, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Negative attack witness (evaluation binding)**: `constPolyCommit` breaks evaluation binding
with exact advantage `1`. -/
theorem constPolyCommit_evalBinding_advantage_one :
    Game.advantage (constPolyCommit.evalBindingGame constPolyEquivocationAdv)
      (PMF.pure false) = 1 := by
  have heqv : (0 : ZMod 2) ≠ 1 ∧
      constPolyCommit.verify () 0 0 () = true ∧
      constPolyCommit.verify () 0 1 () = true :=
    ⟨zero_ne_one, rfl, rfl⟩
  have hgame : constPolyCommit.evalBindingGame constPolyEquivocationAdv = PMF.pure true := by
    simp only [PolyCommit.evalBindingGame, constPolyEquivocationAdv, PMF.pure_map,
      decide_eq_true heqv]
  rw [hgame, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

-- Non-vacuity witness: `directPolyCommit (ZMod 2) 1` satisfies completeness, zero-error
-- commitment and evaluation binding, and extractability (which independently implies evaluation
-- binding), while `constPolyCommit` satisfies `Hiding 0` yet fails both binding games for `ε < 1`.
private example {ε : ℝ≥0} (hε : ε < 1) :
    (directPolyCommit (ZMod 2) 1).Complete ∧
      (directPolyCommit (ZMod 2) 1).BindingError 0 ∧
      (directPolyCommit (ZMod 2) 1).EvalBindingError 0 ∧
      (directPolyCommit (ZMod 2) 1).EvaluationBinding ∧
      constPolyCommit.Hiding 0 ∧
      ¬ constPolyCommit.BindingError ε ∧
      ¬ constPolyCommit.EvalBindingError ε := by
  have ⟨hc, hb, _, hext⟩ := directPolyCommit_secure (ZMod 2) 1
  have heb : (directPolyCommit (ZMod 2) 1).EvaluationBinding :=
    PolyCommit.evaluationBinding_of_extractable (fun c => PMF.pure (some c))
      (by simp only [mul_zero, zero_lt_one]) hext
  have hhide : constPolyCommit.PerfectHiding := fun _ _ _ _ => rfl
  refine ⟨hc, hb.bindingError_zero, heb.evalBindingError_zero, heb, hhide.hiding,
    fun hbind => ?_, fun he => ?_⟩
  · have h1 := constPolyCommit_binding_advantage_one
    rw [Game.advantage_pure_false] at h1
    exact not_le_of_gt hε (h1 ▸ hbind constPolyCollisionAdv)
  · have h1 := constPolyCommit_evalBinding_advantage_one
    rw [Game.advantage_pure_false] at h1
    exact not_le_of_gt hε (h1 ▸ he constPolyEquivocationAdv)

end Cslib.Crypto.Protocols.ZK
