/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ObliviousPolyEval
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform

/-!
# Game-level exact, statistical, and lower-bound security for Oblivious Polynomial Evaluation

This module wraps the polynomial-masking oblivious polynomial evaluation (OPE) core of
Naor and Pinkas (STOC 1999; *SIAM Journal on Computing*, 2006) from
`CslibFrontier.Crypto.Protocols.ObliviousPolyEval` into resource-indexed concrete security games
(`Cslib.Crypto.Game.IndistinguishableWithin`), statistical closeness bounds (`CloseTo`), and
explicit non-vacuity lower-bound refutations.

## Main definitions

* `Cslib.Crypto.Protocols.ObliviousPolyEval.maskedCurveDistWith`,
  `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDistWith`: masked-curve and evaluation-vector
  distributions under an arbitrary mask distribution `maskLaw : PMF (Fin dR → F)`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.senderCurveGame`,
  `Cslib.Crypto.Protocols.ObliviousPolyEval.senderEvalGame`,
  `Cslib.Crypto.Protocols.ObliviousPolyEval.receiverPrivacyGame`: concrete Boolean distinguishing
  games against resource-bounded sender-view and receiver-view adversaries.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.coeffDistinguisher`,
  `Cslib.Crypto.Protocols.ObliviousPolyEval.lagrangeCoeffDistinguisher`,
  `Cslib.Crypto.Protocols.ObliviousPolyEval.receiverReconstructDistinguisher`: explicit
  distinguishers witnessing degree-bound and query-threshold breaks.

## Main results

* `indistinguishableWithin_senderCurveGame`, `indistinguishableWithin_senderEvalGame`: exact
  `(Within, 0)`-indistinguishability over arbitrary resource predicates whenever
  `(P.comp S).degree < dR + 1` (e.g., `P.natDegree ≤ dP`, `S.natDegree ≤ k`, `dP * k ≤ dR`).
* `indistinguishableWithin_senderCurveGame_of_closeTo`,
  `indistinguishableWithin_senderEvalGame_of_closeTo`: concrete `(Within, δ)`-indistinguishability
  for any mask law `δ`-close (`CloseTo`) to uniform.
* `indistinguishableWithin_receiverPrivacyGame_of_le`,
  `indistinguishableWithin_receiverPrivacyGame_of_closeTo`: Shamir [Shamir, *How to share a
  secret*][Shamir1979] concrete receiver privacy (`0` exact, `δ` statistical) whenever the
  corrupted query set `I` satisfies `I.card ≤ params.threshold`.
* `advantage_lagrangeCoeffDistinguisher_eq_one`,
  `not_indistinguishableWithin_senderEvalGame_of_coeff_ne`: genuine `advantage = 1` lower-bound
  refutation when the mask degree `dR` is too small (`dR < m` with distinct `m`-th coefficients).
* `advantage_receiverReconstructDistinguisher_eq_one`,
  `not_indistinguishableWithin_receiverPrivacyGame_of_authorized`: genuine `advantage = 1`
  refutation of receiver privacy when `params.threshold + 1 ≤ I.card`.

## References

* [A. Shamir, *How to share a secret*][Shamir1979], Comm. ACM 22(11), 1979.
-/

public section

namespace Cslib.Crypto.Protocols.ObliviousPolyEval

open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

section Distributions

variable {F ι : Type} [Field F]

/-- Masked composition distribution `R + P.comp S` induced by an arbitrary mask coefficient
distribution `maskLaw : PMF (Fin dR → F)` with `R = X * tailPolynomial dR r`. -/
@[expose] noncomputable def maskedCurveDistWith (dR : ℕ) (maskLaw : PMF (Fin dR → F))
    (P S : Polynomial F) : PMF (Polynomial F) :=
  maskLaw.map fun r => maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S

/-- Point-evaluation view distribution `(evalPoint P R (pts i) (S.eval (pts i)))` induced by an
arbitrary mask coefficient distribution `maskLaw : PMF (Fin dR → F)`. -/
@[expose] noncomputable def evalViewDistWith (dR : ℕ) (maskLaw : PMF (Fin dR → F))
    (pts : ι → F) (P S : Polynomial F) : PMF (ι → F) :=
  maskLaw.map fun r i =>
    evalPoint P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) (pts i) (S.eval (pts i))

@[simp]
theorem maskedCurveDistWith_uniform [Fintype F] (dR : ℕ) (P S : Polynomial F) :
    maskedCurveDistWith dR (PMF.uniformOfFintype (Fin dR → F)) P S = maskedCurveDist dR P S :=
  rfl

@[simp]
theorem evalViewDistWith_uniform [Fintype F] (dR : ℕ) (pts : ι → F) (P S : Polynomial F) :
    evalViewDistWith dR (PMF.uniformOfFintype (Fin dR → F)) pts P S = evalViewDist dR pts P S := by
  rw [evalViewDistWith, evalViewDist, maskedCurveDist, PMF.map_comp]
  congr 1; funext r i
  exact (eval_maskedCurve _ _ _ _).symm

/-- Receiver-query evaluation view distribution induced by curve-randomness law `curveLaw` at
party subset `I : Finset Party`. -/
@[expose] noncomputable def receiverShareDist {Party : Type} [Fintype Party]
    (params : Shamir.Params F Party) (curveLaw : PMF (Shamir.Randomness params))
    (I : Finset Party) (α : F) : PMF (I → F) :=
  curveLaw.map fun r (i : I) => Shamir.share params r α i

end Distributions

section Games

variable {F ι Party : Type} [Field F]

/-- Real sender masked-curve distinguishing game parameterized by security parameter `n`. -/
@[expose] noncomputable def senderCurveGame (dR : ℕ) (maskLaw : PMF (Fin dR → F))
    (P S : Polynomial F) (adv : ℕ → Polynomial F → ProbComp Bool) (n : ℕ) : Game :=
  (maskedCurveDistWith dR maskLaw P S).bind fun c => ProbComp.eval (adv n c)

/-- Ideal simulator masked-curve distinguishing game given only output `y = P.eval (S.eval 0)`. -/
@[expose] noncomputable def senderCurveSimGame [Fintype F] (dR : ℕ) (y : F)
    (adv : ℕ → Polynomial F → ProbComp Bool) (n : ℕ) : Game :=
  (simCurveDist dR y).bind fun c => ProbComp.eval (adv n c)

/-- Real sender evaluation-vector distinguishing game at query coordinates `pts : ι → F`. -/
@[expose] noncomputable def senderEvalGame (dR : ℕ) (maskLaw : PMF (Fin dR → F))
    (pts : ι → F) (P S : Polynomial F) (adv : ℕ → (ι → F) → ProbComp Bool) (n : ℕ) : Game :=
  (evalViewDistWith dR maskLaw pts P S).bind fun v => ProbComp.eval (adv n v)

/-- Ideal simulator evaluation-vector distinguishing game given only output `y`. -/
@[expose] noncomputable def senderEvalSimGame [Fintype F] (dR : ℕ) (pts : ι → F) (y : F)
    (adv : ℕ → (ι → F) → ProbComp Bool) (n : ℕ) : Game :=
  (simViewDist dR pts y).bind fun v => ProbComp.eval (adv n v)

/-- Receiver Shamir-curve view distinguishing game on corrupted query set `I : Finset Party`. -/
@[expose] noncomputable def receiverPrivacyGame [Fintype Party]
    (params : Shamir.Params F Party) (curveLaw : PMF (Shamir.Randomness params))
    (I : Finset Party) (α : F) (adv : ℕ → (I → F) → ProbComp Bool) (n : ℕ) : Game :=
  (receiverShareDist params curveLaw I α).bind fun v => ProbComp.eval (adv n v)

/-- Ideal uniform receiver-view simulator game on `I → F`. -/
@[expose] noncomputable def receiverSimGame [Fintype F] (I : Finset Party)
    (adv : ℕ → (I → F) → ProbComp Bool) (n : ℕ) : Game :=
  open scoped Classical in
  (PMF.uniformOfFintype (I → F)).bind fun v => ProbComp.eval (adv n v)

end Games

section PositiveSecurity

variable {F ι Party Resource : Type} [Field F] [Fintype F]

/-- **Exact curve simulation (`ε = 0`):** with uniform degree-`dR` mask and
`(P.comp S).degree < dR + 1`, the masked curve is concretely `0`-indistinguishable from
`simCurveDist dR (P.eval (S.eval 0))` under every resource predicate `Within`. -/
theorem indistinguishableWithin_senderCurveGame {dR : ℕ} {P S : Polynomial F}
    (hdeg : (P.comp S).degree < (dR + 1 : ℕ))
    (Within : ℕ → Resource → (ℕ → Polynomial F → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (senderCurveGame dR (PMF.uniformOfFintype (Fin dR → F)) P S)
      (senderCurveSimGame dR (P.eval (S.eval 0))) Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [senderCurveGame, senderCurveSimGame, maskedCurveDistWith_uniform,
    maskedCurveDist_eq_simCurveDist hdeg, Game.advantage_self]
  exact le_rfl

/-- **Statistical curve simulation (`ε = δ`):** any mask law `δ`-close to uniform yields
concrete `(Within, δ)`-indistinguishability for `senderCurveGame`. -/
theorem indistinguishableWithin_senderCurveGame_of_closeTo {dR : ℕ} {maskLaw : PMF (Fin dR → F)}
    {δ : ℝ≥0} (hclose : CloseTo maskLaw (PMF.uniformOfFintype (Fin dR → F)) δ)
    {P S : Polynomial F} (hdeg : (P.comp S).degree < (dR + 1 : ℕ))
    (Within : ℕ → Resource → (ℕ → Polynomial F → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (senderCurveGame dR maskLaw P S)
      (senderCurveSimGame dR (P.eval (S.eval 0))) Within (fun _ _ => δ) := by
  intro n _ adv _
  have hdist :
      CloseTo (maskedCurveDistWith dR maskLaw P S) (simCurveDist dR (P.eval (S.eval 0))) δ := by
    rw [← maskedCurveDist_eq_simCurveDist hdeg, ← maskedCurveDistWith_uniform]
    exact hclose.map _
  exact Game.advantage_bind_le_of_closeTo hdist fun c => ProbComp.eval (adv n c)

/-- **Exact evaluation-view simulation (`ε = 0`):** whenever `(P.comp S).degree < dR + 1`, the
real evaluation view is concretely `0`-indistinguishable from `simViewDist` under every
resource predicate `Within`. -/
theorem indistinguishableWithin_senderEvalGame {dR : ℕ} (pts : ι → F) {P S : Polynomial F}
    (hdeg : (P.comp S).degree < (dR + 1 : ℕ))
    (Within : ℕ → Resource → (ℕ → (ι → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (senderEvalGame dR (PMF.uniformOfFintype (Fin dR → F)) pts P S)
      (senderEvalSimGame dR pts (P.eval (S.eval 0))) Within (fun _ _ => 0) := by
  intro n _ adv _
  simp only [senderEvalGame, senderEvalSimGame, evalViewDistWith_uniform,
    evalViewDist_eq_simViewDist (pts := pts) hdeg, Game.advantage_self]
  exact le_rfl

/-- **Exact evaluation-view simulation via degree bounds:** specialization using `P.natDegree ≤ dP`,
`S.natDegree ≤ k`, and `dP * k ≤ dR`. -/
theorem indistinguishableWithin_senderEvalGame_of_natDegree {dP k dR : ℕ} (pts : ι → F)
    {P S : Polynomial F} (hP : P.natDegree ≤ dP) (hS : S.natDegree ≤ k) (hdeg : dP * k ≤ dR)
    (Within : ℕ → Resource → (ℕ → (ι → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (senderEvalGame dR (PMF.uniformOfFintype (Fin dR → F)) pts P S)
      (senderEvalSimGame dR pts (P.eval (S.eval 0))) Within (fun _ _ => 0) :=
  indistinguishableWithin_senderEvalGame pts
    (by
      have hnat : (P.comp S).natDegree ≤ dR :=
        Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hP hS).trans hdeg)
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))) Within

/-- **Statistical evaluation-view simulation (`ε = δ`):** any mask law `δ`-close to uniform yields
concrete `(Within, δ)`-indistinguishability for `senderEvalGame`. -/
theorem indistinguishableWithin_senderEvalGame_of_closeTo {dR : ℕ} {maskLaw : PMF (Fin dR → F)}
    {δ : ℝ≥0} (hclose : CloseTo maskLaw (PMF.uniformOfFintype (Fin dR → F)) δ)
    (pts : ι → F) {P S : Polynomial F} (hdeg : (P.comp S).degree < (dR + 1 : ℕ))
    (Within : ℕ → Resource → (ℕ → (ι → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (senderEvalGame dR maskLaw pts P S)
      (senderEvalSimGame dR pts (P.eval (S.eval 0))) Within (fun _ _ => δ) := by
  intro n _ adv _
  have hdist :
      CloseTo (evalViewDistWith dR maskLaw pts P S) (simViewDist dR pts (P.eval (S.eval 0))) δ := by
    rw [← evalViewDist_eq_simViewDist (pts := pts) hdeg, ← evalViewDistWith_uniform]
    exact hclose.map _
  exact Game.advantage_bind_le_of_closeTo hdist fun v => ProbComp.eval (adv n v)

/-- **Statistical evaluation-view characterization:** `CloseTo (evalViewDistWith ...)
(simViewDist ...) δ` holds if and only if every randomized evaluation-view distinguisher
`test : ℕ → (ι → F) → Game` has advantage at most `δ`. -/
theorem closeTo_evalViewDistWith_iff_indistinguishableWithin {dR : ℕ}
    {maskLaw : PMF (Fin dR → F)} {pts : ι → F} {P S : Polynomial F} {y : F} {δ : ℝ≥0} :
    CloseTo (evalViewDistWith dR maskLaw pts P S) (simViewDist dR pts y) δ ↔
      Game.IndistinguishableWithin
        (fun (adv : ℕ → (ι → F) → Game) n => (evalViewDistWith dR maskLaw pts P S).bind (adv n))
        (fun adv n => (simViewDist dR pts y).bind (adv n))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => δ) := by
  rw [Game.closeTo_iff_forall_advantage_bind_le]
  exact ⟨fun h _ _ adv _ => h (adv _), fun h test => h 0 () (fun _ => test) trivial⟩

/-- **Exact Shamir-coalition sender privacy (`ε = 0`):** on any Shamir subset `I` with
`I.card ≤ params.threshold` and `(P.comp S).degree < params.threshold + 1`, the evaluation view
at `params.point` is concretely `0`-indistinguishable from uniform `PMF.uniformOfFintype (I → F)`.
-/
theorem indistinguishableWithin_senderEvalGame_uniform [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) {P S : Polynomial F}
    (hdeg : (P.comp S).degree < (params.threshold + 1 : ℕ))
    (Within : ℕ → Resource → (ℕ → (I → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (senderEvalGame params.threshold (PMF.uniformOfFintype (Fin params.threshold → F))
        (fun i : I => params.point i.val) P S)
      (fun adv n => open scoped Classical in
        (PMF.uniformOfFintype (I → F)).bind fun v => ProbComp.eval (adv n v))
      Within (fun _ _ => 0) := by
  classical
  intro n _ adv _
  have heq : evalViewDist params.threshold (fun i : I => params.point i.val) P S =
      PMF.uniformOfFintype (I → F) :=
    evalViewDist_eq_uniform_of_le params I hI hdeg
  simp only [senderEvalGame, evalViewDistWith_uniform]
  rw [heq]
  exact (Game.advantage_self _).le

/-- **Exact Shamir receiver privacy (`ε = 0`):** when `I.card ≤ params.threshold` and `curveLaw` is
uniform, the receiver's shares are concretely `0`-indistinguishable from uniform. -/
theorem indistinguishableWithin_receiverPrivacyGame_of_le [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (α : F) (Within : ℕ → Resource → (ℕ → (I → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (receiverPrivacyGame params (PMF.uniformOfFintype (Shamir.Randomness params)) I α)
      (receiverSimGame I) Within (fun _ _ => 0) := by
  classical
  intro n _ adv _
  have heq :
      receiverShareDist params (PMF.uniformOfFintype (Shamir.Randomness params)) I α =
        PMF.uniformOfFintype (I → F) := by
    simpa [receiverShareDist] using Shamir.uniformOfFintype_map_restrict_share params I hI α
  simp only [receiverPrivacyGame, receiverSimGame]
  rw [heq]
  convert (Game.advantage_self _).le using 2

/-- **Two-secret receiver privacy (`ε = 0`):** any two receiver evaluation points `α₁, α₂` are
`0`-indistinguishable on coalitions `I.card ≤ params.threshold`. -/
theorem indistinguishableWithin_receiverPrivacyGame_secrets [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (α₁ α₂ : F) (Within : ℕ → Resource → (ℕ → (I → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (receiverPrivacyGame params (PMF.uniformOfFintype (Shamir.Randomness params)) I α₁)
      (receiverPrivacyGame params (PMF.uniformOfFintype (Shamir.Randomness params)) I α₂)
      Within (fun _ _ => 0) :=
  ((indistinguishableWithin_receiverPrivacyGame_of_le params I hI α₁ Within).trans
    (indistinguishableWithin_receiverPrivacyGame_of_le params I hI α₂ Within).symm).mono
    fun _ _ => by simp

/-- **Statistical Shamir receiver privacy (`ε = δ`):** any curve-randomness law `δ`-close to
uniform yields concrete `(Within, δ)`-indistinguishability against uniform `receiverSimGame I`. -/
theorem indistinguishableWithin_receiverPrivacyGame_of_closeTo [Fintype Party]
    (params : Shamir.Params F Party) {curveLaw : PMF (Shamir.Randomness params)} {δ : ℝ≥0}
    (hclose : CloseTo curveLaw (PMF.uniformOfFintype (Shamir.Randomness params)) δ)
    (I : Finset Party) (hI : I.card ≤ params.threshold) (α : F)
    (Within : ℕ → Resource → (ℕ → (I → F) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (receiverPrivacyGame params curveLaw I α)
      (receiverSimGame I) Within (fun _ _ => δ) := by
  classical
  intro n _ adv _
  have heq :
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun r (i : I) => Shamir.share params r α i) =
        PMF.uniformOfFintype (I → F) := by
    simpa using Shamir.uniformOfFintype_map_restrict_share params I hI α
  have hdist :
      CloseTo (receiverShareDist params curveLaw I α) (PMF.uniformOfFintype (I → F)) δ := by
    rw [← heq]
    exact hclose.map _
  simpa only [receiverPrivacyGame, receiverSimGame, receiverShareDist] using
    Game.advantage_bind_le_of_closeTo hdist
      fun v => ProbComp.eval (adv n v)

end PositiveSecurity

section LowerBounds

variable {F ι Party Resource : Type} [Field F]

private theorem coeff_maskedCurve_tail_eq {dR m : ℕ} (hm : dR < m) (r : Fin dR → F)
    (P S : Polynomial F) :
    (maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S).coeff m =
      (P.comp S).coeff m := by
  have hdeg :
      (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r : Polynomial F).degree <
        ((dR + 1 : ℕ) : WithBot ℕ) := by
    have h0 := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ (0 : F) dR r
    rw [Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] at h0
    exact_mod_cast h0
  have hzero :
      (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r : Polynomial F).coeff m = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (WithBot.coe_le_coe.mpr hm))
  simp [maskedCurve, hzero]

/-- Explicit curve-coefficient distinguisher testing whether coefficient `m` equals `target`. -/
@[expose] def coeffDistinguisher (m : ℕ) (target : F) [DecidableEq F] :
    ℕ → Polynomial F → ProbComp Bool :=
  fun _ p => pure (decide (p.coeff m = target))

/-- Explicit Lagrange-interpolation distinguisher recovering the `m`-th coefficient of the masked
composition polynomial directly from an evaluation vector at `pts`. -/
@[expose] noncomputable def lagrangeCoeffDistinguisher [Fintype ι] [DecidableEq ι] [DecidableEq F]
    (pts : ι → F) (m : ℕ) (target : F) : ℕ → (ι → F) → ProbComp Bool :=
  fun _ v => pure (decide ((Lagrange.interpolate Finset.univ pts v).coeff m = target))

/-- Explicit Shamir-reconstruction receiver distinguisher recovering the secret evaluation point
`α` from any authorized share tuple `v : I → F`. -/
@[expose] noncomputable def receiverReconstructDistinguisher [Fintype Party]
    [DecidableEq F] (params : Shamir.Params F Party) (I : Finset Party) (α : F) :
    ℕ → (I → F) → ProbComp Bool :=
  fun _ v => pure (decide (Shamir.reconstruct params I v = α))

private theorem advantage_bind_pure_decide {α : Type} (μ₁ μ₂ : PMF α) (f : α → Bool)
    (h₁ : ∀ x ∈ μ₁.support, f x = true) (h₂ : ∀ x ∈ μ₂.support, f x = false) :
    Game.advantage (μ₁.bind fun x => ProbComp.eval (pure (f x)))
      (μ₂.bind fun x => ProbComp.eval (pure (f x))) = 1 := by
  have hmap₁ : μ₁.map f = PMF.pure true :=
    (Cslib.Probability.PMF.map_eq_pure_iff).mpr h₁
  have hmap₂ : μ₂.map f = PMF.pure false :=
    (Cslib.Probability.PMF.map_eq_pure_iff).mpr h₂
  have h₁' : (μ₁.bind fun x => ProbComp.eval (pure (f x))) = μ₁.map f := by
    simpa [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp f μ₁
  have h₂' : (μ₂.bind fun x => ProbComp.eval (pure (f x))) = μ₂.map f := by
    simpa [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp f μ₂
  rw [h₁', h₂', hmap₁, hmap₂, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Lower bound for `senderCurveGame` (`advantage = 1`):** whenever `dR < m` and
`(P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff m`, testing coefficient `m` distinguishes `(P₁, S₁)`
from `(P₂, S₂)` with exact advantage `1` under every mask distribution `maskLaw`. -/
theorem advantage_coeffDistinguisher_eq_one [DecidableEq F] {dR m : ℕ} (hm : dR < m)
    (maskLaw : PMF (Fin dR → F)) {P₁ S₁ P₂ S₂ : Polynomial F}
    (hne : (P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff m) (n : ℕ) :
    Game.advantage
        (senderCurveGame dR maskLaw P₁ S₁ (coeffDistinguisher m ((P₁.comp S₁).coeff m)) n)
        (senderCurveGame dR maskLaw P₂ S₂ (coeffDistinguisher m ((P₁.comp S₁).coeff m)) n) = 1 := by
  dsimp only [senderCurveGame, coeffDistinguisher]
  refine advantage_bind_pure_decide
    (maskedCurveDistWith dR maskLaw P₁ S₁) (maskedCurveDistWith dR maskLaw P₂ S₂)
    (fun p => decide (p.coeff m = (P₁.comp S₁).coeff m))
    (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp [coeff_maskedCurve_tail_eq hm]
  · obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp [coeff_maskedCurve_tail_eq hm, hne.symm]

/-- **Concrete curve privacy refutation:** no resource bound `ε < 1` admitting
`coeffDistinguisher` can hold when `dR < m` and `(P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff m`. -/
theorem not_indistinguishableWithin_senderCurveGame_of_coeff_ne [DecidableEq F] {dR m : ℕ}
    (hm : dR < m) (maskLaw : PMF (Fin dR → F)) {P₁ S₁ P₂ S₂ : Polynomial F}
    (hne : (P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff m)
    (Within : ℕ → Resource → (ℕ → Polynomial F → ProbComp Bool) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (hwith : ∃ n r, Within n r (coeffDistinguisher m ((P₁.comp S₁).coeff m)) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (senderCurveGame dR maskLaw P₁ S₁)
        (senderCurveGame dR maskLaw P₂ S₂) Within ε := by
  intro hind
  obtain ⟨n, r, hw, hlt⟩ := hwith
  have hle := hind n r _ hw
  rw [advantage_coeffDistinguisher_eq_one hm maskLaw hne n] at hle
  exact hlt.not_ge hle

/-- **Lower bound for `senderEvalGame` (`advantage = 1`):** when `dR < m`, `(P₁.comp S₁).coeff m ≠
(P₂.comp S₂).coeff m`, and `pts` is injective with enough points to interpolate both masked curves
(`degree < |ι|`), Lagrange interpolation distinguishes `(P₁, S₁)` from `(P₂, S₂)` with exact
advantage `1` under every mask distribution `maskLaw`. -/
theorem advantage_lagrangeCoeffDistinguisher_eq_one [Fintype ι] [DecidableEq ι] [DecidableEq F]
    {dR m : ℕ} (hm : dR < m) (maskLaw : PMF (Fin dR → F)) {pts : ι → F}
    (hpts : Function.Injective pts) {P₁ S₁ P₂ S₂ : Polynomial F}
    (hdeg₁ : ∀ r : Fin dR → F,
      (maskedCurve P₁ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₁).degree <
        Fintype.card ι)
    (hdeg₂ : ∀ r : Fin dR → F,
      (maskedCurve P₂ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₂).degree <
        Fintype.card ι)
    (hne : (P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff m) (n : ℕ) :
    Game.advantage
        (senderEvalGame dR maskLaw pts P₁ S₁
          (lagrangeCoeffDistinguisher pts m ((P₁.comp S₁).coeff m)) n)
        (senderEvalGame dR maskLaw pts P₂ S₂
          (lagrangeCoeffDistinguisher pts m ((P₁.comp S₁).coeff m)) n) = 1 := by
  dsimp only [senderEvalGame, lagrangeCoeffDistinguisher]
  refine advantage_bind_pure_decide
    (evalViewDistWith dR maskLaw pts P₁ S₁) (evalViewDistWith dR maskLaw pts P₂ S₂)
    (fun v => decide ((Lagrange.interpolate Finset.univ pts v).coeff m = (P₁.comp S₁).coeff m))
    (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    have hinterp : Lagrange.interpolate Finset.univ pts
        (fun i => (maskedCurve P₁ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₁).eval
          (pts i)) = maskedCurve P₁ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₁ :=
      (Lagrange.eq_interpolate hpts.injOn (by simpa using hdeg₁ r)).symm
    have hfun : (fun i => evalPoint P₁ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r)
        (pts i) (S₁.eval (pts i))) =
        fun i => (maskedCurve P₁ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₁).eval
          (pts i) := funext fun i => (eval_maskedCurve _ _ _ _).symm
    rw [hfun, hinterp, coeff_maskedCurve_tail_eq hm]
    simp
  · obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    have hinterp : Lagrange.interpolate Finset.univ pts
        (fun i => (maskedCurve P₂ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₂).eval
          (pts i)) = maskedCurve P₂ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₂ :=
      (Lagrange.eq_interpolate hpts.injOn (by simpa using hdeg₂ r)).symm
    have hfun : (fun i => evalPoint P₂ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r)
        (pts i) (S₂.eval (pts i))) =
        fun i => (maskedCurve P₂ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₂).eval
          (pts i) := funext fun i => (eval_maskedCurve _ _ _ _).symm
    rw [hfun, hinterp, coeff_maskedCurve_tail_eq hm]
    simp [hne.symm]

/-- **Concrete evaluation-view privacy refutation:** no concrete bound `ε < 1` admitting
`lagrangeCoeffDistinguisher` can hold when `dR < m` and `(P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff
m`. -/
theorem not_indistinguishableWithin_senderEvalGame_of_coeff_ne [Fintype ι] [DecidableEq ι]
    [DecidableEq F] {dR m : ℕ} (hm : dR < m) (maskLaw : PMF (Fin dR → F)) {pts : ι → F}
    (hpts : Function.Injective pts) {P₁ S₁ P₂ S₂ : Polynomial F}
    (hdeg₁ : ∀ r : Fin dR → F,
      (maskedCurve P₁ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₁).degree <
        Fintype.card ι)
    (hdeg₂ : ∀ r : Fin dR → F,
      (maskedCurve P₂ (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S₂).degree <
        Fintype.card ι)
    (hne : (P₁.comp S₁).coeff m ≠ (P₂.comp S₂).coeff m)
    (Within : ℕ → Resource → (ℕ → (ι → F) → ProbComp Bool) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (hwith : ∃ n r,
      Within n r (lagrangeCoeffDistinguisher pts m ((P₁.comp S₁).coeff m)) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (senderEvalGame dR maskLaw pts P₁ S₁)
        (senderEvalGame dR maskLaw pts P₂ S₂) Within ε := by
  intro hind
  obtain ⟨n, r, hw, hlt⟩ := hwith
  have hle := hind n r _ hw
  rw [advantage_lagrangeCoeffDistinguisher_eq_one hm maskLaw hpts hdeg₁ hdeg₂ hne n] at hle
  exact hlt.not_ge hle

/-- **Lower bound for `receiverPrivacyGame` (`advantage = 1`):** when `I` is Shamir-authorized
(`params.threshold + 1 ≤ I.card`) and `α₁ ≠ α₂`, `receiverReconstructDistinguisher` distinguishes
`α₁` from `α₂` with exact advantage `1` under every `curveLaw`. -/
theorem advantage_receiverReconstructDistinguisher_eq_one [Fintype Party]
    [DecidableEq F] (params : Shamir.Params F Party) (curveLaw : PMF (Shamir.Randomness params))
    {I : Finset Party} (hauth : Shamir.authorized params I) {α₁ α₂ : F} (hne : α₁ ≠ α₂) (n : ℕ) :
    Game.advantage
        (receiverPrivacyGame params curveLaw I α₁
          (receiverReconstructDistinguisher params I α₁) n)
        (receiverPrivacyGame params curveLaw I α₂
          (receiverReconstructDistinguisher params I α₁) n) = 1 := by
  dsimp only [receiverPrivacyGame, receiverReconstructDistinguisher]
  refine advantage_bind_pure_decide
    (receiverShareDist params curveLaw I α₁) (receiverShareDist params curveLaw I α₂)
    (fun v => decide (Shamir.reconstruct params I v = α₁))
    (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    simp [Shamir.reconstruct_share_eq_secret params r α₁ hauth]
  · obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    simp [Shamir.reconstruct_share_eq_secret params r α₂ hauth, hne.symm]

/-- **Concrete receiver privacy refutation:** no concrete bound `ε < 1` admitting
`receiverReconstructDistinguisher` can hold on an authorized query set `I`. -/
theorem not_indistinguishableWithin_receiverPrivacyGame_of_authorized [Fintype Party]
    [DecidableEq F] (params : Shamir.Params F Party)
    (curveLaw : PMF (Shamir.Randomness params)) {I : Finset Party}
    (hauth : Shamir.authorized params I) {α₁ α₂ : F} (hne : α₁ ≠ α₂)
    (Within : ℕ → Resource → (ℕ → (I → F) → ProbComp Bool) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (hwith : ∃ n r, Within n r (receiverReconstructDistinguisher params I α₁) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin (receiverPrivacyGame params curveLaw I α₁)
        (receiverPrivacyGame params curveLaw I α₂) Within ε := by
  intro hind
  obtain ⟨n, r, hw, hlt⟩ := hwith
  have hle := hind n r _ hw
  rw [advantage_receiverReconstructDistinguisher_eq_one params curveLaw hauth hne n] at hle
  exact hlt.not_ge hle

end LowerBounds

end Cslib.Crypto.Protocols.ObliviousPolyEval
