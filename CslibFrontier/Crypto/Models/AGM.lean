/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
public import CslibFrontier.Crypto.Computational.DiscreteLog.VectorRelation
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Protocols.KZG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# The Algebraic Group Model (AGM)

Original modular formalization of the Algebraic Group Model (AGM) over `ZMod q`-modules,
`PrimeOrderGroupFamily`, and `PairingGroupFamily`, motivated by the algebraic-adversary framework
of [FuchsbauerKiltzLoss2018] (bibliographic metadata checked at IACR ePrint 2017/620; the primary
PDF was not locally inspected for theorem or section locators, so all definitions and theorems here
are labeled as original modular formalizations in this library's uniform strict-PPT model).

In the AGM, whenever an adversary outputs a group element `Z`, it accompanies `Z` with a linear
representation vector `coeffs` over the list `basis` of previously received group elements such that
`Z = ∑ i, coeffs_i • basis_i` (`IsValidAlgebraicRep` / `evalLinearRep`, and word-level
`IsValidWordAlgebraicRep` via `PrimeOrderGroupFamily.groupMsmWord`).

## Scope and model conventions

* **Additive group notation:** As throughout `CslibFrontier/Crypto/`, cyclic groups of prime order
  `q` are written additively as `ZMod q`-modules (`α • g` stands for `g ^ α`).
* **Straight-line list representations:** `IsValidAlgebraicRep coeffs basis elem` requires exact
  length match `coeffs.length = basis.length` and `evalLinearRep coeffs basis = elem`.
* **Uniform strict PPT adversaries:** Family-level reductions (`agmSingleRelToDL`,
  `agmMultiRelToDL`, `agmCDHToDL`, `dlToAGMCDH`, `agmSRSPolyRelToQSDH`) operate on bit-string
  encodings with explicit `IsPPT` / `IsPPTOn` certificates.
* **Exact uniform challenges vs. `sampleExp`:** The CDH-to-DL reduction (`agmCDHToDL`) and the SRS
  polynomial-relation-to-`q`-SDH reduction (`agmSRSPolyRelToQSDH`) sample exponents using
  `PrimeOrderGroupFamily.sampleExp`, incurring a statistical loss of at most `2 / 2 ^ n` (resp.
  `1 / 2 ^ n`) relative to exact uniform `ZMod q` draws.
* **Bilinear `(G₀, G₁)` groups:** Over a `PairingGroupFamily`, `G₀` and `G₁` are the two source
  groups and `GT` is the target group, matching `CslibFrontier/Crypto/Computational/Pairing.lean`.

## Main definitions

* `Cslib.Crypto.Models.AGM.evalLinearRep`, `Cslib.Crypto.Models.AGM.evalDotRep`,
  `Cslib.Crypto.Models.AGM.IsValidAlgebraicRep`, `Cslib.Crypto.Models.AGM.AlgebraicOutput`:
  fixed-group linear representation evaluation, scalar exponent inner product, validity predicate,
  and algebraic output record.
* `Cslib.Crypto.Models.AGM.dlog`: discrete logarithm in a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Models.AGM.AlgebraicWordOutput`,
  `Cslib.Crypto.Models.AGM.encAlgebraicWordOutput`,
  `Cslib.Crypto.Models.AGM.IsValidWordAlgebraicRep`: word-level algebraic output record, encoding,
  and `groupMsmWord`-based validity predicate.
* `Cslib.Crypto.Models.AGM.BilinearAlgebraicRep`, `Cslib.Crypto.Models.AGM.IsValidBilinearRep`:
  bilinear `(G₀, G₁)` representation record and validity predicate over a `PairingGroupFamily`.
* `Cslib.Crypto.Models.AGM.extractDLFromRelation`, `Cslib.Crypto.Models.AGM.agmSingleRelGame`,
  `Cslib.Crypto.Models.AGM.agmSingleRelToDL`, `Cslib.Crypto.Models.AGM.agmMultiRelGame`,
  `Cslib.Crypto.Models.AGM.agmMultiRelToDL`: single-target and multi-element algebraic relation
  games and uniform strict-PPT reductions to `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Models.AGM.AGMCDHAdversary`, `Cslib.Crypto.Models.AGM.agmCDHGame`,
  `Cslib.Crypto.Models.AGM.agmCDHToDL`, `Cslib.Crypto.Models.AGM.dlToAGMCDH`: word-level algebraic
  CDH game and bidirectional uniform strict-PPT reductions with `DiscreteLog`.
* `Cslib.Crypto.Models.AGM.AGMSRSPolyRelAdversary`, `Cslib.Crypto.Models.AGM.agmSRSPolyRelGame`,
  `Cslib.Crypto.Models.AGM.agmSRSPolyRelToQSDH`: adaptive SRS polynomial-relation game and
  uniform strict-PPT reduction to `BonehBoyenSig.qsdhGame`.

## Main results

* `Cslib.Crypto.Models.AGM.evalLinearRep_map_smul`,
  `Cslib.Crypto.Models.AGM.dlog_eq_evalDotRep_of_isValidAlgebraicRep`,
  `Cslib.Crypto.Models.AGM.isValidWordAlgebraicRep_iff`: linearity, exponent-relation, and
  word-level representation bridges.
* `Cslib.Crypto.Models.AGM.pair_eq_mul_evalDotRep_of_isValidBilinearRep`,
  `Cslib.Crypto.Models.AGM.bilinearPairingCheck_eq_zero_iff`,
  `Cslib.Crypto.Models.AGM.kzgOpeningCheck_iff_poly_eval_zero`,
  `Cslib.Crypto.Models.AGM.kzgCheatPoly_ne_zero_of_eval_ne`: bilinear `(G₀, G₁)` pairing-check
  and KZG cheating-polynomial extraction lemmas.
* `Cslib.Crypto.Models.AGM.isPPT_agmSingleRelToDL`,
  `Cslib.Crypto.Models.AGM.succProbability_agmSingleRelGame_le_discreteLogGame`,
  `Cslib.Crypto.Models.AGM.negligible_agmSingleRelGame_of_discreteLog`,
  `Cslib.Crypto.Models.AGM.isPPT_agmMultiRelToDL`,
  `Cslib.Crypto.Models.AGM.succProbability_agmMultiRelGame_le`,
  `Cslib.Crypto.Models.AGM.negligible_agmMultiRelGame_of_discreteLog`: reusable AGM-to-DL
  extraction theorems.
* `Cslib.Crypto.Models.AGM.agmCDH_exponent_relation`,
  `Cslib.Crypto.Models.AGM.agmCDH_rerandomized_quadratic`,
  `Cslib.Crypto.Models.AGM.isPPT_agmCDHToDL`,
  `Cslib.Crypto.Models.AGM.succProbability_agmCDHGame_le_two_mul_discreteLogGame`,
  `Cslib.Crypto.Models.AGM.isPPT_dlToAGMCDH`,
  `Cslib.Crypto.Models.AGM.succProbability_discreteLogGame_le_agmCDHGame`,
  `Cslib.Crypto.Models.AGM.discreteLog_iff_negligible_agmCDHGame`: concrete and asymptotic
  equivalence between algebraic CDH and `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Models.AGM.succProbability_eval_poly_eq_zero_le`,
  `Cslib.Crypto.Models.AGM.isPPT_agmSRSPolyRelToQSDH`,
  `Cslib.Crypto.Models.AGM.succProbability_agmSRSPolyRelGame_le_qsdhGame`,
  `Cslib.Crypto.Models.AGM.negligible_agmSRSPolyRelGame_of_qsdhHard`: Schwartz–Zippel univariate
  root bound and adaptive SRS polynomial-relation reduction to `BonehBoyenSig.QSDHHard`.

## References

Background references motivating this original formalization (primary-source texts were not
locally inspected for numbered theorem or section locators):

* [G. Fuchsbauer, E. Kiltz, and J. Loss, *The Algebraic Group Model and its
  Applications*][FuchsbauerKiltzLoss2018], IACR ePrint 2017/620 (minor revision of CRYPTO 2018).
* [A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], ASIACRYPT 2010.
-/

public section

namespace Cslib.Crypto.Models.AGM

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.BonehBoyenSig Cslib.Crypto.Protocols.KZG Cslib.Probability
open Turing.MultiTapeTM Polynomial
open scoped BigOperators ENNReal NNReal

/-! ### Fixed-group linear representations and exponent relations -/

section LinearRep

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Evaluate a linear representation `coeffs` over a group-element list `basis` as
`∑ i, coeffs[i] • basis[i]` (pairing up to `min coeffs.length basis.length`). -/
@[expose] def evalLinearRep (coeffs : List (ZMod q)) (basis : List G) : G :=
  (List.zipWith (· • ·) coeffs basis).sum

/-- Scalar inner product `∑ i, coeffs[i] * exps[i]` in `ZMod q` corresponding to a linear
representation over exponent multiples `exps.map (· • g)`. -/
@[expose] def evalDotRep (coeffs exps : List (ZMod q)) : ZMod q :=
  (List.zipWith (· * ·) coeffs exps).sum

@[simp, scoped grind =]
theorem evalLinearRep_nil_left (basis : List G) :
    evalLinearRep (q := q) [] basis = 0 := by
  simp [evalLinearRep]

@[simp, scoped grind =]
theorem evalLinearRep_nil_right (coeffs : List (ZMod q)) :
    evalLinearRep coeffs ([] : List G) = 0 := by
  simp [evalLinearRep]

@[simp, scoped grind =]
theorem evalLinearRep_cons (c : ZMod q) (cs : List (ZMod q)) (b : G) (bs : List G) :
    evalLinearRep (c :: cs) (b :: bs) = c • b + evalLinearRep cs bs := by
  simp [evalLinearRep]

@[simp, scoped grind =]
theorem evalDotRep_nil_left (exps : List (ZMod q)) :
    evalDotRep [] exps = 0 := by
  simp [evalDotRep]

@[simp, scoped grind =]
theorem evalDotRep_nil_right (coeffs : List (ZMod q)) :
    evalDotRep coeffs [] = 0 := by
  simp [evalDotRep]

@[simp, scoped grind =]
theorem evalDotRep_cons (c : ZMod q) (cs : List (ZMod q)) (a : ZMod q) (as : List (ZMod q)) :
    evalDotRep (c :: cs) (a :: as) = c * a + evalDotRep cs as := by
  simp [evalDotRep]

/-- `evalLinearRep` distributes over list append when the prefix lengths match. -/
theorem evalLinearRep_append {c₁ c₂ : List (ZMod q)} {b₁ b₂ : List G}
    (hlen : c₁.length = b₁.length) :
    evalLinearRep (c₁ ++ c₂) (b₁ ++ b₂) = evalLinearRep c₁ b₁ + evalLinearRep c₂ b₂ := by
  induction c₁ generalizing b₁ with
  | nil =>
    cases b₁ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases b₁ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, evalLinearRep_cons, ih hlen, add_assoc]

/-- `evalLinearRep` is additive in the coefficient vector when both vectors have the same length
as `basis`. -/
theorem evalLinearRep_add {c₁ c₂ : List (ZMod q)} {basis : List G}
    (h₁ : c₁.length = basis.length) (h₂ : c₂.length = basis.length) :
    evalLinearRep (List.zipWith (· + ·) c₁ c₂) basis =
      evalLinearRep c₁ basis + evalLinearRep c₂ basis := by
  induction basis generalizing c₁ c₂ with
  | nil => simp
  | cons b bs ih =>
    cases c₁ with
    | nil => simp at h₁
    | cons x xs =>
      cases c₂ with
      | nil => simp at h₂
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at h₁ h₂
        simp only [List.zipWith_cons_cons, evalLinearRep_cons, ih h₁ h₂, add_smul]
        abel

/-- `evalLinearRep` commutes with scalar multiplication of the coefficient vector. -/
theorem evalLinearRep_smul (κ : ZMod q) (coeffs : List (ZMod q)) (basis : List G) :
    evalLinearRep (coeffs.map (κ * ·)) basis = κ • evalLinearRep coeffs basis := by
  induction coeffs generalizing basis with
  | nil => simp
  | cons c cs ih =>
    cases basis with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, evalLinearRep_cons, ih, smul_add, mul_smul]

/-- **Linearity / exponent-relation lemma**: evaluating a linear representation over generator
multiples `exps.map (· • g)` produces `evalDotRep coeffs exps • g`. -/
theorem evalLinearRep_map_smul (coeffs exps : List (ZMod q)) (g : G) :
    evalLinearRep coeffs (exps.map (· • g)) = evalDotRep coeffs exps • g := by
  induction coeffs generalizing exps with
  | nil => simp
  | cons c cs ih =>
    cases exps with
    | nil => simp
    | cons a as =>
      simp only [List.map_cons, evalLinearRep_cons, evalDotRep_cons, ih, add_smul, mul_smul]

/-- Validity of an algebraic linear representation `coeffs` of `elem` over the received group
elements `basis`: the lengths agree and `evalLinearRep coeffs basis = elem`. -/
@[expose] def IsValidAlgebraicRep (coeffs : List (ZMod q)) (basis : List G) (elem : G) : Prop :=
  coeffs.length = basis.length ∧ evalLinearRep coeffs basis = elem

/-- A group element output paired with its claimed algebraic representation over the received
group-element list. -/
@[ext] structure AlgebraicOutput (q : ℕ) (G : Type) where
  /-- The group element output by the algebraic adversary. -/
  elem : G
  /-- The linear representation coefficients over the received group elements. -/
  coeffs : List (ZMod q)

/-- Evaluating a valid algebraic representation over `exps.map (· • g)` when `c ↦ c • g` is
injective forces `z = evalDotRep coeffs exps`. -/
theorem eq_evalDotRep_of_isValidAlgebraicRep {g : G}
    (hg : Function.Injective fun c : ZMod q => c • g)
    {coeffs exps : List (ZMod q)} {z : ZMod q}
    (hrep : IsValidAlgebraicRep coeffs (exps.map (· • g)) (z • g)) :
    z = evalDotRep coeffs exps := by
  have h := hrep.2
  rw [evalLinearRep_map_smul] at h
  exact hg h.symm

/-- A vanishing linear combination over `exps.map (· • g)` forces the scalar dot product to vanish
whenever `c ↦ c • g` is injective. -/
theorem evalDotRep_eq_zero_of_evalLinearRep_eq_zero {g : G}
    (hg : Function.Injective fun c : ZMod q => c • g)
    {coeffs exps : List (ZMod q)}
    (h0 : evalLinearRep coeffs (exps.map (· • g)) = 0) :
    evalDotRep coeffs exps = 0 := by
  rw [evalLinearRep_map_smul] at h0
  exact hg (by simpa only [zero_smul] using h0)

/-- Any linear relation `c₀ • g + c₁ • (x • g) = 0` with `c₁ ≠ 0` and injective `c ↦ c • g`
over a prime-order group uniquely determines `x = -(c₁⁻¹ * c₀)`. -/
theorem dlog_unique_of_linear_relation [Fact q.Prime] {g : G}
    (hg : Function.Injective fun c : ZMod q => c • g)
    {c₀ c₁ x : ZMod q} (hc₁ : c₁ ≠ 0) (hrel : c₀ • g + c₁ • (x • g) = 0) :
    x = -(c₁⁻¹ * c₀) := by
  have heq : c₀ + c₁ * x = 0 := hg (by simpa only [add_smul, mul_smul, zero_smul] using hrel)
  have hmul : c₁ * x = -c₀ := eq_neg_of_add_eq_zero_right heq
  calc x = c₁⁻¹ * (c₁ * x) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
    _ = c₁⁻¹ * (-c₀) := by rw [hmul]
    _ = -(c₁⁻¹ * c₀) := mul_neg _ _

/-- Evaluating a linear representation over the SRS power basis `[g, τ • g, …, τ ^ d • g]` equals
`(Polynomial.ofCoeffList coeffs).eval τ • g` whenever `coeffs.length ≤ d + 1`. -/
theorem evalLinearRep_powerBasis (g : G) (d : ℕ) (τ : ZMod q)
    {coeffs : List (ZMod q)} (hlen : coeffs.length ≤ d + 1) :
    evalLinearRep coeffs ((List.range (d + 1)).map fun i => (τ ^ i) • g) =
      (Polynomial.ofCoeffList coeffs).eval τ • g := by
  have haux : ∀ (cs : List (ZMod q)) (k n : ℕ), cs.length ≤ n →
      evalLinearRep cs ((List.range n).map fun i => (τ ^ (k + i)) • g) =
        (τ ^ k * Polynomial.evalCoeffList τ cs) • g := by
    intro cs
    induction cs with
    | nil => intro k n _; simp
    | cons c cs ih =>
      intro k n hn
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalLinearRep_cons]
        have hmap : ((List.range n).map ((fun i => (τ ^ (k + i)) • g) ∘ Nat.succ)) =
            (List.range n).map fun i => (τ ^ ((k + 1) + i)) • g := by
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, show k + (i + 1) = k + 1 + i by omega]
        rw [hmap, ih (k + 1) n hn]
        simp only [Nat.add_zero, Polynomial.evalCoeffList_cons, pow_succ, mul_add, add_smul,
          ← smul_smul]
        rw [smul_comm c (τ ^ k) g]
  rw [Polynomial.eval_ofCoeffList]
  simpa using haux coeffs 0 (d + 1) hlen

/-- **Algebraic CDH exponent relation**: a valid linear representation `[α₀, α₁, α₂]` of
`(x * y) • g` over `[g, x • g, y • g]` forces `x * y - α₂ * y - α₁ * x - α₀ = 0` and
`(y - α₁) * x = α₀ + α₂ * y` whenever `c ↦ c • g` is injective. -/
theorem agmCDH_exponent_relation {g : G} (hg : Function.Injective fun c : ZMod q => c • g)
    {x y α₀ α₁ α₂ : ZMod q}
    (hrep : IsValidAlgebraicRep [α₀, α₁, α₂] [g, x • g, y • g] ((x * y) • g)) :
    x * y - α₂ * y - α₁ * x - α₀ = 0 ∧ (y - α₁) * x = α₀ + α₂ * y := by
  have hdot : x * y = evalDotRep [α₀, α₁, α₂] [1, x, y] :=
    eq_evalDotRep_of_isValidAlgebraicRep hg (by simpa using hrep)
  simp only [evalDotRep_cons, evalDotRep_nil_left, mul_one, add_zero] at hdot
  exact ⟨by linear_combination hdot, by linear_combination hdot⟩

/-- **Rerandomized algebraic CDH quadratic relation**: substituting `y = s * x + r` into the
algebraic CDH exponent relation produces `s * x ^ 2 + (r - α₂ * s - α₁) * x - (α₂ * r + α₀) = 0`.
-/
theorem agmCDH_rerandomized_quadratic {x y s r α₀ α₁ α₂ : ZMod q}
    (hrel : x * y - α₂ * y - α₁ * x - α₀ = 0) (hy : y = s * x + r) :
    s * x ^ 2 + (r - α₂ * s - α₁) * x - (α₂ * r + α₀) = 0 := by
  rw [hy] at hrel
  linear_combination hrel

end LinearRep

/-! ### Discrete logarithm and word-level representations over `PrimeOrderGroupFamily` -/

section PrimeOrderGroup

variable (F : PrimeOrderGroupFamily)

/-- The discrete logarithm map `F.Carrier d → ZMod (F.order d)` with respect to `F.generator d`. -/
noncomputable def dlog (d : F.Desc) : F.Carrier d → ZMod (F.order d) :=
  (Equiv.ofBijective (fun α : ZMod (F.order d) => α • F.generator d)
    (F.smul_generator_bijective d)).symm

@[simp] theorem dlog_smul_generator (d : F.Desc) (α : ZMod (F.order d)) :
    dlog F d (α • F.generator d) = α :=
  (Equiv.ofBijective _ (F.smul_generator_bijective d)).symm_apply_apply α

@[simp] theorem smul_generator_dlog (d : F.Desc) (z : F.Carrier d) :
    dlog F d z • F.generator d = z :=
  (Equiv.ofBijective _ (F.smul_generator_bijective d)).apply_symm_apply z

@[simp] theorem dlog_zero (d : F.Desc) : dlog F d 0 = 0 := by
  simpa only [zero_smul] using dlog_smul_generator F d 0

@[simp] theorem dlog_generator (d : F.Desc) : dlog F d (F.generator d) = 1 := by
  simpa only [one_smul] using dlog_smul_generator F d 1

/-- In a `PrimeOrderGroupFamily`, a valid algebraic representation over `exps.map (· • g)`
determines `dlog F d elem` as `evalDotRep coeffs exps`. -/
theorem dlog_eq_evalDotRep_of_isValidAlgebraicRep (d : F.Desc)
    {coeffs exps : List (ZMod (F.order d))} {elem : F.Carrier d}
    (hrep : IsValidAlgebraicRep coeffs (exps.map (· • F.generator d)) elem) :
    dlog F d elem = evalDotRep coeffs exps := by
  have h := hrep.2
  rw [evalLinearRep_map_smul] at h
  rw [← h, dlog_smul_generator]

/-- Word-level output of an algebraic adversary over a `PrimeOrderGroupFamily`: an encoded group
element word paired with a list of natural-number linear representation coefficients (read modulo
`F.order d`). -/
@[ext] structure AlgebraicWordOutput where
  /-- Encoded candidate group element word. -/
  elemWord : List Bool
  /-- Natural-number linear representation coefficients over the received group elements. -/
  coeffs : List ℕ
  deriving DecidableEq, Repr

/-- Framed bit-string encoding of `AlgebraicWordOutput`: `elemWord` framed by `encBits`, followed
by `coeffs` encoded via `encList encNat`. -/
enc_structure encAlgebraicWordOutput : AlgebraicWordOutput where
  elemWord : encBits,
  coeffs : (encList encNat)

/-- Bridge between `PrimeOrderGroupFamily.groupMsmWord` and `evalLinearRep`: multi-scalar
multiplication on encoded elements equals the encoding of `evalLinearRep`. -/
theorem groupMsmWord_map_encode_eq_evalLinearRep (d : F.Desc) (coeffs : List ℕ)
    (basis : List (F.Carrier d)) :
    F.groupMsmWord d coeffs (basis.map (F.encode d)) =
      F.encode d (evalLinearRep (coeffs.map (Nat.cast : ℕ → ZMod (F.order d))) basis) := by
  have haux : ∀ (cs : List ℕ) (bs : List (F.Carrier d)) (init : F.Carrier d),
      (cs.zip (bs.map (F.encode d))).foldl
        (fun acc p => F.add (d, acc, F.smul (d, p.1, p.2))) (F.encode d init) =
      F.encode d (init + evalLinearRep (cs.map (Nat.cast : ℕ → ZMod (F.order d))) bs) := by
    intro cs
    induction cs with
    | nil => intro bs init; simp
    | cons c cs ih =>
      intro bs init
      cases bs with
      | nil => simp
      | cons b bs =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, F.smul_encode, F.add_encode,
          ih, evalLinearRep_cons, add_assoc]
  simpa only [PrimeOrderGroupFamily.groupMsmWord, zero_add] using haux coeffs basis 0

/-- Word-level validity of an algebraic representation over a list `basis` of group elements: the
coefficient vector has the same length as `basis` and `elemWord` equals the word-level MSM of
`coeffs` against the encoded basis. -/
@[expose] def IsValidWordAlgebraicRep (d : F.Desc) (basis : List (F.Carrier d))
    (out : AlgebraicWordOutput) : Prop :=
  out.coeffs.length = basis.length ∧
    out.elemWord = F.groupMsmWord d out.coeffs (basis.map (F.encode d))

/-- Word-level representation validity is equivalent to `out.elemWord` encoding a group element
`z` whose algebraic representation over `basis` is `out.coeffs.map Nat.cast`. -/
theorem isValidWordAlgebraicRep_iff (d : F.Desc) (basis : List (F.Carrier d))
    (out : AlgebraicWordOutput) :
    IsValidWordAlgebraicRep F d basis out ↔
      ∃ z : F.Carrier d, out.elemWord = F.encode d z ∧
        IsValidAlgebraicRep (out.coeffs.map (Nat.cast : ℕ → ZMod (F.order d))) basis z := by
  unfold IsValidWordAlgebraicRep IsValidAlgebraicRep
  rw [groupMsmWord_map_encode_eq_evalLinearRep]
  constructor
  · rintro ⟨hlen, hword⟩
    exact ⟨evalLinearRep (out.coeffs.map (Nat.cast : ℕ → ZMod (F.order d))) basis, hword,
      by simp [hlen], rfl⟩
  · rintro ⟨z, hword, hlen, heval⟩
    exact ⟨by simpa using hlen, by rw [hword, heval]⟩

/-- Evaluating `F.groupMsmWord` against `F.powerTable d deg τ` evaluates the polynomial
`Polynomial.ofCoeffList (coeffs.map Nat.cast)` in the exponent whenever `coeffs.length ≤ deg + 1`.
-/
theorem groupMsmWord_powerTable_eq_eval (d : F.Desc) (deg : ℕ) (τ : ZMod (F.order d))
    {coeffs : List ℕ} (hlen : coeffs.length ≤ deg + 1) :
    F.groupMsmWord d coeffs (F.powerTable d deg τ) =
      F.encode d
        ((Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))).eval τ •
          F.generator d) := by
  have hpow : F.powerTable d deg τ =
      ((List.range (deg + 1)).map fun i => (τ ^ i) • F.generator d).map (F.encode d) := by
    simp [PrimeOrderGroupFamily.powerTable, List.map_map, Function.comp_def]
  rw [hpow, groupMsmWord_map_encode_eq_evalLinearRep,
    evalLinearRep_powerBasis (F.generator d) deg τ (by simpa using hlen)]

end PrimeOrderGroup

/-! ### Bilinear `(G₀, G₁)` representations and KZG pairing-check extraction -/

section BilinearRep

variable (P : PairingGroupFamily)

/-- A pair of group elements `(elem₀, elem₁) ∈ G₀ × G₁` together with their claimed algebraic
linear representations over the received `G₀` and `G₁` element lists. -/
@[ext] structure BilinearAlgebraicRep (d : P.G₀.Desc) where
  /-- Candidate element in the first source group `G₀`. -/
  elem₀ : P.G₀.Carrier d
  /-- Linear representation coefficients over the received `G₀` elements. -/
  coeffs₀ : List (ZMod (P.G₀.order d))
  /-- Candidate element in the second source group `G₁`. -/
  elem₁ : P.G₁.Carrier d
  /-- Linear representation coefficients over the received `G₁` elements. -/
  coeffs₁ : List (ZMod (P.G₀.order d))

/-- Validity of a bilinear `(G₀, G₁)` algebraic representation over received bases `basis₀` and
`basis₁`. -/
@[expose] def IsValidBilinearRep (d : P.G₀.Desc) (basis₀ : List (P.G₀.Carrier d))
    (basis₁ : List (P.G₁.Carrier d)) (rep : BilinearAlgebraicRep P d) : Prop :=
  IsValidAlgebraicRep rep.coeffs₀ basis₀ rep.elem₀ ∧
    IsValidAlgebraicRep rep.coeffs₁ basis₁ rep.elem₁

/-- Pairing two validly represented elements over exponent bases `exps₀.map (· • g₀)` and
`exps₁.map (· • g₁)` yields the product of their scalar inner products times `gT`. -/
theorem pair_eq_mul_evalDotRep_of_isValidBilinearRep (d : P.G₀.Desc)
    {exps₀ exps₁ : List (ZMod (P.G₀.order d))} {rep : BilinearAlgebraicRep P d}
    (hrep : IsValidBilinearRep P d (exps₀.map (· • P.G₀.generator d))
      (exps₁.map (· • P.G₁.generator d)) rep) :
    P.pair d rep.elem₀ rep.elem₁ =
      (evalDotRep rep.coeffs₀ exps₀ * evalDotRep rep.coeffs₁ exps₁) • P.GT.generator d := by
  have h₀ := hrep.1.2
  have h₁ := hrep.2.2
  rw [evalLinearRep_map_smul] at h₀ h₁
  rw [← h₀, ← h₁, P.pair_smul_generator_smul_generator]

/-- **Bilinear SRS pairing-check characterization**: for any list of `(G₀, G₁)` pairs validly
represented over the degree-`deg` SRS power bases `[τ^i • g₀]` and `[τ^j • g₁]`, the sum of
pairings vanishes in `GT` if and only if the quadratic relation polynomial
`∑ r, ofCoeffList r.coeffs₀ * ofCoeffList r.coeffs₁` vanishes at `τ`. -/
theorem bilinearPairingCheck_eq_zero_iff (d : P.G₀.Desc) (deg : ℕ) (τ : ZMod (P.G₀.order d))
    (pairs : List (BilinearAlgebraicRep P d))
    (hvalid : ∀ r ∈ pairs,
      IsValidBilinearRep P d
        ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₀.generator d)
        ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₁.generator d) r) :
    (pairs.map fun r => P.pair d r.elem₀ r.elem₁).sum = 0 ↔
      Polynomial.eval τ
        (pairs.map fun r : BilinearAlgebraicRep P d =>
          Polynomial.ofCoeffList r.coeffs₀ * Polynomial.ofCoeffList r.coeffs₁).sum = 0 := by
  have hsum : (pairs.map fun r => P.pair d r.elem₀ r.elem₁).sum =
      Polynomial.eval τ
        (pairs.map fun r : BilinearAlgebraicRep P d =>
          Polynomial.ofCoeffList r.coeffs₀ * Polynomial.ofCoeffList r.coeffs₁).sum •
        P.GT.generator d := by
    induction pairs with
    | nil => simp
    | cons r rs ih =>
      have hr := hvalid r List.mem_cons_self
      have hrs : ∀ r' ∈ rs,
          IsValidBilinearRep P d
            ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₀.generator d)
            ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₁.generator d) r' :=
        fun r' hr' => hvalid r' (List.mem_cons_of_mem r hr')
      have hlen₀ : r.coeffs₀.length ≤ deg + 1 := by
        simpa [List.length_map, List.length_range] using hr.1.1.le
      have hlen₁ : r.coeffs₁.length ≤ deg + 1 := by
        simpa [List.length_map, List.length_range] using hr.2.1.le
      have he₀ : r.elem₀ = (Polynomial.ofCoeffList r.coeffs₀).eval τ • P.G₀.generator d := by
        rw [← hr.1.2, evalLinearRep_powerBasis (P.G₀.generator d) deg τ hlen₀]
      have he₁ : r.elem₁ = (Polynomial.ofCoeffList r.coeffs₁).eval τ • P.G₁.generator d := by
        rw [← hr.2.2, evalLinearRep_powerBasis (P.G₁.generator d) deg τ hlen₁]
      simp only [List.map_cons, List.sum_cons, ih hrs, eval_add, eval_mul, add_smul]
      rw [he₀, he₁, P.pair_smul_generator_smul_generator]
  rw [hsum]
  constructor
  · intro h
    exact P.GT.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h)
  · intro h
    rw [h, zero_smul]

/-- **KZG single-point opening check in the AGM**: if commitment `comm` has valid SRS
representation `coeffsC` and opening proof `proof` has valid SRS representation `coeffsProof` over
`[τ ^ i • g₀]`, then `kzgVerifySingle (KZGSRS.setup P d deg τ) comm z y proof = true` holds if and
only if `(f - C y - h * (X - C z)).eval τ = 0`, where `f = ofCoeffList coeffsC` and
`h = ofCoeffList coeffsProof`. -/
theorem kzgOpeningCheck_iff_poly_eval_zero (d : P.G₀.Desc) (deg : ℕ) (τ z y : ZMod (P.G₀.order d))
    {comm proof : P.G₀.Carrier d} {coeffsC coeffsProof : List (ZMod (P.G₀.order d))}
    (hC : IsValidAlgebraicRep coeffsC
      ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₀.generator d) comm)
    (hπ : IsValidAlgebraicRep coeffsProof
      ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₀.generator d) proof) :
    kzgVerifySingle (KZGSRS.setup P d deg τ) comm z y proof = true ↔
      (Polynomial.ofCoeffList coeffsC - C y -
        Polynomial.ofCoeffList coeffsProof * (X - C z)).eval τ = 0 := by
  have hlenC : coeffsC.length ≤ deg + 1 := by
    simpa [List.length_map, List.length_range] using hC.1.le
  have hlenπ : coeffsProof.length ≤ deg + 1 := by
    simpa [List.length_map, List.length_range] using hπ.1.le
  have heC : comm = (Polynomial.ofCoeffList coeffsC).eval τ • P.G₀.generator d := by
    rw [← hC.2, evalLinearRep_powerBasis (P.G₀.generator d) deg τ hlenC]
  have heπ : proof = (Polynomial.ofCoeffList coeffsProof).eval τ • P.G₀.generator d := by
    rw [← hπ.2, evalLinearRep_powerBasis (P.G₀.generator d) deg τ hlenπ]
  rw [kzgVerifySingle_eq_true_iff, heC, heπ]
  simp only [KZGSRS.setup, ← sub_smul]
  have hL : P.pair d (((Polynomial.ofCoeffList coeffsC).eval τ - y) • P.G₀.generator d)
      (P.G₁.generator d) =
      ((Polynomial.ofCoeffList coeffsC).eval τ - y) • P.GT.generator d := by
    conv_lhs => rhs; rw [← one_smul (ZMod (P.G₀.order d)) (P.G₁.generator d)]
    rw [P.pair_smul_generator_smul_generator, mul_one]
  have hR : P.pair d ((Polynomial.ofCoeffList coeffsProof).eval τ • P.G₀.generator d)
      ((τ - z) • P.G₁.generator d) =
      ((Polynomial.ofCoeffList coeffsProof).eval τ * (τ - z)) • P.GT.generator d := by
    rw [P.pair_smul_generator_smul_generator]
  rw [hL, hR]
  simp only [eval_sub, eval_C, eval_mul, eval_X, sub_eq_zero]
  exact ⟨fun h => P.GT.toFamily.smul_generator_injective d h, fun h => congrArg (· • _) h⟩

/-- **KZG AGM cheating-polynomial extraction**: if `comm` and `proof` carry valid SRS
representations `coeffsC` and `coeffsProof` that pass `kzgVerifySingle` at `(z, y)` while
`(ofCoeffList coeffsC).eval z ≠ y`, then `Q := ofCoeffList coeffsC - C y - ofCoeffList coeffsProof
* (X - C z)` is a nonzero polynomial of degree at most `deg + 1` with `Q.eval τ = 0`. -/
theorem kzgCheatPoly_ne_zero_of_eval_ne (d : P.G₀.Desc) (deg : ℕ) (τ z y : ZMod (P.G₀.order d))
    {comm proof : P.G₀.Carrier d} {coeffsC coeffsProof : List (ZMod (P.G₀.order d))}
    (hC : IsValidAlgebraicRep coeffsC
      ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₀.generator d) comm)
    (hπ : IsValidAlgebraicRep coeffsProof
      ((List.range (deg + 1)).map fun i => (τ ^ i) • P.G₀.generator d) proof)
    (hver : kzgVerifySingle (KZGSRS.setup P d deg τ) comm z y proof = true)
    (hcheat : (Polynomial.ofCoeffList coeffsC).eval z ≠ y) :
    let Q := Polynomial.ofCoeffList coeffsC - C y -
      Polynomial.ofCoeffList coeffsProof * (X - C z)
    Q ≠ 0 ∧ Q.natDegree ≤ deg + 1 ∧ Q.eval τ = 0 := by
  intro Q
  have hroot : Q.eval τ = 0 := (kzgOpeningCheck_iff_poly_eval_zero P d deg τ z y hC hπ).mp hver
  have hne : Q ≠ 0 := by
    intro h0
    have hz : Q.eval z = 0 := by rw [h0, eval_zero]
    simp only [Q, eval_sub, eval_C, eval_mul, eval_X, sub_self, mul_zero, sub_zero,
      sub_eq_zero] at hz
    exact hcheat hz
  have hdegC : (Polynomial.ofCoeffList coeffsC).natDegree ≤ deg := by
    have hlen : coeffsC.length = deg + 1 := by simpa [List.length_map, List.length_range] using hC.1
    exact (Polynomial.natDegree_ofCoeffList_le coeffsC).trans (by omega)
  have hdegπ : (Polynomial.ofCoeffList coeffsProof).natDegree ≤ deg := by
    have hlen : coeffsProof.length = deg + 1 := by
      simpa [List.length_map, List.length_range] using hπ.1
    exact (Polynomial.natDegree_ofCoeffList_le coeffsProof).trans (by omega)
  have hdegQ : Q.natDegree ≤ deg + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le (hdegC.trans (Nat.le_succ _)) (by simp))
    · exact (natDegree_mul_le).trans (by rw [natDegree_X_sub_C]; omega)
  exact ⟨hne, hdegQ, hroot⟩

end BilinearRep

/-! ### Reusable `DL` extraction from algebraic relations -/

section DLExtraction

/-- Extract `x = -c₀ * c₁⁻¹ (mod q)` on natural numbers from a linear relation
`c₀ • g + c₁ • (x • g) = 0`, using Fermat inversion `invModNat`. -/
@[expose] def extractDLFromRelation (q c₀ c₁ : ℕ) : ℕ :=
  (invModNat q c₁ * negModNat q c₀) % q

/-- Modulo any prime `q`, `extractDLFromRelation q c₀ c₁` casts to `-(c₁⁻¹ * c₀)` whenever
`(c₁ : ZMod q) ≠ 0`. -/
theorem extractDLFromRelation_cast {q : ℕ} [Fact q.Prime] {c₀ c₁ : ℕ}
    (hc₁ : (c₁ : ZMod q) ≠ 0) :
    (extractDLFromRelation q c₀ c₁ : ZMod q) = -((c₁ : ZMod q)⁻¹ * (c₀ : ZMod q)) := by
  simp only [extractDLFromRelation, ZMod.natCast_mod, Nat.cast_mul, invModNat_cast hc₁,
    negModNat_natCast, mul_neg]

/-- `extractDLFromRelation` is uniformly computable in polynomial time from computed `(d, c₀, c₁)`.
-/
@[fun_prop] theorem computableInPolyTime_extractDLFromRelation {F : PrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {c₀ c₁ : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hc₀ : ComputableInPolyTime c₀ enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat) :
    ComputableInPolyTime
      (fun a => extractDLFromRelation (F.order (d a)) (c₀ a) (c₁ a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hinv : ComputableInPolyTime (fun a => invModNat (F.order (d a)) (c₁ a)) enc encNat :=
    F.computableInPolyTime_invModNat hd hc₁
  have hneg : ComputableInPolyTime (fun a => negModNat (F.order (d a)) (c₀ a)) enc encNat :=
    computableInPolyTime_negModNat hq hc₀
  realize_ppt [extractDLFromRelation]

variable (F : PrimeOrderGroupFamily)

/-- A single-target algebraic relation adversary: given `(n, d, xWord)` encoding `X = x • g`,
outputs a candidate coefficient vector `[c₀, c₁]` claiming a non-trivial relation
`c₀ • g + c₁ • X = 0`. -/
abbrev AGMSingleRelAdversary : Type :=
  ℕ → F.Desc × List Bool → ProbComp (List ℕ)

/-- Uniform strict-PPT admissibility predicate for `AGMSingleRelAdversary`. -/
@[expose] def AGMSingleRelAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : AGMSingleRelAdversary F) : Prop :=
  IsPPTOn F.encDiscreteLogInput (encList encNat) fun input => A input.1 input.2

/-- Non-trivial single-target algebraic relation predicate: `coeffs` has length `2`, at least one
coefficient is nonzero modulo `F.order d`, and `c₀ • g + c₁ • X = 0`. -/
@[expose] def IsNonTrivialSingleRel (d : F.Desc) (X : F.Carrier d) (coeffs : List ℕ) : Prop :=
  coeffs.length = 2 ∧
    (∃ c ∈ coeffs, (c : ZMod (F.order d)) ≠ 0) ∧
    evalLinearRep (coeffs.map (Nat.cast : ℕ → ZMod (F.order d))) [F.generator d, X] = 0

/-- Single-target algebraic relation game over `F` and `setup`: draw `d ← setup n` and uniform
`x : ZMod (F.order d)`, hand `A` the encoded element `x • g`, and accept when `A` outputs a valid
non-trivial linear relation over `[g, x • g]`. -/
@[expose] noncomputable def agmSingleRelGame (setup : ℕ → PMF F.Desc)
    (A : AGMSingleRelAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let x ← PMF.uniformOfFintype (ZMod (F.order d))
  let coeffs ← ProbComp.eval (A n (d, F.encode d (x • F.generator d)))
  return @decide (IsNonTrivialSingleRel F d (x • F.generator d) coeffs) (Classical.propDecidable _)

/-- Explicit uniform strict-PPT reduction from `agmSingleRelGame` to `F.discreteLogGame`: run `A`
and extract `-(c₁⁻¹ * c₀) mod q` via `extractDLFromRelation`. -/
@[expose] def agmSingleRelToDL (A : AGMSingleRelAdversary F) :
    ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
  fun n input => do
    let (d, xWord) := input
    let coeffs ← A n (d, xWord)
    return (extractDLFromRelation (F.order d) (coeffs.getD 0 0) (coeffs.getD 1 0)).bits

/-- `agmSingleRelToDL` preserves uniform strict PPT. -/
theorem isPPT_agmSingleRelToDL {A : AGMSingleRelAdversary F} (hA : A.IsPPT) :
    IsPPTOn F.encDiscreteLogInput encBits fun input =>
      agmSingleRelToDL F A input.1 input.2 := by
  have hA' : IsPPTOn F.encDiscreteLogInput (encList encNat) fun input => A input.1 input.2 := hA
  have hcore : IsPPTOn F.encDiscreteLogInput (encProd F.encDiscreteLogInput (encList encNat))
      fun input => (fun cs => (input, cs)) <$> A input.1 input.2 := by
    have hpair : IsPPTOn F.encDiscreteLogInput (encProd F.encDiscreteLogInput (encList encNat))
        fun input => do
          let cs ← A input.1 input.2
          return (input, cs) := by realize_ppt
    exact hpair.congr fun input => by simp [map_eq_bind_pure_comp]
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × List ℕ =>
        (extractDLFromRelation (F.order p.1.2.1) (p.2.getD 0 0) (p.2.getD 1 0)).bits)
      (encProd F.encDiscreteLogInput (encList encNat)) encBits := by
    have hd : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.1.2.1)
        (encProd F.encDiscreteLogInput (encList encNat)) F.encDesc := by realize_ppt
    have hc₀ : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.2.getD 0 0)
        (encProd F.encDiscreteLogInput (encList encNat)) encNat := by realize_ppt
    have hc₁ : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.2.getD 1 0)
        (encProd F.encDiscreteLogInput (encList encNat)) encNat := by realize_ppt
    exact (computableInPolyTime_extractDLFromRelation hd hc₀ hc₁).encoding_comp
  exact (hcore.map hpost).congr fun input => by
    simp [agmSingleRelToDL, map_eq_bind_pure_comp]

/-- **Tight concrete AGM single-relation extraction bound**: every winning non-trivial relation in
`agmSingleRelGame` deterministically extracts the discrete logarithm via `agmSingleRelToDL`. -/
theorem succProbability_agmSingleRelGame_le_discreteLogGame (setup : ℕ → PMF F.Desc)
    (A : AGMSingleRelAdversary F) (n : ℕ) :
    Game.succProbability (agmSingleRelGame F setup A n) ≤
      Game.succProbability (F.discreteLogGame setup (agmSingleRelToDL F A) n) := by
  classical
  refine Game.succProbability_mono ?_
  unfold agmSingleRelGame PrimeOrderGroupFamily.discreteLogGame agmSingleRelToDL
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun x _ =>
      PMF.bind_apply_mono_on_support _ _ fun coeffs _ => ?_
  by_cases hwin : IsNonTrivialSingleRel F d (x • F.generator d) coeffs
  · rcases hwin with ⟨hlen, ⟨c, hc, hcne⟩, hrel⟩
    rcases List.length_eq_two.mp hlen with ⟨c₀, c₁, rfl⟩
    simp only [List.map_cons, List.map_nil, evalLinearRep_cons, evalLinearRep_nil_left,
      add_zero] at hrel
    have hc₁ne : (c₁ : ZMod (F.order d)) ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hrel
      have hc₀0 : (c₀ : ZMod (F.order d)) = 0 :=
        F.smul_generator_injective d (by simpa only [zero_smul] using hrel)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hcne hc₀0
      · exact hcne h0
    have hx := dlog_unique_of_linear_relation (F.smul_generator_injective d) hc₁ne hrel
    have hcast :
        (extractDLFromRelation (F.order d) c₀ c₁ : ZMod (F.order d)) = x := by
      rw [extractDLFromRelation_cast hc₁ne, ← hx]
    exact (PMF.coe_le_one _ _).trans (by simp [hcast])
  · simp [hwin]

/-- **Asymptotic AGM single-relation hardness under `DiscreteLog`**: under `F.DiscreteLog setup`,
no uniform strict-PPT adversary finds a non-trivial algebraic relation over `[g, x • g]` except
with negligible probability. -/
theorem negligible_agmSingleRelGame_of_discreteLog {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) {A : AGMSingleRelAdversary F}
    (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (agmSingleRelGame F setup A n) :=
  negligible_of_le (hDL _ (isPPT_agmSingleRelToDL F hA))
    (succProbability_agmSingleRelGame_le_discreteLogGame F setup A)

/-- A multi-element algebraic relation adversary: given `(n, d, gensWord)` encoding `len n` random
group elements `gens`, outputs a coefficient list `coeffs` of length `len n + 1` claiming a
non-trivial linear relation over `g :: gens`. -/
abbrev AGMMultiRelAdversary : Type :=
  ℕ → F.Desc × List (List Bool) → ProbComp (List ℕ)

/-- Uniform strict-PPT admissibility predicate for `AGMMultiRelAdversary`. -/
@[expose] def AGMMultiRelAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : AGMMultiRelAdversary F) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc (encList encBits))) (encList encNat)
    fun input => A input.1 input.2

/-- Non-trivial multi-element algebraic relation over `F.generator d :: List.ofFn gens`: `coeffs`
has length `len + 1`, at least one entry is nonzero modulo `F.order d`, and
`evalLinearRep (coeffs.map Nat.cast) (F.generator d :: List.ofFn gens) = 0`. -/
@[expose] def IsNonTrivialMultiRel (d : F.Desc) {len : ℕ} (gens : Fin len → F.Carrier d)
    (coeffs : List ℕ) : Prop :=
  coeffs.length = len + 1 ∧
    (∃ c ∈ coeffs, (c : ZMod (F.order d)) ≠ 0) ∧
    evalLinearRep (coeffs.map (Nat.cast : ℕ → ZMod (F.order d)))
      (F.generator d :: List.ofFn gens) = 0

/-- Multi-element algebraic relation game over `F`, `setup`, and length schedule `len`: draws
`d ← setup n`, samples `len n` generators via `F.vectorSampleGensWord`, runs `A`, and accepts when
`A` outputs a valid non-trivial relation over `g :: gens`. -/
@[expose] noncomputable def agmMultiRelGame (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : AGMMultiRelAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.vectorSampleGensWord n d (len n))
  let coeffs ← ProbComp.eval (A n (d, gensWord))
  return @decide
    (∃ gens : Fin (len n) → F.Carrier d,
      gensWord = List.ofFn (fun j => F.encode d (gens j)) ∧
      IsNonTrivialMultiRel F d gens coeffs)
    (Classical.propDecidable _)

/-- Adapter converting an `AGMMultiRelAdversary` to a `PrimeOrderGroupFamily.VectorRelAdversary`
by splitting `coeffs` into `(coeffs.headD 0, coeffs.tail)`. -/
@[expose] def agmMultiRelToVectorRel (A : AGMMultiRelAdversary F) : F.VectorRelAdversary :=
  fun n input => (fun coeffs => ⟨coeffs.headD 0, coeffs.tail⟩) <$> A n input

/-- `agmMultiRelToVectorRel` preserves uniform strict PPT. -/
theorem isPPT_agmMultiRelToVectorRel {A : AGMMultiRelAdversary F} (hA : A.IsPPT) :
    (agmMultiRelToVectorRel F A).IsPPT := by
  unfold VectorRelAdversary.IsPPT agmMultiRelToVectorRel
  have hpost : ComputableInPolyTime (fun cs : List ℕ => VectorRelWord.mk (cs.headD 0) cs.tail)
      (encList encNat) encVectorRelWord := by realize_ppt
  exact hA.map hpost

/-- Explicit uniform strict-PPT reduction from `agmMultiRelGame` to `F.discreteLogGame`, reusing
`PrimeOrderGroupFamily.vectorRelationToDLAdversary`. -/
@[expose] noncomputable def agmMultiRelToDL (len : ℕ → ℕ) (A : AGMMultiRelAdversary F) :
    ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
  F.vectorRelationToDLAdversary len (agmMultiRelToVectorRel F A)

/-- `agmMultiRelToDL` preserves uniform strict PPT whenever `len` is computable in unary polynomial
time. -/
theorem isPPT_agmMultiRelToDL {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : AGMMultiRelAdversary F} (hA : A.IsPPT) :
    IsPPTOn F.encDiscreteLogInput encBits fun input =>
      agmMultiRelToDL F len A input.1 input.2 :=
  F.isPPTOn_vectorRelationToDLAdversary hlen (isPPT_agmMultiRelToVectorRel F hA)

private theorem evalLinearRep_ofFn_eq_sum (d : F.Desc) {len : ℕ}
    (cs : List ℕ) (gens : Fin len → F.Carrier d) (hlen : cs.length = len) :
    evalLinearRep (cs.map (Nat.cast : ℕ → ZMod (F.order d))) (List.ofFn gens) =
      ∑ j : Fin len, (cs.getD j.val 0 : ZMod (F.order d)) • gens j := by
  have hzip : List.zipWith (· • ·) (cs.map (Nat.cast : ℕ → ZMod (F.order d))) (List.ofFn gens) =
      List.ofFn fun j : Fin len => (cs.getD j.val 0 : ZMod (F.order d)) • gens j := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp only [List.length_zipWith, List.length_map, List.length_ofFn, hlen, min_self] at hi
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [evalLinearRep, hzip, List.sum_ofFn]

private theorem isNonTrivialMultiRel_iff_isVectorRelation (d : F.Desc) {len : ℕ}
    (gens : Fin len → F.Carrier d) (coeffs : List ℕ) :
    IsNonTrivialMultiRel F d gens coeffs ↔
      coeffs ≠ [] ∧ F.IsVectorRelation d gens ⟨coeffs.headD 0, coeffs.tail⟩ := by
  cases coeffs with
  | nil => simp [IsNonTrivialMultiRel]
  | cons c₀ cs =>
    simp only [IsNonTrivialMultiRel, IsVectorRelation, List.length_cons, Nat.add_right_cancel_iff,
      List.headD_cons, List.tail_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      List.map_cons, evalLinearRep_cons]
    refine and_congr_right fun hlen => ?_
    rw [evalLinearRep_ofFn_eq_sum F d cs gens hlen]
    refine and_congr_left fun _ => ?_
    simp only [List.mem_cons, exists_eq_or_imp]
    refine or_congr_right ?_
    constructor
    · rintro ⟨c, hc, hcne⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hi] using hcne
    · rintro ⟨j, hj⟩
      have hjlt : j.val < cs.length := hlen.symm ▸ j.isLt
      exact ⟨cs[j.val], List.getElem_mem hjlt, by simpa [List.getD_eq_getElem?_getD, hjlt] using hj⟩

private theorem agmMultiRelGame_le_vectorRelationGame (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : AGMMultiRelAdversary F) (n : ℕ) :
    Game.succProbability (agmMultiRelGame F setup len A n) ≤
      Game.succProbability (F.vectorRelationGame setup len (agmMultiRelToVectorRel F A) n) := by
  classical
  refine Game.succProbability_mono ?_
  unfold agmMultiRelGame PrimeOrderGroupFamily.vectorRelationGame agmMultiRelToVectorRel
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun gensWord _ =>
      PMF.bind_apply_mono_on_support _ _ fun coeffs _ => ?_
  by_cases h : ∃ gens : Fin (len n) → F.Carrier d,
      gensWord = List.ofFn (fun j => F.encode d (gens j)) ∧ IsNonTrivialMultiRel F d gens coeffs
  · obtain ⟨gens, hgw, hrel⟩ := h
    have hv := ((isNonTrivialMultiRel_iff_isVectorRelation F d gens coeffs).mp hrel).2
    have hex : ∃ gens : Fin (len n) → F.Carrier d,
        List.ofFn (fun j => F.encode d (gens j)) = gensWord ∧
        F.IsVectorRelation d gens ⟨coeffs.head?.getD 0, coeffs.tail⟩ :=
      ⟨gens, hgw.symm, by simpa only [List.headD_eq_head?_getD] using hv⟩
    exact (PMF.coe_le_one _ _).trans (by simp [hex])
  · simp [h]

/-- **Concrete multi-element AGM relation extraction bound**: `succProbability` of
`agmMultiRelGame setup len A n` is at most the discrete-log success probability of
`agmMultiRelToDL F len A` plus `1 / m + 3 * len n / 2 ^ n` whenever every supported group at `n`
has order at least `m > 0`. -/
theorem succProbability_agmMultiRelGame_le (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : AGMMultiRelAdversary F) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (agmMultiRelGame F setup len A n) : ℝ) ≤
      Game.succProbability (F.discreteLogGame setup (agmMultiRelToDL F len A) n) +
        1 / m + 3 * (len n : ℝ) / 2 ^ n :=
  (NNReal.coe_le_coe.mpr (agmMultiRelGame_le_vectorRelationGame F setup len A n)).trans
    (F.succProbability_vectorRelationGame_le setup len (agmMultiRelToVectorRel F A) n m hm0 hm)

/-- **Asymptotic multi-element AGM relation hardness under `DiscreteLog`**: when `len` is
computable in unary polynomial time, `F.DiscreteLog setup` implies that every uniform strict-PPT
multi-element algebraic relation adversary succeeds with negligible probability. -/
theorem negligible_agmMultiRelGame_of_discreteLog {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : AGMMultiRelAdversary F} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (agmMultiRelGame F setup len A n) :=
  negligible_of_le
    (hDL.negligible_vectorRelationGame hlen (isPPT_agmMultiRelToVectorRel F hA))
    (agmMultiRelGame_le_vectorRelationGame F setup len A)

end DLExtraction

/-! ### Algebraic CDH and equivalence with `DiscreteLog` -/

section AGMCDH

variable (F : PrimeOrderGroupFamily)

/-- An algebraic CDH adversary over `F`: given `(n, d, xWord, yWord)` encoding `(x • g, y • g)`,
outputs an `AlgebraicWordOutput` `(zWord, [α₀, α₁, α₂])` claiming a linear representation of `z`
over `[g, x • g, y • g]`. -/
abbrev AGMCDHAdversary : Type :=
  ℕ → F.Desc × List Bool × List Bool → ProbComp AlgebraicWordOutput

/-- Uniform strict-PPT admissibility predicate for `AGMCDHAdversary`. -/
@[expose] def AGMCDHAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : AGMCDHAdversary F) : Prop :=
  IsPPTOn F.encWordCDHInput encAlgebraicWordOutput fun input => A input.1 input.2

/-- The word-level algebraic CDH game over `F` and `setup`: draws `d ← setup n` and uniform
`x, y : ZMod (F.order d)`, runs `A` on `(n, d, encode (x • g), encode (y • g))`, and accepts when
`out` is a valid word-level algebraic representation over `[g, x • g, y • g]` AND
`out.elemWord = encode ((x * y) • g)`. -/
@[expose] noncomputable def agmCDHGame (setup : ℕ → PMF F.Desc)
    (A : AGMCDHAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let x ← PMF.uniformOfFintype (ZMod (F.order d))
  let y ← PMF.uniformOfFintype (ZMod (F.order d))
  let out ← ProbComp.eval
    (A n (d, F.encode d (x • F.generator d), F.encode d (y • F.generator d)))
  return @decide
    (IsValidWordAlgebraicRep F d [F.generator d, x • F.generator d, y • F.generator d] out ∧
      out.elemWord = F.encode d ((x * y) • F.generator d))
    (Classical.propDecidable _)

/-- Natural-number linear extraction for Branch 0 of `agmCDHToDL`: computes
`(r - c₁)⁻¹ * (c₀ + c₂ * r) mod q`. -/
@[expose] def agmCDHExtractBranch0 (q r c₀ c₁ c₂ : ℕ) : ℕ :=
  let num := (c₀ % q + (c₂ % q) * (r % q)) % q
  let den := subModNat q r c₁
  (invModNat q den * num) % q

private theorem agmCDHExtractBranch0_cast {q : ℕ} [Fact q.Prime] {r c₀ c₁ c₂ : ℕ}
    (hne : (r : ZMod q) ≠ (c₁ : ZMod q)) :
    (agmCDHExtractBranch0 q r c₀ c₁ c₂ : ZMod q) =
      ((r : ZMod q) - (c₁ : ZMod q))⁻¹ * ((c₀ : ZMod q) + (c₂ : ZMod q) * (r : ZMod q)) := by
  have hden : ((subModNat q r c₁ : ℕ) : ZMod q) = (r : ZMod q) - (c₁ : ZMod q) := by
    have hle : c₁ % q ≤ r % q + q :=
      (Nat.mod_lt c₁ (Fact.out : q.Prime).pos).le.trans (Nat.le_add_left q _)
    simp only [subModNat, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
      add_zero]
  have hden_ne : ((subModNat q r c₁ : ℕ) : ZMod q) ≠ 0 := by
    rw [hden]
    exact sub_ne_zero.mpr hne
  simp only [agmCDHExtractBranch0, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
    invModNat_cast hden_ne, hden]

/-- Explicit uniform strict-PPT reduction from `agmCDHGame` to `F.discreteLogGame`: flips a fair
coin `b` and samples `r ← F.sampleExp n d`.
- When `b = false`, runs `A` on `(X, r • g)` and outputs `(r - α₁)⁻¹ * (α₀ + α₂ * r) mod q`,
  recovering `x` whenever `A` wins and `α₁ ≠ r`.
- When `b = true`, runs `A` on `(r • g, X)` and outputs `α₁`, recovering `x` whenever `A` wins and
  `α₁ = x`.

Because the two winning sub-events (`α₁ ≠ v` vs. `α₁ = v`) partition every winning execution of `A`,
the expected success probability of `agmCDHToDL` is at least half that of `A` up to the
`sampleExp` statistical loss `1 / 2 ^ n`, with no quadratic root-finding and no `1 / q` loss (valid
for every prime `q`, including `q = 2`). -/
@[expose] noncomputable def agmCDHToDL (A : AGMCDHAdversary F) :
    ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
  fun n input => do
    let (d, xWord) := input
    let b ← $ᵗ Bool
    let r ← F.sampleExp n d
    let rWord := F.smul (d, r, F.encode d (F.generator d))
    if b then
      let out ← A n (d, rWord, xWord)
      return (out.coeffs.getD 1 0).bits
    else
      let out ← A n (d, xWord, rWord)
      return (agmCDHExtractBranch0 (F.order d) r (out.coeffs.getD 0 0) (out.coeffs.getD 1 0)
        (out.coeffs.getD 2 0)).bits

/-- `agmCDHToDL` preserves uniform strict PPT. -/
theorem isPPT_agmCDHToDL {A : AGMCDHAdversary F} (hA : A.IsPPT) :
    IsPPTOn F.encDiscreteLogInput encBits fun input =>
      agmCDHToDL F A input.1 input.2 := by
  have hA' : IsPPTOn F.encWordCDHInput encAlgebraicWordOutput fun input => A input.1 input.2 := hA
  have hbranch0 :
      ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput =>
          (agmCDHExtractBranch0 (F.order p.1.1) p.1.2 (p.2.coeffs.getD 0 0)
            (p.2.coeffs.getD 1 0) (p.2.coeffs.getD 2 0)).bits)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encBits := by
    have hd : ComputableInPolyTime (fun p : (F.Desc × ℕ) × AlgebraicWordOutput => p.1.1)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) F.encDesc := by realize_ppt
    have hq : ComputableInPolyTime (fun p : (F.Desc × ℕ) × AlgebraicWordOutput => F.order p.1.1)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by realize_ppt
    have hr : ComputableInPolyTime (fun p : (F.Desc × ℕ) × AlgebraicWordOutput => p.1.2)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by realize_ppt
    have hc₀ : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput => p.2.coeffs.getD 0 0)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by realize_ppt
    have hc₁ : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput => p.2.coeffs.getD 1 0)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by realize_ppt
    have hc₂ : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput => p.2.coeffs.getD 2 0)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by realize_ppt
    have hden : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput =>
          subModNat (F.order p.1.1) p.1.2 (p.2.coeffs.getD 1 0))
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat :=
      computableInPolyTime_subModNat hq hr hc₁
    have hinv : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput =>
          invModNat (F.order p.1.1) (subModNat (F.order p.1.1) p.1.2 (p.2.coeffs.getD 1 0)))
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat :=
      F.computableInPolyTime_invModNat hd hden
    have hnum : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput =>
          ((p.2.coeffs.getD 0 0) % F.order p.1.1 +
            ((p.2.coeffs.getD 2 0) % F.order p.1.1) * (p.1.2 % F.order p.1.1)) % F.order p.1.1)
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by realize_ppt
    have hans : ComputableInPolyTime
        (fun p : (F.Desc × ℕ) × AlgebraicWordOutput =>
          agmCDHExtractBranch0 (F.order p.1.1) p.1.2 (p.2.coeffs.getD 0 0)
            (p.2.coeffs.getD 1 0) (p.2.coeffs.getD 2 0))
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) encNat := by
      unfold agmCDHExtractBranch0
      exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hinv hnum) hq
    exact hans.encoding_comp
  have hbranch0_comp :
      IsPPTOn (encProd F.encDiscreteLogInput (encProd encBool encNat)) encBits fun p => do
        let out ← A p.1.1 (p.1.2.1, p.1.2.2,
          F.smul (p.1.2.1, p.2.2, F.encode p.1.2.1 (F.generator p.1.2.1)))
        return (agmCDHExtractBranch0 (F.order p.1.2.1) p.2.2 (out.coeffs.getD 0 0)
          (out.coeffs.getD 1 0) (out.coeffs.getD 2 0)).bits := by
    have hrun : IsPPTOn (encProd F.encDiscreteLogInput (encProd encBool encNat))
        (encProd (encProd F.encDesc encNat) encAlgebraicWordOutput) fun p => do
          let out ← A p.1.1 (p.1.2.1, p.1.2.2,
            F.smul (p.1.2.1, p.2.2, F.encode p.1.2.1 (F.generator p.1.2.1)))
          return ((p.1.2.1, p.2.2), out) := by realize_ppt
    exact (hrun.map hbranch0).congr fun p => by simp [map_eq_bind_pure_comp]
  have hbranch1_comp :
      IsPPTOn (encProd F.encDiscreteLogInput (encProd encBool encNat)) encBits fun p => do
        let out ← A p.1.1 (p.1.2.1,
          F.smul (p.1.2.1, p.2.2, F.encode p.1.2.1 (F.generator p.1.2.1)), p.1.2.2)
        return (out.coeffs.getD 1 0).bits := by
    have hbit : ComputableInPolyTime (fun out : AlgebraicWordOutput => (out.coeffs.getD 1 0).bits)
        encAlgebraicWordOutput encBits := by
      have hc : ComputableInPolyTime (fun out : AlgebraicWordOutput => out.coeffs.getD 1 0)
          encAlgebraicWordOutput encNat := by realize_ppt
      exact hc.encoding_comp
    have hrun : IsPPTOn (encProd F.encDiscreteLogInput (encProd encBool encNat))
        encAlgebraicWordOutput fun p =>
          A p.1.1 (p.1.2.1,
            F.smul (p.1.2.1, p.2.2, F.encode p.1.2.1 (F.generator p.1.2.1)), p.1.2.2) := by
      realize_ppt
    exact (hrun.map hbit).congr fun p => by simp [map_eq_bind_pure_comp]
  have hcombined :
      IsPPTOn (encProd F.encDiscreteLogInput (encProd encBool encNat)) encBits fun p =>
        if p.2.1 then
          do
            let out ← A p.1.1 (p.1.2.1,
              F.smul (p.1.2.1, p.2.2, F.encode p.1.2.1 (F.generator p.1.2.1)), p.1.2.2)
            return (out.coeffs.getD 1 0).bits
        else
          do
            let out ← A p.1.1 (p.1.2.1, p.1.2.2,
              F.smul (p.1.2.1, p.2.2, F.encode p.1.2.1 (F.generator p.1.2.1)))
            return (agmCDHExtractBranch0 (F.order p.1.2.1) p.2.2 (out.coeffs.getD 0 0)
              (out.coeffs.getD 1 0) (out.coeffs.getD 2 0)).bits := by
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × F.Desc × List Bool) × Bool × ℕ => p.2.1)
        (encProd F.encDiscreteLogInput (encProd encBool encNat)) encBool := by realize_ppt
    exact IsPPTOn.cond hcond hbranch1_comp hbranch0_comp
  have hsample :
      IsPPTOn F.encDiscreteLogInput (encProd F.encDiscreteLogInput (encProd encBool encNat))
        fun input => do
          let b ← $ᵗ Bool
          let r ← F.sampleExp input.1 input.2.1
          return (input, (b, r)) := by realize_ppt
  exact (hsample.bind hcombined).congr fun input => by
    simp [agmCDHToDL]

private noncomputable def agmCDHBranchGame (A : AGMCDHAdversary F) (n : ℕ) (d : F.Desc)
    (x : ZMod (F.order d)) (b : Bool) (r : ZMod (F.order d)) : Game :=
  if b then
    (ProbComp.eval
      (A n (d, F.encode d (r • F.generator d), F.encode d (x • F.generator d)))).bind fun out =>
        PMF.pure (decide ((out.coeffs.getD 1 0 : ZMod (F.order d)) = x))
  else
    (ProbComp.eval
      (A n (d, F.encode d (x • F.generator d), F.encode d (r • F.generator d)))).bind fun out =>
        PMF.pure (decide
          ((agmCDHExtractBranch0 (F.order d) r.val (out.coeffs.getD 0 0)
            (out.coeffs.getD 1 0) (out.coeffs.getD 2 0) : ZMod (F.order d)) = x))

private noncomputable def agmCDHToDLIdealGame (setup : ℕ → PMF F.Desc)
    (A : AGMCDHAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let x ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype Bool
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  agmCDHBranchGame F A n d x b r

private theorem advantage_agmCDHToDL_ideal_le (setup : ℕ → PMF F.Desc)
    (A : AGMCDHAdversary F) (n : ℕ) :
    Game.advantage (F.discreteLogGame setup (agmCDHToDL F A) n)
      (agmCDHToDLIdealGame F setup A n) ≤ 1 / (2 : ℝ≥0) ^ n := by
  have hmod (d : F.Desc) (r c₀ c₁ c₂ : ℕ) :
      agmCDHExtractBranch0 (F.order d) r c₀ c₁ c₂ =
        agmCDHExtractBranch0 (F.order d) (r : ZMod (F.order d)).val c₀ c₁ c₂ := by
    simp only [agmCDHExtractBranch0, subModNat, ZMod.val_natCast, Nat.mod_mod]
  have hreal : F.discreteLogGame setup (agmCDHToDL F A) n =
      (setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
      (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        agmCDHBranchGame F A n d x b (r : ZMod (F.order d)) := by
    unfold PrimeOrderGroupFamily.discreteLogGame agmCDHToDL
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_bind, F.smul_encode]
    refine congrArg (PMF.bind (setup n)) (funext fun d =>
      congrArg (PMF.bind _) (funext fun x =>
      congrArg (PMF.bind _) (funext fun b =>
      congrArg (PMF.bind _) (funext fun r => ?_))))
    cases b with
    | false =>
      simp only [agmCDHBranchGame, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ofBits_bits]
      refine congrArg (PMF.bind _) (funext fun out => ?_)
      rw [hmod]
    | true =>
      simp only [agmCDHBranchGame, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, ofBits_bits]
  rw [hreal]
  unfold agmCDHToDLIdealGame
  simp only [PMF.monad_bind_eq_bind]
  peel_binds d x b
  exact F.advantage_bind_sampleExp_le n d (agmCDHBranchGame F A n d x b)

private theorem agmCDHGame_le_two_mul_ideal (setup : ℕ → PMF F.Desc)
    (A : AGMCDHAdversary F) (n : ℕ) :
    agmCDHGame F setup A n true ≤ 2 * agmCDHToDLIdealGame F setup A n true := by
  classical
  have hideal : 2 * agmCDHToDLIdealGame F setup A n true =
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v =>
        (ProbComp.eval (A n (d, F.encode d (u • F.generator d),
          F.encode d (v • F.generator d)))).bind fun out =>
          PMF.pure (decide
            ((agmCDHExtractBranch0 (F.order d) v.val (out.coeffs.getD 0 0)
              (out.coeffs.getD 1 0) (out.coeffs.getD 2 0) : ZMod (F.order d)) = u))) true +
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v =>
        (ProbComp.eval (A n (d, F.encode d (u • F.generator d),
          F.encode d (v • F.generator d)))).bind fun out =>
          PMF.pure (decide ((out.coeffs.getD 1 0 : ZMod (F.order d)) = v))) true := by
    unfold agmCDHToDLIdealGame
    simp only [PMF.monad_bind_eq_bind]
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun d => ?_
    rw [← mul_add, mul_left_comm (2 : ℝ≥0∞) (setup n d)]
    refine congrArg (setup n d * ·) ?_
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
    have hbool (x : ZMod (F.order d)) :
        ((PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            agmCDHBranchGame F A n d x b r) true =
        (2 : ℝ≥0∞)⁻¹ *
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (ProbComp.eval (A n (d, F.encode d (x • F.generator d),
              F.encode d (r • F.generator d)))).bind fun out =>
                PMF.pure (decide
                  ((agmCDHExtractBranch0 (F.order d) r.val (out.coeffs.getD 0 0)
                    (out.coeffs.getD 1 0) (out.coeffs.getD 2 0) :
                    ZMod (F.order d)) = x))) true +
        (2 : ℝ≥0∞)⁻¹ *
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (ProbComp.eval (A n (d, F.encode d (r • F.generator d),
              F.encode d (x • F.generator d)))).bind fun out =>
                PMF.pure (decide ((out.coeffs.getD 1 0 : ZMod (F.order d)) = x)))
            true := by
      rw [PMF.bind_apply, tsum_bool]
      simp [agmCDHBranchGame, PMF.uniformOfFintype_apply]
    simp_rw [hbool, mul_add, tsum_add]
    have h2inv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hsimp (f : ZMod (F.order d) → ℝ≥0∞) :
        2 * ∑' x, (PMF.uniformOfFintype (ZMod (F.order d))) x * ((2 : ℝ≥0∞)⁻¹ * f x) =
          ∑' x, (PMF.uniformOfFintype (ZMod (F.order d))) x * f x := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [mul_left_comm (2 : ℝ≥0∞) _ _, ← mul_assoc (2 : ℝ≥0∞), h2inv, one_mul]
    rw [mul_add, hsimp, hsimp]
    refine congrArg (_ + ·) ?_
    have hcomm := congrArg (fun p : PMF Bool => p true)
      (PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
        (PMF.uniformOfFintype (ZMod (F.order d)))
        (fun x r => (ProbComp.eval (A n (d, F.encode d (r • F.generator d),
          F.encode d (x • F.generator d)))).bind fun out =>
            PMF.pure (decide ((out.coeffs.getD 1 0 : ZMod (F.order d)) = x))))
    simpa only [PMF.bind_apply] using hcomm
  rw [hideal]
  unfold agmCDHGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_le_add_on_support _ true fun d _ =>
    PMF.bind_apply_le_add_on_support _ true fun u _ =>
      PMF.bind_apply_le_add_on_support _ true fun v _ =>
        PMF.bind_apply_le_add_on_support _ true fun out _ => ?_
  by_cases hwin :
      IsValidWordAlgebraicRep F d [F.generator d, u • F.generator d, v • F.generator d] out ∧
        out.elemWord = F.encode d ((u * v) • F.generator d)
  · rcases hwin with ⟨hrepW, hword⟩
    obtain ⟨z, hzword, hrep⟩ := (isValidWordAlgebraicRep_iff F d _ out).mp hrepW
    have hz : z = (u * v) • F.generator d := F.encode_injective d (hzword.symm.trans hword)
    subst hz
    have hlen3 : out.coeffs.length = 3 := by simpa using hrepW.1
    rcases List.length_eq_three.mp hlen3 with ⟨c₀, c₁, c₂, hcs⟩
    have hrep3 : IsValidAlgebraicRep
        [(c₀ : ZMod (F.order d)), (c₁ : ZMod (F.order d)), (c₂ : ZMod (F.order d))]
        [F.generator d, u • F.generator d, v • F.generator d] ((u * v) • F.generator d) := by
      simpa [hcs] using hrep
    have hrel := (agmCDH_exponent_relation (F.smul_generator_injective d) hrep3).2
    by_cases hv : v = (c₁ : ZMod (F.order d))
    · have hright : (out.coeffs.getD 1 0 : ZMod (F.order d)) = v := by
        rw [hcs, List.getD_cons_succ, List.getD_cons_zero, hv]
      exact (PMF.coe_le_one _ _).trans (by rw [hright]; simp)
    · have hleft :
          (agmCDHExtractBranch0 (F.order d) v.val (out.coeffs.getD 0 0)
            (out.coeffs.getD 1 0) (out.coeffs.getD 2 0) : ZMod (F.order d)) = u := by
        have hne : ((v.val : ℕ) : ZMod (F.order d)) ≠ (c₁ : ZMod (F.order d)) := by
          simpa [ZMod.natCast_zmod_val] using hv
        rw [hcs, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
          List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
          agmCDHExtractBranch0_cast hne, ZMod.natCast_zmod_val]
        calc (v - (c₁ : ZMod (F.order d)))⁻¹ *
              ((c₀ : ZMod (F.order d)) + (c₂ : ZMod (F.order d)) * v)
            = (v - (c₁ : ZMod (F.order d)))⁻¹ *
              ((v - (c₁ : ZMod (F.order d))) * u) := by rw [hrel]
          _ = u := by rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hv), one_mul]
      exact (PMF.coe_le_one _ _).trans (by rw [hleft]; simp)
  · simp [hwin]

/-- **Concrete AGM CDH-to-DL reduction bound**: for every algebraic CDH adversary `A`,
`succProbability (agmCDHGame F setup A n) ≤ 2 * succProbability (F.discreteLogGame setup
(agmCDHToDL F A) n) + 2 / 2 ^ n`. -/
theorem succProbability_agmCDHGame_le_two_mul_discreteLogGame (setup : ℕ → PMF F.Desc)
    (A : AGMCDHAdversary F) (n : ℕ) :
    Game.succProbability (agmCDHGame F setup A n) ≤
      2 * Game.succProbability (F.discreteLogGame setup (agmCDHToDL F A) n) +
        2 / (2 : ℝ≥0) ^ n := by
  have h1 : Game.succProbability (agmCDHGame F setup A n) ≤
      2 * Game.succProbability (agmCDHToDLIdealGame F setup A n) := by
    have h := agmCDHGame_le_two_mul_ideal F setup A n
    ennreal_to_nnreal [Game.succProbability] using h
  have h2 : Game.succProbability (agmCDHToDLIdealGame F setup A n) ≤
      Game.succProbability (F.discreteLogGame setup (agmCDHToDL F A) n) + 1 / (2 : ℝ≥0) ^ n := by
    have hadv := advantage_agmCDHToDL_ideal_le F setup A n
    rw [Game.advantage_comm] at hadv
    exact Game.succProbability_le_add_of_advantage_le hadv
  calc Game.succProbability (agmCDHGame F setup A n)
      ≤ 2 * (Game.succProbability (F.discreteLogGame setup (agmCDHToDL F A) n) +
          1 / (2 : ℝ≥0) ^ n) := h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
    _ = 2 * Game.succProbability (F.discreteLogGame setup (agmCDHToDL F A) n) +
          2 / (2 : ℝ≥0) ^ n := by ring

/-- **Asymptotic AGM CDH hardness under `DiscreteLog`**: `F.DiscreteLog setup` implies that every
uniform strict-PPT algebraic CDH adversary succeeds with negligible probability. -/
theorem negligible_agmCDHGame_of_discreteLog {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) {A : AGMCDHAdversary F}
    (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (agmCDHGame F setup A n) := by
  have hdl := hDL _ (isPPT_agmCDHToDL F hA)
  have herr : Negligible fun n => (2 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hpow : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      simpa only [Nat.cast_one] using
        (Cslib.PolynomiallyBounded.const 1).negligible_div_two_pow
    simpa only [div_eq_mul_inv, one_mul] using hpow.const_mul 2
  negligible using fun n => succProbability_agmCDHGame_le_two_mul_discreteLogGame F setup A n

/-- Explicit uniform strict-PPT reduction from `F.discreteLogGame` to `agmCDHGame`: given
`(d, xWord, yWord)`, run the discrete-logarithm adversary `B` on `(d, xWord)` to obtain `guess`,
and output `⟨F.smul (d, ofBits guess, yWord), [0, 0, ofBits guess]⟩`, which always carries a valid
algebraic representation over `[g, X, Y]`. -/
@[expose] def dlToAGMCDH (B : ℕ → F.Desc × List Bool → ProbComp (List Bool)) :
    AGMCDHAdversary F :=
  fun n input => do
    let (d, xWord, yWord) := input
    let guess ← B n (d, xWord)
    let a := ofBits guess
    return ⟨F.smul (d, a, yWord), [0, 0, a]⟩

/-- `dlToAGMCDH` preserves uniform strict PPT. -/
theorem isPPT_dlToAGMCDH {B : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    (hB : IsPPTOn F.encDiscreteLogInput encBits fun input => B input.1 input.2) :
    (dlToAGMCDH F B).IsPPT := by
  unfold AGMCDHAdversary.IsPPT dlToAGMCDH
  have hrun : IsPPTOn F.encWordCDHInput (encProd F.encWordCDHInput encBits) fun input => do
      let guess ← B input.1 (input.2.1, input.2.2.1)
      return (input, guess) := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × List Bool =>
        AlgebraicWordOutput.mk (F.smul (p.1.2.1, ofBits p.2, p.1.2.2.2)) [0, 0, ofBits p.2])
      (encProd F.encWordCDHInput encBits) encAlgebraicWordOutput := by
    have ha : ComputableInPolyTime
        (fun p : (ℕ × F.Desc × List Bool × List Bool) × List Bool => ofBits p.2)
        (encProd F.encWordCDHInput encBits) encNat :=
      Decoder.nat.computableInPolyTime.comp (by realize_ppt)
    realize_ppt
  exact (hrun.map hpost).congr fun input => by simp [map_eq_bind_pure_comp]

/-- **Concrete DL-to-AGM-CDH reduction bound**: whenever `B` recovers `x` from `x • g`,
`dlToAGMCDH F B` produces a valid algebraic representation `[0, 0, x]` of `(x * y) • g`. -/
theorem succProbability_discreteLogGame_le_agmCDHGame (setup : ℕ → PMF F.Desc)
    (B : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (F.discreteLogGame setup B n) ≤
      Game.succProbability (agmCDHGame F setup (dlToAGMCDH F B) n) := by
  classical
  refine Game.succProbability_mono ?_
  unfold PrimeOrderGroupFamily.discreteLogGame agmCDHGame dlToAGMCDH
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) (PMF.bind _ _)]
  refine PMF.bind_apply_mono_on_support _ _ fun y _ =>
    PMF.bind_apply_mono_on_support _ _ fun guess _ => ?_
  by_cases hwin : (ofBits guess : ZMod (F.order d)) = x
  · have hword : F.smul (d, ofBits guess, F.encode d (y • F.generator d)) =
        F.encode d ((x * y) • F.generator d) := by
      rw [F.smul_encode, hwin, smul_smul]
    have hrep : IsValidWordAlgebraicRep F d
        [F.generator d, x • F.generator d, y • F.generator d]
        ⟨F.smul (d, ofBits guess, F.encode d (y • F.generator d)), [0, 0, ofBits guess]⟩ := by
      rw [isValidWordAlgebraicRep_iff]
      refine ⟨(x * y) • F.generator d, hword, rfl, ?_⟩
      simp [hwin, smul_smul]
    rw [hword] at hrep
    simp [hwin, hrep, hword]
  · simp [hwin]

/-- **Equivalence of algebraic CDH and `DiscreteLog`**: over any `PrimeOrderGroupFamily` and setup
distribution, `F.DiscreteLog setup` holds if and only if every uniform strict-PPT algebraic CDH
adversary wins `agmCDHGame` with negligible probability. -/
theorem discreteLog_iff_negligible_agmCDHGame (setup : ℕ → PMF F.Desc) :
    F.DiscreteLog setup ↔
      ∀ A : AGMCDHAdversary F, A.IsPPT →
        Negligible fun n => Game.succProbability (agmCDHGame F setup A n) :=
  ⟨fun hDL _ hA => negligible_agmCDHGame_of_discreteLog hDL hA,
    fun hAGM B hB =>
      negligible_of_le (hAGM (dlToAGMCDH F B) (isPPT_dlToAGMCDH F hB))
        (succProbability_discreteLogGame_le_agmCDHGame F setup B)⟩

end AGMCDH

/-! ### Schwartz–Zippel and adaptive SRS polynomial-relation reduction to `q`-SDH -/

section SRSPolyRel

/-- **Concrete univariate Schwartz–Zippel root bound**: over a prime field `ZMod q`, a nonzero
polynomial `f` vanishes at a uniform point with probability at most `f.natDegree / q`. -/
theorem succProbability_eval_poly_eq_zero_le {q : ℕ} (hq : q.Prime)
    {f : Polynomial (ZMod q)} (hf : f ≠ 0) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map fun τ => decide (f.eval τ = 0)) ≤
      (f.natDegree : ℝ≥0) / q := by
  have : Fact q.Prime := ⟨hq⟩
  have hle : ((PMF.uniformOfFintype (ZMod q)).map fun τ => decide (f.eval τ = 0)) true ≤
      (f.natDegree : ℝ≥0∞) / q := by
    rw [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_pure_decide_apply_true,
      PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    have hcard := Polynomial.card_filter_eval_eq_zero_le hf (Finset.univ : Finset (ZMod q))
    exact_mod_cast hcard
  ennreal_to_nnreal [Game.succProbability] using hle

variable (P : PairingGroupFamily)

/-- An adaptive SRS polynomial-relation adversary: given `(n, inp : QSDHInput P)` containing the
encoded SRS power table `[g₀, τ • g₀, …, τ ^ deg • g₀]` and `τ • g₁`, outputs a natural-number
coefficient list `cs` claiming a nonzero polynomial vanishing at `τ`. -/
abbrev AGMSRSPolyRelAdversary : Type :=
  ℕ → QSDHInput P → ProbComp (List ℕ)

/-- Uniform strict-PPT admissibility predicate for `AGMSRSPolyRelAdversary`. -/
@[expose] def AGMSRSPolyRelAdversary.IsPPT {P : PairingGroupFamily}
    (A : AGMSRSPolyRelAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encQSDHInput P)) (encList encNat) fun input => A input.1 input.2

/-- Nonzero degree-bounded SRS polynomial relation predicate: `cs.length ≤ deg + 1`, the polynomial
`f = ofCoeffList (cs.map Nat.cast)` is nonzero over `ZMod (P.G₀.order d)`, and `f.eval τ = 0`
(equivalently `groupMsmWord d cs (powerTable d deg τ) = encode d 0`). -/
@[expose] def IsValidSRSPolyRel (d : P.G₀.Desc) (deg : ℕ) (τ : ZMod (P.G₀.order d))
    (cs : List ℕ) : Prop :=
  cs.length ≤ deg + 1 ∧
    Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ≠ 0 ∧
    (Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))).eval τ = 0

/-- Equivalence between the polynomial-root condition in `IsValidSRSPolyRel` and a vanishing
word-level MSM over `P.G₀.powerTable d deg τ`. -/
theorem isValidSRSPolyRel_iff_groupMsmWord_zero (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) (cs : List ℕ) :
    IsValidSRSPolyRel P d deg τ cs ↔
      cs.length ≤ deg + 1 ∧
        (∃ c ∈ cs, (c : ZMod (P.G₀.order d)) ≠ 0) ∧
        P.G₀.groupMsmWord d cs (P.G₀.powerTable d deg τ) = P.G₀.encode d 0 := by
  unfold IsValidSRSPolyRel
  refine and_congr_right fun hlen => ?_
  have hne_iff :
      Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ≠ 0 ↔
        ∃ c ∈ cs, (c : ZMod (P.G₀.order d)) ≠ 0 := by
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      ext i
      rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_zero, List.getD_eq_getElem?_getD]
      by_cases hi : i < cs.length
      · rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_map]
        exact hall cs[i] (List.getElem_mem hi)
      · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi), Option.getD_none]
    · rintro ⟨c, hc, hcne⟩ h0
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hci := congrArg (fun p => p.coeff i) h0
      rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_map] at hci
      exact hcne hci
  rw [hne_iff, groupMsmWord_powerTable_eq_eval P.G₀ d deg τ hlen]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hroot
    rw [hroot, zero_smul]
  · intro henc
    exact P.G₀.smul_generator_injective d
      (by simpa only [zero_smul] using P.G₀.encode_injective d henc)

/-- Adaptive SRS polynomial-relation game at degree schedule `deg`: draws `d ← setup n` and
uniform `τ : ZMod (P.G₀.order d)`, runs `A` on the `QSDHInput`, and accepts when `A` outputs a
valid nonzero polynomial relation of degree at most `deg n` vanishing at `τ`. -/
@[expose] noncomputable def agmSRSPolyRelGame (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : AGMSRSPolyRelAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : QSDHInput P :=
    ⟨d, P.G₀.powerTable d (deg n) τ, P.G₁.encode d (τ • P.G₁.generator d)⟩
  let cs ← ProbComp.eval (A n inp)
  return @decide (IsValidSRSPolyRel P d (deg n) τ cs) (Classical.propDecidable _)

/-- Deterministic post-processing step of `agmSRSPolyRelToQSDH`: divides `cs` by `X + c`, scales
the quotient by `-rem⁻¹ mod q`, and evaluates the polynomial in `G₀` via clamped `evalPowers`. -/
@[expose] noncomputable def srsPolyToQSDHWord (d : P.G₀.Desc) (powers : List (List Bool))
    (cs : List ℕ) (c : ℕ) : List Bool :=
  let q := P.G₀.order d
  let qr := polyDivLinear q c cs
  let scale := negModNat q (invModNat q qr.2)
  P.G₀.evalPowers (P.G₀.elemLenBound d) d (vecSMulMod q scale qr.1) powers

/-- Explicit uniform strict-PPT reduction from `agmSRSPolyRelGame` to `BonehBoyenSig.qsdhGame`:
runs `A` to obtain `cs`, samples a fresh shift `c ← P.G₀.sampleExp n inp.desc`, and emits
`(c, srsPolyToQSDHWord P inp.desc inp.powers cs c)`. -/
@[expose] noncomputable def agmSRSPolyRelToQSDH (A : AGMSRSPolyRelAdversary P) :
    QSDHAdversary P :=
  fun n inp => do
    let cs ← A n inp
    let c ← P.G₀.sampleExp n inp.desc
    return (c, srsPolyToQSDHWord P inp.desc inp.powers cs c)

/-- `agmSRSPolyRelToQSDH` preserves uniform strict PPT. -/
theorem isPPT_agmSRSPolyRelToQSDH {A : AGMSRSPolyRelAdversary P} (hA : A.IsPPT) :
    (agmSRSPolyRelToQSDH P A).IsPPT := by
  have hA' : IsPPTOn (encProd encUnary (encQSDHInput P)) (encList encNat)
      fun input => A input.1 input.2 := hA
  unfold QSDHAdversary.IsPPT agmSRSPolyRelToQSDH
  have hrun : IsPPTOn (encProd encUnary (encQSDHInput P))
      (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) fun input => do
        let cs ← A input.1 input.2
        let c ← P.G₀.sampleExp input.1 input.2.desc
        return (input.2, (cs, c)) := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun p : QSDHInput P × List ℕ × ℕ =>
        (p.2.2, srsPolyToQSDHWord P p.1.desc p.1.powers p.2.1 p.2.2))
      (encProd (encQSDHInput P) (encProd (encList encNat) encNat))
      (encProd encNat encBits) := by
    unfold srsPolyToQSDHWord
    have hd : ComputableInPolyTime (fun p : QSDHInput P × List ℕ × ℕ => p.1.desc)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) P.G₀.encDesc := by
      realize_ppt
    have hq : ComputableInPolyTime (fun p : QSDHInput P × List ℕ × ℕ => P.G₀.order p.1.desc)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) encNat := by realize_ppt
    have hcs : ComputableInPolyTime (fun p : QSDHInput P × List ℕ × ℕ => p.2.1)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) (encList encNat) := by
      realize_ppt
    have hc : ComputableInPolyTime (fun p : QSDHInput P × List ℕ × ℕ => p.2.2)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) encNat := by realize_ppt
    have hqr : ComputableInPolyTime
        (fun p : QSDHInput P × List ℕ × ℕ => polyDivLinear (P.G₀.order p.1.desc) p.2.2 p.2.1)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat))
        (encProd (encList encNat) encNat) :=
      computableInPolyTime_polyDivLinear hq hc hcs
    have hinv : ComputableInPolyTime
        (fun p : QSDHInput P × List ℕ × ℕ =>
          invModNat (P.G₀.order p.1.desc) (polyDivLinear (P.G₀.order p.1.desc) p.2.2 p.2.1).2)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) encNat :=
      P.G₀.computableInPolyTime_invModNat hd hqr.snd'
    have hscale : ComputableInPolyTime
        (fun p : QSDHInput P × List ℕ × ℕ =>
          negModNat (P.G₀.order p.1.desc)
            (invModNat (P.G₀.order p.1.desc) (polyDivLinear (P.G₀.order p.1.desc) p.2.2 p.2.1).2))
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) encNat :=
      computableInPolyTime_negModNat hq hinv
    have hscaled : ComputableInPolyTime
        (fun p : QSDHInput P × List ℕ × ℕ =>
          vecSMulMod (P.G₀.order p.1.desc)
            (negModNat (P.G₀.order p.1.desc)
              (invModNat (P.G₀.order p.1.desc)
                (polyDivLinear (P.G₀.order p.1.desc) p.2.2 p.2.1).2))
            (polyDivLinear (P.G₀.order p.1.desc) p.2.2 p.2.1).1)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) (encList encNat) :=
      computableInPolyTime_vecSMulMod hq hscale hqr.fst'
    have hcap : ComputableInPolyTime
        (fun p : QSDHInput P × List ℕ × ℕ => P.G₀.elemLenBound p.1.desc)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) encUnary :=
      P.G₀.computableInPolyTime_elemLenBound hd
    have hpows : ComputableInPolyTime (fun p : QSDHInput P × List ℕ × ℕ => p.1.powers)
        (encProd (encQSDHInput P) (encProd (encList encNat) encNat)) (encList encBits) := by
      realize_ppt
    exact hc.prod (P.G₀.computableInPolyTime_evalPowers hcap hd hscaled hpows)
  exact (hrun.map hpost).congr fun input => by simp [map_eq_bind_pure_comp]

private theorem evalCoeffList_vecSMulMod {q : ℕ} (scale : ℕ) (xs : List ℕ)
    (τ : ZMod q) :
    Polynomial.evalCoeffList τ ((vecSMulMod q scale xs).map (Nat.cast : ℕ → ZMod q)) =
      (scale : ZMod q) * Polynomial.evalCoeffList τ (xs.map (Nat.cast : ℕ → ZMod q)) := by
  induction xs with
  | nil => simp [vecSMulMod]
  | cons a xs ih =>
    simp only [vecSMulMod, List.map_cons, Polynomial.evalCoeffList_cons, ZMod.natCast_mod,
      Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem qsdh_solution_of_polyRel_eval_ne_zero (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) {cs : List ℕ} (hrel : IsValidSRSPolyRel P d deg τ cs)
    {c : ℕ}
    (hrem_ne : (Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))).eval
      (-(c : ZMod (P.G₀.order d))) ≠ 0) :
    τ + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
      srsPolyToQSDHWord P d (P.G₀.powerTable d deg τ) cs c =
        P.G₀.encode d ((τ + (c : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d) := by
  unfold srsPolyToQSDHWord
  dsimp only
  let q := P.G₀.order d
  set qr := polyDivLinear q c cs
  set scale := negModNat q (invModNat q qr.2)
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  have hdiv_neg := evalCoeffList_polyDivLinear (m := c) hpos cs (-(c : ZMod q))
  rw [← Polynomial.eval_ofCoeffList] at hdiv_neg
  simp only [neg_add_cancel, zero_mul, zero_add] at hdiv_neg
  have hrem0 : (qr.2 : ZMod q) ≠ 0 := hdiv_neg ▸ hrem_ne
  have hdiv_tau := evalCoeffList_polyDivLinear (m := c) hpos cs τ
  rw [← Polynomial.eval_ofCoeffList, hrel.2.2] at hdiv_tau
  have htc : τ + (c : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hdiv_tau
    exact hrem0 hdiv_tau.symm
  have hscale_cast : (scale : ZMod q) = -(qr.2 : ZMod q)⁻¹ := by
    simp only [scale, negModNat_natCast, invModNat_cast hrem0]
  have heval_quot :
      (scale : ZMod q) * Polynomial.evalCoeffList τ (qr.1.map (Nat.cast : ℕ → ZMod q)) =
        (τ + (c : ZMod q))⁻¹ := by
    have hmul : (τ + (c : ZMod q)) * Polynomial.evalCoeffList τ (qr.1.map Nat.cast) =
        -(qr.2 : ZMod q) := eq_neg_of_add_eq_zero_left hdiv_tau.symm
    apply mul_left_cancel₀ htc
    calc (τ + (c : ZMod q)) * ((scale : ZMod q) * Polynomial.evalCoeffList τ (qr.1.map Nat.cast))
        = (scale : ZMod q) * ((τ + (c : ZMod q)) *
            Polynomial.evalCoeffList τ (qr.1.map Nat.cast)) := by ring
      _ = -(qr.2 : ZMod q)⁻¹ * -(qr.2 : ZMod q) := by rw [hscale_cast, hmul]
      _ = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ hrem0]
      _ = (τ + (c : ZMod q)) * (τ + (c : ZMod q))⁻¹ := (mul_inv_cancel₀ htc).symm
  have hlen : (vecSMulMod q scale qr.1).length ≤ (P.G₀.powerTable d deg τ).length := by
    simp only [vecSMulMod, List.length_map, PrimeOrderGroupFamily.length_powerTable]
    exact (polyDivLinear_quot_length_le cs).trans hrel.1
  have hpow : ∀ i (hi : i < (vecSMulMod q scale qr.1).length),
      (P.G₀.powerTable d deg τ)[i]'(hi.trans_le hlen) =
        P.G₀.encode d (τ ^ i • P.G₀.generator d) := fun i hi =>
    P.G₀.getElem_powerTable d deg τ (hi.trans_le hlen)
  have hword : P.G₀.evalPowers (P.G₀.elemLenBound d) d (vecSMulMod q scale qr.1)
      (P.G₀.powerTable d deg τ) =
      P.G₀.encode d ((τ + (c : ZMod q))⁻¹ • P.G₀.generator d) := by
    rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      _ _ τ (P.G₀.generator d) hlen hpow, evalCoeffList_vecSMulMod, heval_quot]
  exact ⟨htc, hword⟩

/-- **Concrete adaptive SRS polynomial-relation reduction to `q`-SDH**: for every degree schedule
`deg`, setup distribution `setup`, and adversary `A`, the probability of producing a nonzero
degree-`≤ deg n` polynomial vanishing at `τ` is at most the `q`-SDH success probability of
`agmSRSPolyRelToQSDH P A`, plus `(deg n) * E[1 / order d]` (written via `qsdhGuessGen P`), plus
`1 / 2 ^ n` from `sampleExp`. -/
theorem succProbability_agmSRSPolyRelGame_le_qsdhGame (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : AGMSRSPolyRelAdversary P) (n : ℕ) :
    Game.succProbability (agmSRSPolyRelGame P deg setup A n) ≤
      Game.succProbability (qsdhGame P deg setup (agmSRSPolyRelToQSDH P A) n) +
        (deg n : ℝ≥0) * Game.succProbability (qsdhGame P deg setup (qsdhGuessGen P) n) +
        1 / (2 : ℝ≥0) ^ n := by
  classical
  let winTest (d : P.G₀.Desc) (τ : ZMod (P.G₀.order d)) (cs : List ℕ)
      (c : ZMod (P.G₀.order d)) : Game :=
    PMF.pure (decide (τ + c ≠ 0 ∧
      srsPolyToQSDHWord P d (P.G₀.powerTable d (deg n) τ) cs c.val =
        P.G₀.encode d ((τ + c)⁻¹ • P.G₀.generator d)))
  let gIdeal : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun τ =>
      let inp : QSDHInput P :=
        ⟨d, P.G₀.powerTable d (deg n) τ, P.G₁.encode d (τ • P.G₁.generator d)⟩
      (ProbComp.eval (A n inp)).bind fun cs =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (winTest d τ cs)
  have hadv : Game.advantage gIdeal (qsdhGame P deg setup (agmSRSPolyRelToQSDH P A) n) ≤
      1 / (2 : ℝ≥0) ^ n := by
    rw [Game.advantage_comm]
    have hqsdh : qsdhGame P deg setup (agmSRSPolyRelToQSDH P A) n =
        (setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun τ =>
          let inp : QSDHInput P :=
            ⟨d, P.G₀.powerTable d (deg n) τ, P.G₁.encode d (τ • P.G₁.generator d)⟩
          (ProbComp.eval (A n inp)).bind fun cs =>
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun c =>
              winTest d τ cs (c : ZMod (P.G₀.order d)) := by
      unfold qsdhGame agmSRSPolyRelToQSDH
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind (setup n)) (funext fun d =>
        congrArg (PMF.bind _) (funext fun τ =>
        congrArg (PMF.bind _) (funext fun cs =>
        PMF.bind_congr_on_support _ _ _ fun c hc => ?_)))
      have hlt : c < P.G₀.order d := P.G₀.lt_order_of_mem_support_sampleExp hc
      simp only [winTest, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hqsdh]
    dsimp only [gIdeal]
    peel_binds d τ cs
    exact P.G₀.advantage_bind_sampleExp_le n d (winTest d τ cs)
  have hpoint : agmSRSPolyRelGame P deg setup A n true ≤
      gIdeal true + (deg n : ℝ≥0∞) * qsdhGame P deg setup (qsdhGuessGen P) n true := by
    rw [qsdhGame_qsdhGuessGen_apply_true, ← ENNReal.tsum_mul_left]
    unfold agmSRSPolyRelGame
    dsimp only [gIdeal]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [mul_left_comm (deg n : ℝ≥0∞) (setup n d), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine PMF.bind_apply_le_add_const_on_support _ true fun τ _ =>
      PMF.bind_apply_le_add_const_on_support _ true fun cs _ => ?_
    by_cases hwin : IsValidSRSPolyRel P d (deg n) τ cs
    · let f := Polynomial.ofCoeffList (cs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      have hf0 : f ≠ 0 := hwin.2.1
      have hfdeg : f.natDegree ≤ deg n := by
        have h : f.natDegree ≤ cs.length - 1 := by
          simpa only [f, List.length_map] using
            Polynomial.natDegree_ofCoeffList_le (cs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
        have hlen := hwin.1
        omega
      have hroot_le :
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            PMF.pure (decide (f.eval (-c) = 0))) true ≤
          (deg n : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
        have hrel : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            PMF.pure (decide (f.eval (-c) = 0))) =
            ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun x => decide (f.eval x = 0)) := by
          rw [← PMF.bind_pure_comp]
          exact PMF.uniformOfFintype_bind_equiv (Equiv.neg (ZMod (P.G₀.order d)))
            (fun x => PMF.pure (decide (f.eval x = 0)))
        rw [hrel]
        have hsz := succProbability_eval_poly_eq_zero_le (P.G₀.prime_order d) hf0
        rw [Game.succProbability, ← ENNReal.coe_le_coe,
          ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hsz
        refine hsz.trans ?_
        rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero),
          ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfdeg) zero_le
      have h1 : (1 : ℝ≥0∞) ≤
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (winTest d τ cs)) true +
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun c =>
            PMF.pure (decide (f.eval (-c) = 0))) true := by
        have hconst : (1 : ℝ≥0∞) =
            ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun _ => PMF.pure true) true := by
          simp [PMF.bind_const]
        rw [hconst]
        refine PMF.bind_apply_le_add_on_support _ true fun c _ => ?_
        by_cases hfc : f.eval (-c) = 0
        · simp [hfc]
        · have hne : f.eval (-(c.val : ZMod (P.G₀.order d))) ≠ 0 := by
            simpa [ZMod.natCast_zmod_val] using hfc
          have hsol := qsdh_solution_of_polyRel_eval_ne_zero P d (deg n) τ hwin hne
          simp only [ZMod.natCast_zmod_val] at hsol
          simp [winTest, hsol.1, hsol.2]
      simpa [hwin] using h1.trans (add_le_add le_rfl hroot_le)
    · simp [hwin]
  have hnn : Game.succProbability (agmSRSPolyRelGame P deg setup A n) ≤
      Game.succProbability gIdeal +
        (deg n : ℝ≥0) * Game.succProbability (qsdhGame P deg setup (qsdhGuessGen P) n) := by
    ennreal_to_nnreal [Game.succProbability] using hpoint
  have hgi : Game.succProbability gIdeal ≤
      Game.succProbability (qsdhGame P deg setup (agmSRSPolyRelToQSDH P A) n) +
        1 / (2 : ℝ≥0) ^ n :=
    Game.succProbability_le_add_of_advantage_le hadv
  calc Game.succProbability (agmSRSPolyRelGame P deg setup A n)
      ≤ Game.succProbability (qsdhGame P deg setup (agmSRSPolyRelToQSDH P A) n) +
          1 / (2 : ℝ≥0) ^ n +
          (deg n : ℝ≥0) * Game.succProbability (qsdhGame P deg setup (qsdhGuessGen P) n) :=
        hnn.trans (add_le_add hgi le_rfl)
    _ = Game.succProbability (qsdhGame P deg setup (agmSRSPolyRelToQSDH P A) n) +
          (deg n : ℝ≥0) * Game.succProbability (qsdhGame P deg setup (qsdhGuessGen P) n) +
          1 / (2 : ℝ≥0) ^ n := by ring

/-- Original asymptotic adaptive SRS polynomial-relation hardness step resting on the novel
`BonehBoyenSig.QSDHHard` assumption: for every polynomially bounded degree schedule `deg`, every
uniform strict-PPT adversary succeeds in `agmSRSPolyRelGame P deg setup` with negligible
probability. -/
theorem negligible_agmSRSPolyRelGame_of_qsdhHard {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hQSDH : QSDHHard P setup)
    {deg : ℕ → ℕ} (hdeg : PolynomiallyBounded deg)
    {A : AGMSRSPolyRelAdversary P} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (agmSRSPolyRelGame P deg setup A n) := by
  have h1 := hQSDH deg hdeg (agmSRSPolyRelToQSDH P A) (isPPT_agmSRSPolyRelToQSDH P hA)
  have h2 := hQSDH deg hdeg (qsdhGuessGen P) (isPPT_qsdhGuessGen P)
  have h3 : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    simpa only [Nat.cast_one] using (Cslib.PolynomiallyBounded.const 1).negligible_div_two_pow
  negligible using fun n => succProbability_agmSRSPolyRelGame_le_qsdhGame P deg setup A n

end SRSPolyRel

end Cslib.Crypto.Models.AGM
