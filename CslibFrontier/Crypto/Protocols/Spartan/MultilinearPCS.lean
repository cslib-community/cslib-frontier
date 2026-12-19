/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.RbrKnowledge.Basic
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import CslibFrontier.Crypto.Protocols.Spartan.AffineIOP
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Extractable and Hiding Multilinear Polynomial Commitments for Spartan+Spark

This module bridges the ideal single-query multilinear witness oracle `mleOracleInterface F s` of
`CslibFrontier.Crypto.Protocols.Spartan.AffineIOP` with `Cslib.Crypto.Protocols.PolyCommitScheme`
(motivated by Setty ([Setty2020], CRYPTO 2020); original formalization, no locally audited PDF
theorem/section locators are claimed — see
`https://github.com/cslib-community/cslib-frontier/issues/13571`).

1. **Extractable and hiding multilinear PCS interfaces**:
   * `PolyCommitScheme.MultilinearExtractable`: straight-line commitment extractor
     `extract : Commit → (Fin s → Bool) → F` forcing every accepting opening
     `verifyEval c r y π = true` to satisfy
     `y = MvPolynomial.eval r (multilinearExtension (extract c))`.
     Implies `EvaluationBinding` (`MultilinearExtractable.evaluationBinding`), exact witness
     recovery on honest commitments (`MultilinearExtractable.extract_commit_eq`), and commitment
     binding on multilinear extensions (`MultilinearExtractable.commitmentBinding_on_mle`).
   * `PolyCommitScheme.PerfectHiding` and `PolyCommitScheme.StatHiding`: exact (`=`) and
     `δ`-statistical (`CloseTo`) hiding of commitments sampled with randomness `randSampler`.
2. **Concrete multilinear commitment constructions**:
   * `directMultilinearPCS`: transparent multilinear `PolyCommitScheme` over
     `MvPolynomial (Fin s) F` with `EvalComplete`, `OpenValueCorrect`, and `MultilinearExtractable`
     (`directMultilinearPCS_extractable`).
   * `PedersenMultilinearKey`, `pedersenMultilinearCommit`, `pedersenMultilinearPCS`:
     Pedersen-style hiding multilinear commitment over an `F`-module `G`, proving exact
     `PerfectHiding` when generators lie in the blinding subgroup
     (`pedersenMultilinearPCS_perfectHiding`) and a binding-to-nontrivial-DL-relation reduction
     wired into `PolyCommitScheme.succProbability_commitmentBindingGame_le`
     (`succProbability_pedersenMultilinear_commitmentBinding_le`).
3. **Generic multilinear witness-oracle to PCS compiler**:
   * `pcsCompiledSpec`, `compileWitnessOracleVerifier`, `compileWitnessOracleReduction`: compiles
     any interactive protocol whose Round 0 is
     `.prover ((Fin s → Bool) → F) (mleOracleInterface F s)` into a protocol where Round 0 sends a
     `PolyCommitScheme` commitment `c : Commit` and the final round opens every queried witness
     evaluation point against `c`.
   * `compileWitnessOracle_complete`: exact `0`-error completeness for any `EvalComplete` PCS with
     arbitrary commitment randomness sampler `randSampler`.
   * `compileWitnessOracle_rbrKnowledgeSound`: lifts `Verifier.RbrKnowledgeSound` directly through
     `MultilinearExtractable` with **zero additional soundness loss**.
   * `compileWitnessOracle_knowledgeSound_or_break`: modular computational decomposition for an
     arbitrary `PolyCommitScheme` (without assuming unconditional extractability), bounding
     extraction failure by `PerChallenge.sum` plus the probability of a PCS evaluation-extraction
     break (`HasPCSExtractionBreak`).
4. **PCS-compiled sparse affine Spartan+Spark (`spartanSparkPCS`, `spartanSparkPCSVerifier`)**:
   * Instantiates the generic compiler directly on `spartanSparkIOP k addrEnc`, inheriting perfect
     completeness (`spartanSparkPCS_complete`), round-by-round straight-line knowledge soundness
     (`spartanSparkPCS_rbrKnowledgeSound`), the exact real-valued bound
     `(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|` (`spartanSparkPCS_knowledgeSound_le`,
     `spartanSparkPCS_sound_le`), and the modular computational decomposition
     (`spartanSparkPCS_knowledgeSound_or_break`).

## Main definitions

* `Cslib.Crypto.Protocols.PolyCommitScheme.MultilinearExtractable`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.PerfectHiding`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.StatHiding`.
* `Cslib.Crypto.Protocols.Spartan.directMultilinearPCS`,
  `Cslib.Crypto.Protocols.Spartan.PedersenMultilinearKey`,
  `Cslib.Crypto.Protocols.Spartan.pedersenMultilinearCommit`,
  `Cslib.Crypto.Protocols.Spartan.IsMultilinearDLRelation`,
  `Cslib.Crypto.Protocols.Spartan.pedersenMultilinearPCS`.
* `Cslib.Crypto.Protocols.Spartan.pcsCompiledSpec`,
  `Cslib.Crypto.Protocols.Spartan.pcsCompiledRbrError`,
  `Cslib.Crypto.Protocols.Spartan.HasPCSExtractionBreak`,
  `Cslib.Crypto.Protocols.Spartan.compileWitnessOracleVerifier`,
  `Cslib.Crypto.Protocols.Spartan.compileWitnessOracleReduction`.
* `Cslib.Crypto.Protocols.Spartan.spartanSparkPCSSpec`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCS`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCSVerifier`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCSExtractor`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCSRbrError`.

## Main results

* `Cslib.Crypto.Protocols.PolyCommitScheme.MultilinearExtractable.evaluationBinding`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.MultilinearExtractable.extract_commit_eq`,
  `Cslib.Crypto.Protocols.PolyCommitScheme.MultilinearExtractable.commitmentBinding_on_mle`.
* `Cslib.Crypto.Protocols.Spartan.directMultilinearPCS_evalComplete`,
  `Cslib.Crypto.Protocols.Spartan.directMultilinearPCS_extractable`,
  `Cslib.Crypto.Protocols.Spartan.pedersenMultilinearPCS_perfectHiding`,
  `Cslib.Crypto.Protocols.Spartan.succProbability_pedersenMultilinear_commitmentBinding_le`.
* `Cslib.Crypto.Protocols.Spartan.compileWitnessOracle_complete`,
  `Cslib.Crypto.Protocols.Spartan.compileWitnessOracle_rbrKnowledgeSound`,
  `Cslib.Crypto.Protocols.Spartan.compileWitnessOracle_knowledgeSound_or_break`.
* `Cslib.Crypto.Protocols.Spartan.spartanSparkPCS_complete`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCS_rbrKnowledgeSound`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCS_knowledgeSound_le`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCS_sound_le`,
  `Cslib.Crypto.Protocols.Spartan.spartanSparkPCS_knowledgeSound_or_break`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
* A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications* ([KateZaveruchaGoldberg2010]).
* T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing*
  ([Pedersen1991]).
-/

public section

open MvPolynomial Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Extractable and Hiding Interfaces on `PolyCommitScheme` -/

namespace Cslib.Crypto.Protocols.PolyCommitScheme

section MultilinearInterfaces

variable {F Rand Commit Proof : Type} [CommRing F] {s : ℕ}

/-- Straight-line multilinear extractability for a `PolyCommitScheme` over `MvPolynomial (Fin s) F`:
the extractor `extract : Commit → (Fin s → Bool) → F` binds every commitment `c` to a Boolean-cube
table such that every accepted opening `(y, π)` at point `r` must equal
`MvPolynomial.eval r (multilinearExtension (extract c))`. -/
@[expose] def MultilinearExtractable
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (extract : Commit → (Fin s → Bool) → F) : Prop :=
  ∀ c r y π, PCS.verifyEval c r y π = true →
    y = MvPolynomial.eval r (multilinearExtension (extract c))

/-- Straight-line multilinear extractability implies perfect `EvaluationBinding`. -/
theorem MultilinearExtractable.evaluationBinding
    {PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof}
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) : PCS.EvaluationBinding :=
  fun c r _ _ _ _ hv₁ hv₂ => (hExt c r _ _ hv₁).trans (hExt c r _ _ hv₂).symm

/-- Under `MultilinearExtractable` and `EvalComplete`, extracting an honest commitment to
`multilinearExtension w` recovers `w` exactly on every Boolean hypercube point. -/
theorem MultilinearExtractable.extract_commit_eq
    {PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof}
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hComp : PCS.EvalComplete)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p)
    {w : (Fin s → Bool) → F} (hValid : PCS.ValidPoly (multilinearExtension w)) (rand : Rand) :
    extract (PCS.commit (multilinearExtension w) rand) = w := by
  funext b
  have hopen := hComp.verifyEval_eval hValid rand (bitPoint (R := F) b)
  have heq := hExt _ (bitPoint (R := F) b) _ _ hopen
  rw [hEval, eval_multilinearExtension, eval_multilinearExtension] at heq
  exact heq.symm

/-- Under `MultilinearExtractable` and `EvalComplete`, distinct Boolean-cube witness tables never
produce the same commitment. -/
theorem MultilinearExtractable.commitmentBinding_on_mle
    {PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof}
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hComp : PCS.EvalComplete)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p)
    {w₁ w₂ : (Fin s → Bool) → F} {rand₁ rand₂ : Rand}
    (hValid₁ : PCS.ValidPoly (multilinearExtension w₁))
    (hValid₂ : PCS.ValidPoly (multilinearExtension w₂))
    (hcomm : PCS.commit (multilinearExtension w₁) rand₁ =
      PCS.commit (multilinearExtension w₂) rand₂) :
    w₁ = w₂ := by
  rw [← hExt.extract_commit_eq hComp hEval hValid₁ rand₁,
    ← hExt.extract_commit_eq hComp hEval hValid₂ rand₂, hcomm]

end MultilinearInterfaces

section HidingInterfaces

variable {Poly Rand Point F Commit Proof : Type}

/-- Statistical hiding (`CloseTo` distance `≤ δ`) for a `PolyCommitScheme` with randomness sampler
`randSampler`: commitments to any two admissible polynomials are within statistical distance `δ`. -/
@[expose] def StatHiding
    (PCS : PolyCommitScheme Poly Rand Point F Commit Proof)
    (randSampler : ProbComp Rand) (δ : ℝ≥0∞) : Prop :=
  ∀ p₁ p₂, PCS.ValidPoly p₁ → PCS.ValidPoly p₂ →
    CloseTo ((ProbComp.eval randSampler).map (PCS.commit p₁))
      ((ProbComp.eval randSampler).map (PCS.commit p₂)) δ

/-- Perfect hiding for a `PolyCommitScheme` with randomness sampler `randSampler`: commitments to
any two admissible polynomials have identical distributions. -/
@[expose] def PerfectHiding
    (PCS : PolyCommitScheme Poly Rand Point F Commit Proof)
    (randSampler : ProbComp Rand) : Prop :=
  ∀ p₁ p₂, PCS.ValidPoly p₁ → PCS.ValidPoly p₂ →
    (ProbComp.eval randSampler).map (PCS.commit p₁) =
      (ProbComp.eval randSampler).map (PCS.commit p₂)

/-- Perfect hiding implies `0`-error statistical hiding. -/
theorem PerfectHiding.statHiding
    {PCS : PolyCommitScheme Poly Rand Point F Commit Proof}
    {randSampler : ProbComp Rand} (h : PCS.PerfectHiding randSampler) :
    PCS.StatHiding randSampler 0 :=
  fun p₁ p₂ hp₁ hp₂ => by rw [h p₁ p₂ hp₁ hp₂]; exact CloseTo.refl _

end HidingInterfaces

end Cslib.Crypto.Protocols.PolyCommitScheme

/-! ### Section 2: Concrete Multilinear PCS and Hiding Pedersen Commitment -/

namespace Cslib.Crypto.Protocols.Spartan

section ConcreteMultilinearPCS

/-- Canonical transparent multilinear `PolyCommitScheme` over `MvPolynomial (Fin s) F`: commits to
multilinear polynomials (individual degree `≤ 1`) directly and checks degree and evaluation. -/
@[expose] noncomputable def directMultilinearPCS (F : Type) [CommRing F] (s : ℕ) :
    PolyCommitScheme (MvPolynomial (Fin s) F) Unit (Fin s → F) F (MvPolynomial (Fin s) F) Unit where
  eval p r := MvPolynomial.eval r p
  ValidPoly p := ∀ i : Fin s, p.degreeOf i ≤ 1
  commit p _ := p
  openEval p _ r := { value := MvPolynomial.eval r p, proof := () }
  verifyEval c r y _ :=
    open Classical in
    decide ((∀ i : Fin s, c.degreeOf i ≤ 1) ∧ MvPolynomial.eval r c = y)

/-- Boolean-hypercube table extracted from a multilinear polynomial `p`. -/
@[expose] noncomputable def tableOfPoly {F : Type} [CommRing F] {s : ℕ}
    (p : MvPolynomial (Fin s) F) (b : Fin s → Bool) : F :=
  MvPolynomial.eval (bitPoint (R := F) b) p

/-- Every polynomial of individual degree `≤ 1` in each coordinate equals the multilinear extension
of its Boolean-hypercube restriction `tableOfPoly p`. -/
theorem multilinearExtension_tableOfPoly_eq {F : Type} [CommRing F] {s : ℕ}
    {p : MvPolynomial (Fin s) F} (hdeg : ∀ i : Fin s, p.degreeOf i ≤ 1) :
    multilinearExtension (tableOfPoly p) = p := by
  induction s with
  | zero =>
    have hm : p = C (MvPolynomial.constantCoeff p) := MvPolynomial.eq_C_of_isEmpty p
    have hev : MvPolynomial.eval Fin.elim0 p = MvPolynomial.constantCoeff p := by
      conv_lhs => rw [hm]
      simp
    rw [hm, ← hev]
    simp [multilinearExtension, tableOfPoly, indicatorPoly]
  | succ s ih =>
    let q : Polynomial (MvPolynomial (Fin s) F) := MvPolynomial.finSuccEquiv F s p
    have hqdeg : q.natDegree ≤ 1 := by
      simpa [q, MvPolynomial.natDegree_finSuccEquiv] using hdeg 0
    have hqeq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 2)]
    let p₀ : MvPolynomial (Fin s) F := q.coeff 0
    let p₁ : MvPolynomial (Fin s) F := q.coeff 0 + q.coeff 1
    have hsplit : p = (1 - X 0) * MvPolynomial.rename Fin.succ p₀ +
        X 0 * MvPolynomial.rename Fin.succ p₁ := by
      have hren (f : MvPolynomial (Fin s) F) :
          MvPolynomial.finSuccEquiv F s (MvPolynomial.rename Fin.succ f) = Polynomial.C f := by
        induction f using MvPolynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial d c =>
          simp only [MvPolynomial.rename_monomial, MvPolynomial.finSuccEquiv_apply,
            MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.coe_comp,
            Function.comp_apply, Finsupp.prod_mapDomain_index_inj (Fin.succ_injective s),
            Fin.cases_succ, ← map_pow]
          rw [MvPolynomial.monomial_eq, map_mul]
          congr 1
          exact (map_prod Polynomial.C _ _).symm
      apply (MvPolynomial.finSuccEquiv F s).injective
      rw [map_add, map_mul, map_mul, map_sub, map_one, MvPolynomial.finSuccEquiv_X_zero,
        hren p₀, hren p₁]
      change q = _
      rw [hqeq]
      simp only [p₀, p₁, map_add]
      ring
    have hcoeff_deg (k : ℕ) (i : Fin s) : (q.coeff k).degreeOf i ≤ 1 :=
      (MvPolynomial.degreeOf_coeff_finSuccEquiv p i k).trans (hdeg i.succ)
    have hp₀_deg : ∀ i : Fin s, p₀.degreeOf i ≤ 1 := hcoeff_deg 0
    have hp₁_deg : ∀ i : Fin s, p₁.degreeOf i ≤ 1 := fun i =>
      (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (hcoeff_deg 0 i) (hcoeff_deg 1 i))
    have ht₀ : tableOfPoly p₀ = fun b => tableOfPoly p (Fin.cons false b) := by
      funext b
      simp only [tableOfPoly]
      conv_rhs => rw [hsplit]
      simp only [map_add, map_mul, map_sub, map_one, eval_X, MvPolynomial.eval_rename,
        bitPoint, bitVal, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul,
        zero_mul, add_zero]
      rfl
    have ht₁ : tableOfPoly p₁ = fun b => tableOfPoly p (Fin.cons true b) := by
      funext b
      simp only [tableOfPoly]
      conv_rhs => rw [hsplit]
      simp only [map_add, map_mul, map_sub, map_one, eval_X, MvPolynomial.eval_rename,
        bitPoint, bitVal, Fin.cons_zero, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
      rfl
    have hmle_split (g : (Fin (s + 1) → Bool) → F) :
        multilinearExtension g =
          (1 - X 0) * MvPolynomial.rename Fin.succ
            (multilinearExtension fun b => g (Fin.cons false b)) +
          X 0 * MvPolynomial.rename Fin.succ
            (multilinearExtension fun b => g (Fin.cons true b)) := by
      simp only [multilinearExtension, map_sum, map_mul, MvPolynomial.rename_C, Finset.mul_sum]
      conv_lhs =>
        rw [← (Fin.consEquiv fun _ : Fin (s + 1) => Bool).sum_comp, Fintype.sum_prod_type,
          Fintype.sum_bool, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_ <;>
        simp [indicatorPoly, Fin.prod_univ_succ, map_prod, apply_ite, Fin.consEquiv] <;> ring
    rw [hmle_split, ← ht₀, ← ht₁, ih hp₀_deg, ih hp₁_deg, ← hsplit]

/-- `directMultilinearPCS` satisfies `EvalComplete`. -/
theorem directMultilinearPCS_evalComplete (F : Type) [CommRing F] (s : ℕ) :
    (directMultilinearPCS F s).EvalComplete := by
  intro p _ r hp
  refine ⟨rfl, ?_⟩
  simp only [directMultilinearPCS, decide_eq_true_eq]
  exact ⟨hp, trivial⟩

/-- `directMultilinearPCS` satisfies `OpenValueCorrect`. -/
theorem directMultilinearPCS_openValueCorrect (F : Type) [CommRing F] (s : ℕ) :
    (directMultilinearPCS F s).OpenValueCorrect :=
  fun _ _ _ _ => rfl

/-- `directMultilinearPCS` satisfies `MultilinearExtractable` via `tableOfPoly`. -/
theorem directMultilinearPCS_extractable (F : Type) [CommRing F] (s : ℕ) :
    (directMultilinearPCS F s).MultilinearExtractable (tableOfPoly (F := F) (s := s)) := by
  intro c r y _ hv
  simp only [directMultilinearPCS, decide_eq_true_eq] at hv
  rw [← hv.2, multilinearExtension_tableOfPoly_eq hv.1]

/-- Key material for a Pedersen-style hiding multilinear vector commitment over an `F`-module `G`:
one generator per Boolean hypercube point `b : Fin s → Bool` plus a blinding base `blind`. -/
structure PedersenMultilinearKey (F G : Type) (s : ℕ) where
  /-- Hypercube basis generators `g_b ∈ G`. -/
  gens : (Fin s → Bool) → G
  /-- Blinding generator `h ∈ G`. -/
  blind : G

/-- Pedersen multilinear commitment `∑ b, w b • key.gens b + r • key.blind` to a hypercube table
`w : (Fin s → Bool) → F` with blinding scalar `r : F`. -/
@[expose] def pedersenMultilinearCommit {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {s : ℕ} (key : PedersenMultilinearKey F G s) (w : (Fin s → Bool) → F) (r : F) : G :=
  (∑ b : Fin s → Bool, w b • key.gens b) + r • key.blind

/-- A nontrivial discrete-logarithm relation among the generators of `key`: coefficients
`(coeffs, blindCoeff)` not all zero with `∑ b, coeffs b • key.gens b + blindCoeff • key.blind = 0`.
-/
@[expose] def IsMultilinearDLRelation {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {s : ℕ} (key : PedersenMultilinearKey F G s)
    (rel : ((Fin s → Bool) → F) × F) : Prop :=
  (rel.1 ≠ 0 ∨ rel.2 ≠ 0) ∧
    (∑ b : Fin s → Bool, rel.1 b • key.gens b) + rel.2 • key.blind = 0

/-- Pedersen multilinear `PolyCommitScheme` over `MvPolynomial (Fin s) F` with explicit opening
`(w, r)` (demonstrating exact `PerfectHiding` and binding reduction to `IsMultilinearDLRelation`
inside `PolyCommitScheme.commitmentBindingGame`). -/
@[expose] noncomputable def pedersenMultilinearPCS {F G : Type} [CommRing F] [AddCommGroup G]
    [Module F G] {s : ℕ} (key : PedersenMultilinearKey F G s) :
    PolyCommitScheme (MvPolynomial (Fin s) F) F (Fin s → F) F G (((Fin s → Bool) → F) × F) where
  eval p r := MvPolynomial.eval r p
  ValidPoly p := ∀ i : Fin s, p.degreeOf i ≤ 1
  commit p r := pedersenMultilinearCommit key (tableOfPoly p) r
  openEval p r z := { value := MvPolynomial.eval z p, proof := (tableOfPoly p, r) }
  verifyEval c z y π :=
    open Classical in
    decide (pedersenMultilinearCommit key π.1 π.2 = c ∧
      MvPolynomial.eval z (multilinearExtension π.1) = y)

/-- `pedersenMultilinearPCS` satisfies `EvalComplete`. -/
theorem pedersenMultilinearPCS_evalComplete {F G : Type} [CommRing F] [AddCommGroup G]
    [Module F G] {s : ℕ} (key : PedersenMultilinearKey F G s) :
    (pedersenMultilinearPCS key).EvalComplete := by
  intro p r z hp
  refine ⟨rfl, ?_⟩
  simp only [pedersenMultilinearPCS, decide_eq_true_eq]
  exact ⟨trivial, by rw [multilinearExtension_tableOfPoly_eq hp]⟩

/-- **Exact perfect hiding of Pedersen multilinear commitments**: whenever every generator
`key.gens b` lies in the `F`-span of `key.blind` (as in any prime-order cyclic group with
`key.blind ≠ 0`), sampling the blinding scalar `r` uniformly over `F` renders the commitment
distribution completely independent of the committed multilinear polynomial. -/
theorem pedersenMultilinearPCS_perfectHiding {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] {s : ℕ} (key : PedersenMultilinearKey F G s)
    (hspan : ∀ b : Fin s → Bool, ∃ α : F, key.gens b = α • key.blind) :
    (pedersenMultilinearPCS key).PerfectHiding (ProbComp.uniform F) := by
  choose α hα using hspan
  have hlaw (p : MvPolynomial (Fin s) F) :
      (ProbComp.eval (ProbComp.uniform F)).map ((pedersenMultilinearPCS key).commit p) =
        (PMF.uniformOfFintype F).map (fun r => r • key.blind) := by
    rw [ProbComp.eval_uniform]
    let shift : F := ∑ b : Fin s → Bool, tableOfPoly p b * α b
    have hcomm (r : F) :
        (pedersenMultilinearPCS key).commit p r = (r + shift) • key.blind := by
      simp only [pedersenMultilinearPCS, pedersenMultilinearCommit, hα, smul_smul,
        ← Finset.sum_smul, shift, add_smul, add_comm]
    relabel_uniform (Equiv.addRight shift) with r
    exact hcomm r
  intro p₁ p₂ _ _
  rw [hlaw p₁, hlaw p₂]

/-- Extract a candidate discrete-logarithm relation from a commitment collision for
`pedersenMultilinearPCS`. -/
@[expose] noncomputable def pedersenCollisionToDL {F : Type} [CommRing F] {s : ℕ}
    (col : PolyCommitScheme.CommitmentCollision (MvPolynomial (Fin s) F) F) :
    ((Fin s → Bool) → F) × F :=
  (fun b => tableOfPoly col.poly₁ b - tableOfPoly col.poly₂ b, col.rand₁ - col.rand₂)

/-- Every valid `CommitmentCollision` for `pedersenMultilinearPCS key` deterministically yields a
nontrivial discrete-logarithm relation `IsMultilinearDLRelation key`. -/
theorem isMultilinearDLRelation_of_collision {F G : Type} [CommRing F] [AddCommGroup G]
    [Module F G] {s : ℕ} (key : PedersenMultilinearKey F G s)
    {col : PolyCommitScheme.CommitmentCollision (MvPolynomial (Fin s) F) F}
    (hcol : (pedersenMultilinearPCS key).IsCommitmentCollision col) :
    IsMultilinearDLRelation key (pedersenCollisionToDL col) := by
  obtain ⟨hp₁, hp₂, hne, hcomm⟩ := hcol
  refine ⟨Or.inl fun hzero => hne ?_, ?_⟩
  · have htab : tableOfPoly col.poly₁ = tableOfPoly col.poly₂ := funext fun b =>
      sub_eq_zero.mp (congrFun hzero b)
    rw [← multilinearExtension_tableOfPoly_eq hp₁, ← multilinearExtension_tableOfPoly_eq hp₂, htab]
  · dsimp only [pedersenCollisionToDL]
    have hsum : (∑ b : Fin s → Bool,
          (tableOfPoly col.poly₁ b - tableOfPoly col.poly₂ b) • key.gens b) =
        (∑ b : Fin s → Bool, tableOfPoly col.poly₁ b • key.gens b) -
          (∑ b : Fin s → Bool, tableOfPoly col.poly₂ b • key.gens b) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ =>
        sub_smul (tableOfPoly col.poly₁ b) (tableOfPoly col.poly₂ b) (key.gens b)
    have hbl : (col.rand₁ - col.rand₂) • key.blind =
        col.rand₁ • key.blind - col.rand₂ • key.blind :=
      sub_smul col.rand₁ col.rand₂ key.blind
    have heq : (∑ b : Fin s → Bool, tableOfPoly col.poly₁ b • key.gens b) +
          col.rand₁ • key.blind =
        (∑ b : Fin s → Bool, tableOfPoly col.poly₂ b • key.gens b) +
          col.rand₂ • key.blind := hcomm
    rw [hsum, hbl]
    calc (∑ b : Fin s → Bool, tableOfPoly col.poly₁ b • key.gens b) -
            (∑ b : Fin s → Bool, tableOfPoly col.poly₂ b • key.gens b) +
            (col.rand₁ • key.blind - col.rand₂ • key.blind)
        = ((∑ b : Fin s → Bool, tableOfPoly col.poly₁ b • key.gens b) +
              col.rand₁ • key.blind) -
            ((∑ b : Fin s → Bool, tableOfPoly col.poly₂ b • key.gens b) +
              col.rand₂ • key.blind) := by abel
      _ = 0 := sub_eq_zero.mpr heq

/-- Concrete commitment-binding advantage bound for keyed `pedersenMultilinearPCS` families via
`PolyCommitScheme.succProbability_commitmentBindingGame_le`: breaking commitment binding is at most
as easy as finding a nontrivial discrete-logarithm relation `IsMultilinearDLRelation`. -/
theorem succProbability_pedersenMultilinear_commitmentBinding_le
    {Key F G : Type} [CommRing F] [AddCommGroup G] [DecidableEq G] [Module F G]
    {s : ℕ} (setup : PMF Key) (pub : Key → PedersenMultilinearKey F G s)
    [DecidableEq (MvPolynomial (Fin s) F)]
    [∀ pk : PedersenMultilinearKey F G s, DecidablePred (pedersenMultilinearPCS pk).ValidPoly]
    (adversary : PedersenMultilinearKey F G s →
      ProbComp (PolyCommitScheme.CommitmentCollision (MvPolynomial (Fin s) F) F)) :
    open Classical in
    (PolyCommitScheme.commitmentBindingGame setup pub
        (fun pk => pedersenMultilinearPCS pk) adversary).succProbability ≤
      (PolyCommitScheme.witnessGame setup pub
        (fun k rel => decide (IsMultilinearDLRelation (pub k) rel))
        (fun pk => pedersenCollisionToDL <$> adversary pk)).succProbability := by
  classical
  exact PolyCommitScheme.succProbability_commitmentBindingGame_le setup pub
    (fun pk => pedersenMultilinearPCS pk)
    (fun k rel => decide (IsMultilinearDLRelation (pub k) rel))
    (fun _ => pedersenCollisionToDL)
    (fun k _ col hcol => decide_eq_true (isMultilinearDLRelation_of_collision (pub k) hcol))
    adversary

end ConcreteMultilinearPCS

/-! ### Section 3: Generic Multilinear Witness-Oracle to PCS Compiler -/

section WitnessOracleToPCS

variable {F Rand Commit Proof Stmt : Type} [CommRing F] {s : ℕ} {bodySpec : Spec}

/-- Trailing round specification carrying the list of PCS evaluation openings. -/
abbrev pcsOpeningTailSpec (F Proof : Type) : Spec :=
  [.prover (List (PolyCommitScheme.Opening F Proof))
    (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))]

/-- Round specification for the PCS-compiled protocol: Round 0 replaces `mleOracleInterface F s`
with a full PCS commitment `c : Commit`, followed by `bodySpec`, followed by a final round carrying
the list of PCS evaluation openings for all Round-0 queries. -/
abbrev pcsCompiledSpec (Commit : Type) (bodySpec : Spec) (F Proof : Type) : Spec :=
  .prover Commit (OracleInterface.full Commit) :: (bodySpec ++ pcsOpeningTailSpec F Proof)

/-- Per-challenge round-by-round soundness error profile for `pcsCompiledSpec`, coinciding with
`ε` on `bodySpec` (the trailing opening round has no verifier challenges). -/
@[expose] def pcsCompiledRbrError (Commit : Type) (bodySpec : Spec) (F Proof : Type)
    (ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec) :
    PerChallenge (fun _ => ℝ≥0∞) (pcsCompiledSpec Commit bodySpec F Proof) :=
  PerChallenge.append bodySpec (pcsOpeningTailSpec F Proof) ε ()

@[simp, scoped grind =]
theorem sum_pcsCompiledRbrError (Commit : Type) (bodySpec : Spec) (F Proof : Type)
    (ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec) :
    PerChallenge.sum (pcsCompiledSpec Commit bodySpec F Proof)
        (pcsCompiledRbrError Commit bodySpec F Proof ε) =
      PerChallenge.sum bodySpec ε := by
  change PerChallenge.sum (bodySpec ++ pcsOpeningTailSpec F Proof)
    (PerChallenge.append bodySpec (pcsOpeningTailSpec F Proof) ε ()) = _
  rw [PerChallenge.sum_append]
  exact add_zero _

/-- Stateful verifier-decision interpreter replacing Round-0 `mleOracleInterface F s` queries with
sequential PCS opening checks against commitment `comm`. -/
private def interpretWithPCSOpenings
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (comm : Commit) {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α) :
    StateT (List (PolyCommitScheme.Opening F Proof) × Bool)
      (OracleComp (OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))) α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun e : Empty => e.elim)
      (fun q => match q with
        | .inl point => fun ⟨remOps, ok⟩ =>
          match remOps with
          | [] => pure ((0 : F), ([], false))
          | op :: rest => pure (op.value, (rest, ok && PCS.verifyEval comm point op.value op.proof))
        | .inr qBody => fun st => do
          let ans ← OracleComp.interpret
            (fun q' => OracleComp.query
              (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
              (.inr (.inr q')))
            (liftMsgLeft bodySpec (pcsOpeningTailSpec F Proof) qBody)
          return (ans, st)))
    p

/-- Pure `Id`-monad evaluation of a witness-oracle verifier decision against openings `ops` and body
transcript `τBody`. -/
private def evalWithPCSOpenings
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (comm : Commit) (τBody : Transcript bodySpec) {α : Type} :
    OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α →
    List (PolyCommitScheme.Opening F Proof) × Bool →
    α × (List (PolyCommitScheme.Opening F Proof) × Bool)
  | .pure a, st => (a, st)
  | .liftBind (.inl e) _, _ => e.elim
  | .liftBind (.inr (.inl point)) k, (remOps, ok) =>
    match remOps with
    | [] => evalWithPCSOpenings PCS comm τBody (k (0 : F)) ([], false)
    | op :: rest =>
      evalWithPCSOpenings PCS comm τBody (k op.value)
        (rest, ok && PCS.verifyEval comm point op.value op.proof)
  | .liftBind (.inr (.inr qBody)) k, st =>
    evalWithPCSOpenings PCS comm τBody (k (Transcript.answer bodySpec τBody qBody)) st

/-- Pure `Id`-monad evaluation of a witness-oracle verifier decision against an ideal witness `w`
and body transcript `τBody`, recording the exact list of Round-0 query points in order. -/
private noncomputable def collectWitnessQueries (w : (Fin s → Bool) → F)
    (τBody : Transcript bodySpec) {α : Type} :
    OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α →
    α × List (Fin s → F)
  | .pure a => (a, [])
  | .liftBind (.inl e) _ => e.elim
  | .liftBind (.inr (.inl point)) k =>
    let res := collectWitnessQueries w τBody (k (MvPolynomial.eval point (multilinearExtension w)))
    (res.1, point :: res.2)
  | .liftBind (.inr (.inr qBody)) k =>
    collectWitnessQueries w τBody (k (Transcript.answer bodySpec τBody qBody))

/-- Direct `Id`-monad evaluation of a witness-oracle verifier decision against `(w, τBody)`. -/
private noncomputable def evalWithIdealWitness (w : (Fin s → Bool) → F)
    (τBody : Transcript bodySpec) {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α) : α :=
  OracleComp.interpret (m := Id)
    (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
      (Transcript.answer (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
        (w, τBody)))
    p

private lemma evalWithPCSOpenings_ok_false
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (comm : Commit) (τBody : Transcript bodySpec) {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α)
    (remOps : List (PolyCommitScheme.Opening F Proof)) :
    (evalWithPCSOpenings PCS comm τBody p (remOps, false)).2.2 = false := by
  induction p generalizing remOps with
  | pure _ => rfl
  | liftBind q k ih =>
    rcases q with e | (point | qBody)
    · exact e.elim
    · cases remOps with
      | nil => exact ih (0 : F) []
      | cons op rest =>
        simpa only [evalWithPCSOpenings, Bool.false_and] using ih op.value rest
    · exact ih (Transcript.answer bodySpec τBody qBody) remOps

/-- **Modular soundness/extraction decomposition for `evalWithPCSOpenings`**: if every PCS check
succeeds (`ok = true`), then either the decision produces the exact same result as running against
the ideal witness `w`, or some opening in `ops` breaks PCS evaluation consistency against `w`. -/
private theorem evalWithPCSOpenings_eq_ideal_or_break
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (comm : Commit) (w : (Fin s → Bool) → F) (τBody : Transcript bodySpec) {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α)
    (ops : List (PolyCommitScheme.Opening F Proof))
    (hok : (evalWithPCSOpenings PCS comm τBody p (ops, true)).2.2 = true) :
    (evalWithPCSOpenings PCS comm τBody p (ops, true)).1 = evalWithIdealWitness w τBody p ∨
      ∃ point op, op ∈ ops ∧ PCS.verifyEval comm point op.value op.proof = true ∧
        op.value ≠ MvPolynomial.eval point (multilinearExtension w) := by
  induction p generalizing ops with
  | pure a => exact Or.inl rfl
  | liftBind q k ih =>
    rcases q with e | (point | qBody)
    · exact e.elim
    · cases ops with
      | nil =>
        have hf := evalWithPCSOpenings_ok_false PCS comm τBody (k (0 : F)) []
        simp only [evalWithPCSOpenings] at hok
        exact absurd (hf.symm.trans hok) Bool.false_ne_true
      | cons op rest =>
        simp only [evalWithPCSOpenings, Bool.true_and] at hok ⊢
        cases hv : PCS.verifyEval comm point op.value op.proof with
        | false =>
          rw [hv] at hok
          exact absurd ((evalWithPCSOpenings_ok_false PCS comm τBody (k op.value) rest).symm.trans
            hok) Bool.false_ne_true
        | true =>
          rw [hv] at hok
          by_cases hval : op.value = MvPolynomial.eval point (multilinearExtension w)
          · rcases ih op.value rest hok with heq | ⟨pt, op', hmem, hvp, hne⟩
            · left
              change (evalWithPCSOpenings PCS comm τBody (k op.value) (rest, true)).1 =
                evalWithIdealWitness w τBody
                  (k (MvPolynomial.eval point (multilinearExtension w)))
              rwa [← hval]
            · exact Or.inr ⟨pt, op', List.mem_cons_of_mem _ hmem, hvp, hne⟩
          · exact Or.inr ⟨point, op, List.mem_cons_self, hv, hval⟩
    · exact ih (Transcript.answer bodySpec τBody qBody) ops hok

/-- Honest PCS openings reproduce the ideal witness evaluation with all checks passing. -/
private theorem evalWithPCSOpenings_honest
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p) (hComp : PCS.EvalComplete)
    (w : (Fin s → Bool) → F) (hValid : PCS.ValidPoly (multilinearExtension w)) (rand : Rand)
    (τBody : Transcript bodySpec) {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α)
    (restOps : List (PolyCommitScheme.Opening F Proof)) :
    evalWithPCSOpenings PCS (PCS.commit (multilinearExtension w) rand) τBody p
        ((collectWitnessQueries w τBody p).2.map
            (PCS.openEval (multilinearExtension w) rand) ++ restOps, true) =
      (evalWithIdealWitness w τBody p, (restOps, true)) := by
  induction p generalizing restOps with
  | pure a => rfl
  | liftBind q k ih =>
    rcases q with e | (point | qBody)
    · exact e.elim
    · have hop := hComp (multilinearExtension w) rand point hValid
      have hval : (PCS.openEval (multilinearExtension w) rand point).value =
          MvPolynomial.eval point (multilinearExtension w) := hop.1.trans (hEval _ _)
      change evalWithPCSOpenings PCS (PCS.commit (multilinearExtension w) rand) τBody
          (k (PCS.openEval (multilinearExtension w) rand point).value)
          ((collectWitnessQueries w τBody
              (k (MvPolynomial.eval point (multilinearExtension w)))).2.map
              (PCS.openEval (multilinearExtension w) rand) ++ restOps,
            true && PCS.verifyEval (PCS.commit (multilinearExtension w) rand) point
              (PCS.openEval (multilinearExtension w) rand point).value
              (PCS.openEval (multilinearExtension w) rand point).proof) =
        (evalWithIdealWitness w τBody (k (MvPolynomial.eval point (multilinearExtension w))),
          (restOps, true))
      rw [hop.2, hval, Bool.true_and]
      exact ih (MvPolynomial.eval point (multilinearExtension w)) restOps
    · exact ih (Transcript.answer bodySpec τBody qBody) restOps

private lemma liftMsgLeft_answer (s₁ s₂ : Spec) (τ₁ : Transcript s₁) (τ₂ : Transcript s₂)
    (q : MsgQuery s₁) :
    OracleComp.interpret (m := Id) (Transcript.answer (s₁ ++ s₂) (Transcript.append s₁ s₂ τ₁ τ₂))
        (liftMsgLeft s₁ s₂ q) =
      Transcript.answer s₁ τ₁ q := by
  induction s₁ with
  | nil => exact q.elim
  | cons r s₁ ih =>
    cases r with
    | prover M I =>
      cases q with
      | inl q₀ => rfl
      | inr q' =>
        simp only [liftMsgLeft, OracleComp.interpret_interpret]
        exact ih τ₁.2 q'
    | verifier C =>
      simp only [liftMsgLeft, OracleComp.interpret_interpret]
      exact ih τ₁.2 q

private lemma liftMsgRight_answer (s₁ s₂ : Spec) (τ₁ : Transcript s₁) (τ₂ : Transcript s₂)
    (q : MsgQuery s₂) :
    OracleComp.interpret (m := Id) (Transcript.answer (s₁ ++ s₂) (Transcript.append s₁ s₂ τ₁ τ₂))
        (liftMsgRight s₁ s₂ q) =
      Transcript.answer s₂ τ₂ q := by
  induction s₁ with
  | nil => rfl
  | cons r s₁ ih =>
    cases r with
    | prover M I =>
      simp only [liftMsgRight, OracleComp.interpret_interpret]
      exact ih τ₁.2
    | verifier C =>
      simp only [liftMsgRight, OracleComp.interpret_interpret]
      exact ih τ₁.2

private lemma interpret_interpretWithPCSOpenings
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (comm : Commit) (τBody : Transcript bodySpec)
    (ops : List (PolyCommitScheme.Opening F Proof)) {α : Type}
    (p : OracleComp (OracleSpec.empty ⊕ₒ
      msgSpec (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)) α)
    (st : List (PolyCommitScheme.Opening F Proof) × Bool) :
    OracleComp.interpret (m := Id)
        (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
          (Transcript.answer (pcsCompiledSpec Commit bodySpec F Proof)
            (comm, Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()))))
        ((interpretWithPCSOpenings PCS comm p).run st) =
      evalWithPCSOpenings PCS comm τBody p st := by
  induction p generalizing st with
  | pure a => rfl
  | liftBind q k ih =>
    rcases q with e | (point | qBody)
    · exact e.elim
    · rcases st with ⟨remOps, ok⟩
      cases remOps with
      | nil =>
        change OracleComp.interpret (m := Id) _
          ((interpretWithPCSOpenings PCS comm (k (0 : F))).run ([], false)) = _
        exact ih (0 : F) ([], false)
      | cons op rest =>
        change OracleComp.interpret (m := Id) _
          ((interpretWithPCSOpenings PCS comm (k op.value)).run
            (rest, ok && PCS.verifyEval comm point op.value op.proof)) = _
        exact ih op.value (rest, ok && PCS.verifyEval comm point op.value op.proof)
    · have hans : OracleComp.interpret (m := Id)
          (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
            (Transcript.answer (pcsCompiledSpec Commit bodySpec F Proof)
              (comm, Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()))))
          (OracleComp.interpret
            (fun q' => OracleComp.query
              (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
              (.inr (.inr q')))
            (liftMsgLeft bodySpec (pcsOpeningTailSpec F Proof) qBody)) =
          Transcript.answer bodySpec τBody qBody := by
        rw [OracleComp.interpret_interpret]
        exact liftMsgLeft_answer bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()) qBody
      have hstep : (interpretWithPCSOpenings PCS comm
            (.liftBind (.inr (.inr qBody)) k)).run st =
          (OracleComp.interpret
            (fun q' => OracleComp.query
              (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
              (.inr (.inr q')))
            (liftMsgLeft bodySpec (pcsOpeningTailSpec F Proof) qBody)) >>= fun ans =>
            (interpretWithPCSOpenings PCS comm (k ans)).run st := by
        change (do
            let p ← (do
              let ans ← OracleComp.interpret
                (fun q' => OracleComp.query
                  (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
                  (.inr (.inr q')))
                (liftMsgLeft bodySpec (pcsOpeningTailSpec F Proof) qBody)
              pure (ans, st))
            (interpretWithPCSOpenings PCS comm (k p.1)).run p.2) = _
        simp only [bind_assoc, pure_bind]
      rw [hstep, OracleComp.interpret_bind (m := Id), hans]
      exact ih (Transcript.answer bodySpec τBody qBody) st

/-- **Compiled PCS verifier** for any witness-oracle verifier `V` whose Round 0 is
`.prover ((Fin s → Bool) → F) (mleOracleInterface F s)`: reads commitment `comm` from Round 0 and
opening list `ops` from the trailing round, intercepts every Round-0 witness evaluation query in
`V.decide` with `PCS.verifyEval comm`, and accepts iff all checks pass and `V.decide` accepts. -/
def compileWitnessOracleVerifier
    (V : Verifier OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec) Stmt Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof) :
    Verifier OracleSpec.empty (pcsCompiledSpec Commit bodySpec F Proof) Stmt Unit where
  samplers := PerChallenge.append bodySpec (pcsOpeningTailSpec F Proof) V.samplers ()
  decide x c := do
    let comm ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
      (.inr (.inl ()))
    let ops ← OracleComp.interpret
      (fun q' => OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
        (.inr (.inr q')))
      (liftMsgRight bodySpec (pcsOpeningTailSpec F Proof) (.inl ()))
    let cBody := (PerChallenge.split bodySpec (pcsOpeningTailSpec F Proof) c).1
    let (out, (_, ok)) ← (interpretWithPCSOpenings PCS comm (V.decide x cBody)).run (ops, true)
    return if ok then out else none

/-- Challenge samplers of `compileWitnessOracleVerifier` match `V.samplers` extended across the
trailing opening round. -/
@[simp, scoped grind =]
theorem compileWitnessOracleVerifier_samplers
    (V : Verifier OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec) Stmt Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof) :
    (compileWitnessOracleVerifier V PCS).samplers =
      PerChallenge.append bodySpec (pcsOpeningTailSpec F Proof) V.samplers () := by
  rfl

omit [CommRing F] in
private lemma split_challenges_append_trailing (τBody : Transcript bodySpec)
    (ops : List (PolyCommitScheme.Opening F Proof)) :
    (PerChallenge.split bodySpec (pcsOpeningTailSpec F Proof)
      (Transcript.challenges (bodySpec ++ pcsOpeningTailSpec F Proof)
        (Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ())))).1 =
      Transcript.challenges bodySpec τBody := by
  induction bodySpec with
  | nil => rfl
  | cons r s' ih =>
    cases r with
    | prover M I => exact ih τBody.2
    | verifier C =>
      dsimp only [Transcript.append, Transcript.challenges, PerChallenge.split]
      exact congrArg (τBody.1, ·) (ih τBody.2)

private lemma outputOn_compileWitnessOracleVerifier
    (V : Verifier OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec) Stmt Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (x : Stmt) (comm : Commit) (τBody : Transcript bodySpec)
    (ops : List (PolyCommitScheme.Opening F Proof)) :
    (compileWitnessOracleVerifier V PCS).outputOn x
        (comm, Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ())) =
      let res := evalWithPCSOpenings PCS comm τBody
        (V.decide x (Transcript.challenges bodySpec τBody)) (ops, true)
      if res.2.2 then res.1 else none := by
  change OracleComp.interpret (m := Id) _ ((compileWitnessOracleVerifier V PCS).decide x _) = _
  simp only [compileWitnessOracleVerifier]
  refine (OracleComp.interpret_bind (m := Id) _ _ _).trans ?_
  have hcomm : OracleComp.interpret (m := Id)
      (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
        (Transcript.answer (pcsCompiledSpec Commit bodySpec F Proof)
          (comm, Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()))))
      (OracleComp.query
        (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
        (.inr (.inl ()))) = comm := rfl
  have hops : OracleComp.interpret (m := Id)
      (OracleComp.sumHandler (m := Id) (fun e : Empty => e.elim)
        (Transcript.answer (pcsCompiledSpec Commit bodySpec F Proof)
          (comm, Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()))))
      (OracleComp.interpret
        (fun q' => OracleComp.query
          (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsCompiledSpec Commit bodySpec F Proof))
          (.inr (.inr q')))
        (liftMsgRight bodySpec (pcsOpeningTailSpec F Proof) (.inl ()))) = ops := by
    rw [OracleComp.interpret_interpret]
    exact liftMsgRight_answer bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()) (.inl ())
  have hch : (PerChallenge.split bodySpec (pcsOpeningTailSpec F Proof)
      (Transcript.challenges (pcsCompiledSpec Commit bodySpec F Proof)
        (comm, Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ())))).1 =
      Transcript.challenges bodySpec τBody :=
    split_challenges_append_trailing τBody ops
  rw [hcomm]
  refine (OracleComp.interpret_bind (m := Id) _ _ _).trans ?_
  rw [hops]
  refine (OracleComp.interpret_bind (m := Id) _ _ _).trans ?_
  rw [hch, interpret_interpretWithPCSOpenings]
  rfl

/-- Map the leaf value of a `ProverStrategy` without altering any prover message or randomness. -/
private def mapStrategyLeaf {m : Type → Type} [Monad m] {α β : Type} :
    (spec : Spec) → (α → β) → ProverStrategy m spec α → ProverStrategy m spec β
  | [], f, a => f a
  | .prover M _ :: spec, f, st =>
    let st : m (M × ProverStrategy m spec α) := st
    show m (M × ProverStrategy m spec β) from do
      let (msg, st') ← st
      return (msg, mapStrategyLeaf spec f st')
  | .verifier C :: spec, f, st =>
    let st : C → m (ProverStrategy m spec α) := st
    show C → m (ProverStrategy m spec β) from fun c => do
      let st' ← st c
      return mapStrategyLeaf spec f st'

/-- Augment any `ProverStrategy` over `spec` to record its own transcript alongside its leaf value,
without changing any prover message or distribution. -/
private def recordStrategyTranscript {m : Type → Type} [Monad m] {α : Type} :
    (spec : Spec) → ProverStrategy m spec α → ProverStrategy m spec (Transcript spec × α)
  | [], a => ((), a)
  | .prover M I :: spec, st =>
    let st : m (M × ProverStrategy m spec α) := st
    show m (M × ProverStrategy m spec (Transcript (.prover M I :: spec) × α)) from do
      let (msg, st') ← st
      return (msg, mapStrategyLeaf spec (fun (τ, a) => ((msg, τ), a))
        (recordStrategyTranscript spec st'))
  | .verifier C :: spec, st =>
    let st : C → m (ProverStrategy m spec α) := st
    show C → m (ProverStrategy m spec (Transcript (.verifier C :: spec) × α)) from fun c => do
      let st' ← st c
      return mapStrategyLeaf spec (fun (τ, a) => ((c, τ), a))
        (recordStrategyTranscript spec st')

private lemma plainLaw_runStrategy_mapStrategyLeaf {α β : Type} :
    ∀ (spec : Spec) (smp : PerChallenge ProbComp spec) (f : α → β)
      (st : ProverStrategy (ProbOracleComp OracleSpec.empty) spec α),
      plainLaw (runStrategy spec smp (mapStrategyLeaf spec f st)) =
        (plainLaw (runStrategy spec smp st)).map fun (τ, a) => (τ, f a)
  | [], _, _, _ => by simp [mapStrategyLeaf, runStrategy, plainLaw_pure]
  | .prover _ _ :: spec, smp, f, st => by
    simp only [mapStrategyLeaf, runStrategy, plainLaw_bind, plainLaw_pure, PMF.map_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind (plainLaw st)) (funext fun ⟨msg, st'⟩ => ?_)
    simp only [PMF.pure_bind, plainLaw_runStrategy_mapStrategyLeaf spec smp f st', PMF.bind_map,
      PMF.pure_map, Function.comp_def]
  | .verifier _ :: spec, smp, f, st => by
    simp only [mapStrategyLeaf, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
      PMF.map_bind]
    refine congrArg (PMF.bind (ProbComp.eval smp.1)) (funext fun c => ?_)
    simp only [PMF.bind_bind]
    refine congrArg (PMF.bind (plainLaw (st c))) (funext fun st' => ?_)
    simp only [PMF.pure_bind, plainLaw_runStrategy_mapStrategyLeaf spec smp.2 f st', PMF.bind_map,
      PMF.pure_map, Function.comp_def]

private lemma plainLaw_runStrategy_recordStrategyTranscript {α : Type} :
    ∀ (spec : Spec) (smp : PerChallenge ProbComp spec)
      (st : ProverStrategy (ProbOracleComp OracleSpec.empty) spec α),
      plainLaw (runStrategy spec smp (recordStrategyTranscript spec st)) =
        (plainLaw (runStrategy spec smp st)).map fun (τ, a) => (τ, (τ, a))
  | [], _, _ => by simp [recordStrategyTranscript, runStrategy, plainLaw_pure]
  | .prover _ _ :: spec, smp, st => by
    simp only [recordStrategyTranscript, runStrategy, plainLaw_bind, plainLaw_pure, PMF.map_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind (plainLaw st)) (funext fun ⟨msg, st'⟩ => ?_)
    simp only [PMF.pure_bind, plainLaw_runStrategy_mapStrategyLeaf,
      plainLaw_runStrategy_recordStrategyTranscript spec smp st', PMF.map_comp, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
  | .verifier _ :: spec, smp, st => by
    simp only [recordStrategyTranscript, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
      PMF.map_bind]
    refine congrArg (PMF.bind (ProbComp.eval smp.1)) (funext fun c => ?_)
    simp only [PMF.bind_bind]
    refine congrArg (PMF.bind (plainLaw (st c))) (funext fun st' => ?_)
    simp only [PMF.pure_bind, plainLaw_runStrategy_mapStrategyLeaf,
      plainLaw_runStrategy_recordStrategyTranscript spec smp.2 st', PMF.map_comp, PMF.bind_map,
      PMF.pure_map, Function.comp_def]

/-- **Compiled PCS interactive reduction**: wraps any witness-oracle reduction `R` with Round-0
`mleOracleInterface F s`, sampling commitment randomness from `randSampler`, committing to
`multilinearExtension w` in Round 0, running `R`'s body strategy, and opening every queried
evaluation point in the trailing round. -/
noncomputable def compileWitnessOracleReduction
    (R : Reduction OracleSpec.empty OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
      Stmt ((Fin s → Bool) → F) Unit Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (pcsCompiledSpec Commit bodySpec F Proof)
      Stmt ((Fin s → Bool) → F) Unit Unit where
  prover x w :=
    pure (show ProbOracleComp OracleSpec.empty
        (Commit × ProverStrategy (ProbOracleComp OracleSpec.empty)
          (bodySpec ++ pcsOpeningTailSpec F Proof) (Unit × Unit)) from do
      let rand ← ProbOracleComp.sample randSampler
      let st₀ ← R.prover x w
      let (w₀, stBody) ← st₀
      let comm := PCS.commit (multilinearExtension w₀) rand
      let stComp ← ProverStrategy.append bodySpec (pcsOpeningTailSpec F Proof)
        (recordStrategyTranscript bodySpec stBody)
        fun (τBody, out) =>
          let qs := (collectWitnessQueries w₀ τBody
            (R.verifier.decide x (Transcript.challenges bodySpec τBody))).2
          let ops := qs.map (PCS.openEval (multilinearExtension w₀) rand)
          pure (show ProbOracleComp OracleSpec.empty
              (List (PolyCommitScheme.Opening F Proof) × (Unit × Unit)) from pure (ops, out))
      return (comm, stComp))
  verifier := compileWitnessOracleVerifier R.verifier PCS

/-- The verifier of `compileWitnessOracleReduction R PCS randSampler` is
`compileWitnessOracleVerifier R.verifier PCS`, independent of `randSampler`. -/
@[simp, scoped grind =]
theorem compileWitnessOracleReduction_verifier
    (R : Reduction OracleSpec.empty OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
      Stmt ((Fin s → Bool) → F) Unit Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    (compileWitnessOracleReduction R PCS randSampler).verifier =
      compileWitnessOracleVerifier R.verifier PCS := by
  rfl

/-- **Completeness of PCS compilation**: compiling any perfectly complete witness-oracle reduction
`R` with an `EvalComplete` multilinear `PolyCommitScheme` and any randomness sampler `randSampler`
yields a perfectly complete interactive reduction (`0` error). -/
theorem compileWitnessOracle_complete
    (R : Reduction OracleSpec.empty OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
      Stmt ((Fin s → Bool) → F) Unit Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p)
    (hComp : PCS.EvalComplete)
    (hValid : ∀ w : (Fin s → Bool) → F, PCS.ValidPoly (multilinearExtension w))
    {rel : Stmt → ((Fin s → Bool) → F) → Prop}
    (hR : R.Complete World.plain rel Accept 0) :
    (compileWitnessOracleReduction R PCS randSampler).Complete World.plain rel Accept 0 := by
  intro x w hxw
  have hR0 := hR x w hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hR0 ⊢
  simp only [compileWitnessOracleReduction, compileWitnessOracleVerifier_samplers, runStrategy,
    plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind, PMF.bind_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rand => ?_
  let mkCompiled :
      (((Fin s → Bool) → F) × Transcript bodySpec) × (Unit × Unit) →
        Transcript (pcsCompiledSpec Commit bodySpec F Proof) × (Unit × Unit) :=
    fun ((w₀, τBody), out) =>
      let qs := (collectWitnessQueries w₀ τBody
        (R.verifier.decide x (Transcript.challenges bodySpec τBody))).2
      let ops := qs.map (PCS.openEval (multilinearExtension w₀) rand)
      ((PCS.commit (multilinearExtension w₀) rand,
        Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ())), out)
  have hlaw :
      (plainLaw (R.prover x w)).bind (fun st₀ =>
        (plainLaw st₀).bind fun p₀ =>
          (plainLaw (ProverStrategy.append bodySpec (pcsOpeningTailSpec F Proof)
              (recordStrategyTranscript bodySpec p₀.2)
              (fun (τBody, out) =>
                let qs := (collectWitnessQueries p₀.1 τBody
                  (R.verifier.decide x (Transcript.challenges bodySpec τBody))).2
                let ops := qs.map (PCS.openEval (multilinearExtension p₀.1) rand)
                pure (show ProbOracleComp OracleSpec.empty
                  (List (PolyCommitScheme.Opening F Proof) × (Unit × Unit)) from
                    pure (ops, out))))).bind
            fun stComp =>
              (plainLaw (runStrategy (bodySpec ++ pcsOpeningTailSpec F Proof)
                (PerChallenge.append bodySpec (pcsOpeningTailSpec F Proof) R.verifier.samplers ())
                stComp)).bind fun p =>
                PMF.pure ((PCS.commit (multilinearExtension p₀.1) rand, p.1), p.2)) =
      (plainLaw (R.prover x w >>= runStrategy
        (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec)
        R.verifier.samplers)).map mkCompiled := by
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, PMF.map_bind]
    refine congrArg (PMF.bind (plainLaw (R.prover x w))) (funext fun st₀ => ?_)
    refine congrArg (PMF.bind (plainLaw st₀)) (funext fun ⟨w₀, stBody⟩ => ?_)
    have happ := plainLaw_run_append (s₁ := bodySpec) (s₂ := pcsOpeningTailSpec F Proof)
      R.verifier.samplers () (recordStrategyTranscript bodySpec stBody)
      (fun (τBody, out) =>
        let qs := (collectWitnessQueries w₀ τBody
          (R.verifier.decide x (Transcript.challenges bodySpec τBody))).2
        let ops := qs.map (PCS.openEval (multilinearExtension w₀) rand)
        pure (show ProbOracleComp OracleSpec.empty
          (List (PolyCommitScheme.Opening F Proof) × (Unit × Unit)) from pure (ops, out)))
    rw [plainLaw_bind] at happ
    rw [← PMF.bind_bind, happ, plainLaw_runStrategy_recordStrategyTranscript, PMF.bind_map,
      PMF.bind_bind]
    refine congrArg (PMF.bind (plainLaw (runStrategy bodySpec R.verifier.samplers stBody)))
      (funext fun ⟨τBody, out⟩ => ?_)
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind, PMF.pure_map,
      Function.comp_def, mkCompiled]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) hR0
  rintro ⟨⟨w₀, τBody⟩, out⟩ hfail ⟨hout, _⟩
  apply hfail
  refine ⟨?_, trivial⟩
  change (compileWitnessOracleVerifier R.verifier PCS).outputOn x
    (PCS.commit (multilinearExtension w₀) rand,
      Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (_, ())) = some out.1
  rw [outputOn_compileWitnessOracleVerifier]
  have hhon := evalWithPCSOpenings_honest PCS hEval hComp w₀ (hValid w₀) rand τBody
    (R.verifier.decide x (Transcript.challenges bodySpec τBody)) []
  rw [List.append_nil] at hhon
  rw [hhon]
  exact hout

/-- Pull back a state predicate on `Prefix bodySpec` across the trailing PCS opening round. -/
private def liftPrefixState (Commit : Type) (F Proof : Type) :
    (spec : Spec) → (Prefix spec → Prop) →
      Prefix (spec ++ [.prover (List (PolyCommitScheme.Opening F Proof))
        (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))]) → Prop
  | [], S, none => S ()
  | [], S, some (_, ()) => S ()
  | .prover _ _ :: _, S, none => S none
  | .prover _ _ :: spec, S, some (m, p) =>
    liftPrefixState Commit F Proof spec (fun q => S (some (m, q))) p
  | .verifier _ :: _, S, none => S none
  | .verifier _ :: spec, S, some (c, p) =>
    liftPrefixState Commit F Proof spec (fun q => S (some (c, q))) p

private lemma liftPrefixState_empty (Commit F Proof : Type) :
    ∀ (spec : Spec) (S : Prefix spec → Prop),
      liftPrefixState Commit F Proof spec S
        (Prefix.empty (spec ++ [.prover (List (PolyCommitScheme.Opening F Proof))
          (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))])) ↔
        S (Prefix.empty spec)
  | [], _ => Iff.rfl
  | .prover _ _ :: _, _ => Iff.rfl
  | .verifier _ :: _, _ => Iff.rfl

private lemma rbrFrom_liftTrailingOpening (Commit F Proof : Type) :
    ∀ (spec : Spec) (smp : PerChallenge ProbComp spec) (ε : PerChallenge (fun _ => ℝ≥0∞) spec)
      (S : Prefix spec → Prop) (wins : Transcript spec → Prop)
      (wins' : Transcript (spec ++ [.prover (List (PolyCommitScheme.Opening F Proof))
        (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))]) → Prop),
      (∀ τ ops, wins' (Transcript.append spec _ τ (ops, ())) → wins τ) →
      RbrFrom spec smp ε S wins →
      RbrFrom (spec ++ [.prover (List (PolyCommitScheme.Opening F Proof))
        (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))])
        (PerChallenge.append spec _ smp ()) (PerChallenge.append spec _ ε ())
        (liftPrefixState Commit F Proof spec S) wins'
  | [], _, _, _, _, _, hw, h =>
    ⟨fun hS _ => hS, fun ops hS hw' => h hS (hw () ops hw')⟩
  | .prover _ _ :: spec, smp, ε, S, wins, wins', hw, h =>
    ⟨fun hS m => (liftPrefixState_empty Commit F Proof spec (fun q => S (some (m, q)))).not.mpr
        (h.1 hS m),
      fun m => rbrFrom_liftTrailingOpening Commit F Proof spec smp ε (fun q => S (some (m, q)))
        (fun τ => wins (m, τ)) (fun τ' => wins' (m, τ')) (fun τ ops hw' => hw (m, τ) ops hw')
        (h.2 m)⟩
  | .verifier _ :: spec, smp, ε, S, wins, wins', hw, h =>
    ⟨fun hS => by
        change (ProbComp.eval smp.1).toOuterMeasure
          {c | liftPrefixState Commit F Proof spec (fun q => S (some (c, q)))
            (Prefix.empty (spec ++ [.prover (List (PolyCommitScheme.Opening F Proof))
              (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))]))} ≤ ε.1
        have hset : {c | liftPrefixState Commit F Proof spec (fun q => S (some (c, q)))
              (Prefix.empty (spec ++ [.prover (List (PolyCommitScheme.Opening F Proof))
                (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))]))} =
            {c | S (some (c, Prefix.empty spec))} :=
          Set.ext fun c => liftPrefixState_empty Commit F Proof spec (fun q => S (some (c, q)))
        rw [hset]
        exact h.1 hS,
      fun c => rbrFrom_liftTrailingOpening Commit F Proof spec smp.2 ε.2 (fun q => S (some (c, q)))
        (fun τ => wins (c, τ)) (fun τ' => wins' (c, τ')) (fun τ ops hw' => hw (c, τ) ops hw')
        (h.2 c)⟩

/-- **Round-by-round straight-line knowledge soundness of PCS compilation**: for any verifier `V`
that is round-by-round knowledge sound with Round-0 witness extractor `fun _ τ _ => τ.1`, compiling
`V` with an extractable multilinear PCS (`PCS.MultilinearExtractable extract`) yields a
round-by-round knowledge-sound verifier with extractor `fun _ τ _ => extract τ.1` and **identical**
per-challenge error profile `pcsCompiledRbrError`. -/
theorem compileWitnessOracle_rbrKnowledgeSound
    (V : Verifier OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec) Stmt Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    {rel : Stmt → ((Fin s → Bool) → F) → Prop}
    {ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec}
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract)
    (hRbr : V.RbrKnowledgeSound rel Accept (fun _ τ _ => τ.1) ε) :
    (compileWitnessOracleVerifier V PCS).RbrKnowledgeSound rel Accept
      (fun _ τ _ => extract τ.1) (pcsCompiledRbrError Commit bodySpec F Proof ε) := by
  obtain ⟨S, hinit, hround⟩ := hRbr
  refine ⟨fun x p => match p with
      | none => False
      | some (comm, pb) =>
        liftPrefixState Commit F Proof bodySpec (fun q => S x (some (extract comm, q))) pb,
    fun _ => not_false, fun x => ⟨fun _ comm =>
      (liftPrefixState_empty Commit F Proof bodySpec _).not.mpr
        ((hround x).1 (hinit x) (extract comm)), fun comm => ?_⟩⟩
  rw [compileWitnessOracleVerifier_samplers, pcsCompiledRbrError]
  refine rbrFrom_liftTrailingOpening Commit F Proof bodySpec V.samplers ε
    (fun q => S x (some (extract comm, q))) _ _ ?_ ((hround x).2 (extract comm))
  rintro τBody ops ⟨_, _, hout, _, hnot⟩
  rw [outputOn_compileWitnessOracleVerifier] at hout
  dsimp only at hout
  split_ifs at hout with hok
  rcases evalWithPCSOpenings_eq_ideal_or_break PCS comm (extract comm) τBody
      (V.decide x (Transcript.challenges bodySpec τBody)) ops hok with heq | ⟨pt, op, _, hv, hne⟩
  · refine ⟨(), (), ?_, trivial, hnot⟩
    change evalWithIdealWitness (extract comm) τBody
      (V.decide x (Transcript.challenges bodySpec τBody)) = some ()
    exact heq.symm.trans hout
  · exact absurd (hExt comm pt op.value op.proof hv) hne

/-- Event that a transcript of `pcsCompiledSpec` contains a PCS opening verifying against commitment
`τ.1` whose claimed evaluation disagrees with `multilinearExtension (extract τ.1)`. -/
@[expose] def HasPCSExtractionBreak
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (extract : Commit → (Fin s → Bool) → F)
    (τ : Transcript (pcsCompiledSpec Commit bodySpec F Proof)) : Prop :=
  let (_, (ops, _)) := Transcript.split bodySpec (pcsOpeningTailSpec F Proof) τ.2
  ∃ point op, op ∈ ops ∧ PCS.verifyEval τ.1 point op.value op.proof = true ∧
    op.value ≠ MvPolynomial.eval point (multilinearExtension (extract τ.1))

omit [CommRing F] in
private lemma split_append_trailing (τBody : Transcript bodySpec)
    (ops : List (PolyCommitScheme.Opening F Proof)) :
    Transcript.split bodySpec
      [.prover (List (PolyCommitScheme.Opening F Proof))
        (OracleInterface.full (List (PolyCommitScheme.Opening F Proof)))]
      (Transcript.append bodySpec _ τBody (ops, ())) = (τBody, (ops, ())) := by
  induction bodySpec with
  | nil => rfl
  | cons r s' ih =>
    simp only [Transcript.append, Transcript.split, ih τBody.2]

/-- **Modular computational knowledge-soundness decomposition**: for an *arbitrary*
`PolyCommitScheme` (without assuming unconditional extractability) and any extractor
`extract : Commit → (Fin s → Bool) → F`, the probability that a cheating prover convinces
`compileWitnessOracleVerifier V PCS` while `extract τ.1` fails `rel x` is bounded by the underlying
IOP's `PerChallenge.sum bodySpec ε` plus the probability of triggering a PCS extraction break
`HasPCSExtractionBreak PCS extract`. -/
theorem compileWitnessOracle_knowledgeSound_or_break
    (V : Verifier OracleSpec.empty
      (.prover ((Fin s → Bool) → F) (mleOracleInterface F s) :: bodySpec) Stmt Unit)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    {rel : Stmt → ((Fin s → Bool) → F) → Prop}
    {ε : PerChallenge (fun _ => ℝ≥0∞) bodySpec}
    (extract : Commit → (Fin s → Bool) → F)
    (hRbr : V.RbrKnowledgeSound rel Accept (fun _ τ _ => τ.1) ε)
    (x : Stmt)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (pcsCompiledSpec Commit bodySpec F Proof) Unit)) :
    (World.plain.eval ((compileWitnessOracleVerifier V PCS).execute x P)).toOuterMeasure
        {r | r.output = some () ∧ ¬ rel x (extract r.transcript.1)} ≤
      PerChallenge.sum bodySpec ε +
        (World.plain.eval ((compileWitnessOracleVerifier V PCS).execute x P)).toOuterMeasure
          {r | HasPCSExtractionBreak PCS extract r.transcript} := by
  obtain ⟨S, hinit, hround⟩ := hRbr
  let μ := World.plain.eval ((compileWitnessOracleVerifier V PCS).execute x P)
  let noBreakWin : Set (Execution (pcsCompiledSpec Commit bodySpec F Proof) Unit Unit) :=
    {r | r.output = some () ∧ ¬ rel x (extract r.transcript.1) ∧
      ¬ HasPCSExtractionBreak PCS extract r.transcript}
  let brkSet : Set (Execution (pcsCompiledSpec Commit bodySpec F Proof) Unit Unit) :=
    {r | HasPCSExtractionBreak PCS extract r.transcript}
  have hsub : {r : Execution (pcsCompiledSpec Commit bodySpec F Proof) Unit Unit |
      r.output = some () ∧ ¬ rel x (extract r.transcript.1)} ⊆ noBreakWin ∪ brkSet := by
    intro r ⟨ho, hnr⟩
    by_cases hb : HasPCSExtractionBreak PCS extract r.transcript
    · exact Or.inr hb
    · exact Or.inl ⟨ho, hnr, hb⟩
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le noBreakWin brkSet).trans (add_le_add ?_ le_rfl))
  have hrbrNoBreak :
      RbrFrom (pcsCompiledSpec Commit bodySpec F Proof)
        (compileWitnessOracleVerifier V PCS).samplers
        (pcsCompiledRbrError Commit bodySpec F Proof ε)
        (fun p => match p with
          | none => False
          | some (comm, pb) =>
            liftPrefixState Commit F Proof bodySpec (fun q => S x (some (extract comm, q))) pb)
        (fun τ => (compileWitnessOracleVerifier V PCS).outputOn x τ = some () ∧
          ¬ rel x (extract τ.1) ∧ ¬ HasPCSExtractionBreak PCS extract τ) := by
    refine ⟨fun _ comm => (liftPrefixState_empty Commit F Proof bodySpec _).not.mpr
        ((hround x).1 (hinit x) (extract comm)), fun comm => ?_⟩
    rw [compileWitnessOracleVerifier_samplers, pcsCompiledRbrError]
    refine rbrFrom_liftTrailingOpening Commit F Proof bodySpec V.samplers ε
      (fun q => S x (some (extract comm, q))) _ _ ?_ ((hround x).2 (extract comm))
    rintro τBody ops ⟨hout, hnot, hnoBrk⟩
    rw [outputOn_compileWitnessOracleVerifier] at hout
    dsimp only at hout
    split_ifs at hout with hok
    rcases evalWithPCSOpenings_eq_ideal_or_break PCS comm (extract comm) τBody
        (V.decide x (Transcript.challenges bodySpec τBody)) ops hok with
      heq | ⟨pt, op, hmem, hv, hne⟩
    · refine ⟨(), (), ?_, trivial, hnot⟩
      change evalWithIdealWitness (extract comm) τBody
        (V.decide x (Transcript.challenges bodySpec τBody)) = some ()
      exact heq.symm.trans hout
    · exfalso
      apply hnoBrk
      change ∃ point op, op ∈ (Transcript.split bodySpec (pcsOpeningTailSpec F Proof)
          (Transcript.append bodySpec (pcsOpeningTailSpec F Proof) τBody (ops, ()))).2.1 ∧ _
      rw [split_append_trailing]
      exact ⟨pt, op, hmem, hv, hne⟩
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st => ?_
  have hle := rbrFrom_le (pcsCompiledSpec Commit bodySpec F Proof)
    (compileWitnessOracleVerifier V PCS).samplers
    (pcsCompiledRbrError Commit bodySpec F Proof ε) _ _ hrbrNoBreak not_false st
  rw [sum_pcsCompiledRbrError] at hle
  exact hle

end WitnessOracleToPCS

/-! ### Section 4: PCS-Compiled Sparse Affine Spartan+Spark -/

section SpartanSparkPCS

variable {F Rand Commit Proof : Type} [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Complete round specification of PCS-compiled sparse affine Spartan+Spark. -/
abbrev spartanSparkPCSSpec (F Commit Proof : Type) [Semiring F] (s k : ℕ) : Spec :=
  pcsCompiledSpec Commit (spartanSparkBodySpec F s k) F Proof

/-- Per-challenge round-by-round soundness error profile of `spartanSparkPCS`. -/
@[expose] noncomputable def spartanSparkPCSRbrError (F Commit Proof : Type)
    [Field F] [Fintype F] (s k : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (spartanSparkPCSSpec F Commit Proof s k) :=
  pcsCompiledRbrError Commit (spartanSparkBodySpec F s k) F Proof (spartanSparkRbrError F s k)

/-- PCS-compiled sparse affine Spartan+Spark interactive argument (`spartanSparkIOP` compiled
through `compileWitnessOracleReduction` with an arbitrary multilinear `PolyCommitScheme`). -/
@[expose] noncomputable def spartanSparkPCS (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSparkPCSSpec F Commit Proof s k)
      (SparseAffineInstance F s k) ((Fin s → Bool) → F) Unit Unit :=
  compileWitnessOracleReduction (spartanSparkIOP k addrEnc) PCS randSampler

/-- Verifier of `spartanSparkPCS`: replaces Round-0 witness oracle queries with `PCS.verifyEval`
against the prover's Round-0 commitment. -/
@[expose] noncomputable def spartanSparkPCSVerifier (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof) :
    Verifier OracleSpec.empty (spartanSparkPCSSpec F Commit Proof s k)
      (SparseAffineInstance F s k) Unit :=
  compileWitnessOracleVerifier (spartanSparkVerifier k addrEnc) PCS

/-- Straight-line witness extractor for `spartanSparkPCS`: applies the PCS extractor to the Round-0
commitment `τ.1`. -/
@[expose] def spartanSparkPCSExtractor {F Commit Proof : Type} [Semiring F] {s k : ℕ}
    (extract : Commit → (Fin s → Bool) → F) :
    SparseAffineInstance F s k → Transcript (spartanSparkPCSSpec F Commit Proof s k) → Unit →
      ((Fin s → Bool) → F) :=
  fun _ τ _ => extract τ.1

/-- Perfect completeness of PCS-compiled sparse affine Spartan+Spark. -/
theorem spartanSparkPCS_complete (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    (hEval : ∀ p r, PCS.eval p r = MvPolynomial.eval r p)
    (hComp : PCS.EvalComplete)
    (hValid : ∀ w : (Fin s → Bool) → F, PCS.ValidPoly (multilinearExtension w)) :
    (spartanSparkPCS k addrEnc PCS randSampler).Complete World.plain
      SparseAffineInstance.Sat Accept 0 :=
  compileWitnessOracle_complete (spartanSparkIOP k addrEnc) PCS randSampler hEval hComp hValid
    (spartanSparkIOP_complete k addrEnc)

/-- Round-by-round straight-line knowledge soundness of `spartanSparkPCSVerifier` under
`PCS.MultilinearExtractable extract` and `2 ^ k < ringChar F`. -/
theorem spartanSparkPCS_rbrKnowledgeSound (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F) :
    (spartanSparkPCSVerifier k addrEnc PCS).RbrKnowledgeSound
      SparseAffineInstance.Sat Accept (spartanSparkPCSExtractor extract)
      (spartanSparkPCSRbrError F Commit Proof s k) :=
  compileWitnessOracle_rbrKnowledgeSound (spartanSparkVerifier k addrEnc) PCS hExt
    (spartanSparkIOP_rbrKnowledgeSound k addrEnc hk)

omit [DecidableEq F] in
private lemma sum_spartanSparkPCSRbrError :
    PerChallenge.sum (spartanSparkPCSSpec F Commit Proof s k)
        (spartanSparkPCSRbrError F Commit Proof s k) =
      ((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  rw [spartanSparkPCSRbrError, sum_pcsCompiledRbrError]
  simp only [spartanSparkRbrError, sparkTripleRbrError, PerChallenge.sum_append, PerChallenge.sum,
    sum_spartanCoreRbrError, sum_sparkRbrError, zero_add]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- Real-valued straight-line knowledge soundness bound for `spartanSparkPCSVerifier`:
`(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|` under `PCS.MultilinearExtractable extract`
and `2 ^ k < ringChar F`. -/
theorem spartanSparkPCS_knowledgeSound_le (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    (x : SparseAffineInstance F s k)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (spartanSparkPCSSpec F Commit Proof s k) Unit)) :
    ((World.plain.eval ((spartanSparkPCSVerifier k addrEnc PCS).execute x P)).toOuterMeasure
        {r | r.output = some () ∧
          ¬ x.Sat (spartanSparkPCSExtractor extract x r.transcript ())}).toReal ≤
      (6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℝ) / Fintype.card F := by
  have hks := (spartanSparkPCS_rbrKnowledgeSound k addrEnc PCS hExt hk).toKnowledgeSound x P
  rw [sum_spartanSparkPCSRbrError] at hks
  have hset :
      {r : Execution (spartanSparkPCSSpec F Commit Proof s k) Unit Unit |
        r.output = some () ∧ ¬ x.Sat (spartanSparkPCSExtractor extract x r.transcript ())} =
      {r | (∃ x', r.output = some x' ∧ Accept x' r.result) ∧
        ¬ x.Sat (spartanSparkPCSExtractor extract x r.transcript r.result)} := by
    ext r
    exact ⟨fun ⟨ho, hn⟩ => ⟨⟨(), ho, trivial⟩, hn⟩, fun ⟨⟨⟨⟩, ho, _⟩, hn⟩ => ⟨ho, hn⟩⟩
  rw [hset]
  ennreal_to_real at hks
  refine hks.trans_eq ?_
  push_cast
  rfl

/-- Real-valued language soundness bound for `spartanSparkPCSVerifier` on unsatisfiable sparse
affine R1CS instances. -/
theorem spartanSparkPCS_sound_le (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    {extract : Commit → (Fin s → Bool) → F}
    (hExt : PCS.MultilinearExtractable extract) (hk : 2 ^ k < ringChar F)
    {x : SparseAffineInstance F s k} (hUnsat : ∀ w, ¬ x.Sat w) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (spartanSparkPCSSpec F Commit Proof s k) α)) :
    ((World.plain.eval ((spartanSparkPCSVerifier k addrEnc PCS).execute x P)).toOuterMeasure
        {r | r.output = some ()}).toReal ≤
      (6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℝ) / Fintype.card F := by
  have hsnd := (spartanSparkPCS_rbrKnowledgeSound k addrEnc PCS hExt hk).toSound x
    (fun ⟨w, hw⟩ => hUnsat w hw) α P
  rw [sum_spartanSparkPCSRbrError] at hsnd
  have hset : {r : Execution (spartanSparkPCSSpec F Commit Proof s k) Unit α |
      r.output = some ()} =
      {r | ∃ x' ∈ language Accept, r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), ⟨(), trivial⟩, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  refine hsnd.trans_eq ?_
  push_cast
  rfl

/-- **Modular computational knowledge-soundness decomposition for `spartanSparkPCSVerifier`**:
for an arbitrary `PolyCommitScheme` (without assuming unconditional extractability), extraction
failure probability is bounded by `(6*(s+1) + 1 + 3*(2*(2^(s+1) + 2^k) + 3*k)) / |F|` plus the
probability that the prover produces a PCS extraction break `HasPCSExtractionBreak`. -/
theorem spartanSparkPCS_knowledgeSound_or_break (k : ℕ) (addrEnc : (Fin (s + 1) → Bool) ↪ F)
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (extract : Commit → (Fin s → Bool) → F) (hk : 2 ^ k < ringChar F)
    (x : SparseAffineInstance F s k)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty)
        (spartanSparkPCSSpec F Commit Proof s k) Unit)) :
    (World.plain.eval ((spartanSparkPCSVerifier k addrEnc PCS).execute x P)).toOuterMeasure
        {r | r.output = some () ∧ ¬ x.Sat (extract r.transcript.1)} ≤
      ((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
          Fintype.card F +
        (World.plain.eval ((spartanSparkPCSVerifier k addrEnc PCS).execute x P)).toOuterMeasure
          {r | HasPCSExtractionBreak PCS extract r.transcript} := by
  have h := compileWitnessOracle_knowledgeSound_or_break (spartanSparkVerifier k addrEnc) PCS
    extract (spartanSparkIOP_rbrKnowledgeSound k addrEnc hk) x P
  have hsum : PerChallenge.sum (spartanSparkBodySpec F s k) (spartanSparkRbrError F s k) =
      ((6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
    rw [← sum_pcsCompiledRbrError Commit _ F Proof, ← spartanSparkPCSRbrError]
    exact sum_spartanSparkPCSRbrError
  rwa [hsum] at h

end SpartanSparkPCS

end Cslib.Crypto.Protocols.Spartan
