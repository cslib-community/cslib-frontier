/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.VoleHash
public import CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FAEST v3.0 KOS-Style `F`-Linear `VOLEHash` and Extractor Bounds

Instantiates the abstract KOS affine-line consistency extractor
(`CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor`, [BaumEtAl2026FAEST], §10.6, Lemma 10.26 and
Corollary 10.27, pp. 97–99) on concrete `F`-linear universal hash families over arbitrary finite
fields `F` and canonical binary fields `Cslib.BinaryField w` (covering `w = 128` and `w = 256`,
advancing #4987):

* **Unmasked inner-product core `kosDotHash`** (`x ↦ ∑ i, chi i * x i`) and its `k`-row extension
  `kosMultiDotHash` (`x ↦ fun r => ∑ i, chi r i * x i`), proved `|F|⁻¹`- and `(|F| ^ k)⁻¹`-Δ-
  universal via `Cslib.Probability.uniformOfFintype_map_linearComb` and
  `Cslib.Probability.PMF.uniformOfFintype_map_addHom`.
* **Masked `F`-linear KOS hashes `kosLinearHash` and `kosMultiLinearHash`** adding the blinding
  tail `(x, xMask) ↦ core chi x + xMask`, proved `|F|⁻¹`- and `(|F| ^ k)⁻¹`-universal via
  `Cslib.Crypto.FAEST.isUniversalHash_add_tail`, preserving affine VOLE correlations and `KOSLine`
  evaluations.
* **Concrete `BinaryField w` bounds (`w ≠ 0`)**: `2⁻ʷ` and `2⁻ʷᵏ` universality and KOS response-
  graph / general-list extraction failure bounds, with inline non-vacuity witnesses at `w = 128`
  and `w = 256` showing `0 < failureProb ≤ bound < 1`.

## Main definitions

* `Cslib.Crypto.FAEST.kosDotHash`, `Cslib.Crypto.FAEST.kosMultiDotHash`: unmasked single-output and
  `k`-output `F`-linear inner-product hash cores.
* `Cslib.Crypto.FAEST.kosLinearHash`, `Cslib.Crypto.FAEST.kosMultiLinearHash`: masked single-output
  and `k`-output `F`-linear KOS hashes.

## Main results

* `Cslib.Crypto.FAEST.kosLinearHash_check_complete`, `Cslib.Crypto.FAEST.kosLinearHash_eval_line`,
  `Cslib.Crypto.FAEST.kosMultiLinearHash_eval_line`: affine VOLE correlation and `KOSLine`
  compatibility.
* `Cslib.Crypto.FAEST.kosDotHash_isDeltaUniversalHash`,
  `Cslib.Crypto.FAEST.kosLinearHash_isUniversalHash`,
  `Cslib.Crypto.FAEST.kosMultiDotHash_isDeltaUniversalHash`,
  `Cslib.Crypto.FAEST.kosMultiLinearHash_isUniversalHash`: `|F|⁻¹` and `(|F| ^ k)⁻¹` Δ-universality
  and universality over arbitrary finite fields `F`.
* `Cslib.Crypto.FAEST.kosLinearHash_graph_failure_le`,
  `Cslib.Crypto.FAEST.kosMultiLinearHash_graph_failure_le`: generic KOS response-graph extractor
  failure bounds over any finite field `F`.
* `Cslib.Crypto.FAEST.kosLinearHash_binaryField_isUniversalHash`,
  `Cslib.Crypto.FAEST.kosMultiLinearHash_binaryField_isUniversalHash`,
  `Cslib.Crypto.FAEST.kosLinearHash_binaryField_graph_failure_le`,
  `Cslib.Crypto.FAEST.kosLinearHash_binaryField_failure_le`,
  `Cslib.Crypto.FAEST.kosMultiLinearHash_binaryField_graph_failure_le`: concrete `BinaryField w`
  (`w ≠ 0`, including `w = 128` and `w = 256`) universality and KOS extractor failure bounds.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], version 3.0,
  Section 10.6 (Lemma 10.26 and Corollary 10.27, pp. 97–99).
* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015] (locator not verified).
-/

public section

namespace Cslib.Crypto.FAEST

open Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped BigOperators ENNReal

/-! ### 1. Generic `F`-Linear KOS Universal Hash Families -/

section GenericKOS

variable {F : Type*}

/-- Unmasked `F`-linear inner-product hash `x ↦ ∑ i, chi i * x i`. -/
@[expose] def kosDotHash [CommRing F] {m : ℕ} (chi : Fin m → F) : (Fin m → F) →ₗ[F] F where
  toFun x := ∑ i : Fin m, chi i * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Masked single-output `F`-linear KOS hash `(x, xMask) ↦ (∑ i, chi i * x i) + xMask`. -/
@[expose] def kosLinearHash [CommRing F] {m : ℕ} (chi : Fin m → F) :
    ((Fin m → F) × F) →ₗ[F] F where
  toFun z := kosDotHash chi z.1 + z.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply, mul_add]

/-- Defining formula for `kosLinearHash`. -/
@[simp] theorem kosLinearHash_apply [CommRing F] {m : ℕ} (chi : Fin m → F)
    (x : Fin m → F) (xMask : F) :
    kosLinearHash chi (x, xMask) = (∑ i : Fin m, chi i * x i) + xMask := rfl

/-- `kosLinearHash` preserves the affine VOLE relation `q = delta • u + v`, yielding the
consistency check equation `h(q) = h(v) + delta * h(u)`. -/
theorem kosLinearHash_check_complete [CommRing F] {m : ℕ} (chi : Fin m → F)
    (u v : (Fin m → F) × F) (delta : F) :
    kosLinearHash chi (delta • u + v) =
      kosLinearHash chi v + delta * kosLinearHash chi u := by
  rw [map_add, map_smul, smul_eq_mul, add_comm]

/-- `kosLinearHash` evaluated on a `KOSLine` matches the hashed `KOSLine`. -/
theorem kosLinearHash_eval_line [CommRing F] {m : ℕ} (chi : Fin m → F)
    (line : KOSLine ((Fin m → F) × F)) (delta : F) :
    kosLinearHash chi (line.eval delta) =
      (KOSLine.mk (kosLinearHash chi line.slope)
        (kosLinearHash chi line.intercept)).eval delta := by
  simp only [KOSLine.eval, map_add, map_smul]

/-- Unmasked `k`-row `F`-linear inner-product hash `x ↦ (r ↦ ∑ i, chi r i * x i)`. -/
@[expose] def kosMultiDotHash [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F) :
    (Fin m → F) →ₗ[F] (Fin k → F) where
  toFun x r := kosDotHash (chi r) x
  map_add' x y := funext fun r => map_add (kosDotHash (chi r)) x y
  map_smul' c x := funext fun r => map_smul (kosDotHash (chi r)) c x

/-- Multi-output `k`-row masked `F`-linear KOS hash:
`r ↦ (∑ i, chi r i * x i) + xMask r`. -/
@[expose] def kosMultiLinearHash [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F) :
    ((Fin m → F) × (Fin k → F)) →ₗ[F] (Fin k → F) where
  toFun z := kosMultiDotHash chi z.1 + z.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

/-- Defining formula for `kosMultiLinearHash`. -/
@[simp] theorem kosMultiLinearHash_apply [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F)
    (x : Fin m → F) (xMask : Fin k → F) (r : Fin k) :
    kosMultiLinearHash chi (x, xMask) r = (∑ i : Fin m, chi r i * x i) + xMask r := rfl

/-- `kosMultiLinearHash` evaluated on a `KOSLine` matches the hashed `KOSLine`. -/
theorem kosMultiLinearHash_eval_line [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F)
    (line : KOSLine ((Fin m → F) × (Fin k → F))) (delta : F) :
    kosMultiLinearHash chi (line.eval delta) =
      (KOSLine.mk (kosMultiLinearHash chi line.slope)
        (kosMultiLinearHash chi line.intercept)).eval delta := by
  simp only [KOSLine.eval, map_add, map_smul]

variable [Field F] [Fintype F]

/-- The unmasked inner-product hash `kosDotHash` is `|F|⁻¹`-Δ-universal over uniform seeds. -/
theorem kosDotHash_isDeltaUniversalHash (m : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin m → F))
      (fun chi x => kosDotHash chi x) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine IsDeltaUniversalHash.of_map_sub_eq_uniform fun x x' hne => ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  have hfun : (fun chi : Fin m → F => kosDotHash chi x - kosDotHash chi x') =
      fun chi => ∑ i : Fin m, chi i * (x - x') i := funext fun chi => by
    rw [← map_sub (kosDotHash chi)]
    rfl
  rw [hfun]
  exact uniformOfFintype_map_linearComb hi₀

/-- `kosLinearHash` is `|F|⁻¹`-universal under uniform seed `chi : Fin m → F`. -/
theorem kosLinearHash_isUniversalHash (m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin m → F))
      (fun chi z => kosLinearHash chi z) (Fintype.card F : ℝ≥0∞)⁻¹ :=
  isUniversalHash_add_tail (kosDotHash_isDeltaUniversalHash m)

private def multiLinearCombAddHom {k m : ℕ} (d : Fin m → F) :
    (Fin k → Fin m → F) →+ (Fin k → F) where
  toFun chi r := linearCombAddHom d (chi r)
  map_zero' := funext fun _ => map_zero (linearCombAddHom d)
  map_add' a b := funext fun r => map_add (linearCombAddHom d) (a r) (b r)

omit [Fintype F] in
private theorem multiLinearCombAddHom_surjective {k m : ℕ} {d : Fin m → F} {i₀ : Fin m}
    (hd : d i₀ ≠ 0) : Function.Surjective (multiLinearCombAddHom (k := k) d) := fun t => by
  have hsurj := linearCombAddHom_surjective hd
  choose f hf using fun r => hsurj (t r)
  exact ⟨f, funext hf⟩

/-- The unmasked `k`-row hash `kosMultiDotHash` is `(|F| ^ k)⁻¹`-Δ-universal over `k` independent
uniform rows. -/
theorem kosMultiDotHash_isDeltaUniversalHash (k m : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin k → Fin m → F))
      (fun chi x => kosMultiDotHash chi x) ((Fintype.card F : ℝ≥0∞) ^ k)⁻¹ := by
  have hcard : (Fintype.card (Fin k → F) : ℝ≥0∞) = (Fintype.card F : ℝ≥0∞) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← hcard]
  refine IsDeltaUniversalHash.of_map_sub_eq_uniform fun x x' hne => ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  have hfun : (fun chi : Fin k → Fin m → F => kosMultiDotHash chi x - kosMultiDotHash chi x') =
      multiLinearCombAddHom (k := k) (x - x') := funext fun chi => funext fun r => by
    simp only [Pi.sub_apply, multiLinearCombAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      linearCombAddHom_apply]
    change kosDotHash (chi r) x - kosDotHash (chi r) x' = ∑ i, chi r i * (x - x') i
    rw [← map_sub (kosDotHash (chi r))]
    rfl
  rw [hfun]
  exact PMF.uniformOfFintype_map_addHom (multiLinearCombAddHom (x - x'))
    (multiLinearCombAddHom_surjective hi₀)

/-- `kosMultiLinearHash` is `(|F| ^ k)⁻¹`-universal over `k` independent uniform rows. -/
theorem kosMultiLinearHash_isUniversalHash (k m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin k → Fin m → F))
      (fun chi z => kosMultiLinearHash chi z) ((Fintype.card F : ℝ≥0∞) ^ k)⁻¹ :=
  isUniversalHash_add_tail (kosMultiDotHash_isDeltaUniversalHash k m)

/-- Generic response-graph KOS extractor failure bound for `kosLinearHash`
([BaumEtAl2026FAEST], §10.6, Corollary 10.27). -/
theorem kosLinearHash_graph_failure_le [DecidableEq F] {m : ℕ}
    {responses : List (F × ((Fin m → F) × F))} (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
      {chi | ∃ (target : KOSLine F) (p : F × ((Fin m → F) × F)),
        p ∈ responses ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  toOuterMeasure_kosExtract_graph_failure_le
    (H := fun chi : Fin m → F => kosLinearHash chi) (kosLinearHash_isUniversalHash m) hgraph

/-- Generic response-graph KOS extractor failure bound for `kosMultiLinearHash`. -/
theorem kosMultiLinearHash_graph_failure_le [DecidableEq F] {k m : ℕ}
    {responses : List (F × ((Fin m → F) × (Fin k → F)))} (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin k → Fin m → F)).toOuterMeasure
      {chi | ∃ (target : KOSLine (Fin k → F)) (p : F × ((Fin m → F) × (Fin k → F))),
        p ∈ responses ∧ kosMultiLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosMultiLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((Fintype.card F : ℝ≥0∞) ^ k)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  toOuterMeasure_kosExtract_graph_failure_le
    (H := fun chi : Fin k → Fin m → F => kosMultiLinearHash chi)
    (kosMultiLinearHash_isUniversalHash k m) hgraph

end GenericKOS

/-! ### 2. Concrete `BinaryField w` (`2⁻ʷ` and `2⁻ʷᵏ`) Instantiations -/

section ConcreteBinaryField

private theorem card_binaryField_ennreal {w : ℕ} (hw : w ≠ 0) :
    (Fintype.card (BinaryField w) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ w := by
  rw [BinaryField.card hw, Nat.cast_pow, Nat.cast_ofNat]

/-- `kosLinearHash` over `BinaryField w` (`w ≠ 0`) is `2⁻ʷ`-universal
(instantiating `w = 128` and `w = 256` for FAEST-128 and FAEST-256). -/
theorem kosLinearHash_binaryField_isUniversalHash {w : ℕ} (hw : w ≠ 0) (m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin m → BinaryField w))
      (fun chi z => kosLinearHash chi z) ((2 : ℝ≥0∞) ^ w)⁻¹ := by
  simpa only [card_binaryField_ennreal hw] using
    kosLinearHash_isUniversalHash (F := BinaryField w) m

/-- `kosMultiLinearHash` over `BinaryField w` (`w ≠ 0`) is `2 ^ (-(w * k))`-universal. -/
theorem kosMultiLinearHash_binaryField_isUniversalHash {w : ℕ} (hw : w ≠ 0) (k m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin k → Fin m → BinaryField w))
      (fun chi z => kosMultiLinearHash chi z) ((2 : ℝ≥0∞) ^ (w * k))⁻¹ := by
  simpa only [card_binaryField_ennreal hw, ← pow_mul] using
    kosMultiLinearHash_isUniversalHash (F := BinaryField w) k m

/-- Concrete `BinaryField w` KOS response-graph extractor failure bound
([BaumEtAl2026FAEST], §10.6, Corollary 10.27): at most `2⁻ʷ * choose(|S|, 3)`. -/
theorem kosLinearHash_binaryField_graph_failure_le {w : ℕ} (hw : w ≠ 0) {m : ℕ}
    {responses : List (BinaryField w × ((Fin m → BinaryField w) × BinaryField w))}
    (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin m → BinaryField w)).toOuterMeasure
      {chi | ∃ (target : KOSLine (BinaryField w))
        (p : BinaryField w × ((Fin m → BinaryField w) × BinaryField w)),
        p ∈ responses ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((2 : ℝ≥0∞) ^ w)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  toOuterMeasure_kosExtract_graph_failure_le
    (H := fun chi : Fin m → BinaryField w => kosLinearHash chi)
    (kosLinearHash_binaryField_isUniversalHash hw m) hgraph

/-- Concrete `BinaryField w` KOS general-list extractor failure bound
([BaumEtAl2026FAEST], §10.6, Lemma 10.26): at most `2⁻ʷ * (choose(|S|, 2) + choose(|S|, 3))`. -/
theorem kosLinearHash_binaryField_failure_le {w : ℕ} (hw : w ≠ 0) {m : ℕ}
    (responses : List (BinaryField w × ((Fin m → BinaryField w) × BinaryField w))) :
    (PMF.uniformOfFintype (Fin m → BinaryField w)).toOuterMeasure
      {chi | ∃ (target : KOSLine (BinaryField w))
        (p : BinaryField w × ((Fin m → BinaryField w) × BinaryField w)),
        p ∈ responses ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((2 : ℝ≥0∞) ^ w)⁻¹ *
        ((responses.length.choose 2 : ℝ≥0∞) + (responses.length.choose 3 : ℝ≥0∞)) :=
  toOuterMeasure_kosExtract_failure_le
    (H := fun chi : Fin m → BinaryField w => kosLinearHash chi)
    (kosLinearHash_binaryField_isUniversalHash hw m) responses

/-- Concrete `BinaryField w` `k`-output KOS response-graph extractor failure bound:
at most `2 ^ (-(w * k)) * choose(|S|, 3)`. -/
theorem kosMultiLinearHash_binaryField_graph_failure_le {w : ℕ} (hw : w ≠ 0) {k m : ℕ}
    {responses : List (BinaryField w × ((Fin m → BinaryField w) × (Fin k → BinaryField w)))}
    (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin k → Fin m → BinaryField w)).toOuterMeasure
      {chi | ∃ (target : KOSLine (Fin k → BinaryField w))
        (p : BinaryField w × ((Fin m → BinaryField w) × (Fin k → BinaryField w))),
        p ∈ responses ∧ kosMultiLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosMultiLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((2 : ℝ≥0∞) ^ (w * k))⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  toOuterMeasure_kosExtract_graph_failure_le
    (H := fun chi : Fin k → Fin m → BinaryField w => kosMultiLinearHash chi)
    (kosMultiLinearHash_binaryField_isUniversalHash hw k m) hgraph

end ConcreteBinaryField

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section NonVacuity

private theorem adjoinRoot_root_ne_const {P : Polynomial (ZMod 2)} (hdeg : 1 < P.natDegree)
    (c : ZMod 2) : AdjoinRoot.root P ≠ AdjoinRoot.of P c := by
  intro h
  have hdvd : P ∣ Polynomial.X - Polynomial.C c := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, h, sub_self]
  have hne : Polynomial.X - Polynomial.C c ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 1) hz
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hle := (Polynomial.natDegree_le_of_dvd hdvd hne).trans
    (Polynomial.natDegree_sub_le Polynomial.X (Polynomial.C c))
  rw [Polynomial.natDegree_X, Polynomial.natDegree_C] at hle
  omega

private def kosSampleGraph {F : Type} [Field F] (α : F) :
    List (F × ((Fin 1 → F) × F)) :=
  [(0, (fun _ => 1, 0)), (1, (fun _ => 1, 0)), (α, (fun _ => α, 0))]

private theorem kosSampleGraph_binaryField_nonvacuous {w : ℕ} (hw : 2 ≤ w) :
    let resp := kosSampleGraph (AdjoinRoot.root (leastIrreducible w))
    let bound : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ w)⁻¹ * (resp.length.choose 3 : ℝ≥0∞)
    let prob : ℝ≥0∞ := (PMF.uniformOfFintype (Fin 1 → BinaryField w)).toOuterMeasure
      {chi | ∃ (target : KOSLine (BinaryField w))
        (p : BinaryField w × ((Fin 1 → BinaryField w) × BinaryField w)),
        p ∈ resp ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) resp target).eval p.1 ≠ p.2}
    0 < prob ∧ prob ≤ bound ∧ bound < 1 := by
  have hw0 : w ≠ 0 := by omega
  have hdeg : 1 < (leastIrreducible w).natDegree := by
    rw [natDegree_leastIrreducible hw0]
    omega
  have h0 : AdjoinRoot.root (leastIrreducible w) ≠ 0 := by
    simpa only [map_zero] using adjoinRoot_root_ne_const hdeg 0
  have h1 : AdjoinRoot.root (leastIrreducible w) ≠ 1 := by
    simpa only [map_one] using adjoinRoot_root_ne_const hdeg 1
  let α : BinaryField w := AdjoinRoot.root (leastIrreducible w)
  let resp := kosSampleGraph α
  have hgraph : IsResponseGraph resp := by
    apply IsResponseGraph.of_nodup_fst
    simp only [resp, kosSampleGraph, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨zero_ne_one, h0.symm⟩, h1.symm, not_false⟩
  refine ⟨lt_of_lt_of_le ?_ (MeasureTheory.measure_mono
      ((Set.singleton_subset_iff (a := (0 : Fin 1 → BinaryField w))).mpr ?_)),
    kosLinearHash_binaryField_graph_failure_le hw0 hgraph, ?_⟩
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · let target : KOSLine (BinaryField w) := ⟨0, 0⟩
    let line := kosExtract (kosLinearHash (0 : Fin 1 → BinaryField w)) resp target
    have hhash : ∀ p ∈ resp, kosLinearHash (0 : Fin 1 → BinaryField w) p.2 = target.eval p.1 := by
      intro p hp
      simp only [resp, kosSampleGraph, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [kosLinearHash_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          target, KOSLine.eval, smul_zero]
    let p₀ : BinaryField w × ((Fin 1 → BinaryField w) × BinaryField w) := (0, (fun _ => 1, 0))
    let p₁ : BinaryField w × ((Fin 1 → BinaryField w) × BinaryField w) := (1, (fun _ => 1, 0))
    let p₂ : BinaryField w × ((Fin 1 → BinaryField w) × BinaryField w) := (α, (fun _ => α, 0))
    by_cases he0 : line.eval p₀.1 = p₀.2
    · by_cases he1 : line.eval p₁.1 = p₁.2
      · by_cases he2 : line.eval p₂.1 = p₂.2
        · have hfst :=
            congrFun (congrArg Prod.fst (kosAffineDefect_eq_zero_of_eval_eq he0 he1 he2)) 0
          simp only [kosAffineDefect, p₀, p₁, p₂, sub_zero, one_smul, sub_self, smul_zero,
            Prod.fst_sub, Pi.sub_apply, Prod.fst_zero, Pi.zero_apply, sub_eq_zero] at hfst
          exact (h1 hfst).elim
        · exact ⟨target, p₂, by simp [kosSampleGraph, p₂, α],
            hhash _ (by simp [resp, kosSampleGraph, p₂]), he2⟩
      · exact ⟨target, p₁, by simp [kosSampleGraph, p₁],
          hhash _ (by simp [resp, kosSampleGraph, p₁]), he1⟩
    · exact ⟨target, p₀, by simp [kosSampleGraph, p₀],
        hhash _ (by simp [resp, kosSampleGraph, p₀]), he0⟩
  · rw [show (resp.length.choose 3 : ℝ≥0∞) = 1 by
      change ((Nat.choose 3 3 : ℕ) : ℝ≥0∞) = 1
      norm_num, mul_one]
    exact ENNReal.inv_lt_one.mpr (one_lt_pow₀ (by norm_num) hw0)

-- Concrete non-vacuity witnesses at `w = 128` (`0 < prob ≤ 2⁻¹²⁸ < 1`) and `w = 256`
-- (`0 < prob ≤ 2⁻²⁵⁶ < 1`).
private example :
    let resp := kosSampleGraph (AdjoinRoot.root (leastIrreducible 128))
    let prob : ℝ≥0∞ := (PMF.uniformOfFintype (Fin 1 → BinaryField 128)).toOuterMeasure
      {chi | ∃ (target : KOSLine (BinaryField 128))
        (p : BinaryField 128 × ((Fin 1 → BinaryField 128) × BinaryField 128)),
        p ∈ resp ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) resp target).eval p.1 ≠ p.2}
    0 < prob ∧ prob ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) ∧
      ((2 : ℝ≥0∞) ^ 128)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) < 1 :=
  kosSampleGraph_binaryField_nonvacuous (by decide)

private example :
    let resp := kosSampleGraph (AdjoinRoot.root (leastIrreducible 256))
    let prob : ℝ≥0∞ := (PMF.uniformOfFintype (Fin 1 → BinaryField 256)).toOuterMeasure
      {chi | ∃ (target : KOSLine (BinaryField 256))
        (p : BinaryField 256 × ((Fin 1 → BinaryField 256) × BinaryField 256)),
        p ∈ resp ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) resp target).eval p.1 ≠ p.2}
    0 < prob ∧ prob ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) ∧
      ((2 : ℝ≥0∞) ^ 256)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) < 1 :=
  kosSampleGraph_binaryField_nonvacuous (by decide)

end NonVacuity

end Cslib.Crypto.FAEST
