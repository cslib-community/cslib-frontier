/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete `PMF`-Level ISIS ↔ SIS Reductions

Concrete probability-distribution reductions between the inhomogeneous short integer solution game
(`isisGame`) and the homogeneous short integer solution game (`sisGame`) over
`Matrix (Fin k) (Fin m) (ZMod q)`, following [JacksonMiller2026], Lemma 14 (p. 24, Eqs. (71)–(77)).

## Main definitions

* `Cslib.Crypto.SIS.isisGame`, `Cslib.Crypto.SIS.sisGame`: general `q`-ary ISIS and SIS `Game`s
  parameterized by an arbitrary shortness predicate `isShort : (Fin m → ℤ) → Bool` (accommodating
  both `ℓ_∞` and `ℓ₂` norms).
* `Cslib.Crypto.SIS.insertColEquiv`: bijection inserting a scaled column `u⁻¹ • t` into a `k × m`
  matrix over `ZMod q`.
* `Cslib.Crypto.SIS.isisToSisSolver`: lifts an ISIS solver on `k × m` to a SIS solver on
  `k × (m + 1)`.
* `Cslib.Crypto.SIS.nonzeroInterval`, `Cslib.Crypto.SIS.sisToIsisSolver`,
  `Cslib.Crypto.SIS.sisToIsisMatch`: prime-modulus reduction from SIS on `k × (m + 1)` to ISIS on
  `k × m` by guessing a nonzero coordinate `(j, z) ∈ Fin (m + 1) × ([-γ, γ] \ {0})`.

## Main results

* `Cslib.Crypto.SIS.sisGame_infNorm_eq_eval_sisExperiment`: exact bridge identifying `ℓ_∞`
  `sisGame` with `ProbComp.eval (sisExperiment q β S)`.
* `Cslib.Crypto.SIS.isisGame_le_sisGame`: exact ISIS ≤ SIS reduction (Eq. (71)).
* `Cslib.Crypto.SIS.isisGame_sisToIsisSolver_eq`: exact `PMF` reindexing law for
  `sisToIsisSolver` (Eqs. (72)–(76)).
* `Cslib.Crypto.SIS.sisGame_le_two_gamma_mul_isisGame`: prime-modulus
  `(2 γ (m + 1))⁻¹ · Pr[sisGame] ≤ Pr[isisGame]` reduction (Eqs. (71)–(77)).

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14), Lemma 14, p. 24.
-/

public section

namespace Cslib.Crypto.SIS

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal Matrix Cslib.Probability.PMF

/-- General `q`-ary ISIS game on `Matrix (Fin k) (Fin m) (ZMod q)` with short-vector predicate
`isShort : (Fin m → ℤ) → Bool`. -/
@[expose] noncomputable def isisGame (q k m : ℕ) [NeZero q]
    (isShort : (Fin m → ℤ) → Bool)
    (A_isis : Matrix (Fin k) (Fin m) (ZMod q) → (Fin k → ZMod q) → PMF (Fin m → ℤ)) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
    (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun t =>
      (A_isis A t).map fun x =>
        decide (A *ᵥ (Int.cast ∘ x) = t) && isShort x

/-- General `q`-ary SIS game on `Matrix (Fin k) (Fin m) (ZMod q)` with short-vector predicate
`isShort : (Fin m → ℤ) → Bool`. -/
@[expose] noncomputable def sisGame (q k m : ℕ) [NeZero q]
    (isShort : (Fin m → ℤ) → Bool)
    (B_sis : Matrix (Fin k) (Fin m) (ZMod q) → PMF (Fin m → ℤ)) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
    (B_sis A).map fun x =>
      decide (InKernelLattice A x ∧ x ≠ 0) && isShort x

/-- For the `ℓ_∞` shortness predicate `∀ i, |x i| ≤ β`, `sisGame` coincides exactly with
`ProbComp.eval (sisExperiment q β S)` from `CslibFrontier.Crypto.Computational.SIS.Basic`. -/
theorem sisGame_infNorm_eq_eval_sisExperiment (q k m β : ℕ) [NeZero q]
    (S : Matrix (Fin k) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) :
    sisGame q k m (fun x => decide (∀ i, |x i| ≤ (β : ℤ))) (fun A => (S A).eval) =
      (sisExperiment q β S).eval := by
  simp only [sisGame, sisExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map]
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A =>
    congrArg (S A).eval.bind (funext fun x => congrArg PMF.pure ?_))
  apply Bool.eq_iff_iff.mpr
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [SIS.IsSolution]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Bijection inserting scaled column `u⁻¹ • t` at column index `j` of a `k × m` matrix over
`ZMod q`. Used in both directions of the ISIS ↔ SIS equivalence. -/
@[expose] def insertColEquiv {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ) :
    (Matrix (Fin k) (Fin m) (ZMod q) × (Fin k → ZMod q)) ≃
      Matrix (Fin k) (Fin (m + 1)) (ZMod q) where
  toFun p r := j.insertNth (u.inv * p.2 r) (p.1 r)
  invFun M := (fun r => j.removeNth (M r), fun r => u.val * M r j)
  left_inv p := Prod.ext
    (by ext r c; simp [Fin.removeNth, Fin.insertNth_apply_succAbove])
    (by ext r; simp [Fin.insertNth_apply_same, ← mul_assoc])
  right_inv M := by
    ext r c
    refine Fin.succAboveCases j ?_ ?_ c
    · simp [Fin.insertNth_apply_same, ← mul_assoc]
    · intro i; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]

@[simp, scoped grind =] theorem insertColEquiv_apply {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ)
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) (r : Fin k) (c : Fin (m + 1)) :
    insertColEquiv j u (A, t) r c = j.insertNth (α := fun _ => ZMod q) (u.inv * t r) (A r) c := rfl

private theorem insertColEquiv_mulVec_iff {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ)
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) (x : Fin (m + 1) → ℤ) :
    A *ᵥ (Int.cast ∘ j.removeNth x) = t ↔
      insertColEquiv j u (A, t) *ᵥ (Int.cast ∘ x) =
        (fun r => ((x j : ZMod q) + u.val) * insertColEquiv j u (A, t) r j) := by
  have hmul : insertColEquiv j u (A, t) *ᵥ (Int.cast ∘ x) =
      (fun r => (x j : ZMod q) * (u.inv * t r)) + A *ᵥ (Int.cast ∘ j.removeNth x) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
    rw [Fin.sum_univ_succAbove _ j]
    simp only [insertColEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, Fin.removeNth, mul_comm]
  have hrhs : (fun r => ((x j : ZMod q) + u.val) * insertColEquiv j u (A, t) r j) =
      (fun r => (x j : ZMod q) * (u.inv * t r)) + t := by
    ext r
    simp only [insertColEquiv_apply, Fin.insertNth_apply_same, Pi.add_apply, add_mul,
      ← mul_assoc u.val, u.val_inv, one_mul]
  rw [hmul, hrhs]
  exact ⟨fun h => by rw [h], fun h => add_left_cancel h⟩

/-- Solver turning an ISIS solver on `k × m` into a SIS solver on `k × (m + 1)` by splitting off
column `0` with coefficient `1`. -/
@[expose] noncomputable def isisToSisSolver {q k m : ℕ}
    (A_isis : Matrix (Fin k) (Fin m) (ZMod q) → (Fin k → ZMod q) → PMF (Fin m → ℤ))
    (M : Matrix (Fin k) (Fin (m + 1)) (ZMod q)) : PMF (Fin (m + 1) → ℤ) :=
  let At := (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ)).symm M
  (A_isis At.1 At.2).map (Fin.cons (1 : ℤ))

private theorem uniform_insertCol_law {q k m : ℕ} [NeZero q] (j : Fin (m + 1)) (u : (ZMod q)ˣ) :
    PMF.uniformOfFintype (Matrix (Fin k) (Fin (m + 1)) (ZMod q)) =
      ((PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin k → ZMod q)).map (A, ·)).map
          (insertColEquiv (q := q) (k := k) (m := m) j u) := by
  rw [← PMF.uniformOfFintype_map_equiv (insertColEquiv (q := q) (k := k) (m := m) j u)]
  congr 1
  ext ⟨A, t⟩
  rw [Cslib.Probability.PMF.bind_map_prodMk_apply]
  simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]

/-- **ISIS ≤ SIS reduction** ([JacksonMiller2026], Lemma 14, first inequality, p. 24, Eq. (71)):
whenever prepending `1` preserves shortness
(`isShort_m x = true → isShort_m1 (Fin.cons 1 x) = true`), any ISIS solver yields a SIS solver with
at least the same success probability. -/
theorem isisGame_le_sisGame (q k m : ℕ) [NeZero q]
    (isShort_m : (Fin m → ℤ) → Bool) (isShort_m1 : (Fin (m + 1) → ℤ) → Bool)
    (hshort : ∀ x, isShort_m x = true → isShort_m1 (Fin.cons 1 x) = true)
    (A_isis : Matrix (Fin k) (Fin m) (ZMod q) → (Fin k → ZMod q) → PMF (Fin m → ℤ)) :
    Game.succProbability (isisGame q k m isShort_m A_isis) ≤
      Game.succProbability (sisGame q k (m + 1) isShort_m1 (isisToSisSolver A_isis)) := by
  rw [sisGame, uniform_insertCol_law (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ), PMF.bind_map,
    PMF.bind_bind]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [isisGame, PMF.bind_map, PMF.bind_apply]
  refine tsum_le_tsum fun A => mul_le_mul_right (tsum_le_tsum fun t =>
    mul_le_mul_right ?_ _) _
  simp only [isisToSisSolver, Equiv.symm_apply_apply, PMF.map_comp, Function.comp_def,
    PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hwin : (decide ((A *ᵥ fun x_1 => (x x_1 : ZMod q)) = t) && isShort_m x) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
    have hrem : (0 : Fin (m + 1)).removeNth (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) = x := by
      ext i; simp [Fin.removeNth]
    have hmul0 : InKernelLattice (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) (A, t))
        (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) := by
      have hiff := (insertColEquiv_mulVec_iff (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) A t
        (Fin.cons (1 : ℤ) x)).mp (by rw [hrem]; exact hwin'.1)
      simpa [InKernelLattice, Units.val_neg, ← Pi.zero_def] using hiff
    have hne0 : Fin.cons (α := fun _ => ℤ) (1 : ℤ) x ≠ 0 := fun h0 => by
      have := congrFun h0 (0 : Fin (m + 1))
      simp at this
    have hrhs : (decide (InKernelLattice
        (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) (A, t))
        (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) ∧
        Fin.cons (α := fun _ => ℤ) (1 : ℤ) x ≠ 0) &&
        isShort_m1 (Fin.cons (α := fun _ => ℤ) 1 x)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hmul0, hne0⟩, hshort x hwin'.2⟩
    rw [hwin, hrhs]
  · rw [Bool.eq_false_iff.mpr hwin]
    simp

/-- Nonzero integers in `[-γ, γ]` as a `Finset ℤ` of exact cardinality `2 * γ`. -/
@[expose] def nonzeroInterval (γ : ℕ) : Finset ℤ :=
  (Finset.Icc (-(γ : ℤ)) (γ : ℤ)).erase 0

/-- Exact cardinality of `nonzeroInterval γ`. -/
@[simp, scoped grind =] theorem card_nonzeroInterval (γ : ℕ) :
    (nonzeroInterval γ).card = 2 * γ := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(γ : ℤ)) (γ : ℤ) := Finset.mem_Icc.mpr (by omega)
  rw [nonzeroInterval, Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

/-- Any element of `nonzeroInterval γ` with `γ < q` and `q` prime is a unit in `ZMod q`. -/
theorem isUnit_zmod_of_mem_nonzeroInterval {q γ : ℕ} (hq : Nat.Prime q) (hγ : γ < q)
    {z : ℤ} (hz : z ∈ nonzeroInterval γ) : IsUnit (z : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hmem : z ≠ 0 ∧ -(γ : ℤ) ≤ z ∧ z ≤ (γ : ℤ) := by
    simpa [nonzeroInterval, Finset.mem_erase, Finset.mem_Icc] using hz
  have hnz : (z : ZMod q) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h0
    have habs : z.natAbs = q * k.natAbs := by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    have hkne : k ≠ 0 := fun h => hmem.1 (by simp [hk, h])
    have hge : q ≤ z.natAbs := by
      rw [habs]; exact Nat.le_mul_of_pos_right q (Int.natAbs_pos.mpr hkne)
    omega
  exact isUnit_iff_ne_zero.mpr hnz

/-- Nonemptiness of `nonzeroInterval γ` for `0 < γ`. -/
theorem nonzeroInterval_nonempty {γ : ℕ} (hγ0 : 0 < γ) : (nonzeroInterval γ).Nonempty :=
  Finset.ne_empty_iff_nonempty.mp fun hemp => by
    have hcard := card_nonzeroInterval γ
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- Solver turning a SIS solver on `k × (m + 1)` into an ISIS solver on `k × m` over prime `q` by
embedding `(-z)⁻¹ • t` at a uniformly random column `j` and uniform `z ∈ [-γ, γ] \ {0}`
([JacksonMiller2026], Lemma 14, second inequality, p. 24). -/
@[expose] noncomputable def sisToIsisSolver (q k m γ : ℕ) (hq : Nat.Prime q) (hγ0 : 0 < γ)
    (hγq : γ < q)
    (B_sis : Matrix (Fin k) (Fin (m + 1)) (ZMod q) → PMF (Fin (m + 1) → ℤ))
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) : PMF (Fin m → ℤ) :=
  (PMF.uniformOfFintype (Fin (m + 1))).bind fun j =>
    (PMF.uniformOfFinset (nonzeroInterval γ) (nonzeroInterval_nonempty hγ0)).bind fun z =>
      if hz : z ∈ nonzeroInterval γ then
        let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq hz).unit
        (B_sis (insertColEquiv j u (A, t))).map j.removeNth
      else
        PMF.pure 0

/-- Post-reindexing match predicate for `sisToIsisSolver`: checks that `(j, z)` recovers the
ISIS equation and shortness of `j.removeNth x` after substituting
`M = insertColEquiv j (-z) (A, t)`. -/
@[expose] noncomputable def sisToIsisMatch (q k m γ : ℕ) (hq : Nat.Prime q) (hγq : γ < q)
    (isShort_m : (Fin m → ℤ) → Bool) (j : Fin (m + 1)) (z : ℤ)
    (M : Matrix (Fin k) (Fin (m + 1)) (ZMod q)) (x : Fin (m + 1) → ℤ) : Bool :=
  if hz : z ∈ nonzeroInterval γ then
    let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq hz).unit
    decide (M *ᵥ (Int.cast ∘ x) = (fun r => ((x j : ZMod q) + u.val) * M r j)) &&
      isShort_m (j.removeNth x)
  else false

/-- Exact `PMF` reindexing identity for `isisGame` applied to `sisToIsisSolver`: draws `M`
uniformly, runs `B_sis M` once to obtain `x`, and then samples `(j, z)` uniformly to test
`sisToIsisMatch` ([JacksonMiller2026], Lemma 14, Eqs. (72)–(76)). -/
theorem isisGame_sisToIsisSolver_eq (q k m γ : ℕ) [NeZero q] (hq : Nat.Prime q) (hγ0 : 0 < γ)
    (hγq : γ < q) (isShort_m : (Fin m → ℤ) → Bool)
    (B_sis : Matrix (Fin k) (Fin (m + 1)) (ZMod q) → PMF (Fin (m + 1) → ℤ)) :
    isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis) =
      (PMF.uniformOfFintype (Matrix (Fin k) (Fin (m + 1)) (ZMod q))).bind fun M =>
        (B_sis M).bind fun x =>
          (PMF.uniformOfFintype (Fin (m + 1))).bind fun j =>
            (PMF.uniformOfFinset (nonzeroInterval γ) (nonzeroInterval_nonempty hγ0)).map fun z =>
              sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
  let unifJ := PMF.uniformOfFintype (Fin (m + 1))
  let unifZ := PMF.uniformOfFinset (nonzeroInterval γ) (nonzeroInterval_nonempty hγ0)
  let unifM := PMF.uniformOfFintype (Matrix (Fin k) (Fin (m + 1)) (ZMod q))
  calc isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis)
      = unifJ.bind fun j => unifZ.bind fun z =>
          (PMF.uniformOfFintype (Matrix (Fin k) (Fin m) (ZMod q))).bind fun A =>
            (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun t =>
              ((if hz : z ∈ nonzeroInterval γ then
                  let u := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq hz).unit
                  (B_sis (insertColEquiv j u (A, t))).map j.removeNth
                else PMF.pure 0).map fun x =>
                  decide (A *ᵥ (Int.cast ∘ x) = t) && isShort_m x) := by
          simp only [isisGame, sisToIsisSolver, PMF.map_bind]
          dsimp only [unifJ, unifZ]
          conv_lhs =>
            arg 2; ext A; rw [PMF.bind_comm]; arg 2; ext j; rw [PMF.bind_comm]
          rw [PMF.bind_comm]
          exact congrArg unifJ.bind (funext fun _ => PMF.bind_comm _ _ _)
    _ = unifJ.bind fun j => unifZ.bind fun z =>
          unifM.bind fun M => (B_sis M).map fun x =>
            sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun j _ =>
            Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z hz => ?_
          have hz' : z ∈ nonzeroInterval γ :=
            (PMF.mem_support_uniformOfFinset_iff _ z).mp hz
          let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq hz').unit
          dsimp only [unifM]
          rw [uniform_insertCol_law (q := q) (k := k) (m := m) j u, PMF.bind_map, PMF.bind_bind]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A _ => ?_
          rw [PMF.bind_map]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun t _ => ?_
          simp only [dite_eq_left hz', PMF.map_comp, Function.comp_def]
          refine congrArg (fun f => (B_sis (insertColEquiv j u (A, t))).map f)
            (funext fun x => ?_)
          simp only [sisToIsisMatch, dite_eq_left hz']
          congr 1
          exact decide_eq_decide.mpr (insertColEquiv_mulVec_iff j u A t x)
    _ = unifM.bind fun M => (B_sis M).bind fun x =>
          unifJ.bind fun j => unifZ.map fun z =>
            sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
          trans (unifJ.bind fun j => unifM.bind fun M => (B_sis M).bind fun x =>
              unifZ.map fun z => sisToIsisMatch q k m γ hq hγq isShort_m j z M x)
          · refine congrArg unifJ.bind (funext fun j => ?_)
            rw [PMF.bind_comm]
            refine congrArg unifM.bind (funext fun M => ?_)
            simp_rw [← PMF.bind_pure_comp]
            exact PMF.bind_comm _ _ _
          · rw [PMF.bind_comm]
            exact congrArg unifM.bind (funext fun M => PMF.bind_comm _ _ _)

/-- **SIS ≤ `2 γ (m + 1)` · ISIS reduction** ([JacksonMiller2026], Lemma 14, second inequality,
p. 24, Eqs. (71)–(77)): over prime modulus `q`, if every valid SIS solution has coordinates in
`[-γ, γ]` (`0 < γ < q`) and dropping one coordinate preserves shortness, then
`(1 / (2 γ (m + 1))) · Pr[sisGame B_sis] ≤ Pr[isisGame (sisToIsisSolver B_sis)]`. -/
theorem sisGame_le_two_gamma_mul_isisGame (q k m γ : ℕ) [NeZero q] (hq : Nat.Prime q) (hγ0 : 0 < γ)
    (hγq : γ < q) (isShort_m : (Fin m → ℤ) → Bool) (isShort_m1 : (Fin (m + 1) → ℤ) → Bool)
    (hbound : ∀ x, isShort_m1 x = true → ∀ i, -(γ : ℤ) ≤ x i ∧ x i ≤ (γ : ℤ))
    (hdrop : ∀ (j : Fin (m + 1)) x, isShort_m1 x = true → isShort_m (j.removeNth x) = true)
    (B_sis : Matrix (Fin k) (Fin (m + 1)) (ZMod q) → PMF (Fin (m + 1) → ℤ)) :
    (1 / ((2 * γ * (m + 1) : ℕ) : ℝ)) *
        (Game.succProbability (sisGame q k (m + 1) isShort_m1 B_sis) : ℝ) ≤
      (Game.succProbability
        (isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis)) : ℝ) := by
  let unifJ := PMF.uniformOfFintype (Fin (m + 1))
  let unifZ := PMF.uniformOfFinset (nonzeroInterval γ) (nonzeroInterval_nonempty hγ0)
  have hlower :
      ((2 * γ * (m + 1) : ℕ) : ℝ≥0∞)⁻¹ * sisGame q k (m + 1) isShort_m1 B_sis true ≤
        isisGame q k m isShort_m (sisToIsisSolver q k m γ hq hγ0 hγq B_sis) true := by
    rw [isisGame_sisToIsisSolver_eq, sisGame, PMF.bind_apply, PMF.bind_apply,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun M => ?_
    rw [← mul_assoc, mul_comm ((2 * γ * (m + 1) : ℕ) : ℝ≥0∞)⁻¹, mul_assoc,
      PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine mul_le_mul_right (tsum_le_tsum fun x => ?_) _
    by_cases hwin : (decide (InKernelLattice M x ∧ x ≠ 0) && isShort_m1 x) = true
    · simp only [hwin, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_right ?_ _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hmul, hnz⟩, hsh⟩ := hwin
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), x j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hnz (funext hall)
      have hz₀ : x j₀ ∈ nonzeroInterval γ := by
        simp only [nonzeroInterval, Finset.mem_erase, Finset.mem_Icc]
        exact ⟨hj₀, hbound x hsh j₀⟩
      have hpred : sisToIsisMatch q k m γ hq hγq isShort_m j₀ (x j₀) M x = true := by
        simp only [sisToIsisMatch, dite_eq_left hz₀, hmul, hdrop j₀ x hsh,
          Units.val_neg, IsUnit.unit_spec, add_neg_cancel, zero_mul, Bool.and_true,
          decide_eq_true_eq]
        rfl
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum (fun j => unifJ j *
        (unifZ.map fun z => sisToIsisMatch q k m γ hq hγq isShort_m j z M x) true) j₀)
      rw [PMF.map_apply]
      refine le_trans ?_ (mul_le_mul_right (le_tsum _ (x j₀)) _)
      simp only [hpred, ↓reduceIte, unifJ, unifZ, PMF.uniformOfFintype_apply, Fintype.card_fin,
        PMF.uniformOfFinset_apply, hz₀, card_nonzeroInterval]
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · rw [Bool.eq_false_iff.mpr hwin]
      simp
  ennreal_to_real at hlower
  simpa only [← one_div, Game.coe_succProbability] using hlower

/-! ### Quantitative Non-Vacuity Witness (`q = 5, k = 1, m = 1, γ = 1`) -/

/-- Concrete `q = 5, k = 1, m = 1, γ = 1` witness verifying strictly positive success probabilities
for both `isisGame_le_sisGame` (`0 < 1 / 5 = Pr[isisGame] ≤ Pr[sisGame]`) and
`sisGame_le_two_gamma_mul_isisGame` (`0 < 1 / 20 ≤ Pr[isisGame]`). -/
private example :
    let isUnit {m : ℕ} (x : Fin m → ℤ) : Bool := decide (∀ i : Fin m, -1 ≤ x i ∧ x i ≤ 1)
    let A_isis : Matrix (Fin 1) (Fin 1) (ZMod 5) → (Fin 1 → ZMod 5) → PMF (Fin 1 → ℤ) :=
      fun _ _ => PMF.pure (fun _ => 1)
    let B_sis : Matrix (Fin 1) (Fin 2) (ZMod 5) → PMF (Fin 2 → ℤ) :=
      fun _ => PMF.pure ![1, -1]
    (0 : ℝ) < (1 / 5 : ℝ) ∧
      (1 / 5 : ℝ) = (Game.succProbability (isisGame 5 1 1 isUnit A_isis) : ℝ) ∧
      (Game.succProbability (isisGame 5 1 1 isUnit A_isis) : ℝ) ≤
        (Game.succProbability (sisGame 5 1 2 isUnit (isisToSisSolver A_isis)) : ℝ) ∧
      (0 : ℝ) < (1 / 20 : ℝ) ∧
      (1 / 20 : ℝ) ≤
        (Game.succProbability
          (isisGame 5 1 1 isUnit
            (sisToIsisSolver 5 1 1 1 (by decide) (by decide) (by decide) B_sis)) : ℝ) := by
  intro isUnit A_isis B_sis
  have h1 := NNReal.coe_le_coe.mpr <|
    isisGame_le_sisGame 5 1 1 isUnit isUnit (fun x hx => by
      simp only [isUnit, decide_eq_true_eq] at hx ⊢
      intro i
      refine Fin.cases (by simp) (fun j => by simpa using hx j) i) A_isis
  have h2 := sisGame_le_two_gamma_mul_isisGame 5 1 1 1 (by decide) (by decide) (by decide)
    isUnit isUnit
    (fun x hx i => by simp only [isUnit, decide_eq_true_eq] at hx; exact hx i)
    (fun j x hx => by
      simp only [isUnit, decide_eq_true_eq] at hx ⊢
      intro i; exact hx (j.succAbove i)) B_sis
  have hmap_pure : ∀ {α : Type} (a : α) (f : α → Bool),
      ((PMF.pure a).map f) true = if f a = true then 1 else 0 := fun a f => by
    rw [PMF.map_apply, tsum_eq_single a (fun _ h => by simp [PMF.pure_apply, h]), PMF.pure_apply]
    cases f a <;> simp
  have hisis : (Game.succProbability (isisGame 5 1 1 isUnit A_isis) : ℝ) = 1 / 5 := by
    have htrue : isisGame 5 1 1 isUnit A_isis true = (5 : ℝ≥0∞)⁻¹ := by
      simp only [isisGame, A_isis, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
      simp_rw [hmap_pure]
      have hcardM : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 5)) = 5 := by decide
      have hcardT : Fintype.card (Fin 1 → ZMod 5) = 5 := by decide
      rw [hcardM, hcardT, Nat.cast_ofNat, ← Finset.mul_sum]
      have hinner : ∀ A : Matrix (Fin 1) (Fin 1) (ZMod 5),
          (∑ t : Fin 1 → ZMod 5, (5 : ℝ≥0∞)⁻¹ *
            if (decide (A *ᵥ (Int.cast ∘ fun _ => (1 : ℤ)) = t) &&
              isUnit (fun _ => (1 : ℤ))) = true then 1 else 0) = (5 : ℝ≥0∞)⁻¹ := fun A => by
        rw [Finset.sum_eq_single (A *ᵥ (Int.cast ∘ fun _ => (1 : ℤ)))]
        · rw [decide_eq_true rfl, show isUnit (fun _ : Fin 1 => (1 : ℤ)) = true by decide]
          simp
        · intro t _ hne
          simp [decide_eq_false (Ne.symm hne)]
        · exact fun h => absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcardM, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [Game.coe_succProbability, htrue]
    norm_num
  have hsis : (Game.succProbability (sisGame 5 1 2 isUnit B_sis) : ℝ) = 1 / 5 := by
    have htrue : sisGame 5 1 2 isUnit B_sis true = (5 : ℝ≥0∞)⁻¹ := by
      simp only [sisGame, B_sis, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
      simp_rw [hmap_pure]
      have hcardM : Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 5)) = 25 := by decide
      rw [hcardM, Nat.cast_ofNat, ← Finset.mul_sum]
      have hcast : ∀ M : Matrix (Fin 1) (Fin 2) (ZMod 5),
          (if (decide (InKernelLattice M ![1, -1] ∧ (![1, -1] : Fin 2 → ℤ) ≠ 0) &&
            isUnit ![1, -1]) = true then (1 : ℝ≥0∞) else 0) =
          ((if InKernelLattice M ![1, -1] then 1 else 0 : ℕ) : ℝ≥0∞) := fun M => by
        by_cases hker : InKernelLattice M ![1, -1]
        · rw [decide_eq_true ⟨hker, by decide⟩, show isUnit ![1, -1] = true by decide,
            ite_eq_left hker]
          simp
        · rw [decide_eq_false (fun h => hker h.1), ite_eq_right hker]
          simp
      simp_rw [hcast, ← Nat.cast_sum]
      rw [show (∑ M : Matrix (Fin 1) (Fin 2) (ZMod 5),
          if InKernelLattice M ![1, -1] then 1 else 0) = 5 by decide,
        Nat.cast_ofNat, show (25 : ℝ≥0∞) = 5 * 5 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    rw [Game.coe_succProbability, htrue]
    norm_num
  refine ⟨by norm_num, hisis.symm, h1, by norm_num, ?_⟩
  rw [hsis] at h2
  norm_num at h2
  exact h2

end Cslib.Crypto.SIS
