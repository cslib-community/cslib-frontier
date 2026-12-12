/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.BitString.SubsetSum.Matrix
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Leftover-hash regularity for Micciancio–Peikert gadget trapdoors

This module proves statistical leftover-hash regularity for the Micciancio–Peikert trapdoor pair
`(Abar, Abar * R)` modulo `2 ^ w`, where `Abar` is uniform in
`Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))` and `R : Matrix (Fin mbar) (Fin n × Fin w) ℤ` is drawn
either uniformly from `{0, 1}` (`sampleBinaryTrapdoor`) or from independent centered binomials
`sampleTrapdoorMatrix mbar n w η` with `1 ≤ η`.

Both cases satisfy the concrete `CloseTo` bound
`lhlBound n mbar w = (n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2`, obtained by transposing the
row-subset-sum leftover-hash bound `Cslib.BitString.SubsetSum.dist_mul_le` and (for centered
binomials with `η = k + 1`) splitting off one independent uniform binary coordinate per entry of
`R` and applying additive shift invariance of uniform matrices. As a corollary, the public matrix
output by `genTrap n mbar w η H` is within `lhlBound n mbar w` of `genTrapIdeal n mbar w H` and of
uniform for every `1 ≤ η` and every tag `H` (closing the regularity gap noted on `genTrapIdeal`
in `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Basic.lean`).

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.lhlBound`: the leftover-hash statistical distance bound
  `(n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2`.
* `Cslib.Crypto.LWE.Trapdoor.sampleBinaryTrapdoor`: uniform `{0, 1}`-valued trapdoor matrix
  sampler.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.mem_support_sampleBinaryTrapdoor_iff`,
  `Cslib.Crypto.LWE.Trapdoor.natAbs_le_one_of_mem_support_sampleBinaryTrapdoor`: support
  characterization and entry bound `|R j p| ≤ 1` for binary trapdoors.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binaryTrapdoor_uniform`: `(Abar, Abar * R)` is within
  `lhlBound n mbar w` of uniform for binary trapdoors `R ← sampleBinaryTrapdoor mbar n w`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_add_binaryTrapdoor_uniform`: shift invariance when an
  independent integer matrix `S` is added to a binary trapdoor `B`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_sampleTrapdoorMatrix_uniform`: `(Abar, Abar * R)` is
  within `lhlBound n mbar w` of uniform for centered-binomial trapdoors
  `R ← sampleTrapdoorMatrix mbar n w η` whenever `1 ≤ η`.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_genTrap_fst_genTrapIdeal`,
  `Cslib.Crypto.LWE.Trapdoor.closeTo_genTrap_fst_uniform`: the public matrix of `genTrap` is
  within `lhlBound n mbar w` of `genTrapIdeal` and of uniform for every `1 ≤ η` and tag `H`.
* `Cslib.Crypto.LWE.Trapdoor.negligible_lhlBound`: `lhlBound (n κ) (mbar κ) (w κ)` is negligible
  when `n κ * w κ` is polynomially bounded and `w κ * n κ + 2 * κ ≤ mbar κ` eventually.

## Scope

* All regularity bounds are concrete at fixed parameters over `ProbComp` and `PMF` (with
  asymptotic negligibility of `lhlBound` in `negligible_lhlBound`).
* Material deviations from [MicciancioPeikert2012], Section 5.2 (Algorithm 1 and Theorem 5.1;
  numbering following IACR ePrint 2011/501; `manual/sources.md` records bibliographic metadata
  only):
  1. The modulus is fixed to a power of two `q = 2 ^ w` rather than a general modulus `q`.
  2. Trapdoor matrices `R` are drawn uniformly from `{0, 1}` (`sampleBinaryTrapdoor`) or from
     independent centered binomials (`sampleTrapdoorMatrix mbar n w η` with `1 ≤ η`), rather than
     discrete Gaussians, and regularity is proved via the GSW-style row-subset-sum leftover hash
     lemma (`Cslib.BitString.SubsetSum.dist_mul_le`), yielding `lhlBound n mbar w` with a linear
     `n * w` factor (`mbar ≥ w * n + 2 * κ`).
  3. No singular-value / spectral-norm (`s_1(R)`) trapdoor-quality bound is formalized here.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 5.2 (Algorithm 1, numbering following IACR ePrint
  2011/501).
* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Section 3.2]
  [GentrySahaiWaters2013].
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.BitString
open scoped NNReal ENNReal _root_.Matrix

/-- Leftover-hash statistical distance bound `(n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2` for an
`n × (n * w)` block `Abar * R` generated from a uniform `n × mbar` matrix `Abar` modulo `2 ^ w`
and a binary (or `η ≥ 1` centered-binomial) trapdoor `R`. -/
@[expose] noncomputable def lhlBound (n mbar w : ℕ) : ℝ≥0 :=
  ((n * w : ℕ) : ℝ≥0) * NNReal.sqrt ((2 : ℝ≥0) ^ (w * n) / (2 : ℝ≥0) ^ mbar) / 2

/-- Sample a uniform `{0, 1}`-valued trapdoor matrix `R : Matrix (Fin mbar) (Fin n × Fin w) ℤ`. -/
@[expose] noncomputable def sampleBinaryTrapdoor (mbar n w : ℕ) :
    ProbComp (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :=
  (fun B : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool => B.map fun b => (b.toNat : ℤ)) <$>
    ProbComp.uniform (_root_.Matrix (Fin mbar) (Fin n × Fin w) Bool)

/-- Support characterization of `sampleBinaryTrapdoor`: `R` is in the support iff every entry is
`0` or `1`. -/
theorem mem_support_sampleBinaryTrapdoor_iff (mbar n w : ℕ)
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    R ∈ (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).support ↔
      ∀ j p, R j p = 0 ∨ R j p = 1 := by
  rw [sampleBinaryTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_map_iff]
  simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq,
    ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, true_and]
  constructor
  · rintro ⟨B, rfl⟩ j p
    cases B j p <;> simp
  · intro hR
    refine ⟨_root_.Matrix.of fun j p => decide (R j p = 1), ?_⟩
    ext j p
    rcases hR j p with h | h <;> simp [h]

/-- Every entry of a binary trapdoor sample has magnitude at most `1`. -/
theorem natAbs_le_one_of_mem_support_sampleBinaryTrapdoor {mbar n w : ℕ}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hR : R ∈ (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).support) (j : Fin mbar)
    (p : Fin n × Fin w) :
    (R j p).natAbs ≤ 1 := by
  rcases (mem_support_sampleBinaryTrapdoor_iff mbar n w R).mp hR j p with h | h <;>
    simp [h]

private def transposeEquiv (α β γ : Type*) : _root_.Matrix α β γ ≃ _root_.Matrix β α γ where
  toFun M := Mᵀ
  invFun M := Mᵀ
  left_inv M := M.transpose_transpose
  right_inv M := M.transpose_transpose

private theorem coe_lhlBound (n mbar w : ℕ) :
    (lhlBound n mbar w : ℝ) =
      (Fintype.card (Fin n × Fin w) : ℝ) *
        Real.sqrt (((2 ^ w : ℕ) : ℝ) ^ n / (2 : ℝ) ^ mbar) / 2 := by
  simp only [lhlBound, Fintype.card_prod, Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_pow, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_mul]

open Classical in
/-- Leftover-hash regularity for uniform binary trapdoors: `(Abar, Abar * R)` is within
`lhlBound n mbar w` of the uniform distribution on
`Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))`. -/
theorem closeTo_mul_binaryTrapdoor_uniform (n mbar w : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  let tr :
      (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin n × Fin w) (Fin n) (ZMod (2 ^ w))) ≃
      (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :=
    Equiv.prodCongr (transposeEquiv _ _ _) (transposeEquiv _ _ _)
  have hdist :
      dist
        ((PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin n × Fin w) (Fin mbar) Bool)).map fun r =>
            (A, r.map (fun bit => (bit.toNat : ZMod (2 ^ w))) * A))
        ((PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin n × Fin w) (Fin n) (ZMod (2 ^ w)))).map
            (A, ·)) ≤
        (lhlBound n mbar w : ℝ) := by
    rw [coe_lhlBound]
    exact SubsetSum.dist_mul_le (q := 2 ^ w) (m := mbar) (d := n) (Rows := Fin n × Fin w)
  have hclose := (closeTo_of_dist_le hdist).map tr
  have hlhs :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (_root_.Matrix (Fin n × Fin w) (Fin mbar) Bool)).map fun r =>
          (A, r.map (fun bit => (bit.toNat : ZMod (2 ^ w))) * A)).map tr =
      (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))) := by
    rw [PMF.map_bind]
    relabel_uniform (transposeEquiv (Fin mbar) (Fin n) (ZMod (2 ^ w))) with A
    simp only [sampleBinaryTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    relabel_uniform (transposeEquiv (Fin n × Fin w) (Fin mbar) Bool) with r
    simp only [tr, transposeEquiv, Equiv.prodCongr_apply, Equiv.coe_fn_mk, Prod.map_apply,
      _root_.Matrix.transpose_mul, _root_.Matrix.transpose_map, _root_.Matrix.map_map,
      Function.comp_def, Int.cast_natCast]
  have hrhs :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (_root_.Matrix (Fin n × Fin w) (Fin n) (ZMod (2 ^ w)))).map
          (A, ·)).map tr =
      PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) := by
    have hprod :
        ((PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin n × Fin w) (Fin n) (ZMod (2 ^ w)))).map
            (A, ·)) =
        PMF.uniformOfFintype
          (_root_.Matrix (Fin mbar) (Fin n) (ZMod (2 ^ w)) ×
            _root_.Matrix (Fin n × Fin w) (Fin n) (ZMod (2 ^ w))) :=
      PMF.uniformOfFintype_prod _ _
    rw [hprod, PMF.uniformOfFintype_map_equiv tr]
  rwa [hlhs, hrhs] at hclose

/-- Shift invariance of trapdoor leftover-hash regularity: adding any independent integer matrix
`S` to a uniform binary trapdoor `B` preserves the `lhlBound n mbar w` closeness of
`(Abar, Abar * (B + S))` to uniform. -/
theorem closeTo_mul_add_binaryTrapdoor_uniform (n mbar w : ℕ)
    (μ : PMF (_root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (μ.bind fun S =>
          (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun B => B + S).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  have hpoint (S : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
      CloseTo
        ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
          (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun B =>
            (Abar, Abar * (B + S).map (Int.cast : ℤ → ZMod (2 ^ w))))
        (PMF.uniformOfFintype
          (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
            _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
        (lhlBound n mbar w) := by
    let shift :
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) ≃
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) :=
      { toFun := fun p => (p.1, p.2 + p.1 * S.map (Int.cast : ℤ → ZMod (2 ^ w)))
        invFun := fun p => (p.1, p.2 - p.1 * S.map (Int.cast : ℤ → ZMod (2 ^ w)))
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
    have h := (closeTo_mul_binaryTrapdoor_uniform n mbar w).map shift
    rw [PMF.uniformOfFintype_map_equiv shift] at h
    have hlhs :
        ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
          (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun R =>
            (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w)))).map shift =
        (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
          (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun B =>
            (Abar, Abar * (B + S).map (Int.cast : ℤ → ZMod (2 ^ w))) := by
      rw [PMF.map_bind]
      refine congrArg _ (funext fun Abar => ?_)
      rw [PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun B => ?_)
      have hmap : (B + S).map (Int.cast : ℤ → ZMod (2 ^ w)) =
          B.map (Int.cast : ℤ → ZMod (2 ^ w)) + S.map (Int.cast : ℤ → ZMod (2 ^ w)) := by
        ext j p
        simp
      simp [shift, hmap, _root_.Matrix.mul_add]
    rwa [hlhs] at h
  have havg := CloseTo.bind_right μ (fun S _ => hpoint S)
  rw [PMF.bind_const] at havg
  convert havg using 1
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  pmf_swap

private def cbdTail (k : ℕ) (bits : Fin (2 * k + 1) → Bool) : ℤ :=
  (((List.ofFn bits).take k).count true : ℤ) - ((List.ofFn bits).drop k).count true

private theorem eval_sampleCenteredBinomial_succ (k : ℕ) :
    ProbComp.eval (ProbComp.sampleCenteredBinomial (k + 1)) =
      ProbComp.eval ((fun p : Bool × (Fin (2 * k + 1) → Bool) =>
        (p.1.toNat : ℤ) + cbdTail k p.2) <$>
        ProbComp.uniform (Bool × (Fin (2 * k + 1) → Bool))) := by
  rw [ProbComp.eval_sampleCenteredBinomial_eq_map, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    BitString.uniformList_succ, ProbComp.eval_map, ProbComp.eval_uniform,
    ← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  simp only [BitString.uniformList, PMF.map_comp, Function.comp_def]
  refine congrArg (fun f => PMF.map f _) (funext fun bits => ?_)
  cases b
  · simp [cbdTail]
  · simp only [List.take_succ_cons, List.drop_succ_cons, cbdTail, Bool.toNat_true,
      List.count_cons_self]
    omega

private theorem eval_sampleTrapdoorMatrix_succ (mbar n w k : ℕ) :
    ProbComp.eval (sampleTrapdoorMatrix mbar n w (k + 1)) =
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin mbar) (Fin n × Fin w) (Fin (2 * k + 1) → Bool))).bind fun T =>
        (ProbComp.eval (sampleBinaryTrapdoor mbar n w)).map fun B => B + T.map (cbdTail k) := by
  let α := Bool × (Fin (2 * k + 1) → Bool)
  let g : α → ℤ := fun p => (p.1.toNat : ℤ) + cbdTail k p.2
  have hinner :
      ProbComp.eval (OracleComp.replicateFin w (ProbComp.sampleCenteredBinomial (k + 1))) =
        ProbComp.eval ((fun (v : Fin w → α) j => g (v j)) <$> ProbComp.uniform (Fin w → α)) := by
    rw [OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_congr fun _ =>
        eval_sampleCenteredBinomial_succ k,
      ← OracleComp.replicateFin_eq_pi, ProbComp.eval_replicateFin_map_coords,
      OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_uniform, ProbComp.eval_map,
      ProbComp.eval_uniform]
  have hrow : ProbComp.eval (sampleTrapdoorRow n w (k + 1)) =
      ProbComp.eval ((fun (row : Fin n × Fin w → α) p => g (row p)) <$>
        ProbComp.uniform (Fin n × Fin w → α)) := by
    unfold sampleTrapdoorRow
    rw [ProbComp.eval_map, OracleComp.replicateFin_eq_pi,
      ProbComp.eval_pi_congr fun _ => hinner, ← OracleComp.replicateFin_eq_pi,
      ProbComp.eval_replicateFin_map_coords, OracleComp.replicateFin_eq_pi,
      ProbComp.eval_pi_uniform, PMF.map_comp, ProbComp.eval_map, ProbComp.eval_uniform]
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin n) (Fin w) α).symm, PMF.map_comp]
    rfl
  have hmat : ProbComp.eval (sampleTrapdoorMatrix mbar n w (k + 1)) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n × Fin w) α)).map
        (fun M j p => g (M j p)) := by
    unfold sampleTrapdoorMatrix _root_.Matrix
    rw [OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_congr fun _ => hrow,
      ← OracleComp.replicateFin_eq_pi, ProbComp.eval_replicateFin_map_coords,
      OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_uniform]
    rfl
  let splitEquiv :
      _root_.Matrix (Fin mbar) (Fin n × Fin w) α ≃
        _root_.Matrix (Fin mbar) (Fin n × Fin w) (Fin (2 * k + 1) → Bool) ×
        _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool :=
    { toFun := fun M =>
        (_root_.Matrix.of fun j p => (M j p).2, _root_.Matrix.of fun j p => (M j p).1)
      invFun := fun P => _root_.Matrix.of fun j p => (P.2 j p, P.1 j p)
      left_inv := fun M => by ext j p <;> rfl
      right_inv := fun ⟨T, B⟩ => by ext j p <;> rfl }
  rw [hmat]
  simp only [sampleBinaryTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  relabel_uniform splitEquiv with M

/-- Leftover-hash regularity for centered-binomial trapdoors `sampleTrapdoorMatrix mbar n w η`:
for every `1 ≤ η`, `(Abar, Abar * R)` is within `lhlBound n mbar w` of uniform. -/
theorem closeTo_mul_sampleTrapdoorMatrix_uniform (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (ProbComp.eval (sampleTrapdoorMatrix mbar n w η)).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hη
  have h := closeTo_mul_add_binaryTrapdoor_uniform n mbar w
    ((PMF.uniformOfFintype
      (_root_.Matrix (Fin mbar) (Fin n × Fin w) (Fin (2 * k + 1) → Bool))).map
      fun T => T.map (cbdTail k))
  convert h using 1
  congr 1 with Abar
  rw [eval_sampleTrapdoorMatrix_succ, PMF.bind_map]
  rfl

/-- Statistical regularity of `GenTrap` ([MicciancioPeikert2012], Section 5.2, Algorithm 1,
numbering following IACR ePrint 2011/501): for every `1 ≤ η` and every tag `H`, the public matrix
of `genTrap n mbar w η H` is within `lhlBound n mbar w` of the uniform distribution. -/
theorem closeTo_genTrap_fst_uniform (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo
      ((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst)
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  let assemble :
      (_root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))) ≃
      _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) :=
    { toFun := fun pair => _root_.Matrix.fromCols pair.1 (H * gadgetMatrix w - pair.2)
      invFun := fun A => (A.toCols₁, H * gadgetMatrix w - A.toCols₂)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun _ => by simp [sub_sub_cancel] }
  have h := (closeTo_mul_sampleTrapdoorMatrix_uniform n mbar w hη).map assemble
  rw [PMF.uniformOfFintype_map_equiv assemble] at h
  convert h using 1
  simp only [genTrap, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleMatrix, PMF.map_bind,
    PMF.map_comp, PMF.pure_map, Function.comp_def, assemble, Equiv.coe_fn_mk, taggedMatrix,
    taggedRightBlock]
  refine congrArg _ (funext fun Abar => congrArg _ (funext fun R => ?_))
  refine congrArg PMF.pure ?_
  congr 1

/-- Statistical regularity of `GenTrap` relative to `genTrapIdeal`: for every `1 ≤ η` and every
tag `H`, the public matrix of `genTrap n mbar w η H` is within `lhlBound n mbar w` of
`genTrapIdeal n mbar w H`. -/
theorem closeTo_genTrap_fst_genTrapIdeal (n mbar w : ℕ) {η : ℕ} (hη : 1 ≤ η)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo
      ((ProbComp.eval (genTrap n mbar w η H)).map Prod.fst)
      (ProbComp.eval (genTrapIdeal n mbar w H))
      (lhlBound n mbar w) := by
  simpa only [eval_genTrapIdeal_eq_uniform] using closeTo_genTrap_fst_uniform n mbar w hη H

open Filter in
/-- Asymptotic negligibility of `lhlBound`: if `n κ * w κ` is polynomially bounded and
`w κ * n κ + 2 * κ ≤ mbar κ` eventually, then `lhlBound (n κ) (mbar κ) (w κ)` is negligible. -/
theorem negligible_lhlBound {n mbar w : ℕ → ℕ}
    (hcount : PolynomiallyBounded fun κ => n κ * w κ)
    (hmargin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ) :
    Negligible fun κ => lhlBound (n κ) (mbar κ) (w κ) := by
  have := negligible_mul_sqrt_pow_two_div_pow_two hcount hmargin
  have hle : ∀ κ, lhlBound (n κ) (mbar κ) (w κ) ≤
      ((n κ * w κ : ℕ) : ℝ≥0) * NNReal.sqrt ((2 : ℝ≥0) ^ (w κ * n κ) / 2 ^ mbar κ) :=
    fun κ => div_le_self (by positivity) (by norm_num)
  negligible using hle

end Cslib.Crypto.LWE.Trapdoor
