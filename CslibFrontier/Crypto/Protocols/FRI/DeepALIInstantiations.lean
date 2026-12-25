/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.DeepALI
import CslibFrontier.Crypto.Protocols.FRI.Concrete
import CslibFrontier.Crypto.Protocols.FRI.FieldCodecs
import CslibFrontier.Crypto.Protocols.FRI.SmallPrimeFields
import CslibFrontier.Crypto.Protocols.PolynomialIOP.Subgroup
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameterized DEEP-ALI Constraint Systems and Small-Prime Boundary Witnesses

Generic parameterized `DeepALISystem` constructions built on
`CslibFrontier.Crypto.Protocols.FRI.DeepALI` and `deepALIOodDom`, together with concrete
small-prime instantiation and admission-boundary witnesses over `GoldilocksExt2`, `BabyBearExt4`,
and `KoalaBearExt4`:

1. **2-Column Nonlinear Degree-2 AIR (`quadraticAirDeepALISystem`)**: generic over any finite
   field `F` with `params.d = logN + 3` and `params.dim 0 = 2 ^ logN`, enforcing boundary
   constraints `T₀(1) = pub0`, `T₁(1) = pub1`, `T₁(ω_H^{N-1}) = pubOut` and nonlinear step
   transitions `T₀(ω_H X) = T₁(X)`, `T₁(ω_H X) = T₀(X) * T₁(X) + 1`, with exact iff
   satisfiability (`quadraticAirDeepALISystem_satisfiable_iff`).
2. **4-Column Affine-Recurrence System (`affineRecurrenceDeepALISystem`)**: generic over any
   finite field `F` (`w = 4, M = 6, c = 6, q_extra = 0`), enforcing multiplication gate
   `a * b = c`, grand-product step linking with `(β, γ)`, boundary checks `a(1) = pub0`,
   `Z(1) = 1`, `a(ω_H^{N-1}) = pubOut`, and step recurrence `a(ω_H X) = 3 a(X) + pub1 + 5`, with
   output pinning (`affineRecurrenceDeepALISystem_pubOut_eq`) and unconditional satisfiable and
   unsatisfiable non-vacuity (`affineRecurrenceDeepALISystem_exists_satisfiable`,
   `affineRecurrenceDeepALISystem_exists_not_satisfiable`).
3. **Small-Prime Boundary & Admission Witnesses**: inline `private example`s instantiating
   `goldilocksExt2FRIParams`, `babyBearExt4FRIParams`, `koalaBearExt4FRIParams`, the field codecs,
   `deepALIGame`, and `friBatchBCS_romSoundness_succWithin_of_{unique,johnson_eta}` (all in
   `Cslib.Crypto.Protocols.FRI`) at `N = 2 ^ 14, d = 17, m = 14, q = 123`, checking:
   * `< 1` adaptive UDR soundness RHS on `deepALIGame`,
   * completeness and conjecture-free Johnson (`η = 1 / 100, α = 37 / 100`) soundness on
     `deepALIGame`, and
   * admitted `WithinBCSProverQueries` provers, out-of-language inputs
     (`stmt ∉ params.batchProximityLang t e`), and `< 1` total `bcsROMError` in both the
     unique-decoding (`e = 57343`) and conjecture-free Johnson (`e = 82575, η = 1 / 100`) regimes.

## Scope

* **Library instantiations:** these constructions and witnesses instantiate the abstract
  `DeepALISystem`, `deepALIGame`, and standalone compiled `friSmoothBatchIOP` BCS-ROM interfaces
  of this library (not an end-to-end BCS compilation of `deepALIGame`, and not concrete wire or
  transcript parsers).
* **Proximity regimes:** every proximity bound exercised here is unconditional—either within the
  unique-decoding radius or within the conjecture-free Guruswami–Sudan / Johnson `1 - √ρ - η`
  regime (using this library's explicit Siegel constants for batched FRI). No capacity-regime
  correlated-agreement conjecture is assumed.
* **Out of scope:** proof-of-work grinding and concrete Fiat–Shamir hash instantiations are outside
  the scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.quadraticAirDeepALISystem`, `quadraticAirStepSeq`: generic 2-column
  nonlinear degree-2 AIR `DeepALISystem` and deterministic recurrence.
* `Cslib.Crypto.Protocols.FRI.affineRecurrenceDeepALISystem`, `affineStepSeq`: generic 4-column
  affine-recurrence `DeepALISystem` and deterministic recurrence.

## Main results

* `Cslib.Crypto.Protocols.FRI.quadraticAirDeepALISystem_pubOut_eq`,
  `quadraticAirDeepALISystem_satisfiable_iff`: exact AIR output pinning and satisfiability
  characterization.
* `Cslib.Crypto.Protocols.FRI.affineRecurrenceDeepALISystem_pubOut_eq`,
  `affineRecurrenceDeepALISystem_exists_satisfiable`,
  `affineRecurrenceDeepALISystem_exists_not_satisfiable`: affine-recurrence output pinning and
  unconditional satisfiable/unsatisfiable non-vacuity.

## References

* [E. Ben-Sasson, L. Goldberg, S. Kopparty, S. Saraf,
  *DEEP-FRI: Sampling Outside the Box Improves Soundness*][BenSassonGoldbergKoppartySaraf2020]
  (locator not verified).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
  (locator not verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  (locator not verified).
* Polygon Zero, *Plonky2: Fast Recursive Arguments with PLONK and FRI*, 2022 (locator not
  verified).
* Polygon Zero, *Plonky3* (`baby-bear`, `koala-bear`, `fri`, `uni-stark`; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open Polynomial Finset
open Cslib.Crypto Cslib.Crypto.Protocols.PolynomialIOP
open Cslib.Crypto.Protocols.BCS Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Shared Private Plumbing -/

private theorem dim0_of_stepLog_one {F : Type} [Field F] {params : FRISmoothParams F}
    (hstep : params.stepLog = fun _ => 1) (hk : params.kFinal = 1) :
    params.dim 0 = 2 ^ params.m := by
  simp only [FRISmoothParams.dim, FRISmoothParams.totalLog, FRISmoothParams.cumLog, hk, hstep,
    friCumLog_const_one le_rfl, friCumLog_zero, Nat.sub_zero, one_mul]

private theorem ood_card_bound {logN maxLog a b c cardF base k : ℕ}
    (hlog : logN ≤ maxLog) (hsmall : a * (8 * 2 ^ maxLog) + (b * 2 ^ maxLog + c) < base ^ k)
    (hbase : base ^ k < cardF) :
    a * 2 ^ (logN + 3) + (b * 2 ^ logN + c) < cardF := by
  have hpow : 2 ^ logN ≤ 2 ^ maxLog := Nat.pow_le_pow_right (by omega) hlog
  have hpow3 : 2 ^ (logN + 3) = 8 * 2 ^ logN := by rw [pow_add]; ring
  rw [hpow3]
  have h1 : a * (8 * 2 ^ logN) ≤ a * (8 * 2 ^ maxLog) :=
    Nat.mul_le_mul_left a (Nat.mul_le_mul_left 8 hpow)
  have h2 : b * 2 ^ logN ≤ b * 2 ^ maxLog := Nat.mul_le_mul_left b hpow
  omega

private theorem constraintDegBound_X_some_sub_C {F : Type*} [Field F] {M : ℕ}
    (u : Fin M) (c : F) (k : ℕ) :
    constraintDegBound (MvPolynomial.X (some u) - MvPolynomial.C c) k ≤ k := by
  refine (constraintDegBound_sub_le _ _ k).trans ?_
  simp only [constraintDegBound_X_some, constraintDegBound_C]
  omega

private theorem constraintDegBound_X_none_sub_C {F : Type*} [Field F] {M : ℕ}
    (c : F) (k : ℕ) :
    constraintDegBound (MvPolynomial.X (none : Option (Fin M)) - MvPolynomial.C c) k ≤ 1 := by
  refine (constraintDegBound_sub_le _ _ k).trans ?_
  simp only [constraintDegBound_X_none, constraintDegBound_C]
  omega

private theorem constraintDegBound_trans_mul_lt {F : Type*} [Field F] {M : ℕ}
    {p : MvPolynomial (Option (Fin M)) F} {c : F} {k : ℕ}
    (hp : constraintDegBound p k ≤ 2 * k) :
    constraintDegBound ((MvPolynomial.X none - MvPolynomial.C c) * p) k <
      k + (1 + 1) * (k + 1) := by
  refine (constraintDegBound_mul_le _ _ k).trans_lt ?_
  have h1 := constraintDegBound_X_none_sub_C (M := M) c k
  omega

private theorem evalConstraintPoint_eq_zero_of_isValidWitness {F : Type} [Field F]
    {w M c_num q_extra : ℕ} {sys : DeepALISystem F w M c_num q_extra} {P : Fin w → F[X]}
    (hP : sys.IsValidWitness P) (m : Fin c_num) {x : F} (hz : (sys.zerofier m).eval x = 0) :
    sys.evalConstraintPoint m x
      (fun u => (P (sys.maskCol u)).eval (sys.maskShift u * x)) = 0 := by
  rcases hP.2 m with ⟨q, hq⟩
  rw [← sys.eval_evalMaskPoly, hq, eval_mul, hz, zero_mul]

private theorem root_pow_sub_one_eq_zero {F : Type*} [CommRing F] {N : ℕ} {ωH : F}
    (hω : IsPrimitiveRoot ωH N) (k : ℕ) : (ωH ^ k) ^ N - 1 = 0 := by
  rw [← pow_mul, mul_comm k, pow_mul, hω.pow_eq_one, one_pow, sub_self]

private theorem root_pow_sub_last_ne_zero {F : Type*} [CommRing F] {N : ℕ} {ωH : F}
    (hω : IsPrimitiveRoot ωH N) {k : ℕ} (hk : k + 1 < N) :
    ωH ^ k - ωH ^ (N - 1) ≠ 0 :=
  sub_ne_zero.mpr fun heq => by
    have := hω.pow_inj (by omega) (by omega) heq
    omega

private theorem degree_subgroupInterp_lt_succ {F : Type*} [Field F] {N : ℕ}
    (ωH : F) (f : Fin N → F) :
    (subgroupInterp N ωH f).degree < (N + 1 : ℕ) :=
  lt_of_le_of_lt (degree_le_natDegree.trans (Nat.cast_le.mpr (natDegree_subgroupInterp_le ωH f)))
    (Nat.cast_lt.mpr (by omega))

private theorem X_pow_sub_C_one_dvd_iff {F : Type*} [Field F] {N : ℕ} [NeZero N] {ωH : F}
    (hω : IsPrimitiveRoot ωH N) (p : F[X]) :
    (Polynomial.X ^ N - Polynomial.C 1) ∣ p ↔ ∀ i : Fin N, p.eval (subgroupNodes N ωH i) = 0 := by
  rw [map_one]
  exact X_pow_sub_one_dvd_iff hω p

private theorem lagrangeBasis_zero_mul_cancel {F : Type*} [Field F] {N : ℕ} [NeZero N] {ωH : F}
    (hω : IsPrimitiveRoot ωH N) (β γ : F) (j : Fin N) :
    (Lagrange.basis (Finset.univ : Finset (Fin N)) (subgroupNodes N ωH) 0).eval
        (subgroupNodes N ωH j) *
      (-(β + γ) + β * subgroupNodes N ωH j + γ) = 0 := by
  by_cases hj : j = 0
  · subst hj
    rw [Lagrange.eval_basis_self (subgroupNodes_injective hω).injOn (Finset.mem_univ _)]
    simp only [one_mul, subgroupNodes, Fin.val_zero, pow_zero, mul_one]
    ring
  · rw [Lagrange.eval_basis_of_ne (v := subgroupNodes N ωH) (Ne.symm hj) (Finset.mem_univ j),
      zero_mul]

private theorem two_pow_div_two_pow_add_three (logN : ℕ) :
    ((2 ^ logN : ℕ) : ℝ) / (2 ^ (logN + 3) : ℝ) = (1 / 8 : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num,
    div_mul_eq_div_div, div_self (pow_ne_zero logN (by norm_num))]

private theorem sqrt_one_eighth_le : Real.sqrt (1 / 8 : ℝ) ≤ 36 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem ceil_thirty_seven_hundredths_ge :
    48496 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := by
  by_contra hlt
  have h1 : (⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ : ℝ) < 48496 := by
    exact_mod_cast Nat.lt_of_not_ge hlt
  have h2 : (48496 : ℝ) ≤ (37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ) := by norm_num
  linarith [Nat.le_ceil ((37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ))]

private theorem johnson_alpha_14 :
    Real.sqrt (((2 ^ 14 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ)) + 1 / 100 ≤ 37 / 100 := by
  rw [two_pow_div_two_pow_add_three]
  linarith [sqrt_one_eighth_le]

private theorem johnson_interp_14 :
    2 ^ 14 + 1 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := by
  have h : 48496 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := ceil_thirty_seven_hundredths_ge
  omega

private theorem johnson_list_14 :
    2 ^ (14 + 3) * 2 ^ 14 < ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ ^ 2 := by
  have h1 : 2 ^ (14 + 3) * 2 ^ 14 < 48496 ^ 2 := by decide
  have h2 : 48496 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := ceil_thirty_seven_hundredths_ge
  nlinarith

private theorem johnson_e_14 :
    ((82575 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ) ≤
      1 - Real.sqrt (((2 ^ 14 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ)) - 1 / 100 := by
  rw [two_pow_div_two_pow_add_three]
  have hnum : ((82575 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ) ≤ 1 - 36 / 100 - 1 / 100 := by norm_num
  linarith [sqrt_one_eighth_le]

private theorem ennreal_div_le_of_mul_le {a b n d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ n * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (n : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hb' : (b : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hd' : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← ENNReal.coe_natCast a, ← ENNReal.coe_natCast b, ← ENNReal.coe_natCast n,
    ← ENNReal.coe_natCast d, ← ENNReal.coe_div hb', ← ENNReal.coe_div hd', ENNReal.coe_le_coe,
    div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]
  exact_mod_cast h

/-! ### 1. Parameterized 2-Column Nonlinear Degree-2 AIR `DeepALISystem` -/

private def quadraticAirMaskCol : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

private def quadraticAirMaskShift {F : Type} [One F] (ωH : F) : Fin 4 → F
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => ωH
  | ⟨3, _⟩ => ωH

private noncomputable def quadraticAirConstraints {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut : F) : Fin 5 → MvPolynomial (Option (Fin 4)) F
  | ⟨0, _⟩ => MvPolynomial.X (some 0) - MvPolynomial.C pub0
  | ⟨1, _⟩ => MvPolynomial.X (some 1) - MvPolynomial.C pub1
  | ⟨2, _⟩ =>
    (MvPolynomial.X none - MvPolynomial.C (ωH ^ (2 ^ logN - 1))) *
      (MvPolynomial.X (some 2) - MvPolynomial.X (some 1))
  | ⟨3, _⟩ =>
    (MvPolynomial.X none - MvPolynomial.C (ωH ^ (2 ^ logN - 1))) *
      (MvPolynomial.X (some 3) -
        (MvPolynomial.X (some 0) * MvPolynomial.X (some 1) + MvPolynomial.C 1))
  | ⟨4, _⟩ => MvPolynomial.X (some 1) - MvPolynomial.C pubOut

private noncomputable def quadraticAirZerofiers {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    Fin 5 → F[X]
  | ⟨0, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨1, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨2, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨3, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨4, _⟩ => Polynomial.X - Polynomial.C (ωH ^ (2 ^ logN - 1))

private theorem quadraticAirZerofiers_monic {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    ∀ m : Fin 5, (quadraticAirZerofiers logN ωH m).Monic
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => monic_X_sub_C _
  | ⟨2, _⟩ | ⟨3, _⟩ => monic_X_pow_sub_C 1 (Nat.two_pow_pos logN).ne'

private theorem quadraticAirZerofiers_sum_natDegree {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    (∑ m : Fin 5, (quadraticAirZerofiers logN ωH m).natDegree) = 2 * 2 ^ logN + 3 := by
  rw [Fin.sum_univ_five]
  have h0 : (quadraticAirZerofiers logN ωH 0).natDegree = 1 := natDegree_X_sub_C 1
  have h1 : (quadraticAirZerofiers logN ωH 1).natDegree = 1 := natDegree_X_sub_C 1
  have h2 : (quadraticAirZerofiers logN ωH 2).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
  have h3 : (quadraticAirZerofiers logN ωH 3).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
  have h4 : (quadraticAirZerofiers logN ωH 4).natDegree = 1 := natDegree_X_sub_C _
  rw [h0, h1, h2, h3, h4]
  omega

private theorem quadraticAirConstraints_degBound {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut : F) :
    ∀ m : Fin 5,
      constraintDegBound (quadraticAirConstraints logN ωH pub0 pub1 pubOut m) (2 ^ logN) <
        (quadraticAirZerofiers logN ωH m).natDegree + (1 + 1) * (2 ^ logN + 1)
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => by
    dsimp only [quadraticAirConstraints, quadraticAirZerofiers]
    rw [natDegree_X_sub_C]
    exact (constraintDegBound_X_some_sub_C _ _ _).trans_lt (by omega)
  | ⟨2, _⟩ => by
    dsimp only [quadraticAirConstraints, quadraticAirZerofiers]
    rw [natDegree_X_pow_sub_C]
    refine constraintDegBound_trans_mul_lt ?_
    have h2 := constraintDegBound_sub_le
      (MvPolynomial.X (some (2 : Fin 4)) : MvPolynomial (Option (Fin 4)) F)
      (MvPolynomial.X (some 1)) (2 ^ logN)
    simp only [constraintDegBound_X_some] at h2
    omega
  | ⟨3, _⟩ => by
    dsimp only [quadraticAirConstraints, quadraticAirZerofiers]
    rw [natDegree_X_pow_sub_C]
    refine constraintDegBound_trans_mul_lt ?_
    have h2 := constraintDegBound_sub_le
      (MvPolynomial.X (some (3 : Fin 4)) : MvPolynomial (Option (Fin 4)) F)
      (MvPolynomial.X (some 0) * MvPolynomial.X (some 1) + MvPolynomial.C 1) (2 ^ logN)
    have h3 := constraintDegBound_add_le
      (MvPolynomial.X (some (0 : Fin 4)) * MvPolynomial.X (some 1) :
        MvPolynomial (Option (Fin 4)) F) (MvPolynomial.C 1) (2 ^ logN)
    have h4 := constraintDegBound_mul_le
      (MvPolynomial.X (some (0 : Fin 4)) : MvPolynomial (Option (Fin 4)) F)
      (MvPolynomial.X (some 1)) (2 ^ logN)
    simp only [constraintDegBound_X_some, constraintDegBound_C] at h2 h3 h4
    omega

/-- Generic parameterized 2-column nonlinear degree-2 AIR `DeepALISystem`
(`w = 2, M = 4, c = 5, q_extra = 1`) over any finite field `F` with `params.d = logN + 3`,
`params.dim 0 = 2 ^ logN`, subgroup generator `ωH`, and out-of-domain sampling set `deepALIOodDom`.
Enforces `T₀(1) = pub0`, `T₁(1) = pub1`, `T₀(ω_H X) = T₁(X)`, `T₁(ω_H X) = T₀(X) * T₁(X) + 1` on
`H \ {ω_H^{N-1}}`, and `T₁(ω_H^{N-1}) = pubOut`. -/
noncomputable def quadraticAirDeepALISystem {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut : F)
    (hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F) :
    DeepALISystem F 2 4 5 1 where
  params := params
  maskCol := quadraticAirMaskCol
  maskShift := quadraticAirMaskShift ωH
  constraintPoly := quadraticAirConstraints logN ωH pub0 pub1 pubOut
  zerofier := quadraticAirZerofiers logN ωH
  hzerofier_monic := quadraticAirZerofiers_monic logN ωH
  hquot_deg := fun m => by
    rw [hdim]
    exact quadraticAirConstraints_degBound logN ωH pub0 pub1 pubOut m
  oodDom := deepALIOodDom params (quadraticAirMaskShift ωH) (quadraticAirZerofiers logN ωH)
  hood_nonempty := by
    refine Finset.card_pos.mp ?_
    have hge :=
      card_deepALIOodDom_ge params (quadraticAirMaskShift ωH) (quadraticAirZerofiers logN ωH)
    rw [hd, quadraticAirZerofiers_sum_natDegree] at hge
    omega
  hood_coset := fun _ hz => deepALIOodDom_avoids_coset _ _ _ hz
  hood_mask := fun _ hz => deepALIOodDom_avoids_mask _ _ _ hz
  hood_zerofier := fun _ hz m =>
    deepALIOodDom_avoids_zerofier _ _ _ hz (quadraticAirZerofiers_monic logN ωH m).ne_zero

/-- Underlying FRI parameters of `quadraticAirDeepALISystem`. -/
@[simp] theorem quadraticAirDeepALISystem_params {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut : F)
    (hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F) :
    (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).params = params := by
  unfold quadraticAirDeepALISystem
  rfl

/-- Deterministic nonlinear degree-2 AIR step recurrence:
`(t0_0, t1_0) = (pub0, pub1)`, `(t0_{i+1}, t1_{i+1}) = (t1_i, t0_i * t1_i + 1)`. -/
@[expose] def quadraticAirStepSeq {F : Type*} [Ring F] (pub0 pub1 : F) : ℕ → F × F
  | 0 => (pub0, pub1)
  | i + 1 =>
    let cur := quadraticAirStepSeq pub0 pub1 i
    (cur.2, cur.1 * cur.2 + 1)

/-- Every valid witness for `quadraticAirDeepALISystem` forces `pubOut` to equal the deterministic
`(2 ^ logN - 1)`-th recurrence output `(quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2`. -/
theorem quadraticAirDeepALISystem_pubOut_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) {pub0 pub1 pubOut : F}
    {hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F}
    {P : Fin 2 → F[X]}
    (hP : (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut
      hcard).IsValidWitness P) :
    pubOut = (quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2 := by
  set sys := quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard
  have hNpos : 1 ≤ 2 ^ logN := Nat.one_le_two_pow
  have hstep : ∀ i : ℕ, i < 2 ^ logN →
      (P 0).eval (ωH ^ i) = (quadraticAirStepSeq pub0 pub1 i).1 ∧
      (P 1).eval (ωH ^ i) = (quadraticAirStepSeq pub0 pub1 i).2 := by
    intro i
    induction i with
    | zero =>
      intro _
      have hev0 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨0, by decide⟩ (x := 1) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_X,
          eval_C, sub_self])
      have hev1 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨1, by decide⟩ (x := 1) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_X,
          eval_C, sub_self])
      simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
        quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul,
        sub_eq_zero] at hev0 hev1
      simpa only [pow_zero, quadraticAirStepSeq] using And.intro hev0 hev1
    | succ k ih =>
      intro hk1
      obtain ⟨ht0, ht1⟩ := ih (by omega)
      have hc2 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨2, by decide⟩ (x := ωH ^ k) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_pow,
          eval_X, eval_C, root_pow_sub_one_eq_zero hω k])
      have hc3 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨3, by decide⟩ (x := ωH ^ k) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_pow,
          eval_X, eval_C, root_pow_sub_one_eq_zero hω k])
      simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
        quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_mul, map_sub,
        map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some,
        one_mul] at hc2 hc3
      rw [← pow_succ'] at hc2 hc3
      have hne := root_pow_sub_last_ne_zero hω hk1
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left hne)
      have h3 := sub_eq_zero.mp ((mul_eq_zero.mp hc3).resolve_left hne)
      simp only [quadraticAirStepSeq]
      exact ⟨h2.trans ht1, by rw [h3, ht0, ht1]⟩
  have h4 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨4, by decide⟩
    (x := ωH ^ (2 ^ logN - 1)) (by
      simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_X, eval_C,
        sub_self])
  simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
    quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, sub_eq_zero] at h4
  exact h4.symm.trans (hstep (2 ^ logN - 1) (by omega)).2

/-- **Exact satisfiability characterization for `quadraticAirDeepALISystem`**: the system is
satisfiable iff `pubOut` equals `(quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2`. -/
theorem quadraticAirDeepALISystem_satisfiable_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) (pub0 pub1 pubOut : F)
    {hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F} :
    (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).Satisfiable ↔
      pubOut = (quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2 := by
  refine ⟨fun ⟨_, hP⟩ => quadraticAirDeepALISystem_pubOut_eq hω hP, fun hout => ?_⟩
  set sys := quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard
  have hNpos : 0 < 2 ^ logN := Nat.two_pow_pos logN
  have : NeZero (2 ^ logN) := ⟨hNpos.ne'⟩
  let f0 : Fin (2 ^ logN) → F := fun i => (quadraticAirStepSeq pub0 pub1 i.val).1
  let f1 : Fin (2 ^ logN) → F := fun i => (quadraticAirStepSeq pub0 pub1 i.val).2
  let P : Fin 2 → F[X] := fun
    | ⟨0, _⟩ => subgroupInterp (2 ^ logN) ωH f0 | ⟨1, _⟩ => subgroupInterp (2 ^ logN) ωH f1
  have hP0 : P 0 = subgroupInterp (2 ^ logN) ωH f0 := rfl
  have hP1 : P 1 = subgroupInterp (2 ^ logN) ωH f1 := rfl
  have hstep_val {i : Fin (2 ^ logN)} (hl : i.val ≠ 2 ^ logN - 1) : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨P, fun i => by
      rw [show sys.params.dim 0 = 2 ^ logN from hdim]
      match i with
      | ⟨0, _⟩ => exact degree_subgroupInterp_lt_succ ωH f0
      | ⟨1, _⟩ => exact degree_subgroupInterp_lt_succ ωH f1,
    fun | ⟨0, _⟩ => ?_ | ⟨1, _⟩ => ?_ | ⟨2, _⟩ => ?_ | ⟨3, _⟩ => ?_ | ⟨4, _⟩ => ?_⟩
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, hP0, subgroupNodes,
      pow_zero, f0, quadraticAirStepSeq, sub_self] using
      congrArg (· - pub0) (eval_subgroupInterp hω f0 ⟨0, hNpos⟩)
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, hP1, subgroupNodes,
      pow_zero, f1, quadraticAirStepSeq, sub_self] using
      congrArg (· - pub1) (eval_subgroupInterp hω f1 ⟨0, hNpos⟩)
  · refine (X_pow_sub_C_one_dvd_iff hω _).mpr fun i => ?_
    rw [sys.eval_evalMaskPoly]
    simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_mul, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some, one_mul,
      hP0, hP1]
    by_cases hl : i.val = 2 ^ logN - 1
    · simp only [subgroupNodes, hl, sub_self, zero_mul]
    · rw [subgroupNodes_mul_ω hω i, eval_subgroupInterp hω f0 (i + 1), eval_subgroupInterp hω f1 i]
      simp only [f0, f1, hstep_val hl, quadraticAirStepSeq, sub_self, mul_zero]
  · refine (X_pow_sub_C_one_dvd_iff hω _).mpr fun i => ?_
    rw [sys.eval_evalMaskPoly]
    simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_mul, map_sub,
      map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some,
      one_mul, hP0, hP1]
    by_cases hl : i.val = 2 ^ logN - 1
    · simp only [subgroupNodes, hl, sub_self, zero_mul]
    · rw [subgroupNodes_mul_ω hω i, eval_subgroupInterp hω f1 (i + 1),
        eval_subgroupInterp hω f0 i, eval_subgroupInterp hω f1 i]
      simp only [f0, f1, hstep_val hl, quadraticAirStepSeq, sub_self, mul_zero]
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, hP1, subgroupNodes,
      f1, ← hout, sub_self] using
      congrArg (· - pubOut) (eval_subgroupInterp hω f1 ⟨2 ^ logN - 1, by omega⟩)

/-! ### 2. Parameterized 4-Column Affine-Recurrence `DeepALISystem` -/

private def affineMaskCol : Fin 6 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3

private def affineMaskShift {F : Type} [One F] (ωH : F) : Fin 6 → F
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => ωH
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => ωH

private noncomputable def affineConstraints {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut β γ : F) : Fin 6 → MvPolynomial (Option (Fin 6)) F
  | ⟨0, _⟩ => MvPolynomial.X (some 0) * MvPolynomial.X (some 1) - MvPolynomial.X (some 2)
  | ⟨1, _⟩ =>
    MvPolynomial.X (some 4) *
        (MvPolynomial.X (some 0) + MvPolynomial.C β * MvPolynomial.X none + MvPolynomial.C γ) -
      MvPolynomial.X (some 5) *
        (MvPolynomial.X (some 1) + MvPolynomial.C (β * ωH) * MvPolynomial.X none +
          MvPolynomial.C γ)
  | ⟨2, _⟩ => MvPolynomial.X (some 0) - MvPolynomial.C pub0
  | ⟨3, _⟩ => MvPolynomial.X (some 4) - MvPolynomial.C 1
  | ⟨4, _⟩ =>
    (MvPolynomial.X none - MvPolynomial.C (ωH ^ (2 ^ logN - 1))) *
      (MvPolynomial.X (some 3) -
        (MvPolynomial.C (3 : F) * MvPolynomial.X (some 0) + MvPolynomial.C pub1 +
          MvPolynomial.C (5 : F)))
  | ⟨5, _⟩ => MvPolynomial.X (some 0) - MvPolynomial.C pubOut

private noncomputable def affineZerofiers {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    Fin 6 → F[X]
  | ⟨0, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨1, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨2, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨3, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨4, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨5, _⟩ => Polynomial.X - Polynomial.C (ωH ^ (2 ^ logN - 1))

private theorem affineZerofiers_monic {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    ∀ m : Fin 6, (affineZerofiers logN ωH m).Monic
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => monic_X_pow_sub_C 1 (Nat.two_pow_pos logN).ne'
  | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => monic_X_sub_C _

private theorem affine_c1_degBound {F : Type} [Field F] {k : ℕ} (hk : 1 ≤ k) (ωH β γ : F) :
    constraintDegBound
      (MvPolynomial.X (some (4 : Fin 6)) *
          (MvPolynomial.X (some 0) + MvPolynomial.C β * MvPolynomial.X none + MvPolynomial.C γ) -
        MvPolynomial.X (some 5) *
          (MvPolynomial.X (some 1) + MvPolynomial.C (β * ωH) * MvPolynomial.X none +
            MvPolynomial.C γ)) k < k + (k + 1) := by
  have hterm (z u : Fin 6) (c : F) :
      constraintDegBound (MvPolynomial.X (some z) *
        (MvPolynomial.X (some u) + MvPolynomial.C c * MvPolynomial.X none +
          MvPolynomial.C γ)) k ≤ 2 * k := by
    have hm := constraintDegBound_mul_le (MvPolynomial.X (some z))
      (MvPolynomial.X (some u) + MvPolynomial.C c * MvPolynomial.X none + MvPolynomial.C γ) k
    have h1 := constraintDegBound_add_le
      (MvPolynomial.X (some u) + MvPolynomial.C c * MvPolynomial.X none) (MvPolynomial.C γ) k
    have h2 := constraintDegBound_add_le
      (MvPolynomial.X (some u)) (MvPolynomial.C c * MvPolynomial.X none) k
    have h3 := constraintDegBound_mul_le
      (MvPolynomial.C c : MvPolynomial (Option (Fin 6)) F) (MvPolynomial.X none) k
    simp only [constraintDegBound_X_some, constraintDegBound_X_none, constraintDegBound_C]
      at hm h1 h2 h3
    omega
  refine (constraintDegBound_sub_le _ _ k).trans_lt ?_
  have h1 := hterm 4 0 β
  have h2 := hterm 5 1 (β * ωH)
  omega

private theorem affine_c4_degBound {F : Type} [Field F] {k : ℕ} (hk : 1 ≤ k) (wLast pub1 : F) :
    constraintDegBound
      ((MvPolynomial.X none - MvPolynomial.C wLast) *
        (MvPolynomial.X (some (3 : Fin 6)) -
          (MvPolynomial.C (3 : F) * MvPolynomial.X (some 0) +
            MvPolynomial.C pub1 + MvPolynomial.C (5 : F)))) k < k + (k + 1) := by
  refine (constraintDegBound_mul_le _ _ k).trans_lt ?_
  have hl := constraintDegBound_X_none_sub_C (M := 6) wLast k
  have hr := constraintDegBound_sub_le (MvPolynomial.X (some (3 : Fin 6)))
    (MvPolynomial.C (3 : F) * MvPolynomial.X (some 0) + MvPolynomial.C pub1 + MvPolynomial.C 5) k
  have ha1 := constraintDegBound_add_le
    (MvPolynomial.C (3 : F) * MvPolynomial.X (some (0 : Fin 6)) + MvPolynomial.C pub1)
    (MvPolynomial.C 5) k
  have ha2 := constraintDegBound_add_le
    (MvPolynomial.C (3 : F) * MvPolynomial.X (some (0 : Fin 6))) (MvPolynomial.C pub1) k
  have hm3 := constraintDegBound_mul_le (MvPolynomial.C (3 : F) :
    MvPolynomial (Option (Fin 6)) F) (MvPolynomial.X (some 0)) k
  simp only [constraintDegBound_X_some, constraintDegBound_C] at hr ha1 ha2 hm3
  omega

private theorem affineConstraints_degBound {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut β γ : F) :
    ∀ m : Fin 6,
      constraintDegBound (affineConstraints logN ωH pub0 pub1 pubOut β γ m) (2 ^ logN) <
        (affineZerofiers logN ωH m).natDegree + (0 + 1) * (2 ^ logN + 1)
  | ⟨0, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_pow_sub_C]
    refine (constraintDegBound_sub_le _ _ (2 ^ logN)).trans_lt ?_
    have hm := constraintDegBound_mul_le
      (MvPolynomial.X (some (0 : Fin 6)) : MvPolynomial (Option (Fin 6)) F)
      (MvPolynomial.X (some 1)) (2 ^ logN)
    simp only [constraintDegBound_X_some] at hm ⊢
    omega
  | ⟨1, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_pow_sub_C]
    exact affine_c1_degBound Nat.one_le_two_pow ωH β γ
  | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_sub_C]
    exact (constraintDegBound_X_some_sub_C _ _ _).trans_lt (by omega)
  | ⟨4, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_pow_sub_C]
    exact affine_c4_degBound Nat.one_le_two_pow _ pub1

/-- Generic parameterized 4-column, 6-mask, 6-constraint (`q_extra = 0`) affine-recurrence
`DeepALISystem` over any finite field `F` with `params.d = logN + 3`, `params.dim 0 = 2 ^ logN`,
subgroup generator `ωH`, and out-of-domain sampling set `deepALIOodDom`. Enforces multiplication
gate `a * b = c`, grand-product step linking with `(β, γ)`, boundary checks `a(1) = pub0`,
`Z(1) = 1`, `a(ω_H^{N-1}) = pubOut`, and step recurrence `a(ω_H X) = 3 a(X) + pub1 + 5`. -/
noncomputable def affineRecurrenceDeepALISystem {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut β γ : F)
    (hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F) :
    DeepALISystem F 4 6 6 0 where
  params := params
  maskCol := affineMaskCol
  maskShift := affineMaskShift ωH
  constraintPoly := affineConstraints logN ωH pub0 pub1 pubOut β γ
  zerofier := affineZerofiers logN ωH
  hzerofier_monic := affineZerofiers_monic logN ωH
  hquot_deg := fun m => by
    rw [hdim]
    exact affineConstraints_degBound logN ωH pub0 pub1 pubOut β γ m
  oodDom := deepALIOodDom params (affineMaskShift ωH) (affineZerofiers logN ωH)
  hood_nonempty := by
    refine Finset.card_pos.mp ?_
    have hge := card_deepALIOodDom_ge params (affineMaskShift ωH) (affineZerofiers logN ωH)
    have hsum : (∑ m : Fin 6, (affineZerofiers logN ωH m).natDegree) = 3 * 2 ^ logN + 3 := by
      rw [Fin.sum_univ_six]
      have h0 : (affineZerofiers logN ωH 0).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
      have h1 : (affineZerofiers logN ωH 1).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
      have h2 : (affineZerofiers logN ωH 2).natDegree = 1 := natDegree_X_sub_C 1
      have h3 : (affineZerofiers logN ωH 3).natDegree = 1 := natDegree_X_sub_C 1
      have h4 : (affineZerofiers logN ωH 4).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
      have h5 : (affineZerofiers logN ωH 5).natDegree = 1 := natDegree_X_sub_C _
      rw [h0, h1, h2, h3, h4, h5]
      omega
    rw [hd, hsum] at hge
    omega
  hood_coset := fun _ hz => deepALIOodDom_avoids_coset _ _ _ hz
  hood_mask := fun _ hz => deepALIOodDom_avoids_mask _ _ _ hz
  hood_zerofier := fun _ hz m =>
    deepALIOodDom_avoids_zerofier _ _ _ hz (affineZerofiers_monic logN ωH m).ne_zero

/-- Underlying FRI parameters of `affineRecurrenceDeepALISystem`. -/
@[simp] theorem affineRecurrenceDeepALISystem_params {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut β γ : F)
    (hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F) :
    (affineRecurrenceDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut β γ hcard).params =
      params := by
  unfold affineRecurrenceDeepALISystem
  rfl

/-- Deterministic affine step recurrence `a_{i+1} = 3 a_i + pub1 + 5` from `a_0 = pub0`. -/
@[expose] def affineStepSeq {F : Type*} [Ring F] (pub0 pub1 : F) : ℕ → F
  | 0 => pub0
  | i + 1 => 3 * affineStepSeq pub0 pub1 i + pub1 + 5

/-- Every valid witness for `affineRecurrenceDeepALISystem` pins
`pubOut = affineStepSeq pub0 pub1 (2 ^ logN - 1)`. -/
theorem affineRecurrenceDeepALISystem_pubOut_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) {pub0 pub1 pubOut β γ : F}
    {hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F}
    {P : Fin 4 → F[X]}
    (hP : (affineRecurrenceDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut β γ
      hcard).IsValidWitness P) :
    pubOut = affineStepSeq pub0 pub1 (2 ^ logN - 1) := by
  set sys := affineRecurrenceDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut β γ hcard
  have hNpos : 1 ≤ 2 ^ logN := Nat.one_le_two_pow
  have heval : ∀ i : ℕ, i < 2 ^ logN → (P 0).eval (ωH ^ i) = affineStepSeq pub0 pub1 i := by
    intro i
    induction i with
    | zero =>
      intro _
      have h2 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨2, by decide⟩ (x := 1) (by
        simp only [sys, affineRecurrenceDeepALISystem, affineZerofiers, eval_sub, eval_X, eval_C,
          sub_self])
      simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
        affineConstraints, affineMaskCol, affineMaskShift, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Option.elim'_some, one_mul, sub_eq_zero] at h2
      simpa only [pow_zero, affineStepSeq] using h2
    | succ k ih =>
      intro hk1
      have hprev := ih (by omega)
      have h4 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨4, by decide⟩ (x := ωH ^ k) (by
        simp only [sys, affineRecurrenceDeepALISystem, affineZerofiers, eval_sub, eval_pow,
          eval_X, eval_C, root_pow_sub_one_eq_zero hω k])
      simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
        affineConstraints, affineMaskCol, affineMaskShift, map_mul, map_sub, map_add,
        MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some,
        one_mul] at h4
      rw [← pow_succ'] at h4
      have hstep := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left
        (root_pow_sub_last_ne_zero hω hk1))
      rw [hprev] at hstep
      simpa only [affineStepSeq] using hstep
  have h5 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨5, by decide⟩
    (x := ωH ^ (2 ^ logN - 1)) (by
      simp only [sys, affineRecurrenceDeepALISystem, affineZerofiers, eval_sub, eval_X, eval_C,
        sub_self])
  simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
    affineConstraints, affineMaskCol, affineMaskShift, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Option.elim'_some, one_mul, sub_eq_zero] at h5
  exact h5.symm.trans (heval (2 ^ logN - 1) (by omega))

/-- Unconditional non-vacuity (unsatisfiable instance): for every `(β, γ)`,
`affineRecurrenceDeepALISystem` admits an unsatisfiable public-input triple. -/
theorem affineRecurrenceDeepALISystem_exists_not_satisfiable {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) (β γ : F)
    {hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F} :
    ∃ pub0 pub1 pubOut : F,
      ¬ (affineRecurrenceDeepALISystem logN params hd hdim ωH
          pub0 pub1 pubOut β γ hcard).Satisfiable := by
  let x := affineStepSeq (0 : F) 0 (2 ^ logN - 1)
  refine ⟨0, 0, x + 1, ?_⟩
  rintro ⟨P, hP⟩
  have heq : x + 1 = x := affineRecurrenceDeepALISystem_pubOut_eq hω hP
  exact one_ne_zero (add_left_cancel (heq.trans (add_zero x).symm))

/-- Unconditional non-vacuity (satisfiable instance): for every `(β, γ)` (requiring no
nonzero-denominator guard), setting `c₀ = -(β + γ)`, constant wires `a = b = C c₀`,
`c = C (c₀ ^ 2)`, and the first-node Lagrange basis polynomial `L₀` on `subgroupNodes (2 ^ logN)
ωH` satisfies `affineRecurrenceDeepALISystem` at `(pub0, pub1, pubOut) = (c₀, -2 * c₀ - 5, c₀)`. -/
theorem affineRecurrenceDeepALISystem_exists_satisfiable {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) (β γ : F)
    {hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F} :
    ∃ pub0 pub1 pubOut : F,
      (affineRecurrenceDeepALISystem logN params hd hdim ωH
        pub0 pub1 pubOut β γ hcard).Satisfiable := by
  let c₀ : F := -(β + γ)
  set sys := affineRecurrenceDeepALISystem logN params hd hdim ωH c₀ (-2 * c₀ - 5) c₀ β γ hcard
  have : NeZero (2 ^ logN) := ⟨(Nat.two_pow_pos logN).ne'⟩
  let L0 := Lagrange.basis (Finset.univ : Finset (Fin (2 ^ logN))) (subgroupNodes (2 ^ logN) ωH) 0
  let P : Fin 4 → F[X] := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => C c₀ | ⟨2, _⟩ => C (c₀ ^ 2) | ⟨3, _⟩ => L0
  have ⟨hP0, hP1, hP2, hP3⟩ : P 0 = C c₀ ∧ P 1 = C c₀ ∧ P 2 = C (c₀ ^ 2) ∧ P 3 = L0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hdvd0 {m : Fin 6} (h : sys.evalMaskPoly m P = 0) : sys.zerofier m ∣ sys.evalMaskPoly m P :=
    h.symm ▸ dvd_zero _
  have hbdry {m : Fin 6}
      (hc : sys.constraintPoly m = MvPolynomial.X (some 0) - MvPolynomial.C c₀) :
      sys.zerofier m ∣ sys.evalMaskPoly m P := by
    refine hdvd0 ?_
    rw [DeepALISystem.evalMaskPoly, hc, ← MvPolynomial.coe_eval₂Hom]
    simp only [sys, affineRecurrenceDeepALISystem, affineMaskCol, map_sub,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Option.elim'_some, hP0, C_comp, sub_self]
  refine ⟨c₀, -2 * c₀ - 5, c₀, P, fun i => by
      rw [show sys.params.dim 0 = 2 ^ logN from hdim]
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
      | ⟨3, _⟩ => exact lt_of_le_of_lt (degree_le_natDegree.trans (Nat.cast_le.mpr
          (natDegree_subgroupBasis_le ωH 0))) (Nat.cast_lt.mpr (by omega)),
    fun m => match m with
      | ⟨0, _⟩ => ?_ | ⟨1, _⟩ => ?_ | ⟨2, _⟩ => hbdry rfl
      | ⟨3, _⟩ => ?_ | ⟨4, _⟩ => ?_ | ⟨5, _⟩ => hbdry rfl⟩
  · refine hdvd0 ?_
    rw [DeepALISystem.evalMaskPoly, ← MvPolynomial.coe_eval₂Hom]
    simp only [sys, affineRecurrenceDeepALISystem, affineConstraints, affineMaskCol, map_sub,
      map_mul, MvPolynomial.eval₂Hom_X', Option.elim'_some, hP0, hP1, hP2, C_comp]
    rw [map_pow]
    ring
  · refine (X_pow_sub_C_one_dvd_iff hω _).mpr fun i => ?_
    rw [sys.eval_evalMaskPoly]
    simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
      affineConstraints, affineMaskCol, affineMaskShift, map_sub, map_mul, map_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, Option.elim'_none, hP0, hP1,
      hP3, L0, c₀, eval_C, one_mul]
    rw [subgroupNodes_mul_ω hω i, mul_assoc β, subgroupNodes_mul_ω hω i,
      lagrangeBasis_zero_mul_cancel hω β γ i, lagrangeBasis_zero_mul_cancel hω β γ (i + 1),
      sub_self]
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
      affineConstraints, affineMaskCol, affineMaskShift, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Option.elim'_some, one_mul, hP3, L0, subgroupNodes, Fin.val_zero,
      pow_zero, sub_eq_zero] using
      Lagrange.eval_basis_self (subgroupNodes_injective hω).injOn (Finset.mem_univ 0)
  · refine hdvd0 ?_
    rw [DeepALISystem.evalMaskPoly, ← MvPolynomial.coe_eval₂Hom]
    simp only [sys, affineRecurrenceDeepALISystem, affineConstraints, affineMaskCol, map_mul,
      map_sub, map_add, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Option.elim'_some,
      Option.elim'_none, hP0, C_comp]
    simp only [map_ofNat, map_neg]
    ring

/-! ### 3. Concrete Small-Prime Instantiation & Admission-Boundary Witnesses -/

private noncomputable def babyBearExt4AirSystem (logN q : ℕ)
    (hlog : logN + 3 ≤ babyBearTwoAdicity) (pub0 pub1 pubOut : BabyBearExt4) :
    DeepALISystem BabyBearExt4 2 4 5 1 :=
  quadraticAirDeepALISystem logN
    (babyBearExt4FRIParams (logN + 3) logN (fun _ => 1) 1 q hlog (fun _ => le_rfl)
      (by rw [friCumLog_const_one le_rfl]; omega) le_rfl
      (by rw [friCumLog_const_one le_rfl, Nat.add_sub_cancel_left]; norm_num))
    rfl (dim0_of_stepLog_one rfl rfl) (babyBearExt4TwoAdicRoot logN) pub0 pub1 pubOut (by
      rw [babyBearExt4_card]
      exact ood_card_bound (maxLog := 24) (base := 1000) (k := 4)
        (by simp only [babyBearTwoAdicity] at hlog; omega) (by decide)
        (Nat.pow_lt_pow_left (by decide) (by decide)))

private noncomputable def koalaBearExt4AirSystem (logN q : ℕ)
    (hlog : logN + 3 ≤ koalaBearTwoAdicity) (pub0 pub1 pubOut : KoalaBearExt4) :
    DeepALISystem KoalaBearExt4 2 4 5 1 :=
  quadraticAirDeepALISystem logN
    (koalaBearExt4FRIParams (logN + 3) logN (fun _ => 1) 1 q hlog (fun _ => le_rfl)
      (by rw [friCumLog_const_one le_rfl]; omega) le_rfl
      (by rw [friCumLog_const_one le_rfl, Nat.add_sub_cancel_left]; norm_num))
    rfl (dim0_of_stepLog_one rfl rfl) (koalaBearExt4TwoAdicRoot logN) pub0 pub1 pubOut (by
      rw [koalaBearExt4_card]
      exact ood_card_bound (maxLog := 21) (base := 1000) (k := 4)
        (by simp only [koalaBearTwoAdicity] at hlog; omega) (by decide)
        (Nat.pow_lt_pow_left (by decide) (by decide)))

private noncomputable def goldilocksExt2AffineSystem (logN q : ℕ)
    (hlog : logN + 3 ≤ goldilocksTwoAdicity) (pub0 pub1 pubOut β γ : GoldilocksExt2) :
    DeepALISystem GoldilocksExt2 4 6 6 0 :=
  affineRecurrenceDeepALISystem logN
    (goldilocksExt2FRIParams (logN + 3) logN (fun _ => 1) 1 q hlog (fun _ => le_rfl)
      (by rw [friCumLog_const_one le_rfl]; omega) le_rfl
      (by rw [friCumLog_const_one le_rfl, Nat.add_sub_cancel_left]; norm_num))
    rfl (dim0_of_stepLog_one rfl rfl) (goldilocksExt2TwoAdicRoot logN) pub0 pub1 pubOut β γ (by
      rw [goldilocksExt2_card]
      exact ood_card_bound (maxLog := 29) (base := 10 ^ 10) (k := 2)
        (by simp only [goldilocksTwoAdicity] at hlog; omega) (by decide)
        (Nat.pow_lt_pow_left (by decide) (by decide)))

-- Non-vacuity witnesses for `quadraticAirDeepALISystem` (both satisfiable and unsatisfiable).
private example {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F} (hω : IsPrimitiveRoot ωH (2 ^ logN))
    {hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F} :
    (∃ pub0 pub1 pubOut : F,
      (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).Satisfiable) ∧
    (∃ pub0 pub1 pubOut : F,
      ¬ (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).Satisfiable) := by
  let x := (quadraticAirStepSeq (0 : F) 0 (2 ^ logN - 1)).2
  refine ⟨⟨0, 0, x, (quadraticAirDeepALISystem_satisfiable_iff hω 0 0 x).mpr rfl⟩,
    ⟨0, 0, x + 1, fun hsat => ?_⟩⟩
  have heq : x + 1 = x := (quadraticAirDeepALISystem_satisfiable_iff hω 0 0 (x + 1)).mp hsat
  exact one_ne_zero (add_left_cancel (heq.trans (add_zero x).symm))

-- Concrete non-vacuity `< 1` RHS witness on `deepALIGame` for `babyBearExt4AirSystem` at
-- `N = 2 ^ 14, d = 17, m = 14, q = 123, e = 57343`: both the adaptive UDR bound holds and its
-- explicit RHS is strictly `< 1`.
private example (pub0 pub1 pubOut : BabyBearExt4)
    (hunsat : ¬ (babyBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).Satisfiable)
    (adv : DeepALIProver (babyBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut)) :
    let sys := babyBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut
    let rhs : ℝ≥0∞ :=
      (1 : ℝ≥0∞) / (Fintype.card BabyBearExt4 : ℝ≥0∞) +
        (sys.linkDegBound : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        (((2 * 2 ^ sys.params.d - 2 ^ (sys.params.d - sys.params.totalLog) : ℕ) : ℝ≥0∞) /
            (Fintype.card BabyBearExt4 : ℝ≥0∞) +
          (((2 ^ sys.params.d - 57343 - 1 : ℕ) : ℝ≥0∞) / (2 ^ sys.params.d : ℝ≥0∞)) ^
            sys.params.q)
    deepALIGame sys adv true ≤ rhs ∧ rhs < 1 := by
  intro sys rhs
  have hdim : sys.params.dim 0 = 2 ^ 14 := dim0_of_stepLog_one rfl rfl
  have htot : sys.params.totalLog = 14 := friCumLog_const_one le_rfl
  refine ⟨deepALIGame_le_of_unique (e := 57343) sys hunsat
    (by rw [hdim]; change 2 * 57343 + (2 ^ 14 + 1) ≤ 2 ^ (14 + 3); decide) adv, ?_⟩
  have hcard : 10 ^ 12 ≤ Fintype.card BabyBearExt4 := by
    rw [babyBearExt4_card]
    exact le_of_lt (lt_of_eq_of_lt (by decide : 10 ^ 12 = 1000 ^ 4)
      (Nat.pow_lt_pow_left (by decide) (by decide)))
  have hsumZ : (∑ m : Fin 5, (sys.zerofier m).natDegree) = 2 * 2 ^ 14 + 3 :=
    quadraticAirZerofiers_sum_natDegree 14 _
  have hlink : sys.linkDegBound = 65540 := by rw [DeepALISystem.linkDegBound, hdim, hsumZ]; decide
  have hood : Fintype.card BabyBearExt4 - ((1 + 4) * 2 ^ 17 + (2 * 2 ^ 14 + 3)) ≤
      sys.oodDom.card := by
    have hge := card_deepALIOodDom_ge sys.params sys.maskShift sys.zerofier
    rw [hsumZ] at hge
    exact hge
  have h1 : (1 : ℝ≥0∞) / (Fintype.card BabyBearExt4 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (8 : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      ennreal_div_le_of_mul_le (a := 1) (n := 1) (d := 8) (by omega) (by decide) (by omega)
  have h2 : (sys.linkDegBound : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (8 : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      ennreal_div_le_of_mul_le (n := 1) (d := 8) (by omega) (by decide) (by omega)
  have h3 : (((2 * 2 ^ sys.params.d - 2 ^ (sys.params.d - sys.params.totalLog) : ℕ) : ℝ≥0∞) /
      (Fintype.card BabyBearExt4 : ℝ≥0∞)) ≤ (1 : ℝ≥0∞) / (8 : ℝ≥0∞) := by
    rw [htot]
    change (((2 * 2 ^ 17 - 2 ^ (17 - 14) : ℕ) : ℝ≥0∞) / (Fintype.card BabyBearExt4 : ℝ≥0∞)) ≤ _
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      ennreal_div_le_of_mul_le (n := 1) (d := 8) (by omega) (by decide) (by omega)
  have h4 : ((((2 ^ sys.params.d - 57343 - 1 : ℕ) : ℝ≥0∞) / (2 ^ sys.params.d : ℝ≥0∞)) ^
      sys.params.q) ≤ (9 : ℝ≥0∞) / (16 : ℝ≥0∞) := by
    change ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0∞) / (2 ^ 17 : ℝ≥0∞)) ^ 123) ≤
      (9 : ℝ≥0∞) / (16 : ℝ≥0∞)
    have hnn : ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / (2 ^ 17 : ℝ≥0)) ^ 123) ≤ (9 / 16 : ℝ≥0) := by
      have h9 : (((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / (2 ^ 17 : ℝ≥0)) = (9 / 16 : ℝ≥0) := by
        rw [show 2 ^ 17 - 57343 - 1 = 73728 by decide]
        norm_num
      rw [h9]
      exact (pow_le_pow_of_le_one zero_le
        (by exact_mod_cast (by norm_num : (9 / 16 : ℝ) ≤ 1)) (by decide : 1 ≤ 123)).trans_eq
        (pow_one _)
    simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ^ 17 ≠ 0),
      ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0), ENNReal.coe_natCast, ENNReal.coe_ofNat]
      using ENNReal.coe_le_coe.mpr hnn
  have hsum_lt : ((1 : ℝ≥0∞) / 8 + 1 / 8 + (1 / 8 + 9 / 16)) < 1 := by
    have hnn : ((1 : ℝ≥0) / 8 + 1 / 8 + (1 / 8 + 9 / 16)) < 1 := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
      using ENNReal.coe_lt_coe.mpr hnn
  exact lt_of_le_of_lt (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) hsum_lt

-- Completeness and conjecture-free Johnson (`η = 1 / 100, α = 37 / 100`) witnesses for
-- `koalaBearExt4AirSystem` and `goldilocksExt2AffineSystem` at `N = 2 ^ 14, d = 17, q = 123`.
private example (pub0 pub1 pubOut : KoalaBearExt4) {P : Fin 2 → KoalaBearExt4[X]}
    (hP : (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).IsValidWitness P) :
    deepALIGame (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut)
      (honestDeepALIProver _ P) = PMF.pure true :=
  deepALIGame_honest_eq_pure_true _ hP

private example (pub0 pub1 pubOut : KoalaBearExt4)
    (hunsat : ¬ (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).Satisfiable)
    (adv : DeepALIProver (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut)) :
    let sys := koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut
    let L := sys.johnsonListBound (37 / 100 : ℝ)
    deepALIGame sys adv true ≤
      ((L ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card KoalaBearExt4 : ℝ≥0∞) +
        ((L ^ (2 + (1 + 1)) * sys.linkDegBound : ℕ) : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        ENNReal.ofReal
          (friSmoothBatchJohnsonEtaCommitError sys.params (1 / 100 : ℝ) +
            (37 / 100 : ℝ) ^ sys.params.q) := by
  have hdim : (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).params.dim 0 = 2 ^ 14 :=
    dim0_of_stepLog_one rfl rfl
  exact deepALIGame_le_of_johnson_eta (η := 1 / 100) (α := 37 / 100)
    (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut) hunsat (by norm_num)
    (by rw [hdim]; exact johnson_alpha_14) (by norm_num)
    (by rw [hdim]; exact johnson_interp_14) (by rw [hdim]; exact johnson_list_14) adv

private example (pub0 pub1 pubOut β γ : GoldilocksExt2) {P : Fin 4 → GoldilocksExt2[X]}
    (hP : (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ).IsValidWitness P) :
    deepALIGame (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ)
      (honestDeepALIProver _ P) = PMF.pure true :=
  deepALIGame_honest_eq_pure_true _ hP

private example (pub0 pub1 pubOut β γ : GoldilocksExt2)
    (hunsat : ¬ (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ).Satisfiable)
    (adv : DeepALIProver (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ)) :
    let sys := goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ
    let L := sys.johnsonListBound (37 / 100 : ℝ)
    deepALIGame sys adv true ≤
      ((L ^ 4 : ℕ) : ℝ≥0∞) / (Fintype.card GoldilocksExt2 : ℝ≥0∞) +
        ((L ^ (4 + (0 + 1)) * sys.linkDegBound : ℕ) : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        ENNReal.ofReal
          (friSmoothBatchJohnsonEtaCommitError sys.params (1 / 100 : ℝ) +
            (37 / 100 : ℝ) ^ sys.params.q) := by
  have hdim :
      (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ).params.dim 0 = 2 ^ 14 :=
    dim0_of_stepLog_one rfl rfl
  exact deepALIGame_le_of_johnson_eta (η := 1 / 100) (α := 37 / 100)
    (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ) hunsat (by norm_num)
    (by rw [hdim]; exact johnson_alpha_14) (by norm_num)
    (by rw [hdim]; exact johnson_interp_14) (by rw [hdim]; exact johnson_list_14) adv

-- Shared private helpers for BCS-FRI ROM admission-boundary witnesses (out-of-language input,
-- concrete `WithinBCSProverQueries` prover, and `< 1` total `bcsROMError`).
private theorem pow_dim0_not_mem_batchProximityLang {F : Type} [Field F]
    (params : FRISmoothParams F) (t e : ℕ) (he : params.dim 0 + e < 2 ^ params.d) :
    (⟨fun s => (cosetEval params.g params.ω params.d 0 s) ^ params.dim 0,
      fun _ _ => 0⟩ : FRIBatchStmt F params.d t) ∉ params.batchProximityLang t e := by
  intro hmem
  obtain ⟨D', hD'_card, v₀, hv₀, _, _, hagree⟩ := hmem
  obtain ⟨q, hq_deg, rfl⟩ := Cslib.Code.mem_reedSolomon.mp hv₀
  let f : F[X] := Polynomial.X ^ params.dim 0 - q
  have hdeg : f.degree = (params.dim 0 : WithBot ℕ) :=
    (degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow])).trans (degree_X_pow _)
  have hf0 : f ≠ 0 := fun h0 => by
    rw [h0, degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hnat : f.natDegree = params.dim 0 :=
    WithBot.coe_injective ((degree_eq_natDegree hf0).symm.trans hdeg)
  have hle : D'.card ≤ f.natDegree :=
    Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hf0
      (cosetEval_injective params.hg params.hω (Nat.zero_le params.d)).injOn fun s hs => by
        have hag := (hagree s hs).1
        simp only [f, eval_sub, eval_pow, eval_X, sub_eq_zero]
        simpa only [FRISmoothParams.eval, FRISmoothParams.cumLog, friCumLog_zero] using hag
  omega

private theorem withinBCSProverQueries_const {F : Type} [Field F] [DecidableEq F]
    (params : FRISmoothParams F) (t : ℕ) (encSym : F → List Bool)
    (stmt : FRIBatchStmt F params.d t) (σ : ℕ) :
    let prf : BCSProof (params.m + 2) F := ⟨fun _ => [], []⟩
    let P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
          (FRIBatchChal F params.d params.q t))
        (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F) :=
      fun _ => pure (stmt, prf)
    WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym) σ
      ⟨1, 1, params.proofOracleQueries * (params.d + 1)⟩ P := by
  intro prf P
  refine ⟨IsCostBounded.pure (stmt, prf) 1, IsCostBounded.pure (stmt, prf) 1,
    fun x prf' hmem => ?_⟩
  simp only [P, OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨hx, hprf⟩
  rw [hx, hprf]
  exact isCostBounded_bcsMTCost_friSmoothBatchVerifyROM params t encSym stmt prf
    (L_path := params.d) fun _ hop => nomatch hop

private theorem card_friBatchChal_ge {F : Type} [Fintype F] [Nonempty F] (t : ℕ) :
    1156 ≤ Fintype.card (FRIBatchChal F 17 123 t) := by
  rw [card_friBatchChal]
  have h1 : 1 ≤ Fintype.card F ^ (t + 1) := Nat.one_le_pow _ _ Fintype.card_pos
  have h2 : 1156 ≤ (2 ^ 17) ^ 123 :=
    (by decide : 1156 ≤ 2 ^ 17).trans (Nat.le_self_pow (by decide) _)
  calc 1156 = 1 * 1156 := (one_mul _).symm
    _ ≤ Fintype.card F ^ (t + 1) * (2 ^ 17) ^ 123 := Nat.mul_le_mul h1 h2

private theorem bcsROMError_lt_one_of_rbr {cardC Q_MT : ℕ} {ε_rbr : ℝ≥0}
    (hC : 1156 ≤ cardC) (hQ : Q_MT ≤ 10 ^ 5) (hε : ε_rbr ≤ 1 / 68) :
    bcsROMError 16 256 cardC 1 Q_MT ε_rbr < 1 := by
  have hsplit : bcsROMError 16 256 cardC 1 Q_MT ε_rbr ≤ (1 / 4 : ℝ≥0) + 1 / 4 + 1 / 4 := by
    refine bcsROMError_le_of_split (by omega) ?_ ?_ ?_
    · calc ((1 + 16 : ℕ) : ℝ≥0) * ε_rbr ≤ ((1 + 16 : ℕ) : ℝ≥0) * (1 / 68) :=
            mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)
        _ = 1 / 4 := by norm_num
    · have hC' : (1156 : ℝ≥0) ≤ (cardC : ℝ≥0) := by exact_mod_cast hC
      calc ((1 + 16 : ℕ) : ℝ≥0) * ((1 + 16 : ℕ) : ℝ≥0) = (1 / 4 : ℝ≥0) * 1156 := by norm_num
        _ ≤ (1 / 4 : ℝ≥0) * (cardC : ℝ≥0) := mul_le_mul_of_nonneg_left hC' (by norm_num)
    · have hQ' : (Q_MT : ℝ≥0) ≤ 10 ^ 5 := by exact_mod_cast hQ
      have h3 : ((3 * Q_MT + 16 * (1 + 16) : ℕ) : ℝ≥0) ≤ 3 * 10 ^ 5 + 272 := by
        exact_mod_cast (by omega : 3 * Q_MT + 16 * (1 + 16) ≤ 3 * 10 ^ 5 + 272)
      calc (Q_MT : ℝ≥0) * ((3 * Q_MT + 16 * (1 + 16) : ℕ) : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0)
          ≤ (10 ^ 5 : ℝ≥0) * (3 * 10 ^ 5 + 272) / ((2 ^ 256 : ℕ) : ℝ≥0) :=
            div_le_div_of_nonneg_right (mul_le_mul hQ' h3 (Nat.cast_nonneg _) (by norm_num))
              (Nat.cast_nonneg _)
        _ ≤ 1 / 4 := by
          exact_mod_cast (by norm_num :
            ((10 ^ 5 : ℝ) * (3 * 10 ^ 5 + 272) / ((2 ^ 256 : ℕ) : ℝ)) ≤ 1 / 4)
  exact lt_of_le_of_lt hsplit (by norm_num)

private theorem nnreal_div_le_of_mul_le {a b d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ b) :
    (a : ℝ≥0) / (b : ℝ≥0) ≤ 1 / (d : ℝ≥0) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]
  simpa only [Nat.cast_mul, one_mul] using (Nat.cast_le (α := ℝ≥0)).mpr h

private theorem proofOracleQueries_14_123 {F : Type} [Field F] {params : FRISmoothParams F}
    (hm : params.m = 14) (hk : params.kFinal = 1) (hq : params.q = 123)
    (hstep : ∀ i : Fin params.m, params.stepLog i = 1) :
    params.proofOracleQueries = 5413 := by
  have harity : params.aritySum = 28 := by
    simp only [FRISmoothParams.aritySum, FRISmoothParams.arity, hstep, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hm, smul_eq_mul]
    decide
  rw [FRISmoothParams.proofOracleQueries, FRISmoothParams.singleRepQueries, hk, hq, hm, harity]

-- BCS-FRI ROM admission-boundary witness in the unique-decoding regime (`GoldilocksExt2`,
-- `N = 2 ^ 14, d = 17, m = 14, q = 123, t = 6, e = 57343, σ = 256`): checks an out-of-language
-- input `stmt ∉ batchProximityLang`, an explicitly admitted `WithinBCSProverQueries` prover, the
-- `Game.SuccWithin` bound, and `< 1` total `bcsROMError`.
private example :
    let params := goldilocksExt2FRIParams 17 14 (fun _ => 1) 1 123 (by decide) (fun _ => le_rfl)
      (by rw [friCumLog_const_one le_rfl]; omega) le_rfl
      (by rw [friCumLog_const_one le_rfl]; norm_num)
    let stmt : FRIBatchStmt GoldilocksExt2 17 6 :=
      ⟨fun s => (cosetEval params.g params.ω 17 0 s) ^ params.dim 0, fun _ _ => 0⟩
    let prf : BCSProof 16 GoldilocksExt2 := ⟨fun _ => [], []⟩
    let P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt GoldilocksExt2 17 6)
          (FRIBatchChal GoldilocksExt2 17 123 6))
        (FRIBatchStmt GoldilocksExt2 17 6 × BCSProof 16 GoldilocksExt2) :=
      fun _ => pure (stmt, prf)
    let bud : BCSProverBudget := ⟨1, 1, params.proofOracleQueries * 18⟩
    let bound : ℝ≥0 := bcsROMError 16 256 (Fintype.card (FRIBatchChal GoldilocksExt2 17 123 6))
      bud.fsQueries (bud.mtQueries + bud.verQueries)
      (max (((2 ^ 17 : ℕ) : ℝ≥0) / (Fintype.card GoldilocksExt2 : ℝ≥0))
        ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123))
    stmt ∉ params.batchProximityLang 6 57343 ∧
      WithinBCSProverQueries (fun _ => friSmoothBatchIOP params 6)
        (fun _ => encodeQuadraticAlgebraLE 64 goldilocksP) 256 bud P ∧
      Game.succProbability
        (bcsSoundnessGame (friSmoothBatchIOP params 6) (encodeQuadraticAlgebraLE 64 goldilocksP)
          (params.batchProximityLang 6 57343) (P 256) 256) ≤ bound ∧
      bound < 1 := by
  intro params stmt prf P bud bound
  have hdim : params.dim 0 = 2 ^ 14 := dim0_of_stepLog_one rfl rfl
  have hadm := withinBCSProverQueries_const params 6 (encodeQuadraticAlgebraLE 64 goldilocksP)
    stmt 256
  have hsucc := friBatchBCS_romSoundness_succWithin_of_unique params 6 (e := 57343)
    (by rw [hdim]; decide)
    (decodeQuadraticAlgebraLE_leftInverse (w := 64) (p := goldilocksP)
      (a := (goldilocksW : ZMod goldilocksP)) (b := 0) (by decide)) 256 bud P hadm
  have hpoq : params.proofOracleQueries = 5413 := proofOracleQueries_14_123 rfl rfl rfl fun _ => rfl
  have hε : max (((2 ^ 17 : ℕ) : ℝ≥0) / (Fintype.card GoldilocksExt2 : ℝ≥0))
      ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123) ≤ 1 / 68 := by
    refine max_le ?_ ?_
    · have hcard : 2 ^ 17 * 68 ≤ Fintype.card GoldilocksExt2 := by
        rw [goldilocksExt2_card]; norm_num [goldilocksP]
      simpa only [Nat.cast_ofNat] using
        nnreal_div_le_of_mul_le Fintype.card_pos (by decide : 0 < 68) hcard
    · have hbase : (((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) = (9 / 16 : ℝ≥0) := by
        rw [show 2 ^ 17 - 57343 - 1 = 73728 by decide]; norm_num
      rw [hbase]
      exact (pow_le_pow_of_le_one zero_le
        (by exact_mod_cast (by norm_num : (9 / 16 : ℝ) ≤ 1)) (by decide : 8 ≤ 123)).trans
        (by exact_mod_cast (by norm_num : ((9 / 16 : ℝ) ^ 8) ≤ 1 / 68))
  refine ⟨pow_dim0_not_mem_batchProximityLang params 6 57343 (by rw [hdim]; decide), hadm, hsucc,
    bcsROMError_lt_one_of_rbr (card_friBatchChal_ge 6) (by dsimp only [bud]; rw [hpoq]; decide) hε⟩

-- BCS-FRI ROM admission-boundary witness in the conjecture-free Johnson `η`-gap regime
-- (`BabyBearExt4`, `N = 2 ^ 14, d = 17, m = 14, q = 123, t = 5, e = 82575, η = 1 / 100, σ = 256`):
-- checks an out-of-language input, an explicitly admitted `WithinBCSProverQueries` prover, the
-- `Game.SuccWithin` bound, and `< 1` total `bcsROMError`.
private example :
    let params := babyBearExt4FRIParams 17 14 (fun _ => 1) 1 123 (by decide) (fun _ => le_rfl)
      (by rw [friCumLog_const_one le_rfl]; omega) le_rfl
      (by rw [friCumLog_const_one le_rfl]; norm_num)
    let stmt : FRIBatchStmt BabyBearExt4 17 5 :=
      ⟨fun s => (cosetEval params.g params.ω 17 0 s) ^ params.dim 0, fun _ _ => 0⟩
    let prf : BCSProof 16 BabyBearExt4 := ⟨fun _ => [], []⟩
    let P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt BabyBearExt4 17 5)
          (FRIBatchChal BabyBearExt4 17 123 5))
        (FRIBatchStmt BabyBearExt4 17 5 × BCSProof 16 BabyBearExt4) :=
      fun _ => pure (stmt, prf)
    let bud : BCSProverBudget := ⟨1, 1, params.proofOracleQueries * 18⟩
    let bound : ℝ≥0 := bcsROMError 16 256 (Fintype.card (FRIBatchChal BabyBearExt4 17 123 5))
      bud.fsQueries (bud.mtQueries + bud.verQueries)
      (max (Real.toNNReal (115200 * ((2 ^ 17 : ℝ) ^ 2) /
          (((params.dim 0 : ℝ) / (2 ^ 17 : ℝ)) * ((1 / 100 : ℝ) ^ 6) *
            (Fintype.card BabyBearExt4 : ℝ))))
        (max ((friSmoothJohnsonEtaCommitBound params (1 / 100 : ℝ) : ℝ≥0) /
            (Fintype.card BabyBearExt4 : ℝ≥0))
          ((((2 ^ 17 - 82575 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123)))
    stmt ∉ params.batchProximityLang 5 82575 ∧
      WithinBCSProverQueries (fun _ => friSmoothBatchIOP params 5)
        (fun _ => encodeBinomialExt4LE 32 babyBearP) 256 bud P ∧
      Game.succProbability
        (bcsSoundnessGame (friSmoothBatchIOP params 5) (encodeBinomialExt4LE 32 babyBearP)
          (params.batchProximityLang 5 82575) (P 256) 256) ≤ bound ∧
      bound < 1 := by
  intro params stmt prf P bud bound
  have hdim : params.dim 0 = 2 ^ 14 := dim0_of_stepLog_one rfl rfl
  have hadm := withinBCSProverQueries_const params 5 (encodeBinomialExt4LE 32 babyBearP) stmt 256
  have hsucc := friBatchBCS_romSoundness_succWithin_of_johnson_eta params 5 (e := 82575)
    (η := 1 / 100) (by norm_num) (by rw [hdim]; exact johnson_e_14)
    (decodeBinomialExt4LE_leftInverse (w := 32) (p := babyBearP)
      (W := (babyBearW : ZMod babyBearP)) (by decide)) 256 bud P hadm
  have hpoq : params.proofOracleQueries = 5413 := proofOracleQueries_14_123 rfl rfl rfl fun _ => rfl
  have hcardN : 10 ^ 36 ≤ Fintype.card BabyBearExt4 := by
    rw [babyBearExt4_card]; norm_num [babyBearP]
  have hε : max (Real.toNNReal (115200 * ((2 ^ 17 : ℝ) ^ 2) /
        (((params.dim 0 : ℝ) / (2 ^ 17 : ℝ)) * ((1 / 100 : ℝ) ^ 6) *
          (Fintype.card BabyBearExt4 : ℝ))))
      (max ((friSmoothJohnsonEtaCommitBound params (1 / 100 : ℝ) : ℝ≥0) /
          (Fintype.card BabyBearExt4 : ℝ≥0))
        ((((2 ^ 17 - 82575 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123)) ≤ 1 / 68 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, hdim]
      change 115200 * ((2 ^ 17 : ℝ) ^ 2) /
          ((((2 ^ 14 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ)) * ((1 / 100 : ℝ) ^ 6) *
            (Fintype.card BabyBearExt4 : ℝ)) ≤ (1 / 68 : ℝ)
      rw [two_pow_div_two_pow_add_three]
      have hcardR : ((10 ^ 36 : ℕ) : ℝ) ≤ (Fintype.card BabyBearExt4 : ℝ) := by
        exact_mod_cast hcardN
      calc _ ≤ 115200 * ((2 ^ 17 : ℝ) ^ 2) /
              ((1 / 8 : ℝ) * ((1 / 100 : ℝ) ^ 6) * ((10 ^ 36 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (mul_le_mul_of_nonneg_left hcardR (by norm_num))
        _ ≤ (1 / 68 : ℝ) := by norm_num
    · have hB : friSmoothJohnsonEtaCommitBound params (1 / 100 : ℝ) ≤ 10 ^ 30 := by
        refine Nat.floor_le_of_le ?_
        rw [hdim, show params.firstStepLog = 1 from rfl]
        change 115200 * ((2 ^ 17 - 2 ^ (17 - 1) : ℕ) : ℝ) * ((2 ^ 17 : ℝ) ^ 2) /
            (((2 ^ 14 : ℕ) : ℝ) * ((1 / 100 : ℝ) ^ 6)) ≤ ((10 ^ 30 : ℕ) : ℝ)
        rw [show 2 ^ 17 - 2 ^ (17 - 1) = 65536 by decide]
        norm_num
      have hBmul : friSmoothJohnsonEtaCommitBound params (1 / 100 : ℝ) * 68 ≤
          Fintype.card BabyBearExt4 := by
        calc friSmoothJohnsonEtaCommitBound params (1 / 100 : ℝ) * 68
            ≤ 10 ^ 30 * 68 := Nat.mul_le_mul_right 68 hB
          _ ≤ 10 ^ 36 := by norm_num
          _ ≤ Fintype.card BabyBearExt4 := hcardN
      simpa only [Nat.cast_ofNat] using
        nnreal_div_le_of_mul_le Fintype.card_pos (by decide : 0 < 68) hBmul
    · have hbase : (((2 ^ 17 - 82575 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ≤ (3 / 8 : ℝ≥0) := by
        rw [show 2 ^ 17 - 82575 - 1 = 48496 by decide]
        exact_mod_cast (by norm_num : ((48496 : ℝ) / ((2 ^ 17 : ℕ) : ℝ)) ≤ 3 / 8)
      calc _ ≤ ((3 / 8 : ℝ≥0) ^ 123) := pow_le_pow_left₀ zero_le hbase 123
        _ ≤ ((3 / 8 : ℝ≥0) ^ 5) :=
          pow_le_pow_of_le_one zero_le (by exact_mod_cast (by norm_num : (3 / 8 : ℝ) ≤ 1))
            (by decide : 5 ≤ 123)
        _ ≤ 1 / 68 := by exact_mod_cast (by norm_num : ((3 / 8 : ℝ) ^ 5) ≤ 1 / 68)
  refine ⟨pow_dim0_not_mem_batchProximityLang params 5 82575 (by rw [hdim]; decide), hadm, hsucc,
    bcsROMError_lt_one_of_rbr (card_friBatchChal_ge 5) (by dsimp only [bud]; rw [hpoq]; decide) hε⟩

-- Codec wiring witness for `KoalaBearExt4` into `friBatchBCS_romSoundness_succWithin_of_unique`.
private example :
    let params := koalaBearExt4FRIParams 17 14 (fun _ => 1) 1 123 (by decide) (fun _ => le_rfl)
      (by rw [friCumLog_const_one le_rfl]; omega) le_rfl
      (by rw [friCumLog_const_one le_rfl]; norm_num)
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt KoalaBearExt4 17 5)
            (FRIBatchChal KoalaBearExt4 17 123 5))
          (FRIBatchStmt KoalaBearExt4 17 5 × BCSProof 16 KoalaBearExt4)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params 5) (encodeBinomialExt4LE 32 koalaBearP)
          (params.batchProximityLang 5 57343) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params 5)
        (fun _ => encodeBinomialExt4LE 32 koalaBearP))
      (fun σ b => bcsROMError 16 σ (Fintype.card (FRIBatchChal KoalaBearExt4 17 123 5))
        b.fsQueries (b.mtQueries + b.verQueries)
        (max (((2 ^ 17 : ℕ) : ℝ≥0) / (Fintype.card KoalaBearExt4 : ℝ≥0))
          ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123))) := by
  intro params
  exact friBatchBCS_romSoundness_succWithin_of_unique params 5 (e := 57343)
    (by rw [dim0_of_stepLog_one rfl rfl]; decide)
    (decodeBinomialExt4LE_leftInverse (w := 32) (p := koalaBearP)
      (W := (koalaBearW : ZMod koalaBearP)) (by decide))

end Cslib.Crypto.Protocols.FRI
