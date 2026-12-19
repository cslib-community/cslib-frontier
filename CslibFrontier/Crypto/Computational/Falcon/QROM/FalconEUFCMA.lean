/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Falcon.Concrete
public import CslibFrontier.Crypto.Computational.Falcon.QROM.GPVTrapdoor
public import CslibFrontier.Crypto.Computational.Falcon.Verification
public import CslibFrontier.Crypto.Game.Renyi
public import CslibFrontier.Crypto.Quantum.QROM.ProductMeasureReprogram
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FALCON QROM Security, NTRU Lattice Equivalence, and Concrete Parameters

Layer B instantiation of the generic GPV / QROM / Rényi foundations
(`GPVTrapdoor`, `Crypto.Game.Renyi`, `Crypto.Quantum.QROM.ProductMeasureReprogram`, and
`Crypto.Computational.SIS.ISIS`) on canonical `Cslib.Crypto.Falcon.{Verification, Concrete}`,
following Jackson & Miller (2026), *Bounding the Security of the FALCON Signature Scheme in the
Quantum Random Oracle Model* ([JacksonMiller2026], IACR ePrint 2026/3034 / `arXiv:2611.33666v2`,
revised 2026-12-14).

## Main Components

1. **Negacyclic `rotMatrix` invertibility & NTRU unimodular kernel equivalence**
   ([JacksonMiller2026], Lemmas 8–9, pp. 17–18): `reduceRingHom`,
   `rotMatrix_mul_eq_one_of_mul_eq_one`, `isUnit_rotMatrix_of_isUnit`, `NTRUTrapdoor`,
   `NTRUTrapdoor.pairFromCoords`, `NTRUTrapdoor.signingRelation_zero_iff_exists_coords`,
   `NTRUTrapdoor.falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords`,
   `NTRUTrapdoor.coords_unique`, and `NTRUTrapdoor.exists_nonzero_coords_of_verify_collision`
   (connecting canonical `isEll2Solution_falconVerificationMatrix_of_verify_collision` directly to
   nonzero NTRU lattice coordinates).
2. **Hermite-form single-target R-ISIS, verification equivalence, and NTRU learning**
   ([JacksonMiller2026], Definitions 14–16, pp. 9–10): `FalconRISISRelation`,
   `verify_eq_true_iff_exists_risis`, `falconRISIS_iff_matrix_eq`, `falconRISISGame`, and
   `falconNTRUAdvantage`.
3. **Axiom-free QROM reductions and Rényi sampler loss on canonical `Falcon.verify P`**
   ([JacksonMiller2026], Theorem 1 & Lemmas 11–13, pp. 12, 20–21):
   - `falcon_qrom_unconditional_le`: fixed-key bound for a single-stage unitary `QuantumOracleAlg`
     (without signing-oracle queries, using the algebraic branch average `mrSimProb`) against
     `Falcon.verify P h`.
   - `falcon_qrom_keyConditioned_unconditional_le`: good-key-conditioned bound combining
     `mrRealGame_le_trapdoorMRSimGame`, `keyConditioned_expect_le`, and `falconNTRUAdvantage`.
   - `falcon_qrom_unconditional_keyAvg_le`: full-support (`Good = Set.univ`) specialization.
   - `falcon_qrom_renyi_sampler_loss`: universe-polymorphic `Q`-query Rényi sampler transfer.
4. **Certified concrete parameter sets & computational threshold checks**
   ([JacksonMiller2026], Section 4.3.3, Tables 1–2, Eqs. (84)–(85), pp. 25–27):
   `nistQueryBits`, `FalconQROMParams` (`falcon512`, `falcon1024`, `jm26SL1`, `jm26SL45`, with
   proved primality, power-of-two dimension, and NTT splitting `2 * n ∣ q - 1`),
   `falcon_qrom_concrete_bound_of_params`, and `jm26_computational_threshold` (noting that printed
   Eq. (84) writes `2^{-c} · 2^2 / (2^{c+2} + 1)^2`, multiplying by `p_GS⁻¹ = 4` instead of
   dividing by it; `2^{-(3c + 7)}` is the exact sufficient condition for `c ≥ 1`).

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14).
* [P.-A. Fouque et al., *FALCON: Fast-Fourier Lattice-Based Compact Signatures over
  NTRU*][Falcon2020], Round 3 submission, v1.2.
-/

public section

namespace Cslib.Crypto.Falcon.QROM

open Finset Cslib Cslib.Crypto Cslib.Crypto.Falcon Cslib.Crypto.QROM Cslib.Probability Cslib.Quantum
open scoped BigOperators ENNReal NNReal Matrix Cslib.Probability.PMF

/-! ### Section 1: Negacyclic `rotMatrix` Invertibility and NTRU Kernel Equivalence -/

section NTRULattice

/-- Reduction modulo `P.q` as a ring homomorphism `Negacyclic ℤ P.n →+* Polynomial P`. -/
@[expose] def reduceRingHom (P : VerificationParams) : Negacyclic ℤ P.n →+* Polynomial P where
  toFun a := reduce P a.coeffs
  map_one' := by
    ext i
    simp only [reduce_coeffs, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext i
    simp only [reduce_coeffs, Negacyclic.coeffs_mul]
    have h := congrFun (map_negacyclicMul (Int.castRingHom (ZMod P.q)) a.coeffs b.coeffs) i
    simpa only [Function.comp_apply, eq_intCast] using
      (show (Int.castRingHom (ZMod P.q) ∘ a.coeffs) = (reduce P a.coeffs).coeffs from rfl) ▸
      (show (Int.castRingHom (ZMod P.q) ∘ b.coeffs) = (reduce P b.coeffs).coeffs from rfl) ▸ h
  map_zero' := by
    ext i
    simp only [reduce_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply, Int.cast_zero]
  map_add' a b := by
    ext i
    simp only [reduce_coeffs, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]

@[simp, scoped grind =] theorem reduceRingHom_apply (P : VerificationParams)
    (a : Negacyclic ℤ P.n) : reduceRingHom P a = reduce P a.coeffs :=
  rfl

@[simp, scoped grind =] theorem reduceRingHom_ofCoeffs (P : VerificationParams)
    (s : IntegerPolynomial P) : reduceRingHom P (Negacyclic.ofCoeffs s) = reduce P s :=
  rfl

/-- The modulus `P.q` vanishes in `Polynomial P`. -/
@[simp, scoped grind =] theorem natCast_q_eq_zero (P : VerificationParams) :
    (P.q : Polynomial P) = 0 := by
  ext i
  simp only [Negacyclic.coeffs_natCast, ZMod.natCast_self, Negacyclic.coeffs_zero, Pi.zero_apply]
  split_ifs <;> rfl

/-- Reduction modulo `P.q` annihilates `(P.q : Negacyclic ℤ P.n)`. -/
theorem reduceRingHom_natCast_q (P : VerificationParams) :
    reduceRingHom P (P.q : Negacyclic ℤ P.n) = 0 := by
  simp only [map_natCast, natCast_q_eq_zero]

/-- **Negacyclic rotation matrix invertibility** ([JacksonMiller2026], Lemma 8, p. 17, Eq. (45)):
if `a * b = 1` in `Negacyclic R n`, then `rotMatrix a.coeffs * rotMatrix b.coeffs = 1`. -/
theorem rotMatrix_mul_eq_one_of_mul_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {a b : Negacyclic R n} (hab : a * b = 1) :
    rotMatrix a.coeffs * rotMatrix b.coeffs = 1 := by
  rw [← rotMatrix_negacyclicMul, ← Negacyclic.coeffs_mul, hab, Negacyclic.rotMatrix_coeffs_one]

/-- A unit in `Negacyclic R n` induces a unit `rotMatrix`. -/
theorem isUnit_rotMatrix_of_isUnit {n : ℕ} {R : Type*} [CommRing R]
    {a : Negacyclic R n} (ha : IsUnit a) : IsUnit (rotMatrix a.coeffs) := by
  obtain ⟨u, rfl⟩ := ha
  exact isUnit_iff_exists_inv.mpr ⟨rotMatrix u.inv.coeffs,
    rotMatrix_mul_eq_one_of_mul_eq_one u.val_inv⟩

/-- An integer NTRU trapdoor `(f, g, F, G)` and public key `h = g · f⁻¹ mod q` over the negacyclic
ring `ℤ[x]/(x^n + 1)` ([JacksonMiller2026], Section 2, p. 4; Lemma 9, p. 17). -/
structure NTRUTrapdoor (P : VerificationParams) where
  /-- First secret polynomial `f ∈ ℤ[x]/(x^n + 1)`. -/
  f : Negacyclic ℤ P.n
  /-- Second secret polynomial `g ∈ ℤ[x]/(x^n + 1)`. -/
  g : Negacyclic ℤ P.n
  /-- First NTRU-equation completion `F ∈ ℤ[x]/(x^n + 1)`. -/
  F : Negacyclic ℤ P.n
  /-- Second NTRU-equation completion `G ∈ ℤ[x]/(x^n + 1)`. -/
  G : Negacyclic ℤ P.n
  /-- Public key polynomial `h ∈ ℤ_q[x]/(x^n + 1)`. -/
  h : Polynomial P
  /-- NTRU equation `f * G - g * F = q` in `ℤ[x]/(x^n + 1)`. -/
  ntruEq : f * G - g * F = (P.q : Negacyclic ℤ P.n)
  /-- Public key relation `f * h = g mod q`. -/
  pkEq : reduceRingHom P f * h = reduceRingHom P g
  /-- `f` is invertible modulo `(x^n + 1, q)`. -/
  f_unit : IsUnit (reduceRingHom P f)

namespace NTRUTrapdoor

variable {P : VerificationParams}

/-- Integer polynomial pair `(a * g + b * G, -(a * f + b * F))` generated from NTRU lattice
coordinates `(a, b) ∈ (ℤ[x]/(x^n + 1))²`. -/
@[expose] def pairFromCoords (T : NTRUTrapdoor P) (a b : Negacyclic ℤ P.n) :
    IntegerPolynomial P × IntegerPolynomial P :=
  ((a * T.g + b * T.G).coeffs, (-(a * T.f + b * T.F)).coeffs)

@[simp, scoped grind =] theorem pairFromCoords_fst (T : NTRUTrapdoor P) (a b : Negacyclic ℤ P.n) :
    (T.pairFromCoords a b).1 = (a * T.g + b * T.G).coeffs := rfl

@[simp, scoped grind =] theorem pairFromCoords_snd (T : NTRUTrapdoor P) (a b : Negacyclic ℤ P.n) :
    (T.pairFromCoords a b).2 = (-(a * T.f + b * T.F)).coeffs := rfl

private theorem coeffs_natCast_q_mul (z : Negacyclic ℤ P.n) (i : Fin P.n) :
    ((P.q : Negacyclic ℤ P.n) * z).coeffs i = (P.q : ℤ) * z.coeffs i := by
  rw [show (P.q : Negacyclic ℤ P.n) = algebraMap ℤ (Negacyclic ℤ P.n) (P.q : ℤ) by simp,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul]

/-- Any element in the kernel of `reduceRingHom P` is divisible by `P.q` in `Negacyclic ℤ P.n`. -/
theorem exists_q_mul_of_reduceRingHom_eq_zero (x : Negacyclic ℤ P.n)
    (hx : reduceRingHom P x = 0) :
    ∃ y : Negacyclic ℤ P.n, (P.q : Negacyclic ℤ P.n) * y = x := by
  have hdvd : ∀ i : Fin P.n, (P.q : ℤ) ∣ x.coeffs i := fun i => by
    have hi := congrArg (fun p : Polynomial P => p.coeffs i) hx
    simp only [reduceRingHom_apply, reduce_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x.coeffs i) P.q).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => x.coeffs i / (P.q : ℤ), ?_⟩
  ext i
  rw [coeffs_natCast_q_mul, Negacyclic.coeffs_ofCoeffs, Int.mul_ediv_cancel' (hdvd i)]

private theorem cancel_natCast_q {x y : Negacyclic ℤ P.n}
    (hxy : (P.q : Negacyclic ℤ P.n) * x = (P.q : Negacyclic ℤ P.n) * y) : x = y := by
  have hq : (P.q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr P.q_pos.ne'
  ext i
  have hi := congrArg (fun p : Negacyclic ℤ P.n => p.coeffs i) hxy
  rw [coeffs_natCast_q_mul, coeffs_natCast_q_mul] at hi
  exact mul_left_cancel₀ hq hi

/-- **NTRU unimodular kernel lattice equivalence** ([JacksonMiller2026], Lemma 9, p. 17,
Eqs. (47)–(53)): an integer pair `(s₁, s₂)` lies in the `q`-ary verification kernel
`SigningRelation P T.h 0 s₁ s₂` (`s₁ + s₂ · h ≡ 0 mod q`) if and only if `(s₁, s₂)` is an integer
negacyclic combination `(a * g + b * G, -(a * f + b * F))` of the NTRU trapdoor basis. -/
theorem signingRelation_zero_iff_exists_coords (T : NTRUTrapdoor P)
    (s₁ s₂ : IntegerPolynomial P) :
    SigningRelation P T.h 0 s₁ s₂ ↔
      ∃ a b : Negacyclic ℤ P.n, T.pairFromCoords a b = (s₁, s₂) := by
  have hntru_mod : reduceRingHom P T.f * reduceRingHom P T.G =
      reduceRingHom P T.g * reduceRingHom P T.F :=
    sub_eq_zero.mp <| by
      simpa only [map_sub, map_mul, reduceRingHom_natCast_q] using
        congrArg (reduceRingHom P) T.ntruEq
  constructor
  · intro hrel
    let u₁ : Negacyclic ℤ P.n := Negacyclic.ofCoeffs s₁
    let u₂ : Negacyclic ℤ P.n := Negacyclic.ofCoeffs s₂
    have hrel' : reduceRingHom P u₁ + reduceRingHom P u₂ * T.h = 0 := hrel
    have hmod_b : reduceRingHom P (u₁ * T.f + u₂ * T.g) = 0 := by
      simp only [map_add, map_mul, ← T.pkEq]
      linear_combination reduceRingHom P T.f * hrel'
    have hmod_a : reduceRingHom P (u₁ * T.F + u₂ * T.G) = 0 := by
      apply T.f_unit.mul_left_cancel
      rw [mul_zero]
      simp only [map_add, map_mul]
      linear_combination
        reduceRingHom P T.f * reduceRingHom P T.F * hrel' +
        reduceRingHom P u₂ * hntru_mod -
        reduceRingHom P u₂ * reduceRingHom P T.F * T.pkEq
    obtain ⟨b, hb⟩ := exists_q_mul_of_reduceRingHom_eq_zero (u₁ * T.f + u₂ * T.g) hmod_b
    obtain ⟨a', ha'⟩ := exists_q_mul_of_reduceRingHom_eq_zero (u₁ * T.F + u₂ * T.G) hmod_a
    refine ⟨-a', b, Prod.ext ?_ ?_⟩
    · have hu₁ : (-a') * T.g + b * T.G = u₁ := cancel_natCast_q <| by
        linear_combination -T.g * ha' + T.G * hb + u₁ * T.ntruEq
      simpa only [pairFromCoords_fst] using congrArg Negacyclic.coeffs hu₁
    · have hu₂ : -((-a') * T.f + b * T.F) = u₂ := cancel_natCast_q <| by
        linear_combination T.f * ha' - T.F * hb + u₂ * T.ntruEq
      simpa only [pairFromCoords_snd] using congrArg Negacyclic.coeffs hu₂
  · rintro ⟨a, b, hpair⟩
    have hs₁ : s₁ = (a * T.g + b * T.G).coeffs := congrArg Prod.fst hpair.symm
    have hs₂ : s₂ = (-(a * T.f + b * T.F)).coeffs := congrArg Prod.snd hpair.symm
    rw [SigningRelation, hs₁, hs₂, ← reduceRingHom_apply, ← reduceRingHom_apply]
    apply T.f_unit.mul_left_cancel
    rw [mul_zero]
    simp only [map_add, map_neg, map_mul]
    linear_combination
      -(reduceRingHom P a * reduceRingHom P T.f * T.pkEq) +
      reduceRingHom P b * hntru_mod -
      reduceRingHom P b * reduceRingHom P T.F * T.pkEq

/-- Direct connection to canonical `falconVerificationMatrix P T.h` and `falconPairVec P s₁ s₂`:
a flattened integer vector `(s₁, s₂)` lies in the `q`-ary parity-check kernel of
`falconVerificationMatrix P T.h` iff it is generated by the NTRU trapdoor basis. -/
theorem falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords (T : NTRUTrapdoor P)
    (s₁ s₂ : IntegerPolynomial P) :
    falconVerificationMatrix P T.h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) = 0 ↔
      ∃ a b : Negacyclic ℤ P.n, T.pairFromCoords a b = (s₁, s₂) :=
  (falconVerificationMatrix_mulVec_eq_zero_iff P T.h s₁ s₂).trans
    (T.signingRelation_zero_iff_exists_coords s₁ s₂)

/-- The NTRU trapdoor coordinates `(a, b)` generating a lattice vector `(s₁, s₂)` are unique. -/
theorem coords_unique (T : NTRUTrapdoor P) {a₁ b₁ a₂ b₂ : Negacyclic ℤ P.n}
    (h : T.pairFromCoords a₁ b₁ = T.pairFromCoords a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₁ * T.g + b₁ * T.G = a₂ * T.g + b₂ * T.G :=
    Negacyclic.coeffs_injective (congrArg Prod.fst h)
  have h2 : a₁ * T.f + b₁ * T.F = a₂ * T.f + b₂ * T.F :=
    neg_injective (Negacyclic.coeffs_injective (congrArg Prod.snd h))
  have hcramer (x₁ x₂ u v : Negacyclic ℤ P.n)
      (hL : (T.f * T.G - T.g * T.F) * x₁ = (a₁ * T.f + b₁ * T.F) * u + (a₁ * T.g + b₁ * T.G) * v)
      (hR : (T.f * T.G - T.g * T.F) * x₂ = (a₂ * T.f + b₂ * T.F) * u + (a₂ * T.g + b₂ * T.G) * v) :
      x₁ = x₂ :=
    cancel_natCast_q (by rw [← T.ntruEq, hL, hR, h1, h2])
  exact ⟨hcramer a₁ a₂ T.G (-T.F) (by ring) (by ring),
    hcramer b₁ b₂ (-T.g) T.f (by ring) (by ring)⟩

/-- **Shared-target signature collision to nonzero NTRU trapdoor coordinates**: combining
canonical `isEll2Solution_falconVerificationMatrix_of_verify_collision` with
`falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords` and `coords_unique`, any two distinct
accepted signatures `s₂ ≠ s₂'` for the same `(T.h, c)` yield a nonzero NTRU lattice coordinate pair
`(a, b) ≠ (0, 0)` whose image equals the reconstructed difference
`(reconstructFirst P T.h c s₂ - reconstructFirst P T.h c s₂', s₂ - s₂')` and satisfies the
`2 * √P.squaredNormBound` Euclidean SIS bound. -/
theorem exists_nonzero_coords_of_verify_collision (T : NTRUTrapdoor P) {c : Polynomial P}
    {s₂ s₂' : IntegerPolynomial P} (hne : s₂ ≠ s₂')
    (hv : verify P T.h c s₂ = true) (hv' : verify P T.h c s₂' = true) :
    ∃ a b : Negacyclic ℤ P.n, (a ≠ 0 ∨ b ≠ 0) ∧
      T.pairFromCoords a b =
        (reconstructFirst P T.h c s₂ - reconstructFirst P T.h c s₂', s₂ - s₂') ∧
      SIS.IsEll2Solution (falconVerificationMatrix P T.h) (2 * Real.sqrt P.squaredNormBound)
        (falconPairVec P (reconstructFirst P T.h c s₂ - reconstructFirst P T.h c s₂')
          (s₂ - s₂')) := by
  have hsol := isEll2Solution_falconVerificationMatrix_of_verify_collision hne hv hv'
  obtain ⟨a, b, hab⟩ :=
    (T.falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords _ _).mp hsol.2.2
  have hnz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : T.pairFromCoords a b = (0, 0) := by
      simp [pairFromCoords, h0.1, h0.2]
    have hs₂ : s₂ - s₂' = 0 := congrArg Prod.snd (hab.symm.trans hzero)
    exact hne (sub_eq_zero.mp hs₂)
  exact ⟨a, b, hnz, hab, hsol⟩

end NTRUTrapdoor

end NTRULattice

/-! ### Section 2: Single-Target Hermite-Form R-ISIS and NTRU Learning -/

section RISISAndNTRU

/-- Single-target Hermite-form R-ISIS relation for FALCON ([JacksonMiller2026], Definition 16,
p. 10): `(s₁, s₂)` satisfies `s₁ + s₂ · h ≡ c mod q` and `‖(s₁, s₂)‖² ≤ P.squaredNormBound`. -/
@[expose] def FalconRISISRelation (P : VerificationParams) (h c : Polynomial P)
    (s₁ s₂ : IntegerPolynomial P) : Prop :=
  SigningRelation P h c s₁ s₂ ∧ pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound

/-- **Exact equivalence between `Falcon.verify` and Hermite-form R-ISIS**:
Algorithm 16 accepts `s₂` against `(h, c)` if and only if there exists an integer polynomial `s₁`
such that `(s₁, s₂)` is a valid R-ISIS solution for `(h, c)`. -/
theorem verify_eq_true_iff_exists_risis (P : VerificationParams) (h c : Polynomial P)
    (s₂ : IntegerPolynomial P) :
    verify P h c s₂ = true ↔ ∃ s₁ : IntegerPolynomial P, FalconRISISRelation P h c s₁ s₂ :=
  ⟨fun hv => ⟨reconstructFirst P h c s₂, signingRelation_reconstructFirst P h c s₂,
      (verify_eq_true_iff P h c s₂).mp hv⟩,
   fun ⟨_, hrel, hnorm⟩ => verify_of_signingRelation_of_bound hrel hnorm⟩

/-- Equivalence between `FalconRISISRelation` and the flattened matrix-vector equation
`falconVerificationMatrix P h *ᵥ (s₁, s₂) = c.coeffs` with squared `ℓ₂`-norm bound. -/
theorem falconRISIS_iff_matrix_eq (P : VerificationParams) (h c : Polynomial P)
    (s₁ s₂ : IntegerPolynomial P) :
    FalconRISISRelation P h c s₁ s₂ ↔
      falconVerificationMatrix P h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) = c.coeffs ∧
        (∑ k : Fin (2 * P.n), (falconPairVec P s₁ s₂ k : ℝ) ^ 2) ≤ (P.squaredNormBound : ℝ) := by
  rw [FalconRISISRelation, SigningRelation, falconVerificationMatrix_mulVec_falconPairVec,
    sum_sq_falconPairVec, Nat.cast_le]
  exact and_congr ⟨fun hEq => by rw [hEq], fun hEq => Negacyclic.ext hEq⟩ Iff.rfl

/-- Single-target Hermite-form R-ISIS security game ([JacksonMiller2026], Definition 16, p. 10):
sample `(h, c)` uniformly from `(Polynomial P)²`, run solver `S h c` to obtain `s₂`, and win iff
`verify P h c s₂ = true` (equivalently `∃ s₁, FalconRISISRelation P h c s₁ s₂`). -/
@[expose] noncomputable def falconRISISGame (P : VerificationParams)
    (S : Polynomial P → Polynomial P → PMF (IntegerPolynomial P)) : Game :=
  (PMF.uniformOfFintype (Polynomial P)).bind fun h =>
    (PMF.uniformOfFintype (Polynomial P)).bind fun c =>
      (S h c).map fun s₂ => verify P h c s₂

/-- NTRU learning distinguishing advantage ([JacksonMiller2026], Definition 14, p. 9):
distinguishing a generated NTRU public key `pkDist` from a uniformly random polynomial in
`Polynomial P`. -/
@[expose] noncomputable def falconNTRUAdvantage (P : VerificationParams)
    (pkDist : PMF (Polynomial P)) (D : Polynomial P → Game) : ℝ≥0 :=
  Game.advantage (pkDist.bind D) ((PMF.uniformOfFintype (Polynomial P)).bind D)

end RISISAndNTRU

/-! ### Section 3: Axiom-Free QROM Reductions and Rényi Sampler Loss on `Falcon.verify` -/

section FalconQROMSecurity

private theorem succProbability_bind_real {α : Type*} [Fintype α] (μ : PMF α) (G : α → Game) :
    (Game.succProbability (μ.bind G) : ℝ) =
      ∑ a : α, (μ a).toReal * (Game.succProbability (G a) : ℝ) := by
  change ((μ.bind G) true).toReal = ∑ a : α, (μ a).toReal * (G a true).toReal
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact sum_congr rfl fun _ _ => ENNReal.toReal_mul

/-- **Fixed-key axiom-free QROM reduction on canonical `Falcon.verify P`**:
for any fixed public key `h : Polynomial P`, any `q`-query single-stage unitary `QuantumOracleAlg`
(without signing-oracle queries) attempting to output `(x, s₂)` passing
`Falcon.verify P h (H x) s₂ = true` against a uniform random oracle `H : ι → Polynomial P`, and
any trapdoor-simulated syndrome distribution `ν` at statistical distance `≤ δ` from uniform,
`Pr[Real QROM] ≤ (2q + 1)² · (Pr[Trapdoor MR-Sim] + δ) + 4(q + 1)√δ` (where `trapdoorMRSimGame`
uses the algebraic branch average `mrSimProb` from `MeasureReprogram.lean`). -/
theorem falcon_qrom_unconditional_le
    (P : VerificationParams) {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (h : Polynomial P) (A : QuantumOracleAlg ι (Polynomial P) W) (hinit : ‖A.init‖ ≤ 1)
    {q : ℕ} (hq : A.queries ≤ q)
    (outX : ι × Polynomial P × W → ι) (outSig : ι × Polynomial P × W → IntegerPolynomial P)
    (ν : PMF (Polynomial P)) {δ : ℝ≥0}
    (hδ : CloseTo ν (PMF.uniformOfFintype (Polynomial P)) δ) :
    Game.succProbability
        (mrRealGame addStep A hinit outX outSig (fun _ c s₂ => verify P h c s₂)) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0) ^ 2 *
          (Game.succProbability
            (trapdoorMRSimGame addStep A hinit outX outSig
              (fun _ c s₂ => verify P h c s₂) ν) + δ) +
        4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ :=
  mrRealGame_le_trapdoorMRSimGame A hinit hq outX outSig (fun _ c s₂ => verify P h c s₂) ν hδ

/-- **Good-key-conditioned axiom-free QROM reduction on `Falcon.verify P`**
(combining `mrRealGame_le_trapdoorMRSimGame`, `keyConditioned_expect_le`, and
`falconNTRUAdvantage`, cf. [JacksonMiller2026], Lemmas 11–13, pp. 20–21):
for a key-generation law `keyGenPK` conditioned on a good-key event `Good` (e.g., Gram–Schmidt
norm within bound) with positive probability `p_good := (keyGenPK.toOuterMeasure Good).toReal`,
every single-stage unitary `QuantumOracleAlg` family `A` with `≤ q` oracle queries satisfies
`Pr[Real QROM | Good] ≤ (2q + 1)² · (p_good⁻¹ · (Pr[Ideal-Key Trapdoor MR-Sim] + Adv^NTRU) + δ) +`
`4(q + 1)√δ`. -/
theorem falcon_qrom_keyConditioned_unconditional_le
    (P : VerificationParams) {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (keyGenPK : PMF (Polynomial P)) (Good : Set (Polynomial P))
    (hgood : ∃ pk ∈ Good, pk ∈ keyGenPK.support)
    (A : Polynomial P → QuantumOracleAlg ι (Polynomial P) W)
    (hinit : ∀ h, ‖(A h).init‖ ≤ 1) {q : ℕ} (hq : ∀ h, (A h).queries ≤ q)
    (outX : Polynomial P → ι × Polynomial P × W → ι)
    (outSig : Polynomial P → ι × Polynomial P × W → IntegerPolynomial P)
    (ν : Polynomial P → PMF (Polynomial P)) {δ : ℝ≥0}
    (hδ : ∀ h, CloseTo (ν h) (PMF.uniformOfFintype (Polynomial P)) δ) :
    let simGame (h : Polynomial P) : Game :=
      trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
        (fun _ c s₂ => verify P h c s₂) (ν h)
    (Game.succProbability
        ((keyGenPK.filter Good hgood).bind fun h =>
          mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
            (fun _ c s₂ => verify P h c s₂)) : ℝ) ≤
      (((2 * q + 1 : ℕ) : ℝ) ^ 2) *
          (((keyGenPK.toOuterMeasure Good).toReal)⁻¹ *
            ((Game.succProbability ((PMF.uniformOfFintype (Polynomial P)).bind simGame) : ℝ) +
              (falconNTRUAdvantage P keyGenPK simGame : ℝ)) + (δ : ℝ)) +
        4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
  intro simGame
  have hne : keyGenPK.toOuterMeasure Good ≠ 0 := by
    obtain ⟨pk, hpkG, hpkS⟩ := hgood
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨pk, hpkS, hpkG⟩
  have hp_pos : 0 < (keyGenPK.toOuterMeasure Good).toReal :=
    ENNReal.toReal_pos hne (Cslib.Probability.PMF.toOuterMeasure_ne_top keyGenPK Good)
  have havg :
      (Game.succProbability
          ((keyGenPK.filter Good hgood).bind fun h =>
            mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂)) : ℝ) ≤
        (((2 * q + 1 : ℕ) : ℝ) ^ 2) *
            ((Game.succProbability ((keyGenPK.filter Good hgood).bind simGame) : ℝ) + (δ : ℝ)) +
          4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
    rw [succProbability_bind_real, succProbability_bind_real]
    calc ∑ h : Polynomial P, ((keyGenPK.filter Good hgood) h).toReal *
            (Game.succProbability (mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂)) : ℝ)
        ≤ ∑ h : Polynomial P, ((keyGenPK.filter Good hgood) h).toReal *
            ((((2 * q + 1 : ℕ) : ℝ) ^ 2) *
              ((Game.succProbability (simGame h) : ℝ) + (δ : ℝ)) +
              4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ)) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by
            simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
              NNReal.coe_ofNat, Real.coe_sqrt] using
              NNReal.coe_le_coe.mpr (falcon_qrom_unconditional_le P h (A h) (hinit h) (hq h)
                (outX h) (outSig h) (ν h) (hδ h))) ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul, Finset.mul_sum]
          congr 1; congr 1
          exact sum_congr rfl fun _ _ => by ring
  have hcond := keyConditioned_expect_le keyGenPK (PMF.uniformOfFintype (Polynomial P)) Good hgood
    (fun h => (Game.succProbability (simGame h) : ℝ)) (fun _ => NNReal.coe_nonneg _)
  rw [← succProbability_bind_real, ← succProbability_bind_real, ← succProbability_bind_real,
    ← Game.coe_advantage] at hcond
  have hdiv : (Game.succProbability ((keyGenPK.filter Good hgood).bind simGame) : ℝ) ≤
      ((keyGenPK.toOuterMeasure Good).toReal)⁻¹ *
        ((Game.succProbability ((PMF.uniformOfFintype (Polynomial P)).bind simGame) : ℝ) +
          (falconNTRUAdvantage P keyGenPK simGame : ℝ)) := by
    rw [inv_mul_eq_div, le_div_iff₀' hp_pos]
    exact hcond
  nlinarith [sq_nonneg ((2 * q + 1 : ℕ) : ℝ)]

/-- **Key-averaged axiom-free QROM reduction on `Falcon.verify P`**:
full-support (`Good = Set.univ`) specialization of `falcon_qrom_keyConditioned_unconditional_le`,
bounding real-key single-stage unitary QROM forgery against ideal-key `trapdoorMRSimGame` plus
`falconNTRUAdvantage`. -/
theorem falcon_qrom_unconditional_keyAvg_le
    (P : VerificationParams) {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (keyGenPK : PMF (Polynomial P))
    (A : Polynomial P → QuantumOracleAlg ι (Polynomial P) W)
    (hinit : ∀ h, ‖(A h).init‖ ≤ 1) {q : ℕ} (hq : ∀ h, (A h).queries ≤ q)
    (outX : Polynomial P → ι × Polynomial P × W → ι)
    (outSig : Polynomial P → ι × Polynomial P × W → IntegerPolynomial P)
    (ν : Polynomial P → PMF (Polynomial P)) {δ : ℝ≥0}
    (hδ : ∀ h, CloseTo (ν h) (PMF.uniformOfFintype (Polynomial P)) δ)
    (adv_ntru : ℝ≥0)
    (hntru :
      falconNTRUAdvantage P keyGenPK
        (fun h => trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
          (fun _ c s₂ => verify P h c s₂) (ν h)) ≤ adv_ntru) :
    Game.succProbability
        (keyGenPK.bind fun h =>
          mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
            (fun _ c s₂ => verify P h c s₂)) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0) ^ 2 *
          (Game.succProbability
            ((PMF.uniformOfFintype (Polynomial P)).bind fun h =>
              trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
                (fun _ c s₂ => verify P h c s₂) (ν h)) + adv_ntru + δ) +
        4 * ((q + 1 : ℕ) : ℝ≥0) * NNReal.sqrt δ := by
  obtain ⟨pk₀, hpk₀⟩ := keyGenPK.support_nonempty
  have hgood : ∃ pk ∈ (Set.univ : Set (Polynomial P)), pk ∈ keyGenPK.support :=
    ⟨pk₀, Set.mem_univ _, hpk₀⟩
  have huniv : keyGenPK.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ, keyGenPK.tsum_coe]
  have hfilt : keyGenPK.filter Set.univ hgood = keyGenPK := by
    ext x
    simp only [PMF.filter_apply, Set.indicator_univ, keyGenPK.tsum_coe, inv_one, mul_one]
  have hbound := falcon_qrom_keyConditioned_unconditional_le P keyGenPK Set.univ hgood
    A hinit hq outX outSig ν hδ
  dsimp only at hbound
  rw [hfilt, huniv, ENNReal.toReal_one, inv_one, one_mul] at hbound
  have hntru' : (falconNTRUAdvantage P keyGenPK
      (fun h => trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
        (fun _ c s₂ => verify P h c s₂) (ν h)) : ℝ) ≤ (adv_ntru : ℝ) :=
    NNReal.coe_le_coe.mpr hntru
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, Real.coe_sqrt]
  nlinarith [sq_nonneg ((2 * q + 1 : ℕ) : ℝ)]

/-- **Rényi-divergence sampler-loss lifting for `Q` signing queries**
([Prest2017], locator not verified; [JacksonMiller2026], Section 2 & Lemma 4, pp. 6, 13):
if the real signing game replaces `Q` ideal Gaussian samples by real sampler draws whose per-query
order-`α` Rényi divergence is at most `ε`, then any forgery bound `B` under the ideal sampler
transfers to `exp (((α - 1) / α) * (Q * ε)) * B ^ (1 - 1 / α)`. -/
theorem falcon_qrom_renyi_sampler_loss {S : Type*} {Q : ℕ} {α ε B : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε)
    {p_real p_ideal : PMF S}
    (hdiv : PMF.renyiDiv α p_real p_ideal ≤ ENNReal.ofReal ε)
    (win : (Fin Q → S) → Game)
    (hideal : (Game.succProbability ((PMF.iid p_ideal Q).bind win) : ℝ) ≤ B) :
    (Game.succProbability ((PMF.iid p_real Q).bind win) : ℝ) ≤
      Real.exp (((α - 1) / α) * ((Q : ℝ) * ε)) * B ^ (1 - 1 / α) := by
  have h1 := Game.succProbability_le_of_renyiDiv_queries hα hε hdiv Q win
  have hexp_nn : 0 ≤ 1 - 1 / α := by
    rw [sub_nonneg, div_le_one (zero_lt_one.trans hα)]
    exact hα.le
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (NNReal.coe_nonneg _) hideal hexp_nn) (Real.exp_pos _).le)

end FalconQROMSecurity

/-! ### Section 4: Concrete Parameter Sets and Computational Security Thresholds -/

section ConcreteParams

/-- NIST security-level query-exponent upper bounds `C_ℓ` for SL1, SL2, SL3, SL4/5
([JacksonMiller2026], Table 1, p. 25): `Q ≤ 2 ^ C_ℓ` with `C_ℓ ∈ {64, 86, 96, 128}`. -/
@[expose] def nistQueryBits : Fin 4 → ℕ := ![64, 86, 96, 128]

@[simp, scoped grind =] theorem nistQueryBits_sl1 : nistQueryBits 0 = 64 := rfl
@[simp, scoped grind =] theorem nistQueryBits_sl2 : nistQueryBits 1 = 86 := rfl
@[simp, scoped grind =] theorem nistQueryBits_sl3 : nistQueryBits 2 = 96 := rfl
@[simp, scoped grind =] theorem nistQueryBits_sl45 : nistQueryBits 3 = 128 := rfl

/-- Certified FALCON QROM parameter set extending canonical `VerificationParams` with its
power-of-two ring dimension `n = 2 ^ logN`, prime modulus `q` satisfying the NTT congruence
`2 * n ∣ q - 1`, query-exponent bound `queryBits` (`c`), Euclidean norm bound `beta`, and salt
bit-length `saltBits` (`k = 320`) ([JacksonMiller2026], Section 4.3.3, Table 2, pp. 25–27). -/
structure FalconQROMParams where
  /-- Underlying verification parameters (`n`, `q`, `squaredNormBound`). -/
  verif : VerificationParams
  /-- Logarithm base 2 of the ring dimension `n = 2 ^ logN`. -/
  logN : ℕ
  /-- Query-exponent upper bound `c` (`Q ≤ 2 ^ c`). -/
  queryBits : ℕ
  /-- Euclidean norm threshold `β` (Table 2). -/
  beta : ℕ
  /-- Salt bit-length `k` (`320` for FALCON). -/
  saltBits : ℕ
  /-- Ring dimension is a power of two (`n = 2 ^ logN`). -/
  hdim : verif.n = 2 ^ logN
  /-- Modulus `q` is prime. -/
  hprime : Nat.Prime verif.q
  /-- NTT splitting condition `2 * n ∣ q - 1` (`q ≡ 1 mod 2n`). -/
  hntt : 2 * verif.n ∣ verif.q - 1

namespace FalconQROMParams

/-- Primality of the standard FALCON modulus `q = 12289`. -/
theorem prime_12289 : Nat.Prime 12289 := by norm_num

/-- Primality of the Jackson–Miller SL4/5 modulus `q = 40961`. -/
theorem prime_40961 : Nat.Prime 40961 := by norm_num

/-- FALCON-512 parameter set wrapping canonical `VerificationParams.falcon512`
([Falcon2020], Table 3.3; [JacksonMiller2026], Table 2, p. 27). -/
@[expose] def falcon512 : FalconQROMParams where
  verif := VerificationParams.falcon512
  logN := 9
  queryBits := 64
  beta := 5834
  saltBits := 320
  hdim := by decide
  hprime := prime_12289
  hntt := by decide

/-- FALCON-1024 parameter set wrapping canonical `VerificationParams.falcon1024`
([Falcon2020], Table 3.3; [JacksonMiller2026], Table 2, p. 27). -/
@[expose] def falcon1024 : FalconQROMParams where
  verif := VerificationParams.falcon1024
  logN := 10
  queryBits := 128
  beta := 8382
  saltBits := 320
  hdim := by decide
  hprime := prime_12289
  hntt := by decide

/-- Jackson–Miller (2026) QROM-proven NIST Security Level 1 parameter set
(`n = 2048, q = 12289, β = 70740`, [JacksonMiller2026], Table 2, p. 27). -/
@[expose] def jm26SL1 : FalconQROMParams where
  verif :=
    { n := 2048
      q := 12289
      squaredNormBound := 70740 ^ 2
      q_pos := by decide }
  logN := 11
  queryBits := 64
  beta := 70740
  saltBits := 320
  hdim := by decide
  hprime := prime_12289
  hntt := by decide

/-- Jackson–Miller (2026) QROM-proven NIST Security Level 4/5 parameter set
(`n = 4096, q = 40961, β = 254262`, [JacksonMiller2026], Table 2, p. 27). -/
@[expose] def jm26SL45 : FalconQROMParams where
  verif :=
    { n := 4096
      q := 40961
      squaredNormBound := 254262 ^ 2
      q_pos := by decide }
  logN := 12
  queryBits := 128
  beta := 254262
  saltBits := 320
  hdim := by decide
  hprime := prime_40961
  hntt := by decide

end FalconQROMParams

/-- **Concrete-parameter instantiation of `falcon_qrom_keyConditioned_unconditional_le`**:
specializes the good-key-conditioned QROM forgery bound to any certified `P : FalconQROMParams`
for adversaries making at most `2 ^ P.queryBits` oracle queries. -/
theorem falcon_qrom_concrete_bound_of_params
    (P : FalconQROMParams) {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (keyGenPK : PMF (Polynomial P.verif)) (Good : Set (Polynomial P.verif))
    (hgood : ∃ pk ∈ Good, pk ∈ keyGenPK.support)
    (A : Polynomial P.verif → QuantumOracleAlg ι (Polynomial P.verif) W)
    (hinit : ∀ h, ‖(A h).init‖ ≤ 1) (hq : ∀ h, (A h).queries ≤ 2 ^ P.queryBits)
    (outX : Polynomial P.verif → ι × Polynomial P.verif × W → ι)
    (outSig : Polynomial P.verif → ι × Polynomial P.verif × W → IntegerPolynomial P.verif)
    (ν : Polynomial P.verif → PMF (Polynomial P.verif)) {δ : ℝ≥0}
    (hδ : ∀ h, CloseTo (ν h) (PMF.uniformOfFintype (Polynomial P.verif)) δ) :
    let simGame (h : Polynomial P.verif) : Game :=
      trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
        (fun _ c s₂ => verify P.verif h c s₂) (ν h)
    (Game.succProbability
        ((keyGenPK.filter Good hgood).bind fun h =>
          mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
            (fun _ c s₂ => verify P.verif h c s₂)) : ℝ) ≤
      (((2 * 2 ^ P.queryBits + 1 : ℕ) : ℝ) ^ 2) *
          (((keyGenPK.toOuterMeasure Good).toReal)⁻¹ *
            ((Game.succProbability
                ((PMF.uniformOfFintype (Polynomial P.verif)).bind simGame) : ℝ) +
              (falconNTRUAdvantage P.verif keyGenPK simGame : ℝ)) + (δ : ℝ)) +
        4 * ((2 ^ P.queryBits + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) :=
  falcon_qrom_keyConditioned_unconditional_le P.verif keyGenPK Good hgood
    A hinit hq outX outSig ν hδ

/-- **Computational NTRU / R-ISIS security threshold** (cf. [JacksonMiller2026], Section 4.3.3,
Eqs. (84)–(85), p. 26): for `1 ≤ c`, `p_GS = 1/4` (`p_GS⁻¹ = 4`), and `adv ≤ 2^{-(3c + 7)}`,
`(4 · 2^c + 1)^2 · 4 · adv ≤ 2^{-c}`.
(Note: printed Eq. (84) of [JacksonMiller2026] writes `2^{-c} · 2^2 / (2^{c+2} + 1)^2`, multiplying
by `p_GS⁻¹ = 4` instead of dividing by it; `2^{-(3c + 7)}` is the exact sufficient condition for
`c ≥ 1`.) -/
theorem jm26_computational_threshold {c : ℕ} (hc : 1 ≤ c) {adv : ℝ}
    (hadv : adv ≤ (2 : ℝ) ^ (-(3 * c + 7 : ℤ))) :
    (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 * adv ≤ (2 : ℝ) ^ (-(c : ℤ)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h2c : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hc
  have hsq : (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 ≤ (2 : ℝ) ^ (2 * c + 7 : ℤ) := by
    have hpow_eq : (2 : ℝ) ^ (2 * c + 7 : ℤ) = 128 * ((2 : ℝ) ^ c) ^ 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) by norm_num,
        ← zpow_natCast (2 : ℝ) c, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ h2.ne']
      congr 1; push_cast; ring
    rw [hpow_eq]
    nlinarith
  calc (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 * adv
      ≤ (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(3 * c + 7 : ℤ)) :=
        mul_le_mul_of_nonneg_left hadv (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * c + 7 : ℤ) * (2 : ℝ) ^ (-(3 * c + 7 : ℤ)) :=
        mul_le_mul_of_nonneg_right hsq (zpow_nonneg h2.le _)
    _ = (2 : ℝ) ^ (-(c : ℤ)) := by
        rw [← zpow_add₀ h2.ne']
        congr 1; ring

end ConcreteParams

/-! ### Quantitative Non-Vacuity Witnesses -/

/-- Concrete `n = 1, q = 7` NTRU trapdoor `(f, g, F, G) = (2, 3, 1, 5)` with `h = 5 mod 7`
verifying `signingRelation_zero_iff_exists_coords`, `coords_unique`,
`verify_eq_true_iff_exists_risis`, and `exists_nonzero_coords_of_verify_collision` on two distinct
accepted signatures `s₂ = 0` and `s₂' = -2` at target `c = 0`, alongside SL1 (`c = 64`) and SL4/5
(`c = 128`) computational thresholds. -/
private example :
    let P : VerificationParams := ⟨1, 7, 100, by decide⟩
    let cMod (k : ZMod 7) : Polynomial P := Negacyclic.ofCoeffs (fun _ => k)
    ∃ T : NTRUTrapdoor P,
      T.h = cMod 5 ∧
      verify P T.h 0 (fun _ => 0) = true ∧
      verify P T.h 0 (fun _ => -2) = true ∧
      (∃ a b : Negacyclic ℤ P.n, (a ≠ 0 ∨ b ≠ 0) ∧
        T.pairFromCoords a b =
          (reconstructFirst P T.h 0 (fun _ => 0) - reconstructFirst P T.h 0 (fun _ => -2),
            (fun _ => (0 : ℤ)) - (fun _ => (-2 : ℤ)))) ∧
      (4 * (2 : ℝ) ^ FalconQROMParams.jm26SL1.queryBits + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(199 : ℤ)) ≤
        (2 : ℝ) ^ (-(FalconQROMParams.jm26SL1.queryBits : ℤ)) ∧
      (4 * (2 : ℝ) ^ FalconQROMParams.jm26SL45.queryBits + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(391 : ℤ)) ≤
        (2 : ℝ) ^ (-(FalconQROMParams.jm26SL45.queryBits : ℤ)) := by
  intro P cMod
  let cInt (k : ℤ) : Negacyclic ℤ P.n := Negacyclic.ofCoeffs (fun _ => k)
  have h24 : cMod 2 * cMod 4 = 1 := by
    ext i
    fin_cases i
    decide
  let T : NTRUTrapdoor P :=
    { f := cInt 2
      g := cInt 3
      F := cInt 1
      G := cInt 5
      h := cMod 5
      ntruEq := by
        ext i
        fin_cases i
        decide
      pkEq := by
        ext i
        fin_cases i
        decide
      f_unit := by
        have h2 : reduceRingHom P (cInt 2) = cMod 2 := by
          ext i
          fin_cases i
          decide
        rw [h2]
        exact isUnit_iff_exists_inv.mpr ⟨cMod 4, h24⟩ }
  have hpair : T.pairFromCoords (cInt 1) 0 = (fun _ => 3, fun _ => -2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
  have hpair0 : T.pairFromCoords 0 0 = (fun _ => 0, fun _ => 0) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
  have hv0 : verify P T.h 0 (fun _ => 0) = true :=
    (verify_eq_true_iff_exists_risis P T.h 0 (fun _ => 0)).mpr
      ⟨fun _ => 0, (T.signingRelation_zero_iff_exists_coords _ _).mpr ⟨0, 0, hpair0⟩, by decide⟩
  have hv2 : verify P T.h 0 (fun _ => -2) = true :=
    (verify_eq_true_iff_exists_risis P T.h 0 (fun _ => -2)).mpr
      ⟨fun _ => 3, (T.signingRelation_zero_iff_exists_coords _ _).mpr ⟨cInt 1, 0, hpair⟩, by decide⟩
  have hne : (fun _ : Fin P.n => (0 : ℤ)) ≠ (fun _ => -2) := fun h => by
    have := congrFun h ⟨0, by decide⟩
    norm_num at this
  obtain ⟨a, b, hnz, hab, _⟩ := T.exists_nonzero_coords_of_verify_collision hne hv0 hv2
  exact ⟨T, rfl, hv0, hv2, ⟨a, b, hnz, hab⟩,
    jm26_computational_threshold (c := 64) (by decide) le_rfl,
    jm26_computational_threshold (c := 128) (by decide) le_rfl⟩

end Cslib.Crypto.Falcon.QROM
