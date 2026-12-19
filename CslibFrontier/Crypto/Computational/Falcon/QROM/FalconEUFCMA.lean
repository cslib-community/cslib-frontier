/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Falcon.Concrete
public import CslibFrontier.Crypto.Computational.Falcon.QROM.HashAndSignQROM
public import CslibFrontier.Crypto.Computational.Falcon.Verification
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FALCON QROM EUF-CMA Security, NTRU Lattice Equivalence, and Concrete Parameters

Layer B instantiation of the generic GPV hash-and-sign QROM framework (`GPVTrapdoor`,
`RenyiTrapdoorLoss`, `HashAndSignQROM`) on canonical `Cslib.Crypto.Falcon.{Verification, Concrete}`,
following Jackson & Miller (2026), *Bounding the Security of the FALCON Signature Scheme in the
Quantum Random Oracle Model* ([JacksonMiller2026], IACR ePrint 2026/3034 / `arXiv:2611.33666v2`,
revised 2026-12-14).

## Main Components

1. **Negacyclic `rotMatrix` invertibility & NTRU unimodular kernel equivalence**
   ([JacksonMiller2026], Lemmas 8–9, pp. 17–18): `reduceRingHom`,
   `rotMatrix_mul_eq_one_of_mul_eq_one`, `NTRUTrapdoor`, `NTRUTrapdoor.pairFromCoords`,
   `NTRUTrapdoor.signingRelation_zero_iff_exists_coords`,
   `NTRUTrapdoor.falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords`, and
   `NTRUTrapdoor.coords_unique`. Establishes that the `q`-ary verification kernel
   `{ (s₁, s₂) | SigningRelation P T.h 0 s₁ s₂ }` (equivalently the kernel of canonical
   `falconVerificationMatrix P T.h`) equals the free `Negacyclic ℤ P.n`-module spanned by the NTRU
   trapdoor basis `(g, -f)` and `(G, -F)`.
2. **Hermite-form single-target R-ISIS, verification equivalence, and ISIS ↔ SIS reduction**
   ([JacksonMiller2026], Definitions 14–16, pp. 9–10; Lemma 14, p. 24):
   `FalconRISISRelation`, `verify_eq_true_iff_exists_risis`, `falconRISIS_iff_matrix_eq`,
   `falconRISISGame`, `falconNTRUAdvantage`, together with both directions of the concrete
   `PMF`-level ISIS ↔ SIS reduction over `ZMod q` (`isisGame_le_sisGame` and
   `sisGame_le_two_gamma_mul_isisGame` for prime `q`).
3. **FALCON QROM EUF-CMA, Key Recovery, and sEUF-CMA security bounds**
   ([JacksonMiller2026], Theorem 1, p. 12, Eq. (27); Section 4.2, pp. 22–23):
   - `falcon_qrom_eufcma_bound_jm26`: exact 7-game algebraic composition matching Theorem 1,
     Eq. (27) from explicit hop hypotheses (including the Bhaumik–Huang `64 Q² δ` lifting hop,
     [BhaumikHuang2026], locator not verified) and `closeTo_iid_saltReuse_saltResample`.
   - `falcon_qrom_eufcma_unconditional_qrom` & `falcon_qrom_eufcma_unconditional_keyAvg_le`:
     100% axiom-free QROM EUF-CMA reduction instantiated directly on `Cslib.Crypto.Falcon.verify P`
     and `QuantumOracleAlg` via `gpv_hashAndSign_qrom_unconditional_le`.
   - `falcon_qrom_eufcma_renyi_sampler_loss`: Rényi-divergence sampler-loss instantiation via
     `RenyiTrapdoorLoss`.
   - `falcon_keyRecovery_le_ntru` & `falcon_sEUFCMA_le_eufcma_add_risis` (Section 4.2, pp. 22–23).
4. **Concrete parameter sets & NIST security-level threshold checks**
   ([JacksonMiller2026], Section 4.3.3, Tables 1–2, pp. 25–27, Eqs. (79)–(85)):
   `FalconQROMParams` wrapping canonical `VerificationParams` for `falcon512`, `falcon1024`,
   `jm26SL1` (`n = 2048, q = 12289, β = 70740`), and `jm26SL45`
   (`n = 4096, q = 40961, β = 254262`), with proved primality (`Nat.Prime`), power-of-two dimension,
   NTT divisibility `2 * n ∣ q - 1`, and concrete non-computational/computational threshold
   inequalities. Note that in Eq. (84) (p. 26), the paper writes `2^{-c} · 2^2 / (2^{c+2} + 1)^2`
   (multiplying by `p_GS⁻¹ = 4` instead of dividing by it); `jm26_computational_threshold` proves
   the exact sufficient condition `(4 · 2^c + 1)^2 · 4 · adv ≤ 2^{-c}` from `adv ≤ 2^{-(3c+7)}`.

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14).
* [P.-A. Fouque et al., *FALCON: Fast-Fourier Lattice-Based Compact Signatures over
  NTRU*][Falcon2020], Round 3 submission, v1.2.
* [R. Bhaumik and Y.-H. Huang, *Indistinguishability Lifting for Keyed Oracles, Compressed Ideal
  Cipher, and More Applications*][BhaumikHuang2026], IACR ePrint 2026/2324 (locator not verified).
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
  have hmul :
      ((P.q : Negacyclic ℤ P.n) * Negacyclic.ofCoeffs fun j => x.coeffs j / (P.q : ℤ)).coeffs i =
      (P.q : ℤ) * (x.coeffs i / (P.q : ℤ)) := by
    rw [show (P.q : Negacyclic ℤ P.n) = algebraMap ℤ (Negacyclic ℤ P.n) (P.q : ℤ) by simp,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Negacyclic.coeffs_smul,
      Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_ofCoeffs]
  rw [hmul, Int.mul_ediv_cancel' (hdvd i)]

private theorem cancel_natCast_q {x y : Negacyclic ℤ P.n}
    (hxy : (P.q : Negacyclic ℤ P.n) * x = (P.q : Negacyclic ℤ P.n) * y) : x = y := by
  have hq : (P.q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr P.q_pos.ne'
  ext i
  have hi := congrArg (fun p : Negacyclic ℤ P.n => p.coeffs i) hxy
  have hscale (z : Negacyclic ℤ P.n) :
      ((P.q : Negacyclic ℤ P.n) * z).coeffs i = (P.q : ℤ) * z.coeffs i := by
    rw [show (P.q : Negacyclic ℤ P.n) = algebraMap ℤ (Negacyclic ℤ P.n) (P.q : ℤ) by simp,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Negacyclic.coeffs_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hscale x, hscale y] at hi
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
      reduceRingHom P T.g * reduceRingHom P T.F := by
    have h0 := congrArg (reduceRingHom P) T.ntruEq
    simp only [map_sub, map_mul, reduceRingHom_natCast_q] at h0
    exact sub_eq_zero.mp h0
  constructor
  · intro hrel
    let u₁ : Negacyclic ℤ P.n := Negacyclic.ofCoeffs s₁
    let u₂ : Negacyclic ℤ P.n := Negacyclic.ofCoeffs s₂
    have hrel' : reduceRingHom P u₁ + reduceRingHom P u₂ * T.h = 0 := hrel
    have hmod_b : reduceRingHom P (u₁ * T.f + u₂ * T.g) = 0 := by
      simp only [map_add, map_mul, ← T.pkEq]
      calc reduceRingHom P u₁ * reduceRingHom P T.f +
              reduceRingHom P u₂ * (reduceRingHom P T.f * T.h)
          = reduceRingHom P T.f * (reduceRingHom P u₁ + reduceRingHom P u₂ * T.h) := by ring
        _ = 0 := by rw [hrel', mul_zero]
    have hmod_a : reduceRingHom P (u₁ * T.F + u₂ * T.G) = 0 := by
      apply T.f_unit.mul_left_cancel
      rw [mul_zero]
      simp only [map_add, map_mul]
      calc reduceRingHom P T.f *
              (reduceRingHom P u₁ * reduceRingHom P T.F + reduceRingHom P u₂ * reduceRingHom P T.G)
          = reduceRingHom P T.f * reduceRingHom P u₁ * reduceRingHom P T.F +
              reduceRingHom P u₂ * (reduceRingHom P T.f * reduceRingHom P T.G) := by ring
        _ = reduceRingHom P T.f * reduceRingHom P u₁ * reduceRingHom P T.F +
              reduceRingHom P u₂ * ((reduceRingHom P T.f * T.h) * reduceRingHom P T.F) := by
              rw [hntru_mod, ← T.pkEq]
        _ = reduceRingHom P T.f * reduceRingHom P T.F *
              (reduceRingHom P u₁ + reduceRingHom P u₂ * T.h) := by ring
        _ = 0 := by rw [hrel', mul_zero]
    obtain ⟨b, hb⟩ := exists_q_mul_of_reduceRingHom_eq_zero (u₁ * T.f + u₂ * T.g) hmod_b
    obtain ⟨a', ha'⟩ := exists_q_mul_of_reduceRingHom_eq_zero (u₁ * T.F + u₂ * T.G) hmod_a
    refine ⟨-a', b, Prod.ext ?_ ?_⟩
    · have hu₁ : (-a') * T.g + b * T.G = u₁ := cancel_natCast_q <| by
        calc (P.q : Negacyclic ℤ P.n) * ((-a') * T.g + b * T.G)
            = -((P.q : Negacyclic ℤ P.n) * a') * T.g + ((P.q : Negacyclic ℤ P.n) * b) * T.G := by
                ring
          _ = -(u₁ * T.F + u₂ * T.G) * T.g + (u₁ * T.f + u₂ * T.g) * T.G := by rw [ha', hb]
          _ = (T.f * T.G - T.g * T.F) * u₁ := by ring
          _ = (P.q : Negacyclic ℤ P.n) * u₁ := by rw [T.ntruEq]
      simpa only [pairFromCoords_fst] using congrArg Negacyclic.coeffs hu₁
    · have hu₂ : -((-a') * T.f + b * T.F) = u₂ := cancel_natCast_q <| by
        calc (P.q : Negacyclic ℤ P.n) * -((-a') * T.f + b * T.F)
            = ((P.q : Negacyclic ℤ P.n) * a') * T.f - ((P.q : Negacyclic ℤ P.n) * b) * T.F := by
                ring
          _ = (u₁ * T.F + u₂ * T.G) * T.f - (u₁ * T.f + u₂ * T.g) * T.F := by rw [ha', hb]
          _ = (T.f * T.G - T.g * T.F) * u₂ := by ring
          _ = (P.q : Negacyclic ℤ P.n) * u₂ := by rw [T.ntruEq]
      simpa only [pairFromCoords_snd] using congrArg Negacyclic.coeffs hu₂
  · rintro ⟨a, b, hpair⟩
    have hs₁ : s₁ = (a * T.g + b * T.G).coeffs := congrArg Prod.fst hpair.symm
    have hs₂ : s₂ = (-(a * T.f + b * T.F)).coeffs := congrArg Prod.snd hpair.symm
    rw [SigningRelation, hs₁, hs₂, ← reduceRingHom_apply, ← reduceRingHom_apply]
    apply T.f_unit.mul_left_cancel
    rw [mul_zero]
    simp only [map_add, map_neg, map_mul]
    calc reduceRingHom P T.f *
            (reduceRingHom P a * reduceRingHom P T.g + reduceRingHom P b * reduceRingHom P T.G +
              -(reduceRingHom P a * reduceRingHom P T.f + reduceRingHom P b * reduceRingHom P T.F) *
                T.h)
        = reduceRingHom P a * reduceRingHom P T.f *
              (reduceRingHom P T.g - reduceRingHom P T.f * T.h) +
            reduceRingHom P b *
              (reduceRingHom P T.f * reduceRingHom P T.G -
                reduceRingHom P T.F * (reduceRingHom P T.f * T.h)) := by ring
      _ = 0 := by
          rw [T.pkEq, sub_self, mul_zero, zero_add, hntru_mod, mul_comm (reduceRingHom P T.F),
            sub_self, mul_zero]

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

end NTRUTrapdoor

end NTRULattice

/-! ### Section 2: Single-Target Hermite-Form R-ISIS, NTRU Learning, and ISIS ↔ SIS -/

section RISISAndSIS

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
    verify P h c s₂ = true ↔ ∃ s₁ : IntegerPolynomial P, FalconRISISRelation P h c s₁ s₂ := by
  constructor
  · intro hv
    refine ⟨reconstructFirst P h c s₂, ?_, (verify_eq_true_iff P h c s₂).mp hv⟩
    rw [SigningRelation]
    have hred : reduce P (reconstructFirst P h c s₂) = reconstructResidue P h c s₂ := by
      ext i
      simp only [reduce_coeffs, reconstructFirst, SIS.liftCentered, ZMod.coe_valMinAbs]
    rw [hred, reconstructResidue]
    abel
  · rintro ⟨s₁, hrel, hnorm⟩
    exact verify_of_signingRelation_of_bound hrel hnorm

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

/-! #### ISIS ↔ SIS Concrete Reduction ([JacksonMiller2026], Lemma 14, p. 24) -/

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
      decide (A *ᵥ (Int.cast ∘ x) = 0 ∧ x ≠ 0) && isShort x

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

private theorem insertColEquiv_mulVec {q k m : ℕ} (j : Fin (m + 1)) (u : (ZMod q)ˣ)
    (A : Matrix (Fin k) (Fin m) (ZMod q)) (t : Fin k → ZMod q) (x : Fin (m + 1) → ℤ) :
    insertColEquiv j u (A, t) *ᵥ (Int.cast ∘ x) =
      (fun r => (x j : ZMod q) * (u.inv * t r)) + A *ᵥ (Int.cast ∘ j.removeNth x) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [insertColEquiv_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.removeNth, mul_comm]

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
  rw [PMF.bind_map_prodMk_apply]
  simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]

/-- **ISIS ≤ SIS reduction** ([JacksonMiller2026], Lemma 14, first inequality, p. 24, Eq. (71)):
whenever prepending `1` preserves shortness
(`isShort_m x = true → isShort_m1 (Fin.cons 1 x) = true`, e.g. `ℓ_∞ ≤ β` for `1 ≤ β` or `ℓ₂² ≤ β²`
into `ℓ₂² ≤ β² + 1`), any ISIS solver yields a SIS solver with at least the same success
probability. -/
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
  by_cases hwin : (decide (A *ᵥ (Int.cast ∘ x) = t) && isShort_m x) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    have hmul0 : insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) (A, t) *ᵥ
        (Int.cast ∘ Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) = 0 := by
      rw [insertColEquiv_mulVec]
      have hrem : (0 : Fin (m + 1)).removeNth (Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) = x := by
        ext i; simp [Fin.removeNth]
      rw [hrem, hwin.1]
      ext r
      simp only [Pi.add_apply, Pi.zero_apply, Fin.cons_zero, Int.cast_one]
      have hinv : (-1 : (ZMod q)ˣ).inv = (-1 : ZMod q) := by rfl
      rw [hinv]
      ring
    have hne0 : Fin.cons (α := fun _ => ℤ) (1 : ℤ) x ≠ 0 := fun h0 => by
      have := congrFun h0 (0 : Fin (m + 1))
      simp at this
    have hwin' : (decide (insertColEquiv (0 : Fin (m + 1)) (-1 : (ZMod q)ˣ) (A, t) *ᵥ
        (Int.cast ∘ Fin.cons (α := fun _ => ℤ) (1 : ℤ) x) = 0 ∧
        Fin.cons (α := fun _ => ℤ) (1 : ℤ) x ≠ 0) &&
        isShort_m1 (Fin.cons (α := fun _ => ℤ) 1 x)) = true := by
      simp [hmul0, hne0, hshort x hwin.2]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (Eq.symm hwin'))
    · simp
    · exact le_rfl
  · split_ifs with h1
    · exact False.elim (hwin (Eq.symm h1))
    · exact False.elim (hwin (Eq.symm h1))
    · simp
    · simp

/-- Nonzero integers in `[-γ, γ]` as a `Finset ℤ` of exact cardinality `2 * γ`. -/
@[expose] def nonzeroInterval (γ : ℕ) : Finset ℤ :=
  (Finset.Icc (-(γ : ℤ)) (γ : ℤ)).erase 0

theorem card_nonzeroInterval (γ : ℕ) : (nonzeroInterval γ).card = 2 * γ := by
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
            arg 2; ext A
            rw [PMF.bind_comm]
            arg 2; ext j
            rw [PMF.bind_comm]
          rw [PMF.bind_comm]
          exact congrArg (PMF.uniformOfFintype (Fin (m + 1))).bind
            (funext fun j => PMF.bind_comm _ _ _)
    _ = unifJ.bind fun j => unifZ.bind fun z =>
          unifM.bind fun M => (B_sis M).map fun x =>
            sisToIsisMatch q k m γ hq hγq isShort_m j z M x := by
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun j _ =>
            Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z hz => ?_
          have hz' : z ∈ nonzeroInterval γ := by
            simpa [unifZ, PMF.mem_support_uniformOfFinset_iff] using hz
          let u : (ZMod q)ˣ := -(isUnit_zmod_of_mem_nonzeroInterval hq hγq hz').unit
          dsimp only [unifM]
          rw [uniform_insertCol_law (q := q) (k := k) (m := m) j u, PMF.bind_map, PMF.bind_bind]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun A _ => ?_
          rw [PMF.bind_map]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun t _ => ?_
          simp only [dite_eq_left hz', PMF.map_comp, Function.comp_def]
          refine congrArg (fun f => (B_sis (insertColEquiv j u (A, t))).map f)
            (funext fun x => ?_)
          have hAt : A *ᵥ (Int.cast ∘ j.removeNth x) = t ↔
              insertColEquiv j u (A, t) *ᵥ (Int.cast ∘ x) =
                (fun r => ((x j : ZMod q) + u.val) * insertColEquiv j u (A, t) r j) := by
            rw [insertColEquiv_mulVec]
            have hcol (r : Fin k) : insertColEquiv j u (A, t) r j = u.inv * t r := by
              simp only [insertColEquiv_apply, Fin.insertNth_apply_same]
            have hsub : (fun r => ((x j : ZMod q) + u.val) * insertColEquiv j u (A, t) r j) =
                (fun r => (x j : ZMod q) * (u.inv * t r)) + t := by
              ext r
              rw [hcol r, add_mul, ← mul_assoc u.val, u.val_inv, one_mul]
              rfl
            rw [hsub]
            exact ⟨fun h => by rw [h], fun h => add_left_cancel h⟩
          simp only [sisToIsisMatch, dite_eq_left hz']
          congr 1
          exact decide_eq_decide.mpr hAt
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
    by_cases hwin : (decide (M *ᵥ (Int.cast ∘ x) = 0 ∧ x ≠ 0) && isShort_m1 x) = true
    · simp only [hwin, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_right ?_ _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hmul, hnz⟩, hsh⟩ := hwin
      have hex : ∃ j₀ : Fin (m + 1), x j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hnz (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hz₀ : x j₀ ∈ nonzeroInterval γ := by
        simp only [nonzeroInterval, Finset.mem_erase, Finset.mem_Icc]
        exact ⟨hj₀, hbound x hsh j₀⟩
      have hpred : sisToIsisMatch q k m γ hq hγq isShort_m j₀ (x j₀) M x = true := by
        simp only [sisToIsisMatch, dite_eq_left hz₀, hmul, hdrop j₀ x hsh, Units.val_neg,
          IsUnit.unit_spec, add_neg_cancel, zero_mul, Bool.and_true, decide_eq_true_eq]
        rfl
      rw [PMF.bind_apply]
      refine le_trans ?_
        (le_tsum (fun j => unifJ j *
          (unifZ.map fun z => sisToIsisMatch q k m γ hq hγq isShort_m j z M x) true) j₀)
      rw [PMF.map_apply]
      refine le_trans ?_ (mul_le_mul_right (le_tsum _ (x j₀)) _)
      simp only [hpred, ↓reduceIte, unifJ, unifZ, PMF.uniformOfFintype_apply, Fintype.card_fin,
        PMF.uniformOfFinset_apply, hz₀, card_nonzeroInterval]
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · have hfalse : (decide (M *ᵥ (Int.cast ∘ x) = 0 ∧ x ≠ 0) && isShort_m1 x) = false :=
        Bool.eq_false_iff.mpr hwin
      rw [hfalse]
      simp
  ennreal_to_real at hlower
  simpa only [← one_div, Game.coe_succProbability] using hlower

end RISISAndSIS

/-! ### Section 3: FALCON QROM EUF-CMA, Key Recovery, and sEUF-CMA Security Theorems -/

section FalconQROMSecurity

/-- **FALCON⁺ QROM EUF-CMA Security Theorem (Theorem 1 composition)**
([JacksonMiller2026], Theorem 1, p. 12, Eq. (27)):
combines `closeTo_iid_saltReuse_saltResample` (salt-reuse vs salt-resampling loss
`Q · (χ + 2^{-λ}) / (2 - 2χ)` with `χ = 2^{-λ} + ((1 + ε) / (1 - ε)) · 2^{-2n}`), `2Q`-query
Measure-and-Reprogram (`(4Q + 1)²`), the Bhaumik–Huang `64 Q² δ` oracle-switching hop
([BhaumikHuang2026], locator not verified; cf. [JacksonMiller2026], Prop. 1 & Lemma 10,
pp. 18–19), the `Q · 2^{-λ}` sampler switch (Lemma 11, p. 20), and key-conditioning + NTRU
switching (`p_GS⁻¹ · (Adv^NTRU + Adv^R-ISIS)`, Lemma 13, p. 21) into the exact printed bound of
Equation (27). -/
theorem falcon_qrom_eufcma_bound_jm26
    {Q n lam : ℕ} {ε δ p_gs g_signPlus g_sign g_mr g_trapfree g_risis adv_ntru : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hχ_lt : (2 : ℝ) ^ (-(lam : ℤ)) + ((1 + ε) / (1 - ε)) * (2 : ℝ) ^ (-(2 * n : ℤ)) < 1)
    (hp_pos : 0 < p_gs)
    (h_salt : g_signPlus - g_sign ≤
      (Q : ℝ) * (((2 : ℝ) ^ (-(lam : ℤ)) + ((1 + ε) / (1 - ε)) * (2 : ℝ) ^ (-(2 * n : ℤ)) +
          (2 : ℝ) ^ (-(lam : ℤ))) /
        (2 - 2 * ((2 : ℝ) ^ (-(lam : ℤ)) + ((1 + ε) / (1 - ε)) * (2 : ℝ) ^ (-(2 * n : ℤ))))))
    (h_mr : g_sign ≤ (4 * (Q : ℝ) + 1) ^ 2 * g_mr)
    (h_oracle_and_sampler : g_mr - g_trapfree ≤
      64 * (Q : ℝ) ^ 2 * δ + (Q : ℝ) * (2 : ℝ) ^ (-(lam : ℤ)))
    (h_key : p_gs * g_trapfree ≤ adv_ntru + g_risis) :
    let χ : ℝ := (2 : ℝ) ^ (-(lam : ℤ)) + ((1 + ε) / (1 - ε)) * (2 : ℝ) ^ (-(2 * n : ℤ))
    g_signPlus ≤
      (4 * (Q : ℝ) + 1) ^ 2 * p_gs⁻¹ * (adv_ntru + g_risis) +
        (Q : ℝ) * ((χ + (2 : ℝ) ^ (-(lam : ℤ))) / (2 - 2 * χ) +
          (4 * (Q : ℝ) + 1) ^ 2 * (64 * (Q : ℝ) * δ + (2 : ℝ) ^ (-(lam : ℤ)))) := by
  intro χ
  have hbase := gpv_qrom_sevenHop_bound (Q := Q)
    (g_trap := g_trapfree + (Q : ℝ) * (2 : ℝ) ^ (-(lam : ℤ)))
    (g_rep1 := g_trapfree) (g_rep2 := g_trapfree)
    (g_risis := g_risis) (adv_key := adv_ntru)
    (ε_oracle := 64 * (Q : ℝ) ^ 2 * δ) (ε_sampler := (Q : ℝ) * (2 : ℝ) ^ (-(lam : ℤ)))
    hp_pos h_salt h_mr (by linarith) (by linarith) le_rfl (by linarith)
  have _ : 0 ≤ (1 + ε) / (1 - ε) := div_nonneg (by linarith) (sub_pos.mpr hε1).le
  have _ : 0 < 2 - 2 * χ := by linarith
  have hlin : (4 * (Q : ℝ) + 1) ^ 2 * (64 * (Q : ℝ) ^ 2 * δ + (Q : ℝ) * (2 : ℝ) ^ (-(lam : ℤ))) =
      (Q : ℝ) * ((4 * (Q : ℝ) + 1) ^ 2 * (64 * (Q : ℝ) * δ + (2 : ℝ) ^ (-(lam : ℤ)))) := by ring
  linarith

/-- **Unconditional axiom-free QROM EUF-CMA reduction on canonical `Falcon.verify P`**:
for any fixed public key `h : Polynomial P`, any `q`-query `QuantumOracleAlg` attempting to output
`(x, s₂)` passing `Falcon.verify P h (H x) s₂ = true` against a uniform random oracle
`H : ι → Polynomial P`, and any trapdoor-simulated syndrome distribution `ν` at statistical
distance `≤ δ` from `PMF.uniformOfFintype (Polynomial P)`,
`Pr[Real QROM Forgery] ≤ (2q + 1)² · (Pr[Trapdoor MR-Sim] + δ) + 4(q + 1)√δ`.
Directly instantiates `gpv_hashAndSign_qrom_unconditional_le` with zero axioms. -/
theorem falcon_qrom_eufcma_unconditional_qrom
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
  gpv_hashAndSign_qrom_unconditional_le A hinit hq outX outSig
    (fun _ c s₂ => verify P h c s₂) ν hδ

/-- **Key-averaged unconditional QROM EUF-CMA reduction on `Falcon.verify P`**:
lifts `falcon_qrom_eufcma_unconditional_qrom` from a fixed key `h` to a key-generation distribution
`keyGenPK` over `Polynomial P` with uniform syndrome closeness `δ` and NTRU key-switching
advantage `adv_ntru`. -/
theorem falcon_qrom_eufcma_unconditional_keyAvg_le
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
      Game.advantage
        (keyGenPK.bind fun h =>
          trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
            (fun _ c s₂ => verify P h c s₂) (ν h))
        ((PMF.uniformOfFintype (Polynomial P)).bind fun h =>
          trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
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
  have hreal_bind (μ : PMF (Polynomial P)) (G : Polynomial P → Game) :
      (Game.succProbability (μ.bind G) : ℝ) =
        ∑ h : Polynomial P, (μ h).toReal * (Game.succProbability (G h) : ℝ) := by
    change ((μ.bind G) true).toReal = ∑ h : Polynomial P, (μ h).toReal * (G h true).toReal
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun h _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact sum_congr rfl fun h _ => ENNReal.toReal_mul
  have hpt (h : Polynomial P) :
      (Game.succProbability
          (mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
            (fun _ c s₂ => verify P h c s₂)) : ℝ) ≤
        (((2 * q + 1 : ℕ) : ℝ) ^ 2) *
            ((Game.succProbability
              (trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
                (fun _ c s₂ => verify P h c s₂) (ν h)) : ℝ) + (δ : ℝ)) +
          4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
    have h0 := NNReal.coe_le_coe.mpr
      (falcon_qrom_eufcma_unconditional_qrom P h (A h) (hinit h) (hq h)
        (outX h) (outSig h) (ν h) (hδ h))
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat, Real.coe_sqrt] using h0
  have havg :
      (Game.succProbability
          (keyGenPK.bind fun h =>
            mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂)) : ℝ) ≤
        (((2 * q + 1 : ℕ) : ℝ) ^ 2) *
            ((Game.succProbability
              (keyGenPK.bind fun h =>
                trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
                  (fun _ c s₂ => verify P h c s₂) (ν h)) : ℝ) + (δ : ℝ)) +
          4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
    rw [hreal_bind, hreal_bind]
    calc ∑ h : Polynomial P, (keyGenPK h).toReal *
            (Game.succProbability (mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂)) : ℝ)
        ≤ ∑ h : Polynomial P, (keyGenPK h).toReal *
            ((((2 * q + 1 : ℕ) : ℝ) ^ 2) *
              ((Game.succProbability (trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
                (fun _ c s₂ => verify P h c s₂) (ν h)) : ℝ) + (δ : ℝ)) +
              4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ)) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hpt h) ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul, Finset.mul_sum]
          congr 1
          congr 1
          refine sum_congr rfl fun h _ => by ring
  have hntru' :
      (Game.succProbability
          (keyGenPK.bind fun h =>
            trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂) (ν h)) : ℝ) ≤
        (Game.succProbability
          ((PMF.uniformOfFintype (Polynomial P)).bind fun h =>
            trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂) (ν h)) : ℝ) + (adv_ntru : ℝ) := by
    have h1 := (abs_sub_le_iff.mp (Game.coe_advantage _ _ ▸ NNReal.coe_le_coe.mpr hntru)).1
    linarith
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, Real.coe_sqrt]
  nlinarith [sq_nonneg ((2 * (q : ℝ) + 1))]

/-- **Rényi-divergence sampler-loss lifting for `Q` signing queries**
([Prest2017], locator not verified; [JacksonMiller2026], Section 2 & Lemma 4, pp. 6, 13):
if the real signing game replaces `Q` ideal Gaussian samples by real sampler draws whose per-query
order-`α` Rényi divergence is at most `ε`, then any forgery bound `B` under the ideal sampler
transfers to `exp (((α - 1) / α) * (Q * ε)) * B ^ (1 - 1 / α)`. -/
theorem falcon_qrom_eufcma_renyi_sampler_loss {S : Type} {Q : ℕ} {α ε B : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε)
    {p_real p_ideal : PMF S}
    (hdiv : PMF.renyiDiv α p_real p_ideal ≤ ENNReal.ofReal ε)
    (win : (Fin Q → S) → Game)
    (hideal : (Game.succProbability ((PMF.iid p_ideal Q).bind win) : ℝ) ≤ B) :
    (Game.succProbability ((PMF.iid p_real Q).bind win) : ℝ) ≤
      Real.exp (((α - 1) / α) * ((Q : ℝ) * ε)) * B ^ (1 - 1 / α) := by
  have h1 := succProbability_le_of_renyiDiv_queries hα hε hdiv Q win
  have hexp_nn : 0 ≤ 1 - 1 / α := by
    have hα0 : 0 < α := zero_lt_one.trans hα
    rw [sub_nonneg, div_le_one hα0]
    exact hα.le
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (NNReal.coe_nonneg _) hideal hexp_nn) (Real.exp_pos _).le)

/-- **Key recovery security from NTRU learning** ([JacksonMiller2026], Section 4.2.1, p. 22,
Eqs. (63)–(64)): for any `Q : ℕ`, `adv_kr ≤ adv_ntru ≤ (4 Q + 1)² · adv_ntru`. -/
theorem falcon_keyRecovery_le_ntru {Q : ℕ} {adv_kr adv_ntru : ℝ}
    (hntru_nn : 0 ≤ adv_ntru) (hkr : adv_kr ≤ adv_ntru) :
    adv_kr ≤ (4 * (Q : ℝ) + 1) ^ 2 * adv_ntru := by
  have h1 : (1 : ℝ) ≤ (4 * (Q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) Q]
  nlinarith

/-- **Strong unforgeability (sEUF-CMA) from EUF-CMA and R-ISIS**
([JacksonMiller2026], Section 4.2.2, pp. 22–23, Eqs. (65)–(70)):
if `adv_sEUF - adv_EUF ≤ 1 - (1 - adv_risis)^Q` with `0 ≤ adv_risis ≤ 1`, then by Bernoulli's
inequality `adv_sEUF ≤ adv_EUF + Q · adv_risis ≤ adv_EUF + (4 Q + 1)² · adv_risis`. -/
theorem falcon_sEUFCMA_le_eufcma_add_risis {Q : ℕ} {adv_sEUF adv_EUF adv_risis : ℝ}
    (hr0 : 0 ≤ adv_risis) (hr1 : adv_risis ≤ 1)
    (hdiff : adv_sEUF - adv_EUF ≤ 1 - (1 - adv_risis) ^ Q) :
    adv_sEUF ≤ adv_EUF + (Q : ℝ) * adv_risis ∧
      adv_sEUF ≤ adv_EUF + (4 * (Q : ℝ) + 1) ^ 2 * adv_risis := by
  have hbern : 1 - (Q : ℝ) * adv_risis ≤ (1 - adv_risis) ^ Q := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -adv_risis by linarith) Q
    simpa only [sub_eq_add_neg, mul_neg] using h
  have h1 : adv_sEUF ≤ adv_EUF + (Q : ℝ) * adv_risis := by linarith
  have hQ_le : (Q : ℝ) ≤ (4 * (Q : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Q]
  exact ⟨h1, by nlinarith⟩

end FalconQROMSecurity

/-! ### Section 4: Concrete Parameter Sets and NIST Security-Level Thresholds -/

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

/-- **Non-computational `λ`-threshold** ([JacksonMiller2026], Section 4.3.3, Eq. (79), p. 25):
for `λ ≥ 4 * c + 4`, `(2^c) * (2^{c+2})^2 * 2^{-λ} ≤ 2^{-c}`. -/
theorem jm26_lambda_threshold {c lam : ℕ} (hlam : 4 * c + 4 ≤ lam) :
    (2 : ℝ) ^ c * ((2 : ℝ) ^ (c + 2)) ^ 2 * (2 : ℝ) ^ (-(lam : ℤ)) ≤ (2 : ℝ) ^ (-(c : ℤ)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (2 : ℝ) ^ c * ((2 : ℝ) ^ (c + 2)) ^ 2 * (2 : ℝ) ^ (-(lam : ℤ)) =
      (2 : ℝ) ^ ((3 * c + 4 : ℤ) - (lam : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) c, ← zpow_natCast (2 : ℝ) (c + 2), ← zpow_natCast _ 2,
      ← zpow_mul, ← zpow_add₀ h2.ne', ← zpow_add₀ h2.ne']
    congr 1
    push_cast
    ring
  rw [h1]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem mul_le_zpow_two_neg {a b : ℝ} {k m c : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ (2 : ℝ) ^ k)
    (hb : b ≤ (2 : ℝ) ^ m) (hexp : k + m = -c) : a * b ≤ (2 : ℝ) ^ (-c) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  calc a * b ≤ a * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hb ha0
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right ha (zpow_nonneg h2.le _)
    _ = (2 : ℝ) ^ (-c) := by rw [← zpow_add₀ h2.ne', hexp]

/-- **Non-computational `δ`-threshold** ([JacksonMiller2026], Section 4.3.3, Eq. (80), p. 25):
for `0 ≤ δ ≤ 2^{-(5c + 10)}`, `(2^{c+2})^2 * (64 * (2^c)^2 * δ) ≤ 2^{-c}`. -/
theorem jm26_delta_threshold {c : ℕ} {δ : ℝ} (hδ : δ ≤ (2 : ℝ) ^ (-(5 * c + 10 : ℤ))) :
    ((2 : ℝ) ^ (c + 2)) ^ 2 * (64 * ((2 : ℝ) ^ c) ^ 2 * δ) ≤ (2 : ℝ) ^ (-(c : ℤ)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hcoeff : ((2 : ℝ) ^ (c + 2)) ^ 2 * (64 * ((2 : ℝ) ^ c) ^ 2) =
      (2 : ℝ) ^ (4 * c + 10 : ℤ) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℤ) by norm_num,
      ← zpow_natCast (2 : ℝ) (c + 2), ← zpow_natCast (2 : ℝ) c, ← zpow_natCast _ 2,
      ← zpow_mul, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ h2.ne', ← zpow_add₀ h2.ne']
    congr 1; push_cast; ring
  rw [show ((2 : ℝ) ^ (c + 2)) ^ 2 * (64 * ((2 : ℝ) ^ c) ^ 2 * δ) =
      (((2 : ℝ) ^ (c + 2)) ^ 2 * (64 * ((2 : ℝ) ^ c) ^ 2)) * δ by ring]
  exact mul_le_zpow_two_neg (by positivity) hcoeff.le hδ (by ring)

/-- **Exact `ε = 1/8` factor in `χ`** ([JacksonMiller2026], Eq. (81), p. 25):
`(1 + 1/8) / (1 - 1/8) = 9/7`. -/
theorem jm26_chi_epsilon_one_eighth : (1 + (1 / 8 : ℝ)) / (1 - (1 / 8 : ℝ)) = 9 / 7 := by
  norm_num

/-- **Salt-comparison denominator reduction** ([JacksonMiller2026], Eq. (82), p. 25):
for `0 ≤ χ ≤ 1/2`, `2^c * ((χ + 2^{-λ}) / (2 - 2χ)) ≤ 2^c * (χ + 2^{-λ})`. -/
theorem jm26_chi_ratio_le {c lam : ℕ} {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ_half : χ ≤ 1 / 2) :
    (2 : ℝ) ^ c * ((χ + (2 : ℝ) ^ (-(lam : ℤ))) / (2 - 2 * χ)) ≤
      (2 : ℝ) ^ c * (χ + (2 : ℝ) ^ (-(lam : ℤ))) := by
  have hden : (1 : ℝ) ≤ 2 - 2 * χ := by linarith
  have hnum : 0 ≤ χ + (2 : ℝ) ^ (-(lam : ℤ)) := add_nonneg hχ0 (zpow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_left (div_le_self hnum hden) (by positivity)

/-- **Computational NTRU / R-ISIS security threshold** (cf. [JacksonMiller2026], Section 4.3.3,
Eqs. (84)–(85), p. 26): for `1 ≤ c`, `p_GS = 1/4` (`p_GS⁻¹ = 4`), and `adv ≤ 2^{-(3c + 7)}`,
`(4 · 2^c + 1)^2 · 4 · adv ≤ 2^{-c}`.
(Note: Eq. (84) of [JacksonMiller2026] writes `2^{-c} · 2^2 / (2^{c+2} + 1)^2` instead of dividing
by `p_GS⁻¹ = 4`; the bound `2^{-(3c + 7)}` is the exact sufficient condition for `c ≥ 1`.) -/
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
  exact mul_le_zpow_two_neg (by positivity) hsq hadv (by ring)

end ConcreteParams

end Cslib.Crypto.Falcon.QROM
