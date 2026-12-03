/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial-Evaluation Information Dispersal Core

This module formalizes an algebraic polynomial-evaluation `(m, n)` information dispersal and
Lagrange erasure-recovery core over an arbitrary field `F`, reusing
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial`:

1. **Dispersion & Reconstruction (`IDAParams`, `idaShare`, `idaReconstruct`):**
   Given `n` pairwise distinct evaluation points `point : Fin n → F`, `idaShare p msg i` evaluates
   the degree-`< m` polynomial `Shamir.Polynomial.tailPolynomial m msg` at `p.point i` (one field
   element per share), and `idaReconstruct p m S shares` extracts coefficients `0, …, m - 1` of
   the Lagrange interpolant over `S`.
2. **Recovery & Linearity (`idaShare_add`, `idaShare_smul`, `idaReconstruct_idaShare_eq`):**
   `idaShare` is `F`-linear in `msg`, and any subset `S` with `m ≤ S.card` recovers `msg` exactly.
3. **Under-Threshold Equivocation (`ida_underThreshold_equivocation_last`,
   `ida_underThreshold_equivocation_const`):**
   Any subset `S` with `S.card < m` admits shares agreeing with `msg` on `S` while attaining every
   target value `v : F` at coordinate `m - 1`, and (when `p.point` avoids `0` on `S`) at coordinate
   `0`. By contrast, intermediate coordinates need not be unconstrained when evaluation points
   satisfy linear dependencies such as `α₀ + α₁ = 0`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.IDAParams`: distinct evaluation points `Fin n → F`.
* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.idaShare`: polynomial-evaluation share map.
* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.idaReconstruct`: Lagrange erasure-decoding map.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.idaShare_add`,
  `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.idaShare_smul`: `F`-linearity of `idaShare`.
* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.idaReconstruct_idaShare_eq`: exact recovery of
  `msg : Fin m → F` from any subset `S` with `m ≤ S.card`.
* `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.ida_underThreshold_equivocation_last`,
  `Cslib.Crypto.Protocols.SecretSharing.RabinIDA.ida_underThreshold_equivocation_const`:
  top-coordinate and (for nonzero points on `S`) constant-coordinate equivocation when `S.card < m`.

## Scope

* Original polynomial-evaluation information dispersal and Lagrange erasure-decoding building block
  complementing `Cslib.Code.reedSolomon` (`CslibFrontier/Foundations/Data/Code/ReedSolomon.lean`,
  which proves minimum distance and dimension for Reed–Solomon evaluation codes).
* Self-contained primitive with no downstream library consumer in this PR yet (pending an open
  tracking issue if wired into a larger secret-sharing or distributed-storage protocol).
* Secret-sharing confidentiality (`PMF` privacy across all coordinates) and computational
  short-share extensions (e.g., PRG-based Secret Sharing Made Short) are out of scope.
* No JACM 1989 primary-source locators or `CslibFrontierResults/` registrations are claimed here.

## References

* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960].
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.RabinIDA

open Cslib.Crypto.Protocols.SecretSharing
open Finset

/-- Public parameters for polynomial-evaluation information dispersal over `n` servers:
pairwise distinct evaluation points `point : Fin n → F`. -/
structure IDAParams (F : Type*) (n : ℕ) where
  /-- Distinct public evaluation point `α_i` assigned to server `i : Fin n`. -/
  point : Fin n → F
  /-- Distinct servers receive distinct evaluation points. -/
  point_injective : Function.Injective point

section IDA

variable {F : Type*} [Field F] {m n : ℕ}

/-- Polynomial-evaluation dispersion: evaluates `Shamir.Polynomial.tailPolynomial m msg`
(`∑ j : Fin m, msg j * X ^ j`) at `p.point i`. -/
@[expose] noncomputable def idaShare (p : IDAParams F n) (msg : Fin m → F) (i : Fin n) : F :=
  (Shamir.Polynomial.tailPolynomial m msg).eval (p.point i)

/-- `idaShare` is additive in the payload vector. -/
theorem idaShare_add (p : IDAParams F n) (msg₁ msg₂ : Fin m → F) (i : Fin n) :
    idaShare p (msg₁ + msg₂) i = idaShare p msg₁ i + idaShare p msg₂ i := by
  simp [idaShare, Shamir.Polynomial.tailPolynomial_add]

/-- `idaShare` commutes with scalar multiplication by `c : F`. -/
theorem idaShare_smul (p : IDAParams F n) (c : F) (msg : Fin m → F) (i : Fin n) :
    idaShare p (c • msg) i = c * idaShare p msg i := by
  simp [idaShare, Shamir.Polynomial.tailPolynomial_smul]

/-- Lagrange erasure reconstruction of `msg : Fin m → F` from shares on `S : Finset (Fin n)`:
interpolates the polynomial over `S`'s evaluation points and reads coefficients `0, …, m - 1`. -/
noncomputable def idaReconstruct (p : IDAParams F n) (m : ℕ) (S : Finset (Fin n))
    (shares : S → F) : Fin m → F :=
  open scoped Classical in
  fun j => (Lagrange.interpolate Finset.univ (fun i : S => p.point i) shares).coeff j.val

omit [Field F] in
private theorem ida_points_injOn (p : IDAParams F n) (S : Finset (Fin n)) :
    Set.InjOn (fun i : S => p.point i) (Finset.univ : Finset S) :=
  fun _ _ _ _ hab => Subtype.ext (p.point_injective hab)

/-- Exact recovery: any subset `S` of size `m ≤ S.card` recovers `msg : Fin m → F` from
`fun i : S => idaShare p msg i`. -/
theorem idaReconstruct_idaShare_eq (p : IDAParams F n) (msg : Fin m → F)
    {S : Finset (Fin n)} (hS : m ≤ S.card) :
    idaReconstruct p m S (fun i => idaShare p msg i) = msg := by
  classical
  have hdeg : (Shamir.Polynomial.tailPolynomial m msg).degree <
      (Finset.univ : Finset S).card := by
    have hlt := Shamir.Polynomial.tailPolynomial_degree_lt m msg
    have hcard : (Finset.univ : Finset S).card = S.card := Fintype.card_coe S
    rw [hcard]
    exact lt_of_lt_of_le hlt (by exact_mod_cast hS)
  have hinterp :
      Lagrange.interpolate Finset.univ (fun i : S => p.point i)
          (fun i => (Shamir.Polynomial.tailPolynomial m msg).eval (p.point i)) =
        Shamir.Polynomial.tailPolynomial m msg :=
    (Lagrange.eq_interpolate (ida_points_injOn p S) hdeg).symm
  ext j
  simp only [idaReconstruct, idaShare, hinterp, Shamir.Polynomial.tailPolynomial_coeff]

private noncomputable def coeffsOfPolyLt (f : _root_.Polynomial F) (hm : f.degree < m) :
    Fin m → F :=
  _root_.Polynomial.degreeLTEquiv F m ⟨f, (_root_.Polynomial.mem_degreeLT).mpr hm⟩

private theorem tailPolynomial_coeffsOfPolyLt (f : _root_.Polynomial F) (hm : f.degree < m) :
    Shamir.Polynomial.tailPolynomial m (coeffsOfPolyLt f hm) = f := by
  simp [coeffsOfPolyLt, Shamir.Polynomial.tailPolynomial]

/-- Top-coordinate equivocation: for any `S` with `S.card < m`, payload `msg : Fin m → F`,
and target `v : F`, there exists `msg'` matching `msg` on `S` with `msg' ⟨m - 1, _⟩ = v`. -/
theorem ida_underThreshold_equivocation_last (p : IDAParams F n)
    {S : Finset (Fin n)} (hS : S.card < m) (msg : Fin m → F) (v : F) :
    ∃ msg' : Fin m → F,
      (∀ i ∈ S, idaShare p msg' i = idaShare p msg i) ∧
        msg' ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos⟩ = v := by
  let jLast : Fin m := ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos⟩
  let z := Lagrange.nodal S p.point
  let f : _root_.Polynomial F := _root_.Polynomial.X ^ (m - 1 - S.card) * z
  have hzmonic : z.Monic := Lagrange.nodal_monic
  have hmonic : f.Monic := (_root_.Polynomial.monic_X_pow _).mul hzmonic
  have hznat : z.natDegree = S.card := by
    have hdegz : z.degree = (S.card : WithBot ℕ) := Lagrange.degree_nodal
    rw [_root_.Polynomial.degree_eq_natDegree hzmonic.ne_zero] at hdegz
    exact Nat.cast_injective hdegz
  have hnat : f.natDegree = m - 1 := by
    rw [show f = _root_.Polynomial.X ^ (m - 1 - S.card) * z from rfl,
      (_root_.Polynomial.monic_X_pow _).natDegree_mul' hzmonic.ne_zero,
      _root_.Polynomial.natDegree_X_pow, hznat]
    omega
  have hdeg : f.degree < m := by
    rw [_root_.Polynomial.degree_eq_natDegree hmonic.ne_zero, hnat]
    exact_mod_cast Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos
  let δ := coeffsOfPolyLt f hdeg
  have hδj : δ jLast = 1 := by
    have hc := Shamir.Polynomial.tailPolynomial_coeff m δ jLast
    rw [tailPolynomial_coeffsOfPolyLt] at hc
    rw [← hc]
    change f.coeff (m - 1) = 1
    rw [← hnat]
    exact hmonic.leadingCoeff
  let c : F := v - msg jLast
  refine ⟨msg + c • δ, fun i hi => ?_, ?_⟩
  · have hδi : idaShare p δ i = f.eval (p.point i) := by
      rw [idaShare, tailPolynomial_coeffsOfPolyLt]
    have hfz : f.eval (p.point i) = 0 := by
      simp only [f, _root_.Polynomial.eval_mul, z, Lagrange.eval_nodal_at_node hi, mul_zero]
    rw [idaShare_add, idaShare_smul, hδi, hfz, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change msg jLast + c * δ jLast = v
    rw [hδj, mul_one]
    simp [c]

/-- Constant-coordinate equivocation: for any `S` with `S.card < m` whose evaluation points are
all nonzero, any `msg : Fin m → F`, and any `v : F`, there exists `msg'` matching `msg` on `S`
with `msg' ⟨0, _⟩ = v`. -/
theorem ida_underThreshold_equivocation_const (p : IDAParams F n)
    {S : Finset (Fin n)} (hS : S.card < m)
    (hnz : ∀ i ∈ S, p.point i ≠ 0) (msg : Fin m → F) (v : F) :
    ∃ msg' : Fin m → F,
      (∀ i ∈ S, idaShare p msg' i = idaShare p msg i) ∧
        msg' ⟨0, Nat.zero_lt_of_lt hS⟩ = v := by
  let z := Lagrange.nodal S p.point
  have hdeg : z.degree < m :=
    (Lagrange.degree_nodal (s := S) (v := p.point)).trans_lt (by exact_mod_cast hS)
  have hz0 : z.eval 0 ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun i hi h => hnz i hi h.symm
  let δ := coeffsOfPolyLt z hdeg
  have hδ0 : δ ⟨0, Nat.zero_lt_of_lt hS⟩ = z.eval 0 := by
    have hc := Shamir.Polynomial.tailPolynomial_coeff m δ ⟨0, Nat.zero_lt_of_lt hS⟩
    rw [tailPolynomial_coeffsOfPolyLt, _root_.Polynomial.coeff_zero_eq_eval_zero] at hc
    exact hc.symm
  let c : F := (v - msg ⟨0, Nat.zero_lt_of_lt hS⟩) * (z.eval 0)⁻¹
  refine ⟨msg + c • δ, fun i hi => ?_, ?_⟩
  · have hδi : idaShare p δ i = z.eval (p.point i) := by
      rw [idaShare, tailPolynomial_coeffsOfPolyLt]
    rw [idaShare_add, idaShare_smul, hδi, Lagrange.eval_nodal_at_node hi, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδ0, c]
    rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one, add_sub_cancel]

end IDA

end Cslib.Crypto.Protocols.SecretSharing.RabinIDA
