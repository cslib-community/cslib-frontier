/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Rabin Information Dispersal (IDA) and Krawczyk Secret Sharing Made Short (SSMS)

This module formalizes Rabin's `(m, n)` Information Dispersal Algorithm (Rabin, JACM 1989) and
Krawczyk's information-theoretic Secret Sharing Made Short construction (Krawczyk, CRYPTO 1994) over
a field `F` (`#5684`), directly reusing `Cslib.Crypto.Protocols.SecretSharing.Shamir`:

1. **Rabin `(m, n)` Information Dispersal (`IDAParams`, `idaShare`, `idaReconstruct`):**
   Given `n` pairwise distinct evaluation points `point : Fin n → F` and threshold `m ≤ n`,
   `idaShare p msg i` encodes `msg : Fin m → F` via `Shamir.Polynomial.tailPolynomial m msg`
   evaluated at `p.point i` (one field element per share, giving storage expansion `n / m`), and
   `idaReconstruct p S shares` reads the coefficients `0, …, m - 1` of the Lagrange interpolant
   over `S`.
   - **Exact unique recovery & quorum uniqueness (`idaReconstruct_idaShare_eq`,
     `idaShare_eqOn_iff`):** any coalition `S` with `m ≤ S.card` uniquely determines and recovers
     `msg`.
   - **Linearity (`idaShare_add`, `idaShare_smul`):** encoding is `F`-linear in `msg`.
   - **Optimal dispersion under `< m` shares (`ida_underThreshold_nontrivial_kernel`,
     `ida_underThreshold_equivocation_last`, `ida_underThreshold_equivocation_const`):** any
     `S` with `S.card < m` admits a nonzero kernel perturbation `δ ≠ 0` vanishing on `S`, every
     value in `F` for coordinate `m - 1`, and (when `p.point` avoids `0` on `S`) every value in
     `F` for coordinate `0`. (Arbitrary intermediate coordinates `msg j` need not be hidden when
     evaluation points have algebraic dependencies such as `α₀ + α₁ = 0`.)
2. **Krawczyk Secret Sharing Made Short (`SSMSShare`, `ssmsShare`, `ssmsReconstruct`,
   `ssmsScheme`):**
   Combines `(m, n)` Rabin IDA of the one-time-pad-masked payload `msg + pad` (`1` field element
   per share) with `(m, n)` Shamir sharing (`shamirP.threshold + 1 = m`) of each pad coordinate
   `pad : Fin m → F`:
   - **Exact threshold reconstruction (`ssmsReconstruct_ssmsShare_eq`):** any `S` with `m ≤ S.card`
     recovers both `msg + pad` and `pad` and outputs `msg`.
   - **Exact `PMF` privacy (`ssms_viewDist_eq`, `ssms_privacy`):** any `< m` shares are jointly
     distributed identically across all payload vectors `msg₁, msg₂ : Fin m → F` (even on all
     coordinates simultaneously).
   - **`SecretSharing.Scheme` integration (`ssmsScheme`):** packages the construction into the
     standard `Cslib.Crypto.Protocols.SecretSharing.Scheme` interface.

## Scope

This module formalizes information-theoretic OTP-keyed Krawczyk SSMS (`#5684`): masking
`msg : Fin m → F` with a full uniform pad `pad : Fin m → F` (`keyShares : Fin m → F`) yields
exact `PMF` security without computational assumptions, unlike computational PRG-expanded SSMS
(Krawczyk, CRYPTO 1994), where `pad` is stretched from a single short seed `k : F` so total share
size shrinks to `1 + 1` field elements for an `m`-element secret.

## References

* M. O. Rabin, *Efficient Dispersal of Information for Security, Load Balancing, and Fault
  Tolerance*, JACM 1989.
* H. Krawczyk, *Secret Sharing Made Short*, CRYPTO 1994.
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.RabinIDA

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open Finset

/-! ### 1. Rabin `(m, n)` Information Dispersal Algorithm -/

/-- Public parameters for Rabin `(m, n)` Information Dispersal: `n` pairwise distinct evaluation
points `point : Fin n → F` with quorum size `m ≤ n`. -/
structure IDAParams (F : Type*) (m n : ℕ) where
  /-- Threshold / payload block length `m ≤ n`. -/
  le_n : m ≤ n
  /-- Distinct public evaluation point `α_i` assigned to server `i : Fin n`. -/
  point : Fin n → F
  /-- Distinct servers receive distinct evaluation points. -/
  point_injective : Function.Injective point

section IDA

variable {F : Type*} [Field F] {m n : ℕ}

/-- Rabin `(m, n)` IDA dispersion: evaluates the degree-`< m` polynomial
`∑ j : Fin m, msg j * X ^ j` (`Shamir.Polynomial.tailPolynomial m msg`) at `p.point i`. -/
noncomputable def idaShare (p : IDAParams F m n) (msg : Fin m → F) (i : Fin n) : F :=
  (Shamir.Polynomial.tailPolynomial m msg).eval (p.point i)

/-- `idaShare` is additive in the payload vector. -/
theorem idaShare_add (p : IDAParams F m n) (msg₁ msg₂ : Fin m → F) (i : Fin n) :
    idaShare p (msg₁ + msg₂) i = idaShare p msg₁ i + idaShare p msg₂ i := by
  simp [idaShare, Shamir.Polynomial.tailPolynomial_add]

/-- `idaShare` commutes with scalar multiplication by `c : F`. -/
theorem idaShare_smul (p : IDAParams F m n) (c : F) (msg : Fin m → F) (i : Fin n) :
    idaShare p (c • msg) i = c * idaShare p msg i := by
  simp [idaShare, Shamir.Polynomial.tailPolynomial_smul]

/-- Rabin `(m, n)` IDA reconstruction from a subset `S : Finset (Fin n)` of shares: interpolates
the unique polynomial over `S`'s nodes and extracts its lowest `m` coefficients. -/
noncomputable def idaReconstruct (p : IDAParams F m n) (S : Finset (Fin n))
    (shares : S → F) : Fin m → F :=
  open scoped Classical in
  fun j => (Lagrange.interpolate Finset.univ (fun i : S => p.point i) shares).coeff j.val

omit [Field F] in
private theorem ida_points_injOn (p : IDAParams F m n) (S : Finset (Fin n)) :
    Set.InjOn (fun i : S => p.point i) (Finset.univ : Finset S) := by
  intro a _ b _ hab
  exact Subtype.ext (p.point_injective hab)

/-- **Exact Rabin IDA recovery**: any coalition `S` of size `m ≤ S.card` recovers `msg` exactly
from `fun i : S => idaShare p msg i`. -/
theorem idaReconstruct_idaShare_eq (p : IDAParams F m n) (msg : Fin m → F)
    {S : Finset (Fin n)} (hS : m ≤ S.card) :
    idaReconstruct p S (fun i => idaShare p msg i) = msg := by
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

/-- **Quorum uniqueness**: for any `S` with `m ≤ S.card`, two payload vectors agree on all shares
in `S` if and only if they are equal. -/
theorem idaShare_eqOn_iff (p : IDAParams F m n) {S : Finset (Fin n)} (hS : m ≤ S.card)
    (msg₁ msg₂ : Fin m → F) :
    (∀ i ∈ S, idaShare p msg₁ i = idaShare p msg₂ i) ↔ msg₁ = msg₂ := by
  constructor
  · intro h
    have heq : (fun i : S => idaShare p msg₁ i) = fun i : S => idaShare p msg₂ i := by
      ext i
      exact h i.val i.property
    rw [← idaReconstruct_idaShare_eq p msg₁ hS, ← idaReconstruct_idaShare_eq p msg₂ hS, heq]
  · rintro rfl _ _
    rfl

private noncomputable def vanishingPoly (p : IDAParams F m n) (S : Finset (Fin n)) :
    _root_.Polynomial F :=
  ∏ i ∈ S, (_root_.Polynomial.X - _root_.Polynomial.C (p.point i))

private theorem vanishingPoly_eval_zero (p : IDAParams F m n) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    (vanishingPoly p S).eval (p.point i) = 0 := by
  classical
  simp [vanishingPoly, _root_.Polynomial.eval_prod, Finset.prod_eq_zero hi]

private theorem vanishingPoly_monic (p : IDAParams F m n) (S : Finset (Fin n)) :
    (vanishingPoly p S).Monic :=
  _root_.Polynomial.monic_prod_of_monic _ _ fun _ _ => _root_.Polynomial.monic_X_sub_C _

private theorem vanishingPoly_natDegree (p : IDAParams F m n) (S : Finset (Fin n)) :
    (vanishingPoly p S).natDegree = S.card := by
  classical
  rw [vanishingPoly, _root_.Polynomial.natDegree_prod_of_monic _ _
    fun _ _ => _root_.Polynomial.monic_X_sub_C _]
  simp

private noncomputable def coeffsOfPolyLt (f : _root_.Polynomial F) (hm : f.degree < m) :
    Fin m → F :=
  _root_.Polynomial.degreeLTEquiv F m ⟨f, (_root_.Polynomial.mem_degreeLT).mpr hm⟩

private theorem tailPolynomial_coeffsOfPolyLt (f : _root_.Polynomial F) (hm : f.degree < m) :
    Shamir.Polynomial.tailPolynomial m (coeffsOfPolyLt f hm) = f := by
  simp [coeffsOfPolyLt, Shamir.Polynomial.tailPolynomial]

/-- **Under-threshold non-uniqueness**: for any `S` with `S.card < m`, there exists a nonzero
payload perturbation `δ ≠ 0` whose shares vanish on all `i ∈ S`. -/
theorem ida_underThreshold_nontrivial_kernel (p : IDAParams F m n)
    {S : Finset (Fin n)} (hS : S.card < m) :
    ∃ δ : Fin m → F, δ ≠ 0 ∧ ∀ i ∈ S, idaShare p δ i = 0 := by
  let z := vanishingPoly p S
  have hne : z ≠ 0 := (vanishingPoly_monic p S).ne_zero
  have hdeg : z.degree < m := by
    rw [_root_.Polynomial.degree_eq_natDegree hne, vanishingPoly_natDegree]
    exact_mod_cast hS
  let δ := coeffsOfPolyLt z hdeg
  refine ⟨δ, ?_, fun i hi => ?_⟩
  · intro h0
    have hz0 : z = 0 := by
      rw [← tailPolynomial_coeffsOfPolyLt z hdeg, show coeffsOfPolyLt z hdeg = 0 from h0,
        Shamir.Polynomial.tailPolynomial_zero]
    exact hne hz0
  · rw [idaShare, tailPolynomial_coeffsOfPolyLt]
    exact vanishingPoly_eval_zero p S hi

/-- **Optimal dispersion (top coordinate)**: for any `S` with `S.card < m`, any existing payload
`msg`, and any target value `v : F`, there exists a payload `msg'` agreeing with `msg` on all
shares in `S` whose `(m - 1)`-th coordinate equals `v`. -/
theorem ida_underThreshold_equivocation_last (p : IDAParams F m n)
    {S : Finset (Fin n)} (hS : S.card < m) (msg : Fin m → F) (v : F) :
    ∃ msg' : Fin m → F,
      (∀ i ∈ S, idaShare p msg' i = idaShare p msg i) ∧
        msg' ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos⟩ = v := by
  let jLast : Fin m := ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hS) one_pos⟩
  let z := vanishingPoly p S
  let f : _root_.Polynomial F := _root_.Polynomial.X ^ (m - 1 - S.card) * z
  have hmonic : f.Monic := (_root_.Polynomial.monic_X_pow _).mul (vanishingPoly_monic p S)
  have hnat : f.natDegree = m - 1 := by
    rw [show f = _root_.Polynomial.X ^ (m - 1 - S.card) * z from rfl,
      (_root_.Polynomial.monic_X_pow _).natDegree_mul' (vanishingPoly_monic p S).ne_zero,
      _root_.Polynomial.natDegree_X_pow, vanishingPoly_natDegree]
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
      simp only [f, _root_.Polynomial.eval_mul, z, vanishingPoly_eval_zero p S hi, mul_zero]
    rw [idaShare_add, idaShare_smul, hδi, hfz, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change msg jLast + c * δ jLast = v
    rw [hδj, mul_one]
    simp [c]

/-- **Optimal dispersion (constant coordinate)**: for `0 < m`, any `S` with `S.card < m` whose
evaluation points are all nonzero, any payload `msg`, and any target value `v : F`, there exists
`msg'` matching `msg` on all shares in `S` with `msg' ⟨0, hm⟩ = v`. -/
theorem ida_underThreshold_equivocation_const (p : IDAParams F m n)
    {S : Finset (Fin n)} (hS : S.card < m) (hm : 0 < m)
    (hnz : ∀ i ∈ S, p.point i ≠ 0) (msg : Fin m → F) (v : F) :
    ∃ msg' : Fin m → F,
      (∀ i ∈ S, idaShare p msg' i = idaShare p msg i) ∧
        msg' ⟨0, hm⟩ = v := by
  let z := vanishingPoly p S
  have hne : z ≠ 0 := (vanishingPoly_monic p S).ne_zero
  have hdeg : z.degree < m := by
    rw [_root_.Polynomial.degree_eq_natDegree hne, vanishingPoly_natDegree]
    exact_mod_cast hS
  have hz0 : z.eval 0 ≠ 0 := by
    simp only [z, vanishingPoly, _root_.Polynomial.eval_prod, _root_.Polynomial.eval_sub,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, zero_sub]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (hnz i hi)
  let δ := coeffsOfPolyLt z hdeg
  have hδ0 : δ ⟨0, hm⟩ = z.eval 0 := by
    have hc := Shamir.Polynomial.tailPolynomial_coeff m δ ⟨0, hm⟩
    rw [tailPolynomial_coeffsOfPolyLt, _root_.Polynomial.coeff_zero_eq_eval_zero] at hc
    exact hc.symm
  let c : F := (v - msg ⟨0, hm⟩) * (z.eval 0)⁻¹
  refine ⟨msg + c • δ, fun i hi => ?_, ?_⟩
  · have hδi : idaShare p δ i = z.eval (p.point i) := by
      rw [idaShare, tailPolynomial_coeffsOfPolyLt]
    rw [idaShare_add, idaShare_smul, hδi, vanishingPoly_eval_zero p S hi, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδ0, c]
    rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one, add_sub_cancel]

end IDA

/-! ### 2. Krawczyk (1994) information-theoretic Secret Sharing Made Short (SSMS) -/

/-- A party's share in Krawczyk's OTP-keyed Secret Sharing Made Short (SSMS): one Rabin IDA
evaluation `idaVal` of the masked message `msg + pad`, paired with `(m, n)` Shamir shares
`keyShares` of each coordinate of `pad : Fin m → F`. -/
@[ext] structure SSMSShare (F : Type*) (m : ℕ) where
  /-- Rabin IDA evaluation of the masked payload `msg + pad`. -/
  idaVal : F
  /-- `(m, n)` Shamir shares of the one-time-pad vector `pad`. -/
  keyShares : Fin m → F
  deriving DecidableEq, Inhabited

section SSMS

variable {F : Type*} [Field F] {m n : ℕ}

/-- Share distribution of Krawczyk OTP-keyed SSMS for randomness `rand = (pad, coeffs)` and
payload `msg : Fin m → F`. -/
noncomputable def ssmsShare (idaP : IDAParams F m n) (shamirP : Shamir.Params F (Fin n))
    (rand : (Fin m → F) × (Fin m → Shamir.Randomness shamirP))
    (msg : Fin m → F) (i : Fin n) : SSMSShare F m :=
  let (pad, coeffs) := rand
  { idaVal := idaShare idaP (msg + pad) i
    keyShares := fun j => Shamir.share shamirP (coeffs j) (pad j) i }

/-- Reconstruction of Krawczyk OTP-keyed SSMS from a subset `S` of shares: recovers the masked
payload via `idaReconstruct`, recovers each pad coordinate via `Shamir.reconstruct`, and subtracts
the pad. -/
noncomputable def ssmsReconstruct (idaP : IDAParams F m n) (shamirP : Shamir.Params F (Fin n))
    (S : Finset (Fin n)) (shares : S → SSMSShare F m) : Fin m → F :=
  idaReconstruct idaP S (fun i => (shares i).idaVal) -
    fun j => Shamir.reconstruct shamirP S (fun i => (shares i).keyShares j)

/-- **Exact SSMS reconstruction**: when `shamirP.threshold + 1 = m`, any coalition `S` with
`m ≤ S.card` recovers `msg` exactly. -/
theorem ssmsReconstruct_ssmsShare_eq (idaP : IDAParams F m n)
    (shamirP : Shamir.Params F (Fin n)) (ht : shamirP.threshold + 1 = m)
    (rand : (Fin m → F) × (Fin m → Shamir.Randomness shamirP))
    (msg : Fin m → F) {S : Finset (Fin n)} (hS : m ≤ S.card) :
    ssmsReconstruct idaP shamirP S (fun i => ssmsShare idaP shamirP rand msg i) = msg := by
  let (pad, coeffs) := rand
  have hauth : ∀ j : Fin m,
      Shamir.reconstruct shamirP S (fun i : S => Shamir.share shamirP (coeffs j) (pad j) i) =
        pad j := by
    intro j
    classical
    have hdeg : (Shamir.Polynomial.sharingPolynomial (pad j)
        (Shamir.Polynomial.tailPolynomial shamirP.threshold (coeffs j))).degree <
        (Finset.univ : Finset S).card := by
      have hlt := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ
        (pad j) shamirP.threshold (coeffs j)
      have hcard : (Finset.univ : Finset S).card = S.card := Fintype.card_coe S
      rw [hcard]
      exact lt_of_lt_of_le hlt (by exact_mod_cast (ht ▸ hS))
    have hx : Function.Injective (fun i : S => shamirP.point i) := fun a b hab =>
      Subtype.ext (shamirP.point_injective hab)
    simpa only [Shamir.reconstruct, Shamir.share] using
      Shamir.Polynomial.reconstruct_sharingPolynomial_eq_secret
        (x := fun i : S => shamirP.point i) (secretValue := pad j)
        (tail := Shamir.Polynomial.tailPolynomial shamirP.threshold (coeffs j)) hx hdeg
  rw [ssmsReconstruct]
  have hida : idaReconstruct idaP S (fun i => (ssmsShare idaP shamirP (pad, coeffs) msg i).idaVal) =
      msg + pad := by
    simpa only [ssmsShare] using idaReconstruct_idaShare_eq idaP (msg + pad) hS
  have hpad : (fun j => Shamir.reconstruct shamirP S
      (fun i => (ssmsShare idaP shamirP (pad, coeffs) msg i).keyShares j)) = pad := by
    ext j
    exact hauth j
  change idaReconstruct idaP S (fun i => (ssmsShare idaP shamirP (pad, coeffs) msg i).idaVal) -
      (fun j => Shamir.reconstruct shamirP S
        (fun i => (ssmsShare idaP shamirP (pad, coeffs) msg i).keyShares j)) = msg
  rw [hida, hpad, add_sub_cancel_right]

/-- Joint zero-secret Shamir restriction homomorphism across `m` independent pad coordinates. -/
private noncomputable def ssmsKeyZeroRestrictHom (shamirP : Shamir.Params F (Fin n))
    (m : ℕ) (U : Finset (Fin n)) :
    (Fin m → Shamir.Randomness shamirP) →+ (Fin m → U → F) where
  toFun coeffs j i := Shamir.share shamirP (coeffs j) 0 i.val
  map_zero' := by
    ext j i
    exact Shamir.share_zero shamirP i.val
  map_add' c₁ c₂ := by
    ext j i
    have h := Shamir.share_add shamirP (c₁ j) (c₂ j) 0 0 i.val
    rw [add_zero] at h
    exact h

private theorem ssmsKeyZeroRestrictHom_surjective (shamirP : Shamir.Params F (Fin n))
    (m : ℕ) (U : Finset (Fin n)) (hU : U.card ≤ shamirP.threshold) :
    Function.Surjective (ssmsKeyZeroRestrictHom shamirP m U) := by
  intro target
  refine ⟨fun j => Shamir.interpCoeffs shamirP U hU 0 (target j), ?_⟩
  ext j i
  exact Shamir.share_interpCoeffs shamirP U hU 0 (target j) i

section Privacy

variable [Fintype F] [Nonempty F]

/-- Exact characterization of any under-threshold coalition `U`'s (`U.card ≤ shamirP.threshold`)
joint `SSMSShare` view under uniform randomness `(pad, coeffs)`: independent of `msg`, `U` sees
`idaShare idaP masked` for uniform `masked` together with an independent uniform vector
`ksh : Fin m → U → F`. -/
theorem ssms_viewDist_eq (idaP : IDAParams F m n) (shamirP : Shamir.Params F (Fin n))
    (U : Finset (Fin n)) (hU : U.card ≤ shamirP.threshold) (msg : Fin m → F) :
    (PMF.uniformOfFintype ((Fin m → F) × (Fin m → Shamir.Randomness shamirP))).map
        (fun rand (i : U) => ssmsShare idaP shamirP rand msg i) =
      (PMF.uniformOfFintype (Fin m → F)).bind fun masked =>
        (PMF.uniformOfFintype (Fin m → U → F)).map fun ksh (i : U) =>
          ({ idaVal := idaShare idaP masked i
             keyShares := fun j => ksh j i } : SSMSShare F m) := by
  have hprod :
      PMF.uniformOfFintype ((Fin m → F) × (Fin m → Shamir.Randomness shamirP)) =
        (PMF.uniformOfFintype (Fin m → F)).bind fun pad =>
          (PMF.uniformOfFintype (Fin m → Shamir.Randomness shamirP)).map fun coeffs =>
            (pad, coeffs) :=
    (Cslib.Probability.PMF.uniformOfFintype_prod (α := Fin m → F)
      (β := Fin m → Shamir.Randomness shamirP)).symm
  rw [hprod, PMF.map_bind]
  have hinner (pad : Fin m → F) :
      ((PMF.uniformOfFintype (Fin m → Shamir.Randomness shamirP)).map
          (fun coeffs => (pad, coeffs))).map
          (fun rand (i : U) => ssmsShare idaP shamirP rand msg i) =
        (PMF.uniformOfFintype (Fin m → U → F)).map fun ksh (i : U) =>
          ({ idaVal := idaShare idaP (msg + pad) i
             keyShares := fun j => ksh j i } : SSMSShare F m) := by
    rw [PMF.map_comp]
    change (PMF.uniformOfFintype (Fin m → Shamir.Randomness shamirP)).map
        (fun coeffs (i : U) => ssmsShare idaP shamirP (pad, coeffs) msg i) = _
    let render : (Fin m → U → F) → (U → SSMSShare F m) := fun ksh i =>
      { idaVal := idaShare idaP (msg + pad) i
        keyShares := fun j => ksh j i }
    have hsplit :
        (fun coeffs (i : U) => ssmsShare idaP shamirP (pad, coeffs) msg i) =
          render ∘ ((Equiv.addLeft (fun j (_ : U) => pad j)) ∘
              ssmsKeyZeroRestrictHom shamirP m U) := by
      ext coeffs i j
      · simp [render, ssmsShare]
      · simp only [Function.comp_apply, Equiv.coe_addLeft, render, ssmsShare,
          ssmsKeyZeroRestrictHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
        have hadd := Shamir.share_add shamirP 0 (coeffs j) (pad j) 0 i.val
        rw [zero_add, add_zero, Shamir.share_zero_randomness] at hadd
        exact hadd
    rw [hsplit, ← PMF.map_comp (g := render),
      ← PMF.map_comp (f := ssmsKeyZeroRestrictHom shamirP m U),
      Cslib.Probability.PMF.uniformOfFintype_map_addHom (ssmsKeyZeroRestrictHom shamirP m U)
        (ssmsKeyZeroRestrictHom_surjective shamirP m U hU),
      Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  have hbind :
      (PMF.uniformOfFintype (Fin m → F)).bind (fun pad =>
          ((PMF.uniformOfFintype (Fin m → Shamir.Randomness shamirP)).map
              (fun coeffs => (pad, coeffs))).map
            (fun rand (i : U) => ssmsShare idaP shamirP rand msg i)) =
        (PMF.uniformOfFintype (Fin m → F)).bind (fun pad =>
          (PMF.uniformOfFintype (Fin m → U → F)).map fun ksh (i : U) =>
            ({ idaVal := idaShare idaP (msg + pad) i
               keyShares := fun j => ksh j i } : SSMSShare F m)) :=
    congrArg (PMF.uniformOfFintype (Fin m → F)).bind (funext hinner)
  rw [hbind]
  simpa only [Equiv.coe_addLeft] using
    Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft msg)
      (fun masked => (PMF.uniformOfFintype (Fin m → U → F)).map fun ksh (i : U) =>
        ({ idaVal := idaShare idaP masked i
           keyShares := fun j => ksh j i } : SSMSShare F m))

/-- **Exact information-theoretic privacy of Krawczyk OTP-keyed SSMS**: any coalition `U` with
`U.card < m` learns zero information about the payload `msg : Fin m → F`. -/
theorem ssms_privacy (idaP : IDAParams F m n) (shamirP : Shamir.Params F (Fin n))
    (ht : shamirP.threshold + 1 = m) {U : Finset (Fin n)} (hU : U.card < m)
    (msg₁ msg₂ : Fin m → F) :
    (PMF.uniformOfFintype ((Fin m → F) × (Fin m → Shamir.Randomness shamirP))).map
        (fun rand (i : U) => ssmsShare idaP shamirP rand msg₁ i) =
      (PMF.uniformOfFintype ((Fin m → F) × (Fin m → Shamir.Randomness shamirP))).map
        (fun rand (i : U) => ssmsShare idaP shamirP rand msg₂ i) := by
  have hU' : U.card ≤ shamirP.threshold := by omega
  rw [ssms_viewDist_eq idaP shamirP U hU' msg₁, ssms_viewDist_eq idaP shamirP U hU' msg₂]

/-- Krawczyk OTP-keyed Secret Sharing Made Short packaged as a `SecretSharing.Scheme`. -/
noncomputable def ssmsScheme (idaP : IDAParams F m n) (shamirP : Shamir.Params F (Fin n))
    (ht : shamirP.threshold + 1 = m) :
    SecretSharing.Scheme (Fin m → F) ((Fin m → F) × (Fin m → Shamir.Randomness shamirP))
      (Fin n) (SSMSShare F m) where
  gen := PMF.uniformOfFintype _
  share := ssmsShare idaP shamirP
  reconstruct := ssmsReconstruct idaP shamirP
  authorized s := m ≤ s.card
  authorized_mono _ _ hsu hs := le_trans hs (Finset.card_le_card hsu)
  correct rand msg _ hs := ssmsReconstruct_ssmsShare_eq idaP shamirP ht rand msg hs
  view_indist U hU msg₁ msg₂ := by
    have hlt : U.card < m := Nat.lt_of_not_le hU
    exact ssms_privacy idaP shamirP ht hlt msg₁ msg₂

end Privacy

end SSMS

end Cslib.Crypto.Protocols.SecretSharing.RabinIDA
