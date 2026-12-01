/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.Finset.Pi

/-!
# Tompa–Woll Cheating Attack and Cheating-Detectable Shamir Secret Sharing

This module formalizes two classical results around cheating in Shamir secret sharing over a field
`F` ([Shamir1979]):

1. **The Tompa–Woll (1988) attack on plain Shamir secret sharing:** in standard `(t, n)` Shamir
   sharing with public evaluation points `params.point`, any single corrupt participant `c ∈ S` in
   an authorized reconstruction coalition `S` can shift its share by `delta * λ_{S, c}⁻¹` (using
   only `c`'s nonzero Lagrange weight `shamirLagrangeWeight params S c` and the desired offset
   `delta`, without knowing the secret or any other share) to force `Shamir.reconstruct` to output
   `s + delta`.
2. **Algebraic cheating-detectable Shamir (`AuthShamir`, Rabin–Ben-Or / Carpentieri–De Santis–
   Vaccaro style MAC-authenticated sharing):** alongside the secret polynomial `f` (`f(0) = s`),
   the dealer samples `m` independent uniform MAC keys `k : Fin m → F` and independently Shamir-
   shares each key `k j` and product tag `k j * s` with degree-`≤ t` polynomials. Reconstruction
   verifies `h' j = k' j * s'` for every `j : Fin m`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.shamirLagrangeWeight`,
  `Cslib.Crypto.Protocols.SecretSharing.tompaWollForge`: Lagrange cheating weight and deterministic
  single-cheater share forgery for standard Shamir sharing.
* `Cslib.Crypto.Protocols.SecretSharing.AuthShare`,
  `Cslib.Crypto.Protocols.SecretSharing.AuthRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.authGen`,
  `Cslib.Crypto.Protocols.SecretSharing.authShare`,
  `Cslib.Crypto.Protocols.SecretSharing.authReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.authScheme`: MAC-authenticated `(t, n)` Shamir scheme with
  `m` independent MAC keys.
* `Cslib.Crypto.Protocols.SecretSharing.submitForgedShares`: submission vector replacing an
  unauthorized coalition `T`'s shares inside `S` with forged shares while leaving `S \ T` honest.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.reconstruct_tompaWollForge_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.reconstruct_tompaWollForge_share`: exact deterministic
  secret shifting via `tompaWollForge`.
* `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_share_eq`: completeness of `AuthShamir` on
  every authorized coalition.
* `Cslib.Crypto.Protocols.SecretSharing.auth_viewDist_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.auth_viewDist_eq`: exact `t`-threshold marginal uniformity
  and information-theoretic privacy of `AuthShamir`.
* `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_forge_le`,
  `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_forge_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.authReconstruct_tompaWollForge_prob_eq`: unconditional
  `(Fintype.card F ^ m)⁻¹` upper bound (and exact equality for nonzero secret shifts) against any
  adaptive coalition forgery `forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)` with
  `T.card ≤ params.threshold`.

## Scope

* Cheating detection is proved in the passive-dealer / honest-remainder model: an adaptive
  adversary sees the coalition `T`'s complete share vector (and may even choose its tampering
  knowing `s`) and replaces shares in `T`, while parties in `S \ T` submit honest shares.
* All probability statements assume a finite field `[Fintype F]`; `tompaWollForge` and
  completeness hold over any `[Field F]`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
* M. Tompa and H. Woll, *How to share a secret with cheaters*, Journal of Cryptology, 1988.
* M. Carpentieri, A. De Santis, and U. Vaccaro, *Size of shares and probability of cheating in
  threshold schemes*, EUROCRYPT 1993.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability
open Cslib.Probability.PMF
open scoped ENNReal

section TompaWollAttack

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Lagrange interpolation weight at `0` for party `c ∈ S` relative to coalition `S` in standard
Shamir secret sharing. -/
noncomputable def shamirLagrangeWeight (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) : F :=
  Shamir.Polynomial.lagrangeWeightAtZero (fun i : ↥S => params.point i.val) c

/-- Every party `c ∈ S` has a nonzero Lagrange interpolation weight at `0` because
`params.point` is injective and nonzero. -/
theorem shamirLagrangeWeight_ne_zero (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) :
    shamirLagrangeWeight params S c ≠ 0 := by
  refine Shamir.Polynomial.lagrangeWeightAtZero_ne_zero ?_ ?_ c
  · intro a b hab
    exact Subtype.ext (params.point_injective hab)
  · intro a
    exact params.point_nonzero a.val

private theorem shamirLagrangeWeight_inv_mul (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) :
    (shamirLagrangeWeight params S c)⁻¹ *
      Shamir.Polynomial.lagrangeWeightAtZero (fun i : ↥S => params.point i.val) c = 1 :=
  inv_mul_cancel₀ (shamirLagrangeWeight_ne_zero params S c)

/-- Tompa–Woll (1988) single-cheater share forgery: knowing only `delta`, party `c ∈ S` adds
`delta * (shamirLagrangeWeight params S c)⁻¹` to its Shamir share `y`. -/
@[expose] noncomputable def tompaWollForge (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) (delta y : F) : F :=
  y + delta * (shamirLagrangeWeight params S c)⁻¹

/-- Replacing `c`'s share in any share vector `σ : ↥S → F` with `tompaWollForge` shifts
`Shamir.reconstruct params S σ` by exactly `delta`. -/
theorem reconstruct_tompaWollForge_eq [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (c : ↥S) (delta : F) (σ : ↥S → F) :
    Shamir.reconstruct params S
        (Function.update σ c (tompaWollForge params S c delta (σ c))) =
      Shamir.reconstruct params S σ + delta := by
  have hupdate :
      Function.update σ c (tompaWollForge params S c delta (σ c)) =
        σ + Pi.single c (delta * (shamirLagrangeWeight params S c)⁻¹) := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp [Function.update_self, tompaWollForge]
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  rw [hupdate, Shamir.reconstruct_add]
  change Shamir.reconstruct params S σ +
      Shamir.Polynomial.reconstruct (fun i : ↥S => params.point i.val)
        (Pi.single c (delta * (shamirLagrangeWeight params S c)⁻¹)) =
    Shamir.reconstruct params S σ + delta
  rw [Shamir.Polynomial.reconstruct_single, mul_assoc, shamirLagrangeWeight_inv_mul, mul_one]

/-- Applying `tompaWollForge` to an honest `(t, n)` Shamir sharing over an authorized coalition `S`
forces `Shamir.reconstruct` to output `secret + delta`. -/
theorem reconstruct_tompaWollForge_share [DecidableEq Party] (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (secret delta : F) {S : Finset Party}
    (hs : Shamir.authorized params S) (c : ↥S) :
    Shamir.reconstruct params S
        (Function.update (fun i : ↥S => Shamir.share params r secret i.val) c
          (tompaWollForge params S c delta (Shamir.share params r secret c.val))) =
      secret + delta := by
  rw [reconstruct_tompaWollForge_eq, Shamir.reconstruct_share_eq_secret params r secret hs]

end TompaWollAttack

section AuthShamir

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Authenticated Shamir share with `m` MAC keys: the secret share together with `m` key shares
and `m` product-tag shares. -/
@[ext]
structure AuthShare (F : Type*) (m : ℕ) where
  /-- Share of the secret `s`. -/
  secretShare : F
  /-- Shares of the `m` independent MAC keys `k j`. -/
  keyShare : Fin m → F
  /-- Shares of the `m` MAC tags `k j * s`. -/
  tagShare : Fin m → F
  deriving DecidableEq

/-- Componentwise subtraction on `AuthShare F m` (representing share tampering offsets). -/
instance (m : ℕ) : Sub (AuthShare F m) where
  sub a b := ⟨a.secretShare - b.secretShare, a.keyShare - b.keyShare, a.tagShare - b.tagShare⟩

@[simp]
theorem authShare_sub_secretShare {m : ℕ} (a b : AuthShare F m) :
    (a - b).secretShare = a.secretShare - b.secretShare := rfl

@[simp]
theorem authShare_sub_keyShare {m : ℕ} (a b : AuthShare F m) (j : Fin m) :
    (a - b).keyShare j = a.keyShare j - b.keyShare j := rfl

@[simp]
theorem authShare_sub_tagShare {m : ℕ} (a b : AuthShare F m) (j : Fin m) :
    (a - b).tagShare j = a.tagShare j - b.tagShare j := rfl

/-- Dealer randomness for `m`-key cheating-detectable Shamir secret sharing. -/
@[ext]
structure AuthRandomness (params : Shamir.Params F Party) (m : ℕ) where
  /-- Shamir tail coefficients for the secret `s`. -/
  secretCoeffs : Shamir.Randomness params
  /-- `m` independent MAC keys `k_0, …, k_{m-1}`. -/
  macKeys : Fin m → F
  /-- Shamir tail coefficients for each key `k j`. -/
  keyCoeffs : Fin m → Shamir.Randomness params
  /-- Shamir tail coefficients for each tag `k j * s`. -/
  tagCoeffs : Fin m → Shamir.Randomness params

/-- Uniform sampling of `AuthRandomness params m`. -/
noncomputable def authGen (params : Shamir.Params F Party) (m : ℕ) [Fintype F] :
    PMF (AuthRandomness params m) :=
  (PMF.uniformOfFintype (Fin m → F)).bind fun keys =>
    (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun sCoeffs =>
      (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).bind fun kCoeffs =>
        (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map fun tCoeffs =>
          ⟨sCoeffs, keys, kCoeffs, tCoeffs⟩

/-- Authenticated Shamir sharing of `secret` under randomness `r`. -/
@[expose] noncomputable def authShare (params : Shamir.Params F Party) (m : ℕ)
    (r : AuthRandomness params m) (secret : F) (i : Party) : AuthShare F m where
  secretShare := Shamir.share params r.secretCoeffs secret i
  keyShare j := Shamir.share params (r.keyCoeffs j) (r.macKeys j) i
  tagShare j := Shamir.share params (r.tagCoeffs j) (r.macKeys j * secret) i

/-- MAC consistency check for a coalition share vector `σ : ↥S → AuthShare F m`: every
reconstructed tag `h' j` must equal `k' j * s'`. -/
@[expose] noncomputable def authVerify (params : Shamir.Params F Party) (m : ℕ)
    (S : Finset Party) (σ : ↥S → AuthShare F m) : Prop :=
  let s' := Shamir.reconstruct params S (fun i => (σ i).secretShare)
  ∀ j : Fin m,
    Shamir.reconstruct params S (fun i => (σ i).tagShare j) =
      Shamir.reconstruct params S (fun i => (σ i).keyShare j) * s'

/-- Checked reconstruction for `AuthShamir`: returns `some s'` when `authVerify` passes and `none`
when cheating is detected. -/
@[expose] noncomputable def authReconstruct (params : Shamir.Params F Party) (m : ℕ)
    (S : Finset Party) (σ : ↥S → AuthShare F m) : Option F :=
  open scoped Classical in
  if authVerify params m S σ then
    some (Shamir.reconstruct params S (fun i => (σ i).secretShare))
  else
    none

/-- **Completeness:** honest shares of `secret` reconstruct `some secret` on every authorized
coalition `S`. -/
theorem authReconstruct_share_eq (params : Shamir.Params F Party) (m : ℕ)
    (r : AuthRandomness params m) (secret : F) {S : Finset Party}
    (hs : Shamir.authorized params S) :
    authReconstruct params m S (fun i : ↥S => authShare params m r secret i.val) = some secret := by
  classical
  have hs' :
      Shamir.reconstruct params S (fun i : ↥S => (authShare params m r secret i.val).secretShare) =
        secret :=
    Shamir.reconstruct_share_eq_secret params r.secretCoeffs secret hs
  have hv : authVerify params m S (fun i : ↥S => authShare params m r secret i.val) := by
    intro j
    have hk :
        Shamir.reconstruct params S
            (fun i : ↥S => (authShare params m r secret i.val).keyShare j) =
          r.macKeys j :=
      Shamir.reconstruct_share_eq_secret params (r.keyCoeffs j) (r.macKeys j) hs
    have ht :
        Shamir.reconstruct params S
            (fun i : ↥S => (authShare params m r secret i.val).tagShare j) =
          r.macKeys j * secret :=
      Shamir.reconstruct_share_eq_secret params (r.tagCoeffs j) (r.macKeys j * secret) hs
    rw [ht, hk, hs']
  simp [authReconstruct, hv, hs']

/-! ### Threshold privacy and independence of `macKeys` -/

private noncomputable def familyRestrictZeroHom (params : Shamir.Params F Party)
    (m : ℕ) (T : Finset Party) :
    (Fin m → Shamir.Randomness params) →+ (Fin m → ↥T → F) where
  toFun coeffs j i := Shamir.share params (coeffs j) 0 i.val
  map_zero' := by ext j i; exact Shamir.share_zero params i.val
  map_add' c₁ c₂ := by
    ext j i
    simpa using Shamir.share_add params (c₁ j) (c₂ j) 0 0 i.val

private theorem familyRestrictZeroHom_surjective (params : Shamir.Params F Party)
    (m : ℕ) (T : Finset Party) (hT : T.card ≤ params.threshold) :
    Function.Surjective (familyRestrictZeroHom params m T) := by
  intro target
  refine ⟨fun j => Shamir.interpCoeffs params T hT 0 (target j), ?_⟩
  ext j i
  exact Shamir.share_interpCoeffs params T hT 0 (target j) i

private theorem uniformOfFintype_map_restrict_family [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T : Finset Party)
    (hT : T.card ≤ params.threshold) (secrets : Fin m → F) :
    (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
        (fun coeffs j (i : ↥T) => Shamir.share params (coeffs j) (secrets j) i.val) =
      PMF.uniformOfFintype (Fin m → ↥T → F) := by
  have hshift :
      (fun coeffs j (i : ↥T) => Shamir.share params (coeffs j) (secrets j) i.val) =
        (Equiv.addLeft (fun j (_ : ↥T) => secrets j)) ∘ familyRestrictZeroHom params m T := by
    ext coeffs j i
    have hadd := Shamir.share_add params 0 (coeffs j) (secrets j) 0 i.val
    rw [zero_add, add_zero, Shamir.share_zero_randomness] at hadd
    exact hadd
  rw [hshift, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_addHom (familyRestrictZeroHom params m T)
      (familyRestrictZeroHom_surjective params m T hT),
    PMF.uniformOfFintype_map_equiv]

instance [Fintype F] (m : ℕ) : Fintype (AuthShare F m) :=
  Fintype.ofEquiv (F × ((Fin m → F) × (Fin m → F)))
    { toFun := fun (s, (k, t)) => ⟨s, k, t⟩
      invFun := fun s => (s.secretShare, (s.keyShare, s.tagShare))
      left_inv := fun (s, (k, t)) => rfl
      right_inv := fun s => by cases s; rfl }

instance [Nonempty F] (m : ℕ) : Nonempty (AuthShare F m) :=
  ⟨⟨Classical.arbitrary F, fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary F⟩⟩

private def authViewEquiv (F : Type*) (m : ℕ) (T : Finset Party) :
    (↥T → F) × ((Fin m → ↥T → F) × (Fin m → ↥T → F)) ≃ (↥T → AuthShare F m) where
  toFun | (sV, (kV, tV)) => fun i => ⟨sV i, fun j => kV j i, fun j => tV j i⟩
  invFun σ :=
    (fun i => (σ i).secretShare,
      (fun j i => (σ i).keyShare j, fun j i => (σ i).tagShare j))
  left_inv p := by
    rcases p with ⟨sV, ⟨kV, tV⟩⟩
    rfl
  right_inv σ := by
    ext i <;> rfl

private theorem authTailView_eq_uniform [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T : Finset Party)
    (hT : T.card ≤ params.threshold) (secret : F) (keys : Fin m → F) :
    ((PMF.uniformOfFintype (Shamir.Randomness params)).bind fun sCoeffs =>
      (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).bind fun kCoeffs =>
        (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map fun tCoeffs =>
          fun i : ↥T => authShare params m ⟨sCoeffs, keys, kCoeffs, tCoeffs⟩ secret i.val) =
      PMF.uniformOfFintype (↥T → AuthShare F m) := by
  classical
  have hsDist :
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun sCoeffs (i : ↥T) => Shamir.share params sCoeffs secret i.val) =
        PMF.uniformOfFintype (↥T → F) :=
    Shamir.uniformOfFintype_map_restrict_share params T hT secret
  have hkDist :
      (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
          (fun kCoeffs j (i : ↥T) => Shamir.share params (kCoeffs j) (keys j) i.val) =
        PMF.uniformOfFintype (Fin m → ↥T → F) :=
    uniformOfFintype_map_restrict_family params m T hT keys
  have htDist :
      (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
          (fun tCoeffs j (i : ↥T) => Shamir.share params (tCoeffs j) (keys j * secret) i.val) =
        PMF.uniformOfFintype (Fin m → ↥T → F) :=
    uniformOfFintype_map_restrict_family params m T hT (fun j => keys j * secret)
  have hrewrite :
      ((PMF.uniformOfFintype (Shamir.Randomness params)).bind fun sCoeffs =>
        (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).bind fun kCoeffs =>
          (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map fun tCoeffs =>
            fun i : ↥T => authShare params m ⟨sCoeffs, keys, kCoeffs, tCoeffs⟩ secret i.val) =
        (((PMF.uniformOfFintype (Shamir.Randomness params)).map
            (fun sCoeffs (i : ↥T) => Shamir.share params sCoeffs secret i.val)).bind fun sV =>
          (((PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
              (fun kCoeffs j (i : ↥T) => Shamir.share params (kCoeffs j) (keys j) i.val)).bind
            fun kV =>
              ((PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map
                  (fun tCoeffs j (i : ↥T) =>
                    Shamir.share params (tCoeffs j) (keys j * secret) i.val)).map
                fun tV => authViewEquiv F m T (sV, (kV, tV)))) := by
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  rw [hrewrite, hsDist, hkDist, htDist]
  have hkt (sV : ↥T → F) :
      ((PMF.uniformOfFintype (Fin m → ↥T → F)).bind fun kV =>
        (PMF.uniformOfFintype (Fin m → ↥T → F)).map fun tV =>
          authViewEquiv F m T (sV, (kV, tV))) =
        (PMF.uniformOfFintype ((Fin m → ↥T → F) × (Fin m → ↥T → F))).map
          fun kt => authViewEquiv F m T (sV, kt) := by
    rw [← uniformOfFintype_prod (Fin m → ↥T → F) (Fin m → ↥T → F), PMF.map_bind]
    congr 1
    funext kV
    rw [PMF.map_comp]
    rfl
  simp_rw [hkt]
  have hprod :
      ((PMF.uniformOfFintype (↥T → F)).bind fun sV =>
        (PMF.uniformOfFintype ((Fin m → ↥T → F) × (Fin m → ↥T → F))).map fun kt =>
          authViewEquiv F m T (sV, kt)) =
        (PMF.uniformOfFintype ((↥T → F) × ((Fin m → ↥T → F) × (Fin m → ↥T → F)))).map
          (authViewEquiv F m T) := by
    rw [← uniformOfFintype_prod (↥T → F) ((Fin m → ↥T → F) × (Fin m → ↥T → F)), PMF.map_bind]
    congr 1
    funext sV
    rw [PMF.map_comp]
    rfl
  rw [hprod, PMF.uniformOfFintype_map_equiv]

/-- **Joint view-and-key independence:** for any unauthorized coalition `T`
(`T.card ≤ params.threshold`), the coalition's share vector and the dealer's `macKeys`
are independent and jointly uniform. -/
theorem authGen_map_view_keys [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T : Finset Party) (hT : T.card ≤ params.threshold) (secret : F) :
    (authGen params m).map (fun r =>
        (fun i : ↥T => authShare params m r secret i.val, r.macKeys)) =
      (PMF.uniformOfFintype (↥T → AuthShare F m)).bind fun σ =>
        (PMF.uniformOfFintype (Fin m → F)).map fun keys => (σ, keys) := by
  have hstep :
      (authGen params m).map (fun r =>
          (fun i : ↥T => authShare params m r secret i.val, r.macKeys)) =
        (PMF.uniformOfFintype (Fin m → F)).bind fun keys =>
          (PMF.uniformOfFintype (↥T → AuthShare F m)).map fun σ => (σ, keys) := by
    unfold authGen
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1
    funext keys
    rw [← authTailView_eq_uniform params m T hT secret keys, PMF.map_bind]
    congr 1
    funext sCoeffs
    rw [PMF.map_bind]
    congr 1
    funext kCoeffs
    rw [PMF.map_comp]
    rfl
  rw [hstep]
  simp only [PMF.map]
  exact PMF.bind_comm _ _ _

/-- **Exact `t`-threshold marginal uniformity:** for any `T` with `T.card ≤ params.threshold`,
`AuthShamir`'s share vector on `T` is uniformly distributed on `↥T → AuthShare F m`, independent
of `secret`. -/
theorem auth_viewDist_eq_uniform [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T : Finset Party) (hT : T.card ≤ params.threshold) (secret : F) :
    viewDistOf (authGen params m) (authShare params m) T secret =
      PMF.uniformOfFintype (↥T → AuthShare F m) := by
  have hfst :
      viewDistOf (authGen params m) (authShare params m) T secret =
        ((authGen params m).map (fun r =>
            (fun i : ↥T => authShare params m r secret i.val, r.macKeys))).map Prod.fst := by
    unfold viewDistOf
    rw [PMF.map_comp]
    rfl
  rw [hfst, authGen_map_view_keys params m T hT secret, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  simp_rw [show ∀ σ : ↥T → AuthShare F m,
      (PMF.uniformOfFintype (Fin m → F)).map (fun _ => σ) = PMF.pure σ from
    fun σ => PMF.map_const _ σ]
  exact PMF.bind_pure _

/-- **`t`-threshold privacy:** unauthorized coalitions (`¬ Shamir.authorized params T`) have
identical view distributions for all secrets. -/
theorem auth_viewDist_eq [Fintype F]
    (params : Shamir.Params F Party) (m : ℕ)
    {T : Finset Party} (hT : ¬ Shamir.authorized params T) (s₀ s₁ : F) :
    viewDistOf (authGen params m) (authShare params m) T s₀ =
      viewDistOf (authGen params m) (authShare params m) T s₁ := by
  classical
  have hcard : T.card ≤ params.threshold :=
    Nat.lt_succ_iff.mp (Nat.not_le.mp (by simpa [Shamir.authorized] using hT))
  rw [auth_viewDist_eq_uniform params m T hcard s₀, auth_viewDist_eq_uniform params m T hcard s₁]

/-- Bundled `SecretSharing.Scheme` instance for `m`-key cheating-detectable Shamir secret
sharing over a finite field. -/
noncomputable def authScheme [Fintype F]
    (params : Shamir.Params F Party) (m : ℕ) :
    Scheme F (AuthRandomness params m) Party (AuthShare F m) where
  gen := authGen params m
  share := authShare params m
  reconstruct S σ := (authReconstruct params m S σ).getD 0
  authorized := Shamir.authorized params
  authorized_mono := fun _ _ hsu hs => le_trans hs (Finset.card_le_card hsu)
  correct r secret S hs := by
    rw [authReconstruct_share_eq params m r secret hs]
    rfl
  view_indist T hT s₀ s₁ := auth_viewDist_eq params m hT s₀ s₁

/-! ### Cheating-detection soundness -/

/-- Submitted share vector on `S`: parties in corrupt coalition `T` submit `forged`, while honest
parties in `S \ T` keep `honest i.val`. -/
@[expose] def submitForgedShares [DecidableEq Party] {m : ℕ} (T S : Finset Party)
    (honest : Party → AuthShare F m) (forged : ↥T → AuthShare F m) (i : ↥S) : AuthShare F m :=
  if hi : i.val ∈ T then forged ⟨i.val, hi⟩ else honest i.val

/-- Induced secret-reconstruction shift from an adversarial coalition replacement `forged` over
initial view `σ_T`. -/
noncomputable def forgeSecretShift [DecidableEq Party] (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (σ_T forged : ↥T → AuthShare F m) : F :=
  Shamir.reconstruct params S fun i : ↥S =>
    if hi : i.val ∈ T then (forged ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).secretShare else 0

private noncomputable def forgeKeyShift [DecidableEq Party] (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (σ_T forged : ↥T → AuthShare F m) (j : Fin m) : F :=
  Shamir.reconstruct params S fun i : ↥S =>
    if hi : i.val ∈ T then (forged ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).keyShare j else 0

private noncomputable def forgeTagShift [DecidableEq Party] (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (σ_T forged : ↥T → AuthShare F m) (j : Fin m) : F :=
  Shamir.reconstruct params S fun i : ↥S =>
    if hi : i.val ∈ T then (forged ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).tagShare j else 0

/-- Algebraic characterization of passing the `m`-key MAC check under additive reconstruction
shifts `(Δs, Δk, Δh)` when `Δs ≠ 0`: every key `keys j` is uniquely forced. -/
theorem authVerify_shifted_iff {m : ℕ} (s : F) (keys : Fin m → F)
    (Δs : F) (hΔs : Δs ≠ 0) (Δk Δh : Fin m → F) :
    (∀ j : Fin m, keys j * s + Δh j = (keys j + Δk j) * (s + Δs)) ↔
      keys = fun j => (Δh j - s * Δk j - Δs * Δk j) * Δs⁻¹ := by
  constructor
  · intro h
    ext j
    have hj := h j
    have hmul : keys j * Δs = Δh j - s * Δk j - Δs * Δk j := by
      linear_combination -hj
    calc
      keys j = (keys j * Δs) * Δs⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hΔs, mul_one]
      _ = (Δh j - s * Δk j - Δs * Δk j) * Δs⁻¹ := by rw [hmul]
  · intro hk j
    subst hk
    have hmul : (Δh j - s * Δk j - Δs * Δk j) * Δs⁻¹ * Δs =
        Δh j - s * Δk j - Δs * Δk j := by
      rw [mul_assoc, inv_mul_cancel₀ hΔs, mul_one]
    linear_combination -hmul

private theorem reconstruct_submitForgedShares_coord [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party)
    (hs : Shamir.authorized params S) (r : AuthRandomness params m) (secret : F)
    (forged : ↥T → AuthShare F m) (proj : AuthShare F m → F)
    (hsub : ∀ a b : AuthShare F m, proj (a - b) = proj a - proj b)
    (coeffs : Shamir.Randomness params) (val : F)
    (hshare :
      ∀ p : Party, proj (authShare params m r secret p) = Shamir.share params coeffs val p) :
    Shamir.reconstruct params S
        (fun i : ↥S => proj (submitForgedShares T S (authShare params m r secret) forged i)) =
      val +
        Shamir.reconstruct params S (fun i : ↥S =>
          if hi : i.val ∈ T then
            proj (forged ⟨i.val, hi⟩ - authShare params m r secret i.val)
          else 0) := by
  have hfun :
      (fun i : ↥S => proj (submitForgedShares T S (authShare params m r secret) forged i)) =
        (fun i : ↥S => Shamir.share params coeffs val i.val) +
          fun i : ↥S =>
            if hi : i.val ∈ T then
              proj (forged ⟨i.val, hi⟩ - authShare params m r secret i.val)
            else 0 := by
    ext i
    dsimp only [Pi.add_apply, submitForgedShares]
    split_ifs
    · rw [← hshare i.val, hsub]
      ring
    · rw [← hshare i.val, add_zero]
  rw [hfun, Shamir.reconstruct_add, Shamir.reconstruct_share_eq_secret params coeffs val hs]

private theorem authReconstruct_submitForgedShares_eq [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (T S : Finset Party)
    (hs : Shamir.authorized params S) (r : AuthRandomness params m)
    (secret : F) (forged : ↥T → AuthShare F m) :
    let σ_T : ↥T → AuthShare F m := fun i => authShare params m r secret i.val
    let Δs := forgeSecretShift params m T S σ_T forged
    let Δk := forgeKeyShift params m T S σ_T forged
    let Δh := forgeTagShift params m T S σ_T forged
    authReconstruct params m S (submitForgedShares T S (authShare params m r secret) forged) =
      open scoped Classical in
      if (∀ j : Fin m, r.macKeys j * secret + Δh j = (r.macKeys j + Δk j) * (secret + Δs)) then
        some (secret + Δs)
      else
        none := by
  classical
  dsimp only
  have hsEq :=
    reconstruct_submitForgedShares_coord params m T S hs r secret forged
      (fun a => a.secretShare) authShare_sub_secretShare r.secretCoeffs secret fun _ => rfl
  have hkEq (j : Fin m) :=
    reconstruct_submitForgedShares_coord params m T S hs r secret forged
      (fun a => a.keyShare j) (fun a b => authShare_sub_keyShare a b j)
      (r.keyCoeffs j) (r.macKeys j) fun _ => rfl
  have htEq (j : Fin m) :=
    reconstruct_submitForgedShares_coord params m T S hs r secret forged
      (fun a => a.tagShare j) (fun a b => authShare_sub_tagShare a b j)
      (r.tagCoeffs j) (r.macKeys j * secret) fun _ => rfl
  have hvIff :
      authVerify params m S (submitForgedShares T S (authShare params m r secret) forged) ↔
        ∀ j : Fin m,
          r.macKeys j * secret +
              forgeTagShift params m T S (fun i => authShare params m r secret i.val) forged j =
            (r.macKeys j +
                forgeKeyShift params m T S (fun i => authShare params m r secret i.val) forged j) *
              (secret +
                forgeSecretShift params m T S
                  (fun i => authShare params m r secret i.val) forged) := by
    unfold authVerify
    dsimp only
    constructor
    · intro h j
      have hj := h j
      rwa [htEq j, hkEq j, hsEq] at hj
    · intro h j
      rw [htEq j, hkEq j, hsEq]
      exact h j
  simp only [authReconstruct, hvIff, hsEq]
  rfl

private theorem uniformOfFintype_eq_singleton_prob [Fintype F] (m : ℕ) (k0 : Fin m → F)
    [DecidablePred (· = k0)] :
    ((PMF.uniformOfFintype (Fin m → F)).map (fun keys => decide (keys = k0))) true =
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single k0]
  · split_ifs with h
    · simp [PMF.uniformOfFintype_apply, Fintype.card_fin]
    · exact False.elim (h (decide_eq_true rfl).symm)
  · intro k hk
    have hne : (true = decide (k = k0)) → False := by
      intro heq
      exact hk (of_decide_eq_true heq.symm)
    exact ite_eq_right hne

/-- **Exact cheating-detection probability (`= 1 / q^m`)**: if an adaptive coalition `T`
(`T.card ≤ params.threshold`) tampers with its shares so that the induced secret shift
`forgeSecretShift` is nonzero for every view, then reconstruction accepts with probability exactly
`((Fintype.card F : ENNReal) ^ m)⁻¹` (so `(Fintype.card F : ENNReal)⁻¹` when `m = 1`). -/
theorem authReconstruct_forge_eq [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (hT : T.card ≤ params.threshold) (hs : Shamir.authorized params S)
    (secret : F) (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m))
    (hnz : ∀ σ_T, forgeSecretShift params m T S σ_T (forge σ_T) ≠ 0) :
    ((authGen params m).map fun r =>
        (authReconstruct params m S
          (submitForgedShares T S (authShare params m r secret)
            (forge fun i : ↥T => authShare params m r secret i.val))).isSome) true =
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  classical
  let pred : (↥T → AuthShare F m) → (Fin m → F) → Bool := fun σ_T keys =>
    decide
      (∀ j : Fin m,
        keys j * secret + forgeTagShift params m T S σ_T (forge σ_T) j =
          (keys j + forgeKeyShift params m T S σ_T (forge σ_T) j) *
            (secret + forgeSecretShift params m T S σ_T (forge σ_T)))
  have hmap :
      (authGen params m).map (fun r =>
          (authReconstruct params m S
            (submitForgedShares T S (authShare params m r secret)
              (forge fun i : ↥T => authShare params m r secret i.val))).isSome) =
        ((authGen params m).map fun r =>
            (fun i : ↥T => authShare params m r secret i.val, r.macKeys)).map
          fun p => pred p.fst p.snd := by
    rw [PMF.map_comp]
    congr 1
    funext r
    have heq := authReconstruct_submitForgedShares_eq params m T S hs r secret
      (forge fun i : ↥T => authShare params m r secret i.val)
    dsimp only at heq
    rw [heq]
    by_cases hv :
        ∀ j : Fin m,
          r.macKeys j * secret +
              forgeTagShift params m T S (fun i : ↥T => authShare params m r secret i.val)
                (forge fun i : ↥T => authShare params m r secret i.val) j =
            (r.macKeys j +
                forgeKeyShift params m T S (fun i : ↥T => authShare params m r secret i.val)
                  (forge fun i : ↥T => authShare params m r secret i.val) j) *
              (secret +
                forgeSecretShift params m T S (fun i : ↥T => authShare params m r secret i.val)
                  (forge fun i : ↥T => authShare params m r secret i.val))
    · simp [pred, hv]
    · simp [pred, hv]
  rw [hmap, authGen_map_view_keys params m T hT secret, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.map_comp, Function.comp_def]
  have hinner (σ_T : ↥T → AuthShare F m) :
      ((PMF.uniformOfFintype (Fin m → F)).map (pred σ_T)) true =
        ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
    let kStar : Fin m → F := fun j =>
      (forgeTagShift params m T S σ_T (forge σ_T) j -
          secret * forgeKeyShift params m T S σ_T (forge σ_T) j -
          forgeSecretShift params m T S σ_T (forge σ_T) *
            forgeKeyShift params m T S σ_T (forge σ_T) j) *
        (forgeSecretShift params m T S σ_T (forge σ_T))⁻¹
    have hpred : pred σ_T = fun keys => decide (keys = kStar) := by
      funext keys
      exact decide_eq_decide.mpr
        (authVerify_shifted_iff secret keys
          (forgeSecretShift params m T S σ_T (forge σ_T)) (hnz σ_T)
          (forgeKeyShift params m T S σ_T (forge σ_T))
          (forgeTagShift params m T S σ_T (forge σ_T)))
    rw [hpred]
    exact uniformOfFintype_eq_singleton_prob m kStar
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Unconditional cheating-detection bound (`≤ 1 / q^m`)**: for any unauthorized corrupt
coalition `T` (`T.card ≤ params.threshold`), any authorized set `S`, any secret `secret`, and ANY
unrestricted adaptive strategy `forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)`, the
probability that `authReconstruct` accepts a wrong secret `s' ≠ secret` is at most
`((Fintype.card F : ENNReal) ^ m)⁻¹`. -/
theorem authReconstruct_forge_le [Fintype F] [DecidableEq F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (hT : T.card ≤ params.threshold) (hs : Shamir.authorized params S)
    (secret : F) (forge : (↥T → AuthShare F m) → (↥T → AuthShare F m)) :
    ((authGen params m).map fun r =>
        (authReconstruct params m S
            (submitForgedShares T S (authShare params m r secret)
              (forge fun i : ↥T => authShare params m r secret i.val))).any
          (fun s' => decide (s' ≠ secret))) true ≤
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  classical
  let pred : (↥T → AuthShare F m) → (Fin m → F) → Bool := fun σ_T keys =>
    decide
      ((∀ j : Fin m,
        keys j * secret + forgeTagShift params m T S σ_T (forge σ_T) j =
          (keys j + forgeKeyShift params m T S σ_T (forge σ_T) j) *
            (secret + forgeSecretShift params m T S σ_T (forge σ_T))) ∧
        forgeSecretShift params m T S σ_T (forge σ_T) ≠ 0)
  have hmap :
      (authGen params m).map (fun r =>
          (authReconstruct params m S
              (submitForgedShares T S (authShare params m r secret)
                (forge fun i : ↥T => authShare params m r secret i.val))).any
            (fun s' => decide (s' ≠ secret))) =
        ((authGen params m).map fun r =>
            (fun i : ↥T => authShare params m r secret i.val, r.macKeys)).map
          fun p => pred p.fst p.snd := by
    rw [PMF.map_comp]
    congr 1
    funext r
    have heq := authReconstruct_submitForgedShares_eq params m T S hs r secret
      (forge fun i : ↥T => authShare params m r secret i.val)
    dsimp only at heq
    rw [heq]
    dsimp only [pred]
    split_ifs with hcond
    · simp only [Option.any_some, Function.comp_def]
      rw [decide_eq_decide]
      exact ⟨fun h => ⟨hcond, fun h0 => h (by simp [h0])⟩,
        fun h => by simpa [add_eq_left] using h.right⟩
    · simp only [Option.any_none, Function.comp_def]
      symm
      exact decide_eq_false fun h => hcond h.left
  rw [hmap, authGen_map_view_keys params m T hT secret, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.map_comp, Function.comp_def]
  have hle (σ_T : ↥T → AuthShare F m) :
      ((PMF.uniformOfFintype (Fin m → F)).map (pred σ_T)) true ≤
        ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
    by_cases hnz : forgeSecretShift params m T S σ_T (forge σ_T) = 0
    · have hfalse : pred σ_T = Function.const (Fin m → F) false := by
        funext keys
        simp [pred, hnz]
      rw [hfalse, PMF.map_const, PMF.pure_apply]
      simp
    · let kStar : Fin m → F := fun j =>
        (forgeTagShift params m T S σ_T (forge σ_T) j -
            secret * forgeKeyShift params m T S σ_T (forge σ_T) j -
            forgeSecretShift params m T S σ_T (forge σ_T) *
              forgeKeyShift params m T S σ_T (forge σ_T) j) *
          (forgeSecretShift params m T S σ_T (forge σ_T))⁻¹
      have hpred : pred σ_T = fun keys => decide (keys = kStar) := by
        funext keys
        refine decide_eq_decide.mpr ?_
        constructor
        · intro h
          exact (authVerify_shifted_iff secret keys
            (forgeSecretShift params m T S σ_T (forge σ_T)) hnz
            (forgeKeyShift params m T S σ_T (forge σ_T))
            (forgeTagShift params m T S σ_T (forge σ_T))).mp h.left
        · intro hk
          exact ⟨(authVerify_shifted_iff secret keys
            (forgeSecretShift params m T S σ_T (forge σ_T)) hnz
            (forgeKeyShift params m T S σ_T (forge σ_T))
            (forgeTagShift params m T S σ_T (forge σ_T))).mpr hk, hnz⟩
      rw [hpred, uniformOfFintype_eq_singleton_prob m kStar]
  calc
    ∑' σ_T : ↥T → AuthShare F m,
        (PMF.uniformOfFintype (↥T → AuthShare F m)) σ_T *
          ((PMF.uniformOfFintype (Fin m → F)).map (pred σ_T)) true
      ≤ ∑' σ_T : ↥T → AuthShare F m,
          (PMF.uniformOfFintype (↥T → AuthShare F m)) σ_T *
            ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
        exact tsum_le_tsum fun σ_T => mul_le_mul_right (hle σ_T) _
    _ = ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Tompa–Woll attack caught with probability `1 - 1 / q^m`**: when a single cheater `c` in a
single-member coalition `{c}` (`1 ≤ params.threshold`, `c ∈ S`) applies `tompaWollForge` with any
nonzero `delta` to its `secretShare` and arbitrary `(newKey, newTag)` shares, `authReconstruct`
accepts with probability exact `((Fintype.card F : ENNReal) ^ m)⁻¹`. -/
theorem authReconstruct_tompaWollForge_prob_eq [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (m : ℕ) (ht : 1 ≤ params.threshold)
    {S : Finset Party} (hs : Shamir.authorized params S) (c : ↥S)
    (secret delta : F) (hdelta : delta ≠ 0)
    (newKey newTag : (↥({c.val} : Finset Party) → AuthShare F m) → Fin m → F) :
    let T : Finset Party := {c.val}
    let forge : (↥T → AuthShare F m) → (↥T → AuthShare F m) := fun σ_T i =>
      ⟨tompaWollForge params S c delta (σ_T i).secretShare, newKey σ_T, newTag σ_T⟩
    ((authGen params m).map fun r =>
        (authReconstruct params m S
          (submitForgedShares T S (authShare params m r secret)
            (forge fun i : ↥T => authShare params m r secret i.val))).isSome) true =
      ((Fintype.card F : ENNReal) ^ m)⁻¹ := by
  intro T forge
  have hT : T.card ≤ params.threshold := by simpa [T] using ht
  refine authReconstruct_forge_eq params m T S hT hs secret forge fun σ_T => ?_
  have hfun :
      (fun i : ↥S =>
        if hi : i.val ∈ T then (forge σ_T ⟨i.val, hi⟩ - σ_T ⟨i.val, hi⟩).secretShare else 0) =
        Pi.single c (delta * (shamirLagrangeWeight params S c)⁻¹) := by
    ext i
    by_cases hi : i = c
    · have hit : i.val ∈ T := by simp [T, hi]
      rw [dite_eq_left hit]
      simp only [authShare_sub_secretShare, forge, tompaWollForge, add_sub_cancel_left]
      rw [hi, Pi.single_eq_same]
    · have hnotin : i.val ∉ T := by
        intro him
        apply hi
        exact Subtype.ext (Finset.mem_singleton.mp him)
      simp [hnotin, Pi.single_eq_of_ne hi]
  have hshift : forgeSecretShift params m T S σ_T (forge σ_T) = delta := by
    unfold forgeSecretShift
    rw [hfun]
    change Shamir.Polynomial.reconstruct (fun i : ↥S => params.point i.val)
        (Pi.single c (delta * (shamirLagrangeWeight params S c)⁻¹)) = delta
    rw [Shamir.Polynomial.reconstruct_single, mul_assoc, shamirLagrangeWeight_inv_mul, mul_one]
  rw [hshift]
  exact hdelta

end AuthShamir

end Cslib.Crypto.Protocols.SecretSharing
