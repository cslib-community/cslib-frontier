/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unilateral `d`-SDH simulation and extraction for Full Boneh–Boyen signatures

Algebraic simulation and unilateral `d`-SDH extraction primitives supporting the fixed-group
adaptive `sEUF-CMA` / `EUF-CMA` reduction for Full Boneh–Boyen signatures
(`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullAdaptive`, a step toward `#5739` and
`#5293`).

This module builds directly on:
- `Cslib.Crypto.BonehBoyenSig` (`FullSig`, `fullSignVal`, `fullVerify`, `weakSignVal`, `recoverY`,
  `eq_fullSignVal_of_fullVerify`, `not_fullVerify_of_linear_eq_zero`), and
- Mathlib polynomial division (`Polynomial.divByMonic`, `Polynomial.modByMonic_X_sub_C_eq_C_eval`).

## Scope

This module provides fixed-group algebraic **unilateral** `d`-SDH definitions (`SDHInput`, supplying
powers `[g₀, α • g₀, …, α ^ d • g₀]` in `G₀` and only `α • g₁` in `G₁`, matching the structure of
`BonehBoyenSig.QSDHInput` and `BonehBoyenSig.qsdhGame`) and exact simulation/extraction identities
over `PairingGroupFamily` at a fixed group descriptor `desc : P.G₀.Desc`, with fixed second-group
generator `g₁ = P.G₁.generator desc` (matching
`CslibFrontier.Crypto.Computational.BonehBoyenSig.Security`). Word-level strict-PPT certification
of the resulting adaptive reductions under `QSDHHard` lives in
`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSecurity` (`#5739`, `#5293`). No
primary-source section or theorem locators from Boneh–Boyen (EUROCRYPT 2004 / J. Cryptology 2008)
were checked locally against a PDF.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.SDHInput`, `Cslib.Crypto.BonehBoyenSig.SDHInput.setup`,
  `Cslib.Crypto.BonehBoyenSig.IsSDHSolution`, `Cslib.Crypto.BonehBoyenSig.sdhGame`: fixed-group
  unilateral `d`-SDH input, honest setup, solution predicate, and game.
* `Cslib.Crypto.BonehBoyenSig.shiftedProdPoly`: shifted monic product polynomial
  `∏ m ∈ S, (X + C m)`.
* `Cslib.Crypto.BonehBoyenSig.evalSDHPow`, `Cslib.Crypto.BonehBoyenSig.simG₀`,
  `Cslib.Crypto.BonehBoyenSig.simSig`: unilateral `G₀`-power polynomial evaluation, re-based
  generator `g₀'`, and precomputed weak signatures.
* `Cslib.Crypto.BonehBoyenSig.fullType1Extract`, `Cslib.Crypto.BonehBoyenSig.fullType2Extract`:
  algebraic Type-1 (collision `recoverY`) and Type-2 (`divByMonic`) SDH extractors.

## Main results

* `Cslib.Crypto.BonehBoyenSig.evalSDHPow_setup`, `Cslib.Crypto.BonehBoyenSig.simG₀_setup`,
  `Cslib.Crypto.BonehBoyenSig.simSig_setup`: exact evaluation of `evalSDHPow` and the
  polynomial-rebased `G₀` elements on `SDHInput.setup`.
* `Cslib.Crypto.BonehBoyenSig.fullType1SimSig_setup`,
  `Cslib.Crypto.BonehBoyenSig.fullType2SimSig_setup`: exact Full Boneh–Boyen signing simulation
  identities for Type-1 (`y = α`) and Type-2 (`x = α`) embeddings.
* `Cslib.Crypto.BonehBoyenSig.isSDHSolution_of_root`,
  `Cslib.Crypto.BonehBoyenSig.isSDHSolution_fullType1Extract`,
  `Cslib.Crypto.BonehBoyenSig.recoverY_eq_of_fullVerify_collision`,
  `Cslib.Crypto.BonehBoyenSig.isSDHSolution_fullType2Extract`: exact algebraic unilateral `d`-SDH
  extraction from a root hit, a Type-1 collision, or a fresh Type-2 forgery.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023] (context for pairing-based signatures; `#5739`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Polynomial Finset Cslib.Crypto Cslib.Probability
open scoped BigOperators

/-! ### Fixed-group unilateral `d`-SDH game -/

section SDHGame

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

/-- Fixed-group unilateral `d`-SDH challenge instance matching `QSDHInput`: powers
`[g₀, α • g₀, …, α ^ d • g₀]` in `G₀` and only `α • g₁` in `G₁`. -/
structure SDHInput (d : ℕ) where
  /-- Powers `(α ^ i) • g₀` for `i ≤ d` in the first source group `G₀`. -/
  g0Pow : Fin (d + 1) → P.G₀.Carrier desc
  /-- Companion element `α • g₁` in the second source group `G₁`. -/
  g1Tau : P.G₁.Carrier desc

/-- Honest unilateral `d`-SDH challenge instance generated from secret exponent `α : ZMod q`. -/
@[expose] def SDHInput.setup (d : ℕ) (α : ZMod (P.G₀.order desc)) : SDHInput P desc d where
  g0Pow i := (α ^ i.val) • P.G₀.generator desc
  g1Tau := α • P.G₁.generator desc

/-- Exact fixed-group SDH solution predicate: `α + sol.1 ≠ 0` and
`sol.2 = (α + sol.1)⁻¹ • P.G₀.generator desc`. -/
@[expose] def IsSDHSolution (α : ZMod (P.G₀.order desc))
    (sol : ZMod (P.G₀.order desc) × P.G₀.Carrier desc) : Prop :=
  α + sol.1 ≠ 0 ∧ sol.2 = (α + sol.1)⁻¹ • P.G₀.generator desc

/-- Fixed-group unilateral `d`-SDH game: draw uniform `α : ZMod q` (including `α = 0`, matching
`qsdhGame`), hand `SDHInput.setup P desc d α` to `A`, and accept iff `A` outputs an exact SDH
solution. -/
@[expose] noncomputable def sdhGame (d : ℕ)
    (A : SDHInput P desc d → PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc)) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (A (SDHInput.setup P desc d α)).bind fun sol =>
      letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution P desc α sol))

/-- Trivial SDH solution `(1 + m, g₀)` whenever a known scalar `m` satisfies `α + m = 0`. -/
theorem isSDHSolution_of_root {α m : ZMod (P.G₀.order desc)} (hroot : α + m = 0) :
    IsSDHSolution P desc α (1 + m, P.G₀.generator desc) := by
  have h1 : α + (1 + m) = 1 := by linear_combination hroot
  exact ⟨by rw [h1]; exact one_ne_zero, by rw [h1, inv_one, one_smul]⟩

/-- Detecting `α + m = 0` directly from `SDHInput.setup P desc d α` without knowing `α`. -/
theorem setup_root_iff (d : ℕ) (α m : ZMod (P.G₀.order desc)) :
    (SDHInput.setup P desc d α).g1Tau + m • P.G₁.generator desc = 0 ↔ α + m = 0 := by
  simp only [SDHInput.setup, ← add_smul, smul_eq_zero, P.G₁.generator_ne_zero desc, or_false]

private theorem pair_smul_g0_ne_zero {c : ZMod (P.G₀.order desc)} (hc : c ≠ 0) :
    P.pair desc (c • P.G₀.generator desc) (P.G₁.generator desc) ≠ 0 := by
  rw [map_smul, LinearMap.smul_apply, P.pair_generator, smul_ne_zero_iff]
  exact ⟨hc, P.GT.generator_ne_zero desc⟩

private theorem pair_left_nondeg :
    ∀ a : P.G₀.Carrier desc, P.pair desc a (P.G₁.generator desc) = 0 → a = 0 :=
  fun _ ha => P.pair_right_generator_injective desc
    (ha.trans (by simp only [map_zero, LinearMap.zero_apply]))

end SDHGame

/-! ### Shifted monic product polynomial -/

section ShiftedProdPoly

variable {R : Type*} [CommRing R]

/-- Shifted monic product polynomial `f_S(X) = ∏ m ∈ S, (X + C m)`. -/
@[expose] noncomputable def shiftedProdPoly (S : Finset R) : Polynomial R :=
  ∏ m ∈ S, (Polynomial.X + Polynomial.C m)

/-- `shiftedProdPoly S` has degree `S.card`. -/
theorem natDegree_shiftedProdPoly [Nontrivial R] (S : Finset R) :
    (shiftedProdPoly S).natDegree = S.card := by
  unfold shiftedProdPoly
  rw [natDegree_prod_of_monic _ _ fun m _ => monic_X_add_C m]
  simp

/-- Pointwise evaluation of `shiftedProdPoly S`. -/
theorem eval_shiftedProdPoly (S : Finset R) (x : R) :
    (shiftedProdPoly S).eval x = ∏ m ∈ S, (x + m) := by
  simp [shiftedProdPoly, eval_prod]

/-- `shiftedProdPoly S` is nonzero at `x` whenever `x + m ≠ 0` for all `m ∈ S`. -/
theorem eval_shiftedProdPoly_ne_zero [IsDomain R] {S : Finset R} {x : R}
    (hx : ∀ m ∈ S, x + m ≠ 0) : (shiftedProdPoly S).eval x ≠ 0 := by
  rw [eval_shiftedProdPoly]
  exact Finset.prod_ne_zero_iff.mpr hx

private theorem eval_shiftedProdPoly_neg_ne_zero [IsDomain R] {S : Finset R} {c : R}
    (hc : c ∉ S) : (shiftedProdPoly S).eval (-c) ≠ 0 :=
  eval_shiftedProdPoly_ne_zero fun m hm h0 =>
    hc ((show m = c by linear_combination h0) ▸ hm)

private theorem shiftedProdPoly_erase_mul [DecidableEq R] {S : Finset R} {m : R} (hm : m ∈ S) :
    shiftedProdPoly (S.erase m) * (Polynomial.X + Polynomial.C m) = shiftedProdPoly S := by
  unfold shiftedProdPoly
  rw [mul_comm, Finset.mul_prod_erase S (fun x => Polynomial.X + Polynomial.C x) hm]

private theorem natDegree_shiftedProdPoly_erase_le [Nontrivial R] [DecidableEq R]
    (S : Finset R) (m : R) : (shiftedProdPoly (S.erase m)).natDegree ≤ S.card := by
  rw [natDegree_shiftedProdPoly]
  exact Finset.card_erase_le

end ShiftedProdPoly

/-! ### Unilateral `G₀`-power simulation and algebraic Type-1 / Type-2 extraction -/

section SimAndExtraction

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Evaluate a degree-`≤ d` polynomial `f` in the exponent of `G₀` from a unilateral `SDHInput`:
`∑ i ≤ d, f.coeff i • inp.g0Pow i`. -/
@[expose] def evalSDHPow (inp : SDHInput P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) : P.G₀.Carrier desc :=
  ∑ i : Fin (d + 1), f.coeff i.val • inp.g0Pow i

/-- On `SDHInput.setup P desc d α`, `evalSDHPow` evaluates any degree-`≤ d` polynomial `f` at `α`
in the exponent of `P.G₀.generator desc`. -/
theorem evalSDHPow_setup {α : ZMod (P.G₀.order desc)}
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d) :
    evalSDHPow (SDHInput.setup P desc d α) f = f.eval α • P.G₀.generator desc := by
  have hsum :
      (∑ i : Fin (d + 1), f.coeff i.val • (α ^ i.val) • P.G₀.generator desc) =
        (∑ i : Fin (d + 1), f.coeff i.val * α ^ i.val) • P.G₀.generator desc := by
    simp only [smul_smul, ← Finset.sum_smul]
  rw [evalSDHPow, SDHInput.setup, hsum, Fin.sum_univ_eq_sum_range (fun i => f.coeff i * α ^ i),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]

/-- Re-based `G₀` generator `μ • evalSDHPow inp (shiftedProdPoly S)`. -/
@[expose] noncomputable def simG₀ (inp : SDHInput P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ : ZMod (P.G₀.order desc)) : P.G₀.Carrier desc :=
  μ • evalSDHPow inp (shiftedProdPoly S)

/-- Precomputed weak signature on `m ∈ S`: `μ • evalSDHPow inp (shiftedProdPoly (S.erase m))`. -/
@[expose] noncomputable def simSig (inp : SDHInput P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ m : ZMod (P.G₀.order desc)) : P.G₀.Carrier desc :=
  μ • evalSDHPow inp (shiftedProdPoly (S.erase m))

/-- On `SDHInput.setup P desc d α`, `simG₀` equals `(μ * (shiftedProdPoly S).eval α) • g₀`. -/
theorem simG₀_setup (α : ZMod (P.G₀.order desc)) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) :
    simG₀ (SDHInput.setup P desc d α) S μ =
      (μ * (shiftedProdPoly S).eval α) • P.G₀.generator desc := by
  unfold simG₀
  rw [evalSDHPow_setup (by rwa [natDegree_shiftedProdPoly]), smul_smul]

/-- On `SDHInput.setup P desc d α`, `simSig` equals `weakSignVal (simG₀ ...) α m` for every `m ∈ S`
with `α + m ≠ 0`. -/
theorem simSig_setup (α : ZMod (P.G₀.order desc)) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) {m : ZMod (P.G₀.order desc)}
    (hm : m ∈ S) (hαm : α + m ≠ 0) :
    simSig (SDHInput.setup P desc d α) S μ m =
      weakSignVal (simG₀ (SDHInput.setup P desc d α) S μ) α m := by
  unfold simSig weakSignVal
  rw [evalSDHPow_setup ((natDegree_shiftedProdPoly_erase_le S m).trans hS),
    simG₀_setup α hS μ, smul_smul, smul_smul]
  congr 1
  have hev := congrArg (Polynomial.eval α) (shiftedProdPoly_erase_mul hm)
  simp only [eval_mul, eval_add, eval_X, eval_C] at hev
  apply mul_right_cancel₀ hαm
  calc
    μ * (shiftedProdPoly (S.erase m)).eval α * (α + m)
      = μ * ((shiftedProdPoly (S.erase m)).eval α * (α + m)) := by ring
    _ = μ * (shiftedProdPoly S).eval α := by rw [hev]
    _ = (α + m)⁻¹ * (μ * (shiftedProdPoly S).eval α) * (α + m) := by field_simp [hαm]

/-- **Type-1 signing simulation identity**: embedding `α` in `y`, given `w ∈ S` (`w ≠ 0`,
`α + w ≠ 0`) and `r = (x + m) * w⁻¹`, `⟨r⁻¹ • simSig ..., r⟩ = fullSignVal (simG₀ ...) x α m r`.
-/
theorem fullType1SimSig_setup (α x : ZMod (P.G₀.order desc))
    {S : Finset (ZMod (P.G₀.order desc))} (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc))
    {w m : ZMod (P.G₀.order desc)} (hw : w ∈ S) (hw0 : w ≠ 0) (hαw : α + w ≠ 0) :
    let inp := SDHInput.setup P desc d α
    let r := (x + m) * w⁻¹
    (⟨r⁻¹ • simSig inp S μ w, r⟩ : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) =
      fullSignVal (simG₀ inp S μ) x α m r := by
  dsimp only
  rw [simSig_setup α hS μ hw hαw]
  unfold fullSignVal weakSignVal
  rw [smul_smul]
  congr 2
  have hden : x + m + α * ((x + m) * w⁻¹) = (α + w) * ((x + m) * w⁻¹) := by
    field_simp [hw0]
    ring
  rw [hden, mul_inv_rev (α + w) ((x + m) * w⁻¹)]

/-- **Type-2 signing simulation identity**: embedding `α` in `x`, given `y ≠ 0`, `w ∈ S`
(`α + w ≠ 0`), and `r = (w - m) * y⁻¹`, `⟨simSig ..., r⟩ = fullSignVal (simG₀ ...) α y m r`. -/
theorem fullType2SimSig_setup (α : ZMod (P.G₀.order desc))
    {y : ZMod (P.G₀.order desc)} (hy : y ≠ 0) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) {w m : ZMod (P.G₀.order desc)}
    (hw : w ∈ S) (hαw : α + w ≠ 0) :
    let inp := SDHInput.setup P desc d α
    let r := (w - m) * y⁻¹
    (⟨simSig inp S μ w, r⟩ : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) =
      fullSignVal (simG₀ inp S μ) α y m r := by
  dsimp only
  have hden : α + m + y * ((w - m) * y⁻¹) = α + w := by
    field_simp [hy]
    ring
  rw [simSig_setup α hS μ hw hαw]
  unfold fullSignVal weakSignVal
  congr 2
  rw [hden]

/-- Type-1 SDH extractor reusing `BonehBoyenSig.recoverY`: recovers `α = recoverY mᵢ rᵢ mStar rStar`
from a collision `mStar + α * rStar = mᵢ + α * rᵢ` (`rStar ≠ rᵢ`) and returns
`(1 - recoverY mᵢ rᵢ mStar rStar, inp.g0Pow 0)`. -/
@[expose] def fullType1Extract (inp : SDHInput P desc d)
    (mᵢ rᵢ mStar rStar : ZMod (P.G₀.order desc)) :
    ZMod (P.G₀.order desc) × P.G₀.Carrier desc :=
  (1 - recoverY mᵢ rᵢ mStar rStar, inp.g0Pow 0)

/-- Any `(mᵢ, rᵢ, mStar, rStar)` with `recoverY mᵢ rᵢ mStar rStar = α` produces an exact
`IsSDHSolution` via `fullType1Extract`. -/
theorem isSDHSolution_fullType1Extract_of_recoverY_eq (α : ZMod (P.G₀.order desc))
    {mᵢ rᵢ mStar rStar : ZMod (P.G₀.order desc)} (hα : recoverY mᵢ rᵢ mStar rStar = α) :
    IsSDHSolution P desc α (fullType1Extract (SDHInput.setup P desc d α) mᵢ rᵢ mStar rStar) := by
  unfold fullType1Extract
  rw [hα]
  have h1 : α + (1 - α) = 1 := by ring
  exact ⟨by rw [h1]; exact one_ne_zero, by simp [SDHInput.setup, h1]⟩

/-- **Exact algebraic Type-1 extraction**: any collision `mStar + α * rStar = mᵢ + α * rᵢ` with
`rStar ≠ rᵢ` recovers `recoverY mᵢ rᵢ mStar rStar = α` and produces an exact `IsSDHSolution` via
`fullType1Extract`. -/
theorem isSDHSolution_fullType1Extract (α : ZMod (P.G₀.order desc))
    {mᵢ rᵢ mStar rStar : ZMod (P.G₀.order desc)} (hrne : rStar ≠ rᵢ)
    (hcoll : mStar + α * rStar = mᵢ + α * rᵢ) :
    recoverY mᵢ rᵢ mStar rStar = α ∧
      IsSDHSolution P desc α (fullType1Extract (SDHInput.setup P desc d α) mᵢ rᵢ mStar rStar) := by
  have hrel : α * (rᵢ - rStar) = -(mᵢ - mStar) := by linear_combination -hcoll
  have hdiff : rᵢ - rStar ≠ 0 := sub_ne_zero.mpr hrne.symm
  have hα : recoverY mᵢ rᵢ mStar rStar = α := by
    unfold recoverY
    rw [← hrel, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
  exact ⟨hα, isSDHSolution_fullType1Extract_of_recoverY_eq α hα⟩

/-- **Type-1 freshness-to-collision extraction**: any valid fresh Full Boneh–Boyen pair
`(mStar, sStar) ≠ (mᵢ, sᵢ)` colliding in exponent `mStar + α * sStar.salt = mᵢ + α * sᵢ.salt`
against an honest signature `sᵢ = fullSignVal (c • g₀) x α mᵢ sᵢ.salt` (with `c ≠ 0`, for any `α`
including `α = 0`) forces `sStar.salt ≠ sᵢ.salt` and `recoverY mᵢ sᵢ.salt mStar sStar.salt = α`. -/
theorem recoverY_eq_of_fullVerify_collision {α x c : ZMod (P.G₀.order desc)}
    (hc : c ≠ 0) {mᵢ mStar : ZMod (P.G₀.order desc)}
    {sᵢ sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)}
    (hsᵢ : sᵢ = fullSignVal (c • P.G₀.generator desc) x α mᵢ sᵢ.salt)
    (hver : fullVerify (P.pair desc) (c • P.G₀.generator desc) (P.G₁.generator desc)
      (x • P.G₁.generator desc) (α • P.G₁.generator desc) mStar sStar)
    (hnePair : (mStar, sStar) ≠ (mᵢ, sᵢ))
    (hcoll : mStar + α * sStar.salt = mᵢ + α * sᵢ.salt) :
    sStar.salt ≠ sᵢ.salt ∧ recoverY mᵢ sᵢ.salt mStar sStar.salt = α := by
  have hrne : sStar.salt ≠ sᵢ.salt := fun hreq => by
    have hmeq : mStar = mᵢ := by rw [hreq] at hcoll; exact add_right_cancel hcoll
    have hne : x + mStar + α * sStar.salt ≠ 0 := fun h0 =>
      not_fullVerify_of_linear_eq_zero (P.pair desc) _ _
        (pair_smul_g0_ne_zero P desc hc) h0 hver
    have hsEq := eq_fullSignVal_of_fullVerify (P.pair desc) _ _
      (pair_left_nondeg P desc) hne hver
    exact hnePair (Prod.ext hmeq (by rw [hsEq, hsᵢ, hmeq, hreq]))
  exact ⟨hrne, (isSDHSolution_fullType1Extract (P := P) (desc := desc) (d := 0) α hrne hcoll).1⟩

/-- Type-2 SDH extractor via monic polynomial division: given `inp`, committed set `S`, unit scalar
`μ`, known key `y`, and fresh forgery `(mStar, sStar)`, divides `shiftedProdPoly S` by
`X - C (-(mStar + y * sStar.salt))` and extracts the SDH witness. -/
@[expose] noncomputable def fullType2Extract (inp : SDHInput P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ y mStar : ZMod (P.G₀.order desc))
    (sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :
    ZMod (P.G₀.order desc) × P.G₀.Carrier desc :=
  let c := mStar + y * sStar.salt
  let f := shiftedProdPoly S
  (c, (f.eval (-c))⁻¹ •
    (μ⁻¹ • sStar.sig - evalSDHPow inp (f /ₘ (Polynomial.X - Polynomial.C (-c)))))

/-- **Exact algebraic Type-2 extraction**: any valid Full Boneh–Boyen forgery `(mStar, sStar)` with
`mStar + y * sStar.salt ∉ S` under `(simG₀, g₁, g1Tau, y • g₁)` (with `S.card ≤ d`) yields an exact
`IsSDHSolution` via `fullType2Extract`. -/
theorem isSDHSolution_fullType2Extract (α y : ZMod (P.G₀.order desc))
    {S : Finset (ZMod (P.G₀.order desc))} (hS : S.card ≤ d)
    (hnoRoot : ∀ w ∈ S, α + w ≠ 0) {μ : ZMod (P.G₀.order desc)} (hμ : μ ≠ 0)
    {mStar : ZMod (P.G₀.order desc)} {sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)}
    (hfresh : mStar + y * sStar.salt ∉ S)
    (hver : fullVerify (P.pair desc) (simG₀ (SDHInput.setup P desc d α) S μ)
      (P.G₁.generator desc) (SDHInput.setup P desc d α).g1Tau
      (y • P.G₁.generator desc) mStar sStar) :
    IsSDHSolution P desc α
      (fullType2Extract (SDHInput.setup P desc d α) S μ y mStar sStar) := by
  set f := shiftedProdPoly S
  set c := mStar + y * sStar.salt
  have hfdeg : f.natDegree ≤ d := by rwa [natDegree_shiftedProdPoly]
  have hfα : f.eval α ≠ 0 := eval_shiftedProdPoly_ne_zero hnoRoot
  have hrem : f.eval (-c) ≠ 0 := eval_shiftedProdPoly_neg_ne_zero hfresh
  have hscale : μ * f.eval α ≠ 0 := mul_ne_zero hμ hfα
  rw [simG₀_setup α hS μ] at hver
  have hne : α + mStar + y * sStar.salt ≠ 0 := fun h0 =>
    not_fullVerify_of_linear_eq_zero (P.pair desc) _ _
      (pair_smul_g0_ne_zero P desc hscale) h0 hver
  have hsig := congrArg FullSig.sig (eq_fullSignVal_of_fullVerify (P.pair desc) _ _
    (pair_left_nondeg P desc) hne hver)
  have hαc : α + c ≠ 0 := by rwa [← add_assoc]
  have hqev : (f /ₘ (Polynomial.X - Polynomial.C (-c))).eval α * (α + c) =
      f.eval α - f.eval (-c) := by
    have hdiv := congrArg (Polynomial.eval α)
      (Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C (-c)))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add] at hdiv
    linear_combination hdiv
  have hqdeg : (f /ₘ (Polynomial.X - Polynomial.C (-c))).natDegree ≤ d := by
    rw [Polynomial.natDegree_divByMonic f (Polynomial.monic_X_sub_C (-c))]
    omega
  refine ⟨hαc, ?_⟩
  dsimp only [fullType2Extract]
  rw [hsig, fullSignVal, add_assoc]
  change (f.eval (-c))⁻¹ • (μ⁻¹ • ((α + c)⁻¹ • ((μ * f.eval α) • P.G₀.generator desc)) -
      evalSDHPow (SDHInput.setup P desc d α) (f /ₘ (Polynomial.X - Polynomial.C (-c)))) =
    (α + c)⁻¹ • P.G₀.generator desc
  rw [evalSDHPow_setup hqdeg]
  simp only [smul_smul, ← sub_smul]
  congr 1
  apply mul_right_cancel₀ hαc
  apply mul_left_cancel₀ hrem
  calc
    f.eval (-c) * ((f.eval (-c))⁻¹ *
        (μ⁻¹ * ((α + c)⁻¹ * (μ * f.eval α)) -
          (f /ₘ (Polynomial.X - Polynomial.C (-c))).eval α) * (α + c))
      = (f.eval (-c) * (f.eval (-c))⁻¹) * ((μ⁻¹ * μ) * ((α + c)⁻¹ * (α + c)) * f.eval α -
          (f /ₘ (Polynomial.X - Polynomial.C (-c))).eval α * (α + c)) := by ring
    _ = 1 * (1 * 1 * f.eval α - (f.eval α - f.eval (-c))) := by
        rw [mul_inv_cancel₀ hrem, inv_mul_cancel₀ hμ, inv_mul_cancel₀ hαc, hqev]
    _ = f.eval (-c) * ((α + c)⁻¹ * (α + c)) := by
        rw [inv_mul_cancel₀ hαc]
        ring

end SimAndExtraction

end Cslib.Crypto.BonehBoyenSig
