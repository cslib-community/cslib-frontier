/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Models.AIROM
public import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete-to-Asymptotic Functor and Negligible Error-Surface Algebra

This module builds directly on `CslibFrontier.Crypto.Game.Concrete` (`IndistinguishableWithin`,
`SuccWithin`, `WithinQueries`, `WithinTimeAndQueries`) and `CslibFrontier.Crypto.Negligible.Dyadic`
to provide a composable error-surface algebra and one-shot reduction functors lifting concrete
`(t, q, ε)` security bounds to asymptotic `Negligible` / `Game.Indistinguishable` theorems without
repeated `PolynomiallyBounded` and `Negligible` boilerplate.

## Main definitions

* `Cslib.Crypto.Game.PolyTimeAndQueries`: admissibility predicate on `(t, q)` schedules
  `ℕ → ℕ × ℕ` requiring both components to be `PolynomiallyBounded`.
* `Cslib.Crypto.Game.ErrorSurface`: concrete error surfaces `bound : ℕ → Resource → ℝ≥0` certified
  to become `Negligible` along every `PolyResource` schedule, with combinators `.zero`, `.add`,
  `.max`, `.ofNegligible`, `.ofLe`, `.scaleConst`, `.scalePoly`, `.scalePolyNNReal`, `.comp`,
  `.ofPolyNumDivTwoPow`, `.polyDivTwoPow`, `.polyDivTwoPowTQ`, `.birthdaySq`, `.birthdayChoose`,
  `.airomPresample`, and `.airomPresampleTwoPow`.
* `Cslib.Crypto.Game.ConcreteReduction`: bundled single-assumption concrete reduction functor
  lifting `Adv_target ≤ loss * Adv_source + err` directly to `Game.Indistinguishable`.
* `Cslib.Crypto.Game.ConcreteTwoReduction`: bundled two-assumption concrete reduction functor
  lifting `Adv_target ≤ loss₁ * Adv₁ + loss₂ * Adv₂ + err` directly to `Game.Indistinguishable`.

## Main results

* `Cslib.Crypto.Game.IndistinguishableWithin.toAsymptotic`,
  `Cslib.Crypto.Game.IndistinguishableWithin.toAsymptotic_real`,
  `Cslib.Crypto.Game.IndistinguishableWithin.toAsymptotic_polyDivTwoPow`,
  `Cslib.Crypto.Game.IndistinguishableWithin.toAsymptotic_birthday`,
  `Cslib.Crypto.Game.IndistinguishableWithin.toAsymptotic_birthdayChoose`: one-shot asymptotic
  lifts for `IndistinguishableWithin`.
* `Cslib.Crypto.Game.SuccWithin.toAsymptotic`, `Cslib.Crypto.Game.SuccWithin.toAsymptotic_real`,
  `Cslib.Crypto.Game.SuccWithin.toAsymptotic_queryBounded`,
  `Cslib.Crypto.Game.SuccWithin.toAsymptotic_timeAndQueryBounded`: one-shot asymptotic lifts for
  `SuccWithin`.
* `Cslib.Crypto.Game.ConcreteReduction.toIndistinguishable`,
  `Cslib.Crypto.Game.ConcreteReduction.toIndistinguishable_queryBounded`,
  `Cslib.Crypto.Game.ConcreteReduction.toIndistinguishable_timeAndQueryBounded`,
  `Cslib.Crypto.Game.ConcreteTwoReduction.toIndistinguishable`,
  `Cslib.Crypto.Game.ConcreteTwoReduction.toIndistinguishable_queryBounded`,
  `Cslib.Crypto.Game.ConcreteTwoReduction.toIndistinguishable_timeAndQueryBounded`: functorial
  concrete-to-asymptotic reduction transfer.
* `Cslib.Crypto.Game.Indistinguishable.of_concretePolyReduction_queryBounded`,
  `Cslib.Crypto.Game.Indistinguishable.of_concretePolyReduction_timeAndQueryBounded`,
  `Cslib.Crypto.Game.Indistinguishable.of_concreteTwoPolyReduction_queryBounded`: direct lifts of
  `c * Q^d * Adv_source + num / 2^(a * n + b)` bounds.
* `Cslib.Crypto.Game.negligible_airom_roPreimage`, `Cslib.Crypto.Game.negligible_airom_roInvert`,
  `Cslib.Crypto.Game.negligible_airom_distinguish`: asymptotic `Negligible` lifts for `AI-ROM`
  preimage search, OWF inversion, and distinguishing games under polynomially bounded `(S, T)`.

## References

This error-surface algebra and functorial concrete-to-asymptotic lifting layer is original
infrastructure built over `CslibFrontier.Crypto.Game.Concrete` and
`CslibFrontier.Crypto.Models.AIROM`.
-/

public section

namespace Cslib.Crypto.Game

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Polynomial `(t, q)` resource schedules -/

/-- A joint `(time, queries)` schedule `r : ℕ → ℕ × ℕ` is polynomially bounded when both its time
coordinate and its query coordinate are `PolynomiallyBounded`. -/
def PolyTimeAndQueries (r : ℕ → ℕ × ℕ) : Prop :=
  PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2)

/-- Unfolding characterization of `PolyTimeAndQueries`. -/
theorem polyTimeAndQueries_iff {r : ℕ → ℕ × ℕ} :
    PolyTimeAndQueries r ↔
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2) :=
  Iff.rfl

/-- Construct `PolyTimeAndQueries` from componentwise `PolynomiallyBounded` witnesses. -/
theorem PolyTimeAndQueries.mk {r : ℕ → ℕ × ℕ}
    (hT : PolynomiallyBounded (fun n => (r n).1))
    (hQ : PolynomiallyBounded (fun n => (r n).2)) :
    PolyTimeAndQueries r :=
  ⟨hT, hQ⟩

/-- The time coordinate of a `PolyTimeAndQueries` schedule is polynomially bounded. -/
theorem PolyTimeAndQueries.fst {r : ℕ → ℕ × ℕ} (h : PolyTimeAndQueries r) :
    PolynomiallyBounded (fun n => (r n).1) :=
  h.1

/-- The query coordinate of a `PolyTimeAndQueries` schedule is polynomially bounded. -/
theorem PolyTimeAndQueries.snd {r : ℕ → ℕ × ℕ} (h : PolyTimeAndQueries r) :
    PolynomiallyBounded (fun n => (r n).2) :=
  h.2

/-- Every `IsOraclePPT` adversary admits a global `PolyTimeAndQueries` schedule certifying
`WithinTimeAndQueries`. -/
private theorem exists_polyTimeAndQueries_of_isOraclePPT {Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {adversary : ℕ → List Bool → FunctionOracleComp Operation β}
    (hadversary : IsOraclePPT output adversary) :
    ∃ r : ℕ → ℕ × ℕ, PolyTimeAndQueries r ∧
      ∀ n, WithinTimeAndQueries output n (r n) adversary := by
  obtain ⟨T₀, Q₀, hT₀, hQ₀, hcomp, hqueries⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hadversary
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  obtain ⟨cq, dq, hleq⟩ := hQ₀.exists_le
  let T : ℕ → ℕ := fun n => ct * (n + 1) ^ dt
  let Q : ℕ → ℕ := fun n => cq * (n + 1) ^ dq
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const ct).mul ((PolynomiallyBounded.id.add (.const 1)).pow dt)
  have hQ : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const cq).mul ((PolynomiallyBounded.id.add (.const 1)).pow dq)
  refine ⟨fun n => (T n, Q n), ⟨hT, hQ⟩, fun n => ?_⟩
  refine ⟨withinOracleTime_iff.mpr ⟨T₀, ?_, hcomp⟩, ?_⟩
  · simpa [T] using hlet (n, 0)
  · exact (hqueries n []).mono (by simpa [Q] using hleq (n, 0))

/-- Every `IsOraclePPT` adversary admits a global `PolynomiallyBounded` query schedule certifying
`WithinQueries`. -/
private theorem exists_polyQueries_of_isOraclePPT {Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {adversary : ℕ → List Bool → FunctionOracleComp Operation β}
    (hadversary : IsOraclePPT output adversary) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, WithinQueries n (Q n) adversary :=
  let ⟨r, hr, hw⟩ := exists_polyTimeAndQueries_of_isOraclePPT hadversary
  ⟨fun n => (r n).2, hr.snd, fun n => (hw n).2⟩

/-! ### Composable Negligible Concrete Error-Surface Algebra -/

/-- A concrete error surface `bound : ℕ → Resource → ℝ≥0` certified to become `Negligible` along
every schedule satisfying `PolyResource`. -/
structure ErrorSurface {Resource : Type*} (PolyResource : (ℕ → Resource) → Prop) where
  /-- Concrete nonnegative error bound at security parameter `n` and resource budget `r`. -/
  bound : ℕ → Resource → ℝ≥0
  /-- Evaluating `bound` along any schedule in `PolyResource` is negligible. -/
  negligible : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => bound n (r n))

namespace ErrorSurface

variable {Resource Resource' : Type*}
  {PolyResource : (ℕ → Resource) → Prop} {PolyResource' : (ℕ → Resource') → Prop}

/-- Zero concrete error surface. -/
@[expose] def zero : ErrorSurface PolyResource where
  bound _ _ := 0
  negligible _ _ := negligible_zero

instance : Zero (ErrorSurface PolyResource) := ⟨zero⟩

/-- Evaluation equation for `ErrorSurface.zero`. -/
@[simp, scoped grind =]
theorem zero_bound (n : ℕ) (r : Resource) :
    (zero (PolyResource := PolyResource)).bound n r = 0 := rfl

/-- Evaluation equation for `0 : ErrorSurface PolyResource`. -/
@[simp, scoped grind =]
theorem zero_inst_bound (n : ℕ) (r : Resource) :
    ((0 : ErrorSurface PolyResource).bound n r) = 0 := rfl

/-- Pointwise sum of two concrete error surfaces. -/
@[expose] def add (e₁ e₂ : ErrorSurface PolyResource) : ErrorSurface PolyResource where
  bound n r := e₁.bound n r + e₂.bound n r
  negligible r hr := (e₁.negligible r hr).add (e₂.negligible r hr)

instance : Add (ErrorSurface PolyResource) := ⟨add⟩

/-- Evaluation equation for `ErrorSurface.add`. -/
@[simp, scoped grind =]
theorem add_bound (e₁ e₂ : ErrorSurface PolyResource) (n : ℕ) (r : Resource) :
    (e₁.add e₂).bound n r = e₁.bound n r + e₂.bound n r := rfl

/-- Evaluation equation for `e₁ + e₂` on `ErrorSurface`. -/
@[simp, scoped grind =]
theorem add_inst_bound (e₁ e₂ : ErrorSurface PolyResource) (n : ℕ) (r : Resource) :
    (e₁ + e₂).bound n r = e₁.bound n r + e₂.bound n r := rfl

/-- Pointwise maximum of two concrete error surfaces. -/
@[expose] def max (e₁ e₂ : ErrorSurface PolyResource) : ErrorSurface PolyResource where
  bound n r := Max.max (e₁.bound n r) (e₂.bound n r)
  negligible r hr := (e₁.negligible r hr).max (e₂.negligible r hr)

/-- Evaluation equation for `ErrorSurface.max`. -/
@[simp, scoped grind =]
theorem max_bound (e₁ e₂ : ErrorSurface PolyResource) (n : ℕ) (r : Resource) :
    (e₁.max e₂).bound n r = Max.max (e₁.bound n r) (e₂.bound n r) := rfl

/-- Lift a resource-independent `Negligible` function into an `ErrorSurface`. -/
@[expose] def ofNegligible (ε : ℕ → ℝ≥0) (hε : Negligible ε) : ErrorSurface PolyResource where
  bound n _ := ε n
  negligible _ _ := hε

/-- Evaluation equation for `ErrorSurface.ofNegligible`. -/
@[simp, scoped grind =]
theorem ofNegligible_bound (ε : ℕ → ℝ≥0) (hε : Negligible ε) (n : ℕ) (r : Resource) :
    (ofNegligible (PolyResource := PolyResource) ε hε).bound n r = ε n := rfl

/-- Any concrete bound dominated pointwise by an `ErrorSurface` is itself an `ErrorSurface`. -/
@[expose] def ofLe (f : ℕ → Resource → ℝ≥0) (e : ErrorSurface PolyResource)
    (hle : ∀ n r, f n r ≤ e.bound n r) : ErrorSurface PolyResource where
  bound := f
  negligible r hr := negligible_of_le (e.negligible r hr) fun n => hle n (r n)

/-- Evaluation equation for `ErrorSurface.ofLe`. -/
@[simp, scoped grind =]
theorem ofLe_bound (f : ℕ → Resource → ℝ≥0) (e : ErrorSurface PolyResource)
    (hle : ∀ n r, f n r ≤ e.bound n r) (n : ℕ) (r : Resource) :
    (ofLe f e hle).bound n r = f n r := rfl

/-- Scale an `ErrorSurface` by a nonnegative real constant. -/
@[expose] def scaleConst (c : ℝ≥0) (e : ErrorSurface PolyResource) : ErrorSurface PolyResource where
  bound n r := c * e.bound n r
  negligible r hr := (e.negligible r hr).const_mul c

/-- Evaluation equation for `ErrorSurface.scaleConst`. -/
@[simp, scoped grind =]
theorem scaleConst_bound (c : ℝ≥0) (e : ErrorSurface PolyResource) (n : ℕ) (r : Resource) :
    (e.scaleConst c).bound n r = c * e.bound n r := rfl

/-- Scale an `ErrorSurface` by a natural factor that is `PolynomiallyBounded` along every
`PolyResource` schedule. -/
@[expose] def scalePoly (p : ℕ → Resource → ℕ)
    (hp : ∀ r, PolyResource r → PolynomiallyBounded (fun n => p n (r n)))
    (e : ErrorSurface PolyResource) : ErrorSurface PolyResource where
  bound n r := (p n r : ℝ≥0) * e.bound n r
  negligible r hr := (e.negligible r hr).polynomiallyBounded_mul (hp r hr)

/-- Evaluation equation for `ErrorSurface.scalePoly`. -/
@[simp, scoped grind =]
theorem scalePoly_bound (p : ℕ → Resource → ℕ)
    (hp : ∀ r, PolyResource r → PolynomiallyBounded (fun n => p n (r n)))
    (e : ErrorSurface PolyResource) (n : ℕ) (r : Resource) :
    (e.scalePoly p hp).bound n r = (p n r : ℝ≥0) * e.bound n r := rfl

/-- Scale an `ErrorSurface` by an `ℝ≥0` factor that is `PolynomiallyBoundedNNReal` along every
`PolyResource` schedule. -/
@[expose] def scalePolyNNReal (p : ℕ → Resource → ℝ≥0)
    (hp : ∀ r, PolyResource r → PolynomiallyBoundedNNReal (fun n => p n (r n)))
    (e : ErrorSurface PolyResource) : ErrorSurface PolyResource where
  bound n r := p n r * e.bound n r
  negligible r hr := (e.negligible r hr).polynomiallyBoundedNNReal_mul (hp r hr)

/-- Evaluation equation for `ErrorSurface.scalePolyNNReal`. -/
@[simp, scoped grind =]
theorem scalePolyNNReal_bound (p : ℕ → Resource → ℝ≥0)
    (hp : ∀ r, PolyResource r → PolynomiallyBoundedNNReal (fun n => p n (r n)))
    (e : ErrorSurface PolyResource) (n : ℕ) (r : Resource) :
    (e.scalePolyNNReal p hp).bound n r = p n r * e.bound n r := rfl

/-- Pull an `ErrorSurface` back along a resource map preserving polynomial schedules. -/
@[expose] def comp (mapRes : ℕ → Resource' → Resource)
    (hmap : ∀ r, PolyResource' r → PolyResource (fun n => mapRes n (r n)))
    (e : ErrorSurface PolyResource) : ErrorSurface PolyResource' where
  bound n r := e.bound n (mapRes n r)
  negligible r hr := e.negligible (fun n => mapRes n (r n)) (hmap r hr)

/-- Evaluation equation for `ErrorSurface.comp`. -/
@[simp, scoped grind =]
theorem comp_bound (mapRes : ℕ → Resource' → Resource)
    (hmap : ∀ r, PolyResource' r → PolyResource (fun n => mapRes n (r n)))
    (e : ErrorSurface PolyResource) (n : ℕ) (r : Resource') :
    (e.comp mapRes hmap).bound n r = e.bound n (mapRes n r) := rfl

/-- Dyadic error surface `(num n r : ℝ≥0) / 2 ^ (a * n + b)` for any numerator polynomially bounded
along `PolyResource` and any `0 < a`. -/
@[expose] noncomputable def ofPolyNumDivTwoPow (num : ℕ → Resource → ℕ)
    (hnum : ∀ r, PolyResource r → PolynomiallyBounded (fun n => num n (r n)))
    (a b : ℕ) (ha : 0 < a) : ErrorSurface PolyResource where
  bound n r := (num n r : ℝ≥0) / (2 : ℝ≥0) ^ (a * n + b)
  negligible r hr := by
    have hpoly : PolynomiallyBounded (fun n => num n (r n)) := hnum r hr
    have hden : Negligible (fun n => ((2 : ℝ≥0) ^ (a * n + b))⁻¹) :=
      negligible_inv_two_pow_comp_of_le fun n => by nlinarith
    exact Negligible.polynomiallyBounded_div hpoly hden

/-- Evaluation equation for `ErrorSurface.ofPolyNumDivTwoPow`. -/
@[simp, scoped grind =]
theorem ofPolyNumDivTwoPow_bound (num : ℕ → Resource → ℕ)
    (hnum : ∀ r, PolyResource r → PolynomiallyBounded (fun n => num n (r n)))
    (a b : ℕ) (ha : 0 < a) (n : ℕ) (r : Resource) :
    (ofPolyNumDivTwoPow num hnum a b ha).bound n r = (num n r : ℝ≥0) / (2 : ℝ≥0) ^ (a * n + b) :=
  rfl

/-- Standard query-polynomial over dyadic denominator error surface:
`(c : ℝ≥0) * (q : ℝ≥0) ^ d / 2 ^ (a * n + b)` with `0 < a`. -/
@[expose] noncomputable def polyDivTwoPow (c d a b : ℕ) (ha : 0 < a) :
    ErrorSurface PolynomiallyBounded where
  bound n q := (c : ℝ≥0) * (q : ℝ≥0) ^ d / (2 : ℝ≥0) ^ (a * n + b)
  negligible Q hQ := by
    have hnum : PolynomiallyBounded (fun n => c * Q n ^ d) :=
      (PolynomiallyBounded.const c).mul (hQ.pow d)
    have hden : Negligible (fun n => ((2 : ℝ≥0) ^ (a * n + b))⁻¹) :=
      negligible_inv_two_pow_comp_of_le fun n => by nlinarith
    simpa only [Nat.cast_mul, Nat.cast_pow] using Negligible.polynomiallyBounded_div hnum hden

/-- Evaluation equation for `ErrorSurface.polyDivTwoPow`. -/
@[simp, scoped grind =]
theorem polyDivTwoPow_bound (c d a b : ℕ) (ha : 0 < a) (n q : ℕ) :
    (polyDivTwoPow c d a b ha).bound n q = (c : ℝ≥0) * (q : ℝ≥0) ^ d / (2 : ℝ≥0) ^ (a * n + b) :=
  rfl

/-- Standard `(t, q)` polynomial over dyadic denominator error surface:
`(c : ℝ≥0) * (t : ℝ≥0) ^ dt * (q : ℝ≥0) ^ dq / 2 ^ (a * n + b)` with `0 < a`. -/
@[expose] noncomputable def polyDivTwoPowTQ (c dt dq a b : ℕ) (ha : 0 < a) :
    ErrorSurface PolyTimeAndQueries where
  bound n r := (c : ℝ≥0) * (r.1 : ℝ≥0) ^ dt * (r.2 : ℝ≥0) ^ dq / (2 : ℝ≥0) ^ (a * n + b)
  negligible r hr := by
    have hnum : PolynomiallyBounded (fun n => c * (r n).1 ^ dt * (r n).2 ^ dq) :=
      ((PolynomiallyBounded.const c).mul (hr.fst.pow dt)).mul (hr.snd.pow dq)
    have hden : Negligible (fun n => ((2 : ℝ≥0) ^ (a * n + b))⁻¹) :=
      negligible_inv_two_pow_comp_of_le fun n => by nlinarith
    simpa only [Nat.cast_mul, Nat.cast_pow] using Negligible.polynomiallyBounded_div hnum hden

/-- Evaluation equation for `ErrorSurface.polyDivTwoPowTQ`. -/
@[simp, scoped grind =]
theorem polyDivTwoPowTQ_bound (c dt dq a b : ℕ) (ha : 0 < a) (n : ℕ) (r : ℕ × ℕ) :
    (polyDivTwoPowTQ c dt dq a b ha).bound n r =
      (c : ℝ≥0) * (r.1 : ℝ≥0) ^ dt * (r.2 : ℝ≥0) ^ dq / (2 : ℝ≥0) ^ (a * n + b) := rfl

/-- Standard quadratic birthday error surface `q ^ 2 / 2 ^ n`. -/
@[expose] noncomputable def birthdaySq : ErrorSurface PolynomiallyBounded where
  bound n q := (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n
  negligible Q hQ := by
    simpa only [Nat.cast_pow] using (hQ.pow 2).negligible_div_two_pow

/-- Evaluation equation for `ErrorSurface.birthdaySq`. -/
@[simp, scoped grind =]
theorem birthdaySq_bound (n q : ℕ) :
    birthdaySq.bound n q = (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n := rfl

/-- Tight birthday error surface `(q * (q - 1) : ℕ) / 2 ^ (n + 1)`. -/
@[expose] noncomputable def birthdayChoose : ErrorSurface PolynomiallyBounded where
  bound n q := ((q * (q - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)
  negligible Q hQ := by
    obtain ⟨d, hd⟩ := hQ.pow 2
    have hnum : PolynomiallyBounded (fun n => Q n * (Q n - 1)) :=
      ⟨d, hd.mono fun n hn => le_trans
        (by dsimp only; rw [sq]; exact Nat.mul_le_mul_left (Q n) (Nat.sub_le (Q n) 1)) hn⟩
    have hden : Negligible (fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
      negligible_inv_two_pow_comp_of_le fun n => Nat.le_succ n
    exact Negligible.polynomiallyBounded_div hnum hden

/-- Evaluation equation for `ErrorSurface.birthdayChoose`. -/
@[simp, scoped grind =]
theorem birthdayChoose_bound (n q : ℕ) :
    birthdayChoose.bound n q = ((q * (q - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1) := rfl

/-- `AI-ROM` presampling error surface `c * ((S + γ n) * T / P n) + (2 ^ γ n)⁻¹` on `(S, T)`
schedules when `γ` is both polynomially upper- and lower-bounded and `P` is superpolynomial
(`Negligible (fun n => (P n : ℝ≥0)⁻¹)`). -/
@[expose] noncomputable def airomPresample (c : ℝ≥0) (γ P : ℕ → ℕ)
    (hγ_up : PolynomiallyBounded γ) (hγ_lo : PolynomiallyLowerBounded γ)
    (hP : Negligible (fun n => ((P n : ℝ≥0))⁻¹)) : ErrorSurface PolyTimeAndQueries where
  bound n r := c * ((((r.1 + γ n) * r.2 : ℕ) : ℝ≥0) / (P n : ℝ≥0)) + ((2 : ℝ≥0) ^ γ n)⁻¹
  negligible r hr := by
    have hnum : PolynomiallyBounded (fun n => ((r n).1 + γ n) * (r n).2) :=
      (hr.fst.add hγ_up).mul hr.snd
    have hterm1 :
        Negligible (fun n => c * ((((r n).1 + γ n) * (r n).2 : ℕ) : ℝ≥0) / (P n : ℝ≥0)) := by
      simpa only [mul_div_assoc] using (Negligible.polynomiallyBounded_div hnum hP).const_mul c
    have hterm1' :
        Negligible (fun n => c * (((((r n).1 + γ n) * (r n).2 : ℕ) : ℝ≥0) / (P n : ℝ≥0))) := by
      simpa only [← mul_div_assoc] using hterm1
    have hterm2 : Negligible (fun n => ((2 : ℝ≥0) ^ γ n)⁻¹) :=
      negligible_inv_two_pow.comp_polynomiallyLowerBounded hγ_lo
    exact hterm1'.add hterm2

/-- Evaluation equation for `ErrorSurface.airomPresample`. -/
@[simp, scoped grind =]
theorem airomPresample_bound (c : ℝ≥0) (γ P : ℕ → ℕ)
    (hγ_up : PolynomiallyBounded γ) (hγ_lo : PolynomiallyLowerBounded γ)
    (hP : Negligible (fun n => ((P n : ℝ≥0))⁻¹)) (n : ℕ) (r : ℕ × ℕ) :
    (airomPresample c γ P hγ_up hγ_lo hP).bound n r =
      c * ((((r.1 + γ n) * r.2 : ℕ) : ℝ≥0) / (P n : ℝ≥0)) + ((2 : ℝ≥0) ^ γ n)⁻¹ := rfl

/-- Dyadic specialization of `ErrorSurface.airomPresample` with `γ n = n` and `P n = 2 ^ (a * n)`
(`0 < a`). -/
@[expose] noncomputable def airomPresampleTwoPow (c : ℝ≥0) (a : ℕ) (ha : 0 < a) :
    ErrorSurface PolyTimeAndQueries :=
  airomPresample c (fun n => n) (fun n => 2 ^ (a * n)) PolynomiallyBounded.id
    PolynomiallyLowerBounded.id (by
      have h : Negligible (fun n => ((2 : ℝ≥0) ^ (a * n))⁻¹) :=
        negligible_inv_two_pow_comp_of_le fun n => by nlinarith
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)

/-- Evaluation equation for `ErrorSurface.airomPresampleTwoPow`. -/
@[simp, scoped grind =]
theorem airomPresampleTwoPow_bound (c : ℝ≥0) (a : ℕ) (ha : 0 < a) (n : ℕ) (r : ℕ × ℕ) :
    (airomPresampleTwoPow c a ha).bound n r =
      c * ((((r.1 + n) * r.2 : ℕ) : ℝ≥0) / ((2 ^ (a * n) : ℕ) : ℝ≥0)) + ((2 : ℝ≥0) ^ n)⁻¹ := rfl

end ErrorSurface

/-! ### One-Shot Asymptotic Lifts for `IndistinguishableWithin` and `SuccWithin` -/

namespace IndistinguishableWithin

/-- Lift `IndistinguishableWithin` directly to asymptotic `Game.Indistinguishable` using a
certified `ErrorSurface`. -/
theorem toAsymptotic {Adversary Resource : Type*}
    {game1 game2 : Adversary → ℕ → Game}
    {Within : ℕ → Resource → Adversary → Prop}
    {Admissible : Adversary → Prop}
    {PolyResource : (ℕ → Resource) → Prop}
    (e : ErrorSurface PolyResource)
    (h : IndistinguishableWithin game1 game2 Within e.bound)
    (hsched : ∀ adversary, Admissible adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary) :
    Indistinguishable game1 game2 Admissible :=
  h.indistinguishable PolyResource hsched e.negligible

/-- Real-valued one-shot asymptotic lift using an `ErrorSurface`. -/
theorem toAsymptotic_real {Adversary Resource : Type*}
    {game1 game2 : Adversary → ℕ → Game}
    {Within : ℕ → Resource → Adversary → Prop}
    {Admissible : Adversary → Prop}
    {PolyResource : (ℕ → Resource) → Prop}
    (e : ErrorSurface PolyResource)
    (hbound : ∀ n r adversary, Within n r adversary →
      (advantage (game1 adversary n) (game2 adversary n) : ℝ) ≤ (e.bound n r : ℝ))
    (hsched : ∀ adversary, Admissible adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary) :
    Indistinguishable game1 game2 Admissible :=
  toAsymptotic e (fun n r adv hw => NNReal.coe_le_coe.mp (hbound n r adv hw)) hsched

/-- Lift a `WithinQueries` concrete bound with a certified `ErrorSurface` directly to asymptotic
`IsOraclePPT` indistinguishability. -/
theorem toAsymptotic_queryBounded {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    (e : ErrorSurface PolynomiallyBounded)
    (h : IndistinguishableWithin game1 game2 WithinQueries e.bound) :
    Indistinguishable game1 game2 (IsOraclePPT output) :=
  Indistinguishable.of_queryBounded e.bound h e.negligible

/-- Lift a `WithinTimeAndQueries` concrete bound with a certified `ErrorSurface` directly to
asymptotic `IsOraclePPT` indistinguishability. -/
theorem toAsymptotic_timeAndQueryBounded {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    (e : ErrorSurface PolyTimeAndQueries)
    (h : IndistinguishableWithin game1 game2 (WithinTimeAndQueries output) e.bound) :
    Indistinguishable game1 game2 (IsOraclePPT output) :=
  Indistinguishable.of_timeAndQueryBounded e.bound h fun T Q hT hQ =>
    e.negligible (fun n => (T n, Q n)) ⟨hT, hQ⟩

/-- Lift a `WithinQueries` concrete bound `(c : ℝ≥0) * q ^ d / 2 ^ (a * n + b)` (`0 < a`)
directly to asymptotic `IsOraclePPT` indistinguishability. -/
theorem toAsymptotic_polyDivTwoPow {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    (c d a b : ℕ) (ha : 0 < a)
    (h : IndistinguishableWithin game1 game2 WithinQueries
      (fun n q => (c : ℝ≥0) * (q : ℝ≥0) ^ d / (2 : ℝ≥0) ^ (a * n + b))) :
    Indistinguishable game1 game2 (IsOraclePPT output) :=
  Indistinguishable.of_queryBounded _ h (ErrorSurface.polyDivTwoPow c d a b ha).negligible

/-- Lift a `WithinQueries` concrete birthday bound `q ^ 2 / 2 ^ n` directly to asymptotic
`IsOraclePPT` indistinguishability. -/
theorem toAsymptotic_birthday {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    (h : IndistinguishableWithin game1 game2 WithinQueries
      (fun n q => (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n)) :
    Indistinguishable game1 game2 (IsOraclePPT output) :=
  Indistinguishable.of_queryBounded _ h ErrorSurface.birthdaySq.negligible

/-- Lift a `WithinQueries` tight concrete birthday bound `(q * (q - 1) : ℕ) / 2 ^ (n + 1)`
directly to asymptotic `IsOraclePPT` indistinguishability. -/
theorem toAsymptotic_birthdayChoose {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game1 game2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    (h : IndistinguishableWithin game1 game2 WithinQueries
      (fun n q => ((q * (q - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1))) :
    Indistinguishable game1 game2 (IsOraclePPT output) :=
  Indistinguishable.of_queryBounded _ h ErrorSurface.birthdayChoose.negligible

end IndistinguishableWithin

namespace SuccWithin

/-- Lift `SuccWithin` directly to asymptotic indistinguishability from `PMF.pure false` using a
certified `ErrorSurface`. -/
theorem toAsymptotic {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game}
    {Within : ℕ → Resource → Adversary → Prop}
    {Admissible : Adversary → Prop}
    {PolyResource : (ℕ → Resource) → Prop}
    (e : ErrorSurface PolyResource)
    (h : SuccWithin game Within e.bound)
    (hsched : ∀ adversary, Admissible adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary) :
    Indistinguishable game (fun _ _ => PMF.pure false) Admissible :=
  ((indistinguishableWithin_pure_false_iff game Within e.bound).mpr h).toAsymptotic e hsched

/-- Real-valued one-shot asymptotic lift for one-sided search/forgery games using an
`ErrorSurface`. -/
theorem toAsymptotic_real {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game}
    {Within : ℕ → Resource → Adversary → Prop}
    {Admissible : Adversary → Prop}
    {PolyResource : (ℕ → Resource) → Prop}
    (e : ErrorSurface PolyResource)
    (hbound : ∀ n r adversary, Within n r adversary →
      (succProbability (game adversary n) : ℝ) ≤ (e.bound n r : ℝ))
    (hsched : ∀ adversary, Admissible adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary) :
    Indistinguishable game (fun _ _ => PMF.pure false) Admissible :=
  toAsymptotic e (fun n r adv hw => NNReal.coe_le_coe.mp (hbound n r adv hw)) hsched

/-- One-shot query-bounded lift for `SuccWithin` against `IsOraclePPT`. -/
theorem toAsymptotic_queryBounded {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {ε : ℕ → ℕ → ℝ≥0}
    (h : SuccWithin game WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    Indistinguishable game (fun _ _ => PMF.pure false) (IsOraclePPT output) :=
  Indistinguishable.of_succProbability_queryBounded ε h hneg

/-- One-shot `(t, q)`-bounded lift for `SuccWithin` against `IsOraclePPT`. -/
theorem toAsymptotic_timeAndQueryBounded {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {game : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : SuccWithin game (WithinTimeAndQueries output) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    Indistinguishable game (fun _ _ => PMF.pure false) (IsOraclePPT output) :=
  Indistinguishable.of_timeAndQueryBounded ε
    ((indistinguishableWithin_pure_false_iff game (WithinTimeAndQueries output) ε).mpr h) hneg

end SuccWithin

/-! ### Concrete Reduction Functors (`ConcreteReduction` and `ConcreteTwoReduction`) -/

/-- A bundled single-assumption concrete reduction from `(target1, target2)` to `(source1, source2)`
with polynomial multiplicative loss `loss` and negligible error surface `err`. -/
structure ConcreteReduction {SourceAdversary TargetAdversary TargetResource : Type*}
    (source1 source2 : SourceAdversary → ℕ → Game)
    (target1 target2 : TargetAdversary → ℕ → Game)
    (SourceAdmissible : SourceAdversary → Prop)
    (TargetAdmissible : TargetAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → TargetAdversary → Prop)
    (PolyTarget : (ℕ → TargetResource) → Prop) where
  /-- Explicit reduction transforming a target adversary into a source adversary. -/
  reduce : TargetAdversary → SourceAdversary
  /-- The reduction preserves admissibility. -/
  admissible : ∀ adv, TargetAdmissible adv → SourceAdmissible (reduce adv)
  /-- Concrete multiplicative loss factor. -/
  loss : ℕ → TargetResource → ℝ≥0
  /-- `loss` is polynomially bounded along every schedule in `PolyTarget`. -/
  lossPoly : ∀ r, PolyTarget r → PolynomiallyBoundedNNReal (fun n => loss n (r n))
  /-- Concrete negligible additive error surface. -/
  err : ErrorSurface PolyTarget
  /-- Concrete pointwise advantage bound for every adversary within budget `r` at parameter `n`. -/
  bound : ∀ n r adv, TargetWithin n r adv →
    advantage (target1 adv n) (target2 adv n) ≤
      loss n r * advantage (source1 (reduce adv) n) (source2 (reduce adv) n) + err.bound n r

namespace ConcreteReduction

/-- Construct a `ConcreteReduction` from a real-valued advantage inequality. -/
@[expose] def ofReal {SourceAdversary TargetAdversary TargetResource : Type*}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : TargetAdversary → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    {TargetAdmissible : TargetAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → TargetAdversary → Prop}
    {PolyTarget : (ℕ → TargetResource) → Prop}
    (reduce : TargetAdversary → SourceAdversary)
    (admissible : ∀ adv, TargetAdmissible adv → SourceAdmissible (reduce adv))
    (loss : ℕ → TargetResource → ℝ≥0)
    (lossPoly : ∀ r, PolyTarget r → PolynomiallyBoundedNNReal (fun n => loss n (r n)))
    (err : ErrorSurface PolyTarget)
    (bound : ∀ n r adv, TargetWithin n r adv →
      (advantage (target1 adv n) (target2 adv n) : ℝ) ≤
        (loss n r : ℝ) * (advantage (source1 (reduce adv) n) (source2 (reduce adv) n) : ℝ) +
          (err.bound n r : ℝ)) :
    ConcreteReduction source1 source2 target1 target2 SourceAdmissible TargetAdmissible
      TargetWithin PolyTarget where
  reduce := reduce
  admissible := admissible
  loss := loss
  lossPoly := lossPoly
  err := err
  bound n r adv hw := by
    exact_mod_cast bound n r adv hw

/-- Functorial lift of a `ConcreteReduction` to asymptotic `Game.Indistinguishable`. -/
theorem toIndistinguishable {SourceAdversary TargetAdversary TargetResource : Type*}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : TargetAdversary → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    {TargetAdmissible : TargetAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → TargetAdversary → Prop}
    {PolyTarget : (ℕ → TargetResource) → Prop}
    (R : ConcreteReduction source1 source2 target1 target2 SourceAdmissible TargetAdmissible
      TargetWithin PolyTarget)
    (hsource : Indistinguishable source1 source2 SourceAdmissible)
    (hsched : ∀ adv, TargetAdmissible adv →
      ∃ r : ℕ → TargetResource, PolyTarget r ∧ ∀ᶠ n in Filter.atTop, TargetWithin n (r n) adv) :
    Indistinguishable target1 target2 TargetAdmissible := by
  intro adv hadv
  obtain ⟨r, hr, hwithin⟩ := hsched adv hadv
  have hsrc := hsource (R.reduce adv) (R.admissible adv hadv)
  have hloss := R.lossPoly r hr
  have herr := R.err.negligible r hr
  exact negligible_of_eventually_le ((hsrc.polynomiallyBoundedNNReal_mul hloss).add herr)
    (hwithin.mono fun n hn => R.bound n (r n) adv hn)

/-- Lift a query-bounded `ConcreteReduction` directly to asymptotic `IsOraclePPT` security. -/
theorem toIndistinguishable_queryBounded {SourceAdversary Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    (R : ConcreteReduction source1 source2 target1 target2 SourceAdmissible (IsOraclePPT output)
      WithinQueries PolynomiallyBounded)
    (hsource : Indistinguishable source1 source2 SourceAdmissible) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  R.toIndistinguishable hsource fun _ hadv =>
    let ⟨Q, hQ, hw⟩ := exists_polyQueries_of_isOraclePPT hadv
    ⟨Q, hQ, Filter.Eventually.of_forall hw⟩

/-- Lift a `(t, q)`-bounded `ConcreteReduction` directly to asymptotic `IsOraclePPT` security. -/
theorem toIndistinguishable_timeAndQueryBounded {SourceAdversary Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    (R : ConcreteReduction source1 source2 target1 target2 SourceAdmissible (IsOraclePPT output)
      (WithinTimeAndQueries output) PolyTimeAndQueries)
    (hsource : Indistinguishable source1 source2 SourceAdmissible) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  R.toIndistinguishable hsource fun _ hadv =>
    let ⟨r, hr, hw⟩ := exists_polyTimeAndQueries_of_isOraclePPT hadv
    ⟨r, hr, Filter.Eventually.of_forall hw⟩

end ConcreteReduction

/-- A bundled two-assumption concrete reduction from `(target1, target2)` to two source game pairs
with polynomial losses `loss₁, loss₂` and negligible error surface `err`. -/
structure ConcreteTwoReduction {SourceAdversary₁ SourceAdversary₂ TargetAdversary
    TargetResource : Type*}
    (source1₁ source2₁ : SourceAdversary₁ → ℕ → Game)
    (source1₂ source2₂ : SourceAdversary₂ → ℕ → Game)
    (target1 target2 : TargetAdversary → ℕ → Game)
    (SourceAdmissible₁ : SourceAdversary₁ → Prop)
    (SourceAdmissible₂ : SourceAdversary₂ → Prop)
    (TargetAdmissible : TargetAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → TargetAdversary → Prop)
    (PolyTarget : (ℕ → TargetResource) → Prop) where
  /-- Explicit reduction to the first source assumption. -/
  reduce₁ : TargetAdversary → SourceAdversary₁
  /-- Explicit reduction to the second source assumption. -/
  reduce₂ : TargetAdversary → SourceAdversary₂
  /-- The first reduction preserves admissibility. -/
  admissible₁ : ∀ adv, TargetAdmissible adv → SourceAdmissible₁ (reduce₁ adv)
  /-- The second reduction preserves admissibility. -/
  admissible₂ : ∀ adv, TargetAdmissible adv → SourceAdmissible₂ (reduce₂ adv)
  /-- Concrete multiplicative loss for the first source game pair. -/
  loss₁ : ℕ → TargetResource → ℝ≥0
  /-- Concrete multiplicative loss for the second source game pair. -/
  loss₂ : ℕ → TargetResource → ℝ≥0
  /-- `loss₁` is polynomially bounded along every schedule in `PolyTarget`. -/
  lossPoly₁ : ∀ r, PolyTarget r → PolynomiallyBoundedNNReal (fun n => loss₁ n (r n))
  /-- `loss₂` is polynomially bounded along every schedule in `PolyTarget`. -/
  lossPoly₂ : ∀ r, PolyTarget r → PolynomiallyBoundedNNReal (fun n => loss₂ n (r n))
  /-- Concrete negligible additive error surface. -/
  err : ErrorSurface PolyTarget
  /-- Concrete pointwise two-assumption advantage bound. -/
  bound : ∀ n r adv, TargetWithin n r adv →
    advantage (target1 adv n) (target2 adv n) ≤
      loss₁ n r * advantage (source1₁ (reduce₁ adv) n) (source2₁ (reduce₁ adv) n) +
        loss₂ n r * advantage (source1₂ (reduce₂ adv) n) (source2₂ (reduce₂ adv) n) +
        err.bound n r

namespace ConcreteTwoReduction

/-- Construct a `ConcreteTwoReduction` from a real-valued two-assumption advantage inequality. -/
@[expose] def ofReal {SourceAdversary₁ SourceAdversary₂ TargetAdversary TargetResource : Type*}
    {source1₁ source2₁ : SourceAdversary₁ → ℕ → Game}
    {source1₂ source2₂ : SourceAdversary₂ → ℕ → Game}
    {target1 target2 : TargetAdversary → ℕ → Game}
    {SourceAdmissible₁ : SourceAdversary₁ → Prop}
    {SourceAdmissible₂ : SourceAdversary₂ → Prop}
    {TargetAdmissible : TargetAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → TargetAdversary → Prop}
    {PolyTarget : (ℕ → TargetResource) → Prop}
    (reduce₁ : TargetAdversary → SourceAdversary₁)
    (reduce₂ : TargetAdversary → SourceAdversary₂)
    (admissible₁ : ∀ adv, TargetAdmissible adv → SourceAdmissible₁ (reduce₁ adv))
    (admissible₂ : ∀ adv, TargetAdmissible adv → SourceAdmissible₂ (reduce₂ adv))
    (loss₁ loss₂ : ℕ → TargetResource → ℝ≥0)
    (lossPoly₁ : ∀ r, PolyTarget r → PolynomiallyBoundedNNReal (fun n => loss₁ n (r n)))
    (lossPoly₂ : ∀ r, PolyTarget r → PolynomiallyBoundedNNReal (fun n => loss₂ n (r n)))
    (err : ErrorSurface PolyTarget)
    (bound : ∀ n r adv, TargetWithin n r adv →
      (advantage (target1 adv n) (target2 adv n) : ℝ) ≤
        (loss₁ n r : ℝ) * (advantage (source1₁ (reduce₁ adv) n) (source2₁ (reduce₁ adv) n) : ℝ) +
          (loss₂ n r : ℝ) * (advantage (source1₂ (reduce₂ adv) n) (source2₂ (reduce₂ adv) n) : ℝ) +
          (err.bound n r : ℝ)) :
    ConcreteTwoReduction source1₁ source2₁ source1₂ source2₂ target1 target2
      SourceAdmissible₁ SourceAdmissible₂ TargetAdmissible TargetWithin PolyTarget where
  reduce₁ := reduce₁
  reduce₂ := reduce₂
  admissible₁ := admissible₁
  admissible₂ := admissible₂
  loss₁ := loss₁
  loss₂ := loss₂
  lossPoly₁ := lossPoly₁
  lossPoly₂ := lossPoly₂
  err := err
  bound n r adv hw := by
    exact_mod_cast bound n r adv hw

/-- Functorial lift of a `ConcreteTwoReduction` to asymptotic `Game.Indistinguishable`. -/
theorem toIndistinguishable {SourceAdversary₁ SourceAdversary₂ TargetAdversary
    TargetResource : Type*}
    {source1₁ source2₁ : SourceAdversary₁ → ℕ → Game}
    {source1₂ source2₂ : SourceAdversary₂ → ℕ → Game}
    {target1 target2 : TargetAdversary → ℕ → Game}
    {SourceAdmissible₁ : SourceAdversary₁ → Prop}
    {SourceAdmissible₂ : SourceAdversary₂ → Prop}
    {TargetAdmissible : TargetAdversary → Prop}
    {TargetWithin : ℕ → TargetResource → TargetAdversary → Prop}
    {PolyTarget : (ℕ → TargetResource) → Prop}
    (R : ConcreteTwoReduction source1₁ source2₁ source1₂ source2₂ target1 target2
      SourceAdmissible₁ SourceAdmissible₂ TargetAdmissible TargetWithin PolyTarget)
    (hsource₁ : Indistinguishable source1₁ source2₁ SourceAdmissible₁)
    (hsource₂ : Indistinguishable source1₂ source2₂ SourceAdmissible₂)
    (hsched : ∀ adv, TargetAdmissible adv →
      ∃ r : ℕ → TargetResource, PolyTarget r ∧ ∀ᶠ n in Filter.atTop, TargetWithin n (r n) adv) :
    Indistinguishable target1 target2 TargetAdmissible := by
  intro adv hadv
  obtain ⟨r, hr, hwithin⟩ := hsched adv hadv
  have h1 := (hsource₁ (R.reduce₁ adv) (R.admissible₁ adv hadv)).polynomiallyBoundedNNReal_mul
    (R.lossPoly₁ r hr)
  have h2 := (hsource₂ (R.reduce₂ adv) (R.admissible₂ adv hadv)).polynomiallyBoundedNNReal_mul
    (R.lossPoly₂ r hr)
  have herr := R.err.negligible r hr
  exact negligible_of_eventually_le ((h1.add h2).add herr)
    (hwithin.mono fun n hn => R.bound n (r n) adv hn)

/-- Lift a query-bounded `ConcreteTwoReduction` directly to asymptotic `IsOraclePPT` security. -/
theorem toIndistinguishable_queryBounded {SourceAdversary₁ SourceAdversary₂ Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {source1₁ source2₁ : SourceAdversary₁ → ℕ → Game}
    {source1₂ source2₂ : SourceAdversary₂ → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible₁ : SourceAdversary₁ → Prop}
    {SourceAdmissible₂ : SourceAdversary₂ → Prop}
    (R : ConcreteTwoReduction source1₁ source2₁ source1₂ source2₂ target1 target2
      SourceAdmissible₁ SourceAdmissible₂ (IsOraclePPT output) WithinQueries PolynomiallyBounded)
    (hsource₁ : Indistinguishable source1₁ source2₁ SourceAdmissible₁)
    (hsource₂ : Indistinguishable source1₂ source2₂ SourceAdmissible₂) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  R.toIndistinguishable hsource₁ hsource₂ fun _ hadv =>
    let ⟨Q, hQ, hw⟩ := exists_polyQueries_of_isOraclePPT hadv
    ⟨Q, hQ, Filter.Eventually.of_forall hw⟩

/-- Lift a `(t, q)`-bounded `ConcreteTwoReduction` directly to asymptotic `IsOraclePPT` security.
-/
theorem toIndistinguishable_timeAndQueryBounded
    {SourceAdversary₁ SourceAdversary₂ Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {source1₁ source2₁ : SourceAdversary₁ → ℕ → Game}
    {source1₂ source2₂ : SourceAdversary₂ → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible₁ : SourceAdversary₁ → Prop}
    {SourceAdmissible₂ : SourceAdversary₂ → Prop}
    (R : ConcreteTwoReduction source1₁ source2₁ source1₂ source2₂ target1 target2
      SourceAdmissible₁ SourceAdmissible₂ (IsOraclePPT output)
      (WithinTimeAndQueries output) PolyTimeAndQueries)
    (hsource₁ : Indistinguishable source1₁ source2₁ SourceAdmissible₁)
    (hsource₂ : Indistinguishable source1₂ source2₂ SourceAdmissible₂) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  R.toIndistinguishable hsource₁ hsource₂ fun _ hadv =>
    let ⟨r, hr, hw⟩ := exists_polyTimeAndQueries_of_isOraclePPT hadv
    ⟨r, hr, Filter.Eventually.of_forall hw⟩

end ConcreteTwoReduction

/-! ### Direct One-Shot Polynomial-Loss + Dyadic-Error Reduction Combinators -/

/-- Lift a concrete query-bounded reduction of the canonical shape
`Adv_target(A, n) ≤ c * Q^d * Adv_source(reduce A, n) + num(n, Q) / 2^(a * n + b)` (`0 < a`)
directly to asymptotic `Game.Indistinguishable` against `IsOraclePPT`. -/
theorem Indistinguishable.of_concretePolyReduction_queryBounded
    {SourceAdversary Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    (hsource : Indistinguishable source1 source2 SourceAdmissible)
    (reduce : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary)
    (hadm : ∀ adv, IsOraclePPT output adv → SourceAdmissible (reduce adv))
    (c : ℝ≥0) (d a b : ℕ) (ha : 0 < a)
    (num : ℕ → ℕ → ℕ)
    (hnum : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → PolynomiallyBounded (fun n => num n (Q n)))
    (hbound : ∀ n Q adv, WithinQueries n Q adv →
      advantage (target1 adv n) (target2 adv n) ≤
        c * (Q : ℝ≥0) ^ d * advantage (source1 (reduce adv) n) (source2 (reduce adv) n) +
          (num n Q : ℝ≥0) / (2 : ℝ≥0) ^ (a * n + b)) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  ConcreteReduction.toIndistinguishable_queryBounded
    { reduce := reduce
      admissible := hadm
      loss := fun _ Q => c * (Q : ℝ≥0) ^ d
      lossPoly := fun _ hQ => (PolynomiallyBoundedNNReal.const c).mul
        ((PolynomiallyBoundedNNReal.natCast hQ).pow d)
      err := ErrorSurface.ofPolyNumDivTwoPow num hnum a b ha
      bound := hbound }
    hsource

/-- Lift a concrete `(t, q)`-bounded reduction of the canonical shape
`Adv_target(A, n) ≤ c * Q^d * Adv_source(reduce A, n) + num(n, (T, Q)) / 2^(a * n + b)` (`0 < a`)
directly to asymptotic `Game.Indistinguishable` against `IsOraclePPT`. -/
theorem Indistinguishable.of_concretePolyReduction_timeAndQueryBounded
    {SourceAdversary Operation β : Type} [DecidableEq Operation] {output : β ↪ List Bool}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible : SourceAdversary → Prop}
    (hsource : Indistinguishable source1 source2 SourceAdmissible)
    (reduce : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary)
    (hadm : ∀ adv, IsOraclePPT output adv → SourceAdmissible (reduce adv))
    (c : ℝ≥0) (d a b : ℕ) (ha : 0 < a)
    (num : ℕ → ℕ × ℕ → ℕ)
    (hnum : ∀ r : ℕ → ℕ × ℕ, PolyTimeAndQueries r → PolynomiallyBounded (fun n => num n (r n)))
    (hbound : ∀ n r adv, WithinTimeAndQueries output n r adv →
      advantage (target1 adv n) (target2 adv n) ≤
        c * (r.2 : ℝ≥0) ^ d * advantage (source1 (reduce adv) n) (source2 (reduce adv) n) +
          (num n r : ℝ≥0) / (2 : ℝ≥0) ^ (a * n + b)) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  ConcreteReduction.toIndistinguishable_timeAndQueryBounded
    { reduce := reduce
      admissible := hadm
      loss := fun _ r => c * (r.2 : ℝ≥0) ^ d
      lossPoly := fun _ hr => (PolynomiallyBoundedNNReal.const c).mul
        ((PolynomiallyBoundedNNReal.natCast hr.snd).pow d)
      err := ErrorSurface.ofPolyNumDivTwoPow num hnum a b ha
      bound := hbound }
    hsource

/-- Lift a concrete two-assumption query-bounded reduction of the canonical shape
`Adv_target ≤ c₁ * Q^d₁ * Adv₁(B₁ A) + c₂ * Q^d₂ * Adv₂(B₂ A) + num(n, Q) / 2^(a * n + b)`
(`0 < a`) directly to asymptotic `Game.Indistinguishable` against `IsOraclePPT`. -/
theorem Indistinguishable.of_concreteTwoPolyReduction_queryBounded
    {SourceAdversary₁ SourceAdversary₂ Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool}
    {source1₁ source2₁ : SourceAdversary₁ → ℕ → Game}
    {source1₂ source2₂ : SourceAdversary₂ → ℕ → Game}
    {target1 target2 : (ℕ → List Bool → FunctionOracleComp Operation β) → ℕ → Game}
    {SourceAdmissible₁ : SourceAdversary₁ → Prop}
    {SourceAdmissible₂ : SourceAdversary₂ → Prop}
    (hsource₁ : Indistinguishable source1₁ source2₁ SourceAdmissible₁)
    (hsource₂ : Indistinguishable source1₂ source2₂ SourceAdmissible₂)
    (reduce₁ : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary₁)
    (reduce₂ : (ℕ → List Bool → FunctionOracleComp Operation β) → SourceAdversary₂)
    (hadm₁ : ∀ adv, IsOraclePPT output adv → SourceAdmissible₁ (reduce₁ adv))
    (hadm₂ : ∀ adv, IsOraclePPT output adv → SourceAdmissible₂ (reduce₂ adv))
    (c₁ c₂ : ℝ≥0) (d₁ d₂ a b : ℕ) (ha : 0 < a)
    (num : ℕ → ℕ → ℕ)
    (hnum : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → PolynomiallyBounded (fun n => num n (Q n)))
    (hbound : ∀ n Q adv, WithinQueries n Q adv →
      advantage (target1 adv n) (target2 adv n) ≤
        c₁ * (Q : ℝ≥0) ^ d₁ * advantage (source1₁ (reduce₁ adv) n) (source2₁ (reduce₁ adv) n) +
          c₂ * (Q : ℝ≥0) ^ d₂ * advantage (source1₂ (reduce₂ adv) n) (source2₂ (reduce₂ adv) n) +
          (num n Q : ℝ≥0) / (2 : ℝ≥0) ^ (a * n + b)) :
    Indistinguishable target1 target2 (IsOraclePPT output) :=
  ConcreteTwoReduction.toIndistinguishable_queryBounded
    { reduce₁ := reduce₁
      reduce₂ := reduce₂
      admissible₁ := hadm₁
      admissible₂ := hadm₂
      loss₁ := fun _ Q => c₁ * (Q : ℝ≥0) ^ d₁
      loss₂ := fun _ Q => c₂ * (Q : ℝ≥0) ^ d₂
      lossPoly₁ := fun _ hQ => (PolynomiallyBoundedNNReal.const c₁).mul
        ((PolynomiallyBoundedNNReal.natCast hQ).pow d₁)
      lossPoly₂ := fun _ hQ => (PolynomiallyBoundedNNReal.const c₂).mul
        ((PolynomiallyBoundedNNReal.natCast hQ).pow d₂)
      err := ErrorSurface.ofPolyNumDivTwoPow num hnum a b ha
      bound := hbound }
    hsource₁ hsource₂

/-! ### Asymptotic `AI-ROM` Concrete-to-Asymptotic Bridges -/

/-- **Asymptotic `AI-ROM` Random-Target Preimage Security.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded advice `S` and online queries `T` has negligible success
probability in `AIROM.roPreimageGame` whenever `2 ^ n ≤ |R n|`. -/
theorem negligible_airom_roPreimage
    {D R : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROM.AIROMAdversary (D n) (R n) (S n) (R n) (D n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => succProbability (AIROM.roPreimageGame (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + 1)
  have hP_poly : PolynomiallyBounded P :=
    (hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add (.const 1))
  have hle : ∀ n, (succProbability (AIROM.roPreimageGame (A n)) : ℝ) ≤
      (2 : ℝ) * (((P n + T n + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    intro n
    have hP_pos : 1 ≤ P n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h := AIROM.airom_roPreimage_le (A n) (hA n) hP_pos hslack
    have hexp : Real.exp (Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((T n + 1 : ℕ) : ℝ) / (P n : ℝ)) = 2 := by
      have hP_eq : (P n : ℝ) = ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) := by
        dsimp only [P]; push_cast; ring
      have hP_ne : (P n : ℝ) ≠ 0 := by positivity
      rw [mul_assoc, ← hP_eq, mul_div_cancel_right₀ _ hP_ne, Real.exp_log two_pos]
    have hcardR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
    have hrpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    rw [hexp, hrpow] at h
    refine h.trans (add_le_add ?_ le_rfl)
    gcongr
  negligible using hle

/-- **Asymptotic `AI-ROM` OWF Inversion Security.** Any family of `(S n, T n)`-`AI-ROM` adversaries
with polynomially bounded advice `S` and online queries `T` has negligible inversion probability in
`AIROM.roInvertGame` whenever `2 ^ n ≤ |D n|` and `2 ^ n ≤ |R n|`. -/
theorem negligible_airom_roInvert
    {D R : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardD : ∀ n, 2 ^ n ≤ Fintype.card (D n))
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROM.AIROMAdversary (D n) (R n) (S n) (R n) (D n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => succProbability (AIROM.roInvertGame (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + 2)
  have hP_poly : PolynomiallyBounded P :=
    (hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add (.const 2))
  have hle : ∀ n, (succProbability (AIROM.roInvertGame (A n)) : ℝ) ≤
      (4 : ℝ) * (((P n + T n + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ n)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    intro n
    have hP_pos : 1 ≤ P n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 2 : ℕ) : ℝ) ≤ (P n : ℝ) := by
      dsimp only [P]; push_cast; linarith
    have h := AIROM.airom_roInvert_le_two (A n) (hA n) hP_pos hslack hregime
    have hcardD' : (2 : ℝ) ^ n ≤ (Fintype.card (D n) : ℝ) := by exact_mod_cast hcardD n
    have hcardR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
    have hrpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    rw [hrpow] at h
    have hD : ((P n + T n + 1 : ℕ) : ℝ) / (Fintype.card (D n) : ℝ) ≤
        ((P n + T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    have hR : ((P n + T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
        ((P n + T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    linarith
  negligible using hle

/-- **Asymptotic `AI-ROM` Distinguishing Bridge.** Lifting `AIROM.airom_to_bfrom_distinguish` via
`ErrorSurface.airomPresample`: if `S, T_exp` are polynomially bounded, `P` is superpolynomial with
`1 ≤ P n`, and the `(P n, T n)`-`BF-ROM` distinguishing advantage between `exp₀ n` and `exp₁ n` is
negligible, then any `(S n, T n)`-`AI-ROM` adversary has negligible distinguishing advantage. -/
theorem negligible_airom_distinguish
    {D R γ α : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T T_exp P : ℕ → ℕ} (hS : PolynomiallyBounded S) (hTexp : PolynomiallyBounded T_exp)
    (hP_pos : ∀ n, 1 ≤ P n) (hP_neg : Negligible (fun n => ((P n : ℝ≥0))⁻¹))
    (exp₀ exp₁ : ∀ n, (γ n → ProbOracleComp (fun _ : D n => R n) (α n)) →
      ProbOracleComp (fun _ : D n => R n) Bool)
    (hexp₀ : ∀ n (B : γ n → ProbOracleComp (fun _ : D n => R n) (α n)),
      (∀ c, (B c).IsQueryBounded (T n)) → (exp₀ n B).IsQueryBounded (T_exp n))
    (hexp₁ : ∀ n (B : γ n → ProbOracleComp (fun _ : D n => R n) (α n)),
      (∀ c, (B c).IsQueryBounded (T n)) → (exp₁ n B).IsQueryBounded (T_exp n))
    (hbf : Negligible (fun n => AIROM.bfromMaxAdvantage (D n) (R n) (P n) (T n) (exp₀ n) (exp₁ n)))
    (A : ∀ n, AIROM.AIROMAdversary (D n) (R n) (S n) (γ n) (α n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => advantage (AIROM.airomGame (exp₀ n) (A n))
      (AIROM.airomGame (exp₁ n) (A n))) := by
  let c : ℝ≥0 := Real.toNNReal (2 * Real.log 2)
  let surf := ErrorSurface.airomPresample c (fun n => n + 1) P
    (PolynomiallyBounded.id.add (.const 1)) (PolynomiallyLowerBounded.id.add_right _) hP_neg
  have hsurf : Negligible (fun n => surf.bound n (S n, T_exp n)) :=
    surf.negligible (fun n => (S n, T_exp n)) ⟨hS, hTexp⟩
  refine negligible_of_le (hbf.add hsurf) fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := AIROM.airom_to_bfrom_distinguish (exp₀ n) (exp₁ n) (hexp₀ n) (hexp₁ n)
    (A n) (hA n) (hP_pos n) hslack
  have hc_eq : (c : ℝ) = 2 * Real.log 2 :=
    Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
  have hrpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  refine h.trans_eq ?_
  simp only [Pi.add_apply, surf, ErrorSurface.airomPresample_bound, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, hc_eq,
    hrpow]
  push_cast
  ring

end Cslib.Crypto.Game
