/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.GGM.Concrete
public import CslibFrontier.Crypto.Computational.LWR.PRF
public import CslibFrontier.Crypto.Computational.LWR.Reduction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Security Bounds, Finite-Control Transfers, and Sharpness for LWR

Packages the secret-agnostic Module-LWE → Module-LWR reduction
(`CslibFrontier/Crypto/Computational/LWR/Reduction.lean`) and the LWR-based PRF constructions
(`CslibFrontier/Crypto/Computational/LWR/PRF.lean`) into concrete resource-indexed security bounds,
explicit finite-control transfers (`#5285`, `#11120`), `< 1` parameter regimes, and concrete break
and sharpness witnesses:

* **Concrete rounding slack and `< 1` regimes (`ModuleLWR.roundingSlack`,
  `ModuleLWR.reductionBound`):** packages `Cslib.Crypto.ModuleLWR.advantage_le_moduleLWE` with
  explicit `< 1` regime conditions (`ModuleLWR.roundingSlack_lt_one`,
  `ModuleLWR.roundingSlack_lt_one_of_dvd`, `ModuleLWR.reductionBound_lt_one`) and an explicit
  everywhere-`< 1` dyadic modulus schedule `ModuleLWR.roundingSlack_dyadicSchedule_lt_one`
  ([BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13).
* **Finite-control concrete LWE → LWR transfer and asymptotic recovery (`ModuleLWE.WithinControl`,
  `ModuleLWR.WithinControl`, `ModuleLWR.roundControlProfile`):** tracks fixed work-tape counts,
  control-state cardinalities, and halting step schedules via `ControlTime.WithinControlProfile`
  (`#5285`, `#11120`) for both `ModuleLWR.roundedDistinguisher` and the parameter-only
  `ModuleLWR.borderDistinguisher`, yielding `decisionModuleLWRWith_controlWithin_of_moduleLWEWith`
  without table-lookup collapse and recovering `DecisionModuleLWRWith` and `DecisionModuleLWR`.
* **Concrete `(t, q, ε)` LWR-ROM-PRF and GGM-PRF bounds:**
  - For the random-oracle word PRF `lwrRomWordRealGame` / `lwrRomWordIdealGame` (unregistered
    intermediate steps after `[BonehLewiMontgomeryRaghunathan2013]` whose primary PDF was not
    inspected locally): finite `(q, ε)` LWE → LWR → ROM-PRF advantage bounds
    (`lwrRomWordPRF_advantage_le_moduleLWE`), `Game.WithinTimeAndQueries` `(t, q)` specializations
    (`lwrRomWordPRF_advantage_le_of_withinTimeAndQueries`), exact `0`-query identities
    (`lwrRomWordPRF_zeroQueries_indistinguishableWithin`), and conditional
    `Game.IndistinguishableWithin` steps (`#5285` scope caveat noted on time-only/query-only
    classes).
  - For the fixed-matrix binary-secret LWR generator `lwrPRG` and GGM adaptive PRF
    `GGM.eval (lwrPRG m q wp A)` ([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7;
    [GGM1986], Sections 3.2–3.3, Theorem 3): finite-control `WithinDistinguisherControl` packing
    transfer (`exists_withinDistinguisherControl_lwrPRGPack`,
    `lwrPRG_controlWithin_of_fixedMatrixControlWithin`), asymptotic recovery of
    `FixedMatrixBinaryLWR` and `PseudorandomFunction (GGM.eval (lwrPRG m q wp A))`, and finite
    `(q, ε)` / `(t, q, ε)` single-challenge and `κ * Q` double-hybrid bounds
    (`lwrGGM_advantage_eq`, `lwrGGM_advantage_le_doubleHybrid`,
    `lwrGGM_advantage_le_of_withinTimeAndQueries`, `lwrGGM_zeroQueries_indistinguishableWithin`).
* **Concrete break and sharpness witnesses:** sharp uniformity distance `1 / 6` at `q = 3, p = 2`
  (`dist_modulusSwitch_uniform_q3_p2`); generalized finite-control LWR distinguisher
  `ModuleLWR.firstCoordZeroDistinguisher` achieving `1 - 1 / p κ` when `d κ = 0 ∨ q κ = 1` and
  `1 / 18` at `q = 3, p = 2`; `1`-query oracle-PPT break `lwrRomFirstZeroDistinguisher` contrasting
  `Q = 0` (`ε = 0`) vs `Q = 1` (`1 - 1 / p κ`); and finite-control `WithinDistinguisherControl`
  break `firstZeroPRGDistinguisher` achieving `1 - 1 / 2 ^ wp κ` against `A = 0`
  (`FixedMatrixBinaryLWR`).

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 (PDF p. 7), Section 3, Definition
  3.1, printed p. 11 (PDF p. 11), and Section 3.1, Theorem 3.2, printed pp. 12–13 (PDF pp. 12–13
  in the September 29, 2011 version).
* [D. Boneh, K. Lewi, H. Montgomery, A. Raghunathan, *Key Homomorphic PRFs and Their
  Applications*][BonehLewiMontgomeryRaghunathan2013] (bibliographic metadata verified only; internal
  theorem/page locators unverified).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3, Theorem 3.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (Definition 3.4, p. 82) and Attack Game 4.2 / Definition 4.2 (pp. 132–133).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal Cslib.Probability.PMF

/-! ### 1. Concrete Module-LWE → Module-LWR Statistical Slack & `< 1` Regimes -/

namespace ModuleLWR

section ConcreteBounds

/-- Concrete statistical rounding-border and modulus-switching uniformity slack for a single
`m × d` degree-`n` Module-LWE (`q`, `B`-bounded noise) to Module-LWR (`p`) reduction instance
([BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13). -/
@[expose] noncomputable def roundingSlack (m n q p B : ℕ) : ℝ≥0 :=
  ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q +
    ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q)

/-- Combined concrete Module-LWE → Module-LWR advantage upper bound aggregating the rounded and
border distinguishing advantages with `roundingSlack m n q p B`
([BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13). -/
@[expose] noncomputable def reductionBound (εRound εBorder : ℝ≥0) (m n q p B : ℕ) : ℝ≥0 :=
  εRound + εBorder + roundingSlack m n q p B

/-- Combine the border and non-divisibility terms of `roundingSlack` over the common denominator
`q`. -/
theorem roundingSlack_eq_unified (m n q p B : ℕ) :
    roundingSlack m n q p B =
      ((m * n * (2 * B * p + if p ∣ q then 0 else p) : ℕ) : ℝ≥0) / q := by
  unfold roundingSlack
  split_ifs <;> push_cast <;> ring

/-- When `p ∣ q`, the uniformity error drops out and `roundingSlack` equals
`(2 * m * n * B * p) / q`. -/
theorem roundingSlack_of_dvd {m n q p B : ℕ} (hdvd : p ∣ q) :
    roundingSlack m n q p B = ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q := by
  simp [roundingSlack, hdvd]

/-- Dropping the divisibility indicator yields a monotone upper bound
`((m * n * (2 * B * p + p) : ℕ) : ℝ≥0) / q` on `roundingSlack`. -/
theorem roundingSlack_le_noDvd (m n q p B : ℕ) :
    roundingSlack m n q p B ≤ ((m * n * (2 * B * p + p) : ℕ) : ℝ≥0) / q := by
  rw [roundingSlack_eq_unified]
  gcongr
  split_ifs <;> omega

/-- When `p ∣ q`, `roundingSlack` is monotone in `(m, n, B, p)` and antitone in `q`
(for `0 < q₂ ≤ q₁`). -/
theorem roundingSlack_mono_of_dvd {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ B₁ B₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (hq : q₂ ≤ q₁) (hq2 : 0 < q₂) (hp : p₁ ≤ p₂) (hB : B₁ ≤ B₂)
    (hd1 : p₁ ∣ q₁) (hd2 : p₂ ∣ q₂) :
    roundingSlack m₁ n₁ q₁ p₁ B₁ ≤ roundingSlack m₂ n₂ q₂ p₂ B₂ := by
  rw [roundingSlack_of_dvd hd1, roundingSlack_of_dvd hd2]
  have hnum : ((m₁ * n₁ : ℕ) : ℝ≥0) * ((2 * B₁ * p₁ : ℕ) : ℝ≥0) ≤
      ((m₂ * n₂ : ℕ) : ℝ≥0) * ((2 * B₂ * p₂ : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hm hn)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB) hp)
  have hq2R : (0 : ℝ≥0) < q₂ := by exact_mod_cast hq2
  have hqR : (q₂ : ℝ≥0) ≤ q₁ := by exact_mod_cast hq
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) hq2R hqR)

/-- Wrapper of `ModuleLWR.advantage_le_moduleLWE` in terms of `ModuleLWR.reductionBound`. -/
theorem advantage_le_reductionBound {m d n q p B : ℕ} [NeZero q] [NeZero p] (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    advantage p secretLaw D ≤
      reductionBound (ModuleLWE.advantage secretLaw errorLaw (roundedDistinguisher p D))
        (ModuleLWE.advantage secretLaw errorLaw (borderDistinguisher p B)) m n q p B :=
  (advantage_le_moduleLWE hpq secretLaw errorLaw hB D).trans_eq
    (by simp [reductionBound, roundingSlack, add_assoc])

/-- **`< 1` statistical slack regime**: `roundingSlack m n q p B < 1` whenever `0 < q` and
`m * n * (2 * B * p + (if p ∣ q then 0 else p)) < q`. -/
theorem roundingSlack_lt_one {m n q p B : ℕ} (hq : 0 < q)
    (hstrict : m * n * (2 * B * p + if p ∣ q then 0 else p) < q) :
    roundingSlack m n q p B < 1 := by
  rw [roundingSlack_eq_unified, div_lt_one (by exact_mod_cast hq)]
  exact_mod_cast hstrict

/-- **`< 1` statistical slack regime (`p ∣ q`)**: `roundingSlack m n q p B < 1` whenever `0 < q`,
`p ∣ q`, and `2 * m * n * B * p < q`. -/
theorem roundingSlack_lt_one_of_dvd {m n q p B : ℕ} (hq : 0 < q) (hdvd : p ∣ q)
    (hstrict : 2 * m * n * B * p < q) :
    roundingSlack m n q p B < 1 :=
  roundingSlack_lt_one hq (by simp only [hdvd, ↓reduceIte, add_zero]; linarith)

/-- Combined **`< 1` concrete bound regime**: `reductionBound εRound εBorder m n q p B < 1` when
the LWE advantages sum below `1 - roundingSlack m n q p B` (equivalently their total lies below
`1`). -/
theorem reductionBound_lt_one {εRound εBorder : ℝ≥0} {m n q p B : ℕ}
    (hlt : εRound + εBorder + roundingSlack m n q p B < 1) :
    reductionBound εRound εBorder m n q p B < 1 :=
  hlt

/-- Explicit everywhere-`< 1` parameter family: for `m κ = κ + 1`, `n κ = 1`, `p κ = 4`, `B κ = 1`,
and `q κ = 2 ^ (κ + 4)`, we have `p κ ∣ q κ` and `roundingSlack = (κ + 1) / 2 ^ (κ + 1) < 1` at
every `κ : ℕ`. -/
theorem roundingSlack_dyadicSchedule_lt_one (κ : ℕ) :
    4 ∣ 2 ^ (κ + 4) ∧
      roundingSlack (κ + 1) 1 (2 ^ (κ + 4)) 4 1 = ((κ + 1 : ℕ) : ℝ≥0) / 2 ^ (κ + 1) ∧
      roundingSlack (κ + 1) 1 (2 ^ (κ + 4)) 4 1 < 1 := by
  have hdvd : 4 ∣ 2 ^ (κ + 4) := by
    rw [show κ + 4 = 2 + (κ + 2) by omega, pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
    exact dvd_mul_right 4 _
  have heq : roundingSlack (κ + 1) 1 (2 ^ (κ + 4)) 4 1 =
      ((κ + 1 : ℕ) : ℝ≥0) / 2 ^ (κ + 1) := by
    rw [roundingSlack_of_dvd hdvd, show 2 ^ (κ + 4) = 2 ^ (κ + 1) * 8 by ring]
    push_cast
    field_simp
  have hlt : ∀ n : ℕ, 2 * (n + 1) * 1 * 1 * 4 < 2 ^ (n + 4) := fun n => by
    induction n with
    | zero => decide
    | succ k ih =>
      have h16 : 16 ≤ 2 ^ (k + 4) := Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right two_pos (by omega : 4 ≤ k + 4))
      rw [show k + 1 + 4 = k + 4 + 1 by omega, pow_succ]
      omega
  exact ⟨hdvd, heq, roundingSlack_lt_one_of_dvd (by positivity) hdvd (hlt κ)⟩

/-- Sharp concrete rounding slack value `1 / 2` at `m = 1, n = 1, q = 16, p = 4, B = 1`. -/
theorem roundingSlack_q16_p4_B1_eq_half :
    roundingSlack 1 1 16 4 1 = (1 / 2 : ℝ≥0) := by
  rw [roundingSlack_of_dvd (by decide : 4 ∣ 16)]
  norm_num

end ConcreteBounds

end ModuleLWR

private theorem modulusSwitch_q3_p2_eq {x : ℤ} {r : ZMod 2}
    (hr : ZMod.modulusSwitchResidue 3 2 x = r.val) :
    ZMod.modulusSwitch 2 (x : ZMod 3) = r :=
  ZMod.val_injective 2 ((ZMod.modulusSwitchResidue_eq_val (q := 3) (p := 2)
    (by decide) (by decide) x).symm.trans hr)

private theorem modulusSwitch_q3_p2 :
    ZMod.modulusSwitch 2 (0 : ZMod 3) = 0 ∧
      ZMod.modulusSwitch 2 (1 : ZMod 3) = 1 ∧ ZMod.modulusSwitch 2 (2 : ZMod 3) = 1 :=
  ⟨modulusSwitch_q3_p2_eq (x := 0) (r := 0) (by norm_num [ZMod.modulusSwitchResidue]),
   modulusSwitch_q3_p2_eq (x := 1) (r := 1) (by norm_num [ZMod.modulusSwitchResidue]; decide),
   modulusSwitch_q3_p2_eq (x := 2) (r := 1) (by norm_num [ZMod.modulusSwitchResidue]; decide)⟩

/-- **Sharp concrete uniformity distance (`1 / 6`)** for non-dividing modulus switching from
`ZMod 3` to `ZMod 2`: `dist_modulusSwitch_uniform_le` bounds this by `2 / 3`, while the actual
total variation distance is `1 / 6 > 0` (`ZMod.modulusSwitch 2` maps `0 ↦ 0` and `{1, 2} ↦ 1`). -/
theorem dist_modulusSwitch_uniform_q3_p2 :
    dist ((PMF.uniformOfFintype (ZMod 3)).map (ZMod.modulusSwitch 2))
      (PMF.uniformOfFintype (ZMod 2)) = 1 / 6 := by
  rw [Cslib.Probability.PMF.dist_eq,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rcases modulusSwitch_q3_p2 with ⟨h0, h1, h2⟩
  have hmap (b : ZMod 2) :
      ((PMF.uniformOfFintype (ZMod 3)).map (ZMod.modulusSwitch 2)) b =
        if b = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3 := by
    rw [PMF.map_apply, tsum_fintype,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl
    · simp [PMF.uniformOfFintype_apply, h0, h1, h2, ZMod.card, one_div]
    · simp only [PMF.uniformOfFintype_apply, h0, h1, h2, ZMod.card, Nat.cast_ofNat,
        show ((1 : ZMod 2) = 0) = False by decide, ↓reduceIte, zero_add]
      rw [← two_mul, div_eq_mul_inv]
  change (|((PMF.uniformOfFintype (ZMod 3)).map (ZMod.modulusSwitch 2) (0 : ZMod 2)).toReal -
      (PMF.uniformOfFintype (ZMod 2) (0 : ZMod 2)).toReal| +
    |((PMF.uniformOfFintype (ZMod 3)).map (ZMod.modulusSwitch 2) (1 : ZMod 2)).toReal -
      (PMF.uniformOfFintype (ZMod 2) (1 : ZMod 2)).toReal|) / 2 = 1 / 6
  rw [hmap 0, hmap 1]
  simp only [↓reduceIte, show ((1 : ZMod 2) = 0) = False by decide, PMF.uniformOfFintype_apply,
    ZMod.card]
  ennreal_to_real
  norm_num

/-! ### 2. Finite-Control Concrete Module-LWE → Module-LWR Transfers & Recovery -/

section FiniteControl

/-- A decision Module-LWE distinguisher runs within finite-control profile `B` (`B.tapes`,
`B.states`, `B.profile`) on encoded inputs `ModuleLWE.encInput m d n q`. -/
abbrev ModuleLWE.WithinControl (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ)
    (B : ControlProfile) (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfile (ModuleLWE.encInput m d n q) encBool κ B fun x =>
    D x.secParam x.matrix x.target

/-- A decision Module-LWR distinguisher runs within finite-control profile `B` (`B.tapes`,
`B.states`, `B.profile`) on encoded inputs `ModuleLWR.encInput m d n q p`. -/
abbrev ModuleLWR.WithinControl (m d n q p : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (κ : ℕ) (B : ControlProfile) (D : ModuleLWR.Distinguisher m d n q p) : Prop :=
  WithinControlProfile (ModuleLWR.encInput m d n q p) encBool κ B fun x =>
    D x.secParam x.matrix x.target

namespace ModuleLWR

/-- Finite-control profile lifted across `ModuleLWR.roundedDistinguisher` input-rounding
preprocessing with reduction constants `(kGlue, sGlue, c, d)` matching
`ControlTime.exists_prepare_controlTime`. -/
@[expose] noncomputable def roundControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue + 2
  states := sGlue + B.states + compOverheadStates
  profile := fun len => 2 * gluePoly c d len + stepEnvelope B.profile (gluePoly c d len) + 4

/-- Polynomial closure of `ModuleLWR.roundControlProfile`'s step schedule. -/
theorem polynomiallyBounded_roundControlProfile {kGlue sGlue c d : ℕ} {B : ControlProfile}
    (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (roundControlProfile kGlue sGlue c d B).profile :=
  (((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope hB).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- **Explicit finite-control lifting for `roundedDistinguisher`**: whenever `q` and `p` are
binary polynomial-time computable, fixed overheads `(kGlue, sGlue, c, dGlue)` independent of `D`,
`B`, and `κ` lift any `ModuleLWR.WithinControl` distinguisher `D` to `ModuleLWE.WithinControl`
at profile `roundControlProfile kGlue sGlue c dGlue B`. -/
theorem exists_withinControl_roundedDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (D : Distinguisher m d n q p),
        WithinControl m d n q p κ B D →
        ModuleLWE.WithinControl m d n q κ (roundControlProfile kGlue sGlue c dGlue B)
          fun κ => roundedDistinguisher (p κ) (D κ) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hprep⟩ :=
    exists_prepare_controlTime (computableInPolyTime_roundInput (m := m) (d := d) (n := n) hq hp)
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B D hD => ?_⟩
  exact hprep (T := B.profile) (tapesp := B.tapes) (statesp := B.states) hD

/-- **Explicit finite-control certificate for `borderDistinguisher`**: whenever `q, p, B` are
binary polynomial-time computable, there exists a single fixed finite-control profile `bBorder`
with polynomially bounded step schedule realizing `borderDistinguisher` across all `κ`. -/
theorem exists_withinControl_borderDistinguisher {m d n q p B : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ∃ bBorder : ControlProfile, PolynomiallyBounded bBorder.profile ∧
      ∀ κ, ModuleLWE.WithinControl m d n q κ bBorder fun κ => borderDistinguisher (p κ) (B κ) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_borderDistinguisher (m := m) (d := d) (n := n) hq hp hB)

end ModuleLWR

/-- **Finite-control concrete Module-LWE → Module-LWR transfer** ([BanerjeePeikertRosen2012],
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): finite-control concrete Module-LWE
indistinguishability `hLWE` against `ModuleLWE.WithinControl` yields concrete Module-LWR
indistinguishability against `ModuleLWR.WithinControl` with explicit fixed reduction profile
overheads `(kGlue, sGlue, c, dGlue)` and a fixed border profile `bBorder`. -/
theorem decisionModuleLWRWith_controlWithin_of_moduleLWEWith {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (ModuleLWE.WithinControl m d n q) εLWE)
    (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ∃ (bBorder : ControlProfile) (kGlue sGlue c dGlue : ℕ),
      PolynomiallyBounded bBorder.profile ∧ 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun (D : ModuleLWR.Distinguisher m d n q p) κ =>
          ModuleLWR.realGame (p κ) (secret κ) (D κ))
        (fun D κ => ModuleLWR.randomGame (p κ) (D κ))
        (ModuleLWR.WithinControl m d n q p)
        fun κ prof => ModuleLWR.reductionBound
          (εLWE κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue prof))
          (εLWE κ bBorder) (m κ) (n κ) (q κ) (p κ) (B κ) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hround⟩ :=
    ModuleLWR.exists_withinControl_roundedDistinguisher (m := m) (d := d) (n := n) hq hp
  obtain ⟨bBorder, hbBorder, hbd⟩ :=
    ModuleLWR.exists_withinControl_borderDistinguisher (m := m) (d := d) (n := n) hq hp hB
  refine ⟨bBorder, kGlue, sGlue, c, dGlue, hbBorder, hc, hd, fun κ prof D hD => ?_⟩
  dsimp only
  have h1 : ModuleLWE.advantage (secret κ) (error κ)
      (ModuleLWR.roundedDistinguisher (p κ) (D κ)) ≤
      εLWE κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue prof) :=
    hLWE κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue prof)
      (fun κ' => ModuleLWR.roundedDistinguisher (p κ') (D κ')) (hround κ prof D hD)
  have h2 : ModuleLWE.advantage (secret κ) (error κ) (ModuleLWR.borderDistinguisher (p κ) (B κ)) ≤
      εLWE κ bBorder :=
    hLWE κ bBorder (fun κ' => ModuleLWR.borderDistinguisher (p κ') (B κ')) (hbd κ)
  exact (ModuleLWR.advantage_le_reductionBound (hpq κ) (secret κ) (error κ) (hbound κ) (D κ)).trans
    (add_le_add (add_le_add h1 h2) le_rfl)

/-- **Finite-control uniform-secret concrete Module-LWE → Module-LWR transfer**: specialization of
`decisionModuleLWRWith_controlWithin_of_moduleLWEWith` to uniform secrets and independent
`B`-bounded polynomial errors. -/
theorem decisionModuleLWR_controlWithin_of_moduleLWE {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ =>
        ModuleLWE.realGame (PMF.uniformOfFintype _) (PMF.pi fun _ => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (ModuleLWE.WithinControl m d n q) εLWE)
    (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ∃ (bBorder : ControlProfile) (kGlue sGlue c dGlue : ℕ),
      PolynomiallyBounded bBorder.profile ∧ 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun (D : ModuleLWR.Distinguisher m d n q p) κ =>
          ModuleLWR.realGame (p κ) (PMF.uniformOfFintype _) (D κ))
        (fun D κ => ModuleLWR.randomGame (p κ) (D κ))
        (ModuleLWR.WithinControl m d n q p)
        fun κ prof => ModuleLWR.reductionBound
          (εLWE κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue prof))
          (εLWE κ bBorder) (m κ) (n κ) (q κ) (p κ) (B κ) :=
  decisionModuleLWRWith_controlWithin_of_moduleLWEWith hLWE hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j) hq hp hB

/-- Recover uniform strict-PPT `DecisionModuleLWEWith` from negligible finite-control
`ModuleLWE.WithinControl` bounds (`#11120`). -/
theorem decisionModuleLWEWith_of_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (ModuleLWE.WithinControl m d n q) ε)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    DecisionModuleLWEWith m d n q secret error := by
  intro D hD
  obtain ⟨prof, hp, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg prof hp) fun κ => hconc κ prof D (hw κ)

/-- Recover uniform strict-PPT `DecisionModuleLWRWith` from negligible finite-control
`ModuleLWR.WithinControl` bounds (`#11120`). -/
theorem decisionModuleLWRWith_of_controlWithin {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : ModuleLWR.Distinguisher m d n q p) κ => ModuleLWR.realGame (p κ) (secret κ) (D κ))
      (fun D κ => ModuleLWR.randomGame (p κ) (D κ)) (ModuleLWR.WithinControl m d n q p) ε)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    DecisionModuleLWRWith m d n q p secret := by
  intro D hD
  obtain ⟨prof, hp, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg prof hp) fun κ => hconc κ prof D (hw κ)

/-- Recover uniform strict-PPT `DecisionModuleLWR` from negligible finite-control
`ModuleLWR.WithinControl` bounds (`#11120`). -/
theorem decisionModuleLWR_of_controlWithin {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : ModuleLWR.Distinguisher m d n q p) κ =>
        ModuleLWR.realGame (p κ) (PMF.uniformOfFintype _) (D κ))
      (fun D κ => ModuleLWR.randomGame (p κ) (D κ)) (ModuleLWR.WithinControl m d n q p) ε)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    DecisionModuleLWR m d n q p :=
  decisionModuleLWRWith_of_controlWithin hconc hneg

private theorem negligible_roundingSlack_of_parts {m n q p B : ℕ → ℕ}
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    Negligible fun κ => ModuleLWR.roundingSlack (m κ) (n κ) (q κ) (p κ) (B κ) := by
  have hborder' : Negligible fun κ =>
      ((m κ * n κ * (B κ * p κ) : ℕ) : ℝ≥0) * ((q κ : ℝ≥0)⁻¹) := by
    simpa only [Nat.cast_mul, div_eq_mul_inv, mul_assoc] using hborder
  have hle : ∀ κ, ModuleLWR.roundingSlack (m κ) (n κ) (q κ) (p κ) (B κ) ≤
      2 * (((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ) +
        ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := fun κ =>
    le_of_eq (by simp only [ModuleLWR.roundingSlack]; push_cast; ring)
  negligible using hle

/-- Recover asymptotic `DecisionModuleLWRWith` end-to-end from finite-control concrete
`ModuleLWE.WithinControl` security whose error surface is negligible along polynomial step
profiles, plus negligible border and uniformity slacks. -/
theorem decisionModuleLWRWith_of_moduleLWEWith_controlWithin {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (ModuleLWE.WithinControl m d n q) εLWE)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => εLWE κ prof)
    (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWRWith m d n q p secret := by
  obtain ⟨bBorder, kGlue, sGlue, c, dGlue, hbBorder, -, -, hconc⟩ :=
    decisionModuleLWRWith_controlWithin_of_moduleLWEWith hLWE hpq hbound hq hp hB
  refine decisionModuleLWRWith_of_controlWithin hconc fun prof hprof => ?_
  have h1 := hneg _ (ModuleLWR.polynomiallyBounded_roundControlProfile (kGlue := kGlue)
    (sGlue := sGlue) (c := c) (d := dGlue) hprof)
  have h2 := hneg _ hbBorder
  have h3 := negligible_roundingSlack_of_parts hborder hunif
  negligible [ModuleLWR.reductionBound]

/-- Recover asymptotic uniform-secret `DecisionModuleLWR` end-to-end from finite-control concrete
`ModuleLWE.WithinControl` security. -/
theorem decisionModuleLWR_of_moduleLWE_controlWithin {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ =>
        ModuleLWE.realGame (PMF.uniformOfFintype _) (PMF.pi fun _ => noise κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (ModuleLWE.WithinControl m d n q) εLWE)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => εLWE κ prof)
    (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWR m d n q p :=
  decisionModuleLWRWith_of_moduleLWEWith_controlWithin hLWE hneg hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

end FiniteControl

/-! ### 3. Concrete `(t, q, ε)` LWR-ROM-PRF & LWR-GGM-PRF Bounds -/

section ConcretePRF

/-! #### 3a. Random-Oracle LWR PRF (`lwrRomWordRealGame` vs `lwrRomWordIdealGame`) -/

/-- **Unregistered concrete `(q, ε)` LWE → LWR → ROM-PRF advantage bound** (after
`[BonehLewiMontgomeryRaghunathan2013]` whose primary PDF was not inspected locally, and
`[BanerjeePeikertRosen2012]`, Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): any
adversary making at most `Q κ` oracle queries has ROM-PRF advantage bounded by the rounded and
border Module-LWE advantages on `Q κ` (`n = 1`) samples plus `roundingSlack (Q κ) 1 (q κ) (p κ)
(B κ)`. -/
theorem lwrRomWordPRF_advantage_le_moduleLWE (Q d q p inLen B : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (errorLaw : (κ : ℕ) → PMF (Fin (Q κ) → Fin 1 → ZMod (q κ)))
    (hpq : ∀ κ, p κ ≤ q κ)
    (hB : ∀ κ, ∀ e ∈ (errorLaw κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (A : LWRRomAdversary) (κ : ℕ) (hQ : (A κ []).IsQueryBounded (Q κ)) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw A κ)
        (lwrRomWordIdealGame d q p inLen A κ) ≤
      ModuleLWR.reductionBound
        (ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) (errorLaw κ)
          (ModuleLWR.roundedDistinguisher (p κ) (lwrRomWordDistinguisher Q d q p inLen A κ)))
        (ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) (errorLaw κ)
          (ModuleLWR.borderDistinguisher (p κ) (B κ)))
        (Q κ) 1 (q κ) (p κ) (B κ) :=
  (lwrRomWordPRF_advantage_le Q d q p inLen secretLaw A κ hQ).trans
    (ModuleLWR.advantage_le_reductionBound (hpq κ) _ (errorLaw κ) (hB κ) _)

/-- **Unregistered concrete `(t, q, ε)` ROM-PRF inequality under `Game.WithinTimeAndQueries`**:
extracts the `q`-query bound from `Game.WithinTimeAndQueries encBool κ (t, q) A` to specialize
`lwrRomWordPRF_advantage_le_moduleLWE` to constant `q` samples and slack
`roundingSlack q 1 (q_mod κ) (p κ) (B κ)`.

Scope caveat (`#5285`): `Game.WithinTimeAndQueries` leaves finite control `(tapes, states)` and
description size unbounded, so this states an unconditional per-adversary advantage inequality
rather than quantifying computational `IndistinguishableWithin` over `WithinTimeAndQueries`. -/
theorem lwrRomWordPRF_advantage_le_of_withinTimeAndQueries (d q_mod p inLen B : ℕ → ℕ)
    [∀ κ, NeZero (q_mod κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q_mod κ)))
    {κ t q : ℕ} (errorLaw : PMF (Fin q → Fin 1 → ZMod (q_mod κ)))
    (hpq : p κ ≤ q_mod κ) (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound (B κ) e)
    {A : LWRRomAdversary} (hA : Game.WithinTimeAndQueries encBool κ (t, q) A) :
    Game.advantage (lwrRomWordRealGame d q_mod p inLen secretLaw A κ)
        (lwrRomWordIdealGame d q_mod p inLen A κ) ≤
      ModuleLWR.reductionBound
        (ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.roundedDistinguisher (p κ)
            (lwrRomWordDistinguisher (fun _ => q) d q_mod p inLen A κ)))
        (ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.borderDistinguisher (p κ) (B κ)))
        q 1 (q_mod κ) (p κ) (B κ) :=
  (lwrRomWordPRF_advantage_le (fun _ => q) d q_mod p inLen secretLaw A κ hA.2).trans
    (ModuleLWR.advantage_le_reductionBound hpq _ errorLaw hB _)

/-- A `0`-query execution `(A κ []).IsQueryBounded 0` renders `lwrRomWordRealGame` and
`lwrRomWordIdealGame` identical to running `A κ []` against a dummy empty-word handler. -/
theorem eval_lwrRomWordRealGame_zeroQueries (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (h0 : (A κ []).IsQueryBounded 0) :
    lwrRomWordRealGame d q p inLen secretLaw A κ =
      ProbComp.eval ((A κ []).run fun _ => pure []) := by
  simp only [lwrRomWordRealGame]
  refine (congrArg (PMF.bind (secretLaw κ)) (funext fun s =>
    (congrArg (PMF.bind _) (funext fun H => h0.eval_run_eq_of_zero _ _)).trans
      (PMF.bind_const _ _))).trans (PMF.bind_const _ _)

/-- A `0`-query execution `(A κ []).IsQueryBounded 0` renders `lwrRomWordIdealGame` identical to
running `A κ []` against a dummy empty-word handler. -/
theorem eval_lwrRomWordIdealGame_zeroQueries (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] (A : LWRRomAdversary) (κ : ℕ) (h0 : (A κ []).IsQueryBounded 0) :
    lwrRomWordIdealGame d q p inLen A κ = ProbComp.eval ((A κ []).run fun _ => pure []) := by
  simp only [lwrRomWordIdealGame]
  refine (congrArg (PMF.bind _) (funext fun H =>
    (congrArg (PMF.bind _) (funext fun F => h0.eval_run_eq_of_zero _ _)).trans
      (PMF.bind_const _ _))).trans (PMF.bind_const _ _)

/-- **Exact `0`-query ROM-PRF identity** (unregistered helper after
`[BonehLewiMontgomeryRaghunathan2013]`): whenever `Within` enforces `(A κ []).IsQueryBounded 0`
(including `Game.WithinQueries · 0` and `Game.WithinTimeAndQueries · · (_, 0)`), the ROM-PRF
advantage is unconditionally `0`. -/
theorem lwrRomWordPRF_zeroQueries_indistinguishableWithin {Resource : Type*}
    (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (Within : ℕ → Resource → LWRRomAdversary → Prop)
    (h0 : ∀ κ r A, Within κ r A → (A κ []).IsQueryBounded 0) :
    Game.IndistinguishableWithin (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen) Within (fun _ _ => 0) := by
  intro κ r A hW
  have hQ := h0 κ r A hW
  dsimp only
  rw [eval_lwrRomWordRealGame_zeroQueries d q p inLen secretLaw A κ hQ,
    eval_lwrRomWordIdealGame_zeroQueries d q p inLen A κ hQ, Game.advantage_self]

/-- **Unregistered conditional concrete LWR → ROM-PRF transfer step** (after
`[BonehLewiMontgomeryRaghunathan2013]`, primary PDF not inspected locally; `#4088`, `#5285`).

Takes caller-supplied admissibility transfer `hwithin` sending `(WithinROM κ r)` adversaries `A`
to `WithinLWR κ (mapRes κ r) (lwrRomWordDistinguisher Q d q p inLen A)`; under `#5285`, meaningful
computational instantiations must bound finite-control size as well as runtime (`ControlProfile`).
For uniform asymptotic security, see `lwrRomWordPRF_secure_of_decisionModuleLWRWith`. -/
theorem lwrRomWordPRF_indistinguishableWithin_of_lwr_of_reduction_within
    {ROMResource LWRResource : Type*} (Q d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))}
    {WithinROM : ℕ → ROMResource → LWRRomAdversary → Prop}
    {WithinLWR : ℕ → LWRResource → ModuleLWR.Distinguisher Q d (fun _ => 1) q p → Prop}
    {εLWR : ℕ → LWRResource → ℝ≥0} (mapRes : ℕ → ROMResource → LWRResource)
    (hq : ∀ κ r A, WithinROM κ r A → (A κ []).IsQueryBounded (Q κ))
    (hwithin : ∀ κ r A, WithinROM κ r A →
      WithinLWR κ (mapRes κ r) (lwrRomWordDistinguisher Q d q p inLen A))
    (hlwr : Game.IndistinguishableWithin
      (fun D κ => ModuleLWR.realGame (p κ) ((secretLaw κ).map fun s j _ => s j) (D κ))
      (fun D κ => ModuleLWR.randomGame (p κ) (D κ)) WithinLWR εLWR) :
    Game.IndistinguishableWithin (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen) WithinROM (fun κ r => εLWR κ (mapRes κ r)) :=
  (Game.IndistinguishableWithin.of_reduction hlwr (lwrRomWordDistinguisher Q d q p inLen)
    mapRes (fun _ _ => 1) (fun _ _ => 0) hwithin fun κ r A hw => by
      simpa only [ModuleLWR.advantage, one_mul, add_zero] using
        lwrRomWordPRF_advantage_le Q d q p inLen secretLaw A κ (hq κ r A hw)).mono
    fun _ _ => by simp

/-! #### 3b. Fixed-Matrix Binary-Secret LWR PRG & GGM Adaptive PRF (`lwrPRG`) -/

/-- **Explicit finite-control lifting for `lwrPackWord`**: fixed overheads `(kGlue, sGlue, c,
dGlue)` independent of `D`, `B`, and `κ` lift any `WithinDistinguisherControl` distinguisher `D` on
bit-packed strings across `lwrPackWord wp`. -/
theorem exists_withinDistinguisherControl_lwrPRGPack {wp : ℕ → ℕ}
    (hwp : ComputableInPolyTime wp encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl κ B D →
        WithinDistinguisherControl κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue B)
          fun n w => D n (lwrPackWord wp n w) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, lwrPackWord wp x.1 x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_lwrPackWord hwp)
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ := exists_prepare_controlTime hprep
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B D hD =>
    hmap (T := B.profile) (tapesp := B.tapes) (statesp := B.states) hD⟩

private theorem eval_lwrPRG_sampleList_eq {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ)
    (D : Distinguisher) :
    ProbComp.eval ((lwrPRG m q wp A <$> BitString.sampleList κ) >>= D κ) =
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        fun w => D κ (lwrPackWord wp κ w) := by
  have hg : ProbComp.eval ((lwrPRG m q wp A <$> BitString.sampleList κ) >>= D κ) =
      distinguishingGame (generatorEnsemble (lwrPRG m q wp A) κ) (D κ) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
      ProbComp.eval_map, BitString.eval_sampleList, generatorEnsemble]
  rw [hg, distinguishingGame_eq_bind, distinguishingGame_eq_bind, generatorEnsemble_lwrPRG,
    ← map_lwrPackWord_encodeVec wp κ]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]

private theorem eval_uniform_two_mul_eq {κ m wp : ℕ} (hmwp : m * wp = 2 * κ)
    (wpFun : ℕ → ℕ) (hwp : wpFun κ = wp) (D : List Bool → ProbComp Bool) :
    ProbComp.eval (BitString.sampleList (2 * κ) >>= D) =
      distinguishingGame
        ((PMF.uniformOfFintype (Fin m → ZMod (2 ^ wpFun κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        fun w => D (lwrPackWord wpFun κ w) := by
  subst hwp
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList, ← hmwp, ← map_lwrPackModPow2Vec_uniform m (wpFun κ),
    ← map_lwrPackWord_encodeVec wpFun κ, PMF.bind_map, Function.comp_def]

/-- **Finite-control concrete LWR-PRG bit-packing transfer**: concrete
`WithinDistinguisherControl` indistinguishability on `lwrPRGOutputDist m q wp A` (under
`encList encNat` encoding) transfers cleanly to `generatorEnsemble (lwrPRG m q wp A)` vs
`BitString.uniformList (2 * κ)` with explicit overheads `(kGlue, sGlue, c, dGlue)`. -/
theorem lwrPRG_controlWithin_of_fixedMatrixControlWithin {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hwp : ComputableInPolyTime wp encUnary encUnary) (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun D κ => distinguishingGame (generatorEnsemble (lwrPRG m q wp A) κ) (D κ))
        (fun D κ => distinguishingGame (BitString.uniformList (2 * κ)) (D κ))
        WithinDistinguisherControl
        fun κ B => ε κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ := exists_withinDistinguisherControl_lwrPRGPack hwp
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B D hD => ?_⟩
  dsimp only
  have hreal : distinguishingGame (generatorEnsemble (lwrPRG m q wp A) κ) (D κ) =
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        fun w => D κ (lwrPackWord wp κ w) := by
    rw [distinguishingGame_eq_bind, generatorEnsemble_lwrPRG, ← map_lwrPackWord_encodeVec wp κ,
      distinguishingGame_eq_bind]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  have hideal : distinguishingGame (BitString.uniformList (2 * κ)) (D κ) =
      distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        fun w => D κ (lwrPackWord wp κ w) := by
    rw [← BitString.eval_sampleList, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
      ← ProbComp.eval_bind]
    exact eval_uniform_two_mul_eq (hmwp κ) wp rfl (D κ)
  rw [hreal, hideal]
  exact hprg κ (ModuleLWR.roundControlProfile kGlue sGlue c dGlue B)
    (fun n w => D n (lwrPackWord wp n w)) (hmap κ B D hD)

/-- Recover asymptotic `FixedMatrixBinaryLWR` from negligible finite-control
`WithinDistinguisherControl` bounds (`#11120`). -/
theorem fixedMatrixBinaryLWR_of_controlWithin {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    FixedMatrixBinaryLWR m q wp A :=
  indistinguishable_of_controlWithin hprg hneg

/-- Binary encoding of nested natural-number matrix rows `List (List ℕ)` used by `lwrPRG`. -/
abbrev encLWRMatrix : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Asymptotic step recovering `PseudorandomFunction (GGM.eval (lwrPRG m q wp A))` end-to-end
from finite-control `WithinDistinguisherControl` security of `lwrPRGOutputDist`
(`#11120`; [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7; [GGM1986], Sections
3.2–3.3, Theorem 3). -/
theorem lwrGGM_pseudorandomFunction_of_controlWithin {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    PseudorandomFunction (GGM.eval (lwrPRG m q wp A)) :=
  lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR A hq hwp hmwp hA
    (fixedMatrixBinaryLWR_of_controlWithin A hprg hneg)

/-- Single-challenge `GGM.reduction` wrapped around `lwrPackWord wp` so it acts directly on the
encoded vector space of `FixedMatrixBinaryLWR`. -/
@[expose] noncomputable def lwrGGMDistinguisher (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (adversary : OracleDistinguisher)
    (count : ℕ → ℕ) : Distinguisher :=
  fun κ word => GGM.reduction (lwrPRG m q wp A) adversary count κ (lwrPackWord wp κ word)

/-- `lwrGGMDistinguisher` is uniform strict PPT when `q, wp, A, count` are polynomial-time
computable and `adversary` is uniform strict oracle PPT. -/
theorem isPPT_lwrGGMDistinguisher {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    IsPPT encBool (lwrGGMDistinguisher m q wp A adversary count) := by
  have hred : IsPPTOn (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool => GGM.reduction (lwrPRG m q wp A) adversary count p.1 p.2) :=
    (GGM.isPPT_reduction (computableInPolyTime_lwrPRG A hq hwp hA) hadversary hcount).on
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, lwrPackWord wp x.1 x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_lwrPackWord hwp)
  have hcomp : IsPPTOn (encProd encUnary encBits) encBool
      (fun x : ℕ × List Bool => (fun p : ℕ × List Bool =>
        GGM.reduction (lwrPRG m q wp A) adversary count p.1 p.2)
        (x.1, lwrPackWord wp x.1 x.2)) :=
    hred.preprocess hprep
  exact hcomp

/-- **Exact concrete `(q, ε)` LWR-GGM-PRF identity** ([GGM1986], Section 3.3, Theorem 3;
[BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7): whenever `(adversary κ
[]).IsQueryBounded (count κ)` and `m κ * wp κ = 2 * κ`, the GGM-PRF advantage of `adversary` equals
`dyadicSize κ * dyadicSize (count κ)` times `lwrGGMDistinguisher`'s advantage on
`FixedMatrixBinaryLWR`'s encoded vectors. -/
theorem lwrGGM_advantage_eq {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) (adversary : OracleDistinguisher) (count : ℕ → ℕ)
    (κ : ℕ) (hqueries : (adversary κ []).IsQueryBounded (count κ)) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) =
      dyadicSize κ * dyadicSize (count κ) *
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist m q wp A κ).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher m q wp A adversary count κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher m q wp A adversary count κ)) := by
  have hred := GGM.reduction_advantage (lwrPRG m q wp A) adversary count κ hqueries
  rw [eval_lwrPRG_sampleList_eq (wp := wp) A κ (GGM.reduction (lwrPRG m q wp A) adversary count),
    eval_uniform_two_mul_eq (hmwp κ) wp rfl
      (GGM.reduction (lwrPRG m q wp A) adversary count κ)] at hred
  exact hred

/-- Fixed-coordinate double-hybrid GGM distinguisher composed with `lwrPackWord wp`. -/
@[expose] noncomputable def lwrGGMSpliceDistinguisher (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (adversary : OracleDistinguisher)
    (depth split count : ℕ) : Distinguisher :=
  fun κ word => GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split count κ
    (lwrPackWord wp κ word)

/-- Each fixed-coordinate `lwrGGMSpliceDistinguisher` is uniform strict PPT for fixed `(depth,
split, count)`. -/
theorem isPPT_lwrGGMSpliceDistinguisher {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (depth split count : ℕ) :
    IsPPT encBool (lwrGGMSpliceDistinguisher m q wp A adversary depth split count) := by
  have hsp : IsPPTOn (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool =>
        GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split count p.1 p.2) :=
    (GGM.isPPT_spliceDistinguisher (computableInPolyTime_lwrPRG A hq hwp hA)
      hadversary depth split count).on
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, lwrPackWord wp x.1 x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_lwrPackWord hwp)
  exact IsPPTOn.preprocess hsp hprep

/-- **Concrete `κ * q` double-hybrid GGM-PRF inequality**: bounds GGM-PRF advantage over `lwrPRG`
by the `(depth, split) ∈ [0, κ) × [0, q)` sum of `FixedMatrixBinaryLWR` advantages of
`lwrGGMSpliceDistinguisher` (without `dyadicSize` rounding). -/
theorem lwrGGM_advantage_le_doubleHybrid {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) (adversary : OracleDistinguisher) (κ qQueries : ℕ)
    (hqueries : (adversary κ []).IsQueryBounded qQueries) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) ≤
      ∑ depth ∈ Finset.range κ, ∑ split ∈ Finset.range qQueries,
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist m q wp A κ).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ)) := by
  refine (GGM.advantage_le_doubleHybrid (lwrPRG m q wp A) adversary κ qQueries hqueries).trans_eq ?_
  refine Finset.sum_congr rfl fun depth _ => Finset.sum_congr rfl fun split _ => ?_
  have h1 : ProbComp.eval (prgRealGame (lwrPRG m q wp A)
        (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries) κ) =
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ) := by
    have heq : ProbComp.eval (prgRealGame (lwrPRG m q wp A)
          (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries) κ) =
        ProbComp.eval ((lwrPRG m q wp A <$> BitString.sampleList κ) >>=
          GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries κ) := by
      simp only [prgRealGame, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
        Function.comp_def]
    exact heq.trans (eval_lwrPRG_sampleList_eq (wp := wp) A κ
      (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries))
  have h2 : ProbComp.eval (prgIdealGame (fun n => 2 * n)
        (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries) κ) =
      distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ) :=
    eval_uniform_two_mul_eq (hmwp κ) wp rfl
      (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries κ)
  rw [h1, h2]

/-- **Concrete `(t, q, ε)` LWR-GGM-PRF bound under `Game.WithinTimeAndQueries`**: specializes
`lwrGGM_advantage_eq` to an adversary running in `(t, qQueries)` at security parameter `κ`. -/
theorem lwrGGM_advantage_le_of_withinTimeAndQueries {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) {κ t qQueries : ℕ} {adversary : OracleDistinguisher}
    (hA : Game.WithinTimeAndQueries encBool κ (t, qQueries) adversary) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) ≤
      dyadicSize κ * dyadicSize qQueries *
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist m q wp A κ).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher m q wp A adversary (fun _ => qQueries) κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher m q wp A adversary (fun _ => qQueries) κ)) :=
  (lwrGGM_advantage_eq A hmwp adversary (fun _ => qQueries) κ hA.2).le

/-- **Exact `0`-query LWR-GGM-PRF identity**: whenever `Within` enforces
`(A κ []).IsQueryBounded 0`, `GGM.eval (lwrPRG m q wp A)` has advantage `0` against
`prfIdealGame`. -/
theorem lwrGGM_zeroQueries_indistinguishableWithin {Resource : Type*} (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (h0 : ∀ κ r adv, Within κ r adv → (adv κ []).IsQueryBounded 0) :
    Game.IndistinguishableWithin
      (fun adv κ => ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adv κ))
      (fun adv κ => ProbComp.eval (prfIdealGame id id adv κ))
      Within (fun _ _ => 0) := by
  intro κ r adv hW
  have hq := h0 κ r adv hW
  dsimp only
  have hreal : ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adv κ) =
      ProbComp.eval ((adv κ []).run fun _ => pure []) := by
    simp only [prfRealGame, ProbComp.eval_bind]
    exact (congrArg (PMF.bind _) (funext fun _ => hq.eval_run_eq_of_zero _ _)).trans
      (PMF.bind_const _ _)
  have hideal : ProbComp.eval (prfIdealGame id id adv κ) =
      ProbComp.eval ((adv κ []).run fun _ => pure []) := by
    simp only [prfIdealGame, ProbComp.eval_bind]
    exact (congrArg (PMF.bind _) (funext fun _ => hq.eval_run_eq_of_zero _ _)).trans
      (PMF.bind_const _ _)
  rw [hreal, hideal, Game.advantage_self]

end ConcretePRF

/-! ### 4. Concrete Break Adversaries & Sharpness Refutations -/

section BreaksAndSharpness

private theorem randomGame_eval_decide_firstCoord_zero_false {m d n q p : ℕ} [NeZero q] [NeZero p]
    (hm : 0 < m) (hn : 0 < n) :
    (ModuleLWR.randomGame (m := m) (d := d) (n := n) (q := q) p
      (fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0)))) false = 1 - (p : ℝ≥0∞)⁻¹ := by
  let D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool :=
    fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0))
  have hrandG : ModuleLWR.randomGame p D =
      (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).bind fun b =>
        PMF.pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0)) := by
    simp only [ModuleLWR.randomGame, D, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    exact PMF.bind_const _ _
  have hc : 0 < m * n := Nat.mul_pos hm hn
  let c0 : Fin (m * n) := finProdFinEquiv (⟨0, hm⟩, ⟨0, hn⟩)
  have hproj : ((PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).map
        fun b => b ⟨0, hm⟩ ⟨0, hn⟩) = PMF.uniformOfFintype (ZMod p) := by
    let eFlat : (Fin m → Fin n → ZMod p) ≃ (Fin (m * n) → ZMod p) :=
      ⟨flattenPolyVec, unflattenPolyVec, unflattenPolyVec_flattenPolyVec,
        flattenPolyVec_unflattenPolyVec⟩
    have hflat : (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).map (⇑eFlat) =
        PMF.uniformOfFintype (Fin (m * n) → ZMod p) :=
      PMF.uniformOfFintype_map_equiv eFlat
    have hright : ((PMF.uniformOfFintype (Fin (m * n) → ZMod p)).map fun v => v c0) =
        PMF.uniformOfFintype (ZMod p) := by
      rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
    have heval := (congrArg (PMF.map fun v => v c0) hflat).trans hright
    rw [PMF.map_comp] at heval
    refine (congrArg (PMF.map · _) (funext fun b => ?_)).trans heval
    simp [c0, eFlat, flattenPolyVec_apply]
  have htrue : (ModuleLWR.randomGame p D) true = (p : ℝ≥0∞)⁻¹ := by
    rw [hrandG, show (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).bind
        (fun b => PMF.pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0))) =
      ((PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).map fun b => b ⟨0, hm⟩ ⟨0, hn⟩).bind
        fun z => PMF.pure (decide (z = 0)) by rw [PMF.bind_map]; rfl,
      hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod p) fun z hz => by simp [hz]]
    simp [PMF.uniformOfFintype_apply, ZMod.card]
  have hsum := (ModuleLWR.randomGame p D).tsum_coe
  rw [tsum_bool, htrue] at hsum
  exact ENNReal.eq_sub_of_add_eq
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))) hsum

namespace ModuleLWR

/-- Generalized first-coordinate zero detector over arbitrary parameter schedules `(m, d, n, q, p)`
with `0 < m κ` and `0 < n κ`. -/
@[expose] def firstCoordZeroDistinguisher (m d n q p : ℕ → ℕ) : Distinguisher m d n q p :=
  fun κ _ b => if h : 0 < m κ ∧ 0 < n κ then pure (decide (b ⟨0, h.1⟩ ⟨0, h.2⟩ = 0)) else pure false

/-- `firstCoordZeroDistinguisher` is uniform strict PPT whenever `∀ κ, 0 < m κ ∧ 0 < n κ`. -/
theorem isPPT_firstCoordZeroDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] (hpos : ∀ κ, 0 < m κ ∧ 0 < n κ) :
    (firstCoordZeroDistinguisher m d n q p).IsPPT := by
  let extract (x : Input m d n q p) : Bool :=
    decide ((ModuleLWE.sampleDecoder.decode x.words.2).2.getD 0 1 < 1)
  have hwords : ComputableInPolyTime Input.words (encInput m d n q p) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpair := (Decoder.computableInPolyTime ModuleLWE.sampleDecoder).comp hwords.snd'
  have hget : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 1) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const 0) 1
  have hlt : ComputableInPolyTime extract (encInput m d n q p) encBool := by
    have _ := hpair
    have _ := hget
    polytime
  have hextract : ∀ x : Input m d n q p,
      extract x = decide (x.target ⟨0, (hpos x.secParam).1⟩ ⟨0, (hpos x.secParam).2⟩ = 0) := by
    intro x
    have hmn := hpos x.secParam
    have hc : 0 < m x.secParam * n x.secParam := Nat.mul_pos hmn.1 hmn.2
    have hc0 : (⟨0, hc⟩ : Fin (m x.secParam * n x.secParam)) =
        finProdFinEquiv (⟨0, hmn.1⟩, ⟨0, hmn.2⟩) := Fin.ext (by simp [finProdFinEquiv_apply_val])
    have hget0 : (ModuleLWE.sampleDecoder.decode x.words.2).2.getD 0 1 =
        (x.target ⟨0, hmn.1⟩ ⟨0, hmn.2⟩).val := by
      simp only [Input.words, encodeSample, ModuleLWE.sampleDecoder.decode_enc]
      simp [List.getD_eq_getElem?_getD, hc, hc0, flattenPolyVec_apply]
    simp only [extract, hget0, Nat.lt_one_iff, ZMod.val_eq_zero]
  have hfun : (fun x : Input m d n q p =>
      firstCoordZeroDistinguisher m d n q p x.secParam x.matrix x.target) =
      fun x => pure (extract x) := by
    funext x
    simp [firstCoordZeroDistinguisher, hpos x.secParam, hextract x]
  rw [Distinguisher.IsPPT, hfun]
  exact hlt.isPPTOn

/-- Fixed finite-control `ControlProfile` certificate for `firstCoordZeroDistinguisher` whenever
`∀ κ, 0 < m κ ∧ 0 < n κ`. -/
theorem exists_withinControl_firstCoordZeroDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] (hpos : ∀ κ, 0 < m κ ∧ 0 < n κ) :
    ∃ prof : ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ κ, WithinControl m d n q p κ prof (firstCoordZeroDistinguisher m d n q p) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_firstCoordZeroDistinguisher hpos)

/-- **Exact `1 - 1 / p κ` degenerate-sample break**: whenever `0 < m κ`, `0 < n κ`, and either
`d κ = 0` (zero secret rank) or `q κ = 1` (singleton modulus), every Module-LWR sample is `0` so
`firstCoordZeroDistinguisher` achieves exact advantage `1 - (1 : ℝ≥0) / (p κ)`. -/
theorem advantage_firstCoordZeroDistinguisher_of_zeroSample {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    {κ : ℕ} (hm : 0 < m κ) (hn : 0 < n κ) (hdeg : d κ = 0 ∨ q κ = 1) :
    advantage (p κ) (secret κ) (firstCoordZeroDistinguisher m d n q p κ) =
      1 - (1 : ℝ≥0) / (p κ) := by
  have hs0 : ∀ (A : Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)))
      (s : Fin (d κ) → Fin (n κ) → ZMod (q κ)), sample (p κ) A s = 0 := by
    intro A s
    ext i j
    have hmap0 : moduleSISMap A s i j = 0 := by
      rcases hdeg with hd0 | hq1
      · simp [moduleSISMap, hd0]
      · have : Subsingleton (ZMod (q κ)) := by rw [hq1]; infer_instance
        exact Subsingleton.elim _ _
    simp [sample, roundPolyVec, hmap0, ZMod.modulusSwitch]
  have hreal : realGame (p κ) (secret κ) (firstCoordZeroDistinguisher m d n q p κ) =
      PMF.pure true := by
    simp only [realGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind (secret κ)) (funext fun s =>
      (congrArg (PMF.bind _) (funext fun A => by
        simp only [firstCoordZeroDistinguisher, hm, hn, and_self, ↓reduceDIte, hs0 A s,
          Pi.zero_apply, decide_true, ProbComp.eval_pure])).trans
        (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  have hfail : Game.failProbability
      (randomGame (p κ) (firstCoordZeroDistinguisher m d n q p κ)) = 1 - (1 : ℝ≥0) / (p κ) := by
    have h0 := randomGame_eval_decide_firstCoord_zero_false (m := m κ) (d := d κ) (n := n κ)
      (q := q κ) (p := p κ) hm hn
    have hcongr : randomGame (p κ) (firstCoordZeroDistinguisher m d n q p κ) =
        randomGame (m := m κ) (d := d κ) (n := n κ) (q := q κ) (p κ)
          (fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0))) := by
      simp only [randomGame, firstCoordZeroDistinguisher, hm, hn, and_self, ↓reduceDIte]
    have hp0 : (p κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p κ))
    rw [Game.failProbability, hcongr, h0, ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr hp0)]
    ennreal_to_nnreal
    simp only [one_div]
  rw [advantage, hreal, Game.advantage_pure_true_left, hfail]

/-- **Concrete finite-control refutation (`d κ = 0 ∨ q κ = 1`)**: refutes concrete
`Game.IndistinguishableWithin` under `ModuleLWR.WithinControl` below `1 - (1 : ℝ≥0) / (p κ)`. -/
theorem not_controlWithin_of_zeroSample {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (hpos : ∀ κ, 0 < m κ ∧ 0 < n κ) {κ : ℕ} (hdeg : d κ = 0 ∨ q κ = 1)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlt : ∀ prof : ControlProfile,
      WithinControl m d n q p κ prof (firstCoordZeroDistinguisher m d n q p) →
      ε κ prof < 1 - (1 : ℝ≥0) / (p κ)) :
    ¬ Game.IndistinguishableWithin
      (fun (D : Distinguisher m d n q p) κ => realGame (p κ) (secret κ) (D κ))
      (fun D κ => randomGame (p κ) (D κ)) (WithinControl m d n q p) ε := by
  obtain ⟨prof, _, hw⟩ := exists_withinControl_firstCoordZeroDistinguisher (m := m) (d := d)
    (n := n) (q := q) (p := p) hpos
  refine Game.IndistinguishableWithin.not_of_lt κ prof (firstCoordZeroDistinguisher m d n q p)
    (hw κ) ?_
  rw [← advantage, advantage_firstCoordZeroDistinguisher_of_zeroSample secret
    (hpos κ).1 (hpos κ).2 hdeg]
  exact hlt prof (hw κ)

/-- **Asymptotic refutation (`d κ = 0 ∨ q κ = 1`)**: whenever `0 < m κ ∧ 0 < n κ`, `2 ≤ p κ`, and
`d κ = 0 ∨ q κ = 1` holds for infinitely many `κ`, `DecisionModuleLWRWith` fails
(`1 - 1 / p κ ≥ 1 / 2`). -/
theorem not_decisionModuleLWRWith_of_zeroSample {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (hpos : ∀ κ, 0 < m κ ∧ 0 < n κ) (hp2 : ∃ᶠ κ in Filter.atTop, 2 ≤ p κ ∧ (d κ = 0 ∨ q κ = 1)) :
    ¬ DecisionModuleLWRWith m d n q p secret := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec _ (isPPT_firstCoordZeroDistinguisher hpos))
  exact hp2.mono fun κ ⟨hpκ, hdeg⟩ => by
    have hadv := advantage_firstCoordZeroDistinguisher_of_zeroSample (p := p) secret
      (hpos κ).1 (hpos κ).2 hdeg
    have hpR : (2 : ℝ≥0) ≤ p κ := by exact_mod_cast hpκ
    have hinv : (1 : ℝ≥0) / (p κ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpR
    exact (le_tsub_of_add_le_left ((add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq
      (by norm_num))).trans_eq hadv.symm

private def zmod3SecretEquiv : (Fin 1 → Fin 1 → ZMod 3) ≃ ZMod 3 :=
  ⟨fun s => s 0 0, fun z _ _ => z,
    fun s => by ext i j; fin_cases i; fin_cases j; rfl, fun _ => rfl⟩

private theorem uniform_zmod3_bind_modulusSwitch_nonzero {s : ZMod 3} (hs : s ≠ 0) :
    (PMF.uniformOfFintype (ZMod 3)).bind (fun a =>
      PMF.pure (decide (ZMod.modulusSwitch 2 (a * s) = 0))) true = (1 / 3 : ℝ≥0∞) := by
  have hfin : s = 1 ∨ s = 2 := by
    fin_cases s <;> first | exact absurd rfl hs | exact Or.inl rfl | exact Or.inr rfl
  rcases modulusSwitch_q3_p2 with ⟨hms0, hms1, hms2⟩
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [PMF.bind_apply, tsum_fintype,
    show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rcases hfin with rfl | rfl <;>
    simp [PMF.uniformOfFintype_apply, h22, hms0, hms1, hms2, one_div]

private theorem realGame_q3_p2_firstCoordZero_uniform_true :
    (realGame (m := 1) (d := 1) (n := 1) (q := 3) 2
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
      (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) 0)) true = (5 / 9 : ℝ≥0∞) := by
  have heA : (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 3))).map
        (fun A => A 0 0 0) = PMF.uniformOfFintype (ZMod 3) := by
    let eA : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 3) ≃ ZMod 3 :=
      ⟨fun A => A 0 0 0, fun x _ _ _ => x,
        fun A => by
          ext i j k
          simp [Fin.eq_zero],
        fun _ => rfl⟩
    exact PMF.uniformOfFintype_map_equiv eA
  rw [realGame, PMF.bind_apply, tsum_fintype, Fintype.sum_equiv zmod3SecretEquiv _ (fun s =>
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3)) (fun _ _ => s) *
        ((PMF.uniformOfFintype (ZMod 3)).bind fun a =>
          PMF.pure (decide (ZMod.modulusSwitch 2 (a * s) = 0))) true) (fun s => by
      simp only [firstCoordZeroDistinguisher, zero_lt_one, and_self, ↓reduceDIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      congr 1
      · exact congrArg (PMF.uniformOfFintype _) (zmod3SecretEquiv.left_inv s).symm
      · rw [← heA, PMF.bind_map]
        refine congrArg (· true) (congrArg (PMF.bind _) (funext fun A => ?_))
        have hAA : (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => A 0 0 0) = A := by
          ext i j k
          simp [Fin.eq_zero]
        have hsam : sample 2 A s 0 0 =
            ZMod.modulusSwitch 2 (A 0 0 0 * zmod3SecretEquiv s) := by
          conv_lhs => rw [← hAA, ← zmod3SecretEquiv.left_inv s]
          simp [sample, roundPolyVec, moduleSISMap, negacyclicMul, rotMatrix,
            Matrix.mulVec, dotProduct, zmod3SecretEquiv]
        simp [Function.comp_apply, hsam])]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h0 : ((PMF.uniformOfFintype (ZMod 3)).bind fun a =>
      PMF.pure (decide (ZMod.modulusSwitch 2 (a * (0 : ZMod 3)) = 0))) true = 1 := by
    simp [modulusSwitch_q3_p2.1, PMF.bind_const]
  have hu : ∀ z : ZMod 3,
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3)) (fun _ _ => z) = (1 / 3 : ℝ≥0∞) := by
    intro z
    simp [PMF.uniformOfFintype_apply, ZMod.card, one_div]
  rw [h0, hu, uniform_zmod3_bind_modulusSwitch_nonzero (by decide : (1 : ZMod 3) ≠ 0),
    uniform_zmod3_bind_modulusSwitch_nonzero (by decide : (2 : ZMod 3) ≠ 0), mul_one]
  ennreal_to_real
  norm_num

/-- **Sharp small-modulus non-divisibility bias (`1 / 18`)**: for `m = d = n = 1, q = 3, p = 2`
with uniform secret, `firstCoordZeroDistinguisher` achieves exact advantage `1 / 18`
(`5 / 9 - 1 / 2`) even though `d = 1 > 0` and `p < q`. -/
theorem advantage_firstCoordZeroDistinguisher_q3_p2_uniform (κ : ℕ) :
    advantage (p := 2) (m := 1) (d := 1) (n := 1) (q := 3)
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
      (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) κ) = (1 / 18 : ℝ≥0) := by
  have hrealTrue :
      (realGame (m := 1) (d := 1) (n := 1) (q := 3) 2
        (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ)) true = (5 / 9 : ℝ≥0∞) := by
    rw [show (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) κ) =
        firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) 0 from rfl]
    exact realGame_q3_p2_firstCoordZero_uniform_true
  have hrandTrue :
      (randomGame (m := 1) (d := 1) (n := 1) (q := 3) 2
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ)) true = (1 / 2 : ℝ≥0∞) := by
    have hfalse := randomGame_eval_decide_firstCoord_zero_false (m := 1) (d := 1) (n := 1)
      (q := 3) (p := 2) Nat.zero_lt_one Nat.zero_lt_one
    have hcongr : randomGame (m := 1) (d := 1) (n := 1) (q := 3) 2
          (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
            (fun _ => 2) κ) =
        randomGame (m := 1) (d := 1) (n := 1) (q := 3) 2
          (fun _ b => pure (decide (b ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 0))) := by
      simp only [randomGame, firstCoordZeroDistinguisher, zero_lt_one, and_self, ↓reduceDIte]
    have hsum := (randomGame (m := 1) (d := 1) (n := 1) (q := 3) 2
      (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) κ)).tsum_coe
    rw [tsum_bool, hcongr, hfalse] at hsum
    have hinv : (1 : ℝ≥0∞) - ((2 : ℕ) : ℝ≥0∞)⁻¹ = 1 / 2 := by
      ennreal_to_real
      norm_num
    rw [hinv, add_comm] at hsum
    rw [hcongr, ENNReal.eq_sub_of_add_eq (by simp) hsum]
    ennreal_to_real
    norm_num
  rw [← NNReal.coe_inj, advantage, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, hrealTrue, hrandTrue]
  norm_num

/-- Concrete finite-control refutation of `ModuleLWR` at nondegenerate dimensions `(1, 1, 1)` with
small non-dividing modulus `q = 3, p = 2`: `firstCoordZeroDistinguisher` achieves constant advantage
`1 / 18` under `ModuleLWR.WithinControl`. -/
theorem not_moduleLWR_controlWithin_q3_p2 {ε : ℕ → ControlProfile → ℝ≥0} {κ : ℕ}
    (hlt : ∀ prof : ControlProfile,
      WithinControl (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2) κ prof
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2)) →
      ε κ prof < 1 / 18) :
    ¬ Game.IndistinguishableWithin
      (fun (D : Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2))
        n => realGame 2 (PMF.uniformOfFintype _) (D n))
      (fun D n => randomGame 2 (D n))
      (WithinControl (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2)) ε := by
  obtain ⟨prof, _, hw⟩ := exists_withinControl_firstCoordZeroDistinguisher
    (m := fun _ => 1) (d := fun _ => 1) (n := fun _ => 1) (q := fun _ => 3) (p := fun _ => 2)
    fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  refine Game.IndistinguishableWithin.not_of_lt κ prof
    (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2))
    (hw κ) ?_
  dsimp only
  rw [← advantage, advantage_firstCoordZeroDistinguisher_q3_p2_uniform κ]
  exact hlt prof (hw κ)

/-- Asymptotic non-hardness refutation of `DecisionModuleLWR` at fixed `(1, 1, 1, 3, 2)`. -/
theorem not_decisionModuleLWR_q3_p2 :
    ¬ DecisionModuleLWR (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2) := by
  intro hsec
  have hadv : (fun κ => Game.advantage
      (realGame 2 (PMF.uniformOfFintype _)
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ))
      (randomGame 2
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ))) = fun _ => (1 / 18 : ℝ≥0) :=
    funext advantage_firstCoordZeroDistinguisher_q3_p2_uniform
  have hneg := hsec _ (isPPT_firstCoordZeroDistinguisher
    fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩)
  rw [hadv] at hneg
  exact not_negligible_const (by norm_num) hneg

end ModuleLWR

/-! #### Sharp `1`-Query vs `0`-Query LWR-ROM-PRF Breaks -/

/-- Minimal `1`-query LWR ROM-PRF adversary querying `O(0^{inLen κ})` on channel `true` and
checking whether the returned binary residue is `[]` (representing `0`). -/
@[expose] def lwrRomFirstZeroDistinguisher (inLen : ℕ → ℕ) : LWRRomAdversary :=
  fun κ _ =>
    List.isEmpty <$> (List.take 1 <$> ProbOracleComp.query (true, List.replicate (inLen κ) false))

/-- `lwrRomFirstZeroDistinguisher inLen` makes at most `1` oracle query on every security parameter
and auxiliary input. -/
theorem isQueryBounded_lwrRomFirstZeroDistinguisher (inLen : ℕ → ℕ) (κ : ℕ) (aux : List Bool) :
    (lwrRomFirstZeroDistinguisher inLen κ aux).IsQueryBounded 1 := by
  unfold lwrRomFirstZeroDistinguisher
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

/-- `lwrRomFirstZeroDistinguisher inLen` is uniform strict oracle PPT whenever `inLen` is unary
polynomial-time computable. -/
theorem isOraclePPT_lwrRomFirstZeroDistinguisher {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    IsOraclePPT encBool (lwrRomFirstZeroDistinguisher inLen) := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits fun a : ℕ × List Bool =>
      List.take 1 <$> ProbOracleComp.query (true, List.replicate (inLen a.1) false) := by
    refine IsOraclePPTOn.query_take true ?_ (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.bitsReplicate false).comp
      (hinLen.comp (ComputableInPolyTime.fst encUnary encBits))
  have hempty : ComputableInPolyTime (fun w : List Bool => w.isEmpty) encBits encBool := by
    polytime
  exact hq.map hempty

private theorem encNat_val_take_one_isEmpty_iff {p : ℕ} (z : ZMod p) :
    ((encNat z.val).take 1).isEmpty = true ↔ z = 0 := by
  have he : ((Nat.bits z.val).take 1).isEmpty = true ↔ Nat.bits z.val = [] := by
    cases h : Nat.bits z.val <;> simp
  change ((Nat.bits z.val).take 1).isEmpty = true ↔ z = 0
  rw [he, Nat.bits_eq_nil_iff, ZMod.val_eq_zero]

private theorem lwrRomIdealGame_firstZero_true (d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] (κ : ℕ) :
    (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ) true =
      (p κ : ℝ≥0∞)⁻¹ := by
  let x0 : BitString (inLen κ) := BitString.ofList (inLen κ) (List.replicate (inLen κ) false)
  have hdec : ∀ z : ZMod (p κ), ((encNat z.val).take 1).isEmpty = decide (z = 0) := fun z => by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, encNat_val_take_one_isEmpty_iff]
  have hrw : lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ =
      (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind fun F =>
        PMF.pure (decide (F x0 = 0)) := by
    simp only [lwrRomWordIdealGame, lwrRomFirstZeroDistinguisher, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      lwrRomFunctionOracle, List.length_replicate, ↓reduceIte, hdec, x0]
    exact PMF.bind_const _ _
  rw [hrw]
  have hproj : ((PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).map fun F => F x0) =
      PMF.uniformOfFintype (ZMod (p κ)) := by
    rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
  rw [show (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind
      (fun F => PMF.pure (decide (F x0 = 0))) =
    ((PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).map fun F => F x0).bind
      fun z => PMF.pure (decide (z = 0)) by rw [PMF.bind_map]; rfl,
    hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod (p κ)) fun z hz => by simp [hz]]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Sharp `1`-query LWR ROM-PRF break (`d κ = 0 ∨ q κ = 1`)**: `lwrRomFirstZeroDistinguisher`
achieves exact advantage `1 - (1 : ℝ≥0) / (p κ)` whenever `d κ = 0` or `q κ = 1`, contrasting with
`0` advantage at `0` queries (`lwrRomWordPRF_zeroQueries_indistinguishableWithin`). -/
theorem advantage_lwrRomFirstZeroDistinguisher_of_zeroSample (d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) {κ : ℕ}
    (hdeg : d κ = 0 ∨ q κ = 1) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw (lwrRomFirstZeroDistinguisher inLen) κ)
        (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ) =
      1 - (1 : ℝ≥0) / (p κ) := by
  have hs0 : ∀ (H : BitString (inLen κ) → Fin (d κ) → ZMod (q κ))
      (s : Fin (d κ) → ZMod (q κ)) (x : BitString (inLen κ)),
      ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s) = 0 := by
    intro H s x
    have hdot0 : H x ⬝ᵥ s = 0 := by
      rcases hdeg with hd0 | hq1
      · simp [dotProduct, hd0]
      · have : Subsingleton (ZMod (q κ)) := by rw [hq1]; infer_instance
        exact Subsingleton.elim _ _
    simp [hdot0, ZMod.modulusSwitch]
  have hreal : lwrRomWordRealGame d q p inLen secretLaw (lwrRomFirstZeroDistinguisher inLen) κ =
      PMF.pure true := by
    simp only [lwrRomWordRealGame, lwrRomFirstZeroDistinguisher, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      lwrRomFunctionOracle, List.length_replicate, ↓reduceIte, hs0, ZMod.val_zero]
    have he0 : ((encNat 0).take 1).isEmpty = true := by decide
    simp only [he0, PMF.bind_const]
  have hidealFalse : (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ)
      false = 1 - (p κ : ℝ≥0∞)⁻¹ := by
    have hsum := (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ).tsum_coe
    rw [tsum_bool, lwrRomIdealGame_firstZero_true] at hsum
    exact ENNReal.eq_sub_of_add_eq
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne (p κ)))) hsum
  have hfail : Game.failProbability
      (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ) =
      1 - (1 : ℝ≥0) / (p κ) := by
    have hp0 : (p κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p κ))
    rw [Game.failProbability, hidealFalse, ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr hp0)]
    ennreal_to_nnreal
    simp only [one_div]
  rw [hreal, Game.advantage_pure_true_left, hfail]

/-- **Concrete `1`-query ROM-PRF refutation (`d κ = 0 ∨ q κ = 1`)**: refutes
`Game.IndistinguishableWithin` below `1 - 1 / (p κ)` for any resource predicate `Within` admitting
`lwrRomFirstZeroDistinguisher inLen` (including `Game.WithinQueries · 1`). -/
theorem not_lwrRomWordPRF_indistinguishableWithin_of_zeroSample {Resource : Type*}
    (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    {Within : ℕ → Resource → LWRRomAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} (hW : Within κ r (lwrRomFirstZeroDistinguisher inLen))
    (hdeg : d κ = 0 ∨ q κ = 1) (hε : ε κ r < 1 - (1 : ℝ≥0) / (p κ)) :
    ¬ Game.IndistinguishableWithin (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (lwrRomFirstZeroDistinguisher inLen) hW (by
    rwa [advantage_lwrRomFirstZeroDistinguisher_of_zeroSample d q p inLen secretLaw hdeg])

/-- **Asymptotic ROM-PRF refutation (`d κ = 0 ∨ q κ = 1`)**: whenever `inLen` is unary
polynomial-time and `2 ≤ p κ ∧ (d κ = 0 ∨ q κ = 1)` holds frequently, LWR-ROM-PRF fails against
`IsOraclePPT encBool`. -/
theorem not_lwrRomWordPRF_of_zeroSample (d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hfreq : ∃ᶠ κ in Filter.atTop, 2 ≤ p κ ∧ (d κ = 0 ∨ q κ = 1)) :
    ¬ Game.Indistinguishable (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen) (IsOraclePPT encBool) := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec _ (isOraclePPT_lwrRomFirstZeroDistinguisher hinLen))
  exact hfreq.mono fun κ ⟨hpκ, hdeg⟩ => by
    have hadv := advantage_lwrRomFirstZeroDistinguisher_of_zeroSample d q p inLen secretLaw hdeg
    have hpR : (2 : ℝ≥0) ≤ p κ := by exact_mod_cast hpκ
    have hinv : (1 : ℝ≥0) / (p κ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpR
    exact (le_tsub_of_add_le_left ((add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq
      (by norm_num))).trans_eq hadv.symm

/-! #### Finite-Control `FixedMatrixBinaryLWR` Zero-Matrix Break -/

/-- Finite-control word distinguisher checking whether the first decoded coordinate of a
`FixedMatrixBinaryLWR` output list is `0`. -/
@[expose] def firstZeroPRGDistinguisher : Crypto.Distinguisher :=
  fun _ w => pure (decide (((Decoder.list Decoder.nat).decode w).getD 0 1 < 1))

/-- `firstZeroPRGDistinguisher` is uniform strict PPT. -/
theorem isPPT_firstZeroPRGDistinguisher : IsPPT encBool firstZeroPRGDistinguisher := by
  have hdec := (Decoder.list Decoder.nat).computableInPolyTime
  have hget : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 1) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const 0) 1
  have hlt : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (((Decoder.list Decoder.nat).decode p.2).getD 0 1 < 1))
      (encProd encUnary encBits) encBool := by
    have _ := hdec
    have _ := hget
    polytime
  exact hlt.isPPTOn

/-- Fixed finite-control `ControlProfile` certificate for `firstZeroPRGDistinguisher`. -/
theorem exists_withinDistinguisherControl_firstZeroPRGDistinguisher :
    ∃ prof : ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ κ, WithinDistinguisherControl κ prof firstZeroPRGDistinguisher :=
  exists_withinControlProfile_of_isPPTOn isPPT_firstZeroPRGDistinguisher

private theorem distinguishingGame_firstZeroPRG_uniform_true (m wp : ℕ → ℕ) {κ : ℕ}
    (hm : 0 < m κ) :
    (distinguishingGame
      ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
      (firstZeroPRGDistinguisher κ)) true = ((2 ^ wp κ : ℕ) : ℝ≥0∞)⁻¹ := by
  have hproj :
      ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v => v ⟨0, hm⟩) =
        PMF.uniformOfFintype (ZMod (2 ^ wp κ)) := by
    rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
  dsimp only [Function.comp_def]
  have hsimp :
      (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).bind
          (fun v => ProbComp.eval (firstZeroPRGDistinguisher κ
            (encList encNat (List.ofFn fun i => (v i).val)))) =
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v => v ⟨0, hm⟩).bind
          fun z => PMF.pure (decide (z = 0)) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    simp [firstZeroPRGDistinguisher, Decoder.decode_enc, List.getD_eq_getElem?_getD, hm,
      ProbComp.eval_pure, ZMod.val_eq_zero]
  rw [hsimp, hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod (2 ^ wp κ)) fun z hz => by
      simp [hz]]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Exact `1 - 1 / 2 ^ (wp κ)` zero-matrix break on `FixedMatrixBinaryLWR`**: for any positive
row count `0 < m κ` and `A κ = 0`, `firstZeroPRGDistinguisher` achieves exact advantage
`1 - (1 : ℝ≥0) / 2 ^ (wp κ)` at every `wp κ`. -/
theorem advantage_fixedMatrixBinaryLWR_firstZero_of_zeroMatrix (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) {κ : ℕ}
    (hm : 0 < m κ) (hA0 : A κ = 0) :
    Game.advantage
        (distinguishingGame
          ((lwrPRGOutputDist m q wp A κ).map fun v =>
            encList encNat (List.ofFn fun i => (v i).val))
          (firstZeroPRGDistinguisher κ))
        (distinguishingGame
          ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
            encList encNat (List.ofFn fun i => (v i).val))
          (firstZeroPRGDistinguisher κ)) =
      1 - (1 : ℝ≥0) / 2 ^ (wp κ) := by
  have hreal :
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (firstZeroPRGDistinguisher κ) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, lwrPRGOutputDist,
      PMF.bind_map]
    drop_uniform with s
    have hv0 : (fun i : Fin (m κ) => ZMod.modulusSwitch (2 ^ wp κ)
        (A κ i ⬝ᵥ fun j => if s j then 1 else 0)) = 0 := by
      ext i
      simp [hA0, ZMod.modulusSwitch, dotProduct]
    simp only [Function.comp_apply, hv0, Pi.zero_apply, ZMod.val_zero, firstZeroPRGDistinguisher,
      Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hm, ↓reduceDIte,
      Option.getD_some, ProbComp.eval_pure]
    exact congrArg PMF.pure (by decide)
  have hidealFalse :
      (distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (firstZeroPRGDistinguisher κ)) false = 1 - ((2 ^ wp κ : ℕ) : ℝ≥0∞)⁻¹ := by
    have hsum := (distinguishingGame
      ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
      (firstZeroPRGDistinguisher κ)).tsum_coe
    rw [tsum_bool, distinguishingGame_firstZeroPRG_uniform_true m wp hm] at hsum
    exact ENNReal.eq_sub_of_add_eq
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by positivity))) hsum
  have hfail :
      Game.failProbability (distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (firstZeroPRGDistinguisher κ)) = 1 - (1 : ℝ≥0) / 2 ^ (wp κ) := by
    have hne : ((2 ^ wp κ : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [Game.failProbability, hidealFalse, ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr hne)]
    ennreal_to_nnreal
    simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [hreal, Game.advantage_pure_true_left, hfail]

/-- **Concrete finite-control refutation of `FixedMatrixBinaryLWR`** whenever `0 < m κ` and
`A κ = 0`: refutes `Game.IndistinguishableWithin ... WithinDistinguisherControl` below
`1 - (1 : ℝ≥0) / 2 ^ (wp κ)`. -/
theorem not_fixedMatrixBinaryLWR_controlWithin_of_zeroMatrix (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) {κ : ℕ}
    (hm : 0 < m κ) (hA0 : A κ = 0) {ε : ℕ → ControlProfile → ℝ≥0}
    (hlt : ∀ prof : ControlProfile,
      WithinDistinguisherControl κ prof firstZeroPRGDistinguisher →
      ε κ prof < 1 - (1 : ℝ≥0) / 2 ^ (wp κ)) :
    ¬ Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((lwrPRGOutputDist m q wp A n).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D n))
      (fun D n => distinguishingGame
        ((PMF.uniformOfFintype (Fin (m n) → ZMod (2 ^ wp n))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (D n))
      WithinDistinguisherControl ε := by
  obtain ⟨prof, _, hw⟩ := exists_withinDistinguisherControl_firstZeroPRGDistinguisher
  refine Game.IndistinguishableWithin.not_of_lt κ prof firstZeroPRGDistinguisher (hw κ) ?_
  rw [advantage_fixedMatrixBinaryLWR_firstZero_of_zeroMatrix m q wp A hm hA0]
  exact hlt prof (hw κ)

/-- **Asymptotic refutation of `FixedMatrixBinaryLWR`** whenever `0 < m κ`, `1 ≤ wp κ`, and
`A κ = 0` holds frequently. -/
theorem not_fixedMatrixBinaryLWR_of_zeroMatrix (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < m κ ∧ 1 ≤ wp κ ∧ A κ = 0) :
    ¬ FixedMatrixBinaryLWR m q wp A := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec firstZeroPRGDistinguisher isPPT_firstZeroPRGDistinguisher)
  exact hfreq.mono fun κ ⟨hmκ, hwpκ, hA0⟩ => by
    have hadv := advantage_fixedMatrixBinaryLWR_firstZero_of_zeroMatrix m q wp A hmκ hA0
    have hpow : (2 : ℝ≥0) ≤ 2 ^ (wp κ) := by
      have : 2 ^ 1 ≤ 2 ^ wp κ := Nat.pow_le_pow_right (by omega) hwpκ
      exact_mod_cast this
    have hinv : (1 : ℝ≥0) / 2 ^ (wp κ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
    exact (le_tsub_of_add_le_left ((add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq
      (by norm_num))).trans_eq hadv.symm

end BreaksAndSharpness

end Cslib.Crypto
