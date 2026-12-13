/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVSignature.Security
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete EUF-CMA bounds, parameter-regime criteria, and sharpness for GPV signatures

This module layers concrete resource-indexed EUF-CMA bounds, non-triviality parameter criteria, and
sharp `0`-hash-query guessing bounds over `CslibFrontier.Crypto.Computational.GPVSignature` and
`CslibFrontier.Crypto.Computational.GPVSignature.Security` ([GentryPeikertVaikuntanathan2008],
[Ajtai1996]):

1. **Concrete reduction slack and `Game.SuccWithin` transfers (`gpvReductionSlack`,
   `gpvConcreteError`, `succWithin_gpvEufCmaGame_withinCalls`,
   `succWithin_gpvEufCmaGame_of_sis_of_reduction_within`):**
   Packages the additive EUF-CMA-to-SIS error surface of `gpv_ideal_euf_cma_to_sis` as a reusable
   function of `(q_s, q_h)`, provides a strict `< 1` parameter-regime helper
   (`gpvReductionSlack_lt_of_pieces`) and a positive SIS-extraction lower bound
   (`gpvSisProb_pos_of_slack_lt`), lifts `gpv_ideal_euf_cma_to_sis` to `Game.SuccWithin` over both
   fixed `(q_s, q_h)` query budgets (`WithinGPVCalls`) and caller-supplied `(TargetWithin,
   SourceWithin)` predicates, and records the Euclidean (`ℓ₂`) SIS consequence via
   `Cslib.Crypto.SIS.IsSolution.isEll2Solution`.
2. **Non-trivial SIS regime (`2 * bound < 2 ^ w`) vs. trivial SIS break (`2 ^ w ≤ 2 * bound`):**
   Formalizes the deterministic constant vector `gpvTrivialSisVec m w` (`e₀ = 2 ^ w`, `0`
   elsewhere), showing it unconditionally satisfies `SIS.IsSolution A (2 * bound)` whenever
   `0 < m` and `2 ^ w ≤ 2 * bound` (driving `sisAdvantage` to `1` and refuting `Game.SuccWithin`
   below `1`), whereas `2 * bound < 2 ^ w` rules it out across all matrices `A`.
3. **Exact `0`-hash-query `2 ^ (-(w * n))` bound, matching sharpness witness, and degenerate-modulus
   breaks:**
   - For every forger issuing `0` hash queries (`forger.CallBounded q_s 0`, for arbitrary signing
     budget `q_s`), `succProbability_gpvEufCmaGame_zeroHash_le` bounds EUF-CMA success probability
     by `((2 : ℝ≥0) ^ (w * n))⁻¹`.
   - The `0`-signing, `0`-hash constant forger `gpvConstZeroForger` achieves equality
     `((2 : ℝ≥0) ^ (w * n))⁻¹` (`succProbability_gpvEufCmaGame_constZeroForger`), establishing
     tightness and refuting any `Game.SuccWithin` bound below `((2 : ℝ≥0) ^ (w * n))⁻¹` whenever
     `Within` admits `gpvConstZeroForger`.
   - Whenever `w = 0` or `n = 0`, `gpvConstZeroForger` breaks `gpvSigSchemeIdeal` with probability
     `1` (`succProbability_gpvEufCmaGame_constZeroForger_eq_one_of_eq_zero`), so every `< 1`
     concrete EUF-CMA bound requires `1 ≤ w` and `1 ≤ n`.

Note on resource model (`#6861`, `#1213`, `#5285`): `gpvSigSchemeIdeal`'s `SignCoins` draws a
clamped `2 ^ (w * n)` preimage table via `PMF.pi` per signing call, so `gpvSigSchemeIdeal` and
this module operate at the distributional `PMF` / `OracleComp` query-bounded level
(`CallBounded q_s q_h`) rather than Turing-machine halting time (`IsPPT`). Any instantiation of
`succWithin_gpvEufCmaGame_of_sis_of_reduction_within` with finite-control-unbounded time predicates
inherits `#5285`.

## Main definitions

* `Cslib.Crypto.GPVSignature.gpvReductionSlack`, `Cslib.Crypto.GPVSignature.gpvConcreteError`:
  concrete additive reduction slack and total EUF-CMA bound.
* `Cslib.Crypto.GPVSignature.GPVForgerFamily`, `Cslib.Crypto.GPVSignature.GPVSisSolverFamily`,
  `Cslib.Crypto.GPVSignature.gpvEufCmaGameFamily`, `Cslib.Crypto.GPVSignature.gpvSisGameFamily`,
  `Cslib.Crypto.GPVSignature.WithinGPVCalls`: parameter-indexed EUF-CMA / SIS game families and
  `(q_s, q_h)` call-budget predicate.
* `Cslib.Crypto.GPVSignature.gpvTrivialSisVec`, `Cslib.Crypto.GPVSignature.gpvTrivialSisSolver`:
  constant SIS vector `(2 ^ w, 0, …, 0)` breaking the trivial `2 ^ w ≤ 2 * bound` regime.
* `Cslib.Crypto.GPVSignature.gpvConstZeroForger`: explicit `(0, 0)`-query constant-zero forger.

## Main results

* `Cslib.Crypto.GPVSignature.gpvSisProb_ge_sub_of_eufCma`,
  `Cslib.Crypto.GPVSignature.gpvSisProb_pos_of_slack_lt`,
  `Cslib.Crypto.GPVSignature.gpvReductionSlack_lt_of_pieces`: concrete SIS-extraction lower bounds
  and `< 1` slack criteria.
* `Cslib.Crypto.GPVSignature.succWithin_gpvEufCmaGame_withinCalls`,
  `Cslib.Crypto.GPVSignature.succWithin_gpvEufCmaGame_of_sis_of_reduction_within`: call-bounded and
  conditional `Game.SuccWithin` EUF-CMA-to-SIS transfers.
* `Cslib.Crypto.GPVSignature.sisIsSolution_gpvTrivialSisVec`,
  `Cslib.Crypto.GPVSignature.sisAdvantage_gpvTrivialSisSolver_eq_one`,
  `Cslib.Crypto.GPVSignature.not_sisSolution_gpvTrivialSisVec_of_lt`: exact dichotomy at
  `2 * bound < 2 ^ w`.
* `Cslib.Crypto.GPVSignature.succProbability_gpvEufCmaGame_zeroHash_le`,
  `Cslib.Crypto.GPVSignature.succProbability_gpvEufCmaGame_constZeroForger`,
  `Cslib.Crypto.GPVSignature.not_succWithin_gpvEufCmaGame_zeroHash_of_lt`,
  `Cslib.Crypto.GPVSignature.not_succWithin_gpvEufCmaGame_degenerate_dim`: sharp
  `2 ^ (-(w * n))` zero-hash bound, matching witness, and `w = 0` / `n = 0` refutations.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
* [M. Ajtai, *Generating Hard Instances of Lattice Problems*][Ajtai1996]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.GPVSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.DualRegev
open scoped ENNReal NNReal _root_.Matrix

/-! ### 1. Concrete reduction slack, `< 1` regime criteria, and `Game.SuccWithin` transfers -/

/-- Additive statistical and collision slack incurred by `gpv_ideal_euf_cma_to_sis` for `(q_s, q_h)`
queries at modulus `2 ^ w`, matrix width `n`, and salt length `lam`. -/
@[expose] noncomputable def gpvReductionSlack (w n lam : ℕ)
    (ε_keyGen ε_pre ε_syn p_max : ℝ≥0) (q_s q_h : ℕ) : ℝ≥0 :=
  ε_keyGen + (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
    ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam + max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹

/-- Total concrete EUF-CMA success probability bound combining SIS advantage `ε_sis` and
`gpvReductionSlack`. -/
@[expose] noncomputable def gpvConcreteError (w n lam : ℕ)
    (ε_sis ε_keyGen ε_pre ε_syn p_max : ℝ≥0) (q_s q_h : ℕ) : ℝ≥0 :=
  ε_sis + gpvReductionSlack w n lam ε_keyGen ε_pre ε_syn p_max q_s q_h

/-- `gpvReductionSlack` is monotone nondecreasing in the signing and hash query budgets
`q_s` and `q_h`. -/
theorem gpvReductionSlack_mono_budgets {w n lam : ℕ} {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    {q_s q_s' q_h q_h' : ℕ} (hs : q_s ≤ q_s') (hh : q_h ≤ q_h') :
    gpvReductionSlack w n lam ε_keyGen ε_pre ε_syn p_max q_s q_h ≤
      gpvReductionSlack w n lam ε_keyGen ε_pre ε_syn p_max q_s' q_h' := by
  unfold gpvReductionSlack
  have hsum : q_s + q_h ≤ q_s' + q_h' := Nat.add_le_add hs hh
  have hprod : q_s * (q_s + q_h) ≤ q_s' * (q_s' + q_h') := Nat.mul_le_mul hs hsum
  gcongr

/-- Splitting `max p_max (2 ^ (w * n))⁻¹`: `gpvReductionSlack < δ` holds whenever both branches
with `p_max` and with `(2 ^ (w * n))⁻¹` stay strictly below `δ`. -/
theorem gpvReductionSlack_lt_of_pieces {w n lam : ℕ} {ε_keyGen ε_pre ε_syn p_max δ : ℝ≥0}
    {q_s q_h : ℕ}
    (hpmax : ε_keyGen + (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
      ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam + p_max < δ)
    (hinv : ε_keyGen + (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
      ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam + ((2 : ℝ≥0) ^ (w * n))⁻¹ < δ) :
    gpvReductionSlack w n lam ε_keyGen ε_pre ε_syn p_max q_s q_h < δ := by
  unfold gpvReductionSlack
  cases le_total p_max ((2 : ℝ≥0) ^ (w * n))⁻¹ with
  | inl h =>
    rw [max_eq_right h]
    exact hinv
  | inr h =>
    rw [max_eq_left h]
    exact hpmax

/-- Restates `gpv_ideal_euf_cma_to_sis` in terms of `gpvConcreteError`. -/
theorem succProbability_gpvEufCmaGame_le {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u ∈ (gpvSyndromeDist D keys.1).support,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support, ∀ e, gpvCondPre D keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger) ≤
      gpvConcreteError w n lam (gpvSisProb bound D forger) ε_keyGen ε_pre ε_syn p_max q_s q_h := by
  simpa only [gpvConcreteError, gpvReductionSlack, add_assoc] using
    gpv_ideal_euf_cma_to_sis T D hD forger hcall hkey hpre hsyn hpmax

/-- Concrete SIS success probability lower bound obtained by subtracting `gpvReductionSlack`
from the forger's EUF-CMA success probability. -/
theorem gpvSisProb_ge_sub_of_eufCma {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u ∈ (gpvSyndromeDist D keys.1).support,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support, ∀ e, gpvCondPre D keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger) -
        gpvReductionSlack w n lam ε_keyGen ε_pre ε_syn p_max q_s q_h ≤
      gpvSisProb bound D forger :=
  tsub_le_iff_right.mpr
    (succProbability_gpvEufCmaGame_le T D hD forger hcall hkey hpre hsyn hpmax)

/-- Whenever `gpvReductionSlack` stays strictly below the forger's EUF-CMA success probability
(for instance when a `1`-winning forger meets the `< 1` slack criterion), `gpvSisSolver` solves
SIS with strictly positive probability `> 0`. -/
theorem gpvSisProb_pos_of_slack_lt {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u ∈ (gpvSyndromeDist D keys.1).support,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support, ∀ e, gpvCondPre D keys.1 u e ≤ p_max)
    (hlt : gpvReductionSlack w n lam ε_keyGen ε_pre ε_syn p_max q_s q_h <
      Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger)) :
    0 < gpvSisProb bound D forger :=
  (tsub_pos_of_lt hlt).trans_le
    (gpvSisProb_ge_sub_of_eufCma T D hD forger hcall hkey hpre hsyn hpmax)

/-- Parameter-indexed family of `ROMSignature.Forger`s against `gpvSigSchemeIdeal`. -/
abbrev GPVForgerFamily (n m w lam : ℕ → ℕ) (M : ℕ → Type) : Type 1 :=
  ∀ κ : ℕ, ROMSignature.Forger (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ (w κ)))) (M κ)
    (GPVSig (m κ) (lam κ)) (M κ × GPVSalt (lam κ)) (Fin (n κ) → ZMod (2 ^ (w κ)))

/-- Parameter-indexed family of uniform-matrix `PMF` SIS solvers targeting `ℤ_{2 ^ w}^{n × m}`. -/
abbrev GPVSisSolverFamily (n m w : ℕ → ℕ) : Type :=
  ∀ κ : ℕ, Matrix (Fin (n κ)) (Fin (m κ)) (ZMod (2 ^ (w κ))) → PMF (Fin (m κ) → ℤ)

/-- Parameter-indexed `ROMSignature.eufCmaGame` for `gpvSigSchemeIdeal`. -/
@[expose] noncomputable def gpvEufCmaGameFamily {n m w lam : ℕ → ℕ} (bound : ℕ → ℕ)
    {Trapdoor : Type} {M : ℕ → Type} [∀ κ, DecidableEq (M κ)]
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) Trapdoor)
    (forger : GPVForgerFamily n m w lam M) (κ : ℕ) : Game :=
  ROMSignature.eufCmaGame (gpvSigSchemeIdeal (T κ) (M κ) (lam κ) (bound κ)) (forger κ)

/-- Parameter-indexed `ℓ_∞`-SIS game at bound `2 * bound κ` for `GPVSisSolverFamily`. -/
@[expose] noncomputable def gpvSisGameFamily (n m w bound : ℕ → ℕ)
    (solver : GPVSisSolverFamily n m w) (κ : ℕ) : Game := do
  let A_sis ← PMF.uniformOfFintype (Matrix (Fin (n κ)) (Fin (m κ)) (ZMod (2 ^ (w κ))))
  let z ← solver κ A_sis
  return decide (SIS.IsSolution A_sis (2 * bound κ) z)

open Classical in
/-- Parameter-indexed `ℓ₂`-SIS game at real Euclidean bound `√(m κ) * (2 * bound κ)`. -/
@[expose] noncomputable def gpvSisEll2GameFamily (n m w bound : ℕ → ℕ)
    (solver : GPVSisSolverFamily n m w) (κ : ℕ) : Game := do
  let A_sis ← PMF.uniformOfFintype (Matrix (Fin (n κ)) (Fin (m κ)) (ZMod (2 ^ (w κ))))
  let z ← solver κ A_sis
  return decide (SIS.IsEll2Solution A_sis (Real.sqrt (m κ) * ((2 * bound κ : ℕ) : ℝ)) z)

open Classical in
/-- Any `ℓ_∞`-SIS success probability of `solver κ` at `2 * bound κ` is also a lower bound on its
`ℓ₂`-SIS success probability at `√(m κ) * (2 * bound κ)` via
`Cslib.Crypto.SIS.IsSolution.isEll2Solution`. -/
theorem succProbability_gpvSisGameFamily_le_ell2 (n m w bound : ℕ → ℕ)
    (solver : GPVSisSolverFamily n m w) (κ : ℕ) :
    Game.succProbability (gpvSisGameFamily n m w bound solver κ) ≤
      Game.succProbability (gpvSisEll2GameFamily n m w bound solver κ) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  simp only [gpvSisGameFamily, gpvSisEll2GameFamily, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_apply]
  refine tsum_le_tsum fun A => mul_le_mul' le_rfl (tsum_le_tsum fun z => ?_)
  by_cases hz : SIS.IsSolution A (2 * bound κ) z
  · have h2 : SIS.IsEll2Solution A (Real.sqrt (m κ) * (2 * (bound κ : ℝ))) z := by
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hz.isEll2Solution
    simp [hz, h2]
  · simp [hz]

/-- Query-budget admissibility predicate `WithinGPVCalls`: at index `κ` and budget `(q_s, q_h)`,
`forger κ` makes at most `q_s` signing queries and `q_h` hash queries on every execution path. -/
@[expose] def WithinGPVCalls (n m w lam : ℕ → ℕ) (M : ℕ → Type)
    (κ : ℕ) (q : ℕ × ℕ) (forger : GPVForgerFamily n m w lam M) : Prop :=
  (forger κ).CallBounded q.1 q.2

/-- Call-bounded concrete `Game.SuccWithin` transfer for `gpvSigSchemeIdeal`: if every
`(q_s, q_h)`-call-bounded forger family yields SIS success probability at most `ε_sis κ (q_s, q_h)`,
then `gpvEufCmaGameFamily` satisfies `Game.SuccWithin` under `WithinGPVCalls` with concrete error
`gpvConcreteError`. -/
theorem succWithin_gpvEufCmaGame_withinCalls {n m w lam bound : ℕ → ℕ} {Trapdoor : Type}
    {M : ℕ → Type} [∀ κ, DecidableEq (M κ)]
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) Trapdoor)
    (D : ∀ κ, PMF (Fin (m κ) → ℤ))
    (hD : ∀ κ, ∀ e ∈ (D κ).support, ∀ i, (e i).natAbs ≤ bound κ)
    {ε_keyGen ε_pre ε_syn p_max : ℕ → ℝ≥0}
    (hkey : ∀ κ, CloseTo ((ProbComp.eval (T κ).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ (w κ))))) (ε_keyGen κ))
    (hpre : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (D κ) keys.1).support,
        CloseTo (ProbComp.eval ((T κ).samplePre keys.2 u)) (gpvCondPre (D κ) keys.1 u) (ε_pre κ))
    (hsyn : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ (w κ))))
        (gpvSyndromeDist (D κ) keys.1) (ε_syn κ))
    (hpmax : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (D κ) keys.1).support, ∀ e, gpvCondPre (D κ) keys.1 u e ≤ p_max κ)
    {ε_sis : ℕ → ℕ × ℕ → ℝ≥0}
    (hSIS : ∀ κ (q : ℕ × ℕ) (forger : GPVForgerFamily n m w lam M),
      WithinGPVCalls n m w lam M κ q forger →
      gpvSisProb (bound κ) (D κ) (forger κ) ≤ ε_sis κ q) :
    Game.SuccWithin (gpvEufCmaGameFamily bound T) (WithinGPVCalls n m w lam M)
      (fun κ q => gpvConcreteError (w κ) (n κ) (lam κ) (ε_sis κ q)
        (ε_keyGen κ) (ε_pre κ) (ε_syn κ) (p_max κ) q.1 q.2) := by
  intro κ q forger hcall
  have h1 := succProbability_gpvEufCmaGame_le (T κ) (D κ) (hD κ) (forger κ) hcall
    (hkey κ) (hpre κ) (hsyn κ) (hpmax κ)
  have h2 := hSIS κ q forger hcall
  unfold gpvEufCmaGameFamily gpvConcreteError at h1 ⊢
  exact h1.trans (add_le_add h2 le_rfl)

/-- **Conditional `Game.SuccWithin` reduction step** over arbitrary `{TargetWithin}` and
`{SourceWithin}` resource predicates (analogous to `#5285`: carries no machine halting-time or
description-size certificate; instantiating with size-unbounded computational predicates does not
establish asymptotic PPT security). If `gpvSisGameFamily` satisfies `Game.SuccWithin` with bound
`ε_sis` under `SourceWithin`, every `TargetWithin κ r forger` obeys `(mapCalls κ r)` query budgets,
and `gpvSisSolver` maps `TargetWithin κ r forger` into `SourceWithin κ (mapRes κ r)`, then
`gpvEufCmaGameFamily` satisfies `Game.SuccWithin` under `TargetWithin` with bound
`gpvConcreteError`. -/
theorem succWithin_gpvEufCmaGame_of_sis_of_reduction_within
    {TargetResource SourceResource : Type*} {n m w lam bound : ℕ → ℕ} {Trapdoor : Type}
    {M : ℕ → Type} [∀ κ, DecidableEq (M κ)]
    (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) Trapdoor)
    (D : ∀ κ, PMF (Fin (m κ) → ℤ))
    (hD : ∀ κ, ∀ e ∈ (D κ).support, ∀ i, (e i).natAbs ≤ bound κ)
    {ε_keyGen ε_pre ε_syn p_max : ℕ → ℝ≥0}
    (hkey : ∀ κ, CloseTo ((ProbComp.eval (T κ).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ (w κ))))) (ε_keyGen κ))
    (hpre : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (D κ) keys.1).support,
        CloseTo (ProbComp.eval ((T κ).samplePre keys.2 u)) (gpvCondPre (D κ) keys.1 u) (ε_pre κ))
    (hsyn : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ (w κ))))
        (gpvSyndromeDist (D κ) keys.1) (ε_syn κ))
    (hpmax : ∀ κ, ∀ keys ∈ (ProbComp.eval (T κ).trapGen).support,
      ∀ u ∈ (gpvSyndromeDist (D κ) keys.1).support, ∀ e, gpvCondPre (D κ) keys.1 u e ≤ p_max κ)
    {TargetWithin : ℕ → TargetResource → GPVForgerFamily n m w lam M → Prop}
    {SourceWithin : ℕ → SourceResource → GPVSisSolverFamily n m w → Prop}
    {ε_sis : ℕ → SourceResource → ℝ≥0}
    (hSIS : Game.SuccWithin (gpvSisGameFamily n m w bound) SourceWithin ε_sis)
    (mapRes : ℕ → TargetResource → SourceResource)
    (mapCalls : ℕ → TargetResource → ℕ × ℕ)
    (hcalls : ∀ κ r forger, TargetWithin κ r forger →
      (forger κ).CallBounded (mapCalls κ r).1 (mapCalls κ r).2)
    (hwithin : ∀ κ r forger, TargetWithin κ r forger →
      SourceWithin κ (mapRes κ r) fun κ' => gpvSisSolver (D κ') (forger κ')) :
    Game.SuccWithin (gpvEufCmaGameFamily bound T) TargetWithin
      (fun κ r => gpvConcreteError (w κ) (n κ) (lam κ) (ε_sis κ (mapRes κ r))
        (ε_keyGen κ) (ε_pre κ) (ε_syn κ) (p_max κ) (mapCalls κ r).1 (mapCalls κ r).2) := by
  simpa only [gpvConcreteError, one_mul] using
    Game.SuccWithin.of_reduction hSIS (fun forger κ => gpvSisSolver (D κ) (forger κ)) mapRes
      (fun _ _ => 1)
      (fun κ r => gpvReductionSlack (w κ) (n κ) (lam κ)
        (ε_keyGen κ) (ε_pre κ) (ε_syn κ) (p_max κ) (mapCalls κ r).1 (mapCalls κ r).2)
      hwithin fun κ r forger hw => by
        have hle := succProbability_gpvEufCmaGame_le (T κ) (D κ) (hD κ) (forger κ)
          (hcalls κ r forger hw) (hkey κ) (hpre κ) (hsyn κ) (hpmax κ)
        simpa only [one_mul, gpvConcreteError, gpvEufCmaGameFamily, gpvSisGameFamily,
          gpvSisProb, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using hle

/-! ### 2. Non-trivial SIS regime (`2 * bound < 2 ^ w`) vs. trivial SIS break (`2 ^ w ≤ 2 * bound`)
-/

/-- Constant integer vector `(2 ^ w, 0, …, 0) : Fin m → ℤ`. When `0 < m` and `2 ^ w ≤ 2 * bound`,
this vector unconditionally satisfies `SIS.IsSolution A (2 * bound)` for every matrix `A` modulo
`2 ^ w`; conversely, `2 * bound < 2 ^ w` rules it out for all `A`. -/
@[expose] def gpvTrivialSisVec (m w : ℕ) : Fin m → ℤ :=
  fun i => if i.val = 0 then ((2 ^ w : ℕ) : ℤ) else 0

/-- Constant deterministic solver returning `gpvTrivialSisVec m w` on every input matrix. -/
@[expose] noncomputable def gpvTrivialSisSolver (n m w : ℕ) :
    Matrix (Fin n) (Fin m) (ZMod (2 ^ w)) → ProbComp (Fin m → ℤ) :=
  fun _ => pure (gpvTrivialSisVec m w)

/-- Whenever `0 < m` and `2 ^ w ≤ 2 * bound`, `gpvTrivialSisVec m w` satisfies
`SIS.IsSolution A (2 * bound)` for every matrix `A : Matrix ρ (Fin m) (ZMod (2 ^ w))`. -/
theorem sisIsSolution_gpvTrivialSisVec {ρ : Type*} {m w bound : ℕ} (hm : 0 < m)
    (htriv : 2 ^ w ≤ 2 * bound) (A : Matrix ρ (Fin m) (ZMod (2 ^ w))) :
    SIS.IsSolution A (2 * bound) (gpvTrivialSisVec m w) := by
  refine ⟨fun hzero => ?_, fun i => ?_, ?_⟩
  · have h0 := congrFun hzero ⟨0, hm⟩
    have hpow : ((2 ^ w : ℕ) : ℤ) ≠ 0 := by positivity
    simp only [gpvTrivialSisVec, ↓reduceIte, Pi.zero_apply] at h0
    exact hpow h0
  · dsimp only [gpvTrivialSisVec]
    split_ifs
    · rw [Int.abs_eq_natAbs, Int.natAbs_natCast]
      exact_mod_cast htriv
    · simp
  · ext row
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, gpvTrivialSisVec, Pi.zero_apply]
    have hpow : (2 : ZMod (2 ^ w)) ^ w = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ w)
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp [hpow]

/-- Conversely, in the non-trivial SIS regime `2 * bound < 2 ^ w` (with `0 < m`),
`gpvTrivialSisVec m w` is never a `SIS.IsSolution A (2 * bound)` for any matrix `A`. -/
theorem not_sisSolution_gpvTrivialSisVec_of_lt {ρ : Type*} {m w bound : ℕ} (hm : 0 < m)
    (hlt : 2 * bound < 2 ^ w) (A : Matrix ρ (Fin m) (ZMod (2 ^ w))) :
    ¬ SIS.IsSolution A (2 * bound) (gpvTrivialSisVec m w) := by
  rintro ⟨-, hnorm, -⟩
  have h0 := hnorm ⟨0, hm⟩
  simp only [gpvTrivialSisVec, ↓reduceIte, Int.abs_eq_natAbs, Int.natAbs_natCast] at h0
  omega

/-- Whenever `0 < m` and `2 ^ w ≤ 2 * bound`, `gpvTrivialSisSolver n m w` achieves `sisAdvantage`
equal to `1`. -/
theorem sisAdvantage_gpvTrivialSisSolver_eq_one {n m w bound : ℕ} (hm : 0 < m)
    (htriv : 2 ^ w ≤ 2 * bound) :
    sisAdvantage (2 ^ w) (2 * bound) (gpvTrivialSisSolver n m w) = 1 := by
  have hone : ProbComp.eval (sisExperiment (2 ^ w) (2 * bound) (gpvTrivialSisSolver n m w)) =
      PMF.pure true := by
    simp only [sisExperiment, gpvTrivialSisSolver, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun A _ => ?_).trans (PMF.bind_const _ (PMF.pure true))
    simp [sisIsSolution_gpvTrivialSisVec hm htriv A]
  simp [sisAdvantage, hone, Game.succProbability]

/-- Whenever `0 < m κ₀`, `2 ^ (w κ₀) ≤ 2 * bound κ₀`, and `SourceWithin` admits
`fun κ => ProbComp.eval ∘ gpvTrivialSisSolver (n κ) (m κ) (w κ)` at `(κ₀, r)`, no
`Game.SuccWithin` bound `ε κ₀ r < 1` can hold for `gpvSisGameFamily n m w bound`. -/
theorem not_succWithin_gpvSisGame_of_trivial_regime {Resource : Type*} {n m w bound : ℕ → ℕ}
    {SourceWithin : ℕ → Resource → GPVSisSolverFamily n m w → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ₀ : ℕ) (r : Resource) (hm : 0 < m κ₀) (htriv : 2 ^ (w κ₀) ≤ 2 * bound κ₀)
    (hadmit : SourceWithin κ₀ r fun κ => ProbComp.eval ∘ gpvTrivialSisSolver (n κ) (m κ) (w κ))
    (hε : ε κ₀ r < 1) :
    ¬ Game.SuccWithin (gpvSisGameFamily n m w bound) SourceWithin ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r
    (fun κ => ProbComp.eval ∘ gpvTrivialSisSolver (n κ) (m κ) (w κ)) hadmit ?_
  have h1 : Game.succProbability (gpvSisGameFamily n m w bound
      (fun κ => ProbComp.eval ∘ gpvTrivialSisSolver (n κ) (m κ) (w κ)) κ₀) = 1 := by
    have hone : gpvSisGameFamily n m w bound
        (fun κ => ProbComp.eval ∘ gpvTrivialSisSolver (n κ) (m κ) (w κ)) κ₀ = PMF.pure true := by
      simp only [gpvSisGameFamily, gpvTrivialSisSolver, Function.comp_apply,
        ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun A _ => ?_).trans
        (PMF.bind_const _ (PMF.pure true))
      simp [sisIsSolution_gpvTrivialSisVec hm htriv A]
    simp [hone, Game.succProbability]
  simpa [h1] using hε

/-! ### 3. Zero-hash-query `2 ^ (-(w * n))` bound, matching sharpness witness, and `w = 0` /
`n = 0` -/

section ZeroHashBounds

private def GPVHashZeroInv {n w lam : ℕ} {M : Type}
    (cache : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))) (signed : List M) : Prop :=
  ∀ p ∈ cache, p.1.1 ∈ signed

private theorem gpv_zeroHash_handler_invariant {n m w lam bound : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor)
    {prog : OracleComp (ROMSignature.ForgerSpec M (M × GPVSalt lam) (GPVSig m lam)
      (Fin n → ZMod (2 ^ w))) (M × GPVSig m lam)}
    (hhash : OracleComp.IsCostBounded ROMSignature.hashCost prog 0)
    (cache : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))) (signed : List M)
    (hinv : GPVHashZeroInv cache signed)
    {res : M × GPVSig m lam} {cache' : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))}
    {signed' : List M}
    (hmem : (res, cache', signed') ∈ ((OracleComp.interpret
      (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr) prog).run
        (cache, signed)).support) :
    GPVHashZeroInv cache' signed' := by
  induction prog generalizing cache signed with
  | pure a =>
    simp only [PFunctor.FreeM.pure_eq_pure, OracleComp.run_interpret_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2.1 ▸ hmem.2.2 ▸ hinv
  | liftBind q cont ih =>
    obtain ⟨hq0, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hhash
    cases q with
    | inr x => simp [ROMSignature.hashCost] at hq0
    | inl msg =>
      change (res, cache', signed') ∈ (((ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr
        (.inl msg) (cache, signed)).bind fun x => (OracleComp.interpret
          (ROMSignature.handler (gpvSigSchemeIdeal T M lam bound) tr) (cont x.1)).run
            x.2)).support at hmem
      supp_cases hmem with ⟨⟨sig1, c1, s1⟩, hstep, htail⟩
      supp_cases hstep [ROMSignature.handler, gpvSigSchemeIdeal] with
        ⟨coins, _, signed1, hs1, rfl, rfl, rfl⟩
      simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hs1
      supp_cases hs1 with ⟨⟨u, c2⟩, horacle, rfl⟩
      refine ih _ (hcont _) c2 (msg :: signed) (fun p hp => ?_) htail
      cases hloc : cache.lookup (msg, coins.1) <;>
        supp_cases horacle [ROMSignature.oracle, memoize, hloc]
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv p htl)
      · exact List.mem_cons_of_mem _ (hinv p hp)

private theorem gpv_zeroHash_verify_le {n m w lam bound : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (msg : M) (r : GPVSalt lam) (eStar : Fin m → ℤ)
    (cache : List ((M × GPVSalt lam) × (Fin n → ZMod (2 ^ w)))) (signed : List M)
    (hinv : GPVHashZeroInv cache signed) :
    (((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
      ((gpvSigSchemeIdeal T M lam bound).verify A msg (r, eStar))).run
        cache).bind fun verified => PMF.pure (verified.1 && !signed.contains msg)) true ≤
      ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  by_cases hmem : msg ∈ signed
  · simp [hmem, List.contains_eq_mem]
  · have hnone : cache.lookup (msg, r) = none := List.lookup_eq_none_iff.mpr fun p hp =>
      bne_iff_ne.mpr fun heq =>
        hmem ((by simpa using congrArg Prod.fst heq : msg = p.1.1) ▸ hinv p hp)
    simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    change (((ROMSignature.oracle (Fin n → ZMod (2 ^ w)) (msg, r)).run cache).bind fun x =>
      PMF.pure (decide (gpvSyndromeOf A eStar = x.1 ∧ ∀ i, (eStar i).natAbs ≤ bound) &&
        !signed.contains msg)) true ≤ ((2 : ℝ≥0∞) ^ (w * n))⁻¹
    rw [ROMSignature.run_oracle_of_lookup_eq_none hnone]
    simp only [PMF.bind_bind, PMF.pure_bind,
      show ((2 : ℝ≥0∞) ^ (w * n))⁻¹ = (Fintype.card (Fin n → ZMod (2 ^ w)) : ℝ≥0∞)⁻¹ by
        simp [← pow_mul]]
    exact PMF.uniformOfFintype_bind_pure_apply_true_le (E := fun u : Fin n → ZMod (2 ^ w) =>
      decide (gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound) &&
        !signed.contains msg) fun _ hu₁ _ hu₂ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu₁ hu₂
      exact hu₁.1.1.symm.trans hu₂.1.1

/-- **Information-theoretic `0`-hash-query upper bound**: every forger issuing zero hash queries
(`forger.CallBounded q_s 0`, for any signing budget `q_s`) succeeds in `ROMSignature.eufCmaGame`
against `gpvSigSchemeIdeal` with probability at most `((2 : ℝ≥0) ^ (w * n))⁻¹`. -/
theorem succProbability_gpvEufCmaGame_zeroHash_le {n m w lam bound q_s : ℕ}
    {Trapdoor M : Type} [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hzero : forger.CallBounded q_s 0) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound) forger) ≤
      ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ (w * n) ≠ 0), ENNReal.coe_pow, ENNReal.coe_ofNat]
  unfold ROMSignature.eufCmaGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_le_on_support _ fun keys _ => ?_
  refine PMF.bind_apply_le_on_support _ fun coins _ => ?_
  refine PMF.bind_apply_le_on_support _ fun ⟨⟨msg, r, eStar⟩, cache, signed⟩ hmem => ?_
  have hinv := gpv_zeroHash_handler_invariant T keys.2 (hzero keys.1 coins).2 [] []
    (fun _ h => absurd h List.not_mem_nil) hmem
  exact gpv_zeroHash_verify_le T keys.1 msg r eStar cache signed hinv

/-- Constant `0`-query forger returning `(msg, (fun _ => false, 0))` for any fixed target message
`msg : M`. Attains the exact `2 ^ (-(w * n))` guessing bound of
`succProbability_gpvEufCmaGame_zeroHash_le`. -/
@[expose] noncomputable def gpvConstZeroForger (n m w lam : ℕ) {M : Type} (msg : M) :
    ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure (msg, (fun _ => false, 0))

/-- `gpvConstZeroForger` makes zero signing queries and zero hash queries. -/
theorem gpvConstZeroForger_callBounded (n m w lam : ℕ) {M : Type} (msg : M) :
    (gpvConstZeroForger n m w lam msg).CallBounded 0 0 :=
  fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- **Exact sharpness of the `0`-hash-query bound**: `gpvConstZeroForger` succeeds against
`gpvSigSchemeIdeal` with probability exactly `((2 : ℝ≥0) ^ (w * n))⁻¹` for every `T`. -/
theorem succProbability_gpvEufCmaGame_constZeroForger {n m w lam bound : ℕ}
    {Trapdoor M : Type} [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor) (msg : M) :
    Game.succProbability
        (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
          (gpvConstZeroForger n m w lam msg)) =
      ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  have hgame :
      (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
        (gpvConstZeroForger n m w lam msg)) true = ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
    have hone : ∀ A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)),
        (((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
          ((gpvSigSchemeIdeal T M lam bound).verify A msg (fun _ => false, 0))).run []).bind
            fun verified => PMF.pure (verified.1 && !([].contains msg))) true =
          ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := fun A => by
      have hsyn0 : gpvSyndromeOf A 0 = 0 := by
        have hcast : castVector w (0 : Fin m → ℤ) = 0 := funext fun _ => by simp [castVector]
        simp [gpvSyndromeOf, hcast]
      have hzero : ∀ i, ((0 : Fin m → ℤ) i).natAbs ≤ bound := fun _ => by simp
      have happly :
          ((PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun u =>
            PMF.pure (decide (gpvSyndromeOf A 0 = u ∧ ∀ i, ((0 : Fin m → ℤ) i).natAbs ≤ bound)))
              true =
            (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) 0 := by
        simp only [hsyn0, hzero, implies_true, and_true, PMF.bind_apply, PMF.pure_apply,
          tsum_fintype]
        rw [Finset.sum_eq_single (0 : Fin n → ZMod (2 ^ w))]
        · simp
        · intro u _ hu
          have hne : (0 : Fin n → ZMod (2 ^ w)) ≠ u := hu.symm
          simp [hne]
        · simp
      simp only [gpvSigSchemeIdeal, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, List.contains_nil, Bool.not_false, Bool.and_true]
      change (((ROMSignature.oracle (Fin n → ZMod (2 ^ w)) (msg, fun _ => false)).run []).bind
        fun a => PMF.pure (decide (gpvSyndromeOf A 0 = a.1 ∧
          ∀ i, ((0 : Fin m → ℤ) i).natAbs ≤ bound))) true = ((2 : ℝ≥0∞) ^ (w * n))⁻¹
      rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl)]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rw [happly, PMF.uniformOfFintype_apply]
      simp [← pow_mul]
    have hconst : ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
        (gpvConstZeroForger n m w lam msg) =
        (ProbComp.eval T.trapGen).bind fun keys =>
          ((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
            ((gpvSigSchemeIdeal T M lam bound).verify keys.1 msg (fun _ => false, 0))).run
              []).bind fun verified => PMF.pure (verified.1 && !([].contains msg)) := by
      simp only [ROMSignature.eufCmaGame, gpvSigSchemeIdeal, gpvConstZeroForger,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        OracleComp.run_interpret_pure]
    rw [hconst, PMF.bind_apply]
    simp only [hone, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, hgame,
    ENNReal.coe_inv (by positivity : (2 : ℝ≥0) ^ (w * n) ≠ 0), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Whenever `Within κ₀ r` admits the constant `(0, 0)`-query family `fun κ => gpvConstZeroForger`,
no `Game.SuccWithin` bound `ε κ₀ r < ((2 : ℝ≥0) ^ (w κ₀ * n κ₀))⁻¹` can hold. -/
theorem not_succWithin_gpvEufCmaGame_zeroHash_of_lt {Resource : Type*}
    {n m w lam : ℕ → ℕ} (bound : ℕ → ℕ) {Trapdoor : Type} {M : ℕ → Type}
    [∀ κ, DecidableEq (M κ)] (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) Trapdoor)
    (msg : ∀ κ, M κ)
    {Within : ℕ → Resource → GPVForgerFamily n m w lam M → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r : Resource)
    (hadmit : Within κ₀ r fun κ => gpvConstZeroForger (n κ) (m κ) (w κ) (lam κ) (msg κ))
    (hε : ε κ₀ r < ((2 : ℝ≥0) ^ (w κ₀ * n κ₀))⁻¹) :
    ¬ Game.SuccWithin (gpvEufCmaGameFamily bound T) Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r
    (fun κ => gpvConstZeroForger (n κ) (m κ) (w κ) (lam κ) (msg κ)) hadmit ?_
  simpa [gpvEufCmaGameFamily, succProbability_gpvEufCmaGame_constZeroForger] using hε

/-- When either `w = 0` or `n = 0`, `gpvConstZeroForger` breaks `gpvSigSchemeIdeal` with exact
probability `1` using zero signing and zero hash queries. -/
theorem succProbability_gpvEufCmaGame_constZeroForger_eq_one_of_eq_zero {n m w lam bound : ℕ}
    {Trapdoor M : Type} [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor) (msg : M)
    (hdeg : w = 0 ∨ n = 0) :
    Game.succProbability
        (ROMSignature.eufCmaGame (gpvSigSchemeIdeal T M lam bound)
          (gpvConstZeroForger n m w lam msg)) = 1 := by
  have hmul : w * n = 0 := by rcases hdeg with rfl | rfl <;> simp
  simp [succProbability_gpvEufCmaGame_constZeroForger, hmul]

/-- When `w κ₀ = 0` or `n κ₀ = 0`, no concrete bound `ε κ₀ r < 1` can hold for any admissibility
predicate `Within` admitting `gpvConstZeroForger`. Every `< 1` EUF-CMA bound therefore needs both
`1 ≤ w κ₀` and `1 ≤ n κ₀`. -/
theorem not_succWithin_gpvEufCmaGame_degenerate_dim {Resource : Type*}
    {n m w lam : ℕ → ℕ} (bound : ℕ → ℕ) {Trapdoor : Type} {M : ℕ → Type}
    [∀ κ, DecidableEq (M κ)] (T : ∀ κ, GPVTrapdoor (n κ) (m κ) (w κ) Trapdoor)
    (msg : ∀ κ, M κ)
    {Within : ℕ → Resource → GPVForgerFamily n m w lam M → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ₀ : ℕ) (r : Resource) (hdeg : w κ₀ = 0 ∨ n κ₀ = 0)
    (hadmit : Within κ₀ r fun κ => gpvConstZeroForger (n κ) (m κ) (w κ) (lam κ) (msg κ))
    (hε : ε κ₀ r < 1) :
    ¬ Game.SuccWithin (gpvEufCmaGameFamily bound T) Within ε := by
  have hmul : w κ₀ * n κ₀ = 0 := by rcases hdeg with h | h <;> simp [h]
  exact not_succWithin_gpvEufCmaGame_zeroHash_of_lt bound T msg κ₀ r hadmit
    (by simpa [hmul] using hε)

end ZeroHashBounds

end Cslib.Crypto.GPVSignature
