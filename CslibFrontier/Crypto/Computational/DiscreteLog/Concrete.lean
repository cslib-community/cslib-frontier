/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Attacks and Finite-Control Bounds for Discrete Logarithms

Explicit zero-guessing attack `PrimeOrderGroupFamily.dlogZeroGuesser` and finite-control
`ControlProfile` admissibility `PrimeOrderGroupFamily.WithinDiscreteLogControl` for
`CslibFrontier/Crypto/Computational/DiscreteLog.lean`:

* `dlogZeroGuesser` is uniform strict PPT (`isPPTOn_dlogZeroGuesser`) and succeeds in
  `F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹` whenever every group in
  `(setup n).support` has order at most `M` (`inv_le_succProbability_discreteLogGame_zeroGuesser`).
* `WithinDiscreteLogControl` bounds `discreteLogGame` solvers by finite-control
  `ControlTime.ControlProfile` (`WithinControlProfile F.encDiscreteLogInput encBits`) and
  recovers asymptotic `PrimeOrderGroupFamily.DiscreteLog` when the error surface is negligible for
  every polynomially bounded step profile (`discreteLog_of_controlWithin`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dlogZeroGuesser`: constant discrete-logarithm guesser
  outputting `[]` (`0 : ZMod q`).
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDiscreteLogControl`: finite-control `ControlProfile`
  admissibility predicate for word-level discrete-logarithm solvers.
* `Cslib.Crypto.PrimeOrderGroupFamily.findExp`: bounded exhaustive discrete-logarithm search
  over `0..M`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlogZeroGuesser`: uniform strict PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_le_succProbability_discreteLogGame_zeroGuesser`:
  `(M : ℝ≥0)⁻¹` guessing lower bound on `discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.DiscreteLog` from finite-control `WithinDiscreteLogControl` bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_findExp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.natCast_findExp_eq`: polynomial-time and `ZMod` correctness
  lemmas for `findExp`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Constant discrete-logarithm guesser outputting `[]` (representing `0 : ZMod q`). -/
@[expose] def dlogZeroGuesser (_ : ℕ) (_ : F.Desc × List Bool) : ProbComp (List Bool) :=
  pure []

/-- `F.dlogZeroGuesser` is uniform strict PPT. -/
theorem isPPTOn_dlogZeroGuesser :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dlogZeroGuesser input.1 input.2) :=
  (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

/-- Across any setup producing groups of order at most `M`, `F.dlogZeroGuesser` wins
`F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_discreteLogGame_zeroGuesser (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [discreteLogGame, dlogZeroGuesser, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  simp only [show (ofBits [] : ZMod (F.order d)) = 0 from Nat.cast_zero, PMF.bind_apply]
  rw [tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [Ne.symm hα]]
  simpa [PMF.uniformOfFintype_apply, ZMod.card] using
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))

/-- A discrete-logarithm solver over `F` runs within finite-control profile `B` on
`F.encDiscreteLogInput`. -/
abbrev WithinDiscreteLogControl (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encDiscreteLogInput encBits n B fun p => adversary p.1 p.2

/-- Recover asymptotic `PrimeOrderGroupFamily.DiscreteLog` from finite-control
`WithinDiscreteLogControl` bounds that are negligible for every polynomially bounded step
profile. -/
theorem discreteLog_of_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.DiscreteLog setup := by
  intro adv hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hdlog n b adv (hw n)

-- Checked input-reading non-vacuity witness for `WithinDiscreteLogControl`: doubling the
-- encoded group element `w` under group parameters `d` reads both `d` and `w` across all `n`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinDiscreteLogControl n B fun _ input =>
        pure (F.add (input.1, input.2, input.2)) := by
  have hsnd : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => p.2)
      F.encDiscreteLogInput (encProd F.encDesc encBits) :=
    ComputableInPolyTime.snd encUnary (encProd F.encDesc encBits)
  exact exists_withinControlProfile_of_isPPTOn
    (F.computableInPolyTime_add_comp hsnd.fst' hsnd.snd' hsnd.snd').isPPTOn

/-- Bounded exhaustive discrete-logarithm search over `0..M` for encoded group element `w` in
`F.Carrier d`: returns the largest `k ≤ M` matching `k • g = w` via `F.smul`, or `0` if none
matches. -/
@[expose] def findExp (d : F.Desc) (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if F.smul (d, k + 1, F.encode d (F.generator d)) == w then k + 1
    else findExp d w k

/-- For any fixed search bound `M`, `F.findExp` is computable in polynomial time in computed
group parameters `d` and target element word `w`. -/
@[fun_prop] theorem computableInPolyTime_findExp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {w : α → List Bool} (M : ℕ)
    (hd : ComputableInPolyTime d enc F.encDesc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => F.findExp (d a) (w a) M) enc encNat := by
  induction M with
  | zero => dsimp only [findExp]; fun_prop
  | succ k ih =>
    dsimp only [findExp]
    have hsmul : ComputableInPolyTime
        (fun a => F.smul (d a, k + 1, F.encode (d a) (F.generator (d a)))) enc encBits := by
      fun_prop
    exact ComputableInPolyTime.ite (hsmul.beq hw) (.const (k + 1)) ih

/-- For any scalar `s : ZMod (F.order d)` with `s.val ≤ k`,
`F.findExp d (F.encode d (s • F.generator d)) k` recovers `s` in `ZMod (F.order d)`. -/
theorem natCast_findExp_eq (d : F.Desc) (s : ZMod (F.order d)) :
    ∀ k : ℕ, s.val ≤ k →
      (F.findExp d (F.encode d (s • F.generator d)) k : ZMod (F.order d)) = s
  | 0, hle => by
    have hs : s = 0 := by rw [← ZMod.natCast_zmod_val s, Nat.le_zero.mp hle, Nat.cast_zero]
    simp [findExp, hs]
  | k + 1, hle => by
    dsimp only [findExp]
    by_cases hmatch : (F.smul (d, k + 1, F.encode d (F.generator d)) ==
        F.encode d (s • F.generator d)) = true
    · simp only [hmatch, ↓reduceIte]
      have heq : F.encode d (((k + 1 : ℕ) : ZMod (F.order d)) • F.generator d) =
          F.encode d (s • F.generator d) :=
        (F.smul_encode d (k + 1) (F.generator d)).symm.trans (beq_iff_eq.mp hmatch)
      exact F.smul_generator_injective d (F.encode_injective d heq)
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
      have hne : s.val ≠ k + 1 := by
        intro hval
        apply hmatch
        rw [beq_iff_eq, F.smul_encode, ← hval, ZMod.natCast_zmod_val]
      exact natCast_findExp_eq d s k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle hne))

end Cslib.Crypto.PrimeOrderGroupFamily
