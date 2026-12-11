/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG
public import CslibFrontier.Computability.BranchingProgram.Regular
public import CslibFrontier.Crypto.Primitives.PRG.Deterministic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.PRG.PolarizingWalk
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.BranchingProgram.FourierGrowth
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarizing Random Walk PRGs for Unknown-Order Permutation & Width-2 ROBPs

Step-level instantiation of the polarizing random walk framework
(`CslibFrontier.Probability.PRG.PolarizingWalk`, after [ChattopadhyayHatamiHosseiniLovett2019],
*Theory of Computing* 15(10), 2019) with the Alon–Goldreich–Håstad–Peralta powering small-bias
spaces (`CslibFrontier.Probability.SmallBias.Powering`, [AlonGoldreichHastadPeralta1992]) and the
unknown-order ROBP Fourier `ℓ₁` growth theorems
(`CslibFrontier.Computability.BranchingProgram.FourierGrowth`, after
[ReingoldSteinkeVadhan2013], *APPROX/RANDOM* 2013, LNCS 8096; and
`CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG`, [ForbesKelley2018]). No
`register_result` source-locator check is claimed here.

## Constructions, seed lengths, and comparison

* **Explicit parameter schedule (`polarizingSteps`, `polarizingHalfBits`, `polarizingSeedLen`,
  `polarizingPoweringGen`):**
  For output length `n`, Fourier `ℓ₁` parameters `B ≥ 0`, `t ≥ 1`, and error `ε > 0`:
  - `m = polarizingSteps n t ε = ⌈64 * t² * log (max 1 (2n / ε))⌉₊ + 1` steps;
  - `k = polarizingHalfBits n B t ε` half-bits per `Powering` step (`2k` bits per step);
  - total seed length `polarizingSeedLen n B t ε = m * (2 * k)` bits, satisfying
    `O(t² · log(n / ε) · log(n · t · (B + 1) / ε))` (`polarizingSeedLen_le`).

  **Seed-length deviation from [ChattopadhyayHatamiHosseiniLovett2019]:** Because each step draws
  a full-length AGHP small-bias sample (`SmallBias.Powering`), `polarizingSeedLen` achieves
  `O(t² · log(n / ε) · log(n · t · (B + 1) / ε))`, which is **weaker** than the sharper
  `O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of
  [ChattopadhyayHatamiHosseiniLovett2019] obtained via truncated/almost-`k`-wise fractional PRGs.
* **Unknown-order permutation width-`w` ROBPs (`polarizingPRGOfField_fools_permROBP`,
  `polarizingSeedLen_permROBP_le`):**
  Fools EVERY width-`w` permutation ROBP (`ReadOnceProgram.IsPermutation`) under EVERY coordinate
  permutation `π : Equiv.Perm (Fin n)` within error `ε`, with seed length
  `O(w⁴ · log(n / ε) · log(n · w / ε))` bits — strictly independent of variable order `π`,
  complementing the known-order BRRY/KNP generator in `CslibFrontier.Crypto.Primitives.PRG.BRRY`.
  Compared with the library's unknown-order general width-`w` generator
  (`ForbesKelleyPRG.fkGen_fools_evalPerm` / `exists_forbesKelleyPRG_logBound`, seed
  `O(log(n + w + 1 / ε) · log² n)`), the polarizing PRG wins in the regime of constant `w` with
  `w⁴ · log(n / ε) ≪ log² n` (when `ε` is not too tiny, saving up to a `log n` factor).
* **Unknown-order general width-2 ROBPs (`polarizingPRGOfField_fools_widthTwoROBP`,
  `polarizingSeedLen_widthTwo_le`):**
  Fools EVERY width-`≤ 2` ROBP under EVERY coordinate permutation `π` within error `ε`, with seed
  length `O(log²(n / ε))` bits (reusing `ForbesKelleyPRG.fourierLevelL1_evalPerm_bitVal_le_one`
  directly).
  *(Note: `ForbesKelleyPRG.lean` already obtains `O(log(n / ε))` seed length for width-2 ROBPs via
  a single small-bias sample; `polarizingPRGOfField_fools_widthTwoROBP` is an explicit
  instantiation showcasing the general polarizing-walk framework rather than improving the width-2
  seed.)*

## Main definitions

* `Cslib.Crypto.PRG.IsUnknownOrderPermROBPTest`,
  `Cslib.Crypto.PRG.IsUnknownOrderWidthTwoROBPTest`: unknown-order permutation and width-2 ROBP
  test classes.
* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSteps`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingHalfBits`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingBitGen`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPoweringGen`: parameter schedule and concrete
  algebraic `Powering`-backed bit-string polarizing walk generator.

## Main results

* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen_le`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen_permROBP_le`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingSeedLen_widthTwo_le`: explicit seed-length upper
  bounds.
* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRGOfField_fools_boundedFourierL1`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRGOfField_fools_permROBP`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRGOfField_fools_widthTwoROBP`: primary concrete
  algebraic (`polarizingPoweringGen`) fooling and `Generator.Secure` theorems parametrized by an
  additive finite-field bit encoding `bits : F ≃+ BitString (polarizingHalfBits ...)`.
* `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRG_fools_boundedFourierL1`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRG_fools_permROBP`,
  `Cslib.Crypto.PRG.UnknownOrderROBP.polarizingPRG_fools_widthTwoROBP`: derived existential
  corollaries witnessing field existence (see scope note below).

## Scope note on explicitness and regularity

* **Distributional / algebraic scope:** Matching
  `CslibFrontier.Probability.SmallBias.Powering` and
  `CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG`, `polarizingPoweringGen` is an
  algebraic generator parametrized by an additive finite-field bit encoding `bits` and real-valued
  walk coordinates `Fin n → ℝ` (`roundSign` compares real numbers against `0`); uniform
  machine-level `ComputableInPolyTime` on `MultiTapeTM` (requiring fixed-point walk discretization
  and explicit binary-field arithmetic) is not certified here and remains open. The derived bare
  existential corollaries (`polarizingPRG_fools_boundedFourierL1`,
  `polarizingPRG_fools_permROBP`, `polarizingPRG_fools_widthTwoROBP`) merely witness field
  existence at those degrees; taken as bare `∃ G` statements over finite test classes alone, they
  are strictly weaker than the non-constructive probabilistic counting bound
  `O(log(n w) + log(1 / ε))` (cf.
  `CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.NonExplicitPRG`).
* **Why permutation rather than general regular ROBPs:** As formalized in
  `CslibFrontier.Computability.BranchingProgram.FourierGrowth.exists_regular_not_isRegular_mask`,
  general regular ROBPs are not closed under coordinate restrictions, whereas permutation ROBPs
  and general width-2 ROBPs are.

## References

* [E. Chattopadhyay, P. Hatami, K. Hosseini, S. Lovett, *Pseudorandom Generators from Polarizing
  Random Walks*, Theory of Computing 15(10), 2019][ChattopadhyayHatamiHosseiniLovett2019]
* [O. Reingold, T. Steinke, S. Vadhan, *Pseudorandomness for Regular Branching Programs via
  Fourier Analysis*, APPROX/RANDOM 2013, LNCS 8096][ReingoldSteinkeVadhan2013]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
* [M. A. Forbes and Z. Kelley, *Pseudorandom Generators for Read-Once Branching Programs, in Any
  Order*, FOCS 2018][ForbesKelley2018]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib.BitString Cslib.BranchingPrograms Cslib.Probability
open Cslib.Probability.PolarizingWalk Finset
open scoped BigOperators NNReal

/-! ### Section 1: Admissible unknown-order ROBP test classes -/

/-- Tests on `BitString L` computed by width-`w` permutation read-once branching programs under
an arbitrary unknown coordinate order `π : Equiv.Perm (Fin L)`. -/
@[expose] def IsUnknownOrderPermROBPTest {L : ℕ} (w : ℕ)
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ (P : ReadOnceProgram L (Fin w) Bool) (π : Equiv.Perm (Fin L)),
    P.IsPermutation ∧ adversary = fun x => PMF.pure (P.evalPerm π x)

/-- Tests on `BitString L` computed by general width-2 read-once branching programs under an
arbitrary unknown coordinate order `π : Equiv.Perm (Fin L)`. -/
@[expose] def IsUnknownOrderWidthTwoROBPTest {L : ℕ}
    (adversary : Adversary (BitString L)) : Prop :=
  ∃ (P : ReadOnceProgram L (Fin 2) Bool) (π : Equiv.Perm (Fin L)),
    adversary = fun x => PMF.pure (P.evalPerm π x)

/-- Non-vacuity witness for the admitted unknown-order test classes: the width-2 parity ROBP
under any permutation `π` lies in both `IsUnknownOrderPermROBPTest 2` and
`IsUnknownOrderWidthTwoROBPTest`, and genuinely depends on its input when `1 ≤ L`. -/
private example {L : ℕ} (hL : 1 ≤ L) (π : Equiv.Perm (Fin L)) :
    let P : ReadOnceProgram L (Fin 2) Bool :=
      { start := 0
        step := fun _ s b => if b then 1 - s else s
        accept := fun s => s == 1 }
    IsUnknownOrderPermROBPTest 2 (fun x => PMF.pure (P.evalPerm π x)) ∧
      IsUnknownOrderWidthTwoROBPTest (fun x => PMF.pure (P.evalPerm π x)) ∧
      P.evalPerm π (fun _ => false) ≠ P.evalPerm π (fun i => decide (i = π ⟨0, hL⟩)) := by
  intro P
  have hperm : P.IsPermutation := by
    intro _ b
    cases b
    · exact Function.bijective_id
    · refine ⟨fun u v huv => ?_, fun v => ⟨1 - v, ?_⟩⟩
      · fin_cases u <;> fin_cases v <;> simp_all [P]
      · fin_cases v <;> simp [P]
  have hfold_false : ∀ (k : ℕ) (s : Fin 2) (f : Fin k → Bool),
      (∀ i, f i = false) → Fin.foldl k (fun s i => if f i then 1 - s else s) s = s := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro s f hf
      rw [Fin.foldl_succ_last, hf (Fin.last k)]
      exact ih s (fun i => f i.castSucc) (fun i => hf i.castSucc)
  have h0 : P.evalPerm π (fun _ => false) = false := by
    have hs : P.finalState (fun i => (fun _ => false) (π i)) = 0 :=
      hfold_false L 0 (fun _ => false) (fun _ => rfl)
    rw [ReadOnceProgram.evalPerm, ReadOnceProgram.eval, hs]
    rfl
  have h1 : P.evalPerm π (fun i => decide (i = π ⟨0, hL⟩)) = true := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    have hs : P.finalState (fun i => decide (π i = π ⟨0, hL⟩)) = 1 := by
      have h0eq : (⟨0, hL⟩ : Fin (m + 1)) = 0 := rfl
      change Fin.foldl (m + 1) (fun s i => if decide (π i = π ⟨0, hL⟩) then 1 - s else s) 0 = 1
      rw [Fin.foldl_succ]
      simp only [Equiv.apply_eq_iff_eq, h0eq, decide_true, ↓reduceIte]
      rw [hfold_false m (1 - 0) _ (fun i => by simp [Fin.succ_ne_zero])]
      rfl
    rw [ReadOnceProgram.evalPerm, ReadOnceProgram.eval, hs]
    rfl
  exact ⟨⟨P, π, hperm, rfl⟩, ⟨P, π, rfl⟩, by rw [h0, h1]; decide⟩

/-- `Fools` on `bitVal ℝ ∘ test` is equivalent to PRG distinguishing `Generator.advantage ≤ ε`
against the deterministic test `fun x => PMF.pure (test x)`. -/
theorem fools_bitVal_iff_advantage_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {L : ℕ} (G : Generator Seed (BitString L)) (test : BitString L → Bool) (ε : ℝ) :
    Fools ((PMF.uniformOfFintype Seed).map G) ε (fun x => bitVal ℝ (test x)) ↔
      G.advantage (fun x => PMF.pure (test x)) ≤ ε := by
  have hreal :
      ∑ x : BitString L, ((PMF.uniformOfFintype Seed).map G x).toReal * bitVal ℝ (test x) =
        (G.realExperiment (fun x => PMF.pure (test x)) true).toReal := by
    rw [Probability.PMF.sum_uniformOfFintype_map_mul, Generator.toReal_realExperiment_pure]
    have hbit (z : Seed) : bitVal ℝ (test (G z)) = if test (G z) = true then (1 : ℝ) else 0 := by
      cases test (G z) <;> simp [bitVal]
    simp_rw [hbit]
    exact Fintype.expect_boole (𝕜 := ℝ) (fun z : Seed => test (G z) = true)
  have hideal :
      𝔼 x : BitString L, bitVal ℝ (test x) =
        (Generator.idealExperiment (fun x => PMF.pure (test x)) true).toReal := by
    rw [Generator.toReal_idealExperiment_pure]
    have hbit (x : BitString L) : bitVal ℝ (test x) = if test x = true then (1 : ℝ) else 0 := by
      cases test x <;> simp [bitVal]
    simp_rw [hbit]
    exact Fintype.expect_boole (𝕜 := ℝ) (fun x : BitString L => test x = true)
  rw [Fools, Generator.advantage, hreal, hideal]

namespace UnknownOrderROBP

/-! ### Section 2: Explicit parameter schedule and bit-string packaging -/

/-- Number of polarizing walk steps for length `n`, Fourier growth base `t ≥ 1`, and error
`ε > 0`: `⌈64 * t² * log (max 1 (2n / ε))⌉₊ + 1`. -/
@[expose] noncomputable def polarizingSteps (n : ℕ) (t ε : ℝ) : ℕ :=
  Nat.ceil (64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε))) + 1

/-- Half the seed length per `Powering` small-bias step for length `n`, Fourier parameters `B, t`,
and error `ε > 0`. -/
@[expose] noncomputable def polarizingHalfBits (n : ℕ) (B t ε : ℝ) : ℕ :=
  Nat.clog 2
    (max 2
      (Nat.ceil
        (max (32 * (n : ℝ) * t)
          (2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε))))

/-- Total seed bit length of the `Powering`-backed polarizing random walk PRG:
`polarizingSteps n t ε * (2 * polarizingHalfBits n B t ε)`. -/
@[expose] noncomputable def polarizingSeedLen (n : ℕ) (B t ε : ℝ) : ℕ :=
  polarizingSteps n t ε * (2 * polarizingHalfBits n B t ε)

/-- Bit-string packaged polarizing random walk generator from `m * s` seed bits to `n` output
bits via `blocksEquiv`. -/
@[expose] noncomputable def polarizingBitGen {n m s : ℕ} (α : ℝ)
    (stepGen : Fin m → BitString s → BitString n) :
    Generator (BitString (m * s)) (BitString n) :=
  ⟨fun seed => polarizingWalk α stepGen (blocksEquiv seed)⟩

/-- Concrete algebraic `Powering`-backed polarizing random walk generator from
`polarizingSeedLen n B t ε` seed bits to `n` output bits, parametrized by an additive finite-field
bit encoding `bits : F ≃+ BitString (polarizingHalfBits n B t ε)`.

Matching `Powering.powering` and `ForbesKelleyPRG.fkGen`, this is the concrete algebraic
sample-space construction parametrized by `bits`; uniform machine-level `ComputableInPolyTime`
(explicit binary-field arithmetic and fixed-point walk discretization on `MultiTapeTM`) is not
certified here. -/
@[expose] noncomputable def polarizingPoweringGen {F : Type*} [Field F]
    (n : ℕ) (B t ε : ℝ) (bits : F ≃+ BitString (polarizingHalfBits n B t ε)) :
    Generator (BitString (polarizingSeedLen n B t ε)) (BitString n) :=
  polarizingBitGen (1 / (2 * t)) fun _ s =>
    powering bits n
      (bits.symm fun i => s ⟨i.val, by omega⟩,
       bits.symm fun i => s ⟨polarizingHalfBits n B t ε + i.val, by omega⟩)

private theorem one_le_polarizingSteps (n : ℕ) (t ε : ℝ) : 1 ≤ polarizingSteps n t ε :=
  Nat.le_add_left 1 _

private theorem polarizingSteps_ge {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) ≤ (polarizingSteps n t ε : ℝ) := by
  unfold polarizingSteps
  have hpos : (0 : ℝ) < 2 * (n : ℝ) / ε := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hlog : Real.log (2 * (n : ℝ) / ε) ≤ Real.log (max 1 (2 * (n : ℝ) / ε)) :=
    Real.log_le_log hpos (le_max_right 1 _)
  have hmul : 64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) ≤
      64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hceil : 64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε)) ≤
      (Nat.ceil (64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε))) : ℝ) :=
    Nat.le_ceil _
  cast_linarith

private theorem polarizingHalfBits_ne_zero (n : ℕ) (B t ε : ℝ) :
    polarizingHalfBits n B t ε ≠ 0 := by
  unfold polarizingHalfBits
  exact Nat.ne_of_gt (Nat.clog_pos one_lt_two (le_max_left 2 _))

private theorem bias_powering_le_polarizing (n : ℕ) {B t ε : ℝ}
    (hB : 0 ≤ B) (ht : 1 ≤ t) (hε : 0 < ε) :
    ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ polarizingHalfBits n B t ε ≤ (1 / (2 * t)) / 16 ∧
      ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ polarizingHalfBits n B t ε ≤
        ε / (2 * (polarizingSteps n t ε : ℝ) * (B + 1)) := by
  set m := polarizingSteps n t ε
  set k := polarizingHalfBits n B t ε
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast one_le_polarizingSteps n t ε
  have hpow_nat :
      Nat.ceil (max (32 * (n : ℝ) * t) (2 * (n : ℝ) * (m : ℝ) * (B + 1) / ε)) ≤ 2 ^ k :=
    (le_max_right 2 _).trans (Nat.le_pow_clog one_lt_two _)
  have hpow_real :
      max (32 * (n : ℝ) * t) (2 * (n : ℝ) * (m : ℝ) * (B + 1) / ε) ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast hpow_nat)
  have h1 : 32 * (n : ℝ) * t ≤ (2 : ℝ) ^ k := (le_max_left _ _).trans hpow_real
  have h2 : 2 * (n : ℝ) * (m : ℝ) * (B + 1) / ε ≤ (2 : ℝ) ^ k := (le_max_right _ _).trans hpow_real
  have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  constructor
  · calc ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
        ≤ (n : ℝ) / (2 : ℝ) ^ k := by gcongr
      _ ≤ (1 / (2 * t)) / 16 := by
          have hrhs : (1 / (2 * t)) / 16 = 1 / (32 * t) := by field_simp; ring
          rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  · calc ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
        ≤ (n : ℝ) / (2 : ℝ) ^ k := by gcongr
      _ ≤ ε / (2 * (m : ℝ) * (B + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2' : 2 * (n : ℝ) * (m : ℝ) * (B + 1) ≤ (2 : ℝ) ^ k * ε :=
            (div_le_iff₀ hε).1 h2
          linarith

private lemma map_uniformOfFintype_polarizingBitGen {n m s : ℕ} (α : ℝ)
    (stepGen : Fin m → BitString s → BitString n) :
    (PMF.uniformOfFintype (BitString (m * s))).map (polarizingBitGen α stepGen) =
      (PMF.uniformOfFintype (Fin m → BitString s)).map (polarizingWalk α stepGen) := by
  relabel_uniform (blocksEquiv : BitString (m * s) ≃ (Fin m → BitString s))

/-! ### Section 3: Explicit seed-length upper bounds -/

private lemma clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two a) (Nat.le_pow_clog one_lt_two b)

private lemma clog_pow_two_mul_le (c a : ℕ) :
    Nat.clog 2 (2 ^ c * a) ≤ c + Nat.clog 2 a := by
  refine (clog_mul_le (2 ^ c) a).trans ?_
  rw [Nat.clog_pow 2 c one_lt_two]

/-- Upper bound on the step count:
`polarizingSteps n t ε ≤ 64 * t² * log (max 1 (2n / ε)) + 2`. -/
theorem polarizingSteps_le (n : ℕ) (t ε : ℝ) :
    (polarizingSteps n t ε : ℝ) ≤
      64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε)) + 2 := by
  unfold polarizingSteps
  have hnn : 0 ≤ 64 * t ^ 2 * Real.log (max 1 (2 * (n : ℝ) / ε)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
  have hlt := Nat.ceil_lt_add_one hnn
  cast_linarith

/-- Explicit seed-length upper bound for the abstract `Powering`-backed polarizing PRG:
for `1 ≤ n`, `0 ≤ B`, `1 ≤ t`, `0 < ε ≤ 1`,
`polarizingSeedLen n B t ε = O(t² * log (n / ε) * log (n * t * (B + 1) / ε))`. -/
theorem polarizingSeedLen_le {n : ℕ} (hn : 1 ≤ n) {B t ε : ℝ}
    (hB : 0 ≤ B) (ht : 1 ≤ t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (polarizingSeedLen n B t ε : ℝ) ≤
      (64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (18 + 4 * (Nat.clog 2
          (max 2 (n * Nat.ceil t * Nat.ceil (B + 1) * (Nat.ceil (1 / ε) + 1))) : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2ne_ge1 : 1 ≤ 2 * (n : ℝ) / ε := by
    rw [one_le_div hε0]; linarith
  have hmax_eq : max 1 (2 * (n : ℝ) / ε) = 2 * (n : ℝ) / ε := max_eq_right h2ne_ge1
  have hsteps_le : (polarizingSteps n t ε : ℝ) ≤ 64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) + 2 := by
    simpa only [hmax_eq] using polarizingSteps_le n t ε
  have hlog_le : Real.log (2 * (n : ℝ) / ε) ≤ 2 * (n : ℝ) / ε := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) / ε)
    linarith
  have hm_lin : (polarizingSteps n t ε : ℝ) ≤ 130 * t ^ 2 * (n : ℝ) / ε := by
    have h1 : 64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) ≤ 64 * t ^ 2 * (2 * (n : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h128 : 64 * t ^ 2 * (2 * (n : ℝ) / ε) = 128 * t ^ 2 * (n : ℝ) / ε := by ring
    have h2 : (2 : ℝ) ≤ 2 * t ^ 2 * (n : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    have hsum : 128 * t ^ 2 * (n : ℝ) / ε + 2 * t ^ 2 * (n : ℝ) / ε =
        130 * t ^ 2 * (n : ℝ) / ε := by ring
    linarith
  set invE : ℕ := Nat.ceil (1 / ε) + 1
  set tN : ℕ := Nat.ceil t
  set bN : ℕ := Nat.ceil (B + 1)
  set K : ℕ := max 2 (n * tN * bN * invE)
  have hinvE : 1 / ε ≤ (invE : ℝ) := by
    have := Nat.le_ceil (1 / ε)
    dsimp only [invE]
    cast_linarith
  have htN : t ≤ (tN : ℝ) := Nat.le_ceil t
  have hbN : B + 1 ≤ (bN : ℝ) := Nat.le_ceil (B + 1)
  have htN1 : (1 : ℝ) ≤ (tN : ℝ) := ht.trans htN
  have hbN1 : (1 : ℝ) ≤ (bN : ℝ) := (by linarith : (1 : ℝ) ≤ B + 1).trans hbN
  have hinvE1 : (1 : ℝ) ≤ (invE : ℝ) := by
    have : 1 ≤ invE := Nat.le_add_left 1 _
    exact_mod_cast this
  have hK_ge : (n : ℝ) * (tN : ℝ) * (bN : ℝ) * (invE : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast le_max_right 2 (n * tN * bN * invE)
  have harg_le :
      max (32 * (n : ℝ) * t) (2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε) ≤
        ((2 ^ 9 * (K * K) : ℕ) : ℝ) := by
    have hK_sq : (n : ℝ) ^ 2 * t ^ 2 * (B + 1) / ε ^ 2 ≤ (K : ℝ) ^ 2 := by
      have hdiv : (n : ℝ) ^ 2 * t ^ 2 * (B + 1) / ε ^ 2 =
          ((n : ℝ) * t * (1 / ε)) ^ 2 * (B + 1) := by field_simp
      rw [hdiv]
      have hbase : (n : ℝ) * t * (1 / ε) ≤ (n : ℝ) * (tN : ℝ) * (invE : ℝ) := by
        have h1 : (n : ℝ) * t ≤ (n : ℝ) * (tN : ℝ) := by gcongr
        exact mul_le_mul h1 hinvE (by positivity) (by positivity)
      have hsq : ((n : ℝ) * t * (1 / ε)) ^ 2 ≤ ((n : ℝ) * (tN : ℝ) * (invE : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
      have hb_le : B + 1 ≤ (bN : ℝ) ^ 2 := by nlinarith
      calc ((n : ℝ) * t * (1 / ε)) ^ 2 * (B + 1)
          ≤ ((n : ℝ) * (tN : ℝ) * (invE : ℝ)) ^ 2 * (bN : ℝ) ^ 2 :=
            mul_le_mul hsq hb_le (by linarith) (by positivity)
        _ = ((n : ℝ) * (tN : ℝ) * (bN : ℝ) * (invE : ℝ)) ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hK_ge 2
    have hcast : ((2 ^ 9 * (K * K) : ℕ) : ℝ) = 512 * (K : ℝ) ^ 2 := by push_cast; ring
    rw [hcast]
    refine max_le ?_ ?_
    · have hnt : (n : ℝ) * t ≤ (n : ℝ) ^ 2 * t ^ 2 * (B + 1) / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hnt_nn : 0 ≤ (n : ℝ) * t := by positivity
        have hnt_le : (n : ℝ) * t * ε ^ 2 ≤ (n : ℝ) * t := by nlinarith
        have hsq_le : (n : ℝ) * t ≤ (n : ℝ) ^ 2 * t ^ 2 := by
          have : 1 ≤ (n : ℝ) * t := by nlinarith
          nlinarith
        have hB1 : (1 : ℝ) ≤ B + 1 := by linarith
        nlinarith
      nlinarith
    · have hmul : 2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε ≤
          2 * (n : ℝ) * (130 * t ^ 2 * (n : ℝ) / ε) * (B + 1) / ε := by gcongr
      have heq : 2 * (n : ℝ) * (130 * t ^ 2 * (n : ℝ) / ε) * (B + 1) / ε =
          260 * ((n : ℝ) ^ 2 * t ^ 2 * (B + 1) / ε ^ 2) := by ring
      linarith
  have hceil_le :
      max 2 (Nat.ceil (max (32 * (n : ℝ) * t)
        (2 * (n : ℝ) * (polarizingSteps n t ε : ℝ) * (B + 1) / ε))) ≤ 2 ^ 9 * (K * K) := by
    refine max_le ?_ (Nat.ceil_le.2 harg_le)
    have hK2 : 2 ≤ K := le_max_left 2 _
    nlinarith
  have hhalf_le : polarizingHalfBits n B t ε ≤ 9 + 2 * Nat.clog 2 K := by
    unfold polarizingHalfBits
    calc Nat.clog 2 _
        ≤ Nat.clog 2 (2 ^ 9 * (K * K)) := Nat.clog_mono_right 2 hceil_le
      _ ≤ 9 + Nat.clog 2 (K * K) := clog_pow_two_mul_le 9 (K * K)
      _ ≤ 9 + (Nat.clog 2 K + Nat.clog 2 K) := Nat.add_le_add_left (clog_mul_le K K) 9
      _ = 9 + 2 * Nat.clog 2 K := by omega
  have hhalf_real : (2 * polarizingHalfBits n B t ε : ℝ) ≤ 18 + 4 * (Nat.clog 2 K : ℝ) := by
    have : 2 * polarizingHalfBits n B t ε ≤ 18 + 4 * Nat.clog 2 K := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / ε) := Real.log_nonneg h2ne_ge1
  unfold polarizingSeedLen
  push_cast
  exact mul_le_mul hsteps_le hhalf_real (by positivity) (by positivity)

/-- Explicit `O(w⁴ * log (n / ε) * log (n * w / ε))` seed-length bound for unknown-order
width-`w` permutation ROBPs (`1 ≤ n`, `1 ≤ w`, `0 < ε ≤ 1`). -/
theorem polarizingSeedLen_permROBP_le {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (polarizingSeedLen n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε : ℝ) ≤
      (64 * (w : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (22 + 8 * (Nat.clog 2 (max 2 (n * w * (Nat.ceil (1 / ε) + 1))) : ℝ)) := by
  set t : ℝ := max 1 ((w : ℝ) ^ 2 / 4)
  have ht1 : 1 ≤ t := le_max_left 1 _
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have ht_le : t ≤ (w : ℝ) ^ 2 := max_le (by nlinarith) (by nlinarith)
  have hbase := polarizingSeedLen_le hn (B := 1) (t := t) (by norm_num) ht1 hε0 hε1
  have hceil_t : Nat.ceil t ≤ w * w := Nat.ceil_le.2 (by simpa [sq] using ht_le)
  have hceil_B : Nat.ceil ((1 : ℝ) + 1) = 2 := by norm_num
  set invE : ℕ := Nat.ceil (1 / ε) + 1
  set M : ℕ := max 2 (n * w * invE)
  have hprod_le :
      max 2 (n * Nat.ceil t * Nat.ceil ((1 : ℝ) + 1) * invE) ≤ 2 * (M * M) := by
    have hM2 : 2 ≤ M := le_max_left 2 _
    have hM_ge : n * w * invE ≤ M := le_max_right 2 _
    refine max_le (by nlinarith) ?_
    rw [hceil_B]
    have h1 : n * Nat.ceil t * 2 * invE ≤ 2 * (n * w * invE) * (n * w * invE) := by
      have hn1 : 1 ≤ n := hn
      have hinv1 : 1 ≤ invE := Nat.le_add_left 1 _
      have ha : n * Nat.ceil t ≤ n * (w * w) := Nat.mul_le_mul_left n hceil_t
      have hb : n * (w * w) * invE ≤ (n * w * invE) * (n * w * invE) := by
        calc n * (w * w) * invE
            = (n * w * invE) * w := by ring
          _ ≤ (n * w * invE) * (n * w * invE) := by
              refine Nat.mul_le_mul_left _ ?_
              calc w = 1 * w * 1 := by ring
                _ ≤ n * w * invE :=
                    Nat.mul_le_mul (Nat.mul_le_mul_right w hn1) hinv1
      calc n * Nat.ceil t * 2 * invE
          = 2 * (n * Nat.ceil t * invE) := by ring
        _ ≤ 2 * (n * (w * w) * invE) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right invE ha)
        _ ≤ 2 * ((n * w * invE) * (n * w * invE)) := Nat.mul_le_mul_left 2 hb
        _ = 2 * (n * w * invE) * (n * w * invE) := by ring
    calc n * Nat.ceil t * 2 * invE
        ≤ 2 * (n * w * invE) * (n * w * invE) := h1
      _ = 2 * ((n * w * invE) * (n * w * invE)) := by ring
      _ ≤ 2 * (M * M) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hM_ge hM_ge)
  have hclog_le :
      Nat.clog 2 (max 2 (n * Nat.ceil t * Nat.ceil ((1 : ℝ) + 1) * invE)) ≤
        1 + 2 * Nat.clog 2 M := by
    calc Nat.clog 2 _
        ≤ Nat.clog 2 (2 ^ 1 * (M * M)) := by
            simpa only [pow_one] using Nat.clog_mono_right 2 hprod_le
      _ ≤ 1 + Nat.clog 2 (M * M) := clog_pow_two_mul_le 1 (M * M)
      _ ≤ 1 + (Nat.clog 2 M + Nat.clog 2 M) := Nat.add_le_add_left (clog_mul_le M M) 1
      _ = 1 + 2 * Nat.clog 2 M := by omega
  have hclog_real :
      (Nat.clog 2 (max 2 (n * Nat.ceil t * Nat.ceil ((1 : ℝ) + 1) * invE)) : ℝ) ≤
        1 + 2 * (Nat.clog 2 M : ℝ) := by exact_mod_cast hclog_le
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / ε) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hε0]
    cast_linarith
  have ht2_le : t ^ 2 ≤ (w : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) ht_le 2
    linarith
  have hf1 : 64 * t ^ 2 * Real.log (2 * (n : ℝ) / ε) + 2 ≤
      64 * (w : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / ε) + 2 := by
    have hmul := mul_le_mul_of_nonneg_left ht2_le (by norm_num : (0 : ℝ) ≤ 64)
    have := mul_le_mul_of_nonneg_right hmul hlog_nn
    linarith
  have hf2 :
      18 + 4 * (Nat.clog 2 (max 2 (n * Nat.ceil t * Nat.ceil ((1 : ℝ) + 1) * invE)) : ℝ) ≤
        22 + 8 * (Nat.clog 2 M : ℝ) := by linarith
  exact hbase.trans (mul_le_mul hf1 hf2 (by positivity) (by positivity))

/-- Explicit `O(log² (n / ε))` seed-length bound for unknown-order width-2 ROBPs
(`1 ≤ n`, `0 < ε ≤ 1`). -/
theorem polarizingSeedLen_widthTwo_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (polarizingSeedLen n 1 1 ε : ℝ) ≤
      (64 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (22 + 4 * (Nat.clog 2 (max 2 (n * (Nat.ceil (1 / ε) + 1))) : ℝ)) := by
  have hbase := polarizingSeedLen_le hn (B := 1) (t := 1) (by norm_num) le_rfl hε0 hε1
  have hceil1 : Nat.ceil (1 : ℝ) = 1 := by norm_num
  have hceil2 : Nat.ceil ((1 : ℝ) + 1) = 2 := by norm_num
  set invE : ℕ := Nat.ceil (1 / ε) + 1
  set M : ℕ := max 2 (n * invE)
  have hprod_le : max 2 (n * Nat.ceil (1 : ℝ) * Nat.ceil ((1 : ℝ) + 1) * invE) ≤ 2 * M := by
    rw [hceil1, hceil2]
    have hM2 : 2 ≤ M := le_max_left 2 _
    have hM_ge : n * invE ≤ M := le_max_right 2 _
    refine max_le (by omega) ?_
    have : n * 1 * 2 * invE = 2 * (n * invE) := by ring
    omega
  have hclog_le :
      Nat.clog 2 (max 2 (n * Nat.ceil (1 : ℝ) * Nat.ceil ((1 : ℝ) + 1) * invE)) ≤
        1 + Nat.clog 2 M := by
    calc Nat.clog 2 _
        ≤ Nat.clog 2 (2 ^ 1 * M) := by
            simpa only [pow_one] using Nat.clog_mono_right 2 hprod_le
      _ ≤ 1 + Nat.clog 2 M := clog_pow_two_mul_le 1 M
  have hclog_real :
      (Nat.clog 2 (max 2 (n * Nat.ceil (1 : ℝ) * Nat.ceil ((1 : ℝ) + 1) * invE)) : ℝ) ≤
        1 + (Nat.clog 2 M : ℝ) := by exact_mod_cast hclog_le
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / ε) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hε0]
    cast_linarith
  have hf2 :
      18 + 4 * (Nat.clog 2 (max 2 (n * Nat.ceil (1 : ℝ) * Nat.ceil ((1 : ℝ) + 1) * invE)) : ℝ) ≤
        22 + 4 * (Nat.clog 2 M : ℝ) := by linarith
  have hbase' : (polarizingSeedLen n 1 1 ε : ℝ) ≤
      (64 * Real.log (2 * (n : ℝ) / ε) + 2) *
        (18 + 4 * (Nat.clog 2
          (max 2 (n * Nat.ceil (1 : ℝ) * Nat.ceil ((1 : ℝ) + 1) * invE)) : ℝ)) := by
    simpa only [one_pow, mul_one] using hbase
  exact hbase'.trans (mul_le_mul_of_nonneg_left hf2 (by positivity))

/-! ### Section 4: Concrete `Powering`-backed Polarizing PRG theorems -/

private lemma isSmallBias_powering_bitString {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
      ((PMF.uniformOfFintype (BitString (2 * m))).map fun s =>
        powering bits n
          (bits.symm fun i => s ⟨i.val, by omega⟩,
           bits.symm fun i => s ⟨m + i.val, by omega⟩)) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let e : BitString (2 * m) ≃ F × F :=
    { toFun := fun s =>
        (bits.symm fun i => s ⟨i.val, by omega⟩,
         bits.symm fun i => s ⟨m + i.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < m then bits p.1 ⟨i.val, h⟩ else bits p.2 ⟨i.val - m, by omega⟩
      left_inv := fun s => funext fun i => by
        dsimp only
        split_ifs with h
        · simp [bits.apply_symm_apply]
        · simp only [bits.apply_symm_apply]
          congr 1; ext; dsimp only; omega
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by
          apply bits.injective
          rw [bits.apply_symm_apply]
          funext i
          simp [i.isLt])
        (by
          apply bits.injective
          rw [bits.apply_symm_apply]
          funext i
          have hnot : ¬ m + i.val < m := by omega
          have hsub : m + i.val - m = i.val := by omega
          simp [hnot, hsub]) }
  have hmap :
      (PMF.uniformOfFintype (BitString (2 * m))).map
        (fun s => powering bits n
          (bits.symm fun i => s ⟨i.val, by omega⟩,
           bits.symm fun i => s ⟨m + i.val, by omega⟩)) =
        (PMF.uniformOfFintype (F × F)).map (powering bits n) := by
    relabel_uniform e
  rw [hmap]
  have h := isSmallBias_powering bits (n := n)
  rw [hcard] at h
  push_cast at h
  exact h

/-- **Concrete algebraic `Powering`-backed polarizing random walk PRG** (step after
[ChattopadhyayHatamiHosseiniLovett2019]): given any finite field `F` with additive bit encoding
`bits : F ≃+ BitString (polarizingHalfBits n B t ε)`, the explicit generator
`polarizingPoweringGen n B t ε bits` (mapping `polarizingSeedLen n B t ε` bits to `n` bits)
`ε`-fools every `|f| ≤ 1` whose coordinate restrictions `f ∘ ρ.fill` satisfy
`L_{1, k} ≤ B * t ^ k` (`k ≥ 1`).

**Seed-length & scope note:** Because each step draws a full-length AGHP small-bias sample
(`SmallBias.Powering`), `polarizingSeedLen` achieves
`O(t² · log(n / ε) · log(n · t · (B + 1) / ε))` (`polarizingSeedLen_le`), which is weaker than
the sharper `O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of
[ChattopadhyayHatamiHosseiniLovett2019] via truncated/almost-`k`-wise fractional PRGs. Matching
`Powering.powering` and `ForbesKelleyPRG.fkGen`, uniform `MultiTapeTM` `ComputableInPolyTime` is
not certified here. -/
theorem polarizingPRGOfField_fools_boundedFourierL1 {F : Type*} [Field F]
    (n : ℕ) {B t ε : ℝ} (hB : 0 ≤ B) (ht : 1 ≤ t) (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n B t ε)) :
    ∀ {f : BitString n → ℝ},
      (∀ x, |f x| ≤ 1) →
      (∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
        fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) →
      Fools ((PMF.uniformOfFintype _).map (polarizingPoweringGen n B t ε bits)) ε f := by
  intro f hf hL1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Fools, Probability.PMF.sum_map_mul]
    have hconst : ∀ x : BitString 0, f x = f Fin.elim0 :=
      fun x => congrArg f (Subsingleton.elim x Fin.elim0)
    simp_rw [hconst, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
      Fintype.expect_const]
    rw [sub_self, abs_zero]
    exact hε.le
  · unfold polarizingPoweringGen
    change Fools
      ((PMF.uniformOfFintype
        (BitString (polarizingSteps n t ε * (2 * polarizingHalfBits n B t ε)))).map
          (polarizingBitGen (1 / (2 * t)) _)) ε f
    rw [map_uniformOfFintype_polarizingBitGen]
    have hbounds := bias_powering_le_polarizing n hB ht hε
    exact fools_polarizingWalk_of_isSmallBias hf ht hε
      (polarizingSteps_ge (Nat.pos_of_ne_zero hn) t hε) hbounds.1 hbounds.2
      _ (fun _ => isSmallBias_powering_bitString bits n) hL1

/-- **Concrete algebraic unknown-order permutation ROBP polarizing PRG** (step after
[ChattopadhyayHatamiHosseiniLovett2019] and [ReingoldSteinkeVadhan2013]): given any additive
finite-field bit encoding
`bits : F ≃+ BitString (polarizingHalfBits n 1 (max 1 (w² / 4)) ε)`, the concrete generator
`polarizingPoweringGen n 1 (max 1 (w² / 4)) ε bits` (seed length
`O(w⁴ · log(n / ε) · log(n · w / ε))` by `polarizingSeedLen_permROBP_le`) simultaneously `ε`-fools
EVERY width-`w` permutation read-once branching program under EVERY unknown coordinate permutation
`π : Equiv.Perm (Fin n)` (both in `Fools` and `Generator.Secure` form).

**Scope note:** matching `Powering.powering` and `ForbesKelleyPRG.fkGen`, this is the concrete
algebraic generator parametrized by `bits`; uniform `MultiTapeTM` `ComputableInPolyTime` is not
certified here. -/
theorem polarizingPRGOfField_fools_permROBP {F : Type*} [Field F]
    (n w : ℕ) {ε : ℝ} (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε)) :
    let G := polarizingPoweringGen n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε bits
    (∀ (P : ReadOnceProgram n (Fin w) Bool) (π : Equiv.Perm (Fin n)),
      P.IsPermutation →
      Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x))) ∧
    G.Secure (IsUnknownOrderPermROBPTest w) ⟨ε, hε.le⟩ := by
  intro G
  have hfools : ∀ (P : ReadOnceProgram n (Fin w) Bool) (π : Equiv.Perm (Fin n)),
      P.IsPermutation →
      Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x)) := by
    intro P π hperm
    refine polarizingPRGOfField_fools_boundedFourierL1 n (B := 1)
      (t := max 1 ((w : ℝ) ^ 2 / 4)) (by norm_num) (le_max_left 1 _) hε bits
      (fun x => by cases P.evalPerm π x <;> simp [bitVal]) fun ρ k _ => ?_
    rw [one_mul]
    exact (fourierL1_restrict_permROBP_le_quarter hperm π ρ k).trans
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) k)
  refine ⟨hfools, ?_⟩
  rintro _ ⟨P, π, hperm, rfl⟩
  exact (fools_bitVal_iff_advantage_le G (P.evalPerm π) ε).1 (hfools P π hperm)

private theorem polarizingPRGOfField_fools_widthTwo_aux {F : Type*} [Field F]
    (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n 1 1 ε))
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ 2)
    (P : ReadOnceProgram n State Bool) (π : Equiv.Perm (Fin n)) :
    Fools ((PMF.uniformOfFintype _).map (polarizingPoweringGen n 1 1 ε bits)) ε
      (fun x => bitVal ℝ (P.evalPerm π x)) := by
  refine polarizingPRGOfField_fools_boundedFourierL1 n (B := 1) (t := 1)
    (by norm_num) le_rfl hε bits
    (fun x => by cases P.evalPerm π x <;> simp [bitVal]) fun ρ k hk => ?_
  rw [one_pow, mul_one]
  exact fourierL1_restrict_widthTwoROBP_le hState P π ρ hk

/-- **Concrete algebraic unknown-order general width-2 ROBP polarizing PRG** (step after
[ChattopadhyayHatamiHosseiniLovett2019] and [ForbesKelley2018]): given any additive finite-field
bit encoding `bits : F ≃+ BitString (polarizingHalfBits n 1 1 ε)`, the concrete generator
`polarizingPoweringGen n 1 1 ε bits` (seed length `O(log²(n / ε))` by
`polarizingSeedLen_widthTwo_le`) `ε`-fools EVERY width-`≤ 2` read-once branching program under
EVERY unknown coordinate permutation `π` (reusing
`ForbesKelleyPRG.fourierLevelL1_evalPerm_bitVal_le_one` directly).

**Honest scope & comparison note:** `ForbesKelleyPRG.lean` already achieves `O(log(n / ε))` seed
length for width-2 ROBPs via a single small-bias sample (`exists_widthTwoPRG_fools_evalPerm`);
this theorem is a concrete instantiation of the polarizing-walk framework rather than an
improvement on width-2 seed length, and uniform `MultiTapeTM` `ComputableInPolyTime` is not
certified here. -/
theorem polarizingPRGOfField_fools_widthTwoROBP {F : Type*} [Field F]
    (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (bits : F ≃+ BitString (polarizingHalfBits n 1 1 ε)) :
    let G := polarizingPoweringGen n 1 1 ε bits
    (∀ {State : Type*} [Fintype State], Fintype.card State ≤ 2 →
      ∀ (P : ReadOnceProgram n State Bool) (π : Equiv.Perm (Fin n)),
        Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x))) ∧
    G.Secure IsUnknownOrderWidthTwoROBPTest ⟨ε, hε.le⟩ := by
  intro G
  refine ⟨fun hState P π => polarizingPRGOfField_fools_widthTwo_aux n hε bits hState P π, ?_⟩
  rintro _ ⟨P, π, rfl⟩
  exact (fools_bitVal_iff_advantage_le G (P.evalPerm π) ε).1
    (polarizingPRGOfField_fools_widthTwo_aux n hε bits (by simp) P π)

/-! ### Section 5: Derived existential corollaries (witnessing field existence) -/

/-- **Derived existential corollary (`polarizingPRGOfField_fools_boundedFourierL1`):**
witnessing existence of a finite field of order `2 ^ polarizingHalfBits n B t ε` produces a
generator `G : Generator (BitString (polarizingSeedLen n B t ε)) (BitString n)` `ε`-fooling every
`|f| ≤ 1` whose restrictions `f ∘ ρ.fill` satisfy `L_{1, k} ≤ B * t ^ k` (`k ≥ 1`).

**Seed-length & scope note:** `polarizingSeedLen` achieves
`O(t² · log(n / ε) · log(n · t · (B + 1) / ε))` using full-length AGHP small-bias samples
(`SmallBias.Powering`), weaker than the `O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of
[ChattopadhyayHatamiHosseiniLovett2019] via truncated/almost-`k`-wise fractional PRGs. This bare
existential does not certify `ComputableInPolyTime`; the substantive formal statements are
`fools_polarizingWalk_of_isSmallBias` and `polarizingPRGOfField_fools_boundedFourierL1`. -/
theorem polarizingPRG_fools_boundedFourierL1 (n : ℕ) {B t ε : ℝ}
    (hB : 0 ≤ B) (ht : 1 ≤ t) (hε : 0 < ε) :
    ∃ G : Generator (BitString (polarizingSeedLen n B t ε)) (BitString n),
      ∀ {f : BitString n → ℝ},
        (∀ x, |f x| ≤ 1) →
        (∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
          fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) →
        Fools ((PMF.uniformOfFintype _).map G) ε f := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow (polarizingHalfBits_ne_zero n B t ε)
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  exact ⟨polarizingPoweringGen n B t ε bits,
    polarizingPRGOfField_fools_boundedFourierL1 n hB ht hε bits⟩

/-- **Derived existential corollary (`polarizingPRGOfField_fools_permROBP`):**
witnessing field existence yields a generator of seed length
`polarizingSeedLen n 1 (max 1 (w² / 4)) ε = O(w⁴ · log(n / ε) · log(n · w / ε))` that `ε`-fools
all unknown-order width-`w` permutation ROBPs.

**Scope note:** this bare `∃ G` corollary over a finite test class does not certify
`ComputableInPolyTime`, and taken as a bare existential alone is strictly
weaker than the non-constructive probabilistic counting bound `O(log(n w) + log(1 / ε))` (cf.
`CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.NonExplicitPRG`). See
`polarizingPRGOfField_fools_permROBP` for the concrete algebraic generator `polarizingPoweringGen`.
-/
theorem polarizingPRG_fools_permROBP (n w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Generator (BitString (polarizingSeedLen n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε)) (BitString n),
      (∀ (P : ReadOnceProgram n (Fin w) Bool) (π : Equiv.Perm (Fin n)),
        P.IsPermutation →
        Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x))) ∧
      G.Secure (IsUnknownOrderPermROBPTest w) ⟨ε, hε.le⟩ := by
  obtain ⟨F, _, _, _, hF⟩ :=
    exists_field_card_eq_two_pow (polarizingHalfBits_ne_zero n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε)
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  exact ⟨polarizingPoweringGen n 1 (max 1 ((w : ℝ) ^ 2 / 4)) ε bits,
    polarizingPRGOfField_fools_permROBP n w hε bits⟩

/-- **Derived existential corollary (`polarizingPRGOfField_fools_widthTwoROBP`):**
witnessing field existence yields a generator of seed length
`polarizingSeedLen n 1 1 ε = O(log²(n / ε))` that `ε`-fools all unknown-order width-`≤ 2` ROBPs.

**Scope note:** `ForbesKelleyPRG.lean` already achieves `O(log(n / ε))` seed length for width-2
ROBPs via a single small-bias sample. Moreover, this bare `∃ G` corollary over a finite test class
does not certify `ComputableInPolyTime` and taken as a bare existential alone
is strictly weaker than the non-constructive counting bound `O(log(n) + log(1 / ε))`. See
`polarizingPRGOfField_fools_widthTwoROBP` for the concrete algebraic generator
`polarizingPoweringGen`. -/
theorem polarizingPRG_fools_widthTwoROBP (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Generator (BitString (polarizingSeedLen n 1 1 ε)) (BitString n),
      (∀ {State : Type*} [Fintype State], Fintype.card State ≤ 2 →
        ∀ (P : ReadOnceProgram n State Bool) (π : Equiv.Perm (Fin n)),
          Fools ((PMF.uniformOfFintype _).map G) ε (fun x => bitVal ℝ (P.evalPerm π x))) ∧
      G.Secure IsUnknownOrderWidthTwoROBPTest ⟨ε, hε.le⟩ := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow (polarizingHalfBits_ne_zero n 1 1 ε)
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  exact ⟨polarizingPoweringGen n 1 1 ε bits,
    polarizingPRGOfField_fools_widthTwoROBP n hε bits⟩

end UnknownOrderROBP

end Cslib.Crypto.PRG
