/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ2k
import CslibFrontier.Foundations.Data.ZMod.Multiples
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Concrete-Security Bounds and Tightness for $\mathsf{SPD}\mathbb{Z}_{2^k}$ `MACCheck`

This module lifts the standalone algebraic `1 / 2 ^ s` single-opening and `(s + 5) / (4 * 2 ^ s)`
batch cheating-equation soundness bounds of `Cslib.Crypto.Protocols.MPC.SPDZ2k` (`#11047`, `#5293`,
`#4088`) into canonical `Game.SuccWithin` statements over arbitrary `{Resource : Type*}` and
`{Within}`, compares the library's `(s + 5) / (4 * 2 ^ s)` bound against
[CramerDamgardEscuderoSchollXing2018]'s `(s + 1) / 2 ^ s` bound for `s ≥ 1`, and establishes
sharp quantitative tightness and `1 / 2` high-bit separation theorems directly on the standalone
games.

## Scope and gaps

* **Standalone algebraic cheating-equation layer (`#5293`):** Statements wrap
  `ringSingleOpeningGame`, `ringMacCheckSoundnessGame`, `ringMacCheckSoundnessAdvGame`, and
  authentic `SPDZ.PartyCheckInput` residual checks without attaching runtime/polytime complexity
  assumptions on the adversary's local computation, and without modeling coin-flipping of `χ`,
  commitment binding, offline triple generation, or UC emulation.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ2k.SPDZ2kSingleAdv`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.SPDZ2kBatchAdv`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.SPDZ2kStatefulAdv`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.SPDZ2kAuthenticAdv`: bundled concrete cheating strategies
  for the four standalone SPDZ2k games.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.constSPDZ2kAdv`: deterministic strategy fixing `err` and
  `deltaShift` with `pure ()` prior computation.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringMacCheckAuthenticGame`: `ProbComp Bool` experiment
  corresponding to `eval_ringMacCheck_of_authentic_le`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.halfShiftErr`: canonical `2 ^ (k - 1)` opening error vector
  concentrated at coordinate `0`.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringSingleOpening_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.spdz2kMacCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.spdz2kMacCheckAdv_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.ringMacCheckAuthentic_succWithin`: concrete `Game.SuccWithin`
  soundness bounds over arbitrary `{Resource}` and `{Within}`.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.batchSoundnessBound_lt_cramer`: for all `s ≥ 1`,
  `(s + 5) / (4 * 2 ^ s) < (s + 1) / 2 ^ s`, with exact gap `(3 * s - 1) / (4 * 2 ^ s)`
  (`cramer_sub_batchSoundnessBound_eq`).
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.succProbability_ringSingleOpeningGame_one_zero`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.not_ringSingleOpening_succWithin_lt`: exact `(2 ^ s)⁻¹`
  single-opening tightness for `1 ≤ k`, refuting any stronger `Game.SuccWithin` bound.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.succProbability_ringSingleOpeningGame_highBit_eq`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.not_ringSingleOpening_unconstrained_succWithin_lt`: high-bit
  error `2 ^ (k + s - 1)` (`1 ≤ s`) attains `1 / 2` acceptance on `ringSingleOpeningGame` and
  refutes any `< 1 / 2` bound without the `plaintextHom k s err ≠ 0` hypothesis.
* `Cslib.Crypto.Protocols.MPC.SPDZ2k.succProbability_ringMacCheckSoundnessGame_halfShift_eq`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.not_spdz2kMacCheck_succWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.SPDZ2k.not_spdz2kMacCheckAdv_succWithin_lt`: universal exact
  `(s + 5) / (4 * 2 ^ s)` attainment for all `k ≥ 1, s ≥ 1, T ≥ 1`, refuting any uniformly
  tighter `Game.SuccWithin` bound.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ2k

open Finset Cslib.Crypto Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped BigOperators NNReal ENNReal

/-! ### Bundled strategies and concrete `Game.SuccWithin` soundness bounds -/

/-- Bundled deterministic cheating pair for `ringSingleOpeningGame k s`. -/
structure SPDZ2kSingleAdv (k s : ℕ) where
  /-- Opening error over `ZMod (2 ^ (k + s))`. -/
  err : ZMod (2 ^ (k + s))
  /-- Constant shift absorbed from corrupt MAC shares. -/
  deltaShift : ZMod (2 ^ (k + s))

/-- Bundled deterministic error vector and `χ`-adaptive shift for `ringMacCheckSoundnessGame k s T`.
-/
structure SPDZ2kBatchAdv (k s T : ℕ) where
  /-- Batch opening error vector. -/
  err : Fin T → ZMod (2 ^ (k + s))
  /-- Adaptive residual shift as a function of the random `s`-bit weights `χ`. -/
  deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))

/-- Bundled stateful randomized prior cheating strategy for `ringMacCheckSoundnessAdvGame k s T`.
-/
structure SPDZ2kStatefulAdv (k s T : ℕ) where
  /-- State space produced by the prior adversary computation. -/
  State : Type
  /-- Prior adversary computation generating state `st`. -/
  adv : ProbComp State
  /-- Opening error vector selected from `st`. -/
  err : State → Fin T → ZMod (2 ^ (k + s))
  /-- Adaptive residual shift as a function of `st` and random `s`-bit weights `χ`. -/
  deltaShift : State → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))

/-- Deterministic witness strategy for `ringMacCheckSoundnessAdvGame k s T` fixing `err` and
`deltaShift` with trivial prior computation `pure ()`. -/
@[expose] def constSPDZ2kAdv {k s T : ℕ} (err : Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    SPDZ2kStatefulAdv k s T where
  State := Unit
  adv := pure ()
  err _ := err
  deltaShift _ := deltaShift

/-- Bundled authentic `SPDZ.PartyCheckInput` cheating instance over `ZMod (2 ^ (k + s))` matching
the hypotheses of `eval_ringMacCheck_of_authentic_le`. -/
structure SPDZ2kAuthenticAdv (k s n T : ℕ) where
  /-- Corrupt parties' aggregate MAC key share. -/
  corrKey : ZMod (2 ^ (k + s))
  /-- Underlying true secret values held in the authenticated shares. -/
  trueSecrets : Fin T → ZMod (2 ^ (k + s))
  /-- Authenticated shares as a function of the honest key share `alpha`. -/
  shares : ZMod (2 ^ s) → Fin T → AuthShare (2 ^ (k + s)) n
  /-- Secret invariance across choices of `alpha`. -/
  hsecret : ∀ alpha l, (shares alpha l).secret = trueSecrets l
  /-- Opened values submitted to the residual check. -/
  opened : Fin T → OpenedValue (2 ^ (k + s))
  /-- Party check inputs as a function of honest key share `alpha` and weights `χ`. -/
  inp : ZMod (2 ^ s) → (Fin T → ZMod (2 ^ s)) → Fin n → PartyCheckInput (2 ^ (k + s)) T
  /-- Authenticity invariant linking `inp` to `shares` and `(alpha.cast + corrKey)`. -/
  hauth : ∀ alpha chi, PartyCheckInput.AuthenticFor
    ((alpha.cast : ZMod (2 ^ (k + s))) + corrKey) (shares alpha) opened
    (fun l => ((chi l).cast : ZMod (2 ^ (k + s)))) (inp alpha chi)
  /-- At least one opened value differs from its secret modulo `2 ^ k`. -/
  herr : ∃ l : Fin T, plaintextHom k s ((opened l).value - trueSecrets l) ≠ 0
  /-- `χ`-adaptive residual shift added by corrupt parties. -/
  deltaOpen : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))

/-- Standalone `ProbComp Bool` experiment for the authentic residual check in
`eval_ringMacCheck_of_authentic_le`. -/
@[expose] noncomputable def ringMacCheckAuthenticGame (k s n T : ℕ)
    (S : SPDZ2kAuthenticAdv k s n T) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod (2 ^ s)
  let chi ← $ᵗ (Fin T → ZMod (2 ^ s))
  return decide ((∑ i : Fin n, checkResidual (S.inp alpha chi i)) + S.deltaOpen chi = 0)

/-- Real-valued `ℝ≥0` `1 / 2 ^ s` `Game.succProbability` bound for `ringSingleOpeningGame`. -/
theorem succProbability_ringSingleOpeningGame_le {k s : ℕ} {err : ZMod (2 ^ (k + s))}
    (herr : plaintextHom k s err ≠ 0) (deltaShift : ZMod (2 ^ (k + s))) :
    Game.succProbability (ProbComp.eval (ringSingleOpeningGame k s err deltaShift)) ≤
      ((2 : ℝ≥0) ^ s)⁻¹ := by
  have hne : ((2 : ℝ≥0∞) ^ s)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (pow_ne_zero s (by norm_num))
  have hnn := ENNReal.toNNReal_mono hne (eval_ringSingleOpeningGame_le herr deltaShift)
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_ofNat] using hnn

/-- **Concrete `1 / 2 ^ s` `Game.SuccWithin` soundness of single-opening SPDZ2k:** over arbitrary
`{Adversary Resource}` and `{Within}`, whenever `Within κ r A` ensures a nonzero `k κ`-bit
plaintext error `plaintextHom (k κ) (s κ) (strategy A κ).err ≠ 0`, `ringSingleOpeningGame` succeeds
with probability at most `((2 : ℝ≥0) ^ (s κ))⁻¹`. -/
theorem ringSingleOpening_succWithin {Adversary Resource : Type*} {k s : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kSingleAdv (k κ) (s κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (hvalid : ∀ κ r A, Within κ r A → plaintextHom (k κ) (s κ) (strategy A κ).err ≠ 0) :
    Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringSingleOpeningGame (k κ) (s κ)
          (strategy A κ).err (strategy A κ).deltaShift))
      Within (fun κ _ => ((2 : ℝ≥0) ^ (s κ))⁻¹) :=
  fun κ r A hw =>
    succProbability_ringSingleOpeningGame_le (hvalid κ r A hw) (strategy A κ).deltaShift

private theorem batchBound_ennreal_toNNReal (s : ℕ) :
    (((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞))).toNNReal =
      ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) := by
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_add (ENNReal.natCast_ne_top s) ENNReal.ofNat_ne_top,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
  simp only [ENNReal.toNNReal_ofNat]

private theorem batchBound_ennreal_ne_top (s : ℕ) :
    ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) ≠ ⊤ := by
  refine ENNReal.div_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top s, ENNReal.ofNat_ne_top⟩)
    (mul_ne_zero (by norm_num) (pow_ne_zero s (by norm_num)))

/-- Real-valued `ℝ≥0` `(s + 5) / (4 * 2 ^ s)` `Game.succProbability` bound for
`ringMacCheckSoundnessGame`. -/
theorem succProbability_ringMacCheckSoundnessGame_le {k s T : ℕ}
    {err : Fin T → ZMod (2 ^ (k + s))}
    (herr : ∃ l : Fin T, plaintextHom k s (err l) ≠ 0)
    (deltaShift : (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    Game.succProbability (ProbComp.eval (ringMacCheckSoundnessGame k s T err deltaShift)) ≤
      ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) := by
  have hnn := ENNReal.toNNReal_mono (batchBound_ennreal_ne_top s)
    (eval_ringMacCheckSoundnessGame_le herr deltaShift)
  simpa only [Game.succProbability, batchBound_ennreal_toNNReal] using hnn

/-- **Concrete `(s + 5) / (4 * 2 ^ s)` `Game.SuccWithin` soundness for
`ringMacCheckSoundnessGame`:** whenever `Within κ r A` guarantees a nonzero `k κ`-bit plaintext
error in `(strategy A κ).err`, cheating succeeds with probability at most
`(s κ + 5) / (4 * 2 ^ (s κ))`. -/
theorem spdz2kMacCheck_succWithin {Adversary Resource : Type*} {k s T : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kBatchAdv (k κ) (s κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (hvalid : ∀ κ r A, Within κ r A →
      ∃ l : Fin (T κ), plaintextHom (k κ) (s κ) ((strategy A κ).err l) ≠ 0) :
    Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringMacCheckSoundnessGame (k κ) (s κ) (T κ)
          (strategy A κ).err (strategy A κ).deltaShift))
      Within (fun κ _ => ((s κ : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ (s κ))) :=
  fun κ r A hw =>
    succProbability_ringMacCheckSoundnessGame_le (hvalid κ r A hw) (strategy A κ).deltaShift

/-- Real-valued `ℝ≥0` `(s + 5) / (4 * 2 ^ s)` `Game.succProbability` bound for
`ringMacCheckSoundnessAdvGame`. -/
theorem succProbability_ringMacCheckSoundnessAdvGame_le {k s T : ℕ} {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod (2 ^ (k + s)))
    (deltaShift : S → (Fin T → ZMod (2 ^ s)) → ZMod (2 ^ (k + s))) :
    Game.succProbability (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T adv err deltaShift)) ≤
      ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) := by
  have hnn := ENNReal.toNNReal_mono (batchBound_ennreal_ne_top s)
    (eval_ringMacCheckSoundnessAdvGame_le adv err deltaShift)
  simpa only [Game.succProbability, batchBound_ennreal_toNNReal] using hnn

/-- **Concrete `(s + 5) / (4 * 2 ^ s)` `Game.SuccWithin` soundness for
`ringMacCheckSoundnessAdvGame`:** for arbitrary `{Adversary Resource}`, `strategy`, and `Within`,
every prior randomized cheating strategy succeeds with probability at most
`(s κ + 5) / (4 * 2 ^ (s κ))`. -/
theorem spdz2kMacCheckAdv_succWithin {Adversary Resource : Type*} {k s T : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kStatefulAdv (k κ) (s κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringMacCheckSoundnessAdvGame (k κ) (s κ) (T κ)
          (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift))
      Within (fun κ _ => ((s κ : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ (s κ))) :=
  fun κ _ A _ =>
    succProbability_ringMacCheckSoundnessAdvGame_le
      (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift

/-- Real-valued `ℝ≥0` `(s + 5) / (4 * 2 ^ s)` `Game.succProbability` bound for authentic
`SPDZ.PartyCheckInput` residual checks (`ringMacCheckAuthenticGame`). -/
theorem succProbability_ringMacCheckAuthenticGame_le {k s n T : ℕ}
    (S : SPDZ2kAuthenticAdv k s n T) :
    Game.succProbability (ProbComp.eval (ringMacCheckAuthenticGame k s n T S)) ≤
      ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) := by
  have hev := eval_ringMacCheck_of_authentic_le S.shares S.hsecret S.inp S.hauth S.herr S.deltaOpen
  have hnn := ENNReal.toNNReal_mono (batchBound_ennreal_ne_top s) hev
  simpa only [Game.succProbability, ringMacCheckAuthenticGame, batchBound_ennreal_toNNReal]
    using hnn

/-- **Concrete `(s + 5) / (4 * 2 ^ s)` `Game.SuccWithin` soundness for authentic
`SPDZ.PartyCheckInput` residual checks** over arbitrary `{Adversary Resource}` and `{Within}`. -/
theorem ringMacCheckAuthentic_succWithin {Adversary Resource : Type*} {k s n T : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kAuthenticAdv (k κ) (s κ) (n κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringMacCheckAuthenticGame (k κ) (s κ) (n κ) (T κ) (strategy A κ)))
      Within (fun κ _ => ((s κ : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ (s κ))) :=
  fun κ _ A _ => succProbability_ringMacCheckAuthenticGame_le (strategy A κ)

/-! ### Quantitative comparison against `(s + 1) / 2 ^ s` -/

/-- **Strict improvement over `(s + 1) / 2 ^ s` (`s ≥ 1`):** the library's `(s + 5) / (4 * 2 ^ s)`
batch soundness bound is strictly smaller than `(s + 1) / 2 ^ s` for every `s ≥ 1`. -/
theorem batchSoundnessBound_lt_cramer {s : ℕ} (hs : 1 ≤ s) :
    ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) < ((s : ℝ≥0) + 1) / (2 : ℝ≥0) ^ s := by
  have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ s := pow_pos (by norm_num) s
  have hden : (0 : ℝ≥0) < 4 * (2 : ℝ≥0) ^ s := by positivity
  rw [div_lt_div_iff₀ hden hpow]
  have hnat : s + 5 < 4 * (s + 1) := by omega
  have hcast : ((s : ℝ≥0) + 5) < 4 * ((s : ℝ≥0) + 1) := by exact_mod_cast hnat
  have hmul := mul_lt_mul_of_pos_right hcast hpow
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- Exact `ℝ` advantage gap:
`((s + 1) / 2 ^ s) - ((s + 5) / (4 * 2 ^ s)) = (3 * s - 1) / (4 * 2 ^ s)`. -/
theorem cramer_sub_batchSoundnessBound_eq (s : ℕ) :
    ((s : ℝ) + 1) / (2 : ℝ) ^ s - ((s : ℝ) + 5) / (4 * (2 : ℝ) ^ s) =
      (3 * (s : ℝ) - 1) / (4 * (2 : ℝ) ^ s) := by
  have hpow : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  field_simp [hpow]
  ring

/-! ### Single-opening tightness and high-bit `1 / 2` separation -/

/-- Exact `(2 ^ s)⁻¹` cheating probability in `ringSingleOpeningGame k s 1 0` whenever `1 ≤ k`:
`err = 1` changes the `k`-bit plaintext and is accepted only by `alpha = 0`. -/
theorem succProbability_ringSingleOpeningGame_one_zero {k s : ℕ} (hk : 1 ≤ k) :
    Game.succProbability (ProbComp.eval (ringSingleOpeningGame k s 1 0)) =
      ((2 : ℝ≥0) ^ s)⁻¹ := by
  have hfilter :
      (Finset.univ.filter fun alpha : ZMod (2 ^ s) =>
          (1 : ZMod (2 ^ (k + s))) * alpha.cast = 0) = {0} := by
    ext alpha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, one_mul]
    constructor
    · intro h
      have hlt : alpha.val < 2 ^ (k + s) :=
        lt_of_lt_of_le (ZMod.val_lt alpha) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
      exact ZMod.val_injective _ ((Nat.eq_zero_of_dvd_of_lt h hlt).trans ZMod.val_zero.symm)
    · rintro rfl; simp
  have heval :
      (ProbComp.eval (ringSingleOpeningGame k s 1 0)) true = (2 ^ s : ℝ≥0∞)⁻¹ := by
    simp only [ringSingleOpeningGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun alpha : ZMod (2 ^ s) =>
            decide ((1 : ZMod (2 ^ (k + s))) * alpha.cast = 0)) ⁻¹' {true} =
          ({(0 : ZMod (2 ^ s))} : Set (ZMod (2 ^ s))) := by
      have hset : ({(0 : ZMod (2 ^ s))} : Set (ZMod (2 ^ s))) =
          ↑({(0 : ZMod (2 ^ s))} : Finset (ZMod (2 ^ s))) := (Finset.coe_singleton _).symm
      rw [hset, ← hfilter]
      ext alpha
      simp
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
    simp
  have hnn := congrArg ENNReal.toNNReal heval
  have _ := hk
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_ofNat] using hnn

/-- **Single-opening tightness refutation:** whenever `Within κ₀ r₀ A₀` admits `(err = 1,
deltaShift = 0)` with `1 ≤ k κ₀` and `ε κ₀ r₀ < (2 ^ (s κ₀))⁻¹`, no `Game.SuccWithin` bound `ε`
holds on `ringSingleOpeningGame`. -/
theorem not_ringSingleOpening_succWithin_lt {Adversary Resource : Type*} {k s : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kSingleAdv (k κ) (s κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (κ₀ : ℕ) (r₀ : Resource) (A₀ : Adversary) (hw : Within κ₀ r₀ A₀)
    (hk : 1 ≤ k κ₀) (hstrat : strategy A₀ κ₀ = ⟨1, 0⟩)
    (hε : ε κ₀ r₀ < ((2 : ℝ≥0) ^ (s κ₀))⁻¹) :
    ¬ Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringSingleOpeningGame (k κ) (s κ)
          (strategy A κ).err (strategy A κ).deltaShift))
      Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r₀ A₀ hw ?_
  rwa [hstrat, succProbability_ringSingleOpeningGame_one_zero hk]

/-- **High-bit error `1 / 2` acceptance:** for `1 ≤ s`, the high-bit error
`e = ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s)))` satisfies `plaintextHom k s e = 0` and causes
`ringSingleOpeningGame k s e 0` to succeed with exact probability `1 / 2`. -/
theorem succProbability_ringSingleOpeningGame_highBit_eq {k s : ℕ} (hs : 1 ≤ s) :
    let e : ZMod (2 ^ (k + s)) := ((2 ^ (k + s - 1) : ℕ) : ZMod (2 ^ (k + s)))
    plaintextHom k s e = 0 ∧
      Game.succProbability (ProbComp.eval (ringSingleOpeningGame k s e 0)) = 1 / 2 := by
  intro e
  have hhalf := card_filter_mul_cast_eq_half (k := k) (s := s) hs
  have hcard : #{alpha : ZMod (2 ^ s) | e * (alpha.cast : ZMod (2 ^ (k + s))) = 0} =
      2 ^ (s - 1) := hhalf.right
  have heval :
      (ProbComp.eval (ringSingleOpeningGame k s e 0)) true = (1 / 2 : ℝ≥0∞) := by
    simp only [ringSingleOpeningGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun alpha : ZMod (2 ^ s) => decide (e * (alpha.cast : ZMod (2 ^ (k + s))) = 0)) ⁻¹'
            {true} =
          {alpha : ZMod (2 ^ s) | e * (alpha.cast : ZMod (2 ^ (k + s))) = 0} := by
      ext alpha; simp
    rw [hpre, PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_ofPred_eq, hcard, ZMod.card]
    have hpow : (2 : ℝ≥0∞) ^ s = 2 * (2 : ℝ≥0∞) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have hnz : (2 : ℝ≥0∞) ^ (s - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have htop : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    push_cast
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_left_comm, ENNReal.mul_inv_cancel hnz htop, mul_one, one_div]
  refine ⟨hhalf.left, ?_⟩
  have hnn := congrArg ENNReal.toNNReal heval
  simpa only [Game.succProbability, one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] using hnn

/-- **Necessity of `plaintextHom k s err ≠ 0`:** without constraining the plaintext error to be
nonzero, no `Game.SuccWithin` bound strictly below `1 / 2` can hold uniformly on
`ringSingleOpeningGame` even for arbitrarily large `s ≥ 1`. -/
theorem not_ringSingleOpening_unconstrained_succWithin_lt
    {Adversary Resource : Type*} {k s : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kSingleAdv (k κ) (s κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (κ₀ : ℕ) (r₀ : Resource) (A₀ : Adversary) (hw : Within κ₀ r₀ A₀)
    (hs : 1 ≤ s κ₀)
    (hstrat : strategy A₀ κ₀ = ⟨((2 ^ (k κ₀ + s κ₀ - 1) : ℕ) : ZMod (2 ^ (k κ₀ + s κ₀))), 0⟩)
    (hε : ε κ₀ r₀ < 1 / 2) :
    ¬ Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringSingleOpeningGame (k κ) (s κ)
          (strategy A κ).err (strategy A κ).deltaShift))
      Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r₀ A₀ hw ?_
  rwa [hstrat, (succProbability_ringSingleOpeningGame_highBit_eq (k := k κ₀) hs).right]

/-! ### Universal exact `(s + 5) / (4 * 2 ^ s)` batch tightness and refutations -/

/-- Canonical `(2 ^ (k - 1))` batch opening error vector concentrated on coordinate `0`,
changing the `k`-bit plaintext when `1 ≤ k` and `0 < T`. -/
@[expose] def halfShiftErr (k s T : ℕ) : Fin T → ZMod (2 ^ (k + s)) :=
  fun l => if l.val = 0 then ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s))) else 0

private theorem plaintextHom_halfShiftErr_zero_ne {k s T : ℕ} [NeZero T] (hk : 1 ≤ k) :
    plaintextHom k s (halfShiftErr k s T 0) ≠ 0 := by
  simp only [halfShiftErr, Fin.val_zero, ↓reduceIte]
  have hlt : 2 ^ (k - 1) < 2 ^ (k + s) := Nat.pow_lt_pow_right (by omega) (by omega)
  intro hzero
  rw [plaintextHom_eq_zero_iff_dvd, ZMod.val_cast_of_lt hlt] at hzero
  have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd (by positivity) hzero
  have hlt' : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

private theorem pow_dvd_mul_iff_pow_sub_factorization_dvd {m a b : ℕ} (hb : b ≠ 0) :
    2 ^ m ∣ a * b ↔ 2 ^ (m - b.factorization 2) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (mul_ne_zero ha hb),
      Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha,
      Nat.factorization_mul ha hb, Finsupp.add_apply]
    omega

private theorem one_add_sum_fin_pow_lt {s m : ℕ} (hm : m ≤ s) :
    1 + ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) = 2 ^ m := by
  have hgeo := Nat.geomSum_eq (by omega : 2 ≤ 2) m
  simp only [Nat.reduceSub, Nat.div_one] at hgeo
  have hrange : ∑ t : Fin s, (if t.val < m then 2 ^ t.val else 0) = ∑ i ∈ range m, 2 ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 2 ^ i else 0) s, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  omega

private theorem card_filter_pow_dvd_mul_halfShift_row (s : ℕ) (c : ZMod (2 ^ s)) :
    #{alpha : ZMod (2 ^ s) | 2 ^ (s + 1) ∣ alpha.val * c.val} =
      1 + ∑ t : Fin s, (if 2 ^ (t.val + 2) ∣ c.val then 2 ^ t.val else 0) := by
  by_cases hc : c.val = 0
  · simp only [hc, mul_zero, dvd_zero, Finset.filter_true, Finset.card_univ, ZMod.card, ↓reduceIte]
    have h1 := one_add_sum_fin_pow_lt (s := s) (m := s) le_rfl
    simpa only [Fin.is_lt, ↓reduceIte] using h1.symm
  · set w := c.val.factorization 2
    have hw_lt : w < s := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      ((Nat.ordProj_le 2 hc).trans_lt (ZMod.val_lt c))
    have hiff : ∀ alpha : ZMod (2 ^ s),
        2 ^ (s + 1) ∣ alpha.val * c.val ↔ 2 ^ (s + 1 - w) ∣ alpha.val := fun _ =>
      pow_dvd_mul_iff_pow_sub_factorization_dvd hc
    have hsum_eq :
        1 + ∑ t : Fin s, (if 2 ^ (t.val + 2) ∣ c.val then 2 ^ t.val else 0) = 2 ^ (w - 1) := by
      have hcond : ∀ t : Fin s, (2 ^ (t.val + 2) ∣ c.val ↔ t.val < w - 1) := by
        intro t
        rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hc]
        omega
      simp only [hcond]
      exact one_add_sum_fin_pow_lt (by omega)
    rw [hsum_eq]
    by_cases hw0 : w = 0
    · rw [hw0, Nat.zero_sub, pow_zero]
      have hsingle : (Finset.univ.filter fun alpha : ZMod (2 ^ s) =>
          2 ^ (s + 1) ∣ alpha.val * c.val) = {0} := by
        ext alpha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff,
          hw0, Nat.sub_zero]
        constructor
        · intro h
          have hlt : alpha.val < 2 ^ (s + 1) :=
            lt_of_lt_of_le (ZMod.val_lt alpha) (Nat.pow_le_pow_right (by omega) (by omega))
          exact ZMod.val_injective _ ((Nat.eq_zero_of_dvd_of_lt h hlt).trans ZMod.val_zero.symm)
        · rintro rfl; simp
      rw [hsingle, Finset.card_singleton]
    · have hle : s + 1 - w ≤ s := by omega
      have hcard := ZMod.card_filter_dvd_val (N := 2 ^ s) (Nat.pow_dvd_pow 2 hle)
      rw [Nat.pow_div hle (by positivity), show s - (s + 1 - w) = w - 1 by omega] at hcard
      rw [← hcard]
      congr 1; ext alpha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]

private theorem card_filter_pow_dvd_col (s m : ℕ) :
    #{c : ZMod (2 ^ s) | 2 ^ (m + 2) ∣ c.val} = 2 ^ (s - (m + 2)) := by
  by_cases hle : m + 2 ≤ s
  · have hc := ZMod.card_filter_dvd_val (N := 2 ^ s) (Nat.pow_dvd_pow 2 hle)
    rwa [Nat.pow_div hle (by positivity)] at hc
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    have hsingle : (Finset.univ.filter fun c : ZMod (2 ^ s) => 2 ^ (m + 2) ∣ c.val) = {0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hlt : c.val < 2 ^ (m + 2) :=
          (ZMod.val_lt c).trans (Nat.pow_lt_pow_right (by omega) (by omega))
        exact ZMod.val_injective _ ((Nat.eq_zero_of_dvd_of_lt h hlt).trans ZMod.val_zero.symm)
      · rintro rfl; simp
    rw [hsingle, Finset.card_singleton]

private theorem four_mul_sum_fin_pow_sub_eq (s' : ℕ) :
    4 * ∑ t : Fin (s' + 1), 2 ^ t.val * 2 ^ (s' + 1 - (t.val + 2)) = (s' + 2) * 2 ^ (s' + 1) := by
  rw [Finset.mul_sum, Fin.sum_univ_castSucc]
  have hpref :
      ∑ t : Fin s', 4 * (2 ^ t.castSucc.val * 2 ^ (s' + 1 - (t.castSucc.val + 2))) =
        s' * 2 ^ (s' + 1) := by
    calc ∑ t : Fin s', 4 * (2 ^ t.castSucc.val * 2 ^ (s' + 1 - (t.castSucc.val + 2)))
        = ∑ _ : Fin s', 2 ^ (s' + 1) := Finset.sum_congr rfl fun t _ => by
          rw [Fin.val_castSucc, ← mul_assoc, show (4 : ℕ) = 2 ^ 2 by norm_num,
            ← pow_add, ← pow_add]
          congr 1; omega
      _ = s' * 2 ^ (s' + 1) := by simp
  have hlast : 4 * (2 ^ (Fin.last s').val * 2 ^ (s' + 1 - ((Fin.last s').val + 2))) =
      2 * 2 ^ (s' + 1) := by
    rw [Fin.val_last, Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one,
      show 4 * 2 ^ s' = 2 * 2 ^ (s' + 1) by rw [pow_succ']; ring]
  rw [hpref, hlast, ← Nat.add_mul]

private theorem card_filter_halfShift_batch_eq {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    4 * #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
        (p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
          ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0} =
      (s + 5) * 2 ^ s := by
  have hiff : ∀ p : ZMod (2 ^ s) × ZMod (2 ^ s),
      ((p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
        ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0) ↔ 2 ^ (s + 1) ∣ p.fst.val * p.snd.val := by
    intro ⟨alpha, c⟩
    have hmul : (alpha.cast : ZMod (2 ^ (k + s))) * ((c.cast : ZMod (2 ^ (k + s))) *
        ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) =
        (((alpha.val * c.val) * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s))) := by
      simp only [Nat.cast_mul, ZMod.cast_eq_val, mul_assoc]
    rw [hmul, ZMod.natCast_eq_zero_iff, show k + s = (s + 1) + (k - 1) by omega, pow_add]
    exact Nat.mul_dvd_mul_iff_right (by positivity)
  have hfilt : #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
        (p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
          ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0} =
      ∑ c : ZMod (2 ^ s), #{alpha : ZMod (2 ^ s) | 2 ^ (s + 1) ∣ alpha.val * c.val} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun alpha _ => by simp only [hiff (alpha, c)]
  have hsum : #{p : ZMod (2 ^ s) × ZMod (2 ^ s) |
        (p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
          ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0} =
      2 ^ s + ∑ t : Fin s, 2 ^ t.val * #{c : ZMod (2 ^ s) | 2 ^ (t.val + 2) ∣ c.val} := by
    rw [hfilt]
    calc ∑ c : ZMod (2 ^ s), #{alpha : ZMod (2 ^ s) | 2 ^ (s + 1) ∣ alpha.val * c.val}
        = ∑ c : ZMod (2 ^ s),
            (1 + ∑ t : Fin s, if 2 ^ (t.val + 2) ∣ c.val then 2 ^ t.val else 0) :=
          Finset.sum_congr rfl fun c _ => card_filter_pow_dvd_mul_halfShift_row s c
      _ = 2 ^ s + ∑ t : Fin s, ∑ c : ZMod (2 ^ s),
            if 2 ^ (t.val + 2) ∣ c.val then 2 ^ t.val else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
            mul_one, Finset.sum_comm]
      _ = 2 ^ s + ∑ t : Fin s, 2 ^ t.val * #{c : ZMod (2 ^ s) | 2 ^ (t.val + 2) ∣ c.val} := by
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.card_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [hsum]
  simp only [card_filter_pow_dvd_col, Nat.mul_add, four_mul_sum_fin_pow_sub_eq]
  ring

private theorem ringMacCheckSoundnessGame_halfShift_toOuterMeasure (k s T : ℕ) [NeZero T] :
    (ProbComp.eval (ringMacCheckSoundnessGame k s T (halfShiftErr k s T) (fun _ => 0))) true =
      (PMF.uniformOfFintype (ZMod (2 ^ s) × ZMod (2 ^ s))).toOuterMeasure
        {p | (p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
          ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0} := by
  let split := (Equiv.piSplitAt (0 : Fin T) fun _ : Fin T => ZMod (2 ^ s)).trans
    (Equiv.prodComm _ _)
  let e : (({j : Fin T // j ≠ 0} → ZMod (2 ^ s)) × (ZMod (2 ^ s) × ZMod (2 ^ s))) ≃
      ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)) :=
    { toFun := fun ⟨rest, alpha, chi0⟩ => (alpha, split.symm (rest, chi0))
      invFun := fun ⟨alpha, chi⟩ => ((split chi).fst, alpha, (split chi).snd)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  have hgame :
      ProbComp.eval (ringMacCheckSoundnessGame k s T (halfShiftErr k s T) (fun _ => 0)) =
        (PMF.uniformOfFintype (ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)))).map fun p =>
          decide ((p.fst.cast : ZMod (2 ^ (k + s))) *
            (∑ l : Fin T, (p.snd l).cast * halfShiftErr k s T l) = 0) := by
    simp only [ringMacCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    exact PMF.uniformOfFintype_bind_map _
  rw [hgame, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp, ← PMF.uniformOfFintype_prod,
    PMF.map_bind]
  simp only [PMF.map_comp, PMF.bind_apply]
  have hrow : ∀ rest : {j : Fin T // j ≠ 0} → ZMod (2 ^ s),
      ((PMF.uniformOfFintype (ZMod (2 ^ s) × ZMod (2 ^ s))).map
        (((fun p : ZMod (2 ^ s) × (Fin T → ZMod (2 ^ s)) =>
            decide ((p.fst.cast : ZMod (2 ^ (k + s))) *
              (∑ l : Fin T, (p.snd l).cast * halfShiftErr k s T l) = 0)) ∘
          e) ∘ (fun b => (rest, b)))) true =
        (PMF.uniformOfFintype (ZMod (2 ^ s) × ZMod (2 ^ s))).toOuterMeasure
          {p | (p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
            ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0} := by
    intro rest
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext ⟨alpha, chi0⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, e, Equiv.coe_fn_mk,
      decide_eq_true_eq, Set.mem_ofPred_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin T))]
    have hrest : ∑ l ∈ Finset.univ.erase (0 : Fin T),
        ((split.symm (rest, chi0) l).cast : ZMod (2 ^ (k + s))) * halfShiftErr k s T l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hne : l ≠ 0 := (Finset.mem_erase.mp hl).left
      simp [halfShiftErr, Fin.val_eq_zero_iff, hne]
    have h0 : split.symm (rest, chi0) 0 = chi0 := by simp [split, Equiv.piSplitAt_symm_apply]
    rw [h0, hrest, add_zero]
    simp [halfShiftErr]
  simp_rw [hrow]
  rw [ENNReal.tsum_mul_right, (PMF.uniformOfFintype _).tsum_coe, one_mul]

private theorem eval_ringMacCheckSoundnessGame_halfShift_eq {k s T : ℕ} [NeZero T]
    (hk : 1 ≤ k) (hs : 1 ≤ s) :
    (ProbComp.eval (ringMacCheckSoundnessGame k s T (halfShiftErr k s T) (fun _ => 0))) true =
      ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
  rw [ringMacCheckSoundnessGame_halfShift_toOuterMeasure, PMF.toOuterMeasure_uniformOfFintype]
  simp only [Fintype.card_prod, ZMod.card]
  let F := Finset.univ.filter fun p : ZMod (2 ^ s) × ZMod (2 ^ s) =>
    (p.fst.cast : ZMod (2 ^ (k + s))) * ((p.snd.cast : ZMod (2 ^ (k + s))) *
      ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k + s)))) = 0
  change (F.card : ℝ≥0∞) * (((2 ^ s * 2 ^ s : ℕ) : ℝ≥0∞)⁻¹) = _
  have h4 : (4 : ℝ≥0∞) * (F.card : ℝ≥0∞) = ((s : ℝ≥0∞) + 5) * (2 : ℝ≥0∞) ^ s := by
    have hcard := congrArg (Nat.cast (R := ℝ≥0∞)) (card_filter_halfShift_batch_eq hk hs)
    simpa only [F, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcard
  have h2nz : (2 : ℝ≥0∞) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have h2nt : (2 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv]
  calc (F.card : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ s * (2 : ℝ≥0∞) ^ s)
      = ((4 : ℝ≥0∞) * (F.card : ℝ≥0∞)) /
          ((4 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s * (2 : ℝ≥0∞) ^ s)) :=
        (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm
    _ = (((s : ℝ≥0∞) + 5) * (2 : ℝ≥0∞) ^ s) /
          ((4 * (2 : ℝ≥0∞) ^ s) * (2 : ℝ≥0∞) ^ s) := by
        rw [h4, mul_assoc]
    _ = ((s : ℝ≥0∞) + 5) / (4 * (2 : ℝ≥0∞) ^ s) :=
        ENNReal.mul_div_mul_right _ _ h2nz h2nt

/-- **Universal batch tightness on `ringMacCheckSoundnessGame`:** for every `k ≥ 1`, `s ≥ 1`,
and `T ≥ 1`, `halfShiftErr k s T` with zero shift achieves cheating probability literally equal to
`(s + 5) / (4 * 2 ^ s)`. -/
theorem succProbability_ringMacCheckSoundnessGame_halfShift_eq {k s T : ℕ} [NeZero T]
    (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Game.succProbability (ProbComp.eval
        (ringMacCheckSoundnessGame k s T (halfShiftErr k s T) (fun _ => 0))) =
      ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) := by
  have hnn := congrArg ENNReal.toNNReal (eval_ringMacCheckSoundnessGame_halfShift_eq (T := T) hk hs)
  simpa only [Game.succProbability, batchBound_ennreal_toNNReal] using hnn

/-- **Universal batch tightness on `ringMacCheckSoundnessAdvGame`:** for every `k ≥ 1`, `s ≥ 1`,
and `T ≥ 1`, `constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)` achieves cheating probability
literally equal to `(s + 5) / (4 * 2 ^ s)`. -/
theorem succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq {k s T : ℕ} [NeZero T]
    (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Game.succProbability (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T
        (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).adv
        (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).err
        (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).deltaShift)) =
      ((s : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ s) := by
  have herr : ∃ l : Fin T, plaintextHom k s (halfShiftErr k s T l) ≠ 0 :=
    ⟨0, plaintextHom_halfShiftErr_zero_ne hk⟩
  have heval :
      (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T
        (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).adv
        (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).err
        (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).deltaShift)) true =
        ((s : ℝ≥0∞) + 5) / (4 * (2 ^ s : ℝ≥0∞)) := by
    have hgame :
        (ProbComp.eval (ringMacCheckSoundnessAdvGame k s T
          (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).adv
          (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).err
          (constSPDZ2kAdv (halfShiftErr k s T) (fun _ => 0)).deltaShift)) true =
          (ProbComp.eval (ringMacCheckSoundnessGame k s T (halfShiftErr k s T) (fun _ => 0)))
            true := by
      simp only [constSPDZ2kAdv, ringMacCheckSoundnessAdvGame, ringMacCheckSoundnessGame,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, herr, true_and]
    exact hgame.trans (eval_ringMacCheckSoundnessGame_halfShift_eq (T := T) hk hs)
  have hnn := congrArg ENNReal.toNNReal heval
  simpa only [Game.succProbability, batchBound_ennreal_toNNReal] using hnn

/-- **Batch `SuccWithin` tightness refutation on `ringMacCheckSoundnessGame`:** whenever
`Within κ₀ r₀ A₀` admits `⟨halfShiftErr (k κ₀) (s κ₀) (T κ₀), fun _ => 0⟩` with `1 ≤ k κ₀`,
`1 ≤ s κ₀`, `0 < T κ₀`, and `ε κ₀ r₀ < (s κ₀ + 5) / (4 * 2 ^ (s κ₀))`, no `Game.SuccWithin`
bound `ε` holds. -/
theorem not_spdz2kMacCheck_succWithin_lt {Adversary Resource : Type*} {k s T : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kBatchAdv (k κ) (s κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (κ₀ : ℕ) (r₀ : Resource) (A₀ : Adversary) (hw : Within κ₀ r₀ A₀)
    [NeZero (T κ₀)] (hk : 1 ≤ k κ₀) (hs : 1 ≤ s κ₀)
    (hstrat : strategy A₀ κ₀ =
      ⟨fun l => if l.val = 0 then ((2 ^ (k κ₀ - 1) : ℕ) : ZMod (2 ^ (k κ₀ + s κ₀))) else 0,
        fun _ => 0⟩)
    (hε : ε κ₀ r₀ < ((s κ₀ : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ (s κ₀))) :
    ¬ Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringMacCheckSoundnessGame (k κ) (s κ) (T κ)
          (strategy A κ).err (strategy A κ).deltaShift))
      Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r₀ A₀ hw ?_
  change strategy A₀ κ₀ = ⟨halfShiftErr (k κ₀) (s κ₀) (T κ₀), fun _ => 0⟩ at hstrat
  rwa [hstrat, succProbability_ringMacCheckSoundnessGame_halfShift_eq hk hs]

/-- **Stateful batch `SuccWithin` tightness refutation on `ringMacCheckSoundnessAdvGame`:**
whenever `Within κ₀ r₀ A₀` admits `constSPDZ2kAdv (halfShiftErr (k κ₀) (s κ₀) (T κ₀)) (fun _ => 0)`
with `1 ≤ k κ₀`, `1 ≤ s κ₀`, `0 < T κ₀`, and `ε κ₀ r₀ < (s κ₀ + 5) / (4 * 2 ^ (s κ₀))`, no
`Game.SuccWithin` bound `ε` holds. -/
theorem not_spdz2kMacCheckAdv_succWithin_lt {Adversary Resource : Type*} {k s T : ℕ → ℕ}
    (strategy : Adversary → ∀ κ, SPDZ2kStatefulAdv (k κ) (s κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (κ₀ : ℕ) (r₀ : Resource) (A₀ : Adversary) (hw : Within κ₀ r₀ A₀)
    [NeZero (T κ₀)] (hk : 1 ≤ k κ₀) (hs : 1 ≤ s κ₀)
    (hstrat : strategy A₀ κ₀ =
      ⟨Unit, pure (),
        fun _ l => if l.val = 0 then ((2 ^ (k κ₀ - 1) : ℕ) : ZMod (2 ^ (k κ₀ + s κ₀))) else 0,
        fun _ _ => 0⟩)
    (hε : ε κ₀ r₀ < ((s κ₀ : ℝ≥0) + 5) / (4 * (2 : ℝ≥0) ^ (s κ₀))) :
    ¬ Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (ringMacCheckSoundnessAdvGame (k κ) (s κ) (T κ)
          (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift))
      Within ε := by
  refine Game.SuccWithin.not_of_lt κ₀ r₀ A₀ hw ?_
  change strategy A₀ κ₀ = constSPDZ2kAdv (halfShiftErr (k κ₀) (s κ₀) (T κ₀)) (fun _ => 0)
    at hstrat
  rwa [hstrat, succProbability_ringMacCheckSoundnessAdvGame_halfShift_eq hk hs]

end Cslib.Crypto.Protocols.MPC.SPDZ2k
