/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Step
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Salted Symmetric Forward-Secure Signatures (MACs): Past-Epoch Unforgeability in `BF-ROM` and `ROM`

This module proves past-epoch unforgeability for the symmetric (secret-key / MAC-style)
forward-secure key-evolving signature scheme: after state compromise at epoch `L` (the adversary
learns the salt, the `L` honest epoch tags/signatures on public messages, and the current key
`sk_L`), no `T`-query adversary can forge a tag/signature (verified under the past epoch secret
key `sk_i`, not an asymmetric public key) on a fresh message for any past epoch, except with small
probability. The proof is an induction on `L` over the single-epoch hybrid
`bfrom_fsForge_step_le`, which re-samples the epoch-0 slice `(a, sk_0)` and shifts the forger to
the remaining `L - 1` epochs.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsForge_step_le`: single-epoch `BF-ROM` hybrid step.
* `Cslib.Crypto.AIROM.SaltedForwardSig.evalAgainstOracle_fsForgeExp_zero`: with `L = 0` past
  epochs the forgery experiment never succeeds.
* `Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsForge_le`: concrete `(P, T)`-`BF-ROM` bound
  `L * P / (|Salt| * |K|) + L * (T + L + 1) / |K|` for all `P, L, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.rom_fsForge_le`: junk-free pure-`ROM` bound
  `L * (T + L + 1) / |K|`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_zero_advice_le`: junk-free `S = 0` `AI-ROM`
  corollary without `P` or `slack`.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K E M : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]

/-- **Single-epoch hybrid step.** Re-sampling the epoch-0 slice costs
`P / (|Salt| * |K|) + (2 * L + T + 1) / |K|`, an epoch-0 forgery then succeeds with probability
at most `1 / |K|`, and later forgeries are forgeries of the `L`-epoch run by `fsShiftAdv B`. -/
public theorem bfrom_fsForge_step_le {P L T : ℕ} (O : BitFixingOracle (FSDomain Salt K E M) K P)
    (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (B : FSView Salt K (L + 1) →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin (L + 1) × M × K)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (fsForgeExp ep msg) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((2 * L + T + 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Game.succProbability
          (bfromGame O (fsForgeExp (Fin.tail ep) (Fin.tail msg)) (fsShiftAdv B)) : ℝ) := by
  let w : (Salt × K × FSSliceTag E M → K) → ℝ := fun H =>
    ((mapBitFixingOracle fsSliceEquiv O).toPMF H).toReal
  have hR := bfrom_fsSlice_avg_eq O (fsForgeExp ep msg B) (fsRealRun ep msg B)
    (prob_reindex_fsForgeExp_succ ep msg B)
  have hS := bfrom_fsSlice_avg_eq O (fsForgeExp (Fin.tail ep) (Fin.tail msg) (fsShiftAdv B))
    (fsSubRun ep msg B) (prob_reindex_fsForgeExp_sub ep msg B)
  have havg := bfrom_slice_avg_le (mapBitFixingOracle fsSliceEquiv O) (fsRealRun ep msg B)
    (fsBlindRun ep msg B) (fsHitRun ep msg B) (fsIdealRun ep msg B)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg,
      Probability.PMF.sum_mul_le _ _ 1 fun _ => Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := ((2 * L + T + 1 : ℕ) : ℝ)) (err := 0)
    (abs_fsRealRun_plant_sub_le ep msg B) (sum_fsHitRun_le ep msg B hB)
    (fun _ _ => by simp [fsIdealRun])
  have hI := avg_le_inv_add_avg w (fun _ => ENNReal.toReal_nonneg)
    (Probability.PMF.sum_toReal _) (fsIdealRun ep msg B) (fsSubRun ep msg B)
    (fsIdealRun_le ep msg B)
  have hsplit : (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ H,
        w H * (fsRealRun ep msg B a k H - fsIdealRun ep msg B a H) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ H,
          w H * fsRealRun ep msg B a k H -
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H,
          w H * fsIdealRun ep msg B a H := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit] at havg
  rw [bfromGame_eq, hR, bfromGame_eq, hS]
  have hcast : ((2 * L + T + 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) =
      ((2 * L + T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) + (Fintype.card K : ℝ)⁻¹ := by
    push_cast
    ring
  linarith [le_abs_self ((Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, ∑ H,
      w H * fsRealRun ep msg B a k H -
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H,
      w H * fsIdealRun ep msg B a H)]

omit [DecidableEq Salt] [Fintype E] [DecidableEq E] [Fintype M] in
/-- With `L = 0` past epochs there is nothing to forge: the experiment always fails. -/
public theorem evalAgainstOracle_fsForgeExp_zero (μ : PMF (FSDomain Salt K E M → K))
    (ep : Fin 0 → E) (msg : Fin 0 → M)
    (B : FSView Salt K 0 →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin 0 × M × K))) :
    evalAgainstOracle μ (fsForgeExp ep msg B) = PMF.pure false := by
  have hv (a : Salt) (keys : Fin 1 → K) (out : Option (Fin 0 × M × K)) :
      fsVerifyM a ep msg keys out = pure false := by
    rcases out with _ | ⟨i, _, _⟩
    · rfl
    · exact i.elim0
  simp only [evalAgainstOracle, fsForgeExp, hv, run_bind, run_sample, run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- **BF-ROM Past-Epoch Symmetric Unforgeability.** Against any `P`-bit-fixing oracle, every
`T`-query forger that sees the salt, the honest epoch tags/signatures of `L` epochs, and the
compromised key `sk_L` forges a tag (verified under `sk_i`) on a fresh message for some past epoch
with probability at most `L * P / (|Salt| * |K|) + L * (T + L + 1) / |K|`, for all `P, L, T : Nat`.
-/
public theorem bfrom_fsForge_le {P T : ℕ} (O : BitFixingOracle (FSDomain Salt K E M) K P) :
    ∀ {L : ℕ} (ep : Fin L → E) (msg : Fin L → M)
      (B : FSView Salt K L →
        ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K))),
      (∀ c, (B c).IsQueryBounded T) →
      (Game.succProbability (bfromGame O (fsForgeExp ep msg) B) : ℝ) ≤
        ((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((L * (T + L + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ)
  | 0, ep, msg, B, _ => by
    rw [bfromGame_eq, evalAgainstOracle_fsForgeExp_zero]
    simp
  | L + 1, ep, msg, B, hB => by
    have h1 := bfrom_fsForge_step_le O ep msg B hB
    have h2 := bfrom_fsForge_le O (Fin.tail ep) (Fin.tail msg) (fsShiftAdv B)
      (isQueryBounded_fsShiftAdv hB)
    have hcast : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((2 * L + T + 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((L * (T + L + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ)) =
        (((L + 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((L + 1) * (T + (L + 1) + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
      push_cast
      ring
    linarith

/-- **Pure-ROM Past-Epoch Symmetric Unforgeability.** Junk-free corollary of `bfrom_fsForge_le` at
`P = 0` against the uniform random oracle. -/
public theorem rom_fsForge_le {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (evalAgainstOracle (uniformOracle (FSDomain Salt K E M) K)
        (fsForgeExp ep msg B)) : ℝ) ≤
      ((L * (T + L + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let O0 : BitFixingOracle (FSDomain Salt K E M) K 0 :=
    ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty K›⟩
  simpa [bfromGame_eq, toPMF_emptyOracle O0 rfl] using bfrom_fsForge_le O0 ep msg B hB

/-- **Zero-Advice (`S = 0`) `AI-ROM` Past-Epoch Symmetric Unforgeability.** Junk-free bound without
`P` or `slack`, reduced via `airomGame_zero_advice_eq_bfromGame`. -/
public theorem airom_fsForge_zero_advice_le {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K 0 (FSView Salt K L) (Option (Fin L × M × K)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (fsForgeGame ep msg A) : ℝ) ≤
      ((L * (T + L + 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let v₀ : FSDomain Salt K E M → K := fun _ => Classical.choice ‹Nonempty K›
  rw [fsForgeGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add, Nat.mul_zero] using
    bfrom_fsForge_le (P := 0) ⟨∅, le_rfl, v₀⟩ ep msg (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)

end Cslib.Crypto.AIROM.SaltedForwardSig
