/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Slice
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Fresh
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Salted Symmetric Forward-Secure Signatures (MACs): Single-Epoch Hybrid Step

This module sets up and bounds the single-epoch `BF-ROM` hybrid components for the symmetric
(secret-key / MAC-style, verified under the past epoch secret key `sk_i`) past-epoch forgery
experiment. Against a `P`-bit-fixing oracle, the epoch-0 slice `(a, sk_0)` of an `(L + 1)`-epoch
run is re-sampled by a uniform function, losing `P / (|Salt| * |K|)` for fixed slices and
`(2 * L + T + 1) / |K|` for queries to the epoch-0 key (including the final secret-key
verification query). In the re-sampled world, an epoch-0 forgery on a fresh message hits a fresh
uniform value (probability `1 / |K|`), while later forgeries are forgeries of the `L`-epoch run
against the shifted forger `fsShiftAdv B`. Combining these bounds with
`Cslib.Crypto.AIROM.bfrom_slice_avg_le` to prove `bfrom_fsForge_step_le` happens downstream in
`CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.fsRealRun`, `fsBlindRun`, `fsHitRun`, `fsIdealRun`,
  `fsSubRun`: real, blind, key-hit, averaged blind, and sub-run success probabilities per salt,
  epoch-0 key, and sliced oracle.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsSlice_avg_eq`: slice-average decomposition of any
  `BF-ROM` success probability along `fsSliceEquiv`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.avg_le_inv_add_avg`: averaging a pointwise
  `1 / |K| + (1 / |K|) * sum g` bound over salts, a dummy key, and an oracle distribution.
* `Cslib.Crypto.AIROM.SaltedForwardSig.abs_fsRealRun_plant_sub_le`: real and blind runs differ
  by at most the key-hit probability `fsHitRun`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_fsHitRun_le`: key-hit budget `2 * L + T + 1` summed
  over epoch-0 keys.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsIdealRun_le`: the averaged blind run succeeds with
  probability at most `1 / |K|` plus the averaged `L`-epoch sub-run.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K E M : Type} {L : ℕ}

/-- Average decomposition of a `BF-ROM` success probability along the epoch-key slices. -/
public theorem bfrom_fsSlice_avg_eq [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (FSDomain Salt K E M) K P)
    (p : ProbOracleComp (fun _ : FSDomain Salt K E M => K) Bool)
    (g : Salt → K → (Salt × K × FSSliceTag E M → K) → ℝ)
    (hrun : ∀ H', Pr[(reindexProg fsSliceEquiv p).run fun x => pure (H' x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, g a k H') :
    (Game.succProbability (evalAgainstOracle O.toPMF p) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k,
        ∑ H', ((mapBitFixingOracle fsSliceEquiv O).toPMF H').toReal * g a k H' := by
  rw [Game.coe_succProbability, evalAgainstOracle_reindex fsSliceEquiv O,
    evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Averaging a pointwise bound `I a H <= 1 / |K| + (1 / |K|) * sum_u g a u H` over salts,
a dummy key, and an oracle distribution `w`. -/
public theorem avg_le_inv_add_avg [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ H, 0 ≤ w H) (hw1 : ∑ H, w H = 1)
    (I : Salt → Ω → ℝ) (g : Salt → K → Ω → ℝ)
    (hI : ∀ a H, I a H ≤ (Fintype.card K : ℝ)⁻¹ + (Fintype.card K : ℝ)⁻¹ * ∑ u, g a u H) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H, w H * I a H ≤
      (Fintype.card K : ℝ)⁻¹ +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ u, ∑ H, w H * g a u H := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS : (Fintype.card Salt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt (a : Salt) : (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H, w H * I a H ≤
      (Fintype.card K : ℝ)⁻¹ + (Fintype.card K : ℝ)⁻¹ * ∑ u, ∑ H, w H * g a u H := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK,
      one_mul]
    calc ∑ H, w H * I a H ≤ ∑ H, w H * ((Fintype.card K : ℝ)⁻¹ +
          (Fintype.card K : ℝ)⁻¹ * ∑ u, g a u H) :=
        Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hI a H) (hw0 H)
      _ = (∑ H, w H) * (Fintype.card K : ℝ)⁻¹ +
          (Fintype.card K : ℝ)⁻¹ * ∑ u, ∑ H, w H * g a u H := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun H u => w H * ((Fintype.card K : ℝ)⁻¹ * g a u H))]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring)
      _ = _ := by rw [hw1, one_mul]
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ((Fintype.card K : ℝ)⁻¹ +
        (Fintype.card K : ℝ)⁻¹ * ∑ u, ∑ H, w H * g a u H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hpt a) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hS, one_mul]

section Runs

variable [DecidableEq K] [DecidableEq M] (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
  (B : FSView Salt K (L + 1) →
    ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin (L + 1) × M × K)))

/-- Real run with epoch-0 key `k`: the epoch-0 signature and next key are read from `H'`. -/
@[expose] public noncomputable def fsRealRun (a : Salt) (k : K)
    (H' : Salt × K × FSSliceTag E M → K) : ℝ :=
  Pr[(reindexProg fsSliceEquiv (fsPre ep msg B a (H' (a, k, Sum.inr (ep 0, msg 0)))
      (H' (a, k, Sum.inl (ep 0))) >>= fsRealV ep msg a k)).run fun x => pure (H' x)]

/-- Blind run: the epoch-0 slice values are read from the fresh function `f`. -/
@[expose] public noncomputable def fsBlindRun (a : Salt) (H' : Salt × K × FSSliceTag E M → K)
    (f : FSSliceTag E M → K) : ℝ :=
  Pr[(reindexProg fsSliceEquiv (fsPre ep msg B a (f (Sum.inr (ep 0, msg 0))) (f (Sum.inl (ep 0))))
      >>= fsBlindV ep msg a f).run fun x => pure (H' x)]

/-- Probability that the blind remaining run touches the slice of `k` or verifies under `k`. -/
@[expose] public noncomputable def fsHitRun [DecidableEq Salt] (a : Salt) (k : K)
    (H' : Salt × K × FSSliceTag E M → K) (f : FSSliceTag E M → K) : ℝ :=
  Pr[evalFlag H' a k false (reindexProg fsSliceEquiv
    (fsPre ep msg B a (f (Sum.inr (ep 0, msg 0))) (f (Sum.inl (ep 0))))) fun v =>
      pure (fsHitKey k v)]

/-- Blind run averaged over a uniform fresh slice function. -/
@[expose] public noncomputable def fsIdealRun [Fintype K] [Nonempty K] [Fintype E]
    [DecidableEq E] [Fintype M] (a : Salt) (H' : Salt × K × FSSliceTag E M → K) : ℝ :=
  ∑ f, (uniformOracle (FSSliceTag E M) K f).toReal * fsBlindRun ep msg B a H' f

/-- Sub-run of the `L`-epoch forgery experiment against `fsShiftAdv B` from initial key `u`. -/
@[expose] public noncomputable def fsSubRun [Fintype K] [Nonempty K] (a : Salt) (u : K)
    (H' : Salt × K × FSSliceTag E M → K) : ℝ :=
  Pr[(reindexProg fsSliceEquiv (do
      let res ← fsChainM a u (Fin.tail ep) (Fin.tail msg)
      let out ← fsShiftAdv B (a, res.1, res.2 (Fin.last L))
      fsVerifyM a (Fin.tail ep) (Fin.tail msg) res.2 out)).run fun x => pure (H' x)]

omit [DecidableEq K] [DecidableEq M] in
private theorem cons_last_eq {α : Type} (x : α) (f : Fin (L + 1) → α) :
    (Fin.cons x f : Fin (L + 1 + 1) → α) (Fin.last (L + 1)) = f (Fin.last L) := by
  rw [← Fin.succ_last, Fin.cons_succ]

/-- Slice decomposition of the real `(L + 1)`-epoch forgery experiment. -/
public theorem prob_reindex_fsForgeExp_succ [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] (H' : Salt × K × FSSliceTag E M → K) :
    Pr[(reindexProg fsSliceEquiv (fsForgeExp ep msg B)).run fun x => pure (H' x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ k, fsRealRun ep msg B a k H' := by
  have hprog : (fsForgeExp ep msg B).run (fun q => pure (H' (fsSliceEquiv q))) =
      ($ᵗ Salt) >>= fun a => ($ᵗ K) >>= fun k =>
        (fsPre ep msg B a (H' (a, k, Sum.inr (ep 0, msg 0))) (H' (a, k, Sum.inl (ep 0))) >>=
          fsRealV ep msg a k).run fun q => pure (H' (fsSliceEquiv q)) := by
    simp only [fsForgeExp, fsChainM, fsPre, fsRealV, bind_assoc, pure_bind, run_bind,
      run_sample, run_query, fsSliceEquiv_sign, fsSliceEquiv_evolve, cons_last_eq]
  rw [run_reindexProg, hprog, ProbComp.probability_bind, ProbComp.eval_uniform]
  simp only [ProbComp.probability_bind (source := $ᵗ K), ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, fsRealRun, run_reindexProg, Finset.mul_sum]

/-- Slice decomposition of the `L`-epoch forgery experiment against `fsShiftAdv B`. -/
public theorem prob_reindex_fsForgeExp_sub [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] (H' : Salt × K × FSSliceTag E M → K) :
    Pr[(reindexProg fsSliceEquiv
        (fsForgeExp (Fin.tail ep) (Fin.tail msg) (fsShiftAdv B))).run fun x => pure (H' x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ u, fsSubRun ep msg B a u H' := by
  have hprog : (fsForgeExp (Fin.tail ep) (Fin.tail msg) (fsShiftAdv B)).run
      (fun q => pure (H' (fsSliceEquiv q))) =
      ($ᵗ Salt) >>= fun a => ($ᵗ K) >>= fun u => (do
        let res ← fsChainM a u (Fin.tail ep) (Fin.tail msg)
        let out ← fsShiftAdv B (a, res.1, res.2 (Fin.last L))
        fsVerifyM a (Fin.tail ep) (Fin.tail msg) res.2 out).run
          fun q => pure (H' (fsSliceEquiv q)) := by
    simp only [fsForgeExp, run_bind, run_sample]
  rw [run_reindexProg, hprog, ProbComp.probability_bind, ProbComp.eval_uniform]
  simp only [ProbComp.probability_bind (source := $ᵗ K), ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, fsSubRun, run_reindexProg, Finset.mul_sum]

omit [DecidableEq K] [DecidableEq M] in
/-- The remaining run makes at most `2 * L + T` oracle queries. -/
public theorem isQueryBounded_fsPre {T : ℕ} (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt)
    (s u : K) : (fsPre ep msg B a s u).IsQueryBounded (2 * L + T) := by
  have h := (isQueryBounded_fsChainM a u (Fin.tail ep) (Fin.tail msg)).bind fun res =>
    (hB (a, Fin.cons s res.1, res.2 (Fin.last L))).bind fun out =>
      OracleComp.IsCostBounded.pure (res.2, out) 0
  simp only [add_zero] at h
  exact h

/-- Planting step: real and blind runs differ by at most the key-hit probability. -/
public theorem abs_fsRealRun_plant_sub_le [DecidableEq Salt] (a : Salt) (k : K)
    (H : Salt × K × FSSliceTag E M → K) (f : FSSliceTag E M → K) :
    |fsRealRun ep msg B a k (plantOracle a k H f) - fsBlindRun ep msg B a H f| ≤
      fsHitRun ep msg B a k H f := by
  have hx (x : FSSliceTag E M) : plantOracle a k H f (a, k, x) = f x := by simp [plantOracle]
  have hbind : reindexProg fsSliceEquiv (fsPre ep msg B a (f (Sum.inr (ep 0, msg 0)))
        (f (Sum.inl (ep 0))) >>= fsRealV ep msg a k) =
      reindexProg fsSliceEquiv (fsPre ep msg B a (f (Sum.inr (ep 0, msg 0)))
        (f (Sum.inl (ep 0)))) >>= fun v => reindexProg fsSliceEquiv (fsRealV ep msg a k v) := by
    simp [reindexProg]
  rw [fsRealRun, hx, hx, hbind]
  exact abs_plant_step_le H f a k _ _ (fun v => pure (fsHitKey k v))
    (abs_fsRealV_sub_fsBlindV_le ep msg a k H f)

omit [DecidableEq M] in
/-- Key-hit budget: summed over epoch-0 keys, at most `2 * L + T + 1`. -/
public theorem sum_fsHitRun_le [DecidableEq Salt] [Fintype K] {T : ℕ}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (H : Salt × K × FSSliceTag E M → K)
    (f : FSSliceTag E M → K) : ∑ k, fsHitRun ep msg B a k H f ≤ ((2 * L + T + 1 : ℕ) : ℝ) := by
  have h := sum_evalFlag_le H a (isQueryBounded_reindexProg fsSliceEquiv
    (isQueryBounded_fsPre ep msg B hB a (f (Sum.inr (ep 0, msg 0))) (f (Sum.inl (ep 0)))))
    (fun k v => pure (fsHitKey k v)) (C := 1) sum_fsHitKey_le
  simp only [fsHitRun]
  push_cast at h ⊢
  linarith

/-- Shifted sub-run: averaging the remaining run over the epoch-0 signature gives `fsSubRun`. -/
public theorem fsSubRun_eq [Fintype K] [Nonempty K] (a : Salt) (u : K)
    (H : Salt × K × FSSliceTag E M → K) :
    (Fintype.card K : ℝ)⁻¹ * ∑ s, Pr[(reindexProg fsSliceEquiv (fsPre ep msg B a s u) >>=
        fun v => reindexProg fsSliceEquiv (fsSubV ep msg a v)).run fun x => pure (H x)] =
      fsSubRun ep msg B a u H := by
  have hprog : (reindexProg fsSliceEquiv (do
      let res ← fsChainM a u (Fin.tail ep) (Fin.tail msg)
      let out ← fsShiftAdv B (a, res.1, res.2 (Fin.last L))
      fsVerifyM a (Fin.tail ep) (Fin.tail msg) res.2 out)).run (fun x => pure (H x)) =
      ($ᵗ K) >>= fun s => (reindexProg fsSliceEquiv (fsPre ep msg B a s u) >>=
        fun v => reindexProg fsSliceEquiv (fsSubV ep msg a v)).run fun x => pure (H x) := by
    simp only [fsPre, fsSubV, fsShiftAdv, run_bind, run_reindexProg, run_sample, run_pure,
      run_fsChainM, pure_bind, bind_assoc]
  rw [fsSubRun, hprog, ProbComp.probability_bind, ProbComp.eval_uniform, Finset.mul_sum]
  simp only [Probability.PMF.uniformOfFintype_apply_toReal]

/-- **Blind-world bound.** The averaged blind run succeeds with probability at most `1 / |K|`
(a fresh epoch-0 hit) plus the averaged `L`-epoch sub-run. -/
public theorem fsIdealRun_le [Fintype K] [Nonempty K] [Fintype E] [DecidableEq E] [Fintype M]
    (a : Salt) (H : Salt × K × FSSliceTag E M → K) :
    fsIdealRun ep msg B a H ≤
      (Fintype.card K : ℝ)⁻¹ + (Fintype.card K : ℝ)⁻¹ * ∑ u, fsSubRun ep msg B a u H := by
  let W : K → K → FSOutcome K M L → ℝ := fun u s v =>
    (ProbComp.eval ((reindexProg fsSliceEquiv (fsPre ep msg B a s u)).run
      fun x => pure (H x)) v).toReal
  let G : FSOutcome K M L → ℝ := fun v =>
    Pr[(reindexProg fsSliceEquiv (fsSubV ep msg a v)).run fun x => pure (H x)]
  have hblind (f : FSSliceTag E M → K) : fsBlindRun ep msg B a H f =
      ∑ v, W (f (Sum.inl (ep 0))) (f (Sum.inr (ep 0, msg 0))) v * freshHit f (fsFreshPt ep msg v) +
        ∑ v, W (f (Sum.inl (ep 0))) (f (Sum.inr (ep 0, msg 0))) v * G v := by
    rw [fsBlindRun, run_bind, ProbComp.probability_bind, ← Finset.sum_add_distrib]
    simp_rw [prob_fsBlindV_eq, mul_add, W, G]
  have h1 := sum_uniformOracle_freshHit_le (Sum.inl (ep 0)) (Sum.inr (ep 0, msg 0)) W
    (fun _ _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => (Probability.PMF.sum_toReal _).le) (fsFreshPt ep msg) (fsFreshPt_ne ep msg)
  have h2 := sum_uniformOracle_pair (K := K) (Sum.inl_ne_inr (a := ep 0) (b := (ep 0, msg 0)))
    fun u s => ∑ v, W u s v * G v
  have h3 (u : K) : (Fintype.card K : ℝ)⁻¹ * ∑ s, ∑ v, W u s v * G v = fsSubRun ep msg B a u H := by
    rw [← fsSubRun_eq ep msg B a u H]
    simp_rw [run_bind, ProbComp.probability_bind, W, G]
  rw [fsIdealRun]
  simp_rw [hblind, mul_add, Finset.sum_add_distrib]
  rw [h2, Finset.mul_sum]
  simp_rw [h3, ← Finset.mul_sum]
  linarith

end Runs

end Cslib.Crypto.AIROM.SaltedForwardSig
