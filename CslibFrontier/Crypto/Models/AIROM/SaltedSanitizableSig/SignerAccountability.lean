/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds -- shake: keep
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice -- shake: keep
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccCham
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccTagHit
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signer-Accountability of Salted Sanitizable Signatures in `BF-ROM` and `AI-ROM`

Proves concrete `(P, T)`-`BF-ROM`, concrete `(S, T)`-`AI-ROM`, junk-free `S = 0` pure-ROM, and
asymptotic `Filter.Eventually` `Negligible` Signer-Accountability bounds for salted random-oracle
sanitizable signatures against an adaptive `q`-sanitizing-query malicious signer holding the
signer's trapdoor.

The proof combines three steps:
1. `SigAccCham`: on any unfixed salt `a` outside `O.fixed.image Prod.fst` (and with zero loss at
   `q = 0`), couples `sigAccLoop` to the trapdoor-free programmed loop `sigAccProgModeLoop .full`
   up to `q * (q * (T + 3)) / |R|`.
2. `SigAccTagHit`: bounds the Case-2a event (`sigAccProgModeLoop .progHit`) by
   `q * ((q + 1) * T + 1) / |R|` via a bilinear potential on the `(a, .tag ...)` slice.
3. `SigAccProg` + `SaltedFDH.bfrom_saltedFdh_le`: reduces the Case-2b event (`.freshColl`)
   pointwise to 1-query `SaltedFDH` on `sigAccProgToFdh` against the sanitizer's homomorphic
   permutation `fSan`.

**Scope disclosure (intermediate reduction steps & freshness predicate):** The `AI-ROM`, pure-ROM,
and asymptotic theorems below fall short of standalone computational TDP/OWP signer-accountability:
each assumes a bound (`hInv` / `hInvBound`) directly on the proof-built Bellare-Rogaway
sanitizer-key target-inversion game `sigAccTargetInvertGame` for a computationally unbounded
`AIROMAdversary`, without an adversary efficiency class or inverter efficiency witness (tracked in
`#25914`). Standalone computational TDP signer-accountability remains open. For `q + T >= 1`,
`hInvBound` requires `P n < |R n|`. In addition, as documented in `Games.lean`, `sigAccLoop` models
the `pkSig`-oblivious message-only freshness predicate `m* not in sanLog` (not `(pkSig*, m*) not in
sanLog`), since `SanitRoQuery` and `saltedSanitJudge` do not bind `pkSig` into `.cham` or `.tag`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_sigAcc_le`: concrete `(P, T)`-`BF-ROM` reduction.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sigAcc_le_of_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sigAcc_le_two_of_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sigAcc_zero_le_of_targetInvert_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM reduction steps.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_sigAcc_of_targetInvert_le`: sharp
  asymptotic `Filter.Eventually` `Negligible` reduction step at the balanced budget
  `P n = (S n + n + 1) * ((q n + 1) * (T n + 3) + 3)`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal Probability

/-! ### Concrete `BF-ROM` Signer-Accountability Reduction -/

section BFROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

omit [Nonempty SanPK] [Nonempty Salt] in
private theorem bfrom_sigAcc_salt_le {P q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) (pkSan : SanPK) (a : Salt) :
    ∑ H, (O.toPMF H).toReal *
        Pr[(sigAccLoop fSig fSan pkSan a B q [] none).run fun q => pure (H q)] ≤
      ∑ H, (O.toPMF H).toReal *
        Pr[(saltedFdhLoop (fun pk => (fSan pk).toEquiv) pkSan a
          (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B) 1 [] none).run
            fun q => pure (H q)] +
      (if q = 0 then (0 : ℝ) else if a ∈ O.fixed.image Prod.fst then 1 else 0) +
      ((q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceIte, zero_mul, Nat.cast_zero, zero_div, add_zero]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [prob_sigAcc_zero_eq_prog]
    have hsp := prob_sigAccProg_full_le_split (fun pk => fSig pk) (fun pk => fSan pk) pkSan a H B 0
    rw [prob_sigAccProgHit_zero, zero_add] at hsp
    exact hsp.trans (prob_sigAccProgCase2b_le_fdh fSig fSan pkSan a H B 0)
  · simp only [hq0, ↓reduceIte]
    by_cases ha : a ∈ O.fixed.image Prod.fst
    · rw [ite_eq_left ha]
      refine ((Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)).trans ?_
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) (by positivity)
    · rw [ite_eq_right ha, add_zero]
      have hcham := bfrom_sigAcc_goodSalt_real_le_prog (q := q) fSig fSan pkSan O B hB ha
      have hhit := bfrom_sigAcc_goodSalt_progHit_le (q := q) (fun pk => fSig pk)
        (fun pk => fSan pk) pkSan O B hB ha
      have hsplit : ∑ H, (O.toPMF H).toReal * Pr[(sigAccProgModeLoop .full (fun pk => fSig pk)
            (fun pk => fSan pk) pkSan a B q [] none ⟨[], []⟩).run fun q => pure (H q)] ≤
          ∑ H, (O.toPMF H).toReal * Pr[(sigAccProgModeLoop .progHit (fun pk => fSig pk)
            (fun pk => fSan pk) pkSan a B q [] none ⟨[], []⟩).run fun q => pure (H q)] +
          ∑ H, (O.toPMF H).toReal * Pr[(saltedFdhLoop (fun pk => (fSan pk).toEquiv) pkSan a
            (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B) 1 [] none).run
              fun q => pure (H q)] :=
        (Finset.sum_le_sum fun H _ => (mul_le_mul_of_nonneg_left
          ((prob_sigAccProg_full_le_split _ _ pkSan a H B q).trans
            (add_le_add le_rfl (prob_sigAccProgCase2b_le_fdh fSig fSan pkSan a H B q)))
          ENNReal.toReal_nonneg).trans_eq (mul_add _ _ _)).trans_eq Finset.sum_add_distrib
      have herrEq : ((q * (q * (T + 3)) : ℕ) : ℝ) / (Fintype.card R : ℝ) +
          ((q * ((q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) =
          ((q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        rw [← add_div, ← Nat.cast_add]
        exact congrArg (fun n : ℕ => (n : ℝ) / (Fintype.card R : ℝ)) (by ring)
      linarith

omit [Nonempty Nonce] in
private theorem bfrom_eval_pkSan_salt {P : ℕ} {Chal Resp : Type}
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (E : (Chal → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      Resp) → SanPK → Salt → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R
      => R) Bool)
    (A' : Chal → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      Resp) :
    Pr[bfromGame O (fun B' => do
        let pkSan ← ProbOracleComp.sample ($ᵗ SanPK)
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        E B' pkSan a) A'] =
      (Fintype.card SanPK : ℝ)⁻¹ * ∑ pkSan : SanPK, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H, (O.toPMF H).toReal * Pr[(E A' pkSan a).run fun q => pure (H q)] := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))

private theorem bfrom_sigAcc_le_fdh_add_err {P q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (sigAccExp fSig fSan q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedFdhExp (fun pk => (fSan pk).toEquiv) 1)
          (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B)) : ℝ) +
        (if q = 0 then (0 : ℝ) else (P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hbadSalt : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      (if q = 0 then (0 : ℝ) else if a ∈ O.fixed.image Prod.fst then 1 else 0) ≤
      (if q = 0 then (0 : ℝ) else (P : ℝ) / (Fintype.card Salt : ℝ)) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp only [hq0, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le)
        (Nat.cast_nonneg _)
  have hpk (pkSan : SanPK) : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        Pr[(sigAccLoop fSig fSan pkSan a B q [] none).run fun q => pure (H q)] ≤
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedFdhLoop (fun pk => (fSan pk).toEquiv) pkSan a
            (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B) 1 [] none).run
              fun q => pure (H q)] +
        (if q = 0 then (0 : ℝ) else (P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      bfrom_sigAcc_salt_le (q := q) fSig fSan O B hB pkSan a) (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)), one_mul]
    exact add_le_add (add_le_add le_rfl hbadSalt) le_rfl
  unfold sigAccExp saltedFdhExp
  rw [Game.coe_succProbability, Game.coe_succProbability,
    bfrom_eval_pkSan_salt O (fun B' pkSan a => sigAccLoop fSig fSan pkSan a B' q [] none) B,
    bfrom_eval_pkSan_salt O
      (fun B' pkSan a => saltedFdhLoop (fun pk => (fSan pk).toEquiv) pkSan a B' 1 [] none)
      (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pkSan _ => hpk pkSan)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := SanPK)), one_mul, one_mul]

/-- **BF-ROM Signer-Accountability Reduction.** Against any `P`-bit-fixing oracle `O`, every
adaptive `q`-sanitizing-query malicious signer `B` making at most `T` RO queries per round breaks
Signer-Accountability with probability at most
`(if q = 0 then P / |Salt| else 2 * P / |Salt|) + (1 + q * (q * (T + 3) + (q + 1) * T + 1)) / |R| +
(2 * ((q + 1) * T + 2 * q)) * Pr[sigAccTargetInvertGame]`. At `q = 0, T = 0`, this reduces to the
unconditional bound `P / |Salt| + 1 / |R|`. -/
public theorem bfrom_sigAcc_le {P q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (sigAccExp fSig fSan q) B) : ℝ) ≤
      (if q = 0 then (P : ℝ) / (Fintype.card Salt : ℝ)
        else 2 * (P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((1 + q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) +
        ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ) *
          (Game.succProbability (sigAccTargetInvertGame (fun pk => fSig pk)
            (fun pk => fSan pk) q T O B) : ℝ) := by
  have h1 := bfrom_sigAcc_le_fdh_add_err (q := q) fSig fSan O B hB
  have hfdh := bfrom_saltedFdh_le (q := 1) (fun pk => (fSan pk).toEquiv) O
    (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B)
    (isQueryBounded_sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) hB)
  have hRsum : 1 / (Fintype.card R : ℝ) +
      ((q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) =
      ((1 + q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    rw [← add_div, Nat.cast_add, Nat.cast_one]
  rw [show saltedFdhTargetInvertGame (fun pk => (fSan pk).toEquiv) 1 ((q + 1) * T + 2 * q) O
      (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B) =
      sigAccTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk) q T O B from rfl,
    show (1 + 1 : ℕ) = 2 from rfl] at hfdh
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceIte, add_zero] at h1 ⊢
    linarith
  · simp only [hq0, ↓reduceIte] at h1 ⊢
    linarith [show (P : ℝ) / (Fintype.card Salt : ℝ) + (P : ℝ) / (Fintype.card Salt : ℝ) =
      2 * (P : ℝ) / (Fintype.card Salt : ℝ) by ring]

end BFROM

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Signer-Accountability Reduction Steps -/

section ConcreteAIROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SanPK] [Nonempty SanPK] [DecidableEq SanPK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_sigAcc_le`, lifts the `(P, T)`-`BF-ROM` signer-accountability reduction through bit-fixing
presampling for any `1 <= P` and `0 < slack`, assuming `hInv` directly on the proof-built
`sigAccTargetInvertGame`. Standalone computational TDP signer-accountability remains open. -/
public theorem airom_sigAcc_le_of_targetInvert_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSigAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
      (σ : BitString S),
      (Game.succProbability (sigAccTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (sigAccGame fSig fSan q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) + 3 : ℕ) : ℝ) / (P : ℝ)) *
          ((if q = 0 then (P : ℝ) / (Fintype.card Salt : ℝ)
            else 2 * (P : ℝ) / (Fintype.card Salt : ℝ)) +
            ((1 + q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) +
            ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (sigAccExp fSig fSan q)
    (fun _ hB => isQueryBounded_sigAccExp fSig fSan hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      have hb := bfrom_sigAcc_le (q := q) fSig fSan O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hInv O σ)
        (by positivity : (0 : ℝ) ≤ ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ))
      linarith

/-- Intermediate reduction step (not a standalone computational security theorem): specializes
`airom_sigAcc_le_of_targetInvert_le` to `(S + slack) * ((q + 1) * (T + 3) + 3) <= P`. -/
public theorem airom_sigAcc_le_two_of_targetInvert_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSigAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 3) + 3 : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
      (σ : BitString S),
      (Game.succProbability (sigAccTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (sigAccGame fSig fSan q A) : ℝ) ≤
      2 * ((if q = 0 then (P : ℝ) / (Fintype.card Salt : ℝ)
            else 2 * (P : ℝ) / (Fintype.card Salt : ℝ)) +
            ((1 + q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) +
            ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ) * eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (by positivity : 0 < (q + 1) * (T + 3) + 3) hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  have hnn : 0 ≤ (if q = 0 then (P : ℝ) / (Fintype.card Salt : ℝ)
      else 2 * (P : ℝ) / (Fintype.card Salt : ℝ)) +
      ((1 + q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) +
      ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ) * eps_inv := by
    split_ifs <;> positivity
  exact (airom_sigAcc_le_of_targetInvert_le fSig fSan A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp hnn) le_rfl)

/-- Intermediate reduction step (not a standalone computational security theorem): junk-free
pure-ROM (`S = 0`) signer-accountability bound with no presampling budget `P` or `slack`. -/
public theorem airom_sigAcc_zero_le_of_targetInvert_le {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSigAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State 0)
    (hA : A.IsQueryBounded T) {eps_inv : ℝ}
    (hInv : (Game.succProbability (sigAccTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (sigAccGame fSig fSan q A) : ℝ) ≤
      ((1 + q * (q * (T + 3) + (q + 1) * T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) +
        ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ) * eps_inv := by
  rw [sigAccGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_sigAcc_le (P := 0) (q := q) fSig fSan ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hInv
    (by positivity : (0 : ℝ) ≤ ((2 * ((q + 1) * T + 2 * q) : ℕ) : ℝ))
  simp only [Nat.cast_zero, mul_zero, zero_div, ite_self, zero_add] at h
  exact h.trans (add_le_add le_rfl hm)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Signer-Accountability Lift -/

section Asymptotic

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : ℕ → Type}
  [∀ n, AddCommGroup (R n)] [∀ n, Fintype (SanPK n)] [∀ n, Nonempty (SanPK n)]
  [∀ n, DecidableEq (SanPK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (FixMsg n)] [∀ n, DecidableEq (FixMsg n)]
  [∀ n, Fintype (MutMsg n)] [∀ n, DecidableEq (MutMsg n)]
  [∀ n, Fintype (Nonce n)] [∀ n, Nonempty (Nonce n)] [∀ n, DecidableEq (Nonce n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`airom_sigAcc_le_two_of_targetInvert_le`, deduces negligible signer-accountability advantage
from a negligible `Filter.Eventually` bound on `sigAccTargetInvertGame` at the single balanced
budget `P n = (S n + n + 1) * ((q n + 1) * (T n + 3) + 3)`. Standalone computational TDP
signer-accountability remains open. -/
public theorem negligible_airom_sigAcc_of_targetInvert_le {S q T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (hInv : Negligible eps_inv)
    (fSig : ∀ n, SigPK n → R n ≃ R n) (fSan : ∀ n, SanPK n → R n ≃+ R n)
    (A : ∀ n, MalSigAdversary (SigPK n) (SanPK n) (Salt n) (FixMsg n) (MutMsg n) (Nonce n) (R n)
      (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × SanitRoQuery (SanPK n) (FixMsg n) (MutMsg n) (Nonce n)
          (R n)) (R n) ((S n + (n + 1)) * ((q n + 1) * (T n + 3) + 3))) (σ : BitString (S n)),
        (Game.succProbability (sigAccTargetInvertGame (fun pk => fSig n pk)
          (fun pk => fSan n pk) (q n) (T n) O ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (sigAccGame (fSig n) (fSan n) (q n) (A n))) := by
  let polyQ : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 3) + 3)
  let errPoly : ℕ → ℕ := fun n => q n * (q n * (T n + 3) + (q n + 1) * T n + 1)
  let epsEff : ℕ → ℝ≥0 := fun n =>
    eps_inv n + (errPoly n : ℝ≥0) / (Fintype.card (R n) : ℝ≥0)
  have hEpsEff : Negligible epsEff := by
    have hpolyE : PolynomiallyBounded errPoly := by fun_prop
    have hle : ∀ᶠ n in Filter.atTop,
        epsEff n ≤ eps_inv n + (errPoly n : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      filter_upwards [hR] with n hRn
      have hR' : (2 : ℝ≥0) ^ n ≤ (Fintype.card (R n) : ℝ≥0) := by exact_mod_cast hRn
      dsimp only [epsEff]
      gcongr
    negligible eventually hle
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := R) (S := S)
    (polyQ := polyQ) (by fun_prop) hSaltS hSalt hR hEpsEff ?_
  filter_upwards [hInvBound] with n hInvn
  set Bq : ℕ := (q n + 1) * (T n + 3) + 3
  have hb := airom_sigAcc_le_two_of_targetInvert_le (fSig n) (fSan n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Bq : ℝ) ≤
      (((S n + (n + 1)) * Bq : ℕ) : ℝ)) hInvn
  have hSaltTerm : (if q n = 0 then (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)
        else 2 * (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
      (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
    have heq : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
        2 * (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
      dsimp only [polyQ, Bq]
      push_cast
      ring
    rw [heq]
    split_ifs
    · have hnn : (0 : ℝ) ≤ (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
        positivity
      linarith [show 2 * (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
        2 * ((((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) by ring]
    · exact le_rfl
  have hQle : ((2 * ((q n + 1) * T n + 2 * q n) : ℕ) : ℝ) ≤ (polyQ n : ℝ) := by
    dsimp only [polyQ]
    exact_mod_cast
      (by nlinarith : 2 * ((q n + 1) * T n + 2 * q n) ≤ 2 * ((q n + 1) * (T n + 3) + 3))
  have h1le : (1 : ℝ) ≤ (polyQ n : ℝ) := by
    dsimp only [polyQ]
    exact_mod_cast (by omega : 1 ≤ 2 * ((q n + 1) * (T n + 3) + 3))
  have hRsplit : ((1 + errPoly n : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) =
      1 / (Fintype.card (R n) : ℝ) + (errPoly n : ℝ) / (Fintype.card (R n) : ℝ) := by
    push_cast
    rw [add_div]
  have hm1 := mul_le_mul_of_nonneg_right hQle (NNReal.coe_nonneg (eps_inv n))
  have hm2 := mul_le_mul_of_nonneg_right h1le
    (by positivity : (0 : ℝ) ≤ (errPoly n : ℝ) / (Fintype.card (R n) : ℝ))
  simp only [epsEff, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast] at *
  change (Game.succProbability (sigAccGame (fSig n) (fSan n) (q n) (A n)) : ℝ) ≤ _
  linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private example :
    let fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : MalSigAdversary Unit Unit (BitString 16) Unit Bool Unit (Fin 8 → ZMod 2) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (MalSigQuery.frame () ⟨(), true⟩
          ⟨fun _ => false, 0, 0, 0, 0⟩ (some ⟨(), false, 0, 0⟩)) }
    (Game.succProbability (sigAccGame fSig fSan 1 A) : ℝ) < 1 / 4 := by
  intro fSig fSan A
  have h := airom_sigAcc_le_two_of_targetInvert_le (S := 4) (q := 1) (T := 1) (P := 88)
    (slack := 4) (eps_inv := 1 / 256) fSig fSan A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_sigAccTargetInvertGame_const (by omega)
        (fun pk => fSig pk) (fun pk => fSan pk) O () ⟨(), true⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩ ⟨(), false, 0, 0⟩ (by simp)).le.trans_eq ?_
      simp [ZMod.card]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hR, h2pow] at h
  norm_num at h
  rw [Game.coe_succProbability]
  linarith

private example :
    let fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : MalSigAdversary Unit Unit (BitString 8) Unit Bool Unit (Fin 8 → ZMod 2) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (MalSigQuery.frame () ⟨(), true⟩
          ⟨fun _ => false, 0, 0, 0, 0⟩ (some ⟨(), false, 0, 0⟩)) }
    (Game.succProbability (sigAccGame fSig fSan 1 A) : ℝ) ≤ 16 / 256 := by
  intro fSig fSan A
  have h := airom_sigAcc_zero_le_of_targetInvert_le (q := 1) (T := 1) (eps_inv := 1 / 256)
    fSig fSan A (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) <|
      (succProbability_sigAccTargetInvertGame_const (by omega)
        (fun pk => fSig pk) (fun pk => fSan pk) ⟨∅, le_rfl, fun _ => 0⟩ () ⟨(), true⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩ ⟨(), false, 0, 0⟩ (by simp)).le.trans_eq (by simp [ZMod.card])
  have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
  rw [hR] at h
  linarith

private example :
    let fSig (n : ℕ) : Unit → (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := fun _ => Equiv.refl _
    let fSan (n : ℕ) : Unit → (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2) := fun _ => AddEquiv.refl _
    let A (n : ℕ) : MalSigAdversary Unit Unit (BitString n) Unit Bool Unit (Fin n → ZMod 2)
        Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (MalSigQuery.frame () ⟨(), true⟩
          ⟨fun _ => false, 0, 0, 0, 0⟩ (some ⟨(), false, 0, 0⟩)) }
    Negligible (fun n => Game.succProbability (sigAccGame (fSig n) (fSan n) n (A n))) := by
  intro fSig fSan A
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hInv : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_sigAcc_of_targetInvert_le
    (eps_inv := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [ZMod.card]) hInv fSig fSan A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ =>
      (succProbability_sigAccTargetInvertGame_const (by omega)
        (fun pk => fSig n pk) (fun pk => fSan n pk) O () ⟨(), true⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩ ⟨(), false, 0, 0⟩ (by simp)).le.trans_eq (by simp [ZMod.card]))

end Cslib.Crypto.AIROM.SaltedSanitizableSig
