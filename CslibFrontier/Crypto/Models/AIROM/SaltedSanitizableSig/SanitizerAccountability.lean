/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SanAccHit
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.ZeroQuery
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sanitizer-Accountability of Salted Sanitizable Signatures in `BF-ROM` and `AI-ROM`

Proves concrete `(P, T)`-`BF-ROM`, concrete `(S, T)`-`AI-ROM`, junk-free `S = 0` pure-ROM, and
asymptotic `Filter.Eventually` `Negligible` Sanitizer-Accountability bounds for salted
random-oracle sanitizable signatures against an adaptive `q`-signing-query malicious sanitizer
holding the sanitizer's trapdoor.

The proof decomposes `sanAccExp` into two events:
1. `saltedSanitProof = none`, reduced with zero loss to `saltedFdhExp` on `sanitSignToFdh` and
   bounded via `bfrom_sanitSignToFdh_le`;
2. `saltedSanitProof = some e`, forcing a `.tag` collision on a fresh mutable block under some
   logged signing nonce `e.nonce`, bounded across `k < q` by `bfrom_sanAccRoundHit_le`.

**Scope disclosure (intermediate reduction steps):** The `AI-ROM`, pure-ROM, and asymptotic
theorems below fall short of standalone computational TDP/OWP sanitizer-accountability: each
assumes a bound (`hInv` / `hInvBound`) directly on the proof-built Bellare-Rogaway
target-inversion game `sanitSignTargetInvertGame` for a computationally unbounded `AIROMAdversary`,
without an adversary efficiency class or inverter efficiency witness (tracked in `#25914`).
Standalone computational TDP sanitizer-accountability remains open. For `T >= 1`, `hInvBound`
requires `P n < |R n|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_sanAcc_le`: concrete `(P, T)`-`BF-ROM` reduction.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sanAcc_le_of_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sanAcc_le_two_of_targetInvert_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_sanAcc_zero_le_of_targetInvert_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM reduction steps.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_sanAcc_of_targetInvert_le`: sharp
  asymptotic `Filter.Eventually` `Negligible` reduction step at the balanced budget
  `P n = (S n + n + 1) * ((q n + 1) * (T n + 4) + 2)`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal Probability

/-! ### Concrete `BF-ROM` Sanitizer-Accountability Reduction -/

section BFROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

private theorem bfrom_sanAcc_split_le {P q : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    (Game.succProbability (bfromGame O (sanAccExp fSig fSan q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedFdhExp fSig q)
          (sanitSignToFdh (fun pk => fSan pk) B)) : ℝ) +
        (Fintype.card SigPK : ℝ)⁻¹ * ∑ pkSig : SigPK, ∑ k ∈ Finset.range q,
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
            ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
              Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run
                fun q => pure (H q)] := by
  have hexpand {Chal Resp : Type}
      (E : (Chal → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
        Resp) → SigPK → Salt →
        ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool)
      (A : Chal → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
        Resp) :
      (Game.succProbability (bfromGame O (fun B => do
          let pkSig ← ProbOracleComp.sample ($ᵗ SigPK)
          let a ← ProbOracleComp.sample ($ᵗ Salt)
          E B pkSig a) A) : ℝ) =
        (Fintype.card SigPK : ℝ)⁻¹ * ∑ pkSig : SigPK, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
            Pr[(E A pkSig a).run fun q => pure (H q)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun pk _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring)
  unfold sanAccExp saltedFdhExp
  rw [hexpand (fun B pkSig a => sanAccLoop fSig fSan pkSig a B q [] none) B,
    hexpand (fun B pkSig a => saltedFdhLoop fSig pkSig a B q [] none)
      (sanitSignToFdh (fun pk => fSan pk) B)]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pkSig _ => ?_) (by positivity)
  have hswap : ∑ k ∈ Finset.range q, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          ∑ k ∈ Finset.range q,
            Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun H _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (prob_sanAccLoop_le_fdh_add_sum_rounds fSig fSan pkSig a H B q) ENNReal.toReal_nonneg

/-- **BF-ROM Sanitizer-Accountability Reduction.** Against any `P`-bit-fixing oracle `O`, every
adaptive `q`-signing-query malicious sanitizer `B` making at most `T` RO queries per round breaks
Sanitizer-Accountability with probability at most
`P / |Salt| + 1 / |R| + ((q + 1) * (4 * T)) * Pr[sanitSignTargetInvertGame] +
q * (P / (|Salt| * |Nonce|) + ((q + 1) * T + 4 * (q - 1)) / |Nonce| + 1 / |R|)`. -/
public theorem bfrom_sanAcc_le {P q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (sanAccExp fSig fSan q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card R : ℝ) +
        (((q + 1) * (4 * T) : ℕ) : ℝ) *
          (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk)
            (fun pk => fSan pk) q T O B) : ℝ) +
        (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
          (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
          1 / (Fintype.card R : ℝ)) := by
  have h1 := bfrom_sanAcc_split_le (q := q) fSig fSan O B
  have h2 := bfrom_sanitSignToFdh_le (q := q) fSig fSan O B hB
  have hPK : (Fintype.card SigPK : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := SigPK)
  have h3 : (Fintype.card SigPK : ℝ)⁻¹ * ∑ pkSig : SigPK, ∑ k ∈ Finset.range q,
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
            Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] ≤
      (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
        1 / (Fintype.card R : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pkSig _ =>
      (Finset.sum_le_sum fun k hk =>
        bfrom_sanAccRoundHit_le fSig fSan O B hB pkSig (Finset.mem_range.mp hk)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hPK, one_mul]
  linarith

end BFROM

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Sanitizer-Accountability Reduction Steps -/

section ConcreteAIROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [DecidableEq SanPK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_sanAcc_le`, lifts the `(P, T)`-`BF-ROM` sanitizer-accountability reduction through
bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hInv` directly on the
proof-built `sanitSignTargetInvertGame`. Standalone computational TDP sanitizer-accountability
remains open. -/
public theorem airom_sanAcc_le_of_targetInvert_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
      (σ : BitString S),
      (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (sanAccGame fSig fSan q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 4) + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card R : ℝ) +
            (((q + 1) * (4 * T) : ℕ) : ℝ) * eps_inv +
            (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
              (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
              1 / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) :=
  airom_targetInvert_le (sanAccExp fSig fSan q)
    (fun _ hB => isQueryBounded_sanAccExp fSig fSan hB)
    (fun O B => sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk) q T O B)
    (fun e => (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card R : ℝ) +
      (((q + 1) * (4 * T) : ℕ) : ℝ) * e +
      (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
        1 / (Fintype.card R : ℝ)))
    (fun _ _ h => add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
      le_rfl)
    A hA hP hslack (fun O B hB => bfrom_sanAcc_le (q := q) fSig fSan O B hB) hInv

/-- Intermediate reduction step (not a standalone computational security theorem): specializes
`airom_sanAcc_le_of_targetInvert_le` to `(S + slack) * ((q + 1) * (T + 4) + 2) <= P`. -/
public theorem airom_sanAcc_le_two_of_targetInvert_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 4) + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
      (σ : BitString S),
      (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (sanAccGame fSig fSan q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card R : ℝ) +
            (((q + 1) * (4 * T) : ℕ) : ℝ) * eps_inv +
            (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
              (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
              1 / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) :=
  airom_targetInvert_le_two hslack (by positivity : 0 < (q + 1) * (T + 4) + 2) hregime
    (hInv ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false)) (fun _ => by positivity)
    fun hP => airom_sanAcc_le_of_targetInvert_le fSig fSan A hA hP hslack hInv

/-- Intermediate reduction step (not a standalone computational security theorem): junk-free
pure-ROM (`S = 0`) sanitizer-accountability bound with no presampling budget `P` or `slack`. -/
public theorem airom_sanAcc_zero_le_of_targetInvert_le {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : MalSanAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State 0)
    (hA : A.IsQueryBounded T) {eps_inv : ℝ}
    (hInv : (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk)
        q T ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (sanAccGame fSig fSan q A) : ℝ) ≤
      1 / (Fintype.card R : ℝ) +
        (((q + 1) * (4 * T) : ℕ) : ℝ) * eps_inv +
        (q : ℝ) * ((((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
          1 / (Fintype.card R : ℝ)) :=
  airom_targetInvert_zero_le (sanAccExp fSig fSan q)
    (fun O B => sanitSignTargetInvertGame (fun pk => fSig pk) (fun pk => fSan pk) q T O B)
    (fun e => 1 / (Fintype.card R : ℝ) + (((q + 1) * (4 * T) : ℕ) : ℝ) * e +
      (q : ℝ) * ((((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
        1 / (Fintype.card R : ℝ)))
    (fun _ _ h => add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
      le_rfl)
    A hA
    (fun O B hB => by
      simpa only [Nat.cast_zero, zero_div, zero_add] using
        bfrom_sanAcc_le (P := 0) (q := q) fSig fSan O B hB)
    hInv

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Sanitizer-Accountability Lift -/

section Asymptotic

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : ℕ → Type}
  [∀ n, AddCommGroup (R n)] [∀ n, Fintype (SigPK n)] [∀ n, Nonempty (SigPK n)]
  [∀ n, Fintype (SanPK n)] [∀ n, DecidableEq (SanPK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (FixMsg n)] [∀ n, DecidableEq (FixMsg n)]
  [∀ n, Fintype (MutMsg n)] [∀ n, DecidableEq (MutMsg n)]
  [∀ n, Fintype (Nonce n)] [∀ n, Nonempty (Nonce n)] [∀ n, DecidableEq (Nonce n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`airom_sanAcc_le_two_of_targetInvert_le`, deduces negligible sanitizer-accountability advantage
from a negligible `Filter.Eventually` bound on `sanitSignTargetInvertGame` at the single balanced
budget `P n = (S n + n + 1) * ((q n + 1) * (T n + 4) + 2)`. Standalone computational TDP
sanitizer-accountability remains open. -/
public theorem negligible_airom_sanAcc_of_targetInvert_le {S q T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hNonce : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (hInv : Negligible eps_inv)
    (fSig : ∀ n, SigPK n → R n ≃ R n) (fSan : ∀ n, SanPK n → R n ≃+ R n)
    (A : ∀ n, MalSanAdversary (SigPK n) (SanPK n) (Salt n) (FixMsg n) (MutMsg n) (Nonce n) (R n)
      (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × SanitRoQuery (SanPK n) (FixMsg n) (MutMsg n) (Nonce n)
          (R n)) (R n) ((S n + (n + 1)) * ((q n + 1) * (T n + 4) + 2))) (σ : BitString (S n)),
        (Game.succProbability (sanitSignTargetInvertGame (fun pk => fSig n pk)
          (fun pk => fSan n pk) (q n) (T n) O ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (sanAccGame (fSig n) (fSan n) (q n) (A n))) := by
  let polyQ : ℕ → ℕ := fun n => (q n + 1) * ((q n + 1) * (T n + 4) + 2)
  let epsEff : ℕ → ℝ≥0 := fun n =>
    4 * eps_inv n + (1 : ℝ≥0) / (Fintype.card (R n) : ℝ≥0) +
      (((q n + 1) * T n + 4 * q n : ℕ) : ℝ≥0) / (Fintype.card (Nonce n) : ℝ≥0)
  have hEpsEff : Negligible epsEff := by
    have hpolyN : PolynomiallyBounded (fun n => (q n + 1) * T n + 4 * q n) := by fun_prop
    have hle : ∀ᶠ n in Filter.atTop,
        epsEff n ≤ 4 * eps_inv n + (1 : ℝ≥0) / (2 : ℝ≥0) ^ n +
          (((q n + 1) * T n + 4 * q n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      filter_upwards [hR, hNonce] with n hRn hNn
      have hR' : (2 : ℝ≥0) ^ n ≤ (Fintype.card (R n) : ℝ≥0) := by exact_mod_cast hRn
      have hN' : (2 : ℝ≥0) ^ n ≤ (Fintype.card (Nonce n) : ℝ≥0) := by exact_mod_cast hNn
      dsimp only [epsEff]
      gcongr
    negligible eventually hle
  refine negligible_airom_targetInvert_of_le (Salt := Salt) (R := R) (S := S)
    (Bq := fun n => (q n + 1) * (T n + 4) + 2) (polyQ := polyQ) (by fun_prop)
    hSaltS hSalt hR hEpsEff hInvBound
    (fun n hInvn _ hslack hreg =>
      airom_sanAcc_le_two_of_targetInvert_le (fSig n) (fSan n) (A n) (hA n) hslack hreg hInvn)
    fun n => ?_
  set Bq : ℕ := (q n + 1) * (T n + 4) + 2
  have hSaltTerm : (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
        (q n : ℝ) * ((((S n + (n + 1)) * Bq : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Nonce n) : ℝ))) ≤
      (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
    have hdiv : (((S n + (n + 1)) * Bq : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Nonce n) : ℝ)) ≤
        (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
      rw [← div_div]
      exact div_le_self (by positivity) (by exact_mod_cast Fintype.card_pos (α := Nonce n))
    have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (q n))
    have heq : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
        (((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          (q n : ℝ) * ((((S n + (n + 1)) * Bq : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      dsimp only [polyQ, Bq]
      push_cast
      ring
    linarith
  have hqle : (q n : ℝ) ≤ (polyQ n : ℝ) := by
    exact_mod_cast (Nat.le_succ (q n)).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < Bq))
  have h4T : (((q n + 1) * (4 * T n) : ℕ) : ℝ) ≤ 4 * (polyQ n : ℝ) := by
    have hnat : (q n + 1) * (4 * T n) ≤ 4 * polyQ n := by
      calc (q n + 1) * (4 * T n) = 4 * ((q n + 1) * T n) := by ring
        _ ≤ 4 * polyQ n := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (by nlinarith))
    exact_mod_cast hnat
  have hsub : (((q n + 1) * T n + 4 * (q n - 1) : ℕ) : ℝ) ≤
      (((q n + 1) * T n + 4 * q n : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.sub_le _ 1)) _
  have h1 := mul_le_mul_of_nonneg_right h4T (NNReal.coe_nonneg (eps_inv n))
  have h2 := mul_le_mul_of_nonneg_right hqle
    (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card (R n) : ℝ))
  have h3 := mul_le_mul hqle (div_le_div_of_nonneg_right hsub
    (Nat.cast_nonneg (Fintype.card (Nonce n)))) (by positivity) (by positivity)
  simp only [epsEff, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
    NNReal.coe_one, NNReal.coe_natCast]
  linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private example :
    let fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : MalSanAdversary Unit Unit (BitString 16) Unit Unit (BitString 8)
        (Fin 8 → ZMod 2) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (MalSanQuery.forge () ⟨(), ()⟩ ⟨fun _ => false, 0, 0, 0, 0⟩) }
    (Game.succProbability (sanAccGame fSig fSan 1 A) : ℝ) < 1 / 4 := by
  intro fSig fSan A
  have h := airom_sanAcc_le_two_of_targetInvert_le (S := 4) (q := 1) (T := 1) (P := 96)
    (slack := 4) (eps_inv := 1 / 256) fSig fSan A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_sanitSignTargetInvertGame_const Nat.one_pos
        (fun pk => fSig pk) (fun pk => fSan pk) O () ⟨(), ()⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩).le.trans_eq ?_
      simp [ZMod.card]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hN : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hN, hR, h2pow] at h
  linarith

private example :
    let fSig : Unit → (Fin 8 → ZMod 2) ≃ (Fin 8 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 8 → ZMod 2) ≃+ (Fin 8 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : MalSanAdversary Unit Unit (BitString 8) Unit Unit (BitString 8)
        (Fin 8 → ZMod 2) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (MalSanQuery.forge () ⟨(), ()⟩ ⟨fun _ => false, 0, 0, 0, 0⟩) }
    (Game.succProbability (sanAccGame fSig fSan 1 A) : ℝ) ≤ 12 / 256 := by
  intro fSig fSan A
  have h := airom_sanAcc_zero_le_of_targetInvert_le (q := 1) (T := 1) (eps_inv := 1 / 256)
    fSig fSan A (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) <|
      (succProbability_sanitSignTargetInvertGame_const Nat.one_pos
        (fun pk => fSig pk) (fun pk => fSan pk) ⟨∅, le_rfl, fun _ => 0⟩ () ⟨(), ()⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩).le.trans_eq (by simp [ZMod.card])
  have hN : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hR : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by simp [ZMod.card]
  rw [hN, hR] at h
  linarith

private example :
    let fSig (n : ℕ) : Unit → (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := fun _ => Equiv.refl _
    let fSan (n : ℕ) : Unit → (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2) := fun _ => AddEquiv.refl _
    let A (n : ℕ) : MalSanAdversary Unit Unit (BitString n) Unit Unit (BitString n)
        (Fin n → ZMod 2) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (MalSanQuery.forge () ⟨(), ()⟩ ⟨fun _ => false, 0, 0, 0, 0⟩) }
    Negligible (fun n => Game.succProbability (sanAccGame (fSig n) (fSan n) n (A n))) := by
  intro fSig fSan A
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hInv : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_sanAcc_of_targetInvert_le
    (eps_inv := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [ZMod.card]) hInv fSig fSan A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ =>
      (succProbability_sanitSignTargetInvertGame_const Nat.one_pos
        (fun pk => fSig n pk) (fun pk => fSan n pk) O () ⟨(), ()⟩
        ⟨fun _ => false, 0, 0, 0, 0⟩).le.trans_eq (by simp [ZMod.card]))

end Cslib.Crypto.AIROM.SaltedSanitizableSig
