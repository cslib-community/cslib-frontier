/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Anon
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceFork
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted RingCT

Lifts the `(P, T)`-`BF-ROM` balance-inflation, ring-spend unforgeability, and signer-anonymity
reductions through the bit-fixing presampling engine (`airom_to_bfrom_search_of_le` and
`airom_to_bfrom_distinguish_of_le`) to:
* Concrete `(S, T)`-`AI-ROM` reduction steps for any `1 <= P` and `0 < slack` (and factor-`2`
  regime forms for search games).
* Junk-free `S = 0` pure-ROM specializations with no `P`, `P / |Salt|`, or `slack` terms.
* Sharp `Filter.Eventually` `Negligible` lifts via `AIROM.negligible_of_airom_poly`, requiring NO
  redundant `2 ^ n <= |Salt n|` hypothesis (only `Negligible (S n / |Salt n|)` and
  `∀ᶠ n, 2 ^ n <= q n` / `|G n|`).

**Scope disclosure (intermediate reduction steps, `#25914`):** These theorems are conditional
reduction steps, not standalone computational security theorems. Every theorem assumes a bound
directly on the proof-built trapdoor-free DLOG or DDH target games (`ringCTBalanceDlogGame`,
`ringCTSpendDlogGame`, `ringCTDDHGame`), which embed the computationally unbounded
`AIROMAdversary` without an adversary efficiency class or reduction efficiency certificate;
standalone computational DLOG/DDH security of salted RingCT remains open.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Reduction Steps -/

section Concrete

variable {q n k : ℕ} {Salt G M State : Type} [Fact q.Prime]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Nonempty G] [DecidableEq G]
  [Fintype M] [DecidableEq M] [NeZero n]

/-- Reduction step (not a standalone security theorem, `#25914`): concrete `(S, T)`-`AI-ROM`
balance-inflation bound conditioned directly on `ringCTBalanceDlogGame`. -/
public theorem airom_ringCTBalance_le_of_dlog_le {S T P : ℕ} (g : G) (hg : g ≠ 0)
    (e : G ≃ ZMod q) (A : RingCTBalanceAdversary Salt G M q n k S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hDlog : ∀ (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P) (σ : BitString S),
      (Game.succProbability (ringCTBalanceDlogGame g e T O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (ringCTBalanceGame g e A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * n : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
            ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) + √((T : ℝ) * eps_dlog))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (ringCTBalanceExp g e)
    (fun _ hB => isQueryBounded_ringCTBalanceExp g e hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      have h := bfrom_ringCTBalance_le g hg e O (A.online σ) (hA.online_bounded σ)
      have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hDlog O σ) (Nat.cast_nonneg T))
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hsq) (Nat.cast_nonneg _)))

/-- Reduction step (not a standalone security theorem, `#25914`): factor-`2` regime form of
`airom_ringCTBalance_le_of_dlog_le` for `(S + slack) * (T + 2 * n) <= P`. -/
public theorem airom_ringCTBalance_le_two_of_dlog_le {S T P : ℕ} (g : G) (hg : g ≠ 0)
    (e : G ≃ ZMod q) (A : RingCTBalanceAdversary Salt G M q n k S)
    (hA : A.IsQueryBounded T) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * n : ℕ) : ℝ) ≤ (P : ℝ))
    (hDlog : ∀ (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P) (σ : BitString S),
      (Game.succProbability (ringCTBalanceDlogGame g e T O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (ringCTBalanceGame g e A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
            ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) + √((T : ℝ) * eps_dlog))) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := SaltedFDH.exp_log_two_le_two hslack
    (Nat.add_pos_right T (Nat.mul_pos (by decide) (NeZero.pos n))) hregime
  exact (airom_ringCTBalance_le_of_dlog_le g hg e A hA hP hslack hDlog).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Junk-free pure-ROM (`S = 0`) balance-inflation reduction step (no `P`, `P / |Salt|`, or
`slack` terms). -/
public theorem rom_ringCTBalance_le_of_dlog_le {T : ℕ} (g : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (A : RingCTBalanceAdversary Salt G M q n k 0) (hA : A.IsQueryBounded T) {eps_dlog : ℝ}
    (hDlog : (Game.succProbability (ringCTBalanceDlogGame g e T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (ringCTBalanceGame g e A) : ℝ) ≤
      ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
        ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) + √((T : ℝ) * eps_dlog)) := by
  rw [ringCTBalanceGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_ringCTBalance_le (P := 0) g hg e ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDlog (Nat.cast_nonneg T))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hsq) (Nat.cast_nonneg _)))

/-- Reduction step (not a standalone security theorem, `#25914`): concrete `(S, T)`-`AI-ROM`
ring-spend key-only bound conditioned directly on `ringCTSpendDlogGame`. -/
public theorem airom_ringCTSpend_le_of_dlog_le {S T P : ℕ} (g h : G) (hg : g ≠ 0)
    (e : G ≃ ZMod q) (A : RingCTSpendAdversary Salt G M q n k S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hDlog : ∀ (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P) (σ : BitString S),
      (Game.succProbability (ringCTSpendDlogGame g h e T O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (ringCTSpendGame g h e A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * n : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
            ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) + √((T : ℝ) * eps_dlog))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (ringCTSpendExp g h e)
    (fun _ hB => isQueryBounded_ringCTSpendExp g h e hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      have hb := bfrom_ringCTSpend_le g h hg e O (A.online σ) (hA.online_bounded σ)
      have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hDlog O σ) (Nat.cast_nonneg T))
      exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hsq) (Nat.cast_nonneg _)))

/-- Reduction step (not a standalone security theorem, `#25914`): factor-`2` regime form of
`airom_ringCTSpend_le_of_dlog_le` for `(S + slack) * (T + 2 * n) <= P`. -/
public theorem airom_ringCTSpend_le_two_of_dlog_le {S T P : ℕ} (g h : G) (hg : g ≠ 0)
    (e : G ≃ ZMod q) (A : RingCTSpendAdversary Salt G M q n k S)
    (hA : A.IsQueryBounded T) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * n : ℕ) : ℝ) ≤ (P : ℝ))
    (hDlog : ∀ (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P) (σ : BitString S),
      (Game.succProbability (ringCTSpendDlogGame g h e T O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (ringCTSpendGame g h e A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
            ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) + √((T : ℝ) * eps_dlog))) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := SaltedFDH.exp_log_two_le_two hslack
    (Nat.add_pos_right T (Nat.mul_pos (by decide) (NeZero.pos n))) hregime
  exact (airom_ringCTSpend_le_of_dlog_le g h hg e A hA hP hslack hDlog).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Junk-free pure-ROM (`S = 0`) ring-spend key-only reduction step (no `P`, `P / |Salt|`, or
`slack` terms). -/
public theorem rom_ringCTSpend_le_of_dlog_le {T : ℕ} (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (A : RingCTSpendAdversary Salt G M q n k 0) (hA : A.IsQueryBounded T) {eps_dlog : ℝ}
    (hDlog : (Game.succProbability (ringCTSpendDlogGame g h e T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (ringCTSpendGame g h e A) : ℝ) ≤
      ((n * (T + n) : ℕ) : ℝ) / (q : ℝ) +
        ((n * T : ℕ) : ℝ) * ((T : ℝ) / (q : ℝ) + √((T : ℝ) * eps_dlog)) := by
  rw [ringCTSpendGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have hb := bfrom_ringCTSpend_le (P := 0) g h hg e ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDlog (Nat.cast_nonneg T))
  simp only [Nat.cast_zero, zero_div, zero_add] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hsq) (Nat.cast_nonneg _)))

/-- Reduction step (not a standalone security theorem, `#25914`): concrete `(S, T)`-`AI-ROM`
signer-anonymity bound conditioned directly on `ringCTDDHGame`. -/
public theorem airom_ringCTAnon_le_of_ddh_le {S T P : ℕ} (g h : G) (hg : g ≠ 0)
    (e : G ≃ ZMod q) (A : RingCTAnonAdversary Salt G M State q n k S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDDH : ∀ (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P) (σ : BitString S)
      (sel : Bool),
      (Game.advantage
        (ringCTDDHGame g h e sel false O (A.online σ))
        (ringCTDDHGame g h e sel true O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (ringCTAnonGame g h e false A) (ringCTAnonGame g h e true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * (((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) +
        2 * (n : ℝ) * eps_ddh +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * n : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  refine airom_to_bfrom_distinguish_of_le (ringCTAnonExp g h e false) (ringCTAnonExp g h e true)
    (fun _ hB => isQueryBounded_ringCTAnonExp g h e false hB)
    (fun _ hB => isQueryBounded_ringCTAnonExp g h e true hB)
    A hA hP hslack fun O σ => ?_
  have hb := bfrom_ringCTAnon_le g h hg e O (A.online σ) (hA.online_bounded σ)
  have h0 := mul_le_mul_of_nonneg_left (hDDH O σ false) (Nat.cast_nonneg n)
  have h1 := mul_le_mul_of_nonneg_left (hDDH O σ true) (Nat.cast_nonneg n)
  linarith

/-- Junk-free pure-ROM (`S = 0`) signer-anonymity reduction step (no `P`, `P / |Salt|`, or `slack`
terms). -/
public theorem rom_ringCTAnon_le_of_ddh_le {T : ℕ} (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (A : RingCTAnonAdversary Salt G M State q n k 0) (hA : A.IsQueryBounded T) {eps_ddh : ℝ}
    (hDDH : ∀ sel : Bool,
      (Game.advantage
        (ringCTDDHGame g h e sel false ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0))
        (ringCTDDHGame g h e sel true ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤
          eps_ddh) :
    (Game.advantage (ringCTAnonGame g h e false A) (ringCTAnonGame g h e true A) : ℝ) ≤
      2 * (((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) + 2 * (n : ℝ) * eps_ddh := by
  rw [ringCTAnonGame, ringCTAnonGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have hb := bfrom_ringCTAnon_le (P := 0) g h hg e ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have h0 := mul_le_mul_of_nonneg_left (hDDH false) (Nat.cast_nonneg n)
  have h1 := mul_le_mul_of_nonneg_left (hDDH true) (Nat.cast_nonneg n)
  simp only [Nat.cast_zero, zero_div, zero_add] at hb
  refine hb.trans ?_
  calc 2 * (((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) +
        (n : ℝ) * (Game.advantage
          (ringCTDDHGame g h e false false ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0))
          (ringCTDDHGame g h e false true ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) +
        (n : ℝ) * (Game.advantage
          (ringCTDDHGame g h e true false ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0))
          (ringCTDDHGame g h e true true ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ)
      ≤ 2 * (((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) +
        ((n : ℝ) * eps_ddh + (n : ℝ) * eps_ddh) := by linarith [add_le_add h0 h1]
    _ = 2 * (((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ)) + 2 * (n : ℝ) * eps_ddh := by
        ring

end Concrete

/-! ### Sharp Asymptotic `Negligible` Lifts (No Redundant `2 ^ n <= |Salt n|`) -/

section Asymptotic

private theorem negligible_sqrt_of_negligible {f : ℕ → ℝ≥0} (hf : Negligible f) :
    Negligible (fun n => (√(f n : ℝ)).toNNReal) := by
  rw [negligible_iff] at hf ⊢
  intro k δ hδ
  obtain ⟨m, hm⟩ := hf (2 * k) (δ ^ 2) (pow_pos hδ 2)
  refine ⟨m, fun n hn => ?_⟩
  apply NNReal.coe_lt_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have h1 : ((n : ℝ) ^ k * √(f n : ℝ)) ^ 2 = (n : ℝ) ^ (2 * k) * (f n : ℝ) := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, Real.sq_sqrt (NNReal.coe_nonneg _)]
  have h2 : (n : ℝ) ^ (2 * k) * (f n : ℝ) < (δ : ℝ) ^ 2 := by exact_mod_cast hm n hn
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (Real.sqrt_nonneg (f n : ℝ)),
    NNReal.coe_nonneg δ]

private theorem negligible_ringCT_fork_eps {q nRing T : ℕ → ℕ} {eps_dlog : ℕ → ℝ≥0}
    (hn : PolynomiallyBounded nRing) (hT : PolynomiallyBounded T)
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n) (hDlog : Negligible eps_dlog) :
    Negligible (fun n =>
      ((nRing n * (T n + nRing n) : ℕ) : ℝ≥0) / (q n : ℝ≥0) +
        ((nRing n * T n : ℕ) : ℝ≥0) * ((T n : ℝ≥0) / (q n : ℝ≥0) +
          (√((T n : ℝ) * (eps_dlog n : ℝ))).toNNReal)) := by
  have hinv : Negligible (fun n => (1 : ℝ≥0) / (q n : ℝ≥0)) := by
    have hle : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) / (q n : ℝ≥0) ≤ 1 / (2 : ℝ≥0) ^ n := by
      filter_upwards [hq] with n hqn
      gcongr
      exact_mod_cast hqn
    negligible eventually hle
  have h1 : Negligible (fun n => ((nRing n * (T n + nRing n) : ℕ) : ℝ≥0) / (q n : ℝ≥0)) := by
    simpa only [div_eq_mul_inv, one_mul] using
      hinv.polynomiallyBounded_mul (hn.mul (hT.add hn))
  have h2 : Negligible (fun n => ((nRing n * T n : ℕ) : ℝ≥0) * ((T n : ℝ≥0) / (q n : ℝ≥0))) := by
    have : Negligible (fun n => (T n : ℝ≥0) / (q n : ℝ≥0)) := by
      simpa only [div_eq_mul_inv, one_mul] using hinv.polynomiallyBounded_mul hT
    exact this.polynomiallyBounded_mul (hn.mul hT)
  have h3 : Negligible (fun n =>
      ((nRing n * T n : ℕ) : ℝ≥0) * (√((T n : ℝ) * (eps_dlog n : ℝ))).toNNReal) := by
    have hTd : Negligible (fun n => (T n : ℝ≥0) * eps_dlog n) := hDlog.polynomiallyBounded_mul hT
    exact (negligible_sqrt_of_negligible hTd).polynomiallyBounded_mul (hn.mul hT)
  convert (h1.add h2).add h3 using 1
  funext n
  simp [Pi.add_apply, mul_add, add_assoc]

private theorem negligible_salt_half {S : ℕ → ℕ} {Salt : ℕ → Type} [∀ n, Fintype (Salt n)]
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))) :
    Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) / 2)) := by
  have heq : (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) / 2)) =
      fun n => ((2 : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := by
    funext n; simp only [div_div_eq_mul_div, Nat.cast_ofNat]; ring
  rw [heq]; exact hSaltS.polynomiallyBounded_mul (PolynomiallyBounded.const 2)

private theorem reg_bound_real (n d s t m : ℕ) :
    ((s : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((t + 2 * m : ℕ) : ℝ) ≤
      (((n + 1) ^ (d + 1) * (s + n + 1) * (t + 2 * m) : ℕ) : ℝ) := by
  exact_mod_cast (calc (s + (n + 1)) * (t + 2 * m)
      = 1 * (s + n + 1) * (t + 2 * m) := by ring
    _ ≤ (n + 1) ^ (d + 1) * (s + n + 1) * (t + 2 * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.one_le_pow (d + 1) (n + 1) (Nat.succ_pos n))))

variable {q nRing kOut : ℕ → ℕ} {Salt G M State : ℕ → Type}
  [∀ n, Fact (q n).Prime] [∀ n, NeZero (nRing n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- Sharp asymptotic `AI-ROM` balance-inflation reduction step (`#25914`): requires NO redundant
`2 ^ n <= |Salt n|` hypothesis (only `Negligible (S n / |Salt n|)` and `∀ᶠ n, 2 ^ n <= q n`). -/
public theorem negligible_airom_ringCTBalance_of_dlog_le {S T : ℕ → ℕ} {eps_dlog : ℕ → ℝ≥0}
    (hn : PolynomiallyBounded nRing) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n) (hDlog : Negligible eps_dlog)
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (e : ∀ n, G n ≃ ZMod (q n))
    (A : ∀ n, RingCTBalanceAdversary (Salt n) (G n) (M n) (q n) (nRing n) (kOut n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hDlogBound : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 2 * nRing n)
      ∀ (O : BitFixingOracle (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n))
          (G n) P) (σ : BitString (S n)),
        (Game.succProbability (ringCTBalanceDlogGame (g n) (e n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_dlog n : ℝ)) :
    Negligible (fun n => Game.succProbability (ringCTBalanceGame (g n) (e n) (A n))) := by
  let eps : ℕ → ℝ≥0 := fun n =>
    ((nRing n * (T n + nRing n) : ℕ) : ℝ≥0) / (q n : ℝ≥0) +
      ((nRing n * T n : ℕ) : ℝ≥0) * ((T n : ℝ≥0) / (q n : ℝ≥0) +
        (√((T n : ℝ) * (eps_dlog n : ℝ))).toNNReal)
  have heps : Negligible eps := negligible_ringCT_fork_eps hn hT hq hDlog
  have hSD := negligible_salt_half hSaltS
  refine AIROM.negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 2 * nRing n)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2) (ε := fun _ => eps) (c := 2)
    (hT.add ((PolynomiallyBounded.const 2).mul hn))
    (fun n => Nat.add_pos_right (T n) (Nat.mul_pos (by decide) (NeZero.pos (nRing n))))
    hSD (fun _ => heps) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hDlogBound d] with n hnB hS0
    have haux : ∀ {S0 : ℕ} (A0 : RingCTBalanceAdversary (Salt n) (G n) (M n) (q n) (nRing n)
        (kOut n) S0), S0 = 0 →
        (∀ (O : BitFixingOracle (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n))
            (G n) ((n + 1) ^ (d + 1) * (S0 + n + 1) * (T n + 2 * nRing n))) (σ : BitString S0),
          (Game.succProbability (ringCTBalanceDlogGame (g n) (e n) (T n) O (A0.online σ)) : ℝ) ≤
            (eps_dlog n : ℝ)) →
        A0.IsQueryBounded (T n) →
        Game.succProbability (ringCTBalanceGame (g n) (e n) A0) ≤ eps n := by
      rintro _ A0 rfl hB0 hA0
      have hd0 : (Game.succProbability (ringCTBalanceDlogGame (g n) (e n) (T n)
          ⟨∅, le_rfl, fun _ => 0⟩ (A0.online Fin.elim0)) : ℝ) ≤ (eps_dlog n : ℝ) := by
        simpa [ringCTBalanceDlogGame, BitFixingOracle.toPMF_empty_eq_uniformOracle] using
          hB0 ⟨∅, Nat.zero_le _, fun _ => 0⟩ Fin.elim0
      have hb := rom_ringCTBalance_le_of_dlog_le (g n) (hg n) (e n) A0 hA0 hd0
      apply NNReal.coe_le_coe.mp
      simpa only [eps, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hb
    have hres := haux (A n) hS0 hnB (hA n)
    simp only [NNReal.coe_ofNat]
    linarith [NNReal.coe_le_coe.mpr hres, NNReal.coe_nonneg (eps n)]
  · filter_upwards [hDlogBound d] with n hnB _
    dsimp only
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 2 * nRing n)
    have hreg := reg_bound_real n d (S n) (T n) (nRing n)
    have hb := airom_ringCTBalance_le_two_of_dlog_le (g n) (hg n) (e n) (A n) (hA n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg hnB
    have hlog_nn : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((T n + 2 * nRing n : ℕ) : ℝ) / (P : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
    have hdiv : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) =
        (P : ℝ) / ((Fintype.card (Salt n) : ℝ) / 2) := by ring
    simp only [eps, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_ofNat] at hb ⊢
    linarith

/-- Sharp asymptotic `AI-ROM` ring-spend key-only reduction step (`#25914`): requires NO redundant
`2 ^ n <= |Salt n|` hypothesis. -/
public theorem negligible_airom_ringCTSpend_of_dlog_le {S T : ℕ → ℕ} {eps_dlog : ℕ → ℝ≥0}
    (hn : PolynomiallyBounded nRing) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n) (hDlog : Negligible eps_dlog)
    (g h : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (e : ∀ n, G n ≃ ZMod (q n))
    (A : ∀ n, RingCTSpendAdversary (Salt n) (G n) (M n) (q n) (nRing n) (kOut n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hDlogBound : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 2 * nRing n)
      ∀ (O : BitFixingOracle (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n))
          (G n) P) (σ : BitString (S n)),
        (Game.succProbability
          (ringCTSpendDlogGame (g n) (h n) (e n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_dlog n : ℝ)) :
    Negligible (fun n => Game.succProbability (ringCTSpendGame (g n) (h n) (e n) (A n))) := by
  let eps : ℕ → ℝ≥0 := fun n =>
    ((nRing n * (T n + nRing n) : ℕ) : ℝ≥0) / (q n : ℝ≥0) +
      ((nRing n * T n : ℕ) : ℝ≥0) * ((T n : ℝ≥0) / (q n : ℝ≥0) +
        (√((T n : ℝ) * (eps_dlog n : ℝ))).toNNReal)
  have heps : Negligible eps := negligible_ringCT_fork_eps hn hT hq hDlog
  have hSD := negligible_salt_half hSaltS
  refine AIROM.negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 2 * nRing n)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2) (ε := fun _ => eps) (c := 2)
    (hT.add ((PolynomiallyBounded.const 2).mul hn))
    (fun n => Nat.add_pos_right (T n) (Nat.mul_pos (by decide) (NeZero.pos (nRing n))))
    hSD (fun _ => heps) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hDlogBound d] with n hnB hS0
    have haux : ∀ {S0 : ℕ} (A0 : RingCTSpendAdversary (Salt n) (G n) (M n) (q n) (nRing n)
        (kOut n) S0), S0 = 0 →
        (∀ (O : BitFixingOracle (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n))
            (G n) ((n + 1) ^ (d + 1) * (S0 + n + 1) * (T n + 2 * nRing n))) (σ : BitString S0),
          (Game.succProbability
            (ringCTSpendDlogGame (g n) (h n) (e n) (T n) O (A0.online σ)) : ℝ) ≤ (eps_dlog n : ℝ)) →
        A0.IsQueryBounded (T n) →
        Game.succProbability (ringCTSpendGame (g n) (h n) (e n) A0) ≤ eps n := by
      rintro _ A0 rfl hB0 hA0
      have hd0 : (Game.succProbability (ringCTSpendDlogGame (g n) (h n) (e n) (T n)
          ⟨∅, le_rfl, fun _ => 0⟩ (A0.online Fin.elim0)) : ℝ) ≤ (eps_dlog n : ℝ) := by
        let P0 := (n + 1) ^ (d + 1) * (0 + n + 1) * (T n + 2 * nRing n)
        let O1 : BitFixingOracle
            (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n)) (G n) P0 :=
          ⟨∅, Nat.zero_le P0, fun _ => 0⟩
        let O2 : BitFixingOracle
            (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n)) (G n) 0 :=
          ⟨∅, le_rfl, fun _ => 0⟩
        have hor : O1.toPMF = O2.toPMF := by
          rw [BitFixingOracle.toPMF_empty_eq_uniformOracle,
            BitFixingOracle.toPMF_empty_eq_uniformOracle]
        have hgeq : ringCTSpendDlogGame (g n) (h n) (e n) (T n) O1 (A0.online Fin.elim0) =
            ringCTSpendDlogGame (g n) (h n) (e n) (T n) O2 (A0.online Fin.elim0) := by
          cases hT : T n <;> simp only [ringCTSpendDlogGame, hor]
        rw [show (Game.succProbability (ringCTSpendDlogGame (g n) (h n) (e n) (T n)
            ⟨∅, le_rfl, fun _ => 0⟩ (A0.online Fin.elim0)) : ℝ) =
            (Game.succProbability (ringCTSpendDlogGame (g n) (h n) (e n) (T n)
            O2 (A0.online Fin.elim0)) : ℝ) from rfl, ← hgeq]
        exact hB0 O1 Fin.elim0
      have hb := rom_ringCTSpend_le_of_dlog_le (g n) (h n) (hg n) (e n) A0 hA0 hd0
      apply NNReal.coe_le_coe.mp
      simpa only [eps, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hb
    have hres := haux (A n) hS0 hnB (hA n)
    simp only [NNReal.coe_ofNat]
    linarith [NNReal.coe_le_coe.mpr hres, NNReal.coe_nonneg (eps n)]
  · filter_upwards [hDlogBound d] with n hnB _
    dsimp only
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 2 * nRing n)
    have hreg := reg_bound_real n d (S n) (T n) (nRing n)
    have hb := airom_ringCTSpend_le_two_of_dlog_le (g n) (h n) (hg n) (e n) (A n) (hA n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hreg hnB
    have hlog_nn : 0 ≤ 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((T n + 2 * nRing n : ℕ) : ℝ) / (P : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
    have hdiv : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) =
        (P : ℝ) / ((Fintype.card (Salt n) : ℝ) / 2) := by ring
    simp only [eps, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_ofNat] at hb ⊢
    linarith

/-- Sharp asymptotic `AI-ROM` signer-anonymity reduction step (`#25914`): requires NO redundant
`2 ^ n <= |Salt n|` hypothesis (only `Negligible (S n / |Salt n|)` and `∀ᶠ n, 2 ^ n <= |G n|`). -/
public theorem negligible_airom_ringCTAnon_of_ddh_le {S T : ℕ → ℕ} {eps_ddh : ℕ → ℝ≥0}
    (hn : PolynomiallyBounded nRing) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G n)) (hDDH : Negligible eps_ddh)
    (g h : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (e : ∀ n, G n ≃ ZMod (q n))
    (A : ∀ n, RingCTAnonAdversary (Salt n) (G n) (M n) (State n) (q n) (nRing n) (kOut n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hDDHBound : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2 * nRing n)
      ∀ (O : BitFixingOracle (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n))
          (G n) P) (σ : BitString (S n)) (sel : Bool),
        (Game.advantage
          (ringCTDDHGame (g n) (h n) (e n) sel false O ((A n).online σ))
          (ringCTDDHGame (g n) (h n) (e n) sel true O ((A n).online σ)) : ℝ) ≤ (eps_ddh n : ℝ)) :
    Negligible (fun n =>
      Game.advantage (ringCTAnonGame (g n) (h n) (e n) false (A n))
        (ringCTAnonGame (g n) (h n) (e n) true (A n))) := by
  let eps : ℕ → ℝ≥0 := fun n =>
    2 * (((nRing n * T n + (nRing n).choose 2 : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0)) +
      2 * (nRing n : ℝ≥0) * eps_ddh n
  have heps : Negligible eps := by
    have hinv : Negligible (fun n => (1 : ℝ≥0) / (Fintype.card (G n) : ℝ≥0)) := by
      have hle : ∀ᶠ n in Filter.atTop,
          (1 : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) ≤ 1 / (2 : ℝ≥0) ^ n := by
        filter_upwards [hG] with n hGn; gcongr; exact_mod_cast hGn
      negligible eventually hle
    have hpoly : PolynomiallyBounded (fun n => 2 * (nRing n * T n + nRing n * nRing n)) := by
      fun_prop
    have ht1 : Negligible (fun n =>
        2 * (((nRing n * T n + (nRing n).choose 2 : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0))) := by
      have hle : ∀ n,
          2 * (((nRing n * T n + (nRing n).choose 2 : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0)) ≤
            ((2 * (nRing n * T n + nRing n * nRing n) : ℕ) : ℝ≥0) *
              ((1 : ℝ≥0) / (Fintype.card (G n) : ℝ≥0)) := fun n => by
        have hc : (nRing n).choose 2 ≤ nRing n * nRing n :=
          (Nat.choose_le_pow (nRing n) 2).trans_eq (pow_two (nRing n))
        rw [mul_one_div, show 2 * (((nRing n * T n + (nRing n).choose 2 : ℕ) : ℝ≥0) /
          (Fintype.card (G n) : ℝ≥0)) =
          ((2 * (nRing n * T n + (nRing n).choose 2) : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) by
            push_cast; ring]
        have hnat : 2 * (nRing n * T n + (nRing n).choose 2) ≤
            2 * (nRing n * T n + nRing n * nRing n) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left hc _)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      exact negligible_of_le (hinv.polynomiallyBounded_mul hpoly) hle
    have ht2 : Negligible (fun n => 2 * (nRing n : ℝ≥0) * eps_ddh n) := by
      have hm := hDDH.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hn)
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hm
    exact ht1.add ht2
  refine AIROM.negligible_of_airom_poly (S := S) (T_exp := fun n => 2 * T n + 2 * nRing n)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := fun _ => eps) (c := 1)
    (((PolynomiallyBounded.const 2).mul hT).add ((PolynomiallyBounded.const 2).mul hn))
    (fun n => Nat.add_pos_right _ (Nat.mul_pos (by decide) (NeZero.pos (nRing n))))
    hSaltS (fun _ => heps) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hDDHBound d] with n hnB hS0
    have haux : ∀ {S0 : ℕ} (A0 : RingCTAnonAdversary (Salt n) (G n) (M n) (State n) (q n)
        (nRing n) (kOut n) S0), S0 = 0 →
        (∀ (O : BitFixingOracle (RingCTDomain (Salt n) (G n) (M n) (q n) (nRing n) (kOut n))
            (G n) ((n + 1) ^ (d + 1) * (S0 + n + 1) * (2 * T n + 2 * nRing n)))
            (σ : BitString S0) (sel : Bool),
          (Game.advantage
            (ringCTDDHGame (g n) (h n) (e n) sel false O (A0.online σ))
            (ringCTDDHGame (g n) (h n) (e n) sel true O (A0.online σ)) : ℝ) ≤ (eps_ddh n : ℝ)) →
        A0.IsQueryBounded (T n) →
        Game.advantage (ringCTAnonGame (g n) (h n) (e n) false A0)
          (ringCTAnonGame (g n) (h n) (e n) true A0) ≤ eps n := by
      rintro _ A0 rfl hB0 hA0
      have hd0 : ∀ sel : Bool, (Game.advantage
          (ringCTDDHGame (g n) (h n) (e n) sel false ⟨∅, le_rfl, fun _ => 0⟩ (A0.online Fin.elim0))
          (ringCTDDHGame (g n) (h n) (e n) sel true ⟨∅, le_rfl, fun _ => 0⟩ (A0.online Fin.elim0)) :
          ℝ) ≤ (eps_ddh n : ℝ) := fun sel => by
        simpa [ringCTDDHGame, BitFixingOracle.toPMF_empty_eq_uniformOracle] using
          hB0 ⟨∅, Nat.zero_le _, fun _ => 0⟩ Fin.elim0 sel
      have hb := rom_ringCTAnon_le_of_ddh_le (g n) (h n) (hg n) (e n) A0 hA0 hd0
      apply NNReal.coe_le_coe.mp
      simpa only [eps, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_ofNat] using hb
    simpa only [NNReal.coe_one, one_mul] using (NNReal.coe_le_coe.mpr (haux (A n) hS0 hnB (hA n)))
  · filter_upwards [hDDHBound d] with n hnB _
    have hb := airom_ringCTAnon_le_of_ddh_le (g n) (h n) (hg n) (e n) (A n) (hA n)
      (P := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2 * nRing n))
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos _))
        (Nat.add_pos_right _ (Nat.mul_pos (by decide) (NeZero.pos (nRing n)))))
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (hnB)
    simp only [eps, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_ofNat, NNReal.coe_one, one_mul, Nat.cast_add, Nat.cast_one] at hb ⊢
    linarith

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

private theorem prime_17 : Nat.Prime 17 := by decide

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain (BitString 16) (ZMod 17) Unit 17 1 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    let A : RingCTBalanceAdversary (BitString 16) (ZMod 17) Unit 17 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c =>
          pure ⟨⟨fun _ => ⟨1, 0⟩, fun _ => 0, 0, ()⟩,
            ⟨c.1, 0, 0, fun _ => 0, fun _ => 0⟩, fun _ => (0, 0), fun _ => (0, 0)⟩ }
    (Game.succProbability (ringCTBalanceGame (1 : ZMod 17) (Equiv.refl _) A) : ℝ) ≤
      ((1 * (1 + 1) : ℕ) : ℝ) / 17 +
        ((1 * 1 : ℕ) : ℝ) * ((1 : ℝ) / 17 +
          √((1 : ℝ) * (Game.succProbability (ringCTBalanceDlogGame (1 : ZMod 17) (Equiv.refl _) 1 O
              (A.online Fin.elim0)) : ℝ))) := by
  intro _ O A
  dsimp only [O]
  have hb := rom_ringCTBalance_le_of_dlog_le (T := 1) (1 : ZMod 17) (by decide) (Equiv.refl _) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1) le_rfl
  convert hb using 1
  simp only [Nat.cast_one, Nat.cast_ofNat]
  congr!

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let A : RingCTSpendAdversary (BitString 16) (ZMod 17) Unit 17 1 1 1 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          pure ⟨⟨fun i => ⟨c.pks i, 0⟩, fun _ => 0, 0, ()⟩,
            ⟨c.salt, 0, 0, fun _ => 0, fun _ => 0⟩⟩ }
    (Game.succProbability (ringCTSpendGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) A) : ℝ) ≤
      2 * ((16 : ℝ) / (Fintype.card (BitString 16) : ℝ) +
            ((1 * (1 + 1) : ℕ) : ℝ) / 17 +
            ((1 * 1 : ℕ) : ℝ) * ((1 : ℝ) / 17 + √((1 : ℝ) * (1 : ℝ)))) +
        (2 : ℝ) ^ (-(1 : ℝ)) := by
  intro _ A
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    airom_ringCTSpend_le_two_of_dlog_le (S := 1) (T := 1) (P := 16)
      (slack := 1) (eps_dlog := 1) (1 : ZMod 17) (1 : ZMod 17) (by decide) (Equiv.refl _) A
      (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)
      (by norm_num) (by norm_num) fun _ _ => Probability.PMF.toReal_apply_le_one _ true

private example :
    let qSeq : ℕ → ℕ := fun n => (Nat.exists_infinite_primes (2 ^ n)).choose
    have : ∀ n, Fact (qSeq n).Prime := fun n => ⟨(Nat.exists_infinite_primes (2 ^ n)).choose_spec.2⟩
    let A : ∀ n, RingCTAnonAdversary (BitString n) (ZMod (qSeq n)) Unit Unit (qSeq n) 1 1 0 :=
      fun _ => { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure (.guess false) }
    Negligible (fun n =>
      Game.advantage
        (ringCTAnonGame (1 : ZMod (qSeq n)) (1 : ZMod (qSeq n)) (Equiv.refl _) false (A n))
        (ringCTAnonGame (1 : ZMod (qSeq n)) (1 : ZMod (qSeq n)) (Equiv.refl _) true (A n))) := by
  intro qSeq _ A
  refine negligible_airom_ringCTAnon_of_ddh_le (S := fun _ => 0) (T := fun _ => 1)
    (eps_ddh := fun _ => 0) (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1)
    (by simp)
    (Filter.Eventually.of_forall fun n => by
      simpa [ZMod.card] using (Nat.exists_infinite_primes (2 ^ n)).choose_spec.1)
    negligible_zero (fun _ => 1) (fun n => 1)
    (fun n => by
      have hp : 1 < qSeq n := (Nat.exists_infinite_primes (2 ^ n)).choose_spec.2.one_lt
      exact_mod_cast one_ne_zero (α := ZMod (qSeq n)))
    (fun _ => Equiv.refl _) A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)
    fun _ => Filter.Eventually.of_forall fun n O σ sel => by
      have heq : ringCTDDHGame (1 : ZMod (qSeq n)) (1 : ZMod (qSeq n)) (Equiv.refl _) sel false
          O ((A n).online σ) =
          ringCTDDHGame (1 : ZMod (qSeq n)) (1 : ZMod (qSeq n)) (Equiv.refl _) sel true
          O ((A n).online σ) := by
        simp [ringCTDDHGame, A, ProbComp.eval_pure, PMF.bind_const]
      simp [heq]

end Cslib.Crypto.AIROM.SaltedRingCT
