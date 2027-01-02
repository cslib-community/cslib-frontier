/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Games
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TranspEngine
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional Transparency of Salted Sanitizable Signatures in `BF-ROM` and `AI-ROM`

Proves unconditional concrete `(P, T)`-`BF-ROM`, concrete `(S, T)`-`AI-ROM`, junk-free `S = 0`
pure-ROM, and sharp asymptotic `Filter.Eventually` `Negligible` Transparency bounds for salted
random-oracle sanitizable signatures against any adaptive `q`-query adversary with `LoR`
fresh-vs-sanitized signing and `Sanit` oracles.

No computational hardness assumption is required: each hybrid step uses
`eval_sanit_sign_eq_signFreshTag` (via `ChameleonHash.eval_forge_pair_eq`) and
`SaltedSlice.bfrom_weighted_resample_le` (in `TranspEngine`), yielding
`2 * q * (P / (|Salt| * |Nonce|) + ((q + 1) * T + 5 * (q - 1)) / |Nonce|)` in `BF-ROM`
(and `2 * P / (|Salt| * |Nonce|)` at `q = 1, T = 0`), then lifted via
`airom_to_bfrom_distinguish_of_le` and `PolyLift.negligible_of_airom_poly`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSanitizableSig.bfrom_transp_le`: unconditional `(P, T)`-`BF-ROM`
  transparency bound.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_transp_le`,
  `Cslib.Crypto.AIROM.SaltedSanitizableSig.airom_transp_zero_le`: unconditional `(S, T)`-`AI-ROM`
  and junk-free `S = 0` pure-ROM transparency bounds.
* `Cslib.Crypto.AIROM.SaltedSanitizableSig.negligible_airom_transp`: unconditional asymptotic
  `AI-ROM` transparency theorem.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### `BF-ROM` Unconditional Transparency Bound -/

section BFROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [Nonempty SanPK]
  [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

/-- **Unconditional BF-ROM Transparency Bound.** Against any `P`-bit-fixing oracle `O`, every
adaptive `q`-query adversary `B` making at most `T` RO queries per round distinguishes fresh
signing (`b = false`) from sanitized signing (`b = true`) with advantage at most
`2 * q * (P / (|Salt| * |Nonce|) + ((q + 1) * T + 5 * (q - 1)) / |Nonce|)`. -/
public theorem bfrom_transp_le {P q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (transpExp fSig fSan q false) B)
      (bfromGame O (transpExp fSig fSan q true) B) : ℝ) ≤
      2 * (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ)) := by
  have hsplit (b : Bool) :
      Pr[bfromGame O (transpExp fSig fSan q b) B] =
        (Fintype.card SigPK : ℝ)⁻¹ * ∑ pkSig : SigPK,
          (Fintype.card SanPK : ℝ)⁻¹ * ∑ pkSan : SanPK,
            (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
              ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
                Pr[(transpLoop fSig fSan pkSig pkSan a b B q none).run fun q => pure (H q)] := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [transpExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pkSig _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun pkSan _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hsplit false,
    hsplit true, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun pkSig _ => ?_)) (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := SigPK)), one_mul])
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun pkSan _ => ?_)) (by positivity)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := SanPK)), one_mul])
  let term (k : ℕ) : ℝ := (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
    Pr[(transpHybridLoop fSig fSan pkSig pkSan a k B q none).run fun q => pure (H q)]
  have htel : ∀ m : ℕ, term 0 - term m = ∑ k ∈ Finset.range m, (term k - term (k + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  rw [show (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        Pr[(transpLoop fSig fSan pkSig pkSan a false B q none).run fun q => pure (H q)] -
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
        Pr[(transpLoop fSig fSan pkSig pkSan a true B q none).run fun q => pure (H q)] =
      ∑ k ∈ Finset.range q, (term k - term (k + 1)) by
    rw [← htel q]
    simp only [term, transpHybridLoop_zero,
      transpHybridLoop_of_le fSig fSan pkSig pkSan _ B q q none le_rfl]]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (g := fun _ => 2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
      (((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ)))
    fun k hk => ?_)).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring)
  have hsub : term k - term (k + 1) = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H,
      (O.toPMF H).toReal * (Pr[(transpHybridLoop fSig fSan pkSig pkSan a k B q none).run
        fun q => pure (H q)] - Pr[(transpHybridLoop fSig fSan pkSig pkSan a (k + 1) B q none).run
          fun q => pure (H q)]) := by
    simp only [term, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hsub]
  exact bfrom_transp_hybrid_step_le fSig fSan O B hB pkSig pkSan (Finset.mem_range.mp hk)

end BFROM

/-! ### Unconditional Concrete `AI-ROM`, Pure-ROM (`S = 0`), and Asymptotic Transparency -/

section ConcreteAIROM

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype SigPK] [Nonempty SigPK] [Fintype SanPK] [Nonempty SanPK]
  [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
  [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] [Fintype R] [DecidableEq R]

/-- **Unconditional Concrete `AI-ROM` Transparency Bound.** Lifts `bfrom_transp_le` through
`airom_to_bfrom_distinguish_of_le` for any `1 <= P` and `0 < slack`. -/
public theorem airom_transp_le {S q T P : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : TranspAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (transpGame fSig fSan q false A) (transpGame fSig fSan q true A) : ℝ) ≤
      2 * (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 5) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (transpExp fSig fSan q false) (transpExp fSig fSan q true)
    (fun _ hB => isQueryBounded_transpExp fSig fSan false hB)
    (fun _ hB => isQueryBounded_transpExp fSig fSan true hB)
    A hA hP hslack fun O σ => bfrom_transp_le fSig fSan O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional Pure-ROM (`S = 0`) Transparency Bound.** Junk-free zero-advice specialization
with no presampling budget `P` or failure `slack`. -/
public theorem airom_transp_zero_le {q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (A : TranspAdversary SigPK SanPK Salt FixMsg MutMsg Nonce R State 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (transpGame fSig fSan q false A) (transpGame fSig fSan q true A) : ℝ) ≤
      2 * (q : ℝ) * ((((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ)) := by
  rw [transpGame, transpGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_transp_le (P := 0) (q := q) fSig fSan ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

end ConcreteAIROM

section Asymptotic

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : ℕ → Type}
  [∀ n, AddCommGroup (R n)] [∀ n, Fintype (SigPK n)] [∀ n, Nonempty (SigPK n)]
  [∀ n, Fintype (SanPK n)] [∀ n, Nonempty (SanPK n)] [∀ n, DecidableEq (SanPK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (FixMsg n)] [∀ n, DecidableEq (FixMsg n)]
  [∀ n, Fintype (MutMsg n)] [∀ n, DecidableEq (MutMsg n)]
  [∀ n, Fintype (Nonce n)] [∀ n, Nonempty (Nonce n)] [∀ n, DecidableEq (Nonce n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]

omit [(n : ℕ) → DecidableEq (Salt n)] [∀ (n : ℕ), Nonempty (Nonce n)]
  [(n : ℕ) → DecidableEq (Nonce n)] in
private theorem negligible_transp_denom {S q : ℕ → ℕ}
    (hq : PolynomiallyBounded q)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hNonce : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n)) :
    Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Nonce n) : ℝ≥0) /
        (2 * (q n : ℝ≥0) + 1))) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Nonce n) : ℝ≥0) /
        (2 * (q n : ℝ≥0) + 1)) ≤
      ((2 * q n + 1 : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := by
    filter_upwards [hNonce] with n hNn
    have hN1 : (1 : ℝ≥0) ≤ (Fintype.card (Nonce n) : ℝ≥0) := by
      exact_mod_cast le_trans (Nat.one_le_pow n 2 (by norm_num)) hNn
    rw [div_div_eq_mul_div, mul_comm (S n : ℝ≥0), mul_div_assoc]
    have hdiv : (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Nonce n) : ℝ≥0)) ≤
        (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0) := by
      rw [← div_div]
      exact div_le_self (by positivity) hN1
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hprod : Negligible fun n =>
      ((2 * q n + 1 : ℕ) : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) :=
    hSaltS.polynomiallyBounded_mul (by fun_prop)
  negligible eventually hle

/-- **Unconditional Asymptotic `AI-ROM` Transparency.** For polynomially bounded `q` and `T`,
negligible `S n / |Salt n|`, and exponentially large `|Nonce n|`, every `(S, T)`-`AI-ROM` adversary
has negligible distinguishing advantage between freshly signed and sanitized signatures. Reuses
`PolyLift.negligible_of_airom_poly`. -/
public theorem negligible_airom_transp {S q T : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hNonce : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n))
    (fSig : ∀ n, SigPK n → R n ≃ R n) (fSan : ∀ n, SanPK n → R n ≃+ R n)
    (A : ∀ n, TranspAdversary (SigPK n) (SanPK n) (Salt n) (FixMsg n) (MutMsg n) (Nonce n) (R n)
      (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (transpGame (fSig n) (fSan n) (q n) false (A n))
      (transpGame (fSig n) (fSan n) (q n) true (A n))) := by
  let polyQ : ℕ → ℕ := fun n => 2 * q n * ((q n + 1) * T n + 5 * q n)
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have heps : Negligible fun n => (polyQ n : ℝ≥0) / (Fintype.card (Nonce n) : ℝ≥0) := by
    have hle : ∀ᶠ n in Filter.atTop,
        (polyQ n : ℝ≥0) / (Fintype.card (Nonce n) : ℝ≥0) ≤ (polyQ n : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      filter_upwards [hNonce] with n hNn
      have hN' : (2 : ℝ≥0) ^ n ≤ (Fintype.card (Nonce n) : ℝ≥0) := by exact_mod_cast hNn
      gcongr
    negligible eventually hle
  have hsub (n : ℕ) :
      2 * (q n : ℝ) * ((((q n + 1) * T n + 5 * (q n - 1) : ℕ) : ℝ) /
          (Fintype.card (Nonce n) : ℝ)) ≤
        (1 : ℝ) * (((polyQ n : ℝ≥0) / (Fintype.card (Nonce n) : ℝ≥0) : ℝ≥0) : ℝ) := by
    have hnat : 2 * q n * ((q n + 1) * T n + 5 * (q n - 1)) ≤ polyQ n :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (Nat.sub_le _ 1)) _)
    have hcast : ((2 * q n * ((q n + 1) * T n + 5 * (q n - 1)) : ℕ) : ℝ) ≤ (polyQ n : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg (Fintype.card (Nonce n)))
    simp only [one_mul, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_ofNat] at hdiv ⊢
    linarith [show 2 * (q n : ℝ) * ((((q n + 1) * T n + 5 * (q n - 1) : ℕ) : ℝ) /
        (Fintype.card (Nonce n) : ℝ)) =
      2 * (q n : ℝ) * (((q n + 1) * T n + 5 * (q n - 1) : ℕ) : ℝ) /
        (Fintype.card (Nonce n) : ℝ) by ring]
  refine negligible_of_airom_poly (S := S) (T_exp := fun n => (q n + 1) * (T n + 5))
    (denom := fun n =>
      (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Nonce n) : ℝ≥0) / (2 * (q n : ℝ≥0) + 1))
    (ε := fun _ n => (polyQ n : ℝ≥0) / (Fintype.card (Nonce n) : ℝ≥0)) (c := 1)
    (by fun_prop) (fun n => Nat.mul_pos (Nat.succ_pos _) (by omega))
    (negligible_transp_denom hq hSaltS hNonce) (fun _ => heps)
    (fun _ => .of_forall fun n hS => by
      have haux : ∀ (s : ℕ) (As : TranspAdversary (SigPK n) (SanPK n) (Salt n) (FixMsg n)
          (MutMsg n) (Nonce n) (R n) (State n) s), As.IsQueryBounded (T n) → s = 0 →
          (Game.advantage (transpGame (fSig n) (fSan n) (q n) false As)
            (transpGame (fSig n) (fSan n) (q n) true As) : ℝ) ≤
            2 * (q n : ℝ) * ((((q n + 1) * T n + 5 * (q n - 1) : ℕ) : ℝ) /
              (Fintype.card (Nonce n) : ℝ)) := by
        rintro _ As hAs rfl
        exact airom_transp_zero_le (fSig n) (fSan n) As hAs
      exact (haux (S n) (A n) (hA n) hS).trans (hsub n))
    (fun d => .of_forall fun n _ => by
      dsimp only
      set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 5))
      have hb := airom_transp_le (q := q n) (P := P) (slack := ((n + 1 : ℕ) : ℝ))
        (fSig n) (fSan n) (A n) (hA n)
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (by omega))
          (Nat.mul_pos (Nat.succ_pos _) (by omega))) (by positivity)
      have h1 : 2 * (q n : ℝ) * ((P : ℝ) / ((Fintype.card (Salt n) : ℝ) *
            (Fintype.card (Nonce n) : ℝ))) ≤
          (P : ℝ) / (((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Nonce n) : ℝ≥0) /
            (2 * (q n : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
        push_cast
        rw [div_div_eq_mul_div]
        have hmul := mul_le_mul_of_nonneg_right (show 2 * (q n : ℝ) ≤ 2 * (q n : ℝ) + 1 by linarith)
          (show 0 ≤ (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Nonce n) : ℝ)) by
            positivity)
        simpa only [mul_div_assoc', mul_comm (P : ℝ)] using hmul
      simp only [NNReal.coe_one]
      linarith [hsub n])

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private example :
    let fSig : Unit → (Fin 4 → ZMod 2) ≃ (Fin 4 → ZMod 2) := fun _ => Equiv.refl _
    let fSan : Unit → (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2) := fun _ => AddEquiv.refl _
    let A : TranspAdversary Unit Unit (BitString 12) Unit Unit (BitString 10) (Fin 4 → ZMod 2)
        Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (TranspQuery.guess false) }
    (Game.advantage (transpGame fSig fSan 1 false A) (transpGame fSig fSan 1 true A) : ℝ) <
      1 / 4 := by
  intro fSig fSan A
  have h := airom_transp_le (S := 4) (q := 1) (T := 1) (P := 2048) (slack := 4) fSig fSan A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hN : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h.trans_lt ?_
  rw [hSalt, hN, h2pow]
  push_cast
  linarith

private example :
    let fSig (n : ℕ) : Unit → (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := fun _ => Equiv.refl _
    let fSan (n : ℕ) : Unit → (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2) := fun _ => AddEquiv.refl _
    let A (n : ℕ) : TranspAdversary Unit Unit (BitString n) Unit Unit (BitString n)
        (Fin n → ZMod 2) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (TranspQuery.guess false) }
    Negligible (fun n => Game.advantage (transpGame (fSig n) (fSan n) n false (A n))
      (transpGame (fSig n) (fSan n) n true (A n))) := by
  intro fSig fSan A
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  exact negligible_airom_transp PolynomiallyBounded.id (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString]) fSig fSan A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)

end Cslib.Crypto.AIROM.SaltedSanitizableSig
