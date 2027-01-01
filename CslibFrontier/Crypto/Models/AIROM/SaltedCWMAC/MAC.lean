/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Carter-Wegman-Shoup MAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for salted Carter-Wegman-Shoup universal-hash-then-RO MAC over any
`eps`-almost-universal (hence any `eps`-AXU) hash family `h : KH -> M -> Digest` in `(P, T)`-
`BF-ROM` and `(S, T)`-`AI-ROM` via a PRF-to-MAC reduction from `bfrom_saltedCwmacPRF_le`, together
with a junk-free `S = 0` pure-ROM corollary and a sharp `Filter.Eventually` `Negligible` lift.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.bfrom_saltedCwmacMac_le`: unconditional `(P, T)`-`BF-ROM`
  EUF-CMA bound `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 * eps + 1 / |Tag|`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le_two`: multiplicative-factor-2 `AI-ROM`
  bound when `(S + slack) * ((q + 1) * (T + 2)) <= P`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le_pure`: junk-free `S = 0` pure-ROM bound
  `((q + 2) * T) / |K| + (q + 1).choose 2 * eps + 1 / |Tag|` with no `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.SaltedCWMAC.negligible_airom_saltedCwmacMac`: asymptotic `Negligible`
  EUF-CMA security under sharp positive sufficient hypotheses on `q`, `T`, `S / (|Salt| * |K|)`,
  `|K|⁻¹`, `|Tag|⁻¹`, and `eps`.
-/

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### PRF-to-MAC Reduction -/

section Reduction

variable {Salt K KH M Digest Tag State : Type}

private abbrev MacPrfState (M Tag State : Type) : Type :=
  (ℕ × List M × State) ⊕ (List M × M × Tag)

private noncomputable def macLoopWith [DecidableEq M] [DecidableEq Tag] (a : Salt)
    (f : M → ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ℕ → List M → Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, t) =>
      let t' ← f m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        macLoopWith a f B r' (m :: log) (some (st', t))

private noncomputable def macToPrfAdv [DecidableEq M] [DecidableEq Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    Salt × Option (MacPrfState M Tag State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × MacPrfState M Tag State) ⊕ Bool)
  | (_, some (Sum.inr (log, m, t), t')) => pure (Sum.inr (decide (m ∉ log ∧ t' = t)))
  | (a, none) => do
    match ← B (a, none) with
    | Sum.inr (m, t) => return Sum.inl (m, Sum.inr ([], m, t))
    | Sum.inl (m, st') =>
      match q with
      | 0 => return Sum.inr false
      | q' + 1 => return Sum.inl (m, Sum.inl (q', [m], st'))
  | (a, some (Sum.inl (r, log, st), t0)) => do
    match ← B (a, some (st, t0)) with
    | Sum.inr (m, t) => return Sum.inl (m, Sum.inr (log, m, t))
    | Sum.inl (m, st') =>
      match r with
      | 0 => return Sum.inr false
      | r' + 1 => return Sum.inl (m, Sum.inl (r', m :: log, st'))

private theorem isQueryBounded_macToPrfAdv [DecidableEq M] [DecidableEq Tag] {T : ℕ} (q : ℕ)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (macToPrfAdv q B c).IsQueryBounded T := by
  rintro ⟨a, _ | ⟨⟨r, log, st⟩ | ⟨log, m, t⟩, t0⟩⟩
  · refine ((hB (a, none)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases q <;> exact .pure _ 0
  · refine ((hB (a, some (st, t0))).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases r <;> exact .pure _ 0
  · exact .pure _ T

private theorem cwmacLoop_macToPrfAdv_aux [DecidableEq M] [DecidableEq Tag] (q : ℕ) (a : Salt)
    (f : M → ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : State) (t0 : Tag),
      cwmacLoop a f (macToPrfAdv q B) (r + 1) (some (Sum.inl (r, log, st), t0)) =
        macLoopWith a f B r log (some (st, t0))
  | 0, log, st, t0 => by
    unfold cwmacLoop macToPrfAdv macLoopWith
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inl _ => simp
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [cwmacLoop]
      simp
  | r' + 1, log, st, t0 => by
    unfold cwmacLoop macToPrfAdv macLoopWith
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inl p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t => ?_)
      exact cwmacLoop_macToPrfAdv_aux q a f B r' (p.1 :: log) p.2 t
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [cwmacLoop]
      simp

private theorem cwmacLoop_macToPrfAdv_init [DecidableEq M] [DecidableEq Tag] (q : ℕ) (a : Salt)
    (f : M → ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    cwmacLoop a f (macToPrfAdv q B) (q + 1) none = macLoopWith a f B q [] none := by
  unfold cwmacLoop macToPrfAdv macLoopWith
  simp only [bind_assoc]
  refine congrArg (B (a, none) >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr p =>
    simp only [pure_bind]
    refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
    rw [cwmacLoop]
    simp
  | inl p =>
    cases q with
    | zero => simp
    | succ q' =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t => ?_)
      exact cwmacLoop_macToPrfAdv_aux (q' + 1) a f B q' [p.1] p.2 t

private theorem saltedCwmacMacLoop_eq_macLoopWith [DecidableEq M] [DecidableEq Tag]
    (h : KH → M → Digest) (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      saltedCwmacMacLoop h a k B r log st =
        macLoopWith a (cwmacQueryM h a k) B r log st
  | r, log, st => by
    unfold saltedCwmacMacLoop macLoopWith
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr p => simp
    | inl p =>
      cases r with
      | zero => rfl
      | succ r' =>
        exact congrArg (_ >>= ·) (funext fun t =>
          saltedCwmacMacLoop_eq_macLoopWith h a k B r' (p.1 :: log) (some (p.2, t)))

private theorem eval_macLoopWith_rf_eq_blind [DecidableEq M] [DecidableEq Tag]
    (H₀ : CwmacDomain Salt K Digest → CwmacRange KH Tag) (a : Salt) (rf : M → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      ProbComp.eval ((macLoopWith a (fun m => pure (rf m)) B r log st).run fun x => pure (H₀ x)) =
        ProbComp.eval ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x)) r log st).run
          fun m => pure (rf m))
  | 0, log, st => by
    unfold macLoopWith blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp <;> rfl
  | r' + 1, log, st => by
    unfold macLoopWith blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      simp only [pure_bind]
      exact eval_macLoopWith_rf_eq_blind H₀ a rf B r' (p.1 :: log) (some (p.2, rf p.1))

end Reduction

/-! ### Main `BF-ROM`, `AI-ROM`, Pure-ROM, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K KH M Digest Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
  [Finite M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- **BF-ROM Salted Carter-Wegman-Shoup MAC EUF-CMA Bound.** Derived via PRF-to-MAC reduction from
`bfrom_saltedCwmacPRF_le`. Holds unconditionally for all `P, q, T : Nat` (including `P = 0`,
`q = 0`, `T = 0`, `|Salt| = 1`, and `eps = 0`). -/
public theorem bfrom_saltedCwmacMac_le {P q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (O : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedCwmacMacExp h q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  let := Fintype.ofFinite M
  have hreal_eq : bfromGame O (saltedCwmacMacExp h q) B =
      bfromGame O (saltedCwmacRealExp h (q + 1)) (macToPrfAdv q B) := by
    simp only [bfromGame, evalAgainstOracle, saltedCwmacMacExp, saltedCwmacRealExp,
      saltedCwmacRealLoop, saltedCwmacMacLoop_eq_macLoopWith, cwmacLoop_macToPrfAdv_init]
  have hrand_le : (Game.succProbability
      (bfromGame O (saltedCwmacRandExp (q + 1)) (macToPrfAdv q B)) : ℝ) ≤
      1 / (Fintype.card Tag : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine Probability.PMF.sum_mul_le O.toPMF _ (1 / (Fintype.card Tag : ℝ)) fun H₀ => ?_
    simp only [saltedCwmacRandExp, saltedCwmacRandLoop, cwmacLoop_macToPrfAdv_init, run_bind,
      run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ => 1 / (Fintype.card Tag : ℝ)) fun a _ => ?_)
        (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)).trans_eq ?_
    · simp_rw [eval_macLoopWith_rf_eq_blind H₀ a _ B q [] none]
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, List.toFinset_nil,
        Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le (fun s => (B (a, s)).run fun x => pure (H₀ x)) q [] none
          (fun _ => Classical.choice ‹Nonempty Tag›)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)), one_mul]
  have hprf := bfrom_saltedCwmacPRF_le (q := q + 1) h hh O (macToPrfAdv q B)
    (isQueryBounded_macToPrfAdv q hB)
  rw [Game.coe_advantage] at hprf
  rw [hreal_eq]
  linarith [(le_abs_self _).trans hprf, hrand_le]

/-- **AI-ROM Salted Carter-Wegman-Shoup MAC EUF-CMA Bound.** Valid for all `P >= 1` and
`slack > 0`. -/
public theorem airom_saltedCwmacMac_le {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedCwmacMacExp h q)
    (fun _ hB => isQueryBounded_saltedCwmacMacExp h hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedCwmacMac_le h hh O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Carter-Wegman-Shoup MAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 2) <= P`.** -/
public theorem airom_saltedCwmacMac_le_two {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + 2) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hexp_le :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
      _ = 2 := Real.exp_log two_pos
  exact (airom_saltedCwmacMac_le h hh A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

/-- **Pure-ROM (`S = 0`) Salted Carter-Wegman-Shoup MAC EUF-CMA Corollary.** Junk-free bound with
no presampling budget `P` or `slack`. -/
public theorem airom_saltedCwmacMac_le_pure {q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  let d : CwmacRange KH Tag := Classical.choice inferInstance
  rw [saltedCwmacMacGame, airomGame_zero_eq_bfrom_empty _ A d]
  have hb := bfrom_saltedCwmacMac_le (q := q) h hh
    (⟨∅, le_rfl, fun _ => d⟩ : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0)
    (A.online fun i => Fin.elim0 i) (hA.online_bounded _)
  simpa only [Nat.cast_zero, zero_div, zero_add] using hb

end MainBounds

private theorem cwmac_mac_negl_step {Salt K KH M Digest Tag State : Type} {S q T n : ℕ} {ε : ℝ≥0}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
    [Finite M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (hh : IsUniversalHash (PMF.uniformOfFintype KH) h (ε : ℝ≥0∞))
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      ((2 * ((q + 1) * (T + 2)) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      ((2 * ((q + 1) * (T + 2) * (n + 1) + (q + 2) * T) : ℕ) : ℝ) * (Fintype.card K : ℝ)⁻¹ +
      ((2 * ((q + 1) * (q + 1)) : ℕ) : ℝ) * (ε : ℝ) +
      2 * (Fintype.card Tag : ℝ)⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P : ℕ := (S + (n + 1)) * ((q + 1) * (T + 2))
  have hb := airom_saltedCwmacMac_le_two h hh A hA (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (P := P) (by
      dsimp only [P]
      push_cast
      rfl)
  have hSK_ge : (Fintype.card K : ℝ) ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast Fintype.card_pos (α := Salt))
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((q + 1) * (T + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (((q + 1) * (T + 2) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Fintype.card K : ℝ)⁻¹ := by
    rw [show (P : ℝ) = (((q + 1) * (T + 2) : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      dsimp only [P]
      push_cast
      ring, mul_div_assoc, add_div, mul_add, mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hSK_ge) (by positivity)
  have hch : (q + 1).choose 2 ≤ (q + 1) * (q + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : ((q + 1).choose 2 : ℝ) * (ε : ℝ) ≤ (((q + 1) * (q + 1) : ℕ) : ℝ) * (ε : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (NNReal.coe_nonneg ε)
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div,
    div_eq_mul_inv (a := (((q + 2) * T : ℕ) : ℝ))] at hb
  push_cast at hb ht1 ht3 ⊢
  linarith

/-- **Asymptotic `AI-ROM` Salted Carter-Wegman-Shoup MAC EUF-CMA Security.** Sharp lift requiring
only `PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * |K n|))`,
`Negligible (|K n|⁻¹)`, `Negligible (|Tag n|⁻¹)`, eventual `eps n`-universality of `h n`,
`Negligible eps`, and eventual `T n`-query boundedness of `A n`. -/
public theorem negligible_airom_saltedCwmacMac
    {Salt K KH M Digest Tag State : ℕ → Type} {S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (KH n)] [∀ n, Nonempty (KH n)]
    [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Finite (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)] [∀ n, DecidableEq (Tag n)]
    (h : ∀ n, KH n → M n → Digest n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : Negligible (fun n => (Fintype.card (K n) : ℝ≥0)⁻¹))
    (hTag : Negligible (fun n => (Fintype.card (Tag n) : ℝ≥0)⁻¹))
    (hε_univ : ∀ᶠ n in Filter.atTop,
      IsUniversalHash (PMF.uniformOfFintype (KH n)) (h n) (ε n))
    (hε_neg : Negligible ε)
    (A : ∀ n, AIROMAdversary (CwmacDomain (Salt n) (K n) (Digest n)) (CwmacRange (KH n) (Tag n))
      (S n) (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ (M n × Tag n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedCwmacMacGame (h n) (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2))
  let p2 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2) * (n + 1) + (q n + 2) * T n)
  let p3 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (q n + 1))
  have hp1 : PolynomiallyBounded p1 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 2)))
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      ((((hq.add (.const 1)).mul (hT.add (.const 2))).mul
          (PolynomiallyBounded.id.add (.const 1))).add ((hq.add (.const 2)).mul hT))
  have hp3 : PolynomiallyBounded p3 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hq.add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedCwmacMacGame (h n) (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) * (Fintype.card (K n) : ℝ)⁻¹ +
          (p3 n : ℝ) * (ε n : ℝ) +
          2 * (Fintype.card (Tag n) : ℝ)⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hε_univ, hA] with n hεn hAn
    exact cwmac_mac_negl_step (h n) hεn (A n) hAn
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedCWMAC
