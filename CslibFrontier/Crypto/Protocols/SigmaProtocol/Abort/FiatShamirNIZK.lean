/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Programmable-ROM Zero-Knowledge for Aborting Fiat–Shamir NIZK

Extends `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK` to aborting Sigma protocols
(`AbortSigmaProtocol X Y T C Z := SigmaProtocol X Y T C (Option Z)`), where the prover outputs
`none` on abort and erases its commitment from the published proof.

Unlike the non-aborting Fiat–Shamir NIZK theorem in `FiatShamirNIZK.lean`, a witness-free
simulator that sees only `none` on an aborted prove query cannot program the hidden aborted
commitment in the random-oracle cache. This module therefore provides:

1. Shared two-channel adaptive programmable-ROM and cache-erasure helpers
   (`prependEntriesHandler`, `closeTo_prependEntriesHandler`, `closeTo_twoChannel_rom`,
   `drop_avg_rom_erase`, `closeTo_erase_aborted_entries`) reused by both 1-round aborting Sigma
   protocols here and salted multi-round aborting Fiat–Shamir provers in
   `CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.MultiRoundNIZK`.
2. Non-abort completeness (`fiatShamirAbortNIZK_verify_of_prove`,
   `fiatShamirAbortNIZK_complete_prob_ge`) and adaptive multi-query programmable-ROM zero-knowledge
   for aborting 1-round Sigma protocols (`fiatShamirAbortNIZK_zk_bound`,
   `fiatShamirAbortNIZK_zk_bound_stat`, `fiatShamirAbortNIZK_zk_bound_comp`) with concrete bound
   `Qp * (Qp + Qro) * δ` (plus statistical `Qp * εHvzk` or computational `εHvzk` terms).

These concrete bounds fix a single protocol and make no simulator-efficiency claim.

## Main definitions

* `prependEntriesHandler`: generic two-channel ROM handler prepending sampled entries on `.inl`.
* `fiatShamirAbortNIZKProve`, `fiatShamirAbortNIZKVerify`, `fiatShamirAbortNIZKCompleteGame`.
* `fiatShamirAbortNIZKRealHandler`, `fiatShamirAbortNIZKProgramHandler`.
* `fiatShamirAbortNIZKRealGame`, `fiatShamirAbortNIZKEraseGame`, `fiatShamirAbortNIZKSimGame`.

## Main results

* `closeTo_twoChannel_rom`, `drop_avg_rom_erase`, `closeTo_erase_aborted_entries`,
  `closeTo_prependEntriesHandler`.
* `fiatShamirAbortNIZK_verify_of_prove`, `fiatShamirAbortNIZK_complete_prob_ge`.
* `fiatShamirAbortNIZK_zk_bound_stat`, `fiatShamirAbortNIZK_zk_bound`,
  `fiatShamirAbortNIZK_zk_bound_comp`.

## References

* [V. Lyubashevsky, *Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], ASIACRYPT 2009 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 20.3.3 (aborting extension; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.OracleComp
open scoped BigOperators ENNReal NNReal

/-! ## 1. Shared Two-Channel Programmable-ROM and Cache-Erasure Helpers -/

/-- Generic two-channel programmable-ROM handler: `.inl req` samples `(ans, entries)` from
`step req` and prepends `entries` to the cache; `.inr q` queries the lazy memoized oracle
`memoize dist q`. -/
@[expose] noncomputable def prependEntriesHandler {Req Q V Ans : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step : Req → PMF (Ans × List (Q × V))) :
    (q : Req ⊕ Q) → StateT (List (Q × V)) PMF (((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) q)
  | .inl req => fun cs => (step req).map fun (a, es) => (a, es ++ cs)
  | .inr q => memoize dist q

/-- Replacing the `.inl` sampling kernel of `prependEntriesHandler` by one within `ε` in `CloseTo`
shifts any `qp`-prove-query program's output distribution by at most `qp * ε`. -/
theorem closeTo_prependEntriesHandler {Req Q V Ans α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step₁ step₂ : Req → PMF (Ans × List (Q × V))) {ε : ℝ≥0∞}
    (hstep : ∀ req, CloseTo (step₁ req) (step₂ req) ε)
    {prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α} {qp : ℕ}
    (hqp : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog qp) (cs : List (Q × V)) :
    CloseTo
      (((interpret (prependEntriesHandler dist step₁) prog).run cs).map Prod.fst)
      (((interpret (prependEntriesHandler dist step₂) prog).run cs).map Prod.fst)
      ((qp : ℝ≥0∞) * ε) := by
  have h := closeTo_run_interpret_simulation (Sum.elim (fun _ => 1) (fun _ => 0))
    (prependEntriesHandler dist step₁) (prependEntriesHandler dist step₂) PMF.pure ε
    (fun q st => by
      simp only [PMF.pure_map, Prod.mk.eta, PMF.pure_bind, PMF.bind_pure]
      rcases q with req | xq
      · simpa only [prependEntriesHandler, Sum.elim_inl, Nat.cast_one, one_mul] using
          (hstep req).map (fun (a, es) => (a, es ++ st))
      · simp only [prependEntriesHandler, Sum.elim_inr, Nat.cast_zero, zero_mul]
        exact CloseTo.refl _)
    prog hqp cs
  simpa only [PMF.pure_map, Prod.mk.eta, PMF.pure_bind, PMF.bind_pure] using h.map Prod.fst

/-- Convert a `CloseTo` bound between two `Game`s into a real acceptance-probability difference. -/
theorem closeTo_game_abs_sub_le {g₁ g₂ : Game} {ε : ℝ≥0}
    (h : CloseTo g₁ g₂ (ε : ℝ≥0∞)) : |(g₁ true).toReal - (g₂ true).toReal| ≤ (ε : ℝ) := by
  rw [← ENNReal.ofReal_coe_nnreal] at h
  simpa only [PMF.toOuterMeasure_apply_singleton] using h.abs_toReal_sub_le ε.coe_nonneg {true}

/-- Two-channel hybrid accumulation for adaptive ROM games: if each `.inl` call grows the cache by
at most `μ` entries and differs from `hProg` by `(cs.length + qro) * δ` against any `qro`-hash-call
continuation, then `qp` prove calls and `qro` hash calls differ by at most
`qp * (cs.length + μ * qp + qro) * δ`. -/
theorem closeTo_twoChannel_rom {Req Q V Ans α : Type} [DecidableEq Q]
    (μ : ℕ) (δ : ℝ≥0∞) (dist : Q → PMF V)
    (hReal hProg : (q : Req ⊕ Q) → StateT (List (Q × V)) PMF
      (((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) q))
    (hInrR : ∀ q cs, hReal (.inr q) cs = memoize dist q cs)
    (hInrP : ∀ q cs, hProg (.inr q) cs = memoize dist q cs)
    (hLen : ∀ req cs r, r ∈ (hReal (.inl req) cs).support → r.2.length ≤ cs.length + μ)
    (hStep : ∀ req cs
      (cont : Ans → OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α) qro,
      (∀ a, IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) (cont a) qro) →
      CloseTo
        ((hReal (.inl req) cs).bind fun r => ((interpret hProg (cont r.1)).run r.2).map Prod.fst)
        ((hProg (.inl req) cs).bind fun r => ((interpret hProg (cont r.1)).run r.2).map Prod.fst)
        ((cs.length + qro : ℕ) * δ))
    (prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α) :
    ∀ {qp qro : ℕ} (_ : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog qp)
      (_ : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog qro) (cs : List (Q × V)),
      CloseTo (((interpret hReal prog).run cs).map Prod.fst)
        (((interpret hProg prog).run cs).map Prod.fst)
        ((qp * (cs.length + μ * qp + qro) : ℕ) * δ) := by
  induction prog with
  | pure _ =>
    intro _ _ _ _ _
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont ih =>
    intro qp qro hqp hqro cs
    obtain ⟨hple, hpcont⟩ := IsCostBounded.liftBind_iff.mp hqp
    obtain ⟨hhle, hhcont⟩ := IsCostBounded.liftBind_iff.mp hqro
    change CloseTo (((interpret hReal (OracleComp.query q >>= cont)).run cs).map Prod.fst)
      (((interpret hProg (OracleComp.query q >>= cont)).run cs).map Prod.fst) _
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind,
      PMF.map_bind]
    rcases q with req | xq
    · simp only [Sum.elim_inl, Nat.sub_zero] at hple hpcont hhcont
      have h1 : CloseTo
          ((hReal (.inl req) cs).bind fun r => ((interpret hReal (cont r.1)).run r.2).map Prod.fst)
          ((hReal (.inl req) cs).bind fun r => ((interpret hProg (cont r.1)).run r.2).map Prod.fst)
          (((qp - 1) * (cs.length + μ * qp + qro) : ℕ) * δ) :=
        CloseTo.bind_right _ fun r hr =>
          (ih r.1 (hpcont r.1) (hhcont r.1) r.2).mono (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by
              have := hLen req cs r hr
              cases qp with
              | zero => omega
              | succ k =>
                simp only [Nat.add_sub_cancel, Nat.mul_succ]
                omega))) zero_le)
      refine (h1.trans (hStep req cs cont qro hhcont)).mono ?_
      rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by
        cases qp with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.succ_mul]
          exact Nat.add_le_add_left (by omega) _)) zero_le
    · simp only [Sum.elim_inr, Nat.sub_zero] at hhle hpcont hhcont
      rw [hInrR, hInrP]
      exact CloseTo.bind_right _ fun r hr =>
        (ih r.1 (hpcont r.1) (hhcont r.1) r.2).mono (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by
            have := RandomOracle.length_le_of_mem_support_memoize dist xq cs hr
            omega))) zero_le)

private theorem avg_bind_tsub_le {α ι : Type*} (nu : PMF α) (d : PMF ι)
    (u v : ι → α → ℝ≥0∞) {B : ℝ≥0∞} (h : ∀ i, ∑' a, nu a * (u i a - v i a) ≤ B) :
    ∑' a, nu a * ((∑' i, d i * u i a) - (∑' i, d i * v i a)) ≤ B := by
  calc _ ≤ ∑' a, nu a * ∑' i, d i * (u i a - v i a) := tsum_le_tsum fun a =>
          mul_le_mul_of_nonneg_left (by
            rw [tsub_le_iff_left, ← tsum_add]
            exact tsum_le_tsum fun i => by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left le_add_tsub zero_le) zero_le
    _ = ∑' i, d i * ∑' a, nu a * (u i a - v i a) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          exact tsum_congr fun i => tsum_congr fun a => by ring
    _ ≤ ∑' i, d i * B := tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (h i) zero_le
    _ = B := by rw [ENNReal.tsum_mul_right, d.tsum_coe, one_mul]

private theorem lookup_append_mid_of_ne {K V : Type} [DecidableEq K]
    (pre mid suf : List (K × V)) {q : K} (h : ∀ e ∈ mid, q ≠ e.1) :
    (pre ++ (mid ++ suf)).lookup q = (pre ++ suf).lookup q := by
  induction pre with
  | nil =>
    induction mid with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k, v⟩
      simp only [List.nil_append, List.cons_append, List.lookup_cons,
        beq_eq_false_iff_ne.mpr (h (k, v) List.mem_cons_self)]
      exact ih fun e he => h e (List.mem_cons_of_mem _ he)
  | cons hd _ ih =>
    rcases hd with ⟨k, _⟩
    simp only [List.cons_append, List.lookup_cons]
    cases q == k <;> [exact ih; rfl]

private theorem drop_avg_rom_erase_inr {Q V Key α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (key : Q → Key)
    (nu : PMF (Key × List (Q × V))) {δ : ℝ≥0∞}
    (hnu : ∀ k : Key, (nu.map Prod.fst) k ≤ δ)
    (hTag : ∀ ke ∈ nu.support, ∀ e ∈ ke.2, key e.1 = ke.1)
    (q : Q) (pre cs : List (Q × V)) (runC : V → List (Q × V) → PMF α) (E : Set α)
    {qro : ℕ} (hle : 1 ≤ qro)
    (hih : ∀ (v : V) (p : List (Q × V)),
      ∑' ke, nu ke * ((runC v (p ++ (ke.2 ++ cs))).toOuterMeasure E -
        (runC v (p ++ cs)).toOuterMeasure E) ≤ ((qro - 1 : ℕ) : ℝ≥0∞) * δ) :
    ∑' ke, nu ke *
      (((memoize dist q (pre ++ (ke.2 ++ cs))).bind fun r => runC r.1 r.2).toOuterMeasure E -
       ((memoize dist q (pre ++ cs)).bind fun r => runC r.1 r.2).toOuterMeasure E) ≤
      (qro : ℝ≥0∞) * δ := by
  classical
  let tail (ke : Key × List (Q × V)) : ℝ≥0∞ := match (pre ++ cs).lookup q with
    | some v =>
      (runC v (pre ++ (ke.2 ++ cs))).toOuterMeasure E - (runC v (pre ++ cs)).toOuterMeasure E
    | none =>
      ((dist q).bind fun v => runC v ((q, v) :: pre ++ (ke.2 ++ cs))).toOuterMeasure E -
      ((dist q).bind fun v => runC v ((q, v) :: pre ++ cs)).toOuterMeasure E
  have htail : ∑' ke, nu ke * tail ke ≤ ((qro - 1 : ℕ) : ℝ≥0∞) * δ := by
    dsimp only [tail]
    cases (pre ++ cs).lookup q with
    | some v => exact hih v pre
    | none =>
      simp_rw [PMF.toOuterMeasure_bind_apply]
      exact avg_bind_tsub_le nu (dist q) _ _ fun v => hih v ((q, v) :: pre)
  have hhit : ∑' ke, nu ke * (if ke.1 = key q then (1 : ℝ≥0∞) else 0) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hnu (key q))
    rw [PMF.map_apply]
    exact tsum_congr fun ke => by
      by_cases h : ke.1 = key q
      · simp only [h, ↓reduceIte, mul_one]
      · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  calc _ ≤ ∑' ke, (nu ke * (if ke.1 = key q then 1 else 0) + nu ke * tail ke) :=
        tsum_le_tsum fun ke => by
          by_cases hmem : ke ∈ nu.support
          · rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            by_cases hke : ke.1 = key q
            · simp only [hke, ↓reduceIte]
              exact (tsub_le_self.trans (Probability.PMF.toOuterMeasure_le_one _ E)).trans
                le_self_add
            · simp only [hke, ↓reduceIte, zero_add, tail]
              have hlk := lookup_append_mid_of_ne pre ke.2 cs fun e he heq =>
                hke ((hTag ke hmem e he).symm.trans (congrArg key heq.symm))
              cases hl : (pre ++ cs).lookup q with
              | some v =>
                rw [memoize_of_some _ _ _ v (hlk.trans hl), memoize_of_some _ _ _ v hl]
                simp only [Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, le_refl]
              | none =>
                rw [memoize_of_none _ _ _ (hlk.trans hl), memoize_of_none _ _ _ hl]
                simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                  PMF.bind_bind, PMF.pure_bind, List.cons_append, le_refl]
          · rw [(nu.apply_eq_zero_iff ke).mpr hmem, zero_mul, zero_mul, zero_mul, add_zero]
    _ ≤ δ + ((qro - 1 : ℕ) : ℝ≥0∞) * δ := by
      rw [tsum_add]
      exact add_le_add hhit htail
    _ = (qro : ℝ≥0∞) * δ := by
      cases qro with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Average cache-erasure bound for `prependEntriesHandler`: dropping a hidden batch of entries
`ke.2` tagged by a `δ`-unpredictable key `ke.1` changes any `qro`-hash-query continuation's event
probability by at most `qro * δ` on average. -/
theorem drop_avg_rom_erase {Req Q V Ans Key α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step : Req → PMF (Ans × List (Q × V))) (key : Q → Key)
    (nu : PMF (Key × List (Q × V))) {δ : ℝ≥0∞}
    (hnu : ∀ k : Key, (nu.map Prod.fst) k ≤ δ)
    (hTag : ∀ ke ∈ nu.support, ∀ e ∈ ke.2, key e.1 = ke.1)
    (prog : OracleComp ((fun _ : Req => Ans) ⊕ₒ (fun _ : Q => V)) α) :
    ∀ {qro : ℕ} (_ : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog qro)
      (pre cs : List (Q × V)) (E : Set α),
      ∑' ke, nu ke *
        ((((interpret (prependEntriesHandler dist step) prog).run (pre ++ (ke.2 ++ cs))).map
            Prod.fst).toOuterMeasure E -
         (((interpret (prependEntriesHandler dist step) prog).run (pre ++ cs)).map
            Prod.fst).toOuterMeasure E) ≤ (qro : ℝ≥0∞) * δ := by
  induction prog with
  | pure a =>
    intro _ _ _ _ E
    simp only [show (PFunctor.FreeM.pure a : OracleComp _ α) = pure a from rfl, run_interpret_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_map, tsub_self, mul_zero, tsum_zero, zero_le]
  | liftBind q cont ih =>
    intro qro hq pre cs E
    obtain ⟨hle, hcont⟩ := IsCostBounded.liftBind_iff.mp hq
    have hstep (s : List (Q × V)) :
        ((interpret (prependEntriesHandler dist step)
            (PFunctor.FreeM.liftBind q cont)).run s).map Prod.fst =
          (prependEntriesHandler dist step q s).bind fun r =>
            ((interpret (prependEntriesHandler dist step) (cont r.1)).run r.2).map Prod.fst := by
      change ((interpret (prependEntriesHandler dist step)
        (OracleComp.query q >>= cont)).run s).map Prod.fst = _
      simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind,
        PMF.map_bind]
    simp_rw [hstep]
    rcases q with req | xq
    · simp only [Sum.elim_inl, Nat.sub_zero] at hcont
      simp only [prependEntriesHandler, PMF.bind_map, Function.comp_def,
        PMF.toOuterMeasure_bind_apply]
      exact avg_bind_tsub_le nu (step req) _ _ fun (a, es') => by
        simpa only [List.append_assoc] using ih a (hcont a) (es' ++ pre) cs E
    · simp only [Sum.elim_inr] at hle hcont
      dsimp only [prependEntriesHandler]
      exact drop_avg_rom_erase_inr dist key nu hnu hTag xq pre cs
        (fun v s => ((interpret (prependEntriesHandler dist step) (cont v)).run s).map Prod.fst)
        E hle fun v p => ih v (hcont v) p cs E

/-- Single-attempt abort-erasure step: when an interactive run returns `(key, entries, op)` with a
`δ`-unpredictable key tagging all `entries`, erasing `entries` from the cache whenever `op = none`
is within `qro * δ` in `CloseTo` against any `qro`-hash-query continuation. -/
theorem closeTo_erase_aborted_entries {Req Q V Key Prf α : Type} [DecidableEq Q]
    (dist : Q → PMF V) (step : Req → PMF (Option Prf × List (Q × V))) (key : Q → Key)
    (raw : PMF (Key × List (Q × V) × Option Prf)) {δ : ℝ≥0∞}
    (hU : ∀ k : Key, (raw.map Prod.fst) k ≤ δ)
    (hTag : ∀ k es op, (k, es, op) ∈ raw.support → ∀ e ∈ es, key e.1 = k)
    (cs : List (Q × V))
    (cont : Option Prf → OracleComp ((fun _ : Req => Option Prf) ⊕ₒ (fun _ : Q => V)) α)
    {qro : ℕ} (hqro : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) (cont none) qro) :
    let runE (a : Option Prf) (s : List (Q × V)) : PMF α :=
      ((interpret (prependEntriesHandler dist step) (cont a)).run s).map Prod.fst
    CloseTo
      (raw.bind fun (_, es, op) => runE op (es ++ cs))
      (raw.bind fun (_, es, op) => op.elim (runE none cs) fun p => runE (some p) (es ++ cs))
      ((qro : ℝ≥0∞) * δ) := by
  intro runE E
  let nu : PMF (Key × List (Q × V)) := raw.map fun (k, es, _) => (k, es)
  have hnu : ∀ k, (nu.map Prod.fst) k ≤ δ := by
    simpa only [nu, PMF.map_comp, Function.comp_def] using hU
  have hnuTag : ∀ ke ∈ nu.support, ∀ e ∈ ke.2, key e.1 = ke.1 := by
    rintro ke hke
    supp_cases hke [nu] with ⟨⟨k, es, op⟩, hr, rfl⟩
    exact hTag k es op hr
  let gap (es : List (Q × V)) : ℝ≥0∞ :=
    (runE none (es ++ cs)).toOuterMeasure E - (runE none cs).toOuterMeasure E
  have hsum : (∑' r, raw r * gap r.2.1) = ∑' ke, nu ke * gap ke.2 := by
    symm
    simp only [nu, PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun ⟨k, es, _⟩ => ?_
    rw [tsum_eq_single (k, es)]
    · simp only [↓reduceIte]
    · intro ke hne
      simp only [hne, ↓reduceIte, zero_mul]
  simp only [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' r, (raw r * (r.2.2.elim (runE none cs)
          fun p => runE (some p) (r.2.1 ++ cs)).toOuterMeasure E + raw r * gap r.2.1) :=
        tsum_le_tsum fun ⟨_, _, op⟩ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          cases op with
          | some _ => exact le_self_add
          | none => exact le_add_tsub
    _ ≤ _ := by
        rw [tsum_add, hsum]
        exact add_le_add le_rfl (drop_avg_rom_erase dist step key nu hnu hnuTag (cont none)
          hqro [] cs E)

private theorem closeTo_bind_memoize_overwrite {α Q V β : Type} [DecidableEq Q]
    (μ : PMF α) (pt : α → Q) (dist : Q → PMF V) (cont : α → V → List (Q × V) → PMF β)
    {δ : ℝ≥0∞} (hμ : ∀ q, (μ.map pt) q ≤ δ) (cache : List (Q × V)) :
    CloseTo (μ.bind fun a => (memoize dist (pt a) cache).bind fun r => cont a r.1 r.2)
      (μ.bind fun a => (dist (pt a)).bind fun v => cont a v ((pt a, v) :: cache))
      ((cache.length : ℝ≥0∞) * δ) := fun E => by
  let hit : Set α := {a | (cache.lookup (pt a)).isSome}
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, (μ a * ((dist (pt a)).bind fun v =>
          cont a v ((pt a, v) :: cache)).toOuterMeasure E + μ a * hit.indicator 1 a) :=
        tsum_le_tsum fun a => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          cases hl : cache.lookup (pt a) with
          | none =>
            rw [memoize_of_none _ _ _ hl]
            simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
              PMF.bind_bind, PMF.pure_bind]
            exact le_self_add
          | some _ =>
            have ha : a ∈ hit := by simp only [hit, Set.mem_ofPred_eq, hl, Option.isSome_some]
            rw [Set.indicator_of_mem ha, Pi.one_apply]
            exact (Probability.PMF.toOuterMeasure_le_one _ E).trans le_add_self
    _ = _ + μ.toOuterMeasure hit := by
        rw [tsum_add, ← Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    _ ≤ _ := add_le_add le_rfl ((μ.toOuterMeasure.mono fun a ha => by
        obtain ⟨e, he, hbeq⟩ := List.lookup_isSome_iff.mp ha
        exact ⟨e, he, (eq_of_beq hbeq).symm⟩).trans
        (RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hμ cache))

/-! ## 2. Aborting 1-Round Fiat–Shamir NIZK and Programmable-ROM ZK -/

section AbortingFS
variable {X Y T C Z : Type}

/-- Single-attempt Fiat–Shamir-with-aborts NIZK prover, erasing the commitment to `none` on
abort. -/
@[expose] def fiatShamirAbortNIZKProve (P : AbortSigmaProtocol X Y T C Z) (x : X) (y : Y)
    (coins : T × P.State) : OracleComp (NIZKHashSpec Y T C) (Option (T × Z)) :=
  (fun c => (P.respond x y coins.2 c).map fun z => (coins.1, z)) <$>
    OracleComp.query (spec := NIZKHashSpec Y T C) (y, coins.1)

/-- Fiat–Shamir-with-aborts NIZK verifier for a published non-aborted proof `(t, z)`. -/
@[expose] def fiatShamirAbortNIZKVerify (P : AbortSigmaProtocol X Y T C Z) (y : Y) (prf : T × Z) :
    OracleComp (NIZKHashSpec Y T C) Bool :=
  (fun c => P.verify y prf.1 c (some prf.2)) <$>
    OracleComp.query (spec := NIZKHashSpec Y T C) (y, prf.1)

variable [DecidableEq Y] [DecidableEq T] [Fintype C] [Nonempty C]

/-- Single-attempt honest prove-then-verify game from an empty lazy random-oracle cache. -/
@[expose] noncomputable def fiatShamirAbortNIZKCompleteGame (P : AbortSigmaProtocol X Y T C Z)
    (x : X) (y : Y) : Game :=
  (P.commit x y).bind fun coins =>
    ((interpret (oracle C) (fiatShamirAbortNIZKProve P x y coins)).run []).bind fun (prf?, cs) =>
      match prf? with
      | none => PMF.pure false
      | some prf =>
        ((interpret (oracle C) (fiatShamirAbortNIZKVerify P y prf)).run cs).map Prod.fst

/-- Support-level non-abort completeness of `fiatShamirAbortNIZKProve` from any initial RO cache. -/
theorem fiatShamirAbortNIZK_verify_of_prove {P : AbortSigmaProtocol X Y T C Z} {R : X → Y → Prop}
    (hC : P.NonAbortComplete R) {x : X} {y : Y} (hxy : R x y)
    {coins : T × P.State} (hcoins : coins ∈ (P.commit x y).support)
    (cache : List ((Y × T) × C)) {prf : T × Z} {cache' : List ((Y × T) × C)}
    (hp : (some prf, cache') ∈
      ((interpret (oracle C) (fiatShamirAbortNIZKProve P x y coins)).run cache).support)
    {acc : Bool} {cache'' : List ((Y × T) × C)}
    (hv : (acc, cache'') ∈
      ((interpret (oracle C) (fiatShamirAbortNIZKVerify P y prf)).run cache').support) :
    acc = true := by
  simp only [fiatShamirAbortNIZKProve, fiatShamirAbortNIZKVerify, interpret_map, interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hp hv
  obtain ⟨⟨c, c₁⟩, hc₁, heq⟩ := hp
  obtain ⟨hprf, rfl⟩ := Prod.mk.inj heq
  cases hresp : P.respond x y coins.2 c with
  | none => simp only [hresp, Option.map_none, reduceCtorEq] at hprf
  | some z =>
    simp only [hresp, Option.map_some, Option.some.injEq] at hprf
    subst hprf
    obtain ⟨⟨c', c₂⟩, hc₂, hveq⟩ := hv
    dsimp only [oracle, StateT.run] at hc₁ hc₂
    have hl := (RandomOracle.mem_support_memoize_lookup _ _ hc₁).1
    rw [memoize_of_some _ _ _ _ hl, Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hc₂
    obtain ⟨hce, _⟩ := Prod.mk.inj hc₂
    obtain ⟨rfl, _⟩ := Prod.mk.inj hveq
    rw [hce]
    refine hC x y hxy c coins.1 z ?_
    simp only [acceptedTranscript, SigmaProtocol.transcript, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨coins, hcoins, by simp only [Function.comp_apply, hresp, Option.map_some]⟩

/-- Single-attempt ROM completeness: `Pr[fiatShamirAbortNIZKCompleteGame = true] ≥ 1 - εAbort`. -/
theorem fiatShamirAbortNIZK_complete_prob_ge {P : AbortSigmaProtocol X Y T C Z} {R : X → Y → Prop}
    (hC : P.NonAbortComplete R) {x : X} {y : Y} (hxy : R x y) {εAbort : ℝ}
    (hAbort : ∀ c : C, (P.acceptedTranscript x y c none).toReal ≤ εAbort) :
    1 - εAbort ≤ ((fiatShamirAbortNIZKCompleteGame P x y) true).toReal := by
  have heq : fiatShamirAbortNIZKCompleteGame P x y =
      (PMF.uniformOfFintype C).bind fun c => (P.acceptedTranscript x y c).map Option.isSome := by
    have hs : fiatShamirAbortNIZKCompleteGame P x y = (P.commit x y).bind fun ts =>
        (PMF.uniformOfFintype C).bind fun c => PMF.pure (P.respond x y ts.2 c).isSome := by
      unfold fiatShamirAbortNIZKCompleteGame
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_
      simp only [fiatShamirAbortNIZKProve, interpret_map, interpret_query, StateT.run_map,
        PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, oracle]
      change (memoize (fun _ => PMF.uniformOfFintype C) (y, ts.1) []).bind _ = _
      rw [memoize_of_none _ _ _ rfl]
      simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun c => ?_)
      cases hr : P.respond x y ts.2 c with
      | none => simp only [Option.map_none, Option.isSome_none]
      | some z =>
        simp only [Option.map_some, Option.isSome_some, fiatShamirAbortNIZKVerify, interpret_map,
          interpret_query, StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp]
        change (memoize (fun _ => PMF.uniformOfFintype C) (y, ts.1) [((y, ts.1), c)]).map _ = _
        rw [memoize_of_some _ _ _ c (by simp only [List.lookup_cons, beq_self_eq_true]),
          Probability.PMF.monad_pure_eq_pure, PMF.pure_map]
        exact congrArg PMF.pure (hC x y hxy c ts.1 z (by
          simp only [acceptedTranscript, SigmaProtocol.transcript, PMF.map_comp,
            PMF.mem_support_map_iff]
          exact ⟨ts, hts, by simp only [Function.comp_apply, hr, Option.map_some]⟩))
    rw [hs]
    simp only [acceptedTranscript, SigmaProtocol.transcript]
    pmf_swap with c ts
    cases P.respond x y ts.2 c <;> rfl
  rw [heq, Probability.PMF.toReal_uniformOfFintype_bind_apply, Fintype.expect_eq_sum_div_card,
    le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc (1 - εAbort) * Fintype.card C = ∑ _c : C, (1 - εAbort) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ c : C, ((P.acceptedTranscript x y c).map Option.isSome true).toReal :=
        Finset.sum_le_sum fun c _ => by
          let g : Game := (P.acceptedTranscript x y c).map Option.isSome
          have hsum := congrArg (fun r : ℝ≥0 => (r : ℝ)) g.succProbability_add_failProbability
          simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
            Game.coe_failProbability] at hsum
          have hf : g false = P.acceptedTranscript x y c none := by
            simp only [g, PMF.map_apply]
            rw [tsum_eq_single none]
            · simp only [Option.isSome_none, ↓reduceIte]
            · rintro (_ | _) hne
              · exact (hne rfl).elim
              · simp only [Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
          rw [hf] at hsum
          linarith [hAbort c]

/-- Real adaptive multi-query oracle handler for aborting Fiat–Shamir NIZK. -/
@[expose] noncomputable def fiatShamirAbortNIZKRealHandler (P : AbortSigmaProtocol X Y T C Z)
    (valid : X → Y → Bool) : (q : (X × Y) ⊕ (Y × T)) →
      StateT (List ((Y × T) × C)) PMF (NIZKDistinguisherSpec X Y T C Z q)
  | .inl (x, y) => fun cs => if valid x y then (P.commit x y).bind fun ts =>
      (interpret (oracle C) (fiatShamirAbortNIZKProve P x y ts)).run cs else PMF.pure (none, cs)
  | .inr yt => oracle C yt

/-- Per-query sampling kernel for `fiatShamirAbortNIZKProgramHandler`: programs `((y, t), c)` on
`some (t, z)` and emits no cache entries on `none`. -/
@[expose] noncomputable def fiatShamirAbortNIZKProgramStep
    (sample : X → Y → C → PMF (Option (T × Z))) (valid : X → Y → Bool) :
    X × Y → PMF (Option (T × Z) × List ((Y × T) × C))
  | (x, y) =>
    if valid x y then
      (PMF.uniformOfFintype C).bind fun c =>
        (sample x y c).map fun
          | some (t, z) => (some (t, z), [((y, t), c)])
          | none => (none, [])
    else PMF.pure (none, [])

/-- Overwrite-on-non-abort handler: programs `(y, t) ↦ c` on `some`, keeps cache on `none`. -/
@[expose] noncomputable def fiatShamirAbortNIZKProgramHandler
    (sample : X → Y → C → PMF (Option (T × Z))) (valid : X → Y → Bool) :
    (q : (X × Y) ⊕ (Y × T)) →
      StateT (List ((Y × T) × C)) PMF (NIZKDistinguisherSpec X Y T C Z q) :=
  prependEntriesHandler (fun _ => PMF.uniformOfFintype C)
    (fiatShamirAbortNIZKProgramStep sample valid)

/-- Real adaptive multi-query aborting Fiat–Shamir NIZK game. -/
@[expose] noncomputable def fiatShamirAbortNIZKRealGame (P : AbortSigmaProtocol X Y T C Z)
    (valid : X → Y → Bool) (D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool) : Game :=
  ((interpret (fiatShamirAbortNIZKRealHandler P valid) D).run []).map Prod.fst

/-- Hybrid aborting FS game programming only non-aborted honest `acceptedTranscript` samples. -/
@[expose] noncomputable def fiatShamirAbortNIZKEraseGame (P : AbortSigmaProtocol X Y T C Z)
    (valid : X → Y → Bool) (D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool) : Game :=
  ((interpret (fiatShamirAbortNIZKProgramHandler P.acceptedTranscript valid) D).run []).map Prod.fst

/-- Witness-free programmable-ROM simulated game for aborting Fiat–Shamir NIZK. -/
@[expose] noncomputable def fiatShamirAbortNIZKSimGame
    (simulate : Y → C → PMF (Option (T × Z))) (valid : X → Y → Bool)
    (D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool) : Game :=
  ((interpret (fiatShamirAbortNIZKProgramHandler (fun _ => simulate) valid) D).run []).map Prod.fst

private theorem fiatShamirAbortNIZK_real_closeTo_erase {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {valid : X → Y → Bool} {δ : ℝ≥0}
    (hvalid : ∀ x y, valid x y = true → R x y) (hUnpred : P.UnpredictableCommitments R δ)
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    CloseTo (fiatShamirAbortNIZKRealGame P valid D) (fiatShamirAbortNIZKEraseGame P valid D)
      ((Qp * (Qp + Qro) : ℕ) * (δ : ℝ≥0∞)) := by
  have h := closeTo_twoChannel_rom 1 (δ : ℝ≥0∞) (fun _ => PMF.uniformOfFintype C)
    (fiatShamirAbortNIZKRealHandler P valid)
    (fiatShamirAbortNIZKProgramHandler P.acceptedTranscript valid)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ⟨x, y⟩ cs r hr => by
      dsimp only [fiatShamirAbortNIZKRealHandler] at hr
      cases hv : valid x y <;> simp only [hv, Bool.false_eq_true, ↓reduceIte,
        fiatShamirAbortNIZKProve, interpret_map, interpret_query, StateT.run_map, oracle] at hr
      · supp_cases hr
        exact Nat.le_succ _
      · supp_cases hr with ⟨_, _, ⟨_, _⟩, hm, rfl⟩
        exact RandomOracle.length_le_of_mem_support_memoize _ _ cs hm)
    (fun ⟨x, y⟩ cs cont qro hhcont => by
      dsimp only [fiatShamirAbortNIZKRealHandler, fiatShamirAbortNIZKProgramHandler,
        prependEntriesHandler, fiatShamirAbortNIZKProgramStep]
      cases hv : valid x y
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map, List.nil_append]
        exact (CloseTo.refl _).mono zero_le
      · simp only [↓reduceIte]
        let hP := prependEntriesHandler (fun _ => PMF.uniformOfFintype C)
          (fiatShamirAbortNIZKProgramStep P.acceptedTranscript valid)
        let runE a s := ((interpret hP (cont a)).run s).map Prod.fst
        have hU : ∀ k : Y × T, ((P.commit x y).map fun ts => (y, ts.1)) k ≤ (δ : ℝ≥0∞) :=
          RandomOracle.map_comp_apply_le_of_injective (fun _ _ h => (Prod.mk.inj h).2)
            (hUnpred x y (hvalid x y hv))
        let raw := (P.commit x y).bind fun ts => (PMF.uniformOfFintype C).map fun c =>
          ((y, ts.1), [((y, ts.1), c)], (P.respond x y ts.2 c).map fun z => (ts.1, z))
        have hB : CloseTo (((P.commit x y).bind fun ts =>
            (interpret (oracle C) (fiatShamirAbortNIZKProve P x y ts)).run cs).bind
              fun r => runE r.1 r.2)
            (raw.bind fun (_, es, op) => runE op (es ++ cs)) ((cs.length : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
          simp only [fiatShamirAbortNIZKProve, interpret_map, interpret_query, StateT.run_map,
            oracle, raw, pmf_norm, List.singleton_append]
          exact closeTo_bind_memoize_overwrite (P.commit x y) (fun ts => (y, ts.1))
            (fun _ => PMF.uniformOfFintype C)
            (fun ts c s => runE ((P.respond x y ts.2 c).map fun z => (ts.1, z)) s) hU cs
        have hC := closeTo_erase_aborted_entries (fun _ => PMF.uniformOfFintype C)
          (fiatShamirAbortNIZKProgramStep P.acceptedTranscript valid) id raw
          (fun k => (show raw.map Prod.fst = (P.commit x y).map (fun ts : T × P.State => (y, ts.1))
            by simp only [raw, PMF.map, Function.comp_def, pmf_norm, PMF.bind_const]) ▸ hU k)
          (fun k es op hr e he => by
            supp_cases hr [raw]
            exact congrArg Prod.fst (List.mem_singleton.mp he))
          cs cont (hhcont none)
        have hRhs : ((((PMF.uniformOfFintype C).bind fun c => (P.acceptedTranscript x y c).map fun
              | some (t, z) => (some (t, z), [((y, t), c)]) | none => (none, [])).map
            fun r => (r.1, r.2 ++ cs)).bind fun r => runE r.1 r.2) =
            raw.bind fun (_, es, op) =>
              op.elim (runE none cs) fun p => runE (some p) (es ++ cs) := by
          simp only [raw, acceptedTranscript, SigmaProtocol.transcript]
          pmf_swap with ts c
          cases P.respond x y ts.2 c <;> rfl
        change CloseTo _ _ _
        rw [hRhs]
        refine (hB.trans hC).mono (le_of_eq ?_)
        rw [← add_mul, ← Nat.cast_add])
    D hD.1 hD.2 []
  simpa only [fiatShamirAbortNIZKRealGame, fiatShamirAbortNIZKEraseGame, one_mul, List.length_nil,
    zero_add] using h

/-- **Aborting FS programmable-ROM ZK (statistical `εHvzk` form)**: concrete single-protocol bound
`Qp * (Qp + Qro) * δ + Qp * εHvzk` (no simulator-efficiency claim). -/
theorem fiatShamirAbortNIZK_zk_bound_stat {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {simulate : Y → C → PMF (Option (T × Z))} {valid : X → Y → Bool}
    {δ εHvzk : ℝ≥0} (hvalid : ∀ x y, valid x y = true → R x y)
    (hUnpred : P.UnpredictableCommitments R δ)
    (hSim : ∀ x y, R x y → ∀ c,
      CloseTo (P.acceptedTranscript x y c) (simulate y c) (εHvzk : ℝ≥0∞))
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    |((fiatShamirAbortNIZKRealGame P valid D) true).toReal -
      ((fiatShamirAbortNIZKSimGame simulate valid D) true).toReal| ≤
      (Qp : ℝ) * ((Qp : ℝ) + Qro) * δ + (Qp : ℝ) * εHvzk := by
  have h2 : CloseTo (fiatShamirAbortNIZKEraseGame P valid D)
      (fiatShamirAbortNIZKSimGame simulate valid D) ((Qp : ℝ≥0∞) * (εHvzk : ℝ≥0∞)) :=
    closeTo_prependEntriesHandler (fun _ => PMF.uniformOfFintype C)
      (fiatShamirAbortNIZKProgramStep P.acceptedTranscript valid)
      (fiatShamirAbortNIZKProgramStep (fun _ => simulate) valid)
      (fun ⟨x, y⟩ => by
        dsimp only [fiatShamirAbortNIZKProgramStep]
        cases hv : valid x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (CloseTo.refl _).mono zero_le
        · simp only [↓reduceIte]
          exact CloseTo.bind_right _ fun c _ => (hSim x y (hvalid x y hv) c).map _)
      hD.1 []
  have h12 : CloseTo (fiatShamirAbortNIZKRealGame P valid D)
      (fiatShamirAbortNIZKSimGame simulate valid D)
      (((Qp * (Qp + Qro) : ℕ) * δ + (Qp : ℝ≥0) * εHvzk : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using
      (fiatShamirAbortNIZK_real_closeTo_erase hvalid hUnpred hD).trans h2
  have habs := closeTo_game_abs_sub_le h12
  push_cast at habs
  exact habs

/-- **Aborting FS programmable-ROM ZK (exact `NonAbortSpecialHVZK` form)**: concrete bound
`Qp * (Qp + Qro) * δ`. -/
theorem fiatShamirAbortNIZK_zk_bound {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {simulate : Y → C → PMF (Option (T × Z))} {valid : X → Y → Bool} {δ : ℝ≥0}
    (hvalid : ∀ x y, valid x y = true → R x y) (hHVZK : P.NonAbortSpecialHVZK R simulate)
    (hUnpred : P.UnpredictableCommitments R δ)
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro) :
    |((fiatShamirAbortNIZKRealGame P valid D) true).toReal -
      ((fiatShamirAbortNIZKSimGame simulate valid D) true).toReal| ≤
      (Qp : ℝ) * ((Qp : ℝ) + Qro) * δ := by
  have h := fiatShamirAbortNIZK_zk_bound_stat (simulate := simulate) (εHvzk := 0)
    hvalid hUnpred
    (fun x y hxy c => by rw [hHVZK.acceptedTranscript_eq x y hxy c]; exact CloseTo.refl _) hD
  simpa only [NNReal.coe_zero, mul_zero, add_zero] using h

/-- **Aborting FS programmable-ROM ZK (computational-HVZK hook)**: combines the
`Qp * (Qp + Qro) * δ` programming/erasure hop with any bound `εHvzk` between
`fiatShamirAbortNIZKEraseGame` and `fiatShamirAbortNIZKSimGame`. -/
theorem fiatShamirAbortNIZK_zk_bound_comp {P : AbortSigmaProtocol X Y T C Z}
    {R : X → Y → Prop} {simulate : Y → C → PMF (Option (T × Z))} {valid : X → Y → Bool}
    {δ : ℝ≥0} {εHvzk : ℝ} (hvalid : ∀ x y, valid x y = true → R x y)
    (hUnpred : P.UnpredictableCommitments R δ)
    {D : OracleComp (NIZKDistinguisherSpec X Y T C Z) Bool} {Qp Qro : ℕ}
    (hD : NIZKCallBounded D Qp Qro)
    (hComp : |((fiatShamirAbortNIZKEraseGame P valid D) true).toReal -
      ((fiatShamirAbortNIZKSimGame simulate valid D) true).toReal| ≤ εHvzk) :
    |((fiatShamirAbortNIZKRealGame P valid D) true).toReal -
      ((fiatShamirAbortNIZKSimGame simulate valid D) true).toReal| ≤
      (Qp : ℝ) * ((Qp : ℝ) + Qro) * δ + εHvzk := by
  have h1 : CloseTo (fiatShamirAbortNIZKRealGame P valid D)
      (fiatShamirAbortNIZKEraseGame P valid D)
      (((Qp * (Qp + Qro) : ℕ) * δ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
      fiatShamirAbortNIZK_real_closeTo_erase hvalid hUnpred hD
  have habs := closeTo_game_abs_sub_le h1
  push_cast at habs
  exact (abs_sub_le _ _ _).trans (add_le_add habs hComp)

end AbortingFS

/-! ## 3. Non-Vacuity Witness -/

/-- Non-vacuity witness for `fiatShamirAbortNIZK_complete_prob_ge` and
`fiatShamirAbortNIZK_zk_bound`: an aborting Sigma protocol with uniform `Bool × Fin 128`
commitments (`|T| = 256`) that aborts whenever `t.1 = false` achieves per-challenge abort rate
`1 / 2`, completeness `≥ 1 / 2`, and adaptive ZK advantage `≤ 2 / 256 < 1` for every
`(Qp = 1, Qro = 1)` distinguisher. -/
private example :
    let P : AbortSigmaProtocol Unit Unit (Bool × Fin 128) Bool (Bool × Fin 128) :=
      { State := Bool × Fin 128
        commit := fun _ _ => (PMF.uniformOfFintype (Bool × Fin 128)).map fun t => (t, t)
        respond := fun _ _ t _ => if t.1 then some t else none
        verify := fun _ t _ z? => z? == (if t.1 then some t else none) }
    let sim : Unit → Bool → PMF (Option ((Bool × Fin 128) × (Bool × Fin 128))) :=
      fun _ _ => (PMF.uniformOfFintype (Bool × Fin 128)).map fun t =>
        if t.1 then some (t, t) else none
    (1 : ℝ) / 2 ≤ ((fiatShamirAbortNIZKCompleteGame P () ()) true).toReal ∧
    ∀ (D : OracleComp (NIZKDistinguisherSpec Unit Unit (Bool × Fin 128) Bool
      (Bool × Fin 128)) Bool),
      NIZKCallBounded D 1 1 →
      |((fiatShamirAbortNIZKRealGame P (fun _ _ => true) D) true).toReal -
        ((fiatShamirAbortNIZKSimGame sim (fun _ _ => true) D) true).toReal| ≤ (2 : ℝ) / 256 := by
  intro P sim
  have hC : P.NonAbortComplete (fun _ _ => True) := fun _ _ _ _ t z hmem => by
    simp only [acceptedTranscript, SigmaProtocol.transcript, P, PMF.map_comp,
      PMF.mem_support_map_iff] at hmem
    obtain ⟨t', _, heq⟩ := hmem
    cases hb : t'.1 <;> simp only [Function.comp_apply, hb, ↓reduceIte, Bool.false_eq_true,
      Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [SigmaProtocol.Accepts, P, hb, ↓reduceIte, beq_self_eq_true]
  have hcomp : (1 : ℝ) / 2 ≤ ((fiatShamirAbortNIZKCompleteGame P () ()) true).toReal := by
    have h := fiatShamirAbortNIZK_complete_prob_ge (P := P) (R := fun _ _ => True)
      (x := ()) (y := ()) (εAbort := 1 / 2) hC trivial fun c => by
        have hnone : P.acceptedTranscript () () c none = (2 : ℝ≥0∞)⁻¹ := by
          simp only [acceptedTranscript, SigmaProtocol.transcript, P, PMF.map_comp, PMF.map_apply,
            Function.comp_def, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin]
          rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.map_none,
            reduceCtorEq, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
            mul_comm (128 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            mul_one]
        rw [hnone]
        norm_num
    linarith
  have hSimEq : ∀ c, sim () c = P.acceptedTranscript () () c := fun c => by
    simp only [acceptedTranscript, SigmaProtocol.transcript, P, sim, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (Bool × Fin 128))) (funext fun t => ?_)
    cases h : t.1 <;> simp only [Function.comp_apply, h, ↓reduceIte, Bool.false_eq_true,
      Option.map_some, Option.map_none]
  have hHVZK : P.NonAbortSpecialHVZK (fun _ _ => True) sim :=
    { accepts := fun _ c t z hmem => hC () () trivial c t z (hSimEq c ▸ hmem)
      acceptedTranscript_eq := fun _ _ _ c => hSimEq c }
  have hUnpred : P.UnpredictableCommitments (fun _ _ => True) (256 : ℝ≥0)⁻¹ := fun _ _ _ t => by
    simp only [P, PMF.map_comp, Function.comp_def]
    change (PMF.uniformOfFintype (Bool × Fin 128)).map id t ≤ _
    rw [PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, ENNReal.coe_inv (show (256 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    norm_num
  refine ⟨hcomp, fun D hD => ?_⟩
  have hb := fiatShamirAbortNIZK_zk_bound (valid := fun _ _ => true)
    (fun _ _ _ => trivial) hHVZK hUnpred hD
  refine hb.trans (le_of_eq ?_)
  norm_num

end Cslib.Crypto.Protocols.SigmaProtocol
