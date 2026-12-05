/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GGM.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of the GGM pseudorandom function

Quantitative finite-resource reductions for the GGM tree construction
(`CslibFrontier.Crypto.Computational.GGM.eval`), building directly on the hybrid sequence in
`CslibFrontier.Crypto.Computational.GGM.Hybrid` and
`CslibFrontier.Crypto.Computational.GGM.Reduction` together with
`CslibFrontier.Crypto.Game.Concrete`.

Both loss profiles are exposed:
* the uniform single-reduction bound `(dyadicSize n * dyadicSize q) * ε` via `GGM.reduction`
  (and `4 * n * q * ε` for positive widths and query budgets), plus explicit truncation overhead
  when `generator` stretches beyond `2 * n` bits;
* the sharp `n * q * ε` double-hybrid bound over individual `(depth, split)` coordinates via
  `GGM.spliceDistinguisher`, including exact zero advantage at `n = 0` or `q = 0`.

Asymptotic `PseudorandomGenerator.ggm` is recovered directly via
`Game.Indistinguishable.of_timeBounded_upTo` and the concrete single-reduction polynomial clock.

## Main definitions

* `Cslib.Crypto.GGM.truncateDistinguisher`: truncate a PRG challenge to `2 * n` bits.
* `Cslib.Crypto.GGM.spliceDistinguisher`: single-challenge `(depth, split)` hybrid distinguisher.

## Main results

* `Cslib.Crypto.GGM.isPPT_truncateDistinguisher`, `Cslib.Crypto.GGM.isPPT_spliceDistinguisher`:
  strict PPT certificates for the truncation adapter and fixed-coordinate hybrid distinguisher.
* `Cslib.Crypto.GGM.advantage_le_of_reduction`,
  `Cslib.Crypto.GGM.advantage_le_of_reduction_four_mul`: concrete single-reduction bounds from PRG
  advantage.
* `Cslib.Crypto.GGM.advantage_le_doubleHybrid`, `Cslib.Crypto.GGM.advantage_eq_zero_of_zero_width`,
  `Cslib.Crypto.GGM.advantage_eq_zero_of_zero_queries`: sharp `n * q` double-hybrid and zero
  boundary bounds.
* `Cslib.Crypto.GGM.exists_withinTimeUpTo_reduction`,
  `Cslib.Crypto.GGM.withinTimeUpTo_reduction_of_computesOracleInTime`: explicit polynomial-time
  `WithinTimeUpTo` schedules for `GGM.reduction`.
* `Cslib.Crypto.GGM.indistinguishableWithin_truncate_of_prgWithinTimeUpTo`,
  `Cslib.Crypto.GGM.indistinguishableWithin_of_prgWithinTimeUpTo`: concrete
  `Game.IndistinguishableWithin` bounds for truncation and GGM from concrete `WithinTimeUpTo` PRG
  security.
* `Cslib.Crypto.GGM.advantage_le_of_prgWithinTimeUpTo`,
  `Cslib.Crypto.GGM.advantage_le_doubleHybrid_of_prgWithinTimeUpTo`: concrete `(t, q, ε)` advantage
  bounds for any strict PPT adversary with explicit truncation overhead.
* `Cslib.Crypto.PseudorandomGenerator.ggm_of_concrete`: asymptotic recovery of
  `PseudorandomFunction (GGM.eval generator)` from concrete `WithinTimeUpTo` PRG security.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace GGM

/-! ### Truncation and fixed-coordinate distinguishers -/

/-- Adapt a `2 * n`-bit PRG distinguisher to longer generator outputs by taking the `2 * n`-bit
prefix of its challenge. -/
def truncateDistinguisher (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (word.take (2 * n))

/-- Truncating the challenge preserves strict PPT. -/
theorem isPPT_truncateDistinguisher {adversary : Distinguisher}
    (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (truncateDistinguisher adversary) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, p.2.take (2 * p.1)))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    fun_prop
  exact hadversary.on.preprocess hprep

/-- The fixed-`(depth, split)` hybrid distinguisher plugging one PRG challenge into the saved
list at level `depth` and coordinate `split`. -/
noncomputable def spliceDistinguisher (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (depth split count : ℕ) : Distinguisher :=
  fun m challenge =>
    spliceTest (BitString.sampleList (2 * m)) (generator <$> BitString.sampleList m)
      split (count - split - 1) (sampleGame generator adversary m depth) challenge

/-- Each fixed-coordinate splice distinguisher is strict PPT. -/
theorem isPPT_spliceDistinguisher {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (depth split count : ℕ) :
    IsPPT encBool (spliceDistinguisher generator adversary depth split count) := by
  have htest : IsPPTOn (encProd (encProd encUnary encBits) (encList encBits)) encBool
      (fun p => sampleGame generator adversary p.1.1 depth p.2) :=
    isPPTOn_sampleGame hgenerator (by polytime) (by polytime) (by polytime) hadversary
  have hrepl : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => BitString.sampleList (2 * p.1)) := by
    have hmul : ComputableInPolyTime (fun p : ℕ × List Bool => 2 * p.1)
        (encProd encUnary encBits) encUnary := by fun_prop
    exact hmul.sampleList
  have horig : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => generator <$> BitString.sampleList p.1) := by
    have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encProd encUnary encBits) encUnary := by fun_prop
    exact hfst.sampleList.map hgenerator
  exact isPPTOn_spliceTest hrepl horig (by fun_prop) (by fun_prop) htest (by polytime)

/-! ### Exact single-reduction and `n * q` double-hybrid bounds -/

/-- Exact concrete advantage bound for GGM via `GGM.reduction`. -/
theorem advantage_le_of_reduction (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (count : ℕ → ℕ) (n : ℕ)
    (hqueries : (adversary n []).IsQueryBounded (count n)) {ε : ℝ≥0}
    (hred : Game.advantage
      (ProbComp.eval ((generator <$> BitString.sampleList n) >>=
        reduction generator adversary count n))
      (ProbComp.eval (BitString.sampleList (2 * n) >>=
        reduction generator adversary count n)) ≤ ε) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) ≤
      (dyadicSize n * dyadicSize (count n) : ℝ≥0) * ε := by
  rw [reduction_advantage generator adversary count n hqueries]
  exact mul_le_mul_of_nonneg_left hred (by positivity)

private theorem dyadicSize_le_two_mul_of_pos {m : ℕ} (hm : 0 < m) :
    dyadicSize m ≤ 2 * m := by
  unfold dyadicSize
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm.ne')

/-- For positive security parameter and query count, the dyadic single-reduction loss is at most
`4 * n * q`. -/
theorem advantage_le_of_reduction_four_mul (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (count : ℕ → ℕ) (n : ℕ)
    (hn : 0 < n) (hq : 0 < count n)
    (hqueries : (adversary n []).IsQueryBounded (count n)) {ε : ℝ≥0}
    (hred : Game.advantage
      (ProbComp.eval ((generator <$> BitString.sampleList n) >>=
        reduction generator adversary count n))
      (ProbComp.eval (BitString.sampleList (2 * n) >>=
        reduction generator adversary count n)) ≤ ε) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) ≤
      (4 * n * count n : ℝ≥0) * ε := by
  refine (advantage_le_of_reduction generator adversary count n hqueries hred).trans ?_
  have hloss : dyadicSize n * dyadicSize (count n) ≤ 4 * n * count n := by
    calc dyadicSize n * dyadicSize (count n)
        ≤ (2 * n) * (2 * count n) :=
          Nat.mul_le_mul (dyadicSize_le_two_mul_of_pos hn) (dyadicSize_le_two_mul_of_pos hq)
      _ = 4 * n * count n := by ring
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hloss) (by positivity)

private theorem hybridGame_zero_prfReal (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (hybridGame generator adversary n 0) =
      ProbComp.eval (prfRealGame id (eval generator) adversary n) := by
  rw [hybridGame_zero]

private theorem hybridGame_self_prfIdeal (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (hybridGame generator adversary n n) =
      ProbComp.eval (prfIdealGame id id adversary n) := by
  rw [hybridGame_self generator adversary n]

private theorem advantage_hybrid_level_le (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth q : ℕ) (hdepth : depth < n)
    (hqueries : (adversary n []).IsQueryBounded q) :
    Game.advantage (ProbComp.eval (hybridGame generator adversary n depth))
      (ProbComp.eval (hybridGame generator adversary n (depth + 1))) ≤
      ∑ split ∈ Finset.range q, Game.advantage
        (ProbComp.eval (prgRealGame generator
          (spliceDistinguisher generator adversary depth split q) n))
        (ProbComp.eval (prgIdealGame (fun m => 2 * m)
          (spliceDistinguisher generator adversary depth split q) n)) := by
  let orig := generator <$> BitString.sampleList n
  let repl := BitString.sampleList (2 * n)
  let test := sampleGame generator adversary n depth
  rw [← expansionGame_generated generator adversary n depth hdepth,
    ← expansionGame_uniform generator adversary n depth hdepth,
    ← sampleGame_replicate generator orig adversary n depth q hqueries,
    ← sampleGame_replicate generator repl adversary n depth q hqueries]
  have hhyb := Game.advantage_hybrid_le_sum (fun i =>
    ProbComp.eval (sequenceHybrid repl orig q i >>= test)) q
  simp only [sequenceHybrid_zero, sequenceHybrid_self, ProbComp.eval_bind] at hhyb ⊢
  refine hhyb.trans (Finset.sum_le_sum fun split hmem => ?_)
  have hsplit : split < q := Finset.mem_range.mp hmem
  have h1 := eval_spliceTest_step_original repl orig q split hsplit test
  have h2 := eval_spliceTest_step_replacement repl orig q split test
  simp only [ProbComp.eval_bind] at h1 h2
  rw [← h1, ← h2]
  simp only [orig, repl, test, spliceDistinguisher, prgRealGame, prgIdealGame,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, le_rfl]

/-- **Sharp `n * q` double-hybrid bound:** summing over all `(depth, split) ∈ [0, n) × [0, q)`
gives a concrete `n * q` loss without dyadic padding factors. -/
theorem advantage_le_doubleHybrid (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hqueries : (adversary n []).IsQueryBounded q) {ε : ℝ≥0}
    (hsplice : ∀ depth < n, ∀ split < q,
      Game.advantage
        (ProbComp.eval (prgRealGame generator
          (spliceDistinguisher generator adversary depth split q) n))
        (ProbComp.eval (prgIdealGame (fun m => 2 * m)
          (spliceDistinguisher generator adversary depth split q) n)) ≤ ε) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) ≤ (n * q : ℝ≥0) * ε := by
  rw [← hybridGame_zero_prfReal generator adversary n,
    ← hybridGame_self_prfIdeal generator adversary n]
  have houter := Game.advantage_hybrid_le_sum
    (fun depth => ProbComp.eval (hybridGame generator adversary n depth)) n
  refine houter.trans ?_
  calc ∑ depth ∈ Finset.range n,
        Game.advantage (ProbComp.eval (hybridGame generator adversary n depth))
          (ProbComp.eval (hybridGame generator adversary n (depth + 1)))
      ≤ ∑ depth ∈ Finset.range n, ∑ split ∈ Finset.range q, ε :=
        Finset.sum_le_sum fun depth hdepth =>
          (advantage_hybrid_level_le generator adversary n depth q
            (Finset.mem_range.mp hdepth) hqueries).trans
            (Finset.sum_le_sum fun split hsplit =>
              hsplice depth (Finset.mem_range.mp hdepth) split (Finset.mem_range.mp hsplit))
    _ = (n * q : ℝ≥0) * ε := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- At security parameter zero, the GGM real and ideal games are identical. -/
theorem advantage_eq_zero_of_zero_width (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary 0))
      (ProbComp.eval (prfIdealGame id id adversary 0)) = 0 := by
  rw [← hybridGame_zero_prfReal generator adversary 0,
    ← hybridGame_self_prfIdeal generator adversary 0, Game.advantage_self]

/-- A zero-query adversary has zero distinguishing advantage against the GGM PRF. -/
theorem advantage_eq_zero_of_zero_queries (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hqueries : (adversary n []).IsQueryBounded 0) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) = 0 := by
  apply le_antisymm _ bot_le
  have h := advantage_le_doubleHybrid generator adversary n 0 hqueries (ε := 0) (fun _ _ _ hq => by
    simp at hq)
  simpa using h

/-! ### Explicit-time reductions and truncation overhead -/

/-- Monotone polynomial step schedule for `GGM.reduction`, yielding a `WithinTimeUpTo` witness. -/
theorem exists_withinTimeUpTo_reduction {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ComputesInTime encBool T_red (reduction generator adversary count) ∧
      ∀ n, Game.WithinTimeUpTo encBool (fun m => 2 * m) n (T_red n (2 * n))
        (reduction generator adversary count) := by
  obtain ⟨T, hTpb, hT⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp (isPPT_reduction hgenerator hadversary hcount)
  obtain ⟨c, d, hle⟩ := hTpb.exists_le
  have hcomp : ComputesInTime encBool (fun n m => c * (n + m + 1) ^ d)
      (reduction generator adversary count) :=
    hT.mono fun n m => hle (n, m)
  refine ⟨fun n m => c * (n + m + 1) ^ d,
    PolyBounded.of_forall_le c d (fun _ => le_rfl), hcomp, fun n => ?_⟩
  refine ⟨fun n' m' => c * (n' + m' + 1) ^ d, ?_, hcomp⟩
  intro m hm
  dsimp only at hm
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- Extract `exists_withinTimeUpTo_reduction` directly from an explicit `ComputesOracleInTime`
schedule that is polynomially bounded. -/
theorem withinTimeUpTo_reduction_of_computesOracleInTime {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {adversary : OracleDistinguisher} {T : ℕ → ℕ → ℕ}
    (hTpb : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T))
    (hT : ComputesOracleInTime encBool T adversary)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ComputesInTime encBool T_red (reduction generator adversary count) ∧
      ∀ n, Game.WithinTimeUpTo encBool (fun m => 2 * m) n (T_red n (2 * n))
        (reduction generator adversary count) :=
  exists_withinTimeUpTo_reduction hgenerator (hT.isOraclePPT hTpb) hcount

/-- Transfer concrete `WithinTimeUpTo` PRG security for `generator` (at length `length n ≥ 2 * n`)
to the truncated `2 * n`-bit generator `(generator seed).take (2 * seed.length)` with explicit
machine-independent deterministic truncation overhead. -/
theorem indistinguishableWithin_truncate_of_prgWithinTimeUpTo
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hdouble : ∀ n, 2 * n ≤ length n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame length a n))
      (Game.WithinTimeUpTo encBool length) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun a n => ProbComp.eval
        (prgRealGame (fun s => (generator s).take (2 * s.length)) a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun m => 2 * m) a n))
      (Game.WithinTimeUpTo encBool (fun m => 2 * m))
      (fun n t => ε n (t + c * (n + length n + 1) ^ d)) := by
  have hprepPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, p.2.take (2 * p.1)))
      (encProd encUnary encBits) (encProd encUnary encBits) := by fun_prop
  obtain ⟨tf, sf, htfPb, _, k, State, hfin, tm, htm⟩ := hprepPoly.exists_bounds
  obtain ⟨c0, d0, hle⟩ := polynomiallyBounded_iff_le.mp htfPb
  let c := 2 * c0 * 2 ^ d0 + 4
  refine ⟨c, d0, fun n t adversary hadv => ?_⟩
  obtain ⟨T, hTle, hT⟩ := hadv
  have hcomp : ComputesInTime encBool
      (fun n' m' => 2 * tf (encProd encUnary encBits (n', List.replicate m' false)).length +
        T n' (min m' (2 * n')) + 4) (truncateDistinguisher adversary) := by
    have hpre := hT.on.preprocess ⟨k, State, hfin, tm, fun p => htm p⟩
    refine hpre.mono fun p => ?_
    have htake : (p.2.take (2 * p.1)).length = min p.2.length (2 * p.1) := by
      simp [Nat.min_comm]
    have hlen : (encProd encUnary encBits p).length =
        (encProd encUnary encBits (p.1, List.replicate p.2.length false)).length := by
      simp only [length_encProd, encBits_apply, List.length_replicate]
    rw [htake, hlen]
  have hwithin : Game.WithinTimeUpTo encBool length n
      (t + c * (n + length n + 1) ^ d0) (truncateDistinguisher adversary) := by
    refine ⟨_, fun m hm => ?_, hcomp⟩
    have hinputLen :
        (encProd encUnary encBits (n, List.replicate m false)).length + 1 ≤
          2 * (n + length n + 1) := by
      simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
      omega
    have htfBound :
        2 * tf (encProd encUnary encBits (n, List.replicate m false)).length + 4 ≤
          c * (n + length n + 1) ^ d0 := by
      have h1 := hle (encProd encUnary encBits (n, List.replicate m false)).length
      have h2 := Nat.pow_le_pow_left hinputLen d0
      rw [Nat.mul_pow] at h2
      have h3 : 1 ≤ (n + length n + 1) ^ d0 := Nat.one_le_pow _ _ (by omega)
      dsimp only [c]
      nlinarith
    have hTbound := hTle (min m (2 * n)) (Nat.min_le_right m (2 * n))
    omega
  have hadvBound := hPRG n (t + c * (n + length n + 1) ^ d0)
    (truncateDistinguisher adversary) hwithin
  have hreal : ProbComp.eval (prgRealGame generator (truncateDistinguisher adversary) n) =
      ProbComp.eval (prgRealGame (fun s => (generator s).take (2 * s.length)) adversary n) := by
    simp only [prgRealGame, truncateDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    rw [BitString.length_of_mem_support_uniformList hs]
  have hideal : ProbComp.eval (prgIdealGame length (truncateDistinguisher adversary) n) =
      ProbComp.eval (prgIdealGame (fun m => 2 * m) adversary n) := by
    simp only [prgIdealGame, truncateDistinguisher, ProbComp.eval_bind,
      BitString.eval_sampleList]
    rw [← BitString.uniformList_take (hdouble n), PMF.bind_map]
    rfl
  dsimp only
  rwa [← hreal, ← hideal]

/-! ### Concrete `(t, q, ε)` GGM security and `Game.IndistinguishableWithin` bridges -/

/-- **Concrete `Game.IndistinguishableWithin` GGM bound** parameterized by the reduction's
`WithinTimeUpTo` schedule `redTime`. -/
theorem indistinguishableWithin_of_prgWithinTimeUpTo
    (generator : List Bool → List Bool) {length : ℕ → ℕ}
    (hdouble : ∀ n, 2 * n ≤ length n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame length a n))
      (Game.WithinTimeUpTo encBool length) ε)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id (eval generator) a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (fun n r a => Game.WithinTimeAndQueries encBool n r a ∧
        Game.WithinTimeUpTo encBool (fun m => 2 * m) n (redTime n r)
          (reduction (fun s => (generator s).take (2 * s.length)) a (fun _ => r.2)))
      (fun n r => (dyadicSize n * dyadicSize r.2 : ℝ≥0) *
        ε n (redTime n r + c * (n + length n + 1) ^ d)) := by
  obtain ⟨c, d, htrunc⟩ := indistinguishableWithin_truncate_of_prgWithinTimeUpTo hdouble hPRG
  refine ⟨c, d, fun n r adversary ⟨⟨_, hq⟩, hred⟩ => ?_⟩
  let genTrunc := fun s => (generator s).take (2 * s.length)
  have heval : eval genTrunc = eval generator := eval_truncate generator
  have hredAdv := htrunc n (redTime n r) (reduction genTrunc adversary (fun _ => r.2)) hred
  simp only [prgRealGame, prgIdealGame, ProbComp.eval_bind, BitString.eval_sampleList] at hredAdv
  have hadv := advantage_le_of_reduction genTrunc adversary (fun _ => r.2) n hq
    (by simpa [ProbComp.eval_bind, ProbComp.eval_map, BitString.eval_sampleList] using hredAdv)
  simpa only [heval] using hadv

/-- **Concrete `(t, q, ε)` GGM security** for any strict PPT adversary from `WithinTimeUpTo` PRG
security on a generator stretching to `length n ≥ 2 * n`, with an explicit polynomial reduction
schedule `T_red` including truncation overhead. -/
theorem advantage_le_of_prgWithinTimeUpTo
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hdouble : ∀ n, 2 * n ≤ length n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame length a n))
      (Game.WithinTimeUpTo encBool length) ε)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ∀ n, (adversary n []).IsQueryBounded (count n) →
        Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
          (ProbComp.eval (prfIdealGame id id adversary n)) ≤
          (dyadicSize n * dyadicSize (count n) : ℝ≥0) * ε n (T_red n (length n)) := by
  let genTrunc := fun s => (generator s).take (2 * s.length)
  have hgenTruncPoly : ComputableInPolyTime genTrunc encBits encBits := by fun_prop
  obtain ⟨c, d, htrunc⟩ := indistinguishableWithin_truncate_of_prgWithinTimeUpTo hdouble hPRG
  obtain ⟨T_base, hTbasePb, _, hTbase⟩ :=
    exists_withinTimeUpTo_reduction hgenTruncPoly hadversary hcount
  obtain ⟨cb, db, hle⟩ := hTbasePb.exists_le
  let T_red : ℕ → ℕ → ℕ := fun n m =>
    cb * (n + 2 * n + 1) ^ db + c * (n + m + 1) ^ d
  refine ⟨T_red, PolyBounded.of_forall_le (cb * 3 ^ db + c) (max db d) (fun p => ?_), ?_⟩
  · have h1 : cb * (p.1 + 2 * p.1 + 1) ^ db ≤ cb * (3 * (p.1 + p.2 + 1)) ^ db :=
      Nat.mul_le_mul_left cb (Nat.pow_le_pow_left (by omega) db)
    have h2 : (p.1 + p.2 + 1) ^ db ≤ (p.1 + p.2 + 1) ^ max db d :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h3 : (p.1 + p.2 + 1) ^ d ≤ (p.1 + p.2 + 1) ^ max db d :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h4 : (3 * (p.1 + p.2 + 1)) ^ db ≤ 3 ^ db * (p.1 + p.2 + 1) ^ max db d := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ h2
    dsimp only [T_red, Function.uncurry]
    calc cb * (p.1 + 2 * p.1 + 1) ^ db + c * (p.1 + p.2 + 1) ^ d
        ≤ cb * (3 ^ db * (p.1 + p.2 + 1) ^ max db d) + c * (p.1 + p.2 + 1) ^ max db d :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul_left cb h4)) (Nat.mul_le_mul_left c h3)
      _ = (cb * 3 ^ db + c) * (p.1 + p.2 + 1) ^ max db d := by ring
  · intro n hqueries
    have hstep : T_base n (2 * n) ≤ cb * (n + 2 * n + 1) ^ db := hle (n, 2 * n)
    obtain ⟨T₀, hT₀m, hT₀c⟩ := hTbase n
    have hredAdv := htrunc n (cb * (n + 2 * n + 1) ^ db)
      (reduction genTrunc adversary count)
      ⟨T₀, fun m hm => (hT₀m m hm).trans hstep, hT₀c⟩
    have hadv := advantage_le_of_reduction genTrunc adversary count n hqueries
      (by simpa [prgRealGame, prgIdealGame, ProbComp.eval_bind, ProbComp.eval_map,
        BitString.eval_sampleList] using hredAdv)
    have heval : eval genTrunc = eval generator := eval_truncate generator
    rwa [heval] at hadv

/-- **Sharp `n * q` concrete GGM bound** for any fixed `n, q` and strict PPT adversary under
`WithinTimeUpTo` PRG security. -/
theorem advantage_le_doubleHybrid_of_prgWithinTimeUpTo
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hdouble : ∀ n, 2 * n ≤ length n) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame length a n))
      (Game.WithinTimeUpTo encBool length) ε)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (n q : ℕ) (hqueries : (adversary n []).IsQueryBounded q) :
    ∃ t_red : ℕ,
      Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
        (ProbComp.eval (prfIdealGame id id adversary n)) ≤ (n * q : ℝ≥0) * ε n t_red := by
  let genTrunc := fun s => (generator s).take (2 * s.length)
  have hgenTruncPoly : ComputableInPolyTime genTrunc encBits encBits := by fun_prop
  obtain ⟨c, d, htrunc⟩ := indistinguishableWithin_truncate_of_prgWithinTimeUpTo hdouble hPRG
  have hex : ∀ depth < n, ∀ split < q, ∃ T : ℕ → ℕ → ℕ,
      ComputesInTime encBool T (spliceDistinguisher genTrunc adversary depth split q) ∧
      ∀ m ≤ 2 * n, T n m ≤ T n (2 * n) := by
    intro depth _ split _
    obtain ⟨T₀, hT₀pb, hT₀⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp
      (isPPT_spliceDistinguisher hgenTruncPoly hadversary depth split q)
    obtain ⟨c₀, d₀, hle₀⟩ := hT₀pb.exists_le
    refine ⟨fun n' m' => c₀ * (n' + m' + 1) ^ d₀, hT₀.mono fun n' m' => hle₀ (n', m'),
      fun m hm => Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (by omega) d₀)⟩
  choose T_ds hT_ds hT_mono using hex
  let supTime : ℕ := (Finset.range n).sup fun depth =>
    (Finset.range q).sup fun split =>
      if h : depth < n ∧ split < q then T_ds depth h.1 split h.2 n (2 * n) else 0
  refine ⟨supTime + c * (n + length n + 1) ^ d, ?_⟩
  have hadv := advantage_le_doubleHybrid genTrunc adversary n q hqueries
    (ε := ε n (supTime + c * (n + length n + 1) ^ d)) fun depth hd split hq => ?_
  · have heval : eval genTrunc = eval generator := eval_truncate generator
    rwa [heval] at hadv
  · have hbound : T_ds depth hd split hq n (2 * n) ≤ supTime := by
      have hinner : T_ds depth hd split hq n (2 * n) ≤
          (Finset.range q).sup fun s =>
            if h : depth < n ∧ s < q then T_ds depth h.1 s h.2 n (2 * n) else 0 := by
        simpa [hd, hq] using Finset.le_sup (f := fun s =>
          if h : depth < n ∧ s < q then T_ds depth h.1 s h.2 n (2 * n) else 0)
          (Finset.mem_range.mpr hq)
      exact hinner.trans (Finset.le_sup (f := fun depth' =>
        (Finset.range q).sup fun s =>
          if h : depth' < n ∧ s < q then T_ds depth' h.1 s h.2 n (2 * n) else 0)
        (Finset.mem_range.mpr hd))
    exact htrunc n supTime (spliceDistinguisher genTrunc adversary depth split q)
      ⟨T_ds depth hd split hq, fun m hm => (hT_mono depth hd split hq m hm).trans hbound,
        hT_ds depth hd split hq⟩

end GGM

/-! ### Asymptotic recovery of `PseudorandomGenerator.ggm` -/

/-- Recover asymptotic `PseudorandomFunction (GGM.eval generator)` directly from concrete
`WithinTimeUpTo` PRG security via the concrete single-reduction bound. -/
theorem PseudorandomGenerator.ggm_of_concrete
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hgenLen : ∀ seed, (generator seed).length = length seed.length)
    (hdouble : ∀ n, 2 * n ≤ length n)
    (hlengthPoly : PolynomiallyBounded length) {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame length a n))
      (Game.WithinTimeUpTo encBool length) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    PseudorandomFunction (GGM.eval generator) := by
  refine ⟨GGM.computableInPolyTime_eval hpoly, fun key query _ =>
    GGM.length_eval (fun seed => by rw [hgenLen]; exact hdouble seed.length) key query, ?_⟩
  intro adversary hadversary
  obtain ⟨count, hcountPoly, hqueries⟩ := IsOraclePPT.exists_computable_queryBound hadversary
  obtain ⟨T_red, hTredPb, hadv⟩ := GGM.advantage_le_of_prgWithinTimeUpTo
    hpoly hdouble hPRG hadversary hcountPoly
  have hTcomp : PolynomiallyBounded (fun n => T_red n (length n)) := by
    obtain ⟨c, d, hle⟩ := hTredPb.exists_le
    have hsum : PolynomiallyBounded (fun n => n + length n) := by fun_prop
    exact (PolynomiallyBounded.comp (polynomiallyBounded_iff_le.mpr
      ⟨c, d, fun _ => le_rfl⟩) hsum).mono (Filter.Eventually.of_forall fun n => hle (n, length n))
  have hloss : PolynomiallyBounded (fun n => dyadicSize n * dyadicSize (count n)) := by
    have := hcountPoly.polynomiallyBounded
    fun_prop
  have hnegl : Negligible (fun n =>
      (dyadicSize n * dyadicSize (count n) : ℝ≥0) * ε n (T_red n (length n))) := by
    simpa only [Nat.cast_mul] using (hneg _ hTcomp).polynomiallyBounded_mul hloss
  exact negligible_of_le hnegl fun n => hadv n (hqueries.2 n []).1

end Cslib.Crypto
