/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GGM.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete double-hybrid bounds and challenge truncation for the GGM PRF

Quantitative finite-resource bounds for the GGM tree construction
(`CslibFrontier.Crypto.Computational.GGM.eval`), building on
`CslibFrontier.Crypto.Computational.GGM.Hybrid`,
`CslibFrontier.Crypto.Computational.GGM.Reduction`, and
`CslibFrontier.Crypto.Game.Concrete`:

* **Unconditional `n * q` double-hybrid inequality** (`GGM.advantage_le_doubleHybrid`): for every
  `q`-query adversary, GGM PRF distinguishing advantage is bounded by the `(depth, split)` sum over
  `Finset.range n × Finset.range q` of single-challenge PRG advantages of
  `GGM.spliceDistinguisher` (no runtime or `#5285` description-size assumption; compare
  `GGM.reduction_advantage` for the uniform `(dyadicSize n * dyadicSize (count n))`-factor single
  reduction and `PseudorandomGenerator.ggm` for the uniform strict-PPT asymptotic theorem). Each
  `spliceDistinguisher generator adversary depth split count` truncates `count - split - 1` at
  `0` when `split ≥ count` and fixes `(depth, split, count)` in the machine without claiming a
  uniform `IsPPTOn` certificate across coordinates. Exact zero-advantage boundaries hold at
  `n = 0` (`GGM.advantage_eq_zero_of_zero_width`) and `q = 0`
  (`GGM.advantage_eq_zero_of_zero_queries`).
* **Prefix-truncation time transfer**
  (`GGM.indistinguishableWithin_truncate_of_prgWithinTimeUpTo`): transfers `Game.WithinTimeUpTo`
  PRG advantage at output length `length n ≥ 2 * n` to the truncated `2 * n`-bit prefix generator
  with explicit deterministic preprocessing step overhead. Warning (#5285): `Game.WithinTimeUpTo`
  bounds halting steps uniformly on short auxiliary inputs without bounding control-state count,
  work-tape count, or encoded description size, so hardwired per-`n` machines collapse non-trivial
  computational error bounds under `WithinTimeUpTo`; this lemma only transfers an already-assumed
  `WithinTimeUpTo` hypothesis rather than yielding an asymptotic adversary schedule.

## Main definitions

* `Cslib.Crypto.GGM.spliceDistinguisher`: fixed-`(depth, split, count)` hybrid distinguisher.

## Main results

* `Cslib.Crypto.GGM.isPPT_spliceDistinguisher`: strict PPT certificate for each fixed-coordinate
  hybrid distinguisher.
* `Cslib.Crypto.GGM.advantage_le_doubleHybrid`, `Cslib.Crypto.GGM.advantage_eq_zero_of_zero_width`,
  `Cslib.Crypto.GGM.advantage_eq_zero_of_zero_queries`: unconditional `n * q` double-hybrid and zero
  boundary bounds.
* `Cslib.Crypto.GGM.indistinguishableWithin_truncate_of_prgWithinTimeUpTo`: concrete
  `Game.WithinTimeUpTo` step-overhead transfer for truncating PRG outputs to `2 * n` bits
  (subject to the `#5285` description-size caveat above).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace GGM

/-! ### Challenge truncation and fixed-coordinate hybrid distinguishers -/

private def truncateDistinguisher (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (word.take (2 * n))

/-- The fixed-`(depth, split, count)` hybrid distinguisher plugging one PRG challenge into the
saved list at level `depth` and coordinate `split` (using `count - split - 1`, which truncates to
`0` for `split ≥ count`). -/
noncomputable def spliceDistinguisher (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (depth split count : ℕ) : Distinguisher :=
  fun m challenge =>
    spliceTest (BitString.sampleList (2 * m)) (generator <$> BitString.sampleList m)
      split (count - split - 1) (sampleGame generator adversary m depth) challenge

/-- Each fixed-coordinate splice distinguisher is strict PPT for fixed `(depth, split, count)`. -/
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

/-! ### Unconditional double-hybrid and zero-boundary bounds -/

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

/-- **Unconditional `n * q` double-hybrid inequality** for GGM: for every `q`-query adversary,
GGM PRF distinguishing advantage is at most the sum over `(depth, split) ∈ [0, n) × [0, q)` of the
single-challenge PRG advantages of `GGM.spliceDistinguisher` (no runtime or `#5285` description-size
assumption). -/
theorem advantage_le_doubleHybrid (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hqueries : (adversary n []).IsQueryBounded q) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) ≤
      ∑ depth ∈ Finset.range n, ∑ split ∈ Finset.range q,
        Game.advantage
          (ProbComp.eval (prgRealGame generator
            (spliceDistinguisher generator adversary depth split q) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (spliceDistinguisher generator adversary depth split q) n)) := by
  rw [← hybridGame_zero generator adversary n, ← hybridGame_self generator adversary n]
  refine (Game.advantage_hybrid_le_sum
    (fun depth => ProbComp.eval (hybridGame generator adversary n depth)) n).trans ?_
  exact Finset.sum_le_sum fun depth hdepth =>
    advantage_hybrid_level_le generator adversary n depth q (Finset.mem_range.mp hdepth) hqueries

/-- At security parameter zero, the GGM real and ideal games are identical. -/
theorem advantage_eq_zero_of_zero_width (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary 0))
      (ProbComp.eval (prfIdealGame id id adversary 0)) = 0 := by
  rw [← hybridGame_zero generator adversary 0, ← hybridGame_self generator adversary 0,
    Game.advantage_self]

/-- A zero-query adversary has zero distinguishing advantage against the GGM PRF. -/
theorem advantage_eq_zero_of_zero_queries (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ)
    (hqueries : (adversary n []).IsQueryBounded 0) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) = 0 := by
  apply le_antisymm _ bot_le
  simpa using advantage_le_doubleHybrid generator adversary n 0 hqueries

/-! ### Prefix truncation under `Game.WithinTimeUpTo` -/

/-- Transfer `Game.WithinTimeUpTo` PRG security for `generator` (at length `length n ≥ 2 * n`) to
the truncated `2 * n`-bit prefix generator `(generator seed).take (2 * seed.length)` with explicit
polynomial preprocessing step overhead.

Warning (#5285): `Game.WithinTimeUpTo` bounds halting steps without bounding control-state count,
work-tape count, or encoded description size, so hardwired per-`n` machines defeat non-trivial
computational bounds under `WithinTimeUpTo`; this theorem only transfers the assumed bound
`hPRG` rather than yielding an asymptotic adversary schedule. -/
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
  obtain ⟨tf, _, htfPb, _, k, State, hfin, tm, htm⟩ := hprepPoly.exists_bounds
  obtain ⟨c0, d0, hle⟩ := polynomiallyBounded_iff_le.mp htfPb
  let c := 2 * c0 * 2 ^ d0 + 4
  refine ⟨c, d0, ?_⟩
  refine (hPRG.of_reduction truncateDistinguisher
    (fun n t => t + c * (n + length n + 1) ^ d0)
    (fun _ _ => 1) (fun _ _ => 0)
    (fun n t adversary hadv => ?_)
    (fun n _ adversary _ => ?_)).mono fun _ _ => by simp
  · obtain ⟨T, hTle, hT⟩ := hadv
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
      have h2 : ((encProd encUnary encBits (n, List.replicate m false)).length + 1) ^ d0 ≤
          (2 * (n + length n + 1)) ^ d0 := Nat.pow_le_pow_left hinputLen d0
      rw [Nat.mul_pow] at h2
      have h3 : 1 ≤ (n + length n + 1) ^ d0 := Nat.one_le_pow _ _ (by omega)
      dsimp only [c]
      nlinarith
    have hTbound := hTle (min m (2 * n)) (Nat.min_le_right m (2 * n))
    omega
  · have hreal : ProbComp.eval (prgRealGame generator (truncateDistinguisher adversary) n) =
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
    simpa only [← hreal, ← hideal, one_mul, add_zero] using le_rfl

end GGM

end Cslib.Crypto
