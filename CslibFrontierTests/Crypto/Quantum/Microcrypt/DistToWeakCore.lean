/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Test Suite for Probability-Level `DistOWPuzz ⇒ Weak OWPuzz` and Conditional Sampler Steps

Concrete zero-hypothesis non-vacuity witnesses, cross-module `@[expose]` transparency checks
(ordinary `import` only), non-uniform correlated 1-bit puzzle and weak-puzzle
instantiations, end-to-end `SamplingOWPuzzCore` chaining witnesses, and non-uniform
pairwise-hash approximate-counting conditional-sampler witnesses for
`CslibFrontier.Crypto.Quantum.Microcrypt.DistToWeakCore`:

1. Direct cross-module `@[expose]` unfolding (`rfl`, never via `@[simp]`) for 100% of public `def`s
   in `DistToWeakCore` (`distInverterTVError`, `puzzleCompletenessError`, `puzzleFailProb`,
   `prefixPuzzleEnsemble`, `HasNegligibleCompletenessError`, `IsWeakOWPuzzAgainst`,
   `clippedSurprisal`, `clippedCondEntropy`, `condProd`, `IsTypicalAnswer`, `prefixLinearHash`,
   `hashPuzzleSampler`, `hashPuzzleVer`, `hashWeakOWPuzz`, `hashPuzzleFailAt`, `exactMatchProb`,
   `fixedKInverter`, `exactMatchTrialPMF`, `exactMatchTranscriptPMF`, `estThreshold`, `estHashLen`,
   `uniformSelfEstInverter`, `hashWeakOWPuzzEnsemble`, `classicalSamplerDist`, `prefixBitFiber`,
   `KeyedClassicalSampler.toSamplingFamily`, `ClassicalSamplerEnsemble.toSamplingEnsemble`,
   `ratioToUnitInterval`, `approxCountCondBitSampler`, `approxCountPrefixInverter`).
2. Zero-hypothesis clipping, typicality, hash-puzzle, exact-match, KL-superadditivity, LHL, and
   fixed-`k` / uniform self-estimating reduction witnesses (`distInverterTVError_eq_sum_dist`,
   `clippedCondEntropy_le_conditionalEntropy`, `conditionalEntropy_sub_clippedCondEntropy_le`,
   `typical_mem_support_condProd`, `typical_condProd_bounds`, `typical_card_le`,
   `not_isTypicalAnswer_prob_le`, `hashWeakOWPuzz_completeness_le`,
   `puzzleFailProb_eq_avg_hashPuzzleFailAt`, `hashPuzzleFailAt_le_mul_puzzleFailProb`,
   `exactMatchProb_le_of_low_k`, `exactMatchProb_ge_of_high_k`, `kl_sum_marginals_le_kl_pi`,
   `hashReal_dist_hashUnif_le`, `distOWPuzz_to_weakOWPuzz_fixedK`,
   `distOWPuzz_to_weakOWPuzz_core`) on a concrete correlated non-uniform 1-bit puzzle
   (`Pr[a = p | p] = 3 / 4`, `Pr[a ≠ p | p] = 1 / 4`, strictly positive `m = 1, kMax = 7, γ = 1 / 4,
   Δ = 2, η = 1 / 4`).
3. Infinite-family asymptotic witnesses (`hashWeakOWPuzzEnsemble_negligible_completeness`,
   `weakOWPuzz_of_distOWPuzz`, `weakOWPuzz_of_hardZeroProbApprox`) chaining directly with
   `SamplingOWPuzzCore` on a concrete non-uniform XOR-masked biased sampling ensemble.
4. Concrete non-uniform classical finite-randomness sampler witnesses for the probability-level
   pairwise-hash approximate-counting conditional sampler (`pairwiseHash_approxCount_condBit_tv_le`,
   `pairwiseHash_approxCount_conditionalSampler`, `approxCountPrefixInverter_tv_le_inv_pow`).
-/

set_option autoImplicit false

public section

namespace Cslib.Crypto.Quantum.MicrocryptDistToWeakTest

open Finset Cslib Cslib.Probability Cslib.Crypto.Quantum.Microcrypt
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Cross-Module `@[expose]` Transparency Checks (100% of Public `def`s) -/

/-- Cross-module `@[expose]` transparency check (part 1: interfaces, clipping, typicality). -/
theorem test_distToWeakCore_transparency_part1
    {P Puzz Ans : Type*} [Fintype P] (S : PMF (P × Bool)) (A : P → PMF Bool)
    (O : OneWayPuzzle Puzz Ans) (B : Puzz → PMF Ans)
    (SE : SamplingEnsemble) (W : WeakOWPuzzEnsemble)
    (Bens : ∀ lam, W.Puzz lam → PMF (W.Ans lam))
    (m : ℕ) (γ Δ : ℝ) (p : P) (b : Bool) (ps : Fin m → P) (as : BitString m) :
    distInverterTVError S A = dist S ((S.map Prod.fst).bind fun q => (A q).map (q, ·)) ∧
      puzzleCompletenessError O = (O.samp.toOuterMeasure {pa | ¬ O.ver pa.1 pa.2}).toReal ∧
      puzzleFailProb O B =
        (((O.samp.map Prod.fst).bind fun z => (B z).map (z, ·)).toOuterMeasure
          {pa | ¬ O.ver pa.1 pa.2}).toReal ∧
      (prefixPuzzleEnsemble SE).samp =
        (fun lam => prefixPuzzleSampler (SE.family lam) (SE.outLen_pos lam)) ∧
      HasNegligibleCompletenessError W =
        (∀ c : ℕ, ∃ N : ℕ, ∀ lam, N ≤ lam →
          puzzleCompletenessError (W.puzzle lam) ≤ 1 / ((lam + 1 : ℝ) ^ c)) ∧
      IsWeakOWPuzzAgainst W Bens =
        (∃ d N : ℕ, ∀ lam, N ≤ lam →
          1 / ((lam + 1 : ℝ) ^ d) < puzzleFailProb (W.puzzle lam) (Bens lam)) ∧
      clippedSurprisal S γ p b = min (PMF.surprisal (PMF.conditionalSnd S p) b) (Real.logb 2 γ⁻¹) ∧
      clippedCondEntropy S γ = (∑ pa : P × Bool, (S pa).toReal * clippedSurprisal S γ pa.1 pa.2) ∧
      condProd S ps = (PMF.pi fun j : Fin m => PMF.conditionalSnd S (ps j)) ∧
      IsTypicalAnswer S m γ Δ ps as =
        ((∀ j : Fin m, γ ≤ (PMF.conditionalSnd S (ps j) (as j)).toReal) ∧
          |∑ j : Fin m, PMF.surprisal (PMF.conditionalSnd S (ps j)) (as j) -
            (m : ℝ) * PMF.conditionalEntropy S| ≤ Δ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-module `@[expose]` transparency check (part 2: hash puzzle and self-estimating
inverters). -/
theorem test_distToWeakCore_transparency_part2
    {P : Type*} [Fintype P] {m kMax t : ℕ} (hm : 0 < m)
    (S : PMF (P × Bool)) (γ Δ : ℝ) (k : Fin (kMax + 1))
    (rows : Fin kMax → BitString m) (a : BitString m)
    (q : HashPuzzle P m kMax) (B : HashPuzzle P m kMax → PMF (BitString m))
    (pStar : P) (tr : Fin (kMax + 1) → Fin t → BitString m × BitString m) (bOff : ℕ)
    (E : OneBitPuzzleEnsemble) (d : ℕ) :
    prefixLinearHash k rows a =
        BitString.LinearHash.hash (rows ∘ Fin.castLE (Nat.lt_succ_iff.mp k.isLt)) a ∧
      hashPuzzleSampler S m kMax =
        ((PMF.pi fun _ : Fin m => S).bind fun ω =>
          (PMF.uniformOfFintype (Fin (kMax + 1))).bind fun k' =>
            (PMF.uniformOfFintype (Fin kMax → BitString m)).map fun rows' =>
              (⟨fun j => (ω j).1, k', rows', prefixLinearHash k' rows' (fun j => (ω j).2)⟩,
                fun j => (ω j).2)) ∧
      hashPuzzleVer S m kMax γ Δ q a =
        (prefixLinearHash q.hashLen q.rows a = q.digest ∧ IsTypicalAnswer S m γ Δ q.puzzles a) ∧
      (hashWeakOWPuzz S m kMax γ Δ).samp = hashPuzzleSampler S m kMax ∧
      hashPuzzleFailAt S m kMax γ Δ B k =
        (((PMF.pi fun _ : Fin m => S).bind fun ω =>
            (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows' =>
              let q' : HashPuzzle P m kMax :=
                ⟨fun j => (ω j).1, k, rows', prefixLinearHash k rows' (fun j => (ω j).2)⟩
              (B q').map fun a' => (q', a')).toOuterMeasure
          {pa | ¬ hashPuzzleVer S m kMax γ Δ pa.1 pa.2}).toReal ∧
      exactMatchProb S m kMax B k =
        (((PMF.pi fun _ : Fin m => S).bind fun ω =>
            (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows' =>
              (B ⟨fun j => (ω j).1, k, rows', prefixLinearHash k rows' (fun j => (ω j).2)⟩).map
                fun a' => (fun j => (ω j).2, a')).toOuterMeasure
          {pa | pa.1 = pa.2}).toReal ∧
      fixedKInverter hm S k B pStar =
        (haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
         (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
           (PMF.pi (Function.update (fun _ : Fin m => S.map Prod.fst) jStar
             (PMF.pure pStar))).bind fun ps =>
               (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows' =>
                 (PMF.uniformOfFintype (BitString k.val)).bind fun z =>
                   (B ⟨ps, k, rows', z⟩).map fun a' => a' jStar) ∧
      exactMatchTrialPMF S m kMax B k =
        ((PMF.pi fun _ : Fin m => S).bind fun ω =>
          (PMF.uniformOfFintype (Fin kMax → BitString m)).bind fun rows' =>
            (B ⟨fun j => (ω j).1, k, rows', prefixLinearHash k rows' (fun j => (ω j).2)⟩).map
              fun a' => (fun j => (ω j).2, a')) ∧
      exactMatchTranscriptPMF S m kMax t B =
        (PMF.pi fun k' : Fin (kMax + 1) => PMF.pi fun _ : Fin t =>
          exactMatchTrialPMF S m kMax B k') ∧
      estThreshold tr =
        (let St := Finset.univ.filter fun k' : Fin (kMax + 1) =>
          t ≤ 2 * #{r : Fin t | (tr k' r).1 = (tr k' r).2}
         if h : St.Nonempty then St.min' h else Fin.last kMax) ∧
      estHashLen bOff tr =
        ⟨(estThreshold tr).val - bOff,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (estThreshold tr).isLt⟩ ∧
      uniformSelfEstInverter hm S t bOff B pStar =
        ((exactMatchTranscriptPMF S m kMax t B).bind fun tr' =>
          fixedKInverter hm S (estHashLen bOff tr') B pStar) ∧
      (hashWeakOWPuzzEnsemble E d).Ans = (fun lam => BitString (64 * (lam + 1) ^ (4 * d + 6))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cross-module `@[expose]` transparency check (part 3: approximate-counting sampler). -/
theorem test_distToWeakCore_transparency_part3
    {Θ : Type*} {r n : ℕ} (f : (Fin r → ZMod 2) → BitString n)
    (i : Fin n) (pref : BitString i.val) (b : Bool)
    (C : KeyedClassicalSampler Θ r n) (CE : ClassicalSamplerEnsemble)
    (c0 c1 p t : ℕ) (q : KeyedPrefixPuzzle Θ n) :
    classicalSamplerDist f = (PMF.uniformOfFintype (Fin r → ZMod 2)).map f ∧
      prefixBitFiber f i pref b =
        (Finset.univ.filter fun u => bitPrefix i.isLt.le (f u) = pref ∧ f u i = b) ∧
      C.toSamplingFamily.sample = (fun θ => classicalSamplerDist (C.eval θ)) ∧
      CE.toSamplingEnsemble.family = (fun lam => (CE.family lam).toSamplingFamily) ∧
      (ratioToUnitInterval c0 c1).val =
        (if 0 < c0 + c1 then (c1 : ℝ) / ((c0 : ℝ) + (c1 : ℝ)) else 1 / 2) ∧
      approxCountCondBitSampler f i pref p t =
        (let Seed := ∀ j : Fin (7 * p * r + 1), Fin (2 * (6 * (7 * p * r + 1 + t))) →
          Matrix (Fin j) (Fin (7 * p) × Fin r) (ZMod 2) × (Fin j → ZMod 2)
         (PMF.uniformOfFintype Seed).bind fun ω0 =>
           (PMF.uniformOfFintype Seed).bind fun ω1 =>
             let e0 := ApproximateCounting.relativeHashEstimate
               (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0)
               (prefixBitFiber f i pref false) ω0
             let e1 := ApproximateCounting.relativeHashEstimate
               (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0)
               (prefixBitFiber f i pref true) ω1
             PMF.coin (ratioToUnitInterval e0 e1)) ∧
      approxCountPrefixInverter C p t q =
        approxCountCondBitSampler (C.eval q.key) q.idx q.pref p t := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  unfold ratioToUnitInterval; split_ifs <;> rfl

/-! ### 2. Concrete Correlated Non-Uniform 1-Bit Puzzle & Reduction Witnesses -/

/-- Correlated biased coin: matches `p` with probability `3 / 4` and flips `p` with probability
`1 / 4`. -/
private noncomputable def corrCoin34 (p : Bool) : PMF Bool :=
  PMF.coin ⟨if p then 3 / 4 else 1 / 4, by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩

/-- Non-uniform correlated 1-bit puzzle sampler `(p, a)` with `p ~ Uniform(Bool)` and
`a ~ corrCoin34 p`. -/
private noncomputable def biasedPuzzleS : PMF (Bool × Bool) :=
  (PMF.uniformOfFintype Bool).bind fun p => (corrCoin34 p).map (p, ·)

private theorem biasedPuzzleS_cond_apply_toReal (p b : Bool) :
    (PMF.conditionalSnd biasedPuzzleS p b).toReal = if b = p then 3 / 4 else 1 / 4 := by
  have hp : p ∈ (PMF.uniformOfFintype Bool).support := by
    simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.natCast_ne_top, not_false_eq_true]
  rw [biasedPuzzleS, PMF.conditionalSnd_bind_pair _ _ p hp, corrCoin34, PMF.coin_apply_toReal]
  cases p <;> cases b <;> norm_num

private theorem biasedPuzzleS_every_typical (ps : Fin 1 → Bool) (as : BitString 1) :
    IsTypicalAnswer biasedPuzzleS 1 (1 / 4) 2 ps as := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [biasedPuzzleS_cond_apply_toReal]; split_ifs <;> norm_num
  · have hH0 : 0 ≤ PMF.conditionalEntropy biasedPuzzleS := PMF.conditionalEntropy_nonneg _
    have hH1 : PMF.conditionalEntropy biasedPuzzleS ≤ 1 := by
      refine (PMF.conditionalEntropy_le_entropy_map_snd _).trans ?_
      simpa only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using
        PMF.entropy_le_log_card (biasedPuzzleS.map Prod.snd)
    have hsurp0 : 0 ≤ PMF.surprisal (PMF.conditionalSnd biasedPuzzleS (ps 0)) (as 0) :=
      PMF.surprisal_nonneg _ _
    have hsurp2 : PMF.surprisal (PMF.conditionalSnd biasedPuzzleS (ps 0)) (as 0) ≤ 2 := by
      refine PMF.surprisal_le_of_mass_ge _ _ ?_
      rw [biasedPuzzleS_cond_apply_toReal,
        show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
            Real.rpow_natCast]; norm_num]
      split_ifs <;> norm_num
    rw [Fin.sum_univ_one, Nat.cast_one, one_mul, abs_le]
    constructor <;> linarith

open Classical in
/-- Exact accepting breaker for `hashWeakOWPuzz`: given any satisfiable puzzle `q`, outputs a
valid preimage via `Classical.choose`, achieving exact `puzzleFailProb = 0` when every honest draw
is typical. -/
private noncomputable def exactHashBreaker {P : Type*} [Fintype P] (S : PMF (P × Bool))
    (m kMax : ℕ) (γ Δ : ℝ) (q : HashPuzzle P m kMax) : PMF (BitString m) :=
  if h : ∃ a', hashPuzzleVer S m kMax γ Δ q a' then PMF.pure h.choose else PMF.pure (fun _ => false)

private theorem exactHashBreaker_failProb_zero (kMax : ℕ) :
    puzzleFailProb (hashWeakOWPuzz biasedPuzzleS 1 kMax (1 / 4) 2)
      (exactHashBreaker biasedPuzzleS 1 kMax (1 / 4) 2) = 0 := by
  rw [puzzleFailProb, hashWeakOWPuzz, hashPuzzleSampler]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind, PMF.bind_map,
    PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]; intro k _
  rw [Finset.sum_eq_zero, mul_zero]; intro rows _
  have hex : ∃ a', hashPuzzleVer biasedPuzzleS 1 kMax (1 / 4) 2
      ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩ a' :=
    ⟨fun j => (ω j).2, rfl, biasedPuzzleS_every_typical _ _⟩
  have hzero :
      (((exactHashBreaker biasedPuzzleS 1 kMax (1 / 4) 2
          ⟨fun j => (ω j).1, k, rows, prefixLinearHash k rows (fun j => (ω j).2)⟩).map
        fun a' => (⟨fun j => (ω j).1, k, rows,
          prefixLinearHash k rows (fun j => (ω j).2)⟩, a')).toOuterMeasure
        {pa | ¬ hashPuzzleVer biasedPuzzleS 1 kMax (1 / 4) 2 pa.1 pa.2}).toReal = 0 := by
    rw [exactHashBreaker, dite_eq_left hex, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    split_ifs with h
    · exact absurd hex.choose_spec h
    · exact ENNReal.toReal_zero
  rw [hzero, mul_zero]

private theorem test_section2_and_section3_witnesses :
    let S := biasedPuzzleS
    let B := exactHashBreaker S 1 7 (1 / 4) 2
    let ps : Fin 1 → Bool := fun _ => false
    let as : BitString 1 := fun _ => false
    distInverterTVError S corrCoin34 = 0 ∧
      clippedCondEntropy S (1 / 4) ≤ PMF.conditionalEntropy S ∧
      PMF.conditionalEntropy S - clippedCondEntropy S (1 / 4) ≤ 1 / 4 ∧
      as ∈ (condProd S ps).support ∧
      ((2 : ℝ) ^ (-((1 : ℝ) * PMF.conditionalEntropy S + 2)) ≤ (condProd S ps as).toReal ∧
        (condProd S ps as).toReal ≤ (2 : ℝ) ^ (-((1 : ℝ) * PMF.conditionalEntropy S - 2))) ∧
      (∀ [DecidablePred (IsTypicalAnswer S 1 (1 / 4) 2 ps)],
        (#{a : BitString 1 | IsTypicalAnswer S 1 (1 / 4) 2 ps a} : ℝ) ≤
          (2 : ℝ) ^ ((1 : ℝ) * PMF.conditionalEntropy S + 2)) ∧
      ((PMF.pi fun _ : Fin 1 => S).toOuterMeasure
        {ω | ¬ IsTypicalAnswer S 1 (1 / 4) 2 (fun j => (ω j).1) (fun j => (ω j).2)}).toReal ≤
        1 * (1 / 4 : ℝ) +
          2 * Real.exp (-2 * (2 - 1 * (1 / 4 : ℝ)) ^ 2 / (1 * (Real.logb 2 (1 / 4 : ℝ)⁻¹) ^ 2)) ∧
      puzzleCompletenessError (hashWeakOWPuzz S 1 7 (1 / 4) 2) ≤
        1 * (1 / 4 : ℝ) +
          2 * Real.exp (-2 * (2 - 1 * (1 / 4 : ℝ)) ^ 2 / (1 * (Real.logb 2 (1 / 4 : ℝ)⁻¹) ^ 2)) ∧
      puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B =
        ((7 + 1 : ℝ)⁻¹) * ∑ k : Fin 8, hashPuzzleFailAt S 1 7 (1 / 4) 2 B k ∧
      hashPuzzleFailAt S 1 7 (1 / 4) 2 B 0 ≤
        (7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B ∧
      exactMatchProb S 1 7 B 0 ≤
        ((PMF.pi fun _ : Fin 1 => S).toOuterMeasure
          {ω | ¬ IsTypicalAnswer S 1 (1 / 4) 2 (fun j => (ω j).1) (fun j => (ω j).2)}).toReal +
        (2 : ℝ) ^ ((0 : ℝ) - ((1 : ℝ) * PMF.conditionalEntropy S - 2)) ∧
      1 - ((PMF.pi fun _ : Fin 1 => S).toOuterMeasure
          {ω | ¬ IsTypicalAnswer S 1 (1 / 4) 2 (fun j => (ω j).1) (fun j => (ω j).2)}).toReal -
        (2 : ℝ) ^ ((1 : ℝ) * PMF.conditionalEntropy S + 2 - (7 : ℝ)) -
        hashPuzzleFailAt S 1 7 (1 / 4) 2 B ⟨7, by omega⟩ ≤
          exactMatchProb S 1 7 B ⟨7, by omega⟩ := by
  intro S B ps as
  have htv0 : distInverterTVError S corrCoin34 = 0 := by
    rw [distInverterTVError_eq_sum_dist]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p ∈ (PMF.uniformOfFintype Bool).support := by
      simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
        ENNReal.natCast_ne_top, not_false_eq_true]
    rw [show S = biasedPuzzleS from rfl, biasedPuzzleS, PMF.conditionalSnd_bind_pair _ _ p hp,
      dist_self, mul_zero]
  have htyp := biasedPuzzleS_every_typical ps as
  refine ⟨htv0,
    clippedCondEntropy_le_conditionalEntropy S (1 / 4),
    conditionalEntropy_sub_clippedCondEntropy_le S (by norm_num) (by norm_num),
    typical_mem_support_condProd (by norm_num) htyp,
    by simpa only [Nat.cast_one] using typical_condProd_bounds (by norm_num) htyp,
    fun [_] => by
      simpa only [Nat.cast_one] using
        typical_card_le S 1 (γ := 1 / 4) (Δ := 2) (by norm_num) ps,
    by simpa only [Nat.cast_one] using
      not_isTypicalAnswer_prob_le S 1 (by norm_num) (by norm_num) (by norm_num),
    by simpa only [Nat.cast_one] using
      hashWeakOWPuzz_completeness_le S 1 7 (by norm_num) (by norm_num) (by norm_num),
    by simpa only [Nat.cast_ofNat] using
      puzzleFailProb_eq_avg_hashPuzzleFailAt S 1 7 (1 / 4) 2 B,
    by simpa only [Nat.cast_ofNat] using
      hashPuzzleFailAt_le_mul_puzzleFailProb S 1 7 (1 / 4) 2 B 0,
    by simpa only [Nat.cast_one, Fin.val_zero, Nat.cast_zero] using
      exactMatchProb_le_of_low_k S 1 7 (γ := 1 / 4) (Δ := 2) (by norm_num) B 0,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      exactMatchProb_ge_of_high_k S 1 7 (γ := 1 / 4) (Δ := 2) (by norm_num) B ⟨7, by omega⟩⟩

private theorem test_theorem41_fixedK_and_uniform_witnesses :
    let S := biasedPuzzleS
    let B := exactHashBreaker S 1 7 (1 / 4) 2
    let P1 : Fin 1 → PMF Bool := fun _ => corrCoin34 false
    let k1 : Fin 8 := ⟨1, by omega⟩
    let δtyp := ((PMF.pi fun _ : Fin 1 => S).toOuterMeasure
      {ω | ¬ IsTypicalAnswer S 1 (1 / 4) 2 (fun j => (ω j).1) (fun j => (ω j).2)}).toReal
    let δlhl1 := 2 * δtyp +
      Real.sqrt ((2 : ℝ) ^ (1 : ℕ) *
        (2 * (2 : ℝ) ^ (-((1 : ℝ) * PMF.conditionalEntropy S - 2)))) / 2
    (∑ j : Fin 1, ∑ b : Bool,
        (((PMF.pi P1).map fun a => a j) b).toReal *
          Real.log ((((PMF.pi P1).map fun a => a j) b).toReal / (P1 j b).toReal)) ≤
      ∑ a : BitString 1, ((PMF.pi P1) a).toReal *
        Real.log (((PMF.pi P1) a).toReal / (PMF.pi P1 a).toReal) ∧
    dist ((PMF.pi fun _ : Fin 1 => S).bind fun ω =>
        (PMF.uniformOfFintype (Fin 7 → BitString 1)).map fun rows =>
          (fun j => (ω j).1, rows, prefixLinearHash k1 rows (fun j => (ω j).2)))
      ((PMF.pi fun _ : Fin 1 => S.map Prod.fst).bind fun ps =>
        ((PMF.uniformOfFintype (Fin 7 → BitString 1)).bind fun rows =>
          (PMF.uniformOfFintype (BitString 1)).map (rows, ·)).map (ps, ·)) ≤ δlhl1 ∧
    distInverterTVError S (fixedKInverter (by omega : 0 < 1) S k1 B) ≤
      2 * (hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 + δlhl1) +
        Real.sqrt ((hashPuzzleFailAt S 1 7 (1 / 4) 2 B k1 + δlhl1) / (1 : ℝ)) +
        Real.sqrt (max 0 ((1 : ℝ) * PMF.conditionalEntropy S + 2 - 1) * Real.log 2 / (2 * 1)) ∧
    distInverterTVError S (uniformSelfEstInverter (by omega : 0 < 1) S 1 12 B) ≤
      2 * (7 + 1 : ℝ) * Real.exp (-(1 : ℝ) / 32) +
      2 * ((7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B +
        2 * δtyp + (1 / 4 : ℝ)) +
      Real.sqrt (((7 + 1 : ℝ) * puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B +
        2 * δtyp + (1 / 4 : ℝ)) / (1 : ℝ)) +
      Real.sqrt ((2 * 2 + (12 : ℝ) + 3) * Real.log 2 / (2 * (1 : ℝ))) := by
  intro S B P1 k1 δtyp δlhl1
  have hδtyp0 : δtyp = 0 := by
    have hemp : {ω : Fin 1 → Bool × Bool |
        ¬ IsTypicalAnswer S 1 (1 / 4) 2 (fun j => (ω j).1) (fun j => (ω j).2)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact biasedPuzzleS_every_typical _ _
    dsimp only [δtyp]; rw [hemp, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
  have hfail0 : puzzleFailProb (hashWeakOWPuzz S 1 7 (1 / 4) 2) B = 0 :=
    exactHashBreaker_failProb_zero 7
  have hlog4 : Real.logb 2 (1 / 4 : ℝ)⁻¹ = 2 := by
    rw [show (1 / 4 : ℝ)⁻¹ = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  have hkl := kl_sum_marginals_le_kl_pi (Q := PMF.pi P1) (P := P1) Set.Subset.rfl
  have hlhl := hashReal_dist_hashUnif_le S 1 7 (γ := 1 / 4) (Δ := 2) (by norm_num) k1
  have hfix := distOWPuzz_to_weakOWPuzz_fixedK (by omega : 0 < 1) S (γ := 1 / 4) (Δ := 2)
    (by norm_num) k1 B
  have hcore := distOWPuzz_to_weakOWPuzz_core (by omega : 0 < 1) (by omega : 0 < 1) S
    (γ := 1 / 4) (Δ := 2) (η := 1 / 4) (b := 12) (by norm_num) (by norm_num) (by norm_num) B
    (by change δtyp ≤ 1 / 8; rw [hδtyp0]; norm_num) (by rw [hfail0]; norm_num) (by norm_num)
    (by rw [hlog4]; norm_num)
  exact ⟨hkl, by simpa only [k1, one_ne_zero, ↓reduceIte, Nat.cast_one] using hlhl,
    by simpa only [k1, one_ne_zero, ↓reduceIte, Nat.cast_one] using hfix,
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using hcore⟩

/-! ### 3. Infinite-Family Asymptotic & `SamplingOWPuzzCore` Chaining Witnesses -/

private noncomputable def biasedCoin34 : PMF Bool :=
  PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩

private noncomputable def baseDist (n : ℕ) : PMF (BitString n) :=
  PMF.pi fun i : Fin n => if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool

private def xorMask {n : ℕ} (s y : BitString n) : BitString n := fun i => xor (y i) (s i)

private noncomputable def xorBiasedFamily (n : ℕ) : SamplingFamily (BitString n) n where
  prior := PMF.uniformOfFintype (BitString n)
  sample s := (baseDist n).map (xorMask s)

private def xorHide (n : ℕ) (s x : BitString n) : BitString n := fun i => xor (s i) (x i)

private noncomputable def xorBiasedEnsemble : SamplingEnsemble where
  Key lam := BitString (lam + 1)
  fintypeKey _ := inferInstance
  outLen lam := lam + 1
  outLen_pos lam := Nat.succ_pos lam
  family lam := xorBiasedFamily (lam + 1)

private theorem xorBiasedFamily_hasHiding (n : ℕ) :
    HasHiding (xorBiasedFamily n) (xorHide n) 0 where
  prob_eq s x := by
    have hinv : ∀ s', Function.Involutive (xorMask (n := n) s') := fun s' y => funext fun i => by
      change xor (xor (y i) (s' i)) (s' i) = y i; cases y i <;> cases s' i <;> rfl
    have happ : ∀ s' y, (xorBiasedFamily n).sample s' y = baseDist n (xorMask s' y) :=
      fun s' y => by
        rw [xorBiasedFamily, PMF.map_apply, tsum_eq_single (xorMask s' y)]
        · rw [hinv s' y, ite_eq_left rfl]
        · intro z hz
          have hne : y ≠ xorMask s' z := fun h =>
            hz ((congrArg (xorMask s') h).trans (hinv s' z)).symm
          simp only [hne, ↓reduceIte]
    rw [happ, happ]; congr 1; funext i
    change xor (x i) (xor (s i) (x i)) = xor false (s i); cases x i <;> cases s i <;> rfl
  dist_le := by
    refine le_of_eq (dist_eq_zero.mpr (PMF.ext fun ⟨s, x⟩ => ?_))
    simp only [xorBiasedFamily, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
      tsum_fintype, Prod.mk.injEq]
    have huniq : ∀ s' : BitString n,
        (∑ a : BitString n, if s = xorHide n s' a ∧ x = a then
          (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ else 0) =
          if s' = xorHide n s x then (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ else 0 := fun s' => by
      rw [Finset.sum_eq_single x]
      · have hiff : s = xorHide n s' x ↔ s' = xorHide n s x := by
          constructor <;> intro h <;> funext i <;>
            have hi := congrFun h i <;>
            dsimp only [xorHide] at hi ⊢ <;>
            revert hi <;> cases s i <;> cases s' i <;> cases x i <;> decide
        simp only [hiff, and_true]
      · intro a _ hne; exact ite_eq_right (fun h => hne h.2.symm)
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have huniqR : ∀ s' : BitString n,
        (∑ a : BitString n, if s = s' ∧ x = a then
          (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ else 0) =
          if s' = s then (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ else 0 := fun s' => by
      rw [Finset.sum_eq_single x]
      · simp only [eq_comm, and_true]
      · intro a _ hne; exact ite_eq_right (fun h => hne h.2.symm)
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [huniq, huniqR]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem xorBiasedFamily_antiConcentrates {n : ℕ} (hn : 0 < n) :
    AntiConcentrates (xorBiasedFamily n) (1 / 2) 1 := by
  rw [AntiConcentrates, PMF.toOuterMeasure_apply_toReal]
  have hall : ∀ s : BitString n,
      (1 / 2 : ℝ) / (2 ^ n : ℝ) ≤ ((xorBiasedFamily n).sample s (zeroBits n)).toReal := by
    intro s
    have hinv : Function.Involutive (xorMask s) := fun y => funext fun i => by
      change xor (xor (y i) (s i)) (s i) = y i; cases y i <;> cases s i <;> rfl
    have happ : (xorBiasedFamily n).sample s (zeroBits n) = baseDist n s := by
      have hz : xorMask s (zeroBits n) = s := funext fun i => by
        change xor false (s i) = s i; cases s i <;> rfl
      have hss : xorMask s s = zeroBits n := by
        conv_lhs => arg 2; rw [← hz]
        exact hinv (zeroBits n)
      rw [xorBiasedFamily, PMF.map_apply, tsum_eq_single s]
      · rw [hss, ite_eq_left rfl]
      · intro z hz'
        have hne : zeroBits n ≠ xorMask s z := fun h =>
          hz' ((congrArg (xorMask s) h).trans (hinv z) |>.symm.trans hz)
        simp only [hne, ↓reduceIte]
    rw [happ, baseDist, PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    simp only [↓reduceIte]
    have hrest :
        (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          ((if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool) (s i)).toReal) =
        ((2 : ℝ)⁻¹) ^ (n - 1) := by
      have hc : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          ((if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool) (s i)).toReal =
            (2 : ℝ)⁻¹ := fun i hi => by
        have hne : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        simp only [hne, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
          ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      rw [Finset.prod_congr rfl hc, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h0 : (1 / 4 : ℝ) ≤ (biasedCoin34 (s ⟨0, hn⟩)).toReal := by
      rw [biasedCoin34, PMF.coin_apply_toReal]; cases s ⟨0, hn⟩ <;> norm_num
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel, pow_succ']
    rw [hrest, h2pow, inv_pow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h0 (inv_nonneg.mpr hpos.le)
    field_simp [hpos.ne'] at this ⊢; linarith
  have hsum : (∑ s : BitString n,
      if s ∈ {θ | (1 / 2 : ℝ) / (2 ^ n : ℝ) ≤ ((xorBiasedFamily n).sample θ (zeroBits n)).toReal}
      then ((xorBiasedFamily n).prior s).toReal else 0) = 1 := by
    rw [Finset.sum_congr rfl fun s _ => ite_eq_left (show s ∈ _ from hall s), PMF.sum_toReal]
  rw [hsum]

private theorem test_asymptotic_and_chaining_witnesses :
    let E := prefixPuzzleEnsemble xorBiasedEnsemble
    let t_est1 : ℕ → ℕ := fun lam => 32 * (lam + 1) * (5 * 1 + 7) + 256
    let b_off1 : ℕ → ℕ := fun lam => 16 * (lam + 1) ^ (2 * 1 + 5) + 2 * (lam + 1) + 6
    HasNegligibleCompletenessError (hashWeakOWPuzzEnsemble E 1) ∧
    (HasNegligibleCompletenessError (hashWeakOWPuzzEnsemble E 1) ∧
      ∀ (B : ∀ lam, (hashWeakOWPuzzEnsemble E 1).Puzz lam →
        PMF ((hashWeakOWPuzzEnsemble E 1).Ans lam)),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        1 / ((lam + 1 : ℝ) ^ 1) <
          distInverterTVError (E.samp lam)
            (uniformSelfEstInverter (by positivity : 0 < 64 * (lam + 1) ^ (4 * 1 + 6))
              (E.samp lam) (t_est1 lam) (b_off1 lam) (B lam))) →
      (∃ N' : ℕ, ∀ lam, N' ≤ lam →
        1 / ((lam + 1 : ℝ) ^ (6 * 1 + 11)) <
          puzzleFailProb ((hashWeakOWPuzzEnsemble E 1).puzzle lam) (B lam)) ∧
      IsWeakOWPuzzAgainst (hashWeakOWPuzzEnsemble E 1) B) ∧
    (∃ (d_dist : ℕ) (m_tel : ℕ → ℕ),
      let W := hashWeakOWPuzzEnsemble E d_dist
      let t_est : ℕ → ℕ := fun lam => 32 * (lam + 1) * (5 * d_dist + 7) + 256
      let b_off : ℕ → ℕ := fun lam => 16 * (lam + 1) ^ (2 * d_dist + 5) + 2 * (lam + 1) + 6
      HasNegligibleCompletenessError W ∧
      (∀ lam, (m_tel lam : ℝ) ≤
        1 + 64 * (((lam + 1 : ℕ) ^ 1 : ℕ) : ℝ) ^ 5 /
          ((1 / 4 : ℝ) ^ 2 * (min (1 / 2) ((1 / 2) * 1 / 54)) ^ 3)) ∧
      ∀ (B : ∀ lam, W.Puzz lam → PMF (W.Ans lam)),
        (∃ N : ℕ, ∀ lam, N ≤ lam →
          ¬ ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
              (zeroProbApproximator (xorHide (lam + 1))
                (uniformSelfEstInverter (by positivity : 0 < 64 * (lam + 1) ^ (4 * d_dist + 6))
                  (prefixPuzzleSampler (xorBiasedEnsemble.family lam)
                    (xorBiasedEnsemble.outLen_pos lam))
                  (t_est lam) (b_off lam) (B lam))
                (m_tel lam))
              (1 / 4) (1 / 3) (2 * 1 / 3)) →
        (∃ N' : ℕ, ∀ lam, N' ≤ lam →
          1 / ((lam + 1 : ℝ) ^ (6 * d_dist + 11)) < puzzleFailProb (W.puzzle lam) (B lam)) ∧
        IsWeakOWPuzzAgainst W B) := by
  intro E t_est1 b_off1
  have hcomp := hashWeakOWPuzzEnsemble_negligible_completeness E 1
  obtain ⟨hcomp_w, hweak⟩ := weakOWPuzz_of_distOWPuzz E 1
  have hout : ∀ lam, xorBiasedEnsemble.outLen lam ≤ (lam + 1) ^ 1 := fun lam => by
    simp only [xorBiasedEnsemble, pow_one, le_refl]
  have hac : ∀ lam, AntiConcentrates (xorBiasedEnsemble.family lam) (1 / 2) 1 :=
    fun lam => xorBiasedFamily_antiConcentrates (Nat.succ_pos lam)
  have hhide : ∀ lam, HasHiding (xorBiasedEnsemble.family lam) (xorHide (lam + 1)) 0 :=
    fun lam => xorBiasedFamily_hasHiding (lam + 1)
  have hδ : ∀ lam, 0 ≤ lam → (0 : ℝ) ≤ (1 : ℝ) / 18 := fun _ _ => by norm_num
  have hchain := weakOWPuzz_of_hardZeroProbApprox xorBiasedEnsemble
    (fun lam => xorHide (lam + 1)) (fun _ => 0) (d_n := 1) (N_hide := 0)
    (α := 1 / 2) (c := 1) (ε := 1 / 4) hout (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hac hhide hδ
  exact ⟨hcomp, ⟨hcomp_w, hweak⟩, hchain⟩

/-! ### 4. Concrete Pairwise-Hash Approximate-Counting Conditional Sampler Witnesses -/

/-- Non-uniform `(r + 1)`-random-bit classical sampler: bit `0` is `true` iff the first and last
random bits are both `1`, and subsequent bits echo the first random bit. -/
private def biasedClassicalEval (r n : ℕ) (_k : Unit) (u : Fin (r + 1) → ZMod 2) : BitString n :=
  fun i => if i.val = 0 then decide (u 0 = 1 ∧ u (Fin.last r) = 1) else decide (u 0 = 1)

private noncomputable def biasedKeyedClassical (r n : ℕ) :
    KeyedClassicalSampler Unit (r + 1) n where
  prior := PMF.pure ()
  eval := biasedClassicalEval r n

private noncomputable def biasedClassicalEnsemble : ClassicalSamplerEnsemble where
  Key _ := Unit
  fintypeKey _ := inferInstance
  randLen lam := lam + 1
  outLen lam := lam + 1
  outLen_pos lam := Nat.succ_pos lam
  family lam := biasedKeyedClassical lam (lam + 1)

private theorem test_approxCount_conditional_sampler_witnesses :
    let f := biasedClassicalEval 1 2 ()
    dist (condBitDist (classicalSamplerDist f) 0 (fun j => j.elim0))
        (approxCountCondBitSampler f 0 (fun j => j.elim0) 2 4) ≤
      1 / (4 * (2 : ℝ)) + 2 / ((2 : ℝ) ^ 4) ∧
    prefixInverterTVError (biasedKeyedClassical 1 2).toSamplingFamily (by omega)
        (approxCountPrefixInverter (biasedKeyedClassical 1 2) 2 4) ≤
      1 / (4 * (2 : ℝ)) + 2 / ((2 : ℝ) ^ 4) ∧
    ∀ lam : ℕ,
      prefixInverterTVError (biasedClassicalEnsemble.toSamplingEnsemble.family lam)
        (biasedClassicalEnsemble.outLen_pos lam)
        (approxCountPrefixInverter (biasedClassicalEnsemble.family lam)
          ((lam + 1) ^ 2) (2 * (lam + 1) + 3)) ≤
        1 / (2 * ((lam + 1 : ℝ) ^ 2)) := by
  intro f
  have hsupp : (fun j : Fin 0 => j.elim0) ∈
      (prefixDist (classicalSamplerDist f) (0 : Fin 2).isLt.le).support := by
    have h1 : prefixDist (classicalSamplerDist f) (0 : Fin 2).isLt.le (fun j : Fin 0 => j.elim0) =
        1 := by
      rw [prefixDist, PMF.map_apply, ← (classicalSamplerDist f).tsum_coe]
      refine tsum_congr fun x => ?_
      rw [Subsingleton.elim (fun j : Fin 0 => j.elim0) (bitPrefix (0 : Fin 2).isLt.le x)]
      simp only [↓reduceIte]
    rw [PMF.mem_support_iff, h1]
    exact one_ne_zero
  exact ⟨pairwiseHash_approxCount_condBit_tv_le (by omega) f 0 (fun j => j.elim0) hsupp,
    pairwiseHash_approxCount_conditionalSampler (by omega) (by omega) (biasedKeyedClassical 1 2),
    approxCountPrefixInverter_tv_le_inv_pow biasedClassicalEnsemble 2⟩

end Cslib.Crypto.Quantum.MicrocryptDistToWeakTest

end
