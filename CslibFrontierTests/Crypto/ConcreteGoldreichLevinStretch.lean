/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.GoldreichLevin.Concrete
public import CslibFrontier.Crypto.Computational.HardCore.Concrete
public import CslibFrontier.Crypto.Computational.Stretch.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete tests for HardCore, PRGStretch, and Goldreich–Levin step transfers

Positive-width (`n = 128`, `count = fun _ => 512`, `prec = fun _ => 1024`) sanity instantiations
and zero-assumption non-vacuity refutations for `HardCore.Concrete`, `Stretch.Concrete`, and
`GoldreichLevin.Concrete`:

* **Proved vs. assumed premises (`#11131`):** All computability, length, positivity, and truncation
  premises (`ComputableInPolyTime`, `0 < 512`, `0 < 1024`, `n + 256 ≤ n + 512`) are discharged
  concretely; hardness and step-transfer premises (`Game.SuccWithin`,
  `Game.IndistinguishableWithin`, `GLWithinReduction`) remain explicit theorem parameters with zero
  refutable premises.
* **Non-vacuity refutations:** Concrete `n = 128` instantiations of
  `not_hardCore_appendPredicate_withinTimeUpTo` plus test-local broken-parameter refutations for
  `stretch (fun s => s ++ [false])` and `GoldreichLevin` (`f = id`) show no `ε < 1 / 2` can hold.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteGoldreichLevinStretch

open Cslib Cslib.Crypto Cslib.Crypto.PRGStretch Cslib.Crypto.GoldreichLevin
open Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete parameter and decoder checks -/

/-- Exact Goldreich–Levin mask count at `(n = 128, prec = 1024)`:
`Nat.log 2 (2 * 128 * 1024 ^ 2 + 1) + 1 = 29`. -/
theorem maskCount_128_1024_eq : maskCount 128 1024 = 29 := by
  decide

/-- Positive-width sanity evaluation of `wordDecodeAtPrec id` on a concrete `2`-bit image:
the all-zero first candidate matches `[false, false]`. -/
theorem wordDecodeAtPrec_id_zero_eq :
    wordDecodeAtPrec id (fun _ => false) 2 1 [false, false]
        (List.replicate (maskCount 2 1 * 2) false) = [false, false] := by
  decide

/-- Uniform strict-PPT certificate for a concrete `prec = 1024`, `coinsLen = 16` instance of
`wordInverterAtPrec`. -/
theorem isPPT_wordInverterAtPrec_const1024 :
    IsPPT encBits (wordInverterAtPrec id (fun _ _ => false) (fun _ _ => 16) (fun _ => 1024)) :=
  isPPT_wordInverterAtPrec (ComputableInPolyTime.id' (encIn := encBits))
    (ComputableInPolyTime.const false) (ComputableInPolyTime.const 16)
    (ComputableInPolyTime.const 1024)

/-! ### 2. Positive-width `HardCore`, `PRGStretch`, and truncation instantiations -/

/-- Positive-width (`n = 128`) concrete hard-core 1-bit PRG transfer.
Proved concretely: `n = 128` specialization.
Assumed parameters: permutation `f` (`huniform`) and concrete hard-core prediction bound
`hPred`. -/
theorem hardCore_prg_128_concrete
    {f : List Bool → List Bool} {predicate : List Bool → Bool} {ε : ℕ → ℕ → ℝ≥0}
    (huniform : ∀ n, (uniformList n).map f = uniformList n)
    (hPred : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (predictionGame f predicate adversary n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool id) ε) :
    ∃ c d c₀ : ℕ, ∀ (t : ℕ) (adversary : Distinguisher),
      Game.WithinTimeUpTo encBool (fun k => k + 1) 128 t adversary →
      Game.advantage
        (ProbComp.eval (prgRealGame (fun s => f s ++ [predicate s]) adversary 128))
        (ProbComp.eval (prgIdealGame (fun k => k + 1) adversary 128)) ≤
        ε 128 (hardCorePredictorTime c d c₀ 128 128 t) := by
  obtain ⟨c, d, c₀, hPRG⟩ := hardCore_prg_indistinguishableWithin_upTo huniform hPred
  exact ⟨c, d, c₀, fun t adversary hw => hPRG 128 t adversary hw⟩

/-- Positive-width (`n = 128`, `count = fun _ => 512`) concrete PRG length extension.
Proved concretely: `count := fun _ => 512` is polynomial time and strictly positive (`0 < 512`),
yielding explicit expansion factor `2 * 512 = 1024` at `n = 128` (`640`-bit outputs).
Assumed parameters: length-preserving 1-bit generator (`hgenerator`, `hlen`) and 1-bit PRG bound
`hPRG`. -/
theorem stretch_512_at_128_concrete
    {generator : List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = s.length + 1)
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + 1) adversary n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε) :
    ∃ c d : ℕ, ∀ (t : ℕ) (adversary : Distinguisher),
      Game.WithinTimeUpTo encBool (fun n => n + 512) 128 t adversary →
      Game.advantage
        (ProbComp.eval (prgRealGame (stretch generator (fun _ => 512)) adversary 128))
        (ProbComp.eval (prgIdealGame (fun n => n + 512) adversary 128)) ≤
        1024 * ε 128 (stretchReductionTime c d 128 t) := by
  have hcount : ComputableInPolyTime (fun _ : ℕ => 512) encUnary encUnary :=
    ComputableInPolyTime.const 512
  have hpos : ∀ _ : ℕ, 0 < 512 := fun _ => Nat.zero_lt_succ 511
  obtain ⟨c, d, hStretch⟩ :=
    stretch_indistinguishableWithin_upTo_two_mul hgenerator hlen hcount hpos hPRG
  refine ⟨c, d, fun t adversary hw => ?_⟩
  simpa only [show ((2 * 512 : ℕ) : ℝ≥0) = 1024 from by norm_num] using
    hStretch 128 t adversary hw

/-- Positive-width (`n = 128`, `512 ↦ 256`) concrete PRG truncation preservation.
Proved concretely: `target := fun n => n + 256` is polynomial time and satisfies
`target n ≤ n + 512`. Assumed parameters: underlying PRG bound `hPRG`. -/
theorem truncate_256_at_128_concrete
    {generator : List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + 512) adversary n))
      (Game.WithinTimeUpTo encBool (fun n => n + 512)) ε) :
    ∃ c d : ℕ, ∀ (t : ℕ) (adversary : Distinguisher),
      Game.WithinTimeUpTo encBool (fun n => n + 256) 128 t adversary →
      Game.advantage
        (ProbComp.eval
          (prgRealGame (fun seed => (generator seed).take (seed.length + 256)) adversary 128))
        (ProbComp.eval (prgIdealGame (fun n => n + 256) adversary 128)) ≤
        ε 128 (PseudorandomGenerator.stretchTruncateTime c d 128 (128 + 512) t) := by
  have htarget : ComputableInPolyTime (fun n => n + 256) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod (ComputableInPolyTime.const 256))
  have hle : ∀ n, n + 256 ≤ n + 512 := fun n => by omega
  obtain ⟨c, d, hTrunc⟩ :=
    PseudorandomGenerator.truncate_indistinguishableWithin_upTo (fun n => n + 256) htarget hle hPRG
  exact ⟨c, d, fun t adversary hw => hTrunc 128 t adversary hw⟩

/-! ### 3. Positive-width `GoldreichLevin` reconstruction and conditional step transfers -/

/-- Positive-width (`n = 128`, `t = 4096`, `prec = 1024`) per-instance Goldreich–Levin inverter
extraction. Proved concretely: `1024` computability and positivity, `id` length bound
`≤ 128`. Assumed parameter: concrete halting predictor `hw` at `(128, 4096)`. -/
theorem exists_glInverter_128_concrete
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (hbound : ∀ x : BitString 128, (f (List.ofFn x)).length ≤ 128)
    {adversary : Distinguisher}
    (hw : Game.WithinTimeUpTo encBool (fun _ => 128 + 128) 128 4096 adversary) :
    ∃ inverter : Inverter, IsPPT encBits inverter ∧
      |Pr[parityPredictionGame f adversary 128] - 1 / 2| ≤
        1 / (1024 : ℝ) + 8 * Pr[inversionGame f inverter 128] :=
  exists_wordInverterAtPrec_of_withinTimeUpTo hf hbound hw (fun _ => 1024)
    (ComputableInPolyTime.const 1024) (by decide)

/-- Positive-width (`n = 128`, `prec = 1024`) conditional padded Goldreich–Levin step transfer.
Proved concretely: `0 < 1024` positivity and `n = 128` specialization.
Assumed parameters: inversion bound `hInv` and conditional reduction step premise `hRed`. -/
theorem padded_gl_step_128_concrete
    {f : List Bool → List Bool} {outLen : ℕ → ℕ} {tInv : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hInv : Game.SuccWithin
      (fun inverter n => ProbComp.eval (inversionGame f inverter n))
      (Game.WithinTimeUpTo encBits outLen) ε)
    (hRed : ∀ n t adversary,
      Game.WithinTimeUpTo encBool (fun k => 2 * k) n t adversary →
        GLWithinReduction f outLen (fun _ => 1024) tInv n t adversary) :
    ∃ c d : ℕ, ∀ (t : ℕ) (adversary : Distinguisher),
      Game.WithinTimeUpTo encBool id 128 t adversary →
      Game.advantage
        (ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate adversary 128))
        (PMF.uniformOfFintype Bool) ≤
        ⟨1 / (1024 : ℝ) + 8 * (ε 64 (tInv 64 (paddedPredictorTime c d 64 t)) : ℝ),
          by positivity⟩ := by
  obtain ⟨c, d, hHC⟩ := padded_hardCore_indistinguishableWithin_of_reduction_le
    (prec := fun _ => 1024) (fun _ => by decide) hInv hRed
  exact ⟨c, d, fun t adversary hw => hHC 128 t adversary hw⟩

/-! ### 4. Zero-assumption concrete non-vacuity refutations -/

private theorem advantage_pure_true_uniform_bool :
    Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  simp only [PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, ↓reduceIte,
    ENNReal.toReal_one, ENNReal.toReal_inv]
  norm_num

private theorem iterate_append_false_getLastD (n k : ℕ) (hk : 0 < k) (seed : List Bool)
    (hseed : seed.length = n) :
    (iterate (fun s => s ++ [false]) n k seed).getLastD false = false := by
  have heq : ∀ m, iterate (fun s => s ++ [false]) n m seed =
      seed ++ List.replicate m false := by
    intro m
    induction m with
    | zero => simp [iterate]
    | succ m ih =>
      rw [iterate, Function.iterate_succ_apply']
      change PRGStretch.step (fun s => s ++ [false]) n
        (iterate (fun s => s ++ [false]) n m seed) = _
      rw [ih, PRGStretch.step, List.take_left' (by simp [hseed]), List.drop_left' (by simp [hseed]),
        List.append_assoc, List.singleton_append, ← List.replicate_succ]
  rw [heq k]
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
  rw [List.replicate_succ', ← List.append_assoc, List.getLastD_concat]

private theorem exists_paddedPredicate_withinTimeUpTo :
    ∃ c d : ℕ, ∀ (outLen : ℕ → ℕ) (n : ℕ),
      Game.WithinTimeUpTo encBool outLen n (c * (2 * n + outLen n + 2) ^ d)
        (fun _ w => pure (paddedPredicate w)) := by
  have hpoly : ComputableInPolyTime (fun p : ℕ × List Bool => paddedPredicate p.2)
      (encProd encUnary encBits) encBool :=
    polyTime_paddedPredicate.comp (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨tL, sL, htL, _, hcomp⟩ := hpoly.exists_bounds
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp htL
  refine ⟨c, d, fun outLen n => ⟨fun k m => c * (2 * k + m + 2) ^ d, fun m hm => ?_, ?_⟩⟩
  · exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  · exact hcomp.computesInTimeOn.mono fun ⟨k, w⟩ => by
      have hlen : (encProd encUnary encBits (k, w)).length + 1 = 2 * k + w.length + 2 := by enc_len
      exact (hle _).trans_eq (by rw [hlen])

/-- Zero-assumption concrete non-vacuity refutation for
`appendPredicate id (fun w => w.headD false)` at `n = 128` against constant bound `1 / 4`. -/
theorem nonvacuity_hardCore_appendPredicate_128 :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval
        (predictionGame (appendPredicate id (fun w : List Bool => w.headD false))
          (fun w : List Bool => w.headD false) adversary k))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨_, _, href⟩ := not_hardCore_appendPredicate_withinTimeUpTo
  exact href id (fun w => w.headD false) (fun n => n + 1) 128 (ε := fun _ _ => (1 / 4 : ℝ≥0))
    (by norm_num)

/-- Zero-assumption concrete non-vacuity refutation for
`stretch (fun s => s ++ [false]) (fun _ => 512)` at `n = 128` against constant bound `1 / 3`. -/
theorem nonvacuity_stretch_false_128 :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval
        (prgRealGame (stretch (fun s => s ++ [false]) (fun _ => 512)) adversary k))
      (fun adversary k => ProbComp.eval (prgIdealGame (fun k => k + 512) adversary k))
      (Game.WithinTimeUpTo encBool (fun k => k + 512)) (fun _ _ => (1 / 3 : ℝ≥0)) := by
  have hget : ComputableInPolyTime (fun p : ℕ × List Bool => !p.2.getLastD false)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_getLastD.comp (ComputableInPolyTime.snd encUnary encBits))
  obtain ⟨tL, _, htL, _, hcomp⟩ := hget.exists_bounds
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp htL
  let D : Distinguisher := fun _ w => pure (!w.getLastD false)
  intro hind
  have hw : Game.WithinTimeUpTo encBool (fun k => k + 512) 128 (c * (2 * 128 + 640 + 2) ^ d) D := by
    refine ⟨fun k m => c * (2 * k + m + 2) ^ d, fun m hm => ?_, ?_⟩
    · dsimp only at hm
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    exact hcomp.computesInTimeOn.mono fun ⟨k, w⟩ => by
      have hlen : (encProd encUnary encBits (k, w)).length + 1 = 2 * k + w.length + 2 := by enc_len
      exact (hle _).trans_eq (by rw [hlen])
  have hbound := hind 128 (c * (2 * 128 + 640 + 2) ^ d) D hw
  have hreal : ProbComp.eval (prgRealGame (stretch (fun s => s ++ [false]) (fun _ => 512)) D 128) =
      PMF.pure true := by
    simp only [prgRealGame, D, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s hs => ?_).trans
      (PMF.bind_const _ _)
    have hsl := length_of_mem_support_uniformList hs
    simp only [stretch, hsl]
    rw [iterate_append_false_getLastD 128 512 (by decide) s hsl]
    simp
  have hideal : ProbComp.eval (prgIdealGame (fun k => k + 512) D 128) =
      PMF.uniformOfFintype Bool := by
    simp only [prgIdealGame, D, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    rw [show 128 + 512 = 639 + 1 by decide, uniformList_snoc, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, List.getLastD_concat]
    have hconst : ∀ _ : List Bool, (PMF.uniformOfFintype Bool).bind
        (fun b => PMF.pure (!b)) = PMF.uniformOfFintype Bool := fun _ => by
      change (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool
      exact Probability.PMF.uniformOfFintype_map_equiv
        ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
      fun pref _ => hconst pref).trans (PMF.bind_const _ _)
  dsimp only at hbound
  rw [hreal, hideal, advantage_pure_true_uniform_bool] at hbound
  exact absurd hbound (by norm_num)

/-- Zero-assumption concrete non-vacuity refutation for `parityPredictionGame id` at `n = 128`
against constant bound `1 / 4`. -/
theorem nonvacuity_gl_parityPrediction_id_128 :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (parityPredictionGame id adversary k))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool (fun k => 2 * k)) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨c, d, hw⟩ := exists_paddedPredicate_withinTimeUpTo
  let A : Distinguisher := fun _ w => pure (paddedPredicate w)
  intro hind
  have hbound := hind 128 (c * (2 * 128 + 2 * 128 + 2) ^ d) A (hw (fun k => 2 * k) 128)
  have hgame : ProbComp.eval (parityPredictionGame id A 128) = PMF.pure true := by
    simp only [parityPredictionGame, A, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, id_eq]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r hr => ?_).trans
      (PMF.bind_const _ _)
    have hxLen := length_of_mem_support_uniformList hx
    have hrLen := length_of_mem_support_uniformList hr
    have hhalf : (x ++ r).length / 2 = 128 := by simp [hxLen, hrLen]
    have hpred : paddedPredicate (x ++ r) = listDot x r := by
      dsimp only [paddedPredicate]
      rw [hhalf, List.take_left' hxLen, List.drop_left' hxLen, List.take_of_length_le hrLen.le]
    simp [hpred]
  dsimp only at hbound
  rw [hgame, advantage_pure_true_uniform_bool] at hbound
  exact absurd hbound (by norm_num)

/-- Zero-assumption concrete non-vacuity refutation for `predictionGame (paddedFunction id)` at
`n = 128` against constant bound `1 / 4`. -/
theorem nonvacuity_gl_padded_id_128 :
    ¬ Game.IndistinguishableWithin
      (fun adversary k =>
        ProbComp.eval (predictionGame (paddedFunction id) paddedPredicate adversary k))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool id) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨c, d, hw⟩ := exists_paddedPredicate_withinTimeUpTo
  let A : Distinguisher := fun _ w => pure (paddedPredicate w)
  intro hind
  have h3 : c * (3 * 128 + 2) ^ d = c * (2 * 128 + id 128 + 2) ^ d := by
    simp [id]
  have hbound := hind 128 (c * (3 * 128 + 2) ^ d) A (h3 ▸ hw id 128)
  have hgame : ProbComp.eval (predictionGame (paddedFunction id) paddedPredicate A 128) =
      PMF.pure true := by
    simp only [predictionGame, predictionExperiment, A, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s _ => ?_).trans
      (PMF.bind_const _ _)
    have hpid : paddedFunction id s = s := by
      simp [paddedFunction, id_eq, List.take_append_drop]
    simp [hpid]
  dsimp only at hbound
  rw [hgame, advantage_pure_true_uniform_bool] at hbound
  exact absurd hbound (by norm_num)

end CslibFrontierTests.Crypto.ConcreteGoldreichLevinStretch
