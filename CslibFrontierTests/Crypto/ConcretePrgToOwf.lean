/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.PRGToOneWay.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRGConcrete
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Concrete tests for PRF-to-PRG and PRG-to-OWF resource transfers

Exercises the concrete query-budget transfers, machine-independent halting-time transfers,
conditional `…_of_reduction_within` steps, generic `ComputesInTimeOn.keep_input`, and concrete
non-vacuity refutations in `CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRGConcrete`,
`CslibFrontier.Crypto.Computational.PRGToOneWay.Concrete`, and
`CslibFrontier.Computability.Probabilistic.Time.Capture`.
-/

namespace Cslib.Crypto.ConcretePrgToOwf.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem computesInTime_of_isPPT {β : Type} {output : β ↪ List Bool}
    {program : ℕ → List Bool → ProbComp β} (h : IsPPT output program) :
    ∃ c d : ℕ, ComputesInTime output (fun n m => c * (n + m + 1) ^ d) program := by
  obtain ⟨t, ht, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp h
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨c, d, hcomp.mono fun n m => hle (n, m)⟩

/-! ### 1. PRF-to-PRG concrete transfers (`ToPRGConcrete`) -/

private def twoPoints (_ : ℕ) : Fin 2 ↪ BitString 1 where
  toFun i := fun _ => decide (i.val = 1)
  inj' i j h := by
    have hv := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp_all

private theorem twoPoints_polyTime :
    ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin 2 => List.ofFn (twoPoints n i))
      encUnary (encList encBits) := by
  have heq : (fun n : ℕ => List.ofFn fun i : Fin 2 => List.ofFn (twoPoints n i)) =
      fun _ => [[false], [true]] := by
    funext n
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  simpa only [← heq] using
    (ComputableInPolyTime.const ([[false], [true]] : List (List Bool)) :
      ComputableInPolyTime (fun _ : ℕ => [[false], [true]]) encUnary (encList encBits))

private theorem succ_polyTime : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
  polytime

private noncomputable def coinDist : Distinguisher := fun _ _ => ProbComp.uniform Bool

private theorem coinDist_time : ComputesInTime encBool (fun _ _ => 1) coinDist :=
  (ComputesInTimeOn.uniform_bool (encProd encUnary encBits)).mono fun _ => le_rfl

/-- Concrete `2`-query budget check for `prgFromPRFReduction`. -/
example (n : ℕ) (aux : List Bool) :
    (prgFromPRFReduction (fun _ => 2) (fun _ => 1) (fun n => n + 1)
      twoPoints coinDist n aux).IsQueryBounded 2 :=
  isQueryBounded_prgFromPRFReduction _ _ _ twoPoints coinDist n aux

/-- Explicit machine-independent runtime transfer for `prgFromPRFReduction` on a `2`-point PRG
construction and concrete `1`-step fair-coin distinguisher. -/
example :
    ∃ overhead : ℕ → ℕ, PolynomiallyBounded overhead ∧
      ComputesOracleInTime encBool
        (fun n m => overhead (n + m) + 1)
        (prgFromPRFReduction (fun _ => 2) (fun _ => 1) (fun n => n + 1) twoPoints
          coinDist) := by
  obtain ⟨overhead, hover, hcomp⟩ :=
    exists_computesOracleInTime_prgFromPRFReduction twoPoints_polyTime succ_polyTime
  exact ⟨overhead, hover, hcomp coinDist (fun _ _ => 1) coinDist_time⟩

private def onePoint (_ : ℕ) : Fin 1 ↪ BitString 1 where
  toFun _ _ := false
  inj' i j _ := Fin.ext (by omega)

/-- Non-trivial (`ε = 0 < 1`) instantiation of
`indistinguishableWithin_prgFromPRF_of_reduction_within` for `coinDist` querying `onePoint`. -/
example :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame
        (prgFromPRF (fun k _ => k) (fun _ => 1) (fun _ => 1) onePoint) adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => 1 * n) adversary n))
      (fun _ (_ : Unit) A => A = coinDist) (fun _ _ => (0 : ℝ≥0)) := by
  have hPRF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame (fun _ => 1) (fun k _ => k) B n))
      (fun B n => ProbComp.eval (prfIdealGame (fun _ => 1) (fun n => n) B n))
      (fun _ (_ : Unit) B =>
        B = prgFromPRFReduction (fun _ => 1) (fun _ => 1) (fun n => n) onePoint coinDist)
      (fun _ _ => (0 : ℝ≥0)) := by
    rintro n _ _ rfl
    have hrun :
        ProbComp.eval (prfRealGame (fun _ => 1) (fun k _ => k)
          (prgFromPRFReduction (fun _ => 1) (fun _ => 1) (fun n => n) onePoint coinDist) n) =
          PMF.uniformOfFintype Bool := by
      simp [prfRealGame, prgFromPRFReduction, PRF.prgReduction, ProbOracleComp.run_simulate,
        ProbOracleComp.run_bind, ProbOracleComp.run_query, PRF.run_queryPoints,
        ProbOracleComp.run_sample, coinDist, PMF.bind_const]
    have hideal :
        ProbComp.eval (prfIdealGame (fun _ => 1) (fun n => n)
          (prgFromPRFReduction (fun _ => 1) (fun _ => 1) (fun n => n) onePoint coinDist) n) =
          PMF.uniformOfFintype Bool := by
      simp [prfIdealGame, prgFromPRFReduction, PRF.prgReduction, ProbOracleComp.run_simulate,
        ProbOracleComp.run_bind, ProbOracleComp.run_query, PRF.run_queryPoints,
        ProbOracleComp.run_sample, coinDist, PMF.bind_const]
    dsimp only
    rw [hrun, hideal, Game.advantage_self]
  exact indistinguishableWithin_prgFromPRF_of_reduction_within (outLen := fun n => n)
    (fun k _ _ => rfl) onePoint hPRF (fun _ _ => ()) (fun _ _ _ h => h ▸ rfl)

private def headFalseDist : Distinguisher := fun _ w => pure (decide (w.getD 0 true = false))

private theorem headFalseDist_time :
    ∃ c d : ℕ, ComputesInTime encBool (fun n m => c * (n + m + 1) ^ d) headFalseDist :=
  computesInTime_of_isPPT
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd encUnary encBits)
        (.const 0) true)
      (.const false)).isPPTOn.isPPT

/-- Non-vacuity refutation for `prgFromPRF`: against the constant-zero family
`constFamily k _ = List.replicate (k.length + 1) false`, `headFalseDist` distinguishes real PRG
outputs from uniform `2`-bit strings at `n = 0` with advantage `1 / 2 > 1 / 4`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval
          (prgRealGame (prgFromPRF (fun k _ => List.replicate (k.length + 1) false)
            (fun _ => 2) (fun _ => 1) twoPoints) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => 2 * (n + 1)) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => 2 * (n + 1))) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro hsec
  obtain ⟨c, d, hT⟩ := headFalseDist_time
  have hreal : ProbComp.eval (prgRealGame
      (prgFromPRF (fun k _ => List.replicate (k.length + 1) false)
        (fun _ => 2) (fun _ => 1) twoPoints) headFalseDist 0) = PMF.pure true := by
    simp [prgRealGame, headFalseDist, prgFromPRF]
  have hideal_false :
      ProbComp.eval (prgIdealGame (fun n => 2 * (n + 1)) headFalseDist 0) false = 2⁻¹ := by
    simp only [prgIdealGame, headFalseDist, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, Nat.zero_add, mul_one]
    rw [BitString.uniformList_succ 1, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, List.getD_cons_zero, PMF.bind_apply,
      PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [tsum_fintype]
    simp
  have hadv : Game.advantage
      (ProbComp.eval (prgRealGame
        (prgFromPRF (fun k _ => List.replicate (k.length + 1) false)
          (fun _ => 2) (fun _ => 1) twoPoints) headFalseDist 0))
      (ProbComp.eval (prgIdealGame (fun n => 2 * (n + 1)) headFalseDist 0)) = (2⁻¹ : ℝ≥0) := by
    rw [hreal, Game.advantage_pure_true_left]
    simp only [Game.failProbability, hideal_false, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hbound := hsec 0 (c * (0 + 2 * (0 + 1) + 1) ^ d) headFalseDist
    ⟨_, fun m hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp at hm; omega) d), hT⟩
  rw [hadv] at hbound
  have hR : ((2⁻¹ : ℝ≥0) : ℝ) ≤ ((1 / 4 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hbound
  norm_num at hR

/-! ### 2. PRG-to-OWF concrete transfers (`PRGToOneWay.Concrete` & `Time.Capture`) -/

private def dblGen (w : List Bool) : List Bool := w ++ w

private theorem dblGen_len (w : List Bool) : (dblGen w).length = 2 * w.length := by
  rw [dblGen, List.length_append, two_mul]

private theorem dblGen_polyTime : ComputableInPolyTime dblGen encBits encBits := by
  have heq : dblGen = fun w => [w, w].flatten := by
    funext w
    simp [dblGen]
  rw [heq]
  exact ComputableInPolyTime.bitsFlatten
    ((ComputableInPolyTime.cons encBits).comp
      (ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.cons encBits).comp
          (ComputableInPolyTime.id'.prod (.const [])))))

private def coinInverter : ℕ → List Bool → ProbComp (List Bool) := fun _ _ => pure []

private theorem coinInverter_time :
    ∃ c d : ℕ, ComputesInTime encBits (fun n m => c * (n + m + 1) ^ d) coinInverter :=
  computesInTime_of_isPPT
    (ComputableInPolyTime.const ([] : List Bool) :
      ComputableInPolyTime (fun _ : ℕ × List Bool => ([] : List Bool))
        (encProd encUnary encBits) encBits).isPPTOn.isPPT

/-- Concrete test of `ComputesInTimeOn.keep_input` retaining `(n, word)` beside `coinInverter`. -/
example :
    ∃ c₀ c d : ℕ,
      ComputesInTimeOn (encProd encUnary encBits)
        (encProd (encProd encUnary encBits) encBits)
        (fun p => c₀ * ((encProd encUnary encBits p).length + 1) + c * (p.1 + p.2.length + 1) ^ d)
        (fun p => (fun preimage => (p, preimage)) <$> coinInverter p.1 p.2) := by
  obtain ⟨c₀, hkeep⟩ := ComputesInTimeOn.keep_input (input := encProd encUnary encBits)
  obtain ⟨c, d, hinv⟩ := coinInverter_time
  exact ⟨c₀, c, d, hkeep hinv.on⟩

/-- Concrete halting-time bound for `PRGToOneWay.test` on `dblGen` (`w ↦ w ++ w`). -/
example :
    ∃ c₀ d₀ c d : ℕ,
      let TA : ℕ → ℕ → ℕ := fun n m => c₀ * (n + m + 1) ^ d₀
      ComputesInTime encBool (fun n m => 2 * TA n m + c * (n + m + TA n m + 1) ^ d)
        (PRGToOneWay.test dblGen coinInverter) := by
  obtain ⟨c₀, d₀, hinv⟩ := coinInverter_time
  obtain ⟨c, d, htest⟩ := PRGToOneWay.exists_computesInTime_test dblGen_polyTime
  exact ⟨c₀, d₀, c, d, htest coinInverter (fun n m => c₀ * (n + m + 1) ^ d₀) hinv⟩

/-- Non-trivial (`< 1`) concrete instantiation of both
`PRGToOneWay.succWithin_inversionGame_of_reduction_within` (`1 / 4 < 1`) and
`PRGToOneWay.succWithin_inversionGame_of_injective_of_reduction_within` (`1 / 8 < 1`) at `n = 3`,
under the singleton resource admitting `coinInverter` (exact `ε_PRG = 0`). -/
example :
    Game.succProbability (ProbComp.eval (inversionGame dblGen coinInverter 3)) ≤ (1 / 4 : ℝ≥0) ∧
      Game.succProbability (ProbComp.eval (inversionGame dblGen coinInverter 3)) ≤
        (1 / 8 : ℝ≥0) := by
  have hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame dblGen adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun k => 2 * k) adversary n))
      (fun _ (_ : Unit) D => D = PRGToOneWay.test dblGen coinInverter)
      (fun _ _ => (0 : ℝ≥0)) := by
    rintro n _ _ rfl
    cases n with
    | zero =>
      have hreal : ProbComp.eval
          (prgRealGame dblGen (PRGToOneWay.test dblGen coinInverter) 0) = PMF.pure true := by
        simp [prgRealGame, PRGToOneWay.test, dblGen, coinInverter]
      have hideal : ProbComp.eval
          (prgIdealGame (fun k => 2 * k) (PRGToOneWay.test dblGen coinInverter) 0) =
          PMF.pure true := by
        simp [prgIdealGame, PRGToOneWay.test, dblGen, coinInverter]
      dsimp only
      rw [hreal, hideal, Game.advantage_self]
    | succ k =>
      have hlen_pos (w : List Bool) (hw : w.length = 2 * (k + 1)) : ([] == w) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [beq_iff_eq] at h
        subst h
        simp at hw
      have hreal : ProbComp.eval
          (prgRealGame dblGen (PRGToOneWay.test dblGen coinInverter) (k + 1)) =
          PMF.pure false := by
        simp only [prgRealGame, PRGToOneWay.test, dblGen, coinInverter, ProbComp.eval_bind,
          ProbComp.eval_pure, BitString.eval_sampleList, List.append_nil, pure_bind]
        have hsupp : ∀ s ∈ (BitString.uniformList (k + 1)).support,
            PMF.pure ([] == s ++ s) = PMF.pure false := fun s hs => by
          have hsl := BitString.length_of_mem_support_uniformList hs
          exact congrArg PMF.pure (hlen_pos (s ++ s) (by simp [hsl]; omega))
        rw [PMF.bind_congr_on_support _ _ _ hsupp, PMF.bind_const]
      have hideal : ProbComp.eval
          (prgIdealGame (fun m => 2 * m) (PRGToOneWay.test dblGen coinInverter) (k + 1)) =
          PMF.pure false := by
        simp only [prgIdealGame, PRGToOneWay.test, dblGen, coinInverter, ProbComp.eval_bind,
          ProbComp.eval_pure, BitString.eval_sampleList, List.append_nil, pure_bind]
        have hsupp : ∀ w ∈ (BitString.uniformList (2 * (k + 1))).support,
            PMF.pure ([] == w) = PMF.pure false := fun w hw =>
          congrArg PMF.pure (hlen_pos w (BitString.length_of_mem_support_uniformList hw))
        rw [PMF.bind_congr_on_support _ _ _ hsupp, PMF.bind_const]
      dsimp only
      rw [hreal, hideal, Game.advantage_self]
  have h1 := PRGToOneWay.succWithin_inversionGame_of_reduction_within
    (OWFWithin := fun _ (_ : Unit) A => A = coinInverter)
    dblGen_len (fun _ => le_rfl) hPRG (fun _ _ => ()) (fun _ _ _ h => h ▸ rfl)
    3 () coinInverter rfl
  have h2 := PRGToOneWay.succWithin_inversionGame_of_injective_of_reduction_within
    (OWFWithin := fun _ (_ : Unit) A => A = coinInverter)
    dblGen_len (fun _ _ h => by omega) (fun n => by omega)
    hPRG (fun _ _ => ()) (fun _ _ _ h => h ▸ rfl) 3 () coinInverter rfl
  norm_num at h1 h2
  exact ⟨h1, h2⟩

private def halfEqDist : Distinguisher := fun n w => pure (decide (w.take n = w.drop n))

private theorem halfEqDist_time :
    ∃ c d : ℕ, ComputesInTime encBool (fun n m => c * (n + m + 1) ^ d) halfEqDist :=
  computesInTime_of_isPPT
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd encUnary encBits)
        (ComputableInPolyTime.fst encUnary encBits))
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd encUnary encBits)
        (ComputableInPolyTime.fst encUnary encBits))).isPPTOn.isPPT

/-- PRG non-vacuity refutation for `dblGen` (`w ↦ w ++ w`): `halfEqDist` checks equality of the
two halves in polynomial time and achieves distinguishing advantage `1 / 2 > 1 / 4` at `n = 1`. -/
example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame dblGen adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => 2 * n) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => 2 * n)) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro hPRG
  obtain ⟨c, d, hT⟩ := halfEqDist_time
  have hreal : ProbComp.eval (prgRealGame dblGen halfEqDist 1) = PMF.pure true := by
    simp only [prgRealGame, halfEqDist, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    have hcongr : (BitString.uniformList 1).bind
        (fun seed => PMF.pure (decide ((dblGen seed).take 1 = (dblGen seed).drop 1))) =
        (BitString.uniformList 1).bind (fun _ => PMF.pure true) := by
      refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
      have hsLen := BitString.length_of_mem_support_uniformList hs
      simp [dblGen, List.take_left', List.drop_left', hsLen]
    rw [hcongr, PMF.bind_const]
  have hideal_false : ProbComp.eval (prgIdealGame (fun n => 2 * n) halfEqDist 1) false = 2⁻¹ := by
    simp only [prgIdealGame, halfEqDist, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, mul_one]
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      BitString.uniformList_bind_split 1 1 (fun x y => PMF.pure (decide (x = y)))]
    have hu1 : BitString.uniformList 1 =
        (PMF.uniformOfFintype Bool).map (fun bit => [bit]) := by
      rw [BitString.uniformList_succ 0, BitString.uniformList_zero]
      simp only [PMF.pure_map]
      exact PMF.bind_pure_comp (fun bit => [bit]) (PMF.uniformOfFintype Bool)
    rw [hu1]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [tsum_fintype]
    simp only [Fintype.sum_bool, tsum_fintype]
    norm_num
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hadv : Game.advantage
      (ProbComp.eval (prgRealGame dblGen halfEqDist 1))
      (ProbComp.eval (prgIdealGame (fun n => 2 * n) halfEqDist 1)) = (2⁻¹ : ℝ≥0) := by
    rw [hreal, Game.advantage_pure_true_left]
    simp only [Game.failProbability, hideal_false, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hbound := hPRG 1 (c * (1 + 2 * 1 + 1) ^ d) halfEqDist
    ⟨_, fun m hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp at hm; omega) d), hT⟩
  rw [hadv] at hbound
  have hR : ((2⁻¹ : ℝ≥0) : ℝ) ≤ ((1 / 4 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hbound
  norm_num at hR

/-- OWF non-vacuity refutation: the constant-output generator `fun _ => [false]` is trivially
inverted with probability `1` by `coinInverter` (`fun _ _ => pure []`), refuting `Game.SuccWithin`
at error `1 / 2`. -/
example :
    ¬ Game.SuccWithin
        (fun adversary n => ProbComp.eval (inversionGame (fun _ => [false]) adversary n))
        (Game.WithinTimeUpTo encBits (fun n => 2 * n)) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hOWF
  obtain ⟨c, d, hT⟩ := coinInverter_time
  have hsucc : Game.succProbability
      (ProbComp.eval (inversionGame (fun _ => [false]) coinInverter 1)) = 1 := by
    have heval : ProbComp.eval (inversionGame (fun _ => [false]) coinInverter 1) =
        PMF.pure true := by
      rw [show inversionGame (fun _ => [false]) coinInverter 1 =
        (BitString.sampleList 1 >>= fun _ => pure true) from rfl,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
    simp [heval, Game.succProbability]
  have hbound := hOWF 1 (c * (1 + 2 * 1 + 1) ^ d) coinInverter
    ⟨_, fun m hm => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp at hm; omega) d), hT⟩
  rw [hsucc] at hbound
  have hR : ((1 : ℝ≥0) : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hbound
  norm_num at hR

end Cslib.Crypto.ConcretePrgToOwf.Tests
