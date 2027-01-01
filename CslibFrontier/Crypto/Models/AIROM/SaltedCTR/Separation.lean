/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Bounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unsalted Multi-Block CTR Preprocessing Attack and Salted Separation

Zero-random-oracle-query, one-encryption-query lookup-table preprocessing attack breaking unsalted
(`Salt = Unit`) `L`-block CTR encryption over `BitString m` when `S >= |K| * |Nonce| * L * m`,
paired with a concrete numerical separation witness against `Salt = BitString 20`.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedCTRTableAdversary`: zero-RO-query, one-encryption-query adversary
  storing the full unsalted keystream table `H ((), k, iv, i)` in `|K| * |Nonce| * L * m <= S` bits.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedCTRTableAdversary`: zero online RO queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedCTRTableAdversary_realRand_ge`: IND$-CPA advantage at least
  `1 - |K| / 2 ^ (L * m)`.
* `Cslib.Crypto.AIROM.advantage_unsaltedCTRTableAdversary_lr_ge`: LR IND-CPA advantage at least
  `1 - (|K| - 1) / 2 ^ (L * m)` for `0 < L` and `0 < m`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_ctr_separation`: concrete separation on `K = BitString 2`,
  `Nonce = BitString 2`, `L = 2`, `m = 2`, `S = 64`, `q = 1`, `T = 0` (`>= 1 / 2` unsalted vs
  `< 1 / 4` salted with `Salt = BitString 20`, in both IND$-CPA and LR IND-CPA).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Full-Table Preprocessing Attack Against Unsalted CTR -/

private noncomputable def tableIndex {K Nonce : Type} [Fintype K] [Fintype Nonce]
    {L m S : ℕ} (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S)
    (k : K) (iv : Nonce) (i : Fin L) (j : Fin m) : Fin S :=
  ⟨(Fintype.equivFin (K × Nonce × Fin L × Fin m) (k, iv, i, j)).val,
    lt_of_lt_of_le (Fintype.equivFin _ _).isLt hS⟩

private noncomputable def tableAdvice {K Nonce : Type} [Fintype K] [Fintype Nonce]
    {L m S : ℕ} (H : Unit × K × Nonce × Fin L → BitString m) : BitString S :=
  fun t =>
    if h : t.val < Fintype.card (K × Nonce × Fin L × Fin m) then
      let p := (Fintype.equivFin (K × Nonce × Fin L × Fin m)).symm ⟨t.val, h⟩
      H ((), p.1, p.2.1, p.2.2.1) p.2.2.2
    else false

private noncomputable def readTable {K Nonce : Type} [Fintype K] [Fintype Nonce]
    {L m S : ℕ} (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S)
    (σ : BitString S) (k : K) (iv : Nonce) : Fin L → BitString m :=
  fun i j => σ (tableIndex hS k iv i j)

private theorem readTable_tableAdvice {K Nonce : Type} [Fintype K] [Fintype Nonce]
    {L m S : ℕ} (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S)
    (H : Unit × K × Nonce × Fin L → BitString m) (k : K) (iv : Nonce) :
    readTable hS (tableAdvice H) k iv = fun i => H ((), k, iv, i) := by
  funext i j
  dsimp only [readTable, tableAdvice, tableIndex]
  simp only [Fin.eta, Equiv.symm_apply_apply, (Fintype.equivFin _ _).isLt, ↓reduceDIte]

/-- Zero-RO-query, one-encryption-query lookup-table preprocessing adversary against unsalted
(`Salt = Unit`) `L`-block CTR mode using `|K| * |Nonce| * L * m <= S` advice bits. -/
public noncomputable def unsaltedCTRTableAdversary {K Nonce Req : Type}
    [Fintype K] [Fintype Nonce] {L m S : ℕ}
    (req : Req) (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S) :
    AIROMAdversary (Unit × K × Nonce × Fin L) (BitString m) S
      (Unit × Option (Unit × Nonce × (Fin L → BitString m))) ((Req × Unit) ⊕ Bool) where
  preprocess H := tableAdvice H
  online σ c := match c.2 with
    | none => pure (Sum.inl (req, ()))
    | some (_, (iv, ct)) =>
      pure (Sum.inr (decide (∃ k : K, ct = readTable hS σ k iv)))

/-- `unsaltedCTRTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCTRTableAdversary {K Nonce Req : Type}
    [Fintype K] [Fintype Nonce] {L m S : ℕ}
    (req : Req) (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S) :
    (unsaltedCTRTableAdversary (L := L) (m := m) req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedCTRTableAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_table_real_eq {K Nonce Req : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] {L m S : ℕ}
    (sel : Req → Fin L → BitString m) (req : Req)
    (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S)
    (hsel : sel req = 0) :
    (Game.succProbability (airomGame (fun B => do
      let a ← ProbOracleComp.sample ($ᵗ Unit)
      let k ← ProbOracleComp.sample ($ᵗ K)
      saltedCTRRealLoop sel a k B 1 none)
      (unsaltedCTRTableAdversary (L := L) (m := m) req hS)) : ℝ) = 1 := by
  have hrun (H : Unit × K × Nonce × Fin L → BitString m) :
      ProbComp.eval ((do
        let a ← ProbOracleComp.sample ($ᵗ Unit)
        let k ← ProbOracleComp.sample ($ᵗ K)
        saltedCTRRealLoop sel a k
          ((unsaltedCTRTableAdversary req hS).online (tableAdvice H)) 1 none).run
          fun x => pure (H x)) = PMF.pure true := by
    simp only [saltedCTRRealLoop, unsaltedCTRTableAdversary, run_bind, run_sample, run_pure,
      pure_bind, run_ctrPadQueries, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    have hhit (k : K) (iv : Nonce) :
        decide (∃ k' : K, (fun i : Fin L =>
          sel req i + ((List.finRange L).map fun j => H ((), k, iv, j)).getD i.val 0) =
          readTable hS (tableAdvice H) k' iv) = true := by
      refine decide_eq_true ⟨k, ?_⟩
      simp_rw [getD_map_finRange, hsel, Pi.zero_apply, zero_add, readTable_tableAdvice]
    simp_rw [hhit, PMF.bind_const]
  rw [Game.coe_succProbability, airomGame]
  have hbind : ((uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
      ProbComp.eval ((do
        let a ← ProbOracleComp.sample ($ᵗ Unit)
        let k ← ProbOracleComp.sample ($ᵗ K)
        saltedCTRRealLoop sel a k
          ((unsaltedCTRTableAdversary req hS).online
            ((unsaltedCTRTableAdversary req hS).preprocess H)) 1 none).run
        fun x => pure (H x))) = PMF.pure true := by
    refine (congrArg (PMF.bind _) (funext hrun)).trans (PMF.bind_const _ _)
  simp only [hbind, PMF.pure_apply_self, ENNReal.toReal_one]

private theorem prob_uniform_mem_table_le {K Nonce : Type}
    [Fintype K] [Fintype Nonce] {L m S : ℕ}
    (σ : BitString S) (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S) (iv : Nonce) :
    ((PMF.uniformOfFintype (Fin L → BitString m)).bind fun ct =>
      PMF.pure (decide (∃ k : K, ct = readTable hS σ k iv))) true ≤
      (Fintype.card K : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m)) := by
  classical
  have hcard : Fintype.card (Fin L → BitString m) = 2 ^ (L * m) := by
    simp only [Fintype.card_fun, BitString, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
      mul_comm]
  have hfilt : (Finset.univ.filter fun ct : Fin L → BitString m =>
      ∃ k : K, ct = readTable hS σ k iv).card ≤ Fintype.card K := by
    calc _ ≤ (Finset.univ.image fun k : K => readTable hS σ k iv).card :=
          Finset.card_le_card fun ct hct => by
            obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hct).2
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
      _ ≤ Fintype.card K := Finset.card_image_le
  have h1 : (PMF.uniformOfFintype (Fin L → BitString m)).bind
      (fun ct => PMF.pure (decide (∃ k : K, ct = readTable hS σ k iv))) true =
      (PMF.uniformOfFintype (Fin L → BitString m)).toOuterMeasure
        {ct | ∃ k : K, ct = readTable hS σ k iv} := by
    rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
    refine tsum_congr fun ct => ?_
    by_cases h : ∃ k : K, ct = readTable hS σ k iv <;> simp [h, PMF.pure_apply]
  rw [h1, Probability.PMF.toOuterMeasure_uniformOfFintype, hcard, div_eq_mul_inv]
  have hcast : ((Finset.univ.filter fun ct : Fin L → BitString m =>
      ∃ k : K, ct = readTable hS σ k iv).card : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞) := by
    exact_mod_cast hfilt
  have hmul : ((Finset.univ.filter fun ct : Fin L → BitString m =>
      ∃ k : K, ct = readTable hS σ k iv).card : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ (L * m))⁻¹) ≤
      (Fintype.card K : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ (L * m))⁻¹) := by gcongr
  simpa only [Set.mem_ofPred_eq, Nat.cast_pow, Nat.cast_ofNat] using hmul

/-- **Unsalted IND$-CPA Attack Lower Bound.** With `|K| * |Nonce| * L * m <= S` advice bits,
`unsaltedCTRTableAdversary` achieves IND$-CPA advantage at least `1 - |K| / 2 ^ (L * m)`. -/
public theorem advantage_unsaltedCTRTableAdversary_realRand_ge {K Nonce : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] {L m S : ℕ}
    (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S) :
    1 - (Fintype.card K : ℝ) / (2 : ℝ) ^ (L * m) ≤
      (Game.advantage
        (saltedCTRRealGame (Salt := Unit) 1
          (unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m) 0 hS))
        (saltedCTRRandGame (Salt := Unit) 1
          (unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m) 0 hS)) : ℝ) := by
  let A := unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m)
    (0 : Fin L → BitString m) hS
  have hreal : (Game.succProbability (saltedCTRRealGame (Salt := Unit) 1 A) : ℝ) = 1 := by
    dsimp only [saltedCTRRealGame, saltedCTRRealExp]
    exact succProb_table_real_eq id 0 hS rfl
  have hrand : (Game.succProbability (saltedCTRRandGame (Salt := Unit) 1 A) : ℝ) ≤
      (Fintype.card K : ℝ) / (2 : ℝ) ^ (L * m) := by
    rw [Game.coe_succProbability, saltedCTRRandGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Probability.PMF.sum_mul_le _ _ _ fun H => ?_
    have hstep (iv : Nonce) : ((PMF.uniformOfFintype (Fin L → BitString m)).bind fun ct =>
        PMF.pure (decide (∃ k : K, ct = readTable hS (tableAdvice H) k iv))) true ≤
        (Fintype.card K : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m)) :=
      prob_uniform_mem_table_le (tableAdvice H) hS iv
    have hH : ProbComp.eval ((saltedCTRRandExp 1 (A.online (A.preprocess H))).run
        fun x => pure (H x)) true ≤ (Fintype.card K : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m)) := by
      simp only [saltedCTRRandExp, saltedCTRRandLoop, A, unsaltedCTRTableAdversary, run_bind,
        run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure]
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_unique, PUnit.default_eq_unit,
        PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
        PMF.bind_apply]
      refine (tsum_le_tsum
        (g := fun iv => (PMF.uniformOfFintype Nonce) iv *
          ((Fintype.card K : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m))))
        fun iv => by dsimp only; gcongr; exact hstep iv).trans_eq ?_
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have htop : (Fintype.card K : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
    simpa [ENNReal.toReal_div, ENNReal.toReal_pow] using ENNReal.toReal_mono htop hH
  rw [Game.coe_advantage, hreal]
  linarith [le_abs_self (1 - (Game.succProbability (saltedCTRRandGame 1 A) : ℝ))]

private theorem prob_pair_xor_eq {K Nonce : Type}
    [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce] {L m : ℕ}
    (iv : Nonce) {k₁ k₂ : K} (hne : k₁ ≠ k₂) (ms : Fin L → BitString m) :
    ((uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
      PMF.pure (decide ((fun i => ms i + H ((), k₁, iv, i)) = fun i => H ((), k₂, iv, i)))) true =
      ((2 : ℝ≥0∞) ^ (L * m))⁻¹ := by
  let e : (Unit × K × Nonce × Fin L → BitString m) ≃ (Unit × K × Nonce → (Fin L → BitString m)) :=
    ⟨fun H t i => H (t.1, t.2.1, t.2.2, i), fun H' x => H' (x.1, x.2.1, x.2.2.1) x.2.2.2,
      fun _ => rfl, fun _ => rfl⟩
  have hpush : (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).map e =
      PMF.uniformOfFintype (Unit × K × Nonce → (Fin L → BitString m)) :=
    Probability.PMF.uniformOfFintype_map_equiv e
  have hne' : ((), k₁, iv) ≠ ((), k₂, iv) := fun h => hne (by simpa using h)
  have hcard : Fintype.card (Fin L → BitString m) = 2 ^ (L * m) := by
    simp only [Fintype.card_fun, BitString, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
      mul_comm]
  rw [show (fun H : Unit × K × Nonce × Fin L → BitString m =>
      PMF.pure (decide ((fun i => ms i + H ((), k₁, iv, i)) = fun i => H ((), k₂, iv, i)))) =
      (fun H' => PMF.pure (decide ((ms + H' ((), k₁, iv)) = H' ((), k₂, iv)))) ∘ e from rfl,
    ← PMF.bind_map, hpush,
    Probability.PMF.bind_uniformOfFintype_pi_pair hne'
      (fun x y => PMF.pure (decide (ms + x = y)))]
  simp only [PMF.bind_apply, tsum_fintype]
  have hinner (x : Fin L → BitString m) :
      (∑ y : Fin L → BitString m, PMF.uniformOfFintype (Fin L → BitString m) y *
        PMF.pure (decide (ms + x = y)) true) = (Fintype.card (Fin L → BitString m) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single (ms + x)]
    · simp [PMF.uniformOfFintype_apply]
    · intro y _ hy
      simp [PMF.pure_apply, hy.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [← Finset.sum_mul, show (∑ x : Fin L → BitString m,
      PMF.uniformOfFintype (Fin L → BitString m) x) = 1 by
    simpa [tsum_fintype] using (PMF.uniformOfFintype (Fin L → BitString m)).tsum_coe, one_mul,
    hcard, Nat.cast_pow, Nat.cast_ofNat]

private theorem prob_exists_pair_xor_le {K Nonce : Type}
    [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce] {L m : ℕ}
    {ms1 : Fin L → BitString m} (hms1_ne : ms1 ≠ 0) (k1 : K) (iv : Nonce) :
    ((uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
      PMF.pure (decide (∃ k2 : K,
        (fun i => ms1 i + H ((), k1, iv, i)) = fun i => H ((), k2, iv, i)))) true ≤
      ((Fintype.card K - 1 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m)) := by
  have hsub : ((uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
      PMF.pure (decide (∃ k2 : K,
        (fun i => ms1 i + H ((), k1, iv, i)) = fun i => H ((), k2, iv, i)))) true ≤
      ∑ k2 ∈ Finset.univ.erase k1,
        ((uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
          PMF.pure (decide ((fun i => ms1 i + H ((), k1, iv, i)) =
            fun i => H ((), k2, iv, i)))) true := by
    simp only [PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun H _ => ?_
    by_cases hex : ∃ k2 : K,
        (fun i => ms1 i + H ((), k1, iv, i)) = fun i => H ((), k2, iv, i)
    · have ⟨k2, hk2⟩ := hex
      have hne : k2 ≠ k1 := fun heq => by
        subst heq
        exact hms1_ne (add_right_cancel (hk2.trans (zero_add _).symm))
      have h1 : (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)) H *
          PMF.pure (decide (∃ k2', (fun i => ms1 i + H ((), k1, iv, i)) =
            fun i => H ((), k2', iv, i))) true =
          (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)) H := by
        simp [PMF.pure_apply, hex]
      have h2 : (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)) H *
          PMF.pure (decide ((fun i => ms1 i + H ((), k1, iv, i)) =
            fun i => H ((), k2, iv, i))) true =
          (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)) H := by
        simp [PMF.pure_apply, hk2]
      rw [h1]
      exact h2.symm.trans_le (Finset.single_le_sum
        (f := fun k' => (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)) H *
          PMF.pure (decide ((fun i => ms1 i + H ((), k1, iv, i)) =
            fun i => H ((), k', iv, i))) true)
        (fun _ _ => by positivity) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k2⟩))
    · simp [PMF.pure_apply, hex]
  refine hsub.trans_eq ?_
  calc _ = ∑ _k2 ∈ Finset.univ.erase k1, ((2 : ℝ≥0∞) ^ (L * m))⁻¹ :=
        Finset.sum_congr rfl fun k2 hk2 =>
          prob_pair_xor_eq iv (Finset.ne_of_mem_erase hk2).symm ms1
    _ = ((Finset.univ.erase k1).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (L * m))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card K - 1 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m)) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k1), Finset.card_univ, div_eq_mul_inv]

private theorem succProb_table_lr_right_le {K Nonce : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] {L m S : ℕ}
    (hL : 0 < L) (hm : 0 < m) (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S) :
    let ms1 : Fin L → BitString m := fun _ _ => true
    let A := unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m)
      ((0 : Fin L → BitString m), ms1) hS
    (Game.succProbability (saltedCTRLRGame (Salt := Unit) 1 true A) : ℝ) ≤
      ((Fintype.card K - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L * m) := by
  intro ms1 A
  have hms1_ne : ms1 ≠ 0 := fun h => by
    have := congrFun (congrFun h ⟨0, hL⟩) ⟨0, hm⟩
    simp [ms1] at this
  have hswap : saltedCTRLRGame (Salt := Unit) 1 true A =
      (PMF.uniformOfFintype K).bind fun k1 => (PMF.uniformOfFintype Nonce).bind fun iv =>
        (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
          PMF.pure (decide (∃ k2 : K,
            (fun i => ms1 i + H ((), k1, iv, i)) = fun i => H ((), k2, iv, i))) := by
    simp only [saltedCTRLRGame, airomGame, saltedCTRLRExp, saltedCTRRealLoop, A,
      unsaltedCTRTableAdversary, run_bind, run_sample, run_pure, pure_bind, run_ctrPadQueries,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, ↓reduceIte,
      Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    simp_rw [getD_map_finRange, readTable_tableAdvice]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun k1 => PMF.bind_comm ..)
  rw [Game.coe_succProbability, hswap]
  set bound : ℝ≥0∞ := ((Fintype.card K - 1 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (L * m))
  have hbd : ((PMF.uniformOfFintype K).bind fun k1 => (PMF.uniformOfFintype Nonce).bind fun iv =>
      (uniformOracle (Unit × K × Nonce × Fin L) (BitString m)).bind fun H =>
        PMF.pure (decide (∃ k2 : K,
          (fun i => ms1 i + H ((), k1, iv, i)) = fun i => H ((), k2, iv, i)))) true ≤ bound := by
    rw [PMF.bind_apply]
    refine (tsum_le_tsum (g := fun k1 => (PMF.uniformOfFintype K) k1 * bound) fun k1 => by
      dsimp only
      gcongr
      rw [PMF.bind_apply]
      exact (tsum_le_tsum (g := fun iv => (PMF.uniformOfFintype Nonce) iv * bound) fun iv => by
        dsimp only
        gcongr
        exact prob_exists_pair_xor_le hms1_ne k1 iv).trans_eq
        (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have htop : bound ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have hr := ENNReal.toReal_mono htop hbd
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hr
  exact hr

/-- **Unsalted Left-vs-Right IND-CPA Attack Lower Bound.** For `0 < L` and `0 < m`,
`unsaltedCTRTableAdversary` achieves LR advantage at least `1 - (|K| - 1) / 2 ^ (L * m)`. -/
public theorem advantage_unsaltedCTRTableAdversary_lr_ge {K Nonce : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce] {L m S : ℕ}
    (hL : 0 < L) (hm : 0 < m) (hS : Fintype.card (K × Nonce × Fin L × Fin m) ≤ S) :
    1 - ((Fintype.card K - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L * m) ≤
      (Game.advantage
        (saltedCTRLRGame (Salt := Unit) 1 false
          (unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m)
            (0, fun _ _ => true) hS))
        (saltedCTRLRGame (Salt := Unit) 1 true
          (unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m)
            (0, fun _ _ => true) hS)) : ℝ) := by
  let ms1 : Fin L → BitString m := fun _ _ => true
  let A := unsaltedCTRTableAdversary (K := K) (Nonce := Nonce) (L := L) (m := m)
    ((0 : Fin L → BitString m), ms1) hS
  have hleft : (Game.succProbability (saltedCTRLRGame (Salt := Unit) 1 false A) : ℝ) = 1 := by
    have heq : saltedCTRLRGame (Salt := Unit) 1 false A =
        airomGame (fun B => do
          let a ← ProbOracleComp.sample ($ᵗ Unit)
          let k ← ProbOracleComp.sample ($ᵗ K)
          saltedCTRRealLoop (fun p : (Fin L → BitString m) × (Fin L → BitString m) => p.1)
            a k B 1 none) A := by
      rw [saltedCTRLRGame]
      rfl
    rw [heq]
    exact succProb_table_real_eq (K := K) (Nonce := Nonce)
      (fun p : (Fin L → BitString m) × (Fin L → BitString m) => p.1)
      ((0 : Fin L → BitString m), ms1) hS rfl
  have hright := succProb_table_lr_right_le hL hm hS
  rw [Game.coe_advantage, hleft]
  linarith [le_abs_self (1 - (Game.succProbability (saltedCTRLRGame 1 true A) : ℝ))]

/-! ### Concrete Numerical Separation Witness -/

private theorem salted_ctr_sep_lt_quarter {adv : ℝ}
    (h : adv ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) *
      (Fintype.card (BitString 2) : ℝ)) +
      2 * (1 - Real.exp (-(Real.log 2 * ((64 : ℝ) + 4) * (2 : ℝ) / (4096 : ℝ)))) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
  have hKey : Fintype.card (BitString 2) = 4 := by simp [BitString]
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((64 : ℝ) + 4) * (2 : ℝ) / (4096 : ℝ)))
  have hlog := Real.log_two_lt_one.le
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [Real.rpow_neg zero_le_two]; norm_num
  rw [hSalt, hKey, h2pow] at h
  linarith

/-- **Salted vs. Unsalted Multi-Block CTR Separation Witness.** On `K = BitString 2`,
`Nonce = BitString 2`, `L = 2`, `m = 2`, `S = 64`, `q = 1`, and `T = 0`:
unsalted CTR (`Salt = Unit`) is broken with advantage at least `1 / 2` in both IND$-CPA (`>= 3/4`)
and LR IND-CPA (`>= 13/16`), while every `(64, 0)`-`AI-ROM` adversary against
`Salt = BitString 20` achieves advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_ctr_separation :
    (∃ (hS : Fintype.card (BitString 2 × BitString 2 × Fin 2 × Fin 2) ≤ 64),
      (unsaltedCTRTableAdversary (K := BitString 2) (Nonce := BitString 2)
        (Req := Fin 2 → BitString 2) (L := 2) (m := 2) 0 hS).IsQueryBounded 0 ∧
      1 / 2 ≤ (Game.advantage
        (saltedCTRRealGame (Salt := Unit) 1
          (unsaltedCTRTableAdversary (K := BitString 2) (Nonce := BitString 2)
            (L := 2) (m := 2) 0 hS))
        (saltedCTRRandGame (Salt := Unit) 1
          (unsaltedCTRTableAdversary (K := BitString 2) (Nonce := BitString 2)
            (L := 2) (m := 2) 0 hS)) : ℝ) ∧
      1 / 2 ≤ (Game.advantage
        (saltedCTRLRGame (Salt := Unit) 1 false
          (unsaltedCTRTableAdversary (K := BitString 2) (Nonce := BitString 2)
            (L := 2) (m := 2) (0, fun _ _ => true) hS))
        (saltedCTRLRGame (Salt := Unit) 1 true
          (unsaltedCTRTableAdversary (K := BitString 2) (Nonce := BitString 2)
            (L := 2) (m := 2) (0, fun _ _ => true) hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 20 × BitString 2 × BitString 2 × Fin 2) (BitString 2) 64
        (BitString 20 × Option (State × BitString 2 × (Fin 2 → BitString 2)))
        (((Fin 2 → BitString 2) × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCTRRealGame 1 A) (saltedCTRRandGame 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 20 × BitString 2 × BitString 2 × Fin 2) (BitString 2) 64
        (BitString 20 × Option (State × BitString 2 × (Fin 2 → BitString 2)))
        ((((Fin 2 → BitString 2) × (Fin 2 → BitString 2)) × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCTRLRGame 1 false A) (saltedCTRLRGame 1 true A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (BitString 2 × BitString 2 × Fin 2 × Fin 2) ≤ 64 := by simp [BitString]
  refine ⟨⟨hS, isQueryBounded_unsaltedCTRTableAdversary _ hS, ?_, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedCTRTableAdversary_realRand_ge hS
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    linarith
  · have h := advantage_unsaltedCTRTableAdversary_lr_ge (by decide) (by decide) hS
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    linarith
  · intro State A hA
    have h := airom_saltedCTRRealRand_le (q := 1) (P := 4096) A hA (by norm_num)
      (slack := 4) (by norm_num)
    rw [show Nat.choose 1 2 = 0 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, zero_add, Nat.cast_zero, zero_div, add_zero, one_mul] at h
    exact salted_ctr_sep_lt_quarter (by simpa only [mul_one] using h)
  · intro State A hA
    have h := airom_saltedCTRLR_le (q := 1) (P := 4096) A hA (by norm_num)
      (slack := 4) (by norm_num)
    rw [show Nat.choose 1 2 = 0 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, zero_add, Nat.cast_zero, zero_div, add_zero, one_mul] at h
    exact salted_ctr_sep_lt_quarter (by simpa only [mul_one] using h)

end Cslib.Crypto.AIROM
