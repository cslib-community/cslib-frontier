/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.Extraction
public import CslibFrontier.Crypto.Computational.Kilian.Knowledge
public import CslibFrontier.Crypto.Computational.Kilian.Soundness
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete rewinding, extraction amplification, and soundness bounds for Kilian's protocol

Packages the finite rewinding (`Extraction`), independent amplification (`Knowledge`), raw-verifier
decoding (`RawVerifier`), and interactive soundness (`Soundness`) bounds into calibrated
`kilianRewindAttempts`, `Game.SuccWithin` extraction amplification (`kilianExtractionFailGame`),
and the tight `(1 / 2) ^ n` `constLeafKilianProver` witness (`equivVerifier`).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib Complexity Probability
open scoped NNReal ENNReal

/-! ### Calibrated finite rewinding and amplified extraction failure -/

/-- Explicit rewinding repetition count per key reducing finite rewinding slack to `(p + 1)⁻¹` and
tail-cut error to `2 ^ (-κ)` when `2 ^ V.coins cm.stmt ≤ 2 ^ mBits`. -/
def kilianRewindAttempts (p n κ mBits : ℕ) : ℕ :=
  (n * (p + 1) + 1) * (κ + mBits)

/-- Amplification round count driving extraction failure below `(1 / 2) ^ r` once single-run
extraction succeeds with probability at least `(q + 1)⁻¹`. -/
def kilianAmplifyRounds (q r : ℕ) : ℕ :=
  (q + 1) * r

private theorem one_sub_inv_pow_le_half {a : ℕ} (ha : 1 ≤ a) :
    (1 - (a : ℝ)⁻¹) ^ a ≤ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp
  · have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
    have hbern := one_add_mul_le_pow (a := ((a - 1 : ℕ) : ℝ)⁻¹)
      (by linarith [inv_nonneg.mpr ha1_pos.le]) a
    have h2le : (2 : ℝ) ≤ (1 + ((a - 1 : ℕ) : ℝ)⁻¹) ^ a := by
      have : (1 : ℝ) ≤ (a : ℝ) * ((a - 1 : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div ha1_pos]
        exact_mod_cast (by omega : a - 1 ≤ a)
      linarith
    have hbase : 1 - (a : ℝ)⁻¹ = (1 + ((a - 1 : ℕ) : ℝ)⁻¹)⁻¹ := by
      rw [ha_sub]
      field_simp [show (a : ℝ) ≠ 0 by positivity, show (a : ℝ) - 1 ≠ 0 by linarith [ha1_pos]]
      ring
    rw [hbase, inv_pow]
    calc ((1 + ((a - 1 : ℕ) : ℝ)⁻¹) ^ a)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) h2le
      _ = 1 / 2 := (one_div 2).symm

/-- **Calibrated finite rewinding bound (structured provers)**: setting `T = kilianRewindAttempts`
with `1 ≤ n` and `M ≤ 2 ^ mBits` bounds `kilianAcceptGame` by `((num : ℝ) / den) ^ n + (p + 1)⁻¹ +
2 ^ (-κ)` plus the extractor's binding and fractional-extraction probabilities. -/
theorem succProbability_kilianAcceptGame_le_calibrated {α : Type}
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianProver α}
    (p num den n M κ mBits : ℕ) (hden : 0 < den) (hn : 1 ≤ n) (hMbits : M ≤ 2 ^ mBits)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      2 ^ V.coins cm.stmt ≤ M) :
    (ProbComp.eval (kilianAcceptGame H V P n) true).toReal ≤
      ((num : ℝ) / den) ^ n + (p + 1 : ℝ)⁻¹ + (1 / 2 : ℝ) ^ κ +
        (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P (fun _ => kilianRewindAttempts p n κ mBits))
          n) true).toReal +
        (ProbComp.eval (kilianExtractionFracGame H V P (fun _ => kilianRewindAttempts p n κ mBits)
          num den n) true).toReal := by
  let θ : ℝ := ((n * (p + 1) + 1 : ℕ) : ℝ)⁻¹
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n * (p + 1) + 1))
  have hbase := succProbability_kilianAcceptGame_le_extracted
    (H := H) (V := V) (P := P) (fun _ => kilianRewindAttempts p n κ mBits) num den n M
    (θ := θ) hden hθ0 hθ1 hM
  have hnθ : (n : ℝ) * θ ≤ (p + 1 : ℝ)⁻¹ := by
    rw [show θ = ((n * (p + 1) + 1 : ℕ) : ℝ)⁻¹ from rfl, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (n : ℝ) * ((p : ℝ) + 1) ≤ (n * (p + 1) + 1 : ℕ) := by
      exact_mod_cast (by omega : n * (p + 1) ≤ n * (p + 1) + 1)
    linarith
  have hMtail : (M : ℝ) * (1 - θ) ^ kilianRewindAttempts p n κ mBits ≤ (1 / 2 : ℝ) ^ κ := by
    have hpow := pow_le_pow_left₀ (a := (1 - θ) ^ (n * (p + 1) + 1)) (b := (1 / 2 : ℝ))
      (by positivity) (one_sub_inv_pow_le_half (by omega : 1 ≤ n * (p + 1) + 1)) (κ + mBits)
    rw [← pow_mul] at hpow
    calc (M : ℝ) * (1 - θ) ^ kilianRewindAttempts p n κ mBits
        ≤ (2 : ℝ) ^ mBits * ((1 / 2 : ℝ) ^ (κ + mBits)) :=
          mul_le_mul (by exact_mod_cast hMbits) hpow (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ κ := by
          simp only [one_div, inv_pow, pow_add]
          rw [mul_left_comm, mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ mBits) ≠ 0), mul_one]
  linarith

/-- **Calibrated finite rewinding bound (raw provers)**: lifts
`succProbability_kilianAcceptGame_le_calibrated` to `kilianRawAcceptGame`. -/
theorem succProbability_kilianRawAcceptGame_le_calibrated {α : Type}
    {H : List Bool → List Bool → List Bool} {V : PCPVerifier α} {P : KilianRawProver α}
    (p num den n M κ mBits : ℕ) (hden : 0 < den) (hn : 1 ≤ n) (hMbits : M ≤ 2 ^ mBits)
    (hM : ∀ k : List Bool, k.length = n → ∀ cm ∈ (ProbComp.eval (P.commit n k)).support,
      2 ^ V.coins cm.stmt ≤ M) :
    (ProbComp.eval (kilianRawAcceptGame H V P n) true).toReal ≤
      ((num : ℝ) / den) ^ n + (p + 1 : ℝ)⁻¹ + (1 / 2 : ℝ) ^ κ +
        (ProbComp.eval (merkleBindingGame H (fun _ leaf => leaf.length == 1)
          (kilianExtractorBindingAdversary H V P.toKilianProver
            (fun _ => kilianRewindAttempts p n κ mBits)) n) true).toReal +
        (ProbComp.eval (kilianExtractionFracGame H V P.toKilianProver
          (fun _ => kilianRewindAttempts p n κ mBits) num den n) true).toReal := by
  have hM' : ∀ k : List Bool, k.length = n →
      ∀ cm ∈ (ProbComp.eval (P.toKilianProver.commit n k)).support, 2 ^ V.coins cm.stmt ≤ M := by
    intro k hk cm hcm
    simp only [KilianRawProver.toKilianProver, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcm
    obtain ⟨cm₀, hcm₀, rfl⟩ := hcm
    exact hM k hk cm₀ hcm₀
  have hraw : (ProbComp.eval (kilianRawAcceptGame H V P n) true).toReal ≤
      (ProbComp.eval (kilianAcceptGame H V P.toKilianProver n) true).toReal := by
    have hle := succProbability_kilianRawAcceptGame_le H V P n
    simpa only [Game.succProbability, ← ENNReal.coe_toNNReal_eq_toReal] using
      NNReal.coe_le_coe.mpr hle
  exact hraw.trans (succProbability_kilianAcceptGame_le_calibrated
    p num den n M κ mBits hden hn hMbits hM')

/-- Failure event game for `kilianAmplifiedExtractionGame`. -/
noncomputable def kilianExtractionFailGame {α : Type}
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (T R : ℕ → ℕ) (num den : ℕ) (P : ℕ → KilianProver α) (n : ℕ) : Game :=
  (ProbComp.eval (kilianAmplifiedExtractionGame H V (P n) T R num den n)).map Bool.not

/-- **Amplified table-extraction `Game.SuccWithin` bound**: whenever single-run extraction succeeds
with probability at least `(q n + 1)⁻¹`, running `kilianAmplifyRounds (q n) (r n)` rounds pushes
extraction failure below `(1 / 2) ^ r n`. -/
theorem succWithin_kilianExtractionFailGame {α : Type}
    (H : List Bool → List Bool → List Bool) (V : PCPVerifier α)
    (T q r : ℕ → ℕ) (num den : ℕ) :
    Game.SuccWithin
      (kilianExtractionFailGame H V T (fun n => kilianAmplifyRounds (q n) (r n)) num den)
      (fun n (_ : Unit) P => ((q n + 1 : ℕ) : ℝ≥0)⁻¹ ≤
        Game.succProbability (ProbComp.eval (kilianExtractionFracGame H V (P n) T num den n)))
      (fun n (_ : Unit) => (1 / 2 : ℝ≥0) ^ r n) := by
  intro n _ P hsucc
  have hnot : (Game.succProbability
      (kilianExtractionFailGame H V T (fun n => kilianAmplifyRounds (q n) (r n)) num den P n) :
        ℝ) =
      1 - (Game.succProbability (ProbComp.eval
        (kilianAmplifiedExtractionGame H V (P n) T (fun n => kilianAmplifyRounds (q n) (r n))
          num den n)) : ℝ) := by
    rw [kilianExtractionFailGame, Game.succProbability, Game.succProbability,
      ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal, PMF.map_apply, tsum_bool]
    simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [Cslib.Probability.PMF.toReal_true_eq_one_sub]
    ring
  have hfail := failProbability_kilianAmplifiedExtractionGame H V (P n) T
    (fun n => kilianAmplifyRounds (q n) (r n)) num den n
  have h1sub : 1 - (Game.succProbability (ProbComp.eval
      (kilianExtractionFracGame H V (P n) T num den n)) : ℝ) ≤ 1 - ((q n + 1 : ℕ) : ℝ)⁻¹ :=
    sub_le_sub_left (by exact_mod_cast hsucc) 1
  have hnonneg : 0 ≤ 1 - (Game.succProbability (ProbComp.eval
      (kilianExtractionFracGame H V (P n) T num den n)) : ℝ) := by
    have : (Game.succProbability (ProbComp.eval
        (kilianExtractionFracGame H V (P n) T num den n)) : ℝ) ≤ 1 := by
      rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    linarith
  have hpow : (1 - (Game.succProbability (ProbComp.eval
      (kilianExtractionFracGame H V (P n) T num den n)) : ℝ)) ^ kilianAmplifyRounds (q n) (r n) ≤
      (1 / 2 : ℝ) ^ r n := by
    have h1 : ((q n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
    calc _ ≤ (1 - ((q n + 1 : ℕ) : ℝ)⁻¹) ^ ((q n + 1) * r n) := pow_le_pow_left₀ hnonneg h1sub _
      _ = ((1 - ((q n + 1 : ℕ) : ℝ)⁻¹) ^ (q n + 1)) ^ r n := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ r n := pow_le_pow_left₀
          (pow_nonneg (sub_nonneg.mpr h1) _) (one_sub_inv_pow_le_half (Nat.succ_pos _)) _
  exact_mod_cast hnot ▸ hfail ▸ hpow

/-! ### Tight `(1 / 2) ^ n` soundness witness -/

/-- 1-coin 1-query PCP verifier over `Bool` accepting iff the opened leaf equals `ρ[0]!`:
every fixed proof agrees with at most one of `[false], [true]`, giving soundness error `1 / 2`. -/
def equivVerifier : PCPVerifier Bool where
  coins _ := 1
  queries _ := [0]
  verdict := fun ⟨⟨_, ρ⟩, ans⟩ => decide (ans = ρ)

/-- `equivVerifier` has PCP soundness error `1 / 2` outside `{false}`. -/
theorem equivVerifier_sound :
    ∀ x ∉ ({false} : Set Bool), ∀ π : List Bool,
      2 * acceptCount (fun y => equivVerifier.accepts y.1 π y.2) x (equivVerifier.coins x) ≤
        2 ^ equivVerifier.coins x := by
  intro x hx π
  have hx' : x = true := by cases x <;> simp_all
  subst hx'
  have hcard : acceptCount (fun y => equivVerifier.accepts y.1 π y.2) true 1 ≤ 1 := by
    unfold acceptCount equivVerifier PCPVerifier.accepts PCPVerifier.answers
    simp only [List.map_singleton, decide_eq_true_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha0 : a 0 = π.getD 0 false := by simpa using congrArg List.head? ha.symm
    have hb0 : b 0 = π.getD 0 false := by simpa using congrArg List.head? hb.symm
    exact funext fun i => by rw [Fin.eq_zero i, ha0, hb0]
  simpa [equivVerifier] using Nat.mul_le_mul_left 2 hcard

/-- Honest single-bit commitment prover for `equivVerifier`: commits to table `[b]` under
`kilianCommit H equivVerifier k true [b]` and opens honestly, testing `(1 / 2) ^ n` soundness. -/
def constLeafKilianProver (H : List Bool → List Bool → List Bool) (b : Bool) :
    KilianProver Bool where
  commit _ k := pure { stmt := true, root := kilianCommit H equivVerifier k true [b], state := k }
  answer _ state ρs := pure (kilianRespond H equivVerifier state true [b] ρs)

private theorem eval_sampleList_one_true :
    (ProbComp.eval (BitString.sampleList 1)) [true] = (1 / 2 : ℝ≥0∞) := by
  rw [BitString.eval_sampleList, BitString.uniformList_succ, BitString.uniformList_zero]
  simp only [PMF.pure_map, PMF.bind_apply, tsum_bool, PMF.pure_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  norm_num

private theorem eval_kilianChallenges_equiv_allTrue (n : ℕ) :
    (ProbComp.eval (kilianChallenges equivVerifier n true)) (List.replicate n [true]) =
      (1 / 2 : ℝ≥0∞) ^ n := by
  induction n with
  | zero => simp [kilianChallenges, OracleComp.replicate]
  | succ k ih =>
    rw [show kilianChallenges equivVerifier (k + 1) true =
        (BitString.sampleList 1 >>= fun first =>
          List.cons first <$> kilianChallenges equivVerifier k true) from by
        simpa [kilianChallenges, equivVerifier] using
          OracleComp.replicate_succ k (BitString.sampleList 1),
      ProbComp.eval_bind]
    simp only [ProbComp.eval_map]
    rw [PMF.bind_apply]
    have hinner : ∀ x : List Bool,
        (PMF.map (List.cons x) (ProbComp.eval (kilianChallenges equivVerifier k true)))
            ([true] :: List.replicate k [true]) =
          if x = [true] then
            (ProbComp.eval (kilianChallenges equivVerifier k true)) (List.replicate k [true])
          else 0 := fun x => by
      rw [PMF.map_apply, tsum_eq_single (List.replicate k [true])]
      · by_cases hx : x = [true]
        · subst hx
          simp
        · simp [hx, Ne.symm hx]
      · intro b hb
        by_cases hcons : [true] :: List.replicate k [true] = x :: b
        · exact absurd (List.cons.inj hcons).2.symm hb
        · simp [hcons]
    rw [List.replicate_succ,
      tsum_congr fun x => congrArg ((ProbComp.eval (BitString.sampleList 1)) x * ·) (hinner x),
      tsum_eq_single [true] (fun x hx => by simp [hx])]
    simp only [↓reduceIte, eval_sampleList_one_true, ih, pow_succ']

private theorem kilianVerify_constLeaf_eq {H : List Bool → List Bool → List Bool}
    (hlen : ∀ k y, (H k y).length = k.length) {k : List Bool} {n : ℕ} {ρs : List (List Bool)}
    (hρs_len : ρs.length = n)
    (hρs_mem : ∀ ρ ∈ ρs, ρ ∈ (ProbComp.eval (BitString.sampleList 1)).support) :
    kilianVerify H equivVerifier k true (kilianCommit H equivVerifier k true [true]) ρs
        (kilianRespond H equivVerifier k true [true] ρs) =
      decide (ρs = List.replicate n [true]) := by
  have hsingle : ∀ ρ ∈ (ProbComp.eval (BitString.sampleList 1)).support,
      kilianCheck H equivVerifier k true (kilianCommit H equivVerifier k true [true]) ρ
        (kilianOpen H equivVerifier k true [true] ρ) = decide (ρ = [true]) := by
    intro ρ hρ
    have hlen1 :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hρ)
    cases ρ with
    | nil => simp at hlen1
    | cons b tl =>
      cases tl with
      | nil =>
        have hpos0 : kilianPosition equivVerifier true 0 = 0 := by
          simp [kilianPosition, equivVerifier, Complexity.PCPVerifier.queryTable,
            BitString.enumList]
        cases b
        · unfold kilianCheck kilianOpen
          simp only [show equivVerifier.queries (true, [false]) = [0] from rfl, hpos0,
            List.map_cons, List.map_nil, List.length_cons, List.length_nil, beq_self_eq_true,
            Bool.true_and, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
            Bool.and_true]
          simp [kilianTable, equivVerifier, Complexity.PCPVerifier.queryTable, BitString.enumList]
        · have hpos := kilianPosition_lt (V := equivVerifier) (x := true) (ρ := [true]) (a := 0)
            (by simp [equivVerifier]) (by simp [equivVerifier])
          have hmv := merkleVerify_merklePath_of_clog_eq (hlen k)
            (leaves := kilianLeaves (kilianTable equivVerifier true [true]))
            (d := kilianDepth equivVerifier true)
            (by simp [kilianDepth, kilianLeaves, kilianTable]) hpos
          rw [show (kilianLeaves (kilianTable equivVerifier true [true])).getD
              (kilianPosition equivVerifier true 0) [] =
              [(kilianTable equivVerifier true [true]).getD
                (kilianPosition equivVerifier true 0) false] by simp [kilianLeaves, hpos]] at hmv
          unfold kilianCheck kilianOpen kilianCommit
          simp only [show equivVerifier.queries (true, [true]) = [0] from rfl, List.map_cons,
            List.map_nil, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
            List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
            MerkleOpening.verify]
          rw [hmv, Bool.true_and, hpos0]
          simp [kilianTable, equivVerifier, Complexity.PCPVerifier.queryTable, BitString.enumList]
      | cons _ _ => simp at hlen1
  have hall : (∀ ρ ∈ ρs, ρ = [true]) ↔ ρs = List.replicate n [true] := by
    simp [List.eq_replicate_iff, hρs_len]
  simp only [kilianVerify, kilianRespond, List.zip_eq_zipWith, List.zipWith_map_right,
    List.zipWith_self, List.length_map, beq_self_eq_true, Bool.true_and, List.all_map,
    Function.comp_def]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h => hall.mp fun ρ hρ => decide_eq_true_eq.mp (hsingle ρ (hρs_mem ρ hρ) ▸ h ρ hρ),
    fun h ρ hρ => ?_⟩
  rw [hsingle ρ (hρs_mem ρ hρ), decide_eq_true_eq]
  exact (hall.mpr h) ρ hρ

/-- **Tight `(1 / 2) ^ n` Kilian soundness witness**: for any key-length hash `H`,
`constLeafKilianProver H true` passes `kilianSoundnessGame H equivVerifier {false}` with exact
probability `(1 / 2) ^ n`, matching the interactive soundness error in
`succProbability_kilianSoundnessGame_le_collision`. -/
theorem succProbability_kilianSoundnessGame_constLeaf
    {H : List Bool → List Bool → List Bool} (hlen : ∀ k y, (H k y).length = k.length) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (kilianSoundnessGame H equivVerifier {false} (constLeafKilianProver H true) n)) =
      (1 / 2 : ℝ≥0) ^ n := by
  have heq : (ProbComp.eval
      (kilianSoundnessGame H equivVerifier {false} (constLeafKilianProver H true) n)) true =
      (1 / 2 : ℝ≥0∞) ^ n := by
    unfold kilianSoundnessGame constLeafKilianProver
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_apply]
    have hinner : ∀ (inst : Decidable ((true : Bool) ∉ ({false} : Set Bool))) (k : List Bool),
        ((ProbComp.eval (kilianChallenges equivVerifier n true)).bind fun ρs =>
          PMF.pure (@decide _ inst && kilianVerify H equivVerifier k true
            (kilianCommit H equivVerifier k true [true]) ρs
            (kilianRespond H equivVerifier k true [true] ρs))) true = (1 / 2 : ℝ≥0∞) ^ n := by
      intro inst k
      have hcongr : (ProbComp.eval (kilianChallenges equivVerifier n true)).bind (fun ρs =>
            PMF.pure (@decide _ inst && kilianVerify H equivVerifier k true
              (kilianCommit H equivVerifier k true [true]) ρs
              (kilianRespond H equivVerifier k true [true] ρs))) =
          (ProbComp.eval (kilianChallenges equivVerifier n true)).bind (fun ρs =>
            PMF.pure (decide (ρs = List.replicate n [true]))) := by
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ρs hρs => ?_
        have hρs' := (ProbComp.mem_support_replicate_iff _ _ _).mp
          (by simpa [kilianChallenges] using hρs)
        rw [kilianVerify_constLeaf_eq hlen hρs'.1 hρs'.2, @decide_eq_true _ inst (by simp),
          Bool.true_and]
      rw [hcongr, PMF.bind_apply, tsum_eq_single (List.replicate n [true])]
      · simp [eval_kilianChallenges_equiv_allTrue]
      · intro ρs hne; simp [hne]
    rw [tsum_congr fun k => by rw [hinner _ k], ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, heq, ENNReal.toNNReal_pow]
  simp [one_div, ENNReal.toNNReal_ofNat]

end Cslib.Crypto
