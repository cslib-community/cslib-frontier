/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unsalted Preprocessing Break, Separation, and Negative Game Witnesses

Without a public salt (`Salt = Unit`), an offline preprocessing adversary knowing `H` stores the
pair `(H ((), x0), H ((), x1)) : G x G` for two distinct inputs `x0 != x1` in `S` advice bits
whenever `|G| * |G| <= 2 ^ S` (via `BitString.fintypeEncodingOfCardLe`, requiring no injectivity
assumption on any generator). Online, with `T = 0` random-oracle queries and `m = 2` PRF
evaluations, it tests whether `y0` and `y1` share a common scalar `k : ZMod q` relative to
`(h0, h1)`, accepting with exact probability `1` in the real game and at most `1 / q` in the ideal
game (when `|G| = q`).

For identical parameters (`G = ZMod 17`, `X = BitString 8`, `S = 9`, `m = 2`, `T = 0`) except
`Salt = Unit` versus `Salt = BitString 16`, unsalted advantage is at least `16 / 17` whereas every
`(9, 0)`-`AI-ROM` adversary against salted `saltedKhPrf` achieves advantage strictly below `1 / 4`.

Also provides closed negative / non-vacuity witnesses for all remaining public security games in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.unsaltedKhPrfTableAdversary`: zero-RO-query `m = 2`
  preprocessing distinguisher against unsalted (`Salt = Unit`) `saltedKhPrf`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_unsaltedKhPrfTableAdversary`: zero RO queries.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.advantage_unsaltedKhPrfTableAdversary_ge`:
  exact `Pr[Real] = 1`
  and `Pr[Ideal] <= 1 / q`, yielding `1 - 1 / q <= Adv`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.salted_vs_unsalted_khprf_separation`: concrete `ZMod 17`
  separation witness (`>= 16 / 17` unsalted vs `< 1 / 4` salted at `S = 9, m = 2, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted `T = 0`, `m = 2` Preprocessing Distinguisher -/

private noncomputable def shareScalar (q : ℕ) {G : Type} [SMul (ZMod q) G]
    (h0 h1 y0 y1 : G) : Bool :=
  open scoped Classical in
  decide (∃ k : ZMod q, k • h0 = y0 ∧ k • h1 = y1)

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) `saltedKhPrf`:
encodes `(H ((), x0), H ((), x1)) : G x G` into `S` advice bits via
`BitString.fintypeEncodingOfCardLe`, queries `eval x0` and `eval x1`, and tests whether the replies
share a common scalar `k : ZMod q`. -/
public noncomputable def unsaltedKhPrfTableAdversary {q : ℕ} {X G : Type}
    [SMul (ZMod q) G] [Fintype G] [Nonempty G]
    (x0 x1 : X) {S : ℕ} (hS : Fintype.card (G × G) ≤ 2 ^ S) :
    SaltedKhPrfAdversary Unit X G (Option G) S where
  preprocess H := BitString.fintypeEncodingOfCardLe (G × G) hS (H ((), x0), H ((), x1))
  online σ
    | (_, none) => pure (.eval x0 none)
    | (_, some (none, y0)) => pure (.eval x1 (some y0))
    | (_, some (some y0, y1)) =>
      open scoped Classical in
      let (h0, h1) := Function.invFun (BitString.fintypeEncodingOfCardLe (G × G) hS) σ
      pure (.guess (shareScalar q h0 h1 y0 y1))

/-- `unsaltedKhPrfTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKhPrfTableAdversary {q : ℕ} {X G : Type}
    [SMul (ZMod q) G] [Fintype G] [Nonempty G]
    (x0 x1 : X) {S : ℕ} (hS : Fintype.card (G × G) ≤ 2 ^ S) :
    (unsaltedKhPrfTableAdversary (q := q) x0 x1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    rcases c with ⟨_, _ | ⟨_ | _, _⟩⟩ <;> exact .pure _ 0

private theorem card_pair_image_le {q : ℕ} {G : Type} [NeZero q] [Fintype G]
    [SMul (ZMod q) G] (h0 h1 : G) :
    (Finset.univ.filter fun p : G × G => shareScalar q h0 h1 p.1 p.2 = true).card ≤ q := by
  classical
  let img : Finset (G × G) := Finset.univ.image fun k : ZMod q => (k • h0, k • h1)
  have hsub : (Finset.univ.filter fun p : G × G => shareScalar q h0 h1 p.1 p.2 = true) ⊆ img := by
    intro ⟨y0, y1⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shareScalar, decide_eq_true_eq] at hp
    obtain ⟨k, hk0, hk1⟩ := hp
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext hk0 hk1⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (ZMod.card q))

private theorem unsalted_ideal_inner_le {q : ℕ} {X G : Type}
    [Fact q.Prime] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    [SMul (ZMod q) G] (hcard : Fintype.card G = q)
    {x0 x1 : X} (hne : x0 ≠ x1) {S : ℕ} (hS : Fintype.card (G × G) ≤ 2 ^ S)
    (H : Unit × X → G) :
    let A := unsaltedKhPrfTableAdversary (q := q) x0 x1 hS
    (Game.succProbability (ProbComp.eval
      ((saltedKhPrfIdealExperiment 2 (A.online (A.preprocess H))).run
        fun p => pure (H p))) : ℝ) ≤ 1 / (q : ℝ) := by
  classical
  intro A
  let h0 := H ((), x0)
  let h1 := H ((), x1)
  let e : (X → G) ≃ (G × G) × ({x : X // x ≠ x0 ∧ x ≠ x1} → G) :=
    { toFun := fun f => ((f x0, f x1), fun x => f x.val)
      invFun := fun p x =>
        if hx0 : x = x0 then p.1.1 else if hx1 : x = x1 then p.1.2 else p.2 ⟨x, hx0, hx1⟩
      left_inv := fun f => funext fun x => by
        by_cases h0x : x = x0
        · simp [h0x]
        · by_cases h1x : x = x1
          · simp [h1x, hne.symm]
          · simp [h0x, h1x]
      right_inv := fun ⟨⟨_, _⟩, _⟩ =>
        Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
          (funext fun ⟨_, hx0, hx1⟩ => by simp [hx0, hx1]) }
  have hrun (f : X → G) :
      ProbComp.eval ((saltedKhPrfTableLoop () f (A.online (A.preprocess H)) 2 none).run
        fun p => pure (H p)) = PMF.pure (shareScalar q h0 h1 (f x0) (f x1)) := by
    simp only [saltedKhPrfTableLoop, A, unsaltedKhPrfTableAdversary, pure_bind,
      run_pure, ProbComp.eval_pure, h0, h1]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G × G) hS).injective]
  have heq : (PMF.uniformOfFintype (X → G)).bind
      (fun f => PMF.pure (shareScalar q h0 h1 (f x0) (f x1))) =
      (PMF.uniformOfFintype (G × G)).bind
        (fun p => PMF.pure (shareScalar q h0 h1 p.1 p.2)) := by
    rw [← Probability.PMF.uniformOfFintype_map_equiv e.symm, PMF.bind_map,
      ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun _ => by simp [e, hne.symm, PMF.bind_const])
  have hprob : (Game.succProbability (ProbComp.eval
      ((saltedKhPrfIdealExperiment 2 (A.online (A.preprocess H))).run
        fun p => pure (H p))) : ℝ) =
      ((Finset.univ.filter fun p : G × G => shareScalar q h0 h1 p.1 p.2 = true).card : ℝ) /
        ((q : ℝ) * (q : ℝ)) := by
    simp only [saltedKhPrfIdealExperiment, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
      Fintype.sum_unique,
      show (PMF.uniformOfFintype Unit ()).toReal = 1 by simp, one_mul, hrun]
    rw [show ∑ f : X → G, (PMF.uniformOfFintype (X → G) f).toReal *
        (PMF.pure (shareScalar q h0 h1 (f x0) (f x1)) true).toReal =
        ∑ p : G × G, (PMF.uniformOfFintype (G × G) p).toReal *
          (PMF.pure (shareScalar q h0 h1 p.1 p.2) true).toReal by
      simpa only [Probability.PMF.bind_apply_toReal] using
        congrArg (fun ν : PMF Bool => (ν true).toReal) heq]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod, hcard,
      Nat.cast_mul, mul_inv, ← Finset.mul_sum, PMF.pure_apply, eq_comm (a := true),
      apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, Finset.sum_boole]
    rw [div_eq_inv_mul, mul_inv]
  rw [hprob]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hle : ((Finset.univ.filter fun p : G × G => shareScalar q h0 h1 p.1 p.2 = true).card : ℝ) ≤
      (q : ℝ) := by exact_mod_cast card_pair_image_le h0 h1
  calc _ ≤ (q : ℝ) / ((q : ℝ) * (q : ℝ)) := by gcongr
    _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']

/-- **Unsalted `saltedKhPrf` Preprocessing Break.** Whenever `|G| * |G| <= 2 ^ S`, `|G| = q`, and
`x0 != x1`, `unsaltedKhPrfTableAdversary` achieves exact real-game acceptance `1` and ideal-game
acceptance at most `1 / q` using `T = 0` random-oracle queries and `m = 2` PRF queries. -/
public theorem advantage_unsaltedKhPrfTableAdversary_ge {q : ℕ} {X G : Type}
    [Fact q.Prime] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    [SMul (ZMod q) G] (hcard : Fintype.card G = q)
    {x0 x1 : X} (hne : x0 ≠ x1) {S : ℕ} (hS : Fintype.card (G × G) ≤ 2 ^ S) :
    Game.succProbability (saltedKhPrfRealGame (Salt := Unit) (q := q) 2
      (unsaltedKhPrfTableAdversary (q := q) x0 x1 hS)) = 1 ∧
    (Game.succProbability (saltedKhPrfIdealGame (Salt := Unit) 2
      (unsaltedKhPrfTableAdversary (q := q) x0 x1 hS)) : ℝ) ≤ 1 / (q : ℝ) ∧
    1 - 1 / (q : ℝ) ≤
      (Game.advantage
        (saltedKhPrfRealGame (Salt := Unit) (q := q) 2
          (unsaltedKhPrfTableAdversary (q := q) x0 x1 hS))
        (saltedKhPrfIdealGame (Salt := Unit) 2
          (unsaltedKhPrfTableAdversary (q := q) x0 x1 hS)) : ℝ) := by
  classical
  let A := unsaltedKhPrfTableAdversary (q := q) x0 x1 hS
  have hreal : saltedKhPrfRealGame (Salt := Unit) (q := q) 2 A = PMF.pure true := by
    unfold saltedKhPrfRealGame airomGame saltedKhPrfRealExperiment
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun k _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [saltedKhPrfRealLoop, A, unsaltedKhPrfTableAdversary, pure_bind,
      run_bind, run_query, run_pure, ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G × G) hS).injective]
    have hsat : shareScalar q (H ((), x0)) (H ((), x1))
        (k • H ((), x0)) (k • H ((), x1)) = true := by
      simp only [shareScalar, decide_eq_true_eq]
      exact ⟨k, rfl, rfl⟩
    exact congrArg PMF.pure hsat
  have hr1 : Game.succProbability (saltedKhPrfRealGame (Salt := Unit) (q := q) 2 A) = 1 := by
    rw [hreal]
    simp [Game.succProbability]
  have hideal : (Game.succProbability (saltedKhPrfIdealGame (Salt := Unit) 2 A) : ℝ) ≤
      1 / (q : ℝ) := by
    rw [Game.coe_succProbability, saltedKhPrfIdealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    calc ∑ H, (uniformOracle (Unit × X) G H).toReal * _
        ≤ ∑ H, (uniformOracle (Unit × X) G H).toReal * (1 / (q : ℝ)) :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
            (unsalted_ideal_inner_le hcard hne hS H) ENNReal.toReal_nonneg
      _ = 1 / (q : ℝ) := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  refine ⟨hr1, hideal, ?_⟩
  rw [Game.coe_advantage, hr1, NNReal.coe_one]
  linarith [le_abs_self ((1 : ℝ) -
      (Game.succProbability (saltedKhPrfIdealGame (Salt := Unit) 2 A) : ℝ))]

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Key-Homomorphic PRF Separation Witness.** Over `G = ZMod 17`,
`X = BitString 8`, `S = 9`, `m = 2`, and `T = 0` online random-oracle queries: unsalted
(`Salt = Unit`) `saltedKhPrf` is distinguished with advantage at least `16 / 17`, whereas every
`(9, 0)`-`AI-ROM` adversary against salted `saltedKhPrf` with `Salt = BitString 16` achieves
advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_khprf_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (∃ (hS : Fintype.card (ZMod 17 × ZMod 17) ≤ 2 ^ 9),
      (unsaltedKhPrfTableAdversary (q := 17) (X := BitString 8) (G := ZMod 17)
        (fun _ => false) (fun _ => true) hS).IsQueryBounded 0 ∧
      (16 / 17 : ℝ) ≤ (Game.advantage
        (saltedKhPrfRealGame (Salt := Unit) (q := 17) 2
          (unsaltedKhPrfTableAdversary (q := 17) (X := BitString 8) (G := ZMod 17)
            (fun _ => false) (fun _ => true) hS))
        (saltedKhPrfIdealGame (Salt := Unit) 2
          (unsaltedKhPrfTableAdversary (q := 17) (X := BitString 8) (G := ZMod 17)
            (fun _ => false) (fun _ => true) hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : SaltedKhPrfAdversary (BitString 16) (BitString 8) (ZMod 17) State 9),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedKhPrfRealGame (q := 17) 2 A) (saltedKhPrfIdealGame 2 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  constructor
  · have hS : Fintype.card (ZMod 17 × ZMod 17) ≤ 2 ^ 9 := by
      rw [Fintype.card_prod, ZMod.card 17]
      norm_num
    have hne : (fun _ : Fin 8 => false) ≠ (fun _ : Fin 8 => true) :=
      fun h => Bool.false_ne_true (congr_fun h 0)
    have hge := (advantage_unsaltedKhPrfTableAdversary_ge (q := 17) (X := BitString 8)
      (G := ZMod 17) (ZMod.card 17) hne hS).2.2
    have h16 : (16 / 17 : ℝ) = 1 - 1 / (17 : ℝ) := by norm_num
    refine ⟨hS, isQueryBounded_unsaltedKhPrfTableAdversary (q := 17) (X := BitString 8)
      (G := ZMod 17) (fun _ => false) (fun _ => true) hS, ?_⟩
    rw [h16]
    exact hge
  · intro State A hA
    have h := airom_saltedKhPrf_zero_ro_le (q := 17) (S := 9) (m := 2) (P := 1024) (slack := 5)
      A hA (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [hSalt, h2pow] at h
    linarith

/-! ### Closed Negative / Non-Vacuity Witnesses for Remaining Public Security Games -/

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : SaltedKhPrfRkAdversary 17 (BitString 4) Bool (ZMod 17) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (SaltedKhPrfRkAction.guess true) }
    Game.succProbability (saltedKhPrfRkRealGame 1 A) = 1 ∧
      Game.succProbability (saltedKhPrfRkIdealGame 1 A) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro A
  simp only [saltedKhPrfRkRealGame, saltedKhPrfRkIdealGame, airomGame, saltedKhPrfRkRealExperiment,
    saltedKhPrfRkIdealExperiment, saltedKhPrfRkRealLoop, saltedKhPrfRkIdealLoop, A,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_const, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
    and_self]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : SaltedKhPrfMkAdversary 2 (BitString 4) Bool (ZMod 17) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (SaltedKhPrfMkAction.guess true) }
    Game.succProbability (saltedKhPrfMkRealGame (q := 17) 1 A) = 1 ∧
      Game.succProbability (saltedKhPrfMkIdealGame (q := 17) 1 A) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro A
  simp only [saltedKhPrfMkRealGame, saltedKhPrfMkIdealGame, airomGame, saltedKhPrfMkRealExperiment,
    saltedKhPrfMkIdealExperiment, saltedKhPrfMkHybridLoop, A,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_const, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
    and_self]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : SaltedKhPrfHashedAdversary (BitString 4) Bool (ZMod 17) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (SaltedKhPrfAction.guess true) }
    Game.succProbability (saltedKhPrfHashedRealGame (q := 17) 1 A) = 1 ∧
      Game.succProbability (saltedKhPrfHashedIdealGame 1 A) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro A
  simp only [saltedKhPrfHashedRealGame, saltedKhPrfHashedIdealGame, airomGame,
    saltedKhPrfHashedRealExperiment, saltedKhPrfHashedIdealExperiment,
    saltedKhPrfHashedRealLoop, saltedKhPrfHashedTableLoop, A,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_const, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
    and_self]

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
