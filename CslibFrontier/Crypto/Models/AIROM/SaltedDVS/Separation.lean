/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.NonTransfer
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted SDVS Preprocessing Break, Concrete Separation, and Non-Vacuity Witnesses

This module proves that salting is necessary against large preprocessing advice for DH-based Strong
Designated-Verifier Signatures: when `Salt = Unit` and `|G| * |G| * tagLen <= S` (requiring no
injectivity hypothesis on `k -> k smul g`), a zero-RO-query preprocessing adversary stores the full
tag `H ((), <pkS, pkV, dh(pkS, pkV)>, m0)` for every `(pkS, pkV) : G x G`:

* `unsaltedDvsTableAdversary` forges `m0` in the unsalted EUF-CMA game with exact probability `1`
  using `0` RO queries and `0` signing queries.
* `unsaltedDvsPrfTableAdversary` distinguishes the unsalted signing oracle from a uniform random
  function with exact advantage `1 - 1 / 2 ^ tagLen` using `0` RO queries and `1` signing query.

Instantiating at `qMod = 3`, `G = ZMod 3`, `g = 1`, `M = Bool`, `Tag = BitString 4`, `S = 36`,
and `q = 1` separates unsalted (`1` EUF-CMA forgery probability and `15 / 16` PRF advantage) from
salted (`Salt = BitString 20`, strictly `< 1 / 4` unconditionally at `T = 0` in both EUF-CMA and
strong DVS PRF). Closed `T = 1` non-vacuity witnesses (querying honest-slice `dh = 1` with
`0 < Pr[Hit] <= 1 / |G|` and `0 < Pr[ExtractCDH] <= 1 / (2 * |G|)`, satisfying `P < |G|` and
`|Tag| < qMod` concretely over `ZMod 64` and eventually over `ZMod (2 ^ (n + 2))`) exercise both
DH-slice hitting and CDH-extraction forms of concrete `BF-ROM`, `AI-ROM`, pure-ROM (`S = 0`), and
asymptotic `Negligible` EUF-CMA and PRF bounds as well as adaptive non-transferability.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDVS.unsaltedDvsTableAdversary`: zero-RO-query unsalted EUF-CMA forger.
* `Cslib.Crypto.AIROM.SaltedDVS.unsaltedDvsPrfTableAdversary`: zero-RO-query unsalted PRF attacker.

## Main results

* `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_unsaltedDvsTableAdversary`,
  `Cslib.Crypto.AIROM.SaltedDVS.succProbability_unsaltedDvsTableAdversary_eq_one`: unsalted
  EUF-CMA break with exact forgery probability `1`.
* `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_unsaltedDvsPrfTableAdversary`,
  `Cslib.Crypto.AIROM.SaltedDVS.advantage_unsaltedDvsPrfTableAdversary_eq`: unsalted PRF break
  with exact advantage `1 - 1 / 2 ^ tagLen`.
* `Cslib.Crypto.AIROM.SaltedDVS.salted_vs_unsalted_dvs_separation`: concrete separation witness
  (`1` and `15 / 16` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedDVS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Table Attacks -/

private noncomputable def dhTag {G M : Type} (qMod : ℕ) [AddCommGroup G] [Module (ZMod qMod) G]
    {tagLen : ℕ} (g : G) (m0 : M)
    (H : SaltedDVSDomain Unit G M → BitString tagLen) (pkS pkV : G) : BitString tagLen :=
  open scoped Classical in
  if h : ∃ skS skV : ZMod qMod, skS • g = pkS ∧ skV • g = pkV then
    let skS := Classical.choose h
    let hV := Classical.choose_spec h
    H ((), ⟨pkS, pkV, (skS * Classical.choose hV) • g⟩, m0)
  else fun _ => false

private theorem dhTag_smul {G M : Type} {qMod tagLen : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (H : SaltedDVSDomain Unit G M → BitString tagLen) (skS skV : ZMod qMod) :
    dhTag qMod g m0 H (skS • g) (skV • g) = H ((), honestSliceKey g skS skV, m0) := by
  have hex : ∃ s v : ZMod qMod, s • g = skS • g ∧ v • g = skV • g := ⟨skS, skV, rfl, rfl⟩
  simp only [dhTag, dite_eq_left hex, honestSliceKey]
  let s := Classical.choose hex
  let hV := Classical.choose_spec hex
  let v := Classical.choose hV
  obtain ⟨hs, hv⟩ := Classical.choose_spec hV
  have hdh : (s * v) • g = (skS * skV) • g :=
    calc (s * v) • g
        = s • (v • g) := mul_smul _ _ _
      _ = s • (skV • g) := congrArg (s • ·) hv
      _ = (s * skV) • g := (mul_smul _ _ _).symm
      _ = (skV * s) • g := by rw [mul_comm]
      _ = skV • (s • g) := mul_smul _ _ _
      _ = skV • (skS • g) := congrArg (skV • ·) hs
      _ = (skS * skV) • g := by rw [← mul_smul, mul_comm]
  rw [hdh]

private noncomputable def dhTableAdvice {G M : Type} [Fintype G] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (H : SaltedDVSDomain Unit G M → BitString tagLen) : BitString S :=
  fun i =>
    if h : i.val < Fintype.card ((G × G) × Fin tagLen) then
      let ((pkS, pkV), j) := (Fintype.equivFin ((G × G) × Fin tagLen)).symm ⟨i.val, h⟩
      dhTag qMod g m0 H pkS pkV j
    else false

private noncomputable def dhTableLookup {G : Type} [Fintype G] {tagLen S : ℕ}
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S)
    (σ : BitString S) (pkS pkV : G) : BitString tagLen :=
  fun j =>
    let idx := Fintype.equivFin ((G × G) × Fin tagLen) ((pkS, pkV), j)
    have hlt : idx.val < S :=
      lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_prod, Fintype.card_fin] using hS)
    σ ⟨idx.val, hlt⟩

private theorem dhTableLookup_advice {G M : Type} [Fintype G] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S)
    (H : SaltedDVSDomain Unit G M → BitString tagLen) (skS skV : ZMod qMod) :
    dhTableLookup hS (dhTableAdvice (qMod := qMod) g m0 H) (skS • g) (skV • g) =
      H ((), honestSliceKey g skS skV, m0) := by
  funext j
  simp only [dhTableLookup, dhTableAdvice]
  rw [dite_eq_left (Fintype.equivFin ((G × G) × Fin tagLen) ((skS • g, skV • g), j)).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply, dhTag_smul]

/-- Zero-RO-query preprocessing EUF-CMA forger against unsalted (`Salt = Unit`) SDVS storing
`H ((), <pkS, pkV, dh(pkS, pkV)>, m0)` for every `(pkS, pkV) : G x G` in `S >= |G|^2 * tagLen`
advice bits (no injectivity hypothesis required). -/
public noncomputable def unsaltedDvsTableAdversary {G M : Type} [Fintype G] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    SaltedDvsAdversary Unit G M (BitString tagLen) Unit S where
  preprocess H := dhTableAdvice (qMod := qMod) g m0 H
  online σ c := pure (.forge m0 (dhTableLookup hS σ c.pkSigner c.pkVerifier))

/-- `unsaltedDvsTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDvsTableAdversary {G M : Type} [Fintype G]
    {qMod tagLen S : ℕ} [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    (unsaltedDvsTableAdversary (qMod := qMod) g m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted EUF-CMA Break.** With `S >= |G|^2 * tagLen` advice bits and `0` RO queries,
`unsaltedDvsTableAdversary` forges `m0` with exact probability `1` for every `q : Nat`. -/
public theorem succProbability_unsaltedDvsTableAdversary_eq_one {G M : Type}
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [NeZero qMod] (g : G) (m0 : M) (q : ℕ)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    (Game.succProbability (saltedDvsEufGame (Salt := Unit) qMod g q
      (unsaltedDvsTableAdversary (qMod := qMod) g m0 hS)) : ℝ) = 1 := by
  have hrun (H : SaltedDVSDomain Unit G M → BitString tagLen) (skS skV : ZMod qMod) :
      (saltedDvsEufLoop g () skS skV
        ((unsaltedDvsTableAdversary (qMod := qMod) g m0 hS).online
          ((unsaltedDvsTableAdversary (qMod := qMod) g m0 hS).preprocess H)) q [] none).run
        (fun d => pure (H d)) = pure true := by
    rw [saltedDvsEufLoop]
    simp only [unsaltedDvsTableAdversary, dhTableLookup_advice, run_bind, run_query, run_pure,
      pure_bind, List.not_mem_nil, not_false_eq_true, and_self, decide_true]
  have hgame : saltedDvsEufGame (Salt := Unit) qMod g q
      (unsaltedDvsTableAdversary (qMod := qMod) g m0 hS) = PMF.pure true := by
    simp only [saltedDvsEufGame, airomGame, saltedDvsEufExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => by
        cases u
        exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skS _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skV _ => by
            simp only [hrun H skS skV, ProbComp.eval_pure]).trans
              (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  simp [hgame, Game.coe_succProbability]

/-- Zero-RO-query preprocessing PRF distinguisher against unsalted (`Salt = Unit`) SDVS storing
`H ((), <pkS, pkV, dh(pkS, pkV)>, m0)` in `S >= |G|^2 * tagLen` advice bits, querying the signing
oracle once on `m0`, and comparing against the precomputed entry. -/
public noncomputable def unsaltedDvsPrfTableAdversary {G M : Type} [Fintype G] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    SaltedDvsPrfAdversary Unit G M (BitString tagLen) Unit S where
  preprocess H := dhTableAdvice (qMod := qMod) g m0 H
  online σ c :=
    match c.reply with
    | none => pure (.sign m0 ())
    | some ((), tag) => pure (.guess (decide (tag = dhTableLookup hS σ c.pkSigner c.pkVerifier)))

/-- `unsaltedDvsPrfTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDvsPrfTableAdversary {G M : Type} [Fintype G]
    {qMod tagLen S : ℕ} [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    (unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedDvsPrfTableAdversary]
    cases c.reply
    · exact .pure _ 0
    · exact .pure _ 0

private theorem unsaltedDvsPrfTable_real_eq_one {G M : Type}
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [NeZero qMod] (g : G) (m0 : M) (q : ℕ)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    (Game.succProbability (saltedDvsPrfRealGame (Salt := Unit) qMod g (q + 1)
      (unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS)) : ℝ) = 1 := by
  let A := unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS
  change (Game.succProbability (saltedDvsPrfRealGame (Salt := Unit) qMod g (q + 1) A) : ℝ) = 1
  have hrun (H : SaltedDVSDomain Unit G M → BitString tagLen) (skS skV : ZMod qMod) :
      (saltedDvsPrfRealLoop g () skS skV (A.online (A.preprocess H)) (q + 1) none).run
        (fun d => pure (H d)) = pure true := by
    rw [saltedDvsPrfRealLoop]
    simp only [A, unsaltedDvsPrfTableAdversary, run_bind, run_query, pure_bind]
    rw [saltedDvsPrfRealLoop]
    simp only [dhTableLookup_advice, run_pure, pure_bind, decide_true]
  have hgame : saltedDvsPrfRealGame (Salt := Unit) qMod g (q + 1) A = PMF.pure true := by
    simp only [saltedDvsPrfRealGame, airomGame, saltedDvsPrfRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => by
        cases u
        exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skS _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skV _ => by
            simp only [hrun H skS skV, ProbComp.eval_pure]).trans
              (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  simp [hgame, Game.coe_succProbability]

private theorem unsaltedDvsPrfTable_ideal_eq {G M : Type}
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [NeZero qMod] (g : G) (m0 : M) (q : ℕ)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    (Game.succProbability (saltedDvsPrfIdealGame (Salt := Unit) qMod g (q + 1)
      (unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS)) : ℝ) =
      1 / (2 : ℝ) ^ tagLen := by
  let A := unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS
  change (Game.succProbability (saltedDvsPrfIdealGame (Salt := Unit) qMod g (q + 1) A) : ℝ) = _
  have hinner (H : SaltedDVSDomain Unit G M → BitString tagLen) (skS skV : ZMod qMod) :
      (∑' f : M → BitString tagLen, PMF.uniformOfFintype (M → BitString tagLen) f *
        ProbComp.eval ((saltedDvsPrfIdealLoop () (skS • g) (skV • g) f
          (A.online (A.preprocess H)) (q + 1) none).run fun d => pure (H d)) true) =
        ((2 ^ tagLen : ℕ) : ℝ≥0∞)⁻¹ := by
    let t0 := H ((), honestSliceKey g skS skV, m0)
    have hloop (f : M → BitString tagLen) :
        (saltedDvsPrfIdealLoop () (skS • g) (skV • g) f (A.online (A.preprocess H)) (q + 1)
          none).run (fun d => pure (H d)) = pure (decide (t0 = f m0)) := by
      rw [saltedDvsPrfIdealLoop]
      simp only [A, unsaltedDvsPrfTableAdversary, pure_bind]
      rw [saltedDvsPrfIdealLoop]
      simp only [dhTableLookup_advice, t0, run_pure, pure_bind, eq_comm]
    simp only [hloop, ProbComp.eval_pure]
    simpa only [PMF.bind_apply, BitString.card] using
      Probability.PMF.eval_uniformOfFintype_pi_eq_const m0 t0
  have htrue : saltedDvsPrfIdealGame (Salt := Unit) qMod g (q + 1) A true =
      ((2 ^ tagLen : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [saltedDvsPrfIdealGame, airomGame, saltedDvsPrfIdealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    have hunit (H : SaltedDVSDomain Unit G M → BitString tagLen) (u : Unit) :
        (∑' skS : ZMod qMod, PMF.uniformOfFintype (ZMod qMod) skS *
          ∑' skV : ZMod qMod, PMF.uniformOfFintype (ZMod qMod) skV *
            ∑' f : M → BitString tagLen, PMF.uniformOfFintype (M → BitString tagLen) f *
              ProbComp.eval ((saltedDvsPrfIdealLoop u (skS • g) (skV • g) f
                (A.online (A.preprocess H)) (q + 1) none).run fun d => pure (H d)) true) =
          ((2 ^ tagLen : ℕ) : ℝ≥0∞)⁻¹ := by
      cases u
      simp_rw [hinner H, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hunit, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, htrue, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  norm_cast

/-- **Unsalted Strong DVS PRF Break.** With `S >= |G|^2 * tagLen` advice bits, `0` RO queries, and
`q + 1` signing queries, `unsaltedDvsPrfTableAdversary` distinguishes real signatures from a
uniform random function with exact advantage `1 - 1 / 2 ^ tagLen`. -/
public theorem advantage_unsaltedDvsPrfTableAdversary_eq {G M : Type}
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] {qMod tagLen S : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [NeZero qMod] (g : G) (m0 : M) (q : ℕ)
    (hS : Fintype.card G * Fintype.card G * tagLen ≤ S) :
    (Game.advantage
      (saltedDvsPrfRealGame (Salt := Unit) qMod g (q + 1)
        (unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS))
      (saltedDvsPrfIdealGame (Salt := Unit) qMod g (q + 1)
        (unsaltedDvsPrfTableAdversary (qMod := qMod) g m0 hS)) : ℝ) =
      1 - 1 / (2 : ℝ) ^ tagLen := by
  rw [Game.coe_advantage, unsaltedDvsPrfTable_real_eq_one g m0 q hS,
    unsaltedDvsPrfTable_ideal_eq g m0 q hS]
  have hle : (1 : ℝ) / (2 : ℝ) ^ tagLen ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  exact abs_of_nonneg (by linarith)

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

private theorem injective_smul_one (m : ℕ) :
    Function.Injective (fun k : ZMod m => k • (1 : ZMod m)) := fun _ _ h => by
  simpa only [smul_eq_mul, mul_one] using h

/-- **Salted vs. Unsalted SDVS Separation Witness.** At `qMod = 3`, `G = ZMod 3`, `g = 1`,
`M = Bool`, `Tag = BitString 4`, `S = 36`, and `q = 1`:
1. On `Salt = Unit`, `unsaltedDvsTableAdversary` makes `0` RO queries and forges with exact
   probability `1` (`>= 1 / 2`), and `unsaltedDvsPrfTableAdversary` distinguishes with exact
   advantage `15 / 16` (`>= 1 / 2`).
2. On `Salt = BitString 20`, every `(36, 0)`-`AI-ROM` adversary achieves `< 1 / 4` unconditionally
   in both EUF-CMA and strong DVS PRF. -/
public theorem salted_vs_unsalted_dvs_separation :
    (∃ (hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) * 4 ≤ 36),
      (unsaltedDvsTableAdversary (qMod := 3) (1 : ZMod 3) false hS).IsQueryBounded 0 ∧
      (unsaltedDvsPrfTableAdversary (qMod := 3) (1 : ZMod 3) false hS).IsQueryBounded 0 ∧
      (Game.succProbability (saltedDvsEufGame (Salt := Unit) 3 (1 : ZMod 3) 1
        (unsaltedDvsTableAdversary (qMod := 3) (1 : ZMod 3) false hS)) : ℝ) = 1 ∧
      (Game.advantage
        (saltedDvsPrfRealGame (Salt := Unit) 3 (1 : ZMod 3) 1
          (unsaltedDvsPrfTableAdversary (qMod := 3) (1 : ZMod 3) false hS))
        (saltedDvsPrfIdealGame (Salt := Unit) 3 (1 : ZMod 3) 1
          (unsaltedDvsPrfTableAdversary (qMod := 3) (1 : ZMod 3) false hS)) : ℝ) = 15 / 16) ∧
    (∀ {State : Type}
      (A : SaltedDvsAdversary (BitString 20) (ZMod 3) Bool (BitString 4) State 36),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedDvsEufGame 3 (1 : ZMod 3) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedDvsPrfAdversary (BitString 20) (ZMod 3) Bool (BitString 4) State 36),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedDvsPrfRealGame 3 (1 : ZMod 3) 1 A)
        (saltedDvsPrfIdealGame 3 (1 : ZMod 3) 1 A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) * 4 ≤ 36 := by simp [ZMod.card]
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  refine ⟨⟨hS, isQueryBounded_unsaltedDvsTableAdversary _ _ hS,
      isQueryBounded_unsaltedDvsPrfTableAdversary _ _ hS,
      succProbability_unsaltedDvsTableAdversary_eq_one _ _ 1 hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedDvsPrfTableAdversary_eq (qMod := 3) (1 : ZMod 3) false 0 hS
    norm_num at h ⊢
    exact h
  · intro State A hA
    have hb := airom_saltedDvsEuf_le_two_of_injective_of_hit_le (q := 1) (T := 0) (P := 80)
      (slack := 4) (ε := 0) (1 : ZMod 3) (injective_smul_one 3) A hA (by norm_num) (by norm_num)
      fun O σ => by
        rw [succProbability_saltedDvsHitExperiment_eq_zero_of_zero_queries (1 : ZMod 3) O
          (hA.online_bounded σ)]
        simp
    have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
    rw [hSalt, hTag, h2pow] at hb
    norm_num at hb ⊢
    linarith
  · intro State A hA
    have hb := airom_saltedDvsPrf_le_of_injective_of_hit_le (q := 1) (T := 0) (P := 2048)
      (slack := 4) (ε := 0) (1 : ZMod 3) (injective_smul_one 3) A hA (by norm_num) (by norm_num)
      fun O σ => by
        rw [succProbability_saltedDvsPrfHitExperiment_eq_zero_of_zero_queries (1 : ZMod 3) O
          (hA.online_bounded σ)]
        simp
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [hSalt, h2pow] at hb
    norm_num at hb ⊢
    linarith

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

private noncomputable def oneProdProb (m : ℕ) [NeZero m] : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ * ∑ skS : ZMod m, ∑ skV : ZMod m, if skS * skV = 1 then (1 : ℝ) else 0

private theorem oneProdProb_pos_and_le (m : ℕ) [NeZero m] :
    0 < oneProdProb m ∧ oneProdProb m ≤ 1 / (m : ℝ) := by
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hpos : (0 : ℝ) < ∑ skS : ZMod m, ∑ skV : ZMod m,
      (if skS * skV = 1 then (1 : ℝ) else 0) := by
    have h1 : (1 : ℝ) ≤ ∑ skV : ZMod m, (if (1 : ZMod m) * skV = 1 then (1 : ℝ) else 0) := by
      simpa only [one_mul, ite_true] using
        Finset.single_le_sum
          (f := fun skV : ZMod m => if (1 : ZMod m) * skV = 1 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (1 : ZMod m))
    have h2 : ∑ skV : ZMod m, (if (1 : ZMod m) * skV = 1 then (1 : ℝ) else 0) ≤
        ∑ skS : ZMod m, ∑ skV : ZMod m, (if skS * skV = 1 then (1 : ℝ) else 0) :=
      Finset.single_le_sum
        (f := fun skS : ZMod m => ∑ skV : ZMod m, if skS * skV = 1 then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (Finset.mem_univ (1 : ZMod m))
    linarith
  have hrow (skS : ZMod m) :
      ∑ skV : ZMod m, (if skS * skV = 1 then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hex : ∃ v : ZMod m, skS * v = 1
    · obtain ⟨v, hv⟩ := hex
      have huniq : ∀ w : ZMod m, skS * w = 1 → w = v := fun w hw =>
        calc w = w * 1 := (mul_one w).symm
          _ = w * (skS * v) := by rw [hv]
          _ = (skS * w) * v := by rw [← mul_assoc, mul_comm w skS]
          _ = 1 * v := by rw [hw]
          _ = v := one_mul v
      rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro w _ hwne
        rw [ite_eq_right fun hw => hwne (huniq w hw)]
      · intro hmem
        exact (hmem (Finset.mem_univ v)).elim
    · push Not at hex
      have hzero : ∑ skV : ZMod m, (if skS * skV = 1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by simp [hex w]
      linarith
  refine ⟨mul_pos (by positivity) hpos, ?_⟩
  unfold oneProdProb
  calc ((m : ℝ) ^ 2)⁻¹ * ∑ skS : ZMod m, ∑ skV : ZMod m,
        (if skS * skV = 1 then (1 : ℝ) else 0)
      ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ _skS : ZMod m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skS _ => hrow skS) (by positivity)
    _ = ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) := by simp [ZMod.card]
    _ = 1 / (m : ℝ) := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one, one_div]

private theorem run_logHandler_run {Q R : Type} (H : Q → R) (q : Q) (s : List (Q × R)) :
    ((logHandler q).run s).run (fun d => pure (H d)) = pure (H q, s ++ [(q, H q)]) := by
  simp only [logHandler, StateT.run, run_bind, run_query, run_pure, pure_bind]

private theorem sum_sample4_const {Salt G M Tag : Type} {qMod P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [NeZero qMod]
    (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P)
    (p : (SaltedDVSDomain Salt G M → Tag) → Salt → ZMod qMod → ZMod qMod → (M → Tag) → ℝ)
    (q : ZMod qMod → ZMod qMod → ℝ)
    (hp : ∀ H a skS skV f, p H a skS skV f = q skS skV) :
    (∑ H, (O.toPMF H).toReal *
      ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ((qMod : ℝ)⁻¹ * ∑ skS : ZMod qMod,
          ((qMod : ℝ)⁻¹ * ∑ skV : ZMod qMod,
            ((Fintype.card (M → Tag) : ℝ)⁻¹ * ∑ f : M → Tag, p H a skS skV f))))) =
      ((qMod : ℝ) ^ 2)⁻¹ * ∑ skS : ZMod qMod, ∑ skV : ZMod qMod, q skS skV := by
  have hSalt : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  have hF : (Fintype.card (M → Tag) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := M → Tag)
  simp_rw [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hF]
  simp only [inv_mul_cancel_left₀ hSalt, ← Finset.mul_sum, ← mul_assoc, ← sq]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    show (∑ x, (O.toPMF x).toReal) = 1 by convert Probability.PMF.sum_toReal O.toPMF,
    one_mul, inv_pow]

/-- `1`-RO-query EUF-CMA online adversary over `ZMod m` reading every field of
`SaltedDvsChallenge`, querying honest-slice candidate `(salt, <pkS, pkV, 1>, false)`, and
forging with the reply. -/
private noncomputable def probeOneDhEufOnline {m : ℕ} {Salt Tag : Type} :
    SaltedDvsOnline Salt (ZMod m) Bool Tag Unit := fun c =>
  match c.reply with
  | none =>
    ProbOracleComp.query (c.salt, ⟨c.pkSigner, c.pkVerifier, 1⟩, false) >>= fun tag =>
      pure (.forge false tag)
  | some (_, tag) => pure (.forge false tag)

private theorem isQueryBounded_probeOneDhEufOnline {m : ℕ} {Salt Tag : Type} :
    ∀ c, (probeOneDhEufOnline (m := m) (Salt := Salt) (Tag := Tag) c).IsQueryBounded 1 :=
  fun c => by
    dsimp only [probeOneDhEufOnline]
    cases c.reply
    · exact ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 1

private theorem succProb_probeOneDhEuf_hit_eq {m : ℕ} [NeZero m]
    {Salt Tag : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt (ZMod m) Bool) Tag P) :
    (Game.succProbability (bfromGame O (saltedDvsHitExperiment m (1 : ZMod m) 1)
      (probeOneDhEufOnline (m := m))) : ℝ) = oneProdProb m := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp only [saltedDvsHitExperiment, run_bind, run_sample, run_pure, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    ZMod.card]
  refine sum_sample4_const O _ (fun skS skV => if skS * skV = 1 then (1 : ℝ) else 0)
    fun H a skS skV f => ?_
  simp only [saltedDvsBlindExecLoop, probeOneDhEufOnline, simulateState_bind, simulateState_query,
    simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind, run_logHandler_run, run_pure,
    pure_bind, List.nil_append, List.any_cons, List.any_nil, Bool.or_false, honestSliceKey,
    SaltedDvsSliceKey.mk.injEq, smul_eq_mul, mul_one, true_and]
  by_cases h1 : skS * skV = 1
  · simp [h1]
  · simp [h1, Ne.symm h1]

private theorem succProb_probeOneDhEuf_extractCDH_eq {m : ℕ} [NeZero m]
    {Salt Tag : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt (ZMod m) Bool) Tag P) :
    (Game.succProbability (bfromGame O (saltedDvsExtractCDHExperiment m (1 : ZMod m) 1 1)
      probeOneDhEufOnline) : ℝ) = 2⁻¹ * oneProdProb m := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp only [saltedDvsExtractCDHExperiment, run_bind, run_sample, run_pure,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ZMod.card]
  refine (sum_sample4_const O _ (fun skS skV => 2⁻¹ * if skS * skV = 1 then (1 : ℝ) else 0)
    fun H a skS skV f => ?_).trans (by
      unfold oneProdProb
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm])
  have hlog : ((simulateState logHandler
      (saltedDvsBlindExecLoop a (skS • (1 : ZMod m)) (skV • (1 : ZMod m)) f
        probeOneDhEufOnline 1 [] none)).run []).run (fun d => pure (H d)) =
      pure (decide (f false = H (a, ⟨skS • 1, skV • 1, 1⟩, false)),
        [((a, ⟨skS • 1, skV • 1, 1⟩, false), H (a, ⟨skS • 1, skV • 1, 1⟩, false))]) := by
    simp only [saltedDvsBlindExecLoop, probeOneDhEufOnline, simulateState_bind, simulateState_query,
      simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind, run_logHandler_run, run_pure,
      pure_bind, List.nil_append, List.not_mem_nil, not_false_eq_true, true_and]
  rw [hlog]
  simp only [pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Fintype.card_fin]
  by_cases h1 : skS * skV = 1
  · simp [h1]
  · simp [h1, Ne.symm h1]

/-- `1`-RO-query strong-DVS PRF online adversary over `ZMod m` reading every field of
`SaltedDvsChallenge`, querying honest-slice candidate `(salt, <pkS, pkV, 1>, false)`, and
returning bit `0` of the reply. -/
private noncomputable def probeOneDhPrfOnline {m tagLen : ℕ} {Salt : Type} :
    SaltedDvsPrfOnline Salt (ZMod m) Bool (BitString (tagLen + 1)) Unit := fun c =>
  match c.reply with
  | none =>
    ProbOracleComp.query (c.salt, ⟨c.pkSigner, c.pkVerifier, 1⟩, false) >>= fun tag =>
      pure (.guess (tag 0))
  | some _ => pure (.guess false)

private theorem isQueryBounded_probeOneDhPrfOnline {m tagLen : ℕ} {Salt : Type} :
    ∀ c, (probeOneDhPrfOnline (m := m) (tagLen := tagLen) (Salt := Salt) c).IsQueryBounded 1 :=
  fun c => by
    dsimp only [probeOneDhPrfOnline]
    cases c.reply
    · exact ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 1

private theorem succProb_probeOneDhPrf_hit_eq {m tagLen : ℕ} [NeZero m]
    {Salt : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt (ZMod m) Bool) (BitString (tagLen + 1)) P) :
    (Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment m (1 : ZMod m) 1)
      (probeOneDhPrfOnline (m := m))) : ℝ) = oneProdProb m := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp only [saltedDvsPrfHitExperiment, run_bind, run_sample, run_pure, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    ZMod.card]
  refine sum_sample4_const O _ (fun skS skV => if skS * skV = 1 then (1 : ℝ) else 0)
    fun H a skS skV f => ?_
  simp only [saltedDvsPrfIdealLoop, probeOneDhPrfOnline, simulateState_bind, simulateState_query,
    simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind, run_logHandler_run, run_pure,
    pure_bind, List.nil_append, List.any_cons, List.any_nil, Bool.or_false, honestSliceKey,
    SaltedDvsSliceKey.mk.injEq, smul_eq_mul, mul_one, true_and]
  by_cases h1 : skS * skV = 1
  · simp [h1]
  · simp [h1, Ne.symm h1]

/-- Non-vacuity witness 1: closed `T = 1` concrete `BF-ROM` EUF-CMA bound (`P = 4 < 64 = |G|`,
`|Tag| = 16 < 64 = qMod`, `0 < Pr[Hit] <= 1 / 64`, strictly `< 1 / 4`). -/
private example :
    let O : BitFixingOracle (SaltedDVSDomain (BitString 8) (ZMod 64) Bool) (BitString 4) 4 :=
      { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ _ => false }
    0 < (Game.succProbability (bfromGame O (saltedDvsHitExperiment 64 (1 : ZMod 64) 1)
      probeOneDhEufOnline) : ℝ) ∧
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment 64 (1 : ZMod 64) 1)
      probeOneDhEufOnline) : ℝ) < 1 / 4 := by
  intro O
  have hp := oneProdProb_pos_and_le 64
  have heq := succProb_probeOneDhEuf_hit_eq O
  have hb := bfrom_saltedDvsEuf_le_of_injective (q := 1) (1 : ZMod 64) (injective_smul_one 64) O
    probeOneDhEufOnline
  have hSalt : Fintype.card (BitString 8) = 256 := by norm_num [BitString.card]
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  rw [hSalt, hTag, heq] at hb
  rw [heq]
  norm_num at hb hp ⊢
  exact ⟨hp.1, by linarith⟩

/-- Non-vacuity witness 2: closed `T = 1` concrete `BF-ROM` CDH-extraction EUF-CMA bound
(`P = 4 < 64 = |G|`, `|Tag| = 16 < 64 = qMod`, `0 < Pr[ExtractCDH] <= 1 / 128`, `< 1 / 4`). -/
private example :
    let O : BitFixingOracle (SaltedDVSDomain (BitString 8) (ZMod 64) Bool) (BitString 4) 4 :=
      { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ _ => false }
    0 < (Game.succProbability (bfromGame O (saltedDvsExtractCDHExperiment 64 (1 : ZMod 64) 1 1)
      probeOneDhEufOnline) : ℝ) ∧
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment 64 (1 : ZMod 64) 1)
      probeOneDhEufOnline) : ℝ) < 1 / 4 := by
  intro O
  have hp := oneProdProb_pos_and_le 64
  have heq := succProb_probeOneDhEuf_extractCDH_eq O
  have hb := bfrom_saltedDvsEuf_le_cdh_of_injective (q := 1) (T := 1) (1 : ZMod 64)
    (injective_smul_one 64) O probeOneDhEufOnline isQueryBounded_probeOneDhEufOnline
  have hSalt : Fintype.card (BitString 8) = 256 := by norm_num [BitString.card]
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  rw [hSalt, hTag, heq] at hb
  rw [heq]
  norm_num at hb hp ⊢
  exact ⟨by linarith, by linarith⟩

/-- Non-vacuity witness 3: closed `T = 1` concrete `AI-ROM` EUF-CMA bound (`S = 4 > 0`,
`P = 32 < 64 = |G|`, `|Tag| = 16 < 64 = qMod`, `0 < eps = 1 / 64`, strictly `< 1 / 2`). -/
private example :
    let A : SaltedDvsAdversary (BitString 12) (ZMod 64) Bool (BitString 4) Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeOneDhEufOnline }
    (Game.succProbability (saltedDvsEufGame 64 (1 : ZMod 64) 1 A) : ℝ) < 1 / 2 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeOneDhEufOnline
  have hb := airom_saltedDvsEuf_le_two_of_injective_of_hit_le (q := 1) (T := 1) (P := 32)
    (slack := 4) (ε := 1 / 64) (1 : ZMod 64) (injective_smul_one 64) A hA (by norm_num)
    (by norm_num) fun O _ => by
      rw [succProb_probeOneDhEuf_hit_eq O]
      simpa using (oneProdProb_pos_and_le 64).2
  have hSalt : Fintype.card (BitString 12) = 4096 := by norm_num [BitString.card]
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hTag, h2pow] at hb
  norm_num at hb ⊢
  linarith

/-- Non-vacuity witness 4: closed `T = 1` concrete `AI-ROM` CDH-extraction EUF-CMA bound
(`S = 4 > 0`, `P = 32 < 64 = |G|`, `|Tag| = 16 < 64 = qMod`, `0 < eps = 1 / 128`, `< 1 / 2`). -/
private example :
    let A : SaltedDvsAdversary (BitString 12) (ZMod 64) Bool (BitString 4) Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeOneDhEufOnline }
    (Game.succProbability (saltedDvsEufGame 64 (1 : ZMod 64) 1 A) : ℝ) < 1 / 2 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeOneDhEufOnline
  have hb := airom_saltedDvsEuf_le_two_of_injective_of_cdh_le (q := 1) (T := 1) (P := 32)
    (slack := 4) (ε := 1 / 128) (1 : ZMod 64) (injective_smul_one 64) A hA (by norm_num)
    (by norm_num) fun O _ => by
      rw [succProb_probeOneDhEuf_extractCDH_eq O]
      have hp := (oneProdProb_pos_and_le 64).2
      norm_num at hp ⊢
      linarith
  have hSalt : Fintype.card (BitString 12) = 4096 := by norm_num [BitString.card]
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hTag, h2pow] at hb
  norm_num at hb ⊢
  linarith

/-- Non-vacuity witness 5: closed `T = 1` pure-ROM (`S = 0`) EUF-CMA bound strictly `< 1 / 4`. -/
private example :
    let A : SaltedDvsAdversary (BitString 4) (ZMod 64) Bool (BitString 4) Unit 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => probeOneDhEufOnline }
    (Game.succProbability (saltedDvsEufGame 64 (1 : ZMod 64) 1 A) : ℝ) < 1 / 4 := by
  intro A
  have hb := airom_saltedDvsEuf_zero_le (qMod := 64) (q := 1) (1 : ZMod 64) A
  let v₀ : SaltedDVSDomain (BitString 4) (ZMod 64) Bool → BitString 4 := fun _ _ => false
  have hh : (Game.succProbability (saltedDvsHitGame 64 (1 : ZMod 64) 1 A) : ℝ) ≤ 1 / 64 := by
    rw [saltedDvsHitGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
      succProb_probeOneDhEuf_hit_eq (P := 0) ⟨∅, le_rfl, v₀⟩]
    simpa using (oneProdProb_pos_and_le 64).2
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  rw [hTag] at hb
  norm_num at hb hh ⊢
  linarith

/-- Non-vacuity witness 6: closed `T = 1` pure-ROM (`S = 0`) CDH-extraction EUF-CMA bound
strictly `< 1 / 4`. -/
private example :
    let A : SaltedDvsAdversary (BitString 4) (ZMod 64) Bool (BitString 4) Unit 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => probeOneDhEufOnline }
    (Game.succProbability (saltedDvsEufGame 64 (1 : ZMod 64) 1 A) : ℝ) < 1 / 4 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeOneDhEufOnline
  have hb := airom_saltedDvsEuf_zero_le_cdh (qMod := 64) (q := 1) (T := 1) (1 : ZMod 64) A hA
  let v₀ : SaltedDVSDomain (BitString 4) (ZMod 64) Bool → BitString 4 := fun _ _ => false
  have hc : (Game.succProbability (saltedDvsExtractCDHGame 64 (1 : ZMod 64) 1 1 A) : ℝ) ≤
      1 / 128 := by
    rw [saltedDvsExtractCDHGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
      succProb_probeOneDhEuf_extractCDH_eq (P := 0) ⟨∅, le_rfl, v₀⟩]
    have hp := (oneProdProb_pos_and_le 64).2
    norm_num at hp ⊢
    linarith
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  rw [hTag] at hb
  norm_num at hb hc ⊢
  linarith

private theorem negligible_salt_div_exp :
    Negligible fun n =>
      ((n + 1 : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString (n + 1)) : ℝ≥0) * ((2 ^ (n + 2) : ℕ) : ℝ≥0) ^ 2) := by
  have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString (n + 1)) : ℝ≥0) * ((2 ^ (n + 2) : ℕ) : ℝ≥0) ^ 2) ≤
      ((n + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))
  negligible using hle

private theorem negligible_inv_two_pow_succ :
    Negligible fun n => (1 : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0) := by
  have hle : ∀ n : ℕ, (1 : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0) ≤
      ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by simp [div_eq_mul_inv]
  negligible using hle

private theorem negligible_inv_two_pow_add_two :
    Negligible fun n => (1 : ℝ≥0) / ((2 ^ (n + 2) : ℕ) : ℝ≥0) := by
  have hle : ∀ n : ℕ, (1 : ℝ≥0) / ((2 ^ (n + 2) : ℕ) : ℝ≥0) ≤ ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
    simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  negligible using hle

private theorem eventually_poly_lt_two_pow (d : ℕ) :
    ∀ᶠ n in Filter.atTop,
      (n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) <
        Fintype.card (ZMod (2 ^ (n + 2))) := by
  have hneg : Negligible fun n =>
      (((n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ (n + 2))⁻¹ := by
    have hpoly : PolynomiallyBounded fun n =>
        (n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) := by fun_prop
    have hbase : Negligible fun n => ((2 : ℝ≥0) ^ (n + 2))⁻¹ := by
      simpa only [one_div, Nat.cast_pow, Nat.cast_ofNat] using negligible_inv_two_pow_add_two
    simpa only [mul_comm] using hbase.polynomiallyBounded_mul hpoly
  filter_upwards [(hneg 0).eventually (gt_mem_nhds one_pos)] with n hn
  rw [ZMod.card]
  have hlt1 : (((n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) : ℕ) : ℝ≥0) *
      ((2 : ℝ≥0) ^ (n + 2))⁻¹ < 1 := by
    simpa only [pow_zero, one_mul] using hn
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ (n + 2) := by positivity
  have hmul : (((n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) : ℕ) : ℝ≥0) <
      (2 : ℝ≥0) ^ (n + 2) := by
    calc (((n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) : ℕ) : ℝ≥0)
        = (((n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) : ℕ) : ℝ≥0) *
            (((2 : ℝ≥0) ^ (n + 2))⁻¹ * (2 : ℝ≥0) ^ (n + 2)) := by
          rw [inv_mul_cancel₀ hpos.ne', mul_one]
      _ = (((n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) : ℕ) : ℝ≥0) *
            ((2 : ℝ≥0) ^ (n + 2))⁻¹ * (2 : ℝ≥0) ^ (n + 2) := (mul_assoc _ _ _).symm
      _ < 1 * (2 : ℝ≥0) ^ (n + 2) := mul_lt_mul_of_pos_right hlt1 hpos
      _ = (2 : ℝ≥0) ^ (n + 2) := one_mul _
  exact_mod_cast hmul

/-- Non-vacuity witness 7: closed asymptotic `T = 1` strong DVS PRF witness over exponential-size
groups `ZMod (2 ^ (n + 2))` querying honest-slice `dh = 1` (`0 < Pr[Hit] <= 1 / 2 ^ (n + 2)`,
`|Tag n| < |G n|`, and `P_d(n) < |G n|` eventually for every `d`). -/
private example :
    let A (n : ℕ) : SaltedDvsPrfAdversary (BitString (n + 1)) (ZMod (2 ^ (n + 2))) Bool
        (BitString (n + 1)) Unit (n + 1) :=
      { preprocess := fun _ _ => false, online := fun _ => probeOneDhPrfOnline }
    (∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      (n + 1) ^ (d + 1) * ((n + 1) + n + 1) * ((1 + 1) * (1 + 1)) <
        Fintype.card (ZMod (2 ^ (n + 2)))) ∧
    (∀ n, 0 < oneProdProb (2 ^ (n + 2)) ∧
      oneProdProb (2 ^ (n + 2)) ≤ 1 / ((2 ^ (n + 2) : ℕ) : ℝ)) ∧
    Negligible fun n =>
      Game.advantage (saltedDvsPrfRealGame (2 ^ (n + 2)) (1 : ZMod (2 ^ (n + 2))) 1 (A n))
        (saltedDvsPrfIdealGame (2 ^ (n + 2)) (1 : ZMod (2 ^ (n + 2))) 1 (A n)) := by
  intro A
  refine ⟨eventually_poly_lt_two_pow, fun n => oneProdProb_pos_and_le (2 ^ (n + 2)), ?_⟩
  refine negligible_airom_saltedDvsPrf_of_injective_of_hit_le (qMod := fun n => 2 ^ (n + 2))
    (fun n => (1 : ZMod (2 ^ (n + 2))))
    (.of_forall fun n => injective_smul_one (2 ^ (n + 2)))
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) negligible_salt_div_exp
    (ε := fun _ n => (1 : ℝ≥0) / ((2 ^ (n + 2) : ℕ) : ℝ≥0))
    (fun _ => negligible_inv_two_pow_add_two) A
    (.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeOneDhPrfOnline)
    fun _ => .of_forall fun n O _ => NNReal.coe_le_coe.mp <| by
      rw [succProb_probeOneDhPrf_hit_eq O]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
        (oneProdProb_pos_and_le (2 ^ (n + 2))).2

/-- Non-vacuity witness 8: closed asymptotic `T = 1` EUF-CMA hitting-form witness over
`ZMod (2 ^ (n + 2))` querying honest-slice `dh = 1` (`0 < Pr[Hit] <= 1 / 2 ^ (n + 2)`,
`|Tag n| < |G n|`, and `P n < |G n|` eventually). -/
private example :
    let A (n : ℕ) : SaltedDvsAdversary (BitString (n + 1)) (ZMod (2 ^ (n + 2))) Bool
        (BitString (n + 1)) Unit (n + 1) :=
      { preprocess := fun _ _ => false, online := fun _ => probeOneDhEufOnline }
    (∀ᶠ n in Filter.atTop,
      ((n + 1) + (n + 1)) * ((1 + 1) * (1 + 1)) < Fintype.card (ZMod (2 ^ (n + 2)))) ∧
    Negligible fun n =>
      Game.succProbability (saltedDvsEufGame (2 ^ (n + 2)) (1 : ZMod (2 ^ (n + 2))) 1 (A n)) := by
  intro A
  refine ⟨by
    filter_upwards [eventually_poly_lt_two_pow 0] with n hn
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by
      rw [← Nat.add_assoc]
      exact (Nat.le_mul_of_pos_left ((n + 1) + n + 1) (Nat.succ_pos n)).trans_eq
        (by rw [zero_add, pow_one]))) hn, ?_⟩
  refine negligible_airom_saltedDvsEuf_of_injective_of_hit_le (qMod := fun n => 2 ^ (n + 2))
    (fun n => (1 : ZMod (2 ^ (n + 2))))
    (.of_forall fun n => injective_smul_one (2 ^ (n + 2)))
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) negligible_salt_div_exp
    negligible_inv_two_pow_succ negligible_inv_two_pow_add_two A
    (.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeOneDhEufOnline)
    (.of_forall fun n O _ => NNReal.coe_le_coe.mp <| by
      rw [succProb_probeOneDhEuf_hit_eq O]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
        (oneProdProb_pos_and_le (2 ^ (n + 2))).2)

/-- Non-vacuity witness 9: closed asymptotic `T = 1` EUF-CMA CDH-extraction witness over
`ZMod (2 ^ (n + 2))` querying honest-slice `dh = 1` (`0 < Pr[ExtractCDH] <= 1 / (2 * 2 ^ (n + 2))`,
`|Tag n| < |G n|`, and `P n < |G n|` eventually). -/
private example :
    let A (n : ℕ) : SaltedDvsAdversary (BitString (n + 1)) (ZMod (2 ^ (n + 2))) Bool
        (BitString (n + 1)) Unit (n + 1) :=
      { preprocess := fun _ _ => false, online := fun _ => probeOneDhEufOnline }
    (∀ᶠ n in Filter.atTop,
      ((n + 1) + (n + 1)) * ((1 + 1) * (1 + 1)) < Fintype.card (ZMod (2 ^ (n + 2)))) ∧
    Negligible fun n =>
      Game.succProbability (saltedDvsEufGame (2 ^ (n + 2)) (1 : ZMod (2 ^ (n + 2))) 1 (A n)) := by
  intro A
  refine ⟨by
    filter_upwards [eventually_poly_lt_two_pow 0] with n hn
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by
      rw [← Nat.add_assoc]
      exact (Nat.le_mul_of_pos_left ((n + 1) + n + 1) (Nat.succ_pos n)).trans_eq
        (by rw [zero_add, pow_one]))) hn, ?_⟩
  refine negligible_airom_saltedDvsEuf_of_injective_of_cdh_le (qMod := fun n => 2 ^ (n + 2))
    (fun n => (1 : ZMod (2 ^ (n + 2))))
    (.of_forall fun n => injective_smul_one (2 ^ (n + 2)))
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) negligible_salt_div_exp
    negligible_inv_two_pow_succ negligible_inv_two_pow_add_two A
    (.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeOneDhEufOnline)
    (.of_forall fun n O _ => NNReal.coe_le_coe.mp <| by
      rw [succProb_probeOneDhEuf_extractCDH_eq O]
      have hp := (oneProdProb_pos_and_le (2 ^ (n + 2))).2
      have hnn : 0 ≤ 1 / ((2 ^ (n + 2) : ℕ) : ℝ) := by positivity
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
        (by linarith : 2⁻¹ * oneProdProb (2 ^ (n + 2)) ≤ 1 / ((2 ^ (n + 2) : ℕ) : ℝ)))

/-- Concrete adaptive non-transferability distinguisher reading every challenge field. -/
private noncomputable def nonTransferProbeAdversary :
    SaltedDvsNonTransferAdversary (BitString 4) (ZMod 3) Bool (BitString 4) Unit 3 4 where
  preprocess _ _ := false
  online _ c :=
    match c.reply with
    | none =>
      ProbOracleComp.query
        (c.salt, ⟨c.pkSigner, c.skVerifier • (1 : ZMod 3), c.skVerifier • c.pkSigner⟩, false) >>=
        fun _ => pure (.sign false ())
    | some ((), _) => pure (.guess true)

/-- Non-vacuity witness 10: adaptive non-transferability distinguisher has exact advantage `0`. -/
private example :
    Game.advantage (saltedDvsNonTransferRealGame 3 (1 : ZMod 3) 1 nonTransferProbeAdversary)
      (saltedDvsNonTransferSimGame 3 (1 : ZMod 3) 1 nonTransferProbeAdversary) = 0 :=
  advantage_saltedDvsNonTransfer_eq_zero 3 (1 : ZMod 3) 1 nonTransferProbeAdversary

end Cslib.Crypto.AIROM.SaltedDVS
