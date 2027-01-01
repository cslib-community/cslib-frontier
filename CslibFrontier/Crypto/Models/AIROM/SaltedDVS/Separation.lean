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
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted SDVS Preprocessing Break, Concrete Separation, and Non-Vacuity Witnesses

This module proves that salting is necessary against large preprocessing advice for DH-based Strong
Designated-Verifier Signatures: when `Salt = Unit` and `|G| * |G| * tagLen ≤ S` (requiring no
injectivity hypothesis on `k ↦ k • g`), a zero-RO-query preprocessing adversary stores the full
tag `H ((), ⟨pkS, pkV, dh(pkS, pkV)⟩, m0)` for every `(pkS, pkV) : G × G`:

* `unsaltedDvsTableAdversary` forges `m0` in the unsalted EUF-CMA game with exact probability `1`
  using `0` RO queries and `0` signing queries.
* `unsaltedDvsPrfTableAdversary` distinguishes the unsalted signing oracle from a uniform random
  function with exact advantage `1 - 1 / 2 ^ tagLen` using `0` RO queries and `1` signing query.

Instantiating at `qMod = 3`, `G = ZMod 3`, `g = 1`, `M = Bool`, `Tag = BitString 4`, `S = 36`,
and `q = 1` separates unsalted (`1` EUF-CMA forgery probability and `15 / 16` PRF advantage) from
salted (`Salt = BitString 20`, strictly `< 1 / 4` in EUF-CMA at both `T = 0` unconditionally and
`T = 1` for bounded-hit adversaries, and `< 1 / 4` in PRF at `T = 0`). Closed `T = 1` non-vacuity
witnesses exercise every concrete `BF-ROM`, `AI-ROM`, pure-ROM (`S = 0`), and asymptotic
`Negligible` bound as well as perfect non-transferability.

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
    H ((), ⟨pkS, pkV, (h.choose * h.choose_spec.choose) • g⟩, m0)
  else fun _ => false

private theorem dhTag_smul {G M : Type} {qMod tagLen : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (m0 : M)
    (H : SaltedDVSDomain Unit G M → BitString tagLen) (skS skV : ZMod qMod) :
    dhTag qMod g m0 H (skS • g) (skV • g) = H ((), honestSliceKey g skS skV, m0) := by
  have hex : ∃ s v : ZMod qMod, s • g = skS • g ∧ v • g = skV • g := ⟨skS, skV, rfl, rfl⟩
  simp only [dhTag, dite_eq_left hex, honestSliceKey]
  obtain ⟨hs, hv⟩ := hex.choose_spec.choose_spec
  have hdh : (hex.choose * hex.choose_spec.choose) • g = (skS * skV) • g :=
    calc (hex.choose * hex.choose_spec.choose) • g
        = hex.choose • (hex.choose_spec.choose • g) := mul_smul _ _ _
      _ = hex.choose • (skV • g) := congrArg (hex.choose • ·) hv
      _ = (hex.choose * skV) • g := (mul_smul _ _ _).symm
      _ = (skV * hex.choose) • g := by rw [mul_comm]
      _ = skV • (hex.choose • g) := mul_smul _ _ _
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
`H ((), ⟨pkS, pkV, dh(pkS, pkV)⟩, m0)` for every `(pkS, pkV) : G × G` in `S ≥ |G|² * tagLen`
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

/-- **Unsalted EUF-CMA Break.** With `S ≥ |G|² * tagLen` advice bits and `0` RO queries,
`unsaltedDvsTableAdversary` forges `m0` with exact probability `1` for every `q : ℕ`. -/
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
`H ((), ⟨pkS, pkV, dh(pkS, pkV)⟩, m0)` in `S ≥ |G|² * tagLen` advice bits, querying the signing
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
    cases c.reply <;> exact .pure _ 0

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

/-- **Unsalted Strong DVS PRF Break.** With `S ≥ |G|² * tagLen` advice bits, `0` RO queries, and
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

private theorem injective_smul_one_3 :
    Function.Injective (fun k : ZMod 3 => k • (1 : ZMod 3)) := by
  have h1 : ∀ z : ZMod 3, z • (1 : ZMod 3) = z := by decide
  intro x y h
  simpa only [h1] using h

private theorem dvs_sep_euf_arith {P : ℕ} {ε adv : ℝ} (hP : (P : ℝ) ≤ 160) (hε : ε ≤ 1 / 64)
    (h : adv ≤ 2 * ((P : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (3 : ℝ) ^ 2) +
        1 / (Fintype.card (BitString 4) : ℝ) + ε) + (2 : ℝ) ^ (-(4 : ℝ))) :
    adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hTag, h2pow] at h
  norm_num at h ⊢
  linarith

/-- **Salted vs. Unsalted SDVS Separation Witness.** At `qMod = 3`, `G = ZMod 3`, `g = 1`,
`M = Bool`, `Tag = BitString 4`, `S = 36`, and `q = 1`:
1. On `Salt = Unit`, `unsaltedDvsTableAdversary` makes `0` RO queries and forges with exact
   probability `1` (`≥ 1 / 2`), and `unsaltedDvsPrfTableAdversary` distinguishes with exact
   advantage `15 / 16` (`≥ 1 / 2`).
2. On `Salt = BitString 20`, every `(36, 0)`-`AI-ROM` adversary achieves `< 1 / 4` unconditionally
   in both EUF-CMA and strong DVS PRF, and every `(36, 1)`-`AI-ROM` EUF-CMA adversary with
   `P = 160` `BF-ROM` hit probability `≤ 1 / 64` achieves `< 1 / 4`. -/
public theorem salted_vs_unsalted_dvs_separation :
    (∃ (hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) * 4 ≤ 36),
      (unsaltedDvsTableAdversary (qMod := 3) (1 : ZMod 3) false hS).IsQueryBounded 0 ∧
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
      (A : SaltedDvsAdversary (BitString 20) (ZMod 3) Bool (BitString 4) State 36),
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedDVSDomain (BitString 20) (ZMod 3) Bool) (BitString 4) 160)
        (σ : BitString 36),
        (Game.succProbability (bfromGame O (saltedDvsHitExperiment 3 (1 : ZMod 3) 1)
          (A.online σ)) : ℝ) ≤ 1 / 64) →
      (Game.succProbability (saltedDvsEufGame 3 (1 : ZMod 3) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedDvsPrfAdversary (BitString 20) (ZMod 3) Bool (BitString 4) State 36),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedDvsPrfRealGame 3 (1 : ZMod 3) 1 A)
        (saltedDvsPrfIdealGame 3 (1 : ZMod 3) 1 A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) * 4 ≤ 36 := by simp [ZMod.card]
  refine ⟨⟨hS, isQueryBounded_unsaltedDvsTableAdversary _ _ hS,
      succProbability_unsaltedDvsTableAdversary_eq_one _ _ 1 hS, ?_⟩, ?_, ?_, ?_⟩
  · have h := advantage_unsaltedDvsPrfTableAdversary_eq (qMod := 3) (1 : ZMod 3) false 0 hS
    norm_num at h ⊢
    exact h
  · intro State A hA
    exact dvs_sep_euf_arith (P := 80) (ε := 0) (by norm_num) (by norm_num) <|
      airom_saltedDvsEuf_le_two_of_injective (q := 1) (T := 0) (P := 80) (slack := 4) (ε := 0)
        (1 : ZMod 3) injective_smul_one_3 A hA (by norm_num) (by norm_num) fun O σ => by
          rw [succProbability_saltedDvsHitExperiment_eq_zero_of_zero_queries (1 : ZMod 3) O
            (hA.online_bounded σ)]
          simp
  · intro State A hA hHit
    exact dvs_sep_euf_arith (P := 160) (ε := 1 / 64) le_rfl le_rfl <|
      airom_saltedDvsEuf_le_two_of_injective (q := 1) (T := 1) (P := 160) (slack := 4)
        (ε := 1 / 64) (1 : ZMod 3) injective_smul_one_3 A hA (by norm_num) (by norm_num) hHit
  · intro State A hA
    have hb := airom_saltedDvsPrf_le_of_injective (q := 1) (T := 0) (P := 2048) (slack := 4)
      (ε := 0) (1 : ZMod 3) injective_smul_one_3 A hA (by norm_num) (by norm_num) fun O σ => by
        rw [succProbability_saltedDvsPrfHitExperiment_eq_zero_of_zero_queries (1 : ZMod 3) O
          (hA.online_bounded σ)]
        simp
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
    rw [hSalt, h2pow] at hb
    norm_num at hb ⊢
    linarith

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

/-- Concrete `1`-RO-query EUF-CMA online adversary over `ZMod 17` that reads every field of
`SaltedDvsChallenge`, guesses `dh = 0`, queries `(salt, ⟨pkS, pkV, 0⟩, false)`, and forges. -/
private noncomputable def probeZeroDhOnline {Salt : Type} :
    SaltedDvsOnline Salt (ZMod 17) Bool (BitString 4) Unit :=
  fun c =>
    match c.reply with
    | none =>
      ProbOracleComp.query (c.salt, ⟨c.pkSigner, c.pkVerifier, 0⟩, false) >>= fun tag =>
        pure (.forge false tag)
    | some _ => pure (.forge false (fun _ => false))

private theorem isQueryBounded_probeZeroDhOnline {Salt : Type} :
    ∀ c, (probeZeroDhOnline (Salt := Salt) c).IsQueryBounded 1 := fun c => by
  dsimp only [probeZeroDhOnline]
  cases c.reply
  · exact ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  · exact .pure _ 1

private theorem injective_smul_one_17 :
    Function.Injective (fun k : ZMod 17 => k • (1 : ZMod 17)) := by
  have h1 : ∀ z : ZMod 17, z • (1 : ZMod 17) = z := by decide
  intro x y h
  simpa only [h1] using h

private theorem prob_zero_prod_17_le :
    ((17 : ℝ) ^ 2)⁻¹ * ∑ skS : ZMod 17, ∑ skV : ZMod 17,
      (if skS * skV = 0 then (1 : ℝ) else 0) ≤ 2 / 17 := by
  have hcnt : (∑ skS : ZMod 17, ∑ skV : ZMod 17,
      if skS * skV = 0 then (1 : ℕ) else 0) = 33 := by decide
  have hcntR : (∑ skS : ZMod 17, ∑ skV : ZMod 17,
      if skS * skV = 0 then (1 : ℝ) else 0) = 33 := by exact_mod_cast hcnt
  rw [hcntR]
  norm_num

private theorem run_logHandler_run {Q R : Type} (H : Q → R) (q : Q) (s : List (Q × R)) :
    ((logHandler q).run s).run (fun d => pure (H d)) = pure (H q, s ++ [(q, H q)]) := by
  simp only [logHandler, StateT.run, run_bind, run_query, run_pure, pure_bind]

private theorem succProb_probeZeroDh_hit_le {Salt : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt (ZMod 17) Bool) (BitString 4) P) :
    (Game.succProbability (bfromGame O (saltedDvsHitExperiment 17 (1 : ZMod 17) 1)
      probeZeroDhOnline) : ℝ) ≤ 2 / 17 := by
  have h17 : ∀ z : ZMod 17, z • (1 : ZMod 17) = z := by decide
  have hfiber (H : SaltedDVSDomain Salt (ZMod 17) Bool → BitString 4) (a : Salt)
      (skS skV : ZMod 17) (f : Bool → BitString 4) :
      Pr[(((simulateState logHandler
        (saltedDvsBlindExecLoop a (skS • (1 : ZMod 17)) (skV • (1 : ZMod 17)) f
          probeZeroDhOnline 1 [] none)).run []).run fun d => pure (H d)) >>=
        fun z => pure (z.2.any fun e =>
          let (qa, qk, _) := e.1
          decide (qa = a ∧ qk = honestSliceKey (1 : ZMod 17) skS skV))] =
      if skS * skV = 0 then 1 else 0 := by
    simp only [saltedDvsBlindExecLoop, probeZeroDhOnline, simulateState_bind, simulateState_query,
      simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind, run_logHandler_run, run_pure,
      pure_bind, List.nil_append, List.any_cons, List.any_nil, Bool.or_false, honestSliceKey,
      SaltedDvsSliceKey.mk.injEq, h17, true_and]
    by_cases h0 : skS * skV = 0
    · simp [h0]
    · simp [h0, Ne.symm h0]
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le O.toPMF _ (2 / 17) fun H => ?_
  simp only [saltedDvsHitExperiment, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
    ZMod.card]
  have hf_sum (a : Salt) (skS skV : ZMod 17) :
      (Fintype.card (Bool → BitString 4) : ℝ)⁻¹ *
        ∑ f : Bool → BitString 4, Pr[(((simulateState logHandler
          (saltedDvsBlindExecLoop a (skS • (1 : ZMod 17)) (skV • (1 : ZMod 17)) f
            probeZeroDhOnline 1 [] none)).run []).run fun d => pure (H d)) >>=
          fun z => pure (z.2.any fun e =>
            let (qa, qk, _) := e.1
            decide (qa = a ∧ qk = honestSliceKey (1 : ZMod 17) skS skV))] =
        if skS * skV = 0 then 1 else 0 := by
    simp_rw [hfiber H a skS skV]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
  simp_rw [run_pure, hf_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity),
    ← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← sq]
  have h17p := prob_zero_prod_17_le
  norm_num at h17p ⊢
  linarith

/-- Non-vacuity witness 1: closed `T = 1` concrete `BF-ROM` EUF-CMA bound strictly `< 1 / 2`. -/
private example :
    let O : BitFixingOracle (SaltedDVSDomain (BitString 8) (ZMod 17) Bool) (BitString 4) 4 :=
      { fixed := ∅, card_le := Nat.zero_le 4, vals := fun _ _ => false }
    (Game.succProbability (bfromGame O (saltedDvsEufExperiment 17 (1 : ZMod 17) 1)
      probeZeroDhOnline) : ℝ) < 1 / 2 := by
  intro O
  have hb := bfrom_saltedDvsEuf_le_of_injective (q := 1) (1 : ZMod 17) injective_smul_one_17 O
    probeZeroDhOnline
  have hh := succProb_probeZeroDh_hit_le O
  have hSalt : Fintype.card (BitString 8) = 256 := by norm_num [BitString.card]
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  rw [hSalt, hTag] at hb
  norm_num at hb hh ⊢
  linarith

/-- Non-vacuity witness 2: closed `T = 1` concrete `AI-ROM` EUF-CMA bound (`S = 4 > 0`,
`P = 32`, `ε = 2 / 17 > 0`, strictly `< 1 / 2`). -/
private example :
    let A : SaltedDvsAdversary (BitString 12) (ZMod 17) Bool (BitString 4) Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeZeroDhOnline }
    (Game.succProbability (saltedDvsEufGame 17 (1 : ZMod 17) 1 A) : ℝ) < 1 / 2 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeZeroDhOnline
  have hb := airom_saltedDvsEuf_le_two_of_injective (q := 1) (T := 1) (P := 32) (slack := 4)
    (ε := 2 / 17) (1 : ZMod 17) injective_smul_one_17 A hA (by norm_num) (by norm_num)
    fun O _ => succProb_probeZeroDh_hit_le O
  have hSalt : Fintype.card (BitString 12) = 4096 := by norm_num [BitString.card]
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hTag, h2pow] at hb
  norm_num at hb ⊢
  linarith

/-- Non-vacuity witness 3: closed `T = 1` pure-ROM (`S = 0`) EUF-CMA bound strictly `< 1 / 4`. -/
private example :
    let A : SaltedDvsAdversary (BitString 4) (ZMod 17) Bool (BitString 4) Unit 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => probeZeroDhOnline }
    (Game.succProbability (saltedDvsEufGame 17 (1 : ZMod 17) 1 A) : ℝ) < 1 / 4 := by
  intro A
  have hb := airom_saltedDvsEuf_zero_le (qMod := 17) (q := 1) (1 : ZMod 17) A
  let v₀ : SaltedDVSDomain (BitString 4) (ZMod 17) Bool → BitString 4 := fun _ _ => false
  have hh : (Game.succProbability (saltedDvsHitGame 17 (1 : ZMod 17) 1 A) : ℝ) ≤ 2 / 17 := by
    rw [saltedDvsHitGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
    exact succProb_probeZeroDh_hit_le (P := 0) ⟨∅, le_rfl, v₀⟩
  have hTag : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  rw [hTag] at hb
  norm_num at hb hh ⊢
  linarith

private theorem add_one_ne_self_zmod (n : ℕ) (x : ZMod (n + 2)) : x + 1 ≠ x := fun h => by
  have h10 : (1 : ZMod (n + 2)) = 0 := by linear_combination h
  have hdvd : (n + 2) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (n + 2)).mp h10
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)

private theorem negligible_salt_div_zmod :
    Negligible fun n =>
      ((n + 1 : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * ((n + 2 : ℕ) : ℝ≥0) ^ 2) := by
  have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * ((n + 2 : ℕ) : ℝ≥0) ^ 2) ≤
      ((n + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr (by omega)))
  negligible using hle

/-- `1`-RO-query PRF adversary over `ZMod (n + 2)` querying shifted `pkSigner + 1`. -/
private noncomputable def probeShiftPrfOnline (n : ℕ) {Salt Tag : Type} :
    SaltedDvsPrfOnline Salt (ZMod (n + 2)) Bool Tag Unit := fun c =>
  match c.reply with
  | none =>
    ProbOracleComp.query (c.salt, ⟨c.pkSigner + 1, c.pkVerifier, 0⟩, false) >>= fun _ =>
      pure (.guess false)
  | some _ => pure (.guess false)

private theorem succProb_probeShiftPrf_hit_eq_zero (n : ℕ) {Salt Tag : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedDVSDomain Salt (ZMod (n + 2)) Bool) Tag P) :
    Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment (n + 2) (1 : ZMod (n + 2)) 1)
      (probeShiftPrfOnline n)) = 0 := by
  have hgame : bfromGame O (saltedDvsPrfHitExperiment (n + 2) (1 : ZMod (n + 2)) 1)
      (probeShiftPrfOnline n) = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedDvsPrfHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skS _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skV _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun f _ => by
              simp only [saltedDvsPrfIdealLoop, probeShiftPrfOnline, simulateState_bind,
                simulateState_query, simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind,
                run_logHandler_run, run_pure, pure_bind, List.nil_append, List.any_cons,
                List.any_nil, Bool.or_false, honestSliceKey, SaltedDvsSliceKey.mk.injEq,
                add_one_ne_self_zmod n (skS • (1 : ZMod (n + 2))), false_and, and_false,
                decide_false, ProbComp.eval_pure, PMF.pure_bind]).trans
              (PMF.bind_const _ _)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- Non-vacuity witness 4: closed asymptotic `T = 1` strong DVS PRF witness (`S n = n + 1`). -/
private example :
    let A (n : ℕ) : SaltedDvsPrfAdversary (BitString n) (ZMod (n + 2)) Bool (BitString n)
        Unit (n + 1) :=
      { preprocess := fun _ _ => false, online := fun _ => probeShiftPrfOnline n }
    Negligible fun n =>
      Game.advantage (saltedDvsPrfRealGame (n + 2) (1 : ZMod (n + 2)) 1 (A n))
        (saltedDvsPrfIdealGame (n + 2) (1 : ZMod (n + 2)) 1 (A n)) := by
  intro A
  refine negligible_airom_saltedDvsPrf_of_injective (qMod := fun n => n + 2)
    (fun n => (1 : ZMod (n + 2)))
    (.of_forall fun n x y h => by simpa [smul_eq_mul] using h)
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) negligible_salt_div_zmod
    (ε := fun _ _ => 0) (fun _ => by negligible) A
    (.of_forall fun n => AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A, probeShiftPrfOnline]
      cases c.reply
      · exact ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
      · exact .pure _ 1)
    fun _ => .of_forall fun n O _ => by rw [succProb_probeShiftPrf_hit_eq_zero n O]

/-- `1`-RO-query EUF-CMA adversary over `ZMod (n + 2)` querying shifted `pkSigner + 1`. -/
private noncomputable def probeShiftEufOnline (n : ℕ) {Salt Tag : Type} :
    SaltedDvsOnline Salt (ZMod (n + 2)) Bool Tag Unit := fun c =>
  ProbOracleComp.query (c.salt, ⟨c.pkSigner + 1, c.pkVerifier, 0⟩, false) >>= fun tag =>
    pure (.forge false tag)

private theorem succProb_probeShiftEuf_hit_eq_zero (n : ℕ) {Salt Tag : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {P : ℕ} (O : BitFixingOracle (SaltedDVSDomain Salt (ZMod (n + 2)) Bool) Tag P) :
    Game.succProbability (bfromGame O (saltedDvsHitExperiment (n + 2) (1 : ZMod (n + 2)) 1)
      (probeShiftEufOnline n)) = 0 := by
  have hgame : bfromGame O (saltedDvsHitExperiment (n + 2) (1 : ZMod (n + 2)) 1)
      (probeShiftEufOnline n) = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedDvsHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skS _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skV _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun f _ => by
              simp only [saltedDvsBlindExecLoop, probeShiftEufOnline, simulateState_bind,
                simulateState_query, simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind,
                run_logHandler_run, run_pure, pure_bind, List.nil_append, List.any_cons,
                List.any_nil, Bool.or_false, honestSliceKey, SaltedDvsSliceKey.mk.injEq,
                add_one_ne_self_zmod n (skS • (1 : ZMod (n + 2))), false_and, and_false,
                decide_false, ProbComp.eval_pure, PMF.pure_bind]).trans
              (PMF.bind_const _ _)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- Non-vacuity witness 5: closed asymptotic `T = 1` EUF-CMA instantiation (`S n = n + 1`). -/
private example :
    let A (n : ℕ) : SaltedDvsAdversary (BitString n) (ZMod (n + 2)) Bool (BitString n)
        Unit (n + 1) :=
      { preprocess := fun _ _ => false, online := fun _ => probeShiftEufOnline n }
    Negligible fun n =>
      Game.succProbability (saltedDvsEufGame (n + 2) (1 : ZMod (n + 2)) 1 (A n)) := by
  intro A
  have hTag : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by simp [div_eq_mul_inv]
    negligible using hle
  refine negligible_airom_saltedDvsEuf_of_injective (qMod := fun n => n + 2)
    (fun n => (1 : ZMod (n + 2)))
    (.of_forall fun n x y h => by simpa [smul_eq_mul] using h)
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) negligible_salt_div_zmod hTag
    (ε := fun _ => 0) (by negligible) A
    (.of_forall fun n => AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega))
    (.of_forall fun n O _ => by rw [succProb_probeShiftEuf_hit_eq_zero n O])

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

/-- Non-vacuity witness 6: adaptive non-transferability distinguisher has exact advantage `0`. -/
private example :
    Game.advantage (saltedDvsNonTransferRealGame 3 (1 : ZMod 3) 1 nonTransferProbeAdversary)
      (saltedDvsNonTransferSimGame 3 (1 : ZMod 3) 1 nonTransferProbeAdversary) = 0 :=
  advantage_saltedDvsNonTransfer_eq_zero 3 (1 : ZMod 3) 1 nonTransferProbeAdversary

end Cslib.Crypto.AIROM.SaltedDVS
