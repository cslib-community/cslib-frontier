/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Break, Salted Separation, and Negative Witnesses for Group Key Agreement

This module establishes:

* Zero-RO-query preprocessing adversaries (`unsaltedGroupKATableAdversary` and
  `unsaltedGroupKALRTableAdversary`) breaking unsalted (`Salt = Unit`) `m`-party Burmester-Desmedt
  group key agreement whenever `|G| ^ m <= S`, storing the one-bit table
  `z |-> H((), (testSid, bdTranscript g r), bdSharedSecret g r) 0` indexed by round-1 broadcasts
  `z : ZMod m -> G` (requiring NO injectivity assumption on `k |-> k * g`). Both achieve exact
  advantage `1 / 2` for every `q : Nat`.
* The concrete 3-party `ZMod 3` separation witness `salted_vs_unsalted_group_ka_separation`
  (`m = 3`, `F = G = ZMod 3`, `g = 1`, `Sid = Bool`, `testSid = false`, `kLen = 1`, `q = 1`,
  `S = 27`, `T = 0`): unsalted (`Salt = Unit`) achieves exact advantage `1 / 2` in both
  real-vs-random and left-vs-right, whereas every `(27, 0)`-`AI-ROM` adversary against
  `Salt = BitString 15` achieves advantage strictly below `1 / 4` in both games unconditionally.
* Non-degenerate (`m = 3`, `ZMod 3`, `g = 1`) checked negative witnesses for every public
  experiment and game defined in `CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Defs`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGroupKA.unsaltedGroupKATableAdversary`: zero-RO-query real-vs-random
  preprocessing distinguisher against unsalted (`Salt = Unit`) group key agreement.
* `Cslib.Crypto.AIROM.SaltedGroupKA.unsaltedGroupKALRTableAdversary`: zero-RO-query left-vs-right
  preprocessing distinguisher against unsalted (`Salt = Unit`) group key agreement.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_unsaltedGroupKATableAdversary`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.isQueryBounded_unsaltedGroupKALRTableAdversary`: both
  adversaries make zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedGroupKA.advantage_unsaltedGroupKATableAdversary_realRand_eq`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.advantage_unsaltedGroupKALRTableAdversary_lr_eq`: exact
  distinguishing advantage `1 / 2` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.SaltedGroupKA.salted_vs_unsalted_group_ka_separation`: concrete 3-party
  `ZMod 3` separation (`= 1 / 2` unsalted vs `< 1 / 4` salted in both games).
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted `|G|^m`-Bit Table Distinguishers (No Generator Injectivity Needed) -/

section UnsaltedAttack

variable {F G Sid : Type} {m kLen S : ℕ}
  [CommRing F] [AddCommGroup G] [Module F G] [NeZero m]

private noncomputable def bdFirstBit (F : Type) [CommRing F] [Module F G]
    (g : G) (testSid : Sid)
    (H : SaltedGroupKADomain Unit Sid m G → BitString (kLen + 1)) (z : ZMod m → G) : Bool :=
  open scoped Classical in
  if h : ∃ r : ZMod m → F, bdRound1 g r = z then
    H ⟨(), ⟨testSid, bdTranscript g h.choose⟩, bdSharedSecret g h.choose⟩ 0
  else false

private theorem bdFirstBit_round1 (g : G) (testSid : Sid)
    (H : SaltedGroupKADomain Unit Sid m G → BitString (kLen + 1)) (r : ZMod m → F) :
    bdFirstBit F g testSid H (bdRound1 g r) =
      H ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩ 0 := by
  have hex : ∃ r' : ZMod m → F, bdRound1 g r' = bdRound1 g r := ⟨r, rfl⟩
  simp only [bdFirstBit, dite_eq_left hex]
  rw [bdTranscript_eq_of_round1_eq g hex.choose_spec,
    bdSharedSecret_eq_of_round1_eq g hex.choose_spec]

private noncomputable def bdTableAdvice (F : Type) [CommRing F] [Module F G] [Fintype G]
    (g : G) (testSid : Sid)
    (H : SaltedGroupKADomain Unit Sid m G → BitString (kLen + 1)) : BitString S :=
  fun i =>
    if h : i.val < Fintype.card (ZMod m → G) then
      bdFirstBit F g testSid H ((Fintype.equivFin (ZMod m → G)).symm ⟨i.val, h⟩)
    else false

private theorem bdTableAdvice_lookup [Fintype G] (g : G) (testSid : Sid)
    (H : SaltedGroupKADomain Unit Sid m G → BitString (kLen + 1)) (r : ZMod m → F)
    (hS : Fintype.card G ^ m ≤ S) :
    let idx := Fintype.equivFin (ZMod m → G) (bdRound1 g r)
    have hlt : idx.val < S :=
      lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_fun, ZMod.card] using hS)
    bdTableAdvice (S := S) F g testSid H ⟨idx.val, hlt⟩ =
      H ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩ 0 := by
  intro idx hlt
  have hlt' : idx.val < Fintype.card (ZMod m → G) := idx.isLt
  simp only [bdTableAdvice, dite_eq_left hlt']
  have hsymm : (Fintype.equivFin (ZMod m → G)).symm ⟨idx.val, hlt'⟩ = bdRound1 g r :=
    (Fintype.equivFin (ZMod m → G)).symm_apply_apply (bdRound1 g r)
  rw [hsymm, bdFirstBit_round1]

/-- Zero-RO-query real-vs-random preprocessing adversary against unsalted (`Salt = Unit`)
Burmester-Desmedt group key agreement using `S >= |G| ^ m` advice bits. -/
public noncomputable def unsaltedGroupKATableAdversary (F : Type) [CommRing F] [Module F G]
    [Fintype G] (g : G) (testSid : Sid) (hS : Fintype.card G ^ m ≤ S) :
    SaltedGroupKAAdversary Unit Sid m (kLen + 1) G (BitString (kLen + 1)) Unit S where
  preprocess H := bdTableAdvice F g testSid H
  online σ c :=
    match c.testSession with
    | none => pure (.test ())
    | some ts =>
      let idx := Fintype.equivFin (ZMod m → G) ts.transcript.bd.round1
      have hlt : idx.val < S :=
        lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_fun, ZMod.card] using hS)
      pure (.guess (ts.key 0 == σ ⟨idx.val, hlt⟩))

/-- Zero-RO-query left-vs-right preprocessing adversary against unsalted (`Salt = Unit`)
Burmester-Desmedt group key agreement using `S >= |G| ^ m` advice bits. -/
public noncomputable def unsaltedGroupKALRTableAdversary (F : Type) [CommRing F] [Module F G]
    [Fintype G] (g : G) (testSid : Sid) (hS : Fintype.card G ^ m ≤ S) :
    SaltedGroupKAAdversary Unit Sid m (kLen + 1) G (SessionKeyPair (kLen + 1)) Unit S where
  preprocess H := bdTableAdvice F g testSid H
  online σ c :=
    match c.testSession with
    | none => pure (.test ())
    | some ts =>
      let idx := Fintype.equivFin (ZMod m → G) ts.transcript.bd.round1
      have hlt : idx.val < S :=
        lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_fun, ZMod.card] using hS)
      pure (.guess (ts.key.left 0 == σ ⟨idx.val, hlt⟩))

/-- `unsaltedGroupKATableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedGroupKATableAdversary [Fintype G]
    (g : G) (testSid : Sid) (hS : Fintype.card G ^ m ≤ S) :
    (unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedGroupKATableAdversary]
    cases c.testSession <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedGroupKALRTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedGroupKALRTableAdversary [Fintype G]
    (g : G) (testSid : Sid) (hS : Fintype.card G ^ m ≤ S) :
    (unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedGroupKALRTableAdversary]
    cases c.testSession <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_unsalted_real_eq [Fintype F] [Fintype G] [DecidableEq G]
    [Fintype Sid] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ)
    (hS : Fintype.card G ^ m ≤ S) :
    (Game.succProbability (saltedGroupKARealGame (Salt := Unit) F g testSid q
      (unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS)) : ℝ) = 1 := by
  have hgame : saltedGroupKARealGame (Salt := Unit) F g testSid q
      (unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS) = PMF.pure true := by
    unfold saltedGroupKARealGame airomGame saltedGroupKARealExperiment
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedGroupKAPreLoop]
    dsimp only [unsaltedGroupKATableAdversary]
    rw [run_bind, run_pure, pure_bind, run_bind, run_query, pure_bind, saltedGroupKAPostLoop]
    dsimp only [unsaltedGroupKATableAdversary]
    simp only [run_pure, pure_bind, ProbComp.eval_pure, bdTranscript,
      bdTableAdvice_lookup g testSid H r hS, beq_self_eq_true]
  simp [hgame, Game.coe_succProbability]

private theorem succProb_unsalted_rand_eq [Fintype F] [Fintype G] [DecidableEq G]
    [Fintype Sid] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ)
    (hS : Fintype.card G ^ m ≤ S) :
    (Game.succProbability (saltedGroupKARandGame (Salt := Unit) F g testSid q
      (unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, saltedGroupKARandGame, airomGame, PMF.bind_apply]
  have hrun (H : SaltedGroupKADomain Unit Sid m G → BitString (kLen + 1)) :
      ProbComp.eval ((saltedGroupKARandExperiment F g testSid q
        ((unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS).online
          ((unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS).preprocess H))).run
        fun d => pure (H d)) true = 2⁻¹ := by
    unfold saltedGroupKARandExperiment
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    have hpt (r : ZMod m → F) :
        ProbComp.eval ((saltedGroupKAPreLoop F g () testSid ⟨testSid, bdTranscript g r⟩
          (ProbOracleComp.sample ($ᵗ BitString (kLen + 1)))
          ((unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS).online
            ((unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS).preprocess H))
          q none none).run fun d => pure (H d)) true = 2⁻¹ := by
      rw [saltedGroupKAPreLoop]
      dsimp only [unsaltedGroupKATableAdversary]
      rw [run_bind, run_pure, pure_bind, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      have hpost (u : BitString (kLen + 1)) :
          ProbComp.eval ((saltedGroupKAPostLoop F g () testSid ⟨testSid, bdTranscript g r⟩ u
            (fun c => match c.testSession with
              | none => pure (.test ())
              | some ts =>
                let idx := Fintype.equivFin (ZMod m → G) ts.transcript.bd.round1
                have hlt : idx.val < S :=
                  lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_fun, ZMod.card] using hS)
                pure (.guess (ts.key 0 == bdTableAdvice F g testSid H ⟨idx.val, hlt⟩)))
            q (some ()) none).run fun d => pure (H d)) =
          PMF.pure (u 0 == H ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩ 0) := by
        rw [saltedGroupKAPostLoop]
        simp only [run_pure, pure_bind, ProbComp.eval_pure, bdTranscript,
          bdTableAdvice_lookup g testSid H r hS]
      simp_rw [hpost]
      exact pmf_uniform_first_bit_beq (mLen := kLen) _
    simp_rw [hpt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

/-- **Unsalted Real-vs-Random Constant-Advantage Break.** Exact advantage `1 / 2` with zero RO
queries and `S >= |G| ^ m` advice bits (for every `q : Nat`, with no injectivity assumption on
`k |-> k * g`). -/
public theorem advantage_unsaltedGroupKATableAdversary_realRand_eq [Fintype F] [Fintype G]
    [DecidableEq G] [Fintype Sid] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ)
    (hS : Fintype.card G ^ m ≤ S) :
    (Game.advantage
      (saltedGroupKARealGame (Salt := Unit) F g testSid q
        (unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS))
      (saltedGroupKARandGame (Salt := Unit) F g testSid q
        (unsaltedGroupKATableAdversary (kLen := kLen) F g testSid hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, succProb_unsalted_real_eq, succProb_unsalted_rand_eq]
  norm_num

private theorem succProb_unsalted_lr_eq [Fintype F] [Fintype G] [DecidableEq G]
    [Fintype Sid] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ) (side : Bool)
    (hS : Fintype.card G ^ m ≤ S) :
    (Game.succProbability (saltedGroupKALRGame (Salt := Unit) F g testSid q side
      (unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS)) : ℝ) =
      if side then 1 / 2 else 1 := by
  rw [Game.coe_succProbability, saltedGroupKALRGame, airomGame, PMF.bind_apply]
  have hrun (H : SaltedGroupKADomain Unit Sid m G → BitString (kLen + 1)) :
      ProbComp.eval ((saltedGroupKALRExperiment F g testSid q side
        ((unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS).online
          ((unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS).preprocess H))).run
        fun d => pure (H d)) true = if side then 2⁻¹ else 1 := by
    unfold saltedGroupKALRExperiment
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    have hpt (r : ZMod m → F) :
        ProbComp.eval ((saltedGroupKAPreLoop F g () testSid ⟨testSid, bdTranscript g r⟩
          (do
            let kReal ← ProbOracleComp.query
              ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩
            let kRand ← ProbOracleComp.sample ($ᵗ BitString (kLen + 1))
            return if side then ⟨kRand, kReal⟩ else ⟨kReal, kRand⟩)
          ((unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS).online
            ((unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS).preprocess H))
          q none none).run fun d => pure (H d)) true =
          if side then 2⁻¹ else 1 := by
      rw [saltedGroupKAPreLoop]
      dsimp only [unsaltedGroupKALRTableAdversary]
      simp only [run_bind, run_pure, run_query, run_sample, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      have hpost (u : BitString (kLen + 1)) :
          ProbComp.eval ((saltedGroupKAPostLoop F g () testSid ⟨testSid, bdTranscript g r⟩
            (if side then
                (⟨u, H ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩⟩ :
                  SessionKeyPair (kLen + 1))
              else ⟨H ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩, u⟩)
            (fun (c : SaltedGroupKAChallenge Unit Sid m (kLen + 1) G
                (SessionKeyPair (kLen + 1)) Unit) =>
              match c.testSession with
              | none => pure (.test ())
              | some ts =>
                let idx := Fintype.equivFin (ZMod m → G) ts.transcript.bd.round1
                have hlt : idx.val < S :=
                  lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_fun, ZMod.card] using hS)
                pure (.guess (ts.key.left 0 == bdTableAdvice F g testSid H ⟨idx.val, hlt⟩)))
            q (some ()) none).run fun d => pure (H d)) =
          PMF.pure ((if side then u else H ⟨(), ⟨testSid, bdTranscript g r⟩,
            bdSharedSecret g r⟩) 0 ==
              H ⟨(), ⟨testSid, bdTranscript g r⟩, bdSharedSecret g r⟩ 0) := by
        rw [saltedGroupKAPostLoop]
        cases side <;> simp [run_pure, pure_bind, ProbComp.eval_pure, bdTranscript,
          bdTableAdvice_lookup g testSid H r hS]
      simp_rw [hpost]
      cases side
      · simp [PMF.bind_const]
      · exact pmf_uniform_first_bit_beq (mLen := kLen) _
    simp_rw [hpt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  cases side <;> norm_num

/-- **Unsalted Left-vs-Right Constant-Advantage Break.** Exact advantage `1 / 2` with zero RO
queries and `S >= |G| ^ m` advice bits (for every `q : Nat`). -/
public theorem advantage_unsaltedGroupKALRTableAdversary_lr_eq [Fintype F] [Fintype G]
    [DecidableEq G] [Fintype Sid] [DecidableEq Sid] (g : G) (testSid : Sid) (q : ℕ)
    (hS : Fintype.card G ^ m ≤ S) :
    (Game.advantage
      (saltedGroupKALRGame (Salt := Unit) F g testSid q false
        (unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS))
      (saltedGroupKALRGame (Salt := Unit) F g testSid q true
        (unsaltedGroupKALRTableAdversary (kLen := kLen) F g testSid hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, succProb_unsalted_lr_eq, succProb_unsalted_lr_eq]
  norm_num

end UnsaltedAttack

/-! ### Concrete 3-Party `ZMod 3` Salted-vs-Unsalted Separation Witness -/

private theorem sep_group_ka_arith {adv : ℝ}
    (h : adv ≤ (2048 : ℝ) / (Fintype.card (BitString 15) : ℝ) +
      2 * Real.log 2 * ((27 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (2048 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 15) = 2 ^ 15 := by simp [BitString]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, h2pow] at h
  norm_num at h
  linarith

/-- **Salted vs. Unsalted Group Key Agreement Separation Witness.** On 3-party Burmester-Desmedt
over `F = G = ZMod 3`, `g = 1`, `Sid = Bool`, `testSid = false`, `kLen = 1`, `q = 1`, `S = 27`,
and `T = 0`: unsalted (`Salt = Unit`) achieves exact advantage `1 / 2` in both real-vs-random and
left-vs-right, whereas every `(27, 0)`-`AI-ROM` adversary against `Salt = BitString 15` achieves
advantage strictly below `1 / 4` in both games unconditionally. -/
public theorem salted_vs_unsalted_group_ka_separation :
    (∃ (hS : Fintype.card (ZMod 3) ^ 3 ≤ 27),
      (unsaltedGroupKATableAdversary (G := ZMod 3) (Sid := Bool) (m := 3) (kLen := 0) (S := 27)
        (ZMod 3) (1 : ZMod 3) false hS).IsQueryBounded 0 ∧
      (unsaltedGroupKALRTableAdversary (G := ZMod 3) (Sid := Bool) (m := 3) (kLen := 0) (S := 27)
        (ZMod 3) (1 : ZMod 3) false hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedGroupKARealGame (Salt := Unit) (ZMod 3) (1 : ZMod 3) false 1
          (unsaltedGroupKATableAdversary (G := ZMod 3) (Sid := Bool) (m := 3) (kLen := 0)
            (S := 27) (ZMod 3) (1 : ZMod 3) false hS))
        (saltedGroupKARandGame (Salt := Unit) (ZMod 3) (1 : ZMod 3) false 1
          (unsaltedGroupKATableAdversary (G := ZMod 3) (Sid := Bool) (m := 3) (kLen := 0)
            (S := 27) (ZMod 3) (1 : ZMod 3) false hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedGroupKALRGame (Salt := Unit) (ZMod 3) (1 : ZMod 3) false 1 false
          (unsaltedGroupKALRTableAdversary (G := ZMod 3) (Sid := Bool) (m := 3) (kLen := 0)
            (S := 27) (ZMod 3) (1 : ZMod 3) false hS))
        (saltedGroupKALRGame (Salt := Unit) (ZMod 3) (1 : ZMod 3) false 1 true
          (unsaltedGroupKALRTableAdversary (G := ZMod 3) (Sid := Bool) (m := 3) (kLen := 0)
            (S := 27) (ZMod 3) (1 : ZMod 3) false hS)) : ℝ) = 1 / 2) ∧
    (∀ {State : Type}
      (A : SaltedGroupKAAdversary (BitString 15) Bool 3 1 (ZMod 3) (BitString 1) State 27),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedGroupKARealGame (ZMod 3) (1 : ZMod 3) false 1 A)
        (saltedGroupKARandGame (ZMod 3) (1 : ZMod 3) false 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedGroupKAAdversary (BitString 15) Bool 3 1 (ZMod 3) (SessionKeyPair 1) State 27),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedGroupKALRGame (ZMod 3) (1 : ZMod 3) false 1 false A)
        (saltedGroupKALRGame (ZMod 3) (1 : ZMod 3) false 1 true A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (ZMod 3) ^ 3 ≤ 27 := by simp [ZMod.card]
  refine ⟨⟨hS, isQueryBounded_unsaltedGroupKATableAdversary _ _ hS,
    isQueryBounded_unsaltedGroupKALRTableAdversary _ _ hS,
    advantage_unsaltedGroupKATableAdversary_realRand_eq _ _ 1 hS,
    advantage_unsaltedGroupKALRTableAdversary_lr_eq _ _ 1 hS⟩,
    fun A hA => sep_group_ka_arith (by
      simpa only [Nat.cast_ofNat] using
        airom_saltedGroupKARealRand_zero_le (ZMod 3) (P := 2048) (1 : ZMod 3) false A hA
          (by norm_num) (slack := 4) (by norm_num)),
    fun A hA => sep_group_ka_arith (by
      simpa only [Nat.cast_ofNat] using
        airom_saltedGroupKALR_zero_le (ZMod 3) (P := 2048) (1 : ZMod 3) false A hA
          (by norm_num) (slack := 4) (by norm_num))⟩

/-! ### Checked Negative Witnesses for All Remaining Public Experiments and Games -/

section NegativeWitnesses

private def dlogKeySolver {Key : Type} (getBit : Key → Bool) :
    SaltedGroupKAOnline Unit Bool 3 1 (ZMod 3) Key Unit :=
  fun c => match c.testSession with
    | none => pure (.test ())
    | some ts =>
      let sStar := bdSharedSecret (1 : ZMod 3) ts.transcript.bd.round1
      ProbOracleComp.query ⟨c.salt, ts.transcript, sStar⟩ >>= fun k =>
        pure (.guess (getBit ts.key == k 0))

private theorem bdRound1_zmod3_eq_id (r : ZMod 3 → ZMod 3) :
    bdRound1 (1 : ZMod 3) r = r := by
  funext i
  simp [bdRound1]

private theorem trace_dlogKeySolver {Key : Type} (getBit : Key → Bool)
    (H : SaltedGroupKADomain Unit Bool 3 (ZMod 3) → BitString 1)
    (r : ZMod 3 → ZMod 3) (kStar : Key) :
    let trStar : GroupKATranscript Bool 3 (ZMod 3) := ⟨false, bdTranscript (1 : ZMod 3) r⟩
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query
        (spec := fun _ : SaltedGroupKADomain Unit Bool 3 (ZMod 3) => BitString 1))
      (bdTraceEmit () trStar)
    ((ProbOracleComp.simulateState trace
      (saltedGroupKAPreLoop (ZMod 3) (1 : ZMod 3) () false trStar (pure kStar)
        (dlogKeySolver getBit) 0 none none)).run []).run (fun d => pure (H d)) =
      pure (getBit kStar == H ⟨(), trStar, bdSharedSecret (1 : ZMod 3) r⟩ 0,
        [bdSharedSecret (1 : ZMod 3) r]) := by
  intro trStar trace
  rw [saltedGroupKAPreLoop]
  dsimp only [dlogKeySolver]
  rw [simulateState_bind, simulateState_pure, StateT.run_bind, StateT.run_pure, pure_bind,
    simulateState_bind, simulateState_pure, StateT.run_bind, StateT.run_pure, pure_bind,
    saltedGroupKAPostLoop]
  dsimp only [dlogKeySolver]
  rw [simulateState_bind, simulateState_bind, simulateState_query, StateT.run_bind,
    StateT.run_bind]
  have hth : (trace ⟨(), trStar, bdSharedSecret (1 : ZMod 3) r⟩).run [] =
      (fun res => (res, [bdSharedSecret (1 : ZMod 3) r])) <$>
        ProbOracleComp.query
          (spec := fun _ : SaltedGroupKADomain Unit Bool 3 (ZMod 3) => BitString 1)
          ⟨(), trStar, bdSharedSecret (1 : ZMod 3) r⟩ := by
    simp [trace, StateT.run, OracleComp.traceHandler_apply, bdTraceEmit]
  simp only [trStar, bdTranscript, bdRound1_zmod3_eq_id] at hth ⊢
  rw [hth]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, simulateState_pure, StateT.run_pure,
    run_bind, run_query, run_pure]

/-- Negative witness: `saltedBDCDHExperiment` and `saltedBDCDHGame` are solved with exact
probability `1` on 3-party `ZMod 3`, `g = 1`. -/
private example :
    let O : BitFixingOracle (SaltedGroupKADomain Unit Bool 3 (ZMod 3)) (BitString 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    let C : BDCDHOnline Unit Bool 3 1 (ZMod 3) :=
      fun inst => pure (bdSharedSecret (1 : ZMod 3) inst.transcript.bd.round1)
    let A : BDCDHAdversary Unit Bool 3 1 (ZMod 3) 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => C }
    Game.succProbability (bfromGame O (saltedBDCDHExperiment (ZMod 3) (1 : ZMod 3) false) C) = 1 ∧
    Game.succProbability (saltedBDCDHGame (ZMod 3) (1 : ZMod 3) false A) = 1 := by
  intro O C A
  have heval (H : SaltedGroupKADomain Unit Bool 3 (ZMod 3) → BitString 1) :
      ProbComp.eval ((saltedBDCDHExperiment (ZMod 3) (1 : ZMod 3) false C).run
        fun d => pure (H d)) = PMF.pure true := by
    simp only [saltedBDCDHExperiment, C, bdTranscript, bdRound1_zmod3_eq_id, run_bind, run_sample,
      run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      decide_true, PMF.bind_const]
  refine ⟨?_, ?_⟩
  · simp [bfromGame, evalAgainstOracle, heval, PMF.bind_const, Game.succProbability]
  · simp [saltedBDCDHGame, airomGame, A, heval, PMF.bind_const, Game.succProbability]

/-- Negative witness: `saltedGroupKARealExperiment` and `saltedGroupKARandExperiment` are broken
with exact advantage `1 / 2` on 3-party `ZMod 3`, `g = 1`. -/
private example :
    let O : BitFixingOracle (SaltedGroupKADomain Unit Bool 3 (ZMod 3)) (BitString 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment (ZMod 3) (1 : ZMod 3) false 0)
        (dlogKeySolver (Key := BitString 1) (· 0)))
      (bfromGame O (saltedGroupKARandExperiment (ZMod 3) (1 : ZMod 3) false 0)
        (dlogKeySolver (Key := BitString 1) (· 0))) : ℝ) = 1 / 2 := by
  intro O
  have hreal : bfromGame O (saltedGroupKARealExperiment (ZMod 3) (1 : ZMod 3) false 0)
      (dlogKeySolver (Key := BitString 1) (· 0)) = PMF.pure true := by
    unfold bfromGame evalAgainstOracle saltedGroupKARealExperiment
    refine (congrArg (O.toPMF.bind ·) (funext fun H => ?_)).trans (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg _ (funext fun () => (congrArg _ (funext fun r => ?_)).trans
      (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
    rw [saltedGroupKAPreLoop]
    dsimp only [dlogKeySolver]
    rw [run_bind, run_pure, pure_bind, run_bind, run_query, pure_bind, saltedGroupKAPostLoop]
    dsimp only [dlogKeySolver]
    simp [bdTranscript, bdRound1_zmod3_eq_id, run_query]
  have hrand : (bfromGame O (saltedGroupKARandExperiment (ZMod 3) (1 : ZMod 3) false 0)
      (dlogKeySolver (Key := BitString 1) (· 0))) true = 2⁻¹ := by
    unfold bfromGame evalAgainstOracle
    rw [PMF.bind_apply]
    have hH (H : SaltedGroupKADomain Unit Bool 3 (ZMod 3) → BitString 1) :
        ProbComp.eval ((saltedGroupKARandExperiment (ZMod 3) (1 : ZMod 3) false 0
          (dlogKeySolver (Key := BitString 1) (· 0))).run fun d => pure (H d)) true = 2⁻¹ := by
      unfold saltedGroupKARandExperiment
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
      have hpt (r : ZMod 3 → ZMod 3) :
          ProbComp.eval ((saltedGroupKAPreLoop (ZMod 3) (1 : ZMod 3) () false
            ⟨false, bdTranscript (1 : ZMod 3) r⟩ (ProbOracleComp.sample ($ᵗ BitString 1))
            (dlogKeySolver (Key := BitString 1) (· 0)) 0 none none).run
              fun d => pure (H d)) true = 2⁻¹ := by
        rw [saltedGroupKAPreLoop]
        dsimp only [dlogKeySolver]
        rw [run_bind, run_pure, pure_bind, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        have hpost (u : BitString 1) :
            ProbComp.eval ((saltedGroupKAPostLoop (ZMod 3) (1 : ZMod 3) () false
              ⟨false, bdTranscript (1 : ZMod 3) r⟩ u (dlogKeySolver (Key := BitString 1) (· 0))
              0 (some ()) none).run fun d => pure (H d)) =
              PMF.pure (u 0 == H ⟨(), ⟨false, bdTranscript (1 : ZMod 3) r⟩,
                bdSharedSecret (1 : ZMod 3) r⟩ 0) := by
          rw [saltedGroupKAPostLoop]
          dsimp only [dlogKeySolver]
          simp [bdTranscript, bdRound1_zmod3_eq_id, run_query]
        simp_rw [hpost]
        exact pmf_uniform_first_bit_beq (mLen := 0) _
      simp_rw [hpt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hH, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hrand]
  norm_num

/-- Negative witness: `saltedGroupKALRExperiment` is broken with exact advantage `1 / 2` on
3-party `ZMod 3`, `g = 1`. -/
private example :
    let O : BitFixingOracle (SaltedGroupKADomain Unit Bool 3 (ZMod 3)) (BitString 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    (Game.advantage
      (bfromGame O (saltedGroupKALRExperiment (ZMod 3) (1 : ZMod 3) false 0 false)
        (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0)))
      (bfromGame O (saltedGroupKALRExperiment (ZMod 3) (1 : ZMod 3) false 0 true)
        (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0))) : ℝ) = 1 / 2 := by
  intro O
  have hlr (side : Bool) : (bfromGame O
      (saltedGroupKALRExperiment (ZMod 3) (1 : ZMod 3) false 0 side)
      (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0))) true = if side then 2⁻¹ else 1 := by
    unfold bfromGame evalAgainstOracle
    rw [PMF.bind_apply]
    have hH (H : SaltedGroupKADomain Unit Bool 3 (ZMod 3) → BitString 1) :
        ProbComp.eval ((saltedGroupKALRExperiment (ZMod 3) (1 : ZMod 3) false 0 side
          (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0))).run
            fun d => pure (H d)) true = if side then 2⁻¹ else 1 := by
      unfold saltedGroupKALRExperiment
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
      have hpt (r : ZMod 3 → ZMod 3) :
          ProbComp.eval ((saltedGroupKAPreLoop (ZMod 3) (1 : ZMod 3) () false
            ⟨false, bdTranscript (1 : ZMod 3) r⟩
            (do
              let kReal ← ProbOracleComp.query
                (spec := fun _ : SaltedGroupKADomain Unit Bool 3 (ZMod 3) => BitString 1)
                ⟨(), ⟨false, bdTranscript (1 : ZMod 3) r⟩, bdSharedSecret (1 : ZMod 3) r⟩
              let kRand ← ProbOracleComp.sample ($ᵗ BitString 1)
              return if side then (⟨kRand, kReal⟩ : SessionKeyPair 1) else ⟨kReal, kRand⟩)
            (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0)) 0 none none).run
              fun d => pure (H d)) true = if side then 2⁻¹ else 1 := by
        rw [saltedGroupKAPreLoop]
        dsimp only [dlogKeySolver]
        simp only [run_bind, run_pure, run_query, run_sample, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        have hpost (u : BitString 1) :
            ProbComp.eval ((saltedGroupKAPostLoop (ZMod 3) (1 : ZMod 3) () false
              ⟨false, bdTranscript (1 : ZMod 3) r⟩
              (if side then ⟨u, H ⟨(), ⟨false, bdTranscript (1 : ZMod 3) r⟩,
                bdSharedSecret (1 : ZMod 3) r⟩⟩
                else ⟨H ⟨(), ⟨false, bdTranscript (1 : ZMod 3) r⟩,
                  bdSharedSecret (1 : ZMod 3) r⟩, u⟩)
              (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0)) 0 (some ()) none).run
                fun d => pure (H d)) =
            PMF.pure ((if side then u else H ⟨(), ⟨false, bdTranscript (1 : ZMod 3) r⟩,
              bdSharedSecret (1 : ZMod 3) r⟩) 0 ==
              H ⟨(), ⟨false, bdTranscript (1 : ZMod 3) r⟩, bdSharedSecret (1 : ZMod 3) r⟩ 0) := by
          rw [saltedGroupKAPostLoop]
          dsimp only [dlogKeySolver]
          cases side <;> simp [bdTranscript, bdRound1_zmod3_eq_id, run_query]
        simp_rw [hpost]
        cases side
        · simp [PMF.bind_const]
        · exact pmf_uniform_first_bit_beq (mLen := 0) _
      simp_rw [hpt, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hH, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hlr false, hlr true]
  norm_num

/-- Negative witness: `saltedGroupKAHitExperiment` succeeds with probability `1` on 3-party
`ZMod 3`, `g = 1`. -/
private example :
    let O : BitFixingOracle (SaltedGroupKADomain Unit Bool 3 (ZMod 3)) (BitString 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    Game.succProbability (bfromGame O
      (saltedGroupKAHitExperiment (ZMod 3) (1 : ZMod 3) false 0)
      (dlogKeySolver (Key := BitString 1) (· 0))) = 1 := by
  intro O
  have hhit : bfromGame O (saltedGroupKAHitExperiment (ZMod 3) (1 : ZMod 3) false 0)
      (dlogKeySolver (Key := BitString 1) (· 0)) = PMF.pure true := by
    unfold bfromGame evalAgainstOracle saltedGroupKAHitExperiment
    refine (congrArg (O.toPMF.bind ·) (funext fun H => ?_)).trans (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg _ (funext fun () => (congrArg _ (funext fun r =>
      (congrArg _ (funext fun u => ?_)).trans (PMF.bind_const _ _))).trans
        (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
    simp [trace_dlogKeySolver (· 0) H r u, run_pure]
  simp [hhit, Game.succProbability]

/-- Negative witness: `saltedGroupKAExtractCDHExperiment` and `saltedGroupKALRExtractCDHExperiment`
succeed with probability at least `1 / 2` on 3-party `ZMod 3`, `g = 1`. -/
private example :
    let O : BitFixingOracle (SaltedGroupKADomain Unit Bool 3 (ZMod 3)) (BitString 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    (1 / 2 : ℝ) ≤ (Game.succProbability (bfromGame O
      (saltedGroupKAExtractCDHExperiment (ZMod 3) (1 : ZMod 3) false 0 1)
      (dlogKeySolver (Key := BitString 1) (· 0))) : ℝ) ∧
    (1 / 2 : ℝ) ≤ (Game.succProbability (bfromGame O
      (saltedGroupKALRExtractCDHExperiment (ZMod 3) (1 : ZMod 3) false 0 1)
      (dlogKeySolver (Key := SessionKeyPair 1) (·.left 0))) : ℝ) := by
  intro O
  have hextract {Key : Type} [Fintype Key] [Nonempty Key] (getBit : Key → Bool) :
      (1 / 2 : ℝ) ≤ (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedBDCDHExperiment (ZMod 3) (1 : ZMod 3) false fun inst =>
          haveI : Nonempty (Fin ((0 + 2) * 1)) := ⟨⟨0, by decide⟩⟩
          let trace := OracleComp.traceHandler
            (ProbOracleComp.query
              (spec := fun _ : SaltedGroupKADomain Unit Bool 3 (ZMod 3) => BitString 1))
            (bdTraceEmit inst.salt inst.transcript)
          do
            let u ← ProbOracleComp.sample ($ᵗ Key)
            let (_, cands) ← (ProbOracleComp.simulateState trace
              (saltedGroupKAPreLoop (ZMod 3) (1 : ZMod 3) inst.salt inst.transcript.sid
                inst.transcript (pure u) (dlogKeySolver getBit) 0 none none)).run []
            let i ← ProbOracleComp.sample ($ᵗ Fin ((0 + 2) * 1))
            return cands.getD i.val 0)) : ℝ) := by
    rw [Game.coe_succProbability]
    refine (by norm_num : (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞).toReal).trans_le
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    unfold evalAgainstOracle saltedBDCDHExperiment
    rw [PMF.bind_apply]
    calc (2⁻¹ : ℝ≥0∞) = ∑' H, O.toPMF H * 2⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := tsum_le_tsum fun H => mul_le_mul_of_nonneg_left (by
        simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
        rw [PMF.bind_apply]
        calc (2⁻¹ : ℝ≥0∞) = ∑' _a : Unit, PMF.uniformOfFintype Unit _a *
              ∑' r : ZMod 3 → ZMod 3, PMF.uniformOfFintype (ZMod 3 → ZMod 3) r * 2⁻¹ := by
              simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := tsum_le_tsum fun () => mul_le_mul_of_nonneg_left (by
            rw [PMF.bind_apply]
            refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
            simp only [run_pure, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
              trace_dlogKeySolver getBit H r, PMF.bind_const]
            rw [PMF.bind_apply]
            refine le_trans (le_of_eq ?_) (le_tsum _ (⟨0, by decide⟩ : Fin 2))
            simp [PMF.uniformOfFintype_apply]) zero_le) zero_le
  refine ⟨?_, ?_⟩
  · unfold bfromGame saltedGroupKAExtractCDHExperiment
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    exact hextract (Key := BitString 1) (· 0)
  · unfold bfromGame saltedGroupKALRExtractCDHExperiment
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    exact hextract (Key := SessionKeyPair 1) (·.left 0)

end NegativeWitnesses

end Cslib.Crypto.AIROM.SaltedGroupKA
