/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.AIROM
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Attacks, Separation, and Negative Witnesses for Salted IPFE

Establishes:

1. **Zero-RO-query unsalted (`Salt = Unit`) preprocessing attack** (`unsaltedIPFEAttackAdversary`):
   whenever `|G| ^ (|G| ^ (ell + 1)) <= 2 ^ S` and `0 < ell`, an `S`-bit preprocessing adversary
   making `T = 0` online RO queries stores the entire table `((mpk, c0) -> H ((), (mpk, c0), 0))`
   in its advice string and breaks selective IND-CPA with exact advantage `1`.
2. **Concrete unsalted vs. salted separation** (`salted_vs_unsalted_inner_prod_fe_separation`):
   over `F = G = ZMod 2`, `g = 1`, `ell = 2`, `q = 1`, `T = 0`, `S = 8`, the unsalted scheme
   (`Salt = Unit`) has advantage `1`, whereas every `8`-bit `0`-query adversary against the salted
   scheme (`Salt = BitString 10`) has advantage strictly less than `1 / 4`.
3. **Negative witnesses** covering every game and experiment in
   `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs`: `saltedIPFEExp`, `saltedIPFEGame`,
   `saltedIPFEPreHitExp`, `saltedIPFEPreHitGame`, `saltedIPFEDDHRealExp`, `saltedIPFEDDHRealGame`,
   `saltedIPFEDDHRandExp`, and `saltedIPFEDDHRandGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedInnerProdFE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Zero-RO-Query Unsalted Preprocessing Attack -/

section UnsaltedAttack

variable {F G : Type} {ell S : ℕ}
  [Field F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- Canonical embedding of the coordinate-`0` mask table into `BitString S` when the cardinality
hypothesis holds. -/
@[expose] public noncomputable def tableEmb {α β : Type} {S : ℕ}
    [Fintype α] [DecidableEq α] [Fintype β]
    (hcard : Fintype.card (α → β) ≤ Fintype.card (BitString S)) :
    (α → β) ↪ BitString S :=
  Classical.choice (Function.Embedding.nonempty_of_card_le hcard)

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) selective IPFE:
compresses the coordinate-`0` mask table `((mpk, c0) -> H ((), (mpk, c0), 0))` into `S` advice
bits, commits `(0, e_0)`, requests the challenge ciphertext, recovers `r` and `s_0` by inverting
`_ * g`, strips the mask from `c1 0`, and outputs `true` iff the recovered message coordinate is
`1`. -/
@[expose] public noncomputable def unsaltedIPFEAttackAdversary
    (g : G) (_hg : Function.Bijective fun k : F => k • g) (hell : 0 < ell)
    (hcard : Fintype.card ((Fin ell → G) × G → G) ≤ Fintype.card (BitString S)) :
    SaltedIPFEAdversary F G Unit Unit ell S :=
  let e := tableEmb hcard
  { preprocess := fun H => e fun p => H ((), p, ⟨0, hell⟩)
    online := fun σ inp =>
      let i0 : Fin ell := ⟨0, hell⟩
      match inp.mpk, inp.ct with
      | none, _ => pure (.commit (fun _ => 0) (fun i => if i = i0 then 1 else 0) ())
      | some _, none => pure (.challenge ())
      | some mpk, some ct =>
        let tbl := Function.invFun (e : ((Fin ell → G) × G → G) → BitString S) σ
        let r := Function.invFun (fun k : F => k • g) ct.c0
        let mask0 := tbl (mpk, ct.c0)
        pure (.guess (decide (ct.c1 i0 - r • mpk i0 - mask0 = (1 : F) • g))) }

/-- `unsaltedIPFEAttackAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedIPFEAttackAdversary
    (g : G) (hg : Function.Bijective fun k : F => k • g) (hell : 0 < ell)
    (hcard : Fintype.card ((Fin ell → G) × G → G) ≤ Fintype.card (BitString S)) :
    (unsaltedIPFEAttackAdversary g hg hell hcard).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedIPFEAttackAdversary]
    cases inp.mpk with
    | none => exact .pure _ 0
    | some _ =>
      cases inp.ct <;> exact .pure _ 0

/-- Exact probability `1` attack on `side = true` and `0` on `side = false` for
`unsaltedIPFEAttackAdversary`, yielding exact selective IND-CPA advantage `1`. -/
public theorem advantage_unsaltedIPFEAttack_eq_one [Fintype F] [DecidableEq F] {q : ℕ}
    (g : G) (hg : Function.Bijective fun k : F => k • g) (hell : 0 < ell)
    (hcard : Fintype.card ((Fin ell → G) × G → G) ≤ Fintype.card (BitString S)) :
    Game.advantage
      (saltedIPFEGame g q false (unsaltedIPFEAttackAdversary g hg hell hcard))
      (saltedIPFEGame g q true (unsaltedIPFEAttackAdversary g hg hell hcard)) = 1 := by
  classical
  let A := unsaltedIPFEAttackAdversary g hg hell hcard
  let i0 : Fin ell := ⟨0, hell⟩
  have hinv_e (f : (Fin ell → G) × G → G) :
      Function.invFun (tableEmb hcard : ((Fin ell → G) × G → G) → BitString S)
        (tableEmb hcard f) = f :=
    Function.leftInverse_invFun (tableEmb hcard).injective f
  have hinv_g (r : F) : Function.invFun (fun k : F => k • g) (r • g) = r :=
    Function.leftInverse_invFun hg.1 r
  have hg_ne : (1 : F) • g ≠ (0 : F) • g := fun h => one_ne_zero (hg.1 h)
  have hg0 : (0 : G) ≠ g := by simpa only [zero_smul, one_smul] using hg_ne.symm
  have hrun (side : Bool) (H : SaltedIPFEDomain Unit G ell → G) (a : Unit)
      (s : Fin ell → F) (r : F) :
      Pr[(saltedIPFEBody g q side a s r (A.online (A.preprocess H))).run
        fun x => pure (H x)] = if side then 1 else 0 := by
    cases a
    unfold saltedIPFEBody saltedIPFEPreLoop saltedIPFEPostLoop
    dsimp only [A, unsaltedIPFEAttackAdversary]
    simp only [run_bind, run_pure, ProbComp.eval_pure, ProbOracleComp.run_pi_query, pure_bind,
      hinv_e, hinv_g]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : r • saltedIPFEMpkGen g s i0 + (0 : F) • g +
          H ((), (saltedIPFEMpkGen g s, r • g), i0) - r • saltedIPFEMpkGen g s i0 -
          H ((), (saltedIPFEMpkGen g s, r • g), i0) = (0 : F) • g := by abel
      change (PMF.pure (decide (r • saltedIPFEMpkGen g s i0 + (0 : F) • g +
          H ((), (saltedIPFEMpkGen g s, r • g), i0) - r • saltedIPFEMpkGen g s i0 -
          H ((), (saltedIPFEMpkGen g s, r • g), i0) = (1 : F) • g)) true).toReal = 0
      rw [h0]
      simp [PMF.pure_apply, hg0]
    · simp only [↓reduceIte]
      have h1 : r • saltedIPFEMpkGen g s i0 + (1 : F) • g +
          H ((), (saltedIPFEMpkGen g s, r • g), i0) - r • saltedIPFEMpkGen g s i0 -
          H ((), (saltedIPFEMpkGen g s, r • g), i0) = (1 : F) • g := by abel
      change (PMF.pure (decide (r • saltedIPFEMpkGen g s i0 + (1 : F) • g +
          H ((), (saltedIPFEMpkGen g s, r • g), i0) - r • saltedIPFEMpkGen g s i0 -
          H ((), (saltedIPFEMpkGen g s, r • g), i0) = (1 : F) • g)) true).toReal = 1
      rw [h1]
      simp [PMF.pure_apply]
  have hside (side : Bool) :
      Game.succProbability (saltedIPFEGame g q side A) = if side then 1 else 0 := by
    rw [← NNReal.coe_inj, Game.coe_succProbability]
    change (((uniformOracle (SaltedIPFEDomain Unit G ell) G).bind fun H =>
      ProbComp.eval ((saltedIPFEExp g q side (A.online (A.preprocess H))).run
        fun x => pure (H x))) true).toReal = _
    simp only [saltedIPFEExp, run_bind, run_sample, Probability.PMF.bind_apply_toReal,
      ProbComp.probability_bind, ProbComp.eval_uniform]
    simp_rw [hrun side, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    cases side <;> simp
  rw [← NNReal.coe_inj, Game.coe_advantage, hside false, hside true]
  norm_num

end UnsaltedAttack

/-! ### Concrete Unsalted vs. Salted Separation Witness -/

/-- Cardinality inequality enabling coordinate-`0` table storage on `ZMod 2`, `ell = 2`,
`S = 8`. -/
public theorem card_zmod2_table_le :
    Fintype.card ((Fin 2 → ZMod 2) × ZMod 2 → ZMod 2) ≤ Fintype.card (BitString 8) := by
  simp [BitString, ZMod.card]

/-- Scalar multiplication by `1` on `ZMod 2` is bijective. -/
public theorem bijective_smul_one_zmod2 :
    Function.Bijective fun k : ZMod 2 => k • (1 : ZMod 2) := by
  simp [smul_eq_mul]

/-- **Concrete Unsalted vs. Salted Separation Witness.** Over `F = G = ZMod 2`, `g = 1`, `ell = 2`,
`q = 1`, `T = 0`, `S = 8`:

* Unsalted (`Salt = Unit`): `unsaltedIPFEAttackAdversary` breaks selective IND-CPA with exact
  advantage `1`.
* Salted (`Salt = BitString 10`): every `8`-bit `0`-RO-query `AI-ROM` adversary has selective
  IND-CPA advantage strictly less than `1 / 4`. -/
public theorem salted_vs_unsalted_inner_prod_fe_separation :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let A := unsaltedIPFEAttackAdversary (F := ZMod 2) (G := ZMod 2) (ell := 2) (S := 8)
      (1 : ZMod 2) bijective_smul_one_zmod2 (by decide) card_zmod2_table_le
    Game.advantage (saltedIPFEGame (1 : ZMod 2) 1 false A)
      (saltedIPFEGame (1 : ZMod 2) 1 true A) = 1 ∧
    ∀ (B : SaltedIPFEAdversary (ZMod 2) (ZMod 2) (BitString 10) Unit 2 8),
      B.IsQueryBounded 0 →
      (Game.advantage (saltedIPFEGame (1 : ZMod 2) 1 false B)
        (saltedIPFEGame (1 : ZMod 2) 1 true B) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨advantage_unsaltedIPFEAttack_eq_one (1 : ZMod 2) bijective_smul_one_zmod2
    (by decide) card_zmod2_table_le, fun B hB => ?_⟩
  have h := airom_saltedIPFE_zero_queries_le (S := 8) (q := 1) (P := 384) (slack := 4)
    bijective_smul_one_zmod2 B hB (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  have hZ : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hlog : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hZ, h2pow] at h
  have hnum : ((384 : ℕ) : ℝ) / (((1024 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ (2 + 1)) +
      2 * Real.log 2 * (((8 : ℕ) : ℝ) + 4) * ((2 : ℕ) : ℝ) / ((384 : ℕ) : ℝ) +
      1 / 16 < 1 / 4 := by
    norm_num
    linarith
  exact lt_of_le_of_lt h hnum

/-! ### Negative Witnesses for Pre-Challenge Hit and DDH Target Games -/

private theorem sum_pmf_mul_eq {α : Type} [Fintype α] (p : PMF α) {f : α → ℝ} {c : ℝ}
    (hf : ∀ x, f x = c) : ∑ x : α, (p x).toReal * f x = c := by
  simp_rw [hf, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private noncomputable def preHitAllZMod2Online :
    SaltedIPFEOnline (ZMod 2) (ZMod 2) Unit (List (Fin 4)) 1 :=
  fun inp =>
    match inp.mpk with
    | none => pure (.commit (fun _ => 0) (fun _ => 0) [])
    | some _ => do
      let _ ← ProbOracleComp.query ((), (fun _ => 0, 0), 0)
      let _ ← ProbOracleComp.query ((), (fun _ => 0, 1), 0)
      let _ ← ProbOracleComp.query ((), (fun _ => 1, 0), 0)
      let _ ← ProbOracleComp.query ((), (fun _ => 1, 1), 0)
      pure (.guess false)

/-- Negative witness for `saltedIPFEPreHitExp` and `saltedIPFEPreHitGame`: querying all four
`(mpk, c0)` pairs over `ZMod 2`, `ell = 1`, `Salt = Unit` triggers the pre-challenge mask hit
with exact probability `1`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let A : SaltedIPFEAdversary (ZMod 2) (ZMod 2) Unit (List (Fin 4)) 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ => preHitAllZMod2Online }
    Game.succProbability (saltedIPFEPreHitGame (1 : ZMod 2) 0 A) = 1 ∧
      ∀ (O : BitFixingOracle (SaltedIPFEDomain Unit (ZMod 2) 1) (ZMod 2) 0),
        Game.succProbability (bfromGame O (saltedIPFEPreHitExp (1 : ZMod 2) 0)
          preHitAllZMod2Online) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbfrom (O : BitFixingOracle (SaltedIPFEDomain Unit (ZMod 2) 1) (ZMod 2) 0) :
      Game.succProbability (bfromGame O (saltedIPFEPreHitExp (1 : ZMod 2) 0)
        preHitAllZMod2Online) = 1 := by
    rw [← NNReal.coe_inj, Game.coe_succProbability]
    simp only [bfromGame, evalAgainstOracle, saltedIPFEPreHitExp, run_bind, run_sample,
      Probability.PMF.bind_apply_toReal, ProbComp.probability_bind, ProbComp.eval_uniform]
    have h1 (H : SaltedIPFEDomain Unit (ZMod 2) 1 → ZMod 2) (a : Unit)
        (s : Fin 1 → ZMod 2) (r : ZMod 2) :
        Pr[((ProbOracleComp.simulateState
          (OracleComp.latchHandler
            (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Unit (ZMod 2) 1 => ZMod 2))
            (fun d _ => match d with
              | (qa, (qmpk, qc0), _) =>
                decide (qa = a ∧ qmpk = saltedIPFEMpkGen (1 : ZMod 2) s ∧ qc0 = r • (1 : ZMod 2))))
          (saltedIPFEPreCore a (saltedIPFEMpkGen (1 : ZMod 2) s) (saltedIPFEKeyGen s) 0
            preHitAllZMod2Online)).run false >>= fun res => pure res.2).run fun x => pure (H x)] =
          1 := by
      cases a
      have hstep {α : Type} (pred : SaltedIPFEDomain Unit (ZMod 2) 1 → ZMod 2 → Bool)
          (d : SaltedIPFEDomain Unit (ZMod 2) 1) (b : Bool)
          (k : ZMod 2 × Bool →
            ProbOracleComp (fun _ : SaltedIPFEDomain Unit (ZMod 2) 1 => ZMod 2) α) :
          ProbComp.eval (((OracleComp.latchHandler
            (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Unit (ZMod 2) 1 => ZMod 2))
            pred d).run b >>= k).run fun q => pure (H q)) =
          ProbComp.eval ((k (H d, b || pred d (H d))).run fun q => pure (H q)) := by
        rw [run_bind, ProbComp.eval_bind]
        have hev : ProbComp.eval (((OracleComp.latchHandler
            (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Unit (ZMod 2) 1 => ZMod 2))
            pred d).run b).run fun q => pure (H q)) = PMF.pure (H d, b || pred d (H d)) := by
          change ProbComp.eval (((fun r => (r, b || pred d r)) <$>
            ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Unit (ZMod 2) 1 => ZMod 2) d).run
            fun q => pure (H q)) = PMF.pure (H d, b || pred d (H d))
          rw [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_map,
            ProbComp.eval_pure]
          ext ⟨y, c⟩
          simp [PMF.pure_apply, Prod.ext_iff]
        rw [hev, PMF.pure_bind]
      have hz2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hr : r = 0 ∨ r = 1 := hz2 r
      have hm : saltedIPFEMpkGen (1 : ZMod 2) s = (fun _ => 0) ∨
          saltedIPFEMpkGen (1 : ZMod 2) s = (fun _ => 1) := by
        rcases hz2 (s 0) with h | h
        · left
          funext i
          fin_cases i
          simp [saltedIPFEMpkGen, h]
        · right
          funext i
          fin_cases i
          simp [saltedIPFEMpkGen, h]
      unfold saltedIPFEPreCore saltedIPFEPreCoreLoop preHitAllZMod2Online
      simp only [simulateState_bind, simulateState_query, simulateState_pure, StateT.run_bind,
        StateT.run_pure, bind_assoc, pure_bind]
      change (ProbComp.eval _ true).toReal = 1
      simp_rw [hstep]
      simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply]
      rcases hm with hm | hm <;> rcases hr with hr | hr <;> simp [hm, hr]
    refine (sum_pmf_mul_eq O.toPMF fun H =>
      sum_pmf_mul_eq (PMF.uniformOfFintype Unit) fun a =>
        sum_pmf_mul_eq (PMF.uniformOfFintype (Fin 1 → ZMod 2)) fun s =>
          sum_pmf_mul_eq (PMF.uniformOfFintype (ZMod 2)) fun r => ?_).trans
      NNReal.coe_one.symm
    rw [← ProbComp.probability_bind, ← run_bind]
    have hpred_eq : (fun (d : SaltedIPFEDomain Unit (ZMod 2) 1) (_ : ZMod 2) =>
        decide (True ∧ d.2.1.1 = saltedIPFEMpkGen (1 : ZMod 2) s ∧ d.2.1.2 = r • (1 : ZMod 2))) =
        fun d _ => match d with
          | (qa, (qmpk, qc0), _) =>
            decide (qa = a ∧ qmpk = saltedIPFEMpkGen (1 : ZMod 2) s ∧ qc0 = r • (1 : ZMod 2)) := by
      cases a
      funext ⟨qa, ⟨qmpk, qc0⟩, _⟩ _
      cases qa
      simp
    rw [hpred_eq]
    exact h1 H a s r
  refine ⟨?_, hbfrom⟩
  rw [saltedIPFEPreHitGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ _ (fun _ => 0) Fin.elim0]
  exact hbfrom ⟨∅, le_rfl, fun _ => 0⟩

private noncomputable def ddhBreakZMod2Online :
    SaltedIPFEOnline (ZMod 2) (ZMod 2) Unit Unit 1 :=
  fun inp =>
    match inp.mpk, inp.ct with
    | none, _ => pure (.commit (fun _ => 0) (fun _ => 1) ())
    | some _, none => pure (.challenge ())
    | some mpk, some ct =>
      ProbOracleComp.query ((), (mpk, ct.c0), 0) >>= fun mask =>
        pure (.guess (decide (ct.c1 0 - ct.c0 * mpk 0 - mask = 0)))

/-- Negative witness for `saltedIPFEDDHRealExp`, `saltedIPFEDDHRandExp`,
`saltedIPFEDDHRealGame`, and `saltedIPFEDDHRandGame`: over `ZMod 2`, `ell = 1`, `Salt = Unit`,
`ddhBreakZMod2Online` accepts with exact probability `1` in `saltedIPFEDDHRealGame` and exact
probability `1 / 2` in `saltedIPFEDDHRandGame`, giving advantage `1 / 2 > 0`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let O : BitFixingOracle (SaltedIPFEDomain Unit (ZMod 2) 1) (ZMod 2) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    Game.succProbability (saltedIPFEDDHRealGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online) = 1 ∧
      Game.succProbability (saltedIPFEDDHRandGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online) =
        1 / 2 ∧
      0 < Game.advantage
        (saltedIPFEDDHRealGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online)
        (saltedIPFEDDHRandGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro O
  have hreal : Game.succProbability
      (saltedIPFEDDHRealGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online) = 1 := by
    rw [saltedIPFEDDHRealGame_eq_bfrom, ← NNReal.coe_inj, Game.coe_succProbability]
    simp only [bfromGame, evalAgainstOracle, saltedIPFEExp, saltedIPFEBody, saltedIPFEPreLoop,
      saltedIPFEPostLoop, ddhBreakZMod2Online, run_bind, run_sample, run_query, run_pure,
      ProbOracleComp.run_pi_query, Probability.PMF.bind_apply_toReal, ProbComp.probability_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, pure_bind, Bool.false_eq_true, ↓reduceIte]
    have h1 (H : SaltedIPFEDomain Unit (ZMod 2) 1 → ZMod 2) (a : Unit)
        (s : Fin 1 → ZMod 2) (r : ZMod 2) :
        (if true = decide (r • saltedIPFEMpkGen (1 : ZMod 2) s 0 + (0 : ZMod 2) • (1 : ZMod 2) +
            H (a, (saltedIPFEMpkGen (1 : ZMod 2) s, r • (1 : ZMod 2)), 0) -
            (r • (1 : ZMod 2)) * saltedIPFEMpkGen (1 : ZMod 2) s 0 -
            H ((), (saltedIPFEMpkGen (1 : ZMod 2) s, r • (1 : ZMod 2)), 0) = 0)
          then (1 : ℝ) else 0) = 1 := by
      cases a
      have heq : r • saltedIPFEMpkGen (1 : ZMod 2) s 0 + (0 : ZMod 2) • (1 : ZMod 2) +
          H ((), (saltedIPFEMpkGen (1 : ZMod 2) s, r • (1 : ZMod 2)), 0) -
          (r • (1 : ZMod 2)) * saltedIPFEMpkGen (1 : ZMod 2) s 0 -
          H ((), (saltedIPFEMpkGen (1 : ZMod 2) s, r • (1 : ZMod 2)), 0) = 0 := by
        simp only [smul_eq_mul, mul_one, add_zero]
        ring
      rw [heq]
      simp
    simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
    refine (sum_pmf_mul_eq O.toPMF fun H =>
      sum_pmf_mul_eq (PMF.uniformOfFintype Unit) fun a =>
        sum_pmf_mul_eq (PMF.uniformOfFintype (Fin 1 → ZMod 2)) fun s =>
          sum_pmf_mul_eq (PMF.uniformOfFintype (ZMod 2)) fun r => ?_).trans
      NNReal.coe_one.symm
    convert h1 H a s r
  have hrand : Game.succProbability
      (saltedIPFEDDHRandGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online) = 1 / 2 := by
    rw [← NNReal.coe_inj, Game.coe_succProbability]
    simp only [saltedIPFEDDHRandGame, bfromGame, evalAgainstOracle, saltedIPFEDDHRandExp,
      saltedIPFEDDHBody, saltedIPFEPreLoop, saltedIPFEPostLoop, ddhBreakZMod2Online, run_bind,
      run_sample, run_query, run_pure, ProbOracleComp.run_pi_query,
      Probability.PMF.bind_apply_toReal, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, pure_bind, Bool.false_eq_true, ↓reduceIte]
    have hz (H : SaltedIPFEDomain Unit (ZMod 2) 1 → ZMod 2) (a : Unit) (alpha r : ZMod 2) :
        ∑ z : ZMod 2, (PMF.uniformOfFintype (ZMod 2) z).toReal *
          ∑ s' : Fin 1 → ZMod 2, (PMF.uniformOfFintype (Fin 1 → ZMod 2) s').toReal *
            (if true = decide (s' 0 • (r • (1 : ZMod 2)) + ((1 : ZMod 2) - 0) • (z • (1 : ZMod 2)) +
                (0 : ZMod 2) • (1 : ZMod 2) +
                H (a, (fun i => s' i • (1 : ZMod 2) + ((1 : ZMod 2) - 0) • (alpha • (1 : ZMod 2)),
                  r • (1 : ZMod 2)), 0) -
                (r • (1 : ZMod 2)) * (s' 0 • (1 : ZMod 2) +
                  ((1 : ZMod 2) - 0) • (alpha • (1 : ZMod 2))) -
                H ((), (fun i => s' i • (1 : ZMod 2) + ((1 : ZMod 2) - 0) • (alpha • (1 : ZMod 2)),
                  r • (1 : ZMod 2)), 0) = 0) then (1 : ℝ) else 0) = 1 / 2 := by
      cases a
      have hterm (z : ZMod 2) (s' : Fin 1 → ZMod 2) :
          (s' 0 • (r • (1 : ZMod 2)) + ((1 : ZMod 2) - 0) • (z • (1 : ZMod 2)) +
              (0 : ZMod 2) • (1 : ZMod 2) +
              H ((), (fun i => s' i • (1 : ZMod 2) +
                ((1 : ZMod 2) - 0) • (alpha • (1 : ZMod 2)), r • (1 : ZMod 2)), 0) -
              (r • (1 : ZMod 2)) * (s' 0 • (1 : ZMod 2) +
                ((1 : ZMod 2) - 0) • (alpha • (1 : ZMod 2))) -
              H ((), (fun i => s' i • (1 : ZMod 2) +
                ((1 : ZMod 2) - 0) • (alpha • (1 : ZMod 2)), r • (1 : ZMod 2)), 0)) =
            z - r * alpha := by
        simp only [smul_eq_mul, mul_one, sub_zero, one_mul, add_zero]
        ring
      simp_rw [hterm, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
      have hsum : ∑ z : ZMod 2, (PMF.uniformOfFintype (ZMod 2) z).toReal *
          (if true = decide (z - r * alpha = 0) then (1 : ℝ) else 0) = 1 / 2 := by
        rw [Finset.sum_eq_single (r * alpha)]
        · simp [ZMod.card]
        · intro z _ hne
          rw [decide_eq_false (sub_ne_zero.mpr hne)]
          simp
        · intro h
          exact absurd (Finset.mem_univ _) h
      exact hsum
    simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
    refine (sum_pmf_mul_eq (c := (1 / 2 : ℝ)) O.toPMF fun H =>
      sum_pmf_mul_eq (c := (1 / 2 : ℝ)) (PMF.uniformOfFintype Unit) fun a =>
        sum_pmf_mul_eq (c := (1 / 2 : ℝ)) (PMF.uniformOfFintype (ZMod 2)) fun alpha =>
          sum_pmf_mul_eq (c := (1 / 2 : ℝ)) (PMF.uniformOfFintype (ZMod 2)) fun r => ?_).trans
      (by norm_num)
    convert hz H a alpha r
  refine ⟨hreal, hrand, ?_⟩
  have hadv := Game.coe_advantage
    (saltedIPFEDDHRealGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online)
    (saltedIPFEDDHRandGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online)
  rw [hreal, hrand] at hadv
  have hpos : (0 : ℝ) < (Game.advantage
      (saltedIPFEDDHRealGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online)
      (saltedIPFEDDHRandGame (1 : ZMod 2) 0 false O ddhBreakZMod2Online) : ℝ) := by
    rw [hadv]
    norm_num
  exact_mod_cast hpos

end Cslib.Crypto.AIROM.SaltedInnerProdFE
