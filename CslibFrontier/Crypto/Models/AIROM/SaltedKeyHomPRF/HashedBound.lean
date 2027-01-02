/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZero
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `BF-ROM` `CDH`-to-`PRF` Reduction for Hashed-Output Salted Key-Homomorphic PRFs

Proves `bfrom_saltedKhPrfHashed_le` reducing the hashed-output salted key-homomorphic PRF
`H2(a, x, k * H1(a, x))` in the `(P, T)`-`BF-ROM` to `saltedKhPrfCDHGame` via
`ProbOracleComp.abs_run_agree_sub_le` and `ProbOracleComp.runWith_latchHandler_eq_eval_runLog`
from `CslibFrontier.Languages.Probabilistic.Oracle.Latch`.

**Scope disclosure (intermediate reduction step, issue `#25914`):** `saltedKhPrfCDHGame` embeds
the proof-built query-extraction simulator without an adversary efficiency class or reduction
efficiency certificate (tracked in `#25914`). For `T >= 1`, bounding it directly requires
`P < |G|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_le`: concrete `(P, T)`-`BF-ROM`
  `CDH`-to-`PRF` bound `P / |Salt| + ((m + 1) * T + 1) / |G| + ((m + 1) * T) * Pr[CDH]`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
open scoped Probability

section Helpers

variable {q : ℕ} {Salt X G State : Type}

private noncomputable def cdhSlice {q : ℕ} {Salt X G State : Type} [Fact q.Prime]
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G]
    {P : ℕ} (g : G) (m T : ℕ) (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    (B : SaltedKhPrfHashedOnline Salt X G State) (hQ : 0 < (m + 1) * T) (a : Salt) : Game :=
  haveI : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
  (PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (ZMod q)).bind fun β => O.toPMF.bind fun H0 =>
      (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
        (uniformOracle X (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin ((m + 1) * T))).bind fun idx =>
          ProbComp.eval do
            let (_, log) ← (simulateState logHandler
              (saltedKhPrfHashedTableLoop a f B m none)).run []
              |>.run fun p => pure (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂ p)
            return match log[idx.val]? with
              | some ((a', x, some w), _) => decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
              | _ => false

private theorem bind_swap3 {α β γ δ : Type} (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ)
    (F : α → β → γ → PMF δ) :
    (μ₁.bind fun x => μ₂.bind fun y => μ₃.bind fun z => F x y z) =
    (μ₂.bind fun y => μ₃.bind fun z => μ₁.bind fun x => F x y z) :=
  (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))

private theorem hashed_slice_cdh_le [Fact q.Prime]
    [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P m T : ℕ} (hQ : 0 < (m + 1) * T) {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : a ∉ O.fixed.image Prod.fst) :
    (Game.advantage
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p)))
      (O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))) : ℝ) ≤
      (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (cdhSlice (q := q) g m T O B hQ a) : ℝ) := by
  have : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
  let T_ro : ℕ := (m + 1) * T
  have hcardG : Fintype.card G = q := (Fintype.card_of_bijective hg).symm.trans (ZMod.card q)
  have hreal : (O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
      ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun _ => O.toPMF.bind fun H0 =>
          (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
            (uniformOracle X G).bind fun h₁ => ProbComp.eval
              ((saltedKhPrfHashedTableLoop a f B m none).run
                fun p => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) p)) := by
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun α => (PMF.bind_const _ _).symm.trans
      (congrArg (PMF.bind _) (funext fun _ => ?_)))
    rw [hashed_slice_decomp O ha _]
    exact congrArg (PMF.bind _) (funext fun H0 => (congrArg (PMF.bind _) (funext fun h₁ =>
      (congrArg (PMF.bind _) (funext fun h₂ =>
        hashedRealLoop_eq_patched a H0 α h₁ h₂ B m none)).trans
      (uniform_patchH2_eq α h₁ fun h₂ f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
          fun p => pure (mkHashedOracle a H0 h₁ h₂ p))))).trans (bind_swap3 _ _ _ _))
  have hideal : (O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun _ => O.toPMF.bind fun H0 =>
          (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
            (uniformOracle X G).bind fun h₁ => ProbComp.eval
              ((saltedKhPrfHashedTableLoop a f B m none).run
                fun p => pure (mkHashedOracle a H0 h₁ h₂ p)) := by
    rw [hashed_slice_decomp O ha _]
    exact (congrArg (PMF.bind _) (funext fun _ => bind_swap3 _ _ _ _)).trans
      ((PMF.bind_const _ _).symm.trans
        (congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).symm)))
  rw [hreal, hideal]
  refine (Internal.coe_advantage_bind_le_sum (PMF.uniformOfFintype (ZMod q)) _ _ _
    (fun _ => by positivity) fun α => Internal.coe_advantage_bind_le_sum _ _ _ _
      (fun _ => by positivity) fun β => Internal.coe_advantage_bind_le_sum O.toPMF _ _ _
        (fun _ => by positivity) fun H0 => Internal.coe_advantage_bind_le_sum _ _ _ _
          (fun _ => by positivity) fun h₂ => Internal.coe_advantage_bind_le_sum _ _ _ _
            (fun _ => by positivity) fun f => hashed_patchH2_adv_le hQ hg a H0 h₂ f α β hB).trans ?_
  have hconst_β : (∑ β : ZMod q, (PMF.uniformOfFintype (ZMod q) β).toReal *
      if β = 0 then (1 : ℝ) else 0) + (T_ro : ℝ) / (Fintype.card G : ℝ) =
      ((T_ro + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
    simp only [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, ZMod.card, ← hcardG]
    push_cast
    ring
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  refine add_le_add (le_of_eq hconst_β) (le_of_eq ?_)
  have hpull {ι : Type} [Fintype ι] (w fn : ι → ℝ) (c : ℝ) :
      ∑ i, w i * (c * fn i) = c * ∑ i, w i * fn i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hpull]
  simp only [cdhSlice, Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
    ProbComp.probability_bind, ProbComp.eval_uniform]
  rfl

end Helpers

/-- Concrete `(P, T)`-`BF-ROM` `CDH`-to-`PRF` bound for `saltedKhPrfHashed`:
`P / |Salt| + ((m + 1) * T + 1) / |G| + ((m + 1) * T) * Pr[saltedKhPrfCDHGame]`. -/
public theorem bfrom_saltedKhPrfHashed_le {q : ℕ} {Salt X G State : Type} [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P m T : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfHashedIdealExperiment m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (saltedKhPrfCDHGame (q := q) g m T O B) : ℝ) := by
  by_cases hT : T = 0
  · subst hT
    have h0 := bfrom_saltedKhPrfHashed_zero_le (q := q) (m := m) O hB
    simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
    linarith [show (0 : ℝ) ≤ 1 / (Fintype.card G : ℝ) by positivity]
  · have hQ : 0 < (m + 1) * T := Nat.mul_pos (Nat.succ_pos m) (Nat.pos_of_ne_zero hT)
    let rA (a : Salt) : Game := O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
      ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))
    let iA (a : Salt) : Game := O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))
    have hcEq : saltedKhPrfCDHGame (q := q) g m T O B =
        (PMF.uniformOfFintype Salt).bind (cdhSlice (q := q) g m T O B hQ) := by
      unfold saltedKhPrfCDHGame cdhSlice
      rw [dite_eq_left hQ]
      refine ((congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans
        (PMF.bind_comm _ _ _)).trans (congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
            congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
              PMF.bind_comm _ _ _))))))
    have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
    rw [bfromGame, saltedKhPrfHashedRealExperiment, Internal.bfromGame_sample2_comm,
      bfromGame, saltedKhPrfHashedIdealExperiment, Internal.bfromGame_sample2_comm]
    refine (Internal.bfrom_salt_avg_le O rA iA
      (fun a => (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) * (Game.succProbability (cdhSlice (q := q) g m T O B hQ a) : ℝ))
      (fun _ => by positivity) fun a ha => hashed_slice_cdh_le hQ hg O hB ha).trans_eq ?_
    simp_rw [hcEq, Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, mul_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      mul_left_comm _ (((m + 1) * T : ℕ) : ℝ)]
    rw [← mul_assoc, mul_inv_cancel₀ hSne, one_mul, add_assoc]

/-! ### Closed `T = 1` `CDH` Target Game Non-Vacuity Witness -/

private theorem pos_bind_uniform {α : Type} [Fintype α] [Nonempty α] (x : α)
    (F : α → Game) (h : 0 < (F x true).toReal) :
    0 < ((PMF.uniformOfFintype α).bind F true).toReal := by
  rw [Probability.PMF.bind_apply_toReal]
  have hterm : 0 < ((PMF.uniformOfFintype α) x).toReal * (F x true).toReal := by
    refine mul_pos ?_ h
    rw [Probability.PMF.uniformOfFintype_apply_toReal]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := α))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun a => ((PMF.uniformOfFintype α) a).toReal * (F a true).toReal)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedKhPrfHashedDomain (BitString 4) Bool (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedKhPrfHashedOnline (BitString 4) Bool (ZMod 17) Unit :=
      fun (a, _) => ProbOracleComp.query (a, false, some 0) >>= fun _ => pure (.guess true)
    0 < (Game.succProbability (saltedKhPrfCDHGame (q := 17) (1 : ZMod 17) 0 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O B
  have hQ : 0 < (0 + 1) * 1 := by decide
  rw [Game.coe_succProbability, saltedKhPrfCDHGame, dite_eq_left hQ]
  refine pos_bind_uniform (0 : ZMod 17) _ <| pos_bind_uniform (0 : ZMod 17) _ <|
    pos_bind_uniform (fun _ => false : BitString 4) _ ?_
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle]
  refine pos_bind_uniform (fun _ => 0) _ <| pos_bind_uniform (fun _ => 0) _ <|
    pos_bind_uniform (fun _ => 1 : Bool → ZMod 17) _ <| pos_bind_uniform (fun _ => 0) _ <|
    pos_bind_uniform (0 : Fin ((0 + 1) * 1)) _ ?_
  have hinner : ((ProbComp.eval do
      let (_, log) ← (simulateState logHandler
        (saltedKhPrfHashedTableLoop (fun _ => false : BitString 4) (fun _ => 0) B 0 none)).run []
        |>.run fun p => pure (mkHashedOracle (fun _ => false) (fun _ => 0)
          (fun _ => (1 : ZMod 17) • ((0 : ZMod 17) • (1 : ZMod 17))) (fun _ => 0) p)
      return match log[(0 : Fin ((0 + 1) * 1)).val]? with
        | some ((a', _, some w), _) =>
          decide (a' = (fun _ => false) ∧ (1 : ZMod 17) ≠ 0 ∧
            (1 : ZMod 17)⁻¹ • w = ((0 : ZMod 17) * 0) • (1 : ZMod 17))
        | _ => false) true).toReal = 1 := by
    rw [run_simulateState_log]
    dsimp only [saltedKhPrfHashedTableLoop, B, ProbOracleComp.runLog]
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
      mkHashedOracle]
    dsimp only [StateT.run]
    simp
  exact hinner.symm ▸ zero_lt_one

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
