/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Salted vs. Unsalted Separation for Hybrid KEM-DEM PKE in `AI-ROM`

This module proves that salting is necessary against large preprocessing advice for the hybrid
KEM-DEM scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs`.

For the unsalted single-key scheme (`Salt = Unit`, `PK = Unit`), any bijection
`fwd : Unit -> X -> X`, and advice size `S >= |X|`, the zero-RO-query preprocessing adversary
`unsaltedHybridPKETableAdversary` stores `H ((), (), Sum.inl (inv y)) 0` for each `y : X` and
achieves exact advantage `1 / 2` in `IND$-CPA` and `1` in left-vs-right `IND-CPA`. By contrast,
with `Salt = BitString 20`, every `(4, 0)`-`AI-ROM` adversary on `X = BitString 2`, `mLen = 1`
achieves advantage strictly below `1 / 8` in both games.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedHybridPKETableAdversary`: zero-RO-query preprocessing adversary
  against the unsalted scheme for any bijection `fwd`.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedHybridPKETableAdversary`: zero online RO queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedHybridPKETableAdversary_realRand_eq`: exact `1 / 2`
  `IND$-CPA` break.
* `Cslib.Crypto.AIROM.advantage_unsaltedHybridPKETableAdversary_lr_eq`: exact `1` left-vs-right
  `IND-CPA` break.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_hybridPKE_separation`: concrete separation witness
  (exact `1 / 2` in `IND$-CPA` and `1` in left-vs-right `IND-CPA` unsalted vs. `< 1 / 8` salted,
  for every bijection `fwd`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Fixed-Advice Zero-RO-Query Attack -/

private noncomputable def hybridAdvice {X : Type} [Fintype X] [Nonempty X] {mLen S : ℕ}
    (fwd : Unit → X → X) (H : SaltedHybridDomain Unit Unit X (mLen + 1) → BitString (mLen + 1)) :
    BitString S :=
  fun i => if h : i.val < Fintype.card X then
    H ((), (), Sum.inl (Function.invFun (fwd ()) ((Fintype.equivFin X).symm ⟨i.val, h⟩))) 0
  else false

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`, `PK = Unit`) hybrid
KEM-DEM scheme using `S >= |X|` advice bits. Works for any bijection `fwd ()`. -/
public noncomputable def unsaltedHybridPKETableAdversary {X Req : Type} [Fintype X] [Nonempty X]
    {mLen S : ℕ} (fwd : Unit → X → X) (req : Req) (hS : Fintype.card X ≤ S) :
    SaltedHybridAdversary Unit Unit X Unit Req Bool (mLen + 1) S where
  preprocess H := hybridAdvice fwd H
  online σ
    | (_, _, none) => pure (.inl (req, ()))
    | (_, _, some (_, ct)) =>
      let idx := Fintype.equivFin X ct.kem
      pure (.inr (ct.body 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩))

/-- `unsaltedHybridPKETableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHybridPKETableAdversary {X Req : Type}
    [Fintype X] [Nonempty X] {mLen S : ℕ} (fwd : Unit → X → X) (req : Req)
    (hS : Fintype.card X ≤ S) :
    (unsaltedHybridPKETableAdversary (mLen := mLen) fwd req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    rcases c with ⟨_, _, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_unsalted_realSel_eq {X Req : Type} [Fintype X] [Nonempty X]
    {mLen S : ℕ} (fwd : Unit → X → X) (hbij : Function.Bijective (fwd ()))
    (sel : Req → BitString (mLen + 1)) (req : Req) (hS : Fintype.card X ≤ S) :
    (Game.succProbability (open scoped Classical in
      airomGame (saltedHybridPKERealSelExp (pure ()) fwd sel)
        (unsaltedHybridPKETableAdversary (mLen := mLen) fwd req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  classical
  let _ : Fintype (SaltedHybridDomain Unit Unit X (mLen + 1) → BitString (mLen + 1)) :=
    Pi.instFintype
  let A := unsaltedHybridPKETableAdversary (mLen := mLen) fwd req hS
  have hwin (H : SaltedHybridDomain Unit Unit X (mLen + 1) → BitString (mLen + 1)) :
      Pr[(saltedHybridPKERealSelExp (pure ()) fwd sel (A.online (A.preprocess H))).run
        fun q => pure (H q)] = if sel req 0 then (0 : ℝ) else 1 := by
    have hidx (x : X) : hybridAdvice (S := S) fwd H
        ⟨(Fintype.equivFin X (fwd () x)).val,
          lt_of_lt_of_le (Fintype.equivFin X (fwd () x)).isLt hS⟩ =
        H ((), (), Sum.inl x) 0 := by
      simp [hybridAdvice, (Fintype.equivFin X (fwd () x)).isLt,
        Function.leftInverse_invFun hbij.1 x]
    unfold saltedHybridPKERealSelExp
    simp only [A, unsaltedHybridPKETableAdversary, run_bind, run_sample, run_query, run_pure,
      pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.pure_apply]
    simp_rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    have hbit (x : X) : ((sel req + H ((), (), Sum.inl x)) 0 ==
        hybridAdvice (S := S) fwd H ⟨(Fintype.equivFin X (fwd () x)).val,
          lt_of_lt_of_le (Fintype.equivFin X (fwd () x)).isLt hS⟩) = !(sel req 0) := by
      rw [hidx x]
      change (xor (sel req 0) (H ((), (), Sum.inl x) 0) == H ((), (), Sum.inl x) 0) = _
      cases sel req 0 <;> cases H ((), (), Sum.inl x) 0 <;> rfl
    simp_rw [hbit]
    cases sel req 0 <;> simp
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hsum_eq : ∑ H, (uniformOracle (SaltedHybridDomain Unit Unit X (mLen + 1))
        (BitString (mLen + 1)) H).toReal *
        Pr[(saltedHybridPKERealSelExp (pure ()) fwd sel (A.online (A.preprocess H))).run
          fun q => pure (H q)] =
      ∑ H, (uniformOracle (SaltedHybridDomain Unit Unit X (mLen + 1))
        (BitString (mLen + 1)) H).toReal * (if sel req 0 then (0 : ℝ) else 1) :=
    Finset.sum_congr rfl fun H _ => congrArg _ (hwin H)
  rw [hsum_eq, ← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ _), one_mul]

private theorem pmf_unif_head_beq {mLen : ℕ} (b : Bool) :
    ((PMF.uniformOfFintype (BitString (mLen + 1))).bind
      fun c => PMF.pure (c 0 == b)) true = 2⁻¹ := by
  let flip (c : BitString (mLen + 1)) : BitString (mLen + 1) := Function.update c 0 (!c 0)
  have hinv : Function.Involutive flip := fun c => by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [flip]
    · simp [flip, hi]
  let S₁ : Finset (BitString (mLen + 1)) := Finset.univ.filter fun c => c 0 == b
  let S₂ : Finset (BitString (mLen + 1)) := Finset.univ.filter fun c => !(c 0 == b)
  have hcard_eq : S₁.card = S₂.card :=
    Finset.card_bij (fun c _ => flip c)
      (fun c hc => by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, flip,
          Function.update_self] at hc ⊢
        cases h0 : c 0 <;> cases hb : b <;> simp_all)
      (fun _ _ _ _ h => hinv.injective h)
      (fun c hc => ⟨flip c, by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, flip,
          Function.update_self] at hc ⊢
        cases h0 : c 0 <;> cases hb : b <;> simp_all, hinv c⟩)
  have hsum : S₁.card + S₂.card = Fintype.card (BitString (mLen + 1)) := by
    rw [← Finset.card_univ]
    simpa [S₁, S₂] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (mLen + 1)))) (p := fun c => c 0 == b)
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter fun a : BitString (mLen + 1) => true = (a 0 == b)) = S₁ :=
    Finset.filter_congr fun _ _ => eq_comm
  have h2 : (Fintype.card (BitString (mLen + 1)) : ENNReal) = 2 * (S₁.card : ENNReal) := by
    exact_mod_cast (by omega : Fintype.card (BitString (mLen + 1)) = 2 * S₁.card)
  have hc0 : (S₁.card : ENNReal) ≠ 0 := by
    exact_mod_cast (by
      have hpos : 0 < Fintype.card (BitString (mLen + 1)) := Fintype.card_pos
      omega : S₁.card ≠ 0)
  rw [hfilt, h2, mul_comm, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
    mul_assoc, ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), mul_one]

private theorem prob_unif_head_beq_drop {mLen : ℕ} (b : Bool) :
    Pr[($ᵗ BitString (mLen + 1)) >>= fun c₁ => ($ᵗ BitString (mLen + 1)) >>= fun _ =>
      pure (c₁ 0 == b)] = 1 / 2 := by
  have hdrop (c₁ : BitString (mLen + 1)) :
      Pr[($ᵗ BitString (mLen + 1)) >>= fun _ => pure (c₁ 0 == b)] = Pr[pure (c₁ 0 == b)] := by
    rw [ProbComp.probability_bind, ← Finset.sum_mul,
      Probability.PMF.sum_toReal (ProbComp.eval _), one_mul]
  rw [ProbComp.probability_bind]
  simp_rw [hdrop]
  rw [← ProbComp.probability_bind, show ProbComp.eval
      (($ᵗ BitString (mLen + 1)) >>= fun c₁ => pure (c₁ 0 == b)) =
      (PMF.uniformOfFintype (BitString (mLen + 1))).bind fun c₁ => PMF.pure (c₁ 0 == b) by
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure],
    pmf_unif_head_beq]
  norm_num

/-- **Unsalted `IND$-CPA` Constant-Advantage Break.** Exact advantage `1 / 2` with `S >= |X|`
advice bits and zero online RO queries, for every bijection `fwd ()`. -/
public theorem advantage_unsaltedHybridPKETableAdversary_realRand_eq {X : Type}
    [Fintype X] [Nonempty X] {mLen S : ℕ} (fwd : Unit → X → X)
    (hbij : Function.Bijective (fwd ())) (hS : Fintype.card X ≤ S) :
    (Game.advantage
      (saltedHybridPKERealGame (pure ()) fwd
        (unsaltedHybridPKETableAdversary (Req := BitString (mLen + 1)) (mLen := mLen)
          fwd (fun _ => false) hS))
      (saltedHybridPKERandGame (pure ()) fwd
        (unsaltedHybridPKETableAdversary (Req := BitString (mLen + 1)) (mLen := mLen)
          fwd (fun _ => false) hS)) : ℝ) = 1 / 2 := by
  classical
  let _ : Fintype (SaltedHybridDomain Unit Unit X (mLen + 1) → BitString (mLen + 1)) :=
    Pi.instFintype
  let A := unsaltedHybridPKETableAdversary (Req := BitString (mLen + 1)) (mLen := mLen)
    fwd (fun _ => false) hS
  have hreal : (Game.succProbability (saltedHybridPKERealGame (pure ()) fwd A) : ℝ) = 1 :=
    (congrArg NNReal.toReal (congrArg Game.succProbability
      (airomGame_congr_decEq _ _ _ _))).trans
      (succProb_unsalted_realSel_eq fwd hbij id (fun _ => false) hS)
  have hrand : (Game.succProbability (saltedHybridPKERandGame (pure ()) fwd A) : ℝ) = 1 / 2 := by
    have hrun (H : SaltedHybridDomain Unit Unit X (mLen + 1) → BitString (mLen + 1)) :
        Pr[(saltedHybridPKERandExp (pure ()) fwd (A.online (A.preprocess H))).run
          fun q => pure (H q)] = 1 / 2 := by
      unfold saltedHybridPKERandExp
      simp only [A, unsaltedHybridPKETableAdversary, run_bind, run_sample, run_pure, pure_bind]
      rw [ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
      rw [ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      have havg : ∑ a : X, Pr[($ᵗ BitString (mLen + 1)) >>= fun c₁ =>
            ($ᵗ BitString (mLen + 1)) >>= fun _ =>
              pure (c₁ 0 == hybridAdvice (S := S) fwd H
                ⟨(Fintype.equivFin X (fwd () a)).val,
                  lt_of_lt_of_le (Fintype.equivFin X (fwd () a)).isLt hS⟩)] =
          ∑ _a : X, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun _ _ => prob_unif_head_beq_drop _
      rw [havg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X)) :
          (Fintype.card X : ℝ) ≠ 0)]
    have hrand_cls : (Game.succProbability (open scoped Classical in
        airomGame (saltedHybridPKERandExp (pure ()) fwd) A) : ℝ) = 1 / 2 := by
      rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
      rw [show _ = ∑ H, (uniformOracle (SaltedHybridDomain Unit Unit X (mLen + 1))
            (BitString (mLen + 1)) H).toReal * (1 / 2 : ℝ) from
          Finset.sum_congr rfl fun H _ => congrArg _ (hrun H),
        ← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ _), one_mul]
    exact (congrArg NNReal.toReal (congrArg Game.succProbability
      (airomGame_congr_decEq _ _ _ _))).trans hrand_cls
  rw [Game.coe_advantage, hreal, hrand]
  norm_num

/-- **Unsalted Left-vs-Right `IND-CPA` Constant-Advantage Break.** Exact advantage `1` with
`S >= |X|` advice bits and zero online RO queries, for every bijection `fwd ()`. -/
public theorem advantage_unsaltedHybridPKETableAdversary_lr_eq {X : Type}
    [Fintype X] [Nonempty X] {mLen S : ℕ} (fwd : Unit → X → X)
    (hbij : Function.Bijective (fwd ())) (hS : Fintype.card X ≤ S) :
    (Game.advantage
      (saltedHybridPKELRGame (pure ()) fwd false
        (unsaltedHybridPKETableAdversary (mLen := mLen) fwd (fun _ => false, fun _ => true) hS))
      (saltedHybridPKELRGame (pure ()) fwd true
        (unsaltedHybridPKETableAdversary (mLen := mLen) fwd (fun _ => false, fun _ => true) hS)) :
      ℝ) = 1 := by
  have hL : (Game.succProbability (saltedHybridPKELRGame (pure ()) fwd false
      (unsaltedHybridPKETableAdversary (mLen := mLen) fwd (fun _ => false, fun _ => true) hS)) :
      ℝ) = 1 :=
    (congrArg NNReal.toReal (congrArg Game.succProbability
      (airomGame_congr_decEq _ _ _ _))).trans
      (succProb_unsalted_realSel_eq fwd hbij
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if false then p.2 else p.1)
        (fun _ => false, fun _ => true) hS)
  have hR : (Game.succProbability (saltedHybridPKELRGame (pure ()) fwd true
      (unsaltedHybridPKETableAdversary (mLen := mLen) fwd (fun _ => false, fun _ => true) hS)) :
      ℝ) = 0 :=
    (congrArg NNReal.toReal (congrArg Game.succProbability
      (airomGame_congr_decEq _ _ _ _))).trans
      (succProb_unsalted_realSel_eq fwd hbij
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if true then p.2 else p.1)
        (fun _ => false, fun _ => true) hS)
  rw [Game.coe_advantage, hL, hR]
  norm_num

/-- **Salted vs. Unsalted Hybrid KEM-DEM Separation Witness.** On `PK = Unit`, `X = BitString 2`,
`mLen = 1`, `S = 4`, and `T = 0`, for every bijection `fwd ()`: the unsalted (`Salt = Unit`) scheme
is broken with zero online RO queries and exact advantage `1 / 2` (`IND$-CPA`) and `1`
(`LR IND-CPA`), whereas every `(4, 0)`-`AI-ROM` adversary against the salted scheme
(`Salt = BitString 20`) achieves advantage strictly below `1 / 8` in both games. -/
public theorem salted_vs_unsalted_hybridPKE_separation
    (fwd : Unit → BitString 2 → BitString 2) (hbij : Function.Bijective (fwd ())) :
    (∃ (hS : Fintype.card (BitString 2) ≤ 4),
      (unsaltedHybridPKETableAdversary (Req := BitString 1) (mLen := 0)
        fwd (fun _ => false) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedHybridPKERealGame (Salt := Unit) (pure ()) fwd
          (unsaltedHybridPKETableAdversary (Req := BitString 1) (mLen := 0)
            fwd (fun _ => false) hS))
        (saltedHybridPKERandGame (Salt := Unit) (pure ()) fwd
          (unsaltedHybridPKETableAdversary (Req := BitString 1) (mLen := 0)
            fwd (fun _ => false) hS)) : ℝ) = 1 / 2 ∧
      (unsaltedHybridPKETableAdversary (Req := BitString 1 × BitString 1) (mLen := 0)
        fwd (fun _ => false, fun _ => true) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedHybridPKELRGame (Salt := Unit) (pure ()) fwd false
          (unsaltedHybridPKETableAdversary (mLen := 0)
            fwd (fun _ => false, fun _ => true) hS))
        (saltedHybridPKELRGame (Salt := Unit) (pure ()) fwd true
          (unsaltedHybridPKETableAdversary (mLen := 0)
            fwd (fun _ => false, fun _ => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedHybridAdversary (BitString 20) Unit (BitString 2) State (BitString 1) Bool 1 4),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHybridPKERealGame (pure ()) fwd A)
        (saltedHybridPKERandGame (pure ()) fwd A) : ℝ) < 1 / 8) ∧
    (∀ {State : Type}
      (A : SaltedHybridAdversary (BitString 20) Unit (BitString 2) State
        (BitString 1 × BitString 1) Bool 1 4),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHybridPKELRGame (pure ()) fwd false A)
        (saltedHybridPKELRGame (pure ()) fwd true A) : ℝ) < 1 / 8) := by
  have hS : Fintype.card (BitString 2) ≤ 4 := by simp [BitString]
  have hnum (c : ℝ) (hc : c = 2 ∨ c = 4) :
      (4096 : ℝ) / (Fintype.card (BitString 20) : ℝ) + (c * (0 : ℕ) : ℝ) * 1 +
        2 * Real.log 2 * ((4 : ℝ) + 4) * ((2 * 0 + 2 : ℕ) : ℝ) / (4096 : ℝ) +
        (2 : ℝ) ^ (-(4 : ℝ)) < 1 / 8 := by
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow]
    rcases hc with rfl | rfl
    · norm_num at hlog ⊢
      linarith
    · norm_num at hlog ⊢
      linarith
  refine ⟨⟨hS, isQueryBounded_unsaltedHybridPKETableAdversary fwd _ hS,
    advantage_unsaltedHybridPKETableAdversary_realRand_eq fwd hbij hS,
    isQueryBounded_unsaltedHybridPKETableAdversary fwd _ hS,
    advantage_unsaltedHybridPKETableAdversary_lr_eq (mLen := 0) fwd hbij hS⟩, ?_, ?_⟩
  · intro State A hA
    obtain ⟨_, _, hbd⟩ := airom_saltedHybridPKERealRand_le (T := 0) (pure ()) fwd A hA
    exact (hbd 4096 (by norm_num) 4 (by norm_num) 1
      fun _ _ => NNReal.coe_le_one.mpr (Game.succProbability_le_one _)).trans_lt
      (hnum 2 (Or.inl rfl))
  · intro State A hA
    obtain ⟨_, _, hbd⟩ := airom_saltedHybridPKELR_le (T := 0) (pure ()) fwd A hA
    exact (hbd 4096 (by norm_num) 4 (by norm_num) 1
      fun _ _ => NNReal.coe_le_one.mpr (Game.succProbability_le_one _)).trans_lt
      (hnum 4 (Or.inr rfl))

end Cslib.Crypto.AIROM
