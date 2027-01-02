/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Coordinate-Set Planting and Identical-Until-Bad Helpers

Internal helper module (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt`).
Provides coordinate-set planting (`plantShift`), stateful set-hit flagging (`evalFlagSet`),
the identical-until-bad bound for arbitrary finite query sets (`abs_run_sub_le_evalFlagSet`), and
the union bound over shifted offsets (`sum_prob_evalFlagSet_shift_le`).
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt.Internal

open Cslib.Crypto.AIROM Cslib.Crypto.AIROM.SaltedOTExt
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SetPlant

variable {Salt R : Type} {k m : ℕ}

/-- The `m` oracle coordinates `{(a, t j + s, j) | j : Fin m}` queried with offset `s`. -/
@[expose] public def shiftCoordSet [DecidableEq Salt] (a : Salt) (t : Fin m → BitString k)
    (s : BitString k) : Finset (SaltedOTExtDomain Salt k m) :=
  Finset.univ.image fun j : Fin m => (a, t j + s, j)

/-- Replace `H` on the shifted coordinates `(a, t j + s, j)` by `v j`. -/
@[expose] public noncomputable def plantShift (a : Salt)
    (t : Fin m → BitString k)
    (s : BitString k) (H : SaltedOTExtDomain Salt k m → R) (v : Fin m → R) :
    SaltedOTExtDomain Salt k m → R :=
  Function.extend (fun j : Fin m => (a, t j + s, j)) v H

/-- `j |-> (a, t j + s, j)` is injective because its third component is `j`. -/
public theorem shiftEmb_injective (a : Salt) (t : Fin m → BitString k) (s : BitString k) :
    Function.Injective (fun j : Fin m => (a, t j + s, j)) := by
  intro j₁ j₂ h
  exact (Prod.mk.inj (Prod.mk.inj h).2).2

/-- Evaluating `plantShift` at `(a, t j + s, j)` returns `v j`. -/
public theorem plantShift_apply_eq (a : Salt) (t : Fin m → BitString k)
    (s : BitString k) (H : SaltedOTExtDomain Salt k m → R) (v : Fin m → R) (j : Fin m) :
    plantShift a t s H v (a, t j + s, j) = v j :=
  (shiftEmb_injective a t s).extend_apply v H j

/-- Outside `shiftCoordSet a t s`, `plantShift` agrees with `H`. -/
public theorem plantShift_apply_of_notMem [DecidableEq Salt] (a : Salt)
    (t : Fin m → BitString k) (s : BitString k) (H : SaltedOTExtDomain Salt k m → R)
    (v : Fin m → R) {q : SaltedOTExtDomain Salt k m} (hq : q ∉ shiftCoordSet a t s) :
    plantShift a t s H v q = H q := by
  have hnot : ¬ ∃ j : Fin m, (a, t j + s, j) = q := fun ⟨j, hj⟩ =>
    hq (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  exact Function.extend_apply' v H q hnot

/-- When `s != 0`, `(a, t j, j)` never lies in `shiftCoordSet a t s`. -/
public theorem keep_notMem_shiftCoordSet [DecidableEq Salt] (a : Salt)
    (t : Fin m → BitString k) {s : BitString k} (hs : s ≠ 0) (j : Fin m) :
    (a, t j, j) ∉ shiftCoordSet a t s := by
  intro hmem
  obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
  have hpair := Prod.mk.inj (Prod.mk.inj hj').2
  cases hpair.2
  have hs0 : s = 0 := by
    have h1 : t j + s = t j + 0 := by simpa using hpair.1
    exact add_left_cancel h1
  exact hs hs0

/-- Number of offsets `s` for which `shiftCoordSet a t s` intersects a fixed set `F`. -/
public theorem card_s_hit_finset_le [DecidableEq Salt] (a : Salt) (t : Fin m → BitString k)
    (F : Finset (SaltedOTExtDomain Salt k m)) :
    (Finset.univ.filter fun s : BitString k => ¬ Disjoint (shiftCoordSet a t s) F).card ≤
      (F.filter fun q => q.1 = a).card := by
  let key : SaltedOTExtDomain Salt k m → BitString k := fun (_, qx, qj) => qx + t qj
  refine (Finset.card_le_card (t := (F.filter fun q => q.1 = a).image key) ?_).trans
    Finset.card_image_le
  intro s hs
  have hnot := (Finset.mem_filter.mp hs).2
  rw [Finset.not_disjoint_iff] at hnot
  obtain ⟨q, hqS, hqF⟩ := hnot
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqS
  refine Finset.mem_image.mpr ⟨(a, t j + s, j), Finset.mem_filter.mpr ⟨hqF, rfl⟩, ?_⟩
  simp only [key]
  rw [add_comm (t j) s, BitString.add_cancel_right]

/-- Stateful oracle answering from `H` and latching `true` on any query in `E`. -/
private def flagSetOracle {D : Type} [DecidableEq D] (H : D → R) (E : Finset D) :
    D → StateT Bool ProbComp R :=
  fun q flag => pure (H q, flag || decide (q ∈ E))

/-- Run `p` against `flagSetOracle H E` starting from `flag`, returning `true` if `E` is hit. -/
public def evalFlagSet {D : Type} [DecidableEq D] (H : D → R) (E : Finset D) (flag : Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagSetOracle H E)).run flag >>= fun vh => pure vh.2

private theorem evalFlagSet_query_inr {D : Type} [DecidableEq D] (H : D → R) (E : Finset D)
    (flag : Bool) (q : D) (cont : R → ProbOracleComp (fun _ : D => R) Bool) :
    evalFlagSet H E flag (OracleComp.query (Sum.inr q) >>= cont) =
      evalFlagSet H E (flag || decide (q ∈ E)) (cont (H q)) := by
  change evalFlagSet H E flag (ProbOracleComp.query q >>= cont) = _
  rw [evalFlagSet, runState_bind, runState_query, evalFlagSet]
  congr 1

private theorem prob_evalFlagSet_inl {D : Type} [DecidableEq D] (H : D → R) (E : Finset D)
    (flag : Bool) (d : ℕ) (cont : Fin (d + 1) → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[evalFlagSet H E flag (OracleComp.query (Sum.inl d) >>= cont)] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), Pr[evalFlagSet H E flag (cont c)] := by
  have heq : evalFlagSet H E flag (OracleComp.query (Sum.inl d) >>= cont) =
      ProbComp.unifFin d >>= fun c => evalFlagSet H E flag (cont c) := by
    simp only [evalFlagSet, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_evalFlagSet_true {D : Type} [DecidableEq D] (H : D → R) (E : Finset D)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    Pr[evalFlagSet H E true p] = 1 := by
  induction p using OracleComp.induction with
  | pure b => simp [evalFlagSet, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      change Pr[evalFlagSet H E true (OracleComp.query (Sum.inl d) >>= cont)] = 1
      rw [prob_evalFlagSet_inl]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    | inr q =>
      change Pr[evalFlagSet H E true (OracleComp.query (Sum.inr q) >>= cont)] = 1
      rw [evalFlagSet_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalFlagSet_inr {D : Type} [DecidableEq D] (H : D → R) (E : Finset D)
    (q : D) (cont : R → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[evalFlagSet H E false (OracleComp.query (Sum.inr q) >>= cont)] =
      if q ∈ E then 1 else Pr[evalFlagSet H E false (cont (H q))] := by
  rw [evalFlagSet_query_inr, Bool.false_or]
  by_cases hq : q ∈ E <;> simp [hq, prob_evalFlagSet_true]

/-- Identical-until-bad bound for any two oracles `H, H'` agreeing outside `E`. -/
public theorem abs_run_sub_le_evalFlagSet {D : Type} [DecidableEq D] (H H' : D → R)
    (E : Finset D) (hagree : ∀ q ∉ E, H' q = H q)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    |Pr[p.run fun q => pure (H' q)] - Pr[p.run fun q => pure (H q)]| ≤
      Pr[evalFlagSet H E false p] := by
  induction p using OracleComp.induction with
  | pure b => simp [evalFlagSet, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) fun x => pure (H' x)] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) fun x => pure (H x)]| ≤
        Pr[evalFlagSet H E false (OracleComp.query (Sum.inl d) >>= cont)]
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalFlagSet_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)
    | inr q =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) fun x => pure (H' x)] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) fun x => pure (H x)]| ≤
        Pr[evalFlagSet H E false (OracleComp.query (Sum.inr q) >>= cont)]
      rw [prob_run_query_inr, prob_run_query_inr, prob_evalFlagSet_inr]
      by_cases hq : q ∈ E
      · rw [ite_eq_left hq]
        have h1 : 0 ≤ Pr[ProbOracleComp.run (cont (H' q)) fun x => pure (H' x)] ∧
            Pr[ProbOracleComp.run (cont (H' q)) fun x => pure (H' x)] ≤ 1 :=
          ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
        have h2 : 0 ≤ Pr[ProbOracleComp.run (cont (H q)) fun x => pure (H x)] ∧
            Pr[ProbOracleComp.run (cont (H q)) fun x => pure (H x)] ≤ 1 :=
          ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hq, hagree q hq]
        exact ih (H q)

/-- Union bound over all offsets `s : BitString k` for a `T`-query program hitting
`shiftCoordSet a t s`. -/
public theorem sum_prob_evalFlagSet_shift_le [DecidableEq Salt]
    (H : SaltedOTExtDomain Salt k m → R) (a : Salt) (t : Fin m → BitString k)
    {p : ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => R) Bool} {n : ℕ}
    (hp : p.IsQueryBounded n) :
    ∑ s : BitString k, Pr[evalFlagSet H (shiftCoordSet a t s) false p] ≤ (n : ℝ) := by
  induction hp with
  | pure b n' =>
    simp only [evalFlagSet, runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, Finset.sum_const_zero]
    positivity
  | liftBind q cont n' _ ih =>
    cases q with
    | inl d =>
      change ∑ s : BitString k,
          Pr[evalFlagSet H (shiftCoordSet a t s) false (OracleComp.query (Sum.inl d) >>= cont)] ≤ _
      rw [Finset.sum_congr rfl fun s _ =>
        prob_evalFlagSet_inl H (shiftCoordSet a t s) false d cont]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
      simp only [Sum.elim_inl, add_zero]
    | inr q =>
      rcases q with ⟨qa, qx, qj⟩
      change ∑ s : BitString k,
          Pr[evalFlagSet H (shiftCoordSet a t s) false
            (OracleComp.query (Sum.inr (qa, qx, qj)) >>= cont)] ≤ _
      rw [Finset.sum_congr rfl fun s _ =>
        prob_evalFlagSet_inr H (shiftCoordSet a t s) (qa, qx, qj) cont]
      by_cases ha : qa = a
      · let s₀ : BitString k := qx + t qj
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
        have hmem : (qa, qx, qj) ∈ shiftCoordSet a t s₀ :=
          Finset.mem_image.mpr ⟨qj, Finset.mem_univ qj, by
            simp only [ha, s₀]
            rw [add_comm qx (t qj), BitString.add_cancel_left]⟩
        have hnot_er (s : BitString k) (hs : s ∈ Finset.univ.erase s₀) :
            (qa, qx, qj) ∉ shiftCoordSet a t s := fun hm => by
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hm
          have hpair := Prod.mk.inj (Prod.mk.inj hj').2
          cases hpair.2
          exact Finset.ne_of_mem_erase hs <| by
            dsimp only [s₀]
            rw [← hpair.1, add_comm (t qj) s, BitString.add_cancel_right]
        have hrest : ∑ s ∈ Finset.univ.erase s₀,
            (if (qa, qx, qj) ∈ shiftCoordSet a t s then (1 : ℝ) else
              Pr[evalFlagSet H (shiftCoordSet a t s) false (cont (H (qa, qx, qj)))]) ≤ (n' : ℝ) :=
          (Finset.sum_congr rfl fun s hs => ite_eq_right (hnot_er s hs)).trans_le <|
            (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans
              (ih (H (qa, qx, qj)))
        rw [ite_eq_left hmem]
        simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one]
        linarith
      · have hnot (s : BitString k) : (qa, qx, qj) ∉ shiftCoordSet a t s := fun hm => by
          obtain ⟨_, _, hj⟩ := Finset.mem_image.mp hm
          exact ha (Prod.mk.inj hj).1.symm
        simp_rw [ite_eq_right (hnot _)]
        simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one]
        linarith [ih (H (qa, qx, qj))]

end SetPlant

end Cslib.Crypto.AIROM.SaltedOTExt.Internal
