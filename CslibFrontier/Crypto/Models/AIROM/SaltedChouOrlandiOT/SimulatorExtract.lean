/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorCoupling
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorExtractDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Helpers
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorIntercept
import Mathlib.Tactic.Positivity

/-!
# Pointwise 5-Mode Square-DH Extraction Bound for Salted Chou-Orlandi OT

Proves `badSim_le_five_sq_sqDH`: for every fixed oracle `H` and every good challenge `(s, a)`
with `(a * a) smul g != 0`, the real-vs-simulator bad-event probability `Pr[saltedCoOtBadSimLoop]`
is bounded by `5 * T ^ 2` times the probability that the `2 * T`-query extractor `coOtSimToSqDH`
outputs `(a * a) smul g`.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.badSim_le_five_sq_sqDH`: pointwise `5 * T ^ 2`
  extraction bound from `saltedCoOtBadSimLoop` to `coOtSimToSqDH`.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

section ExtractionProof

variable {Salt G State : Type} {q mLen T : ℕ}

private theorem five_sq_mul_unif_fin5_fin_fin (t : ℕ)
    (f : Fin 5 → Fin (t + 1) → Fin (t + 1) → PMF Bool) :
    ((5 : ℝ≥0∞) * ((t + 1 : ℕ) : ℝ≥0∞) ^ 2) *
        ((PMF.uniformOfFintype (Fin 5)).bind fun mode =>
          (PMF.uniformOfFintype (Fin (t + 1))).bind fun i =>
            (PMF.uniformOfFintype (Fin (t + 1))).bind fun j => f mode i j) true =
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), f mode i j true := by
  have htne0 : ((t + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin,
    Nat.cast_ofNat]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, sq, mul_right_comm (5 : ℝ≥0∞) _ (5 : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, mul_assoc ((t + 1 : ℕ) : ℝ≥0∞),
    ENNReal.mul_inv_cancel htne0 (ENNReal.natCast_ne_top _), mul_one,
    ENNReal.mul_inv_cancel htne0 (ENNReal.natCast_ne_top _), one_mul]

private theorem badSim_leaf_neither_le [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (t : ℕ)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded (t + 1))
    (out1 : SaltedCoOtStage1Out G State)
    (kvLog1 : List (SaltedCoOtDomain Salt G × BitString mLen))
    (hdiff : coOtDomDhElem (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) -
      coOtDomDhElem (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) = (a * a) • g)
    (hne : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg ≠
      saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) :
    ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct0 =>
        ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct1 =>
          (ProbOracleComp.simulateState (OracleComp.withLatch
            (coOtSimStage2Handler (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
              (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
              (ct0 + m0) (ct1 + m1))
            (fun extracted x _ _ => coOtStage2Bad
              (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
              (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) extracted x))
            (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩))).run (none, false)
              >>= fun (_, (_, bad)) => pure bad).run fun x => pure (H x)) true ≤
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        ProbComp.eval ((coOtSimExtractMode m0 m1 B s (saltedCoOtSenderMsg g a) out1 kvLog1 mode
          i.val j.val >>= fun out => pure (decide (out = (a * a) • g))).run
            fun x => pure (H x)) true := by
  refine le_trans ?_ ((Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)).symm.trans_le
    (Finset.sum_le_sum_of_subset (Finset.subset_univ ({3, 4} : Finset (Fin 5)))))
  have h34 : (3 : Fin 5).val = 3 ∧ (4 : Fin 5).val = 4 := ⟨rfl, rfl⟩
  simp only [coOtSimExtractMode, h34.1, h34.2, bind_assoc, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform, ← Finset.sum_add_distrib]
  have hlift (f : BitString mLen → PMF Bool) (g1 g2 : Fin (t + 1) → Fin (t + 1) → _ → PMF Bool)
      (h : ∀ ct, f ct true ≤ ∑ i, ∑ j, (g1 i j ct true + g2 i j ct true)) :
      (PMF.uniformOfFintype (BitString mLen)).bind f true ≤
        ∑ i, ∑ j, ((PMF.uniformOfFintype _).bind (g1 i j) true +
          (PMF.uniformOfFintype _).bind (g2 i j) true) := by
    simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib] using
      bind_apply_le_sum (PMF.uniformOfFintype _) Finset.univ f
        (Sum.elim (fun p : Fin (t + 1) × Fin (t + 1) => g1 p.1 p.2)
          (fun p : Fin (t + 1) × Fin (t + 1) => g2 p.1 p.2)) true fun ct _ =>
          (h ct).trans_eq (by
            simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib])
  refine hlift _ _ _ fun ct0 => hlift _ _ _ fun ct1 => ?_
  have h0 := stage2_none_le_sum_intercept H _ _ hne (ct0 + m0) (ct1 + m1) t
    (B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ⟨ct0, ct1⟩⟩)) (hB _) 0 (by omega)
  simp only [Nat.zero_le, Finset.filter_true, run_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_apply] at h0 ⊢
  exact h0.trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => add_le_add
    (intercept_pair_le_diff _ _ _ _ hdiff false) (intercept_pair_le_diff _ _ _ _ hdiff true))

private theorem badSim_leaf_single_mode [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (a : ZMod q) (H : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = (a * a) • g)
    (t : ℕ) (flip : Bool)
    (prog : BitString mLen → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen)
      (SaltedCoOtStage1Out G State ⊕ Bool))
    (hprog : ∀ ct, (prog ct).IsQueryBounded (t + 1)) :
    ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
      (ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
          (fun x _ => decide (x = if flip then q0 else q1)))
        (prog ct)).run false >>= fun (_, b) => pure b).run fun x => pure (H x)) true ≤
      ∑ j : Fin (t + 1), ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
        (ProbOracleComp.simulateState coOtTrace (prog ct)).run [] >>= fun (_, log2) =>
          let dhs2 := log2.map coOtDomDhElem
          pure (decide ((if flip then dhs2.getD j.val 0 - coOtDomDhElem q1
            else coOtDomDhElem q0 - dhs2.getD j.val 0) = (a * a) • g))).run
              fun x => pure (H x)) true := by
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact bind_apply_le_sum _ Finset.univ _ _ true fun ct _ => by
    simpa only [bind_assoc, run_bind, ProbComp.eval_bind] using
      eval_latch_le_sum_trace_diff g a H q0 q1 hdiff t (prog ct) (hprog ct) flip

private theorem badSim_leaf_le_five_sq_extract [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q) (hsq : (a * a) • g ≠ 0)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (t : ℕ)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded (t + 1))
    (out1 : SaltedCoOtStage1Out G State) (log1 : List (SaltedCoOtDomain Salt G))
    (hlen : log1.length ≤ t + 1) :
    ProbComp.eval ((saltedCoOtBadSimLeaf g m0 m1 s a B out1 log1).run fun x => pure (H x)) true ≤
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        ProbComp.eval ((coOtSimExtractMode m0 m1 B s (saltedCoOtSenderMsg g a) out1
          (log1.map fun x => (x, H x)) mode i.val j.val >>=
            fun out => pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true := by
  let A := saltedCoOtSenderMsg g a
  let q0 := saltedCoOtKey0Input s a A out1.recvMsg
  let q1 := saltedCoOtKey1Input s a A out1.recvMsg
  let F (m : Fin 5) (i j : Fin (t + 1)) := ProbComp.eval
    ((coOtSimExtractMode m0 m1 B s A out1 (log1.map fun x => (x, H x)) m i.val j.val >>=
      fun out => pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true
  have hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = (a * a) • g :=
    saltedCoOt_dhElem_sub g out1.recvMsg a
  have hle (m : Fin 5) (i : Fin (t + 1)) {x : ℝ≥0∞} (hx : x ≤ ∑ j, F m i j) :
      x ≤ ∑ m, ∑ i, ∑ j, F m i j :=
    hx.trans ((Finset.single_le_sum (f := fun i => ∑ j, F m i j) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun m => ∑ i, ∑ j, F m i j)
      (fun _ _ => zero_le) (Finset.mem_univ m)))
  by_cases h0 : q0 ∈ log1
  · obtain ⟨i0, hi0, hget0⟩ := List.mem_iff_getElem.mp h0
    by_cases h1 : q1 ∈ log1
    · obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp h1
      refine hle 0 ⟨i0, hi0.trans_le hlen⟩ (le_trans ?_
        (Finset.single_le_sum (f := F 0 ⟨i0, hi0.trans_le hlen⟩)
          (fun _ _ => zero_le) (Finset.mem_univ (⟨i1, hi1.trans_le hlen⟩ : Fin (t + 1)))))
      dsimp only [F, A, q0, q1] at h0 h1 hget0 hget1 hdiff ⊢
      simp [saltedCoOtBadSimLeaf, h0, h1, coOtSimExtractMode, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1, hget0, hget1, hdiff]
    · refine hle 1 ⟨i0, hi0.trans_le hlen⟩ ?_
      dsimp only [F, A, q0, q1] at h0 h1 hget0 hdiff ⊢
      simpa only [saltedCoOtBadSimLeaf, h0, h1, ↓reduceIte, Bool.false_eq_true,
        coOtSimExtractMode, Fin.val_one, List.getElem?_map, List.getElem?_eq_getElem hi0,
        Option.map_some, hget0, bind_assoc, run_bind, run_query, pure_bind] using
          badSim_leaf_single_mode g a H q0 q1 hdiff t false
            (fun ct1 => B (Sum.inr ⟨s, A, out1.state, ⟨m0 + H q0, ct1⟩⟩)) (fun _ => hB _)
  · by_cases h1 : q1 ∈ log1
    · obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp h1
      refine hle 2 ⟨i1, hi1.trans_le hlen⟩ ?_
      dsimp only [F, A, q0, q1] at h0 h1 hget1 hdiff ⊢
      simpa only [saltedCoOtBadSimLeaf, h0, h1, ↓reduceIte, coOtSimExtractMode, Fin.val_two,
        List.getElem?_map, List.getElem?_eq_getElem hi1, Option.map_some, hget1, bind_assoc,
        run_bind, run_query, pure_bind] using badSim_leaf_single_mode g a H q0 q1 hdiff t true
          (fun ct0 => B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + H q1⟩⟩)) (fun _ => hB _)
    · dsimp only [A, q0, q1] at h0 h1 hdiff ⊢
      simpa only [saltedCoOtBadSimLeaf, h0, h1, ↓reduceIte] using
        badSim_leaf_neither_le g m0 m1 s a H t B hB out1 (log1.map fun x => (x, H x)) hdiff
          ((saltedCoOtKey0Input_ne_key1Input s g out1.recvMsg a).mpr hsq)

/-- **Pointwise 5-Mode Square-DH Extraction Bound.** For every oracle `H` and every good
challenge `(s, a)` with `(a * a) smul g != 0`, the real-vs-simulator bad event probability is
bounded by `5 * T ^ 2` times the probability that `coOtSimToSqDH` outputs `(a * a) smul g`. -/
public theorem badSim_le_five_sq_sqDH [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (hsq : (a * a) • g ≠ 0) (H : SaltedCoOtDomain Salt G → BitString mLen)
    {B : SaltedCoOtOnline Salt G State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[(saltedCoOtBadSimLoop g m0 m1 s a B).run fun x => pure (H x)] ≤
      5 * (T : ℝ) ^ 2 *
        Pr[(coOtSimToSqDH T m0 m1 B (s, a • g) >>= fun out =>
          pure (decide (out = (a * a) • g))).run fun x => pure (H x)] := by
  let μ1 := ProbComp.eval (((ProbOracleComp.simulateState coOtTrace
    (B (Sum.inl (s, saltedCoOtSenderMsg g a)))).run []).run fun x => pure (H x))
  have henn : ProbComp.eval ((saltedCoOtBadSimLoop g m0 m1 s a B).run fun x => pure (H x)) true ≤
      (5 * (T : ℝ≥0∞) ^ 2) * ProbComp.eval ((coOtSimToSqDH T m0 m1 B (s, a • g) >>= fun out =>
        pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true := by
    cases T with
    | zero =>
      rw [saltedCoOtBadSimLoop, run_bind, ProbComp.eval_bind, PMF.bind_apply]
      refine (le_of_eq (tsum_eq_zero_iff.mpr fun ⟨r1, log1⟩ => ?_)).trans zero_le
      by_cases hmem : (r1, log1) ∈ μ1.support
      · cases r1 with
        | inr _ => simp
        | inl out1 =>
          have hnil := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (support_len_coOtTrace_le H
            (hB (Sum.inl (s, saltedCoOtSenderMsg g a))) (Sum.inl out1) log1 hmem))
          refine mul_eq_zero_of_right _ (by
            simp only [saltedCoOtBadSimLeaf, hnil, List.not_mem_nil, ↓reduceIte, run_bind,
              run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
            exact tsum_eq_zero_iff.mpr fun _ => mul_eq_zero_of_right _
              (tsum_eq_zero_iff.mpr fun _ => mul_eq_zero_of_right _ (by
                simpa only [run_bind, ProbComp.eval_bind, PMF.bind_apply] using
                  withLatch_zero_queries_false H _ _ none _ (hB _))))
      · rw [(μ1.apply_eq_zero_iff _).mpr hmem, zero_mul]
    | succ t =>
      have hkl := run_coOtKeyLog_eq_map_trace H (B (Sum.inl (s, a • g))) []
      simp only [List.map_nil] at hkl
      simp only [saltedCoOtBadSimLoop, coOtSimToSqDH, bind_assoc, run_bind, hkl,
        map_eq_pure_bind, pure_bind, ProbComp.eval_bind, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ⟨r1, log1⟩ => ?_
      rw [← mul_assoc, mul_comm (5 * ((t + 1 : ℕ) : ℝ≥0∞) ^ 2), mul_assoc]
      by_cases hmem : (r1, log1) ∈ μ1.support
      · refine mul_le_mul_right ?_ _
        cases r1 with
        | inr _ => simp
        | inl out1 =>
          simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
          rw [← PMF.bind_apply]
          simp_rw [PMF.bind_bind, ← ProbComp.eval_bind, ← run_bind]
          rw [five_sq_mul_unif_fin5_fin_fin t]
          exact badSim_leaf_le_five_sq_extract g m0 m1 s a hsq H t B hB out1 log1
            (support_len_coOtTrace_le H (hB (Sum.inl (s, saltedCoOtSenderMsg g a))) (Sum.inl out1)
              log1 hmem)
      · change μ1 (r1, log1) * _ ≤ μ1 (r1, log1) * _
        rw [(μ1.apply_eq_zero_iff _).mpr hmem, zero_mul, zero_mul]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top T))) (PMF.apply_ne_top _ _)) henn).trans_eq
    (by simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_natCast])

end ExtractionProof

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
