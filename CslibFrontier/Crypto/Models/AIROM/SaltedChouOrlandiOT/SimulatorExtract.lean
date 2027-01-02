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
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Probability.PMF.UniformEval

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

private theorem single_le_triple_sum {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ≥0∞) (i₁ : ι₁) (i₂ : ι₂) {x : ℝ≥0∞} (hx : x ≤ ∑ i₃, f i₁ i₂ i₃) :
    x ≤ ∑ a, ∑ b, ∑ c, f a b c :=
  hx.trans ((Finset.single_le_sum (f := fun b => ∑ c, f i₁ b c) (fun _ _ => zero_le)
    (Finset.mem_univ i₂)).trans (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, f a b c)
    (fun _ _ => zero_le) (Finset.mem_univ i₁)))

private theorem eval_eq_zero_of_pr (a : ProbComp Bool) (h : Pr[a] = 0) :
    ProbComp.eval a true = 0 := by
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), h, ENNReal.ofReal_zero]

private theorem eval_le_sum_of_pr {ι : Type} (s : Finset ι) (a : ProbComp Bool)
    (b : ι → ProbComp Bool) (h : Pr[a] ≤ ∑ i ∈ s, Pr[b i]) :
    ProbComp.eval a true ≤ ∑ i ∈ s, ProbComp.eval (b i) true := by
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at h
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)).mp h

private theorem eval_le_double_sum_add_of_pr {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (a : ProbComp Bool) (b₁ b₂ : ι₁ → ι₂ → ProbComp Bool)
    (h : Pr[a] ≤ ∑ i, ∑ j, (Pr[b₁ i j] + Pr[b₂ i j])) :
    ProbComp.eval a true ≤
      ∑ i, ∑ j, (ProbComp.eval (b₁ i j) true + ProbComp.eval (b₂ i j) true) := by
  have hsum : (∑ i, ∑ j, (Pr[b₁ i j] + Pr[b₂ i j])) =
      (∑ i, ∑ j, (ProbComp.eval (b₁ i j) true + ProbComp.eval (b₂ i j) true)).toReal := by
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [ENNReal.toReal_sum fun _ _ =>
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩]
    exact Finset.sum_congr rfl fun _ _ =>
      (ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).symm
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.add_ne_top.mpr
      ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)).mp (h.trans_eq hsum)

private theorem badSim_leaf_single_mode [DecidableEq Salt] [Zero G] [Sub G] [SMul (ZMod q) G]
    [DecidableEq G] (g : G) (m0 m1 : BitString mLen) (s : Salt) (a : ZMod q)
    (H : SaltedCoOtDomain Salt G → BitString mLen) (t : ℕ)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded (t + 1))
    (out1 : SaltedCoOtStage1Out G State) (log1 : List (SaltedCoOtDomain Salt G))
    (hlen : log1.length ≤ t + 1) (target : G)
    (hdiff : coOtDomDhElem (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) -
      coOtDomDhElem (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) = target)
    (flip : Bool)
    (hmem : (if flip then saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg
      else saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) ∈ log1)
    (hnot : (if flip then saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg
      else saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg) ∉ log1) :
    let A := saltedCoOtSenderMsg g a
    let q0 := saltedCoOtKey0Input s a A out1.recvMsg
    let q1 := saltedCoOtKey1Input s a A out1.recvMsg
    let prog (ct : BitString mLen) :=
      B (Sum.inr ⟨s, A, out1.state, if flip then ⟨ct, m1 + H q1⟩ else ⟨m0 + H q0, ct⟩⟩)
    ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
      (ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
          (fun x _ => decide (x = if flip then q0 else q1)))
        (prog ct)).run false >>= fun (_, b) => pure b).run fun x => pure (H x)) true ≤
      ∑ mode : Fin 5, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        ProbComp.eval ((coOtSimExtractMode m0 m1 B s A out1
          (log1.map fun x => (x, H x)) mode i.val j.val >>=
            fun out => pure (decide (out = target))).run fun x => pure (H x)) true := by
  intro A q0 q1 prog
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  let i : Fin (t + 1) := ⟨idx, hidx.trans_le hlen⟩
  refine single_le_triple_sum _ (if flip then 2 else 1) i ?_
  have hsum : ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
      (ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
          (fun x _ => decide (x = if flip then q0 else q1)))
        (prog ct)).run false >>= fun (_, b) => pure b).run fun x => pure (H x)) true ≤
      ∑ j : Fin (t + 1), ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) >>= fun ct =>
        (ProbOracleComp.simulateState coOtTrace (prog ct)).run [] >>= fun (_, log2) =>
          let dhs2 := log2.map coOtDomDhElem
          pure (decide ((if flip then dhs2.getD j.val 0 - coOtDomDhElem q1
            else coOtDomDhElem q0 - dhs2.getD j.val 0) = target))).run
              fun x => pure (H x)) true := by
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact Probability.PMF.bind_apply_le_sum _ Finset.univ _ _ true fun ct _ => by
      simpa only [bind_assoc, run_bind, ProbComp.eval_bind] using
        eval_le_sum_of_pr Finset.univ _ _
          (eval_latch_le_sum_trace_diff H q0 q1 target hdiff t (prog ct) (hB _) flip)
  refine hsum.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  cases flip <;>
    simp [i, prog, A, q0, q1, coOtSimExtractMode, List.getElem?_map, List.getElem?_eq_getElem hidx,
      hget]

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
  have hdiff : coOtDomDhElem q0 - coOtDomDhElem q1 = (a * a) • g :=
    saltedCoOt_dhElem_sub g out1.recvMsg a
  let F (m : Fin 5) (i j : Fin (t + 1)) := ProbComp.eval
    ((coOtSimExtractMode m0 m1 B s A out1 (log1.map fun x => (x, H x)) m i.val j.val >>=
      fun out => pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true
  by_cases h0 : q0 ∈ log1
  · by_cases h1 : q1 ∈ log1
    · obtain ⟨i0, hi0, hget0⟩ := List.mem_iff_getElem.mp h0
      obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp h1
      refine single_le_triple_sum F 0 ⟨i0, hi0.trans_le hlen⟩ (le_trans ?_
        (Finset.single_le_sum (f := F 0 _) (fun _ _ => zero_le)
          (Finset.mem_univ (⟨i1, hi1.trans_le hlen⟩ : Fin (t + 1)))))
      dsimp only [F, A, q0, q1] at h0 h1 hget0 hget1 hdiff ⊢
      simp [saltedCoOtBadSimLeaf, h0, h1, coOtSimExtractMode, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1, hget0, hget1, hdiff]
    · dsimp only [A, q0, q1] at h0 h1 hdiff ⊢
      simpa only [saltedCoOtBadSimLeaf, h0, h1, ↓reduceIte, Bool.false_eq_true,
        bind_assoc, run_bind, run_query, pure_bind] using
        badSim_leaf_single_mode g m0 m1 s a H t B hB out1 log1 hlen ((a * a) • g) hdiff false h0 h1
  · by_cases h1 : q1 ∈ log1
    · dsimp only [A, q0, q1] at h0 h1 hdiff ⊢
      simpa only [saltedCoOtBadSimLeaf, h0, h1, ↓reduceIte,
        bind_assoc, run_bind, run_query, pure_bind] using
        badSim_leaf_single_mode g m0 m1 s a H t B hB out1 log1 hlen ((a * a) • g) hdiff true h1 h0
    · refine le_trans ?_ ((Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)).symm.trans_le
        (Finset.sum_le_sum_of_subset (Finset.subset_univ ({3, 4} : Finset (Fin 5)))))
      have h34 : (3 : Fin 5).val = 3 ∧ (4 : Fin 5).val = 4 := ⟨rfl, rfl⟩
      dsimp only [A, q0, q1] at h0 h1 hdiff ⊢
      simpa only [saltedCoOtBadSimLeaf, h0, h1, ↓reduceIte, coOtSimExtractMode, h34.1, h34.2,
        bind_assoc, pure_bind, ← Finset.sum_add_distrib] using
        eval_le_double_sum_add_of_pr _ _ _ (stage2_neither_le_sum_diff H
          (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
          (saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out1.recvMsg)
          ((saltedCoOtKey0Input_ne_key1Input s g out1.recvMsg a).mpr hsq) m0 m1 ((a * a) • g)
          hdiff t (fun ct => B (Sum.inr ⟨s, saltedCoOtSenderMsg g a, out1.state, ct⟩))
          (fun _ => hB _))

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
                  eval_eq_zero_of_pr _ (withLatch_zero_queries_false H _ _ none _ (hB _)))))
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
          rw [show (5 : ℝ≥0∞) * ((t + 1 : ℕ) : ℝ≥0∞) ^ 2 =
              (Fintype.card (Fin (t + 1)) : ℝ≥0∞) * ((Fintype.card (Fin (t + 1)) : ℝ≥0∞) *
                (Fintype.card (Fin 5) : ℝ≥0∞)) by simp [sq, mul_comm, mul_assoc],
            mul_assoc, mul_assoc, Probability.PMF.card_mul_uniformOfFintype_bind_apply,
            Finset.mul_sum, Finset.mul_sum]
          simp_rw [Probability.PMF.card_mul_uniformOfFintype_bind_apply, Finset.mul_sum,
            Probability.PMF.card_mul_uniformOfFintype_bind_apply]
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
