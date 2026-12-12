/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog

import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith

/-!
# Weighted Bipartite Graph Lemmas and Single-Query Hitting Distributions

This module establishes two core ingredients for the multi-round random-oracle attack in the
roadmap tracked at https://github.com/cslib-community/cslib-frontier/issues/13735:

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb`: oracle-independent weight of the first
  (and only, under `ProbOracleComp.IsQueryBounded 1`) external oracle query issued by a
  `ProbOracleComp`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.bmGraph_minDegree_ge`: in any nonnegatively weighted
  bipartite graph with total edge weight `WE > 0` where every vertex's non-adjacent weighted degree
  sum is at most `η * WE`, every vertex has weighted degree at least `(1 - 2 * η)` times the
  opposite side's total weight.
* `Cslib.Crypto.KeyExchange.RandomOracle.bmGraph_query_cond_le`: for `2 * η < 1`, any `δ`-light
  event `S` on `β` conditioned on edges incident to `a : α` has total weight at most
  `(δ / (1 - 2 * η) ^ 2) * ∑ b, if E a b then u b else 0`.
* `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_sum_le_one`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_ne_top`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_eq_zero_of_isQueryBounded_zero`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_sum_toReal_le`: normalization,
  finiteness, zero-budget vanishing, and budget bounds for `roFirstQueryProb`.
* `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_hit_of_isQueryBounded_one`,
  `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_hit_toReal_of_isQueryBounded_le_one`: exact
  hitting probability of `ProbComp.eval (prog.runLog fun q => pure (H q))` against any fixed
  oracle `H` for `IsQueryBounded b` (`b ≤ 1`) programs.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Weighted Bipartite Graph Lemmas -/

section BipartiteGraph

variable {α β : Type*} [Fintype α] [Fintype β]

/-- One-sided step of `bmGraph_minDegree_ge` when `dA a₀ * W ≤ dB b₀ * U`. -/
private theorem bmGraph_minDegree_step
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (η : ℝ)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (a₀ : α) (b₀ : β)
    (hb₀ : ∀ b, (∑ a, if E a b₀ then w a else 0) ≤ ∑ a, if E a b then w a else 0)
    (hcmp : (∑ b, if E a₀ b then u b else 0) * (∑ a, w a) ≤
      (∑ a, if E a b₀ then w a else 0) * (∑ b, u b)) :
    (1 - 2 * η) * (∑ b, u b) ≤ (∑ b, if E a₀ b then u b else 0) ∧
      (1 - 2 * η) * (∑ a, w a) ≤ (∑ a, if E a b₀ then w a else 0) := by
  let W := ∑ a, w a
  let U := ∑ b, u b
  let dA := ∑ b, if E a₀ b then u b else 0
  let dB := fun b => ∑ a, if E a b then w a else 0
  let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
  let WE_a := ∑ b, if E a₀ b then u b * dB b else 0
  let Wnot_a := ∑ b, if ¬ E a₀ b then u b * dB b else 0
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ => hw a
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun b _ => hu b
  have hdB_nn (b : β) : 0 ≤ dB b := Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact hw a; exact le_rfl]
  have hWE_le : WE ≤ W * U := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw a) (hu b)]
  have hU_pos : 0 < U := by nlinarith
  have hsum_split : WE_a + Wnot_a = WE := by
    simp only [WE_a, Wnot_a, ← Finset.sum_filter]
    rw [Finset.sum_filter_add_sum_filter_not]
    simp only [dB, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      split_ifs <;> simp [mul_comm]
  have hWE_a_le : WE_a ≤ dA * W := by
    calc WE_a ≤ ∑ b, if E a₀ b then u b * W else 0 := Finset.sum_le_sum fun b _ => by
          split_ifs
          · exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact hw a]) (hu b)
          · exact le_rfl
      _ = dA * W := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hWnot_ge : (U - dA) * dB b₀ ≤ Wnot_a := by
    have hsub : U - dA = ∑ b, if ¬ E a₀ b then u b else 0 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (E a₀) u
      simp only [Finset.sum_filter] at hsplit
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [hsub, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by
      split_ifs <;> [simp; exact mul_le_mul_of_nonneg_left (hb₀ b) (hu b)]
  have hWE_a_nn : 0 ≤ WE_a :=
    Finset.sum_nonneg fun b _ => by split_ifs <;> [exact mul_nonneg (hu b) (hdB_nn b); exact le_rfl]
  have hWnot_nn : 0 ≤ Wnot_a :=
    Finset.sum_nonneg fun b _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hu b) (hdB_nn b)]
  have hη0 : 0 ≤ η := by nlinarith [hA a₀]
  have hdA_ge : (1 - 2 * η) * U ≤ dA := by
    by_contra hlt
    push Not at hlt
    have hdA_nn : 0 ≤ dA := Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hu b; exact le_rfl]
    have h2η_lt : 2 * η < 1 := by nlinarith [hA a₀]
    by_cases hb0 : dB b₀ = 0
    · nlinarith [hA a₀]
    · have hb_pos : 0 < dB b₀ := lt_of_le_of_ne (hdB_nn b₀) (Ne.symm hb0)
      nlinarith [hA a₀]
  have h1 := mul_le_mul_of_nonneg_right hdA_ge hW_nn
  exact ⟨hdA_ge, le_of_mul_le_mul_right (show (1 - 2 * η) * W * U ≤ dB b₀ * U by linarith) hU_pos⟩

/-- **Weighted Bipartite Graph Min-Degree Lemma**: if every vertex's non-adjacent weighted degree
sum is at most `η * WE`, then every vertex has weighted degree at least `(1 - 2 * η)` times the
opposite side's total weight. -/
theorem bmGraph_minDegree_ge
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (η : ℝ)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0)) :
    (∀ a, (1 - 2 * η) * (∑ b, u b) ≤ ∑ b, if E a b then u b else 0) ∧
      (∀ b, (1 - 2 * η) * (∑ a, w a) ≤ ∑ a, if E a b then w a else 0) := by
  have hneA : (Finset.univ : Finset α).Nonempty := by
    by_contra hemp
    simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hWE_pos
  have hneB : (Finset.univ : Finset β).Nonempty := by
    by_contra hemp
    simp [Finset.not_nonempty_iff_eq_empty.mp hemp] at hWE_pos
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ
    (fun a => ∑ b, if E a b then u b else 0) hneA
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image Finset.univ
    (fun b => ∑ a, if E a b then w a else 0) hneB
  rcases le_total ((∑ b, if E a₀ b then u b else 0) * (∑ a, w a))
      ((∑ a, if E a b₀ then w a else 0) * (∑ b, u b)) with hle | hge
  · have ⟨h1, h2⟩ := bmGraph_minDegree_step w u E hw hu η hWE_pos hA a₀ b₀
      (fun b => hb₀ b (Finset.mem_univ b)) hle
    exact ⟨fun a => h1.trans (ha₀ a (Finset.mem_univ a)),
      fun b => h2.trans (hb₀ b (Finset.mem_univ b))⟩
  · have hswap : (∑ a, ∑ b, if E a b then w a * u b else 0) =
        ∑ b, ∑ a, if E a b then u b * w a else 0 := by
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [hswap] at hWE_pos hB
    have ⟨h2, h1⟩ := bmGraph_minDegree_step u w (fun b a => E a b) hu hw η hWE_pos hB
      b₀ a₀ (fun a => ha₀ a (Finset.mem_univ a)) hge
    exact ⟨fun a => h1.trans (ha₀ a (Finset.mem_univ a)),
      fun b => h2.trans (hb₀ b (Finset.mem_univ b))⟩

/-- **Query-Conditioning Bound**: in a weighted bipartite graph with min-degree parameter `η`
(`2 * η < 1`), any `δ`-light event `S` on `β` conditioned on edges incident to `a : α` has total
weight at most `(δ / (1 - 2 * η) ^ 2) * ∑ b, if E a b then u b else 0`. -/
theorem bmGraph_query_cond_le
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η δ : ℝ) (hη : 2 * η < 1)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0))
    (S : β → Prop) [∀ b, Decidable (S b)]
    (hS : (∑ b, if S b then u b * (∑ a, if E a b then w a else 0) else 0) ≤
      δ * (∑ a, ∑ b, if E a b then w a * u b else 0))
    (a : α) :
    (∑ b, if S b ∧ E a b then u b else 0) ≤
      (δ / (1 - 2 * η) ^ 2) * (∑ b, if E a b then u b else 0) := by
  have ⟨hdA, hdB⟩ := bmGraph_minDegree_ge w u E hw hu η hWE_pos hA hB
  let W := ∑ a, w a
  let U := ∑ b, u b
  let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
  have h1m : 0 < 1 - 2 * η := by linarith
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ => hw a
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun b _ => hu b
  have hWE_le : WE ≤ W * U := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw a) (hu b)]
  have hW_pos : 0 < W := by nlinarith
  have hS_lhs_nn : 0 ≤ ∑ b, if S b then u b * (∑ a, if E a b then w a else 0) else 0 :=
    Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact mul_nonneg (hu b) (Finset.sum_nonneg fun a _ => by
          split_ifs <;> [exact hw a; exact le_rfl])
      · exact le_rfl
  have hδ : 0 ≤ δ := by nlinarith
  have hS_le1 : (∑ b, if S b ∧ E a b then u b else 0) ≤ ∑ b, if S b then u b else 0 :=
    Finset.sum_le_sum fun b _ => by
      by_cases h1 : S b <;> by_cases h2 : E a b <;> simp [h1, h2, hu b]
  have hS_mul : ((1 - 2 * η) * W) * (∑ b, if S b then u b else 0) ≤ δ * (W * U) := by
    calc ((1 - 2 * η) * W) * (∑ b, if S b then u b else 0)
        = ∑ b, if S b then u b * ((1 - 2 * η) * W) else 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp [mul_comm]
      _ ≤ ∑ b, if S b then u b * (∑ a', if E a' b then w a' else 0) else 0 :=
            Finset.sum_le_sum fun b _ => by
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hdB b) (hu b)
              · exact le_rfl
      _ ≤ δ * WE := hS
      _ ≤ δ * (W * U) := mul_le_mul_of_nonneg_left hWE_le hδ
  have hS_U : (1 - 2 * η) * (∑ b, if S b then u b else 0) ≤ δ * U :=
    le_of_mul_le_mul_right (by linarith) hW_pos
  have hfin : (1 - 2 * η) ^ 2 * (∑ b, if S b ∧ E a b then u b else 0) ≤
      δ * (∑ b, if E a b then u b else 0) := by
    have h1 := mul_le_mul_of_nonneg_left (hS_le1.trans ((le_div_iff₀' h1m).mpr hS_U))
      (sq_nonneg (1 - 2 * η))
    have h2 : (1 - 2 * η) ^ 2 * (δ * U / (1 - 2 * η)) = δ * ((1 - 2 * η) * U) := by field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hdA a) hδ)
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos h1m 2)]
  exact hfin

end BipartiteGraph

/-! ### Oracle-Independent First-Query Distribution for `IsQueryBounded b` (`b ≤ 1`) -/

section FirstQueryProb

variable {Query Digest α : Type}

/-- Oracle-independent distribution of the first (and only, when `IsQueryBounded 1`) external
query made by a `ProbOracleComp`. -/
@[expose] noncomputable def roFirstQueryProb [DecidableEq Query] :
    ProbOracleComp (ROSpec Query Digest) α → Query → ℝ≥0∞
  | .pure _, _ => 0
  | .liftBind (.inl n) cont, q =>
      ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q
  | .liftBind (.inr q₀) _, q => if q = q₀ then 1 else 0

private theorem roFirstQueryProb_pure [DecidableEq Query] (a : α) (q : Query) :
    roFirstQueryProb (Query := Query) (Digest := Digest) (pure a) q = 0 := rfl

private theorem roFirstQueryProb_sample_bind [DecidableEq Query] (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) q =
      ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q := by
  rw [ProbOracleComp.sample_unifFin]; rfl

private theorem roFirstQueryProb_query_bind [DecidableEq Query] (q₀ : Query)
    (cont : Digest → ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb (ProbOracleComp.query q₀ >>= cont) q = if q = q₀ then 1 else 0 := by
  have h : (ProbOracleComp.query q₀ >>= cont) =
      (PFunctor.FreeM.liftBind (Sum.inr q₀) cont : ProbOracleComp (ROSpec Query Digest) α) := by
    simp [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind]
  rw [h]; rfl

private theorem isQueryBounded_sample_cont {n b : ℕ}
    {cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α}
    (hb : (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).IsQueryBounded b)
    (a : Fin (n + 1)) :
    (cont a).IsQueryBounded b := by
  have h' : ProbOracleComp.IsQueryBounded (spec := ROSpec Query Digest)
      (PFunctor.FreeM.liftBind (Sum.inl n) cont) b := by
    simpa [ProbOracleComp.sample_unifFin, OracleComp.query, PFunctor.FreeM.bind_eq_bind] using hb
  simpa [ProbOracleComp.IsQueryBounded] using (OracleComp.IsCostBounded.liftBind_iff.mp h').2 a

private theorem isQueryBounded_query_cont {q₀ : Query} {b : ℕ}
    {cont : Digest → ProbOracleComp (ROSpec Query Digest) α}
    (hb : (ProbOracleComp.query q₀ >>= cont : ProbOracleComp (ROSpec Query Digest) α).IsQueryBounded
      (b + 1)) (d : Digest) :
    (cont d).IsQueryBounded b := by
  have h' : ProbOracleComp.IsQueryBounded (spec := ROSpec Query Digest)
      (PFunctor.FreeM.liftBind (Sum.inr q₀) cont) (b + 1) := by
    simpa [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind] using hb
  simpa [ProbOracleComp.IsQueryBounded] using (OracleComp.IsCostBounded.liftBind_iff.mp h').2 d

private theorem not_isQueryBounded_query_zero {q₀ : Query}
    {cont : Digest → ProbOracleComp (ROSpec Query Digest) α} :
    ¬ (ProbOracleComp.query q₀ >>= cont : ProbOracleComp (ROSpec Query Digest) α).IsQueryBounded
        0 := by
  intro h0
  have h' : ProbOracleComp.IsQueryBounded (spec := ROSpec Query Digest)
      (PFunctor.FreeM.liftBind (Sum.inr q₀) cont) 0 := by
    simpa [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind] using h0
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h').1
  simp at hle

/-- Pointwise upper bound `roFirstQueryProb prog q ≤ 1`. -/
private theorem roFirstQueryProb_le_one [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb prog q ≤ 1 := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp [roFirstQueryProb_pure]
  | sample_bind n cont ih =>
    rw [roFirstQueryProb_sample_bind]
    calc ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q
        ≤ ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a) _
      _ = 1 := by
          simp only [mul_one]
          simpa [tsum_fintype] using (PMF.uniformOfFintype (Fin (n + 1))).tsum_coe
  | query_bind q₀ cont _ =>
    rw [roFirstQueryProb_query_bind]
    split_ifs <;> simp

/-- Total mass of `roFirstQueryProb` over all queries is at most `1`. -/
theorem roFirstQueryProb_sum_le_one [Fintype Query] [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ∑ q : Query, roFirstQueryProb prog q ≤ 1 := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp [roFirstQueryProb_pure]
  | sample_bind n cont ih =>
    simp only [roFirstQueryProb_sample_bind]
    rw [Finset.sum_comm]
    calc ∑ a : Fin (n + 1),
            ∑ q : Query, PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q
        = ∑ a : Fin (n + 1),
            PMF.uniformOfFintype (Fin (n + 1)) a * ∑ q : Query, roFirstQueryProb (cont a) q :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a) _
      _ = 1 := by
            simp only [mul_one]
            simpa [tsum_fintype] using (PMF.uniformOfFintype (Fin (n + 1))).tsum_coe
  | query_bind q₀ cont _ => simp [roFirstQueryProb_query_bind]

/-- Every entry `roFirstQueryProb prog q` is finite (`≠ ⊤`). -/
theorem roFirstQueryProb_ne_top [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb prog q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (roFirstQueryProb_le_one prog q)

/-- A `0`-query-bounded program has `roFirstQueryProb = 0`. -/
theorem roFirstQueryProb_eq_zero_of_isQueryBounded_zero [DecidableEq Query]
    {prog : ProbOracleComp (ROSpec Query Digest) α} (h0 : prog.IsQueryBounded 0) (q : Query) :
    roFirstQueryProb prog q = 0 := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp [roFirstQueryProb_pure]
  | sample_bind n cont ih =>
    simp [roFirstQueryProb_sample_bind, fun a => ih a (isQueryBounded_sample_cont h0 a)]
  | query_bind q₀ cont _ =>
    exact absurd h0 not_isQueryBounded_query_zero

/-- Real-valued sum of `roFirstQueryProb` is bounded by the program's query budget `b`. -/
theorem roFirstQueryProb_sum_toReal_le [Fintype Query] [DecidableEq Query]
    {prog : ProbOracleComp (ROSpec Query Digest) α} {b : ℕ} (hb : prog.IsQueryBounded b) :
    (∑ q : Query, (roFirstQueryProb prog q).toReal) ≤ (b : ℝ) := by
  cases b with
  | zero =>
    simp [roFirstQueryProb_eq_zero_of_isQueryBounded_zero hb]
  | succ b' =>
    have hne : ∀ q : Query, roFirstQueryProb prog q ≠ ⊤ := roFirstQueryProb_ne_top prog
    have h1 : (∑ q : Query, roFirstQueryProb prog q) ≤ 1 := roFirstQueryProb_sum_le_one prog
    ennreal_to_real at h1
    cast_linarith [h1, Nat.succ_pos b']

/-- **Oracle-Independent Hitting Law (`IsQueryBounded 1`)**: for any program making at most `1`
external query, its probability of hitting any set `S : Finset Query` against any fixed oracle `H`
equals `∑ q ∈ S, roFirstQueryProb prog q`. -/
theorem eval_runLog_hit_of_isQueryBounded_one [DecidableEq Query]
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α}
    (h1 : prog.IsQueryBounded 1) (S : Finset Query) :
    (ProbComp.eval (prog.runLog fun q => pure (H q))).toOuterMeasure
        {p | ∃ q ∈ roLogQueries p.2, q ∈ S} =
      ∑ q ∈ S, roFirstQueryProb prog q := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    have hpure : ProbComp.eval ((pure a : ProbOracleComp (ROSpec Query Digest) α).runLog
        fun q => pure (H q)) = PMF.pure (a, []) := by
      rw [ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
    rw [hpure, PMF.toOuterMeasure_pure_apply]
    simp [roFirstQueryProb_pure, roLogQueries]
  | sample_bind n cont ih =>
    rw [eval_runLog_sample_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype]
    simp_rw [fun a => ih a (isQueryBounded_sample_cont h1 a), Finset.mul_sum,
      roFirstQueryProb_sample_bind]
    rw [Finset.sum_comm]
  | query_bind q₀ cont _ =>
    have hcont0 : (cont (H q₀)).IsQueryBounded 0 := isQueryBounded_query_cont h1 (H q₀)
    rw [eval_runLog_query_bind, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    have hterm (p : α × List (Query × Digest)) :
        Set.indicator ((fun x : α × List (Query × Digest) => (x.1, (q₀, H q₀) :: x.2)) ⁻¹'
          {x | ∃ q ∈ roLogQueries x.2, q ∈ S})
          (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))) p =
        if q₀ ∈ S then ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q)) p else 0 := by
      by_cases hmem : p ∈ (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))).support
      · have hnil : p.2 = [] :=
          List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hcont0.length_runLog_le _ _ hmem))
        have hq : roLogQueries ((q₀, H q₀) :: p.2) = {q₀} := by simp [hnil, roLogQueries]
        by_cases hS : q₀ ∈ S <;> simp [hq, hS]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
    simp_rw [hterm]
    by_cases hS : q₀ ∈ S
    · simp [hS, (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))).tsum_coe,
        roFirstQueryProb_query_bind]
    · simp [hS, roFirstQueryProb_query_bind]

/-- Real-valued hitting law for any program making at most `b ≤ 1` external queries. -/
theorem eval_runLog_hit_toReal_of_isQueryBounded_le_one [DecidableEq Query]
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α}
    {b : ℕ} (hb : prog.IsQueryBounded b) (hb1 : b ≤ 1) (S : Finset Query) :
    ((ProbComp.eval (prog.runLog fun q => pure (H q))).toOuterMeasure
        {p | ∃ q ∈ roLogQueries p.2, q ∈ S}).toReal =
      ∑ q ∈ S, (roFirstQueryProb prog q).toReal := by
  rw [eval_runLog_hit_of_isQueryBounded_one H (hb.mono hb1) S,
    ENNReal.toReal_sum fun q _ => roFirstQueryProb_ne_top prog q]

end FirstQueryProb

end Cslib.Crypto.KeyExchange.RandomOracle
