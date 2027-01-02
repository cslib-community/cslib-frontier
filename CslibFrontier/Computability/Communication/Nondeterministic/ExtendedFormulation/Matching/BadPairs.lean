/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.ExtendedFormulation.Matching.GoodPairs
import CslibFrontier.Probability.Entropy.ProductUnbiased

/-!
# Bad-pair probability bounds and expectation reduction

Matching-specific intermediate bad-pair probability bounds and expectation-switching reduction for
the exponential extension-complexity lower bound on the matching polytope, following the arguments
in T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
(2017), `arXiv:1311.2369v4`, Section 3.6 (pp. 16-19) (cited as source passages for the arguments).

Domain and parameter generalizations relative to the source passages:

* **Predicate domain:** Rothvoss v4 (pp. 11-12, 16) restricts bad pairs to bipartite triples
  (`H ⊆ C × D`, `|H| = 3`), whereas `IsUBad`, `IsMBad`, and `IsBad` take arbitrary edge finsets
  `H : Finset (CompleteEdge (Fin P.n))` (instantiated at `M ∩ cutEdges U` for `(U, M) ∈ QSet P 3`
  and at `H ∈ bipartiteMatchings T.C T.D 3`).
* **Expectation switching (`avg_indicator_pMEx_mul_pUEx_le`):** holds for any predicate `E` and any
  real bound `α`, whereas Section 3.6 Eq. (6) (p. 16) writes the display for `IsBad` and `ε`.
* **`U`-bad bound (`exists_delta_m0_uBad_prob_le`):** holds for arbitrary `0 < ε` (via `min ε 1`)
  with `δ > 0` and `m₀ : ℕ` independent of `k` (Section 3.6.1, Lemma 14, pp. 17-18 fixes `k`).
* **Bare `k : ℕ` (`exists_delta_m0_mBad_prob_le`, `exists_delta_m0_bad_prob_le`,
  `exists_delta_m0_bad_pair_expectation_le`):** quantify over bare `k : ℕ` and arbitrary `0 < ε`
  (oddness and `7 ≤ k` enter only via `P : RothvossParams` when `P.k = k`; Section 3.6, Lemma 13,
  Eq. (5), and Lemma 15, pp. 16-19 take odd `k` and `ε > 0`).

## Main results

* `avg_indicator_pMEx_mul_pUEx_le`: reduces `E_T[E_{|H|=3}[1_E * pMEx * pUEx]]` to a per-`(U, M)`
  probability bound over `compatiblePartitions P U M` (source passage: Section 3.6, Eq. (6), p. 16).
* `exists_delta_m0_uBad_prob_le`: `Pr[IsUBad R ε δ] ≤ ε / 2` for `0 < ε` independent of `k`
  (source passage: Section 3.6.1, Lemma 14, pp. 17-18).
* `exists_delta_m0_mBad_prob_le`: `Pr[IsMBad R ε δ] ≤ ε / 2` for bare `k : ℕ` and `0 < ε`
  (source passage: Section 3.6.2, Lemma 15, pp. 18-19).
* `exists_delta_m0_bad_prob_le`, `exists_delta_m0_bad_pair_expectation_le`: `Pr[IsBad R ε δ] ≤ ε`
  and `E_T[E_{|H|=3}[1_BAD * pMEx * pUEx]] ≤ ε * μ_3(R)` for bare `k : ℕ` and `0 < ε`
  (source passages: Section 3.6, Lemma 13 and Eq. (5), p. 16).

## References

* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), `arXiv:1311.2369v4`, Section 3.6 (pp. 16-19) (source passages for the arguments).
* Builds on `GoodPairs.lean`, `Sampling.lean`, `Partition.lean`, `Polytope.lean`, and
  `ProductUnbiased.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching

open Cslib.BitString Cslib.Probability.PMF

section ConstantFiber

private theorem sum_comp_div_card_eq_of_const_fiber {α β : Type*} [DecidableEq β]
    {A : Finset α} {B : Finset β} (g : α → β) {c : ℕ} (hc : 0 < c) (hmaps : ∀ a ∈ A, g a ∈ B)
    (hfib : ∀ b ∈ B, (A.filter fun a => g a = b).card = c) (f : β → ℝ) :
    (∑ a ∈ A, f (g a)) / (A.card : ℝ) = (∑ b ∈ B, f b) / (B.card : ℝ) := by
  have hsum : ∑ a ∈ A, f (g a) = (c : ℝ) * ∑ b ∈ B, f b := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun a => f (g a)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by
      rw [Finset.sum_congr rfl fun a ha => congrArg f (Finset.mem_filter.1 ha).2, Finset.sum_const,
        hfib b hb, nsmul_eq_mul]
  have hnat : A.card = B.card * c := by
    rw [← Finset.filter_eq_self.2 hmaps, ← Finset.sum_card_fiberwise_eq_card_filter A B g,
      Finset.sum_congr rfl fun b hb => hfib b hb, Finset.sum_const, smul_eq_mul]
  rw [hsum, hnat, Nat.cast_mul, mul_comm (B.card : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne')]

private theorem card_filter_div_le_of_invol {β γ : Type*} {B : Finset β} {F : β → Finset γ}
    (g : β → γ → β) {d : ℕ} (hd : 0 < d) (hB : B.Nonempty) (hF : ∀ b ∈ B, (F b).card = d)
    (hmaps : ∀ b ∈ B, ∀ r ∈ F b, g b r ∈ B) (hkeep : ∀ b ∈ B, ∀ r ∈ F b, r ∈ F (g b r))
    (hinvol : ∀ b ∈ B, ∀ r ∈ F b, g (g b r) r = b) (p : β → Prop) [DecidablePred p] {bound : ℝ}
    (hphase2 : ∀ b ∈ B,
      (((F b).filter fun r => p (g b r)).card : ℝ) / ((F b).card : ℝ) ≤ bound) :
    ((B.filter p).card : ℝ) / (B.card : ℝ) ≤ bound := by
  let _ : DecidableEq β := Classical.decEq β
  let A := B.sigma F
  have hfib : ∀ b' ∈ B, (A.filter fun q => g q.1 q.2 = b').card = d := fun b' hb' => by
    rw [← hF b' hb']
    refine (Finset.card_nbij' (fun r => (⟨g b' r, r⟩ : Σ _ : β, γ)) (fun q => q.2)
      (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_sigma.2
        ⟨hmaps b' hb' r hr, hkeep b' hb' r hr⟩, hinvol b' hb' r hr⟩)
      (fun q hq => let ⟨hs, he⟩ := Finset.mem_filter.1 hq
        he ▸ hkeep q.1 (Finset.mem_sigma.1 hs).1 q.2 (Finset.mem_sigma.1 hs).2)
      (fun _ _ => rfl)
      (fun q hq => let ⟨hs, he⟩ := Finset.mem_filter.1 hq
        Sigma.ext (he ▸ hinvol q.1 (Finset.mem_sigma.1 hs).1 q.2 (Finset.mem_sigma.1 hs).2)
          HEq.rfl)).symm
  have hA_card : A.card = B.card * d := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun b hb => hF b hb, Finset.sum_const, smul_eq_mul]
  have havg := sum_comp_div_card_eq_of_const_fiber (A := A) (B := B)
    (fun q : Σ _ : β, γ => g q.1 q.2) hd
    (fun q hq => hmaps q.1 (Finset.mem_sigma.1 hq).1 q.2 (Finset.mem_sigma.1 hq).2) hfib
    (fun b => if p b then (1 : ℝ) else 0)
  rw [← Finset.sum_boole (s := B) (p := p), ← havg,
    div_le_iff₀ (Nat.cast_pos.2 (hA_card ▸ Nat.mul_pos hB.card_pos hd)), Finset.sum_sigma]
  calc ∑ b ∈ B, ∑ r ∈ F b, (if p (g b r) then (1 : ℝ) else 0)
      ≤ ∑ _b ∈ B, bound * (d : ℝ) := Finset.sum_le_sum fun b hb => by
          simpa only [Finset.sum_boole, hF b hb] using
            (div_le_iff₀ (Nat.cast_pos.2 (hF b hb ▸ hd))).1 (hphase2 b hb)
    _ = bound * (A.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hA_card, Nat.cast_mul, mul_left_comm]

variable {P : RothvossParams}

private theorem IsSmall.anti {R : MatchingRectangle P} {δ₁ δ₂ : ℝ} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} (hle : δ₁ ≤ δ₂) (h : IsSmall R δ₂ T H) :
    IsSmall R δ₁ T H :=
  have hrpow := Real.rpow_le_rpow_of_exponent_le one_le_two
    (by nlinarith [Nat.cast_nonneg (α := ℝ) P.m] : -δ₂ * (P.m : ℝ) ≤ -δ₁ * (P.m : ℝ))
  isSmall_iff.2 ((isSmall_iff.1 h).imp (·.trans hrpow) (·.trans hrpow))

open scoped Classical in
/-- Matching-specific intermediate expectation-switching bound: for any event predicate `E` and real
bound `α`, if `Pr_{T ~ P(U, M)}[E T (M ∩ δ(U))] ≤ α` for every `(U, M) ∈ QSet P 3`, then
`E_T[E_{|H|=3}[1_E * pMEx * pUEx]] ≤ α * μ_3(R)`, following the expectation-switching step in
Rothvoss v4 (Section 3.6, Eq. (6), p. 16; generalized here to arbitrary `E` and `α`). -/
theorem avg_indicator_pMEx_mul_pUEx_le (R : MatchingRectangle P)
    (E : RothvossPartition P → Finset (CompleteEdge (Fin P.n)) → Prop) {α : ℝ}
    (hE : ∀ U M, (U, M) ∈ QSet P 3 →
      (((compatiblePartitions P U M).filter fun T => E T (M ∩ cutEdges U)).card : ℝ) /
        ((compatiblePartitions P U M).card : ℝ) ≤ α) :
    avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
      (if E T H then (1 : ℝ) else 0) * pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)) ≤
      α * mu P 3 R := by
  rw [avg_weighted_pMEx_mul_pUEx_eq (.inl rfl) R (fun T H => if E T H then (1 : ℝ) else 0),
    mu_eq, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc _ ≤ ∑ p ∈ QSet P 3, (if p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings then (1 : ℝ) else 0) * α :=
        Finset.sum_le_sum fun p hp => by
          rw [Finset.sum_boole]
          split_ifs
          · simpa only [one_mul] using hE p.1 p.2 hp
          · simp
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_boole, mul_comm]

private theorem hk_sub3_pos (P : RothvossParams) : 0 < P.k - 3 :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) P.hk_ge)

private theorem t_eq_halfM (P : RothvossParams) : P.t = P.halfM * (P.k - 3) + 3 :=
  P.t_eq.trans (P.halfM_eq ▸ rfl)

private theorem card_filter_eq_of_subtype_equiv {α β : Type*} [Fintype α]
    {S : Finset β} (e : α ≃ {b // b ∈ S}) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a).val) :
    (S.filter q).card = (Finset.univ.filter p).card := by
  rw [← Fintype.card_coe (S.filter q), ← Fintype.card_coe (Finset.univ.filter p)]
  exact (Fintype.card_congr
    { toFun := fun ⟨a, ha⟩ =>
        ⟨(e a).val, Finset.mem_filter.2 ⟨(e a).prop, (h a).1 (Finset.mem_filter.1 ha).2⟩⟩
      invFun := fun ⟨b, hb⟩ => ⟨e.symm ⟨b, (Finset.mem_filter.1 hb).1⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, (h _).2 (by simpa using (Finset.mem_filter.1 hb).2)⟩⟩
      left_inv := fun ⟨a, _⟩ => Subtype.ext (e.symm_apply_apply a)
      right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) }).symm

private theorem logb_sub_le_of_div_rpow_mul_le {q δ : ℝ} {m y z : ℕ}
    (hq : 0 < q) (hz : 0 < z)
    (hle : (1 / q) * (2 : ℝ) ^ (-δ * (m : ℝ)) * (z : ℝ) ≤ (y : ℝ)) :
    0 < y ∧ Real.logb 2 z - Real.logb 2 y ≤ Real.logb 2 q + δ * (m : ℝ) := by
  refine ⟨Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hle), ?_⟩
  have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
  rw [Real.logb_mul (by positivity) (Nat.cast_pos.2 hz).ne',
    Real.logb_mul (by positivity) (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos one_lt_two.ne', one_div, Real.logb_inv] at h
  linarith

private theorem exists_nat_logb_add_one_le_mul {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Real.logb 2 (m + 2 : ℕ) + 1 ≤ c * (m : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := c * Real.log 2
  have ha : 0 < a := mul_pos hc hlog2
  refine ⟨Nat.ceil (max 0 (2 * (a - Real.log (a / 4)) / a)), fun m hm => ?_⟩
  have hmul : 2 * (a - Real.log (a / 4)) ≤ a * (m : ℝ) := by
    simpa only [mul_div_cancel₀ _ ha.ne'] using mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hm))) ha.le
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (a / 4) * (2 * ((m + 2 : ℕ) : ℝ)) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  push_cast at h1
  rw [show Real.logb 2 (m + 2 : ℕ) + 1 = Real.log (2 * ((m + 2 : ℕ) : ℝ)) / Real.log 2 by
      rw [Real.logb, Real.log_mul two_ne_zero (by positivity), add_div, div_self hlog2.ne',
        add_comm], div_le_iff₀ hlog2]
  have : Real.log (2 * ((m : ℝ) + 2)) ≤ a * (m : ℝ) := by linarith
  simpa only [a, Nat.cast_add, Nat.cast_ofNat, mul_assoc, mul_comm (Real.log 2)] using this

end ConstantFiber

section BlockSwap

open scoped Classical in
private noncomputable def perfectMatchingsOn {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset (Finset (CompleteEdge V)) :=
  (internalEdges S).powerset.filter fun M => IsMatching M ∧ incidentVertices M = S

private theorem mem_perfectMatchingsOn_iff {V : Type*} [DecidableEq V] {S : Finset V}
    {M : Finset (CompleteEdge V)} :
    M ∈ perfectMatchingsOn S ↔ IsMatching M ∧ M ⊆ internalEdges S ∧ incidentVertices M = S := by
  classical
  simp only [perfectMatchingsOn, Finset.mem_filter, Finset.mem_powerset]
  tauto

private theorem card_perfectMatchingsOn_le {V : Type*} [DecidableEq V] {S : Finset V} {b : ℕ}
    (hle : S.card ≤ b) :
    (perfectMatchingsOn S).card ≤ 2 ^ (b * b) := by
  have h2 : (internalEdges S).card ≤ b * b :=
    ((Finset.card_le_card (t := (S ×ˢ S).biUnion fun p => if h : p.1 ≠ p.2 then {mkEdge h} else ∅)
        fun e he => by
          induction e using CompleteEdge.ind with
          | h u v huv =>
            exact Finset.mem_biUnion.2 ⟨(u, v), Finset.mem_product.2
              ⟨mem_internalEdges_iff.1 he u ((mem_mkEdge_iff huv).2 (.inl rfl)),
                mem_internalEdges_iff.1 he v ((mem_mkEdge_iff huv).2 (.inr rfl))⟩,
              by simp [huv]⟩).trans
      Finset.card_biUnion_le).trans <| (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by
        split_ifs <;> simp).trans <| by
      simpa [Finset.card_product] using Nat.mul_le_mul hle hle
  exact ((Finset.card_le_card fun _ hM => Finset.mem_powerset.2
    (mem_perfectMatchingsOn_iff.1 hM).2.1).trans_eq (Finset.card_powerset _)).trans
    (Nat.pow_le_pow_right (by decide) h2)

variable {P : RothvossParams} {U : Finset (Fin P.n)} {M : Finset (CompleteEdge (Fin P.n))}
  {T : RothvossPartition P}

private def cutC0 (U : Finset (Fin P.n)) (M : Finset (CompleteEdge (Fin P.n))) : Finset (Fin P.n) :=
  incidentVertices (M ∩ cutEdges U) ∩ U

private def Closed {V : Type*} [DecidableEq V] (M : Finset (CompleteEdge V)) (S : Finset V) :
    Prop := ∀ e ∈ M, ∀ v ∈ e.val, v ∈ S → e ∈ internalEdges S

private theorem sym2_eq_of_mem {V : Type*} {a b : V} {z : Sym2 V} (hab : a ≠ b)
    (ha : a ∈ z) (hb : b ∈ z) : s(a, b) = z := by
  induction z using Sym2.ind with
  | _ c d =>
    simp only [Sym2.mem_iff, Sym2.eq_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private theorem closed_incidentVertices {V : Type*} [DecidableEq V]
    {M F : Finset (CompleteEdge V)} (hM : IsMatching M) (hFM : F ⊆ M) :
    Closed M (incidentVertices F) := fun _ heM _ hve hv =>
  let ⟨e', he'F, hve'⟩ := mem_incidentVertices_iff.1 hv
  mem_internalEdges_iff.2 fun _ hw =>
    mem_incidentVertices_iff.2 ⟨e', he'F, hM.eq_of_mem heM (hFM he'F) hve hve' ▸ hw⟩

private theorem closed_sdiff {V : Type*} [DecidableEq V] {M : Finset (CompleteEdge V)}
    {S₁ S₂ : Finset V} (h1 : Closed M S₁) (h2 : Closed M S₂) : Closed M (S₁ \ S₂) :=
  fun e heM v hve hv => mem_internalEdges_iff.2 fun w hw => Finset.mem_sdiff.2
    ⟨mem_internalEdges_iff.1 (h1 e heM v hve (Finset.mem_sdiff.1 hv).1) w hw, fun hw2 =>
      (Finset.mem_sdiff.1 hv).2 (mem_internalEdges_iff.1 (h2 e heM w hw hw2) v hve)⟩

private theorem mallRespect_blocks_closed (hM : M ∈ MallRespect T) :
    (∀ i, Closed M (T.A i)) ∧ (∀ i, Closed M (T.B i)) ∧ Closed M (T.C ∪ T.D) := by
  have hblk (S : Finset (Fin P.n))
      (h : ∀ e ∈ M, e ∈ internalEdges S ∨ ∃ W, Disjoint S W ∧ e ∈ internalEdges W) : Closed M S :=
    fun e heM v hve hvS => (h e heM).resolve_right fun ⟨_, hd, heW⟩ =>
      Finset.disjoint_left.1 hd hvS (mem_internalEdges_iff.1 heW v hve)
  refine ⟨fun i => hblk _ fun e heM => ?_, fun i => hblk _ fun e heM => ?_,
      hblk _ fun e heM => ?_⟩ <;>
    rcases T.mem_edges_iff.1 ((mem_mallRespect_iff.1 hM).2 heM) with ⟨j, hj⟩ | hCD | ⟨j, hj⟩
  · exact if h : i = j then .inl (h ▸ hj) else .inr ⟨T.A j, T.hA_disj h, hj⟩
  · exact .inr ⟨T.C ∪ T.D, Finset.disjoint_union_right.2 ⟨T.hAC_disj i, T.hAD_disj i⟩, hCD⟩
  · exact .inr ⟨T.B j, T.hAB_disj i j, hj⟩
  · exact .inr ⟨T.A j, (T.hAB_disj j i).symm, hj⟩
  · exact .inr ⟨T.C ∪ T.D, Finset.disjoint_union_right.2 ⟨T.hBC_disj i, T.hBD_disj i⟩, hCD⟩
  · exact if h : i = j then .inl (h ▸ hj) else .inr ⟨T.B j, T.hB_disj h, hj⟩
  · exact .inr ⟨T.A j, Finset.disjoint_union_left.2 ⟨(T.hAC_disj j).symm, (T.hAD_disj j).symm⟩, hj⟩
  · exact .inl hCD
  · exact .inr ⟨T.B j, Finset.disjoint_union_left.2 ⟨(T.hBC_disj j).symm, (T.hBD_disj j).symm⟩, hj⟩

private theorem inter_internalEdges_mem_perfectMatchingsOn {V : Type*} [DecidableEq V]
    {M : Finset (CompleteEdge V)} {S : Finset V} (hM : IsPerfectMatching M) (hS : Closed M S) :
    M ∩ internalEdges S ∈ perfectMatchingsOn S :=
  mem_perfectMatchingsOn_iff.2 ⟨hM.isMatching.subset Finset.inter_subset_left,
    Finset.inter_subset_right, Finset.Subset.antisymm
      (fun _ hv => let ⟨_, he, hv'⟩ := mem_incidentVertices_iff.1 hv
        mem_internalEdges_iff.1 (Finset.mem_inter.1 he).2 _ hv')
      (fun v hv => let ⟨e, heM, hve⟩ := (isPerfectMatching_iff.1 hM).2 v
        mem_incidentVertices_iff.2 ⟨e, Finset.mem_inter.2 ⟨heM, hS e heM v hve hv⟩, hve⟩)⟩

private theorem card_cutC0 (hp : (U, M) ∈ QSet P 3) : (cutC0 U M).card = 3 :=
  let ⟨_, hMm, hcard⟩ := mem_qSet_iff.1 hp
  (card_incidentVertices_inter_bipartite Finset.disjoint_sdiff <| mem_bipartiteMatchings_iff.2
    ⟨(mem_mall_iff.1 hMm).isMatching.subset Finset.inter_subset_left, fun _ he =>
      let ⟨u, hu, v, hv, hval⟩ := mem_cutEdges_iff.1 (Finset.mem_inter.1 he).2
      mem_bipartiteEdges_iff.2 ⟨u, hu, v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩, hval⟩,
    hcard⟩).1

private theorem compatible_cut_props (hT : T ∈ compatiblePartitions P U M) :
    U ∩ T.C = cutC0 U M ∧ cutC0 U M ⊆ T.C ∧ Disjoint U T.D ∧
      incidentVertices (M ∩ cutEdges U) ⊆ T.C ∪ T.D := by
  obtain ⟨hUR, _, hUC, hMbip⟩ := mem_compatiblePartitions_iff.1 hT
  have hUD : Disjoint U T.D := Finset.disjoint_left.2 fun _ hvU hvD =>
    (Finset.mem_union.1 ((mem_uallRespect_iff.1 hUR).2.1 hvU)).elim
      (fun hvA => let ⟨i, hvi⟩ := T.mem_unionA_iff.1 hvA
        Finset.disjoint_left.1 (T.hAD_disj i) hvi hvD)
      (fun hvC => Finset.disjoint_left.1 T.hCD_disj hvC hvD)
  have hVsub : incidentVertices (M ∩ cutEdges U) ⊆ T.C ∪ T.D := fun v hv =>
    let ⟨_, he, hve⟩ := mem_incidentVertices_iff.1 hv
    mem_internalEdges_iff.1 (bipartiteEdges_subset_internalEdges_union T.C T.D
      (Finset.mem_inter.1 (hMbip.symm ▸ he)).2) v hve
  have hC0 : cutC0 U M ⊆ T.C := fun _ hv => (Finset.mem_union.1
    (hVsub (Finset.mem_inter.1 hv).1)).resolve_right
    (Finset.disjoint_left.1 hUD (Finset.mem_inter.1 hv).2)
  exact ⟨Finset.ext fun _ => by
      simp only [cutC0, Finset.mem_inter]
      exact ⟨fun ⟨hvU, hvC⟩ => ⟨(Finset.mem_inter.1 (hUC ▸ Finset.mem_inter.2 ⟨hvU, hvC⟩)).1, hvU⟩,
        fun ⟨hvH, hvU⟩ => ⟨hvU, hC0 (Finset.mem_inter.2 ⟨hvH, hvU⟩)⟩⟩,
    hC0, hUD, hVsub⟩

private theorem compatible_C_sdiff_closed (hT : T ∈ compatiblePartitions P U M) :
    Closed M (T.C \ cutC0 U M) := fun e heM v hve hv => by
  obtain ⟨_, hMR, hUC, hMbip⟩ := mem_compatiblePartitions_iff.1 hT
  obtain ⟨hvC, hv0⟩ := Finset.mem_sdiff.1 hv
  have hnotH (heH : e ∈ M ∩ cutEdges U) : False := hv0 ((compatible_cut_props hT).1 ▸ hUC.symm ▸
    Finset.mem_inter.2 ⟨mem_incidentVertices_iff.2 ⟨e, heH, hve⟩, hvC⟩)
  refine mem_internalEdges_iff.2 fun w hw => Finset.mem_sdiff.2 ⟨(Finset.mem_union.1
      (mem_internalEdges_iff.1 ((mallRespect_blocks_closed hMR).2.2 e heM v hve
        (Finset.mem_union_left _ hvC)) w hw)).resolve_right fun hwD =>
      hnotH (hMbip ▸ Finset.mem_inter.2 ⟨heM, mem_bipartiteEdges_iff.2 ⟨v, hvC, w, hwD,
        (sym2_eq_of_mem (fun (h : v = w) => Finset.disjoint_left.1 T.hCD_disj hvC (h ▸ hwD))
          hve hw).symm⟩⟩),
    fun hw0 => let ⟨e', he'H, hwe'⟩ := mem_incidentVertices_iff.1 (Finset.mem_inter.1 hw0).1
      hnotH (((mem_mallRespect_iff.1 hMR).1.isMatching.eq_of_mem heM
        (Finset.mem_inter.1 he'H).1 hw hwe').symm ▸ he'H)⟩

private theorem map_mem_compatiblePartitions (σ : Equiv.Perm (Fin P.n))
    (hU : U.map σ.toEmbedding = U) (hM : mapEdges σ M = M)
    (hT : T ∈ compatiblePartitions P U M) : T.map σ ∈ compatiblePartitions P U M := by
  rw [← hU, ← hM, mem_compatiblePartitions_iff]
  rw [mem_compatiblePartitions_iff] at hT
  simpa only [mem_uallRespect_iff, mem_mallRespect_iff, isPerfectMatching_mapEdges_iff,
    RothvossPartition.edges_map, mapEdges_subset_iff, RothvossPartition.unionA_map,
    RothvossPartition.A_map, RothvossPartition.C_map, RothvossPartition.D_map, Finset.card_map,
    ← Finset.map_union, Finset.map_subset_map, Finset.disjoint_map, ← mapEdges_cutEdges,
    ← mapEdges_bipartiteEdges, ← mapEdges_inter, incidentVertices_mapEdges, ← Finset.map_inter,
    (Finset.map_injective σ.toEmbedding).eq_iff, (mapEdges_injective σ).eq_iff] using hT

private noncomputable def matchingSigma {V : Type*} [DecidableEq V]
    {M : Finset (CompleteEdge V)} {S : Finset V} (hM : IsPerfectMatching M) (hS : Closed M S) :
    {v : V // v ∈ S} ≃ Σ e : {e // e ∈ M ∩ internalEdges S}, {v : V // v ∈ e.val.val.toFinset} where
  toFun v :=
    have hex : ∃ e ∈ M ∩ internalEdges S, v.val ∈ e.val :=
      let ⟨e, heM, hve⟩ := (isPerfectMatching_iff.1 hM).2 v.val
      ⟨e, Finset.mem_inter.2 ⟨heM, hS e heM v.val hve v.prop⟩, hve⟩
    ⟨⟨hex.choose, hex.choose_spec.1⟩, ⟨v.val, Sym2.mem_toFinset.2 hex.choose_spec.2⟩⟩
  invFun p := ⟨p.2.val, mem_internalEdges_iff.1 (Finset.mem_inter.1 p.1.prop).2 p.2.val
    (Sym2.mem_toFinset.1 p.2.prop)⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨e, he⟩, ⟨v, hv⟩⟩ => by
    have hex : ∃ e' ∈ M ∩ internalEdges S, v ∈ e'.val := ⟨e, he, Sym2.mem_toFinset.1 hv⟩
    have heq : hex.choose = e := hM.isMatching.eq_of_mem
      (Finset.mem_inter.1 hex.choose_spec.1).1 (Finset.mem_inter.1 he).1
      hex.choose_spec.2 (Sym2.mem_toFinset.1 hv)
    refine Sigma.ext (Subtype.ext heq) ?_
    dsimp only
    exact (Subtype.heq_iff_coe_eq fun _ => by rw [heq]).2 rfl

private theorem card_inter_internalEdges_eq {V : Type*} [DecidableEq V]
    {M : Finset (CompleteEdge V)} (hM : IsPerfectMatching M) {S₁ S₂ : Finset V}
    (hc : S₁.card = S₂.card) (h1 : Closed M S₁) (h2 : Closed M S₂) :
    (M ∩ internalEdges S₁).card = (M ∩ internalEdges S₂).card := by
  have hS {S : Finset V} (h : Closed M S) : 2 * (M ∩ internalEdges S).card = S.card :=
    let c := mem_perfectMatchingsOn_iff.1 (inter_internalEdges_mem_perfectMatchingsOn hM h)
    c.1.card_incidentVertices.symm.trans (congrArg Finset.card c.2.2)
  linarith [hS h1, hS h2]

private theorem exists_swapBlocks {V : Type*} [DecidableEq V] {M : Finset (CompleteEdge V)}
    (hM : IsPerfectMatching M) {S₁ S₂ : Finset V} (hd : Disjoint S₁ S₂) (hc : S₁.card = S₂.card)
    (h1 : Closed M S₁) (h2 : Closed M S₂) :
    ∃ σ : Equiv.Perm V, (∀ v, σ (σ v) = v) ∧ S₁.map σ.toEmbedding = S₂ ∧
      (∀ v, v ∉ S₁ → v ∉ S₂ → σ v = v) ∧ mapEdges σ M = M := by
  let f : {e // e ∈ M ∩ internalEdges S₁} ≃ {e // e ∈ M ∩ internalEdges S₂} :=
    Fintype.equivOfCardEq (by simp [card_inter_internalEdges_eq hM hc h1 h2])
  let φ (e : {e // e ∈ M ∩ internalEdges S₁}) :
      {v : V // v ∈ e.val.val.toFinset} ≃ {v : V // v ∈ (f e).val.val.toFinset} :=
    Fintype.equivOfCardEq (by simp)
  let eV := (matchingSigma hM h1).trans ((Equiv.sigmaCongr f φ).trans (matchingSigma hM h2).symm)
  let fwd (v : V) : V :=
    if h₁ : v ∈ S₁ then (eV ⟨v, h₁⟩).val else if h₂ : v ∈ S₂ then (eV.symm ⟨v, h₂⟩).val else v
  have hinv (v : V) : fwd (fwd v) = v := by
    by_cases h₁ : v ∈ S₁
    · simp [fwd, h₁, Finset.disjoint_right.1 hd (eV ⟨v, h₁⟩).prop, (eV ⟨v, h₁⟩).prop]
    · by_cases h₂ : v ∈ S₂
      · simp [fwd, h₁, h₂, (eV.symm ⟨v, h₂⟩).prop]
      · simp [fwd, h₁, h₂]
  let σ : Equiv.Perm V := ⟨fwd, fwd, hinv, hinv⟩
  have he1 (e₁ : {e // e ∈ M ∩ internalEdges S₁}) : Sym2.map σ e₁.val.val = (f e₁).val.val := by
    have hmem (w : V) (hw : w ∈ e₁.val.val) : σ w ∈ (f e₁).val.val := by
      have hw1 := mem_internalEdges_iff.1 (Finset.mem_inter.1 e₁.prop).2 w hw
      have hms : matchingSigma hM h1 ⟨w, hw1⟩ = ⟨e₁, ⟨w, Sym2.mem_toFinset.2 hw⟩⟩ :=
        (Equiv.eq_symm_apply _).1 rfl
      exact (show σ w = (φ e₁ ⟨w, Sym2.mem_toFinset.2 hw⟩).val by
        simp only [σ, Equiv.coe_fn_mk, fwd, hw1, ↓reduceDIte, eV, Equiv.trans_apply, hms]
        rfl) ▸ Sym2.mem_toFinset.1 (φ e₁ ⟨w, Sym2.mem_toFinset.2 hw⟩).prop
    rcases e₁ with ⟨e₁, he₁⟩
    induction e₁ using CompleteEdge.ind with
    | h a b hab =>
      exact (congrArg (Sym2.map σ) (mkEdge_val hab)).trans (sym2_eq_of_mem (σ.injective.ne hab)
        (hmem a ((mem_mkEdge_iff hab).2 (.inl rfl))) (hmem b ((mem_mkEdge_iff hab).2 (.inr rfl))))
  have hσ2 (z : Sym2 V) : Sym2.map σ (Sym2.map σ z) = z := by
    induction z using Sym2.ind with | _ a b => simp [σ, hinv]
  refine ⟨σ, hinv, Finset.ext fun v => by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ by simp [σ, fwd, ha], fun hv =>
        ⟨(eV.symm ⟨v, hv⟩).val, (eV.symm ⟨v, hv⟩).prop, by simp [σ, fwd, (eV.symm ⟨v, hv⟩).prop]⟩⟩,
    fun v h₁ h₂ => by simp [σ, fwd, h₁, h₂],
    Finset.eq_of_subset_of_card_le (fun e he => ?_) (by rw [card_mapEdges])⟩
  obtain ⟨e', he'M, hmap⟩ := mem_mapEdges_iff.1 he
  induction e' using CompleteEdge.ind with
  | h a b hab =>
    by_cases ha1 : a ∈ S₁
    · have he1' := Finset.mem_inter.2 ⟨he'M, h1 _ he'M a ((mem_mkEdge_iff hab).2 (.inl rfl)) ha1⟩
      exact (Subtype.ext (hmap.symm.trans (he1 ⟨_, he1'⟩)) : e = (f ⟨_, he1'⟩).val) ▸
        (Finset.mem_inter.1 (f ⟨_, he1'⟩).prop).1
    · by_cases ha2 : a ∈ S₂
      · have he2' := Finset.mem_inter.2
          ⟨he'M, h2 _ he'M a ((mem_mkEdge_iff hab).2 (.inl rfl)) ha2⟩
        have h2eq : Sym2.map σ (mkEdge hab).val = (f.symm ⟨mkEdge hab, he2'⟩).val.val := by
          rw [congrArg (fun x => x.val.val) (f.apply_symm_apply ⟨mkEdge hab, he2'⟩).symm,
            ← he1, hσ2]
        exact (Subtype.ext (hmap.symm.trans h2eq) : e = (f.symm ⟨_, he2'⟩).val) ▸
          (Finset.mem_inter.1 (f.symm ⟨_, he2'⟩).prop).1
      · have hnot {S : Finset V} (hS : Closed M S) (ha : a ∉ S) : b ∉ S := fun hb =>
          ha (mem_internalEdges_iff.1 (hS _ he'M b ((mem_mkEdge_iff hab).2 (.inr rfl)) hb) a
            ((mem_mkEdge_iff hab).2 (.inl rfl)))
        exact (Subtype.ext (hmap.symm.trans (by
          simp [σ, fwd, ha1, ha2, hnot h1 ha1, hnot h2 ha2, mkEdge_val])) : e = mkEdge hab) ▸ he'M

private def CanSwap {V : Type*} [DecidableEq V] (M : Finset (CompleteEdge V)) (S₁ S₂ : Finset V) :
    Prop := IsPerfectMatching M ∧ Disjoint S₁ S₂ ∧ S₁.card = S₂.card ∧ Closed M S₁ ∧ Closed M S₂

private def SwapProps {V : Type*} (M : Finset (CompleteEdge V))
    (S₁ S₂ : Finset V) (σ : Equiv.Perm V) : Prop :=
  σ.trans σ = Equiv.refl V ∧ S₁.map σ.toEmbedding = S₂ ∧ S₂.map σ.toEmbedding = S₁ ∧
    (∀ X : Finset V, Disjoint X S₁ → Disjoint X S₂ → X.map σ.toEmbedding = X) ∧ mapEdges σ M = M

open scoped Classical in
private noncomputable def swapBlocks {V : Type*} [LinearOrder V]
    (M : Finset (CompleteEdge V)) (S₁ S₂ : Finset V) : Equiv.Perm V :=
  if h : CanSwap M S₁ S₂ then
    if hne : S₁.Nonempty ∧ S₂.Nonempty then
      if S₁.min' hne.1 < S₂.min' hne.2 then
        Classical.choose (exists_swapBlocks h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      else
        Classical.choose (exists_swapBlocks h.1 h.2.1.symm h.2.2.1.symm h.2.2.2.2 h.2.2.2.1)
    else Equiv.refl V
  else Equiv.refl V

private theorem swapBlocks_symm {V : Type*} [LinearOrder V]
    (M : Finset (CompleteEdge V)) (S₁ S₂ : Finset V) :
    swapBlocks M S₂ S₁ = swapBlocks M S₁ S₂ := by
  classical
  have hsymm : CanSwap M S₁ S₂ ↔ CanSwap M S₂ S₁ :=
    let f {A B} (h : CanSwap M A B) : CanSwap M B A :=
      ⟨h.1, h.2.1.symm, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩
    ⟨f, f⟩
  by_cases h : CanSwap M S₁ S₂
  · by_cases hne : S₁.Nonempty ∧ S₂.Nonempty
    · have hne_min : S₁.min' hne.1 ≠ S₂.min' hne.2 := fun heq =>
        Finset.disjoint_left.1 h.2.1 (S₁.min'_mem hne.1) (heq ▸ S₂.min'_mem hne.2)
      simp only [swapBlocks, h, hsymm.1 h, hne, and_self, ↓reduceDIte]
      rcases lt_or_gt_of_ne hne_min with hlt | hlt <;> simp only [hlt, not_lt.2 hlt.le, ↓reduceIte]
    · simp only [swapBlocks, h, hsymm.1 h, hne, show ¬(S₂.Nonempty ∧ S₁.Nonempty) from
        fun ⟨a, b⟩ => hne ⟨b, a⟩, ↓reduceDIte]
  · simp only [swapBlocks, h, mt hsymm.2 h, ↓reduceDIte]

private theorem swapBlocks_eq_props {V : Type*} [LinearOrder V] {M : Finset (CompleteEdge V)}
    {S₁ S₂ : Finset V} (hM : IsPerfectMatching M) (hd : S₁ = S₂ ∨ Disjoint S₁ S₂)
    (hne : S₁.Nonempty) (hc : S₁.card = S₂.card) (h1 : Closed M S₁) (h2 : Closed M S₂) :
    SwapProps M S₁ S₂ (swapBlocks M S₁ S₂) := by
  classical
  rcases hd with rfl | hd
  · have h : ¬ CanSwap M S₁ S₁ := fun h => hne.ne_empty (disjoint_self.1 h.2.1)
    simp [SwapProps, swapBlocks, h, mapEdges_refl]
  · have h : CanSwap M S₁ S₂ := ⟨hM, hd, hc, h1, h2⟩
    have hne2 : S₁.Nonempty ∧ S₂.Nonempty := ⟨hne, Finset.card_pos.1 (hc ▸ hne.card_pos)⟩
    have hfin {A B : Finset V} (σ : Equiv.Perm V) (hinv : ∀ v, σ (σ v) = v)
        (hm : A.map σ.toEmbedding = B) (hfix : ∀ v, v ∉ A → v ∉ B → σ v = v)
        (hM' : mapEdges σ M = M) : SwapProps M A B σ := by
      have htt : σ.trans σ = Equiv.refl V := Equiv.ext hinv
      refine ⟨htt, hm, by
          rw [← hm, Finset.map_map]
          simpa using congrArg (fun e : Equiv.Perm V => A.map e.toEmbedding) htt,
        fun X hXA hXB => Finset.ext fun v => by
          have hf (a) (ha : a ∈ X) : σ a = a :=
            hfix a (Finset.disjoint_left.1 hXA ha) (Finset.disjoint_left.1 hXB ha)
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨a, ha, hv⟩ => (hv ▸ hf a ha) ▸ ha, fun hv => ⟨v, hv, hf v hv⟩⟩, hM'⟩
    simp only [swapBlocks, h, hne2, and_self, ↓reduceDIte]
    split_ifs
    · have ⟨a, b, c, d⟩ := Classical.choose_spec (exists_swapBlocks hM hd hc h1 h2)
      exact hfin _ a b c d
    · have ⟨a, b, c, d⟩ := Classical.choose_spec (exists_swapBlocks hM hd.symm hc.symm h2 h1)
      have ⟨p, q, r, s, t⟩ := hfin _ a b c d
      exact ⟨p, r, q, fun X x y => s X y x, t⟩

private theorem map_swapBlocks_family {V ι : Type*} [DecidableEq ι]
    {M : Finset (CompleteEdge V)} {f : ι → Finset V} {i₀ r : ι} {σ : Equiv.Perm V}
    (hsp : SwapProps M (f i₀) (f r) σ) (hdisj : Pairwise fun a b => Disjoint (f a) (f b))
    (i : ι) : (f i).map σ.toEmbedding = f (Equiv.swap i₀ r i) := by
  by_cases h1 : i = i₀
  · rw [h1, Equiv.swap_apply_left, hsp.2.1]
  · by_cases h2 : i = r
    · rw [h2, Equiv.swap_apply_right, hsp.2.2.1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hsp.2.2.2.1 _ (hdisj h1) (hdisj h2)

section UBadBound

private def uIdxEquiv (P : RothvossParams) := finCongr P.two_mul_halfM.symm

private def uBlock (C₀ : Finset (Fin P.n)) (T : RothvossPartition P) (i : Fin (2 * P.halfM)) :
    Finset (Fin P.n) :=
  ((uIdxEquiv P).symm i).cases (T.C \ C₀) T.A

private theorem uBlock_zero (C₀ : Finset (Fin P.n)) (T : RothvossPartition P) :
    uBlock C₀ T (uIdxEquiv P 0) = T.C \ C₀ := by simp [uBlock]

private theorem uBlock_succ (C₀ : Finset (Fin P.n)) (T : RothvossPartition P) (j : Fin P.m) :
    uBlock C₀ T (uIdxEquiv P j.succ) = T.A j := by simp [uBlock]

private theorem uBlock_pairwiseDisjoint (C₀ : Finset (Fin P.n)) (T : RothvossPartition P) :
    Pairwise fun i j => Disjoint (uBlock C₀ T i) (uBlock C₀ T j) := fun i j hij => by
  obtain ⟨a, rfl⟩ := (uIdxEquiv P).surjective i
  obtain ⟨b, rfl⟩ := (uIdxEquiv P).surjective j
  revert hij
  exact a.cases (b.cases (fun h => (h rfl).elim) fun l _ =>
    (T.hAC_disj l).symm.mono_left Finset.sdiff_subset) fun k => b.cases
      (fun _ => (T.hAC_disj k).mono_right Finset.sdiff_subset) fun l h =>
        T.hA_disj fun e => h (congrArg (uIdxEquiv P ∘ Fin.succ) e)

private theorem uBlock_props (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (i : Fin (2 * P.halfM)) :
    (uBlock (cutC0 U M) T i).card = P.k - 3 ∧ Disjoint (cutC0 U M) (uBlock (cutC0 U M) T i) ∧
      Closed M (uBlock (cutC0 U M) T i) := by
  obtain ⟨a, rfl⟩ := (uIdxEquiv P).surjective i
  have hC0 := (compatible_cut_props hT).2.1
  exact a.cases ⟨by rw [uBlock_zero, Finset.card_sdiff_of_subset hC0, T.hC_card, card_cutC0 hp],
      uBlock_zero _ T ▸ Finset.disjoint_sdiff, uBlock_zero _ T ▸ compatible_C_sdiff_closed hT⟩
    fun j => ⟨uBlock_succ _ T j ▸ T.hA_card j,
      uBlock_succ _ T j ▸ (T.hAC_disj j).symm.mono_left hC0,
      uBlock_succ _ T j ▸ (mallRespect_blocks_closed (mem_compatiblePartitions_iff.1 hT).2.1).1 j⟩

private def uCutOf (C₀ : Finset (Fin P.n)) (T : RothvossPartition P)
    (y : Fin (2 * P.halfM) → Bool) :=
  C₀ ∪ (Finset.univ.filter fun i => y i = true).biUnion (uBlock C₀ T)

private def uYSet (R : MatchingRectangle P) (C₀ : Finset (Fin P.n)) (T : RothvossPartition P) :=
  (weightLayer (2 * P.halfM) P.halfM).filter fun y => uCutOf C₀ T y ∈ R.cuts

private theorem card_uCutOf (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (y : Fin (2 * P.halfM) → Bool) :
    (uCutOf (cutC0 U M) T y).card = 3 + weight y * (P.k - 3) := by
  rw [uCutOf, Finset.card_union_of_disjoint ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ =>
      (uBlock_props hp hT i).2.1),
    Finset.card_biUnion (fun _ _ _ _ h => uBlock_pairwiseDisjoint _ T h),
    Finset.sum_congr rfl (fun i _ => (uBlock_props hp hT i).1), Finset.sum_const, smul_eq_mul,
    card_cutC0 hp, weight]

private theorem uBlock_disjoint_uCutOf (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) {y : Fin (2 * P.halfM) → Bool}
    {i : Fin (2 * P.halfM)} (hy : y i = false) :
    Disjoint (uCutOf (cutC0 U M) T y) (uBlock (cutC0 U M) T i) :=
  Finset.disjoint_left.2 fun _ hv hvB => (Finset.mem_union.1 hv).elim
    (Finset.disjoint_left.1 (uBlock_props hp hT i).2.1 · hvB) fun hvW =>
    let ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hvW
    Finset.disjoint_left.1 (uBlock_pairwiseDisjoint _ T fun (h : j = i) =>
      Bool.false_ne_true (hy ▸ h ▸ (Finset.mem_filter.1 hj).2)) hvj hvB

private theorem uBlock_subset_uCutOf_iff (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) (y : Fin (2 * P.halfM) → Bool)
    (i : Fin (2 * P.halfM)) :
    uBlock (cutC0 U M) T i ⊆ uCutOf (cutC0 U M) T y ↔ y i = true := by
  cases hy : y i
  · refine ⟨fun hsub => ?_, fun h => (Bool.false_ne_true h).elim⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 ((uBlock_props hp hT i).1.symm ▸ hk_sub3_pos P)
    exact (Finset.disjoint_left.1 (uBlock_disjoint_uCutOf hp hT hy) (hsub hv) hv).elim
  · exact ⟨fun _ => rfl, fun _ => (Finset.subset_biUnion_of_mem (uBlock (cutC0 U M) T)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)).trans Finset.subset_union_right⟩

private theorem uCutOf_mem_uallExtEx_base (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) {b : Bool} {y : Fin (2 * P.halfM) → Bool}
    (hy : y ∈ weightLayer (2 * P.halfM) P.halfM) (hy0 : y (uIdxEquiv P 0) = b) :
    uCutOf (cutC0 U M) T y ∈ uallExtEx T (if b then T.C else cutC0 U M) := by
  have hC0_sub := (compatible_cut_props hT).2.1
  refine mem_uallExtEx_iff.2 ⟨mem_uallRespect_iff.2 ⟨by
      rw [card_uCutOf hp hT y, mem_weightLayer.1 hy, t_eq_halfM P, add_comm],
    fun _ hv => (Finset.mem_union.1 hv).elim (fun h => Finset.mem_union_right _ (hC0_sub h))
      fun hvW => by
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.1 hvW
        obtain ⟨k, rfl⟩ := (uIdxEquiv P).surjective i
        induction k using Fin.cases with
        | zero => exact Finset.mem_union_right _ (Finset.mem_sdiff.1 (uBlock_zero _ T ▸ hvi)).1
        | succ l => exact Finset.mem_union_left _ (T.mem_unionA_iff.2 ⟨l, uBlock_succ _ T l ▸ hvi⟩),
    fun j => by
      cases hyj : y (uIdxEquiv P j.succ)
      · exact .inl (uBlock_succ _ T j ▸ uBlock_disjoint_uCutOf hp hT hyj)
      · exact .inr (uBlock_succ _ T j ▸ (uBlock_subset_uCutOf_iff hp hT y _).2 hyj)⟩,
    Finset.ext fun v => by
      simp only [Finset.mem_inter]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨fun ⟨hvU, hvC⟩ => by_contra fun hv0 => Finset.disjoint_left.1
          (uBlock_disjoint_uCutOf hp hT hy0) hvU (uBlock_zero _ T ▸ Finset.mem_sdiff.2 ⟨hvC, hv0⟩),
          fun hv0 => ⟨Finset.mem_union_left _ hv0, hC0_sub hv0⟩⟩
      · exact ⟨And.right, fun hvC => ⟨if h : v ∈ cutC0 U M then Finset.mem_union_left _ h else
          (uBlock_subset_uCutOf_iff hp hT y _).2 hy0
            (uBlock_zero _ T ▸ Finset.mem_sdiff.2 ⟨hvC, h⟩), hvC⟩⟩⟩

private theorem uCutOf_right_inv_base (hT : T ∈ compatiblePartitions P U M) {b : Bool}
    {U' : Finset (Fin P.n)} (hU' : U' ∈ uallExtEx T (if b then T.C else cutC0 U M)) :
    uCutOf (cutC0 U M) T (fun i => decide (uBlock (cutC0 U M) T i ⊆ U')) = U' := by
  obtain ⟨hU'R, hU'C⟩ := mem_uallExtEx_iff.1 hU'
  obtain ⟨_, hU'sub, hU'blks⟩ := mem_uallRespect_iff.1 hU'R
  have hC0_U' : cutC0 U M ⊆ U' := fun _ hw => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hU'C
    · exact (Finset.mem_inter.1 (hU'C.symm ▸ hw)).1
    · exact (Finset.mem_inter.1 (hU'C.symm ▸ (compatible_cut_props hT).2.1 hw)).1
  refine Finset.ext fun v => ?_
  simp only [uCutOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  refine ⟨fun h => h.elim (hC0_U' ·) (fun ⟨_, hsub, hv⟩ => hsub hv), fun hvU' => ?_⟩
  rcases Finset.mem_union.1 (hU'sub hvU') with hvA | hvC
  · obtain ⟨j, hvj⟩ := T.mem_unionA_iff.1 hvA
    exact .inr ⟨uIdxEquiv P j.succ, (uBlock_succ _ T j).symm ▸
      (hU'blks j).resolve_left (fun hd => Finset.disjoint_left.1 hd hvU' hvj),
      (uBlock_succ _ T j).symm ▸ hvj⟩
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hU'C
    · exact .inl (hU'C ▸ Finset.mem_inter.2 ⟨hvU', hvC⟩)
    · exact if h : v ∈ cutC0 U M then .inl h else .inr ⟨uIdxEquiv P 0, (uBlock_zero _ T).symm ▸
        Finset.sdiff_subset.trans fun _ hw => (Finset.mem_inter.1 (hU'C.symm ▸ hw)).1,
        (uBlock_zero _ T).symm ▸ Finset.mem_sdiff.2 ⟨hvC, h⟩⟩

private theorem weight_decide_uBlock_eq (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) {b : Bool} {U' : Finset (Fin P.n)}
    (hU' : U' ∈ uallExtEx T (if b then T.C else cutC0 U M)) :
    weight (fun i => decide (uBlock (cutC0 U M) T i ⊆ U')) = P.halfM := by
  have hcard := congrArg Finset.card (uCutOf_right_inv_base hT hU')
  rw [card_uCutOf hp hT, (mem_uallRespect_iff.1 (mem_uallExtEx_iff.1 hU').1).1,
    t_eq_halfM P, add_comm 3] at hcard
  exact Nat.eq_of_mul_eq_mul_right (hk_sub3_pos P) (Nat.add_right_cancel hcard)

private theorem uCutOf_bij_base (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (b : Bool) (S : Finset (Finset (Fin P.n))) :
    ((weightLayer (2 * P.halfM) P.halfM).filter fun y =>
        y (uIdxEquiv P 0) = b ∧ uCutOf (cutC0 U M) T y ∈ S).card =
      ((uallExtEx T (if b then T.C else cutC0 U M)).filter (· ∈ S)).card := by
  refine Finset.card_nbij' (uCutOf (cutC0 U M) T)
    (fun U' i => decide (uBlock (cutC0 U M) T i ⊆ U'))
    (fun y hy => Finset.mem_filter.2 ⟨uCutOf_mem_uallExtEx_base hp hT (Finset.mem_filter.1 hy).1
      (Finset.mem_filter.1 hy).2.1, (Finset.mem_filter.1 hy).2.2⟩)
    (fun U' hU' => ?_) (fun y _ => funext fun i => by simp [uBlock_subset_uCutOf_iff hp hT])
    (fun U' hU' => uCutOf_right_inv_base hT (Finset.mem_filter.1 hU').1)
  obtain ⟨hU'1, hU'2⟩ := Finset.mem_filter.1 hU'
  refine Finset.mem_filter.2 ⟨mem_weightLayer.2 (weight_decide_uBlock_eq hp hT hU'1), ?_,
    (uCutOf_right_inv_base hT hU'1).symm ▸ hU'2⟩
  have hU'C := (mem_uallExtEx_iff.1 hU'1).2
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hU'C ⊢
  · exact decide_eq_false fun hsub =>
      let ⟨v, hv⟩ := Finset.card_pos.1 ((uBlock_props hp hT _).1.symm ▸ hk_sub3_pos P)
      (Finset.mem_sdiff.1 (uBlock_zero _ T ▸ hv)).2
        (hU'C ▸ Finset.mem_inter.2 ⟨hsub hv, (Finset.mem_sdiff.1 (uBlock_zero _ T ▸ hv)).1⟩)
  · exact decide_eq_true ((uBlock_zero _ T).symm ▸ Finset.sdiff_subset.trans fun _ hw =>
      (Finset.mem_inter.1 (hU'C.symm ▸ hw)).1)

private def uOutIdx (U : Finset (Fin P.n)) (M : Finset (CompleteEdge (Fin P.n)))
    (T : RothvossPartition P) : Finset (Fin (2 * P.halfM)) :=
  Finset.univ.filter fun i => Disjoint U (uBlock (cutC0 U M) T i)

private theorem uBlock_zero_disj_U (hT : T ∈ compatiblePartitions P U M) :
    Disjoint U (uBlock (cutC0 U M) T (uIdxEquiv P 0)) :=
  uBlock_zero _ T ▸ Finset.disjoint_left.2 fun _ hvU hv => (Finset.mem_sdiff.1 hv).2
    ((compatible_cut_props hT).1 ▸ Finset.mem_inter.2 ⟨hvU, (Finset.mem_sdiff.1 hv).1⟩)

private theorem card_uOutIdx (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M) :
    (uOutIdx U M T).card = P.halfM := by
  let yU : Fin (2 * P.halfM) → Bool := fun i => decide (uBlock (cutC0 U M) T i ⊆ U)
  have hwt : weight yU = P.halfM := weight_decide_uBlock_eq hp hT (b := false)
    (mem_uallExtEx_iff.2 ⟨(mem_compatiblePartitions_iff.1 hT).1, (compatible_cut_props hT).1⟩)
  have hout : uOutIdx U M T = Finset.univ.filter fun i => yU i = false := by
    ext i
    simp only [uOutIdx, yU, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
    refine ⟨fun hd hsub =>
        let ⟨v, hv⟩ := Finset.card_pos.1 ((uBlock_props hp hT i).1.symm ▸ hk_sub3_pos P)
        Finset.disjoint_left.1 hd (hsub hv) hv,
      fun hnsub => ?_⟩
    obtain ⟨a, rfl⟩ := (uIdxEquiv P).surjective i
    induction a using Fin.cases with
    | zero => exact uBlock_zero_disj_U hT
    | succ j => exact ((mem_uallRespect_iff.1 (mem_compatiblePartitions_iff.1 hT).1).2.2
        j).resolve_right (by simpa [uBlock_succ] using hnsub)
  have htot : weight yU + (uOutIdx U M T).card = 2 * P.halfM := by
    rw [weight, ← Finset.card_union_of_disjoint (hout ▸ Finset.disjoint_filter.2 fun _ _ h1 h2 =>
        Bool.false_ne_true (h2.symm.trans h1)),
      show (Finset.univ.filter fun i => yU i = true) ∪ uOutIdx U M T = Finset.univ from
        Finset.ext fun i => by cases hy : yU i <;> simp [hout, hy],
      Finset.card_univ, Fintype.card_fin]
  omega

private noncomputable def uSwap (U : Finset (Fin P.n)) (M : Finset (CompleteEdge (Fin P.n)))
    (T : RothvossPartition P) (r : Fin (2 * P.halfM)) : RothvossPartition P :=
  T.map (swapBlocks M (uBlock (cutC0 U M) T (uIdxEquiv P 0)) (uBlock (cutC0 U M) T r))

private theorem uSwap_props (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (2 * P.halfM)) :
    SwapProps M (uBlock (cutC0 U M) T (uIdxEquiv P 0)) (uBlock (cutC0 U M) T r)
      (swapBlocks M (uBlock (cutC0 U M) T (uIdxEquiv P 0)) (uBlock (cutC0 U M) T r)) :=
  swapBlocks_eq_props (mem_mall_iff.1 (mem_qSet_iff.1 hp).2.1)
    (if h : r = uIdxEquiv P 0 then .inl (h ▸ rfl)
      else .inr (uBlock_pairwiseDisjoint (cutC0 U M) T (Ne.symm h)))
    (Finset.card_pos.1 ((uBlock_props hp hT _).1.symm ▸ hk_sub3_pos P))
    ((uBlock_props hp hT _).1.trans (uBlock_props hp hT r).1.symm)
    (uBlock_props hp hT _).2.2 (uBlock_props hp hT r).2.2

private theorem uBlock_uSwap (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r i : Fin (2 * P.halfM)) :
    uBlock (cutC0 U M) (uSwap U M T r) i =
      uBlock (cutC0 U M) T (Equiv.swap (uIdxEquiv P 0) r i) := by
  set σ := swapBlocks M (uBlock (cutC0 U M) T (uIdxEquiv P 0)) (uBlock (cutC0 U M) T r)
  have hsp := uSwap_props hp hT r
  have hC0 := hsp.2.2.2.1 _ (uBlock_props hp hT _).2.1 (uBlock_props hp hT r).2.1
  have hmap : uBlock (cutC0 U M) (uSwap U M T r) i =
      (uBlock (cutC0 U M) T i).map σ.toEmbedding := by
    obtain ⟨a, rfl⟩ := (uIdxEquiv P).surjective i
    induction a using Fin.cases with
    | zero =>
      change (T.map σ).C \ cutC0 U M = (T.C \ cutC0 U M).map σ.toEmbedding
      rw [RothvossPartition.C_map, Finset.map_sdiff, hC0]
    | succ j => exact RothvossPartition.A_map σ T j
  exact hmap.trans (map_swapBlocks_family hsp (uBlock_pairwiseDisjoint _ T) i)

private theorem uSwap_mem_compatible (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    {r : Fin (2 * P.halfM)} (hr : r ∈ uOutIdx U M T) :
    uSwap U M T r ∈ compatiblePartitions P U M :=
  have hsp := uSwap_props hp hT r
  map_mem_compatiblePartitions _
    (hsp.2.2.2.1 U (uBlock_zero_disj_U hT) (Finset.mem_filter.1 hr).2) hsp.2.2.2.2 hT

private theorem uSwap_keep_and_invol (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (2 * P.halfM)) :
    r ∈ uOutIdx U M (uSwap U M T r) ∧ uSwap U M (uSwap U M T r) r = T :=
  ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa only [uBlock_uSwap hp hT, Equiv.swap_apply_right] using uBlock_zero_disj_U hT⟩, by
    rw [uSwap, uBlock_uSwap hp hT, uBlock_uSwap hp hT, Equiv.swap_apply_left,
      Equiv.swap_apply_right, swapBlocks_symm, uSwap, RothvossPartition.map_trans,
      (uSwap_props hp hT r).1, RothvossPartition.map_refl]⟩

private theorem uCutOf_bij_uSwap (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    {r : Fin (2 * P.halfM)} (hr : r ∈ uOutIdx U M T) (b : Bool)
    (S : Finset (Finset (Fin P.n))) :
    ((weightLayer (2 * P.halfM) P.halfM).filter fun y =>
        y r = b ∧ uCutOf (cutC0 U M) T y ∈ S).card =
      ((uallExtEx (uSwap U M T r) (if b then (uSwap U M T r).C else cutC0 U M)).filter
        (· ∈ S)).card := by
  let σ : Equiv.Perm (Fin (2 * P.halfM)) := Equiv.swap (uIdxEquiv P 0) r
  have hcut (y : Fin (2 * P.halfM) → Bool) :
      uCutOf (cutC0 U M) (uSwap U M T r) (y ∘ σ) = uCutOf (cutC0 U M) T y := by
    ext v
    simp only [uCutOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.comp_apply, uBlock_uSwap hp hT]
    exact or_congr_right ⟨fun ⟨i, hi, hv⟩ => ⟨σ i, hi, hv⟩,
      fun ⟨i, hi, hv⟩ => ⟨σ i, by simpa [σ] using hi, by simpa [σ] using hv⟩⟩
  have hwt (y : Fin (2 * P.halfM) → Bool) : weight (y ∘ σ) = weight y :=
    Finset.card_equiv σ fun i => by simp [σ]
  rw [← uCutOf_bij_base hp (uSwap_mem_compatible hp hT hr) b S]
  exact Finset.card_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) fun y => by
    have hfun : (Equiv.arrowCongr σ (Equiv.refl Bool)) y = y ∘ σ :=
      funext fun i => by simp [Equiv.arrowCongr_apply, σ]
    simp only [Finset.mem_filter, hfun, mem_weightLayer, hwt, hcut, Function.comp_apply, σ,
      Equiv.swap_apply_left]

private theorem pUEx_uSwap_eq_weightLayer_condProb (R : MatchingRectangle P)
    (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    {r : Fin (2 * P.halfM)} (hr : r ∈ uOutIdx U M T) (b : Bool) :
    pUEx R (uSwap U M T r) (if b then (uSwap U M T r).C else cutC0 U M) =
      (((uYSet R (cutC0 U M) T).filter fun y => y r = b).card : ℝ) /
        (((weightLayer (2 * P.halfM) P.halfM).filter fun y => y r = b).card : ℝ) := by
  rw [pUEx_eq, ← uCutOf_bij_uSwap hp hT hr b R.cuts, show (uallExtEx (uSwap U M T r)
      (if b then (uSwap U M T r).C else cutC0 U M)).card =
      ((weightLayer (2 * P.halfM) P.halfM).filter fun y => y r = b).card by
      simpa only [Finset.mem_univ, and_true, Finset.filter_true] using
        (uCutOf_bij_uSwap hp hT hr b Finset.univ).symm,
    show (uYSet R (cutC0 U M) T).filter (fun y => y r = b) =
      (weightLayer (2 * P.halfM) P.halfM).filter
        (fun y => y r = b ∧ uCutOf (cutC0 U M) T y ∈ R.cuts) by
      rw [uYSet, Finset.filter_filter]
      exact Finset.filter_congr fun _ _ => and_comm]

private theorem uBad_mem_biasedIndices (R : MatchingRectangle P) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    {r : Fin (2 * P.halfM)} (hr : r ∈ uOutIdx U M T)
    (hbad : IsUBad R ε δ (uSwap U M T r) (M ∩ cutEdges U)) :
    r ∈ biasedIndices (uYSet R (cutC0 U M) T) (ε / 3) := by
  rw [mem_biasedIndices]
  intro hunb
  have hcompat := uSwap_mem_compatible hp hT hr
  have hHC : incidentVertices (M ∩ cutEdges U) ∩ (uSwap U M T r).C = cutC0 U M :=
    (mem_compatiblePartitions_iff.1 hcompat).2.2.1.symm.trans (compatible_cut_props hcompat).1
  have hpU_pos : 0 < pUEx R (uSwap U M T r) (cutC0 U M) :=
    lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _)
      (lt_of_not_ge (not_or.1 (hHC ▸ isSmall_iff.not.1 (isUBad_iff.1 hbad).1)).2)
  obtain ⟨hlo, hhi⟩ := weightLayer_condProb_true_bounds_false_of_isEpsUnbiased hunb
  have hrewF := by simpa only [Bool.false_eq_true, ↓reduceIte] using
    pUEx_uSwap_eq_weightLayer_condProb R hp hT hr false
  have hrewT := by simpa only [↓reduceIte] using pUEx_uSwap_eq_weightLayer_condProb R hp hT hr true
  rw [← hrewF, ← hrewT] at hlo hhi
  have hsq : (1 + ε / 3) ^ 2 ≤ 1 + ε := by nlinarith
  exact (isUBad_iff.1 hbad).2 (isUGood_iff.2 (hHC.symm ▸ ⟨mul_pos (one_div_pos.2 (by linarith))
    hpU_pos, (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hsq)
      hpU_pos.le).trans hlo, hhi.trans (mul_le_mul_of_nonneg_right hsq hpU_pos.le)⟩))

open scoped Classical in
private theorem uPhase2_bad_prob_le (R : MatchingRectangle P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : δ ≤ (ε / 8) * pinskerEntropyDefect (ε / 3) 2)
    (hlog : Real.logb 2 (P.m + 2 : ℕ) + 1 ≤
      (ε / 8) * pinskerEntropyDefect (ε / 3) 2 * (P.m : ℝ))
    (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M) :
    (((uOutIdx U M T).filter fun r =>
        IsUBad R ε δ (uSwap U M T r) (M ∩ cutEdges U)).card : ℝ) /
      ((uOutIdx U M T).card : ℝ) ≤ ε / 2 := by
  let Z := weightLayer (2 * P.halfM) P.halfM
  let Y := uYSet R (cutC0 U M) T
  rcases ((uOutIdx U M T).filter fun r =>
      IsUBad R ε δ (uSwap U M T r) (M ∩ cutEdges U)).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
  · simpa only [hemp, Finset.card_empty, Nat.cast_zero, zero_div] using half_pos hε |>.le
  obtain ⟨hr₀_out, hr₀_bad⟩ := Finset.mem_filter.1 hr₀
  have hcompat := uSwap_mem_compatible hp hT hr₀_out
  have hHC : incidentVertices (M ∩ cutEdges U) ∩ (uSwap U M T r₀).C = cutC0 U M :=
    (mem_compatiblePartitions_iff.1 hcompat).2.2.1.symm.trans (compatible_cut_props hcompat).1
  have hpU_gt : (2 : ℝ) ^ (-δ * (P.m : ℝ)) < pUEx R (uSwap U M T r₀) (cutC0 U M) :=
    lt_of_not_ge (not_or.1 (hHC ▸ isSmall_iff.not.1 (isUBad_iff.1 hr₀_bad).1)).2
  have hZpos : 0 < Z.card := (weightLayer_nonempty (by omega)).card_pos
  have hY_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-δ * (P.m : ℝ)) * (Z.card : ℝ) ≤ (Y.card : ℝ) := by
    have hrew := by simpa only [Bool.false_eq_true, ↓reduceIte] using
      pUEx_uSwap_eq_weightLayer_condProb R hp hT hr₀_out false
    have hZf : (2 : ℝ) * ((Z.filter fun y => y r₀ = false).card : ℝ) = (Z.card : ℝ) := by
      exact_mod_cast two_mul_card_filter_eval_weightLayer P.halfM r₀ false
    have h1 := ((lt_div_iff₀ (by linarith [Nat.cast_pos (α := ℝ).2 hZpos])).1
      (hrew ▸ hpU_gt)).le.trans (Nat.cast_le.2 (Finset.card_filter_le Y _))
    rw [← hZf]
    exact (by ring : (1 / 2 : ℝ) * (2 : ℝ) ^ (-δ * (P.m : ℝ)) *
      (2 * ((Z.filter fun y => y r₀ = false).card : ℝ)) = _).le.trans h1
  obtain ⟨hYpos, hlogY⟩ := logb_sub_le_of_div_rpow_mul_le two_pos hZpos hY_ge
  rw [Real.logb_self_eq_one one_lt_two] at hlogY
  have hdef_pos : 0 < pinskerEntropyDefect (ε / 3) 2 :=
    pinskerEntropyDefect_pos (by positivity) (by decide)
  have h1 : ((biasedIndices Y (ε / 3)).card : ℝ) * pinskerEntropyDefect (ε / 3) 2 ≤
      Real.logb 2 (P.m + 2 : ℕ) + Real.logb 2 (Z.card : ℝ) - Real.logb 2 (Y.card : ℝ) :=
    (show 2 * P.halfM + 1 = P.m + 2 by linarith [P.two_mul_halfM]) ▸
      card_biasedIndices_mul_defect_le_logb_weightLayer (Finset.card_pos.1 hYpos)
        (ε := ε / 3) (by positivity)
  have hm2 : (P.m : ℝ) ≤ 2 * (P.halfM : ℝ) := by
    exact_mod_cast (by linarith [P.two_mul_halfM] : P.m ≤ 2 * P.halfM)
  rw [card_uOutIdx hp hT, div_le_iff₀ (Nat.cast_pos.2 P.one_le_halfM)]
  exact (Nat.cast_le.2 (Finset.card_le_card fun r hr => uBad_mem_biasedIndices R hε hε1 hp hT
    (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2)).trans
    (le_of_mul_le_mul_right (by
      nlinarith [Nat.cast_nonneg (α := ℝ) P.m, mul_pos (by positivity : 0 < ε / 4) hdef_pos])
      hdef_pos)

open scoped Classical in
/-- Matching-specific intermediate `U`-bad probability bound: for any `0 < ε`, there exist `δ > 0`
and `m₀ : ℕ` (independent of `k`) such that for all `P` with `m₀ ≤ P.m`, all `R`, and all
`(U, M) ∈ QSet P 3`, `Pr_{T ~ P(U, M)}[IsUBad R ε δ T (M ∩ δ(U))] ≤ ε / 2`, following the
block-swapping and entropy argument in Rothvoss v4 (Section 3.6.1, Lemma 14, pp. 17-18;
generalized here to arbitrary `0 < ε` with `δ, m₀` independent of `k`). -/
theorem exists_delta_m0_uBad_prob_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (P : RothvossParams), m₀ ≤ P.m → ∀ R U M, (U, M) ∈ QSet P 3 →
      (((compatiblePartitions P U M).filter fun T =>
          IsUBad R ε δ T (M ∩ cutEdges U)).card : ℝ) /
        ((compatiblePartitions P U M).card : ℝ) ≤ ε / 2 := by
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hle : ε₀ ≤ ε := min_le_left _ _
  let δ := (ε₀ / 8) * pinskerEntropyDefect (ε₀ / 3) 2
  have hδ : 0 < δ := mul_pos (by positivity) (pinskerEntropyDefect_pos (by positivity) (by decide))
  obtain ⟨m₀, hm₀⟩ := exists_nat_logb_add_one_le_mul (c := δ) hδ
  refine ⟨δ, hδ, m₀, fun P hm R U M hp => ?_⟩
  have hsub : (compatiblePartitions P U M).filter (fun T => IsUBad R ε δ T (M ∩ cutEdges U)) ⊆
      (compatiblePartitions P U M).filter (fun T => IsUBad R ε₀ δ T (M ∩ cutEdges U)) :=
    fun T hT => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hT).1,
      isUBad_iff.2 ⟨(isUBad_iff.1 (Finset.mem_filter.1 hT).2).1, fun hg0 =>
        let ⟨hp0, hlo0, hhi0⟩ := isUGood_iff.1 hg0
        have hpU := pos_of_mul_pos_right hp0 (one_div_pos.2 (add_pos one_pos hε₀)).le
        (isUBad_iff.1 (Finset.mem_filter.1 hT).2).2 (isUGood_iff.2
          ⟨mul_pos (one_div_pos.2 (add_pos one_pos hε)) hpU,
            (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (add_pos one_pos hε₀)
              (add_le_add le_rfl hle)) hpU.le).trans hlo0,
            hhi0.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hle) hpU.le)⟩)⟩⟩
  have hstep := card_filter_div_le_of_invol (uSwap U M) P.one_le_halfM
    (compatiblePartitions_nonempty (.inl rfl) hp) (fun _ hT => card_uOutIdx hp hT)
    (fun _ hT _ hr => uSwap_mem_compatible hp hT hr)
    (fun _ hT r _ => (uSwap_keep_and_invol hp hT r).1)
    (fun _ hT r _ => (uSwap_keep_and_invol hp hT r).2)
    (fun T => IsUBad R ε₀ δ T (M ∩ cutEdges U))
    (fun _ hT => uPhase2_bad_prob_le R hε₀ (min_le_right _ _) le_rfl (hm₀ P.m hm) hp hT)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub))
    (Nat.cast_nonneg _)).trans (hstep.trans (div_le_div_of_nonneg_right hle two_pos.le))

end UBadBound

section MBadBound

private def mBlock (H : Finset (CompleteEdge (Fin P.n))) (T : RothvossPartition P) :
    Fin P.m ⊕ Fin (P.m + 1) → Finset (Fin P.n) :=
  Sum.elim T.A (Fin.cases ((T.C ∪ T.D) \ incidentVertices H) T.B)

private theorem mBlock_pairwiseDisjoint (H : Finset (CompleteEdge (Fin P.n)))
    (T : RothvossPartition P) :
    Pairwise fun a b => Disjoint (mBlock H T a) (mBlock H T b) := fun a b hab => by
  have h0 (j) : Disjoint ((T.C ∪ T.D) \ incidentVertices H) (T.B j) :=
    (Finset.disjoint_union_left.2 ⟨(T.hBC_disj j).symm, (T.hBD_disj j).symm⟩).mono_left
      Finset.sdiff_subset
  have hA0 (i) : Disjoint (T.A i) ((T.C ∪ T.D) \ incidentVertices H) :=
    (Finset.disjoint_union_right.2 ⟨T.hAC_disj i, T.hAD_disj i⟩).mono_right Finset.sdiff_subset
  rcases a with i | r <;> rcases b with j | s
  · exact T.hA_disj fun h => hab (congrArg Sum.inl h)
  · exact Fin.cases (hA0 i) (T.hAB_disj i) s
  · exact Fin.cases (hA0 j).symm (fun i => (T.hAB_disj j i).symm) r
  · revert hab
    exact r.cases (s.cases (fun h => (h rfl).elim) fun j _ => h0 j) fun i =>
      s.cases (fun _ => (h0 i).symm) fun j h =>
        T.hB_disj fun e => h (congrArg (Sum.inr ∘ Fin.succ) e)

private theorem mBlock_inr_props (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (P.m + 1)) :
    let Z := mBlock (M ∩ cutEdges U) T (.inr r)
    Z.card = 2 * (P.k - 3) ∧ Closed M Z ∧ Disjoint U Z ∧
      Disjoint (incidentVertices (M ∩ cutEdges U)) Z := by
  obtain ⟨hUC0, _, hUD, hVsub⟩ := compatible_cut_props hT
  obtain ⟨hUR, hMR, _, _⟩ := mem_compatiblePartitions_iff.1 hT
  induction r using Fin.cases with
  | zero => exact ⟨by
      rw [mBlock, Sum.elim_inr, Fin.cases_zero, Finset.card_sdiff_of_subset hVsub,
        Finset.card_union_of_disjoint T.hCD_disj, T.hC_card, T.hD_card,
        ((mem_mall_iff.1 (mem_qSet_iff.1 hp).2.1).isMatching.subset
          Finset.inter_subset_left).card_incidentVertices, (mem_qSet_iff.1 hp).2.2,
        ← two_mul, ← Nat.mul_sub_left_distrib],
    closed_sdiff (mallRespect_blocks_closed hMR).2.2
      (closed_incidentVertices (mem_mallRespect_iff.1 hMR).1.isMatching Finset.inter_subset_left),
    Finset.disjoint_left.2 fun _ hvU hv => (Finset.mem_union.1 (Finset.mem_sdiff.1 hv).1).elim
      (fun hvC => (Finset.mem_sdiff.1 hv).2 (Finset.mem_inter.1
        (hUC0 ▸ Finset.mem_inter.2 ⟨hvU, hvC⟩)).1) (Finset.disjoint_left.1 hUD hvU),
    Finset.disjoint_sdiff⟩
  | succ j => exact ⟨T.hB_card j, (mallRespect_blocks_closed hMR).2.1 j,
    Finset.disjoint_left.2 fun _ hvU hvB => (Finset.mem_union.1
      ((mem_uallRespect_iff.1 hUR).2.1 hvU)).elim
      (fun hvA => let ⟨i, hvi⟩ := T.mem_unionA_iff.1 hvA
        Finset.disjoint_left.1 (T.hAB_disj i j) hvi hvB)
      (fun hvC => Finset.disjoint_left.1 (T.hBC_disj j) hvB hvC),
    (Finset.disjoint_union_right.2 ⟨T.hBC_disj j, T.hBD_disj j⟩).symm.mono_left hVsub⟩

private noncomputable def mSwap (U : Finset (Fin P.n)) (M : Finset (CompleteEdge (Fin P.n)))
    (T : RothvossPartition P) (r : Fin (P.m + 1)) : RothvossPartition P :=
  T.map (swapBlocks M (mBlock (M ∩ cutEdges U) T (.inr 0)) (mBlock (M ∩ cutEdges U) T (.inr r)))

private theorem mSwap_props (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (P.m + 1)) :
    SwapProps M (mBlock (M ∩ cutEdges U) T (.inr 0)) (mBlock (M ∩ cutEdges U) T (.inr r))
      (swapBlocks M (mBlock (M ∩ cutEdges U) T (.inr 0)) (mBlock (M ∩ cutEdges U) T (.inr r))) :=
  swapBlocks_eq_props (mem_mall_iff.1 (mem_qSet_iff.1 hp).2.1)
    (if h : r = 0 then .inl (h ▸ rfl)
      else .inr (mBlock_pairwiseDisjoint _ T fun h' => h (Sum.inr.inj h').symm))
    (Finset.card_pos.1 ((mBlock_inr_props hp hT 0).1.symm ▸
      Nat.mul_pos (by decide) (hk_sub3_pos P)))
    ((mBlock_inr_props hp hT 0).1.trans (mBlock_inr_props hp hT r).1.symm)
    (mBlock_inr_props hp hT 0).2.1 (mBlock_inr_props hp hT r).2.1

private theorem mBlock_mSwap (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (P.m + 1)) (idx : Fin P.m ⊕ Fin (P.m + 1)) :
    mBlock (M ∩ cutEdges U) (mSwap U M T r) idx =
      mBlock (M ∩ cutEdges U) T (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 r) idx) := by
  set σ := swapBlocks M (mBlock (M ∩ cutEdges U) T (.inr 0)) (mBlock (M ∩ cutEdges U) T (.inr r))
  have hsp := mSwap_props hp hT r
  rcases idx with i | s
  · exact (RothvossPartition.A_map σ T i).trans (hsp.2.2.2.1 (T.A i)
      (mBlock_pairwiseDisjoint _ T Sum.inl_ne_inr) (mBlock_pairwiseDisjoint _ T Sum.inl_ne_inr))
  · have hH := hsp.2.2.2.1 _ (mBlock_inr_props hp hT 0).2.2.2 (mBlock_inr_props hp hT r).2.2.2
    have hmap : mBlock (M ∩ cutEdges U) (mSwap U M T r) (.inr s) =
        (mBlock (M ∩ cutEdges U) T (.inr s)).map σ.toEmbedding := by
      induction s using Fin.cases with
      | zero =>
        change ((T.map σ).C ∪ (T.map σ).D) \ incidentVertices (M ∩ cutEdges U) =
          ((T.C ∪ T.D) \ incidentVertices (M ∩ cutEdges U)).map σ.toEmbedding
        rw [RothvossPartition.C_map, RothvossPartition.D_map, ← Finset.map_union,
          Finset.map_sdiff, hH]
      | succ j => exact RothvossPartition.B_map σ T j
    exact hmap.trans (map_swapBlocks_family (f := fun s => mBlock (M ∩ cutEdges U) T (.inr s))
      hsp (fun _ _ hab => mBlock_pairwiseDisjoint _ T fun h => hab (Sum.inr.inj h)) s)

private theorem mSwap_mem_compatible (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (P.m + 1)) : mSwap U M T r ∈ compatiblePartitions P U M :=
  have hsp := mSwap_props hp hT r
  map_mem_compatiblePartitions _
    (hsp.2.2.2.1 U (mBlock_inr_props hp hT 0).2.2.1 (mBlock_inr_props hp hT r).2.2.1) hsp.2.2.2.2 hT

private theorem mSwap_invol (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (P.m + 1)) : mSwap U M (mSwap U M T r) r = T := by
  rw [mSwap, mBlock_mSwap hp hT r (.inr 0), mBlock_mSwap hp hT r (.inr r)]
  simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [swapBlocks_symm, mSwap, RothvossPartition.map_trans, (mSwap_props hp hT r).1,
    RothvossPartition.map_refl]

private abbrev mFactor (H : Finset (CompleteEdge (Fin P.n))) (T : RothvossPartition P)
    (idx : Fin P.m ⊕ Fin (P.m + 1)) :=
  {E : Finset (CompleteEdge (Fin P.n)) // E ∈ perfectMatchingsOn (mBlock H T idx)}

private def mMatchingOf {H : Finset (CompleteEdge (Fin P.n))} {T : RothvossPartition P}
    (y : ∀ idx, mFactor H T idx) : Finset (CompleteEdge (Fin P.n)) :=
  H ∪ Finset.univ.biUnion fun idx => (y idx).val

open scoped Classical in
private noncomputable def mYSet (R : MatchingRectangle P) (H : Finset (CompleteEdge (Fin P.n)))
    (T : RothvossPartition P) : Finset (∀ idx, mFactor H T idx) :=
  Finset.univ.filter fun y => mMatchingOf y ∈ R.matchings

private theorem mBlock_common_props (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (idx : Fin P.m ⊕ Fin (P.m + 1)) :
    Disjoint (incidentVertices (M ∩ cutEdges U)) (mBlock (M ∩ cutEdges U) T idx) ∧
      Even (mBlock (M ∩ cutEdges U) T idx).card ∧
      (mBlock (M ∩ cutEdges U) T idx).card ≤ 2 * (P.k - 3) := by
  rcases idx with i | r
  · rw [mBlock, Sum.elim_inl, T.hA_card i]
    exact ⟨(Finset.disjoint_union_right.2 ⟨T.hAC_disj i, T.hAD_disj i⟩).symm.mono_left
      (compatible_cut_props hT).2.2.2, P.blockSize_eq ▸ P.even_blockSize, by omega⟩
  · have hr := mBlock_inr_props hp hT r
    exact ⟨hr.2.2.2, hr.1.symm ▸ ⟨P.k - 3, by omega⟩, hr.1.le⟩

private theorem mFactor_nonempty (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (idx : Fin P.m ⊕ Fin (P.m + 1)) : Nonempty (mFactor (M ∩ cutEdges U) T idx) :=
  let ⟨E, hE, hsub, hV⟩ := exists_isMatching_incidentVertices_eq (mBlock_common_props hp hT idx).2.1
  ⟨⟨E, mem_perfectMatchingsOn_iff.2 ⟨hE, hsub, hV⟩⟩⟩

private theorem exists_mem_mBlock (H : Finset (CompleteEdge (Fin P.n))) (T : RothvossPartition P)
    {v : Fin P.n} (hv : v ∉ incidentVertices H) : ∃ idx, v ∈ mBlock H T idx :=
  (Finset.mem_union.1 (T.union_eq_univ ▸ Finset.mem_univ v)).elim
    (fun h1 => (Finset.mem_union.1 h1).elim
      (fun h2 => (Finset.mem_union.1 h2).elim
        (fun hA => (T.mem_unionA_iff.1 hA).elim fun i hi => ⟨.inl i, hi⟩)
        (fun hC => ⟨.inr 0, Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hC, hv⟩⟩))
      (fun hD => ⟨.inr 0, Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hD, hv⟩⟩))
    (fun hB => (T.mem_unionB_iff.1 hB).elim fun j hj => ⟨.inr j.succ, hj⟩)

private theorem mallExt_mBlock_closed {H M' : Finset (CompleteEdge (Fin P.n))}
    (hM' : M' ∈ mallExt T H) (idx : Fin P.m ⊕ Fin (P.m + 1)) : Closed M' (mBlock H T idx) := by
  obtain ⟨hM'R, hHM'⟩ := mem_mallExt_iff.1 hM'
  have hcl := mallRespect_blocks_closed hM'R
  rcases idx with i | r
  · exact hcl.1 i
  · exact r.cases (closed_sdiff hcl.2.2
      (closed_incidentVertices (mem_mallRespect_iff.1 hM'R).1.isMatching hHM')) hcl.2.1

private theorem inter_mBlock_zero_eq_sdiff {H M' : Finset (CompleteEdge (Fin P.n))}
    (hM' : M' ∈ mallExt T H) :
    M' ∩ internalEdges (mBlock H T (.inr 0)) = (M' ∩ internalEdges (T.C ∪ T.D)) \ H := by
  ext e
  simp only [mBlock, Sum.elim_inr, Fin.cases_zero, Finset.mem_inter, Finset.mem_sdiff]
  refine ⟨fun ⟨heM', hin⟩ => ⟨⟨heM', internalEdges_mono Finset.sdiff_subset hin⟩, fun heH => ?_⟩,
    fun ⟨⟨heM', hin⟩, heH⟩ => ⟨heM', mem_internalEdges_iff.2 fun w hw =>
      Finset.mem_sdiff.2 ⟨mem_internalEdges_iff.1 hin w hw, fun hwH => by
        obtain ⟨e', he'H, hwe'⟩ := mem_incidentVertices_iff.1 hwH
        exact heH (((mem_mallRespect_iff.1 (mem_mallExt_iff.1 hM').1).1.isMatching.eq_of_mem heM'
          ((mem_mallExt_iff.1 hM').2 he'H) hw hwe') ▸ he'H)⟩⟩⟩
  induction e using CompleteEdge.ind with
  | h u _ huv => exact (Finset.mem_sdiff.1 (mem_internalEdges_iff.1 hin u
      ((mem_mkEdge_iff huv).2 (.inl rfl)))).2 (mem_incidentVertices_iff.2
      ⟨mkEdge huv, heH, (mem_mkEdge_iff huv).2 (.inl rfl)⟩)

private theorem mMatchingOf_mem_mallExt (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) (y : ∀ idx, mFactor (M ∩ cutEdges U) T idx) :
    mMatchingOf y ∈ mallExt T (M ∩ cutEdges U) := by
  let H := M ∩ cutEdges U
  have hcov (idx) : incidentVertices (y idx).val = mBlock H T idx :=
    (mem_perfectMatchingsOn_iff.1 (y idx).prop).2.2
  have hU_m : IsMatching (Finset.univ.biUnion fun idx => (y idx).val) :=
    isMatching_iff.2 fun e₁ h₁ e₂ h₂ v hv₁ hv₂ => by
      obtain ⟨i₁, _, he₁⟩ := Finset.mem_biUnion.1 h₁
      obtain ⟨i₂, _, he₂⟩ := Finset.mem_biUnion.1 h₂
      have hidx : i₁ = i₂ := by_contra fun hne => Finset.disjoint_left.1
        (mBlock_pairwiseDisjoint H T hne) (hcov i₁ ▸ mem_incidentVertices_iff.2 ⟨e₁, he₁, hv₁⟩)
        (hcov i₂ ▸ mem_incidentVertices_iff.2 ⟨e₂, he₂, hv₂⟩)
      exact (mem_perfectMatchingsOn_iff.1 (y i₁).prop).1.eq_of_mem he₁ (hidx ▸ he₂) hv₁ hv₂
  refine mem_mallExt_iff.2 ⟨mem_mallRespect_iff.2 ⟨isPerfectMatching_iff.2
    ⟨((mem_mall_iff.1 (mem_qSet_iff.1 hp).2.1).isMatching.subset Finset.inter_subset_left).union
      hU_m (Finset.disjoint_left.2 fun _ hvH hvU =>
        let ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hvU
        let ⟨idx, _, hei⟩ := Finset.mem_biUnion.1 he
        Finset.disjoint_left.1 (mBlock_common_props hp hT idx).1 hvH
          (hcov idx ▸ mem_incidentVertices_iff.2 ⟨e, hei, hve⟩)), fun v => ?_⟩, fun e he => ?_⟩,
    Finset.subset_union_left⟩
  · by_cases hvH : v ∈ incidentVertices H
    · exact let ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hvH
        ⟨e, Finset.mem_union_left _ he, hve⟩
    · obtain ⟨idx, hvidx⟩ := exists_mem_mBlock H T hvH
      obtain ⟨e, hei, hve⟩ := mem_incidentVertices_iff.1 (hcov idx ▸ hvidx)
      exact ⟨e, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ _, hei⟩), hve⟩
  · rcases Finset.mem_union.1 he with heH | heU
    · exact (mem_mallRespect_iff.1 (mem_compatiblePartitions_iff.1 hT).2.1).2
        (Finset.mem_inter.1 heH).1
    · obtain ⟨idx, _, hei⟩ := Finset.mem_biUnion.1 heU
      have hsub := (mem_perfectMatchingsOn_iff.1 (y idx).prop).2.1 hei
      rcases idx with i | r
      · exact T.mem_edges_iff.2 (.inl ⟨i, hsub⟩)
      · revert hsub
        exact r.cases (fun h => T.mem_edges_iff.2 (.inr (.inl
            (internalEdges_mono Finset.sdiff_subset h))))
          fun j h => T.mem_edges_iff.2 (.inr (.inr ⟨j, h⟩))

private theorem mMatchingOf_inter_mBlock (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) (y : ∀ idx, mFactor (M ∩ cutEdges U) T idx)
    (idx : Fin P.m ⊕ Fin (P.m + 1)) :
    mMatchingOf y ∩ internalEdges (mBlock (M ∩ cutEdges U) T idx) = (y idx).val := by
  ext e
  simp only [mMatchingOf, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨he, hin⟩ => ?_, fun he => ⟨.inr ⟨idx, he⟩,
    (mem_perfectMatchingsOn_iff.1 (y idx).prop).2.1 he⟩⟩
  induction e using CompleteEdge.ind with
  | h u _ huv =>
    have huB := mem_internalEdges_iff.1 hin u ((mem_mkEdge_iff huv).2 (.inl rfl))
    rcases he with heH | ⟨idx', hei'⟩
    · exact (Finset.disjoint_left.1 (mBlock_common_props hp hT idx).1 (mem_incidentVertices_iff.2
        ⟨mkEdge huv, Finset.mem_inter.2 heH, (mem_mkEdge_iff huv).2 (.inl rfl)⟩) huB).elim
    · have hidx : idx' = idx := by_contra fun hne => Finset.disjoint_left.1
        (mBlock_pairwiseDisjoint _ T hne) ((mem_perfectMatchingsOn_iff.1 (y idx').prop).2.2 ▸
          mem_incidentVertices_iff.2 ⟨mkEdge huv, hei', (mem_mkEdge_iff huv).2 (.inl rfl)⟩) huB
      exact hidx ▸ hei'

private theorem mMatchingOf_bij_mallExt (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) :
    Function.Bijective (fun y : ∀ idx, mFactor (M ∩ cutEdges U) T idx =>
      (⟨mMatchingOf y, mMatchingOf_mem_mallExt hp hT y⟩ :
        {M' // M' ∈ mallExt T (M ∩ cutEdges U)})) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun M' idx =>
      ⟨M'.val ∩ internalEdges (mBlock (M ∩ cutEdges U) T idx),
        inter_internalEdges_mem_perfectMatchingsOn
          (mem_mallRespect_iff.1 (mem_mallExt_iff.1 M'.prop).1).1
          (mallExt_mBlock_closed M'.prop idx)⟩,
    fun y => funext fun idx => Subtype.ext (mMatchingOf_inter_mBlock hp hT y idx),
    fun M' => Subtype.ext ?_⟩
  ext e
  simp only [mMatchingOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun h => h.elim (fun heH => (mem_mallExt_iff.1 M'.prop).2 heH)
      (fun ⟨_, h1⟩ => (Finset.mem_inter.1 h1).1), fun heM' =>
    if heH : e ∈ M ∩ cutEdges U then .inl heH else .inr <| by
      induction e using CompleteEdge.ind with
      | h u _ huv =>
        have hu_notH : u ∉ incidentVertices (M ∩ cutEdges U) := fun huH =>
          let ⟨e', he'H, hue'⟩ := mem_incidentVertices_iff.1 huH
          heH (((mem_mallRespect_iff.1 (mem_mallExt_iff.1 M'.prop).1).1.isMatching.eq_of_mem heM'
            ((mem_mallExt_iff.1 M'.prop).2 he'H) ((mem_mkEdge_iff huv).2 (.inl rfl)) hue') ▸ he'H)
        obtain ⟨idx, hidx⟩ := exists_mem_mBlock (M ∩ cutEdges U) T hu_notH
        exact ⟨idx, Finset.mem_inter.2 ⟨heM', mallExt_mBlock_closed M'.prop idx _ heM' u
          ((mem_mkEdge_iff huv).2 (.inl rfl)) hidx⟩⟩⟩

private theorem mallExt_mSwap_eq (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M)
    (r : Fin (P.m + 1)) :
    mallExt (mSwap U M T r) (M ∩ cutEdges U) = mallExt T (M ∩ cutEdges U) := by
  have hsub (X : RothvossPartition P) (hX : X ∈ compatiblePartitions P U M) :
      mallExt X (M ∩ cutEdges U) ⊆ mallExt (mSwap U M X r) (M ∩ cutEdges U) := fun M' hM' => by
    obtain ⟨y, hy⟩ := (mMatchingOf_bij_mallExt hp hX).2 ⟨M', hM'⟩
    let π := Equiv.sumCongr (Equiv.refl (Fin P.m)) (Equiv.swap 0 r)
    let y' : ∀ idx, mFactor (M ∩ cutEdges U) (mSwap U M X r) idx := fun idx =>
      ⟨(y (π idx)).val, (mBlock_mSwap hp hX r idx).symm ▸ (y (π idx)).prop⟩
    have heq : mMatchingOf y' = M' := (Finset.ext fun e => by
      simp only [mMatchingOf, y', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact or_congr_right ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩,
        fun ⟨i, hi⟩ => ⟨π.symm i, by rwa [Equiv.apply_symm_apply]⟩⟩).trans (congrArg Subtype.val hy)
    exact heq ▸ mMatchingOf_mem_mallExt hp (mSwap_mem_compatible hp hX r) y'
  have h1 := hsub (mSwap U M T r) (mSwap_mem_compatible hp hT r)
  rw [mSwap_invol hp hT r] at h1
  exact Finset.Subset.antisymm h1 (hsub T hT)

private theorem mCdMatching_sdiff_mem {H F : Finset (CompleteEdge (Fin P.n))}
    (hF : F ∈ cdMatchings T) (hHF : H ⊆ F) :
    F \ H ∈ perfectMatchingsOn (mBlock H T (.inr 0)) := by
  obtain ⟨M₀, hM₀⟩ := mallExt_nonempty_of_mem_cdMatchings hF
  obtain ⟨hMR₀, hMCD⟩ := (mem_mallExt_iff_inter_internalEdges_CD hF).1 hM₀
  have hM₀H : M₀ ∈ mallExt T H := mem_mallExt_iff.2 ⟨hMR₀, hHF.trans (mem_mallExt_iff.1 hM₀).2⟩
  rw [← hMCD, ← inter_mBlock_zero_eq_sdiff hM₀H]
  exact inter_internalEdges_mem_perfectMatchingsOn (mem_mallRespect_iff.1 hMR₀).1
    (mallExt_mBlock_closed hM₀H (.inr 0))

private theorem pM_mSwap_eq_mYSet (R : MatchingRectangle P) (hp : (U, M) ∈ QSet P 3)
    (hT : T ∈ compatiblePartitions P U M) (r : Fin (P.m + 1)) :
    pM R (mSwap U M T r) (M ∩ cutEdges U) =
      ((mYSet R (M ∩ cutEdges U) T).card : ℝ) /
        (Fintype.card (∀ idx, mFactor (M ∩ cutEdges U) T idx) : ℝ) ∧
    ∀ F ∈ cdMatchings (mSwap U M T r), M ∩ cutEdges U ⊆ F →
      ∃ val : mFactor (M ∩ cutEdges U) T (.inr r),
        pM R (mSwap U M T r) F =
          (((mYSet R (M ∩ cutEdges U) T).filter fun y => y (.inr r) = val).card : ℝ) /
            ((Finset.univ.filter fun y : ∀ idx, mFactor (M ∩ cutEdges U) T idx =>
              y (.inr r) = val).card : ℝ) := by
  classical
  set H := M ∩ cutEdges U
  set T' := mSwap U M T r
  have hT' := mSwap_mem_compatible hp hT r
  have hmall_eq := mallExt_mSwap_eq hp hT r
  let eEquiv : (∀ idx, mFactor H T idx) ≃ {M' // M' ∈ mallExt T H} :=
    Equiv.ofBijective _ (mMatchingOf_bij_mallExt hp hT)
  refine ⟨?_, fun F hF hHF => ?_⟩
  · rw [pM_eq, hmall_eq, card_filter_eq_of_subtype_equiv eEquiv
      (fun y => mMatchingOf y ∈ R.matchings) (· ∈ R.matchings) (fun _ => Iff.rfl),
      ← Fintype.card_coe (mallExt T H), ← Fintype.card_congr eEquiv]
    rfl
  · have hblk0 : mBlock H T' (.inr 0) = mBlock H T (.inr r) := by
      simpa using mBlock_mSwap hp hT r (.inr 0)
    let val : mFactor H T (.inr r) := ⟨F \ H, hblk0 ▸ mCdMatching_sdiff_mem hF hHF⟩
    refine ⟨val, ?_⟩
    have hF_iff (y : ∀ idx, mFactor H T idx) :
        y (.inr r) = val ↔ (eEquiv y).val ∈ mallExt T' F := by
      have hyT' : (eEquiv y).val ∈ mallExt T' H := hmall_eq.symm ▸ (eEquiv y).prop
      have hHsubCD : H ⊆ (eEquiv y).val ∩ internalEdges (T'.C ∪ T'.D) := Finset.subset_inter
        (mem_mallExt_iff.1 hyT').2 (((mem_compatiblePartitions_iff.1 hT').2.2.2 ▸
          Finset.inter_subset_right).trans (bipartiteEdges_subset_internalEdges_union _ _))
      have hval_eq : (y (.inr r)).val = ((eEquiv y).val ∩ internalEdges (T'.C ∪ T'.D)) \ H :=
        (mMatchingOf_inter_mBlock hp hT y (.inr r)).symm.trans
          (hblk0 ▸ inter_mBlock_zero_eq_sdiff hyT')
      rw [mem_mallExt_iff_inter_internalEdges_CD hF,
        and_iff_right (mem_mallExt_iff.1 hyT').1, Subtype.ext_iff, hval_eq]
      exact ⟨fun h => by
          rw [← Finset.union_sdiff_of_subset hHsubCD, ← Finset.union_sdiff_of_subset hHF, h],
        congrArg (· \ H)⟩
    have hcard (S : Finset (Finset (CompleteEdge (Fin P.n)))) :
        ((mallExt T' F).filter (· ∈ S)).card = (Finset.univ.filter fun y :
          ∀ idx, mFactor H T idx => mMatchingOf y ∈ S ∧ y (.inr r) = val).card := by
      rw [show (mallExt T' F).filter (· ∈ S) = (mallExt T H).filter fun M' =>
            M' ∈ S ∧ M' ∈ mallExt T' F from Finset.ext fun _ => by
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨hmall_eq ▸ mem_mallExt_iff.2 ⟨(mem_mallExt_iff.1 h1).1,
              hHF.trans (mem_mallExt_iff.1 h1).2⟩, h2, h1⟩, fun ⟨_, h2, h1⟩ => ⟨h1, h2⟩⟩,
        card_filter_eq_of_subtype_equiv eEquiv (fun y => mMatchingOf y ∈ S ∧ y (.inr r) = val)
          (fun M' => M' ∈ S ∧ M' ∈ mallExt T' F) (fun y => and_congr_right' (hF_iff y))]
    rw [pM_eq, hcard R.matchings, mYSet, Finset.filter_filter, show (mallExt T' F).card =
        (Finset.univ.filter fun y : ∀ idx, mFactor H T idx => y (.inr r) = val).card by
      simpa only [Finset.mem_univ, true_and, Finset.filter_true] using hcard Finset.univ]

private def mCap (k : ℕ) : ℕ := 2 ^ ((2 * (k - 3)) * (2 * (k - 3)))

private theorem pMEx_le_mCap_mul_pM (R : MatchingRectangle P)
    (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M) :
    pMEx R T (M ∩ cutEdges U) ≤ (mCap P.k : ℝ) * pM R T (M ∩ cutEdges U) := by
  classical
  set H := M ∩ cutEdges U
  have hH_bip : H ∈ bipartiteMatchings T.C T.D 3 := mem_bipartiteMatchings_iff.2
    ⟨(mem_mall_iff.1 (mem_qSet_iff.1 hp).2.1).isMatching.subset Finset.inter_subset_left,
      show M ∩ cutEdges U ⊆ bipartiteEdges T.C T.D from
        (mem_compatiblePartitions_iff.1 hT).2.2.2 ▸ Finset.inter_subset_right,
      (mem_qSet_iff.1 hp).2.2⟩
  obtain ⟨F₀, hF₀⟩ := cdMatchingsEx_nonempty ⟨1, rfl⟩ hH_bip
  obtain ⟨hF₀cd, hF₀bip⟩ := mem_cdMatchingsEx_iff.1 hF₀
  have hF₀_sub : mallExt T F₀ ⊆ mallExtEx T H := fun _ hM' =>
    let ⟨hMR', hMCD⟩ := (mem_mallExt_iff_inter_internalEdges_CD hF₀cd).1 hM'
    mem_mallExtEx_iff.2 ⟨hMR', by rw [← hF₀bip, ← hMCD, Finset.inter_assoc,
      Finset.inter_eq_right.2 (bipartiteEdges_subset_internalEdges_union _ _)]⟩
  have hex_sub : mallExtEx T H ⊆ mallExt T H := fun _ hM' => mem_mallExt_iff.2
    ⟨(mem_mallExtEx_iff.1 hM').1, (mem_mallExtEx_iff.1 hM').2 ▸ Finset.inter_subset_left⟩
  have hden_le : (mallExt T H).card ≤ mCap P.k * (mallExtEx T H).card := calc
    (mallExt T H).card ≤ ∑ F ∈ (cdMatchings T).filter (H ⊆ ·), (mallExt T F).card :=
        (Finset.card_le_card fun M' hM' => let ⟨hMR', hHM'⟩ := mem_mallExt_iff.1 hM'
          Finset.mem_biUnion.2 ⟨M' ∩ internalEdges (T.C ∪ T.D), Finset.mem_filter.2
            ⟨inter_internalEdges_CD_mem_cdMatchings hMR', Finset.subset_inter hHM'
              ((mem_bipartiteMatchings_iff.1 hH_bip).2.1.trans
                (bipartiteEdges_subset_internalEdges_union _ _))⟩,
            mem_mallExt_iff.2 ⟨hMR', Finset.inter_subset_left⟩⟩).trans Finset.card_biUnion_le
    _ = ((cdMatchings T).filter (H ⊆ ·)).card * (mallExt T F₀).card := by
        rw [Finset.sum_congr rfl fun _ hF => card_mallExt_const_of_mem_cdMatchings
          (Finset.mem_filter.1 hF).1 hF₀cd, Finset.sum_const, smul_eq_mul]
    _ ≤ mCap P.k * (mallExtEx T H).card := Nat.mul_le_mul ((Finset.card_le_card_of_injOn (· \ H)
          (fun _ hF => mCdMatching_sdiff_mem (Finset.mem_filter.1 hF).1 (Finset.mem_filter.1 hF).2)
          (fun _ h₁ _ h₂ heq => by
            rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.1 h₁).2,
              ← Finset.union_sdiff_of_subset (Finset.mem_filter.1 h₂).2]
            exact congrArg (H ∪ ·) heq)).trans
          (card_perfectMatchingsOn_le (mBlock_common_props hp hT (.inr 0)).2.2))
        (Finset.card_le_card hF₀_sub)
  have hex_pos : (0 : ℝ) < ((mallExtEx T H).card : ℝ) := Nat.cast_pos.2
    ((mallExt_nonempty_of_mem_cdMatchings hF₀cd).card_pos.trans_le (Finset.card_le_card hF₀_sub))
  rw [pMEx_eq, pM_eq, ← mul_div_assoc, div_le_div_iff₀ hex_pos
    (hex_pos.trans_le (Nat.cast_le.2 (Finset.card_le_card hex_sub))),
    mul_comm (mCap P.k : ℝ), mul_assoc]
  exact mul_le_mul (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ hex_sub)))
    (by exact_mod_cast hden_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem mBad_mem_biasedIndices (R : MatchingRectangle P) {ε δ : ℝ} (hε : 0 < ε)
    (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M) (r : Fin (P.m + 1))
    (hbad : IsMBad R ε δ (mSwap U M T r) (M ∩ cutEdges U)) :
    Sum.inr r ∈ biasedIndices (mYSet R (M ∩ cutEdges U) T) ε := by
  classical
  have := mFactor_nonempty hp hT
  rw [mem_biasedIndices]
  intro hunb
  have hpM_pos : 0 < pM R (mSwap U M T r) (M ∩ cutEdges U) := pos_of_mul_pos_right
    (lt_of_lt_of_le (lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _)
      (lt_of_not_ge (not_or.1 (isSmall_iff.not.1 (isMBad_iff.1 hbad).1)).1))
      (pMEx_le_mCap_mul_pM R hp (mSwap_mem_compatible hp hT r))) (Nat.cast_nonneg _)
  obtain ⟨hbase, hcond⟩ := pM_mSwap_eq_mYSet R hp hT r
  refine (isMBad_iff.1 hbad).2 (isMGood_iff.2 ⟨mul_pos (one_div_pos.2 (by linarith)) hpM_pos,
    fun F hF hHF => let ⟨val, hF_eq⟩ := hcond F hF hHF
      hbase.symm ▸ hF_eq.symm ▸ product_condProb_bounds_of_isEpsUnbiased hunb val⟩)

open scoped Classical in
private theorem mPhase2_bad_prob_le (R : MatchingRectangle P) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ (ε / 4) * pinskerEntropyDefect ε (mCap P.k))
    (hlog : Real.logb 2 (mCap P.k : ℝ) ≤ (ε / 4) * pinskerEntropyDefect ε (mCap P.k) * (P.m : ℝ))
    (hp : (U, M) ∈ QSet P 3) (hT : T ∈ compatiblePartitions P U M) :
    (((Finset.univ : Finset (Fin (P.m + 1))).filter fun r =>
        IsMBad R ε δ (mSwap U M T r) (M ∩ cutEdges U)).card : ℝ) /
      (((Finset.univ : Finset (Fin (P.m + 1))).card : ℕ) : ℝ) ≤ ε / 2 := by
  let Y := mYSet R (M ∩ cutEdges U) T
  let X := ∀ idx, mFactor (M ∩ cutEdges U) T idx
  have := mFactor_nonempty hp hT
  rcases ((Finset.univ : Finset (Fin (P.m + 1))).filter fun r =>
      IsMBad R ε δ (mSwap U M T r) (M ∩ cutEdges U)).eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
  · simpa only [hemp, Finset.card_empty, Nat.cast_zero, zero_div] using (half_pos hε).le
  have hqpos : (0 : ℝ) < (mCap P.k : ℝ) := Nat.cast_pos.2 (Nat.two_pow_pos _)
  have hY_ge :
      (1 / (mCap P.k : ℝ)) * (2 : ℝ) ^ (-δ * (P.m : ℝ)) * (Fintype.card X : ℝ) ≤ (Y.card : ℝ) := by
    have hle := (lt_of_not_ge (not_or.1 (isSmall_iff.not.1
        (isMBad_iff.1 (Finset.mem_filter.1 hr₀).2).1)).1).le.trans
      (pMEx_le_mCap_mul_pM R hp (mSwap_mem_compatible hp hT r₀))
    rw [(pM_mSwap_eq_mYSet R hp hT r₀).1, ← mul_div_assoc,
      le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at hle
    simpa only [← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul] using
      mul_le_mul_of_nonneg_left hle (one_div_pos.2 hqpos).le
  obtain ⟨hYpos, hlogY⟩ := logb_sub_le_of_div_rpow_mul_le hqpos Fintype.card_pos hY_ge
  have hdef_pos : 0 < pinskerEntropyDefect ε (mCap P.k) :=
    pinskerEntropyDefect_pos hε (Nat.two_pow_pos _)
  have h1 := card_biasedIndices_mul_defect_le_logb_card_sub (q := mCap P.k) Y
    (Finset.card_pos.1 hYpos) hε.le fun idx => (Fintype.card_coe _).trans_le
      (card_perfectMatchingsOn_le (mBlock_common_props hp hT idx).2.2)
  rw [Finset.card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
  refine (Nat.cast_le.2 (Finset.card_le_card_of_injOn Sum.inr
    (fun r hr => mBad_mem_biasedIndices R hε hp hT r (Finset.mem_filter.1 hr).2)
    (fun _ _ _ _ h => Sum.inr.inj h))).trans (le_of_mul_le_mul_right ?_ hdef_pos)
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) P.m]

open scoped Classical in
/-- Matching-specific intermediate `M`-bad probability bound: for any bare `k : ℕ` and `0 < ε`,
there exist `δ > 0` and `m₀ : ℕ` such that for all `P` with `P.k = k` and `m₀ ≤ P.m`, all `R`, and
all `(U, M) ∈ QSet P 3`, `Pr_{T ~ P(U, M)}[IsMBad R ε δ T (M ∩ δ(U))] ≤ ε / 2`, following the
block-swapping and product-space entropy argument in Rothvoss v4 (Section 3.6.2, Lemma 15,
pp. 18-19; generalized here to bare `k : ℕ` and arbitrary `0 < ε`). -/
theorem exists_delta_m0_mBad_prob_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (P : RothvossParams), P.k = k → m₀ ≤ P.m → ∀ R U M, (U, M) ∈ QSet P 3 →
      (((compatiblePartitions P U M).filter fun T =>
          IsMBad R ε δ T (M ∩ cutEdges U)).card : ℝ) /
        ((compatiblePartitions P U M).card : ℝ) ≤ ε / 2 := by
  set δ := (ε / 4) * pinskerEntropyDefect ε (mCap k)
  have hδ : 0 < δ := mul_pos (by positivity) (pinskerEntropyDefect_pos hε (Nat.two_pow_pos _))
  refine ⟨δ, hδ, Nat.ceil (max 0 (Real.logb 2 (mCap k : ℝ) / δ)), fun P hk hm R U M hp =>
    card_filter_div_le_of_invol (F := fun _ => (Finset.univ : Finset (Fin (P.m + 1))))
      (d := P.m + 1) (mSwap U M) (Nat.succ_pos _) (compatiblePartitions_nonempty (.inl rfl) hp)
      (fun _ _ => by simp) (fun _ hT r _ => mSwap_mem_compatible hp hT r)
      (fun _ _ _ _ => Finset.mem_univ _) (fun _ hT r _ => mSwap_invol hp hT r) _
      (fun _ hT => mPhase2_bad_prob_le R hε (hk ▸ le_rfl) (hk.symm ▸ by
        simpa only [mul_comm (P.m : ℝ)] using (div_le_iff₀ hδ).1
          ((le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hm)))) hp hT)⟩

end MBadBound

end BlockSwap

open scoped Classical in
/-- Matching-specific intermediate combined bad-pair probability bound: for any bare `k : ℕ` and
`0 < ε`, there exist `δ > 0` and `m₀ : ℕ` such that for all `P` with `P.k = k` and `m₀ ≤ P.m`, all
`R`, and all `(U, M) ∈ QSet P 3`, `Pr_{T ~ P(U, M)}[IsBad R ε δ T (M ∩ δ(U))] ≤ ε`, following the
union-bound step in Rothvoss v4 (Section 3.6, Lemma 13, p. 16; generalized here to bare `k : ℕ`
and arbitrary `0 < ε`). -/
theorem exists_delta_m0_bad_prob_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (P : RothvossParams), P.k = k → m₀ ≤ P.m → ∀ R U M, (U, M) ∈ QSet P 3 →
      (((compatiblePartitions P U M).filter fun T =>
          IsBad R ε δ T (M ∩ cutEdges U)).card : ℝ) /
        ((compatiblePartitions P U M).card : ℝ) ≤ ε := by
  obtain ⟨δ₁, hδ₁, m₁, hm₁⟩ := exists_delta_m0_uBad_prob_le hε
  obtain ⟨δ₂, hδ₂, m₂, hm₂⟩ := exists_delta_m0_mBad_prob_le k hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max m₁ m₂, fun P hk hm R U M hp => ?_⟩
  set C := compatiblePartitions P U M
  set H := M ∩ cutEdges U
  have hsub : C.filter (fun T => IsBad R ε (min δ₁ δ₂) T H) ⊆
      (C.filter fun T => IsUBad R ε δ₁ T H) ∪ (C.filter fun T => IsMBad R ε δ₂ T H) :=
    fun T hT => let ⟨hTc, hbad⟩ := Finset.mem_filter.1 hT
      ((isBad_iff_isUBad_or_isMBad R ε (min δ₁ δ₂) T H).1 hbad).elim
        (fun hu => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hTc, isUBad_iff.2
          ⟨fun hs => (isUBad_iff.1 hu).1 (hs.anti (min_le_left _ _)), (isUBad_iff.1 hu).2⟩⟩))
        (fun hm' => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hTc, isMBad_iff.2
          ⟨fun hs => (isMBad_iff.1 hm').1 (hs.anti (min_le_right _ _)), (isMBad_iff.1 hm').2⟩⟩))
  have hcard : ((C.filter fun T => IsBad R ε (min δ₁ δ₂) T H).card : ℝ) ≤
      ((C.filter fun T => IsUBad R ε δ₁ T H).card : ℝ) +
      ((C.filter fun T => IsMBad R ε δ₂ T H).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [(div_le_div_of_nonneg_right hcard (Nat.cast_nonneg (α := ℝ) C.card)).trans_eq
      (add_div _ _ _), hm₁ P ((le_max_left _ _).trans hm) R U M hp,
    hm₂ P hk ((le_max_right _ _).trans hm) R U M hp]

open scoped Classical in
/-- Matching-specific intermediate bad-pair expectation bound: for any bare `k : ℕ` and `0 < ε`,
there exist `δ > 0` and `m₀ : ℕ` such that for all `P` with `P.k = k`, `m₀ ≤ P.m`, and all `R`,
`E_T[E_{|H|=3}[1_BAD * pMEx * pUEx]] ≤ ε * μ_3(R)`, following the expectation bound in Rothvoss v4
(Section 3.6, Eq. (5), p. 16; generalized here to bare `k : ℕ` and arbitrary `0 < ε`). -/
theorem exists_delta_m0_bad_pair_expectation_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ (P : RothvossParams), P.k = k → m₀ ≤ P.m → ∀ R,
      avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
        (if IsBad R ε δ T H then (1 : ℝ) else 0) * pMEx R T H *
          pUEx R T (incidentVertices H ∩ T.C)) ≤
        ε * mu P 3 R :=
  let ⟨δ, hδ, m₀, h⟩ := exists_delta_m0_bad_prob_le k hε
  ⟨δ, hδ, m₀, fun P hk hm R => avg_indicator_pMEx_mul_pUEx_le R (IsBad R ε δ) (h P hk hm R)⟩

open scoped Classical in
/-- Non-vacuity witness at `k = 501`, `ε = 1 / 8`: `exists_delta_m0_bad_pair_expectation_le`
instantiates on an admitted `RothvossParams` with `m₀ ≤ P.m` and nonempty `QSet P 3`. -/
private example : ∃ (δ : ℝ) (P : RothvossParams), 0 < δ ∧ P.k = 501 ∧ (QSet P 3).Nonempty ∧
    ∀ R : MatchingRectangle P, avgPartition P (fun T => avgBipartiteMatching T 3 fun H =>
      (if IsBad R (1 / 8) δ T H then (1 : ℝ) else 0) * pMEx R T H *
        pUEx R T (incidentVertices H ∩ T.C)) ≤ (1 / 8 : ℝ) * mu P 3 R := by
  obtain ⟨δ, hδ, m₀, h⟩ := exists_delta_m0_bad_pair_expectation_le 501 (ε := 1 / 8) (by norm_num)
  let P : RothvossParams := ⟨501, 2 * m₀ + 1, ⟨250, rfl⟩, by decide, ⟨m₀, rfl⟩⟩
  exact ⟨δ, P, hδ, rfl,
    qSet_nonempty (P := P) ⟨1, rfl⟩ (le_trans (by decide) (P.hk_ge.trans P.k_le_t)),
    h P rfl (Nat.le_succ_of_le (Nat.le_mul_of_pos_left m₀ two_pos))⟩

open scoped Classical in
/-- Boundary witness: `exists_delta_m0_uBad_prob_le` admits `ε = 2 > 1` independent of `k`. -/
private example : ∃ δ > 0, ∃ m₀ : ℕ, ∀ (P : RothvossParams), m₀ ≤ P.m → ∀ R U M,
    (U, M) ∈ QSet P 3 → (((compatiblePartitions P U M).filter fun T =>
      IsUBad R 2 δ T (M ∩ cutEdges U)).card : ℝ) / ((compatiblePartitions P U M).card : ℝ) ≤ 1 := by
  simpa using exists_delta_m0_uBad_prob_le (ε := 2) (by norm_num)

end Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching
