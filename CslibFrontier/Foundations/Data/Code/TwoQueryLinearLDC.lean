/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, bounds for simple 2-query linear LDCs and LCCs)

public import CslibFrontier.Foundations.Combinatorics.Additive.MatchingCut

import CslibFrontier.Foundations.LinearAlgebra.Matrix.DesignMatrixRank
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Bounds for simple 2-query linear LDCs and LCCs

Formalizes Section 2.2 of Brakensiek, Conlon, Guruswami, He, Nie, Sankar, and Yu
[BrakensiekConlonGuruswamiHeNieSankar2026, Definitions 2.7–2.8 and Lemmas 2.9 & 2.11]:
1. **Simple 2-query linear LDCs over any field `K`** (`SimpleTwoQueryLinearLDC`) and the
   logarithmic bound `k ≤ log₂ n / δ` (`messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC`,
   Lemma 2.9; cf. [DvirShpilka2005]), proved via the connected-component entropy potential
   `Φ(G_s) = ∑_ℓ |V_ℓ^(s)| log₂ |V_ℓ^(s)|` using a two-case binary-entropy step argument
   (repairing a sign-of-concavity slip in the `t ≥ 2` step of
   [BrakensiekConlonGuruswamiHeNieSankar2026, p. 8]).
2. **Simple 2-query linear LCCs over any field `K`** (`SimpleTwoQueryLinearLCC`) and the constant
   bound `k ≤ 36 / δ` over `ℝ` (`messageLength_le_of_simpleTwoQueryLinearLCC_real`, Lemma 2.11),
   proved by constructing the `(3, d, 3)`-design constraint matrix and applying
   `Cslib.LinearAlgebra.DesignMatrixRank.rank_ge_of_isDesignMatrix_three_three`
   ([DvirSarafWigderson2014, Corollary 1.4]).

## Main definitions

* `Cslib.Code.TwoQueryLinearLDC.SimpleTwoQueryLinearLDC`: simple 2-query linear locally decodable
  code over a field `K` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.7]).
* `Cslib.Code.TwoQueryLinearLDC.SimpleTwoQueryLinearLCC`: simple 2-query linear locally
  correctable code over a field `K` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.8]).

## Main results

* `Cslib.Code.TwoQueryLinearLDC.messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC`: over
  any field `K`, `k ≤ Real.logb 2 n / δ`
  ([BrakensiekConlonGuruswamiHeNieSankar2026, Lemma 2.9]; [DvirShpilka2005]).
* `Cslib.Code.TwoQueryLinearLDC.messageLength_le_of_simpleTwoQueryLinearLCC_real`: over `ℝ`,
  `k ≤ 36 / δ` ([BrakensiekConlonGuruswamiHeNieSankar2026, Lemma 2.11]).

## References

* [J. Brakensiek, D. Conlon, V. Guruswami, X. He, J. Nie, M. Sankar, and H.-H. H. Yu, *Upper
  Bounds for CSP Non-redundancy via Locally Decodable
  Codes*][BrakensiekConlonGuruswamiHeNieSankar2026],
  Section 2.2 (Definitions 2.7–2.8, Lemmas 2.9, 2.10, 2.11)
* [Z. Dvir and A. Shpilka, *Locally decodable codes with 2 queries and polynomial identity testing
  for depth 3 circuits*][DvirShpilka2005]
* [Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*][DvirSarafWigderson2014], Corollary 1.4
-/

@[expose] public section

namespace Cslib.Code.TwoQueryLinearLDC

open Finset Cslib.Combinatorics.Additive Cslib.LinearAlgebra.DesignMatrixRank
open scoped BigOperators

/-! ### Matching and entropy helper lemmas -/

private lemma two_mul_card_le_of_isSym2Matching {V : Type*} {M : Finset (Sym2 V)} {S : Finset V}
    (hM : IsSym2Matching M) (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S) : 2 * M.card ≤ S.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 V)) Sym2.toFinset :=
    fun e₁ he₁ e₂ he₂ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      hM.2 e₁ he₁ e₂ he₂ hne v ⟨Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
  have hsub : M.biUnion Sym2.toFinset ⊆ S := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
    exact hMS e he v (Sym2.mem_toFinset.mp hve)
  have htwo : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
    have heach : ∀ e ∈ M, e.toFinset.card = 2 := fun e he => by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hM.1 s(a, b) he (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← htwo, ← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

private lemma card_add_card_le_of_isSym2Matching_not_subset {V : Type*}
    {M : Finset (Sym2 V)} {S T : Finset V} (hTS : T ⊆ S)
    (hM : IsSym2Matching M) (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S)
    (hno : ∀ e ∈ M, ¬ (∀ v ∈ e, v ∈ T)) : M.card + T.card ≤ S.card := by
  classical
  have hex : ∀ e ∈ M, ∃ v ∈ e, v ∈ S \ T := fun e he => by
    have h1 := hno e he; push Not at h1
    rcases h1 with ⟨v, hve, hvT⟩
    exact ⟨v, hve, Finset.mem_sdiff.mpr ⟨hMS e he v hve, hvT⟩⟩
  let f : M → (S \ T : Finset V) :=
    fun e => ⟨(hex e.val e.property).choose, (hex e.val e.property).choose_spec.2⟩
  have hinj : Function.Injective f := fun e₁ e₂ hfeq => by
    by_contra hne
    have hv : (hex e₁.val e₁.property).choose = (hex e₂.val e₂.property).choose :=
      congrArg Subtype.val hfeq
    exact hM.2 e₁.val e₁.property e₂.val e₂.property (Subtype.coe_ne_coe.mpr hne) _
      ⟨(hex e₁.val e₁.property).choose_spec.1, hv.symm ▸ (hex e₂.val e₂.property).choose_spec.1⟩
  have hle : M.card ≤ (S \ T).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have := Finset.card_sdiff_add_card_eq_card hTS
  omega

private lemma two_mul_le_binary_entropy_drop (s A : ℝ) (hs0 : 0 ≤ s) (hsA : s ≤ A / 2) :
    2 * s + s * Real.logb 2 s + (A - s) * Real.logb 2 (A - s) ≤ A * Real.logb 2 A := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, le_refl]
  · have hA : 0 < A := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : s * Real.log s ≤ s * (Real.log A - Real.log 2) := by
      have hlog := Real.log_le_log hs_pos hsA
      rw [Real.log_div hA.ne' two_ne_zero] at hlog
      exact mul_le_mul_of_nonneg_left hlog hs_pos.le
    have h2 := Real.convexOn_mul_log.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr <| (mul_div_assoc' 2 s A).symm ▸ (div_le_one hA).mpr (by linarith))
      (by positivity : 0 ≤ 2 * (s / A)) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, one_div, Real.log_inv,
      show (1 - 2 * (s / A)) * 1 + 2 * (s / A) * 2⁻¹ = 1 - s / A by ring] at h2
    have h2' := mul_le_mul_of_nonneg_left h2 hA.le
    rw [show 1 - s / A = (A - s) / A by field_simp, Real.log_div (by linarith) hA.ne',
      show A * ((A - s) / A * (Real.log (A - s) - Real.log A)) =
        (A - s) * (Real.log (A - s) - Real.log A) by field_simp,
      show A * (2 * (s / A) * (2⁻¹ * -Real.log 2)) = -s * Real.log 2 by field_simp] at h2'
    rw [← mul_le_mul_iff_left₀ hlog2]
    simp only [Real.logb]
    calc (2 * s + s * (Real.log s / Real.log 2) + (A - s) * (Real.log (A - s) / Real.log 2)) *
            Real.log 2
        = 2 * s * Real.log 2 + s * Real.log s + (A - s) * Real.log (A - s) := by field_simp
      _ ≤ A * Real.log A := by linarith
      _ = A * (Real.log A / Real.log 2) * Real.log 2 := by field_simp

private lemma entropy_drop_ge_two_mul {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) (a : ι → ℝ) (ha : ∀ i, 0 < a i) {m : ℝ}
    (hm1 : 2 * m ≤ ∑ i, a i) (hm2 : ∀ i, m ≤ (∑ j, a j) - a i) :
    2 * m + ∑ i, a i * Real.logb 2 (a i) ≤ (∑ i, a i) * Real.logb 2 (∑ i, a i) := by
  classical
  set A : ℝ := ∑ i, a i
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ a hne
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ => ha i) hne
  by_cases hhalf : a i_max ≤ A / 2
  · have hsum_le : ∑ i, a i * Real.logb 2 (a i) ≤ ∑ i, a i * (Real.logb 2 A - 1) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        have hmono : Real.logb 2 (a i) ≤ Real.logb 2 (A / 2) :=
          Real.logb_le_logb_of_le (by norm_num) (ha i) ((hi_max i (Finset.mem_univ i)).trans hhalf)
        rwa [Real.logb_div hA_pos.ne' two_ne_zero, Real.logb_self_eq_one (by norm_num)] at hmono)
        (ha i).le
    rw [← Finset.sum_mul] at hsum_le; linarith
  · push Not at hhalf
    set s : ℝ := A - a i_max
    have hs_eq : s = ∑ i ∈ Finset.univ.erase i_max, a i := by
      linarith [Finset.sum_erase_add Finset.univ a (Finset.mem_univ i_max)]
    have hrest : ∑ i ∈ Finset.univ.erase i_max, a i * Real.logb 2 (a i) ≤ s * Real.logb 2 s := by
      have hterm : ∑ i ∈ Finset.univ.erase i_max, a i * Real.logb 2 (a i) ≤
          ∑ i ∈ Finset.univ.erase i_max, a i * Real.logb 2 s :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (ha i)
            (hs_eq ▸ Finset.single_le_sum (fun j _ => (ha j).le) hi)) (ha i).le
      rwa [← Finset.sum_mul, ← hs_eq] at hterm
    have hsplit := (Finset.sum_erase_add Finset.univ (fun i => a i * Real.logb 2 (a i))
      (Finset.mem_univ i_max)).symm
    have hbin := two_mul_le_binary_entropy_drop s A
      (hs_eq ▸ Finset.sum_nonneg fun i _ => (ha i).le) (by linarith)
    rw [show A - s = a i_max by simp only [s]; ring] at hbin
    linarith [hm2 i_max]

/-! ### Simple 2-query linear LDCs (Section 2.2, Definition 2.7 & Lemma 2.9) -/

/-- **Simple 2-query linear locally decodable code** over a field `K` with error `δ`, block length
`n`, and message length `k` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.7]):
vectors `v₁, ..., v_n ∈ K^k` whose first `k` vectors span `K^k`, together with matchings `M_i` of
size at least `δ * n / 2` such that `v_a - v_b` is a nonzero multiple of `v_i` for every
`{a, b} ∈ M_i`. (Omitting the self-avoidance restriction `i ∉ e` strictly strengthens Lemma 2.9 and
admits the exact `δ = 1` Hadamard tightness witness on `𝔽₂^k` noted on p. 8.) -/
structure SimpleTwoQueryLinearLDC (K : Type*) [Field K] (n k : ℕ) (δ : ℝ) where
  /-- Message length is at most block length (`v₁, ..., v_k` are the first `k` vectors). -/
  hk_le : k ≤ n
  /-- The `n` vectors `v₁, ..., v_n ∈ K^k`. -/
  vecs : Fin n → (Fin k → K)
  /-- The first `k` vectors `v₁, ..., v_k` span `K^k`. -/
  span_first : Submodule.span K (Set.range fun i : Fin k => vecs (Fin.castLE hk_le i)) = ⊤
  /-- For each message coordinate `i ∈ Fin k`, a matching `M_i` on `Fin n`. -/
  matching : Fin k → Finset (Sym2 (Fin n))
  /-- Each `M_i` is a valid matching on `Fin n`. -/
  isMatching : ∀ i : Fin k, IsSym2Matching (matching i)
  /-- Each matching `M_i` has size at least `δ * n / 2`. -/
  card_ge : ∀ i : Fin k, δ * (n : ℝ) / 2 ≤ ((matching i).card : ℝ)
  /-- On every edge `{a, b} ∈ M_i`, `v_a - v_b` is a nonzero scalar multiple of `v_i`. -/
  diff_mem : ∀ i : Fin k, ∀ a b : Fin n, s(a, b) ∈ matching i →
    ∃ α : K, α ≠ 0 ∧ vecs a - vecs b = α • vecs (Fin.castLE hk_le i)

private def ldcGraph {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ i : Fin k, i.val < s ∧ s(a, b) ∈ C.matching i
  symm := ⟨fun _ _ ⟨hne, i, hi, hmem⟩ => ⟨hne.symm, i, hi, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma sym2_mk_out {V : Type*} (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e :=
  Quot.out_eq e

private noncomputable def compFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : Finset (Fin n) :=
  letI := Classical.decPred fun v : Fin n => G.connectedComponentMk v = c
  Finset.univ.filter fun v => G.connectedComponentMk v = c

private lemma mem_compFinset {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.ConnectedComponent}
    {v : Fin n} : v ∈ compFinset G c ↔ G.connectedComponentMk v = c := by
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def compEntropy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decEq G.ConnectedComponent
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  ∑ c : G.ConnectedComponent, ((compFinset G c).card : ℝ) * Real.logb 2 ((compFinset G c).card : ℝ)

private lemma compEntropy_eq {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.ConnectedComponent] :
    compEntropy G =
      ∑ c : G.ConnectedComponent,
        ((compFinset G c).card : ℝ) * Real.logb 2 ((compFinset G c).card : ℝ) :=
  Finset.sum_congr (congrArg (@Finset.univ G.ConnectedComponent) (Subsingleton.elim _ _))
    fun _ _ => rfl

private lemma ldcGraph_reachable_sub_mem_span {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : ℕ) {a b : Fin n}
    (hreach : (ldcGraph C s).Reachable a b) :
    C.vecs a - C.vecs b ∈
      Submodule.span K (Set.image (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i))
        {i : Fin k | i.val < s}) := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rw [sub_self]; exact Submodule.zero_mem _
  | @cons u v w hadj _ ih =>
    rcases hadj with ⟨_, i, hi, hmem⟩
    rcases C.diff_mem i u v hmem with ⟨α, _, hdiff⟩
    rw [show C.vecs u - C.vecs w = (C.vecs u - C.vecs v) + (C.vecs v - C.vecs w) by abel]
    exact Submodule.add_mem _ (hdiff ▸ Submodule.smul_mem _ α (Submodule.subset_span ⟨i, hi, rfl⟩))
      ih

private lemma compEntropy_zero {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) : compEntropy (ldcGraph C 0) = 0 := by
  classical
  rw [compEntropy_eq]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
  have hmk : (ldcGraph C 0).connectedComponentMk v₀ = c := hv₀
  have hsing : compFinset (ldcGraph C 0) c = {v₀} := by
    ext v
    rw [mem_compFinset, ← hmk, Finset.mem_singleton, SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun ⟨p⟩ => ?_, fun h => h ▸ SimpleGraph.Reachable.refl v⟩
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj.2.choose_spec.1 (Nat.not_lt_zero _)
  rw [hsing, Finset.card_singleton, Nat.cast_one, Real.logb_one, mul_zero]

private lemma compEntropy_le_mul_logb {n : ℕ} (G : SimpleGraph (Fin n)) :
    compEntropy G ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
  classical
  rw [compEntropy_eq]
  rcases eq_or_ne n 0 with rfl | hn0
  · have : IsEmpty G.ConnectedComponent := ⟨fun c => Fin.elim0 (Quot.exists_rep c).choose⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, le_refl]
  have hsum_cards : ∑ c : G.ConnectedComponent, ((compFinset G c).card : ℝ) = (n : ℝ) := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset G.ConnectedComponent)) (g := G.connectedComponentMk)
    have hcongr : ∀ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card =
          (compFinset G c).card := fun c =>
      congrArg Finset.card (by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_compFinset])
    simp_rw [hcongr, Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  calc ∑ c : G.ConnectedComponent,
          ((compFinset G c).card : ℝ) * Real.logb 2 ((compFinset G c).card : ℝ)
      ≤ ∑ c : G.ConnectedComponent, ((compFinset G c).card : ℝ) * Real.logb 2 (n : ℝ) :=
        Finset.sum_le_sum fun c _ => by
          obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
          have hpos : 0 < (compFinset G c).card := Finset.card_pos.mpr ⟨v₀, mem_compFinset.mpr hv₀⟩
          have hle : (compFinset G c).card ≤ n := by
            simpa only [Fintype.card_fin] using Finset.card_le_univ (compFinset G c)
          exact mul_le_mul_of_nonneg_left
            (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle))
            (Nat.cast_nonneg _)
    _ = (n : ℝ) * Real.logb 2 (n : ℝ) := by rw [← Finset.sum_mul, hsum_cards]

private lemma ldcGraph_no_inner_edge {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : Fin k) {a b : Fin n}
    (hmem : s(a, b) ∈ C.matching s) : ¬ (ldcGraph C s.val).Reachable a b := by
  intro hreach
  have hfin : Fintype.card (Fin k) = Module.finrank K (Fin k → K) := by
    rw [Module.finrank_fin_fun, Fintype.card_fin]
  have hli : LinearIndependent K (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i)) := by
    simpa only [coe_basisOfTopLeSpanOfCardEqFinrank] using
      (basisOfTopLeSpanOfCardEqFinrank (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i))
        C.span_first.ge hfin).linearIndependent
  rcases C.diff_mem s a b hmem with ⟨α, hα, hdiff⟩
  have hvs : C.vecs (Fin.castLE C.hk_le s) ∈
      Submodule.span K (Set.image (fun i : Fin k => C.vecs (Fin.castLE C.hk_le i))
        {i : Fin k | i.val < s.val}) := by
    have h1 := Submodule.smul_mem _ α⁻¹ (ldcGraph_reachable_sub_mem_span C s.val hreach)
    rwa [hdiff, inv_smul_smul₀ hα] at h1
  have hsub : {i : Fin k | i.val < s.val} ⊆ Set.univ \ {s} :=
    fun i hi => ⟨Set.mem_univ i, fun h => Nat.lt_irrefl s.val (h ▸ hi)⟩
  exact (linearIndependent_iff_notMem_span.mp hli s)
    (Submodule.span_mono (Set.image_mono hsub) hvs)

private lemma compEntropy_step_ge {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (C : SimpleTwoQueryLinearLDC K n k δ) (s : Fin k) :
    compEntropy (ldcGraph C s.val) + 2 * ((C.matching s).card : ℝ) ≤
      compEntropy (ldcGraph C (s.val + 1)) := by
  classical
  let G0 := ldcGraph C s.val
  let G1 := ldcGraph C (s.val + 1)
  have hleG : G0 ≤ G1 := fun _ _ ⟨hne, i, hi, hmem⟩ => ⟨hne, i, Nat.lt_succ_of_lt hi, hmem⟩
  let mapC : G0.ConnectedComponent → G1.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hleG)
  let subComps (c1 : G1.ConnectedComponent) : Finset G0.ConnectedComponent :=
    Finset.univ.filter fun c0 => mapC c0 = c1
  let M_in (c1 : G1.ConnectedComponent) : Finset (Sym2 (Fin n)) :=
    (C.matching s).filter fun e => G1.connectedComponentMk (Quot.out e).1 = c1
  have hedge_in_comp : ∀ e ∈ C.matching s, ∀ v ∈ e,
      G1.connectedComponentMk v = G1.connectedComponentMk (Quot.out e).1 := fun e he v hv => by
    have hout := sym2_mk_out e
    have hadj : G1.Adj (Quot.out e).1 (Quot.out e).2 :=
      ⟨fun h => (C.isMatching s).1 e he (hout ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl),
       s, Nat.lt_succ_self s.val, hout.symm ▸ he⟩
    rcases Sym2.mem_iff.mp (hout.symm ▸ hv) with rfl | rfl
    · rfl
    · exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
  have hM_sum : ∑ c1 : G1.ConnectedComponent, ((M_in c1).card : ℝ) = ((C.matching s).card : ℝ) := by
    norm_cast
    simpa only [Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter (s := C.matching s)
        (t := (Finset.univ : Finset G1.ConnectedComponent))
        (g := fun e => G1.connectedComponentMk (Quot.out e).1)
  have hcomp_sum :
      ∑ c1 : G1.ConnectedComponent, ∑ c0 ∈ subComps c1,
        ((compFinset G0 c0).card : ℝ) * Real.logb 2 ((compFinset G0 c0).card : ℝ) =
      compEntropy G0 :=
    (compEntropy_eq G0).symm ▸ Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset G1.ConnectedComponent)) (g := mapC)
      (fun _ _ => Finset.mem_univ _) _
  let a0 (c0 : G0.ConnectedComponent) : ℝ := ((compFinset G0 c0).card : ℝ)
  have hlocal : ∀ c1 : G1.ConnectedComponent,
      (∑ c0 ∈ subComps c1, a0 c0 * Real.logb 2 (a0 c0)) + 2 * ((M_in c1).card : ℝ) ≤
      ((compFinset G1 c1).card : ℝ) * Real.logb 2 ((compFinset G1 c1).card : ℝ) := fun c1 => by
    obtain ⟨v₁, hv₁⟩ := Quot.exists_rep c1
    have hsub01 : ∀ c0 ∈ subComps c1, compFinset G0 c0 ⊆ compFinset G1 c1 := fun c0 hc0 v hv => by
      rw [mem_compFinset, ← (Finset.mem_filter.mp hc0).2, ← mem_compFinset.mp hv]; rfl
    have hcard_sum : ∑ c0 ∈ subComps c1, a0 c0 = ((compFinset G1 c1).card : ℝ) := by
      simp only [a0]; norm_cast
      have hfib := Finset.sum_card_fiberwise_eq_card_filter
        (s := compFinset G1 c1) (t := subComps c1) (g := G0.connectedComponentMk)
      have hfilt : (compFinset G1 c1).filter (fun v => G0.connectedComponentMk v ∈ subComps c1) =
          compFinset G1 c1 := by
        ext v; simp only [Finset.mem_filter, subComps, Finset.mem_univ, true_and,
          and_iff_left_iff_imp, mem_compFinset, mapC, SimpleGraph.ConnectedComponent.map_mk,
          SimpleGraph.Hom.ofLE_apply]; exact id
      rw [hfilt] at hfib; rw [← hfib]
      exact Finset.sum_congr rfl fun c0 hc0 => congrArg Finset.card (by
        ext v; simp only [Finset.mem_filter, mem_compFinset]
        exact ⟨fun hv0 => ⟨mem_compFinset.mp (hsub01 c0 hc0 (mem_compFinset.mpr hv0)), hv0⟩,
          And.right⟩)
    have hM_match : IsSym2Matching (M_in c1) :=
      ⟨fun e he => (C.isMatching s).1 e (Finset.mem_filter.mp he).1,
       fun e₁ he₁ e₂ he₂ => (C.isMatching s).2 e₁ (Finset.mem_filter.mp he₁).1
         e₂ (Finset.mem_filter.mp he₂).1⟩
    have hM_in_comp1 : ∀ e ∈ M_in c1, ∀ v ∈ e, v ∈ compFinset G1 c1 := fun e he v hv =>
      mem_compFinset.mpr ((hedge_in_comp e (Finset.mem_filter.mp he).1 v hv).trans
        (Finset.mem_filter.mp he).2)
    have h2M : 2 * ((M_in c1).card : ℝ) ≤ ((compFinset G1 c1).card : ℝ) := by
      exact_mod_cast two_mul_card_le_of_isSym2Matching hM_match hM_in_comp1
    have hM_sub : ∀ c0 ∈ subComps c1,
        ((M_in c1).card : ℝ) ≤ ((compFinset G1 c1).card : ℝ) - a0 c0 := fun c0 hc0 => by
        have hno : ∀ e ∈ M_in c1, ¬ (∀ v ∈ e, v ∈ compFinset G0 c0) := fun e he hall => by
          induction e using Sym2.ind with
          | _ a b =>
            exact ldcGraph_no_inner_edge C s (Finset.mem_filter.mp he).1
              (SimpleGraph.ConnectedComponent.eq.mp
                ((mem_compFinset.mp (hall a (Sym2.mem_mk_left a b))).trans
                  (mem_compFinset.mp (hall b (Sym2.mem_mk_right a b))).symm))
        have hnat := card_add_card_le_of_isSym2Matching_not_subset (hsub01 c0 hc0)
          hM_match hM_in_comp1 hno
        cast_linarith [hnat]
    have hdrop := entropy_drop_ge_two_mul (ι := subComps c1)
      ⟨⟨G0.connectedComponentMk v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩⟩,
        Finset.mem_univ _⟩
      (fun c0 => a0 c0.val)
      (fun c0 => let ⟨v₀, hv₀⟩ := Quot.exists_rep c0.val
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, mem_compFinset.mpr hv₀⟩))
      (m := ((M_in c1).card : ℝ))
      (by rwa [Finset.sum_coe_sort (subComps c1) a0, hcard_sum])
      (fun c0 => by
        rw [Finset.sum_coe_sort (subComps c1) a0, hcard_sum]; exact hM_sub c0.val c0.property)
    rw [Finset.sum_coe_sort (subComps c1) a0,
      Finset.sum_coe_sort (subComps c1) (fun c0 => a0 c0 * Real.logb 2 (a0 c0)), hcard_sum] at hdrop
    linarith
  have hsum_all := Finset.sum_le_sum fun c1 (_ : c1 ∈ Finset.univ) => hlocal c1
  rw [Finset.sum_add_distrib, hcomp_sum, ← Finset.mul_sum, hM_sum] at hsum_all
  rwa [compEntropy_eq G1]

/-- **Lemma 2.9 of [BrakensiekConlonGuruswamiHeNieSankar2026]** (cf. [DvirShpilka2005]):
over any field `K`, every simple 2-query linear LDC with error `δ > 0`, block length `n ≥ 1`, and
message length `k` satisfies `k ≤ Real.logb 2 n / δ`. -/
theorem messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC
    {K : Type*} [Field K] {n k : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (C : SimpleTwoQueryLinearLDC K n k δ) :
    (k : ℝ) ≤ Real.logb 2 (n : ℝ) / δ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htelescope : ∀ s : ℕ, s ≤ k → (s : ℝ) * (δ * (n : ℝ)) ≤ compEntropy (ldcGraph C s) := by
    intro s; induction s with
    | zero => intro _; rw [compEntropy_zero]; simp only [Nat.cast_zero, zero_mul, le_refl]
    | succ s ih =>
      intro hs
      have hih := ih (Nat.le_of_succ_le hs)
      have hstep := compEntropy_step_ge C ⟨s, hs⟩
      have hcard := C.card_ge ⟨s, hs⟩
      cast_linarith
  have hfinal := (htelescope k le_rfl).trans (compEntropy_le_mul_logb (ldcGraph C k))
  exact (le_div_iff₀ hδ).mpr (le_of_mul_le_mul_right (by linarith) hnR)

/-! ### Simple 2-query linear LCCs (Section 2.2, Definition 2.8 & Lemma 2.11) -/

/-- **Simple 2-query linear locally correctable code** over a field `K` with error `δ`, block
length `n`, and message length `k` ([BrakensiekConlonGuruswamiHeNieSankar2026, Definition 2.8]):
vectors `v₁, ..., v_n ∈ K^k` spanning `K^k`, together with pairwise edge-disjoint matchings
`M_i` on `Fin n \ {i}` of size at least `δ * n / 2` such that `v_i ∈ span {v_a, v_b}` for every
`{a, b} ∈ M_i`. -/
structure SimpleTwoQueryLinearLCC (K : Type*) [Field K] (n k : ℕ) (δ : ℝ) where
  /-- The `n` vectors `v₁, ..., v_n ∈ K^k`. -/
  vecs : Fin n → (Fin k → K)
  /-- The vectors `v₁, ..., v_n` span `K^k`. -/
  span_all : Submodule.span K (Set.range vecs) = ⊤
  /-- For each coordinate `i ∈ Fin n`, a matching `M_i` on `Fin n \ {i}`. -/
  matching : Fin n → Finset (Sym2 (Fin n))
  /-- Each `M_i` is a valid matching on `Fin n`. -/
  isMatching : ∀ i : Fin n, IsSym2Matching (matching i)
  /-- Each matching `M_i` avoids coordinate `i`. -/
  avoids_self : ∀ i : Fin n, ∀ e ∈ matching i, i ∉ e
  /-- Each matching `M_i` has size at least `δ * n / 2`. -/
  card_ge : ∀ i : Fin n, δ * (n : ℝ) / 2 ≤ ((matching i).card : ℝ)
  /-- Every edge `{a, b} ∈ M_i` satisfies `v_i ∈ span {v_a, v_b}`. -/
  mem_span_pair : ∀ i : Fin n, ∀ a b : Fin n, s(a, b) ∈ matching i →
    vecs i ∈ Submodule.span K ({vecs a, vecs b} : Set (Fin k → K))
  /-- No edge appears in two distinct matchings. -/
  edge_disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (matching i) (matching j)

/-- **Lemma 2.11 of [BrakensiekConlonGuruswamiHeNieSankar2026]**: over `ℝ`, every simple 2-query
linear LCC with error `δ > 0`, block length `n`, and message length `k` satisfies `k ≤ 36 / δ`. -/
theorem messageLength_le_of_simpleTwoQueryLinearLCC_real {n k : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (C : SimpleTwoQueryLinearLCC ℝ n k δ) :
    (k : ℝ) ≤ 36 / δ := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hfin : Module.finrank ℝ (Fin k → ℝ) = 0 := by
      rw [← finrank_top ℝ (Fin k → ℝ), ← C.span_all, Set.range_eq_empty, Submodule.span_empty,
        finrank_bot]
    rw [Module.finrank_fin_fun] at hfin
    rw [hfin, Nat.cast_zero]
    positivity
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let R := Σ i : Fin n, {e : Sym2 (Fin n) // e ∈ C.matching i}
  choose α β hlin using fun r : R => Submodule.mem_span_pair.mp
    (C.mem_span_pair r.1 (Quot.out r.2.val).1 (Quot.out r.2.val).2
      (by rw [sym2_mk_out]; exact r.2.property))
  let A : Matrix R (Fin n) ℝ := Matrix.of fun r j =>
    (if j = r.1 then (-1 : ℝ) else 0) +
    (if j = (Quot.out r.2.val).1 then α r else 0) +
    (if j = (Quot.out r.2.val).2 then β r else 0)
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun j t => C.vecs j t
  have hAB : A * B = 0 := by
    ext r t
    simp only [Matrix.mul_apply, Matrix.zero_apply, A, B, Matrix.of_apply, add_mul, ite_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrt := congrFun (hlin r) t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrt
    linarith
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by rwa [Finset.card_univ, Fintype.card_fin])
  let d : ℕ := Finset.univ.inf' hne_n fun i : Fin n => (C.matching i).card
  have hd_ge_delta : δ * (n : ℝ) / 2 ≤ (d : ℝ) := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne_n fun i : Fin n => (C.matching i).card
    rw [show d = (C.matching i₀).card from hi₀]
    exact C.card_ge i₀
  have hd_pos : 1 ≤ d := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd_ge_delta)
  have hdesign : IsDesignMatrix A 3 d 3 := by
    have hmem_tri : ∀ (r : R) (j : Fin n), A r j ≠ 0 → j = r.1 ∨ j ∈ r.2.val := fun r j hj => by
      simp only [A, Matrix.of_apply] at hj
      by_cases h1 : j = r.1
      · exact Or.inl h1
      · by_cases h2 : j = (Quot.out r.2.val).1
        · exact Or.inr (sym2_mk_out r.2.val ▸ h2 ▸ Sym2.mem_mk_left _ _)
        · by_cases h3 : j = (Quot.out r.2.val).2
          · exact Or.inr (sym2_mk_out r.2.val ▸ h3 ▸ Sym2.mem_mk_right _ _)
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, ne_eq,
              not_true_eq_false] at hj
    refine ⟨fun r => ?_, fun i => ?_, fun i₁ i₂ hne => ?_⟩
    · have hsub : rowSupport A r ⊆ {r.1, (Quot.out r.2.val).1, (Quot.out r.2.val).2} :=
        fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem_tri r j ((mem_rowSupport A r j).mp hj) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Sym2.mem_iff.mp ((sym2_mk_out r.2.val).symm ▸ h2))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_le_two) 1))
    · let f : {e : Sym2 (Fin n) // e ∈ C.matching i} ↪ colSupport A i :=
        ⟨fun e => ⟨⟨i, e⟩, (mem_colSupport A i ⟨i, e⟩).mpr (by
            have hnot1 : i ≠ (Quot.out e.val).1 := fun h =>
              C.avoids_self i e.val e.property (sym2_mk_out e.val ▸ h ▸ Sym2.mem_mk_left _ _)
            have hnot2 : i ≠ (Quot.out e.val).2 := fun h =>
              C.avoids_self i e.val e.property (sym2_mk_out e.val ▸ h ▸ Sym2.mem_mk_right _ _)
            simp only [A, Matrix.of_apply, ↓reduceIte, ite_eq_right hnot1, ite_eq_right hnot2,
              add_zero]
            norm_num)⟩,
         fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2⟩
      exact (Finset.inf'_le (fun i => (C.matching i).card) (Finset.mem_univ i)).trans (by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f f.injective)
    · let S := colInterSupport A i₁ i₂
      let S1 := S.filter fun r => r.1 = i₁
      let S2 := S.filter fun r => r.1 = i₂
      let S3 := S.filter fun r => r.1 ≠ i₁ ∧ r.1 ≠ i₂
      have hScov : S ⊆ S1 ∪ (S2 ∪ S3) := fun r hr => by
        by_cases h1 : r.1 = i₁
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h1⟩)
        · by_cases h2 : r.1 = i₂
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hr, h1, h2⟩))
      have hS_head : ∀ a b : Fin n, a ≠ b →
          ((colInterSupport A a b).filter fun r => r.1 = a).card ≤ 1 := fun a b hab =>
        Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
          rcases Finset.mem_filter.mp hr₁ with ⟨h1S, h1a⟩
          rcases Finset.mem_filter.mp hr₂ with ⟨h2S, h2a⟩
          have hb1 : b ∈ r₁.2.val :=
            (hmem_tri r₁ b ((mem_colInterSupport A a b r₁).mp h1S).2).resolve_left
              (fun h => hab (h1a.symm.trans h.symm))
          have hb2 : b ∈ r₂.2.val :=
            (hmem_tri r₂ b ((mem_colInterSupport A a b r₂).mp h2S).2).resolve_left
              (fun h => hab (h2a.symm.trans h.symm))
          have heq : r₁.2.val = r₂.2.val := by
            by_contra hne_e
            exact (C.isMatching a).2 r₁.2.val (h1a ▸ r₁.2.property)
              r₂.2.val (h2a ▸ r₂.2.property) hne_e b ⟨hb1, hb2⟩
          cases r₁
          cases r₂
          dsimp only at h1a h2a heq
          subst h1a
          subst h2a
          exact congrArg (Sigma.mk _) (Subtype.ext heq)
      have hS1_le : S1.card ≤ 1 := hS_head i₁ i₂ hne
      have hS2_le : S2.card ≤ 1 := by
        have hswap : S2 = (colInterSupport A i₂ i₁).filter fun r => r.1 = i₂ := by
          ext r
          simp only [S2, S, Finset.mem_filter, mem_colInterSupport]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hswap]
        exact hS_head i₂ i₁ hne.symm
      have hS3_le : S3.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
        have hpair : ∀ r ∈ S3, r.2.val = s(i₁, i₂) := fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hrS, hne1, hne2⟩
          rcases (mem_colInterSupport A i₁ i₂ r).mp hrS with ⟨hc1, hc2⟩
          have h1 : i₁ ∈ r.2.val := (hmem_tri r i₁ hc1).resolve_left hne1.symm
          have h2 : i₂ ∈ r.2.val := (hmem_tri r i₂ hc2).resolve_left hne2.symm
          rw [← sym2_mk_out r.2.val] at h1 h2 ⊢
          rcases Sym2.mem_iff.mp h1 with h1a | h1b <;> rcases Sym2.mem_iff.mp h2 with h2a | h2b
          · exact absurd (h1a.trans h2a.symm) hne
          · rw [← h1a, ← h2b]
          · rw [← h1b, ← h2a, Sym2.eq_swap]
          · exact absurd (h1b.trans h2b.symm) hne
        have he1 := hpair r₁ hr₁
        have he2 := hpair r₂ hr₂
        have hj : r₁.1 = r₂.1 := by
          by_contra hne_j
          exact Finset.disjoint_left.mp (C.edge_disjoint r₁.1 r₂.1 hne_j)
            (he1 ▸ r₁.2.property) (he2 ▸ r₂.2.property)
        cases r₁
        cases r₂
        dsimp only at hj he1 he2
        subst hj
        exact congrArg (Sigma.mk _) (Subtype.ext (he1.trans he2.symm))
      finset_card [hScov, hS1_le, hS2_le, hS3_le]
  have hrankA := rank_ge_of_isDesignMatrix_three_three A hd_pos hdesign
  rw [Fintype.card_fin] at hrankA
  have hBrank : B.rank = k := by
    rw [← Matrix.finrank_span_range_row, show Set.range B.row = Set.range C.vecs from rfl,
      C.span_all, finrank_top, Module.finrank_fin_fun]
  have hker_ge : k ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    rw [← hBrank, ← Matrix.finrank_range_mulVecLin]
    exact Submodule.finrank_mono fun _ ⟨v, hv⟩ => by
      rw [← hv, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hrn
  have hk_le_sub : (k : ℝ) ≤ (n : ℝ) - (A.rank : ℝ) := by
    have hnat : A.rank + k ≤ n := by omega
    cast_linarith [hnat]
  have hdiv_le : 18 * (n : ℝ) / (d : ℝ) ≤ 36 / δ := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_ge_delta).trans_eq ?_
    field_simp [hδ.ne', hnR.ne']
    ring
  linarith

end Cslib.Code.TwoQueryLinearLDC
