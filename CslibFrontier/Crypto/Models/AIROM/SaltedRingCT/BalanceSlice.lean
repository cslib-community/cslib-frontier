/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceMemo
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceUnqueried
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-Slice Forking Bound for Salted RingCT

Proves the single-slice forking bounds (`bfrom_ringCT_slice_zero` and `bfrom_ringCT_slice_succ`)
for a fixed salt `a`, off-slice table `H0`, hash-to-point slice `hp`, and fixed adversary coins.
Consumed by `BalanceFork.lean`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section ForkSlice

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem interpret_pure_of_isQueryBounded_zero {D R β : Type}
    {prog : OracleComp (fun _ : D => R) β} (h : prog.IsQueryBounded 0)
    (f₁ f₂ : D → R) :
    OracleComp.interpret (fun d => PMF.pure (f₁ d)) prog =
      OracleComp.interpret (fun d => PMF.pure (f₂ d)) prog := by
  induction prog with
  | pure _ => rfl
  | liftBind _ _ _ =>
    change OracleComp.IsCostBounded _ (.liftBind _ _) 0 at h
    rw [OracleComp.IsCostBounded.liftBind_iff] at h
    exact absurd h.1 (by norm_num)

private theorem mlsagWalk_congr_slice [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q)
    (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start : Fin n) (cStart : ZMod q) :
    ∀ j : ℕ,
      mlsagWalk g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a tx I sK sB start cStart j =
      mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) a tx I sK sB start cStart j
  | 0 => rfl
  | j + 1 => by
    change mlsagStep g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a tx I _ _ _ _ =
      mlsagStep g h (fun p => hp p.2) (fun p => hc p.2) a tx I _ _ _ _
    rw [mlsagWalk_congr_slice g h e a H0 hp hc tx I sK sB start cStart j]
    simp only [mlsagStep, hashToPoint, hashToChal, combineSlice_inl, combineSlice_inr,
      Equiv.apply_symm_apply]

private theorem mlsagVerify_combineSlice [DecidableEq Salt] [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) :
    mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
      (hashToChal e (combineSlice e a H0 hp hc)) a tx σ =
      decide (σ.salt = a ∧
        mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) a tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 n =
          σ.c0) := by
  simp only [mlsagVerify, mlsagWalk_congr_slice]

private theorem mlsagWalk_congr_tbl [DecidableEq G] [DecidableEq M]
    [NeZero n] (g h : G) (a : Salt) (hp : G → G) (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (hc : RingCTChalInput G M q n k → ZMod q)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (hsalt : σ.salt = a)
    (hagree : ∀ x ∈ tbl.map Prod.fst, hc x = tblToHc tbl x) :
    ∀ j ≤ n,
      (∀ i : Fin n, i.val < j → ringCTStepCtx g h hp hc tx σ i ∈ tbl.map Prod.fst) →
      mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) a tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 j =
        mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey
          σ.sBal 0 σ.c0 j
  | 0, _, _ => rfl
  | j + 1, hj, hall => by
    have ih := mlsagWalk_congr_tbl g h a hp tbl hc tx σ hsalt hagree j (by omega)
      fun i hi => hall i (by omega)
    have hfin : (⟨j, Nat.lt_of_succ_le hj⟩ : Fin n) = Fin.ofNat n j :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_succ_le hj)).symm
    have hm := hall ⟨j, Nat.lt_of_succ_le hj⟩ (Nat.lt_succ_self j)
    rw [hfin] at hm
    simp only [ringCTStepCtx, hsalt, Fin.val_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_succ_le hj)] at hm
    simp only [mlsagWalk, mlsagStep, zero_add, ih]
    rw [ih] at hm
    exact hagree _ (by simpa only [Fin.ofNat_eq_cast, balanceDiff] using hm)

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem complete_ofList_eq_bitFixing [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] (tbl : List (RingCTChalInput G M q n k × ZMod q)) :
    let S := (tbl.map Prod.fst).toFinset
    RandomOracle.complete (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q))
      (RandomOracle.ofList tbl) =
    (⟨S, le_rfl, tblToHc tbl⟩ :
      BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card).toPMF := by
  intro S
  ext hc
  simp only [RandomOracle.complete, BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply]
  refine Finset.prod_congr rfl fun x _ => ?_
  cases hlk : tbl.lookup x with
  | none =>
    have hnot : x ∉ S := fun hm => by
      rw [List.mem_toFinset] at hm
      obtain ⟨⟨k', v'⟩, hkv, hk'⟩ := List.mem_map.mp hm
      exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlk (k', v') hkv)) hk'.symm
    simp [RandomOracle.ofList, hlk, hnot]
  | some v =>
    have hmem : x ∈ S := by
      rw [List.mem_toFinset]
      obtain ⟨l1, l2, hl, _⟩ := List.lookup_eq_some_iff.mp hlk
      exact List.mem_map.mpr ⟨(x, v), by simp [hl], rfl⟩
    simp [RandomOracle.ofList, hlk, hmem, tblToHc]

private theorem sum_sqrt_avg_le {ι : Type*} [Fintype ι] [Nonempty ι] (T : ℕ) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i : ι, √((T : ℝ) * f i) ≤
      (Fintype.card ι : ℝ) * √((T : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i)) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι => √((T : ℝ) * f i))
  have hsq : ∑ i : ι, (√((T : ℝ) * f i)) ^ 2 = (T : ℝ) * ∑ i : ι, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity [hf i])
  rw [Finset.card_univ, hsq] at hcs
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hprod : (∑ i : ι, √((T : ℝ) * f i)) ^ 2 ≤
      ((Fintype.card ι : ℝ) * √((T : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg T)
      (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg fun i _ => hf i)))]
    have : (Fintype.card ι : ℝ) ^ 2 * ((T : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i)) =
        (Fintype.card ι : ℝ) * ((T : ℝ) * ∑ i : ι, f i) := by field_simp
    linarith
  exact le_of_sq_le_sq hprod (by positivity)

/-- Fixed-slice `T = 0` bound for salted RingCT verification. -/
public theorem bfrom_ringCT_slice_zero [Fact q.Prime]
    [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool)
    (hpk : ∀ o, sideCond o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded 0) :
    (((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      (OracleComp.interpret (fun d => PMF.pure (combineSlice e a H0 hp hc d)) prog).map fun o =>
        decide (sideCond o = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a (extractTx o).1 (extractTx o).2 = true))
      true).toReal ≤ ((n * n : ℕ) : ℝ) / (q : ℝ) := by
  let hc0 : RingCTChalInput G M q n k → ZMod q := fun _ => 0
  have hconst (hc : RingCTChalInput G M q n k → ZMod q) :=
    interpret_pure_of_isQueryBounded_zero hprog (combineSlice e a H0 hp hc)
      (combineSlice e a H0 hp hc0)
  simp_rw [hconst, PMF.map]
  rw [PMF.bind_comm, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((n * n : ℕ) : ℝ) / q)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Probability.PMF.bind_apply_le_on_support _ fun o _ => ?_)
  by_cases ho : sideCond o = true
  · have hbd := prob_unqueried_from_le g h hp (extractTx o).1 (extractTx o).2 (hpk o ho)
      n 0 (zero_add n) ∅ (fun _ => 0) (extractTx o).2.c0
    have hO : (⟨∅, le_rfl, fun _ => (0 : ZMod q)⟩ :
        BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) 0).toPMF =
        PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q) := by
      simpa [uniformOracle] using
        BitFixingOracle.toPMF_empty_eq_uniformOracle
          (D := RingCTChalInput G M q n k) (R := ZMod q) (P := 0) (fun _ => 0)
    have hle : ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        PMF.pure (decide (sideCond o = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a (extractTx o).1 (extractTx o).2 = true)))
        true ≤
      ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).map
        (unqueriedEvent g h hp (extractTx o).1 (extractTx o).2 ∅ 0 n (zero_add n)
          (extractTx o).2.c0)) true := by
      simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
      refine tsum_le_tsum fun hc => ?_
      by_cases hwin : sideCond o = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a (extractTx o).1 (extractTx o).2 = true
      · simp only [mlsagVerify_combineSlice, decide_eq_true_eq] at hwin
        have hev : unqueriedEvent g h hp (extractTx o).1 (extractTx o).2 ∅ 0 n (zero_add n)
            (extractTx o).2.c0 hc = true :=
          decide_eq_true ⟨by simpa [hwin.2.1] using hwin.2.2, ⟨0, NeZero.pos n⟩, by simp⟩
        simp only [hev, ite_true]
        split_ifs <;> simp
      · simp [hwin]
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans ?_)
    simpa [hO, Finset.card_empty, zero_add] using hbd.trans (unqueriedBound_le q 0 n)
  · simp [ho]

private theorem memo_table_length_le {q n k t : ℕ} {Salt G M β : Type}
    [Fact q.Prime] [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1))
    {p : (β × List (RingCTChalInput G M q n k × ZMod q)) × ℕ}
    (hp_mem : p ∈ ((OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp prog)).run 0).support) :
    p.1.2.length ≤ t + 1 := by
  rw [OracleComp.run_interpret_countingUniform_eq (0 : ZMod q) _
    (isQueryBounded_ringCTMemoRun e a H0 hp hprog)] at hp_mem
  obtain ⟨ans, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp_mem
  have ⟨_, _, _, hlen⟩ := ringCTMemo_table_props e a H0 hp prog [] (List.ofFn ans) (by simp)
  have hqle := (isQueryBounded_ringCTMemoRun e a H0 hp hprog).length_runWithAnswers_le
    (0 : ZMod q) (List.ofFn ans)
  dsimp only [ringCTMemoRun] at hqle
  exact hlen.le.trans (by simpa using hqle)

private theorem slice_succ_unq_le [Fact q.Prime]
    [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool)
    (hpk : ∀ o, sideCond o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1)) :
    let memo := (OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp prog)).run 0
    (memo.bind fun p =>
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList p.1.2)).bind fun hc =>
        PMF.pure (decide (sideCond p.1.1 = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a
            (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
          ∃ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∉
            p.1.2.map Prod.fst))) true ≤
      ENNReal.ofReal (((n * (t + 1 + n) : ℕ) : ℝ) / (q : ℝ)) := by
  intro memo
  refine Probability.PMF.bind_apply_le_on_support memo fun p hp_mem => ?_
  rw [complete_ofList_eq_bitFixing p.1.2]
  by_cases ho : sideCond p.1.1 = true
  · have hlen_le : p.1.2.length ≤ t + 1 :=
      memo_table_length_le e a H0 hp prog hprog hp_mem
    let S := (p.1.2.map Prod.fst).toFinset
    have hScard : S.card ≤ t + 1 := (List.toFinset_card_le _).trans (by simpa using hlen_le)
    have hbd := (prob_unqueried_from_le g h hp (extractTx p.1.1).1 (extractTx p.1.1).2
      (hpk p.1.1 ho) n 0 (zero_add n) S (tblToHc p.1.2) (extractTx p.1.1).2.c0).trans
      ((unqueriedBound_le q S.card n).trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left n (Nat.add_le_add_right hScard n)))
        (Nat.cast_nonneg q)))
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_).trans hbd)
    simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    refine tsum_le_tsum fun hc => ?_
    by_cases hwin : sideCond p.1.1 = true ∧
        mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
          (hashToChal e (combineSlice e a H0 hp hc)) a
          (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
        ∃ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∉
          p.1.2.map Prod.fst
    · obtain ⟨hv1, hv2, i, hi⟩ := hwin
      have hvv := hv2
      simp only [mlsagVerify_combineSlice, decide_eq_true_eq] at hvv
      have hev : unqueriedEvent g h hp (extractTx p.1.1).1 (extractTx p.1.1).2 S 0 n (zero_add n)
          (extractTx p.1.1).2.c0 hc = true := decide_eq_true
        ⟨by simpa [hvv.1] using hvv.2, ⟨i.val, i.isLt⟩, by
          simpa [S, List.mem_toFinset, ringCTStepCtx, hvv.1, balanceDiff] using hi⟩
      simp only [hev, hv1, hv2, show ∃ i, ringCTStepCtx g h hp hc (extractTx p.1.1).1
        (extractTx p.1.1).2 i ∉ p.1.2.map Prod.fst from ⟨i, hi⟩, and_self, decide_true, ite_true]
      exact le_rfl
    · simp only [decide_eq_false hwin, Bool.true_eq_false, ite_false, zero_le]
  · simp [ho]

private theorem slice_succ_all_point_on_support [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] {t : ℕ} (g h : G) (a : Salt) (hp : G → G)
    (tbl : List (RingCTChalInput G M q n k × ZMod q)) (cnt : ℕ)
    (hc : RingCTChalInput G M q n k → ZMod q)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    (hlen : tbl.length = cnt) (hleT : cnt ≤ t + 1)
    (hsalt : σ.salt = a)
    (hw : mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) a tx σ.keyImage σ.sKey σ.sBal 0
      σ.c0 n = σ.c0)
    (hall : ∀ i : Fin n, ringCTStepCtx g h hp hc tx σ i ∈ tbl.map Prod.fst)
    (hagree : ∀ x ∈ tbl.map Prod.fst, hc x = tblToHc tbl x) :
    ∃ idx : Fin n × Fin (t + 1),
      (OracleComp.validIndex (t + 1) cnt
        (ringCTForkIndex g h a hp tbl tx σ idx.1 idx.2.val)).isSome = true := by
  have hall' (i : Fin n) : ringCTStepCtx g h hp (tblToHc tbl) tx σ i ∈ tbl.map Prod.fst := by
    have hwj := mlsagWalk_congr_tbl g h a hp tbl hc tx σ hsalt hagree i.val (by omega)
      fun m _ => hall m
    have hstep : ringCTStepCtx g h hp (tblToHc tbl) tx σ i =
        ringCTStepCtx g h hp hc tx σ i := by simp [ringCTStepCtx, hsalt, hwj]
    exact hstep.symm ▸ hall i
  have hw' := (mlsagWalk_congr_tbl g h a hp tbl hc tx σ hsalt hagree n le_rfl
    fun m _ => hall m).symm.trans hw
  choose pos hpos using fun i : Fin n => exists_ringCTFindPos_of_mem (hall' i)
  obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image Finset.univ pos Finset.univ_nonempty
  have hlt (i : Fin n) : pos i < cnt := by
    obtain ⟨_, hy⟩ := getElem?_of_ringCTFindPos (hpos i)
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hy; simp at hy
  refine ⟨(i₀, ⟨pos (i₀ + 1), Nat.lt_of_lt_of_le (hlt (i₀ + 1)) hleT⟩), ?_⟩
  have hfi : ringCTForkIndex g h a hp tbl tx σ i₀ (pos (i₀ + 1)) = some (pos i₀) := by
    unfold ringCTForkIndex
    dsimp only
    rw [ite_eq_left ⟨hsalt, hall', hw'⟩, hpos i₀, hpos (i₀ + 1)]
    exact ite_eq_left ⟨rfl, fun i => ⟨pos i, hpos i, himax i (Finset.mem_univ i)⟩⟩
  have hlt0 : pos i₀ < t + 1 := Nat.lt_of_lt_of_le (hlt i₀) hleT
  unfold OracleComp.validIndex
  rw [hfi]
  simp only [Option.bind_some]
  split_ifs with hh
  · rfl
  · exact absurd ⟨hlt0, hlt i₀⟩ hh

private theorem slice_succ_all_point [Fact q.Prime] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (p : (β × List (RingCTChalInput G M q n k × ZMod q)) × ℕ)
    (hnd : (p.1.2.map Prod.fst).Nodup) (hlen : p.1.2.length = p.2) (hleT : p.2 ≤ t + 1) :
    ((RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
      (RandomOracle.ofList p.1.2)).bind fun hc =>
      PMF.pure (decide (sideCond p.1.1 = true ∧
        mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
          (hashToChal e (combineSlice e a H0 hp hc)) a
          (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
        ∀ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∈
          p.1.2.map Prod.fst))) true ≤
    ∑ idx : Fin n × Fin (t + 1), (PMF.pure (OracleComp.validIndex (t + 1) p.2
      (if sideCond p.1.1 then
        ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 idx.1 idx.2.val
       else none)).isSome) true := by
  rw [complete_ofList_eq_bitFixing p.1.2]
  refine Probability.PMF.bind_apply_le_on_support _ fun hc hhc => ?_
  by_cases hwin : sideCond p.1.1 = true ∧
      mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a
        (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
      ∀ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∈
        p.1.2.map Prod.fst
  · obtain ⟨hs, hv, hall⟩ := hwin
    simp only [mlsagVerify_combineSlice, decide_eq_true_eq] at hv
    have hagree : ∀ x ∈ p.1.2.map Prod.fst, hc x = tblToHc p.1.2 x := fun x hx => by
      obtain ⟨pos, hpos⟩ := exists_ringCTFindPos_of_mem hx
      obtain ⟨_, _, hlk⟩ := ringCTMemo_lookup_eq_getElem hnd hpos
      have := ((BitFixingOracle.mem_support_toPMF_iff _ hc).mp hhc) x (List.mem_toFinset.mpr hx)
      simpa [tblToHc, hlk] using this
    obtain ⟨idx, hvalid⟩ := slice_succ_all_point_on_support g h a hp p.1.2 p.2 hc _ _
      hlen hleT hv.1 hv.2 hall hagree
    have hone : (PMF.pure (OracleComp.validIndex (t + 1) p.2
        (if sideCond p.1.1 then
          ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 idx.1 idx.2.val
         else none)).isSome) true = 1 := by simp [hs, hvalid]
    have hle1 : (PMF.pure (decide (sideCond p.1.1 = true ∧
        mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
          (hashToChal e (combineSlice e a H0 hp hc)) a
          (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
        ∀ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∈
          p.1.2.map Prod.fst))) true ≤ 1 := by simp [PMF.pure_apply]; split_ifs <;> simp
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n × Fin (t + 1) => (PMF.pure (OracleComp.validIndex (t + 1) p.2
        (if sideCond p.1.1 then
          ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 j.1 j.2.val
         else none)).isSome) true)
      (fun _ _ => zero_le) (Finset.mem_univ idx)
    exact hle1.trans (hone.symm.le.trans hsum)
  · simp only [PMF.pure_apply]
    rw [ite_eq_right (by simpa [eq_comm (a := true)] using hwin)]
    exact zero_le

private theorem slice_succ_fork_sum_le [Fact q.Prime] [DecidableEq Salt]
    [DecidableEq G] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1)) :
    let memo := (OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp prog)).run 0
    ∑ idx : Fin n × Fin (t + 1),
      ((memo.bind fun p => PMF.pure (OracleComp.validIndex (t + 1) p.2
        (if sideCond p.1.1 then
          ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 idx.1 idx.2.val
         else none)).isSome) true).toReal ≤
      ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ) +
        √(((t + 1 : ℕ) : ℝ) *
          (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
            ((Probability.Forking.fork (PMF.pure ())
              (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
                (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀.val a H0 hp prog)
                ())).map Option.isSome)) true).toReal)) := by
  intro memo
  let frk : Fin n × Fin (t + 1) → ℝ := fun idx =>
    (((Probability.Forking.fork (PMF.pure ())
      (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
        (fun _ => ringCTForkProg g h e extractTx sideCond idx.1 idx.2.val a H0 hp prog)
        ())).map Option.isSome) true).toReal
  have hpt (idx : Fin n × Fin (t + 1)) :=
    OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.pure ())
      (fun _ => ringCTForkProg g h e extractTx sideCond idx.1 idx.2.val a H0 hp prog)
      (0 : ZMod q) (fun _ => isQueryBounded_ringCTForkProg g h e extractTx sideCond
        idx.1 idx.2.val a H0 hp hprog)
      (p := (memo.bind fun p => PMF.pure (OracleComp.validIndex (t + 1) p.2
        (if sideCond p.1.1 then
          ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 idx.1 idx.2.val
         else none)).isSome) true)
      (ε := 0) (by simp)
      (by
        have hrun_eq : (OracleComp.interpret OracleComp.countingUniform
            (ringCTForkProg g h e extractTx sideCond idx.1 idx.2.val a H0 hp prog)).run 0 =
            memo.map fun p =>
              ((if sideCond p.1.1 then
                  ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2
                    idx.1 idx.2.val
                else none, p.1), p.2) := by
          simp [memo, ringCTForkProg, ringCTMemoRun]
        simp [hrun_eq, PMF.bind_map, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput])
      le_rfl (PMF.apply_ne_top _ _)
  have hcard : Fintype.card (Fin n × Fin (t + 1)) = n * (t + 1) := by simp
  have havg : (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
      (Probability.Forking.fork (PMF.pure ())
        (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
          (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀.val a H0 hp prog)
          ())).map Option.isSome) true).toReal =
      ((Fintype.card (Fin n × Fin (t + 1)) : ℝ)⁻¹ * ∑ idx, frk idx) := by
    rw [PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul]
  have hcs := sum_sqrt_avg_le (t + 1) frk (fun _ => ENNReal.toReal_nonneg)
  calc ∑ idx : Fin n × Fin (t + 1), _
      ≤ ∑ idx, (((t + 1 : ℕ) : ℝ) / (q : ℝ) + √(((t + 1 : ℕ) : ℝ) * frk idx)) :=
        Finset.sum_le_sum fun idx _ => by simpa [frk, ZMod.card] using hpt idx
    _ = ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ)) +
          ∑ idx, √(((t + 1 : ℕ) : ℝ) * frk idx) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ)) +
          ((n * (t + 1) : ℕ) : ℝ) * √(((t + 1 : ℕ) : ℝ) *
            (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
              ((Probability.Forking.fork (PMF.pure ())
                (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
                  (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀.val a H0 hp prog)
                  ())).map Option.isSome)) true).toReal) := by
        rw [hcard] at hcs havg
        refine add_le_add le_rfl (hcs.trans_eq ?_)
        rw [← havg]
    _ = _ := by ring

private theorem slice_succ_split_le [Fact q.Prime] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n]
    {t : ℕ} {β : Type} (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1)) :
    let memo := (OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp prog)).run 0
    (memo.bind fun p =>
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList p.1.2)).bind fun hc =>
        PMF.pure (decide (sideCond p.1.1 = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a
            (extractTx p.1.1).1 (extractTx p.1.1).2 = true))) true ≤
      (memo.bind fun p =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
          (RandomOracle.ofList p.1.2)).bind fun hc =>
          PMF.pure (decide (sideCond p.1.1 = true ∧
            mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
              (hashToChal e (combineSlice e a H0 hp hc)) a
              (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
            ∃ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∉
              p.1.2.map Prod.fst))) true +
      ∑ idx : Fin n × Fin (t + 1),
        ((memo.bind fun p => PMF.pure (OracleComp.validIndex (t + 1) p.2
          (if sideCond p.1.1 then
            ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 idx.1 idx.2.val
           else none)).isSome) true) := by
  intro memo
  have hall_le : (memo.bind fun p =>
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList p.1.2)).bind fun hc =>
        PMF.pure (decide (sideCond p.1.1 = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a
            (extractTx p.1.1).1 (extractTx p.1.1).2 = true ∧
          ∀ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∈
            p.1.2.map Prod.fst))) true ≤
      ∑ idx : Fin n × Fin (t + 1),
        ((memo.bind fun p => PMF.pure (OracleComp.validIndex (t + 1) p.2
          (if sideCond p.1.1 then
            ringCTForkIndex g h a hp p.1.2 (extractTx p.1.1).1 (extractTx p.1.1).2 idx.1 idx.2.val
           else none)).isSome) true) := by
    simp only [PMF.bind_apply]
    rw [show (∑ idx : Fin n × Fin (t + 1), _) = ∑' idx : Fin n × Fin (t + 1), _ from
      (tsum_fintype _).symm, tsum_comm]
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p => ?_
    by_cases hp_mem : p ∈ memo.support
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [tsum_fintype]
      dsimp only [memo] at hp_mem
      rw [OracleComp.run_interpret_countingUniform_eq (0 : ZMod q) _
        (isQueryBounded_ringCTMemoRun e a H0 hp hprog)] at hp_mem
      obtain ⟨ans, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp_mem
      have ⟨hnd, _, _, hlen⟩ := ringCTMemo_table_props e a H0 hp prog [] (List.ofFn ans) (by simp)
      have hqle := (isQueryBounded_ringCTMemoRun e a H0 hp hprog).length_runWithAnswers_le
        (0 : ZMod q) (List.ofFn ans)
      set r := OracleComp.runWithAnswers (0 : ZMod q)
        ((OracleComp.interpret (ringCTMemoHandler e a H0 hp) prog).run []) (List.ofFn ans)
      have hsp := slice_succ_all_point g h e extractTx sideCond a H0 hp (r.1, r.2.length) hnd
        (by simpa only [List.length_nil, zero_add] using hlen) hqle
      rw [PMF.bind_apply, tsum_fintype] at hsp
      rw [tsum_fintype]
      dsimp only [ringCTMemoRun]
      convert hsp using 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp only [r]
        congr 3
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [r, zero_add]
        congr 3
    · have h0 : memo p = 0 := not_not.mp fun hnz => hp_mem ((PMF.mem_support_iff _ _).mpr hnz)
      simp [h0]
  refine (le_trans ?_ (add_le_add le_rfl hall_le))
  simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
  refine tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le
  simp only
  refine tsum_le_tsum fun hc => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hA : sideCond p.1.1 = true ∧
      mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a
        (extractTx p.1.1).1 (extractTx p.1.1).2 = true
  · by_cases hE : ∃ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∉
        p.1.2.map Prod.fst
    · simp only [PMF.pure_apply, hA, hE, true_and, and_self, decide_true, ite_true]
      exact le_self_add
    · have hAll : ∀ i : Fin n, ringCTStepCtx g h hp hc (extractTx p.1.1).1 (extractTx p.1.1).2 i ∈
          p.1.2.map Prod.fst := fun i => by by_contra hi; exact hE ⟨i, hi⟩
      simp only [PMF.pure_apply, hA, hAll, true_and, and_self, decide_true, ite_true]
      simp
  · simp only [PMF.pure_apply, show ¬ (sideCond p.1.1 = true ∧
      mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a
        (extractTx p.1.1).1 (extractTx p.1.1).2 = true) from hA,
      decide_false, Bool.true_eq_false, ite_false]
    simp

/-- Fixed-slice `T = t + 1` forking bound for salted RingCT verification. -/
public theorem bfrom_ringCT_slice_succ [Fact q.Prime]
    [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool)
    (hpk : ∀ o, sideCond o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1)) :
    (((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      (OracleComp.interpret (fun d => PMF.pure (combineSlice e a H0 hp hc d)) prog).map fun o =>
        decide (sideCond o = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a (extractTx o).1 (extractTx o).2 = true))
      true).toReal ≤
    ((n * (t + 1 + n) : ℕ) : ℝ) / (q : ℝ) +
      ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ) +
        √(((t + 1 : ℕ) : ℝ) *
          (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
            ((Probability.Forking.fork (PMF.pure ())
              (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
                (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀.val a H0 hp prog)
                ())).map Option.isSome)) true).toReal)) := by
  let memo := (OracleComp.interpret OracleComp.countingUniform
    (ringCTMemoRun e a H0 hp prog)).run 0
  have hlaw := eval_memo_complete_eq e a H0 hp prog []
  rw [show RandomOracle.complete
      (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q))
      (RandomOracle.ofList []) = PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q) by
    rw [show RandomOracle.ofList ([] : List (RingCTChalInput G M q n k × ZMod q)) =
      fun _ => none from rfl, RandomOracle.complete_empty, Probability.PMF.pi_uniformOfFintype]]
    at hlaw
  have hlhs : ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      (OracleComp.interpret (fun d => PMF.pure (combineSlice e a H0 hp hc d)) prog).map fun o =>
        decide (sideCond o = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a (extractTx o).1 (extractTx o).2 = true))
      true =
      (memo.bind fun p =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
          (RandomOracle.ofList p.1.2)).bind fun hc =>
          PMF.pure (decide (sideCond p.1.1 = true ∧
            mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
              (hashToChal e (combineSlice e a H0 hp hc)) a
              (extractTx p.1.1).1 (extractTx p.1.1).2 = true))) true := by
    have hm := congrArg (fun μ => (μ.map fun (o, hc) =>
        decide (sideCond o = true ∧
          mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
            (hashToChal e (combineSlice e a H0 hp hc)) a
            (extractTx o).1 (extractTx o).2 = true)) true) hlaw.symm
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, memo, ringCTMemoRun] using hm
  have hunq := slice_succ_unq_le g h e extractTx sideCond hpk a H0 hp prog hprog
  have hsplit := slice_succ_split_le g h e extractTx sideCond a H0 hp prog hprog
  have hfork_sum := slice_succ_fork_sum_le g h e extractTx sideCond a H0 hp prog hprog
  rw [hlhs]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _⟩)
    (hsplit.trans (add_le_add hunq le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _),
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
  exact hreal.trans (add_le_add le_rfl hfork_sum)

end ForkSlice

end Cslib.Crypto.AIROM.SaltedRingCT
