/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceMemo
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceUnqueried
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Fixed-Slice Forking Bound for Salted RingCT

Proves the single-slice forking bounds (`Internal.bfrom_ringCT_slice_zero` and
`Internal.bfrom_ringCT_slice_succ`) for a fixed salt `a`, off-slice table `H0`, hash-to-point slice
`hp`, and fixed adversary coins. Consumed by `BalanceFork.lean`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT.Internal

open Cslib.Probability

section ForkSlice

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def sliceWin [DecidableEq Salt] [NeZero n] {β : Type} (g h : G)
    (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (o : β) : Bool :=
  let (tx, σ) := extractTx o
  decide (sideCond o = true ∧
    mlsagVerify g h (hashToPoint (combineSlice e a H0 hp hc))
      (hashToChal e (combineSlice e a H0 hp hc)) a tx σ = true)

private noncomputable def sliceUnq [DecidableEq Salt] [DecidableEq G] [DecidableEq M] [NeZero n]
    {β : Type}
    (g h : G) (e : G ≃ ZMod q) (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (o : β) (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (hc : RingCTChalInput G M q n k → ZMod q) : Bool :=
  let (tx, σ) := extractTx o
  decide (sliceWin g h e extractTx sideCond a H0 hp hc o = true ∧
    ∃ i : Fin n, ringCTStepCtx g h hp hc tx σ i ∉ tbl.map Prod.fst)

private def sliceValid [DecidableEq Salt] [DecidableEq G] [DecidableEq M] [NeZero n] {β : Type}
    (g h : G) (t : ℕ) (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (a : Salt) (hp : G → G) (idx : Fin n × Fin (t + 1))
    (o : β) (tbl : List (RingCTChalInput G M q n k × ZMod q)) (cnt : ℕ) : Bool :=
  let (tx, σ) := extractTx o
  (OracleComp.validIndex (t + 1) cnt
    (if sideCond o then ringCTForkIndex g h a hp tbl tx σ idx.1 idx.2.val else none)).isSome

private noncomputable def sliceForkProb [Fact q.Prime] [DecidableEq Salt]
    [DecidableEq G] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q) (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (idx : Fin n × Fin (t + 1)) : ℝ :=
  (((Probability.Forking.fork (PMF.pure ())
    (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
      (fun _ => ringCTForkProg g h e extractTx sideCond idx.1 idx.2.val a H0 hp prog)
      ())).map Option.isSome) true).toReal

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

private theorem mlsagWalk_congr_tbl [DecidableEq G] [DecidableEq M] [NeZero n] (g h : G)
    (a : Salt) (hp : G → G) (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (hc : RingCTChalInput G M q n k → ZMod q) (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n)
    (hsalt : σ.salt = a) (hagree : ∀ x ∈ tbl.map Prod.fst, hc x = tblToHc tbl x) :
    ∀ j ≤ n, (∀ i : Fin n, i.val < j → ringCTStepCtx g h hp hc tx σ i ∈ tbl.map Prod.fst) →
      mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) a tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 j =
        mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey
          σ.sBal 0 σ.c0 j
  | 0, _, _ => rfl
  | j + 1, hj, hall => by
    have hj' : j < n := Nat.lt_of_succ_le hj
    have ih := mlsagWalk_congr_tbl g h a hp tbl hc tx σ hsalt hagree j hj'.le
      fun i hi => hall i (by omega)
    have hfin : (⟨j, hj'⟩ : Fin n) = Fin.ofNat n j := Fin.ext (Nat.mod_eq_of_lt hj').symm
    have hm := hall ⟨j, hj'⟩ (Nat.lt_succ_self j)
    rw [hfin] at hm
    simp only [ringCTStepCtx, hsalt, Fin.val_ofNat, Nat.mod_eq_of_lt hj', ih] at hm
    simp only [mlsagWalk, mlsagStep, zero_add, ih]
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
      obtain ⟨⟨k', v'⟩, hkv, hk'⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlk (k', v') hkv)) hk'.symm
    simp [RandomOracle.ofList, hlk, hnot]
  | some v =>
    have hmem : x ∈ S := by
      obtain ⟨l1, l2, hl, _⟩ := List.lookup_eq_some_iff.mp hlk
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, v), by simp [hl], rfl⟩)
    simp [RandomOracle.ofList, hlk, hmem, tblToHc]

/-- Fixed-slice `T = 0` bound for salted RingCT verification. -/
public theorem bfrom_ringCT_slice_zero [Fact q.Prime]
    [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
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
  have hq0 : OracleComp.QueriesSatisfy (fun _ => False) prog := by
    classical
    simpa only [OracleComp.QueriesSatisfy, ite_false] using hprog
  have hconst (hc : RingCTChalInput G M q n k → ZMod q) :=
    OracleComp.QueriesSatisfy.interpret_congr hq0
      (handler := fun d => PMF.pure (combineSlice e a H0 hp hc d))
      (handler' := fun d => PMF.pure (combineSlice e a H0 hp hc0 d)) fun _ h => h.elim
  simp_rw [hconst, PMF.map]
  rw [PMF.bind_comm, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((n * n : ℕ) : ℝ) / q)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Probability.PMF.bind_apply_le_on_support _ fun o _ => ?_)
  by_cases ho : sideCond o = true
  · have hbd := prob_unqueried_le g h hp (extractTx o).1 (extractTx o).2 (hpk o ho) ∅ (fun _ => 0)
    have hO : (⟨∅, le_rfl, fun _ => (0 : ZMod q)⟩ :
        BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) 0).toPMF =
        PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q) := by
      simpa [uniformOracle] using
        BitFixingOracle.toPMF_empty_eq_uniformOracle
          (D := RingCTChalInput G M q n k) (R := ZMod q) (P := 0) (fun _ => 0)
    have hle : ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        PMF.pure (sliceWin g h e extractTx sideCond a H0 hp hc o)) true ≤
      ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).map
        (unqueriedEvent g h hp (extractTx o).1 (extractTx o).2 ∅ 0 n (zero_add n)
          (extractTx o).2.c0)) true := by
      simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
      refine tsum_le_tsum fun hc => ?_
      by_cases hwin : sliceWin g h e extractTx sideCond a H0 hp hc o = true
      · have hw0 := hwin
        simp only [sliceWin, mlsagVerify_combineSlice, decide_eq_true_eq] at hwin
        obtain ⟨_, hsalt, hw⟩ := hwin
        have hev : unqueriedEvent g h hp (extractTx o).1 (extractTx o).2 ∅ 0 n (zero_add n)
            (extractTx o).2.c0 hc = true :=
          decide_eq_true ⟨by simpa [hsalt] using hw, ⟨0, NeZero.pos n⟩, by simp⟩
        simp [hw0, hev]
      · simp [hwin]
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans ?_)
    simpa [hO, Finset.card_empty, zero_add] using hbd
  · simp [ho]

private theorem slice_succ_unq_le [Fact q.Prime] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (hpk : ∀ o, sideCond o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1)) :
    let memo := (OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp prog)).run 0
    (memo.bind fun ((o, tbl), _) =>
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList tbl)).bind fun hc =>
        PMF.pure (sliceUnq g h e extractTx sideCond a H0 hp o tbl hc)) true ≤
      ENNReal.ofReal (((n * (t + 1 + n) : ℕ) : ℝ) / (q : ℝ)) := by
  refine Probability.PMF.bind_apply_le_on_support _ fun ((o, tbl), cnt) hp_mem => ?_
  dsimp only
  rw [complete_ofList_eq_bitFixing tbl]
  by_cases ho : sideCond o = true
  · obtain ⟨_, hlen, hcnt⟩ := memo_support_props e a H0 hp prog hprog hp_mem
    let S := (tbl.map Prod.fst).toFinset
    have hScard : S.card ≤ t + 1 := (List.toFinset_card_le _).trans (by simpa [hlen] using hcnt)
    have hbd := (prob_unqueried_le g h hp (extractTx o).1 (extractTx o).2 (hpk o ho) S
      (tblToHc tbl)).trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left n (Nat.add_le_add_right hScard n)))
        (Nat.cast_nonneg q))
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_).trans hbd)
    simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    refine tsum_le_tsum fun hc => ?_
    by_cases hwin : sliceUnq g h e extractTx sideCond a H0 hp o tbl hc = true
    · obtain ⟨hsw, i, hi⟩ := of_decide_eq_true hwin
      simp only [sliceWin, mlsagVerify_combineSlice, decide_eq_true_eq] at hsw
      obtain ⟨_, hsalt, hw⟩ := hsw
      have hev : unqueriedEvent g h hp (extractTx o).1 (extractTx o).2 S 0 n (zero_add n)
          (extractTx o).2.c0 hc = true :=
        decide_eq_true ⟨by simpa [hsalt] using hw, ⟨i.val, i.isLt⟩, by
          simpa [S, List.mem_toFinset, ringCTStepCtx, unqStepCtx, hsalt, balanceDiff] using hi⟩
      simp [hwin, hev, S]
    · simp [hwin]
  · simp [sliceUnq, sliceWin, ho]

private theorem slice_succ_point_le [Fact q.Prime] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (o : β) (tbl : List (RingCTChalInput G M q n k × ZMod q)) (cnt : ℕ)
    (hlen : tbl.length = cnt) (hleT : cnt ≤ t + 1) :
    let comp := RandomOracle.complete
      (fun _ => PMF.uniformOfFintype (ZMod q)) (RandomOracle.ofList tbl)
    (comp.bind fun hc => PMF.pure (sliceWin g h e extractTx sideCond a H0 hp hc o)) true ≤
      (comp.bind fun hc => PMF.pure (sliceUnq g h e extractTx sideCond a H0 hp o tbl hc)) true +
      ∑ idx : Fin n × Fin (t + 1),
        (PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true := by
  intro comp
  rw [show comp = _ from complete_ofList_eq_bitFixing tbl]
  set μ := (⟨(tbl.map Prod.fst).toFinset, le_rfl, tblToHc tbl⟩ :
    BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) (tbl.map Prod.fst).toFinset.card).toPMF
  simp only [PMF.bind_apply]
  rw [show (∑ idx : Fin n × Fin (t + 1),
        (PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true) =
        ∑' hc, μ hc * ∑ idx : Fin n × Fin (t + 1),
          (PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true by
      rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul], ← tsum_add]
  refine tsum_le_tsum fun hc => ?_
  by_cases hhc : hc ∈ μ.support
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases hwin : sliceWin g h e extractTx sideCond a H0 hp hc o = true
    · by_cases hall : ∀ i : Fin n,
          ringCTStepCtx g h hp hc (extractTx o).1 (extractTx o).2 i ∈ tbl.map Prod.fst
      · simp only [sliceWin, mlsagVerify_combineSlice, decide_eq_true_eq] at hwin
        obtain ⟨hs, hsalt, hw⟩ := hwin
        set tx := (extractTx o).1
        set σ := (extractTx o).2
        have hagree : ∀ x ∈ tbl.map Prod.fst, hc x = tblToHc tbl x := fun x hx =>
          ((BitFixingOracle.mem_support_toPMF_iff _ hc).mp hhc) x (List.mem_toFinset.mpr hx)
        have hall' (i : Fin n) : ringCTStepCtx g h hp (tblToHc tbl) tx σ i ∈ tbl.map Prod.fst :=
          (by simp [ringCTStepCtx, hsalt, mlsagWalk_congr_tbl g h a hp tbl hc tx σ hsalt hagree
            i.val i.isLt.le fun m _ => hall m] :
            ringCTStepCtx g h hp (tblToHc tbl) tx σ i = ringCTStepCtx g h hp hc tx σ i).symm ▸
            hall i
        have hw' := (mlsagWalk_congr_tbl g h a hp tbl hc tx σ hsalt hagree n le_rfl
          fun m _ => hall m).symm.trans hw
        choose pos hpos using fun i : Fin n => exists_ringCTFindPos_of_mem (hall' i)
        obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image Finset.univ pos Finset.univ_nonempty
        have hlt (i : Fin n) : pos i < cnt := by
          obtain ⟨_, hy⟩ := getElem?_of_ringCTFindPos (hpos i)
          exact hlen ▸ (List.getElem?_eq_some_iff.mp hy).1
        let idx : Fin n × Fin (t + 1) :=
          (i₀, ⟨pos (i₀ + 1), Nat.lt_of_lt_of_le (hlt (i₀ + 1)) hleT⟩)
        have hfi : ringCTForkIndex g h a hp tbl tx σ i₀ (pos (i₀ + 1)) = some (pos i₀) := by
          unfold ringCTForkIndex
          dsimp only
          rw [ite_eq_left ⟨hsalt, hall', hw'⟩, hpos i₀, hpos (i₀ + 1)]
          exact ite_eq_left ⟨rfl, fun i => ⟨pos i, hpos i, himax i (Finset.mem_univ i)⟩⟩
        have hval : sliceValid g h t extractTx sideCond a hp idx o tbl cnt = true := by
          have hpos_le : pos i₀ ≤ t := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hlt i₀) hleT)
          simp [sliceValid, hs, tx, σ, idx, hfi, OracleComp.validIndex, hpos_le, hlt i₀]
        refine (PMF.coe_le_one _ true).trans (le_add_of_nonneg_of_le zero_le ?_)
        exact (by simp [hval] : (PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl
            cnt)) true = 1).symm.le.trans (Finset.single_le_sum
          (f := fun j => (PMF.pure (sliceValid g h t extractTx sideCond a hp j o tbl cnt)) true)
          (fun _ _ => zero_le) (Finset.mem_univ idx))
      · push Not at hall
        have h1 : sliceUnq g h e extractTx sideCond a H0 hp o tbl hc = true :=
          decide_eq_true ⟨hwin, hall⟩
        simp [hwin, h1]
    · simp [hwin]
  · simp [not_not.mp fun hnz => hhc ((PMF.mem_support_iff _ _).mpr hnz)]

private theorem slice_succ_fork_sum_le [Fact q.Prime] [DecidableEq Salt]
    [DecidableEq G] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (hprog : prog.IsQueryBounded (t + 1)) :
    let memo := (OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp prog)).run 0
    ∑ idx : Fin n × Fin (t + 1),
      ((memo.bind fun ((o, tbl), cnt) =>
        PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true).toReal ≤
      ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ) +
        √(((t + 1 : ℕ) : ℝ) *
          (((PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
            ((Probability.Forking.fork (PMF.pure ())
              (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
                (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀.val a H0 hp prog)
                ())).map Option.isSome)) true).toReal)) := by
  intro memo
  let frk := sliceForkProb (t := t) g h e extractTx sideCond a H0 hp prog
  have hpt (idx : Fin n × Fin (t + 1)) :=
    OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.pure ())
      (fun _ => ringCTForkProg g h e extractTx sideCond idx.1 idx.2.val a H0 hp prog)
      (0 : ZMod q) (fun _ => isQueryBounded_ringCTForkProg g h e extractTx sideCond
        idx.1 idx.2.val a H0 hp hprog)
      (p := (memo.bind fun ((o, tbl), cnt) =>
        PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true)
      (ε := 0) (by simp)
      (by simp [memo, ringCTForkProg, ringCTMemoRun, PMF.bind_map, sliceValid,
        OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput])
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
    exact congrArg _ (Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl)
  have hcs : ∑ idx : Fin n × Fin (t + 1), √(((t + 1 : ℕ) : ℝ) * frk idx) ≤
      ((n * (t + 1) : ℕ) : ℝ) * √(((t + 1 : ℕ) : ℝ) *
        (((n * (t + 1) : ℕ) : ℝ)⁻¹ * ∑ idx, frk idx)) := by
    have hsq : ∑ idx : Fin n × Fin (t + 1), (√(((t + 1 : ℕ) : ℝ) * frk idx)) ^ 2 =
        ((t + 1 : ℕ) : ℝ) * ∑ idx, frk idx :=
      (Finset.sum_congr rfl fun _ _ => Real.sq_sqrt
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)).trans (Finset.mul_sum ..).symm
    have hle := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun idx : Fin n × Fin (t + 1) => √(((t + 1 : ℕ) : ℝ) * frk idx))
    rw [Finset.card_univ, hcard, hsq] at hle
    have hcpos : ((n * (t + 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (NeZero.ne n) (Nat.succ_ne_zero t)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ ((t + 1 : ℕ) : ℝ) *
      (((n * (t + 1) : ℕ) : ℝ)⁻¹ * ∑ idx, frk idx) from mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)))]
    exact hle.trans_eq (by field_simp [hcpos])
  calc ∑ idx : Fin n × Fin (t + 1), _
      ≤ ∑ idx, (((t + 1 : ℕ) : ℝ) / (q : ℝ) + √(((t + 1 : ℕ) : ℝ) * frk idx)) :=
        Finset.sum_le_sum fun idx _ => by simpa [frk, sliceForkProb, ZMod.card] using hpt idx
    _ = ((n * (t + 1) : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) / (q : ℝ)) +
          ∑ idx, √(((t + 1 : ℕ) : ℝ) * frk idx) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ _ := by
        rw [hcard] at havg
        rw [havg, mul_add ((n * (t + 1) : ℕ) : ℝ)]
        exact add_le_add le_rfl hcs

/-- Fixed-slice `T = t + 1` forking bound for salted RingCT verification. -/
public theorem bfrom_ringCT_slice_succ [Fact q.Prime]
    [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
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
        sliceWin g h e extractTx sideCond a H0 hp hc o) true =
      (memo.bind fun ((o, tbl), _) =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
          (RandomOracle.ofList tbl)).bind fun hc =>
          PMF.pure (sliceWin g h e extractTx sideCond a H0 hp hc o)) true := by
    have hm := congrArg (fun μ => (μ.map fun (o, hc) =>
        sliceWin g h e extractTx sideCond a H0 hp hc o) true) hlaw.symm
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, memo, ringCTMemoRun] using hm
  have hsplit : (memo.bind fun ((o, tbl), _) =>
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList tbl)).bind fun hc =>
        PMF.pure (sliceWin g h e extractTx sideCond a H0 hp hc o)) true ≤
      (memo.bind fun ((o, tbl), _) =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
          (RandomOracle.ofList tbl)).bind fun hc =>
          PMF.pure (sliceUnq g h e extractTx sideCond a H0 hp o tbl hc)) true +
      ∑ idx : Fin n × Fin (t + 1),
        (memo.bind fun ((o, tbl), cnt) =>
          PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true := by
    simp only [PMF.bind_apply]
    rw [show (∑ idx : Fin n × Fin (t + 1), _) = ∑' idx : Fin n × Fin (t + 1), _ from
        (tsum_fintype _).symm, tsum_comm, ← tsum_add]
    refine tsum_le_tsum fun p => ?_
    by_cases hp_mem : p ∈ memo.support
    · rcases p with ⟨⟨o, tbl⟩, cnt⟩
      obtain ⟨_, hlen, hcnt⟩ := memo_support_props e a H0 hp prog hprog hp_mem
      rw [ENNReal.tsum_mul_left, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simpa only [PMF.bind_apply, tsum_fintype] using
        slice_succ_point_le g h e extractTx sideCond a H0 hp o tbl cnt hlen hcnt
    · have h0 : memo p = 0 := not_not.mp fun hnz => hp_mem ((PMF.mem_support_iff _ _).mpr hnz)
      simp [h0]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _⟩)
    (hsplit.trans
      (add_le_add (slice_succ_unq_le g h e extractTx sideCond hpk a H0 hp prog hprog) le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _),
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
  exact (congrArg ENNReal.toReal hlhs).le.trans
    (hreal.trans (add_le_add le_rfl (slice_succ_fork_sum_le g h e extractTx sideCond a H0 hp prog
      hprog)))

end ForkSlice

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
