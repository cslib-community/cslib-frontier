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
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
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

private theorem slice_unq_apply_le [Fact q.Prime] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] [NeZero n] {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (hpk : ∀ o, sideCond o = true → ∀ i, ((extractTx o).1.ring i).pk ≠ 0)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (o : β) (S : Finset (RingCTChalInput G M q n k)) (vals : RingCTChalInput G M q n k → ZMod q)
    (E : (RingCTChalInput G M q n k → ZMod q) → Bool)
    (hE : ∀ hc, E hc = true → sliceWin g h e extractTx sideCond a H0 hp hc o = true ∧
      ∃ i : Fin n, unqStepCtx g h hp (extractTx o).1 (extractTx o).2 i
        (mlsagWalk g h (fun p => hp p.2) (fun p => hc p.2) (extractTx o).2.salt
          (extractTx o).1 (extractTx o).2.keyImage (extractTx o).2.sKey (extractTx o).2.sBal
          0 (extractTx o).2.c0 i.val) ∉ S)
    {Mbound : ℕ} (hS : S.card ≤ Mbound) :
    ((⟨S, le_rfl, vals⟩ : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card).toPMF.map
      E) true ≤ ENNReal.ofReal (((n * (Mbound + n) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases ho : sideCond o = true
  · have hbd := (prob_unqueried_le g h hp (extractTx o).1 (extractTx o).2 (hpk o ho) S vals).trans
      (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left n (Nat.add_le_add_right hS n)))
        (Nat.cast_nonneg q))
    have hle := Probability.PMF.map_true_mono
      (⟨S, le_rfl, vals⟩ : BitFixingOracle (RingCTChalInput G M q n k) (ZMod q) S.card).toPMF
      (E := E)
      (F := unqueriedEvent g h hp (extractTx o).1 (extractTx o).2 S 0 n (zero_add n)
        (extractTx o).2.c0) fun hc _ hEc => by
      obtain ⟨hsw, i, hi⟩ := hE hc hEc
      simp only [sliceWin, mlsagVerify_combineSlice, decide_eq_true_eq] at hsw
      exact decide_eq_true ⟨by simpa [hsw.2.1] using hsw.2.2, ⟨i.val, i.isLt⟩, by simpa using hi⟩
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans hbd)
  · have h0 : ∀ hc, E hc = false := fun hc => Bool.eq_false_iff.mpr fun ht => by
      have hsw := (hE hc ht).1
      simp [sliceWin, ho] at hsw
    simp [PMF.map_apply, h0]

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
  have hq0 : OracleComp.QueriesSatisfy (fun _ => False) prog := by
    classical
    simpa only [OracleComp.QueriesSatisfy, ite_false] using hprog
  have hconst (hc : RingCTChalInput G M q n k → ZMod q) :=
    OracleComp.QueriesSatisfy.interpret_congr hq0
      (handler := fun d => PMF.pure (combineSlice e a H0 hp hc d))
      (handler' := fun d => PMF.pure (combineSlice e a H0 hp (fun _ => 0) d)) fun _ h => h.elim
  simp_rw [hconst, PMF.map]
  rw [PMF.bind_comm, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((n * n : ℕ) : ℝ) / q)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Probability.PMF.bind_apply_le_on_support _ fun o _ => ?_)
  have hO : (⟨∅, le_rfl, fun _ => (0 : ZMod q)⟩ :
      BitFixingOracle (RingCTChalInput G M q n k) (ZMod q)
        (∅ : Finset (RingCTChalInput G M q n k)).card).toPMF =
      PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q) := by
    simpa [uniformOracle] using
      BitFixingOracle.toPMF_empty_eq_uniformOracle
        (D := RingCTChalInput G M q n k) (R := ZMod q) (P := 0) (fun _ => 0)
  have h0_eq := slice_unq_apply_le g h e extractTx sideCond hpk a H0 hp o ∅ (fun _ => 0)
    (fun hc => sliceWin g h e extractTx sideCond a H0 hp hc o)
    (fun hc hwin => ⟨hwin, ⟨0, NeZero.pos n⟩, by simp⟩) (le_refl 0)
  rw [hO] at h0_eq
  simpa only [PMF.map, sliceWin, Function.comp_def, zero_add] using h0_eq

private theorem slice_succ_point_le [DecidableEq Salt]
    [DecidableEq G] [DecidableEq M] [NeZero n] {t : ℕ} {β : Type}
    (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n) (sideCond : β → Bool)
    (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (o : β) (tbl : List (RingCTChalInput G M q n k × ZMod q)) (cnt : ℕ)
    (hlen : tbl.length = cnt) (hleT : cnt ≤ t + 1)
    {hc : RingCTChalInput G M q n k → ZMod q}
    (hagree : ∀ x ∈ tbl.map Prod.fst, hc x = tblToHc tbl x)
    (hwin : sliceWin g h e extractTx sideCond a H0 hp hc o = true) :
    sliceUnq g h e extractTx sideCond a H0 hp o tbl hc = true ∨
      ∃ idx : Fin n × Fin (t + 1),
        sliceValid g h t extractTx sideCond a hp idx o tbl cnt = true := by
  by_cases hall : ∀ i : Fin n,
      ringCTStepCtx g h hp hc (extractTx o).1 (extractTx o).2 i ∈ tbl.map Prod.fst
  · right
    simp only [sliceWin, mlsagVerify_combineSlice, decide_eq_true_eq] at hwin
    obtain ⟨hs, hsalt, hw⟩ := hwin
    have hall' (i : Fin n) :
        ringCTStepCtx g h hp (tblToHc tbl) (extractTx o).1 (extractTx o).2 i ∈ tbl.map Prod.fst :=
      (by simp [ringCTStepCtx, hsalt, mlsagWalk_congr_tbl g h a hp tbl hc _ _ hsalt hagree
        i.val i.isLt.le fun m _ => hall m] :
        ringCTStepCtx g h hp (tblToHc tbl) (extractTx o).1 (extractTx o).2 i =
          ringCTStepCtx g h hp hc (extractTx o).1 (extractTx o).2 i).symm ▸ hall i
    have hw' := (mlsagWalk_congr_tbl g h a hp tbl hc _ _ hsalt hagree n le_rfl
      fun m _ => hall m).symm.trans hw
    choose pos hpos using fun i : Fin n => exists_ringCTFindPos_of_mem (hall' i)
    obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image Finset.univ pos Finset.univ_nonempty
    have hlt (i : Fin n) : pos i < cnt :=
      hlen ▸ (List.getElem?_eq_some_iff.mp (getElem?_of_ringCTFindPos (hpos i)).choose_spec).1
    refine ⟨(i₀, ⟨pos (i₀ + 1), Nat.lt_of_lt_of_le (hlt (i₀ + 1)) hleT⟩), ?_⟩
    have hpos_le : pos i₀ ≤ t := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hlt i₀) hleT)
    have hlt0 : pos i₀ < cnt := hlt i₀
    simp only [sliceValid, hs, ringCTForkIndex, hsalt, hall', hw', hpos i₀, hpos (i₀ + 1),
      ↓reduceIte, OracleComp.validIndex, true_and, and_true, forall_const]
    rw [ite_eq_left fun i => ⟨pos i, hpos i, himax i (Finset.mem_univ i)⟩]
    simp [hpos_le, hlt0]
  · exact Or.inl (decide_eq_true ⟨hwin, by simpa only [not_forall] using hall⟩)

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
  have havg := Probability.PMF.bind_apply_toReal_le_add_sqrt
    (PMF.uniformOfFintype (Fin n × Fin (t + 1)))
    (fun idx => memo.bind fun ((o, tbl), cnt) =>
      PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt))
    (fun idx => (Probability.Forking.fork (PMF.pure ())
      (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1)
        (fun _ => ringCTForkProg g h e extractTx sideCond idx.1 idx.2.val a H0 hp prog)
        ())).map Option.isSome)
    true true (c := ((t + 1 : ℕ) : ℝ) / (q : ℝ)) (k := ((t + 1 : ℕ) : ℝ))
    (Nat.cast_nonneg _) fun idx _ => by
      simpa only [ZMod.card, zero_add, ENNReal.toReal_zero, add_zero] using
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
  rw [PMF.bind_apply_toReal, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    show Fintype.card (Fin n × Fin (t + 1)) = n * (t + 1) by simp] at havg
  exact (div_le_iff₀' (by exact_mod_cast Nat.mul_pos (NeZero.pos n) (Nat.succ_pos t))).mp havg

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
  let memo := (OracleComp.interpret OracleComp.countingUniform (ringCTMemoRun e a H0 hp prog)).run 0
  let joint := memo.bind fun p =>
    (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
      (RandomOracle.ofList p.1.2)).map (p, ·)
  have hlaw := eval_memo_complete_eq e a H0 hp prog []
  rw [show RandomOracle.ofList ([] : List (RingCTChalInput G M q n k × ZMod q)) =
      fun _ => none from rfl,
    RandomOracle.complete_empty, Probability.PMF.pi_uniformOfFintype] at hlaw
  have hsplit := (Probability.PMF.map_true_le_add joint
    (E := fun p => sliceWin g h e extractTx sideCond a H0 hp p.2 p.1.1.1)
    (A := fun p => sliceUnq g h e extractTx sideCond a H0 hp p.1.1.1 p.1.1.2 p.2)
    (B := fun p => decide (∃ idx ∈ Finset.univ,
      sliceValid g h t extractTx sideCond a hp idx p.1.1.1 p.1.1.2 p.1.2 = true))
    fun ⟨⟨⟨o, tbl⟩, cnt⟩, hc⟩ hmem hwin => by
      obtain ⟨p, hp_mem, hhc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨hc', hhc', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hhc
      cases (Prod.mk.inj heq).1
      have hcomp := complete_ofList_eq_bitFixing tbl ▸ (Prod.mk.inj heq).2 ▸ hhc'
      obtain ⟨_, hlen, hcnt⟩ := memo_support_props e a H0 hp prog hprog hp_mem
      exact (slice_succ_point_le g h e extractTx sideCond a H0 hp o tbl cnt hlen hcnt
        (fun x hx => ((BitFixingOracle.mem_support_toPMF_iff _ hc).mp hcomp) x
          (List.mem_toFinset.mpr hx)) hwin).imp id
        fun ⟨idx, hi⟩ => by
          simp only [decide_eq_true_eq, Finset.mem_univ, true_and]
          exact ⟨idx, hi⟩).trans
    (add_le_add (b := ENNReal.ofReal (((n * (t + 1 + n) : ℕ) : ℝ) / (q : ℝ))) (by
        dsimp only [joint]
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine Probability.PMF.bind_apply_le_on_support memo fun ((o, tbl), cnt) hp_mem => ?_
        obtain ⟨_, hlen, hcnt⟩ := memo_support_props e a H0 hp prog hprog hp_mem
        simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def,
          complete_ofList_eq_bitFixing tbl] using
          slice_unq_apply_le g h e extractTx sideCond hpk a H0 hp o (tbl.map Prod.fst).toFinset
            (tblToHc tbl) (sliceUnq g h e extractTx sideCond a H0 hp o tbl)
            (fun hc hu => by
              obtain ⟨hsw, i, hi⟩ := of_decide_eq_true hu
              have hs := (of_decide_eq_true (by simpa [sliceWin, mlsagVerify_combineSlice]
                using hsw) : sideCond o = true ∧ _ ∧ _).2.1
              exact ⟨hsw, i, by simpa [ringCTStepCtx, unqStepCtx, hs, balanceDiff] using hi⟩)
            ((List.toFinset_card_le _).trans (by simpa [hlen] using hcnt)))
      (Probability.PMF.map_true_le_sum joint Finset.univ
        (F := fun idx p => sliceValid g h t extractTx sideCond a hp idx p.1.1.1 p.1.1.2 p.1.2)
        fun _ _ h => by simpa only [Finset.mem_univ, decide_eq_true_eq, true_and] using h))
  have hne : (∑ idx : Fin n × Fin (t + 1), (joint.map fun p =>
      sliceValid g h t extractTx sideCond a hp idx p.1.1.1 p.1.1.2 p.1.2) true) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne⟩) hsplit
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
  have hfeq : ∑ idx : Fin n × Fin (t + 1), ((joint.map fun p =>
      sliceValid g h t extractTx sideCond a hp idx p.1.1.1 p.1.1.2 p.1.2) true).toReal =
      ∑ idx : Fin n × Fin (t + 1), ((memo.bind fun ((o, tbl), cnt) =>
        PMF.pure (sliceValid g h t extractTx sideCond a hp idx o tbl cnt)) true).toReal :=
    Finset.sum_congr rfl fun idx _ => congrArg ENNReal.toReal <| by
      simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
        PMF.map_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
      exact tsum_congr fun p => by
        split_ifs
        · rw [PMF.tsum_coe, mul_one]
        · simp
  have hlhs := congrArg (fun μ => ((μ.map fun (o, hc) =>
      sliceWin g h e extractTx sideCond a H0 hp hc o) true).toReal) hlaw.symm
  rw [show ((joint.map fun p =>
      sliceWin g h e extractTx sideCond a H0 hp p.2 p.1.1.1) true).toReal =
      (((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        (OracleComp.interpret (fun d => PMF.pure (combineSlice e a H0 hp hc d)) prog).map fun o =>
          sliceWin g h e extractTx sideCond a H0 hp hc o) true).toReal by
    simpa [joint, memo, ringCTMemoRun, PMF.map_bind, PMF.map_comp,
      Function.comp_def] using hlhs.symm, hfeq] at hreal
  exact hreal.trans (add_le_add le_rfl
    (slice_succ_fork_sum_le g h e extractTx sideCond a H0 hp prog hprog))

end ForkSlice

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
