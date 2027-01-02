/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceMemo

/-!
# Fork Extraction for Salted RingCT

Extracts matching transactions, distinct step challenges, and colliding row commitments from a
successful fork of `ringCTForkProg` (`extract_step_of_fork`). Consumed by `BalanceFork.lean`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section ForkExtract

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem parse_ringCTForkIndex [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] (g h : G) (a : Salt) (hp : G → G)
    (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (i₀ : Fin n) (k₀ j : ℕ)
    (hi : ringCTForkIndex g h a hp tbl tx σ i₀ k₀ = some j) :
    σ.salt = a ∧
      mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey σ.sBal 0
        σ.c0 n = σ.c0 ∧
      ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) = some j ∧
      ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ (i₀ + 1)) = some k₀ ∧
      k₀ ≤ j := by
  unfold ringCTForkIndex at hi
  dsimp only at hi
  split_ifs at hi with hcond
  · cases hf0 : ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) with
    | none => simp [hf0] at hi
    | some j' =>
      cases hf1 : ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ (i₀ + 1)) with
      | none => simp [hf0, hf1] at hi
      | some k1 =>
        simp only [hf0, hf1] at hi
        split_ifs at hi with hk
        have hj' : j' = j := Option.some.inj hi
        subst hj'
        obtain ⟨p, hp', hple⟩ := hk.2 (i₀ + 1)
        rw [hf1] at hp'
        exact ⟨hcond.1, hcond.2.2, rfl, by simp [hk.1], by
          have := (Option.some.inj hp').symm
          subst this
          exact hk.1 ▸ hple⟩

private theorem walk_succ_eq_tbl [DecidableEq G] [DecidableEq M]
    [NeZero n] (g h : G) (a : Salt) (hp : G → G)
    (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (i₀ : Fin n) (hs : σ.salt = a)
    (hw : mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey
      σ.sBal 0 σ.c0 n = σ.c0) :
    tblToHc tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) =
      mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey
        σ.sBal 0 σ.c0 (i₀ + 1).val := by
  have hsucc : mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage
      σ.sKey σ.sBal 0 σ.c0 (i₀.val + 1) =
      tblToHc tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) := by
    simp [mlsagWalk, mlsagStep, ringCTStepCtx, hs]
  rw [← hsucc]
  by_cases hlast : i₀.val + 1 = n
  · have h0 : (i₀ + 1).val = 0 := by
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        have hi : i₀.val = m := by omega
        have : i₀ + 1 = 0 := Fin.ext (by
          simp only [Fin.val_add, Fin.val_one', Fin.val_zero, hi]
          cases m with
          | zero => simp
          | succ m' =>
            rw [Nat.mod_eq_of_lt (show 1 < m' + 2 by omega), Nat.mod_self])
        simp [this]
    rw [h0, hlast, hw]; rfl
  · have hlt : (i₀ + 1).val = i₀.val + 1 := by
      rw [Fin.val_add, Fin.val_one']
      cases n with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        cases m with
        | zero => omega
        | succ m' =>
          rw [Nat.mod_eq_of_lt (by omega : 1 < m' + 2), Nat.mod_eq_of_lt (by omega)]
    rw [hlt]

private theorem fork_entry_snd_eq [DecidableEq G] [DecidableEq M]
    [NeZero n] {T : ℕ} (g h : G) (a : Salt) (hp : G → G)
    (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (qs : List (RingCTChalInput G M q n k)) (ans : Fin T → ZMod q)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (i₀ : Fin n) (j : Fin T)
    (hs : σ.salt = a)
    (hw : mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey
      σ.sBal 0 σ.c0 n = σ.c0)
    (hnd : (tbl.map Prod.fst).Nodup)
    (hnew : ∀ i (hi : i < qs.length), tbl[0 + i]? = some (qs[i], (List.ofFn ans).getD i 0))
    (hlen : tbl.length = 0 + qs.length)
    (hfj : ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) = some j.val) :
    mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey σ.sBal 0
      σ.c0 (i₀ + 1).val = ans j := by
  obtain ⟨y, hy, hlk⟩ := ringCTMemo_lookup_eq_getElem hnd hfj
  have hj_lt : j.val < qs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hy; simp at hy
  have hnewj := hnew j.val hj_lt
  simp only [zero_add, hy] at hnewj
  have hy_eq : y = ans j := by
    have hsnd := (Prod.mk.inj (Option.some.inj hnewj)).2
    have hgd : (List.ofFn ans).getD j.val 0 = ans j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]),
        Option.getD_some, List.getElem_ofFn]
    exact hsnd.trans hgd
  rw [← walk_succ_eq_tbl g h a hp tbl tx σ i₀ hs hw, tblToHc, hlk, Option.getD_some, hy_eq]

private theorem fork_run_props [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] {β : Type} {T : ℕ} (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (i₀ : Fin n) (k₀ : ℕ) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (ans : Fin T → ZMod q) (j : Fin T)
    (r : (Option ℕ × (β × List (RingCTChalInput G M q n k × ZMod q))) ×
      List (RingCTChalInput G M q n k))
    (hr : r = OracleComp.runWithAnswers (0 : ZMod q)
      (ringCTForkProg g h e extractTx sideCond i₀ k₀ a H0 hp prog) (List.ofFn ans))
    (hpos : OracleComp.forkNamedPosition r = some j.val) :
    sideCond r.1.2.1 = true ∧
      (extractTx r.1.2.1).2.salt = a ∧
      mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc r.1.2.2 p.2) a
        (extractTx r.1.2.1).1 (extractTx r.1.2.1).2.keyImage
        (extractTx r.1.2.1).2.sKey (extractTx r.1.2.1).2.sBal 0 (extractTx r.1.2.1).2.c0 n =
        (extractTx r.1.2.1).2.c0 ∧
      (r.1.2.2.map Prod.fst).Nodup ∧
      (∀ i (hi : i < r.2.length), r.1.2.2[0 + i]? = some (r.2[i], (List.ofFn ans).getD i 0)) ∧
      r.1.2.2.length = 0 + r.2.length ∧
      ringCTFindPos r.1.2.2 (ringCTStepCtx g h hp (tblToHc r.1.2.2)
        (extractTx r.1.2.1).1 (extractTx r.1.2.1).2 i₀) = some j.val ∧
      ringCTFindPos r.1.2.2 (ringCTStepCtx g h hp (tblToHc r.1.2.2)
        (extractTx r.1.2.1).1 (extractTx r.1.2.1).2 (i₀ + 1)) = some k₀ ∧
      k₀ ≤ j.val := by
  have hrun : r =
      let rm := OracleComp.runWithAnswers (0 : ZMod q)
        (ringCTMemoRun e a H0 hp prog) (List.ofFn ans)
      let p := extractTx rm.1.1
      ((if sideCond rm.1.1 then ringCTForkIndex g h a hp rm.1.2 p.1 p.2 i₀ k₀ else none, rm.1),
        rm.2) := by
    rw [hr]
    unfold ringCTForkProg
    rw [OracleComp.runWithAnswers_bind]
    simp
  have hsc : sideCond r.1.2.1 = true := by
    rw [hrun] at hpos ⊢
    dsimp only [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput] at hpos ⊢
    by_contra hs
    simp [hs] at hpos
  have hidx : ringCTForkIndex g h a hp r.1.2.2 (extractTx r.1.2.1).1 (extractTx r.1.2.1).2
      i₀ k₀ = some j.val := by
    rw [hrun] at hpos ⊢
    simpa [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
      show sideCond (OracleComp.runWithAnswers 0 (ringCTMemoRun e a H0 hp prog)
        (List.ofFn ans)).1.1 = true by simpa [hrun] using hsc] using hpos
  obtain ⟨hsalt, hw, hfj, hfk, hk⟩ := parse_ringCTForkIndex g h a hp _ _ _ i₀ k₀ j.val hidx
  obtain ⟨hnd, _, hnew, hlen⟩ := ringCTMemo_table_props e a H0 hp prog [] (List.ofFn ans) (by simp)
  have htbl : r.1.2.2 = (OracleComp.runWithAnswers 0 (ringCTMemoRun e a H0 hp prog)
      (List.ofFn ans)).1.2 := by rw [hrun]
  have hq : r.2 = (OracleComp.runWithAnswers 0 (ringCTMemoRun e a H0 hp prog)
      (List.ofFn ans)).2 := by rw [hrun]
  dsimp only [ringCTMemoRun] at htbl hq
  rw [← htbl] at hnd hnew hlen
  rw [← hq] at hnew hlen
  exact ⟨hsc, hsalt, hw, hnd, hnew, hlen, hfj, hfk, hk⟩

/-- Extract matching transaction, distinct step challenges, and colliding row commitments from a
successful fork of `ringCTForkProg`. -/
public theorem extract_step_of_fork [Fact q.Prime] [DecidableEq Salt] [DecidableEq G]
    [DecidableEq M] [NeZero n] {β : Type} {T : ℕ} (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (i₀ : Fin n) (k₀ : ℕ) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    {j : Fin T} {r1 r2 : (Option ℕ × (β × List (RingCTChalInput G M q n k × ZMod q))) ×
      List (RingCTChalInput G M q n k)}
    (hfork : some (j, r1, r2) ∈ (Probability.Forking.fork (PMF.pure ())
      (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) T
        (fun _ => ringCTForkProg g h e extractTx sideCond i₀ k₀ a H0 hp prog) ())).support) :
    let ((_, o1, tbl1), _) := r1
    let ((_, o2, tbl2), _) := r2
    let (tx1, σ1) := extractTx o1
    let (tx2, σ2) := extractTx o2
    let c1 := mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl1 p.2)
      a tx1 σ1.keyImage σ1.sKey σ1.sBal 0 σ1.c0 (i₀ + 1).val
    let c2 := mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl2 p.2)
      a tx2 σ2.keyImage σ2.sKey σ2.sBal 0 σ2.c0 (i₀ + 1).val
    sideCond o1 = true ∧ sideCond o2 = true ∧
      tx1 = tx2 ∧ c1 ≠ c2 ∧
      σ1.sKey (i₀ + 1) • g + c1 • (tx1.ring (i₀ + 1)).pk =
        σ2.sKey (i₀ + 1) • g + c2 • (tx1.ring (i₀ + 1)).pk ∧
      σ1.sBal (i₀ + 1) • h + c1 • balanceDiff g tx1 (i₀ + 1) =
        σ2.sBal (i₀ + 1) • h + c2 • balanceDiff g tx1 (i₀ + 1) := by
  obtain ⟨_, _, ans1, ans2, _, hne, hr1, hr2, hp1, hp2, htake, _, _, _⟩ :=
    OracleComp.mem_support_fork hfork
  obtain ⟨hs1, hsalt1, hw1, hnd1, hnew1, hlen1, hfj1, hfk1, hk_le⟩ :=
    fork_run_props g h e extractTx sideCond i₀ k₀ a H0 hp prog ans1 j r1 hr1 hp1
  obtain ⟨hs2, hsalt2, hw2, hnd2, hnew2, hlen2, hfj2, hfk2, _⟩ :=
    fork_run_props g h e extractTx sideCond i₀ k₀ a H0 hp prog ans2 j r2 hr2 hp2
  have hc1 := fork_entry_snd_eq g h a hp _ _ ans1 _ _ i₀ j hsalt1 hw1 hnd1 hnew1 hlen1 hfj1
  have hc2 := fork_entry_snd_eq g h a hp _ _ ans2 _ _ i₀ j hsalt2 hw2 hnd2 hnew2 hlen2 hfj2
  obtain ⟨_, hz1, _⟩ := ringCTMemo_lookup_eq_getElem hnd1 hfk1
  obtain ⟨_, hz2, _⟩ := ringCTMemo_lookup_eq_getElem hnd2 hfk2
  have hlt1 : k₀ < r1.2.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hz1; simp at hz1
  have hlt2 : k₀ < r2.2.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hz2; simp at hz2
  have h1 := hnew1 k₀ hlt1; simp only [zero_add, hz1] at h1
  have h2 := hnew2 k₀ hlt2; simp only [zero_add, hz2] at h2
  have htk := congrArg (·[k₀]?) htake
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at htk
  have hctx_eq : ringCTStepCtx g h hp (tblToHc r1.1.2.2) (extractTx r1.1.2.1).1
      (extractTx r1.1.2.1).2 (i₀ + 1) =
      ringCTStepCtx g h hp (tblToHc r2.1.2.2) (extractTx r2.1.2.1).1
        (extractTx r2.1.2.1).2 (i₀ + 1) :=
    (Prod.mk.inj (Option.some.inj h1)).1.trans
      ((Option.some.inj htk).trans (Prod.mk.inj (Option.some.inj h2)).1.symm)
  have htx_eq : (extractTx r1.1.2.1).1 = (extractTx r2.1.2.1).1 :=
    congrArg RingCTChalInput.tx hctx_eq
  refine ⟨hs1, hs2, htx_eq, by rw [hc1, hc2]; exact hne, ?_, ?_⟩
  · simpa [ringCTStepCtx, hsalt1, hsalt2, htx_eq, hc1, hc2] using
      congrArg RingCTChalInput.lKey hctx_eq
  · simpa [ringCTStepCtx, hsalt1, hsalt2, htx_eq, hc1, hc2, balanceDiff] using
      congrArg RingCTChalInput.lBal hctx_eq

end ForkExtract

end Cslib.Crypto.AIROM.SaltedRingCT
