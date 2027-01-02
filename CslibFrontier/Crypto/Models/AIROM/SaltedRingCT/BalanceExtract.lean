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
successful fork of `ringCTForkProg` (`Internal.extract_step_of_fork`). Consumed by
`BalanceFork.lean`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT.Internal

section ForkExtract

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

private theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : ℕ} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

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
  cases hf0 : ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) with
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
      obtain ⟨hsalt, _, hwalk⟩ := hcond
      have hkp : k1 = p := Option.some.inj hp'
      exact ⟨hsalt, hwalk, rfl, by simp [hk.1], by rw [← hk.1, hkp]; exact hple⟩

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
  have h1 : (1 : Fin n).val = 1 % n := Fin.val_one' n
  by_cases hlast : i₀.val + 1 = n
  · have h0 : (i₀ + 1).val = 0 := by
      rw [Fin.val_add, h1]
      have hmod : (i₀.val + 1 % n) % n = (i₀.val + 1) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod, hlast, Nat.mod_self]
    rw [h0, hlast, hw]
    rfl
  · have hn1 : 1 < n := by omega
    have hlt : (i₀ + 1).val = i₀.val + 1 := by
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt (by omega)]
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
    have := lt_of_getElem?_eq_some hy
    omega
  have hnewj := hnew j.val hj_lt
  simp only [zero_add, hy] at hnewj
  have hy_eq : y = ans j := by
    have hgd : (List.ofFn ans).getD j.val 0 = ans j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]),
        Option.getD_some, List.getElem_ofFn]
    exact (Prod.mk.inj (Option.some.inj hnewj)).2.trans hgd
  rw [← walk_succ_eq_tbl g h a hp tbl tx σ i₀ hs hw, tblToHc, hlk, Option.getD_some, hy_eq]

private theorem fork_run_props [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] {β : Type} {T : ℕ} (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (i₀ : Fin n) (k₀ : ℕ) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (ans : Fin T → ZMod q) (j : Fin T)
    (idx : Option ℕ) (o : β) (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (qs : List (RingCTChalInput G M q n k))
    (hr : ((idx, o, tbl), qs) = OracleComp.runWithAnswers (0 : ZMod q)
      (ringCTForkProg g h e extractTx sideCond i₀ k₀ a H0 hp prog) (List.ofFn ans))
    (hpos : OracleComp.forkNamedPosition ((idx, o, tbl), qs) = some j.val) :
    let (tx, σ) := extractTx o
    sideCond o = true ∧ σ.salt = a ∧
      mlsagWalk g h (fun p => hp p.2) (fun p => tblToHc tbl p.2) a tx σ.keyImage σ.sKey σ.sBal
        0 σ.c0 n = σ.c0 ∧
      (tbl.map Prod.fst).Nodup ∧
      (∀ i (hi : i < qs.length), tbl[0 + i]? = some (qs[i], (List.ofFn ans).getD i 0)) ∧
      tbl.length = 0 + qs.length ∧
      ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ i₀) = some j.val ∧
      ringCTFindPos tbl (ringCTStepCtx g h hp (tblToHc tbl) tx σ (i₀ + 1)) = some k₀ ∧
      k₀ ≤ j.val := by
  have hrun := hr
  unfold ringCTForkProg at hrun
  rw [OracleComp.runWithAnswers_bind] at hrun
  rcases hrm : OracleComp.runWithAnswers (0 : ZMod q)
      (ringCTMemoRun e a H0 hp prog) (List.ofFn ans) with ⟨⟨o', tbl'⟩, qs'⟩
  rw [hrm] at hrun
  simp only [OracleComp.runWithAnswers_pure, List.append_nil, Prod.mk.injEq] at hrun
  obtain ⟨⟨hidx_eq, rfl, rfl⟩, rfl⟩ := hrun
  have hidx_some : idx = some j.val := hpos
  subst hidx_some
  have hsc : sideCond o = true := by
    by_contra hs
    rw [ite_eq_right hs] at hidx_eq
    simp at hidx_eq
  rw [ite_eq_left hsc] at hidx_eq
  obtain ⟨hsalt, hw, hfj, hfk, hk⟩ :=
    parse_ringCTForkIndex g h a hp tbl _ _ i₀ k₀ j.val hidx_eq.symm
  obtain ⟨hnd, _, hnew, hlen⟩ := ringCTMemo_table_props e a H0 hp prog [] (List.ofFn ans) (by simp)
  dsimp only [ringCTMemoRun] at hrm
  rw [hrm] at hnd hnew hlen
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
  rcases r1 with ⟨⟨idx1, o1, tbl1⟩, qs1⟩
  rcases r2 with ⟨⟨idx2, o2, tbl2⟩, qs2⟩
  obtain ⟨_, _, ans1, ans2, _, hne, hr1, hr2, hp1, hp2, htake, _, _, _⟩ :=
    OracleComp.mem_support_fork hfork
  obtain ⟨hs1, hsalt1, hw1, hnd1, hnew1, hlen1, hfj1, hfk1, hk_le⟩ :=
    fork_run_props g h e extractTx sideCond i₀ k₀ a H0 hp prog ans1 j idx1 o1 tbl1 qs1 hr1 hp1
  obtain ⟨hs2, hsalt2, hw2, hnd2, hnew2, hlen2, hfj2, hfk2, _⟩ :=
    fork_run_props g h e extractTx sideCond i₀ k₀ a H0 hp prog ans2 j idx2 o2 tbl2 qs2 hr2 hp2
  have hc1 := fork_entry_snd_eq g h a hp tbl1 qs1 ans1 _ _ i₀ j hsalt1 hw1 hnd1 hnew1 hlen1 hfj1
  have hc2 := fork_entry_snd_eq g h a hp tbl2 qs2 ans2 _ _ i₀ j hsalt2 hw2 hnd2 hnew2 hlen2 hfj2
  obtain ⟨_, hz1, _⟩ := ringCTMemo_lookup_eq_getElem hnd1 hfk1
  obtain ⟨_, hz2, _⟩ := ringCTMemo_lookup_eq_getElem hnd2 hfk2
  have hlt1 : k₀ < qs1.length := by
    have := lt_of_getElem?_eq_some hz1
    omega
  have hlt2 : k₀ < qs2.length := by
    have := lt_of_getElem?_eq_some hz2
    omega
  have h1 := hnew1 k₀ hlt1
  simp only [zero_add, hz1] at h1
  have h2 := hnew2 k₀ hlt2
  simp only [zero_add, hz2] at h2
  have htk := congrArg (·[k₀]?) htake
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at htk
  have hctx_eq :
      ringCTStepCtx g h hp (tblToHc tbl1) (extractTx o1).1 (extractTx o1).2 (i₀ + 1) =
      ringCTStepCtx g h hp (tblToHc tbl2) (extractTx o2).1 (extractTx o2).2 (i₀ + 1) :=
    (Prod.mk.inj (Option.some.inj h1)).1.trans
      ((Option.some.inj htk).trans (Prod.mk.inj (Option.some.inj h2)).1.symm)
  have htx_eq : (extractTx o1).1 = (extractTx o2).1 := congrArg RingCTChalInput.tx hctx_eq
  refine ⟨hs1, hs2, htx_eq, ?_, ?_, ?_⟩
  · rw [hc1, hc2]
    exact hne
  · simpa [ringCTStepCtx, hsalt1, hsalt2, htx_eq, hc1, hc2] using
      congrArg RingCTChalInput.lKey hctx_eq
  · simpa [ringCTStepCtx, hsalt1, hsalt2, htx_eq, hc1, hc2, balanceDiff] using
      congrArg RingCTChalInput.lBal hctx_eq

end ForkExtract

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
