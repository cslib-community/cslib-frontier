/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster.Basic
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Backward and Forward Cluster-Extent Discovery (`findClusterProg`)

This module implements and certifies the cluster-extent discovery phase (`backLenProg`,
`fwdLenProg`, `findClusterProg`) that locates the maximal contiguous block of occupied slots
containing `q`, returning its start slot `o`, backward offset `a = backLen`, and total cluster
length `ℓ = clusterLen` packaged as a `ClusterExtent`.

## Main definitions

* `ClusterExtent`, `ClusterExtent.equiv`, `ClusterExtent.Bounds`: 3-word record `(o, a, ℓ)`
  describing the extent of a cluster around `q`, together with its `WordEncoding` and bounds
  structure.
* `findClusterProg`: `Memory.Prog ClusterExtent` locating the cluster containing `d.qVal`.

## Main results

* `realizes_findCluster`: width-independent `Realizes .exact` certificate for `findClusterProg`.
* `clientResult_findCluster_bounds`, `clientState_findCluster`: output bounds and read-only state
  preservation for `findClusterProg`.
* `validHistory_findCluster`, `memoryCost_findCluster_le`: memory admissibility and `ℓ + 2`
  memory-operation cost bound for `findClusterProg`.
* `clientResult_findCluster_mk`: exact semantic specification linking `findClusterProg` to
  `FilterInv.clusterStart`, `FilterInv.backLen`, and `FilterInv.clusterLen`.

## Implementation notes

* Both `backLenProg` and `fwdLenProg` iterate over a named 2-word loop state `LenScanState`
  (`cnt`, `rem`) and share the generic counting-loop lemmas `memoryCost_countWhile` and
  `clientResult_countWhile`.
* `ClusterExtent` and `ClusterExtent.Bounds` eliminate positional nested-pair projections across
  downstream scan and dispatch modules.
-/

public section

namespace Cslib.DataStructure.ApproximateMembership.QuotientFilter

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.StateTransitionSpec
  (clientResult_bind clientState_bind clientResult_pure clientState_pure)
open Cslib.DataStructure.Dictionary.WordRAM.LinearProbing

attribute [local simp] Cslib.WordRAM.Realization.memoryCost_bind'
attribute [local simp] Cslib.DataStructure.StateTransitionSpec.clientResult_pure
attribute [local valid_prog] validHistory_readFull

/-! ## Section 1: Loop state (`LenScanState`) -/

/-- Loop state `(cnt, rem)` for the bounded backward and forward `isFull` scans. -/
@[ext] private structure LenScanState where
  /-- Number of consecutive full slots counted so far. -/
  cnt : ℕ
  /-- Remaining step budget (`0` signals loop termination). -/
  rem : ℕ

private def LenScanState.equiv : LenScanState ≃ ℕ × ℕ where
  toFun st := (st.cnt, st.rem)
  invFun := fun (cnt, rem) => ⟨cnt, rem⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : WordEncoding LenScanState := .ofEquiv LenScanState.equiv

/-! ## Section 2: Backward and forward scan programs and realization -/

/-- One step of backward cluster scan: reads `isFull` at `(q + 2^b - (cnt + 1)) &&& (2^b - 1)`
and updates `⟨cnt, rem⟩` to `⟨cnt, 0⟩` if empty or `⟨cnt + 1, rem - 1⟩` if full. -/
private def backLenStep (x : ClusterInput × LenScanState) : Memory.Prog LenScanState := do
  let rawIdx ← pure (x.1.qVal + x.1.slotCap - (x.2.cnt + 1))
  let f' ← readBitProg (bitCfg x.1.fullBase x.1, rawIdx)
  if f' = 0 then pure ⟨x.2.cnt, 0⟩ else pure ⟨x.2.cnt + 1, x.2.rem - 1⟩

private theorem backLenStep_eq (x : ClusterInput × LenScanState) :
    backLenStep x =
      readBitProg (bitCfg x.1.fullBase x.1, x.1.qVal + x.1.slotCap - (x.2.cnt + 1)) >>=
        fun f' => if f' = 0 then pure ⟨x.2.cnt, 0⟩ else pure ⟨x.2.cnt + 1, x.2.rem - 1⟩ :=
  rfl

private theorem clientResult_backLenStep (t : Memory.State) (x : ClusterInput × LenScanState) :
    (Memory.spec 0).clientResult t (backLenStep x) =
      if (Memory.spec 0).clientResult t
          (readBitProg (bitCfg x.1.fullBase x.1, x.1.qVal + x.1.slotCap - (x.2.cnt + 1))) = 0
      then ⟨x.2.cnt, 0⟩ else ⟨x.2.cnt + 1, x.2.rem - 1⟩ := by
  rw [backLenStep_eq, clientResult_bind, clientState_readBit]
  split_ifs <;> rfl

private theorem clientState_backLenStep (t : Memory.State) (x : ClusterInput × LenScanState) :
    (Memory.spec 0).clientState t (backLenStep x) = t := by
  rw [backLenStep_eq, clientState_bind, clientState_readBit]
  split_ifs <;> rfl

/-- Backward cluster scan from `d.qVal` (`q.val`). -/
private def backLenProg (d : ClusterInput) : Memory.Prog LenScanState :=
  boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) backLenStep d d.slotCap ⟨0, d.slotCap⟩

private theorem realizes_backLen :
    Realizes .exact backLenProg WordEncoding.encode WordEncoding.encode
      (fun w d _ => ClusterSafe w d) (fun _ _ => 0) := by
  realize [realizes_readBit]
  intro hv
  refine whileSafe_of_measure _ _ _ w d
    (fun m _ => m.cnt + m.rem ≤ d.slotCap)
    (fun m _ => m.rem)
    (fun m _ _ hz hg => by omega) ?_ (by simp) le_rfl hv
  rintro ⟨cnt, rem⟩ t hinv hg _
  dsimp only at hinv hg
  have h2w := h.two_cap_lt
  have hd0 := h.q_lt
  refine ⟨⟨⟨?_, ?_⟩, ⟨h.one_lt_two_pow, h.full_lt⟩, ?_⟩, ?_, ?_⟩
  · dsimp only
    omega
  · dsimp only
    fits
  · split_ifs
    refine ⟨?_, ?_⟩
    · dsimp only at *
      omega
    · dsimp only at *
      fits
  · rw [clientResult_backLenStep]
    split_ifs <;> dsimp only <;> omega
  · rw [clientResult_backLenStep]
    split_ifs <;> dsimp only <;> omega

private theorem clientResult_backLen_cnt_le (s : Memory.State) (d : ClusterInput) :
    ((Memory.spec 0).clientResult s (backLenProg d)).cnt ≤ d.slotCap := by
  dsimp only [backLenProg]
  have h := boundedWhile_invariant_of (fun _ (st : LenScanState) => 0 < st.rem) backLenStep d
    (fun m _ => m.cnt + m.rem ≤ d.slotCap)
    (fun ⟨cnt, rem⟩ t hinv hg => by
      rw [clientResult_backLenStep]
      dsimp only at hinv hg
      split_ifs <;> dsimp only <;> omega)
    d.slotCap ⟨0, d.slotCap⟩ s (by simp)
  omega

private theorem clientState_backLen (s : Memory.State) (d : ClusterInput) :
    (Memory.spec 0).clientState s (backLenProg d) = s :=
  clientState_boundedWhile_eq_of _ backLenStep d
    (fun _ t _ => clientState_backLenStep t _) _ _ s

/-- One step of forward cluster scan: reads `isFull` at `(q + cnt) &&& (2^b - 1)`
and updates `⟨cnt, rem⟩` to `⟨cnt, 0⟩` if empty or `⟨cnt + 1, rem - 1⟩` if full. -/
private def fwdLenStep (x : ClusterInput × LenScanState) : Memory.Prog LenScanState := do
  let rawIdx ← pure (x.1.qVal + x.2.cnt)
  let f' ← readBitProg (bitCfg x.1.fullBase x.1, rawIdx)
  if f' = 0 then pure ⟨x.2.cnt, 0⟩ else pure ⟨x.2.cnt + 1, x.2.rem - 1⟩

private theorem fwdLenStep_eq (x : ClusterInput × LenScanState) :
    fwdLenStep x =
      readBitProg (bitCfg x.1.fullBase x.1, x.1.qVal + x.2.cnt) >>=
        fun f' => if f' = 0 then pure ⟨x.2.cnt, 0⟩ else pure ⟨x.2.cnt + 1, x.2.rem - 1⟩ :=
  rfl

private theorem clientResult_fwdLenStep (t : Memory.State) (x : ClusterInput × LenScanState) :
    (Memory.spec 0).clientResult t (fwdLenStep x) =
      if (Memory.spec 0).clientResult t
          (readBitProg (bitCfg x.1.fullBase x.1, x.1.qVal + x.2.cnt)) = 0
      then ⟨x.2.cnt, 0⟩ else ⟨x.2.cnt + 1, x.2.rem - 1⟩ := by
  rw [fwdLenStep_eq, clientResult_bind, clientState_readBit]
  split_ifs <;> rfl

private theorem clientState_fwdLenStep (t : Memory.State) (x : ClusterInput × LenScanState) :
    (Memory.spec 0).clientState t (fwdLenStep x) = t := by
  rw [fwdLenStep_eq, clientState_bind, clientState_readBit]
  split_ifs <;> rfl

/-- Forward cluster scan from `d.qVal` (`q.val`) with remaining budget `d.slotCap - a`. -/
private def fwdLenProg (x : ClusterInput × ℕ) : Memory.Prog LenScanState :=
  boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) fwdLenStep x.1 x.1.slotCap
    ⟨0, x.1.slotCap - x.2⟩

private theorem realizes_fwdLen :
    Realizes .exact fwdLenProg WordEncoding.encode WordEncoding.encode
      (fun w x _ => ClusterSafe w x.1 ∧ x.2 ≤ x.1.slotCap) (fun _ _ => 0) := by
  realize [realizes_readBit]
  · exact h.2
  · intro hv
    refine whileSafe_of_measure _ _ _ w d.1
      (fun m _ => m.cnt + m.rem ≤ d.1.slotCap - d.2)
      (fun m _ => m.rem)
      (fun m _ _ hz hg => by omega) ?_ (by simp) (by
        dsimp only
        have := h.2
        omega) hv
    rintro ⟨cnt, rem⟩ t hinv hg _
    dsimp only at hinv hg
    have h2w := h.1.two_cap_lt
    have hd0 := h.1.q_lt
    have ha := h.2
    refine ⟨⟨?_, ⟨h.1.one_lt_two_pow, h.1.full_lt⟩, ?_⟩, ?_, ?_⟩
    · dsimp only
      fits
    · split_ifs
      refine ⟨?_, ?_⟩
      · dsimp only at *
        omega
      · dsimp only at *
        fits
    · rw [clientResult_fwdLenStep]
      split_ifs <;> dsimp only <;> omega
    · rw [clientResult_fwdLenStep]
      split_ifs <;> dsimp only <;> omega

private theorem clientResult_fwdLen_cnt_le (s : Memory.State) (x : ClusterInput × ℕ) :
    ((Memory.spec 0).clientResult s (fwdLenProg x)).cnt ≤ x.1.slotCap - x.2 := by
  dsimp only [fwdLenProg]
  have h := boundedWhile_invariant_of (fun _ (st : LenScanState) => 0 < st.rem) fwdLenStep x.1
    (fun m _ => m.cnt + m.rem ≤ x.1.slotCap - x.2)
    (fun ⟨cnt, rem⟩ t hinv hg => by
      rw [clientResult_fwdLenStep]
      dsimp only at hinv hg
      split_ifs <;> dsimp only <;> omega)
    x.1.slotCap ⟨0, x.1.slotCap - x.2⟩ s (by simp)
  omega

private theorem clientState_fwdLen (s : Memory.State) (x : ClusterInput × ℕ) :
    (Memory.spec 0).clientState s (fwdLenProg x) = s :=
  clientState_boundedWhile_eq_of _ fwdLenStep x.1
    (fun _ t _ => clientState_fwdLenStep t _) _ _ s

/-- Find the cluster extent `⟨o, a, ℓ⟩` around `d.qVal` (`q.val`). -/
def findClusterProg (d : ClusterInput) : Memory.Prog ClusterExtent := do
  let backRes ← backLenProg d
  let fwdRes ← fwdLenProg (d, backRes.cnt)
  pure ⟨(d.qVal + d.slotCap - backRes.cnt) &&& d.slotMask, backRes.cnt,
    backRes.cnt + fwdRes.cnt⟩

private theorem backLen_add_fwdLen_le (s : Memory.State) (d : ClusterInput) :
    ((Memory.spec 0).clientResult s (backLenProg d)).cnt +
      ((Memory.spec 0).clientResult ((Memory.spec 0).clientState s (backLenProg d))
        (fwdLenProg (d, ((Memory.spec 0).clientResult s (backLenProg d)).cnt))).cnt ≤
      d.slotCap := by
  have ha := clientResult_backLen_cnt_le s d
  have ht := clientResult_fwdLen_cnt_le ((Memory.spec 0).clientState s (backLenProg d))
    (d, ((Memory.spec 0).clientResult s (backLenProg d)).cnt)
  dsimp only at ht
  omega

/-- Width-independent `Realizes .exact` certificate for `findClusterProg`. -/
theorem realizes_findCluster :
    Realizes .exact findClusterProg WordEncoding.encode WordEncoding.encode
      (fun w d _ => ClusterSafe w d) (fun _ _ => 0) := by
  realize [realizes_backLen, realizes_fwdLen]
  · exact h
  · exact clientResult_backLen_cnt_le s d
  · have := clientResult_backLen_cnt_le s d
    have := h.q_lt
    have := h.two_cap_lt
    omega
  · fits [h.q_lt, h.two_cap_le]
  · fits [backLen_add_fwdLen_le s d, h.two_cap_le]

theorem clientResult_findCluster_a_le_len (s : Memory.State) (d : ClusterInput) :
    ((Memory.spec 0).clientResult s (findClusterProg d)).a ≤
      ((Memory.spec 0).clientResult s (findClusterProg d)).ℓ := by
  unfold findClusterProg
  rw [clientResult_bind, clientResult_bind, clientResult_pure]
  exact Nat.le_add_right _ _

theorem clientResult_findCluster_bounds {w : ℕ} (s : Memory.State) (d : ClusterInput)
    (h : ClusterSafe w d) :
    ((Memory.spec 0).clientResult s (findClusterProg d)).Bounds d := by
  unfold findClusterProg
  rw [clientResult_bind, clientResult_bind, clientResult_pure]
  exact ⟨Nat.and_le_right.trans_lt h.mask_lt, Nat.le_add_right _ _, backLen_add_fwdLen_le s d⟩

theorem clientState_findCluster (s : Memory.State) (d : ClusterInput) :
    (Memory.spec 0).clientState s (findClusterProg d) = s := by
  unfold findClusterProg
  rw [clientState_bind, clientState_bind, clientState_pure,
    clientState_fwdLen, clientState_backLen]

/-! ## Section 3: Admissibility (`ValidHistory`) and `memoryCost` bound -/

theorem validHistory_findCluster {w : ℕ} {d : ClusterInput} {s : Memory.State}
    (hms : ClusterMemSafe w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (findClusterProg d)) := by
  unfold findClusterProg backLenProg fwdLenProg backLenStep fwdLenStep
  valid_prog

private theorem boundedWhile_rem_zero {δ : Type}
    (body : δ × LenScanState → Memory.Prog LenScanState) (d : δ) (n : ℕ) (cnt : ℕ) :
    boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) body d n ⟨cnt, 0⟩ = pure ⟨cnt, 0⟩ := by
  cases n <;> simp [boundedWhile]

private theorem memoryCost_countWhile {δ : Type}
    (body : δ × LenScanState → Memory.Prog LenScanState) (d : δ) (s : Memory.State)
    (stop : ℕ → Prop) [DecidablePred stop]
    (hstate : ∀ x, (Memory.spec 0).clientState s (body (d, x)) = s)
    (hcost : ∀ x, memoryCost (body (d, x)) s = 1)
    (hresult : ∀ cnt rem, (Memory.spec 0).clientResult s (body (d, ⟨cnt, rem⟩)) =
      if stop cnt then ⟨cnt, 0⟩ else ⟨cnt + 1, rem - 1⟩) (n cnt rem : ℕ) :
    memoryCost (boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) body d n ⟨cnt, rem⟩) s +
        cnt ≤
      ((Memory.spec 0).clientResult s
        (boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) body d n ⟨cnt, rem⟩)).cnt + 1 := by
  induction n generalizing cnt rem with
  | zero =>
    change 0 + cnt ≤ cnt + 1
    omega
  | succ n ih =>
    by_cases hg : 0 < rem
    · simp only [boundedWhile, hg, ↓reduceIte, memoryCost_bind',
        clientResult_bind, hstate, hcost, hresult]
      split_ifs
      · rw [boundedWhile_rem_zero, memoryCost_pure, clientResult_pure]
        dsimp only
        omega
      · have hih := ih (cnt + 1) (rem - 1)
        omega
    · simp only [boundedWhile, hg, ↓reduceIte, memoryCost_pure, clientResult_pure]
      omega

theorem memoryCost_findCluster_le (d : ClusterInput) (s : Memory.State) :
    memoryCost (findClusterProg d) s ≤
      ((Memory.spec 0).clientResult s (findClusterProg d)).ℓ + 2 := by
  unfold findClusterProg
  rw [memoryCost_bind', memoryCost_bind', clientResult_bind,
    clientResult_bind, clientState_backLen, clientState_fwdLen,
    memoryCost_pure, clientResult_pure]
  have hb := memoryCost_countWhile backLenStep d s
    (fun c => (Memory.spec 0).clientResult s
      (readBitProg (bitCfg d.fullBase d, d.qVal + d.slotCap - (c + 1))) = 0)
    (fun _ => clientState_backLenStep _ _)
    (fun _ => by
      unfold backLenStep
      simp only [pure_bind, memoryCost_bind', memoryCost_readBit]
      split_ifs <;> rfl)
    (fun c r => clientResult_backLenStep s (d, ⟨c, r⟩)) d.slotCap 0 d.slotCap
  have hf := memoryCost_countWhile fwdLenStep d s
    (fun c => (Memory.spec 0).clientResult s
      (readBitProg (bitCfg d.fullBase d, d.qVal + c)) = 0)
    (fun _ => clientState_fwdLenStep _ _)
    (fun _ => by
      unfold fwdLenStep
      simp only [pure_bind, memoryCost_bind', memoryCost_readBit]
      split_ifs <;> rfl)
    (fun c r => clientResult_fwdLenStep s (d, ⟨c, r⟩))
    d.slotCap 0 (d.slotCap - ((Memory.spec 0).clientResult s (backLenProg d)).cnt)
  dsimp only [backLenProg, fwdLenProg] at hb hf ⊢
  omega

/-! ## Section 4: Semantic specification of `findClusterProg` on `mkClusterInput` -/

/-- A bounded counting loop whose state-preserving step reads the flag `full cnt`, advancing
`⟨cnt, rem⟩` to `⟨cnt + 1, rem - 1⟩` while it is set and stopping with `rem = 0` otherwise, ends
at the first unset count `a` once its fuel and budget suffice. -/
private theorem clientResult_countWhile {δ : Type}
    (body : δ × LenScanState → Memory.Prog LenScanState) (d : δ) (s : Memory.State)
    (full : ℕ → Bool) {a : ℕ}
    (hstate : ∀ x, (Memory.spec 0).clientState s (body (d, x)) = s)
    (hresult : ∀ cnt ≤ a, ∀ rem, (Memory.spec 0).clientResult s (body (d, ⟨cnt, rem⟩)) =
      if (full cnt).toNat = 0 then ⟨cnt, 0⟩ else ⟨cnt + 1, rem - 1⟩)
    (hfull : ∀ c < a, full c = true) (hempty : full a = false) :
    ∀ fuel cnt rem, cnt ≤ a → a - cnt < fuel → a - cnt < rem →
      (Memory.spec 0).clientResult s
        (boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) body d fuel ⟨cnt, rem⟩) =
        ⟨a, 0⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ hlt _
    omega
  | succ fuel ih =>
    intro cnt rem hcnt hfuel hrem
    have hg : 0 < rem := by omega
    simp only [boundedWhile, hg, ↓reduceIte]
    rw [clientResult_bind, hstate, hresult cnt hcnt]
    rcases lt_or_eq_of_le hcnt with hlt | rfl
    · rw [hfull cnt hlt]
      simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte]
      exact ih (cnt + 1) (rem - 1) (by omega) (by omega) (by omega)
    · rw [hempty]
      simp only [Bool.toNat_false, ↓reduceIte]
      rw [boundedWhile_rem_zero]
      rfl

section Semantics

variable (base w w₀ n k : ℕ) (q : Fin (2 ^ quotBits w₀ n)) (r : Fin (2 ^ remBits w₀ k))
  (opTag : ℕ) (s : Memory.State)

private theorem clientResult_backLen_aux {a : ℕ} (ha_lt : a < 2 ^ quotBits w₀ n)
    (hfull : ∀ c < a,
      (extractFilterState base w w₀ n k s.mem).isFull
        (backSlot (quotBits w₀ n) q (c + 1)) = true)
    (hempty : (extractFilterState base w w₀ n k s.mem).isFull
      (backSlot (quotBits w₀ n) q (a + 1)) = false) :
    ∀ fuel cnt rem, cnt ≤ a → a - cnt < fuel → a - cnt < rem →
      (Memory.spec 0).clientResult s
        (boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) backLenStep
          (mkClusterInput base w w₀ n k q r opTag) fuel ⟨cnt, rem⟩) = ⟨a, 0⟩ :=
  clientResult_countWhile backLenStep _ s
    (fun c => (extractFilterState base w w₀ n k s.mem).isFull (backSlot (quotBits w₀ n) q (c + 1)))
    (fun _ => clientState_backLenStep _ _)
    (fun cnt hcnt rem => by
      rw [clientResult_backLenStep, mkClusterInput_qVal, mkClusterInput_slotCap,
        clientResult_readBit_mk, maskedSlot_backSlot q (a := cnt + 1) (by omega)]
      rfl)
    hfull hempty

private theorem clientResult_backLen_mk {U : ℕ} {S : Finset (Fin U)}
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
      (backLenProg (mkClusterInput base w w₀ n k q r opTag)) =
      ⟨hinv.backLen hS_lt q, 0⟩ := by
  have ha_le : hinv.backLen hS_lt q ≤ #S := hinv.backLen_le_card hS_lt q
  have ha_lt : hinv.backLen hS_lt q < 2 ^ quotBits w₀ n := lt_of_le_of_lt ha_le hS_lt
  unfold backLenProg
  rw [mkClusterInput_slotCap]
  exact clientResult_backLen_aux base w w₀ n k q r opTag s ha_lt
    (fun c hc => hinv.isFull_backSlot_of_le_backLen hS_lt q (by omega) (by omega))
    (hinv.isFull_backSlot_succ_backLen hS_lt q)
    (2 ^ quotBits w₀ n) 0 (2 ^ quotBits w₀ n) (Nat.zero_le _) (by omega) (by omega)

private theorem clientResult_fwdLen_aux {t : ℕ}
    (hfull : ∀ c < t,
      (extractFilterState base w w₀ n k s.mem).isFull
        (probeSlot (quotBits w₀ n) q c) = true)
    (hempty : (extractFilterState base w w₀ n k s.mem).isFull
      (probeSlot (quotBits w₀ n) q t) = false) :
    ∀ fuel cnt rem, cnt ≤ t → t - cnt < fuel → t - cnt < rem →
      (Memory.spec 0).clientResult s
        (boundedWhile (fun _ (st : LenScanState) => 0 < st.rem) fwdLenStep
          (mkClusterInput base w w₀ n k q r opTag) fuel ⟨cnt, rem⟩) = ⟨t, 0⟩ :=
  clientResult_countWhile fwdLenStep _ s
    (fun c => (extractFilterState base w w₀ n k s.mem).isFull (probeSlot (quotBits w₀ n) q c))
    (fun _ => clientState_fwdLenStep _ _)
    (fun cnt _ rem => by
      rw [clientResult_fwdLenStep, mkClusterInput_qVal,
        clientResult_readBit_mk, maskedSlot_probeSlot q cnt]
      rfl)
    hfull hempty

private theorem clientResult_fwdLen_mk {U : ℕ} {S : Finset (Fin U)}
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
      (fwdLenProg (mkClusterInput base w w₀ n k q r opTag, hinv.backLen hS_lt q)) =
      ⟨hinv.fwdLen hS_lt q, 0⟩ := by
  have ha_le : hinv.backLen hS_lt q ≤ #S := hinv.backLen_le_card hS_lt q
  have ht_le : hinv.fwdLen hS_lt q ≤ #S - hinv.backLen hS_lt q := hinv.fwdLen_le_sub hS_lt q
  unfold fwdLenProg
  dsimp only
  rw [mkClusterInput_slotCap]
  exact clientResult_fwdLen_aux base w w₀ n k q r opTag s
    (fun c hc => hinv.isFull_probeSlot_of_lt_fwdLen hS_lt q hc)
    (hinv.isFull_probeSlot_fwdLen hS_lt q)
    (2 ^ quotBits w₀ n) 0 (2 ^ quotBits w₀ n - hinv.backLen hS_lt q)
    (Nat.zero_le _) (by omega) (by omega)

/-- On any `FilterInv`-valid state, `findClusterProg` returns the exact cluster start slot,
backward length, and total cluster length. -/
theorem clientResult_findCluster_mk {U : ℕ} {S : Finset (Fin U)}
    {quot : Fin U → Fin (2 ^ quotBits w₀ n)} {rem : Fin U → Fin (2 ^ remBits w₀ k)}
    (hinv : FilterInv n S quot rem (extractFilterState base w w₀ n k s.mem))
    (hS_lt : #S < 2 ^ quotBits w₀ n) :
    (Memory.spec 0).clientResult s
      (findClusterProg (mkClusterInput base w w₀ n k q r opTag)) =
      ⟨(hinv.clusterStart hS_lt q).val, hinv.backLen hS_lt q, hinv.clusterLen hS_lt q⟩ := by
  have ha_le : hinv.backLen hS_lt q ≤ 2 ^ quotBits w₀ n :=
    (hinv.backLen_le_card hS_lt q).trans hS_lt.le
  unfold findClusterProg
  rw [clientResult_bind, clientState_backLen,
    clientResult_backLen_mk base w w₀ n k q r opTag s hinv hS_lt,
    clientResult_bind, clientState_fwdLen,
    clientResult_fwdLen_mk base w w₀ n k q r opTag s hinv hS_lt, clientResult_pure]
  simp only [mkClusterInput_qVal, mkClusterInput_slotCap, mkClusterInput_slotMask,
    add_sub_and_eq_backSlot_val q ha_le]
  rfl

end Semantics

end Cslib.DataStructure.ApproximateMembership.QuotientFilter
