/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Code
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# LP-Free SSG Phase 5: In-Place Lexicographic Next-Permutation Subroutine

Realizes and specifies Phase 5 (`nextPermProg`) of the LP-free permutation-order Simple Stochastic
Game solver over `Cslib.WordRAM.Basis.exact`: advances the permutation buffer `perm[0..r)` in place
to the next lexicographic permutation in `O(r)` Word-RAM operations, returning `1` if advanced and
`0` if already maximal.

## Main definitions and results

* `nextPermProg`, `NextPermSafe`.
* `realizes_nextPermProg`: `Basis.exact` realization certificate with zero local work.
* `nextPermProg_spec`: functional correctness against `nextPermList` and `6 * r + 8` cost bound.

## Implementation notes

* The proof of `nextPermProg_spec` is decomposed into its three natural loop specifications
  (`findAscLoop_spec`, `findGtLoop_spec`, `revSufLoop_spec`) plus the in-place pivot-swap lemma
  (`swapPermMem_getD`).
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local wram_arith] ssgScratch memEnd metaBase nextMagBase nextSignBase matMagBase
  matSignBase escBase reachBase queueBase degBase stratBase rankBase permBase revEdgeBase
  revCurBase revOffBase randBase inEnd avgRAddr avgLAddr edgeAddr offAddr vtypeAddr

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, ssgScratch, memEnd, metaBase, nextMagBase, nextSignBase,
    matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase, rankBase, permBase,
    revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr, edgeAddr, offAddr,
    vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, ssgScratch, memEnd, metaBase, nextMagBase, nextSignBase,
    matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase, rankBase, permBase,
    revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr, edgeAddr, offAddr,
    vtypeAddr] at *
  omega))

/-! ## Program definition and `Basis.exact` realization -/

private def findAscStep (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let i := d.2.1
  let best := d.2.2
  let a ← Memory.read (permBase p + i)
  let b ← Memory.read (permBase p + i + 1)
  if a < b then pure (i + 1, i) else pure (i + 1, best)

private def findGtStep (d : (SSGParams × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let pivVal := d.1.2
  let j := d.2.1
  let best := d.2.2
  let v ← Memory.read (permBase p + j)
  if pivVal < v then pure (j + 1, j) else pure (j + 1, best)

private def revSufStep (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let lo := d.1.2
  let k := d.2
  let a ← Memory.read (permBase p + (lo + k))
  let b ← Memory.read (permBase p + (p.r - 1 - k))
  Memory.write (permBase p + (lo + k)) b
  Memory.write (permBase p + (p.r - 1 - k)) a
  pure (k + 1)

/-- Phase 5 memory program: advance `perm[0..r)` in place to the next lexicographic permutation in
`O(r)` operations, returning `1` if advanced and `0` if already maximal. -/
def nextPermProg (p : SSGParams) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  if p.r < 2 then
    pure 0
  else
    let asc ← iterate findAscStep p (p.r - 1) (0, p.r)
    let piv := asc.2
    if piv = p.r then
      pure 0
    else
      let pivVal ← Memory.read (permBase p + piv)
      let gt ← iterate findGtStep (p, pivVal) p.r (0, piv)
      let swp := gt.2
      let swpVal ← Memory.read (permBase p + swp)
      Memory.write (permBase p + piv) swpVal
      Memory.write (permBase p + swp) pivVal
      let lo := piv + 1
      let _ ← iterate revSufStep (p, lo) ((p.r - lo) / 2) 0
      pure 1

private abbrev FindAscSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 + 1 < d.1.r

private abbrev FindGtSafe (w : ℕ) (d : (SSGParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.r

private abbrev RevSufSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 ≤ d.1.1.r ∧ d.2 < (d.1.1.r - d.1.2) / 2

/-- Word-width and address safety precondition for `nextPermProg`. -/
def NextPermSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  ssgBaseSafe w p s ∧
    (2 ≤ p.r →
      let asc := (Memory.spec 0).clientResult s (iterate findAscStep p (p.r - 1) (0, p.r))
      let s1 := (Memory.spec 0).clientState s (iterate findAscStep p (p.r - 1) (0, p.r))
      iterationSafe findAscStep FindAscSafe w p (p.r - 1) (0, p.r) s ∧
      (asc.2 ≠ p.r →
        let piv := asc.2
        let pivVal := s1.mem (permBase p + piv)
        let gt := (Memory.spec 0).clientResult s1 (iterate findGtStep (p, pivVal) p.r (0, piv))
        let s2 := (Memory.spec 0).clientState s1 (iterate findGtStep (p, pivVal) p.r (0, piv))
        let swp := gt.2
        let swpVal := s2.mem (permBase p + swp)
        let s3 : Memory.State :=
          ⟨Function.update (Function.update s2.mem (permBase p + piv) swpVal)
            (permBase p + swp) pivVal, s2.frontier⟩
        piv < p.r ∧ swp < p.r ∧
        iterationSafe findGtStep FindGtSafe w (p, pivVal) p.r (0, piv) s1 ∧
        iterationSafe revSufStep RevSufSafe w (p, piv + 1) ((p.r - (piv + 1)) / 2) 0 s3))

private theorem realizes_findAscStep :
    Realizes .exact findAscStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 + 1 < d.1.r)
      (fun _ _ => 0) := by
  unfold findAscStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hi⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_findGtStep :
    Realizes .exact findGtStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.r)
      (fun _ _ => 0) := by
  unfold findGtStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hj⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_revSufStep :
    Realizes .exact revSufStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 ≤ d.1.1.r ∧
        d.2 < (d.1.1.r - d.1.2) / 2)
      (fun _ _ => 0) := by
  unfold revSufStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hlo, hk⟩ := h
    first
    | omega
    | exact hw.of_le (by ssg_omega)

/-- `Basis.exact` realization certificate for `nextPermProg`. -/
theorem realizes_nextPermProg :
    Realizes .exact nextPermProg WordEncoding.encode WordEncoding.encode
      NextPermSafe (fun _ _ => 0) := by
  unfold nextPermProg
  realize [realizes_findAscStep, realizes_findGtStep, realizes_revSufStep]
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hge⟩ := h
    first
    | omega
    | exact hw.of_le (by ssg_omega)
    | (obtain ⟨hasc, hne⟩ := hge (by omega)
       first
       | exact iterationSafe_imp hasc (fun _ => rfl) (fun _ _ hx => hx)
       | (obtain ⟨hpiv, hswp, hgt, hrev⟩ := hne ‹_›
          first
          | ssg_omega_all
          | exact hw.of_le (by ssg_omega_all)
          | exact iterationSafe_imp hgt (fun _ => rfl) (fun _ _ hx => hx)
          | exact iterationSafe_imp hrev (fun _ => rfl)
              (fun _ _ hx => ⟨hw.of_le (by ssg_omega_all), hx⟩)))

/-! ## Per-loop specifications and `nextPermProg_spec` -/

private theorem findLast_range_succ (P : ℕ → Bool) (dflt k : ℕ) :
    ((List.range (k + 1)).reverse.find? P).getD dflt =
      if P k then k else ((List.range k).reverse.find? P).getD dflt := by
  rw [List.range_succ, List.reverse_append]
  change ((k :: (List.range k).reverse).find? P).getD dflt = _
  rw [List.find?_cons]
  cases P k <;> rfl

private theorem findAscLoop_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {s : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s) (hperm : PermIntact inst l s) :
    let p := pInst inst
    let bestAsc : ℕ → ℕ := fun k =>
      ((List.range k).reverse.find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r
    iterationSafe findAscStep FindAscSafe w p (p.r - 1) (0, p.r) s ∧
      Memory.FramedTriple w s (iterate findAscStep p (p.r - 1) (0, p.r)) (2 * (p.r - 1)) ∅
        fun st t => t = s ∧ st = (p.r - 1, bestAsc (p.r - 1)) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have hfr : memEnd p ≤ s.frontier := hbase.2.2.2.2
  let bestAsc : ℕ → ℕ := fun k =>
    ((List.range k).reverse.find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r
  exact Memory.FramedTriple.iterate
    (fun k st t => t = s ∧ st = (k, bestAsc k))
    ⟨rfl, by simp [bestAsc]⟩
    (fun k hk st t ⟨ht, hst⟩ _ => by
      subst t
      subst hst
      refine ⟨⟨hbase, by dsimp only; omega⟩, ?_⟩
      unfold findAscStep
      have ha : s.mem (permBase p + k) = l.getD k 0 := hperm.2 k (by omega)
      have hb : s.mem (permBase p + k + 1) = l.getD (k + 1) 0 := by
        simpa [Nat.add_assoc] using hperm.2 (k + 1) (by omega)
      framed_triple [ha, hb]
      · refine ⟨rfl, ?_⟩
        dsimp only [bestAsc]
        rw [findLast_range_succ, decide_eq_true ‹_›]
        rfl
      · refine ⟨rfl, ?_⟩
        dsimp only [bestAsc]
        rw [findLast_range_succ, decide_eq_false ‹_›]
        rfl)
    (fun _ _ h _ => h)

private theorem findGtLoop_spec {inst : SSGInstance} {w piv : ℕ} {l : List ℕ} {s : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s) (hperm : PermIntact inst l s) :
    let p := pInst inst
    let pivVal := l.getD piv 0
    let bestGt : ℕ → ℕ := fun k =>
      ((List.range k).reverse.find? fun j => decide (pivVal < l.getD j 0)).getD piv
    iterationSafe findGtStep FindGtSafe w (p, pivVal) p.r (0, piv) s ∧
      Memory.FramedTriple w s (iterate findGtStep (p, pivVal) p.r (0, piv)) (1 * p.r) ∅
        fun st t => t = s ∧ st = (p.r, bestGt p.r) := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have hfr : memEnd p ≤ s.frontier := hbase.2.2.2.2
  let pivVal := l.getD piv 0
  let bestGt : ℕ → ℕ := fun k =>
    ((List.range k).reverse.find? fun j => decide (pivVal < l.getD j 0)).getD piv
  exact Memory.FramedTriple.iterate
    (fun k st t => t = s ∧ st = (k, bestGt k))
    ⟨rfl, by simp [bestGt]⟩
    (fun k hk st t ⟨ht, hst⟩ _ => by
      subst t
      subst hst
      refine ⟨⟨hbase, hk⟩, ?_⟩
      unfold findGtStep
      have hv : s.mem (permBase p + k) = l.getD k 0 := hperm.2 k hk
      framed_triple [hv]
      · refine ⟨rfl, ?_⟩
        dsimp only [bestGt]
        rw [findLast_range_succ, decide_eq_true ‹_›]
        rfl
      · refine ⟨rfl, ?_⟩
        dsimp only [bestGt]
        rw [findLast_range_succ, decide_eq_false ‹_›]
        rfl)
    (fun _ _ h _ => h)

private theorem swapPermMem_getD {l : List ℕ} {r piv swp i : ℕ}
    (hlen : l.length = r) (hpiv : piv < r) (hswp : swp < r) (hi : i < r) :
    ((l.set piv (l.getD swp 0)).set swp (l.getD piv 0)).getD i 0 =
      if i = swp then l.getD piv 0 else if i = piv then l.getD swp 0 else l.getD i 0 := by
  have hlsw : ((l.set piv (l.getD swp 0)).set swp (l.getD piv 0)).length = r := by
    simp [hlen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases h1 : i = swp
  · subst h1
    rw [List.getElem_set_self (by simp; omega), ite_eq_left rfl]
  · rw [List.getElem_set_ne (by omega), ite_eq_right h1]
    by_cases h2 : i = piv
    · subst h2
      rw [List.getElem_set_self (by simp; omega), ite_eq_left rfl]
    · rw [List.getElem_set_ne (by omega), ite_eq_right h2]
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem revSufLoop_spec {inst : SSGInstance} {w piv : ℕ} {lSwapped lFinal : List ℕ}
    {s3 : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s3)
    (hlen : lSwapped.length = inst.game.r)
    (hlt_sw : ∀ q < inst.game.r, lSwapped.getD q 0 < inst.game.r)
    (hFinal_eq : lFinal = lSwapped.take (piv + 1) ++ (lSwapped.drop (piv + 1)).reverse)
    (hFinal_perm : lFinal.Perm (List.range inst.game.r))
    (hs3_mem : ∀ i < inst.game.r, s3.mem (permBase (pInst inst) + i) = lSwapped.getD i 0) :
    let p := pInst inst
    iterationSafe revSufStep RevSufSafe w (p, piv + 1) ((p.r - (piv + 1)) / 2) 0 s3 ∧
      Memory.FramedTriple w s3 (iterate revSufStep (p, piv + 1) ((p.r - (piv + 1)) / 2) 0)
        (4 * ((p.r - (piv + 1)) / 2)) (Set.Ico (permBase p) (rankBase p))
        fun _ t => PermIntact inst lFinal t := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr⟩ := hbase
  subst hFinal_eq
  let lFinal := lSwapped.take (piv + 1) ++ (lSwapped.drop (piv + 1)).reverse
  have hlFinal_get : ∀ i < p.r, lFinal.getD i 0 =
      if i < piv + 1 then lSwapped.getD i 0
      else lSwapped.getD (p.r - 1 - (i - (piv + 1))) 0 := by
    intro i hi
    have hlen_f : lFinal.length = p.r := by
      simp [lFinal, hlen, p]
      omega
    have hlen_t : (lSwapped.take (piv + 1)).length = min (piv + 1) p.r := by
      simp [hlen, hpr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    by_cases hlt : i < piv + 1
    · rw [ite_eq_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
      simp [lFinal, List.getElem_append_left (by omega : i < (lSwapped.take (piv + 1)).length)]
    · rw [ite_eq_right hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
      have hle : (lSwapped.take (piv + 1)).length ≤ i := by omega
      simp only [lFinal, List.getElem_append_right hle, List.getElem_reverse,
        List.length_drop, List.getElem_drop, hlen_t, Nat.min_eq_left (by omega : piv + 1 ≤ p.r)]
      congr 1
      omega
  refine Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧
      ∀ i < p.r, t.mem (permBase p + i) =
        if i < piv + 1 then lSwapped.getD i 0
        else if i < piv + 1 + k ∨ p.r - k ≤ i then lFinal.getD i 0
        else lSwapped.getD i 0)
    ⟨rfl, fun i hi => by
      rw [hs3_mem i hi]
      split_ifs <;> first | rfl | omega⟩
    (fun k hk idx t ⟨hidx, hmem_t⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      refine ⟨⟨ht_base, by dsimp only; omega, hk⟩, ?_⟩
      unfold revSufStep
      have hval_a : t.mem (permBase p + (piv + 1 + k)) = lSwapped.getD (piv + 1 + k) 0 := by
        rw [hmem_t _ (by omega)]
        split_ifs <;> first | rfl | omega
      have hval_b : t.mem (permBase p + (p.r - 1 - k)) = lSwapped.getD (p.r - 1 - k) 0 := by
        rw [hmem_t _ (by omega)]
        split_ifs <;> first | rfl | omega
      have hfit_a : Fits w (lSwapped.getD (piv + 1 + k) 0) :=
        hw.of_le (Nat.le_trans (Nat.le_of_lt (hlt_sw _ (by omega))) (by ssg_omega))
      have hfit_b : Fits w (lSwapped.getD (p.r - 1 - k) 0) :=
        hw.of_le (Nat.le_trans (Nat.le_of_lt (hlt_sw _ (by omega))) (by ssg_omega))
      framed_triple [hval_a, hval_b]
      refine ⟨rfl, fun i hi => ?_⟩
      by_cases hhi : i = p.r - 1 - k
      · subst hhi
        update_simp
        rw [hlFinal_get _ hi, ite_eq_right (by omega)]
        congr 1
        omega
      · by_cases hlo : i = piv + 1 + k
        · subst hlo
          update_simp
          rw [hlFinal_get _ hi, ite_eq_right (by omega)]
          congr 1
          omega
        · update_simp
          rw [hmem_t i hi]
          split_ifs <;> first | rfl | omega)
    (fun _ t ⟨_, hmem_t⟩ _ => ⟨hFinal_perm, fun i hi => by
      rw [hmem_t i hi]
      by_cases hlt : i < piv + 1
      · rw [ite_eq_left hlt, hlFinal_get i hi, ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        split_ifs with hmid
        · rfl
        · rw [hlFinal_get i hi, ite_eq_right hlt]
          congr 1
          omega⟩)

/-- Functional and `O(r)` cost specification for `nextPermProg`. -/
theorem nextPermProg_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s) (hperm : PermIntact inst l s) :
    NextPermSafe w (pInst inst) s ∧
      Memory.FramedTriple w s (nextPermProg (pInst inst)) (6 * inst.game.r + 8)
        (Set.Ico (permBase (pInst inst)) (rankBase (pInst inst)))
        fun ret t =>
          match nextPermList l with
          | none => ret = 0 ∧ PermIntact inst l t
          | some l' => ret = 1 ∧ PermIntact inst l' t := by
  set p := pInst inst
  have hpr : p.r = inst.game.r := rfl
  have ⟨hw, _, _, _, hfr⟩ := hbase
  have hlen : l.length = p.r := by simpa [p] using hperm.1.length_eq
  by_cases hr2 : p.r < 2
  · have hnone : nextPermList l = none := by simp [nextPermList, show l.length - 1 = 0 by omega]
    refine ⟨⟨hbase, fun h => by omega⟩, ?_⟩
    unfold nextPermProg
    framed_triple
    exact hnone.symm ▸ ⟨rfl, hperm⟩
  · have hasc := findAscLoop_spec hbase hperm
    obtain ⟨_, s1, hasc_res, hasc_st, hft_asc, -, rfl, rfl⟩ := hasc.2.exists_eq
    set optI := (List.range (l.length - 1)).reverse.find? fun i =>
      decide (l.getD i 0 < l.getD (i + 1) 0)
    have hbest_eq : ((List.range (p.r - 1)).reverse.find? fun i =>
        decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r = optI.getD p.r := by simp [optI, hlen]
    dsimp only at hasc_res hft_asc
    change _ = (p.r - 1, _) at hasc_res
    rw [hbest_eq] at hasc_res
    cases hoptI : optI with
    | none =>
      have hnone : nextPermList l = none := by
        dsimp only [optI] at hoptI
        rw [nextPermList, hoptI]
      have hft_asc' : Memory.FramedTriple w s1 (iterate findAscStep p (p.r - 1) (0, p.r))
          (2 * (p.r - 1)) ∅ fun r' t' => r' = (p.r - 1, p.r) ∧ t' = s1 :=
        hft_asc.mono le_rfl fun _ _ h => by
          simpa only [p, hbest_eq, hoptI, Option.getD_none] using h
      clear hft_asc
      refine ⟨⟨hbase, fun _ => ⟨hasc.1, fun hne => False.elim <| hne <| by
          rw [hasc_res, hoptI]
          rfl⟩⟩, ?_⟩
      unfold nextPermProg
      framed_triple [hr2]
      exact hnone.symm ▸ ⟨rfl, hperm⟩
    | some piv =>
      have hpiv_lt : piv < p.r - 1 := by
        simpa [hlen] using List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hoptI))
      have hpiv_asc : l.getD piv 0 < l.getD (piv + 1) 0 := by simpa using List.find?_some hoptI
      have hlt_r : ∀ i < p.r, l.getD i 0 < p.r := fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.mem_range.mp (hperm.1.subset (List.getElem_mem _))
      have hgt := findGtLoop_spec (piv := piv) hbase hperm
      obtain ⟨_, s2, hgt_res, hgt_st, hft_gt, -, rfl, rfl⟩ := hgt.2.exists_eq
      set optJ := (List.range l.length).reverse.find? fun j => decide (l.getD piv 0 < l.getD j 0)
      obtain ⟨swp, hoptJ⟩ : ∃ swp, optJ = some swp := Option.ne_none_iff_exists'.mp fun h => by
        have hfalse := List.find?_eq_none.mp h (piv + 1)
          (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
        simp only [List.getD_eq_getElem?_getD] at hpiv_asc
        simp at hfalse
        omega
      have hswp_lt : swp < p.r := by
        simpa [hlen] using List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hoptJ))
      have hbestGt_eq : ((List.range p.r).reverse.find? fun j =>
          decide (l.getD piv 0 < l.getD j 0)).getD piv = swp :=
        hlen ▸ congrArg (·.getD piv) hoptJ
      let lSwapped := (l.set piv (l.getD swp 0)).set swp (l.getD piv 0)
      let lFinal := lSwapped.take (piv + 1) ++ (lSwapped.drop (piv + 1)).reverse
      have hnext_eq : nextPermList l = some lFinal := by
        dsimp only [optI, optJ] at hoptI hoptJ
        rw [nextPermList, hoptI]
        dsimp only
        rw [hoptJ]
        rfl
      let s3 : Memory.State :=
        ⟨Function.update (Function.update s2.mem (permBase p + piv) (l.getD swp 0))
          (permBase p + swp) (l.getD piv 0), s2.frontier⟩
      have hs3_mem : ∀ i < p.r, s3.mem (permBase p + i) = lSwapped.getD i 0 := fun i hi => by
        rw [swapPermMem_getD hlen (by omega) hswp_lt hi]
        dsimp only [s3]
        by_cases h1 : i = swp <;> by_cases h2 : i = piv <;> update_simp
        exact hperm.2 i hi
      have hlt_sw : ∀ q < p.r, lSwapped.getD q 0 < p.r := fun q hq => by
        rw [swapPermMem_getD hlen (by omega) hswp_lt hq]
        split_ifs <;> exact hlt_r _ (by omega)
      have hrev := revSufLoop_spec (s3 := s3) (piv := piv) hbase (by simp [lSwapped, hlen, hpr])
        hlt_sw rfl ((nextPermList_perm hnext_eq).trans hperm.1) hs3_mem
      obtain ⟨_, t_fin, _, _, hft_rev, -, hfin⟩ := hrev.2.exists_eq
      have hpiv_m : s2.mem (permBase p + piv) = l.getD piv 0 := hperm.2 piv (by omega)
      have hswp_m : s2.mem (permBase p + swp) = l.getD swp 0 := hperm.2 swp hswp_lt
      have hfit_piv := hw.of_le (Nat.le_trans (Nat.le_of_lt (hlt_r piv (by omega))) (by ssg_omega))
      have hfit_swp := hw.of_le (Nat.le_trans (Nat.le_of_lt (hlt_r swp hswp_lt)) (by ssg_omega))
      have hft_asc' : Memory.FramedTriple w s2 (iterate findAscStep p (p.r - 1) (0, p.r))
          (2 * (p.r - 1)) ∅ fun r' t' => r' = (p.r - 1, piv) ∧ t' = s2 :=
        hft_asc.mono le_rfl fun _ _ h => by
          simpa only [p, hbest_eq, hoptI, Option.getD_some] using h
      have hft_gt' : Memory.FramedTriple w s2 (iterate findGtStep (p, l.getD piv 0) p.r (0, piv))
          (1 * p.r) ∅ fun r' t' => r' = (p.r, swp) ∧ t' = s2 :=
        hft_gt.mono le_rfl fun _ _ h => by simpa only [p, hbestGt_eq] using h
      clear hft_asc hft_gt
      have hpiv_ne : piv ≠ p.r := by omega
      refine ⟨⟨hbase, fun _ => ⟨hasc.1, fun _ => by
          dsimp only at hgt_res ⊢
          rw [hasc_res, hasc_st, hoptI, Option.getD_some, hpiv_m, hgt_res, hgt_st, hbestGt_eq,
            hswp_m]
          exact ⟨by omega, hswp_lt, hgt.1, hrev.1⟩⟩⟩, ?_⟩
      unfold nextPermProg
      framed_triple [hr2, hpiv_ne, hpiv_m, hswp_m]
      exact hnext_eq.symm ▸ ⟨rfl, hfin⟩

end Cslib.Algorithms.WordRAM.StochasticGame
