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
  (`swapPermMem_eq`).
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev writeMem (s : Memory.State) (a v : ℕ) : Memory.State :=
  { s with mem := Function.update s.mem a v }

private abbrev runState {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

private abbrev runRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr] at *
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
      let asc := runRes s (iterate findAscStep p (p.r - 1) (0, p.r))
      let s1 := runState s (iterate findAscStep p (p.r - 1) (0, p.r))
      iterationSafe findAscStep FindAscSafe w p (p.r - 1) (0, p.r) s ∧
      (asc.2 ≠ p.r →
        let piv := asc.2
        let pivVal := s1.mem (permBase p + piv)
        let gt := runRes s1 (iterate findGtStep (p, pivVal) p.r (0, piv))
        let s2 := runState s1 (iterate findGtStep (p, pivVal) p.r (0, piv))
        let swp := gt.2
        let swpVal := s2.mem (permBase p + swp)
        let s3 := writeMem (writeMem s2 (permBase p + piv) swpVal) (permBase p + swp) pivVal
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

private theorem findAscLoop_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ} {s : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s) (hperm : PermIntact inst l s) :
    let p := pInst inst
    let bestAsc : ℕ → ℕ := fun k =>
      ((List.range k).reverse.find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r
    iterationSafe findAscStep FindAscSafe w p (p.r - 1) (0, p.r) s ∧
      Memory.FramedTriple w s (iterate findAscStep p (p.r - 1) (0, p.r)) (2 * (p.r - 1)) ∅
        fun st t => t = s ∧ st = (p.r - 1, bestAsc (p.r - 1)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr : memEnd p ≤ s.frontier := hbase.2.2.2.2
  let bestAsc : ℕ → ℕ := fun k =>
    ((List.range k).reverse.find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r
  have hbestAsc_succ : ∀ k,
      bestAsc (k + 1) = if l.getD k 0 < l.getD (k + 1) 0 then k else bestAsc k := by
    intro k
    have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
      rw [List.range_succ, List.reverse_append]
      rfl
    dsimp only [bestAsc]
    rw [hrev, List.find?_cons]
    by_cases hlt : l.getD k 0 < l.getD (k + 1) 0
    · rw [decide_eq_true hlt, ite_eq_left hlt]
      rfl
    · rw [decide_eq_false hlt, ite_eq_right hlt]
  exact Memory.FramedTriple.iterate (w := w) (s := s) (d := p) (n := p.r - 1)
    (a₀ := (0, p.r)) (body := findAscStep) (safe := FindAscSafe) (c := 2)
    (S := (∅ : Set ℕ)) (Q := fun st t => t = s ∧ st = (p.r - 1, bestAsc (p.r - 1)))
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
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
      rw [ha, hb]
      by_cases hlt : l.getD k 0 < l.getD (k + 1) 0
      · rw [ite_eq_left hlt, hbestAsc_succ k, ite_eq_left hlt]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
      · rw [ite_eq_right hlt, hbestAsc_succ k, ite_eq_right hlt]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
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
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr : memEnd p ≤ s.frontier := hbase.2.2.2.2
  let pivVal := l.getD piv 0
  let bestGt : ℕ → ℕ := fun k =>
    ((List.range k).reverse.find? fun j => decide (pivVal < l.getD j 0)).getD piv
  have hbestGt_succ : ∀ k,
      bestGt (k + 1) = if pivVal < l.getD k 0 then k else bestGt k := by
    intro k
    have hrev : (List.range (k + 1)).reverse = k :: (List.range k).reverse := by
      rw [List.range_succ, List.reverse_append]
      rfl
    dsimp only [bestGt]
    rw [hrev, List.find?_cons]
    by_cases hlt : pivVal < l.getD k 0
    · rw [decide_eq_true hlt, ite_eq_left hlt]
      rfl
    · rw [decide_eq_false hlt, ite_eq_right hlt]
  exact Memory.FramedTriple.iterate (w := w) (s := s) (d := (p, pivVal)) (n := p.r)
    (a₀ := (0, piv)) (body := findGtStep) (safe := FindGtSafe) (c := 1)
    (S := (∅ : Set ℕ)) (Q := fun st t => t = s ∧ st = (p.r, bestGt p.r))
    (fun k st t => t = s ∧ st = (k, bestGt k))
    ⟨rfl, by simp [bestGt]⟩
    (fun k hk st t ⟨ht, hst⟩ _ => by
      subst t
      subst hst
      refine ⟨⟨hbase, hk⟩, ?_⟩
      unfold findGtStep
      have hv : s.mem (permBase p + k) = l.getD k 0 := hperm.2 k hk
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
      rw [hv]
      by_cases hlt : pivVal < l.getD k 0
      · rw [ite_eq_left hlt, hbestGt_succ k, ite_eq_left hlt]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
      · rw [ite_eq_right hlt, hbestGt_succ k, ite_eq_right hlt]
        exact Memory.FramedTriple.pure ⟨rfl, rfl⟩)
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
    (_hpiv : piv < inst.game.r - 1)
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
  have ⟨_, _, hpr⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := hbase
  subst hFinal_eq
  let lFinal := lSwapped.take (piv + 1) ++ (lSwapped.drop (piv + 1)).reverse
  have hlFinal_len : lFinal.length = p.r := by
    simp [lFinal, hlen, hpr]
    omega
  have hlFinal_get : ∀ i < p.r, lFinal.getD i 0 =
      if i < piv + 1 then lSwapped.getD i 0
      else lSwapped.getD (p.r - 1 - (i - (piv + 1))) 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    dsimp only [lFinal]
    by_cases hlt : i < piv + 1
    · rw [ite_eq_left hlt, List.getElem_append_left (by simp [hlen]; omega),
        List.getElem_take]
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [ite_eq_right hlt, List.getElem_append_right (by simp [hlen]; omega)]
      have hlen_t : (lSwapped.take (piv + 1)).length = piv + 1 := by
        simp [hlen]
        omega
      simp only [List.getElem_reverse, List.length_drop, List.getElem_drop, hlen_t]
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      omega
  let revInv : ℕ → ℕ → Memory.State → Prop := fun k idx t =>
    idx = k ∧ t.frontier = s3.frontier ∧
      ∀ i < p.r, t.mem (permBase p + i) =
        if i < piv + 1 then lSwapped.getD i 0
        else if i < piv + 1 + k ∨ p.r - k ≤ i then lFinal.getD i 0
        else lSwapped.getD i 0
  refine Memory.FramedTriple.iterate (w := w) (s := s3) (d := (p, piv + 1))
    (n := (p.r - (piv + 1)) / 2) (a₀ := 0) (body := revSufStep) (safe := RevSufSafe) (c := 4)
    (S := Set.Ico (permBase p) (rankBase p)) (Q := fun _ t => PermIntact inst lFinal t) revInv
    ⟨rfl, rfl, fun i hi => by
      rw [hs3_mem i hi]
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl⟩
    (fun k hk idx t ⟨hidx, hfr_t, hmem_t⟩ _ => by
      subst idx
      have ht_base : ssgBaseSafe w p t := ⟨hw, hwpow, hrn, hsn, hfr_t ▸ hfr⟩
      have hfr_t' : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      refine ⟨⟨ht_base, by dsimp only; omega, hk⟩, ?_⟩
      unfold revSufStep
      have hlo_lt : piv + 1 + k < p.r := by omega
      have hhi_lt : p.r - 1 - k < p.r := by omega
      have hval_a : t.mem (permBase p + (piv + 1 + k)) = lSwapped.getD (piv + 1 + k) 0 := by
        rw [hmem_t _ hlo_lt]
        split_ifs <;> [omega; omega; rfl]
      have hval_b : t.mem (permBase p + (p.r - 1 - k)) = lSwapped.getD (p.r - 1 - k) 0 := by
        rw [hmem_t _ hhi_lt]
        split_ifs <;> [omega; omega; rfl]
      have hfit_a : Fits w (t.mem (permBase p + (piv + 1 + k))) := by
        rw [hval_a]
        have := hlt_sw _ hlo_lt
        exact hw.of_le (by ssg_omega)
      have hfit_b : Fits w (t.mem (permBase p + (p.r - 1 - k))) := by
        rw [hval_b]
        have := hlt_sw _ hhi_lt
        exact hw.of_le (by ssg_omega)
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
        hfit_b (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
        hfit_a (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, hfr_t, fun i hi => ?_⟩
      dsimp only
      by_cases hhi : i = p.r - 1 - k
      · subst hhi
        simp only [Function.update_self, hval_a]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hlFinal_get _ hi,
          ite_eq_right (by omega)]
        congr 1
        omega
      · rw [Function.update_of_ne (by omega)]
        by_cases hlo : i = piv + 1 + k
        · subst hlo
          simp only [Function.update_self, hval_b]
          rw [ite_eq_right (by omega), ite_eq_left (by omega), hlFinal_get _ hi,
            ite_eq_right (by omega)]
          congr 1
          omega
        · rw [Function.update_of_ne (by omega), hmem_t i hi]
          split_ifs with h1 h2 h3 <;> first | rfl | omega)
    (fun _ t ⟨_, _, hmem_t⟩ _ => by
      refine ⟨hFinal_perm, fun i hi => ?_⟩
      rw [hmem_t i hi]
      by_cases hlt : i < piv + 1
      · rw [ite_eq_left hlt, hlFinal_get i hi, ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        by_cases hmid : i < piv + 1 + (p.r - (piv + 1)) / 2 ∨
            p.r - (p.r - (piv + 1)) / 2 ≤ i
        · rw [ite_eq_left hmid]
        · rw [ite_eq_right hmid, hlFinal_get i hi, ite_eq_right hlt]
          have hmid_eq : i = p.r - 1 - (i - (piv + 1)) := by omega
          rw [← hmid_eq])

private theorem nextPermAdvance_spec {inst : SSGInstance} {w piv : ℕ} {l : List ℕ}
    {s : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s) (hperm : PermIntact inst l s)
    (hoptI : (List.range (l.length - 1)).reverse.find? (fun i =>
      decide (l.getD i 0 < l.getD (i + 1) 0)) = some piv) :
    let p := pInst inst
    let pivVal := s.mem (permBase p + piv)
    let gt := runRes s (iterate findGtStep (p, pivVal) p.r (0, piv))
    let s2 := runState s (iterate findGtStep (p, pivVal) p.r (0, piv))
    let swp := gt.2
    let swpVal := s2.mem (permBase p + swp)
    let s3 := writeMem (writeMem s2 (permBase p + piv) swpVal) (permBase p + swp) pivVal
    (piv < p.r ∧ swp < p.r ∧
      iterationSafe findGtStep FindGtSafe w (p, pivVal) p.r (0, piv) s ∧
      iterationSafe revSufStep RevSufSafe w (p, piv + 1) ((p.r - (piv + 1)) / 2) 0 s3) ∧
    Memory.FramedTriple w s (do
      let pivVal ← Memory.read (permBase p + piv)
      let gt ← iterate findGtStep (p, pivVal) p.r (0, piv)
      let swp := gt.2
      let swpVal ← Memory.read (permBase p + swp)
      Memory.write (permBase p + piv) swpVal
      Memory.write (permBase p + swp) pivVal
      let lo := piv + 1
      let _ ← iterate revSufStep (p, lo) ((p.r - lo) / 2) 0
      pure 1) (1 + (1 * p.r + (1 + (1 + (1 + 4 * ((p.r - (piv + 1)) / 2))))))
      (Set.Ico (permBase p) (rankBase p))
      fun ret t =>
        match nextPermList l with
        | none => ret = 0 ∧ PermIntact inst l t
        | some l' => ret = 1 ∧ PermIntact inst l' t := by
  set p := pInst inst
  have ⟨_, _, hpr⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, _, _, hfr⟩ := hbase
  have hlen : l.length = inst.game.r := by simpa using hperm.1.length_eq
  have hlt_r : ∀ i < inst.game.r, l.getD i 0 < inst.game.r := fun i hi => by
    have hmem : l[i]'(by omega) ∈ List.range inst.game.r := hperm.1.subset (List.getElem_mem _)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.mp hmem
  have hpiv_lt : piv < p.r - 1 := by
    have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hoptI))
    omega
  have hpiv_asc : l.getD piv 0 < l.getD (piv + 1) 0 := by
    simpa using List.find?_some hoptI
  let pivVal := l.getD piv 0
  have hgt := findGtLoop_spec (piv := piv) hbase hperm
  obtain ⟨_, hgt_st, hgt_res⟩ := framedTriple_runState_modifies_post hgt.2
  set optJ := (List.range l.length).reverse.find? fun j => decide (pivVal < l.getD j 0)
  have hoptJ_some : ∃ swp, optJ = some swp := by
    cases h : optJ with
    | some j => exact ⟨j, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h (piv + 1)
        (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
      have hfalse : ¬(pivVal < l.getD (piv + 1) 0) := by simpa using hnone
      exact hfalse hpiv_asc
  obtain ⟨swp, hoptJ⟩ := hoptJ_some
  have hswp_lt : swp < p.r := by
    have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hoptJ))
    omega
  have hbestGt_eq :
      ((List.range p.r).reverse.find? fun j => decide (pivVal < l.getD j 0)).getD piv = swp := by
    have hlen' : p.r = l.length := by omega
    rw [hlen']
    change optJ.getD piv = swp
    rw [hoptJ]
    rfl
  let swpVal := l.getD swp 0
  let lSwapped := (l.set piv swpVal).set swp pivVal
  let lFinal := lSwapped.take (piv + 1) ++ (lSwapped.drop (piv + 1)).reverse
  have hnext_eq : nextPermList l = some lFinal := by
    unfold nextPermList
    rw [hoptI]
    dsimp only
    change (let j := optJ.getD piv
      let sw := (l.set piv (l.getD j 0)).set j (l.getD piv 0)
      some (sw.take (piv + 1) ++ (sw.drop (piv + 1)).reverse)) = some lFinal
    rw [hoptJ]
    rfl
  let s3 := writeMem (writeMem s (permBase p + piv) swpVal) (permBase p + swp) pivVal
  have hs3_mem : ∀ i < p.r, s3.mem (permBase p + i) = lSwapped.getD i 0 := fun i hi => by
    rw [swapPermMem_getD hlen (by omega) hswp_lt hi]
    dsimp only [s3, writeMem]
    by_cases h1 : i = swp
    · subst h1
      simp [pivVal]
    · rw [Function.update_of_ne (by omega), ite_eq_right h1]
      by_cases h2 : i = piv
      · subst h2
        simp [swpVal]
      · rw [Function.update_of_ne (by omega), ite_eq_right h2]
        exact hperm.2 i hi
  have hlt_sw : ∀ q < inst.game.r, lSwapped.getD q 0 < inst.game.r := fun q hq => by
    rw [swapPermMem_getD hlen (by omega) hswp_lt hq]
    split_ifs
    · exact hlt_r piv (by omega)
    · exact hlt_r swp hswp_lt
    · exact hlt_r q hq
  have hrev := revSufLoop_spec (s3 := s3) (piv := piv) hbase hpiv_lt
    (by simp [lSwapped, hlen]) hlt_sw rfl ((nextPermList_perm hnext_eq).trans hperm.1) hs3_mem
  have hgt_st' : runState s (iterate findGtStep (p, pivVal) p.r (0, piv)) = s := hgt_st
  have hgt_res' : runRes s (iterate findGtStep (p, pivVal) p.r (0, piv)) =
      (p.r, ((List.range p.r).reverse.find? fun j => decide (pivVal < l.getD j 0)).getD piv) :=
    hgt_res
  refine ⟨by
      rw [hperm.2 piv (by omega)]
      change piv < p.r ∧
        (runRes s (iterate findGtStep (p, pivVal) p.r (0, piv))).2 < p.r ∧
        iterationSafe findGtStep FindGtSafe w (p, pivVal) p.r (0, piv) s ∧
        iterationSafe revSufStep RevSufSafe w (p, piv + 1) ((p.r - (piv + 1)) / 2) 0 _
      rw [hgt_res', hgt_st', hbestGt_eq, hperm.2 swp hswp_lt]
      exact ⟨by omega, hswp_lt, hgt.1, hrev.1⟩, ?_⟩
  refine Memory.FramedTriple.call (ssg_read_ft hfr (by ssg_omega) (hperm.2 piv (by omega)))
    Set.Subset.rfl fun pv t ⟨hpv, ht⟩ _ => ?_
  subst pv
  subst t
  refine Memory.FramedTriple.call (hgt.2.frame_mono (Set.empty_subset _)) Set.Subset.rfl
    fun gt t ⟨ht, hgt_eq⟩ _ => ?_
  subst t
  subst hgt_eq
  dsimp only
  rw [hbestGt_eq]
  refine Memory.FramedTriple.call (ssg_read_ft hfr (by ssg_omega) (hperm.2 swp hswp_lt))
    Set.Subset.rfl fun sv t ⟨hsv, ht⟩ _ => ?_
  subst sv
  subst t
  refine Memory.FramedTriple.call
    (ssg_write_ft hw hfr (by ssg_omega) (by have := hlt_r swp hswp_lt; ssg_omega)
      (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩))
    Set.Subset.rfl fun _ t ht _ => ?_
  subst t
  refine Memory.FramedTriple.call
    (ssg_write_ft hw hfr (by ssg_omega) (by have := hlt_r piv (by omega); ssg_omega)
      (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩))
    Set.Subset.rfl fun _ t ht _ => ?_
  subst t
  refine (Memory.FramedTriple.call (c₂ := 0) hrev.2 Set.Subset.rfl
    fun _ t hfin _ => ?_).mono (by dsimp only [p]; omega) fun _ _ h => h
  exact Memory.FramedTriple.pure (S := Set.Ico (permBase p) (rankBase p))
    (by
      rw [hnext_eq]
      exact ⟨rfl, hfin⟩)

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
  have ⟨_, _, hpr⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨_, _, _, _, hfr⟩ := hbase
  have hlen : l.length = inst.game.r := by simpa using hperm.1.length_eq
  by_cases hr2 : inst.game.r < 2
  · have hnone : nextPermList l = none := by
      unfold nextPermList
      have h0 : l.length - 1 = 0 := by omega
      simp [h0]
    refine ⟨⟨hbase, fun h => by omega⟩, ?_⟩
    unfold nextPermProg
    refine (Memory.FramedTriple.call (c₂ := 0) (ssg_read0_ft hfr) Set.Subset.rfl
      fun _ t ht _ => ?_).mono (by omega) fun _ _ h => h
    subst t
    rw [ite_eq_left (by omega : p.r < 2)]
    exact Memory.FramedTriple.pure (S := Set.Ico (permBase p) (rankBase p))
      (by
        rw [hnone]
        exact ⟨rfl, hperm⟩)
  · push Not at hr2
    have hasc := findAscLoop_spec hbase hperm
    obtain ⟨_, hasc_st, hasc_res⟩ := framedTriple_runState_modifies_post hasc.2
    have hasc_st' : runState s (iterate findAscStep p (p.r - 1) (0, p.r)) = s := hasc_st
    have hasc_res' : runRes s (iterate findAscStep p (p.r - 1) (0, p.r)) =
        (p.r - 1, ((List.range (p.r - 1)).reverse.find? fun i =>
          decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r) := hasc_res
    set optI := (List.range (l.length - 1)).reverse.find? fun i =>
      decide (l.getD i 0 < l.getD (i + 1) 0)
    have hbest_eq :
        ((List.range (p.r - 1)).reverse.find? fun i =>
          decide (l.getD i 0 < l.getD (i + 1) 0)).getD p.r = optI.getD p.r := by
      dsimp only [optI]
      rw [hlen, ← hpr]
    cases hoptI : optI with
    | none =>
      have hnone : nextPermList l = none := by
        unfold nextPermList
        change (match optI with | none => none | some _ => _) = none
        rw [hoptI]
      have hpiv_eq : (runRes s (iterate findAscStep p (p.r - 1) (0, p.r))).2 = p.r := by
        rw [hasc_res', hbest_eq, hoptI]
        rfl
      refine ⟨⟨hbase, fun _ => ⟨hasc.1, fun hne => absurd hpiv_eq hne⟩⟩, ?_⟩
      unfold nextPermProg
      refine (Memory.FramedTriple.call (c₂ := 2 * (p.r - 1)) (ssg_read0_ft hfr) Set.Subset.rfl
        fun _ t ht _ => ?_).mono (by omega) fun _ _ h => h
      subst t
      rw [ite_eq_right (by omega)]
      refine (Memory.FramedTriple.call (c₂ := 0) (hasc.2.frame_mono (Set.empty_subset _))
        Set.Subset.rfl fun asc t ⟨ht, hasc_eq⟩ _ => ?_).mono (by dsimp only [p]; omega)
        fun _ _ h => h
      subst t
      subst hasc_eq
      dsimp only
      rw [hbest_eq, hoptI, Option.getD_none, ite_eq_left rfl]
      exact Memory.FramedTriple.pure (S := Set.Ico (permBase p) (rankBase p))
        (by
          rw [hnone]
          exact ⟨rfl, hperm⟩)
    | some piv =>
      have hpiv_lt : piv < p.r - 1 := by
        have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hoptI))
        omega
      have hpiv_eq : (runRes s (iterate findAscStep p (p.r - 1) (0, p.r))).2 = piv := by
        rw [hasc_res', hbest_eq, hoptI]
        rfl
      have hadv := nextPermAdvance_spec hbase hperm hoptI
      refine ⟨⟨hbase, fun _ => ⟨hasc.1, fun _ => by
        dsimp only
        rw [hpiv_eq, hasc_st']
        exact hadv.1⟩⟩, ?_⟩
      unfold nextPermProg
      refine (Memory.FramedTriple.call
        (c₂ := 2 * (p.r - 1) + (1 + (1 * p.r + (1 + (1 + (1 + 4 * ((p.r - (piv + 1)) / 2)))))))
        (ssg_read0_ft hfr) Set.Subset.rfl fun _ t ht _ => ?_).mono (by omega) fun _ _ h => h
      subst t
      rw [ite_eq_right (by omega)]
      refine Memory.FramedTriple.call (hasc.2.frame_mono (Set.empty_subset _)) Set.Subset.rfl
        fun asc t ⟨ht, hasc_eq⟩ _ => ?_
      subst t
      subst hasc_eq
      dsimp only
      rw [hbest_eq, hoptI, Option.getD_some, ite_eq_right (by omega)]
      exact hadv.2

end Cslib.Algorithms.WordRAM.StochasticGame
