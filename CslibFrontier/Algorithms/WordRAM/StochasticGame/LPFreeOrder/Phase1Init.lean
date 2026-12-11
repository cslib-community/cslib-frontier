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
# LP-Free SSG Phase 1: Random-Vertex Collection, Reverse CSR Construction, and Identity Permutation

Realizes and specifies Phase 1 (`initRandAndRevCSR`) of the LP-free permutation-order Simple
Stochastic Game solver over `Cslib.WordRAM.Basis.exact`: collects the random-vertex table
`rand[0..r)`, counts in-degrees, computes reverse-CSR prefix sums, scatters reverse edges into
`revEdge[0..m)`, and initializes the identity permutation `perm[0..r)` in `O(n + m)` operations.

## Main definitions and results

* `initRandAndRevCSR`, `InitRandSafe`.
* `realizes_initRandAndRevCSR`: `Basis.exact` realization certificate with zero local work.
* `initRandAndRevCSR_spec`: functional specification establishing `InputIntact`,
  `RandListIntact`, `RevCSRIntact`, and `PermIntact (List.range r)` in
  `8 * n + 7 * m + r` operations.

## Implementation notes

* `initRandAndRevCSR_spec` is decomposed into its five natural loop specifications
  (`collectRandLoop_spec`, `countInDegLoop_spec`, `prefixRevLoop_spec`, `scatterRevOuterLoop_spec`
  via `scatterRevInnerLoop_spec`, and `initPermLoop_spec`) over the named invariant structure
  `ScatterInv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev runState {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, runState, ssgScratch, memEnd, metaBase, nextMagBase,
    nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase,
    rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr,
    edgeAddr, offAddr, vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, runState, ssgScratch, memEnd, metaBase, nextMagBase,
    nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase, degBase, stratBase,
    rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd, avgRAddr, avgLAddr,
    edgeAddr, offAddr, vtypeAddr] at *
  omega))

/-! ## Program definition and `Basis.exact` realization -/

private def collectRandStep (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let u := d.2.1
  let cnt := d.2.2
  let vt ← Memory.read (vtypeAddr u)
  if vt = 4 then
    Memory.write (randBase p + cnt) u
    pure (u + 1, cnt + 1)
  else
    pure (u + 1, cnt)

private def countInDegStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let e := d.2
  let v ← Memory.read (edgeAddr p e)
  let c ← Memory.read (revOffBase p + v + 1)
  Memory.write (revOffBase p + v + 1) (c + 1)
  pure (e + 1)

private def prefixRevStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let cur ← Memory.read (revOffBase p + u)
  let nxt ← Memory.read (revOffBase p + u + 1)
  Memory.write (revCurBase p + u) cur
  Memory.write (revOffBase p + u + 1) (cur + nxt)
  pure (u + 1)

private def scatterRevInner (d : (SSGParams × ℕ) × ℕ) : Memory.Prog ℕ := do
  let p := d.1.1
  let u := d.1.2
  let e := d.2
  let v ← Memory.read (edgeAddr p e)
  let pos ← Memory.read (revCurBase p + v)
  Memory.write (revEdgeBase p + pos) u
  Memory.write (revCurBase p + v) (pos + 1)
  pure (e + 1)

private def scatterRevOuter (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let s0 ← Memory.read (offAddr p u)
  let s1 ← Memory.read (offAddr p (u + 1))
  let _ ← iterate scatterRevInner (p, u) (s1 - s0) s0
  pure (u + 1)

private def initPermStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let i := d.2
  Memory.write (permBase p + i) i
  pure (i + 1)

/-- Phase 1 memory program: collect random vertices into `rand`, initialize the identity permutation
`perm`, and build the reverse CSR `(revOff, revEdge)` in `O(n + m)` operations. -/
def initRandAndRevCSR (p : SSGParams) : Memory.Prog Unit := do
  let _ ← iterate collectRandStep p p.n (0, 0)
  let _ ← iterate countInDegStep p p.m 0
  let _ ← iterate prefixRevStep p p.n 0
  let _ ← iterate scatterRevOuter p p.n 0
  let _ ← iterate initPermStep p p.r 0
  pure ()

private abbrev CollectRandSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.r

private abbrev CountInDegSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.m ∧
    s.mem (edgeAddr d.1 d.2) < d.1.n ∧
    s.mem (revOffBase d.1 + s.mem (edgeAddr d.1 d.2) + 1) ≤ d.1.m

private abbrev PrefixRevSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (revOffBase d.1 + d.2) + s.mem (revOffBase d.1 + d.2 + 1) ≤ d.1.m

private abbrev ScatterRevInnerSafe (w : ℕ) (d : (SSGParams × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.m ∧
    s.mem (edgeAddr d.1.1 d.2) < d.1.1.n ∧
    s.mem (revCurBase d.1.1 + s.mem (edgeAddr d.1.1 d.2)) < d.1.1.m

private abbrev ScatterRevOuterSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)) ∧
    s.mem (offAddr d.1 (d.2 + 1)) ≤ d.1.m ∧
    iterationSafe scatterRevInner ScatterRevInnerSafe w (d.1, d.2)
      (s.mem (offAddr d.1 (d.2 + 1)) - s.mem (offAddr d.1 d.2)) (s.mem (offAddr d.1 d.2)) s

private abbrev InitPermSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.r

/-- Word-width and address safety precondition for `initRandAndRevCSR`. -/
def InitRandSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := runState s (iterate collectRandStep p p.n (0, 0))
  let s2 := runState s1 (iterate countInDegStep p p.m 0)
  let s3 := runState s2 (iterate prefixRevStep p p.n 0)
  let s4 := runState s3 (iterate scatterRevOuter p p.n 0)
  ssgBaseSafe w p s ∧
    iterationSafe collectRandStep CollectRandSafe w p p.n (0, 0) s ∧
    iterationSafe countInDegStep CountInDegSafe w p p.m 0 s1 ∧
    iterationSafe prefixRevStep PrefixRevSafe w p p.n 0 s2 ∧
    iterationSafe scatterRevOuter ScatterRevOuterSafe w p p.n 0 s3 ∧
    iterationSafe initPermStep InitPermSafe w p p.r 0 s4

private theorem realizes_collectRandStep :
    Realizes .exact collectRandStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.r)
      (fun _ _ => 0) := by
  unfold collectRandStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, hcnt⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_countInDegStep :
    Realizes .exact countInDegStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.m ∧
        s.mem (edgeAddr d.1 d.2) < d.1.n ∧
        s.mem (revOffBase d.1 + s.mem (edgeAddr d.1 d.2) + 1) ≤ d.1.m)
      (fun _ _ => 0) := by
  unfold countInDegStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, he, hv, hc⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_prefixRevStep :
    Realizes .exact prefixRevStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (revOffBase d.1 + d.2) + s.mem (revOffBase d.1 + d.2 + 1) ≤ d.1.m)
      (fun _ _ => 0) := by
  unfold prefixRevStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, hsum⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_scatterRevInner :
    Realizes .exact scatterRevInner WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.m ∧
        s.mem (edgeAddr d.1.1 d.2) < d.1.1.n ∧
        s.mem (revCurBase d.1.1 + s.mem (edgeAddr d.1.1 d.2)) < d.1.1.m)
      (fun _ _ => 0) := by
  unfold scatterRevInner
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, he, hv, hpos⟩ := h
    exact hw.of_le (by ssg_omega_all)

private theorem realizes_scatterRevOuter :
    Realizes .exact scatterRevOuter WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)) ∧
        s.mem (offAddr d.1 (d.2 + 1)) ≤ d.1.m ∧
        iterationSafe scatterRevInner
          (fun w' d' s' => ssgBaseSafe w' d'.1.1 s' ∧ d'.1.2 < d'.1.1.n ∧ d'.2 < d'.1.1.m ∧
            s'.mem (edgeAddr d'.1.1 d'.2) < d'.1.1.n ∧
            s'.mem (revCurBase d'.1.1 + s'.mem (edgeAddr d'.1.1 d'.2)) < d'.1.1.m)
          w (d.1, d.2) (s.mem (offAddr d.1 (d.2 + 1)) - s.mem (offAddr d.1 d.2))
          (s.mem (offAddr d.1 d.2)) s)
      (fun _ _ => 0) := by
  unfold scatterRevOuter
  realize [realizes_scatterRevInner]
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hu, hle, hlm, hiter⟩ := h
    first
    | exact hle
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_initPermStep :
    Realizes .exact initPermStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.r)
      (fun _ _ => 0) := by
  unfold initPermStep
  realize
  all_goals
    obtain ⟨⟨hw, _, _, _, _⟩, hi⟩ := h
    exact hw.of_le (by ssg_omega)

/-- `Basis.exact` realization certificate for `initRandAndRevCSR`. -/
theorem realizes_initRandAndRevCSR :
    Realizes .exact initRandAndRevCSR WordEncoding.encode WordEncoding.encode
      InitRandSafe (fun _ _ => 0) := by
  unfold initRandAndRevCSR
  realize [realizes_collectRandStep, realizes_countInDegStep, realizes_prefixRevStep,
    realizes_scatterRevOuter, realizes_initPermStep]
  all_goals
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h3 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h4 (fun _ => rfl) (fun _ _ hx => hx)
    | exact iterationSafe_imp h5 (fun _ => rfl) (fun _ _ hx => hx)

/-! ## Reverse-CSR prefix sums and per-loop specifications -/

private def revPref (G : SimpleStochasticGame) (k : ℕ) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin G.n => v.val < k), (revAdj G v).length

private theorem revPref_succ (G : SimpleStochasticGame) {k : ℕ} (hk : k < G.n) :
    revPref G (k + 1) = revPref G k + (revAdj G ⟨k, hk⟩).length := by
  have hfilt : Finset.univ.filter (fun v : Fin G.n => v.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun v : Fin G.n => v.val < k)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin G.n) ∉ Finset.univ.filter (fun v : Fin G.n => v.val < k) := by
    simp
  dsimp only [revPref]
  rw [hfilt, Finset.sum_insert hnotmem, Nat.add_comm]

private theorem revPref_le_m (G : SimpleStochasticGame) (k : ℕ) :
    revPref G k ≤ G.m :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (sum_revAdj_length G)

private theorem revPref_mono (G : SimpleStochasticGame) {a b : ℕ} (hab : a ≤ b) :
    revPref G a ≤ revPref G b :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega) (fun _ _ _ => Nat.zero_le _)

private theorem revPref_n (G : SimpleStochasticGame) : revPref G G.n = G.m := by
  have huniv : Finset.univ.filter (fun v : Fin G.n => v.val < G.n) = Finset.univ := by
    ext v
    simp
  simp only [revPref, huniv]
  exact sum_revAdj_length G

private theorem count_edges_eq_revAdj_length {inst : SSGInstance} {s : Memory.State}
    (hin : InputIntact inst s) (v : Fin inst.game.n) :
    ((List.range inst.game.m).map fun e => s.mem (edgeAddr (pInst inst) e)).count v.val =
      (revAdj inst.game v).length := by
  have haux : ∀ k (hk : k ≤ inst.game.n),
      ((List.range (ssgOffset inst.game k)).map fun e =>
          s.mem (edgeAddr (pInst inst) e)).count v.val =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n => u.val < k),
          (inst.game.adj u).count v := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [ssgOffset_zero]
    | succ k ih =>
      intro hk
      have hlt : k < inst.game.n := by omega
      rw [ssgOffset_succ inst.game hlt, List.range_add, List.map_append, List.count_append,
        ih (by omega)]
      have hseg : ((List.range (inst.game.adj ⟨k, hlt⟩).length).map fun d =>
            s.mem (edgeAddr (pInst inst) (ssgOffset inst.game k + d))) =
          (inst.game.adj ⟨k, hlt⟩).map Fin.val := by
        refine List.ext_getElem (by simp) fun d hd1 _ => ?_
        simp only [List.length_map, List.length_range] at hd1
        simp only [List.getElem_map, List.getElem_range]
        exact hin.edge ⟨k, hlt⟩ d hd1
      have hcnt : ((List.range (inst.game.adj ⟨k, hlt⟩).length).map fun d =>
            s.mem (edgeAddr (pInst inst) (ssgOffset inst.game k + d))).count v.val =
          (inst.game.adj ⟨k, hlt⟩).count v := by
        rw [hseg, List.count_map_of_injective _ _ Fin.val_injective]
      have hfilt : Finset.univ.filter (fun u : Fin inst.game.n => u.val < k + 1) =
          insert ⟨k, hlt⟩ (Finset.univ.filter (fun u : Fin inst.game.n => u.val < k)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [List.map_map, hfilt, Finset.sum_insert (by simp), Nat.add_comm]
      exact congrArg (· + _) hcnt
  have hfull := haux inst.game.n le_rfl
  rw [ssgOffset_n inst.game] at hfull
  have huniv : Finset.univ.filter (fun u : Fin inst.game.n => u.val < inst.game.n) =
      Finset.univ := by
    ext u
    simp
  rw [hfull, huniv, revAdj_length]

private theorem collectRandLoop_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀) :
    let p := pInst inst
    iterationSafe collectRandStep CollectRandSafe w p p.n (0, 0) s₀ ∧
      Memory.FramedTriple w s₀ (iterate collectRandStep p p.n (0, 0)) (2 * p.n)
        (Set.Ico (randBase p) (revOffBase p)) fun _ t => RandListIntact inst t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hpn : p.n = inst.game.n := rfl
  have ⟨hw, _, _, _, hfr⟩ := hbase
  let prefRand : ℕ → List (Fin inst.game.n) := fun k =>
    ((List.finRange inst.game.n).take k).filter fun u => inst.game.vtype u == .avg
  have hpref_len : ∀ k ≤ inst.game.n, (prefRand k).length ≤ inst.game.r := fun k _ =>
    ((List.take_sublist k (List.finRange inst.game.n)).filter _).length_le
  have hpref_succ : ∀ k (hk : k < inst.game.n),
      prefRand (k + 1) =
        if inst.game.vtype ⟨k, hk⟩ == .avg then prefRand k ++ [⟨k, hk⟩] else prefRand k := by
    intro k hk
    have htake : (List.finRange inst.game.n).take (k + 1) =
        (List.finRange inst.game.n).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
      simp [List.getElem_finRange]
    simp only [prefRand, htake, List.filter_append, List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  exact Memory.FramedTriple.iterate (w := w) (s := s₀) (d := p) (n := p.n)
    (a₀ := (0, 0)) (body := collectRandStep) (safe := CollectRandSafe) (c := 2)
    (S := Set.Ico (randBase p) (revOffBase p)) (Q := fun _ t => RandListIntact inst t)
    (fun k st t => st = (k, (prefRand k).length) ∧
      ∀ j (hj : j < (prefRand k).length), t.mem (randBase p + j) = ((prefRand k)[j]'hj).val)
    ⟨by simp [prefRand], fun j hj => by simp [prefRand] at hj⟩
    (fun k hk st t ⟨hst, hrand⟩ hmod => by
      subst hst
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      refine ⟨⟨ht_base, hk, hpref_len k (Nat.le_of_lt hk)⟩, ?_⟩
      unfold collectRandStep
      have hvt : t.mem (vtypeAddr k) = (inst.game.vtype ⟨k, hk⟩).tag := ht_in.vtype ⟨k, hk⟩
      have hvt_iff : (inst.game.vtype ⟨k, hk⟩).tag = 4 ↔ inst.game.vtype ⟨k, hk⟩ = .avg :=
        (vtype_tag_eq_iff _).2.2.2.2
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      by_cases h4 : t.mem (vtypeAddr k) = 4
      · rw [ite_eq_left h4]
        have havg : (inst.game.vtype ⟨k, hk⟩ == .avg) = true := by
          simp [hvt_iff.mp (hvt.symm.trans h4)]
        have hs := hpref_succ k hk
        rw [ite_eq_left havg] at hs
        have hlt_r : (prefRand k).length < p.r := by
          have hle := hpref_len (k + 1) hk
          rw [hs, List.length_append] at hle
          simp at hle
          omega
        refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
          (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
        refine Memory.FramedTriple.pure ⟨by rw [hs, List.length_append]; simp, fun j hj => ?_⟩
        dsimp only
        by_cases hlast : j = (prefRand k).length
        · subst hlast
          simp only [Function.update_self]
          have hget : (prefRand (k + 1))[((prefRand k).length)]'hj = ⟨k, hk⟩ := by simp [hs]
          rw [hget]
        · rw [Function.update_of_ne (by omega)]
          have hj' : j < (prefRand k).length := by
            rw [hs, List.length_append] at hj
            simp at hj
            omega
          rw [hrand j hj']
          have hget : (prefRand (k + 1))[j]'hj = (prefRand k)[j]'hj' := by
            simp [hs, List.getElem_append_left hj']
          rw [hget]
      · rw [ite_eq_right h4]
        have hnavg : ¬((inst.game.vtype ⟨k, hk⟩ == .avg) = true) := by
          simp [beq_iff_eq, ← hvt_iff, ← hvt, h4]
        have hs := hpref_succ k hk
        rw [ite_eq_right hnavg] at hs
        refine Memory.FramedTriple.pure ⟨by rw [hs], fun j hj => ?_⟩
        have hj' : j < (prefRand k).length := by rwa [hs] at hj
        rw [hrand j hj']
        have hget : (prefRand (k + 1))[j]'hj = (prefRand k)[j]'hj' := by simp [hs]
        rw [hget])
    (fun _ t ⟨_, hrand⟩ _ => by
      have hfull : prefRand p.n = inst.game.randomVertices := by
        simp only [prefRand, SimpleStochasticGame.randomVertices, hpn]
        rw [List.take_of_length_le (by simp)]
      have hget_eq : ∀ (l₁ l₂ : List (Fin inst.game.n)) (h : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length),
          l₁[i]'h1 = l₂[i]'(h ▸ h1) := fun _ _ h _ _ => by
        subst h
        rfl
      intro k
      have hk : k.val < (prefRand p.n).length := by
        rw [hfull]
        exact k.isLt
      rw [hrand k.val hk]
      simp only [SimpleStochasticGame.randomVertex]
      exact congrArg Fin.val (hget_eq _ _ hfull k.val hk))

private theorem countInDegLoop_spec {inst : SSGInstance} {w : ℕ} {s1 : Memory.State}
    (hs1_base : ssgBaseSafe w (pInst inst) s1) (hs1_in : InputIntact inst s1)
    (hs1_z : ∀ a, revOffBase (pInst inst) ≤ a → a < memEnd (pInst inst) → s1.mem a = 0) :
    let p := pInst inst
    iterationSafe countInDegStep CountInDegSafe w p p.m 0 s1 ∧
      Memory.FramedTriple w s1 (iterate countInDegStep p p.m 0) (3 * p.m)
        (Set.Ico (revOffBase p) (revCurBase p))
        fun _ t => t.mem (revOffBase p) = 0 ∧
          ∀ v : Fin inst.game.n,
            t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, _, _, hfr1⟩ := hs1_base
  exact Memory.FramedTriple.iterate (w := w) (s := s1) (d := p) (n := p.m)
    (a₀ := 0) (body := countInDegStep) (safe := CountInDegSafe) (c := 3)
    (S := Set.Ico (revOffBase p) (revCurBase p))
    (Q := fun _ t => t.mem (revOffBase p) = 0 ∧
      ∀ v : Fin inst.game.n, t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length)
    (fun k idx t => idx = k ∧ t.mem (revOffBase p) = 0 ∧
      ∀ v : Fin inst.game.n, t.mem (revOffBase p + v.val + 1) =
        ((List.range k).map fun e => s1.mem (edgeAddr p e)).count v.val)
    ⟨rfl, hs1_z _ le_rfl (by ssg_omega), fun v => by
      have hv := v.isLt
      have hz := hs1_z (revOffBase p + v.val + 1) (by ssg_omega) (by ssg_omega)
      simpa using hz⟩
    (fun k hk idx t ⟨hidx, hz0, hcnt⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hs1_in.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have hv_lt : t.mem (edgeAddr p k) < p.n := ht_in.edge_lt_n hk
      have hcnt_le : t.mem (revOffBase p + t.mem (edgeAddr p k) + 1) ≤ p.m := by
        have hcv := hcnt ⟨t.mem (edgeAddr p k), hv_lt⟩
        dsimp only at hcv
        rw [hcv]
        have := List.count_le_length (a := t.mem (edgeAddr p k))
          (l := (List.range k).map fun e => s1.mem (edgeAddr p e))
        simp only [List.length_map, List.length_range] at this
        omega
      refine ⟨⟨ht_base, hk, hv_lt, hcnt_le⟩, ?_⟩
      unfold countInDegStep
      have he_eq : t.mem (edgeAddr p k) = s1.mem (edgeAddr p k) :=
        mem_eq_of_modifies_Ico_lt hfr1 hmod (by ssg_omega) (by ssg_omega)
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.read_bind
        (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hv_lt _) 1)
          (by ssg_omega)) hfr_t) ?_
      refine Memory.FramedTriple.write_bind_of_mem
        (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hv_lt _) 1)
          (by ssg_omega)) hfr_t)
        (hw.of_le ((Nat.add_le_add_right hcnt_le 1).trans (by ssg_omega)))
        (Set.mem_Ico.mpr ⟨by ssg_omega,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left hv_lt _) 1)
            (by ssg_omega)⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, ?_, fun v => ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by omega)]
        exact hz0
      · dsimp only
        rw [List.range_succ, List.map_append, List.count_append]
        simp only [List.map_cons, List.map_nil, List.count_singleton]
        by_cases heqv : v.val = t.mem (edgeAddr p k)
        · have hcv := hcnt v
          rw [heqv, Function.update_self, ← heqv, hcv, ← he_eq, ← heqv]
          simp
        · rw [Function.update_of_ne (by omega), hcnt v, ← he_eq]
          have : (t.mem (edgeAddr p k) == v.val) = false := by simp [Ne.symm heqv]
          simp [this])
    (fun _ t ⟨_, hz0, hcnt⟩ _ => ⟨hz0, fun v => by
      rw [hcnt v]
      exact count_edges_eq_revAdj_length hs1_in v⟩)

private theorem prefixRevLoop_spec {inst : SSGInstance} {w : ℕ} {s2 : Memory.State}
    (hs2_base : ssgBaseSafe w (pInst inst) s2)
    (hs2_z0 : s2.mem (revOffBase (pInst inst)) = 0)
    (hs2_deg : ∀ v : Fin inst.game.n,
      s2.mem (revOffBase (pInst inst) + v.val + 1) = (revAdj inst.game v).length) :
    let p := pInst inst
    iterationSafe prefixRevStep PrefixRevSafe w p p.n 0 s2 ∧
      Memory.FramedTriple w s2 (iterate prefixRevStep p p.n 0) (4 * p.n)
        (Set.Ico (revOffBase p) (revEdgeBase p))
        fun _ t => (∀ u ≤ p.n, t.mem (revOffBase p + u) = revPref inst.game u) ∧
          (∀ u < p.n, t.mem (revCurBase p + u) = revPref inst.game u) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hw : Fits w (memEnd p + 8) := hs2_base.1
  exact Memory.FramedTriple.iterate (w := w) (s := s2) (d := p) (n := p.n)
    (a₀ := 0) (body := prefixRevStep) (safe := PrefixRevSafe) (c := 4)
    (S := Set.Ico (revOffBase p) (revEdgeBase p))
    (Q := fun _ t => (∀ u ≤ p.n, t.mem (revOffBase p + u) = revPref inst.game u) ∧
      (∀ u < p.n, t.mem (revCurBase p + u) = revPref inst.game u))
    (fun k idx t => idx = k ∧
      (∀ u ≤ k, t.mem (revOffBase p + u) = revPref inst.game u) ∧
      (∀ v : Fin inst.game.n, k ≤ v.val →
        t.mem (revOffBase p + v.val + 1) = (revAdj inst.game v).length) ∧
      (∀ u < k, t.mem (revCurBase p + u) = revPref inst.game u))
    ⟨rfl, fun u hu => by
        have hu0 : u = 0 := Nat.eq_zero_of_le_zero hu
        subst hu0
        simpa [revPref] using hs2_z0,
      fun v _ => hs2_deg v, fun _ hu => by omega⟩
    (fun k hk idx t ⟨hidx, hoff, hrem, hcur⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs2_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have h1 : t.mem (revOffBase p + k) = revPref inst.game k := hoff k le_rfl
      have h2 : t.mem (revOffBase p + k + 1) = (revAdj inst.game ⟨k, hk⟩).length :=
        hrem ⟨k, hk⟩ le_rfl
      have hsum_le : t.mem (revOffBase p + k) + t.mem (revOffBase p + k + 1) ≤ p.m := by
        rw [h1, h2, ← revPref_succ inst.game hk]
        exact revPref_le_m inst.game (k + 1)
      refine ⟨⟨ht_base, hk, hsum_le⟩, ?_⟩
      unfold prefixRevStep
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le ((Nat.le_add_right _ _).trans (hsum_le.trans (by ssg_omega))))
        (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (hsum_le.trans (by ssg_omega)))
        (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, fun u hu => ?_, fun v hv => ?_, fun u hu => ?_⟩
      · dsimp only
        by_cases huk : u = k + 1
        · subst huk
          have heq_addr : revOffBase p + (k + 1) = revOffBase p + k + 1 := by omega
          rw [heq_addr, Function.update_self, h1, h2, revPref_succ inst.game hk]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
          exact hoff u (by omega)
      · have := v.isLt
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
        exact hrem v (by omega)
      · dsimp only
        rw [Function.update_of_ne (by ssg_omega)]
        by_cases huk : u = k
        · subst huk
          simp [h1]
        · rw [Function.update_of_ne (by omega)]
          exact hcur u (by omega))
    (fun _ t ⟨_, hoff, _, hcur⟩ _ => ⟨hoff, hcur⟩)

private def writtenBefore (G : SimpleStochasticGame) (u k : ℕ) (v : Fin G.n) : ℕ :=
  (∑ w ∈ Finset.univ.filter (fun w : Fin G.n => w.val < u), (G.adj w).count v) +
    if hu : u < G.n then ((G.adj ⟨u, hu⟩).take k).count v else 0

private structure ScatterInv (inst : SSGInstance) (u k : ℕ) (t : Memory.State) : Prop where
  cur_eq : ∀ v : Fin inst.game.n,
    t.mem (revCurBase (pInst inst) + v.val) =
      revPref inst.game v.val + writtenBefore inst.game u k v
  edge_lt : ∀ v : Fin inst.game.n, ∀ d < writtenBefore inst.game u k v,
    t.mem (revEdgeBase (pInst inst) + (revPref inst.game v.val + d)) < (pInst inst).n
  edge_count : ∀ v w : Fin inst.game.n,
    ((List.range (writtenBefore inst.game u k v)).map fun d =>
      t.mem (revEdgeBase (pInst inst) + (revPref inst.game v.val + d))).count w.val =
    if w.val < u then (inst.game.adj w).count v
    else if _ : w.val = u then ((inst.game.adj w).take k).count v else 0

private theorem writtenBefore_le (G : SimpleStochasticGame) (u k : ℕ) (v : Fin G.n) :
    writtenBefore G u k v ≤ (revAdj G v).length := by
  rw [revAdj_length]
  dsimp only [writtenBefore]
  split_ifs with hlt
  · have htake_le : ((G.adj ⟨u, hlt⟩).take k).count v ≤ (G.adj ⟨u, hlt⟩).count v :=
      (List.take_sublist k _).count_le v
    have hfilt : Finset.univ.filter (fun w : Fin G.n => w.val < u + 1) =
        insert ⟨u, hlt⟩ (Finset.univ.filter (fun w : Fin G.n => w.val < u)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hle_univ := Finset.sum_le_univ_sum_of_nonneg
      (f := fun w : Fin G.n => (G.adj w).count v) (fun _ => Nat.zero_le _)
      (s := Finset.univ.filter fun w : Fin G.n => w.val < u + 1)
    rw [hfilt, Finset.sum_insert (by simp)] at hle_univ
    omega
  · rw [Nat.add_zero]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private theorem writtenBefore_step (G : SimpleStochasticGame) {u k : ℕ} (hu : u < G.n)
    (hk : k < (G.adj ⟨u, hu⟩).length) (v' : Fin G.n) :
    writtenBefore G u (k + 1) v' =
      writtenBefore G u k v' + if v' = (G.adj ⟨u, hu⟩)[k]'hk then 1 else 0 := by
  let v := (G.adj ⟨u, hu⟩)[k]'hk
  dsimp only [writtenBefore]
  rw [dite_eq_left hu, dite_eq_left hu, List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.count_append, List.count_singleton]
  by_cases hvv : v' = v
  · subst hvv
    simp [v]
    omega
  · have : (v == v') = false := by simp [Ne.symm hvv]
    simp [v, hvv, this]

private theorem writtenBefore_shift (G : SimpleStochasticGame) {u : ℕ} (hu : u < G.n)
    (v : Fin G.n) :
    writtenBefore G (u + 1) 0 v = writtenBefore G u (G.adj ⟨u, hu⟩).length v := by
  dsimp only [writtenBefore]
  have hfilt : Finset.univ.filter (fun w : Fin G.n => w.val < u + 1) =
      insert ⟨u, hu⟩ (Finset.univ.filter (fun w : Fin G.n => w.val < u)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), dite_eq_left hu, List.take_length]
  split_ifs <;> simp [Nat.add_comm]

private theorem ScatterInv.shift {inst : SSGInstance} {u : ℕ} (hu : u < inst.game.n)
    {t' : Memory.State} (h : ScatterInv inst u (inst.game.adj ⟨u, hu⟩).length t') :
    ScatterInv inst (u + 1) 0 t' := by
  refine ⟨fun v => by rw [writtenBefore_shift inst.game hu v]; exact h.cur_eq v,
    fun v d hd => h.edge_lt v d (by rwa [← writtenBefore_shift inst.game hu v]), fun v w => ?_⟩
  rw [writtenBefore_shift inst.game hu v, h.edge_count v w]
  by_cases hw_lt : w.val < u
  · rw [ite_eq_left hw_lt, ite_eq_left (by omega : w.val < u + 1)]
  · rw [ite_eq_right hw_lt]
    by_cases hw_eq : w.val = u
    · rw [dite_eq_left hw_eq, ite_eq_left (by omega : w.val < u + 1)]
      have hw_fin : w = ⟨u, hu⟩ := Fin.ext hw_eq
      rw [hw_fin, List.take_length]
    · rw [dite_eq_right hw_eq, ite_eq_right (by omega : ¬w.val < u + 1)]
      split_ifs <;> simp

private theorem scatterRevInner_step_spec {inst : SSGInstance} {w u k : ℕ} {t' : Memory.State}
    (hu : u < inst.game.n) (hk : k < (inst.game.adj ⟨u, hu⟩).length)
    (ht'_base : ssgBaseSafe w (pInst inst) t') (ht'_in : InputIntact inst t')
    (hsc : ScatterInv inst u k t') :
    let p := pInst inst
    let e := ssgOffset inst.game u + k
    ScatterRevInnerSafe w ((p, u), e) t' ∧
      Memory.FramedTriple w t' (scatterRevInner ((p, u), e)) 4
        (Set.Ico (revCurBase p) (permBase p))
        fun e' t'' => e' = ssgOffset inst.game u + (k + 1) ∧ ScatterInv inst u (k + 1) t'' := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, _, _, hfr_t'⟩ := ht'_base
  have he_lt_m : ssgOffset inst.game u + k < p.m := by
    have h1 := ssgOffset_succ inst.game hu
    have h2 := ssgOffset_le_m (G := inst.game) (u := u + 1) hu
    omega
  let v : Fin inst.game.n := (inst.game.adj ⟨u, hu⟩)[k]'hk
  have hv_eq : t'.mem (edgeAddr p (ssgOffset inst.game u + k)) = v.val := ht'_in.edge ⟨u, hu⟩ k hk
  have hwb_lt : writtenBefore inst.game u k v < (revAdj inst.game v).length := by
    have hle := writtenBefore_le inst.game u (k + 1) v
    rw [writtenBefore_step inst.game hu hk v, ite_eq_left rfl] at hle
    omega
  have hpos_eq : t'.mem (revCurBase p + v.val) =
      revPref inst.game v.val + writtenBefore inst.game u k v := hsc.cur_eq v
  have hpos_lt_m : t'.mem (revCurBase p + v.val) < p.m := by
    rw [hpos_eq]
    have h1 := revPref_succ inst.game v.isLt
    have h2 := revPref_le_m inst.game (v.val + 1)
    rw [Fin.eta v v.isLt] at h1
    change revPref inst.game (v.val + 1) ≤ p.m at h2
    omega
  refine ⟨⟨ht'_base, hu, he_lt_m, by rw [hv_eq]; exact v.isLt, by rw [hv_eq]; exact hpos_lt_m⟩, ?_⟩
  unfold scatterRevInner
  have hdisj_slot : ∀ {v' : Fin inst.game.n} {d : ℕ},
      v' ≠ v → d < writtenBefore inst.game u k v' →
      revEdgeBase p + (revPref inst.game v'.val + d) ≠
        revEdgeBase p + (revPref inst.game v.val + writtenBefore inst.game u k v) := by
    intro v' d hvv hd
    have hd' : d < (revAdj inst.game v').length :=
      lt_of_lt_of_le hd (writtenBefore_le inst.game u k v')
    have hne_val : v'.val ≠ v.val := fun h => hvv (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · have h1 := revPref_succ inst.game v'.isLt
      rw [Fin.eta v' v'.isLt] at h1
      have h2 := revPref_mono inst.game (Nat.succ_le_of_lt hlt)
      exact Nat.ne_of_lt (Nat.add_lt_add_left
        (lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left hd' _) (h2.trans (Nat.le_add_right _ _))) _)
    · have h1 := revPref_succ inst.game v.isLt
      rw [Fin.eta v v.isLt] at h1
      have h2 := revPref_mono inst.game (Nat.succ_le_of_lt hlt)
      exact (Nat.ne_of_lt (Nat.add_lt_add_left
        (lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left hwb_lt _)
          (h2.trans (Nat.le_add_right _ _))) _)).symm
  refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
  rw [hv_eq]
  have hv_isLt := v.isLt
  refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
  refine Memory.FramedTriple.write_bind_of_mem
    (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt_m _) (by ssg_omega)) hfr_t')
    (hw.of_le (by ssg_omega))
    (Set.mem_Ico.mpr ⟨by ssg_omega,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt_m _) (by ssg_omega)⟩) ?_
  refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
    (hw.of_le ((Nat.succ_le_of_lt hpos_lt_m).trans (by ssg_omega)))
    (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
  let m' := Function.update
    (Function.update t'.mem (revEdgeBase p + t'.mem (revCurBase p + v.val)) u)
    (revCurBase p + v.val) (t'.mem (revCurBase p + v.val) + 1)
  have hupd_eq : ∀ v' : Fin inst.game.n, ∀ d < writtenBefore inst.game u k v',
      m' (revEdgeBase p + (revPref inst.game v'.val + d)) =
      t'.mem (revEdgeBase p + (revPref inst.game v'.val + d)) := fun v' d hd => by
    dsimp only [m']
    rw [Function.update_of_ne (by ssg_omega)]
    by_cases hvv : v' = v
    · subst hvv
      rw [Function.update_of_ne (by rw [hpos_eq]; omega)]
    · rw [Function.update_of_ne (hpos_eq ▸ hdisj_slot hvv hd)]
  refine Memory.FramedTriple.pure ⟨by omega, fun v' => ?_, fun v' d hd => ?_, fun v' w' => ?_⟩
  · change m' (revCurBase p + v'.val) =
      revPref inst.game v'.val + writtenBefore inst.game u (k + 1) v'
    dsimp only [m']
    rw [writtenBefore_step inst.game hu hk v']
    by_cases hvv : v' = v
    · subst hvv
      simp [v, hpos_eq]
      omega
    · rw [Function.update_of_ne (by intro h; apply hvv; exact Fin.ext (by omega)),
        Function.update_of_ne (by ssg_omega), hsc.cur_eq v']
      simp [v, hvv]
  · change m' (revEdgeBase p + (revPref inst.game v'.val + d)) < inst.game.n
    dsimp only [m']
    rw [Function.update_of_ne (by ssg_omega)]
    rw [writtenBefore_step inst.game hu hk v'] at hd
    by_cases hvv : v' = v
    · subst hvv
      by_cases hlast : d = writtenBefore inst.game u k v
      · subst hlast
        rw [hpos_eq, Function.update_self]
        exact hu
      · rw [Function.update_of_ne (by rw [hpos_eq]; omega)]
        have hcond : (if v = (inst.game.adj ⟨u, hu⟩)[k]'hk then 1 else 0) = 1 := ite_eq_left rfl
        rw [hcond] at hd
        exact hsc.edge_lt v d (by omega)
    · simp only [v, hvv, ite_false, Nat.add_zero] at hd
      rw [Function.update_of_ne (hpos_eq ▸ hdisj_slot hvv hd)]
      exact hsc.edge_lt v' d hd
  · change ((List.range (writtenBefore inst.game u (k + 1) v')).map fun d =>
        m' (revEdgeBase p + (revPref inst.game v'.val + d))).count w'.val = _
    rw [writtenBefore_step inst.game hu hk v']
    have hpref_map : ((List.range (writtenBefore inst.game u k v')).map fun d =>
          m' (revEdgeBase p + (revPref inst.game v'.val + d))) =
        ((List.range (writtenBefore inst.game u k v')).map fun d =>
          t'.mem (revEdgeBase p + (revPref inst.game v'.val + d))) :=
      List.map_congr_left fun d hd => hupd_eq v' d (List.mem_range.mp hd)
    by_cases hvv : v' = v
    · subst hvv
      simp only [v, ite_true, List.range_succ, List.map_append, List.count_append,
        List.map_cons, List.map_nil, List.count_singleton]
      rw [hpref_map, hsc.edge_count v w']
      have hlast_val :
          m' (revEdgeBase p + (revPref inst.game v.val + writtenBefore inst.game u k v)) = u := by
        dsimp only [m']
        rw [Function.update_of_ne (by ssg_omega), hpos_eq, Function.update_self]
      rw [hlast_val]
      by_cases hw_lt : w'.val < u
      · rw [ite_eq_left hw_lt, ite_eq_left hw_lt]
        have : (u == w'.val) = false := by
          simp
          omega
        simp [this, v]
      · rw [ite_eq_right hw_lt, ite_eq_right hw_lt]
        by_cases hw_eq : w'.val = u
        · rw [dite_eq_left hw_eq, dite_eq_left hw_eq]
          have hw_fin : w' = ⟨u, hu⟩ := Fin.ext hw_eq
          rw [hw_fin, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
            List.count_append, List.count_singleton]
          simp [v]
        · rw [dite_eq_right hw_eq, dite_eq_right hw_eq]
          have : (u == w'.val) = false := by
            simp
            omega
          simp [this]
    · simp only [v, hvv, ite_false, Nat.add_zero]
      rw [hpref_map, hsc.edge_count v' w']
      by_cases hw_lt : w'.val < u
      · simp [hw_lt]
      · rw [ite_eq_right hw_lt, ite_eq_right hw_lt]
        by_cases hw_eq : w'.val = u
        · rw [dite_eq_left hw_eq, dite_eq_left hw_eq]
          have hw_fin : w' = ⟨u, hu⟩ := Fin.ext hw_eq
          rw [hw_fin, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
            List.count_append, List.count_singleton]
          have hneq : ((inst.game.adj ⟨u, hu⟩)[k]'hk == v') = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm hvv)
          simp [hneq]
        · simp [hw_eq]

private theorem scatterRevOuterLoop_spec {inst : SSGInstance} {w : ℕ} {s3 : Memory.State}
    (hs3_base : ssgBaseSafe w (pInst inst) s3) (hs3_in : InputIntact inst s3)
    (hs3_off : ∀ u ≤ (pInst inst).n, s3.mem (revOffBase (pInst inst) + u) = revPref inst.game u)
    (hs3_cur : ∀ u < (pInst inst).n, s3.mem (revCurBase (pInst inst) + u) = revPref inst.game u) :
    let p := pInst inst
    iterationSafe scatterRevOuter ScatterRevOuterSafe w p p.n 0 s3 ∧
      Memory.FramedTriple w s3 (iterate scatterRevOuter p p.n 0) (2 * p.n + 4 * p.m)
        (Set.Ico (revCurBase p) (permBase p)) fun _ t => RevCSRIntact inst t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr3 : memEnd p ≤ s3.frontier := hs3_base.2.2.2.2
  have hsum_L4 : (∑ u ∈ Finset.range p.n,
      if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2) =
      2 * p.n + 4 * p.m := by
    have h1 : (∑ u ∈ Finset.range p.n,
        if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2) =
        ∑ u : Fin inst.game.n, (2 + 4 * (inst.game.adj u).length) := by
      rw [← Fin.sum_univ_eq_sum_range (fun u =>
        if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2) inst.game.n]
      exact Finset.sum_congr rfl fun u _ => by simp [u.isLt]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    simp [SimpleStochasticGame.m, p, Nat.mul_comm]
  have hL4 := Memory.FramedTriple.iterate_sum (w := w) (s := s3) (d := p) (n := p.n)
    (a₀ := 0) (body := scatterRevOuter) (safe := ScatterRevOuterSafe)
    (cost := fun u => if hu : u < inst.game.n then 2 + 4 * (inst.game.adj ⟨u, hu⟩).length else 2)
    (S := Set.Ico (revCurBase p) (permBase p)) (Q := fun _ t => RevCSRIntact inst t)
    (fun u idx t => idx = u ∧ ScatterInv inst u 0 t)
    ⟨rfl,
      fun v => by simpa [writtenBefore] using hs3_cur v.val v.isLt,
      fun v d hd => by simp [writtenBefore] at hd,
      fun v w => by simp [writtenBefore]⟩
    (fun u hu idx t ⟨hidx, hsc⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs3_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hs3_in.of_modifies_Ico hfr3 hmod (by ssg_omega)
      have hs0_eq : t.mem (offAddr p u) = ssgOffset inst.game u := ht_in.off ⟨u, by omega⟩
      have hs1_eq : t.mem (offAddr p (u + 1)) = ssgOffset inst.game (u + 1) :=
        ht_in.off ⟨u + 1, by omega⟩
      have hdiff : ssgOffset inst.game (u + 1) - ssgOffset inst.game u =
          (inst.game.adj ⟨u, hu⟩).length := by
        rw [ssgOffset_succ inst.game hu]
        omega
      have hinner := Memory.FramedTriple.iterate (w := w) (s := t) (d := (p, u))
        (n := (inst.game.adj ⟨u, hu⟩).length) (a₀ := ssgOffset inst.game u)
        (body := scatterRevInner) (safe := ScatterRevInnerSafe) (c := 4)
        (S := Set.Ico (revCurBase p) (permBase p))
        (Q := fun _ t' => ScatterInv inst u (inst.game.adj ⟨u, hu⟩).length t')
        (fun k e t' => e = ssgOffset inst.game u + k ∧ ScatterInv inst u k t')
        ⟨by omega, hsc⟩
        (fun k hk e t' ⟨he, hsc'⟩ hmod' => by
          subst e
          exact scatterRevInner_step_spec hu hk (ssgBaseSafe_of_modifies ht_base hmod')
            (ht_in.of_modifies_Ico hfr_t hmod' (by ssg_omega)) hsc')
        (fun _ _ ⟨_, hsc'⟩ _ => hsc')
      refine ⟨⟨ht_base, hu, by rw [hs0_eq, hs1_eq]; exact ssgOffset_mono (by omega),
        by rw [hs1_eq]; exact ssgOffset_le_m hu,
        by rw [hs0_eq, hs1_eq, hdiff]; exact hinner.1⟩, ?_⟩
      unfold scatterRevOuter
      refine (Memory.FramedTriple.call (c₂ := 1 + 4 * (inst.game.adj ⟨u, hu⟩).length)
        (ssg_read_ft hfr_t (by ssg_omega) hs0_eq) Set.Subset.rfl fun v0 t' ⟨hv0, ht'⟩ _ => ?_).mono
        (by rw [dite_eq_left hu]; omega) fun _ _ h => h
      subst v0
      subst t'
      refine Memory.FramedTriple.call (ssg_read_ft hfr_t (by ssg_omega) hs1_eq)
        Set.Subset.rfl fun v1 t' ⟨hv1, ht'⟩ _ => ?_
      subst v1
      subst t'
      rw [hdiff]
      refine (Memory.FramedTriple.call (c₂ := 0) hinner.2 Set.Subset.rfl
        fun _ t' hsc' _ => ?_).mono (by omega) fun _ _ h => h
      exact Memory.FramedTriple.pure (S := Set.Ico (revCurBase p) (permBase p))
        ⟨rfl, hsc'.shift hu⟩)
    (fun _ t ⟨_, hsc⟩ hmod => by
      have hoff : ∀ u ≤ p.n, t.mem (revOffBase p + u) = revPref inst.game u := fun u hu => by
        rw [mem_eq_of_modifies_Ico_lt hfr3 hmod (by ssg_omega) (by ssg_omega)]
        exact hs3_off u hu
      have hwb_full : ∀ v : Fin inst.game.n,
          writtenBefore inst.game p.n 0 v = (revAdj inst.game v).length := by
        intro v
        dsimp only [writtenBefore]
        rw [dite_eq_right (by omega : ¬p.n < inst.game.n), Nat.add_zero]
        have huniv : Finset.univ.filter (fun w : Fin inst.game.n => w.val < p.n) = Finset.univ := by
          ext w
          simp [p]
        rw [huniv, revAdj_length]
      refine ⟨by simpa [revPref] using hoff 0 (Nat.zero_le _),
        fun v => by
          rw [hoff (v.val + 1) v.isLt, hoff v.val (Nat.le_of_lt v.isLt),
            revPref_succ inst.game v.isLt],
        by rw [hoff p.n le_rfl, revPref_n inst.game],
        fun e he => by
          have hslot : ∀ n' ≤ inst.game.n, e < revPref inst.game n' →
              ∃ (v : Fin inst.game.n) (d : ℕ), d < (revAdj inst.game v).length ∧
                revPref inst.game v.val + d = e := by
            intro n'
            induction n' with
            | zero =>
              intro _ h
              simp [revPref] at h
            | succ n' ih =>
              intro hn' hlt
              by_cases hp : e < revPref inst.game n'
              · exact ih (by omega) hp
              · have hlt' : n' < inst.game.n := by omega
                have hge : revPref inst.game n' ≤ e := Nat.le_of_not_lt hp
                rw [revPref_succ inst.game hlt'] at hlt
                exact ⟨⟨n', hlt'⟩, e - revPref inst.game n', Nat.sub_lt_left_of_lt_add hge hlt,
                  Nat.add_sub_of_le hge⟩
          obtain ⟨v, d, hd, rfl⟩ := hslot inst.game.n le_rfl (by rwa [revPref_n inst.game])
          exact hsc.edge_lt v d (by rw [hwb_full v]; exact hd),
        fun v u => by
          dsimp only
          rw [hoff v.val (Nat.le_of_lt v.isLt), hoff (v.val + 1) v.isLt,
            revPref_succ inst.game v.isLt, Nat.add_sub_cancel_left]
          have h := hsc.edge_count v u
          rw [hwb_full v, ite_eq_left u.isLt] at h
          exact h⟩)
  exact ⟨hL4.1, hL4.2.mono (by rw [hsum_L4]) fun _ _ h => h⟩

private theorem initPermLoop_spec {inst : SSGInstance} {w : ℕ} {s4 : Memory.State}
    (hs4_base : ssgBaseSafe w (pInst inst) s4) :
    let p := pInst inst
    iterationSafe initPermStep InitPermSafe w p p.r 0 s4 ∧
      Memory.FramedTriple w s4 (iterate initPermStep p p.r 0) (1 * p.r)
        (Set.Ico (permBase p) (rankBase p))
        fun _ t => PermIntact inst (List.range inst.game.r) t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hw : Fits w (memEnd p + 8) := hs4_base.1
  exact Memory.FramedTriple.iterate
    (fun k idx t => idx = k ∧ ∀ i < k, t.mem (permBase p + i) = i)
    ⟨rfl, fun _ h => by omega⟩
    (fun k hk idx t ⟨hidx, hdone⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hs4_base hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      refine ⟨⟨ht_base, hk⟩, ?_⟩
      unfold initPermStep
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, fun i hi => ?_⟩
      dsimp only
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Function.update_of_ne (by omega)]
        exact hdone i (by omega))
    (fun _ t ⟨_, hdone⟩ _ => ⟨List.Perm.refl _, fun i hi => by
      rw [hdone i hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)]
      simp⟩)

/-- Functional and `O(n + m)` cost specification for `initRandAndRevCSR`. -/
theorem initRandAndRevCSR_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hzero : ∀ a, inEnd (pInst inst) ≤ a → a < memEnd (pInst inst) → s₀.mem a = 0) :
    InitRandSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (initRandAndRevCSR (pInst inst))
        (8 * inst.game.n + 7 * inst.game.m + inst.game.r)
        (Set.Ico (inEnd (pInst inst)) (rankBase (pInst inst)))
        fun _ t =>
          InputIntact inst t ∧ RandListIntact inst t ∧ RevCSRIntact inst t ∧
            PermIntact inst (List.range inst.game.r) t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr := hbase.2.2.2.2
  have hL1 := collectRandLoop_spec hbase hin
  let s1 := runState s₀ (iterate collectRandStep p p.n (0, 0))
  obtain ⟨hmod1, hpost1⟩ := framedTriple_runState_modifies_post hL1.2
  have hs1_base := ssgBaseSafe_of_modifies hbase hmod1
  have hfr1 := hs1_base.2.2.2.2
  have hs1_in := hin.of_modifies_Ico hfr hmod1 (by ssg_omega)
  have hs1_z : ∀ a, revOffBase p ≤ a → a < memEnd p → s1.mem a = 0 := fun a h1 h2 => by
    rw [mem_eq_of_modifies_Ico_ge hfr hmod1 h2 h1]
    exact hzero a (le_trans (by ssg_omega) h1) h2
  have hL2 := countInDegLoop_spec hs1_base hs1_in hs1_z
  let s2 := runState s1 (iterate countInDegStep p p.m 0)
  obtain ⟨hmod2, hs2_z0, hs2_deg⟩ := framedTriple_runState_modifies_post hL2.2
  have hs2_base := ssgBaseSafe_of_modifies hs1_base hmod2
  have hfr2 := hs2_base.2.2.2.2
  have hs2_in := hs1_in.of_modifies_Ico hfr1 hmod2 (by ssg_omega)
  have hL3 := prefixRevLoop_spec hs2_base hs2_z0 hs2_deg
  let s3 := runState s2 (iterate prefixRevStep p p.n 0)
  obtain ⟨hmod3, hs3_off, hs3_cur⟩ := framedTriple_runState_modifies_post hL3.2
  have hs3_base := ssgBaseSafe_of_modifies hs2_base hmod3
  have hfr3 := hs3_base.2.2.2.2
  have hs3_in := hs2_in.of_modifies_Ico hfr2 hmod3 (by ssg_omega)
  have hL4 := scatterRevOuterLoop_spec hs3_base hs3_in hs3_off hs3_cur
  let s4 := runState s3 (iterate scatterRevOuter p p.n 0)
  obtain ⟨hmod4, hpost4⟩ := framedTriple_runState_modifies_post hL4.2
  have hs4_base := ssgBaseSafe_of_modifies hs3_base hmod4
  have hfr4 := hs4_base.2.2.2.2
  have hL5 := initPermLoop_spec hs4_base
  obtain ⟨hmod5, hpost5⟩ := framedTriple_runState_modifies_post hL5.2
  refine ⟨⟨hbase, hL1.1, hL2.1, hL3.1, hL4.1, hL5.1⟩, ?_⟩
  unfold initRandAndRevCSR
  have h_in5 := (hs3_in.of_modifies_Ico hfr3 hmod4 (by ssg_omega)).of_modifies_Ico hfr4 hmod5
    (by ssg_omega)
  have h_rl5 := (((hpost1.of_modifies_Ico hfr1 hmod2 le_rfl).of_modifies_Ico hfr2 hmod3
    le_rfl).of_modifies_Ico hfr3 hmod4 (by ssg_omega)).of_modifies_Ico hfr4 hmod5 (by ssg_omega)
  have h_rev5 := hpost4.of_modifies_Ico hfr4 hmod5 le_rfl
  refine (Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate countInDegStep p p.m 0
    let _ ← iterate prefixRevStep p p.n 0
    let _ ← iterate scatterRevOuter p p.n 0
    let _ ← iterate initPermStep p p.r 0
    pure ()) hL1.2 (Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)) <|
    Memory.FramedTriple.seq (k := fun _ => do
      let _ ← iterate prefixRevStep p p.n 0
      let _ ← iterate scatterRevOuter p p.n 0
      let _ ← iterate initPermStep p p.r 0
      pure ()) hL2.2 (Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)) <|
    Memory.FramedTriple.seq (k := fun _ => do
      let _ ← iterate scatterRevOuter p p.n 0
      let _ ← iterate initPermStep p p.r 0
      pure ()) hL3.2 (Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)) <|
    Memory.FramedTriple.seq (k := fun _ => do
      let _ ← iterate initPermStep p p.r 0
      pure ()) hL4.2 (Set.Ico_subset_Ico (by ssg_omega) (by ssg_omega)) <|
    Memory.FramedTriple.seq (c₂ := 0) (k := fun _ => pure ()) hL5.2
      (Set.Ico_subset_Ico (by ssg_omega) le_rfl) <|
    Memory.FramedTriple.pure (S := Set.Ico (inEnd p) (rankBase p))
      ⟨h_in5, h_rl5, h_rev5, hpost5⟩).mono (by ssg_omega) fun _ _ h => h

end Cslib.Algorithms.WordRAM.StochasticGame
