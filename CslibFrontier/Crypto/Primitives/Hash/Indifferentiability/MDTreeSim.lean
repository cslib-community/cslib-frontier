/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD

import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Shared Merkle–Damgård Tree-Simulator Core

This module factors the tree-tracking simulator state, two-phase coupled state, partial table
walks, tree update helper, and pending-message counter shared across Merkle–Damgård
indifferentiability proofs (`PrefixFreeMD*` and `EnvelopedMD*`).

## Main definitions

* `Cslib.Crypto.MDIndiffSimState`: recorded compression table and partial reachable-node path tree.
* `Cslib.Crypto.MDIndiffCoupledState`, `Cslib.Crypto.mdIndiffCoupledInit`: two-phase coupled state
  and initial state rooted at `iv`.
* `Cslib.Crypto.mdIndiffUpdateTree`, `Cslib.Crypto.mdIndiffStepHMiss`,
  `Cslib.Crypto.mdIndiffStepLeafMiss`: shared tree and coupled-state update helpers.
* `Cslib.Crypto.mdIndiffWalk`: partial Merkle–Damgård compression walk along a recorded table.
* `Cslib.Crypto.mdIndiffPendingCount`: number of cached `F`-queries whose walk is incomplete.

## Main results

* `Cslib.Crypto.mdIndiffWalk_concat`, `Cslib.Crypto.mdIndiffWalk_mono_of_sub`,
  `Cslib.Crypto.mdIndiffWalk_eq_some_mdEval`, `Cslib.Crypto.mdIndiffWalk_cons_preserve`:
  structural lemmas for partial Merkle–Damgård table walks.
* `Cslib.Crypto.mdIndiffUpdateTree_eq_some_iff`: exact characterization of `mdIndiffUpdateTree`
  when inserting a fresh node.
* `Cslib.Crypto.mdIndiffPendingCount_leaf_hit`: decrementing the pending count when a leaf
  completion finishes a previously cached message.
-/

public section

namespace Cslib.Crypto

/-! ### Tree-tracking simulator state and coupled state -/

/-- State of a Merkle–Damgård tree-tracking simulator: recorded compression table `table` and
partial path map `tree` assigning block sequences to reachable chaining values. -/
structure MDIndiffSimState (H B : Type) where
  /-- Recorded compression input-output pairs. -/
  table : List ((H × B) × H)
  /-- Path label for each node reachable from the root IV. -/
  tree : H → Option (List B)

/-- Two-phase coupled state shared by Merkle–Damgård indifferentiability proofs. -/
structure MDIndiffCoupledState (M H B : Type) where
  /-- Lazy cache for the ideal random oracle `F`. -/
  cacheF : List (M × H)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded compression input-output pairs `((h, b), h')`. -/
  table : List ((H × B) × H)
  /-- Partial tree map assigning block paths to reachable chaining values. -/
  tree : H → Option (List B)
  /-- Collision bad-event flag. -/
  bad : Bool

/-- Initial coupled state with root `iv` mapped to `[]`. -/
@[expose] def mdIndiffCoupledInit {M H B : Type} [DecidableEq H] (iv : H) :
    MDIndiffCoupledState M H B :=
  ⟨[], [], [], fun h => if h = iv then some [] else none, false⟩

/-- Update `tree` upon recording a fresh transition from `p` to `y`. -/
@[expose] def mdIndiffUpdateTree {H B : Type} [DecidableEq H]
    (tree : H → Option (List B)) (p : H × B) (y : H) : H → Option (List B) :=
  match tree p.1 with
  | some pref =>
    match tree y with
    | some _ => tree
    | none => Function.update tree y (some (pref ++ [p.2]))
  | none => tree

/-- Coupled state update after an uncached `H(m)` query returning `z`. -/
@[expose] def mdIndiffStepHMiss {M H B : Type} (st : MDIndiffCoupledState M H B) (m : M) (z : H) :
    MDIndiffCoupledState M H B :=
  { st with cacheF := (m, z) :: st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh leaf compression call `p` decoding to uncached `m`. -/
@[expose] def mdIndiffStepLeafMiss {M H B : Type} (st : MDIndiffCoupledState M H B)
    (p : H × B) (m : M) (y : H) : MDIndiffCoupledState M H B :=
  { st with cacheF := (m, y) :: st.cacheF, table := (p, y) :: st.table }

theorem mdIndiffUpdateTree_eq_some_iff {H B : Type} [DecidableEq H]
    {tree : H → Option (List B)} {p : H × B} {y : H} (hy : tree y = none)
    {v : H} {blks : List B} :
    mdIndiffUpdateTree tree p y v = some blks ↔
      tree v = some blks ∨ (v = y ∧ ∃ pref, tree p.1 = some pref ∧ blks = pref ++ [p.2]) := by
  unfold mdIndiffUpdateTree
  cases htp : tree p.1 with
  | none => simp
  | some pref =>
    simp only [hy]
    by_cases hvy : v = y <;> simp [hvy, Function.update_of_ne, hy, eq_comm]

/-! ### Partial table walks and pending count -/

/-- Follow a sequence of compression calls along recorded table `T` from chaining value `h`. -/
@[expose] def mdIndiffWalk {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) : H → List B → Option H
  | h, [] => some h
  | h, b :: bs => (T.lookup (h, b)).bind fun h' => mdIndiffWalk T h' bs

private theorem mdIndiffWalk_append {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) (h : H) (a b : List B) :
    mdIndiffWalk T h (a ++ b) = (mdIndiffWalk T h a).bind fun h' => mdIndiffWalk T h' b := by
  induction a generalizing h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, mdIndiffWalk]
    cases T.lookup (h, x) <;> simp [ih]

theorem mdIndiffWalk_concat {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) (h : H) (a : List B) (b : B) :
    mdIndiffWalk T h (a ++ [b]) = (mdIndiffWalk T h a).bind fun h' => T.lookup (h', b) := by
  rw [mdIndiffWalk_append]
  cases mdIndiffWalk T h a <;> simp [mdIndiffWalk]

theorem mdIndiffWalk_mono_of_sub {H B : Type} [DecidableEq H] [DecidableEq B]
    {T₁ T₂ : List ((H × B) × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {h v : H} {bs : List B} (hw : mdIndiffWalk T₁ h bs = some v) :
    mdIndiffWalk T₂ h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    exact ⟨h', (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
        (hsub _ (List.mem_of_lookup_eq_some hl)), ih hrest⟩

theorem mdIndiffWalk_eq_some_mdEval {H B : Type} [DecidableEq H] [DecidableEq B]
    {f : H × B → H} {T : List ((H × B) × H)} (hf : ∀ p ∈ T, f p.1 = p.2)
    {h v : H} {bs : List B} (hw : mdIndiffWalk T h bs = some v) : mdEval f h bs = v := by
  induction bs generalizing h with
  | nil => exact Option.some.inj hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw
    obtain ⟨h', hl, hrest⟩ := hw
    rw [mdEval_cons, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih hrest

theorem mdIndiffWalk_cons_preserve {H B : Type} [DecidableEq H] [DecidableEq B]
    {T : List ((H × B) × H)} {p : H × B} {y : H}
    (hp : T.lookup p = none) {h v : H} {bs : List B} (hw : mdIndiffWalk T h bs = some v) :
    mdIndiffWalk ((p, y) :: T) h bs = some v := by
  induction bs generalizing h with
  | nil => exact hw
  | cons b bs ih =>
    simp only [mdIndiffWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨h', hl, hrest⟩ := hw
    have hne : (h, b) ≠ p := fun heq => by rw [heq, hp] at hl; cases hl
    exact ⟨h', by rw [List.lookup_cons_of_ne hne, hl], ih hrest⟩

/-- Number of cached messages in `st.cacheF` whose completion walk `walk st.table` is incomplete. -/
@[expose] def mdIndiffPendingCount {M H B : Type}
    (walk : List ((H × B) × H) → M → Option H) (st : MDIndiffCoupledState M H B) : ℕ :=
  (st.cacheF.filter fun p => (walk st.table p.1).isNone).length

theorem mdIndiffPendingCount_leaf_hit {M H B : Type} [DecidableEq M]
    {walk : List ((H × B) × H) → M → Option H}
    {st st' : MDIndiffCoupledState M H B} {m : M} {y : H}
    (hcf : st'.cacheF = st.cacheF) (hnodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (st.cacheF.lookup m).isSome)
    (hnew : walk st'.table m = some y)
    (hold : walk st.table m = none)
    (hother : ∀ m', m' ≠ m → walk st'.table m' = walk st.table m') :
    mdIndiffPendingCount walk st = mdIndiffPendingCount walk st' + 1 := by
  unfold mdIndiffPendingCount
  rw [hcf]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmem
  have hm_in : (m, z) ∈ st.cacheF := List.mem_of_lookup_eq_some hz
  clear hcf hmem hz
  generalize st.cacheF = cf at hm_in hnodup ⊢
  induction cf with
  | nil => simp at hm_in
  | cons e rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    rcases List.mem_cons.mp hm_in with rfl | hm_rest
    · have hfilt : rest.filter (fun q => (walk st'.table q.1).isNone) =
          rest.filter (fun q => (walk st.table q.1).isNone) :=
        List.filter_congr fun q hq => by rw [hother q.1 (Ne.symm (hfresh q hq))]
      simp [hnew, hold, hfilt]
    · simp only [List.filter_cons, hother e.1 (hfresh (m, z) hm_rest)]
      cases (walk st.table e.1).isNone <;> simp [ih hm_rest hrest]

end Cslib.Crypto
