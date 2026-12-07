/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BallsToSlots.Spec
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers

/-!
# Generic Two-Tier Sharded Epoch Trajectories and `(Seed 0, Seed 1)` Bridge

Pure combinatorial trajectory semantics for a two-tier sharded dynamic dictionary (bounded-capacity
primary tier `cap` per shard `i : ι` backed by a LIFO overflow queue per shard) driven by
`Cslib.DataStructure.Dictionary.Dynamic.Op U` and `Dynamic.step`, together with the KickTree
`(Seed 0, Seed 1)` coordinate bridge `cubbyPairOfSeeds01`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.DynamicOp.key`, `applyDynamicOps`,
  `updateOpsKeys`: target key extraction, sequential `Dynamic.step` fold, and mutated-key set.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ShardedTrajState`, `stepShardedTraj`,
  `runShardedTrajAux`, `runShardedTraj`, `ShardedInitSpec`: generic per-shard primary-tier
  `BallsToSlots.Op` log, LIFO overflow queue, step/fold transitions, and epoch-initial partition
  invariant over an arbitrary shard type `ι`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyPairOfSeeds01`: `(Seed 0, Seed 1)`
  deterministic `(fac, cLocal)` cubby coordinate pair.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.card_updateOpsKeys_le`,
  `dom_applyDynamicOps_subset`: mutated-key cardinality bound and active-domain containment.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.shardedInitSpec_empty`,
  `runShardedTraj_props`: empty initialization and full pointwise trajectory invariant across all
  `Dynamic.Op U` sequences (`query`, primary `insert`, overwrite, overflow spill, primary `delete`
  with LIFO refill, overflow `delete`, and absent `delete`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encodeKey_cubbyPair_eq_cubbyPairOfSeeds01`:
  projection identity relating `encodeKey` to `cubbyPairOfSeeds01`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.applyDynamicOps_nil`,
  `applyDynamicOps_cons`, `applyDynamicOps_append`, `updateOpsKeys_nil`,
  `updateOpsKeys_append_singleton`, `runShardedTraj_nil`, `runShardedTrajAux_append`,
  `runShardedTraj_append_singleton`: fold, key-set, and trajectory composition `simp` lemmas.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

/-! ### Section 1: Dynamic dictionary operation folds and mutated-key sets -/

/-- Key targeted by a dynamic dictionary operation. -/
@[expose] def DynamicOp.key {U : ℕ} : Dynamic.Op U → Fin U
  | .query u => u
  | .insert u _ => u
  | .delete u => u

/-- Fold `Dynamic.step` across a list of operations, returning the resulting dictionary state. -/
@[expose] def applyDynamicOps {U : ℕ} (M₀ : Dictionary.State U) :
    List (Dynamic.Op U) → Dictionary.State U
  | [] => M₀
  | op :: ops => applyDynamicOps (Dynamic.step M₀ op).1 ops

@[simp] theorem applyDynamicOps_nil {U : ℕ} (M₀ : Dictionary.State U) :
    applyDynamicOps M₀ [] = M₀ := rfl

@[simp] theorem applyDynamicOps_cons {U : ℕ} (M₀ : Dictionary.State U) (op : Dynamic.Op U)
    (ops : List (Dynamic.Op U)) :
    applyDynamicOps M₀ (op :: ops) = applyDynamicOps (Dynamic.step M₀ op).1 ops := rfl

/-- Composition law for `applyDynamicOps` over list concatenation. -/
theorem applyDynamicOps_append {U : ℕ} (M₀ : Dictionary.State U)
    (ops₁ ops₂ : List (Dynamic.Op U)) :
    applyDynamicOps M₀ (ops₁ ++ ops₂) = applyDynamicOps (applyDynamicOps M₀ ops₁) ops₂ := by
  induction ops₁ generalizing M₀ with
  | nil => rfl
  | cons op _ ih => exact ih (Dynamic.step M₀ op).1

/-- Finite set of keys targeted by mutating (`insert`/`delete`) operations in `ops`. -/
@[expose] def updateOpsKeys {U : ℕ} (ops : List (Dynamic.Op U)) : Finset (Fin U) :=
  (ops.filterMap fun op => match op with
    | .query _ => none
    | .insert u _ => some u
    | .delete u => some u).toFinset

@[simp] theorem updateOpsKeys_nil {U : ℕ} : updateOpsKeys ([] : List (Dynamic.Op U)) = ∅ := rfl

private theorem updateOpsKeys_cons {U : ℕ} (op : Dynamic.Op U) (ops : List (Dynamic.Op U)) :
    updateOpsKeys (op :: ops) =
      if op.isUpdate then insert (DynamicOp.key op) (updateOpsKeys ops) else updateOpsKeys ops := by
  cases op <;> simp [updateOpsKeys, Dynamic.Op.isUpdate, DynamicOp.key]

/-- Appending a single `op` inserts `DynamicOp.key op` iff `op.isUpdate`. -/
@[simp] theorem updateOpsKeys_append_singleton {U : ℕ} (ops : List (Dynamic.Op U))
    (op : Dynamic.Op U) :
    updateOpsKeys (ops ++ [op]) =
      if op.isUpdate then insert (DynamicOp.key op) (updateOpsKeys ops)
      else updateOpsKeys ops := by
  induction ops with
  | nil => cases op <;> simp [updateOpsKeys, Dynamic.Op.isUpdate, DynamicOp.key]
  | cons a tl ih =>
    rw [List.cons_append, updateOpsKeys_cons, updateOpsKeys_cons, ih]
    cases a <;> cases op <;> simp [Dynamic.Op.isUpdate, insert_comm]

/-- Cardinality of `updateOpsKeys ops` never exceeds `ops.length`. -/
theorem card_updateOpsKeys_le {U : ℕ} (ops : List (Dynamic.Op U)) :
    #(updateOpsKeys ops) ≤ ops.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ ops)

private theorem dom_step_subset {U : ℕ} (M : Dictionary.State U) (op : Dynamic.Op U) :
    Dictionary.dom (Dynamic.step M op).1 ⊆
      if op.isUpdate then insert (DynamicOp.key op) (Dictionary.dom M) else Dictionary.dom M := by
  cases op with
  | query _ => exact Subset.rfl
  | insert u _ =>
    simp only [Dynamic.Op.isUpdate, DynamicOp.key, ↓reduceIte, dom_insert]
    exact Subset.rfl
  | delete u =>
    simp only [Dynamic.Op.isUpdate, ↓reduceIte, Dynamic.dom_delete]
    exact (erase_subset _ _).trans (subset_insert _ _)

/-- Every active key in `applyDynamicOps M₀ ops` belongs to `dom M₀ ∪ updateOpsKeys ops`. -/
theorem dom_applyDynamicOps_subset {U : ℕ} (M₀ : Dictionary.State U)
    (ops : List (Dynamic.Op U)) :
    Dictionary.dom (applyDynamicOps M₀ ops) ⊆ Dictionary.dom M₀ ∪ updateOpsKeys ops := by
  induction ops generalizing M₀ with
  | nil => simp
  | cons op tl ih =>
    intro x hx
    have hx' := ih (Dynamic.step M₀ op).1 hx
    rw [updateOpsKeys_cons]
    have hs := dom_step_subset M₀ op
    rcases mem_union.mp hx' with hm | hk
    · have hm' := hs hm
      cases op with
      | query _ => exact mem_union_left _ hm'
      | insert _ _ | delete _ =>
        rcases mem_insert.mp hm' with rfl | hm0
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact mem_union_left _ hm0
    · cases op with
      | query _ => exact mem_union_right _ hk
      | insert _ _ | delete _ => exact mem_union_right _ (mem_insert_of_mem hk)

/-! ### Section 2: Generic two-tier sharded trajectory and invariant -/

/-- Per-shard primary operation log and LIFO overflow queue for a two-tier sharded dictionary. -/
structure ShardedTrajState (ι : Type*) (U : ℕ) : Type _ where
  /-- Primary-tier `BallsToSlots.Op (Fin U)` sequence executed on shard `i`. -/
  primaryOps : ι → List (BallsToSlots.Op (Fin U))
  /-- Current LIFO overflow queue of keys spilled from shard `i`. -/
  overflowQueue : ι → List (Fin U)

/-- Single-step pure transition of `ShardedTrajState` under shard map `shardOf : Fin U → ι` and
initial primary sets `initPrimary : ι → Finset (Fin U)`. -/
@[expose] def stepShardedTraj {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (M : Dictionary.State U) (st : ShardedTrajState ι U) (op : Dynamic.Op U) :
    ShardedTrajState ι U :=
  match op with
  | .query _ => st
  | .insert u _ =>
    if (M u).isSome then st
    else
      let i := shardOf u
      let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
      if #pres < cap then
        { primaryOps := Function.update st.primaryOps i
            (st.primaryOps i ++ [BallsToSlots.Op.insert u])
          overflowQueue := st.overflowQueue }
      else
        { primaryOps := st.primaryOps
          overflowQueue := Function.update st.overflowQueue i (u :: st.overflowQueue i) }
  | .delete u =>
    if (M u).isNone then st
    else
      let i := shardOf u
      let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
      if u ∈ pres then
        match st.overflowQueue i with
        | [] =>
          { primaryOps := Function.update st.primaryOps i
              (st.primaryOps i ++ [BallsToSlots.Op.delete u])
            overflowQueue := st.overflowQueue }
        | u₂ :: qRest =>
          { primaryOps := Function.update st.primaryOps i
              (st.primaryOps i ++ [BallsToSlots.Op.delete u, BallsToSlots.Op.insert u₂])
            overflowQueue := Function.update st.overflowQueue i qRest }
      else
        { primaryOps := st.primaryOps
          overflowQueue := Function.update st.overflowQueue i ((st.overflowQueue i).erase u) }

/-- Auxiliary fold running `stepShardedTraj` across a dynamic operation list from `(M, st)`. -/
@[expose] def runShardedTrajAux {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U)) :
    Dictionary.State U → ShardedTrajState ι U → List (Dynamic.Op U) → ShardedTrajState ι U
  | _, st, [] => st
  | M, st, op :: ops =>
    runShardedTrajAux cap shardOf initPrimary (Dynamic.step M op).1
      (stepShardedTraj cap shardOf initPrimary M st op) ops

/-- Full sharded trajectory state after executing `ops` from `(M₀, initPrimary, initOverflow)`. -/
@[expose] def runShardedTraj {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (initOverflow : ι → List (Fin U)) (M₀ : Dictionary.State U) (ops : List (Dynamic.Op U)) :
    ShardedTrajState ι U :=
  runShardedTrajAux cap shardOf initPrimary M₀ ⟨fun _ => [], initOverflow⟩ ops

@[simp] theorem runShardedTraj_nil {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (initOverflow : ι → List (Fin U)) (M₀ : Dictionary.State U) :
    runShardedTraj cap shardOf initPrimary initOverflow M₀ [] = ⟨fun _ => [], initOverflow⟩ :=
  rfl

/-- Composition law for `runShardedTrajAux` over list concatenation. -/
theorem runShardedTrajAux_append {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (M : Dictionary.State U) (st : ShardedTrajState ι U) (ops₁ ops₂ : List (Dynamic.Op U)) :
    runShardedTrajAux cap shardOf initPrimary M st (ops₁ ++ ops₂) =
      runShardedTrajAux cap shardOf initPrimary (applyDynamicOps M ops₁)
        (runShardedTrajAux cap shardOf initPrimary M st ops₁) ops₂ := by
  induction ops₁ generalizing M st with
  | nil => rfl
  | cons op _ ih =>
    exact ih (Dynamic.step M op).1 (stepShardedTraj cap shardOf initPrimary M st op)

/-- Single-step append unfolding for `runShardedTraj`. -/
theorem runShardedTraj_append_singleton {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (initOverflow : ι → List (Fin U)) (M₀ : Dictionary.State U)
    (ops : List (Dynamic.Op U)) (op : Dynamic.Op U) :
    runShardedTraj cap shardOf initPrimary initOverflow M₀ (ops ++ [op]) =
      stepShardedTraj cap shardOf initPrimary (applyDynamicOps M₀ ops)
        (runShardedTraj cap shardOf initPrimary initOverflow M₀ ops) op :=
  runShardedTrajAux_append cap shardOf initPrimary M₀ ⟨fun _ => [], initOverflow⟩ ops [op]

/-- Pointwise epoch-initial primary/overflow partition invariant on a shard domain `P : ι → Prop`.
-/
structure ShardedInitSpec {ι : Type*} [DecidableEq ι] {U : ℕ} (cap : ℕ) (P : ι → Prop)
    (shardOf : Fin U → ι) (M₀ : Dictionary.State U)
    (initPrimary : ι → Finset (Fin U)) (initOverflow : ι → List (Fin U)) : Prop where
  /-- Each admissible shard's initial primary set has size at most `cap`. -/
  card_initPrimary_le : ∀ i, P i → #(initPrimary i) ≤ cap
  /-- Each admissible shard's initial overflow queue is duplicate-free. -/
  nodup_initOverflow : ∀ i, P i → (initOverflow i).Nodup
  /-- Initial primary and overflow keys in shard `i` are disjoint. -/
  disj_init : ∀ i, P i → Disjoint (initPrimary i) (initOverflow i).toFinset
  /-- Initial primary and overflow keys partition `{y ∈ dom M₀ | shardOf y = i}`. -/
  union_init : ∀ i, P i →
    initPrimary i ∪ (initOverflow i).toFinset =
      (Dictionary.dom M₀).filter fun y => shardOf y = i
  /-- Whenever `initOverflow i` is nonempty, `initPrimary i` fills all `cap` slots. -/
  full_of_initOverflow : ∀ i, P i → initOverflow i ≠ [] → #(initPrimary i) = cap

/-- `ShardedInitSpec` holds trivially for `Dictionary.empty U` with empty sets and queues. -/
theorem shardedInitSpec_empty {ι : Type*} [DecidableEq ι] {U : ℕ} (cap : ℕ) (P : ι → Prop)
    (shardOf : Fin U → ι) :
    ShardedInitSpec cap P shardOf (Dictionary.empty U) (fun _ => ∅) (fun _ => []) where
  card_initPrimary_le _ _ := by simp
  nodup_initOverflow _ _ := List.nodup_nil
  disj_init _ _ := by simp
  union_init _ _ := by simp
  full_of_initOverflow _ _ h := absurd rfl h

private def ShardInv {ι : Type*} [DecidableEq ι] {U : ℕ} (cap : ℕ)
    (shardOf : Fin U → ι) (M₀ : Dictionary.State U) (initPrimary : ι → Finset (Fin U))
    (ops : List (Dynamic.Op U)) (st : ShardedTrajState ι U) (i : ι) : Prop :=
  let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
  let M := applyDynamicOps M₀ ops
  BallsToSlots.ValidOpSeqFrom cap (initPrimary i) (st.primaryOps i) ∧
    #pres ≤ cap ∧
    (st.overflowQueue i).Nodup ∧
    Disjoint pres (st.overflowQueue i).toFinset ∧
    pres ∪ (st.overflowQueue i).toFinset = (Dictionary.dom M).filter (fun y => shardOf y = i) ∧
    (st.overflowQueue i ≠ [] → #pres = cap) ∧
    BallsToSlots.opsBalls (st.primaryOps i) ⊆
      (Dictionary.dom M₀ ∪ updateOpsKeys ops).filter (fun y => shardOf y = i)

private theorem balls_widen {ι : Type*} [DecidableEq ι] {U : ℕ} {shardOf : Fin U → ι}
    {M₀ : Dictionary.State U} {ops : List (Dynamic.Op U)} {op : Dynamic.Op U} {i : ι}
    {S : Finset (Fin U)}
    (hS : S ⊆ (Dictionary.dom M₀ ∪ updateOpsKeys ops).filter (fun y => shardOf y = i)) :
    S ⊆ (Dictionary.dom M₀ ∪ updateOpsKeys (ops ++ [op])).filter (fun y => shardOf y = i) := by
  refine hS.trans (filter_subset_filter _ (Finset.union_subset_union Subset.rfl ?_))
  rw [updateOpsKeys_append_singleton]
  split_ifs
  · exact subset_insert _ _
  · exact Subset.rfl

private theorem shardInv_unchanged_of_dom {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)} {op : Dynamic.Op U}
    {st st' : ShardedTrajState ι U} {i : ι}
    (hinv : ShardInv cap shardOf M₀ initPrimary ops st i)
    (hp : st'.primaryOps i = st.primaryOps i)
    (hq : st'.overflowQueue i = st.overflowQueue i)
    (hdom : (Dictionary.dom (Dynamic.step (applyDynamicOps M₀ ops) op).1).filter
        (fun y => shardOf y = i) =
      (Dictionary.dom (applyDynamicOps M₀ ops)).filter (fun y => shardOf y = i)) :
    ShardInv cap shardOf M₀ initPrimary (ops ++ [op]) st' i := by
  obtain ⟨hval, hcard, hnd, hdisj, hunion, hfull, hballs⟩ := hinv
  refine ⟨hp ▸ hval, hp ▸ hcard, hq ▸ hnd, hp ▸ hq ▸ hdisj, ?_, hp ▸ hq ▸ hfull, ?_⟩
  · simp only [applyDynamicOps_append, applyDynamicOps_cons, applyDynamicOps_nil]
    rw [hp, hq, hdom, hunion]
  · rw [hp]
    exact balls_widen hballs

private theorem shardInv_ne_shard {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {op : Dynamic.Op U} {i : ι}
    (hinv : ShardInv cap shardOf M₀ initPrimary ops st i)
    (hne : shardOf (DynamicOp.key op) ≠ i) :
    ShardInv cap shardOf M₀ initPrimary (ops ++ [op])
      (stepShardedTraj cap shardOf initPrimary (applyDynamicOps M₀ ops) st op) i := by
  refine shardInv_unchanged_of_dom hinv ?_ ?_ ?_
  · cases op with
    | query _ => rfl
    | insert u _ =>
      dsimp only [DynamicOp.key] at hne
      dsimp only [stepShardedTraj]
      split_ifs <;> simp [Function.update_of_ne hne.symm]
    | delete u =>
      dsimp only [DynamicOp.key] at hne
      dsimp only [stepShardedTraj]
      split_ifs
      · rfl
      · cases st.overflowQueue (shardOf u) <;> simp [Function.update_of_ne hne.symm]
      · rfl
  · cases op with
    | query _ => rfl
    | insert u _ =>
      dsimp only [DynamicOp.key] at hne
      dsimp only [stepShardedTraj]
      split_ifs <;> simp [Function.update_of_ne hne.symm]
    | delete u =>
      dsimp only [DynamicOp.key] at hne
      dsimp only [stepShardedTraj]
      split_ifs
      · rfl
      · cases st.overflowQueue (shardOf u) <;> simp [Function.update_of_ne hne.symm]
      · simp [Function.update_of_ne hne.symm]
  · cases op with
    | query _ => rfl
    | insert u _ =>
      ext y
      simp only [dom_insert, mem_filter, mem_insert]
      exact ⟨fun ⟨h, hy⟩ => ⟨h.elim (fun he => absurd (he ▸ hy) hne) id, hy⟩,
        fun ⟨h, hy⟩ => ⟨Or.inr h, hy⟩⟩
    | delete u =>
      ext y
      simp only [Dynamic.dom_delete, mem_filter, mem_erase]
      exact ⟨fun ⟨h, hy⟩ => ⟨h.2, hy⟩,
        fun ⟨h, hy⟩ => ⟨⟨fun he => hne (he ▸ hy), h⟩, hy⟩⟩

private theorem shardInv_insert_same {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {u : Fin U} {v : ℕ}
    (hinv : ShardInv cap shardOf M₀ initPrimary ops st (shardOf u)) :
    ShardInv cap shardOf M₀ initPrimary (ops ++ [.insert u v])
      (stepShardedTraj cap shardOf initPrimary (applyDynamicOps M₀ ops) st (.insert u v))
      (shardOf u) := by
  set M := applyDynamicOps M₀ ops
  obtain ⟨hval, hcard, hnd, hdisj, hunion, hfull, hballs⟩ := hinv
  by_cases hMu : (M u).isSome
  · refine shardInv_unchanged_of_dom ⟨hval, hcard, hnd, hdisj, hunion, hfull, hballs⟩ ?_ ?_ ?_
    · simp [stepShardedTraj, M, hMu]
    · simp [stepShardedTraj, M, hMu]
    · simp [M, dom_insert_of_isSome hMu]
  · have hMu_f : (M u).isSome = false := Bool.eq_false_iff.mpr hMu
    have hu_not_dom : u ∉ Dictionary.dom M := by simpa [mem_dom_iff_isSome] using hMu
    have hu_not_pres : u ∉ BallsToSlots.activeSetFrom (initPrimary (shardOf u))
        (st.primaryOps (shardOf u)) := fun hm =>
      hu_not_dom (mem_filter.mp (hunion ▸ mem_union_left _ hm)).1
    have hu_not_q : u ∉ st.overflowQueue (shardOf u) := fun hm =>
      hu_not_dom (mem_filter.mp (hunion ▸ mem_union_right _ (List.mem_toFinset.mpr hm))).1
    have hdom_ins : (Dictionary.dom (Dynamic.step M (.insert u v)).1).filter
        (fun y => shardOf y = shardOf u) =
        insert u ((Dictionary.dom M).filter (fun y => shardOf y = shardOf u)) := by
      simp only [dom_insert, filter_insert, ↓reduceIte]
    have hu_pot : u ∈ (Dictionary.dom M₀ ∪ updateOpsKeys (ops ++ [.insert u v])).filter
        (fun y => shardOf y = shardOf u) :=
      mem_filter.mpr ⟨mem_union_right _ (by
        rw [updateOpsKeys_append_singleton]
        exact mem_insert_self _ _), rfl⟩
    by_cases hlt : #(BallsToSlots.activeSetFrom (initPrimary (shardOf u))
        (st.primaryOps (shardOf u))) < cap
    · have hq_nil : st.overflowQueue (shardOf u) = [] := by
        by_contra hne
        exact absurd (hfull hne) hlt.ne
      simp only [ShardInv, stepShardedTraj, M, hMu_f, Bool.false_eq_true, ↓reduceIte, hlt,
        Function.update_self, hq_nil, BallsToSlots.validOpSeqFrom_append,
        BallsToSlots.activeSetFrom_append, BallsToSlots.opsBalls_append,
        applyDynamicOps_append, applyDynamicOps_cons, applyDynamicOps_nil]
      have hv1 : BallsToSlots.ValidOpSeqFrom cap
          (BallsToSlots.activeSetFrom (initPrimary (shardOf u)) (st.primaryOps (shardOf u)))
          [BallsToSlots.Op.insert u] := ⟨Or.inl hlt, trivial⟩
      refine ⟨⟨hval, hv1⟩, (card_insert_le _ _).trans hlt, List.nodup_nil, by simp, ?_,
        fun h => absurd rfl h, union_subset (balls_widen hballs) ?_⟩
      · rw [hdom_ins, ← hunion, hq_nil]
        simp [BallsToSlots.activeSetFrom]
      · simp only [BallsToSlots.opsBalls, insert_empty]
        exact singleton_subset_iff.mpr hu_pot
    · have hfull_eq : #(BallsToSlots.activeSetFrom (initPrimary (shardOf u))
          (st.primaryOps (shardOf u))) = cap := le_antisymm hcard (not_lt.mp hlt)
      simp only [ShardInv, stepShardedTraj, M, hMu_f, Bool.false_eq_true, ↓reduceIte, hlt,
        Function.update_self, List.nodup_cons, List.toFinset_cons,
        applyDynamicOps_append, applyDynamicOps_cons, applyDynamicOps_nil]
      refine ⟨hval, hcard, ⟨hu_not_q, hnd⟩, disjoint_insert_right.mpr ⟨hu_not_pres, hdisj⟩, ?_,
        fun _ => hfull_eq, balls_widen hballs⟩
      rw [hdom_ins, union_insert, hunion]

private theorem union_erase_cons_refill {α : Type*} [DecidableEq α]
    {pres : Finset α} {u u₂ : α} {qRest : List α} {S : Finset α}
    (hunion : pres ∪ (u₂ :: qRest).toFinset = S)
    (hu_nq : u ≠ u₂ ∧ u ∉ qRest.toFinset) :
    insert u₂ (pres.erase u) ∪ qRest.toFinset = S.erase u := by
  rw [← hunion, List.toFinset_cons]
  ext y
  simp only [mem_union, mem_insert, mem_erase]
  exact ⟨fun h => h.elim (fun hp => hp.elim (fun hy => ⟨hy ▸ hu_nq.1.symm, Or.inr (Or.inl hy)⟩)
      (fun h' => ⟨h'.1, Or.inl h'.2⟩))
      (fun hq' => ⟨fun he => hu_nq.2 (he ▸ hq'), Or.inr (Or.inr hq')⟩),
    fun ⟨hyu, h'⟩ => h'.elim (fun hp => Or.inl (Or.inr ⟨hyu, hp⟩))
      (fun hq' => hq'.elim (fun hy => Or.inl (Or.inl hy)) (fun hqr => Or.inr hqr))⟩

private theorem stepShardedTraj_delete_cons {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (M : Dictionary.State U) (st : ShardedTrajState ι U) {u u₂ : Fin U} {qRest : List (Fin U)}
    (hMu : ¬ (M u).isNone)
    (hu_pres : u ∈ BallsToSlots.activeSetFrom (initPrimary (shardOf u))
      (st.primaryOps (shardOf u)))
    (hq : st.overflowQueue (shardOf u) = u₂ :: qRest) :
    stepShardedTraj cap shardOf initPrimary M st (.delete u) =
      { primaryOps := Function.update st.primaryOps (shardOf u)
          (st.primaryOps (shardOf u) ++ [BallsToSlots.Op.delete u, BallsToSlots.Op.insert u₂]),
        overflowQueue := Function.update st.overflowQueue (shardOf u) qRest } := by
  have hMu_f : (M u).isNone = false := Bool.eq_false_iff.mpr hMu
  simp [stepShardedTraj, hMu_f, hu_pres, hq]

private theorem mem_shard_pot_delete {ι : Type*} [DecidableEq ι] {U : ℕ} (shardOf : Fin U → ι)
    (M₀ : Dictionary.State U) (ops : List (Dynamic.Op U)) (u : Fin U) :
    u ∈ (Dictionary.dom M₀ ∪ updateOpsKeys (ops ++ [.delete u])).filter
      (fun y => shardOf y = shardOf u) := by
  refine mem_filter.mpr ⟨mem_union_right _ ?_, rfl⟩
  rw [updateOpsKeys_append_singleton]
  exact mem_insert_self _ _

private theorem shardInv_delete_primary_cons {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {u u₂ : Fin U} {qRest : List (Fin U)}
    (hinv : ShardInv cap shardOf M₀ initPrimary ops st (shardOf u))
    (hMu : ¬ (applyDynamicOps M₀ ops u).isNone)
    (hu_pres : u ∈ BallsToSlots.activeSetFrom (initPrimary (shardOf u))
      (st.primaryOps (shardOf u)))
    (hq : st.overflowQueue (shardOf u) = u₂ :: qRest) :
    ShardInv cap shardOf M₀ initPrimary (ops ++ [.delete u])
      (stepShardedTraj cap shardOf initPrimary (applyDynamicOps M₀ ops) st (.delete u))
      (shardOf u) := by
  set M := applyDynamicOps M₀ ops
  obtain ⟨hval, _, hnd, hdisj, hunion, hfull, hballs⟩ := hinv
  set pres := BallsToSlots.activeSetFrom (initPrimary (shardOf u)) (st.primaryOps (shardOf u))
  have hu_not_q : u ∉ (st.overflowQueue (shardOf u)).toFinset := disjoint_left.mp hdisj hu_pres
  have hfull_eq : #pres = cap := hfull (hq ▸ List.cons_ne_nil u₂ qRest)
  have her_lt : #(pres.erase u) < cap := by
    have h1 := card_erase_add_one hu_pres
    omega
  rw [hq, List.nodup_cons] at hnd
  have hu₂_not_er : u₂ ∉ pres.erase u := fun hm =>
    disjoint_right.mp hdisj (hq ▸ List.mem_toFinset.mpr List.mem_cons_self) (mem_of_mem_erase hm)
  have hcard' : #(insert u₂ (pres.erase u)) = cap := by
    rw [card_insert_of_notMem hu₂_not_er, card_erase_add_one hu_pres]
    exact hfull_eq
  have hu₂_pot : u₂ ∈ (Dictionary.dom M₀ ∪ updateOpsKeys (ops ++ [.delete u])).filter
      (fun y => shardOf y = shardOf u) := by
    obtain ⟨hu₂_M, hfc₂⟩ := mem_filter.mp
      (hunion ▸ mem_union_right _ (hq ▸ List.mem_toFinset.mpr List.mem_cons_self))
    exact singleton_subset_iff.mp (balls_widen (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨dom_applyDynamicOps_subset M₀ ops hu₂_M, hfc₂⟩)))
  simp only [ShardInv, stepShardedTraj_delete_cons cap shardOf initPrimary M st hMu hu_pres hq,
    Function.update_self, BallsToSlots.validOpSeqFrom_append, BallsToSlots.activeSetFrom_append,
    BallsToSlots.opsBalls_append, applyDynamicOps_append, applyDynamicOps_cons, applyDynamicOps_nil]
  have hv2 : BallsToSlots.ValidOpSeqFrom cap pres
      [BallsToSlots.Op.delete u, BallsToSlots.Op.insert u₂] := ⟨trivial, Or.inl her_lt, trivial⟩
  have hpres' : BallsToSlots.activeSetFrom pres
      [BallsToSlots.Op.delete u, BallsToSlots.Op.insert u₂] = insert u₂ (pres.erase u) := rfl
  rw [hpres']
  refine ⟨⟨hval, hv2⟩, hcard'.le, hnd.2, ?_, ?_, fun _ => hcard',
    union_subset (balls_widen hballs) ?_⟩
  · refine disjoint_insert_left.mpr ⟨List.mem_toFinset.not.mpr hnd.1, ?_⟩
    exact Disjoint.mono (erase_subset _ _) (by
      rw [hq, List.toFinset_cons]
      exact subset_insert _ _) hdisj
  · rw [Dynamic.dom_delete, filter_erase]
    exact union_erase_cons_refill (hq ▸ hunion) (by
      rw [hq, List.toFinset_cons, mem_insert] at hu_not_q
      exact not_or.mp hu_not_q)
  · simp only [BallsToSlots.opsBalls, insert_empty]
    exact insert_subset_iff.mpr ⟨mem_shard_pot_delete shardOf M₀ ops u,
      singleton_subset_iff.mpr hu₂_pot⟩

private theorem shardInv_delete_same {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {u : Fin U}
    (hinv : ShardInv cap shardOf M₀ initPrimary ops st (shardOf u)) :
    ShardInv cap shardOf M₀ initPrimary (ops ++ [.delete u])
      (stepShardedTraj cap shardOf initPrimary (applyDynamicOps M₀ ops) st (.delete u))
      (shardOf u) := by
  set M := applyDynamicOps M₀ ops
  obtain ⟨hval, hcard, hnd, hdisj, hunion, hfull, hballs⟩ := hinv
  by_cases hMu : (M u).isNone
  · refine shardInv_unchanged_of_dom ⟨hval, hcard, hnd, hdisj, hunion, hfull, hballs⟩ ?_ ?_ ?_
    · simp [stepShardedTraj, M, hMu]
    · simp [stepShardedTraj, M, hMu]
    · simp [M, Dynamic.dom_delete_of_eq_none (Option.isNone_iff_eq_none.mp hMu)]
  · have hMu_f : (M u).isNone = false := Bool.eq_false_iff.mpr hMu
    have hu_D : u ∈ (Dictionary.dom M).filter (fun y => shardOf y = shardOf u) :=
      mem_filter.mpr ⟨mem_dom_iff_isSome.mpr (Option.ne_none_iff_isSome.mp
        (Option.isNone_iff_eq_none.not.mp hMu)), rfl⟩
    by_cases hu_pres : u ∈ BallsToSlots.activeSetFrom (initPrimary (shardOf u))
        (st.primaryOps (shardOf u))
    · cases hq : st.overflowQueue (shardOf u) with
      | cons u₂ qRest =>
        exact shardInv_delete_primary_cons ⟨hval, hcard, hnd, hdisj, hunion, hfull, hballs⟩
          hMu hu_pres hq
      | nil =>
        have hu_pot : u ∈ (Dictionary.dom M₀ ∪ updateOpsKeys (ops ++ [.delete u])).filter
            (fun y => shardOf y = shardOf u) :=
          mem_filter.mpr ⟨mem_union_right _ (by
            rw [updateOpsKeys_append_singleton]
            exact mem_insert_self _ _), rfl⟩
        simp only [ShardInv, stepShardedTraj, M, hMu_f, Bool.false_eq_true, ↓reduceIte, hu_pres,
          hq, Function.update_self, BallsToSlots.validOpSeqFrom_append,
          BallsToSlots.activeSetFrom_append, BallsToSlots.opsBalls_append,
          applyDynamicOps_append, applyDynamicOps_cons, applyDynamicOps_nil]
        refine ⟨⟨hval, ⟨trivial, trivial⟩⟩, card_erase_le.trans hcard, List.nodup_nil, by simp, ?_,
          fun h => absurd rfl h, union_subset (balls_widen hballs) ?_⟩
        · rw [Dynamic.dom_delete, filter_erase, ← hunion, hq]
          simp [BallsToSlots.activeSetFrom]
        · simp only [BallsToSlots.opsBalls, insert_empty]
          exact singleton_subset_iff.mpr hu_pot
    · have hu_in_q : u ∈ (st.overflowQueue (shardOf u)).toFinset :=
        (mem_union.mp (hunion.symm ▸ hu_D)).resolve_left hu_pres
      have hfull_eq := hfull (List.ne_nil_of_mem (List.mem_toFinset.mp hu_in_q))
      have her_set : ((st.overflowQueue (shardOf u)).erase u).toFinset =
          (st.overflowQueue (shardOf u)).toFinset.erase u := by
        ext y
        rw [List.mem_toFinset, hnd.mem_erase_iff, mem_erase, List.mem_toFinset]
      simp only [ShardInv, stepShardedTraj, M, hMu_f, Bool.false_eq_true, ↓reduceIte, hu_pres,
        Function.update_self, applyDynamicOps_append, applyDynamicOps_cons, applyDynamicOps_nil]
      refine ⟨hval, hcard, hnd.erase u, ?_, ?_, fun _ => hfull_eq, balls_widen hballs⟩
      · rw [her_set]
        exact Disjoint.mono_right (erase_subset _ _) hdisj
      · rw [Dynamic.dom_delete, filter_erase, ← hunion, her_set]
        ext y
        simp only [mem_union, mem_erase]
        exact ⟨fun h => h.elim (fun hp => ⟨fun hyu => hu_pres (hyu ▸ hp), Or.inl hp⟩)
            (fun hq' => ⟨hq'.1, Or.inr hq'.2⟩),
          fun ⟨hyu, h'⟩ => h'.elim Or.inl (fun hq' => Or.inr ⟨hyu, hq'⟩)⟩

private theorem shardInv_step {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {op : Dynamic.Op U} {i : ι}
    (hinv : ShardInv cap shardOf M₀ initPrimary ops st i) :
    ShardInv cap shardOf M₀ initPrimary (ops ++ [op])
      (stepShardedTraj cap shardOf initPrimary (applyDynamicOps M₀ ops) st op) i := by
  by_cases heq : shardOf (DynamicOp.key op) = i
  · subst heq
    cases op with
    | query _ => exact shardInv_unchanged_of_dom hinv rfl rfl rfl
    | insert _ _ => exact shardInv_insert_same hinv
    | delete _ => exact shardInv_delete_same hinv
  · exact shardInv_ne_shard hinv heq

/-- **Pure combinatorial trajectory invariant for `runShardedTraj`**: from any `ShardedInitSpec`,
for every shard `i` satisfying `P i` and every `ops : List (Dynamic.Op U)`, `runShardedTraj`
maintains `ValidOpSeqFrom cap`, `#pres ≤ cap`, `Nodup` on `overflowQueue i`, disjointness and exact
partition of `{y ∈ dom (applyDynamicOps M₀ ops) | shardOf y = i}`, full primary occupancy whenever
`overflowQueue i ≠ []`, and `opsBalls (st.primaryOps i) ⊆ {y ∈ dom M₀ ∪ updateOpsKeys ops |
shardOf y = i}`. -/
theorem runShardedTraj_props {ι : Type*} [DecidableEq ι] {U : ℕ}
    {cap : ℕ} {P : ι → Prop} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {initOverflow : ι → List (Fin U)}
    (hinit : ShardedInitSpec cap P shardOf M₀ initPrimary initOverflow)
    (ops : List (Dynamic.Op U)) {i : ι} (hi : P i) :
    let st := runShardedTraj cap shardOf initPrimary initOverflow M₀ ops
    let M := applyDynamicOps M₀ ops
    let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
    BallsToSlots.ValidOpSeqFrom cap (initPrimary i) (st.primaryOps i) ∧
      #pres ≤ cap ∧
      (st.overflowQueue i).Nodup ∧
      Disjoint pres (st.overflowQueue i).toFinset ∧
      pres ∪ (st.overflowQueue i).toFinset = (Dictionary.dom M).filter (fun y => shardOf y = i) ∧
      (st.overflowQueue i ≠ [] → #pres = cap) ∧
      BallsToSlots.opsBalls (st.primaryOps i) ⊆
        (Dictionary.dom M₀ ∪ updateOpsKeys ops).filter (fun y => shardOf y = i) := by
  induction ops using List.reverseRecOn with
  | nil =>
    exact ⟨trivial, hinit.card_initPrimary_le i hi, hinit.nodup_initOverflow i hi,
      hinit.disj_init i hi, hinit.union_init i hi, hinit.full_of_initOverflow i hi,
      Finset.empty_subset _⟩
  | append_singleton init op ih =>
    change ShardInv cap shardOf M₀ initPrimary (init ++ [op])
      (runShardedTraj cap shardOf initPrimary initOverflow M₀ (init ++ [op])) i
    rw [runShardedTraj_append_singleton]
    exact shardInv_step ih

/-! ### Section 3: KickTree `(Seed 0, Seed 1)` coordinate bridge -/

/-- Deterministic `(facility, localCubby)` assignment determined solely by `(Seed 0, Seed 1)`. -/
@[expose] def cubbyPairOfSeeds01 {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ × ℕ :=
  (facOfSeed0 hs5 s0 u, cLoc01Seed hs5 s0 s1 u)

/-- `encodeKey`'s `(fac, cLocal)` pair equals `cubbyPairOfSeeds01 hs5 (θ 0) (θ 1) u`. -/
theorem encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    ((encodeKey c U n_max θ u).fac, (encodeKey c U n_max θ u).cLocal) =
      cubbyPairOfSeeds01 hs5 (θ 0) (θ 1) u := by
  rw [cubbyPairOfSeeds01, encodeKey_fac_eq_facOfSeed0 hs5 θ u,
    encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u]

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
