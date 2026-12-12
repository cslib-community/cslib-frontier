/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SetAgreement.ImmediateSnapshot

/-!
# Split/Merge Interior-Facet Involution for `IS` Schedules and `R`-Round `IIS` Executions

Formalizes the combinatorial split/merge involution powering the chromatic-subdivision Sperner
parity proof for `R`-round Iterated Immediate Snapshot (`IIS`) executions:

* **One-shot `IS` split/merge involution (`flipBlocks`, `ISSchedule.flip`):** for an active
  process `q ∈ U`, an ordered partition `π : ISSchedule U` lies on the `q`-boundary
  (`π.IsBoundaryAt q`) precisely when `{q}` is the unique final block (`π.blocks = init ++ [{q}]`),
  so no other process observes `q`. Dropping `{q}` establishes a snapshot-preserving bijection
  `ISSchedule.boundaryEquiv` with `ISSchedule (U.erase q)`. On all non-boundary schedules, either
  `q` belongs to a block `B` with `B ≠ {q}` (split `{q}` immediately before `B.erase q`) or `{q}`
  is a singleton block followed by `C` (merge `{q}` into `insert q C`), giving a fixed-point-free
  involution `ISSchedule.flip` preserving `.snapshot p` for every `p ≠ q`.
* **`R`-round `IIS` execution involution (`flipIISExec`):** scanning backwards from the final
  round `R` to find the last round `r` in which `E r` is not `q`-boundary, and applying
  `ISSchedule.flip` in round `r`, yields an involution on `Fin R → ISSchedule U` whose fixed points
  are exactly the `q`-boundary executions (`IsBoundaryExecAt q E`) and which preserves
  `iisRun inp E p` for every `p ≠ q` (`iisRun_flipIISExec_of_ne`).

## Main definitions

* `Cslib.Distributed.SetAgreement.flipBlocks`,
  `Cslib.Distributed.SetAgreement.ISSchedule.IsBoundaryAt`,
  `Cslib.Distributed.SetAgreement.ISSchedule.flip`,
  `Cslib.Distributed.SetAgreement.ISSchedule.dropBoundary`,
  `Cslib.Distributed.SetAgreement.ISSchedule.snocSingleton`,
  `Cslib.Distributed.SetAgreement.ISSchedule.boundaryEquiv`: one-shot `q`-boundary predicate,
  split/merge involution, and boundary schedule equivalence.
* `Cslib.Distributed.SetAgreement.IsBoundaryExecAt`,
  `Cslib.Distributed.SetAgreement.flipIISExec`,
  `Cslib.Distributed.SetAgreement.boundaryExecEquiv`: `R`-round `q`-boundary predicate,
  backwards-from-`R` execution involution, and boundary execution equivalence.

## Main results

* `Cslib.Distributed.SetAgreement.ISSchedule.flip_flip`,
  `Cslib.Distributed.SetAgreement.ISSchedule.flip_eq_self_iff`,
  `Cslib.Distributed.SetAgreement.ISSchedule.snapshot_flip_of_ne`: one-shot split/merge involution
  laws.
* `Cslib.Distributed.SetAgreement.flipIISExec_flipIISExec`,
  `Cslib.Distributed.SetAgreement.flipIISExec_eq_self_iff`,
  `Cslib.Distributed.SetAgreement.iisRun_flipIISExec_of_ne`,
  `Cslib.Distributed.SetAgreement.iisRun_dropBoundary_of_ne`: `R`-round `IIS` interior-facet
  involution and boundary view-invariance laws.

## References

* [E. Borowsky, E. Gafni, *A Simple Algorithmically Reasoned Characterization of Wait-Free
  Computations*][BorowskyGafni1997]
* [M. Herlihy, N. Shavit, *The Topological Structure of Asynchronous
  Computability*][HerlihyShavit1999]
-/

public section

namespace Cslib.Distributed.SetAgreement

open Finset

/-! ### Part 1: One-shot `IS` split/merge involution and boundary equivalence -/

section OneShotInvolution

variable {V : Type*} [DecidableEq V]

/-- Block-level split/merge involution at process `q`:
* `[B]`: fixed if `B = {q}`, else split into `[{q}, B.erase q]`;
* `B :: C :: rest` with `q ∈ B`: if `B = {q}` merge into `insert q C :: rest`, else split into
  `{q} :: B.erase q :: C :: rest`;
* `B :: C :: rest` with `q ∉ B`: recurse on `C :: rest`. -/
@[expose]
def flipBlocks (q : V) : List (Finset V) → List (Finset V)
  | [] => []
  | [B] => if B = {q} then [B] else [{q}, B.erase q]
  | B :: C :: rest =>
    if q ∈ B then
      if B = {q} then insert q C :: rest
      else {q} :: B.erase q :: C :: rest
    else
      B :: flipBlocks q (C :: rest)

omit [DecidableEq V] in
private theorem not_exists_append_singleton_of_head_mem {B C : Finset V} {rest : List (Finset V)}
    {q : V} (hqB : q ∈ B) (hdisj : (B :: C :: rest).Pairwise Disjoint) :
    ¬ ∃ init, B :: C :: rest = init ++ [{q}] := by
  rintro ⟨init, heq⟩
  cases init with
  | nil => simp at heq
  | cons D tl =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, htl⟩ := heq
    rw [List.pairwise_cons] at hdisj
    have hq_mem : {q} ∈ C :: rest := htl ▸ List.mem_append_right tl (List.mem_singleton.mpr rfl)
    exact Finset.disjoint_left.mp (hdisj.1 {q} hq_mem) hqB (mem_singleton_self q)

/-- Merging the first two blocks does not change the snapshot of a process outside the first. -/
private theorem blocksSnapshot_cons_cons_of_notMem {A C : Finset V} {rest : List (Finset V)}
    {p : V} (hpA : p ∉ A) :
    blocksSnapshot (A :: C :: rest) p = blocksSnapshot ((A ∪ C) :: rest) p := by
  simp only [blocksSnapshot, unionBlocks_cons, mem_union, hpA, false_or]
  by_cases hC : p ∈ C <;> by_cases hr : p ∈ unionBlocks rest <;> simp [hC, hr, union_assoc]

/-- Splitting `B ∋ q` (`B ≠ {q}`) into `{q} :: B.erase q` in front of `tail` keeps the blocks
nonempty and pairwise disjoint and preserves the union and every snapshot but `q`'s. -/
private theorem split_spec {B : Finset V} {q : V} (tail : List (Finset V)) (hqB : q ∈ B)
    (hBs : B ≠ {q}) (hne : ∀ X ∈ B :: tail, X.Nonempty) (hdisj : (B :: tail).Pairwise Disjoint) :
    (∀ X ∈ {q} :: B.erase q :: tail, X.Nonempty) ∧
      ({q} :: B.erase q :: tail).Pairwise Disjoint ∧
      unionBlocks ({q} :: B.erase q :: tail) = unionBlocks (B :: tail) ∧
      ∀ p, p ≠ q → blocksSnapshot ({q} :: B.erase q :: tail) p = blocksSnapshot (B :: tail) p := by
  have hu : ({q} : Finset V) ∪ B.erase q = B := by rw [singleton_union, insert_erase hqB]
  have hBq : (B.erase q).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, erase_eq_empty_iff, not_or]
    exact ⟨(hne B List.mem_cons_self).ne_empty, hBs⟩
  simp only [List.pairwise_cons, List.forall_mem_cons] at hne hdisj ⊢
  refine ⟨⟨singleton_nonempty q, hBq, hne.2⟩,
    ⟨⟨disjoint_singleton_left.mpr (notMem_erase q B), fun D hD =>
        (hdisj.1 D hD).mono_left (singleton_subset_iff.mpr hqB)⟩,
      fun D hD => (hdisj.1 D hD).mono_left (erase_subset q B), hdisj.2⟩,
    by rw [unionBlocks_cons, unionBlocks_cons, ← union_assoc, hu, unionBlocks_cons],
    fun p hpq => ?_⟩
  rw [blocksSnapshot_cons_cons_of_notMem (by simpa using hpq), hu]

/-- Complete structural specification of `flipBlocks q bs` for valid block lists containing `q`. -/
private theorem flipBlocks_spec (q : V) :
    ∀ (bs : List (Finset V)),
      (∀ B ∈ bs, B.Nonempty) → bs.Pairwise Disjoint → q ∈ unionBlocks bs →
      (∀ B ∈ flipBlocks q bs, B.Nonempty) ∧
        (flipBlocks q bs).Pairwise Disjoint ∧
        unionBlocks (flipBlocks q bs) = unionBlocks bs ∧
        flipBlocks q (flipBlocks q bs) = bs ∧
        (flipBlocks q bs = bs ↔ ∃ init, bs = init ++ [{q}]) ∧
        (∀ p, p ≠ q → blocksSnapshot (flipBlocks q bs) p = blocksSnapshot bs p)
  | [], _, _, hq => nomatch notMem_empty q hq
  | [B], hne, hdisj, hq => by
    have hqB : q ∈ B := by simpa only [unionBlocks_cons, unionBlocks_nil, union_empty] using hq
    by_cases hBs : B = {q}
    · subst hBs
      have hfl : flipBlocks q [{q}] = [{q}] := by simp [flipBlocks]
      rw [hfl]
      exact ⟨hne, hdisj, rfl, hfl, ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := split_spec [] hqB hBs hne hdisj
      simp only [flipBlocks, hBs, ↓reduceIte]
      refine ⟨h1, h2, h3, by simp [insert_erase hqB], ?_, h4⟩
      simp [List.append_eq_singleton_iff, eq_comm (a := [B]), Ne.symm hBs]
  | B :: C :: rest, hne, hdisj, hq => by
    have hfix {bs'} (hlen : bs'.length ≠ (B :: C :: rest).length) (hqB : q ∈ B) :
        (bs' = B :: C :: rest ↔ ∃ init, B :: C :: rest = init ++ [{q}]) :=
      iff_of_false (fun h => hlen (congrArg List.length h))
        (not_exists_append_singleton_of_head_mem hqB hdisj)
    by_cases hqB : q ∈ B
    · by_cases hBs : B = {q}
      · -- Merge `{q}` into `C`: `insert q C :: rest`
        subst hBs
        simp only [List.pairwise_cons, List.forall_mem_cons] at hne hdisj
        have hqC : q ∉ C := disjoint_left.mp hdisj.1.1 (mem_singleton_self q)
        have hins : insert q C ≠ {q} := fun h => hqC (by
          obtain ⟨c, hc⟩ := hne.2.1
          simpa [mem_singleton.mp (h ▸ mem_insert_of_mem hc)] using hc)
        simp only [flipBlocks, mem_singleton, ↓reduceIte]
        refine ⟨?_, ?_, by
          rw [unionBlocks_cons, unionBlocks_cons, unionBlocks_cons, insert_eq, union_assoc], ?_,
          hfix (by simp) hqB, fun p hpq => ?_⟩
        · simpa using hne.2.2
        · simp only [List.pairwise_cons]
          exact ⟨fun D hD => disjoint_insert_left.mpr
            ⟨disjoint_left.mp (hdisj.1.2 D hD) (mem_singleton_self q), hdisj.2.1 D hD⟩,
            hdisj.2.2⟩
        · cases rest <;> simp [flipBlocks, hins, erase_insert hqC]
        · rw [blocksSnapshot_cons_cons_of_notMem (by simpa using hpq), singleton_union]
      · -- Split `B` into `{q} :: B.erase q :: C :: rest`
        obtain ⟨h1, h2, h3, h4⟩ := split_spec (C :: rest) hqB hBs hne hdisj
        simp only [flipBlocks, hqB, hBs, ↓reduceIte]
        exact ⟨h1, h2, h3, by simp [insert_erase hqB], hfix (by simp) hqB, h4⟩
    · -- `q ∉ B`: recurse on `C :: rest`
      rw [List.pairwise_cons] at hdisj
      have hq_tl : q ∈ unionBlocks (C :: rest) := (mem_union.mp hq).resolve_left hqB
      obtain ⟨hne', hdisj', hu', hinv', hfix', hsnap'⟩ :=
        flipBlocks_spec q (C :: rest) (fun X hX => hne X (List.mem_cons_of_mem B hX))
          hdisj.2 hq_tl
      obtain ⟨D, tl', hfl⟩ : ∃ D tl', flipBlocks q (C :: rest) = D :: tl' := by
        cases h : flipBlocks q (C :: rest) with
        | nil => rw [h, unionBlocks_nil] at hu'; exact absurd (hu' ▸ hq_tl) (notMem_empty q)
        | cons D tl' => exact ⟨D, tl', rfl⟩
      simp only [flipBlocks, hqB, ↓reduceIte]
      refine ⟨?_, List.pairwise_cons.mpr ⟨disjoint_unionBlocks_right.mp
          (hu' ▸ disjoint_unionBlocks_right.mpr hdisj.1), hdisj'⟩,
        by simp only [unionBlocks_cons, hu'], ?_, ?_, fun p hpq => ?_⟩
      · simpa [List.forall_mem_cons, hne B List.mem_cons_self] using hne'
      · rw [hfl]; simp only [flipBlocks, hqB, ↓reduceIte]; rw [← hfl, hinv']
      · simp [hfix', List.cons_eq_append_iff]
      · simp only [blocksSnapshot, hu', hsnap' p hpq]

/-- Specialization of `flipBlocks_spec` to a valid `ISSchedule U` at `q ∈ U`. -/
private theorem ISSchedule.flipBlocks_spec {U : Finset V} {q : V} (hq : q ∈ U)
    (π : ISSchedule U) :
    (∀ B ∈ flipBlocks q π.blocks, B.Nonempty) ∧
      (flipBlocks q π.blocks).Pairwise Disjoint ∧
      unionBlocks (flipBlocks q π.blocks) = unionBlocks π.blocks ∧
      flipBlocks q (flipBlocks q π.blocks) = π.blocks ∧
      (flipBlocks q π.blocks = π.blocks ↔ ∃ init, π.blocks = init ++ [{q}]) ∧
      (∀ p, p ≠ q → blocksSnapshot (flipBlocks q π.blocks) p = blocksSnapshot π.blocks p) :=
  Cslib.Distributed.SetAgreement.flipBlocks_spec q π.blocks π.blocks_nonempty
    π.blocks_pairwise_disjoint (π.union_blocks.symm ▸ hq)

/-- A one-shot `IS` schedule `π : ISSchedule U` lies on the `q`-boundary when `{q}` is the unique
final block of `π.blocks` (so no process `p ≠ q` observes `q`). -/
@[expose]
def ISSchedule.IsBoundaryAt {U : Finset V} (π : ISSchedule U) (q : V) : Prop :=
  π.blocks.getLast? = some {q}

instance instDecidableIsBoundaryAt {U : Finset V} (π : ISSchedule U) (q : V) :
    Decidable (π.IsBoundaryAt q) :=
  inferInstanceAs (Decidable (π.blocks.getLast? = some {q}))

theorem ISSchedule.isBoundaryAt_iff_exists_append {U : Finset V} (π : ISSchedule U) (q : V) :
    π.IsBoundaryAt q ↔ ∃ init, π.blocks = init ++ [{q}] := by
  unfold ISSchedule.IsBoundaryAt
  constructor
  · intro h
    have hne : π.blocks ≠ [] := by
      intro hnil
      simp only [hnil, List.getLast?_nil] at h
      nomatch h
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
    exact ⟨π.blocks.dropLast, (List.dropLast_append_getLast hne).symm.trans (by rw [h])⟩
  · rintro ⟨init, heq⟩
    rw [heq, List.getLast?_concat]

/-- One-shot split/merge involution on `ISSchedule U` at `q ∈ U`. -/
def ISSchedule.flip {U : Finset V} {q : V} (hq : q ∈ U) (π : ISSchedule U) : ISSchedule U where
  blocks := flipBlocks q π.blocks
  blocks_nonempty := (π.flipBlocks_spec hq).1
  blocks_pairwise_disjoint := (π.flipBlocks_spec hq).2.1
  union_blocks := (π.flipBlocks_spec hq).2.2.1.trans π.union_blocks

@[simp]
theorem ISSchedule.blocks_flip {U : Finset V} {q : V} (hq : q ∈ U) (π : ISSchedule U) :
    (π.flip hq).blocks = flipBlocks q π.blocks := by
  rfl

@[simp]
theorem ISSchedule.flip_flip {U : Finset V} {q : V} (hq : q ∈ U) (π : ISSchedule U) :
    (π.flip hq).flip hq = π := by
  ext1
  exact (π.flipBlocks_spec hq).2.2.2.1

theorem ISSchedule.flip_eq_self_iff {U : Finset V} {q : V} (hq : q ∈ U) (π : ISSchedule U) :
    π.flip hq = π ↔ π.IsBoundaryAt q := by
  rw [ISSchedule.ext_iff, isBoundaryAt_iff_exists_append]
  exact (π.flipBlocks_spec hq).2.2.2.2.1

theorem ISSchedule.isBoundaryAt_flip_iff {U : Finset V} {q : V} (hq : q ∈ U) (π : ISSchedule U) :
    (π.flip hq).IsBoundaryAt q ↔ π.IsBoundaryAt q := by
  rw [← flip_eq_self_iff hq, flip_flip, ← flip_eq_self_iff hq, eq_comm]

theorem ISSchedule.snapshot_flip_of_ne {U : Finset V} {q : V} (hq : q ∈ U) (π : ISSchedule U)
    {p : V} (hpq : p ≠ q) :
    (π.flip hq).snapshot p = π.snapshot p :=
  (π.flipBlocks_spec hq).2.2.2.2.2 p hpq

/-- Drop the trailing singleton `{q}` from a `q`-boundary schedule on `U`, producing a schedule on
`U.erase q`. -/
@[expose]
def ISSchedule.dropBoundary {U : Finset V} {q : V} (π : ISSchedule U)
    (hb : π.IsBoundaryAt q) : ISSchedule (U.erase q) where
  blocks := π.blocks.dropLast
  blocks_nonempty B hB := π.blocks_nonempty B (List.dropLast_subset _ hB)
  blocks_pairwise_disjoint := by
    obtain ⟨init, heq⟩ := (π.isBoundaryAt_iff_exists_append q).mp hb
    rw [heq, List.dropLast_concat]
    exact (List.pairwise_append.mp (heq ▸ π.blocks_pairwise_disjoint)).1
  union_blocks := by
    obtain ⟨init, heq⟩ := (π.isBoundaryAt_iff_exists_append q).mp hb
    rw [heq, List.dropLast_concat]
    have hpw := List.pairwise_append.mp (heq ▸ π.blocks_pairwise_disjoint)
    have hq_not : q ∉ unionBlocks init := by
      intro hq_in
      obtain ⟨B, hB, hqB⟩ := mem_unionBlocks.mp hq_in
      exact Finset.disjoint_left.mp (hpw.2.2 B hB {q} List.mem_cons_self) hqB
        (mem_singleton_self q)
    have hu : unionBlocks init ∪ {q} = U := by
      have h := π.union_blocks
      rwa [heq, unionBlocks_append, unionBlocks_cons, unionBlocks_nil, union_empty] at h
    ext x
    simp only [mem_erase]
    constructor
    · intro hx
      exact ⟨fun hxq => hq_not (hxq ▸ hx), hu ▸ mem_union_left _ hx⟩
    · rintro ⟨hxq, hxU⟩
      rcases mem_union.mp (hu.symm ▸ hxU) with hx | hx
      · exact hx
      · exact absurd (mem_singleton.mp hx) hxq

/-- Append trailing singleton `{q}` to a schedule on `U.erase q` (`q ∈ U`), producing a
`q`-boundary schedule on `U`. -/
@[expose]
def ISSchedule.snocSingleton {U : Finset V} {q : V} (hq : q ∈ U)
    (π₀ : ISSchedule (U.erase q)) : ISSchedule U where
  blocks := π₀.blocks ++ [{q}]
  blocks_nonempty B hB := by
    rcases List.mem_append.mp hB with hB | hB
    · exact π₀.blocks_nonempty B hB
    · rw [List.mem_singleton.mp hB]
      exact singleton_nonempty q
  blocks_pairwise_disjoint := by
    rw [List.pairwise_append]
    refine ⟨π₀.blocks_pairwise_disjoint, List.pairwise_singleton _ _, fun B hB C hC => ?_⟩
    rw [List.mem_singleton.mp hC]
    refine Finset.disjoint_right.mpr fun x hx hB_in => ?_
    rw [mem_singleton.mp hx] at hB_in
    have hq_er : q ∈ U.erase q := π₀.union_blocks ▸ mem_unionBlocks.mpr ⟨B, hB, hB_in⟩
    exact notMem_erase q U hq_er
  union_blocks := by
    rw [unionBlocks_append, π₀.union_blocks, unionBlocks_cons, unionBlocks_nil, union_empty,
      union_comm, ← insert_eq, insert_erase hq]

theorem ISSchedule.isBoundaryAt_snocSingleton {U : Finset V} {q : V} (hq : q ∈ U)
    (π₀ : ISSchedule (U.erase q)) :
    (π₀.snocSingleton hq).IsBoundaryAt q := by
  simp only [IsBoundaryAt, snocSingleton, List.getLast?_concat]

theorem ISSchedule.snapshot_dropBoundary_of_ne {U : Finset V} {q : V} (π : ISSchedule U)
    (hb : π.IsBoundaryAt q) {p : V} (hpq : p ≠ q) :
    (π.dropBoundary hb).snapshot p = π.snapshot p := by
  obtain ⟨init, heq⟩ := (π.isBoundaryAt_iff_exists_append q).mp hb
  unfold ISSchedule.snapshot ISSchedule.dropBoundary
  dsimp only
  rw [heq, List.dropLast_concat]
  by_cases hp_init : p ∈ unionBlocks init
  · exact (blocksSnapshot_append_of_mem_left hp_init).symm
  · have hp_not_all : p ∉ unionBlocks (init ++ [{q}]) := by
      simp only [unionBlocks_append, unionBlocks_cons, unionBlocks_nil, union_empty, mem_union,
        mem_singleton, hp_init, hpq, or_self, not_false_eq_true]
    rw [blocksSnapshot_of_notMem hp_init, blocksSnapshot_of_notMem hp_not_all]

theorem ISSchedule.notMem_snapshot_of_isBoundaryAt {U : Finset V} {q : V} (π : ISSchedule U)
    (hb : π.IsBoundaryAt q) {p : V} (hpq : p ≠ q) :
    q ∉ π.snapshot p := by
  rw [← π.snapshot_dropBoundary_of_ne hb hpq]
  exact fun hq_in => notMem_erase q U ((π.dropBoundary hb).snapshot_subset p hq_in)

/-- Exact equivalence between `q`-boundary schedules on `U` (`q ∈ U`) and all schedules on
`U.erase q`. -/
@[expose]
def ISSchedule.boundaryEquiv {U : Finset V} {q : V} (hq : q ∈ U) :
    {π : ISSchedule U // π.IsBoundaryAt q} ≃ ISSchedule (U.erase q) where
  toFun π := π.val.dropBoundary π.property
  invFun π₀ := ⟨π₀.snocSingleton hq, π₀.isBoundaryAt_snocSingleton hq⟩
  left_inv π := by
    ext1
    ext1
    obtain ⟨init, heq⟩ := (π.val.isBoundaryAt_iff_exists_append q).mp π.property
    simp only [dropBoundary, snocSingleton]
    rw [heq, List.dropLast_concat]
  right_inv π₀ := by
    ext1
    simp only [dropBoundary, snocSingleton, List.dropLast_concat]

@[simp]
theorem ISSchedule.boundaryEquiv_apply {U : Finset V} {q : V} (hq : q ∈ U)
    (π : {π : ISSchedule U // π.IsBoundaryAt q}) :
    ISSchedule.boundaryEquiv hq π = π.val.dropBoundary π.property := rfl

@[simp]
theorem ISSchedule.boundaryEquiv_symm_apply_val {U : Finset V} {q : V} (hq : q ∈ U)
    (π₀ : ISSchedule (U.erase q)) :
    ((ISSchedule.boundaryEquiv hq).symm π₀).val = π₀.snocSingleton hq := rfl

end OneShotInvolution

/-! ### Part 2: `R`-round `IIS` backwards-from-`R` interior-facet involution -/

section IISInvolution

variable {V : Type*} [DecidableEq V]

/-- An `R`-round `IIS` execution `E` lies on the `q`-boundary when `{q}` runs last alone in every
round `r : Fin R`. -/
@[expose]
def IsBoundaryExecAt {U : Finset V} (q : V) {R : ℕ} (E : Fin R → ISSchedule U) : Prop :=
  ∀ r : Fin R, (E r).IsBoundaryAt q

instance instDecidableIsBoundaryExecAt {U : Finset V} (q : V) {R : ℕ}
    (E : Fin R → ISSchedule U) : Decidable (IsBoundaryExecAt q E) :=
  inferInstanceAs (Decidable (∀ r : Fin R, (E r).IsBoundaryAt q))

theorem isBoundaryExecAt_succ_iff {U : Finset V} (q : V) {R : ℕ}
    (E : Fin (R + 1) → ISSchedule U) :
    IsBoundaryExecAt q E ↔ IsBoundaryExecAt q (Fin.init E) ∧ (E (Fin.last R)).IsBoundaryAt q := by
  constructor
  · intro h
    exact ⟨fun r => h r.castSucc, h (Fin.last R)⟩
  · rintro ⟨hinit, hlast⟩ r
    exact Fin.lastCases hlast hinit r

/-- Backwards-from-`R` interior-facet involution on `R`-round `IIS` executions:
scan from the final round `Fin.last (R - 1)` down to `0`, and apply the one-shot split/merge
involution `ISSchedule.flip` at the **largest** round `r` where `E r` is not `q`-boundary. -/
@[expose]
def flipIISExec {U : Finset V} {q : V} (hq : q ∈ U) :
    {R : ℕ} → (Fin R → ISSchedule U) → (Fin R → ISSchedule U)
  | 0, E => E
  | R + 1, E =>
    if (E (Fin.last R)).IsBoundaryAt q then
      Fin.snoc (flipIISExec hq (Fin.init E)) (E (Fin.last R))
    else
      Fin.snoc (Fin.init E) ((E (Fin.last R)).flip hq)

theorem flipIISExec_succ_of_isBoundaryAt {U : Finset V} {q : V} (hq : q ∈ U) {R : ℕ}
    {E : Fin (R + 1) → ISSchedule U} (hb : (E (Fin.last R)).IsBoundaryAt q) :
    flipIISExec hq E = Fin.snoc (flipIISExec hq (Fin.init E)) (E (Fin.last R)) := by
  simp only [flipIISExec, hb, ↓reduceIte]

theorem flipIISExec_succ_of_not_isBoundaryAt {U : Finset V} {q : V} (hq : q ∈ U) {R : ℕ}
    {E : Fin (R + 1) → ISSchedule U} (hb : ¬ (E (Fin.last R)).IsBoundaryAt q) :
    flipIISExec hq E = Fin.snoc (Fin.init E) ((E (Fin.last R)).flip hq) := by
  simp only [flipIISExec, hb, ↓reduceIte]

@[simp]
theorem flipIISExec_flipIISExec {U : Finset V} {q : V} (hq : q ∈ U) :
    ∀ {R : ℕ} (E : Fin R → ISSchedule U), flipIISExec hq (flipIISExec hq E) = E
  | 0, E => rfl
  | R + 1, E => by
    by_cases hb : (E (Fin.last R)).IsBoundaryAt q
    · rw [flipIISExec_succ_of_isBoundaryAt hq hb,
        flipIISExec_succ_of_isBoundaryAt hq (by rw [Fin.snoc_last]; exact hb)]
      simp only [Fin.snoc_last, Fin.init_snoc, flipIISExec_flipIISExec hq, Fin.snoc_init_self]
    · have hb_flip : ¬ ((E (Fin.last R)).flip hq).IsBoundaryAt q := by
        rwa [ISSchedule.isBoundaryAt_flip_iff hq]
      rw [flipIISExec_succ_of_not_isBoundaryAt hq hb,
        flipIISExec_succ_of_not_isBoundaryAt hq (by rw [Fin.snoc_last]; exact hb_flip)]
      simp only [Fin.snoc_last, Fin.init_snoc, ISSchedule.flip_flip, Fin.snoc_init_self]

theorem flipIISExec_eq_self_iff {U : Finset V} {q : V} (hq : q ∈ U) :
    ∀ {R : ℕ} (E : Fin R → ISSchedule U), flipIISExec hq E = E ↔ IsBoundaryExecAt q E
  | 0, E => ⟨fun _ r => Fin.elim0 r, fun _ => Subsingleton.elim _ _⟩
  | R + 1, E => by
    rw [isBoundaryExecAt_succ_iff]
    unfold flipIISExec
    by_cases hb : (E (Fin.last R)).IsBoundaryAt q
    · simp only [hb, ↓reduceIte, and_true, ← flipIISExec_eq_self_iff hq (Fin.init E)]
      constructor
      · intro heq
        have := congrArg Fin.init heq
        rwa [Fin.init_snoc] at this
      · intro heq
        rw [heq, Fin.snoc_init_self]
    · simp only [hb, ↓reduceIte, and_false, iff_false]
      intro heq
      have hlast := congrFun heq (Fin.last R)
      rw [Fin.snoc_last] at hlast
      exact hb ((ISSchedule.flip_eq_self_iff hq _).mp hlast)

theorem isBoundaryExecAt_flipIISExec_iff {U : Finset V} {q : V} (hq : q ∈ U) {R : ℕ}
    (E : Fin R → ISSchedule U) :
    IsBoundaryExecAt q (flipIISExec hq E) ↔ IsBoundaryExecAt q E := by
  rw [← flipIISExec_eq_self_iff hq, flipIISExec_flipIISExec, ← flipIISExec_eq_self_iff hq, eq_comm]

/-- Last-round congruence for `iisRun` when `E (Fin.last R)` lies on the `q`-boundary: if `E'`
gives `p ≠ q` the same last-round snapshot as `E` and agrees with `E` on every `r ≠ q` after `R`
rounds, then `p` obtains the same `(R + 1)`-round view. -/
private theorem iisRun_succ_congr_of_isBoundaryAt {Input : Type*} [DecidableEq Input]
    {U U' : Finset V} {q : V} (inp : V → Input) {R : ℕ}
    {E : Fin (R + 1) → ISSchedule U} {E' : Fin (R + 1) → ISSchedule U'}
    (hb : (E (Fin.last R)).IsBoundaryAt q) {p : V} (hpq : p ≠ q)
    (hsnap : (E' (Fin.last R)).snapshot p = (E (Fin.last R)).snapshot p)
    (hinit : ∀ r, r ≠ q → iisRun inp (Fin.init E') r = iisRun inp (Fin.init E) r) :
    iisRun inp E' p = iisRun inp E p := by
  rw [iisRun_succ, iisRun_succ, hsnap]
  congr 1
  refine image_congr fun r hr => hinit r fun hrq =>
    (E (Fin.last R)).notMem_snapshot_of_isBoundaryAt hb hpq (hrq ▸ hr)

/-- View invariance under `flipIISExec`: flipping at `q` preserves the `R`-round `IIS` view of
every process `p ≠ q`. -/
theorem iisRun_flipIISExec_of_ne {Input : Type*} [DecidableEq Input] {U : Finset V} {q : V}
    (hq : q ∈ U) (inp : V → Input) :
    ∀ {R : ℕ} (E : Fin R → ISSchedule U) {p : V}, p ≠ q →
      iisRun inp (flipIISExec hq E) p = iisRun inp E p
  | 0, _, _, _ => rfl
  | R + 1, E, p, hpq => by
    by_cases hb : (E (Fin.last R)).IsBoundaryAt q
    · rw [flipIISExec_succ_of_isBoundaryAt hq hb]
      exact iisRun_succ_congr_of_isBoundaryAt inp hb hpq (by rw [Fin.snoc_last]) fun r hrq => by
        rw [Fin.init_snoc]
        exact iisRun_flipIISExec_of_ne hq inp (Fin.init E) hrq
    · rw [flipIISExec_succ_of_not_isBoundaryAt hq hb, iisRun_succ, iisRun_succ]
      simp only [Fin.snoc_last, Fin.init_snoc,
        ISSchedule.snapshot_flip_of_ne hq (E (Fin.last R)) hpq]
      rfl

/-- Equivalence between `q`-boundary `R`-round `IIS` executions on `U` (`q ∈ U`) and all `R`-round
`IIS` executions on `U.erase q`. -/
@[expose]
def boundaryExecEquiv {U : Finset V} {q : V} (hq : q ∈ U) (R : ℕ) :
    {E : Fin R → ISSchedule U // IsBoundaryExecAt q E} ≃ (Fin R → ISSchedule (U.erase q)) where
  toFun E r := (E.val r).dropBoundary (E.property r)
  invFun E₀ := ⟨fun r => (E₀ r).snocSingleton hq, fun r => (E₀ r).isBoundaryAt_snocSingleton hq⟩
  left_inv E := by
    ext1
    funext r
    exact congrArg Subtype.val ((ISSchedule.boundaryEquiv hq).left_inv ⟨E.val r, E.property r⟩)
  right_inv E₀ := by
    funext r
    exact (ISSchedule.boundaryEquiv hq).right_inv (E₀ r)

@[simp]
theorem boundaryExecEquiv_apply {U : Finset V} {q : V} (hq : q ∈ U) (R : ℕ)
    (E : {E : Fin R → ISSchedule U // IsBoundaryExecAt q E}) (r : Fin R) :
    boundaryExecEquiv hq R E r = (E.val r).dropBoundary (E.property r) := rfl

@[simp]
theorem boundaryExecEquiv_symm_apply_val {U : Finset V} {q : V} (hq : q ∈ U) (R : ℕ)
    (E₀ : Fin R → ISSchedule (U.erase q)) (r : Fin R) :
    ((boundaryExecEquiv hq R).symm E₀).val r = (E₀ r).snocSingleton hq := rfl

theorem iisRun_dropBoundary_of_ne {Input : Type*} [DecidableEq Input] {U : Finset V} {q : V}
    (inp : V → Input) :
    ∀ {R : ℕ} (E : Fin R → ISSchedule U) (hb : IsBoundaryExecAt q E) {p : V}, p ≠ q →
      iisRun inp (fun r => (E r).dropBoundary (hb r)) p = iisRun inp E p
  | 0, _, _, _, _ => rfl
  | R + 1, E, hb, _, hpq =>
    iisRun_succ_congr_of_isBoundaryAt inp (hb (Fin.last R)) hpq
      ((E (Fin.last R)).snapshot_dropBoundary_of_ne (hb (Fin.last R)) hpq) fun _ hrq =>
      iisRun_dropBoundary_of_ne inp (Fin.init E) (fun s => hb s.castSucc) hrq

end IISInvolution

end Cslib.Distributed.SetAgreement
