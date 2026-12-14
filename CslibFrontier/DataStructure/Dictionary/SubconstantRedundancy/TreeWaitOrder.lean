/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath

/-!
# Canonical Leaf Ordering and Waiting-List Transitions (`Section 5`)

This module extends the scheme-independent waiting-list tracking layer in `BridgeMath` with:

1. **Prefix-deletion transition (`waitEntriesOf_deletePrefix_eq`)**: exact `waitEntriesOf` update
   when deleting a prefix entry at level `2 ≤ ℓ₀` even when `storeLvl z > ℓ₀`.
2. **Canonical leaf ordering and subtree waiting lists**: lexicographic leaf-sorting keys
   (`canonLeafKey`), sorted subtree key lists (`canonLeafSortedList`), canonical bottom-up
   overflow sets (`canonUnplacedDown`), and rebuilt node waiting lists (`rawWaitFromSorted`,
   `canonSubtreeWaitEntries`), completely determined by `(P, g, S)` independently of
   `DynamicMatching.Scheme`.

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.canonLeafKey`,
  `canonLeafSortedList`: lexicographic leaf-sorting key and canonical sorted subtree item list.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.canonIdxRank`,
  `canonUnplacedDown`, `rawWaitFromSorted`, `canonSubtreeWaitEntries`: canonical bottom-up
  overflow set and rebuilt node waiting-list snapshot for a subtree.

## Main results

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.waitEntriesOf_deletePrefix_eq`:
  scheme-independent waiting-list transition for level-`ℓ₀` prefix deletion (`2 ≤ ℓ₀`).
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.canonLeafKey_le_iff`,
  `canonLeafKey_injOn`, `list_ofFn_eq_canonLeafSortedList`: lexicographic order equivalence,
  injectivity from leaf-ID injectivity, and canonical list uniqueness.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.rawWaitFromSorted_eq_of_list_eq`,
  `canonSubtreeWaitEntries_eq_rawWaitFromSorted`: representation invariance under equal
  `List.ofFn` indexings and equivalence with `canonSubtreeWaitEntries`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

/-! ## Section 1: Prefix-Deletion Transition for `WaitEntries` -/

section PrefixDelete

private theorem waitEntriesOf_deletePrefix_some {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st_post : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d) {m : ℕ} (hℓ₀ : m + 2 ≤ P.depth)
    (zPrev : Fin (2 ^ P.idBits (m + 1)))
    (hlk : (st.nodeWait (m + 2) (Nat.le_add_left 2 m) hℓ₀
      (st.seeds.nodeAt (m + 2) hℓ₀ z)).lookup
      (st.seeds.idAt (m + 2) (Nat.le_add_left 1 (m + 1)) hℓ₀ z) = some zPrev)
    (hst_eq : st_post =
      (st.deleteAndGetQuotient scheme (m + 1) (Nat.le_add_left 1 m) (by omega)
        (st.seeds.nodeAt (m + 1) (by omega) z) zPrev).1.removeWaitAtNode
        (m + 2) (Nat.le_add_left 2 m) hℓ₀ (st.seeds.nodeAt (m + 2) hℓ₀ z)
        (st.seeds.idAt (m + 2) (Nat.le_add_left 1 (m + 1)) hℓ₀ z)) :
    let u := st.seeds.nodeAt (m + 2) hℓ₀ z
    let zId := st.seeds.idAt (m + 2) (Nat.le_add_left 1 (m + 1)) hℓ₀ z
    let uPrev := P.parentNode (m + 1) u
    waitEntriesOf P st_post = fun ℓ v =>
      if ℓ = m + 2 ∧ v = u.val then
        (stepWaitDeleteAt P (waitEntriesOf P st) (m + 1) uPrev.val zPrev.val ℓ v).filter
          (·.1 != zId.val)
      else stepWaitDeleteAt P (waitEntriesOf P st) (m + 1) uPrev.val zPrev.val ℓ v := by
  intro u zId uPrev
  have hltp : m + 1 < P.depth := hℓ₀
  have hup_eq : st.seeds.nodeAt (m + 1) hltp.le z = uPrev :=
    (st.seeds.parentNode_nodeAt hltp z).symm
  have hz_a : z ∈ st.seeds.activeAt (P.paddedDom d) (m + 2) hℓ₀ u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, rfl⟩
  have hz_prev_a : z ∈ st.seeds.activeAt (P.paddedDom d) (m + 1) hltp.le uPrev :=
    hup_eq ▸ TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hz, rfl⟩
  obtain ⟨hz_sl_lt, (hzPrev_eq : st.seeds.idAt (m + 1) (Nat.le_add_left 1 m) hltp.le z = zPrev)⟩ :=
    hwfp.nodeWait_lookup_some (Nat.le_add_left 2 m) hℓ₀ hz_a hlk
  rw [hst_eq, waitEntriesOf_removeWaitAtNode _ (Nat.le_add_left 2 m) hℓ₀ u zId, hup_eq,
    ← hzPrev_eq, waitEntriesOf_deleteAndGetQuotient hwfp (m + 1) (Nat.le_add_left 1 m)
      hltp.le uPrev z hz_prev_a (Nat.lt_succ_iff.mp hz_sl_lt)]

private theorem waitEntriesOf_deletePrefix_none {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st_post : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    {m : ℕ} (hℓ₀ : m + 2 ≤ P.depth)
    (hne : (st.nodeWait (m + 2) (Nat.le_add_left 2 m) hℓ₀
      (st.seeds.nodeAt (m + 2) hℓ₀ z)).dom.Nonempty)
    {kCur : Fin (2 ^ P.idBits (m + 2))} {kPrev : Fin (2 ^ P.idBits (m + 1))}
    {wl' : WaitingList (P.idBits (m + 2)) (P.idBits (m + 1)) (P.waitCap (m + 2))}
    {hd : Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1))}
    {tl : List (Fin (2 ^ P.idBits (m + 2)) × Fin (2 ^ P.idBits (m + 1)))}
    (hent : (st.nodeWait (m + 2) (Nat.le_add_left 2 m) hℓ₀
      (st.seeds.nodeAt (m + 2) hℓ₀ z)).entries = hd :: tl)
    (hpop_k : (st.nodeWait (m + 2) (Nat.le_add_left 2 m) hℓ₀
      (st.seeds.nodeAt (m + 2) hℓ₀ z)).pop hne = ((kCur, kPrev), wl'))
    (hst_eq : st_post =
      (st.deleteAndGetQuotient scheme (m + 1) (Nat.le_add_left 1 m) (by omega)
        (st.seeds.nodeAt (m + 1) (by omega) z) kPrev).1.removeWaitAtNode
        (m + 2) (Nat.le_add_left 2 m) hℓ₀ (st.seeds.nodeAt (m + 2) hℓ₀ z) kCur) :
    let u := st.seeds.nodeAt (m + 2) hℓ₀ z
    let uPrev := P.parentNode (m + 1) u
    waitEntriesOf P st_post = fun ℓ v =>
      if ℓ = m + 2 ∧ v = u.val then
        (stepWaitDeleteAt P (waitEntriesOf P st) (m + 1) uPrev.val hd.2.val ℓ v).filter
          (·.1 != hd.1.val)
      else stepWaitDeleteAt P (waitEntriesOf P st) (m + 1) uPrev.val hd.2.val ℓ v := by
  intro u uPrev
  have h1p : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hltp : m + 1 < P.depth := hℓ₀
  have hup_eq : st.seeds.nodeAt (m + 1) hltp.le z = uPrev :=
    (st.seeds.parentNode_nodeAt hltp z).symm
  let wl := st.nodeWait (m + 2) (Nat.le_add_left 2 m) hℓ₀ u
  have hent' : wl.entries = hd :: tl := hent
  have hpop_eq : wl.pop hne = (hd, wl.remove hd.1) := by
    rw [wl.pop_eq_head_remove hne]
    have hhd : wl.entries.head (mt wl.entries_eq_nil_iff_dom_empty.mp hne.ne_empty) = hd := by
      simp only [hent', List.head_cons]
    exact Prod.ext hhd (congrArg (wl.remove ·.1) hhd)
  have hspec := hwfp.nodeWait_pop_spec (Nat.le_add_left 2 m) hℓ₀ u hne
  rw [hpop_eq] at hspec
  obtain ⟨y, _, hy_act, _, hy_sl_lt, _,
      (hy_prev_id : st.seeds.idAt (m + 1) h1p hltp.le y = hd.2)⟩ := hspec
  have hy_mem := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy_act
  have hy_prev_a : y ∈ st.seeds.activeAt (P.paddedDom d) (m + 1) hltp.le uPrev :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hy_mem.1,
      (st.seeds.parentNode_nodeAt hltp y).symm.trans (congrArg (P.parentNode (m + 1)) hy_mem.2)⟩
  have hpair : (hd, wl.remove hd.1) = ((kCur, kPrev), wl') := hpop_eq.symm.trans hpop_k
  rw [Prod.mk.injEq] at hpair
  have hcur : hd.1 = kCur := congrArg Prod.fst hpair.1
  have hprev : hd.2 = kPrev := congrArg Prod.snd hpair.1
  rw [hst_eq, ← hcur, ← hprev, waitEntriesOf_removeWaitAtNode _ (Nat.le_add_left 2 m) hℓ₀ u hd.1,
    hup_eq, ← hy_prev_id, waitEntriesOf_deleteAndGetQuotient hwfp (m + 1) h1p hltp.le uPrev y
      hy_prev_a (Nat.lt_succ_iff.mp hy_sl_lt)]

/-- Exact scheme-independent `waitEntriesOf` transition for prefix deletion (`2 ≤ ℓ₀`), holding
even when `storeLvl z > ℓ₀`. -/
theorem waitEntriesOf_deletePrefix_eq {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st_post : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwfp : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (hsome : ∀ zPrev,
      (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z) = some zPrev →
      st_post =
        (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
          (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) zPrev).1.removeWaitAtNode
          ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z))
    (hnone : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z) = none →
      ∃ (hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).dom.Nonempty)
        (kCur : _) (kPrev : _) (wl' : _),
        (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).pop hne = ((kCur, kPrev), wl') ∧
        st_post =
          (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
            (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) kPrev).1.removeWaitAtNode
            ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) kCur) :
    waitEntriesOf P st_post =
      stepWaitDeleteAt P (waitEntriesOf P st) ℓ₀
        (st.seeds.nodeAt ℓ₀ hℓ₀ z).val
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z).val := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ₀ = m + 2 := ⟨ℓ₀ - 2, by omega⟩
  let u := st.seeds.nodeAt (m + 2) hℓ₀ z
  let zId := st.seeds.idAt (m + 2) (Nat.one_le_of_lt h2₀) hℓ₀ z
  let wl := st.nodeWait (m + 2) h2₀ hℓ₀ u
  have hwe_u : waitEntriesOf P st (m + 2) u.val = wl.entries.map fun p => (p.1.val, p.2.val) := by
    dsimp only [waitEntriesOf]
    exact dite_eq_left ⟨h2₀, hℓ₀, u.isLt⟩
  dsimp only [stepWaitDeleteAt]
  have hfin_u : (⟨u.val, u.isLt⟩ : Fin (P.numNodes (m + 2))) = u := Fin.eta u _
  rw [dite_eq_left u.isLt, hwe_u, find?_waitListRaw wl zId]
  cases hlk : wl.lookup zId with
  | some zPrev =>
    rw [Option.map_some, hfin_u]
    exact waitEntriesOf_deletePrefix_some hwfp hz hℓ₀ zPrev hlk (hsome zPrev hlk)
  | none =>
    obtain ⟨hne, kCur, kPrev, wl', hpop_k, hst_eq⟩ := hnone hlk
    have hne_e : wl.entries ≠ [] := mt wl.entries_eq_nil_iff_dom_empty.mp hne.ne_empty
    cases hent : wl.entries with
    | nil => exact absurd hent hne_e
    | cons hd tl =>
      rw [Option.map_none, List.map_cons, hfin_u]
      exact waitEntriesOf_deletePrefix_none hwfp hℓ₀ hne hent hpop_k hst_eq

end PrefixDelete

/-! ## Section 2: Canonical Leaf Ordering and Rebuild `WaitEntries` -/

/-- Lexicographic integer key `(nodeAt depth x, idAt depth x)` ordering leaf-routed items. -/
@[expose] noncomputable def canonLeafKey (P : TreeSchedule) (g : P.SeedAssignment)
    (x : Fin P.paddedUniv) : ℕ :=
  (g.nodeAt P.depth le_rfl x).val * 2 ^ P.idBits P.depth +
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val

/-- `canonLeafKey` compares lexicographically on `(nodeAt depth, idAt depth)`. -/
theorem canonLeafKey_le_iff (P : TreeSchedule) (g : P.SeedAssignment)
    (x y : Fin P.paddedUniv) :
    canonLeafKey P g x ≤ canonLeafKey P g y ↔
      (g.nodeAt P.depth le_rfl x).val < (g.nodeAt P.depth le_rfl y).val ∨
        ((g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val ∧
         (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val ≤
           (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val) := by
  dsimp only [canonLeafKey]
  set B := 2 ^ P.idBits P.depth
  set nx := (g.nodeAt P.depth le_rfl x).val
  set ny := (g.nodeAt P.depth le_rfl y).val
  set ix := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val
  set iy := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val
  have hix : ix < B := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).isLt
  have hiy : iy < B := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).isLt
  constructor
  · intro hle
    have hle' : nx * B + ix ≤ ny * B + iy := hle
    by_cases hlt : nx < ny
    · exact Or.inl hlt
    · by_cases heq : nx = ny
      · rw [heq] at hle'
        exact Or.inr ⟨heq, by omega⟩
      · have hgt : ny + 1 ≤ nx := by omega
        have hm := Nat.mul_le_mul_right B hgt
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
  · rintro (hlt | ⟨heq, hile⟩)
    · change nx * B + ix ≤ ny * B + iy
      have h1 : nx + 1 ≤ ny := hlt
      have hm := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · change nx * B + ix ≤ ny * B + iy
      rw [heq]
      omega

/-- Under leaf-ID injectivity on every leaf under `(lvl0, u₀)`, `canonLeafKey` is injective on
`g.activeAt S lvl0 hlvl0 u₀`. -/
theorem canonLeafKey_injOn {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)}
    (hinj_leaf : ∀ u : Fin (P.numNodes P.depth), P.InSubtree lvl0 u₀ P.depth u →
      Set.InjOn (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)
        (g.activeAt S P.depth le_rfl u)) :
    Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀) := by
  intro x hx y hy hkeq
  have h1 := (canonLeafKey_le_iff P g x y).mp hkeq.le
  have h2 := (canonLeafKey_le_iff P g y x).mp hkeq.ge
  have hne : (g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val := by omega
  have hie : (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val =
      (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val := by omega
  let u := g.nodeAt P.depth le_rfl x
  have hsub : P.InSubtree lvl0 u₀ P.depth u := by
    refine ⟨hlvl0, ?_⟩
    rw [g.ancestorAt_nodeAt hlvl0 le_rfl x]
    exact (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).2
  have hx_u : x ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).1, rfl⟩
  have hy_u : y ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy).1, (Fin.ext hne).symm⟩
  exact hinj_leaf u hsub hx_u hy_u (Fin.ext hie)

open scoped Classical in
/-- Canonical list of `g.activeAt S lvl0 hlvl0 u₀` sorted in increasing order of `canonLeafKey`. -/
@[expose] noncomputable def canonLeafSortedList (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : List (Fin P.paddedUniv) :=
  let A := g.activeAt S lvl0 hlvl0 u₀
  (A.image (canonLeafKey P g)).sort (· ≤ ·) |>.filterMap fun k =>
    if h : ∃ x ∈ A, canonLeafKey P g x = k then some h.choose else none

/-- Any injective listing `xk : Fin len → Fin P.paddedUniv` of `g.activeAt S lvl0 hlvl0 u₀` that is
monotone in `canonLeafKey` equals `canonLeafSortedList P g S lvl0 hlvl0 u₀`. -/
theorem list_ofFn_eq_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey P g (xk k₁) ≤ canonLeafKey P g (xk k₂)) :
    List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀ := by
  let A := g.activeAt S lvl0 hlvl0 u₀
  have hmem_ofFn : ∀ x, x ∈ List.ofFn xk ↔ x ∈ A := fun x => by
    dsimp only [A]
    rw [List.mem_ofFn, ← hxk_img]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hp_ofFn : (List.ofFn xk).Pairwise (fun a b => canonLeafKey P g a < canonLeafKey P g b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hle := hxk_mono ⟨i, hi⟩ ⟨j, hj⟩ hij.le
    have hne : xk ⟨i, hi⟩ ≠ xk ⟨j, hj⟩ := fun he => by
      have hi_eq := hxk_inj he
      simp only [Fin.mk.injEq] at hi_eq
      omega
    have hkne := mt (hinj_key ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
      ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩))) hne
    omega
  let ks := (A.image (canonLeafKey P g)).sort (· ≤ ·)
  let pick : ℕ → Option (Fin P.paddedUniv) := fun k =>
    if h : ∃ x ∈ A, canonLeafKey P g x = k then some h.choose else none
  have hpick_key : ∀ k a, pick k = some a → canonLeafKey P g a = k := fun k a h => by
    dsimp only [pick] at h
    split_ifs at h with hex
    cases h
    exact hex.choose_spec.2
  have hpick_mem : ∀ x, x ∈ ks.filterMap pick ↔ x ∈ A := fun x => by
    rw [List.mem_filterMap]
    refine ⟨fun ⟨_, _, hpk⟩ => ?_, fun hx => ?_⟩
    · dsimp only [pick] at hpk
      split_ifs at hpk with hex
      cases hpk
      exact hex.choose_spec.1
    · refine ⟨canonLeafKey P g x, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hx), ?_⟩
      dsimp only [pick]
      have hex : ∃ y ∈ A, canonLeafKey P g y = canonLeafKey P g x := ⟨x, hx, rfl⟩
      rw [dite_eq_left hex]
      exact congrArg some (hinj_key hex.choose_spec.1 hx hex.choose_spec.2)
  have hks_lt : ks.Pairwise (· < ·) :=
    ((A.image (canonLeafKey P g)).pairwise_sort (· ≤ ·)).and
      ((A.image (canonLeafKey P g)).sort_nodup (· ≤ ·)) |>.imp
      fun ⟨hab, hne⟩ => lt_of_le_of_ne hab hne
  have hp_can : (ks.filterMap pick).Pairwise (fun a b => canonLeafKey P g a < canonLeafKey P g b) :=
    hks_lt.filterMap pick fun k k' hlt a hpk b hpk' => by
      rw [hpick_key k a hpk, hpick_key k' b hpk']
      exact hlt
  have hperm : List.Perm (List.ofFn xk) (ks.filterMap pick) :=
    (List.perm_ext_iff_of_nodup (hp_ofFn.imp fun h => ne_of_apply_ne _ h.ne)
      (hp_can.imp fun h => ne_of_apply_ne _ h.ne)).mpr fun x =>
      (hmem_ofFn x).trans (hpick_mem x).symm
  dsimp only [canonLeafSortedList]
  exact List.Perm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 => absurd (h1.trans h2) (Nat.lt_irrefl _)) hp_ofFn hp_can hperm

/-- Canonical fiber rank counting overflow predecessors in `U` with equal key under `f`. -/
@[expose] def canonIdxRank {len : ℕ} (U : Finset (Fin len)) (f : Fin len → ℕ)
    (k : Fin len) : ℕ :=
  (U.filter fun i => i < k ∧ f i = f k).card

/-- Canonical bottom-up overflow set over the bottom `rem` levels of the tree. -/
@[expose] noncomputable def canonUnplacedDown (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) : (rem : ℕ) → rem ≤ P.depth → Finset (Fin len)
  | 0, _ => Finset.univ
  | rem + 1, hrem =>
    let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
    let m := P.depth - rem
    have hm : m ≤ P.depth := Nat.sub_le _ _
    U.filter fun k => P.tableCap m ≤ canonIdxRank U (fun i => (g.nodeAt m hm (xk i)).val) k

/-- Canonical waiting-list entry list produced during a subtree rebuild for node `(j, u)` inside
`InSubtree lvl0 u₀` on a sorted item function `xk`. -/
@[expose] noncomputable def rawWaitFromSorted (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) : List (ℕ × ℕ) :=
  let hrem : P.depth - j + 1 ≤ P.depth := by omega
  let U_j1 := canonUnplacedDown P g xk (P.depth - j + 1) hrem
  let OV_u := U_j1.filter fun i => g.nodeAt j hj (xk i) = u
  ((List.finRange len).filter fun i => decide (i ∈ OV_u)).reverse.map fun i =>
    ((g.idAt j (Nat.le_of_lt h2j) hj (xk i)).val,
     (g.idAt (j - 1) (by omega) (by omega) (xk i)).val)

/-- `rawWaitFromSorted` depends only on `List.ofFn xk`. -/
theorem rawWaitFromSorted_eq_of_list_eq {P : TreeSchedule} {g : P.SeedAssignment} {len₁ len₂ : ℕ}
    {xk₁ : Fin len₁ → Fin P.paddedUniv} {xk₂ : Fin len₂ → Fin P.paddedUniv}
    (heq : List.ofFn xk₁ = List.ofFn xk₂)
    (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    rawWaitFromSorted P g xk₁ j h2j hj u = rawWaitFromSorted P g xk₂ j h2j hj u := by
  have hlen : len₁ = len₂ := by
    have hcon := congrArg List.length heq
    rw [List.length_ofFn, List.length_ofFn] at hcon
    exact hcon
  subst hlen
  have hfun := List.ofFn_inj.mp heq
  subst hfun
  rfl

/-- Canonical waiting-list entries inside `InSubtree lvl0 u₀` for `(P, g, S)`. -/
@[expose] noncomputable def canonSubtreeWaitEntries (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : WaitEntries :=
  let xs := canonLeafSortedList P g S lvl0 hlvl0 u₀
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  fun j v =>
    if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
      rawWaitFromSorted P g xk j hc.1 hc.2.1 ⟨v, hc.2.2⟩
    else []

/-- When `List.ofFn xk` equals `canonLeafSortedList P g S lvl0 hlvl0 u₀`,
`canonSubtreeWaitEntries` at valid `(j, u)` agrees with `rawWaitFromSorted P g xk j h2j hj u`. -/
theorem canonSubtreeWaitEntries_eq_rawWaitFromSorted {P : TreeSchedule}
    {g : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)}
    {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth} {u₀ : Fin (P.numNodes lvl0)}
    {len : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (hlist : List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀)
    {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    canonSubtreeWaitEntries P g S lvl0 hlvl0 u₀ j u.val =
      rawWaitFromSorted P g xk j h2j hj u := by
  dsimp only [canonSubtreeWaitEntries]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩,
    rawWaitFromSorted_eq_of_list_eq (List.ofFn_getElem.trans hlist.symm)]

/-! ## Section 3: Non-Vacuity Witness -/

private example :
    ∃ (P : TreeSchedule) (g : P.SeedAssignment) (x₀ : Fin P.paddedUniv)
      (u₀ : Fin (P.numNodes 0)),
      canonLeafSortedList P g {x₀} 0 (Nat.zero_le _) u₀ = [x₀] ∧
      canonSubtreeWaitEntries P g {x₀} 0 (Nat.zero_le _) u₀ P.depth
        (g.nodeAt P.depth le_rfl x₀).val = [] := by
  have htn : thresholdN 1 1 = 2 ^ thresholdLogN 1 1 := thresholdN_eq 1 1
  have hlog_pos : 1 ≤ Nat.log 2 (thresholdN 1 1) :=
    (Nat.le_trans (by decide) (ValidRegime.four_le_thresholdLogN 1 1)).trans
      ((Nat.le_log_iff_pow_le Nat.one_lt_two (htn ▸ (Nat.two_pow_pos _).ne')).mpr htn.symm.le)
  have hv : ValidRegime (thresholdN 1 1 ^ 2) (2 ^ 64) (thresholdN 1 1) (thresholdN 1 1) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, Nat.two_pow_pos 64, le_rfl, by rw [pow_one], by rw [pow_one],
      htn ▸ Nat.two_pow_pos _, le_rfl, Nat.le_mul_of_pos_right _ hlog_pos⟩
  let P := canonicalSchedule hv
  let g : P.SeedAssignment :=
    ⟨fun _ _ _ => Classical.choice (Fintype.card_pos_iff.mp Fintype.card_pos)⟩
  let x₀ := P.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) P.two_le_cap⟩
  let u₀ : Fin (P.numNodes 0) := ⟨0, P.numNodes_pos 0⟩
  let xk : Fin 1 → Fin P.paddedUniv := fun _ => x₀
  have hact : g.activeAt {x₀} 0 (Nat.zero_le _) u₀ = {x₀} := by
    ext y
    rw [TreeSchedule.SeedAssignment.mem_activeAt_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hy, _⟩ => hy, fun hy => ⟨hy, Subsingleton.elim _ _⟩⟩
  have hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt {x₀} 0 (Nat.zero_le _) u₀) :=
    canonLeafKey_injOn fun _ _ a ha b hb _ =>
      (Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp ha).1).trans
        (Finset.mem_singleton.mp (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hb).1).symm
  have himg : Finset.univ.image xk = g.activeAt {x₀} 0 (Nat.zero_le _) u₀ := by
    rw [hact]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, xk,
      exists_const, eq_comm]
  have hlist := (list_ofFn_eq_canonLeafSortedList hinj_key (fun a b _ => Subsingleton.elim a b)
    himg (fun _ _ _ => le_rfl)).symm
  have h0_not : ∀ (rem : ℕ) (hrem : rem + 1 ≤ P.depth), rem = 0 →
      (0 : Fin 1) ∉ canonUnplacedDown P g xk (rem + 1) hrem := by
    rintro rem hrem rfl hmem
    have h2d := P.two_le_depth
    have hlt : 1 ≤ P.tableCap (P.depth - 0) := by
      dsimp only [TreeSchedule.tableCap]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact P.nLow_pos le_rfl
    have hrk : canonIdxRank (canonUnplacedDown P g xk 0 (Nat.le_of_succ_le hrem))
        (fun i : Fin 1 => (g.nodeAt (P.depth - 0) (Nat.sub_le _ _) (xk i)).val) 0 = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        absurd (Finset.mem_filter.mp hi).2.1 (by omega))
    exact absurd (hrk ▸ (Finset.mem_filter.mp hmem).2) (Nat.not_le_of_gt hlt)
  refine ⟨P, g, x₀, u₀, hlist, ?_⟩
  rw [canonSubtreeWaitEntries_eq_rawWaitFromSorted hlist.symm P.two_le_depth le_rfl
    (g.nodeAt P.depth le_rfl x₀)]
  dsimp only [rawWaitFromSorted]
  rw [List.filter_eq_nil_iff.mpr fun i _ => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [Finset.mem_filter, h0_not _ _ (Nat.sub_self _), false_and, decide_false,
      Bool.false_eq_true, not_false_eq_true]]
  rfl

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
