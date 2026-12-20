/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.BTree.Height
public import CslibFrontier.DataStructure.BTree.Insert
import Mathlib.Data.Finset.Sort

/-!
# Bulk loading of classic B-trees

Bottom-up bulk loading of the B-trees of [BayerMcCreight1972]: a tree is built from a list of
entries in one pass, level by level from the bottom. The shape invariants are those of
[CLRS2009], Chapter 18.

A level is a first tree followed by `(key, value, tree)` triples, all of its trees of one height;
the bottom level is the empty leaf and one triple per entry, each with an empty child. A round
cuts the triples of a level into groups of `t - 1` to `2 * t - 1` triples with one triple between
consecutive groups: each group becomes a node one level taller, and each triple between groups
moves up, its child becoming the first child of the next node. `groupSizes` chooses the sizes of
all groups but the last, with one look ahead: a group of `2 * t - 1` unless that would leave
fewer than `t - 1` triples for the rest, then one of `t - 1`. `packM` cuts a level by a list of
sizes, and `buildM` runs rounds until at most `2 * t - 1` triples are left, which become the
root. Below `2` the loader uses minimum degree `2`, so that every node built holds a key.

Each operation is defined once over an arbitrary monad `m`, with a node-visit action
`visit : m Unit` that fires once per node built; no comparator is needed, since the input order
is kept. The pure operations are the `Id` instantiations with `visit := pure ()`. All recursion is
structural, on a fuel argument or on the list of sizes, so the definitions are `@[expose]`d and
`decide` evaluates bulk loading on concrete inputs; when the fuel runs out, the remaining level
becomes a single node, which keeps the entries. Costs are not stated here.

## Main definitions

* `groupSizes`: the sizes of the groups a round cuts.
* `Cslib.DataStructure.MultiWay.packLevelM`, `Cslib.DataStructure.MultiWay.buildLevelM`,
  `Cslib.DataStructure.MultiWay.packLevel`, `Cslib.DataStructure.MultiWay.buildLevel`:
  child-type-polymorphic bottom-up level packing and bulk-loading rounds shared with `BPlusTree`.
* `packM`, `buildM`, `ofSortedListM`, `ofSortedList`: one round, all rounds, and bulk loading.
* `IsGrouping`: the shape of the group sizes.

## Main results

* `Cslib.IsMonadHom.map_packLevelM`, `Cslib.IsMonadHom.map_buildLevelM`,
  `Cslib.IsMonadHom.map_ofSortedListM`: a monad morphism commutes with bulk loading.
* `Cslib.DataStructure.MultiWay.toList_packLevel`, `Cslib.DataStructure.MultiWay.toList_buildLevel`,
  `Cslib.DataStructure.MultiWay.packLevel_of_isGrouping`,
  `Cslib.DataStructure.MultiWay.buildLevel_invariant`: polymorphic entry, length, and
  level-invariant theorems for bottom-up multi-way bulk loading.
* `toList_ofSortedList`: bulk loading keeps the entries in order, for every list and every `t`.
* `height_ofSortedList_le`: for `2 ≤ t`, the height bound of `IsWF.height_le_log`, for every
  list.
* `isWF_ofSortedList`: on a sorted list, the result is well-formed.
* `exists_isWF_toList_map_snd_eq`: over an infinite key type, every list of values is the value
  list of a well-formed tree of that many entries with distinct keys.
* `lookup_ofSortedList`: on a sorted list, lookup is `List.lookup`.

## References

* [R. Bayer and E. McCreight, *Organization and Maintenance of Large Ordered
  Indexes*][BayerMcCreight1972]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 18][CLRS2009]

Ported from `cslib-community/EpsilonEridani` at commit `1966ab476`:
[EpsilonEridani/Algorithms/Lean/BTree/OfSortedList.lean](https://github.com/cslib-community/EpsilonEridani/blob/1966ab476f5db00425c83e19857fd38ba01143c4/EpsilonEridani/Algorithms/Lean/BTree/OfSortedList.lean).
-/

public section

universe w

namespace Cslib.DataStructure.BTree

/-- The sizes of all groups but the last when the `r` triples of a level are cut into groups of
`t - 1` to `2 * t - 1` triples with one triple between groups, with recursion bounded by `fuel`.
A group has `2 * t - 1` triples unless that would leave fewer than `t - 1`, then `t - 1`. -/
@[expose] def groupSizes (t : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, r =>
    if r ≤ 2 * t - 1 then []
    else
      let s := if r < 3 * t - 1 then t - 1 else 2 * t - 1
      s :: groupSizes t fuel (r - s - 1)

/-- Out of fuel, no group is cut. -/
@[simp] theorem groupSizes_zero (t r : ℕ) : groupSizes t 0 r = [] := rfl

/-- At most `2 * t - 1` triples form the last group, and no group is cut. -/
@[simp] theorem groupSizes_of_le {t fuel r : ℕ} (h : r ≤ 2 * t - 1) :
    groupSizes t fuel r = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [groupSizes, h, ↓reduceIte]

/-- More than `2 * t - 1` triples: cut a group of `t - 1` when one of `2 * t - 1` would leave
fewer than `t - 1` triples, and otherwise one of `2 * t - 1`. -/
theorem groupSizes_succ_of_lt {t fuel r : ℕ} (h : 2 * t - 1 < r) :
    groupSizes t (fuel + 1) r =
      (if r < 3 * t - 1 then t - 1 else 2 * t - 1) ::
        groupSizes t fuel (r - (if r < 3 * t - 1 then t - 1 else 2 * t - 1) - 1) := by
  simp only [groupSizes, Nat.not_le.2 h, ↓reduceIte]

/-! ### Group sizes -/

/-- `IsGrouping t r ss`: the `r` triples of a level are cut into groups of `t - 1` to
`2 * t - 1` triples with one triple between consecutive groups, the groups but the last having
the sizes `ss`. -/
inductive IsGrouping (t : ℕ) : ℕ → List ℕ → Prop
  /-- The last group, of `t - 1` to `2 * t - 1` triples. -/
  | last {r : ℕ} : t - 1 ≤ r → r ≤ 2 * t - 1 → IsGrouping t r []
  /-- A group of `s` triples, the triple after it, and a grouping of the remaining `r`. -/
  | cut {s r : ℕ} {ss : List ℕ} : t - 1 ≤ s → s ≤ 2 * t - 1 → IsGrouping t r ss →
      IsGrouping t (s + 1 + r) (s :: ss)

/-- `groupSizes` cuts `r` triples, at least `t - 1` of them, into a grouping, given fuel at
least `r`. -/
theorem isGrouping_groupSizes {t fuel r : ℕ} (hr : t - 1 ≤ r) (hf : r ≤ fuel) :
    IsGrouping t r (groupSizes t fuel r) := by
  induction fuel generalizing r with
  | zero => exact groupSizes_zero t r ▸ .last hr (by omega)
  | succ fuel ih =>
    rcases Nat.lt_or_ge (2 * t - 1) r with h | h
    · rw [groupSizes_succ_of_lt h]
      set s := if r < 3 * t - 1 then t - 1 else 2 * t - 1
      have hs : t - 1 ≤ s ∧ s ≤ 2 * t - 1 ∧ t - 1 ≤ r - s - 1 ∧
          r - s - 1 ≤ fuel ∧ s + 1 + (r - s - 1) = r := by
        dsimp only [s]
        split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      have hcut := IsGrouping.cut hs.1 hs.2.1 (ih hs.2.2.1 hs.2.2.2.1)
      rwa [hs.2.2.2.2] at hcut
    · exact groupSizes_of_le h ▸ .last hr h

/-- At minimum degree at least `2`, a grouping has fewer than half as many sizes as triples: every
group but the last takes at least one triple and the one after it, and the last at least one. -/
theorem IsGrouping.two_mul_length_lt {t r : ℕ} {ss : List ℕ} (ht : 2 ≤ t)
    (hg : IsGrouping t r ss) : 2 * ss.length < r := by
  induction hg with
  | last hr _ => simp only [List.length_nil]; omega
  | cut _ _ _ ih => simp only [List.length_cons]; omega

end BTree

/-! ### Polymorphic multi-way bulk loading -/

namespace MultiWay

section Polymorphic

variable {T E : Type} {m : Type → Type w} [Monad m]

/-- Polymorphic cutting of a multi-way tree level by a list of group sizes: each group of `s`
entries becomes a node via `mkNode`, while the entry after it moves up with the node built over
the remaining level via `withChild`. `visit` fires once per node built. -/
@[expose] def packLevelM (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (visit : m Unit) (first : T) (rest : List E) : List ℕ → m (T × List E)
  | [] => do visit; pure (mkNode first rest, [])
  | s :: ss =>
    match rest.drop s with
    | [] => do visit; pure (mkNode first rest, [])
    | e :: rest' => do
      visit
      let p ← packLevelM mkNode child withChild visit (child e) rest' ss
      pure (mkNode first (rest.take s), withChild e p.1 :: p.2)

/-- Polymorphic rounds of bottom-up bulk loading at minimum degree `t`, bounded by `fuel`. -/
@[expose] def buildLevelM (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (t : ℕ) (visit : m Unit) : ℕ → T → List E → m T
  | _, first, [] => pure first
  | fuel, first, e :: es =>
    if (e :: es).length ≤ 2 * t - 1 then do visit; pure (mkNode first (e :: es))
    else
      match fuel with
      | 0 => do visit; pure (mkNode first (e :: es))
      | fuel + 1 => do
        let p ← packLevelM mkNode child withChild visit first (e :: es)
          (BTree.groupSizes t (e :: es).length (e :: es).length)
        buildLevelM mkNode child withChild t visit fuel p.1 p.2

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {T E : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with polymorphic level packing. -/
theorem _root_.Cslib.IsMonadHom.map_packLevelM (hf : IsMonadHom m n f)
    (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (visit : m Unit) (first : T) (rest : List E) (ss : List ℕ) :
    f (MultiWay.packLevelM mkNode child withChild visit first rest ss) =
      MultiWay.packLevelM mkNode child withChild (f visit) first rest ss := by
  induction ss generalizing first rest with
  | nil => simp only [MultiWay.packLevelM, hf.map_bind, hf.map_pure]
  | cons s ss ih =>
    unfold MultiWay.packLevelM
    cases rest.drop s <;> simp only [hf.map_bind, hf.map_pure, ih]

/-- A monad morphism commutes with polymorphic bulk-loading rounds. -/
theorem _root_.Cslib.IsMonadHom.map_buildLevelM (hf : IsMonadHom m n f)
    (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : T) (rest : List E) :
    f (MultiWay.buildLevelM mkNode child withChild t visit fuel first rest) =
      MultiWay.buildLevelM mkNode child withChild t (f visit) fuel first rest := by
  induction fuel generalizing first rest with
  | zero =>
    rcases rest with _ | ⟨e, es⟩ <;> simp only [MultiWay.buildLevelM, hf.map_pure]
    split_ifs <;> simp only [hf.map_bind, hf.map_pure]
  | succ fuel ih =>
    rcases rest with _ | ⟨e, es⟩ <;> simp only [MultiWay.buildLevelM, hf.map_pure]
    split_ifs <;> simp only [hf.map_bind, hf.map_pure, hf.map_packLevelM, ih]

end Transfer

section Pure

variable {T E : Type} {mkNode : T → List E → T} {child : E → T} {withChild : E → T → E}

/-- Pure polymorphic level packing. -/
@[expose] def packLevel (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (first : T) (rest : List E) (ss : List ℕ) : T × List E :=
  Id.run (packLevelM mkNode child withChild (pure ()) first rest ss)

/-- Pure polymorphic bulk-loading rounds. -/
@[expose] def buildLevel (mkNode : T → List E → T) (child : E → T) (withChild : E → T → E)
    (t fuel : ℕ) (first : T) (rest : List E) : T :=
  Id.run (buildLevelM mkNode child withChild t (pure ()) fuel first rest)

/-- With no sizes left, `packLevel` builds a single node over the whole level. -/
@[simp] theorem packLevel_nil (first : T) (rest : List E) :
    packLevel mkNode child withChild first rest [] = (mkNode first rest, []) := rfl

/-- Cutting at a size beyond the level leaves the whole level as one node. -/
theorem packLevel_cons_of_drop_eq_nil {first : T} {rest : List E} {s : ℕ} (ss : List ℕ)
    (h : rest.drop s = []) :
    packLevel mkNode child withChild first rest (s :: ss) = (mkNode first rest, []) := by
  simp only [packLevel, packLevelM, h]; rfl

/-- A group of `s` entries becomes a node, and the entry after it moves up over the packed rest. -/
theorem packLevel_cons_of_drop_eq_cons {first : T} {rest : List E} {s : ℕ} {e : E}
    {rest' : List E} (ss : List ℕ) (h : rest.drop s = e :: rest') :
    packLevel mkNode child withChild first rest (s :: ss) =
      (mkNode first (rest.take s),
        withChild e (packLevel mkNode child withChild (child e) rest' ss).1 ::
          (packLevel mkNode child withChild (child e) rest' ss).2) := by
  simp only [packLevel, packLevelM, h]; rfl

/-- A level with no branch entries evaluates to its first tree. -/
@[simp] theorem buildLevel_nil (t fuel : ℕ) (first : T) :
    buildLevel mkNode child withChild t fuel first [] = first := by
  cases fuel <;> rfl

/-- A nonempty level of at most `2 * t - 1` entries becomes a single root node. -/
theorem buildLevel_of_length_le {t fuel : ℕ} {first : T} {rest : List E}
    (hne : rest ≠ []) (h : rest.length ≤ 2 * t - 1) :
    buildLevel mkNode child withChild t fuel first rest = mkNode first rest := by
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases fuel <;> simp only [buildLevel, buildLevelM, h, ↓reduceIte] <;> rfl

/-- Out of fuel, a level of more than `2 * t - 1` entries becomes a single node. -/
theorem buildLevel_zero_of_lt {t : ℕ} {first : T} {rest : List E}
    (h : 2 * t - 1 < rest.length) :
    buildLevel mkNode child withChild t 0 first rest = mkNode first rest := by
  obtain ⟨e, es, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h))
  simp only [buildLevel, buildLevelM, Nat.not_le.2 h, ↓reduceIte]; rfl

/-- A level of more than `2 * t - 1` entries packs one round by `BTree.groupSizes` and recurses. -/
theorem buildLevel_succ_of_lt {t fuel : ℕ} {first : T} {rest : List E}
    (h : 2 * t - 1 < rest.length) :
    buildLevel mkNode child withChild t (fuel + 1) first rest =
      buildLevel mkNode child withChild t fuel
        (packLevel mkNode child withChild first rest
          (BTree.groupSizes t rest.length rest.length)).1
        (packLevel mkNode child withChild first rest
          (BTree.groupSizes t rest.length rest.length)).2 := by
  obtain ⟨e, es, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt h))
  simp only [buildLevel, buildLevelM, Nat.not_le.2 h, ↓reduceIte]; rfl

/-- The first tree produced by `packLevel` is always a node built directly over `first`. -/
theorem exists_packLevel_fst (first : T) (rest : List E) (ss : List ℕ) :
    ∃ rs, (packLevel mkNode child withChild first rest ss).1 = mkNode first rs := by
  cases ss with
  | nil => exact ⟨rest, rfl⟩
  | cons s ss =>
    rcases h : rest.drop s with _ | ⟨_, _⟩
    · exact ⟨rest, congrArg Prod.fst (packLevel_cons_of_drop_eq_nil ss h)⟩
    · exact ⟨rest.take s, congrArg Prod.fst (packLevel_cons_of_drop_eq_cons ss h)⟩

/-- Induction principle following the rounds of `buildLevel`. -/
theorem buildLevel_ind {P : ℕ → T → List E → Prop} {Q : T → Prop} {t : ℕ}
    (hnil : ∀ fuel fst, P fuel fst [] → Q fst)
    (hroot : ∀ fuel fst rs, rs ≠ [] → (fuel = 0 ∨ rs.length ≤ 2 * t - 1) → P fuel fst rs →
      Q (mkNode fst rs))
    (hstep : ∀ fuel fst rs, 2 * t - 1 < rs.length → P (fuel + 1) fst rs →
      P fuel
        (packLevel mkNode child withChild fst rs (BTree.groupSizes t rs.length rs.length)).1
        (packLevel mkNode child withChild fst rs (BTree.groupSizes t rs.length rs.length)).2) :
    ∀ fuel first rest, P fuel first rest →
      Q (buildLevel mkNode child withChild t fuel first rest)
  | _, first, [], hp => buildLevel_nil .. ▸ hnil _ first hp
  | 0, first, e :: es, hp =>
    (show buildLevel mkNode child withChild t 0 first (e :: es) = mkNode first (e :: es) by
      simp only [buildLevel, buildLevelM]; split_ifs <;> rfl) ▸
      hroot 0 first _ (List.cons_ne_nil e es) (Or.inl rfl) hp
  | fuel + 1, first, e :: es, hp =>
    if hle : (e :: es).length ≤ 2 * t - 1 then
      buildLevel_of_length_le (List.cons_ne_nil e es) hle ▸
        hroot (fuel + 1) first _ (List.cons_ne_nil e es) (Or.inr hle) hp
    else
      buildLevel_succ_of_lt (Nat.lt_of_not_ge hle) ▸
        buildLevel_ind hnil hroot hstep fuel _ _ (hstep fuel first _ (Nat.lt_of_not_ge hle) hp)

/-- Packing a level preserves the flattened entries in order. -/
theorem toList_packLevel {γ : Type*} (toEntries : T → List γ) (entryPrefix : E → List γ)
    (hnode : ∀ fst rs, toEntries (mkNode fst rs) =
      toEntries fst ++ rs.flatMap fun e => entryPrefix e ++ toEntries (child e))
    (hchild : ∀ e c, child (withChild e c) = c)
    (hpref : ∀ e c, entryPrefix (withChild e c) = entryPrefix e)
    (first : T) (rest : List E) (ss : List ℕ) :
    toEntries (packLevel mkNode child withChild first rest ss).1 ++
        ((packLevel mkNode child withChild first rest ss).2.flatMap fun e =>
          entryPrefix e ++ toEntries (child e)) =
      toEntries first ++ rest.flatMap fun e => entryPrefix e ++ toEntries (child e) := by
  induction ss generalizing first rest with
  | nil => simp only [packLevel_nil, hnode, List.flatMap_nil, List.append_nil]
  | cons s ss ih =>
    rcases hd : rest.drop s with _ | ⟨e, rest'⟩
    · simp only [packLevel_cons_of_drop_eq_nil ss hd, hnode, List.flatMap_nil, List.append_nil]
    · rw [packLevel_cons_of_drop_eq_cons ss hd]
      conv_rhs => rw [← List.take_append_drop s rest, hd]
      simp only [hnode, hchild, hpref, List.flatMap_cons, List.flatMap_append, List.append_assoc,
        ih]

/-- Running bulk-loading rounds preserves the flattened entries of a level in order. -/
theorem toList_buildLevel {γ : Type*} (toEntries : T → List γ) (entryPrefix : E → List γ)
    (hnode : ∀ fst rs, toEntries (mkNode fst rs) =
      toEntries fst ++ rs.flatMap fun e => entryPrefix e ++ toEntries (child e))
    (hchild : ∀ e c, child (withChild e c) = c)
    (hpref : ∀ e c, entryPrefix (withChild e c) = entryPrefix e)
    (t fuel : ℕ) (first : T) (rest : List E) :
    toEntries (buildLevel mkNode child withChild t fuel first rest) =
      toEntries first ++ rest.flatMap fun e => entryPrefix e ++ toEntries (child e) :=
  buildLevel_ind (P := fun _ fst rs =>
      toEntries fst ++ rs.flatMap (fun e => entryPrefix e ++ toEntries (child e)) =
        toEntries first ++ rest.flatMap fun e => entryPrefix e ++ toEntries (child e))
    (fun _ _ hp => by simpa only [List.flatMap_nil, List.append_nil] using hp)
    (fun _ _ _ _ _ hp => (hnode _ _).trans hp)
    (fun _ _ _ _ hp => (toList_packLevel toEntries entryPrefix hnode hchild hpref ..).trans hp)
    fuel first rest rfl

/-- Packing a level of height-`h` trees satisfying `P h` by a valid grouping produces a level of
height-`h + 1` trees satisfying `P (h + 1)`, with one output branch entry per cut size. -/
theorem packLevel_of_isGrouping {P : ℕ → T → Prop} {t h r : ℕ} {ss : List ℕ}
    {first : T} {rest : List E}
    (hchild : ∀ e c, child (withChild e c) = c)
    (hnode : ∀ {fst : T} {rs : List E}, P h fst → (∀ e ∈ rs, P h (child e)) →
      t - 1 ≤ rs.length → rs.length ≤ 2 * t - 1 → P (h + 1) (mkNode fst rs))
    (hg : BTree.IsGrouping t r ss) (hr : rest.length = r)
    (hf : P h first) (hrest : ∀ e ∈ rest, P h (child e)) :
    P (h + 1) (packLevel mkNode child withChild first rest ss).1 ∧
      (∀ e ∈ (packLevel mkNode child withChild first rest ss).2, P (h + 1) (child e)) ∧
      (packLevel mkNode child withChild first rest ss).2.length = ss.length := by
  induction hg generalizing first rest with
  | last h₁ h₂ =>
    exact packLevel_nil .. ▸
      ⟨hnode hf hrest (by omega) (by omega), fun _ h => absurd h List.not_mem_nil, rfl⟩
  | @cut s r ss h₁ h₂ _ ih =>
    rcases hd : rest.drop s with _ | ⟨e, rest'⟩
    · exact absurd (List.drop_eq_nil_iff.1 hd) (by omega)
    · have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hlen
      have hmem : ∀ x ∈ e :: rest', x ∈ rest := fun _ hx => List.mem_of_mem_drop (hd ▸ hx)
      obtain ⟨hf', hr', hlen'⟩ := ih (by omega) (hrest e (hmem e List.mem_cons_self))
        fun x hx => hrest x (hmem x (List.mem_cons_of_mem _ hx))
      exact packLevel_cons_of_drop_eq_cons ss hd ▸
        ⟨hnode hf (fun x hx => hrest x (List.mem_of_mem_take hx))
          (by rw [List.length_take]; omega) (by rw [List.length_take]; omega),
          List.forall_mem_cons.2 ⟨hchild e _ ▸ hf', hr'⟩, congrArg Nat.succ hlen'⟩

/-- Bottom-up rounds from a valid height-`h` level establish a root invariant `Q`, given fuel at
least the level's branch count. -/
theorem buildLevel_invariant {P : ℕ → T → Prop} {Q : T → Prop} {t h fuel : ℕ}
    {first : T} {rest : List E}
    (hchild : ∀ e c, child (withChild e c) = c)
    (hnode : ∀ {h' : ℕ} {fst : T} {rs : List E}, P h' fst → (∀ e ∈ rs, P h' (child e)) →
      t - 1 ≤ rs.length → rs.length ≤ 2 * t - 1 → P (h' + 1) (mkNode fst rs))
    (hsingle : ∀ {h' : ℕ} {tr : T}, P h' tr → Q tr)
    (hroot : ∀ {h' : ℕ} {fst : T} {rs : List E}, rs ≠ [] → rs.length ≤ 2 * t - 1 →
      P h' fst → (∀ e ∈ rs, P h' (child e)) → Q (mkNode fst rs))
    (ht : 2 ≤ t) (hf : P h first) (hrest : ∀ e ∈ rest, P h (child e))
    (hfuel : rest.length ≤ fuel) :
    Q (buildLevel mkNode child withChild t fuel first rest) :=
  buildLevel_ind
    (P := fun fuel' fst rs => ∃ h', P h' fst ∧ (∀ e ∈ rs, P h' (child e)) ∧ rs.length ≤ fuel')
    (fun _ _ ⟨_, hf', _, _⟩ => hsingle hf')
    (fun _ _ _ hne hle ⟨_, hf', hr', hlen⟩ =>
      hroot hne (hle.resolve_left fun h0 => hne (List.eq_nil_of_length_eq_zero (by omega)))
        hf' hr')
    (fun _ _ rs hlt ⟨h', hf', hr', hle⟩ =>
      let hg := BTree.isGrouping_groupSizes (t := t) (fuel := rs.length) (r := rs.length)
        (by omega) le_rfl
      let ⟨hf'', hr'', hlen⟩ := packLevel_of_isGrouping hchild hnode hg rfl hf' hr'
      ⟨h' + 1, hf'', hr'', by have := hg.two_mul_length_lt ht; omega⟩)
    fuel first rest ⟨h, hf, hrest, hfuel⟩

end Pure

end MultiWay

namespace BTree

section Polymorphic

variable {α β : Type} {m : Type → Type w} [Monad m]

/-- Cut a level by a list of group sizes: the node over the first group, and the next level's
triples, each a key moved up with the node over the following group. The last group takes the
remaining triples. `visit` fires once per node built. -/
@[expose] def packM (visit : m Unit) (first : BTree α β) (rest : List (Triple α β))
    (ss : List ℕ) : m (BTree α β × List (Triple α β)) :=
  MultiWay.packLevelM .node Triple.child (fun (e : Triple α β) c => (e.1, e.val, c))
    visit first rest ss

/-- With no sizes left, the whole level is one node. -/
@[simp] theorem packM_nil (visit : m Unit) (first : BTree α β)
    (rest : List (Triple α β)) :
    packM visit first rest [] = (do visit; pure (.node first rest, [])) := rfl

/-- A group of `s` triples becomes a node, and the triple after it moves up over the rest. -/
theorem packM_cons (visit : m Unit) (first : BTree α β) (rest : List (Triple α β))
    (s : ℕ) (ss : List ℕ) :
    packM visit first rest (s :: ss) =
      (match rest.drop s with
      | [] => do visit; pure (.node first rest, [])
      | (k, v, c) :: rest' => do
        visit
        let p ← packM visit c rest' ss
        pure (.node first (rest.take s), (k, v, p.1) :: p.2)) := by
  simp only [packM, MultiWay.packLevelM]
  rcases rest.drop s with _ | ⟨⟨_, _, _⟩, _⟩ <;> rfl

/-- Rounds of bulk loading at minimum degree `t`, at most `fuel` of them: a level with no
triples is its first tree, a level with at most `2 * t - 1` triples becomes the root, and a
longer one is cut by `groupSizes` into the next level. Out of fuel, the level becomes one
node. -/
@[expose] def buildM (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BTree α β)
    (rest : List (Triple α β)) : m (BTree α β) :=
  MultiWay.buildLevelM .node Triple.child (fun (e : Triple α β) c => (e.1, e.val, c))
    t visit fuel first rest

/-- A level with no triples is its first tree. -/
@[simp] theorem buildM_nil (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BTree α β) :
    buildM t visit fuel first [] = pure first := by
  cases fuel <;> rfl

/-- A round of bulk loading on a level with triples. -/
theorem buildM_cons (t : ℕ) (visit : m Unit) (fuel : ℕ) (first : BTree α β)
    (e : Triple α β) (es : List (Triple α β)) :
    buildM t visit fuel first (e :: es) =
      (if (e :: es).length ≤ 2 * t - 1 then do visit; pure (.node first (e :: es))
      else
        match fuel with
        | 0 => do visit; pure (.node first (e :: es))
        | fuel + 1 => do
          let p ← packM visit first (e :: es) (groupSizes t (e :: es).length (e :: es).length)
          buildM t visit fuel p.1 p.2) := by
  cases fuel <;> rfl

/-- Bulk loading at minimum degree `t`, or `2` when `t` is below `2`: the rounds of `buildM`
from the bottom level of empty children, with fuel the number of entries. -/
@[expose] def ofSortedListM (t : ℕ) (visit : m Unit) (l : List (α × β)) : m (BTree α β) :=
  buildM (max t 2) visit l.length .leaf (l.map fun p => (p.1, p.2, .leaf))

/-- Bulk loading runs the rounds of `buildM` at minimum degree `max t 2`. -/
theorem ofSortedListM_def (t : ℕ) (visit : m Unit) (l : List (α × β)) :
    ofSortedListM t visit l =
      buildM (max t 2) visit l.length .leaf (l.map fun p => (p.1, p.2, .leaf)) := rfl

/-- Bulk loading the empty list builds the empty tree, without a visit. -/
@[simp] theorem ofSortedListM_nil (t : ℕ) (visit : m Unit) :
    ofSortedListM t visit ([] : List (α × β)) = pure .leaf := rfl

end Polymorphic

section Transfer

open Cslib (IsMonadHom)

variable {α β : Type} {m n : Type → Type*} [Monad m] [Monad n]
  {f : {γ : Type} → m γ → n γ}

/-- A monad morphism commutes with cutting a level. -/
theorem _root_.Cslib.IsMonadHom.map_packM (hf : IsMonadHom m n f) (visit : m Unit)
    (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    f (packM visit first rest ss) = packM (f visit) first rest ss :=
  hf.map_packLevelM ..

/-- A monad morphism commutes with the rounds of bulk loading. -/
theorem _root_.Cslib.IsMonadHom.map_buildM (hf : IsMonadHom m n f) (t : ℕ) (visit : m Unit)
    (fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    f (buildM t visit fuel first rest) = buildM t (f visit) fuel first rest :=
  hf.map_buildLevelM ..

/-- A monad morphism commutes with bulk loading. -/
theorem _root_.Cslib.IsMonadHom.map_ofSortedListM (hf : IsMonadHom m n f) (t : ℕ)
    (visit : m Unit) (l : List (α × β)) :
    f (ofSortedListM t visit l) = ofSortedListM t (f visit) l :=
  hf.map_buildM _ visit _ _ _

end Transfer

section Pure

variable {α β : Type} {t : ℕ}

/-- Pure cutting of a level by a list of group sizes. -/
@[expose] def pack (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    BTree α β × List (Triple α β) :=
  Id.run (packM (pure ()) first rest ss)

/-- Pure rounds of bulk loading. -/
@[expose] def build (t fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    BTree α β :=
  Id.run (buildM t (pure ()) fuel first rest)

/-- Pure bulk loading. -/
@[expose] def ofSortedList (t : ℕ) (l : List (α × β)) : BTree α β :=
  Id.run (ofSortedListM t (pure ()) l)

/-- `pack` is the `Id` instantiation of `packM`. -/
theorem pack_def (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    pack first rest ss = Id.run (packM (pure ()) first rest ss) := (rfl)

/-- `build` is the `Id` instantiation of `buildM`. -/
theorem build_def (fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    build t fuel first rest = Id.run (buildM t (pure ()) fuel first rest) := (rfl)

/-- `ofSortedList` is the `Id` instantiation of `ofSortedListM`. -/
theorem ofSortedList_def (l : List (α × β)) :
    ofSortedList t l = Id.run (ofSortedListM t (pure ()) l) := (rfl)

/-- With no sizes left, the whole level is one node. -/
@[simp] theorem pack_nil (first : BTree α β) (rest : List (Triple α β)) :
    pack first rest [] = (.node first rest, []) := rfl

/-- Cutting at a size beyond the level leaves the whole level as one node. -/
theorem pack_cons_of_drop_eq_nil {first : BTree α β} {rest : List (Triple α β)} {s : ℕ}
    (ss : List ℕ) (h : rest.drop s = []) : pack first rest (s :: ss) = (.node first rest, []) :=
  MultiWay.packLevel_cons_of_drop_eq_nil ss h

/-- A group of `s` triples becomes a node, and the triple after it moves up over the rest. -/
theorem pack_cons_of_drop_eq_cons {first : BTree α β} {rest : List (Triple α β)} {s : ℕ}
    {k : α} {v : β} {c : BTree α β} {rest' : List (Triple α β)} (ss : List ℕ)
    (h : rest.drop s = (k, v, c) :: rest') :
    pack first rest (s :: ss) =
      (.node first (rest.take s), (k, v, (pack c rest' ss).1) :: (pack c rest' ss).2) :=
  MultiWay.packLevel_cons_of_drop_eq_cons ss h

/-- A level with no triples is its first tree. -/
@[simp] theorem build_nil (fuel : ℕ) (first : BTree α β) : build t fuel first [] = first :=
  MultiWay.buildLevel_nil t fuel first

/-- A level of at most `2 * t - 1` triples becomes the root. -/
theorem build_of_length_le {fuel : ℕ} {first : BTree α β} {rest : List (Triple α β)}
    (hne : rest ≠ []) (h : rest.length ≤ 2 * t - 1) :
    build t fuel first rest = .node first rest :=
  MultiWay.buildLevel_of_length_le hne h

/-- Out of fuel, a level of more than `2 * t - 1` triples becomes one node. -/
theorem build_zero_of_lt {first : BTree α β} {rest : List (Triple α β)}
    (h : 2 * t - 1 < rest.length) : build t 0 first rest = .node first rest :=
  MultiWay.buildLevel_zero_of_lt h

/-- A level of more than `2 * t - 1` triples is cut by `groupSizes` into the next level. -/
theorem build_succ_of_lt {fuel : ℕ} {first : BTree α β} {rest : List (Triple α β)}
    (h : 2 * t - 1 < rest.length) :
    build t (fuel + 1) first rest =
      build t fuel (pack first rest (groupSizes t rest.length rest.length)).1
        (pack first rest (groupSizes t rest.length rest.length)).2 :=
  MultiWay.buildLevel_succ_of_lt h

/-- Bulk loading runs the rounds of `build` at minimum degree `max t 2`. -/
theorem ofSortedList_eq_build (l : List (α × β)) :
    ofSortedList t l = build (max t 2) l.length .leaf (l.map fun p => (p.1, p.2, .leaf)) := rfl

/-- Bulk loading the empty list builds the empty tree. -/
@[simp] theorem ofSortedList_nil : ofSortedList t ([] : List (α × β)) = .leaf := rfl

/-! ### Entries -/

/-- Cutting a level keeps its entries in order. -/
theorem toList_pack (first : BTree α β) (rest : List (Triple α β)) (ss : List ℕ) :
    (pack first rest ss).1.toList ++ toListRest (pack first rest ss).2 =
      first.toList ++ toListRest rest := by
  rw [toListRest_eq_flatMap, toListRest_eq_flatMap]
  exact MultiWay.toList_packLevel (mkNode := .node) (child := Triple.child)
    (withChild := fun (e : Triple α β) c => (e.1, e.val, c)) BTree.toList
    (fun e : Triple α β => [(e.1, e.val)])
    (fun _ _ => congrArg (_ ++ ·) toListRest_eq_flatMap) (fun _ _ => rfl) (fun _ _ => rfl)
    first rest ss

/-- The rounds of bulk loading keep the entries of a level in order. -/
theorem toList_build (fuel : ℕ) (first : BTree α β) (rest : List (Triple α β)) :
    (build t fuel first rest).toList = first.toList ++ toListRest rest := by
  rw [toListRest_eq_flatMap]
  exact MultiWay.toList_buildLevel (mkNode := .node) (child := Triple.child)
    (withChild := fun (e : Triple α β) c => (e.1, e.val, c)) BTree.toList
    (fun e : Triple α β => [(e.1, e.val)])
    (fun _ _ => congrArg (_ ++ ·) toListRest_eq_flatMap) (fun _ _ => rfl) (fun _ _ => rfl)
    t fuel first rest

/-- Bulk loading keeps the entries in order, for every list and every `t`. -/
@[simp] theorem toList_ofSortedList (t : ℕ) (l : List (α × β)) : (ofSortedList t l).toList = l := by
  rw [ofSortedList_eq_build, toList_build, toListRest_map_leaf, toList_leaf, List.nil_append]

/-- Bulk loading keeps the number of entries. -/
@[simp] theorem size_ofSortedList (t : ℕ) (l : List (α × β)) :
    (ofSortedList t l).size = l.length := by
  rw [← length_toList, toList_ofSortedList]

/-- An entry belongs to a bulk-loaded tree exactly when it belongs to the list. Not `@[simp]`:
`simp` proves it from `mem_def` and `toList_ofSortedList`. -/
theorem mem_ofSortedList {l : List (α × β)} {p : α × β} :
    p ∈ ofSortedList t l ↔ p ∈ l := by
  rw [mem_def, toList_ofSortedList]

/-! ### Shape -/

/-- Cutting a level by a grouping gives one triple per size. -/
theorem length_pack {t r : ℕ} {ss : List ℕ} {first : BTree α β}
    {rest : List (Triple α β)} (hg : IsGrouping t r ss) (hr : rest.length = r) :
    (pack first rest ss).2.length = ss.length :=
  (MultiWay.packLevel_of_isGrouping (P := fun _ _ => True) (h := 0) (fun _ _ => rfl)
    (fun _ _ _ _ => trivial) hg hr trivial fun _ _ => trivial).2.2

/-- The shape of a root at minimum degree `t`: the fields of `IsWF` but sortedness. -/
private structure Shaped (t : ℕ) (tr : BTree α β) : Prop where
  rootKeys_le : tr.rootKeys ≤ 2 * t - 1
  rootKeys_pos : tr ≠ .leaf → 1 ≤ tr.rootKeys
  occupied_of_mem_children : ∀ c ∈ tr.children, Occupied t c
  balanced : Balanced tr

/-- A good tree has the shape of a root at a minimum degree of at least `2`. -/
private theorem Good.shaped {t h : ℕ} {tr : BTree α β} (ht : 2 ≤ t) (hg : Good t h tr) :
    Shaped t tr :=
  ⟨hg.occupied.rootKeys_le, hg.occupied.one_le_rootKeys ht, fun _ => hg.occupied.of_mem_children,
    hg.balanced⟩

/-- Bulk loading builds a tree of root shape at a minimum degree of at least `2`. -/
private theorem shaped_ofSortedList {t : ℕ} (ht : 2 ≤ t) (l : List (α × β)) :
    Shaped t (ofSortedList t l) := by
  rw [ofSortedList_eq_build, Nat.max_eq_left ht]
  refine MultiWay.buildLevel_invariant (P := Good t) (fun _ _ => rfl) good_node
    (fun hg => hg.shaped ht) (fun hne hle hf hr => ?_) ht ⟨.leaf, rfl, .leaf⟩
    (fun e he =>
      let ⟨_, _, hp⟩ := List.mem_map.1 he
      hp ▸ ⟨.leaf, rfl, .leaf⟩)
    (by simp only [List.length_map, le_rfl])
  obtain ⟨hb, -, hco⟩ := node_of_good hf hr
  exact ⟨hle, fun _ => List.length_pos_of_ne_nil hne, hco, hb⟩

/-- At a minimum degree of at least `2`, bulk loading meets the height bound of well-formed
trees, for every list: the shape does not depend on the keys. -/
theorem height_ofSortedList_le {t : ℕ} (ht : 2 ≤ t) (l : List (α × β)) :
    (ofSortedList t l).height ≤ Nat.log t ((l.length + 1) / 2) + 1 := by
  have hs := shaped_ofSortedList ht l
  simpa using hs.balanced.height_le_log ht hs.rootKeys_pos hs.occupied_of_mem_children

/-- At a minimum degree of at least `2`, the root of a bulk-loaded tree holds at most
`2 * t - 1` keys, for every list. -/
theorem rootKeys_ofSortedList_le {t : ℕ} (ht : 2 ≤ t) (l : List (α × β)) :
    (ofSortedList t l).rootKeys ≤ 2 * t - 1 :=
  (shaped_ofSortedList ht l).rootKeys_le

/-- At a minimum degree of at least `2`, the children of the root of a bulk-loaded tree are
occupied, for every list. -/
theorem occupied_of_mem_children_ofSortedList {t : ℕ} (ht : 2 ≤ t) (l : List (α × β))
    {c : BTree α β} (hc : c ∈ (ofSortedList t l).children) : Occupied t c :=
  (shaped_ofSortedList ht l).occupied_of_mem_children c hc

variable [LinearOrder α]

/-- Bulk loading a sorted list builds a well-formed tree at a minimum degree of at least `2`. -/
theorem isWF_ofSortedList {t : ℕ} {l : List (α × β)} (ht : 2 ≤ t) (h : l.IsSortedAssoc) :
    IsWF t (ofSortedList t l) :=
  have hs := shaped_ofSortedList ht l
  { two_le := ht, rootKeys_le := hs.rootKeys_le, rootKeys_pos := hs.rootKeys_pos,
    occupied_of_mem_children := hs.occupied_of_mem_children, balanced := hs.balanced,
    sorted := by rwa [toList_ofSortedList] }

/-- Every list of values `vs` is the value list of a well-formed B-tree of minimum degree `t ≥ 2`
with `vs.length` entries and distinct keys, over an infinite linearly ordered key type: bulk load
`vs` under any `vs.length` keys in increasing order. -/
theorem exists_isWF_toList_map_snd_eq [Infinite α] {t : ℕ} (ht : 2 ≤ t) (vs : List β) :
    ∃ tree : BTree α β, IsWF t tree ∧ tree.size = vs.length ∧
      (tree.toList.map Prod.fst).Nodup ∧ tree.toList.map Prod.snd = vs := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α vs.length
  have hlen : (s.sort (· ≤ ·)).length = vs.length := by rw [Finset.length_sort, hs]
  have hfst : ((s.sort (· ≤ ·)).zip vs).map Prod.fst = s.sort (· ≤ ·) := List.map_fst_zip hlen.le
  exact ⟨ofSortedList t ((s.sort (· ≤ ·)).zip vs),
    isWF_ofSortedList ht (List.isSortedAssoc_iff_pairwise.2
      (hfst.symm ▸ (Finset.sortedLT_sort s).pairwise)),
    by rw [size_ofSortedList, List.length_zip, hlen, Nat.min_self],
    (toList_ofSortedList t _).symm ▸ hfst.symm ▸ Finset.sort_nodup s _,
    by rw [toList_ofSortedList, List.map_snd_zip hlen.ge]⟩

/-- Lookup in a bulk-loaded sorted list is lookup in the list. -/
@[simp] theorem lookup_ofSortedList {t : ℕ} {l : List (α × β)} (h : l.IsSortedAssoc) (k : α) :
    lookup k (ofSortedList t l) = l.lookup k := by
  rw [lookup_eq_of_isSortedAssoc (by simpa using h), toList_ofSortedList]

end Pure

end Cslib.DataStructure.BTree
