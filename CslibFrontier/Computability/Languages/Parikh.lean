/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Computability.ContextFreeParseTree
import Mathlib.Data.Finsupp.Multiset

/-!
# Parikh's theorem and semilinear images of formal languages

The Parikh vector `Cslib.Language.parikh` maps a word `w : List α` to the letter-count vector
`fun a => w.count a : α → ℕ`.

For regular expressions, union, concatenation and Kleene star correspond to union, pointwise
addition and additive submonoid closure on Parikh images, so every regular expression has a
semilinear Parikh image (`isSemilinearSet_parikh_matches`). Over a finite alphabet, Kleene's
theorem gives the same conclusion for every regular language (`IsRegular.isSemilinearSet_parikh`),
and conversely every semilinear set of count vectors is the Parikh image of a regular language
(`exists_regular_parikh_eq`).

**Parikh's theorem** [Parikh1966], [AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6] extends
this to all context-free languages (`IsContextFree.isSemilinearSet_parikh` and
`IsContextFree.exists_isRegular_parikh_eq`). Because a Mathlib `ContextFreeGrammar` has finitely
many rules, the context-free results hold over an arbitrary alphabet without assuming `Finite α`.

## Main definitions

* `Cslib.Language.parikh`: letter multiplicity vector of a word in `α → ℕ`.

## Main results

* `Cslib.Language.isSemilinearSet_parikh_matches`: every regular expression has a semilinear
  Parikh image.
* `Cslib.Language.IsRegular.isSemilinearSet_parikh`: over a finite alphabet, every regular
  language has a semilinear Parikh image.
* `Cslib.Language.exists_regular_parikh_eq`: over a finite alphabet, every semilinear set of
  count vectors is the Parikh image of a regular language.
* `Cslib.Language.IsContextFree.isSemilinearSet_parikh`: **Parikh's theorem** [Parikh1966],
  [AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6]: every context-free language has a
  semilinear Parikh image.
* `Cslib.Language.IsContextFree.exists_isRegular_parikh_eq`: every context-free language has the
  same Parikh image as some regular language.

## Proof outline for Parikh's theorem

Instead of normalizing the grammar or formalizing commutative algebraic equation elimination
[AutebertBerstelBoasson1997, Section 2.4], we use a direct derivation-tree decomposition over
the shared `ContextFreeGrammar.ParseTree` and `ContextFreeGrammar.ParseForest` API. Complete
derivation trees are grouped by their finite set `U` of occurring nonterminals (subsets of the
finite set of rule inputs). Any tree of height exceeding `|U|²` contains a minimal subtree of
height `|U|² + 1`; along a longest root-to-leaf path of `|U|² + 1` internal nodes, the pigeonhole
principle yields two nodes with the same nonterminal label and identical subtree nonterminal sets.
Excising the pump between them strictly shrinks the tree while preserving the exact nonterminal
set `U` and keeping the pump height bounded by `|U|² + 1`. Conversely, any such pump rooted at
`A ∈ U` using only nonterminals in `U` can be inserted into any tree whose nonterminal set is `U`.
Hence each `U`-stratum is a finite union of cosets of a finitely generated additive submonoid.

## References

* [J.-M. Autebert, J. Berstel, and L. Boasson, *Context-Free Languages and Pushdown
  Automata*][AutebertBerstelBoasson1997]
* [R. J. Parikh, *On Context-Free Languages*][Parikh1966]
-/

public section

namespace Cslib.Language

open scoped Computability Pointwise

section Regular

variable {α : Type*} [DecidableEq α]

/-- The Parikh vector of a word has one coordinate for the count of each letter. -/
def parikh (w : List α) : α → ℕ := fun a => w.count a

@[simp]
theorem parikh_apply (w : List α) (a : α) : parikh w a = w.count a := by
  unfold parikh
  rfl

@[simp]
theorem parikh_nil : parikh ([] : List α) = 0 := by
  ext a
  simp

@[simp]
theorem parikh_append (u v : List α) : parikh (u ++ v) = parikh u + parikh v := by
  ext a
  simp

private theorem parikh_image_mul (L K : Language α) :
    parikh '' (L * K : Language α) = parikh '' L + parikh '' K :=
  Set.image_image2_distrib (fun u v => parikh_append u v)

private theorem parikh_image_kstar (L : Language α) :
    parikh '' (L∗ : Language α) = AddSubmonoid.closure (parikh '' L) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ws, rfl, hws⟩ := _root_.Language.mem_kstar.mp hw
    clear hw
    change parikh ws.flatten ∈ AddSubmonoid.closure (parikh '' L)
    induction ws with
    | nil => simpa only [List.flatten_nil, parikh_nil] using
        (AddSubmonoid.closure (parikh '' L)).zero_mem
    | cons w ws ih =>
      rw [List.flatten_cons, parikh_append]
      exact add_mem (AddSubmonoid.subset_closure ⟨w, hws w (List.mem_cons_self ..), rfl⟩)
        (ih fun u hu => hws u (List.mem_cons_of_mem _ hu))
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem _ hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨w, le_kstar (a := L) hw, rfl⟩
    | zero => exact ⟨[], _root_.Language.nil_mem_kstar L, parikh_nil⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨u ++ v, (kstar_mul_kstar L).le (_root_.Language.append_mem_mul hu hv),
        parikh_append u v⟩

/-- The language of a regular expression has a semilinear Parikh image. -/
theorem isSemilinearSet_parikh_matches (r : RegularExpression α) :
    IsSemilinearSet (parikh '' r.matches') := by
  induction r with
  | zero => simpa only [RegularExpression.zero_def, RegularExpression.matches'_zero,
      _root_.Language.zero_def, Set.image_empty] using (IsSemilinearSet.empty (M := α → ℕ))
  | epsilon => simpa only [RegularExpression.one_def, RegularExpression.matches'_epsilon,
      _root_.Language.one_def, Set.image_singleton] using IsSemilinearSet.singleton (parikh [])
  | char a =>
    change IsSemilinearSet (parikh '' ({[a]} : Set (List α)))
    rw [Set.image_singleton]
    exact IsSemilinearSet.singleton _
  | plus r s hr hs =>
    exact (Set.image_union parikh (r.matches' : Set _) (s.matches' : Set _)).symm ▸ hr.union hs
  | comp r s hr hs =>
    simpa only [RegularExpression.comp_def, RegularExpression.matches'_mul,
      parikh_image_mul] using hr.add hs
  | star r hr => simpa only [RegularExpression.matches'_star, parikh_image_kstar] using hr.closure

/-- The Parikh image of a regular language over a finite alphabet is semilinear. -/
theorem IsRegular.isSemilinearSet_parikh [Finite α] {L : Language α} (h : L.IsRegular) :
    IsSemilinearSet (parikh '' L) := by
  obtain ⟨r, rfl⟩ := IsRegular.iff_regex.mp h
  exact isSemilinearSet_parikh_matches r

private theorem exists_parikh_eq_of_finite_support {v : α → ℕ} (hv : v.support.Finite) :
    ∃ w : List α, parikh w = v := by
  let f := Finsupp.ofSupportFinite v hv
  refine ⟨f.toMultiset.toList, funext fun a => ?_⟩
  simp only [parikh_apply, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  rfl

private theorem exists_regular_parikh_eq_of_isLinearSet {s : Set (α → ℕ)}
    (hs : IsLinearSet s) (hrange : s ⊆ Set.range (parikh (α := α))) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s := by
  obtain ⟨base, periods, hfinite, rfl⟩ := hs
  have hbase : base ∈ base +ᵥ (AddSubmonoid.closure periods : Set (α → ℕ)) :=
    ⟨0, zero_mem _, by simp⟩
  obtain ⟨w, hw⟩ := hrange hbase
  have hperiod : ∀ p ∈ periods, ∃ u : List α, parikh u = p := by
    intro p hp
    have hap : base + p ∈ base +ᵥ (AddSubmonoid.closure periods : Set (α → ℕ)) :=
      ⟨p, AddSubmonoid.subset_closure hp, rfl⟩
    obtain ⟨u, hu⟩ := hrange hap
    refine exists_parikh_eq_of_finite_support (u.toFinset.finite_toSet.subset fun a ha => ?_)
    have hcount : u.count a = base a + p a := by
      simpa [parikh_apply] using congrFun hu a
    have hpos : 0 < u.count a := by
      change p a ≠ 0 at ha
      omega
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp hpos)
  choose repr hrepr using hperiod
  have : Finite periods := hfinite.to_subtype
  let f : periods → List α := fun p => repr p.val p.property
  let P : Language α := Set.range f
  have himage : parikh '' P = periods := by
    ext v
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      rw [hrepr p.val p.property]
      exact p.property
    · intro hv
      exact ⟨f ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hrepr v hv⟩
  let W : Language α := {w}
  refine ⟨W * P∗, IsRegular.mul (IsRegular.singleton w)
    (IsRegular.kstar (IsRegular.of_finite (Set.finite_range f))), ?_⟩
  rw [parikh_image_mul, parikh_image_kstar, show parikh '' P = periods from himage]
  change parikh '' ({w} : Set (List α)) + _ = _
  rw [Set.image_singleton, hw]
  exact Set.singleton_add

private theorem exists_regular_parikh_eq_of_isSemilinearSet {s : Set (α → ℕ)}
    (hs : IsSemilinearSet s) (hrange : s ⊆ Set.range (parikh (α := α))) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s := by
  obtain ⟨S, hfinite, hlinear, rfl⟩ := hs
  induction S, hfinite using Set.Finite.induction_on with
  | empty => exact ⟨0, IsRegular.zero, by simp [_root_.Language.zero_def]⟩
  | @insert s S _ _ ih =>
    obtain ⟨L, hL, heqL⟩ := exists_regular_parikh_eq_of_isLinearSet
      (hlinear s (Set.mem_insert _ _))
      ((Set.subset_sUnion_of_mem (Set.mem_insert _ _)).trans hrange)
    obtain ⟨K, hK, heqK⟩ := ih (fun t ht => hlinear t (Set.mem_insert_of_mem _ ht))
      ((Set.sUnion_mono (Set.subset_insert _ _)).trans hrange)
    refine ⟨L + K, hL.add hK, ?_⟩
    exact (Set.image_union parikh (L : Set _) (K : Set _)).trans (by
      rw [heqL, heqK, Set.sUnion_insert])

/-- Over a finite alphabet, every semilinear set of vectors is the Parikh image of a regular
language. -/
theorem exists_regular_parikh_eq [Finite α] {s : Set (α → ℕ)} (hs : IsSemilinearSet s) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s :=
  exists_regular_parikh_eq_of_isSemilinearSet hs fun _ _ =>
    exists_parikh_eq_of_finite_support (Set.toFinite _)

end Regular

section ContextFree

open Set
open ContextFreeGrammar (ParseTree ParseForest)

variable {α : Type*}

section ParseTreePumping

variable {g : ContextFreeGrammar α}

private theorem sigma_cast_eq {ι : Type*} {P : ι → Type*} {a b : ι} (h : a = b) (x : P a) :
    (⟨b, h ▸ x⟩ : Σ i, P i) = ⟨a, x⟩ := by
  subst h
  rfl

private theorem forest_cast_eq {R : Type*}
    (F : {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → R)
    {ss : List (Symbol α g.NT)} {w₁ w₂ : List α} (h : w₁ = w₂) (f : ParseForest g ss w₁) :
    F (h ▸ f) = F f := by
  subst h
  rfl

mutual

private def treeNonterminals [DecidableEq g.NT] :
    {s : Symbol α g.NT} → {w : List α} → ParseTree g s w → Finset g.NT
  | _, _, .leaf _ => ∅
  | _, _, .node (A := A) _ cs => insert A (forestNonterminals cs)

private def forestNonterminals [DecidableEq g.NT] :
    {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → Finset g.NT
  | _, _, .nil => ∅
  | _, _, .cons t ts => treeNonterminals t ∪ forestNonterminals ts

end

mutual

private def treeHeight : {s : Symbol α g.NT} → {w : List α} → ParseTree g s w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node _ cs => forestHeight cs + 1

private def forestHeight : {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t ts => max (treeHeight t) (forestHeight ts)

end

mutual

private def treeSize : {s : Symbol α g.NT} → {w : List α} → ParseTree g s w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node _ cs => forestSize cs + 1

private def forestSize : {ss : List (Symbol α g.NT)} → {w : List α} → ParseForest g ss w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t ts => treeSize t + forestSize ts

end

private theorem forestNonterminals_append [DecidableEq g.NT] :
    ∀ {u v : List (Symbol α g.NT)} {wu wv : List α}
      (fu : ParseForest g u wu) (fv : ParseForest g v wv),
      forestNonterminals (fu.append fv) = forestNonterminals fu ∪ forestNonterminals fv
  | _, _, _, _, .nil, _ => by simp [ParseForest.append, forestNonterminals]
  | _, _, _, _, .cons t ts, fv => by
    rw [ParseForest.append, forest_cast_eq forestNonterminals]
    simp [forestNonterminals, forestNonterminals_append ts fv, Finset.union_assoc]

private theorem forestHeight_append :
    ∀ {u v : List (Symbol α g.NT)} {wu wv : List α}
      (fu : ParseForest g u wu) (fv : ParseForest g v wv),
      forestHeight (fu.append fv) = max (forestHeight fu) (forestHeight fv)
  | _, _, _, _, .nil, _ => by simp [ParseForest.append, forestHeight]
  | _, _, _, _, .cons t ts, fv => by
    rw [ParseForest.append, forest_cast_eq forestHeight]
    simp [forestHeight, forestHeight_append ts fv, Nat.max_assoc]

private theorem forestSize_append :
    ∀ {u v : List (Symbol α g.NT)} {wu wv : List α}
      (fu : ParseForest g u wu) (fv : ParseForest g v wv),
      forestSize (fu.append fv) = forestSize fu + forestSize fv
  | _, _, _, _, .nil, _ => by simp [ParseForest.append, forestSize]
  | _, _, _, _, .cons t ts, fv => by
    rw [ParseForest.append, forest_cast_eq forestSize]
    simp only [forestSize, forestSize_append ts fv]
    omega

private theorem root_mem_treeNonterminals [DecidableEq g.NT] {A : g.NT} {w : List α}
    (t : ParseTree g (.nonterminal A) w) : A ∈ treeNonterminals t := by
  cases t with
  | node _ cs => exact Finset.mem_insert_self A (forestNonterminals cs)

mutual

private theorem treeNonterminals_subset_inputs [DecidableEq g.NT] :
    {s : Symbol α g.NT} → {w : List α} → (t : ParseTree g s w) →
      treeNonterminals t ⊆ g.rules.image ContextFreeRule.input
  | _, _, .leaf _ => Finset.empty_subset _
  | _, _, .node hr cs =>
    Finset.insert_subset (Finset.mem_image_of_mem ContextFreeRule.input hr)
      (forestNonterminals_subset_inputs cs)

private theorem forestNonterminals_subset_inputs [DecidableEq g.NT] :
    {ss : List (Symbol α g.NT)} → {w : List α} → (fs : ParseForest g ss w) →
      forestNonterminals fs ⊆ g.rules.image ContextFreeRule.input
  | _, _, .nil => Finset.empty_subset _
  | _, _, .cons t ts =>
    Finset.union_subset (treeNonterminals_subset_inputs t) (forestNonterminals_subset_inputs ts)

end

/-- A derivation tree context rooted at `A` with one unexpanded nonterminal leaf `B`. -/
private inductive Pump (g : ContextFreeGrammar α) (B : g.NT) : g.NT → Type _
  | hole : Pump g B B
  | node (A : g.NT) (pre : List (Symbol α g.NT)) (C : g.NT) (post : List (Symbol α g.NT))
      (hr : ⟨A, pre ++ .nonterminal C :: post⟩ ∈ g.rules)
      {wPre wPost : List α}
      (before : ParseForest g pre wPre) (mid : Pump g B C) (after : ParseForest g post wPost) :
      Pump g B A

private def Pump.plugYield {A B : g.NT} : Pump g B A → List α → List α
  | .hole, w => w
  | .node _ _ _ _ _ (wPre := wPre) (wPost := wPost) _ mid _, w =>
    wPre ++ (mid.plugYield w ++ wPost)

private def Pump.plug {A B : g.NT} :
    (p : Pump g B A) → {w : List α} → ParseTree g (.nonterminal B) w →
      ParseTree g (.nonterminal A) (p.plugYield w)
  | .hole, _, t => t
  | .node _ _ _ _ hr before mid after, _, t =>
    .node hr (before.append (.cons (mid.plug t) after))

private def Pump.comp {A B C : g.NT} : Pump g B A → Pump g C B → Pump g C A
  | .hole, q => q
  | .node A pre D post hr before mid after, q =>
    .node A pre D post hr before (mid.comp q) after

private def Pump.parikh [DecidableEq α] {A B : g.NT} : Pump g B A → (α → ℕ)
  | .hole => 0
  | .node _ _ _ _ _ (wPre := wPre) (wPost := wPost) _ mid _ =>
    Cslib.Language.parikh wPre + mid.parikh + Cslib.Language.parikh wPost

private def Pump.nonterminals [DecidableEq g.NT] {A B : g.NT} : Pump g B A → Finset g.NT
  | .hole => {B}
  | .node A _ _ _ _ before mid after =>
    insert A (forestNonterminals before ∪ mid.nonterminals ∪ forestNonterminals after)

private def Pump.height {A B : g.NT} : Pump g B A → ℕ
  | .hole => 0
  | .node _ _ _ _ _ before mid after =>
    max (forestHeight before) (max mid.height (forestHeight after)) + 1

private def Pump.size {A B : g.NT} : Pump g B A → ℕ
  | .hole => 0
  | .node _ _ _ _ _ before mid after => forestSize before + mid.size + forestSize after + 1

private theorem Pump.plug_comp {A B C : g.NT}
    (p : Pump g B A) (q : Pump g C B) {w : List α} (t : ParseTree g (.nonterminal C) w) :
    (⟨(p.comp q).plugYield w, (p.comp q).plug t⟩ :
      Σ u, ParseTree g (.nonterminal A) u) =
    ⟨p.plugYield (q.plugYield w), p.plug (q.plug t)⟩ := by
  induction p with
  | hole => rfl
  | node _ _ _ _ hr before mid after ih =>
    exact congrArg
      (fun x : Σ u, ParseTree g _ u =>
        (⟨_ ++ (x.fst ++ _), .node hr (before.append (.cons x.snd after))⟩ :
          Σ v, ParseTree g (.nonterminal _) v)) ih

private theorem Pump.size_comp {A B C : g.NT} (p : Pump g B A) (q : Pump g C B) :
    (p.comp q).size = p.size + q.size := by
  induction p with
  | hole => simp [comp, size]
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [comp, size, ih]
    omega

private theorem Pump.parikh_plugYield [DecidableEq α] {A B : g.NT}
    (p : Pump g B A) (w : List α) :
    Cslib.Language.parikh (p.plugYield w) = p.parikh + Cslib.Language.parikh w := by
  induction p with
  | hole => simp [plugYield, parikh]
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [plugYield, parikh_append, ih, parikh]
    abel

private theorem Pump.nonterminals_plug [DecidableEq g.NT] {A B : g.NT}
    (p : Pump g B A) {w : List α} (t : ParseTree g (.nonterminal B) w) :
    treeNonterminals (p.plug t) = p.nonterminals ∪ treeNonterminals t := by
  induction p with
  | hole =>
    simp only [plug, plugYield, nonterminals, Finset.singleton_union]
    exact (Finset.insert_eq_of_mem (root_mem_treeNonterminals t)).symm
  | node _ _ _ _ _ _ _ _ ih =>
    ext x
    simp only [plug, plugYield, treeNonterminals, forestNonterminals_append, forestNonterminals,
      ih, nonterminals, Finset.mem_insert, Finset.mem_union]
    tauto

private theorem Pump.size_plug {A B : g.NT}
    (p : Pump g B A) {w : List α} (t : ParseTree g (.nonterminal B) w) :
    treeSize (p.plug t) = p.size + treeSize t := by
  induction p with
  | hole => simp [plug, plugYield, size]
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [plug, plugYield, treeSize, forestSize_append, forestSize, ih, size]
    omega

private theorem Pump.height_le_plug {A B : g.NT}
    (p : Pump g B A) {w : List α} (t : ParseTree g (.nonterminal B) w) :
    p.height ≤ treeHeight (p.plug t) := by
  induction p with
  | hole => exact Nat.zero_le _
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [plug, plugYield, treeHeight, forestHeight_append, forestHeight, height]
    omega

private theorem Pump.le_height_plug {A B : g.NT}
    (p : Pump g B A) {w : List α} (t : ParseTree g (.nonterminal B) w) :
    treeHeight t ≤ treeHeight (p.plug t) := by
  induction p with
  | hole => exact le_rfl
  | node _ _ _ _ _ _ _ _ ih =>
    simp only [plug, plugYield, treeHeight, forestHeight_append, forestHeight]
    omega

private theorem Pump.root_mem_nonterminals [DecidableEq g.NT] {A B : g.NT} (p : Pump g B A) :
    A ∈ p.nonterminals := by
  cases p with
  | hole => exact Finset.mem_singleton_self A
  | node A _ _ _ _ _ _ _ => exact Finset.mem_insert_self A _

mutual

/-- Inserting a self-pump `p : Pump g B B` into any tree containing nonterminal `B`. -/
private theorem insert_pump_tree [DecidableEq α] [DecidableEq g.NT] {B : g.NT}
    (p : Pump g B B) :
    {s : Symbol α g.NT} → {w : List α} → (t : ParseTree g s w) → B ∈ treeNonterminals t →
      ∃ (w' : List α) (t' : ParseTree g s w'),
        parikh w' = parikh w + p.parikh ∧
        treeNonterminals t' = treeNonterminals t ∪ p.nonterminals
  | _, _, .leaf _, h => by simp [treeNonterminals] at h
  | _, _, .node hr cs, h => by
    simp only [treeNonterminals, Finset.mem_insert] at h
    rcases h with rfl | hcs
    · refine ⟨p.plugYield _, p.plug (.node hr cs), ?_, ?_⟩
      · rw [p.parikh_plugYield, add_comm]
      · rw [p.nonterminals_plug, Finset.union_comm]
    · obtain ⟨w', cs', hy, hnt⟩ := insert_pump_forest p cs hcs
      refine ⟨w', .node hr cs', hy, ?_⟩
      simp [treeNonterminals, hnt, Finset.insert_union]

private theorem insert_pump_forest [DecidableEq α] [DecidableEq g.NT] {B : g.NT}
    (p : Pump g B B) :
    {ss : List (Symbol α g.NT)} → {w : List α} → (fs : ParseForest g ss w) →
      B ∈ forestNonterminals fs →
      ∃ (w' : List α) (fs' : ParseForest g ss w'),
        parikh w' = parikh w + p.parikh ∧
        forestNonterminals fs' = forestNonterminals fs ∪ p.nonterminals
  | _, _, .nil, h => by simp [forestNonterminals] at h
  | _, _, .cons t ts, h => by
    simp only [forestNonterminals, Finset.mem_union] at h
    rcases h with ht | hts
    · obtain ⟨_, t', hy, hnt⟩ := insert_pump_tree p t ht
      refine ⟨_, .cons t' ts, ?_, ?_⟩
      · simp only [parikh_append, hy]
        abel
      · ext x
        simp only [forestNonterminals, hnt, Finset.mem_union]
        tauto
    · obtain ⟨_, ts', hy, hnt⟩ := insert_pump_forest p ts hts
      refine ⟨_, .cons t ts', ?_, ?_⟩
      · simp only [parikh_append, hy]
        abel
      · simp [forestNonterminals, hnt, Finset.union_assoc]

end

private theorem exists_split_of_height_eq :
    ∀ {ss : List (Symbol α g.NT)} {w : List α} (fs : ParseForest g ss w) {h : ℕ},
      forestHeight fs = h + 1 →
      ∃ (pre : List (Symbol α g.NT)) (B : g.NT) (post : List (Symbol α g.NT))
        (hss : ss = pre ++ .nonterminal B :: post)
        (wPre wU wPost : List α)
        (before : ParseForest g pre wPre) (u : ParseTree g (.nonterminal B) wU)
        (after : ParseForest g post wPost),
        treeHeight u = h + 1 ∧
        (⟨w, hss ▸ fs⟩ : Σ v, ParseForest g (pre ++ .nonterminal B :: post) v) =
          ⟨wPre ++ (wU ++ wPost), before.append (.cons u after)⟩
  | _, _, .nil, _, hh => by simp [forestHeight] at hh
  | _, _, .cons (s := s) (α := ss) (u := wu) (v := wv) hd tl, h, hh => by
    simp only [forestHeight] at hh
    rcases max_choice (treeHeight hd) (forestHeight tl) with hmax | hmax
    · have hhd : treeHeight hd = h + 1 := by omega
      cases hd with
      | leaf a => simp [treeHeight] at hhd
      | @node A _ hr _ cs =>
        exact ⟨[], A, ss, rfl, [], wu, wv, .nil, .node hr cs, tl, hhd, rfl⟩
    · have htl : forestHeight tl = h + 1 := by omega
      obtain ⟨pre, B, post, hss, wPre, wU, wPost, before, u, after, hu, heq⟩ :=
        exists_split_of_height_eq tl htl
      subst hss
      refine ⟨s :: pre, B, post, rfl, wu ++ wPre, wU, wPost, .cons hd before, u, after, hu, ?_⟩
      rw [ParseForest.append, sigma_cast_eq]
      exact congrArg
        (fun x : Σ v, ParseForest g _ v =>
          (⟨wu ++ x.fst, .cons hd x.snd⟩ : Σ v, ParseForest g _ v)) heq

private theorem exists_step_of_height_eq {A : g.NT} {w : List α}
    (t : ParseTree g (.nonterminal A) w) {h : ℕ} (hh : treeHeight t = h + 2) :
    ∃ (B : g.NT) (step : Pump g B A) (wU : List α) (u : ParseTree g (.nonterminal B) wU),
      (⟨step.plugYield wU, step.plug u⟩ : Σ v, ParseTree g (.nonterminal A) v) = ⟨w, t⟩ ∧
      1 ≤ step.size ∧ treeHeight u = h + 1 := by
  cases t with
  | node hr cs =>
    simp only [treeHeight] at hh
    obtain ⟨pre, B, post, hss, wPre, wU, wPost, before, u, after, hu, hcs⟩ :=
      exists_split_of_height_eq cs (h := h) (by omega)
    subst hss
    refine ⟨B, .node A pre B post hr before .hole after, wU, u, ?_, ?_, hu⟩
    · exact (congrArg
        (fun x : Σ v, ParseForest g _ v =>
          (⟨x.fst, .node hr x.snd⟩ : Σ v, ParseTree g (.nonterminal A) v)) hcs).symm
    · simp only [Pump.size]
      omega

/-- A nested chain of `m + 1` nonterminal subtrees along a longest path of a tree of height
`m + 1`. -/
private structure PathChain (g : ContextFreeGrammar α) (A : g.NT) {w : List α}
    (t : ParseTree g (.nonterminal A) w) (m : ℕ) where
  nt : Fin (m + 1) → g.NT
  yield : Fin (m + 1) → List α
  ctx : (i : Fin (m + 1)) → Pump g (nt i) A
  sub : (i : Fin (m + 1)) → ParseTree g (.nonterminal (nt i)) (yield i)
  plug_eq : ∀ i,
    (⟨(ctx i).plugYield (yield i), (ctx i).plug (sub i)⟩ :
      Σ v, ParseTree g (.nonterminal A) v) = ⟨w, t⟩
  step_between : ∀ {i j : Fin (m + 1)}, i < j →
    ∃ mid : Pump g (nt j) (nt i),
      1 ≤ mid.size ∧
      (⟨mid.plugYield (yield j), mid.plug (sub j)⟩ :
        Σ v, ParseTree g (.nonterminal (nt i)) v) = ⟨yield i, sub i⟩

private theorem exists_pathChain :
    ∀ (m : ℕ) {A : g.NT} {w : List α} (t : ParseTree g (.nonterminal A) w),
      treeHeight t = m + 1 → Nonempty (PathChain g A t m)
  | 0, A, w, t, _ =>
    ⟨{
      nt := fun _ => A
      yield := fun _ => w
      ctx := fun _ => .hole
      sub := fun _ => t
      plug_eq := fun _ => rfl
      step_between := fun {i j} hij => by omega
    }⟩
  | m + 1, A, w, t, hh => by
    obtain ⟨B, step, wU, u, hplug, hsize, hu⟩ := exists_step_of_height_eq t hh
    obtain ⟨ch⟩ := exists_pathChain m u hu
    refine ⟨{
      nt := Fin.cases A ch.nt
      yield := Fin.cases w ch.yield
      ctx := Fin.cases .hole (fun k => step.comp (ch.ctx k))
      sub := Fin.cases t ch.sub
      plug_eq := fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ k =>
          exact (Pump.plug_comp step (ch.ctx k) (ch.sub k)).trans
            ((congrArg
              (fun x : Σ v, ParseTree g _ v =>
                (⟨step.plugYield x.fst, step.plug x.snd⟩ : Σ v, ParseTree g (.nonterminal A) v))
              (ch.plug_eq k)).trans hplug)
      step_between := fun {i j} hij => by
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ b =>
            refine ⟨step.comp (ch.ctx b), ?_, ?_⟩
            · change 1 ≤ (step.comp (ch.ctx b)).size
              rw [Pump.size_comp]
              omega
            · exact (Pump.plug_comp step (ch.ctx b) (ch.sub b)).trans
                ((congrArg
                  (fun x : Σ v, ParseTree g _ v =>
                    (⟨step.plugYield x.fst, step.plug x.snd⟩ :
                      Σ v, ParseTree g (.nonterminal A) v))
                  (ch.plug_eq b)).trans hplug)
        | succ a =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ b => exact ch.step_between (Fin.succ_lt_succ_iff.mp hij)
    }⟩

/-- Along a tree of exact height `K * K + 1` with at most `K` nonterminals, extract a pump of
height at most `K * K + 1` whose excision strictly shrinks the tree while preserving its exact
nonterminal set. -/
private theorem extract_pump_of_height_eq [DecidableEq α] [DecidableEq g.NT] {K : ℕ} {A : g.NT}
    {w : List α} (t : ParseTree g (.nonterminal A) w) (hK : (treeNonterminals t).card ≤ K)
    (hh : treeHeight t = K * K + 1) :
    ∃ (B : g.NT) (p : Pump g B B) (w' : List α) (t' : ParseTree g (.nonterminal A) w'),
      parikh w = parikh w' + p.parikh ∧
      treeNonterminals t' = treeNonterminals t ∧
      p.nonterminals ⊆ treeNonterminals t ∧
      p.height ≤ K * K + 1 ∧
      treeSize t' < treeSize t := by
  obtain ⟨ch⟩ := exists_pathChain (K * K) t hh
  have hsub_subset (i : Fin (K * K + 1)) : treeNonterminals (ch.sub i) ⊆ treeNonterminals t := by
    rw [← congrArg (fun x => treeNonterminals x.snd) (ch.plug_eq i), Pump.nonterminals_plug]
    exact Finset.subset_union_right
  have hsub_pos (i : Fin (K * K + 1)) : 0 < (treeNonterminals (ch.sub i)).card :=
    Finset.card_pos.mpr ⟨ch.nt i, root_mem_treeNonterminals (ch.sub i)⟩
  have hsub_le (i : Fin (K * K + 1)) : (treeNonterminals (ch.sub i)).card ≤ K :=
    (Finset.card_le_card (hsub_subset i)).trans hK
  have hsub_lt (i : Fin (K * K + 1)) : (treeNonterminals (ch.sub i)).card - 1 < K :=
    Nat.sub_lt_right_of_lt_add (hsub_pos i) (Nat.lt_add_one_of_le (hsub_le i))
  let f : Fin (K * K + 1) → Fin K × treeNonterminals t := fun i =>
    (⟨(treeNonterminals (ch.sub i)).card - 1, hsub_lt i⟩,
     ⟨ch.nt i, hsub_subset i (root_mem_treeNonterminals (ch.sub i))⟩)
  have hcard : Fintype.card (Fin K × treeNonterminals t) < Fintype.card (Fin (K * K + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := Nat.mul_le_mul_left K hK
    omega
  obtain ⟨i, j, hne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  have hnt_eq : ch.nt j = ch.nt i := (congrArg (fun x => x.snd.val) hfij).symm
  have hcard_eq : (treeNonterminals (ch.sub i)).card = (treeNonterminals (ch.sub j)).card := by
    have h1 := congrArg (fun x => x.fst.val) hfij
    have := hsub_pos i
    have := hsub_pos j
    dsimp only [f] at h1
    omega
  obtain ⟨mid, hmid_sz, hmid_plug⟩ := ch.step_between hij
  have hsub_nt_eq : treeNonterminals (ch.sub j) = treeNonterminals (ch.sub i) := by
    refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard_eq)
    rw [← congrArg (fun x => treeNonterminals x.snd) hmid_plug, Pump.nonterminals_plug]
    exact Finset.subset_union_right
  generalize ch.nt j = B', ch.yield j = wJ, ch.sub j = subJ
    at hnt_eq mid hmid_sz hmid_plug hsub_nt_eq
  subst hnt_eq
  refine ⟨ch.nt i, mid, (ch.ctx i).plugYield wJ, (ch.ctx i).plug subJ, ?_, ?_, ?_, ?_, ?_⟩
  · have hp1 := congrArg (fun x => parikh x.fst) (ch.plug_eq i)
    have hp2 := congrArg (fun x => parikh x.fst) hmid_plug
    rw [← hp1, Pump.parikh_plugYield, ← hp2, Pump.parikh_plugYield, Pump.parikh_plugYield]
    abel
  · rw [← congrArg (fun x => treeNonterminals x.snd) (ch.plug_eq i),
      Pump.nonterminals_plug, Pump.nonterminals_plug, hsub_nt_eq]
  · refine fun x hx => hsub_subset i ?_
    rw [← congrArg (fun x => treeNonterminals x.snd) hmid_plug, Pump.nonterminals_plug]
    exact Finset.mem_union_left _ hx
  · calc mid.height ≤ treeHeight (ch.sub i) := by
          rw [← congrArg (fun x => treeHeight x.snd) hmid_plug]
          exact mid.height_le_plug subJ
      _ ≤ treeHeight t := by
          rw [← congrArg (fun x => treeHeight x.snd) (ch.plug_eq i)]
          exact (ch.ctx i).le_height_plug (ch.sub i)
      _ = K * K + 1 := hh
  · have hs1 := congrArg (fun x => treeSize x.snd) (ch.plug_eq i)
    have hs2 := congrArg (fun x => treeSize x.snd) hmid_plug
    rw [Pump.size_plug, ← hs1, Pump.size_plug, ← hs2, Pump.size_plug]
    omega

mutual

/-- Bottom-up pump extraction for any tree of height strictly exceeding `K * K`. -/
private theorem extract_pump_tree_of_height_gt [DecidableEq α] [DecidableEq g.NT] {K : ℕ} :
    {s : Symbol α g.NT} → {w : List α} → (t : ParseTree g s w) →
      (treeNonterminals t).card ≤ K → K * K < treeHeight t →
      ∃ (B : g.NT) (p : Pump g B B) (w' : List α) (t' : ParseTree g s w'),
        parikh w = parikh w' + p.parikh ∧
        treeNonterminals t' = treeNonterminals t ∧
        p.nonterminals ⊆ treeNonterminals t ∧
        p.height ≤ K * K + 1 ∧
        treeSize t' < treeSize t
  | _, _, .leaf _, _, h => by simp [treeHeight] at h
  | _, _, .node (A := A) hr cs, hK, h => by
    by_cases hcs : K * K < forestHeight cs
    · have hcsK : (forestNonterminals cs).card ≤ K :=
        (Finset.card_le_card (Finset.subset_insert A (forestNonterminals cs))).trans hK
      obtain ⟨B, p, w', cs', hy, hnt, hsub, hph, hsz⟩ :=
        extract_pump_forest_of_height_gt cs hcsK hcs
      refine ⟨B, p, w', .node hr cs', hy, ?_, ?_, hph, ?_⟩
      · simp [treeNonterminals, hnt]
      · exact hsub.trans (Finset.subset_insert A (forestNonterminals cs))
      · simp only [treeSize]
        omega
    · have heq : treeHeight (ParseTree.node hr cs) = K * K + 1 := by
        simp only [treeHeight] at h ⊢
        omega
      exact extract_pump_of_height_eq (.node hr cs) hK heq

private theorem extract_pump_forest_of_height_gt [DecidableEq α] [DecidableEq g.NT] {K : ℕ} :
    {ss : List (Symbol α g.NT)} → {w : List α} → (fs : ParseForest g ss w) →
      (forestNonterminals fs).card ≤ K → K * K < forestHeight fs →
      ∃ (B : g.NT) (p : Pump g B B) (w' : List α) (fs' : ParseForest g ss w'),
        parikh w = parikh w' + p.parikh ∧
        forestNonterminals fs' = forestNonterminals fs ∧
        p.nonterminals ⊆ forestNonterminals fs ∧
        p.height ≤ K * K + 1 ∧
        forestSize fs' < forestSize fs
  | _, _, .nil, _, h => by simp [forestHeight] at h
  | _, _, .cons t ts, hK, h => by
    by_cases ht : K * K < treeHeight t
    · have htK : (treeNonterminals t).card ≤ K :=
        (Finset.card_le_card Finset.subset_union_left).trans hK
      obtain ⟨B, p, _, t', hy, hnt, hsub, hph, hsz⟩ := extract_pump_tree_of_height_gt t htK ht
      refine ⟨B, p, _, .cons t' ts, ?_, ?_, hsub.trans Finset.subset_union_left, hph, ?_⟩
      · simp only [parikh_append, hy]
        abel
      · simp [forestNonterminals, hnt]
      · simp only [forestSize]
        omega
    · have hts : K * K < forestHeight ts := by
        simp only [forestHeight] at h
        omega
      have htsK : (forestNonterminals ts).card ≤ K :=
        (Finset.card_le_card Finset.subset_union_right).trans hK
      obtain ⟨B, p, _, ts', hy, hnt, hsub, hph, hsz⟩ :=
        extract_pump_forest_of_height_gt ts htsK hts
      refine ⟨B, p, _, .cons t ts', ?_, ?_, hsub.trans Finset.subset_union_right, hph, ?_⟩
      · simp only [parikh_append, hy]
        abel
      · simp [forestNonterminals, hnt]
      · simp only [forestSize]
        omega

end

/-! ### Finiteness of Parikh vectors of bounded-height trees and pumps -/

private def treeParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (s : Symbol α g.NT) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ (w : List α) (t : ParseTree g s w), treeHeight t ≤ H ∧ parikh w = v}

private def forestParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (ss : List (Symbol α g.NT)) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ (w : List α) (fs : ParseForest g ss w), forestHeight fs ≤ H ∧ parikh w = v}

private theorem finite_forestParikhs_of_tree [DecidableEq α] {H : ℕ}
    (ht : ∀ s : Symbol α g.NT, (treeParikhs g s H).Finite) :
    ∀ ss : List (Symbol α g.NT), (forestParikhs g ss H).Finite
  | [] => by
    refine (finite_singleton (0 : α → ℕ)).subset ?_
    rintro v ⟨_, fs, -, rfl⟩
    cases fs
    simp
  | s :: ss => by
    have hfin := (ht s).add (finite_forestParikhs_of_tree ht ss)
    refine hfin.subset ?_
    rintro v ⟨_, fs, hh, rfl⟩
    cases fs with
    | cons t ts =>
      simp only [forestHeight, max_le_iff] at hh
      rw [parikh_append]
      exact Set.add_mem_add ⟨_, t, hh.1, rfl⟩ ⟨_, ts, hh.2, rfl⟩

private theorem finite_treeParikhs [DecidableEq α] (H : ℕ) :
    ∀ s : Symbol α g.NT, (treeParikhs g s H).Finite := by
  induction H with
  | zero =>
    intro s
    cases s with
    | terminal a =>
      refine (finite_singleton (parikh [a])).subset ?_
      rintro v ⟨_, t, -, rfl⟩
      cases t
      exact rfl
    | nonterminal A =>
      refine finite_empty.subset ?_
      rintro v ⟨_, t, hh, -⟩
      cases t
      simp [treeHeight] at hh
  | succ H ih =>
    intro s
    cases s with
    | terminal a =>
      refine (finite_singleton (parikh [a])).subset ?_
      rintro v ⟨_, t, -, rfl⟩
      cases t
      exact rfl
    | nonterminal A =>
      have hfin : (⋃ r ∈ g.rules, forestParikhs g r.output H).Finite :=
        g.rules.finite_toSet.biUnion fun r _ => finite_forestParikhs_of_tree ih r.output
      refine hfin.subset ?_
      rintro v ⟨_, t, hh, rfl⟩
      cases t with
      | node hr cs =>
        simp only [treeHeight] at hh
        exact mem_biUnion hr ⟨_, cs, by omega, rfl⟩

private def pumpParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (B A : g.NT) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ p : Pump g B A, p.height ≤ H ∧ p.parikh = v}

private theorem finite_pumpParikhs [DecidableEq α] (B : g.NT) (H : ℕ) :
    ∀ A : g.NT, (pumpParikhs g B A H).Finite := by
  induction H with
  | zero =>
    intro A
    refine (finite_singleton (0 : α → ℕ)).subset ?_
    rintro v ⟨p, hh, rfl⟩
    cases p with
    | hole => exact rfl
    | node _ _ _ _ _ _ _ _ => simp [Pump.height] at hh
  | succ H ih =>
    intro A
    let stepSet (r : ContextFreeRule α g.NT) (i : Fin r.output.length) : Set (α → ℕ) :=
      match r.output[i] with
      | .terminal _ => ∅
      | .nonterminal C =>
        forestParikhs g (r.output.take i) H + pumpParikhs g B C H +
          forestParikhs g (r.output.drop (i + 1)) H
    have hstepFin (r : ContextFreeRule α g.NT) (i : Fin r.output.length) :
        (stepSet r i).Finite := by
      dsimp only [stepSet]
      cases r.output[i] with
      | terminal _ => exact finite_empty
      | nonterminal C =>
        exact ((finite_forestParikhs_of_tree (finite_treeParikhs H) _).add
          (ih C)).add (finite_forestParikhs_of_tree (finite_treeParikhs H) _)
    have hfin : (insert (0 : α → ℕ)
        (⋃ r ∈ g.rules, ⋃ i : Fin r.output.length, stepSet r i)).Finite :=
      (g.rules.finite_toSet.biUnion fun r _ =>
        finite_iUnion fun i => hstepFin r i).insert 0
    refine hfin.subset ?_
    rintro v ⟨p, hh, rfl⟩
    cases p with
    | hole => exact mem_insert 0 _
    | node _ pre C post hr before mid after =>
      right
      refine mem_biUnion hr ?_
      let r : ContextFreeRule α g.NT := ⟨A, pre ++ .nonterminal C :: post⟩
      let i : Fin r.output.length := ⟨pre.length, by simp [r]⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      have hget : r.output[i] = .nonterminal C := by simp [r, i]
      have htake : r.output.take i = pre := by simp [r, i]
      have hdrop : r.output.drop (i + 1) = post := by simp [r, i]
      simp only [Pump.height] at hh
      dsimp only [stepSet]
      rw [hget, htake, hdrop]
      exact Set.add_mem_add
        (Set.add_mem_add ⟨_, before, by omega, rfl⟩ ⟨mid, by omega, rfl⟩)
        ⟨_, after, by omega, rfl⟩

/-! ### Stratum decomposition for a fixed nonterminal set `U` -/

private theorem isSemilinearSet_stratum [DecidableEq α] [DecidableEq g.NT]
    (U : Finset g.NT) :
    IsSemilinearSet
      {v : α → ℕ | ∃ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
        treeNonterminals t = U ∧ parikh w = v} := by
  let K := U.card
  let H := K * K
  let base : Set (α → ℕ) :=
    {v | ∃ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
      treeNonterminals t = U ∧ treeHeight t ≤ H ∧ parikh w = v}
  let periods : Set (α → ℕ) :=
    {v | ∃ A ∈ U, ∃ p : Pump g A A,
      p.nonterminals ⊆ U ∧ p.height ≤ H + 1 ∧ p.parikh = v}
  have hbase_fin : base.Finite :=
    (finite_treeParikhs H (.nonterminal g.initial)).subset fun _ ⟨w, t, _, hh, hv⟩ =>
      ⟨w, t, hh, hv⟩
  have hper_fin : periods.Finite :=
    (U.finite_toSet.biUnion fun A _ => finite_pumpParikhs A (H + 1) A).subset
      fun _ ⟨A, hA, p, _, hh, hp⟩ => mem_biUnion hA ⟨p, hh, hp⟩
  have heq :
      {v : α → ℕ | ∃ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
        treeNonterminals t = U ∧ parikh w = v} =
      ⋃ b ∈ base, b +ᵥ (AddSubmonoid.closure periods : Set (α → ℕ)) := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨w, t, hU, rfl⟩
      induction hn : treeSize t using Nat.strong_induction_on generalizing w t with
      | _ n ih =>
        by_cases hh : treeHeight t ≤ H
        · exact ⟨parikh w, ⟨w, t, hU, hh, rfl⟩, 0, zero_mem _, add_zero _⟩
        · have hK : (treeNonterminals t).card ≤ K := by simp [K, hU]
          obtain ⟨B, p, w', t', hy, hnt, hsub, hph, hsz⟩ :=
            extract_pump_tree_of_height_gt t hK (Nat.lt_of_not_ge hh)
          obtain ⟨b, hb, q, hq, hbq⟩ := ih (treeSize t') (hn ▸ hsz) w' t' (hnt.trans hU) rfl
          have hp_mem : p.parikh ∈ periods :=
            ⟨B, hU ▸ hsub p.root_mem_nonterminals, p, hU ▸ hsub, hph, rfl⟩
          refine ⟨b, hb, q + p.parikh, add_mem hq (AddSubmonoid.subset_closure hp_mem), ?_⟩
          rw [hy, ← hbq, add_assoc]
    · rintro ⟨b, ⟨w₀, t₀, ht₀U, -, rfl⟩, q, hq, rfl⟩
      suffices ∀ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
          treeNonterminals t = U →
          ∃ (w' : List α) (t' : ParseTree g (.nonterminal g.initial) w'),
            treeNonterminals t' = U ∧ parikh w' = parikh w + q from
        this w₀ t₀ ht₀U
      induction hq using AddSubmonoid.closure_induction with
      | mem _ hw =>
        intro w t ht
        obtain ⟨A, hA, p, hpU, -, rfl⟩ := hw
        obtain ⟨w', t', hy, hnt⟩ := insert_pump_tree p t (ht.symm ▸ hA)
        exact ⟨w', t', by rw [hnt, ht, Finset.union_eq_left.mpr hpU], hy⟩
      | zero =>
        intro w t ht
        exact ⟨w, t, ht, by simp⟩
      | add x y _ _ ihx ihy =>
        intro w t ht
        obtain ⟨w₁, t₁, ht₁, hy₁⟩ := ihx w t ht
        obtain ⟨w₂, t₂, ht₂, hy₂⟩ := ihy w₁ t₁ ht₁
        exact ⟨w₂, t₂, ht₂, by rw [hy₂, hy₁, add_assoc]⟩
  rw [heq]
  exact IsSemilinearSet.biUnion hbase_fin fun b _ =>
    IsLinearSet.isSemilinearSet ⟨b, periods, hper_fin, rfl⟩

end ParseTreePumping

/-- **Parikh's theorem** [Parikh1966], [AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6]:
the Parikh image of every context-free language is a semilinear set.

Because a Mathlib `ContextFreeGrammar` has finitely many rules, every word in its language uses
only letters occurring in those rules, so the conclusion holds over an arbitrary alphabet `α`
without assuming `Finite α`. -/
theorem IsContextFree.isSemilinearSet_parikh [DecidableEq α] {L : Language α}
    (h : L.IsContextFree) : IsSemilinearSet (parikh '' L) := by
  classical
  obtain ⟨g, rfl⟩ := h
  let activeNT : Finset g.NT := g.rules.image ContextFreeRule.input
  have hcover :
      parikh '' g.language =
        ⋃ U ∈ activeNT.powerset,
          {v : α → ℕ | ∃ (w : List α) (t : ParseTree g (.nonterminal g.initial) w),
            treeNonterminals t = U ∧ parikh w = v} := by
    ext v
    simp only [mem_iUnion, Finset.mem_powerset, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t⟩ := ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mpr hw
      exact ⟨treeNonterminals t, treeNonterminals_subset_inputs t, w, t, rfl, rfl⟩
    · rintro ⟨U, -, w, t, -, rfl⟩
      exact ⟨w, ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mp ⟨t⟩, rfl⟩
  rw [hcover]
  exact IsSemilinearSet.biUnion_finset fun U _ => isSemilinearSet_stratum U

/-- **Parikh's theorem (letter-equivalence form)** [Parikh1966],
[AutebertBerstelBoasson1997, Section 2.4, Theorem 2.6]: every context-free language has the same
Parikh image as some regular language. -/
theorem IsContextFree.exists_isRegular_parikh_eq [DecidableEq α] {L : Language α}
    (h : L.IsContextFree) :
    ∃ R : Language α, R.IsRegular ∧ parikh '' R = parikh '' L :=
  exists_regular_parikh_eq_of_isSemilinearSet (IsContextFree.isSemilinearSet_parikh h)
    (Set.image_subset_range _ _)

end ContextFree

/-! ### Boundary and non-vacuity checks -/

section Examples

-- Non-vacuity and infinite-alphabet witness: the non-regular context-free language `{0^n 1^n}`
-- over `ℕ` generated by `S → 0 S 1 | ε` has a semilinear Parikh image matched by a regular
-- language, confirming `Finite α` is not required for context-free Parikh theorems.
private example :
    let g : ContextFreeGrammar ℕ :=
      { NT := Unit
        initial := ()
        rules := {⟨(), [.terminal 0, .nonterminal (), .terminal 1]⟩, ⟨(), []⟩} }
    IsSemilinearSet (parikh '' g.language) ∧
    (∃ R : Language ℕ, R.IsRegular ∧ parikh '' R = parikh '' g.language) ∧
    [0, 1] ∈ g.language ∧ [] ∈ g.language := by
  intro g
  have htNil : ContextFreeGrammar.ParseTree g (.nonterminal ()) [] :=
    .node (by simp [g]) .nil
  have ht01 : ContextFreeGrammar.ParseTree g (.nonterminal ()) [0, 1] :=
    .node (by simp [g]) (.cons (.leaf 0) (.cons htNil (.cons (.leaf 1) .nil)))
  exact ⟨IsContextFree.isSemilinearSet_parikh ⟨g, rfl⟩,
    IsContextFree.exists_isRegular_parikh_eq ⟨g, rfl⟩,
    ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mp ⟨ht01⟩,
    ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mp ⟨htNil⟩⟩

end Examples

end Cslib.Language
