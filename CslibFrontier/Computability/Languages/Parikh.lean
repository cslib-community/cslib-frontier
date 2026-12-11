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
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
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
Mathlib's `ContextFreeGrammar`. Complete derivation trees are grouped by their finite set `U` of
occurring nonterminals (subsets of the finite set of rule inputs). Any tree of height exceeding
`|U|²` contains a minimal subtree of height `|U|² + 1`; along a longest root-to-leaf path of
`|U|² + 1` internal nodes, the pigeonhole principle yields two nodes with the same nonterminal
label and identical subtree nonterminal sets. Excising the pump between them strictly shrinks the
tree while preserving the exact nonterminal set `U` and keeping the pump height bounded by
`|U|² + 1`. Conversely, any such pump rooted at `A ∈ U` using only nonterminals in `U` can be
inserted into any tree whose nonterminal set is `U`. Hence each `U`-stratum is a finite union of
cosets of a finitely generated additive submonoid.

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
  refine ⟨W * P∗, IsRegular.mul (IsRegular.of_finite (Set.finite_singleton w))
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

variable {α : Type*}

mutual

/-- Complete derivation trees of a context-free grammar `g` rooted at a symbol. -/
private inductive ParseTree (g : ContextFreeGrammar α) : Symbol α g.NT → Type _
  | terminal (a : α) : ParseTree g (.terminal a)
  | node (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
      (children : ParseForest g r.output) : ParseTree g (.nonterminal r.input)

/-- Forests of complete derivation trees matching a sentential form. -/
private inductive ParseForest (g : ContextFreeGrammar α) : List (Symbol α g.NT) → Type _
  | nil : ParseForest g []
  | cons {s : Symbol α g.NT} {ss : List (Symbol α g.NT)}
      (hd : ParseTree g s) (tl : ParseForest g ss) : ParseForest g (s :: ss)

end

section ParseTreeDefs

variable {g : ContextFreeGrammar α}

mutual

private def ParseTree.yield : {s : Symbol α g.NT} → ParseTree g s → List α
  | _, .terminal a => [a]
  | _, .node _ _ cs => cs.yield

private def ParseForest.yield : {ss : List (Symbol α g.NT)} → ParseForest g ss → List α
  | _, .nil => []
  | _, .cons t ts => t.yield ++ ts.yield

end

mutual

private def ParseTree.nonterminals [DecidableEq g.NT] :
    {s : Symbol α g.NT} → ParseTree g s → Finset g.NT
  | _, .terminal _ => ∅
  | _, .node r _ cs => insert r.input cs.nonterminals

private def ParseForest.nonterminals [DecidableEq g.NT] :
    {ss : List (Symbol α g.NT)} → ParseForest g ss → Finset g.NT
  | _, .nil => ∅
  | _, .cons t ts => t.nonterminals ∪ ts.nonterminals

end

mutual

private def ParseTree.height : {s : Symbol α g.NT} → ParseTree g s → ℕ
  | _, .terminal _ => 0
  | _, .node _ _ cs => cs.height + 1

private def ParseForest.height : {ss : List (Symbol α g.NT)} → ParseForest g ss → ℕ
  | _, .nil => 0
  | _, .cons t ts => max t.height ts.height

end

mutual

private def ParseTree.size : {s : Symbol α g.NT} → ParseTree g s → ℕ
  | _, .terminal _ => 0
  | _, .node _ _ cs => cs.size + 1

private def ParseForest.size : {ss : List (Symbol α g.NT)} → ParseForest g ss → ℕ
  | _, .nil => 0
  | _, .cons t ts => t.size + ts.size

end

private def ParseForest.append {u v : List (Symbol α g.NT)} :
    ParseForest g u → ParseForest g v → ParseForest g (u ++ v)
  | .nil, fv => fv
  | .cons t ts, fv => .cons t (ts.append fv)

private def ParseForest.split {u v : List (Symbol α g.NT)} :
    ParseForest g (u ++ v) → ParseForest g u × ParseForest g v :=
  match u with
  | [] => fun fs => (.nil, fs)
  | _ :: _ => fun
    | .cons t ts =>
      let p := ParseForest.split ts
      (.cons t p.fst, p.snd)

private def ParseForest.ofTerminals : (w : List α) → ParseForest g (w.map .terminal)
  | [] => .nil
  | a :: w => .cons (.terminal a) (ParseForest.ofTerminals w)

private theorem ParseForest.yield_ofTerminals (w : List α) :
    (ParseForest.ofTerminals (g := g) w).yield = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ofTerminals, ParseForest.yield, ParseTree.yield, ih]

private theorem ParseForest.yield_append :
    ∀ {u v : List (Symbol α g.NT)} (fu : ParseForest g u) (fv : ParseForest g v),
      (fu.append fv).yield = fu.yield ++ fv.yield
  | _, _, .nil, _ => rfl
  | _, _, .cons t ts, fv => by
    simp only [append, ParseForest.yield, yield_append ts fv, List.append_assoc]

private theorem ParseForest.yield_split {u v : List (Symbol α g.NT)}
    (fs : ParseForest g (u ++ v)) :
    (ParseForest.split (u := u) fs).fst.yield ++ (ParseForest.split (u := u) fs).snd.yield =
      fs.yield := by
  induction u with
  | nil => rfl
  | cons _ _ ih =>
    cases fs with
    | cons t ts => simp [split, ParseForest.yield, ih, List.append_assoc]

private theorem ParseForest.nonterminals_append [DecidableEq g.NT] :
    ∀ {u v : List (Symbol α g.NT)} (fu : ParseForest g u) (fv : ParseForest g v),
      (fu.append fv).nonterminals = fu.nonterminals ∪ fv.nonterminals
  | _, _, .nil, _ => by simp [append, ParseForest.nonterminals]
  | _, _, .cons t ts, fv => by
    simp [append, ParseForest.nonterminals, nonterminals_append ts fv, Finset.union_assoc]

private theorem ParseForest.height_append :
    ∀ {u v : List (Symbol α g.NT)} (fu : ParseForest g u) (fv : ParseForest g v),
      (fu.append fv).height = max fu.height fv.height
  | _, _, .nil, _ => by simp [append, ParseForest.height]
  | _, _, .cons t ts, fv => by
    simp [append, ParseForest.height, height_append ts fv, Nat.max_assoc]

private theorem ParseForest.size_append :
    ∀ {u v : List (Symbol α g.NT)} (fu : ParseForest g u) (fv : ParseForest g v),
      (fu.append fv).size = fu.size + fv.size
  | _, _, .nil, _ => by simp [append, ParseForest.size]
  | _, _, .cons t ts, fv => by
    simp only [append, ParseForest.size, size_append ts fv]
    omega

private theorem ParseTree.root_mem_nonterminals [DecidableEq g.NT] {A : g.NT}
    (t : ParseTree g (.nonterminal A)) : A ∈ t.nonterminals := by
  cases t with
  | node r _ cs => exact Finset.mem_insert_self r.input cs.nonterminals

mutual

private theorem ParseTree.nonterminals_subset_inputs [DecidableEq g.NT] :
    {s : Symbol α g.NT} → (t : ParseTree g s) →
      t.nonterminals ⊆ g.rules.image ContextFreeRule.input
  | _, .terminal _ => Finset.empty_subset _
  | _, .node r hr cs =>
    Finset.insert_subset (Finset.mem_image_of_mem _ hr) cs.nonterminals_subset_inputs

private theorem ParseForest.nonterminals_subset_inputs [DecidableEq g.NT] :
    {ss : List (Symbol α g.NT)} → (fs : ParseForest g ss) →
      fs.nonterminals ⊆ g.rules.image ContextFreeRule.input
  | _, .nil => Finset.empty_subset _
  | _, .cons t ts =>
    Finset.union_subset t.nonterminals_subset_inputs ts.nonterminals_subset_inputs

end

mutual

private theorem ParseTree.derives_yield :
    {s : Symbol α g.NT} → (t : ParseTree g s) → g.Derives [s] (t.yield.map .terminal)
  | _, .terminal _ => .refl _
  | _, .node r hr cs =>
    ContextFreeGrammar.derives_nonterminal_iff.mpr (.inr ⟨r, hr, rfl, cs.derives_yield⟩)

private theorem ParseForest.derives_yield :
    {ss : List (Symbol α g.NT)} → (fs : ParseForest g ss) →
      g.Derives ss (fs.yield.map .terminal)
  | _, .nil => .refl _
  | _, .cons t ts => by
    rw [ParseForest.yield, List.map_append]
    exact ContextFreeGrammar.Derives.append (u := [_]) (v := _) t.derives_yield ts.derives_yield

end

private theorem exists_forest_of_derives {ss : List (Symbol α g.NT)} {w : List α}
    (h : g.Derives ss (w.map .terminal)) : ∃ fs : ParseForest g ss, fs.yield = w := by
  generalize hv : w.map Symbol.terminal = v at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    subst hv
    exact ⟨ParseForest.ofTerminals w, ParseForest.yield_ofTerminals w⟩
  | head hp _ ih =>
    obtain ⟨fs', hfs'⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    let sp1 := ParseForest.split (u := p ++ r.output) fs'
    let sp2 := ParseForest.split (u := p) sp1.fst
    have hy1 : sp1.fst.yield ++ sp1.snd.yield = fs'.yield := ParseForest.yield_split fs'
    have hy2 : sp2.fst.yield ++ sp2.snd.yield = sp1.fst.yield := ParseForest.yield_split sp1.fst
    refine ⟨(sp2.fst.append (.cons (.node r hr sp2.snd) .nil)).append sp1.snd, ?_⟩
    simp only [ParseForest.yield_append, ParseForest.yield, ParseTree.yield, List.append_nil]
    rw [hy2, hy1, hfs']

private theorem mem_language_iff_exists_tree (w : List α) :
    w ∈ g.language ↔ ∃ t : ParseTree g (.nonterminal g.initial), t.yield = w := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    obtain ⟨fs, hfs⟩ := exists_forest_of_derives h
    cases fs with
    | cons t ts =>
      cases ts with
      | nil => exact ⟨t, by simpa [ParseForest.yield] using hfs⟩
  · rintro ⟨t, rfl⟩
    exact t.derives_yield

/-- A derivation tree context rooted at `A` with one unexpanded nonterminal leaf `B`. -/
private inductive Pump (g : ContextFreeGrammar α) (B : g.NT) : g.NT → Type _
  | hole : Pump g B B
  | node (A : g.NT) (pre : List (Symbol α g.NT)) (C : g.NT) (post : List (Symbol α g.NT))
      (hr : ⟨A, pre ++ .nonterminal C :: post⟩ ∈ g.rules)
      (before : ParseForest g pre) (mid : Pump g B C) (after : ParseForest g post) :
      Pump g B A

private def Pump.plug {A B : g.NT} :
    Pump g B A → ParseTree g (.nonterminal B) → ParseTree g (.nonterminal A)
  | .hole, t => t
  | .node A pre C post hr before mid after, t =>
    .node ⟨A, pre ++ .nonterminal C :: post⟩ hr (before.append (.cons (mid.plug t) after))

private def Pump.comp {A B C : g.NT} : Pump g B A → Pump g C B → Pump g C A
  | .hole, q => q
  | .node A pre D post hr before mid after, q =>
    .node A pre D post hr before (mid.comp q) after

private def Pump.parikh [DecidableEq α] {A B : g.NT} : Pump g B A → (α → ℕ)
  | .hole => 0
  | .node _ _ _ _ _ before mid after =>
    Cslib.Language.parikh before.yield + mid.parikh + Cslib.Language.parikh after.yield

private def Pump.nonterminals [DecidableEq g.NT] {A B : g.NT} : Pump g B A → Finset g.NT
  | .hole => {B}
  | .node A _ _ _ _ before mid after =>
    insert A (before.nonterminals ∪ mid.nonterminals ∪ after.nonterminals)

private def Pump.height {A B : g.NT} : Pump g B A → ℕ
  | .hole => 0
  | .node _ _ _ _ _ before mid after => max before.height (max mid.height after.height) + 1

private def Pump.size {A B : g.NT} : Pump g B A → ℕ
  | .hole => 0
  | .node _ _ _ _ _ before mid after => before.size + mid.size + after.size + 1

private theorem Pump.comp_assoc {A B C D : g.NT}
    (p : Pump g B A) (q : Pump g C B) (r : Pump g D C) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  induction p with
  | hole => rfl
  | node A pre E post hr before mid after ih => simp [comp, ih]

private theorem Pump.plug_comp {A B C : g.NT}
    (p : Pump g B A) (q : Pump g C B) (t : ParseTree g (.nonterminal C)) :
    (p.comp q).plug t = p.plug (q.plug t) := by
  induction p with
  | hole => rfl
  | node A pre D post hr before mid after ih => simp [comp, plug, ih]

private theorem Pump.size_comp {A B C : g.NT} (p : Pump g B A) (q : Pump g C B) :
    (p.comp q).size = p.size + q.size := by
  induction p with
  | hole => simp [comp, size]
  | node A pre D post hr before mid after ih =>
    simp only [comp, size, ih]
    omega

private theorem Pump.parikh_plug [DecidableEq α] {A B : g.NT}
    (p : Pump g B A) (t : ParseTree g (.nonterminal B)) :
    Cslib.Language.parikh (p.plug t).yield = p.parikh + Cslib.Language.parikh t.yield := by
  induction p with
  | hole => simp [plug, parikh]
  | node A pre C post hr before mid after ih =>
    simp only [plug, ParseTree.yield, ParseForest.yield_append, ParseForest.yield,
      parikh_append, ih, parikh]
    abel

private theorem Pump.nonterminals_plug [DecidableEq g.NT] {A B : g.NT}
    (p : Pump g B A) (t : ParseTree g (.nonterminal B)) :
    (p.plug t).nonterminals = p.nonterminals ∪ t.nonterminals := by
  induction p with
  | hole =>
    simp only [plug, nonterminals, Finset.singleton_union]
    exact (Finset.insert_eq_of_mem t.root_mem_nonterminals).symm
  | node A pre C post hr before mid after ih =>
    ext x
    simp only [plug, ParseTree.nonterminals, ParseForest.nonterminals_append,
      ParseForest.nonterminals, ih, nonterminals, Finset.mem_insert, Finset.mem_union]
    tauto

private theorem Pump.size_plug {A B : g.NT}
    (p : Pump g B A) (t : ParseTree g (.nonterminal B)) :
    (p.plug t).size = p.size + t.size := by
  induction p with
  | hole => simp [plug, size]
  | node A pre C post hr before mid after ih =>
    simp only [plug, ParseTree.size, ParseForest.size_append, ParseForest.size, ih, size]
    omega

private theorem Pump.height_le_plug {A B : g.NT}
    (p : Pump g B A) (t : ParseTree g (.nonterminal B)) :
    p.height ≤ (p.plug t).height := by
  induction p with
  | hole => exact Nat.zero_le _
  | node A pre C post hr before mid after ih =>
    simp only [plug, ParseTree.height, ParseForest.height_append, ParseForest.height, height]
    omega

private theorem Pump.le_height_plug {A B : g.NT}
    (p : Pump g B A) (t : ParseTree g (.nonterminal B)) :
    t.height ≤ (p.plug t).height := by
  induction p with
  | hole => exact le_rfl
  | node A pre C post hr before mid after ih =>
    simp only [plug, ParseTree.height, ParseForest.height_append, ParseForest.height]
    omega

private theorem Pump.root_mem_nonterminals [DecidableEq g.NT] {A B : g.NT} (p : Pump g B A) :
    A ∈ p.nonterminals := by
  cases p with
  | hole => exact Finset.mem_singleton_self A
  | node A _ _ _ _ _ _ _ => exact Finset.mem_insert_self A _

mutual

/-- Inserting a self-pump `p : Pump g B B` into any tree containing nonterminal `B`. -/
private theorem ParseTree.insert_pump [DecidableEq α] [DecidableEq g.NT] {B : g.NT}
    (p : Pump g B B) :
    {s : Symbol α g.NT} → (t : ParseTree g s) → B ∈ t.nonterminals →
      ∃ t' : ParseTree g s,
        parikh t'.yield = parikh t.yield + p.parikh ∧
        t'.nonterminals = t.nonterminals ∪ p.nonterminals
  | _, .terminal _, h => by simp [ParseTree.nonterminals] at h
  | _, .node r hr cs, h => by
    simp only [ParseTree.nonterminals, Finset.mem_insert] at h
    rcases h with rfl | hcs
    · refine ⟨p.plug (.node r hr cs), ?_, ?_⟩
      · rw [p.parikh_plug, add_comm]
      · rw [p.nonterminals_plug, Finset.union_comm]
    · obtain ⟨cs', hy, hnt⟩ := cs.insert_pump p hcs
      refine ⟨.node r hr cs', hy, ?_⟩
      simp [ParseTree.nonterminals, hnt, Finset.insert_union]

private theorem ParseForest.insert_pump [DecidableEq α] [DecidableEq g.NT] {B : g.NT}
    (p : Pump g B B) :
    {ss : List (Symbol α g.NT)} → (fs : ParseForest g ss) → B ∈ fs.nonterminals →
      ∃ fs' : ParseForest g ss,
        parikh fs'.yield = parikh fs.yield + p.parikh ∧
        fs'.nonterminals = fs.nonterminals ∪ p.nonterminals
  | _, .nil, h => by simp [ParseForest.nonterminals] at h
  | _, .cons t ts, h => by
    simp only [ParseForest.nonterminals, Finset.mem_union] at h
    rcases h with ht | hts
    · obtain ⟨t', hy, hnt⟩ := t.insert_pump p ht
      refine ⟨.cons t' ts, ?_, ?_⟩
      · simp only [ParseForest.yield, parikh_append, hy]
        abel
      · ext x
        simp only [ParseForest.nonterminals, hnt, Finset.mem_union]
        tauto
    · obtain ⟨ts', hy, hnt⟩ := ts.insert_pump p hts
      refine ⟨.cons t ts', ?_, ?_⟩
      · simp only [ParseForest.yield, parikh_append, hy]
        abel
      · simp [ParseForest.nonterminals, hnt, Finset.union_assoc]

end

private theorem ParseForest.exists_split_of_height_eq :
    ∀ {ss : List (Symbol α g.NT)} (fs : ParseForest g ss) {h : ℕ},
      fs.height = h + 1 →
      ∃ (pre : List (Symbol α g.NT)) (B : g.NT) (post : List (Symbol α g.NT))
        (hss : ss = pre ++ .nonterminal B :: post)
        (before : ParseForest g pre) (u : ParseTree g (.nonterminal B))
        (after : ParseForest g post),
        u.height = h + 1 ∧ hss ▸ fs = before.append (.cons u after)
  | _, .nil, _, hh => by simp [ParseForest.height] at hh
  | _, .cons (s := s) (ss := ss) hd tl, h, hh => by
    simp only [ParseForest.height] at hh
    rcases max_choice hd.height tl.height with hmax | hmax
    · have hhd : hd.height = h + 1 := by omega
      cases hd with
      | terminal a => simp [ParseTree.height] at hhd
      | node r hr cs =>
        exact ⟨[], r.input, ss, rfl, .nil, .node r hr cs, tl, hhd, rfl⟩
    · have htl : tl.height = h + 1 := by omega
      obtain ⟨pre, B, post, hss, before, u, after, hu, heq⟩ := tl.exists_split_of_height_eq htl
      subst hss
      exact ⟨s :: pre, B, post, rfl, .cons hd before, u, after, hu,
        congrArg (ParseForest.cons hd) heq⟩

private theorem exists_step_of_height_eq {A : g.NT} (t : ParseTree g (.nonterminal A))
    {h : ℕ} (hh : t.height = h + 2) :
    ∃ (B : g.NT) (step : Pump g B A) (u : ParseTree g (.nonterminal B)),
      step.plug u = t ∧ 1 ≤ step.size ∧ u.height = h + 1 := by
  cases t with
  | node r hr cs =>
    cases r with
    | mk A' ss =>
      dsimp only at cs
      simp only [ParseTree.height] at hh
      obtain ⟨pre, B, post, hss, before, u, after, hu, hcs⟩ :=
        cs.exists_split_of_height_eq (h := h) (by omega)
      subst hss
      refine ⟨B, .node A' pre B post hr before .hole after, u, ?_, ?_, hu⟩
      · simp only [Pump.plug]
        exact congrArg (ParseTree.node ⟨A', _⟩ hr) hcs.symm
      · simp only [Pump.size]
        omega

/-- A nested chain of `m + 1` nonterminal subtrees along a longest path of a tree of height
`m + 1`. -/
private structure PathChain (g : ContextFreeGrammar α) (A : g.NT)
    (t : ParseTree g (.nonterminal A)) (m : ℕ) where
  nt : Fin (m + 1) → g.NT
  ctx : (i : Fin (m + 1)) → Pump g (nt i) A
  sub : (i : Fin (m + 1)) → ParseTree g (.nonterminal (nt i))
  plug_eq : ∀ i, (ctx i).plug (sub i) = t
  step_between : ∀ {i j : Fin (m + 1)}, i < j →
    ∃ mid : Pump g (nt j) (nt i),
      1 ≤ mid.size ∧ (ctx i).comp mid = ctx j ∧ mid.plug (sub j) = sub i

private theorem exists_pathChain :
    ∀ (m : ℕ) {A : g.NT} (t : ParseTree g (.nonterminal A)),
      t.height = m + 1 → Nonempty (PathChain g A t m)
  | 0, A, t, _ =>
    ⟨{
      nt := fun _ => A
      ctx := fun _ => .hole
      sub := fun _ => t
      plug_eq := fun _ => rfl
      step_between := fun {i j} hij => by omega
    }⟩
  | m + 1, A, t, hh => by
    obtain ⟨B, step, u, hplug, hsize, hu⟩ := exists_step_of_height_eq t hh
    obtain ⟨ch⟩ := exists_pathChain m u hu
    refine ⟨{
      nt := Fin.cases A ch.nt
      ctx := Fin.cases .hole (fun k => step.comp (ch.ctx k))
      sub := Fin.cases t ch.sub
      plug_eq := fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ k =>
          change (step.comp (ch.ctx k)).plug (ch.sub k) = t
          rw [Pump.plug_comp, ch.plug_eq k, hplug]
      step_between := fun {i j} hij => by
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ b =>
            refine ⟨step.comp (ch.ctx b), ?_, rfl, ?_⟩
            · change 1 ≤ (step.comp (ch.ctx b)).size
              rw [Pump.size_comp]
              omega
            · change (step.comp (ch.ctx b)).plug (ch.sub b) = t
              rw [Pump.plug_comp, ch.plug_eq b, hplug]
        | succ a =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ b =>
            obtain ⟨mid, hmid_sz, hmid_ctx, hmid_plug⟩ :=
              ch.step_between (Fin.succ_lt_succ_iff.mp hij)
            refine ⟨mid, hmid_sz, ?_, hmid_plug⟩
            change (step.comp (ch.ctx a)).comp mid = step.comp (ch.ctx b)
            rw [Pump.comp_assoc, hmid_ctx]
    }⟩

/-- Along a tree of exact height `K * K + 1` with at most `K` nonterminals, extract a pump of
height at most `K * K + 1` whose excision strictly shrinks the tree while preserving its exact
nonterminal set. -/
private theorem extract_pump_of_height_eq [DecidableEq α] [DecidableEq g.NT] {K : ℕ} {A : g.NT}
    (t : ParseTree g (.nonterminal A)) (hK : t.nonterminals.card ≤ K)
    (hh : t.height = K * K + 1) :
    ∃ (B : g.NT) (p : Pump g B B) (t' : ParseTree g (.nonterminal A)),
      parikh t.yield = parikh t'.yield + p.parikh ∧
      t'.nonterminals = t.nonterminals ∧
      p.nonterminals ⊆ t.nonterminals ∧
      p.height ≤ K * K + 1 ∧
      t'.size < t.size := by
  obtain ⟨ch⟩ := exists_pathChain (K * K) t hh
  have hsub_subset (i : Fin (K * K + 1)) : (ch.sub i).nonterminals ⊆ t.nonterminals := by
    rw [← congrArg ParseTree.nonterminals (ch.plug_eq i), Pump.nonterminals_plug]
    exact Finset.subset_union_right
  have hsub_pos (i : Fin (K * K + 1)) : 0 < (ch.sub i).nonterminals.card :=
    Finset.card_pos.mpr ⟨ch.nt i, (ch.sub i).root_mem_nonterminals⟩
  have hsub_le (i : Fin (K * K + 1)) : (ch.sub i).nonterminals.card ≤ K :=
    (Finset.card_le_card (hsub_subset i)).trans hK
  have hsub_lt (i : Fin (K * K + 1)) : (ch.sub i).nonterminals.card - 1 < K :=
    Nat.sub_lt_right_of_lt_add (hsub_pos i) (Nat.lt_add_one_of_le (hsub_le i))
  let f : Fin (K * K + 1) → Fin K × t.nonterminals := fun i =>
    (⟨(ch.sub i).nonterminals.card - 1, hsub_lt i⟩,
     ⟨ch.nt i, hsub_subset i (ch.sub i).root_mem_nonterminals⟩)
  have hcard : Fintype.card (Fin K × t.nonterminals) < Fintype.card (Fin (K * K + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := Nat.mul_le_mul_left K hK
    omega
  obtain ⟨i, j, hne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  have hnt_eq : ch.nt j = ch.nt i := (congrArg (fun x => x.snd.val) hfij).symm
  have hcard_eq : (ch.sub i).nonterminals.card = (ch.sub j).nonterminals.card := by
    have h1 := congrArg (fun x => x.fst.val) hfij
    have := hsub_pos i
    have := hsub_pos j
    dsimp only [f] at h1
    omega
  obtain ⟨mid, hmid_sz, -, hmid_plug⟩ := ch.step_between hij
  have hsub_nt_eq : (ch.sub j).nonterminals = (ch.sub i).nonterminals := by
    refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard_eq)
    rw [← congrArg ParseTree.nonterminals hmid_plug, Pump.nonterminals_plug]
    exact Finset.subset_union_right
  generalize ch.nt j = B', ch.sub j = subJ at hnt_eq mid hmid_sz hmid_plug hsub_nt_eq
  subst hnt_eq
  refine ⟨ch.nt i, mid, (ch.ctx i).plug subJ, ?_, ?_, ?_, ?_, ?_⟩
  · have hp1 := congrArg (fun x => parikh x.yield) (ch.plug_eq i)
    have hp2 := congrArg (fun x => parikh x.yield) hmid_plug
    rw [← hp1, Pump.parikh_plug, ← hp2, Pump.parikh_plug, Pump.parikh_plug]
    abel
  · rw [← congrArg ParseTree.nonterminals (ch.plug_eq i),
      Pump.nonterminals_plug, Pump.nonterminals_plug, hsub_nt_eq]
  · refine fun x hx => hsub_subset i ?_
    rw [← congrArg ParseTree.nonterminals hmid_plug, Pump.nonterminals_plug]
    exact Finset.mem_union_left _ hx
  · calc mid.height ≤ (ch.sub i).height := by
          rw [← congrArg ParseTree.height hmid_plug]
          exact mid.height_le_plug subJ
      _ ≤ t.height := by
          rw [← congrArg ParseTree.height (ch.plug_eq i)]
          exact (ch.ctx i).le_height_plug (ch.sub i)
      _ = K * K + 1 := hh
  · have hs1 := congrArg ParseTree.size (ch.plug_eq i)
    have hs2 := congrArg ParseTree.size hmid_plug
    rw [Pump.size_plug, ← hs1, Pump.size_plug, ← hs2, Pump.size_plug]
    omega

mutual

/-- Bottom-up pump extraction for any tree of height strictly exceeding `K * K`. -/
private theorem ParseTree.extract_pump_of_height_gt [DecidableEq α] [DecidableEq g.NT] {K : ℕ} :
    {s : Symbol α g.NT} → (t : ParseTree g s) →
      t.nonterminals.card ≤ K → K * K < t.height →
      ∃ (B : g.NT) (p : Pump g B B) (t' : ParseTree g s),
        parikh t.yield = parikh t'.yield + p.parikh ∧
        t'.nonterminals = t.nonterminals ∧
        p.nonterminals ⊆ t.nonterminals ∧
        p.height ≤ K * K + 1 ∧
        t'.size < t.size
  | _, .terminal _, _, h => by simp [ParseTree.height] at h
  | _, .node r hr cs, hK, h => by
    by_cases hcs : K * K < cs.height
    · have hcsK : cs.nonterminals.card ≤ K :=
        (Finset.card_le_card (Finset.subset_insert r.input cs.nonterminals)).trans hK
      obtain ⟨B, p, cs', hy, hnt, hsub, hph, hsz⟩ := cs.extract_pump_of_height_gt hcsK hcs
      refine ⟨B, p, .node r hr cs', hy, ?_, ?_, hph, ?_⟩
      · simp [ParseTree.nonterminals, hnt]
      · exact hsub.trans (Finset.subset_insert r.input cs.nonterminals)
      · simp only [ParseTree.size]
        omega
    · have heq : (ParseTree.node r hr cs).height = K * K + 1 := by
        simp only [ParseTree.height] at h ⊢
        omega
      exact extract_pump_of_height_eq (.node r hr cs) hK heq

private theorem ParseForest.extract_pump_of_height_gt [DecidableEq α] [DecidableEq g.NT] {K : ℕ} :
    {ss : List (Symbol α g.NT)} → (fs : ParseForest g ss) →
      fs.nonterminals.card ≤ K → K * K < fs.height →
      ∃ (B : g.NT) (p : Pump g B B) (fs' : ParseForest g ss),
        parikh fs.yield = parikh fs'.yield + p.parikh ∧
        fs'.nonterminals = fs.nonterminals ∧
        p.nonterminals ⊆ fs.nonterminals ∧
        p.height ≤ K * K + 1 ∧
        fs'.size < fs.size
  | _, .nil, _, h => by simp [ParseForest.height] at h
  | _, .cons t ts, hK, h => by
    by_cases ht : K * K < t.height
    · have htK : t.nonterminals.card ≤ K :=
        (Finset.card_le_card Finset.subset_union_left).trans hK
      obtain ⟨B, p, t', hy, hnt, hsub, hph, hsz⟩ := t.extract_pump_of_height_gt htK ht
      refine ⟨B, p, .cons t' ts, ?_, ?_, hsub.trans Finset.subset_union_left, hph, ?_⟩
      · simp only [ParseForest.yield, parikh_append, hy]
        abel
      · simp [ParseForest.nonterminals, hnt]
      · simp only [ParseForest.size]
        omega
    · have hts : K * K < ts.height := by
        simp only [ParseForest.height] at h
        omega
      have htsK : ts.nonterminals.card ≤ K :=
        (Finset.card_le_card Finset.subset_union_right).trans hK
      obtain ⟨B, p, ts', hy, hnt, hsub, hph, hsz⟩ := ts.extract_pump_of_height_gt htsK hts
      refine ⟨B, p, .cons t ts', ?_, ?_, hsub.trans Finset.subset_union_right, hph, ?_⟩
      · simp only [ParseForest.yield, parikh_append, hy]
        abel
      · simp [ParseForest.nonterminals, hnt]
      · simp only [ParseForest.size]
        omega

end

/-! ### Finiteness of Parikh vectors of bounded-height trees and pumps -/

private def treeParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (s : Symbol α g.NT) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ t : ParseTree g s, t.height ≤ H ∧ parikh t.yield = v}

private def forestParikhs [DecidableEq α] (g : ContextFreeGrammar α)
    (ss : List (Symbol α g.NT)) (H : ℕ) : Set (α → ℕ) :=
  {v | ∃ fs : ParseForest g ss, fs.height ≤ H ∧ parikh fs.yield = v}

private theorem finite_forestParikhs_of_tree [DecidableEq α] {H : ℕ}
    (ht : ∀ s : Symbol α g.NT, (treeParikhs g s H).Finite) :
    ∀ ss : List (Symbol α g.NT), (forestParikhs g ss H).Finite
  | [] => by
    refine (finite_singleton (0 : α → ℕ)).subset ?_
    rintro v ⟨fs, -, rfl⟩
    cases fs
    simp [ParseForest.yield]
  | s :: ss => by
    have hfin := (ht s).image2 (· + ·) (finite_forestParikhs_of_tree ht ss)
    refine hfin.subset ?_
    rintro v ⟨fs, hh, rfl⟩
    cases fs with
    | cons t ts =>
      simp only [ParseForest.height, max_le_iff] at hh
      exact ⟨parikh t.yield, ⟨t, hh.1, rfl⟩, parikh ts.yield, ⟨ts, hh.2, rfl⟩,
        (parikh_append _ _).symm⟩

private theorem finite_treeParikhs [DecidableEq α] (H : ℕ) :
    ∀ s : Symbol α g.NT, (treeParikhs g s H).Finite := by
  induction H with
  | zero =>
    intro s
    cases s with
    | terminal a =>
      refine (finite_singleton (parikh [a])).subset ?_
      rintro v ⟨t, -, rfl⟩
      cases t
      exact rfl
    | nonterminal A =>
      refine finite_empty.subset ?_
      rintro v ⟨t, hh, -⟩
      cases t
      simp [ParseTree.height] at hh
  | succ H ih =>
    intro s
    cases s with
    | terminal a =>
      refine (finite_singleton (parikh [a])).subset ?_
      rintro v ⟨t, -, rfl⟩
      cases t
      exact rfl
    | nonterminal A =>
      have hfin : (⋃ r ∈ g.rules, forestParikhs g r.output H).Finite :=
        g.rules.finite_toSet.biUnion fun r _ => finite_forestParikhs_of_tree ih r.output
      refine hfin.subset ?_
      rintro v ⟨t, hh, rfl⟩
      cases t with
      | node r hr cs =>
        simp only [ParseTree.height] at hh
        exact mem_biUnion hr ⟨cs, by omega, rfl⟩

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
        Set.image2 (· + ·)
          (Set.image2 (· + ·)
            (forestParikhs g (r.output.take i) H)
            (pumpParikhs g B C H))
          (forestParikhs g (r.output.drop (i + 1)) H)
    have hstepFin (r : ContextFreeRule α g.NT) (i : Fin r.output.length) :
        (stepSet r i).Finite := by
      dsimp only [stepSet]
      cases r.output[i] with
      | terminal _ => exact finite_empty
      | nonterminal C =>
        exact ((finite_forestParikhs_of_tree (finite_treeParikhs H) _).image2 _
          (ih C)).image2 _ (finite_forestParikhs_of_tree (finite_treeParikhs H) _)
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
      exact ⟨parikh before.yield + mid.parikh,
        ⟨parikh before.yield, ⟨before, by omega, rfl⟩,
          mid.parikh, ⟨mid, by omega, rfl⟩, rfl⟩,
        parikh after.yield, ⟨after, by omega, rfl⟩, rfl⟩

/-! ### Stratum decomposition for a fixed nonterminal set `U` -/

private theorem isSemilinearSet_stratum [DecidableEq α] [DecidableEq g.NT]
    (U : Finset g.NT) :
    IsSemilinearSet
      {v : α → ℕ | ∃ t : ParseTree g (.nonterminal g.initial),
        t.nonterminals = U ∧ parikh t.yield = v} := by
  let K := U.card
  let H := K * K
  let base : Set (α → ℕ) :=
    {v | ∃ t : ParseTree g (.nonterminal g.initial),
      t.nonterminals = U ∧ t.height ≤ H ∧ parikh t.yield = v}
  let periods : Set (α → ℕ) :=
    {v | ∃ A ∈ U, ∃ p : Pump g A A,
      p.nonterminals ⊆ U ∧ p.height ≤ H + 1 ∧ p.parikh = v}
  have hbase_fin : base.Finite :=
    (finite_treeParikhs H (.nonterminal g.initial)).subset fun _ ⟨t, _, hh, hv⟩ => ⟨t, hh, hv⟩
  have hper_fin : periods.Finite :=
    (U.finite_toSet.biUnion fun A _ => finite_pumpParikhs A (H + 1) A).subset
      fun _ ⟨A, hA, p, _, hh, hp⟩ => mem_biUnion hA ⟨p, hh, hp⟩
  have heq :
      {v : α → ℕ | ∃ t : ParseTree g (.nonterminal g.initial),
        t.nonterminals = U ∧ parikh t.yield = v} =
      ⋃ b ∈ base, b +ᵥ (AddSubmonoid.closure periods : Set (α → ℕ)) := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨t, hU, rfl⟩
      induction hn : t.size using Nat.strong_induction_on generalizing t with
      | _ n ih =>
        by_cases hh : t.height ≤ H
        · exact ⟨parikh t.yield, ⟨t, hU, hh, rfl⟩, 0, zero_mem _, add_zero _⟩
        · have hK : t.nonterminals.card ≤ K := by simp [K, hU]
          obtain ⟨B, p, t', hy, hnt, hsub, hph, hsz⟩ :=
            t.extract_pump_of_height_gt hK (Nat.lt_of_not_ge hh)
          obtain ⟨b, hb, q, hq, hbq⟩ := ih t'.size (hn ▸ hsz) t' (hnt.trans hU) rfl
          have hp_mem : p.parikh ∈ periods :=
            ⟨B, hU ▸ hsub p.root_mem_nonterminals, p, hU ▸ hsub, hph, rfl⟩
          refine ⟨b, hb, q + p.parikh, add_mem hq (AddSubmonoid.subset_closure hp_mem), ?_⟩
          rw [hy, ← hbq, add_assoc]
    · rintro ⟨b, ⟨t₀, ht₀U, -, rfl⟩, q, hq, rfl⟩
      suffices ∀ t : ParseTree g (.nonterminal g.initial), t.nonterminals = U →
          ∃ t' : ParseTree g (.nonterminal g.initial),
            t'.nonterminals = U ∧ parikh t'.yield = parikh t.yield + q from
        this t₀ ht₀U
      induction hq using AddSubmonoid.closure_induction with
      | mem w hw =>
        intro t ht
        obtain ⟨A, hA, p, hpU, -, rfl⟩ := hw
        obtain ⟨t', hy, hnt⟩ := t.insert_pump p (ht.symm ▸ hA)
        exact ⟨t', by rw [hnt, ht, Finset.union_eq_left.mpr hpU], hy⟩
      | zero =>
        intro t ht
        exact ⟨t, ht, by simp⟩
      | add x y _ _ ihx ihy =>
        intro t ht
        obtain ⟨t₁, ht₁, hy₁⟩ := ihx t ht
        obtain ⟨t₂, ht₂, hy₂⟩ := ihy t₁ ht₁
        exact ⟨t₂, ht₂, by rw [hy₂, hy₁, add_assoc]⟩
  rw [heq]
  exact IsSemilinearSet.biUnion hbase_fin fun b _ =>
    IsLinearSet.isSemilinearSet ⟨b, periods, hper_fin, rfl⟩

end ParseTreeDefs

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
          {v : α → ℕ | ∃ t : ParseTree g (.nonterminal g.initial),
            t.nonterminals = U ∧ parikh t.yield = v} := by
    ext v
    simp only [mem_iUnion, Finset.mem_powerset, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := (mem_language_iff_exists_tree w).mp hw
      exact ⟨t.nonterminals, t.nonterminals_subset_inputs, t, rfl, rfl⟩
    · rintro ⟨U, -, t, -, rfl⟩
      exact ⟨t.yield, (mem_language_iff_exists_tree t.yield).mpr ⟨t, rfl⟩, rfl⟩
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
  refine ⟨IsContextFree.isSemilinearSet_parikh ⟨g, rfl⟩,
    IsContextFree.exists_isRegular_parikh_eq ⟨g, rfl⟩, ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    refine Or.inr ⟨⟨(), [.terminal 0, .nonterminal (), .terminal 1]⟩, by simp [g], rfl, ?_⟩
    have hnil : g.Derives [.nonterminal ()] ([] : List (Symbol ℕ Unit)) :=
      ContextFreeGrammar.derives_nonterminal_iff.mpr
        (.inr ⟨⟨(), []⟩, by simp [g], rfl, .refl _⟩)
    simpa using (hnil.append_left [.terminal 0]).append_right [.terminal 1]
  · rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    exact Or.inr ⟨⟨(), []⟩, by simp [g], rfl, .refl _⟩

end Examples

end Cslib.Language
