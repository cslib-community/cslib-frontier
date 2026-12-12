/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.PhraseStructure.Basic
public import Mathlib.Computability.RE
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Workspace and decidability of context-sensitive membership

Formalizes workspace-bounded derivations and the decidability of the membership problem for
monotonous and context-sensitive grammars [MateescuSalomaa1997]:

* Workspace-bounded derivations (`DerivesWithinWorkspace`), where every intermediate sentential
  form along a derivation has length at most `b`.
* Computable decidability of membership for monotonous and context-sensitive grammars
  (`IsMonotonous.decidableMemLanguage`).
* Primitive recursiveness and computability of every monotonous and context-sensitive language
  over a `Primcodable` alphabet (`Language.IsMonotonous.primrecPred`,
  `Language.IsContextSensitive.computablePred`).

For a monotonous grammar `G` and nonempty word `w`, every derivation of `w` stays inside the finite
set of sentential forms of length at most `w.length` over `G.usedNonterminals` and
`G.usedTerminals`. Thus shortest derivations are loop-free and bounded in length by the cardinality
of that finite space, giving both an explicit computable decision procedure (`DecidablePred`) and a
primitive-recursive membership predicate (`PrimrecPred`, hence `ComputablePred`).

## Main definitions

* `Cslib.Language.PhraseStructureGrammar.DerivesWithinWorkspace`: derivability keeping all
  intermediate sentential forms within length bound `b`.

## Main results

* `Cslib.Language.PhraseStructureGrammar.derives_iff_derivesWithinWorkspace_of_length_le`: in a
  length-nondecreasing grammar, every derivation of `v` uses workspace at most `v.length`.
* `Cslib.Language.PhraseStructureGrammar.IsMonotonous.decidableMemLanguage`: computable
  decidability of membership for monotonous and context-sensitive grammars.
* `Language.IsMonotonous.primrecPred`, `Language.IsContextSensitive.computablePred`: every
  monotonous / context-sensitive language is primitive recursive and hence recursive.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
-/

public section

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation

variable {T : Type*}

/-! ### Workspace-bounded derivations -/

/-- A derivation `u ⇒* v` whose intermediate sentential forms all have length at most `b`
[MateescuSalomaa1997]. -/
inductive DerivesWithinWorkspace (G : PhraseStructureGrammar T) (b : ℕ) :
    List (Symbol T G.NT) → List (Symbol T G.NT) → Prop
  | refl {u : List (Symbol T G.NT)} (hu : u.length ≤ b) : DerivesWithinWorkspace G b u u
  | tail {u v w : List (Symbol T G.NT)} (h : DerivesWithinWorkspace G b u v)
      (hstep : G.Produces v w) (hw : w.length ≤ b) : DerivesWithinWorkspace G b u w

theorem DerivesWithinWorkspace.derives {G : PhraseStructureGrammar T} {b : ℕ}
    {u v : List (Symbol T G.NT)} (h : G.DerivesWithinWorkspace b u v) : G.Derives u v := by
  induction h with
  | refl _ => exact .refl
  | tail _ hstep _ ih => exact ih.tail hstep

theorem DerivesWithinWorkspace.length_right {G : PhraseStructureGrammar T} {b : ℕ}
    {u v : List (Symbol T G.NT)} (h : G.DerivesWithinWorkspace b u v) : v.length ≤ b := by
  cases h with
  | refl hu => exact hu
  | tail _ _ hw => exact hw

/-- In a length-nondecreasing grammar, every derivation `u ⇒* v` has workspace at most
`v.length`. -/
theorem derives_iff_derivesWithinWorkspace_of_length_le {G : PhraseStructureGrammar T}
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) {u v : List (Symbol T G.NT)} :
    G.Derives u v ↔ G.DerivesWithinWorkspace v.length u v := by
  refine ⟨fun h => ?_, DerivesWithinWorkspace.derives⟩
  have hstep_le : ∀ {x y}, G.Produces x y → x.length ≤ y.length := by
    rintro x y ⟨p, d, s, hd, rfl, rfl⟩
    have := hlen d hd
    simp only [List.length_append]
    omega
  suffices ∀ {x y}, G.Derives x y → ∀ b, y.length ≤ b → G.DerivesWithinWorkspace b x y from
    this h v.length (le_refl _)
  intro x y hxy
  induction hxy with
  | refl =>
    intro b hb
    exact .refl hb
  | tail _ hstep ih =>
    intro b hb
    exact (ih b ((hstep_le hstep).trans hb)).tail hstep hb

/-! ### Empty-word characterization and loop-free step bound -/

theorem IsMonotonous.mem_language_nil_iff {G : PhraseStructureGrammar T} (h : G.IsMonotonous) :
    [] ∈ G.language ↔ ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules := by
  constructor
  · intro hmem
    by_contra hno
    have hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length := fun d hd =>
      (h.1 d hd).resolve_right fun h0 => hno (h0 ▸ hd)
    exact G.nil_notMem_language_of_length_le hlen hmem
  · intro hnil
    exact ReflTransGen.single ⟨[], _, [], hnil, rfl, rfl⟩

/-- Finite set of symbols that can occur in derivations of `G`. -/
private def activeSymbolsFinset [DecidableEq T] (G : PhraseStructureGrammar T) [DecidableEq G.NT] :
    Finset (Symbol T G.NT) :=
  G.usedNonterminals.image Symbol.nonterminal ∪ G.usedTerminals.image Symbol.terminal

private theorem card_activeSymbolsFinset_le [DecidableEq T] (G : PhraseStructureGrammar T)
    [DecidableEq G.NT] :
    (activeSymbolsFinset G).card ≤ G.usedNonterminals.card + G.usedTerminals.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem mem_activeSymbolsFinset_of_derives [DecidableEq T] (G : PhraseStructureGrammar T)
    [DecidableEq G.NT] {u : List (Symbol T G.NT)}
    (h : G.Derives [Symbol.nonterminal G.initial] u) :
    ∀ s ∈ u, s ∈ activeSymbolsFinset G := by
  intro s hs
  cases s with
  | nonterminal n =>
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (G.derives_usedNonterminals h n hs))
  | terminal a =>
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (G.derives_usedTerminals h a hs))

/-- Computable one-step length-bounded successor set for a finite rule set. -/
private def boundedSteps {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (u : List α) : Finset (List α) :=
  (Finset.range (u.length + 1)).biUnion fun i =>
    rules.biUnion fun d =>
      let v := u.take i ++ d.bottom ++ (u.drop i).drop d.top.length
      if d.top <+: u.drop i ∧ v.length ≤ bound then {v} else ∅

private theorem mem_boundedSteps {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (u v : List α) :
    v ∈ boundedSteps rules bound u ↔ Rewrites (· ∈ rules) u v ∧ v.length ≤ bound := by
  simp only [boundedSteps, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, -, d, hd, hv⟩
    split_ifs at hv with hcond
    · obtain rfl := Finset.mem_singleton.mp hv
      refine ⟨⟨u.take i, d, (u.drop i).drop d.top.length, hd, ?_, rfl⟩, hcond.2⟩
      obtain ⟨s', hs'⟩ := hcond.1
      have hdrop : (u.drop i).drop d.top.length = s' := by rw [← hs', List.drop_left]
      rw [hdrop, List.append_assoc, hs', List.take_append_drop]
    · cases Finset.notMem_empty _ hv
  · rintro ⟨⟨p, d, s, hd, rfl, rfl⟩, hlen⟩
    refine ⟨p.length, by simp, d, hd, ?_⟩
    have htake : (p ++ d.top ++ s).take p.length = p := by rw [List.append_assoc, List.take_left]
    have hdrop : (p ++ d.top ++ s).drop p.length = d.top ++ s := by
      rw [List.append_assoc, List.drop_left]
    have hpref : d.top <+: (p ++ d.top ++ s).drop p.length := by
      rw [hdrop]
      exact ⟨s, rfl⟩
    have hrest : ((p ++ d.top ++ s).drop p.length).drop d.top.length = s := by
      rw [hdrop, List.drop_left]
    simp only [hpref, htake, hrest, hlen, and_self, ↓reduceIte, Finset.mem_singleton]

/-- Iterate bounded successor expansion `k` times. -/
private def reachableLayer {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (start : List α) : ℕ → Finset (List α)
  | 0 => {start}
  | k + 1 =>
    let prev := reachableLayer rules bound start k
    prev ∪ prev.biUnion (boundedSteps rules bound)

private theorem mem_reachableLayer_iff {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (start : List α) (k : ℕ) (v : List α) :
    v ∈ reachableLayer rules bound start k ↔
      ∃ m ≤ k,
        RelatesInSteps (fun x y => Rewrites (· ∈ rules) x y ∧ y.length ≤ bound) start v m := by
  induction k generalizing v with
  | zero =>
    simp only [reachableLayer, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_refl 0, .refl _⟩
    · rintro ⟨m, hm, hrel⟩
      obtain rfl := Nat.eq_zero_of_le_zero hm
      cases hrel
      rfl
  | succ k ih =>
    simp only [reachableLayer, Finset.mem_union, Finset.mem_biUnion, ih, mem_boundedSteps]
    constructor
    · rintro (⟨m, hm, hrel⟩ | ⟨u, ⟨m, hm, hrel⟩, hstep, hlen⟩)
      · exact ⟨m, Nat.le_succ_of_le hm, hrel⟩
      · exact ⟨m + 1, Nat.succ_le_succ hm, hrel.tail _ _ _ _ ⟨hstep, hlen⟩⟩
    · rintro ⟨m, hm, hrel⟩
      cases m with
      | zero =>
        cases hrel
        exact .inl ⟨0, Nat.zero_le k, .refl _⟩
      | succ m' =>
        obtain ⟨u, hprev, hstep⟩ := hrel.succ
        exact .inr ⟨u, ⟨m', Nat.le_of_succ_le_succ hm, hprev⟩, hstep⟩

private theorem relatesInSteps_mono {α : Type*} {r s : α → α → Prop} (hrs : ∀ a b, r a b → s a b)
    {u v : α} {k : ℕ} (h : RelatesInSteps r u v k) : RelatesInSteps s u v k := by
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hst ih => exact ih.tail _ _ _ _ (hrs _ _ hst)

/-- Pigeonhole loop elimination: any derivation staying inside a finite set `S` can be shortened to
at most `S.card` steps. -/
private theorem exists_relatesInSteps_le_card {α : Type*} {r : α → α → Prop} {S : Finset α}
    {u v : α} {k : ℕ} (h : RelatesInSteps (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) u v k) :
    ∃ m ≤ S.card, RelatesInSteps (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) u v m := by
  induction k using Nat.strong_induction_on generalizing u v with
  | _ k ih =>
  by_cases hle : k ≤ S.card
  · exact ⟨k, hle, h⟩
  · have hex_seq : ∀ {n : ℕ} {a b : α},
        RelatesInSteps (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) a b n →
        ∃ f : Fin (n + 1) → α, f 0 = a ∧ f ⟨n, Nat.lt_succ_self n⟩ = b ∧
          (∀ i : Fin n, r (f i.castSucc) (f i.succ) ∧ f i.castSucc ∈ S ∧ f i.succ ∈ S) := by
      intro n
      induction n with
      | zero =>
        intro a b hab
        cases hab
        exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
      | succ n ihn =>
        intro a b hab
        obtain ⟨c, hprev, hstep⟩ := hab.succ
        obtain ⟨f, hf0, hfn, hfstep⟩ := ihn hprev
        refine ⟨Fin.snoc (α := fun _ => α) f b, ?_,
          show Fin.snoc (α := fun _ => α) f b (Fin.last (n + 1)) = b from
            Fin.snoc_last (α := fun _ => α) b f, fun i => ?_⟩
        · change Fin.snoc (α := fun _ => α) f b (0 : Fin (n + 1)).castSucc = a
          rw [Fin.snoc_castSucc, hf0]
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
            exact hfn.symm ▸ hstep
          · rw [Fin.snoc_castSucc, show j.castSucc.succ = j.succ.castSucc from rfl,
              Fin.snoc_castSucc]
            exact hfstep j
    obtain ⟨f, hf0, hfk, hfstep⟩ := hex_seq h
    have hfS : ∀ i : Fin (k + 1), f i ∈ S := fun i => by
      refine Fin.lastCases ?_ (fun j => (hfstep j).2.1) i
      convert (hfstep ⟨k - 1, by omega⟩).2.2 using 2
      ext
      simp only [Fin.val_last, Fin.val_succ]
      omega
    have hcard : Fintype.card S < Fintype.card (Fin (k + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨i, j, hne, hgeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i => (⟨f i, hfS i⟩ : S)) hcard
    have hfeq : f i = f j := congrArg Subtype.val hgeq
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hgeq.symm hfeq.symm (by have := Fin.val_ne_of_ne hne; omega)
    have hseg : ∀ (a d : ℕ) (hd : a + d ≤ k),
        RelatesInSteps (fun x y => r x y ∧ x ∈ S ∧ y ∈ S)
          (f ⟨a, by omega⟩) (f ⟨a + d, by omega⟩) d := by
      intro a d
      induction d with
      | zero =>
        intro _
        exact .refl _
      | succ d ihd =>
        intro hd
        exact (ihd (by omega)).tail _ _ _ _ (hfstep ⟨a + d, by omega⟩)
    have h1 : RelatesInSteps (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) u (f i) i.val := by
      simpa only [Nat.zero_add, show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hf0,
        show (⟨i.val, by omega⟩ : Fin (k + 1)) = i from rfl] using hseg 0 i.val (by omega)
    have h2 : RelatesInSteps (fun x y => r x y ∧ x ∈ S ∧ y ∈ S) (f i) v (k - j.val) := by
      simpa only [show j.val + (k - j.val) = k by omega,
        show (⟨j.val, by omega⟩ : Fin (k + 1)) = j from rfl, ← hfeq, hfk] using
        hseg j.val (k - j.val) (by omega)
    exact ih (i.val + (k - j.val)) (by omega) (h1.trans h2)

/-- Explicit finite set of words over a finite alphabet `A` of length at most `n`. -/
private def wordsUpTo {α : Type*} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => wordsUpTo A n ∪ A.biUnion fun a => (wordsUpTo A n).image (a :: ·)

private theorem mem_wordsUpTo {α : Type*} [DecidableEq α] {A : Finset α} {n : ℕ} {w : List α} :
    w ∈ wordsUpTo A n ↔ w.length ≤ n ∧ ∀ x ∈ w, x ∈ A := by
  induction n generalizing w with
  | zero =>
    simp only [wordsUpTo, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun _ hx => by simp [h] at hx⟩, fun h => h.1⟩
  | succ n ih =>
    simp only [wordsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro (⟨hl, hA⟩ | ⟨a, ha, u, ⟨hl, hA⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hl, hA⟩
      · exact ⟨by simpa using Nat.succ_le_succ hl, fun x hx =>
          (List.mem_cons.mp hx).elim (· ▸ ha) (hA x)⟩
    · rintro ⟨hl, hA⟩
      cases w with
      | nil => exact .inl ⟨Nat.zero_le n, fun _ h => absurd h List.not_mem_nil⟩
      | cons a u =>
        exact .inr ⟨a, hA a List.mem_cons_self, u,
          ⟨by simp at hl; omega, fun x hx => hA x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private theorem card_wordsUpTo_le {α : Type*} [DecidableEq α] (A : Finset α) (n : ℕ) :
    (wordsUpTo A n).card ≤ (A.card + 1) ^ n := by
  induction n with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    have hbi : ∀ S : Finset α,
        (S.biUnion fun a => (wordsUpTo A n).image (a :: ·)).card ≤
          S.card * (wordsUpTo A n).card := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
        exact (Finset.card_union_le ((wordsUpTo A n).image (a :: ·)) _).trans
          (Nat.add_le_add Finset.card_image_le ih)
    calc (wordsUpTo A (n + 1)).card
        ≤ (wordsUpTo A n).card + (A.biUnion fun a => (wordsUpTo A n).image (a :: ·)).card :=
          Finset.card_union_le _ _
      _ ≤ (wordsUpTo A n).card + A.card * (wordsUpTo A n).card := Nat.add_le_add_left (hbi A) _
      _ = (A.card + 1) * (wordsUpTo A n).card := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ (A.card + 1) * (A.card + 1) ^ n := Nat.mul_le_mul_left _ ih
      _ = (A.card + 1) ^ (n + 1) := by rw [pow_succ']

/-- Non-erasing rule set of a monotonous grammar (computable when equality is decidable). -/
private def nonErasingRules [DecidableEq T] (G : PhraseStructureGrammar T) [DecidableEq G.NT] :
    Finset (Domino (Symbol T G.NT)) :=
  G.rules.erase ⟨[Symbol.nonterminal G.initial], []⟩

private theorem mem_language_iff_mem_reachableLayer [DecidableEq T]
    {G : PhraseStructureGrammar T} [DecidableEq G.NT]
    (hmono : G.IsMonotonous) {w : List T} (hw : w ≠ []) :
    w ∈ G.language ↔
      w.map Symbol.terminal ∈
        reachableLayer (nonErasingRules G) w.length [Symbol.nonterminal G.initial]
          ((G.usedNonterminals.card + G.usedTerminals.card + 1) ^ w.length) := by
  have hwithout : G.withoutNil.rules = nonErasingRules G := by
    ext d
    simp [nonErasingRules, and_comm]
  have hlang_eq : w ∈ G.language ↔ G.withoutNil.Derives [Symbol.nonterminal G.initial]
      (w.map Symbol.terminal) := by
    have h : w ∈ G.withoutNil.language ↔ w ∈ G.language ∧ w ≠ [] :=
      Set.ext_iff.mp (language_withoutNil hmono) w
    exact ⟨fun hm => h.mpr ⟨hm, hw⟩, fun hm => (h.mp hm).1⟩
  rw [hlang_eq, mem_reachableLayer_iff]
  change ReflTransGen (Rewrites (· ∈ G.withoutNil.rules))
      [Symbol.nonterminal G.initial] (w.map Symbol.terminal) ↔ _
  rw [hwithout]
  constructor
  · intro hder
    have hder' : G.withoutNil.Derives [Symbol.nonterminal G.initial] (w.map Symbol.terminal) := by
      change ReflTransGen (Rewrites (· ∈ G.withoutNil.rules)) _ _
      rwa [hwithout]
    have hws := (derives_iff_derivesWithinWorkspace_of_length_le
      (withoutNil_length_le hmono)).mp hder'
    rw [List.length_map] at hws
    let A := activeSymbolsFinset G
    let S := wordsUpTo A w.length
    have hrel_S : ∀ {v}, G.withoutNil.DerivesWithinWorkspace w.length
        [Symbol.nonterminal G.initial] v →
        ∃ k, RelatesInSteps (fun x y => Rewrites (· ∈ nonErasingRules G) x y ∧ x ∈ S ∧ y ∈ S)
          [Symbol.nonterminal G.initial] v k := by
      intro v hv
      have hmemS : ∀ {z}, G.withoutNil.Derives [Symbol.nonterminal G.initial] z →
          z.length ≤ w.length → z ∈ S := fun hdz hz =>
        mem_wordsUpTo.mpr ⟨hz, mem_activeSymbolsFinset_of_derives G
          (reflTransGen_rewrites_mono (fun d hd => (G.mem_withoutNil_rules.mp hd).1) hdz)⟩
      induction hv with
      | refl _ => exact ⟨0, .refl _⟩
      | @tail x y hprev hstep hy ih =>
        obtain ⟨k, hk⟩ := ih
        have hstep' : Rewrites (· ∈ nonErasingRules G) x y := by
          change Rewrites (· ∈ G.withoutNil.rules) x y at hstep
          rwa [← hwithout]
        exact ⟨k + 1, hk.tail _ _ _ _
          ⟨hstep', hmemS hprev.derives hprev.length_right, hmemS (hprev.derives.tail hstep) hy⟩⟩
    obtain ⟨k, hk⟩ := hrel_S hws
    obtain ⟨m, hm, hshort⟩ := exists_relatesInSteps_le_card hk
    have hcard_le : S.card ≤ (G.usedNonterminals.card + G.usedTerminals.card + 1) ^ w.length :=
      (card_wordsUpTo_le A w.length).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right (card_activeSymbolsFinset_le G) 1) _)
    exact ⟨m, hm.trans hcard_le,
      relatesInSteps_mono (fun _ _ h => ⟨h.1, (mem_wordsUpTo.mp h.2.2).1⟩) hshort⟩
  · rintro ⟨m, _, hrel⟩
    exact (relatesInSteps_mono (fun _ _ h => h.1) hrel).reflTransGen

/-- **Decidability of context-sensitive membership** [MateescuSalomaa1997]: given any monotonous
(in particular, context-sensitive) grammar `G` with decidable symbol equality, membership
`w ∈ G.language` is computably decidable. -/
@[instance_reducible]
def IsMonotonous.decidableMemLanguage [DecidableEq T] {G : PhraseStructureGrammar T}
    [DecidableEq G.NT] (hmono : G.IsMonotonous) :
    DecidablePred (· ∈ G.language) := fun w =>
  if hw : w = [] then
    decidable_of_iff (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules) (by
      subst hw
      exact hmono.mem_language_nil_iff.symm)
  else
    decidable_of_iff
      (w.map Symbol.terminal ∈
        reachableLayer (nonErasingRules G) w.length [Symbol.nonterminal G.initial]
          ((G.usedNonterminals.card + G.usedTerminals.card + 1) ^ w.length))
      (mem_language_iff_mem_reachableLayer hmono hw).symm

/-! ### Every context-sensitive language is primitive recursive and computable -/

/-- List-based one-step length-bounded successor list, used to witness primitive recursiveness. -/
private def boundedStepsList {α : Type*} [DecidableEq α]
    (rules : List (Domino α)) (bound : ℕ) (u : List α) : List (List α) :=
  (List.range (u.length + 1)).flatMap fun i =>
    rules.filterMap fun d =>
      let rest := u.drop i
      if d.top <+: rest then
        let v := u.take i ++ d.bottom ++ rest.drop d.top.length
        if v.length ≤ bound then some v else none
      else none

private theorem mem_boundedStepsList {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (u v : List α) :
    v ∈ boundedStepsList rules.toList bound u ↔ v ∈ boundedSteps rules bound u := by
  simp only [boundedStepsList, boundedSteps, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, d, hd, hsome⟩
    split_ifs at hsome with h1 h2
    · obtain rfl := Option.some.inj hsome
      exact ⟨i, hi, d, hd, by simp only [h1, h2, and_self, ↓reduceIte, Finset.mem_singleton]⟩
  · rintro ⟨i, hi, d, hd, hv⟩
    split_ifs at hv with hcond
    · obtain rfl := Finset.mem_singleton.mp hv
      exact ⟨i, hi, d, hd, by simp only [hcond.1, hcond.2, ↓reduceIte]⟩
    · cases Finset.notMem_empty _ hv

private def reachableRaw {α : Type*} [DecidableEq α]
    (rules : List (Domino α)) (bound : ℕ) (start : List α) : ℕ → List (List α)
  | 0 => [start]
  | k + 1 =>
    let prev := reachableRaw rules bound start k
    prev ++ prev.flatMap (boundedStepsList rules bound)

private theorem mem_reachableRaw_iff {α : Type*} [DecidableEq α]
    (rules : Finset (Domino α)) (bound : ℕ) (start : List α) (k : ℕ) (v : List α) :
    v ∈ reachableRaw rules.toList bound start k ↔ v ∈ reachableLayer rules bound start k := by
  induction k generalizing v with
  | zero => simp [reachableRaw, reachableLayer]
  | succ k ih =>
    simp only [reachableRaw, reachableLayer, List.mem_append, List.mem_flatMap, Finset.mem_union,
      Finset.mem_biUnion, ih, mem_boundedStepsList]

private theorem primrec_boundedStepsList {α : Type*} [Primcodable α] [DecidableEq α]
    (rules : List (Domino α)) : Primrec₂ (boundedStepsList rules) := by
  have hpref : Primrec₂ (fun a b : List α => decide (a <+: b)) :=
    ((Primrec.eq.comp
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
      Primrec.fst).decide.to₂).of_eq fun a b => by
        simp only [decide_eq_decide]
        exact ⟨fun h => ⟨b.drop a.length, by
            have h' := List.take_append_drop a.length b
            rwa [h] at h'⟩,
          fun ⟨s, hs⟩ => by rw [← hs, List.take_left]⟩
  have hrule : ∀ d : Domino α,
      Primrec fun p : (ℕ × List α) × ℕ =>
        let rest := p.1.2.drop p.2
        if d.top <+: rest then
          let v := p.1.2.take p.2 ++ d.bottom ++ rest.drop d.top.length
          if v.length ≤ p.1.1 then some v else none
        else none := by
    intro d
    let restF : ((ℕ × List α) × ℕ) → List α := fun p => p.1.2.drop p.2
    have hrestF : Primrec restF :=
      Primrec.list_drop.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    let vF : ((ℕ × List α) × ℕ) → List α :=
      fun p => p.1.2.take p.2 ++ d.bottom ++ (restF p).drop d.top.length
    have hvF : Primrec vF :=
      Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
          (Primrec.const d.bottom))
        (Primrec.list_drop.comp (Primrec.const d.top.length) hrestF)
    exact (Primrec.ite
      (Primrec.eq.comp (hpref.comp (Primrec.const d.top) hrestF) (Primrec.const true))
      (Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp hvF)
          (Primrec.fst.comp Primrec.fst))
        (Primrec.option_some.comp hvF) (Primrec.const none))
      (Primrec.const none)).of_eq fun p => by simp [restF, vF]
  have hinner : Primrec fun p : (ℕ × List α) × ℕ =>
      rules.filterMap fun d =>
        let rest := p.1.2.drop p.2
        if d.top <+: rest then
          let v := p.1.2.take p.2 ++ d.bottom ++ rest.drop d.top.length
          if v.length ≤ p.1.1 then some v else none
        else none := by
    induction rules with
    | nil => exact Primrec.const []
    | cons d rs ih =>
      refine (Primrec.option_casesOn (hrule d) ih
        (Primrec.list_cons.comp Primrec.snd (ih.comp Primrec.fst)).to₂).of_eq fun p => ?_
      rw [List.filterMap_cons]
      cases (if d.top <+: p.1.2.drop p.2 then
        let v := p.1.2.take p.2 ++ d.bottom ++ (p.1.2.drop p.2).drop d.top.length
        if v.length ≤ p.1.1 then some v else none else none) <;> rfl
  exact (Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
    hinner.to₂).to₂.of_eq fun _ _ => rfl

end Cslib.Language.PhraseStructureGrammar

namespace Language

open Cslib.Language

variable {T : Type*}

/-- Every monotonous language over a `Primcodable` alphabet is primitive recursive (hence
recursive) [MateescuSalomaa1997]. -/
theorem IsMonotonous.primrecPred [Primcodable T] {L : Language T} (h : L.IsMonotonous) :
    PrimrecPred (· ∈ L) := by
  classical
  obtain ⟨G₀, hmono₀, rfl⟩ := h
  obtain ⟨G, hfin, hlang, hmonoG⟩ := G₀.exists_finiteNT_equiv
  have hmono : G.IsMonotonous := hmonoG hmono₀
  rw [← hlang]
  let _ : Fintype G.NT := Fintype.ofFinite G.NT
  let _ : Primcodable G.NT := Primcodable.ofEquiv _ (Fintype.equivFin G.NT)
  let _ : Primcodable (Symbol T G.NT) := Primcodable.ofEquiv _ Symbol.equivSum
  let rules := (PhraseStructureGrammar.nonErasingRules G).toList
  let start : List (Symbol T G.NT) := [Symbol.nonterminal G.initial]
  let base : ℕ := G.usedNonterminals.card + G.usedTerminals.card + 1
  have hstep : Primrec₂ (PhraseStructureGrammar.boundedStepsList rules) :=
    PhraseStructureGrammar.primrec_boundedStepsList rules
  have hreach : Primrec₂ fun (b k : ℕ) =>
      PhraseStructureGrammar.reachableRaw rules b start k := by
    have hrec := Primrec.nat_rec (Primrec.const (α := ℕ) [start])
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
          (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂
    exact hrec.of_eq fun b k => by
      induction k with
      | zero => rfl
      | succ k ih => simp [PhraseStructureGrammar.reachableRaw, ih]
  have hterm : Primrec (List.map (Symbol.terminal : T → Symbol T G.NT)) :=
    Primrec.list_map Primrec.id
      ((Primrec.of_equiv_symm.comp (Primrec.sumInl.comp Primrec.snd)).of_eq fun _ => rfl)
  have hpow : Primrec fun n : ℕ => base ^ n :=
    (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const base) Primrec.snd).to₂).of_eq
      fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [pow_succ', ih]
  have hmem_bool : Primrec fun w : List T =>
      (PhraseStructureGrammar.reachableRaw rules w.length start (base ^ w.length)).any
        (fun x => decide (x = w.map Symbol.terminal)) :=
    Primrec.list_any
      (hreach.comp Primrec.list_length (hpow.comp Primrec.list_length))
      (Primrec.eq.comp Primrec.snd (hterm.comp Primrec.fst)).decide.to₂
  have hfull_bool : Primrec fun w : List T =>
      if w = [] then decide (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules)
      else (PhraseStructureGrammar.reachableRaw rules w.length start (base ^ w.length)).any
        (fun x => decide (x = w.map Symbol.terminal)) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
      (Primrec.const (decide (⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules)))
      hmem_bool
  exact (Primrec.eq.comp hfull_bool (Primrec.const true)).of_eq fun w => by
    by_cases hw : w = []
    · subst hw
      simp [hmono.mem_language_nil_iff]
    · simp only [hw, ↓reduceIte, List.any_eq_true, decide_eq_true_eq, exists_eq_right]
      rw [PhraseStructureGrammar.mem_reachableRaw_iff]
      exact (PhraseStructureGrammar.mem_language_iff_mem_reachableLayer hmono hw).symm

/-- Every context-sensitive language over a `Primcodable` alphabet is recursive
(`ComputablePred`) [MateescuSalomaa1997]. -/
theorem IsContextSensitive.computablePred [Primcodable T] {L : Language T}
    (h : L.IsContextSensitive) : ComputablePred (· ∈ L) :=
  h.isMonotonous.primrecPred.computablePred

end Language
