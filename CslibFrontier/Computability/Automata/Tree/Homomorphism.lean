/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Tree Homomorphisms, ε-Transitions, and Decision Problems for Tree Automata

This module extends `CslibFrontier.Computability.Automata.Tree.Basic` with three foundational
components of Chapter 1 of the *Handbook of Formal Languages* (Volume 3) [GecsegSteinby1997] and
*Tree Automata Techniques and Applications* [ComonEtAl2008]:

* **Reachable states and decidability** (`TreeAutomaton.reachableStates`,
  `TreeAutomaton.mem_reachableStates_iff`, `TreeAutomaton.nonempty_language_iff`,
  `TreeAutomaton.instDecidableNonemptyLanguage`, `TreeAutomaton.instDecidableLanguageSubset`,
  `TreeAutomaton.instDecidableLanguageEq`): computable fixed-point computation of reachable states
  of a bottom-up `TreeAutomaton`, yielding decidable emptiness, inclusion, and language equivalence
  [ComonEtAl2008, §1.7; GecsegSteinby1997, §5].
* **Bottom-up NFTA with ε-transitions** (`EpsNFTA`, `EpsNFTA.Reaches`, `EpsNFTA.epsClosure`,
  `EpsNFTA.toNFTA`, `isRegular_iff_exists_epsNFTA`): computable ε-closure elimination showing that
  ε-transitions do not increase the expressive power of bottom-up finite tree automata
  [ComonEtAl2008, §1.1; GecsegSteinby1997, §5].
* **Open ranked terms and tree homomorphisms** (`RTreeTerm`, `RTreeTerm.subst`,
  `RTreeTerm.OccursIn`, `RTreeTerm.IsLinear`, `TreeHom`, `TreeHom.apply`, `TreeHom.IsLinear`,
  `TreeHom.ofRelabeling`):
  * **Inverse homomorphism closure** (`TreeAutomaton.preimageHom`, `IsRegular.preimage_treeHom`):
    the preimage of any regular tree language under an arbitrary (possibly non-linear or erasing)
    tree homomorphism is regular [ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997, §7].
  * **Linear homomorphism closure** (`IsRegular.image_treeHom_of_isLinear`): the image of any
    regular tree language under a linear (possibly erasing or variable-only) tree homomorphism is
    regular [ComonEtAl2008, Theorem 1.4.3; GecsegSteinby1997, §7].
  * **Non-closure under non-linear homomorphisms** (`exists_treeHom_isRegular_not_isRegular_image`):
    there exists a non-linear tree homomorphism mapping a regular tree language to a non-regular
    tree language [ComonEtAl2008, §1.4; GecsegSteinby1997, §7].

## Main definitions

* `Cslib.Automata.Tree.TreeAutomaton.reachableStates`: computable finite set of states reachable on
  some ranked tree.
* `Cslib.Automata.Tree.EpsNFTA`, `Cslib.Automata.Tree.EpsNFTA.toNFTA`: bottom-up nondeterministic
  finite tree automata with ε-transitions and computable ε-elimination.
* `Cslib.Automata.Tree.RTreeTerm`, `Cslib.Automata.Tree.RTreeTerm.IsLinear`: open ranked terms with
  variables and syntactic linearity.
* `Cslib.Automata.Tree.TreeHom`, `Cslib.Automata.Tree.TreeHom.apply`,
  `Cslib.Automata.Tree.TreeHom.IsLinear`, `Cslib.Automata.Tree.TreeHom.ofRelabeling`: tree
  homomorphisms between finite ranked alphabets.
* `Cslib.Automata.Tree.TreeAutomaton.preimageHom`: bottom-up automaton recognizing the inverse
  homomorphic image of a deterministic tree automaton.

## Main results

* `Cslib.Automata.Tree.TreeAutomaton.mem_reachableStates_iff`,
  `Cslib.Automata.Tree.TreeAutomaton.nonempty_language_iff`: exact reachability and decidable
  emptiness characterization for bottom-up tree automata [ComonEtAl2008, §1.7].
* `Cslib.Automata.Tree.isRegular_iff_exists_epsNFTA`: equivalence of `EpsNFTA` and `TreeAutomaton`
  recognizability [ComonEtAl2008, §1.1].
* `Cslib.Automata.Tree.IsRegular.preimage_treeHom`: closure of regular tree languages under
  arbitrary inverse tree homomorphisms [ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997, §7].
* `Cslib.Automata.Tree.IsRegular.image_treeHom_of_isLinear`: closure of regular tree languages
  under linear tree homomorphisms [ComonEtAl2008, Theorem 1.4.3; GecsegSteinby1997, §7].
* `Cslib.Automata.Tree.exists_treeHom_isRegular_not_isRegular_image`: regular tree languages are not
  closed under arbitrary non-linear tree homomorphisms [ComonEtAl2008, §1.4;
  GecsegSteinby1997, §7].

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [F. Gécseg, M. Steinby, *Tree Languages*, in *Handbook of Formal Languages, Volume 3: Beyond
  Words*][GecsegSteinby1997]
-/

public section

universe u v w

namespace Cslib.Automata.Tree

/-! ### Finite Monotone Fixed Points -/

section FinsetLfp

private theorem finsetIterate_subset_self {α : Type*}
    (step : Finset α → Finset α) (hinf : ∀ S, S ⊆ step S) (init : Finset α) (k : ℕ) :
    init ⊆ step^[k] init := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' step]
    exact ih.trans (hinf _)

private theorem finsetIterate_fixed {α : Type*} [Fintype α]
    (step : Finset α → Finset α) (hmono : Monotone step) (hinf : ∀ S, S ⊆ step S)
    (init : Finset α) :
    step (step^[Fintype.card α] init) = step^[Fintype.card α] init := by
  have hstep_sub : ∀ k, step^[k] init ⊆ step^[k + 1] init := by
    intro k
    induction k with
    | zero => exact hinf init
    | succ k ih =>
      rw [Function.iterate_succ_apply' step, Function.iterate_succ_apply' step]
      exact hmono ih
  have hstable : ∀ k m, step^[k] init = step^[k + 1] init → k ≤ m →
      step^[m] init = step^[k] init := by
    intro k m hfix hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · rw [Function.iterate_succ_apply' step, ih (Nat.le_of_lt_succ hlt),
          ← Function.iterate_succ_apply' step k init, ← hfix]
  by_contra hne
  have hlt : ∀ k ≤ Fintype.card α, (step^[k] init).card + 1 ≤ (step^[k + 1] init).card := by
    intro k hk
    have hneq : step^[k] init ≠ step^[k + 1] init := by
      intro heq
      have h1 := hstable k (Fintype.card α) heq hk
      have h2 := hstable k (Fintype.card α + 1) heq (Nat.le_succ_of_le hk)
      exact hne (by rw [← Function.iterate_succ_apply' step (Fintype.card α) init, h2, h1])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hstep_sub k, hneq⟩)
  have hcard : ∀ k ≤ Fintype.card α + 1, k ≤ (step^[k] init).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hlt k (Nat.le_of_succ_le_succ hk)
      omega
  have hbound := hcard (Fintype.card α + 1) le_rfl
  have huniv := Finset.card_le_univ (step^[Fintype.card α + 1] init)
  omega

end FinsetLfp

/-! ### Reachable States and Decidable Emptiness, Inclusion, and Equivalence -/

namespace TreeAutomaton

variable {A : RankedAlphabet.{u}}

/-- Computable finite set of states of a bottom-up `TreeAutomaton` reachable on at least one ranked
tree, computed by iterating the one-step bottom-up closure `Fintype.card M.State` times from `∅`
[ComonEtAl2008, §1.7]. -/
@[expose] def reachableStates (M : TreeAutomaton A) : Finset M.State :=
  (fun S : Finset M.State =>
    S ∪ Finset.univ.biUnion fun f =>
      (Fintype.piFinset fun _ : Fin (A.rank f) => S).image (M.delta f))^[Fintype.card M.State] ∅

/-- A state belongs to `M.reachableStates` if and only if it is the evaluation of some ranked tree
[ComonEtAl2008, §1.7; GecsegSteinby1997, §5]. -/
theorem mem_reachableStates_iff (M : TreeAutomaton A) (q : M.State) :
    q ∈ M.reachableStates ↔ ∃ t : RTree A, M.eval t = q := by
  let step : Finset M.State → Finset M.State := fun S =>
    S ∪ Finset.univ.biUnion fun f =>
      (Fintype.piFinset fun _ : Fin (A.rank f) => S).image (M.delta f)
  have hmono : Monotone step := by
    intro S₁ S₂ hsub x hx
    simp only [step, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Fintype.mem_piFinset] at hx ⊢
    rcases hx with hx | ⟨f, qs, hqs, rfl⟩
    · exact Or.inl (hsub hx)
    · exact Or.inr ⟨f, qs, fun i => hsub (hqs i), rfl⟩
  have hinf : ∀ S, S ⊆ step S := fun S => Finset.subset_union_left
  constructor
  · intro hq
    have hiter : ∀ k, ∀ q ∈ step^[k] ∅, ∃ t : RTree A, M.eval t = q := by
      intro k
      induction k with
      | zero =>
        intro q h
        simp at h
      | succ k ih =>
        intro q h
        rw [Function.iterate_succ_apply' step] at h
        simp only [step, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Fintype.mem_piFinset] at h
        rcases h with h | ⟨f, qs, hqs, rfl⟩
        · exact ih q h
        · choose ts hts using fun i => ih (qs i) (hqs i)
          refine ⟨.node f ts, ?_⟩
          simp only [eval_node]
          exact congrArg (M.delta f) (funext hts)
    exact hiter (Fintype.card M.State) q hq
  · rintro ⟨t, rfl⟩
    have hfix := finsetIterate_fixed step hmono hinf ∅
    induction t with
    | node f children ih =>
      change M.eval (.node f children) ∈ step^[Fintype.card M.State] ∅
      rw [← hfix]
      simp only [step, eval_node, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Fintype.mem_piFinset]
      exact Or.inr ⟨f, fun i => M.eval (children i), ih, rfl⟩

/-- **Emptiness characterization for bottom-up tree automata** [ComonEtAl2008, §1.7;
GecsegSteinby1997, §5]: `M.language` is nonempty if and only if some accepting state is reachable.
-/
theorem nonempty_language_iff (M : TreeAutomaton A) :
    M.language.Nonempty ↔ (M.reachableStates ∩ M.accept).Nonempty := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨M.eval t, Finset.mem_inter.mpr ⟨(M.mem_reachableStates_iff _).mpr ⟨t, rfl⟩, ht⟩⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_inter.mp hq with ⟨hreach, hacc⟩
    rcases (M.mem_reachableStates_iff q).mp hreach with ⟨t, rfl⟩
    exact ⟨t, hacc⟩

/-- Emptiness of a deterministic bottom-up tree automaton's language is decidable. -/
instance instDecidableNonemptyLanguage (M : TreeAutomaton A) : Decidable M.language.Nonempty :=
  decidable_of_iff _ M.nonempty_language_iff.symm

/-- Inclusion `M₁.language ⊆ M₂.language` reduces to emptiness of `M₁.inter M₂.compl`. -/
theorem language_subset_iff (M₁ M₂ : TreeAutomaton A) :
    M₁.language ⊆ M₂.language ↔ ¬ (M₁.inter M₂.compl).language.Nonempty := by
  simp only [language_inter, language_compl, Set.Nonempty, Set.mem_inter_iff, Set.mem_compl_iff,
    not_exists, not_and, not_not, Set.subset_def]

/-- Language inclusion between deterministic bottom-up tree automata is decidable. -/
instance instDecidableLanguageSubset (M₁ M₂ : TreeAutomaton A) :
    Decidable (M₁.language ⊆ M₂.language) :=
  decidable_of_iff _ (M₁.language_subset_iff M₂).symm

/-- Language equivalence between deterministic bottom-up tree automata is decidable. -/
instance instDecidableLanguageEq (M₁ M₂ : TreeAutomaton A) :
    Decidable (M₁.language = M₂.language) :=
  decidable_of_iff (M₁.language ⊆ M₂.language ∧ M₂.language ⊆ M₁.language)
    ⟨fun ⟨h₁, h₂⟩ => Set.Subset.antisymm h₁ h₂, fun h => ⟨h.subset, h.superset⟩⟩

end TreeAutomaton

/-! ### Bottom-Up NFTA with ε-Transitions and ε-Elimination -/

/-- A bottom-up nondeterministic finite tree automaton with ε-transitions over a finite ranked
alphabet `A` [ComonEtAl2008, §1.1; GecsegSteinby1997, §5]. -/
structure EpsNFTA (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- Symbol-consuming bottom-up transitions. -/
  delta : (f : A.Symbol) → (Fin (A.rank f) → State) → Finset State
  /-- Silent (ε) transitions from a state `q` to states in `eps q`. -/
  eps : State → Finset State
  /-- The set of accepting states. -/
  accept : Finset State

attribute [instance] EpsNFTA.fintypeState EpsNFTA.decEqState

namespace EpsNFTA

variable {A : RankedAlphabet.{u}}

/-- Inductive bottom-up run relation with ε-transitions: `E.Reaches t q` holds when `E` can reach
state `q` at the root of `t` using symbol transitions and finitely many ε-steps. -/
inductive Reaches (E : EpsNFTA A) : RTree A → E.State → Prop
  /-- Symbol transition at a node. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) (qs : Fin (A.rank f) → E.State)
      (q : E.State) (hchildren : ∀ i, Reaches E (children i) (qs i)) (hstep : q ∈ E.delta f qs) :
      Reaches E (.node f children) q
  /-- Silent ε-step preserving the underlying tree. -/
  | eps (t : RTree A) (q q' : E.State) (h : Reaches E t q) (heps : q' ∈ E.eps q) :
      Reaches E t q'

/-- The tree language recognized by an `EpsNFTA`. -/
@[expose] def language (E : EpsNFTA A) : Set (RTree A) :=
  {t | ∃ q ∈ E.accept, E.Reaches t q}

/-- Membership in `E.language` unfolds to reaching some accepting state. -/
@[simp] theorem mem_language_iff (E : EpsNFTA A) (t : RTree A) :
    t ∈ E.language ↔ ∃ q ∈ E.accept, E.Reaches t q := Iff.rfl

/-- Computable ε-closure of a state `q`: the set of states reachable from `q` in zero or more
ε-steps. -/
@[expose] def epsClosure (E : EpsNFTA A) (q : E.State) : Finset E.State :=
  (fun S : Finset E.State => S ∪ S.biUnion E.eps)^[Fintype.card E.State] {q}

/-- `q' ∈ E.epsClosure q` holds if and only if `q'` is reachable from `q` by a finite chain of
ε-transitions. -/
theorem mem_epsClosure_iff (E : EpsNFTA A) (q q' : E.State) :
    q' ∈ E.epsClosure q ↔ Relation.ReflTransGen (fun x y => y ∈ E.eps x) q q' := by
  let step : Finset E.State → Finset E.State := fun S => S ∪ S.biUnion E.eps
  have hmono : Monotone step := by
    intro S₁ S₂ hsub x hx
    simp only [step, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
    rcases hx with hx | ⟨y, hy, hxy⟩
    · exact Or.inl (hsub hx)
    · exact Or.inr ⟨y, hsub hy, hxy⟩
  have hinf : ∀ S, S ⊆ step S := fun S => Finset.subset_union_left
  constructor
  · intro hq'
    have hiter : ∀ k, ∀ r ∈ step^[k] {q}, Relation.ReflTransGen (fun x y => y ∈ E.eps x) q r := by
      intro k
      induction k with
      | zero =>
        intro r hr
        simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hr
        subst hr
        exact .refl
      | succ k ih =>
        intro r hr
        rw [Function.iterate_succ_apply' step] at hr
        simp only [step, Finset.mem_union, Finset.mem_biUnion] at hr
        rcases hr with hr | ⟨y, hy, hyr⟩
        · exact ih r hr
        · exact (ih y hy).tail hyr
    exact hiter (Fintype.card E.State) q' hq'
  · intro hrt
    have hfix := finsetIterate_fixed step hmono hinf {q}
    induction hrt with
    | refl =>
      exact finsetIterate_subset_self step hinf {q} (Fintype.card E.State)
        (Finset.mem_singleton_self q)
    | tail _ hstep ih =>
      change _ ∈ step^[Fintype.card E.State] {q}
      rw [← hfix]
      simp only [step, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨_, ih, hstep⟩

/-- Computable ε-elimination converting an `EpsNFTA` into an equivalent ε-free `NFTA`
[ComonEtAl2008, §1.1]. -/
@[expose] def toNFTA (E : EpsNFTA A) : NFTA A where
  State := E.State
  delta f qs := (E.delta f qs).biUnion E.epsClosure
  accept := E.accept

private theorem reaches_of_reflTransGen (E : EpsNFTA A) {t : RTree A} {q q' : E.State}
    (hr : E.Reaches t q) (h : Relation.ReflTransGen (fun x y => y ∈ E.eps x) q q') :
    E.Reaches t q' := by
  induction h with
  | refl => exact hr
  | tail _ hstep ih => exact .eps t _ _ ih hstep

/-- Reachability in `E.toNFTA` coincides with reachability in `E`. -/
@[simp] theorem reaches_toNFTA_iff (E : EpsNFTA A) (t : RTree A) (q : E.State) :
    E.toNFTA.Reaches t q ↔ E.Reaches t q := by
  constructor
  · have aux : ∀ (s : RTree A) (r : E.toNFTA.State), E.toNFTA.Reaches s r → E.Reaches s r := by
      intro s r h
      induction h with
      | node f children qs r _ hstep ih =>
        let r' : E.State := r
        let qs' : Fin (A.rank f) → E.State := qs
        have hstep' : r' ∈ (E.delta f qs').biUnion E.epsClosure := hstep
        simp only [Finset.mem_biUnion, mem_epsClosure_iff] at hstep'
        rcases hstep' with ⟨q₀, hq₀, hrt⟩
        exact E.reaches_of_reflTransGen (.node f children qs' q₀ ih hq₀) hrt
    exact aux t q
  · intro h
    induction h with
    | node f children qs q _ hstep ih =>
      refine NFTA.Reaches.node (N := E.toNFTA) f children qs q ih ?_
      change q ∈ (E.delta f qs).biUnion E.epsClosure
      simp only [Finset.mem_biUnion, mem_epsClosure_iff]
      exact ⟨q, hstep, .refl⟩
    | eps t q q' _ heps ih =>
      have aux : ∀ (r : E.toNFTA.State), E.toNFTA.Reaches t r →
          r = q → E.toNFTA.Reaches t q' := by
        intro r hr hrq
        cases hr with
        | node f children qs _ hch hstep =>
          let r' : E.State := r
          let qs' : Fin (A.rank f) → E.State := qs
          have hrq' : r' = q := hrq
          subst hrq'
          have hstep' : r' ∈ (E.delta f qs').biUnion E.epsClosure := hstep
          simp only [Finset.mem_biUnion, mem_epsClosure_iff] at hstep'
          rcases hstep' with ⟨q₀, hq₀, hrt⟩
          refine NFTA.Reaches.node (N := E.toNFTA) f children qs q' hch ?_
          change q' ∈ (E.delta f qs').biUnion E.epsClosure
          simp only [Finset.mem_biUnion, mem_epsClosure_iff]
          exact ⟨q₀, hq₀, hrt.tail heps⟩
      exact aux q ih rfl

/-- `E.toNFTA` recognizes the same tree language as `E`. -/
@[simp] theorem language_toNFTA (E : EpsNFTA A) : E.toNFTA.language = E.language := by
  ext t
  exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (E.reaches_toNFTA_iff t q).mp hr⟩,
    fun ⟨q, hq, hr⟩ => ⟨q, hq, (E.reaches_toNFTA_iff t q).mpr hr⟩⟩

end EpsNFTA

/-- **Equivalence of bottom-up tree automata with and without ε-transitions** [ComonEtAl2008, §1.1;
GecsegSteinby1997, §5]: a tree language is regular if and only if it is recognized by some
`EpsNFTA`. -/
theorem isRegular_iff_exists_epsNFTA {A : RankedAlphabet.{u}} (L : Set (RTree A)) :
    IsRegular L ↔ ∃ E : EpsNFTA A, E.language = L := by
  rw [isRegular_iff_exists_nfta]
  constructor
  · rintro ⟨N, rfl⟩
    let E : EpsNFTA A :=
      { State := N.State
        delta := N.delta
        eps := fun _ => ∅
        accept := N.accept }
    refine ⟨E, Set.ext fun t => ?_⟩
    have hreaches : ∀ (s : RTree A) (q : E.State), E.Reaches s q ↔ N.Reaches s q := by
      intro s q
      constructor
      · intro hr
        induction hr with
        | node f ch qs q _ hstep ih => exact .node f ch qs q ih hstep
        | eps _ _ _ _ heps => exact (Finset.notMem_empty _ heps).elim
      · intro hr
        have aux : ∀ (s' : RTree A) (q' : N.State), N.Reaches s' q' → E.Reaches s' q' := by
          intro s' q' hr'
          induction hr' with
          | node f ch qs q _ hstep ih => exact EpsNFTA.Reaches.node (E := E) f ch qs q ih hstep
        exact aux s q hr
    simp only [EpsNFTA.mem_language_iff, NFTA.mem_language_iff]
    exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (hreaches t q).mp hr⟩,
      fun ⟨q, hq, hr⟩ => ⟨q, hq, (hreaches t q).mpr hr⟩⟩
  · rintro ⟨E, hE⟩
    exact ⟨E.toNFTA, E.language_toNFTA.trans hE⟩

/-! ### Open Ranked Terms and Tree Homomorphisms -/

/-- A finite open ranked term over a ranked alphabet `A` with variables in `α`
[ComonEtAl2008, §1.4; GecsegSteinby1997, §2]. -/
inductive RTreeTerm (A : RankedAlphabet.{u}) (α : Type v) : Type (max u v)
  /-- A variable leaf. -/
  | var (x : α) : RTreeTerm A α
  /-- A node labeled by `f` with `A.rank f` ordered child terms. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α) : RTreeTerm A α

namespace RTreeTerm

variable {A : RankedAlphabet.{u}} {α : Type v}

/-- Simultaneous ground substitution `u.subst σ`, replacing each variable `x` in `u` by the ranked
tree `σ x`. -/
@[expose] def subst : RTreeTerm A α → (α → RTree A) → RTree A
  | .var x, σ => σ x
  | .node f children, σ => .node f fun i => (children i).subst σ

/-- Unfolding lemma for substituting into a variable term. -/
@[simp] theorem subst_var (x : α) (σ : α → RTree A) :
    (var x : RTreeTerm A α).subst σ = σ x := rfl

/-- Unfolding lemma for substituting into a node term. -/
@[simp] theorem subst_node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α)
    (σ : α → RTree A) :
    (node f children).subst σ = .node f fun i => (children i).subst σ := rfl

/-- Variable occurrence predicate: `u.OccursIn x` holds when variable `x` appears at least once in
the open term `u`. -/
inductive OccursIn (x : α) : RTreeTerm A α → Prop
  /-- `x` occurs in `.var x`. -/
  | var : OccursIn x (.var x)
  /-- `x` occurs in `.node f children` if it occurs in some child `children i`. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α) (i : Fin (A.rank f))
      (h : OccursIn x (children i)) : OccursIn x (.node f children)

/-- `x` occurs in `.var y` if and only if `x = y`. -/
@[simp] theorem occursIn_var_iff (x y : α) :
    OccursIn (A := A) x (.var y) ↔ x = y :=
  ⟨fun | .var => rfl, fun h => h ▸ .var⟩

/-- Syntactic linearity of an open term: no variable occurs more than once in `u`
[ComonEtAl2008, §1.4; GecsegSteinby1997, §3]. -/
inductive IsLinear : RTreeTerm A α → Prop
  /-- A single variable is linear. -/
  | var (x : α) : IsLinear (.var x)
  /-- A compound term is linear if every child is linear and distinct children share no variables.
  -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTreeTerm A α)
      (hchildren : ∀ i, IsLinear (children i))
      (hdisj : ∀ i j, i ≠ j → ∀ x, ¬ (OccursIn x (children i) ∧ OccursIn x (children j))) :
      IsLinear (.node f children)

/-- Ground substitution depends only on the values of `σ` at variables occurring in `u`. -/
theorem subst_congr {u : RTreeTerm A α} {σ₁ σ₂ : α → RTree A}
    (h : ∀ x, u.OccursIn x → σ₁ x = σ₂ x) :
    u.subst σ₁ = u.subst σ₂ := by
  induction u with
  | var x => exact h x .var
  | node f children ih =>
    simp only [subst_node]
    exact congrArg (RTree.node f) (funext fun i => ih i fun x hx => h x (.node f children i hx))

end RTreeTerm

/-- Bottom-up evaluation of an open term `u` by a deterministic tree automaton `M` given a state
assignment `ρ` at variables. -/
@[expose] def TreeAutomaton.evalTerm {A : RankedAlphabet.{u}} {α : Type v} (M : TreeAutomaton A) :
    RTreeTerm A α → (α → M.State) → M.State
  | .var x, ρ => ρ x
  | .node f children, ρ => M.delta f fun i => M.evalTerm (children i) ρ

/-- Evaluating a substituted open term equals evaluating the term with the evaluated child trees at
variables. -/
theorem TreeAutomaton.eval_substTerm {A : RankedAlphabet.{u}} {α : Type v} (M : TreeAutomaton A)
    (u : RTreeTerm A α) (σ : α → RTree A) :
    M.eval (u.subst σ) = M.evalTerm u (fun x => M.eval (σ x)) := by
  induction u with
  | var _ => rfl
  | node f children ih =>
    simp only [RTreeTerm.subst_node, eval_node, evalTerm]
    exact congrArg (M.delta f) (funext ih)

/-- A tree homomorphism from ranked alphabet `A` to ranked alphabet `B`, assigning to each symbol
`f` of `A` an open `B`-term over `Fin (A.rank f)` [ComonEtAl2008, §1.4; GecsegSteinby1997, §3]. -/
structure TreeHom (A : RankedAlphabet.{u}) (B : RankedAlphabet.{v}) : Type (max u v) where
  /-- The image term `map f` for each symbol `f : A.Symbol`, with variables in `Fin (A.rank f)`.
  -/
  map (f : A.Symbol) : RTreeTerm B (Fin (A.rank f))

namespace TreeHom

variable {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}

/-- Action of a tree homomorphism `h : TreeHom A B` on ground ranked trees. -/
@[expose] def apply (h : TreeHom A B) : RTree A → RTree B
  | .node f children => (h.map f).subst fun i => h.apply (children i)

/-- Unfolding lemma for `TreeHom.apply` on a node. -/
@[simp] theorem apply_node (h : TreeHom A B) (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    h.apply (.node f children) = (h.map f).subst fun i => h.apply (children i) := rfl

/-- A tree homomorphism is *linear* if every defining term `h.map f` is linear (no variable is
duplicated) [ComonEtAl2008, §1.4; GecsegSteinby1997, §7]. -/
@[expose] def IsLinear (h : TreeHom A B) : Prop :=
  ∀ f : A.Symbol, (h.map f).IsLinear

/-- Construct the alphabetic (rank-preserving relabeling / projection) tree homomorphism induced by
a symbol map `φ : A.Symbol → B.Symbol` preserving ranks. -/
@[expose] def ofRelabeling (φ : A.Symbol → B.Symbol) (hrank : ∀ f, B.rank (φ f) = A.rank f) :
    TreeHom A B where
  map f := .node (φ f) fun i => .var (Fin.cast (hrank f) i)

/-- Every rank-preserving relabeling (alphabetic projection) homomorphism is linear. -/
theorem isLinear_ofRelabeling (φ : A.Symbol → B.Symbol) (hrank : ∀ f, B.rank (φ f) = A.rank f) :
    (ofRelabeling φ hrank).IsLinear := by
  intro f
  refine .node (φ f) _ (fun _ => .var _) ?_
  intro i j hij x ⟨hi, hj⟩
  rw [RTreeTerm.occursIn_var_iff] at hi hj
  exact hij (Fin.ext (by simpa using congrArg Fin.val (hi.symm.trans hj)))

end TreeHom

/-! ### Closure Under Arbitrary Inverse Tree Homomorphisms -/

/-- Bottom-up deterministic tree automaton recognizing `h.apply ⁻¹' M.language` for any tree
homomorphism `h : TreeHom A B` [ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997, §7]. -/
@[expose] def TreeAutomaton.preimageHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton B) (h : TreeHom A B) : TreeAutomaton A where
  State := M.State
  delta f qs := M.evalTerm (h.map f) qs
  accept := M.accept

/-- `M.preimageHom h` evaluates every tree `t` to `M.eval (h.apply t)`. -/
@[simp] theorem TreeAutomaton.eval_preimageHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton B) (h : TreeHom A B) (t : RTree A) :
    (M.preimageHom h).eval t = M.eval (h.apply t) := by
  induction t with
  | node f children ih =>
    simp only [eval_node, preimageHom, TreeHom.apply_node, eval_substTerm]
    exact congrArg (M.evalTerm (h.map f)) (funext ih)

/-- `M.preimageHom h` recognizes the exact inverse homomorphic image `h.apply ⁻¹' M.language`. -/
@[simp] theorem TreeAutomaton.language_preimageHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton B) (h : TreeHom A B) :
    (M.preimageHom h).language = h.apply ⁻¹' M.language := by
  ext t
  simp only [Set.mem_preimage, mem_language_iff, eval_preimageHom]
  rfl

/-- **Closure of regular tree languages under inverse tree homomorphisms**
[ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997, §7]: for any tree homomorphism `h : TreeHom A B`
(possibly non-linear or erasing) and any regular tree language `L` over `B`, the preimage
`h.apply ⁻¹' L` is regular over `A`. -/
theorem IsRegular.preimage_treeHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (h : TreeHom A B) {L : Set (RTree B)} (hL : IsRegular L) :
    IsRegular (h.apply ⁻¹' L) := by
  rcases hL with ⟨M, rfl⟩
  exact ⟨M.preimageHom h, M.language_preimageHom h⟩

/-! ### Closure Under Linear Tree Homomorphisms -/

section LinearImage

/-- Universe-0 type of syntactic positions in an open term `u`. -/
private def TermPos {B : RankedAlphabet.{v}} {α : Type w} : RTreeTerm B α → Type
  | .var _ => Unit
  | .node _ ch => Option ((i : Fin _) × TermPos (ch i))

@[instance_reducible]
private def TermPos.instDecidableEq {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → DecidableEq (TermPos u)
  | .var _ => inferInstanceAs (DecidableEq Unit)
  | .node _ ch =>
      letI := fun i => TermPos.instDecidableEq (ch i)
      inferInstanceAs (DecidableEq (Option ((i : Fin _) × TermPos (ch i))))

@[instance_reducible]
private def TermPos.instFintype {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → Fintype (TermPos u)
  | .var _ => inferInstanceAs (Fintype Unit)
  | .node _ ch =>
      letI := fun i => TermPos.instFintype (ch i)
      inferInstanceAs (Fintype (Option ((i : Fin _) × TermPos (ch i))))

attribute [local instance] TermPos.instDecidableEq TermPos.instFintype

private def TermPos.root {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → TermPos u
  | .var _ => ()
  | .node _ _ => none

private def TermPos.subterm {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → TermPos u → RTreeTerm B α
  | .var x, () => .var x
  | .node f ch, none => .node f ch
  | .node _ ch, some ⟨i, p⟩ => TermPos.subterm (ch i) p

private theorem TermPos.subterm_root {B : RankedAlphabet.{v}} {α : Type w}
    (u : RTreeTerm B α) : TermPos.subterm u (TermPos.root u) = u := by
  cases u <;> rfl

private theorem TermPos.isLinear_subterm {B : RankedAlphabet.{v}} {α : Type w}
    {u : RTreeTerm B α} (hu : u.IsLinear) (p : TermPos u) :
    (TermPos.subterm u p).IsLinear := by
  induction u with
  | var _ => exact hu
  | node f ch ih =>
    cases p with
    | none => exact hu
    | some ip =>
      cases hu with
      | node _ _ hch _ => exact ih ip.fst (hch ip.fst) ip.snd

private def TermPos.asVar {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → TermPos u → Option α
  | .var x, () => some x
  | .node _ _, none => none
  | .node _ ch, some ⟨i, p⟩ => TermPos.asVar (ch i) p

private theorem TermPos.asVar_eq_some_iff {B : RankedAlphabet.{v}} {α : Type w}
    (u : RTreeTerm B α) (p : TermPos u) (x : α) :
    TermPos.asVar u p = some x ↔ TermPos.subterm u p = .var x := by
  induction u with
  | var y =>
    cases p
    simp [asVar, subterm]
  | node f ch ih =>
    cases p with
    | none => simp [asVar, subterm]
    | some ip => exact ih ip.fst ip.snd

private def TermPos.nodeInfo {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → TermPos u →
      Option ((g : B.Symbol) × (Fin (B.rank g) → TermPos u))
  | .var _, () => none
  | .node g ch, none => some ⟨g, fun i => some ⟨i, TermPos.root (ch i)⟩⟩
  | .node _ ch, some ⟨i, p⟩ =>
      (TermPos.nodeInfo (ch i) p).map fun ⟨g, cp⟩ => ⟨g, fun j => some ⟨i, cp j⟩⟩

private theorem TermPos.nodeInfo_eq_some_imp {B : RankedAlphabet.{v}} {α : Type w}
    (u : RTreeTerm B α) (p : TermPos u) (g : B.Symbol) (cp : Fin (B.rank g) → TermPos u)
    (h : TermPos.nodeInfo u p = some ⟨g, cp⟩) :
    ∃ ch' : Fin (B.rank g) → RTreeTerm B α,
      TermPos.subterm u p = .node g ch' ∧ ∀ j, TermPos.subterm u (cp j) = ch' j := by
  induction u generalizing g with
  | var _ =>
    cases p
    simp [nodeInfo] at h
  | node f ch ih =>
    cases p with
    | none =>
      simp only [nodeInfo, Option.some.injEq] at h
      cases h
      exact ⟨ch, rfl, fun j => TermPos.subterm_root (ch j)⟩
    | some ip =>
      rcases ip with ⟨i, p'⟩
      simp only [nodeInfo, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨g', cp'⟩, hinfo, hpair⟩
      cases hpair
      rcases ih i p' g' cp' hinfo with ⟨ch', hsub, hch⟩
      exact ⟨ch', hsub, hch⟩

private theorem TermPos.exists_nodeInfo_of_subterm_node {B : RankedAlphabet.{v}} {α : Type w}
    (u : RTreeTerm B α) (p : TermPos u) (g : B.Symbol) (ch' : Fin (B.rank g) → RTreeTerm B α)
    (h : TermPos.subterm u p = .node g ch') :
    ∃ cp : Fin (B.rank g) → TermPos u,
      TermPos.nodeInfo u p = some ⟨g, cp⟩ ∧ ∀ j, TermPos.subterm u (cp j) = ch' j := by
  induction u with
  | var _ =>
    cases p
    simp [subterm] at h
  | node f ch ih =>
    cases p with
    | none =>
      simp only [subterm, RTreeTerm.node.injEq] at h
      rcases h with ⟨rfl, hch⟩
      have hch' : ch = ch' := eq_of_heq hch
      subst hch'
      exact ⟨fun j => some ⟨j, TermPos.root (ch j)⟩, rfl, fun j => TermPos.subterm_root (ch j)⟩
    | some ip =>
      rcases ip with ⟨i, p'⟩
      rcases ih i p' h with ⟨cp', hinfo, hch⟩
      refine ⟨fun j => some ⟨i, cp' j⟩, ?_, hch⟩
      simp [nodeInfo, hinfo]

private abbrev ImageState {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n) : Type :=
  M.State ⊕ ((k : Fin n) × (Fin (A.rank (eA.symm k)) → M.State) × TermPos (h.map (eA.symm k)))

private noncomputable abbrev imageEpsNFTA {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n) : EpsNFTA B :=
  open scoped Classical in
  { State := ImageState M h eA
    delta := fun g rqs =>
      Finset.univ.filter fun st =>
        match st with
        | Sum.inl _ => False
        | Sum.inr ⟨k, qs, p⟩ =>
            (∀ i, qs i ∈ M.reachableStates) ∧
            ∃ cp, TermPos.nodeInfo (h.map (eA.symm k)) p = some ⟨g, cp⟩ ∧
              ∀ j, rqs j = Sum.inr ⟨k, qs, cp j⟩
    eps := fun st =>
      Finset.univ.filter fun st' =>
        match st, st' with
        | Sum.inl q, Sum.inr ⟨k, qs, p⟩ =>
            (∀ i, qs i ∈ M.reachableStates) ∧
            ∃ i, TermPos.asVar (h.map (eA.symm k)) p = some i ∧ qs i = q
        | Sum.inr ⟨k, qs, p⟩, Sum.inl q =>
            (∀ i, qs i ∈ M.reachableStates) ∧
            p = TermPos.root (h.map (eA.symm k)) ∧ q = M.delta (eA.symm k) qs
        | _, _ => False
    accept := M.accept.image Sum.inl }

private theorem imageEpsNFTA_complete {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n) (t : RTree A) :
    (imageEpsNFTA M h eA).Reaches (h.apply t) (Sum.inl (M.eval t)) := by
  classical
  induction t with
  | node f children ih =>
    let k : Fin n := eA f
    have hfk : eA.symm k = f := eA.symm_apply_apply f
    let qs : Fin (A.rank (eA.symm k)) → M.State := fun i =>
      M.eval (children (Fin.cast (congrArg A.rank hfk) i))
    have hreach : ∀ i, qs i ∈ M.reachableStates := fun i =>
      (M.mem_reachableStates_iff _).mpr ⟨children (Fin.cast (congrArg A.rank hfk) i), rfl⟩
    let σ : Fin (A.rank (eA.symm k)) → RTree B := fun i =>
      h.apply (children (Fin.cast (congrArg A.rank hfk) i))
    have hsub :
        ∀ (v : RTreeTerm B (Fin (A.rank (eA.symm k)))) (p : TermPos (h.map (eA.symm k))),
          TermPos.subterm (h.map (eA.symm k)) p = v →
          (imageEpsNFTA M h eA).Reaches (v.subst σ) (Sum.inr ⟨k, qs, p⟩) := by
      intro v
      induction v with
      | var i =>
        intro p hp
        refine EpsNFTA.Reaches.eps (E := imageEpsNFTA M h eA) (σ i) (Sum.inl (qs i))
          (Sum.inr ⟨k, qs, p⟩) (ih (Fin.cast (congrArg A.rank hfk) i)) ?_
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hreach, i, (TermPos.asVar_eq_some_iff _ p i).mpr hp, rfl⟩
      | node g ch' ihv =>
        intro p hp
        rcases TermPos.exists_nodeInfo_of_subterm_node _ p g ch' hp with ⟨cp, hinfo, hcp⟩
        refine EpsNFTA.Reaches.node (E := imageEpsNFTA M h eA) g (fun j => (ch' j).subst σ)
          (fun j => Sum.inr ⟨k, qs, cp j⟩) (Sum.inr ⟨k, qs, p⟩)
          (fun j => ihv j (cp j) (hcp j)) ?_
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hreach, cp, hinfo, fun _ => rfl⟩
    have hroot := hsub (h.map (eA.symm k)) (TermPos.root (h.map (eA.symm k)))
      (TermPos.subterm_root _)
    have heps : (imageEpsNFTA M h eA).Reaches ((h.map (eA.symm k)).subst σ)
        (Sum.inl (M.delta (eA.symm k) qs)) := by
      refine EpsNFTA.Reaches.eps (E := imageEpsNFTA M h eA) _ _ _ hroot ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hreach, rfl, rfl⟩
    have htrans : ∀ (f' : A.Symbol) (hf' : f' = f),
        ((h.map f').subst fun i => h.apply (children (Fin.cast (congrArg A.rank hf') i))) =
          h.apply (.node f children) ∧
        M.delta f' (fun i => M.eval (children (Fin.cast (congrArg A.rank hf') i))) =
          M.eval (.node f children) := by
      rintro _ rfl
      exact ⟨rfl, rfl⟩
    rcases htrans (eA.symm k) hfk with ⟨htree, hstate⟩
    rwa [htree, hstate] at heps

private def ImageInv {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n)
    (s : RTree B) : ImageState M h eA → Prop
  | Sum.inl q => ∃ t : RTree A, M.eval t = q ∧ h.apply t = s
  | Sum.inr ⟨k, qs, p⟩ =>
      (∀ i, qs i ∈ M.reachableStates) ∧
      ∃ ts : Fin (A.rank (eA.symm k)) → RTree A,
        (∀ i, M.eval (ts i) = qs i) ∧
        (TermPos.subterm (h.map (eA.symm k)) p).subst (fun i => h.apply (ts i)) = s

private theorem imageEpsNFTA_sound {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) (hlin : h.IsLinear) {n : ℕ} (eA : A.Symbol ≃ Fin n)
    {s : RTree B} {st : (imageEpsNFTA M h eA).State} (hr : (imageEpsNFTA M h eA).Reaches s st) :
    ImageInv M h eA s st := by
  classical
  induction hr with
  | node g children rqs st _ hstep ih =>
    cases st with
    | inl q =>
      rw [Finset.mem_filter] at hstep
      exact hstep.2.elim
    | inr st' =>
      rcases st' with ⟨k, qs, p⟩
      rw [Finset.mem_filter] at hstep
      rcases hstep.2 with ⟨hreach, cp, hinfo, hrqs⟩
      rcases TermPos.nodeInfo_eq_some_imp _ p g cp hinfo with ⟨ch', hsub, hcp⟩
      have hch_ih : ∀ j : Fin (B.rank g),
          ∃ ts : Fin (A.rank (eA.symm k)) → RTree A,
            (∀ i, M.eval (ts i) = qs i) ∧
            (ch' j).subst (fun i => h.apply (ts i)) = children j := by
        intro j
        have hj := ih j
        rw [hrqs j] at hj
        rcases hj with ⟨_, ts, hts, heq⟩
        rw [hcp j] at heq
        exact ⟨ts, hts, heq⟩
      choose ts_j hts_eval hts_eq using hch_ih
      choose defT hdefT using fun i => (M.mem_reachableStates_iff (qs i)).mp (hreach i)
      have hlin_node : (RTreeTerm.node g ch').IsLinear := by
        rw [← hsub]
        exact TermPos.isLinear_subterm (hlin (eA.symm k)) p
      cases hlin_node with
      | node _ _ _ hdisj =>
        let ts : Fin (A.rank (eA.symm k)) → RTree A := fun i =>
          if hex : ∃ j, (ch' j).OccursIn i then ts_j hex.choose i else defT i
        refine ⟨hreach, ts, fun i => ?_, ?_⟩
        · simp only [ts]
          split_ifs with hex
          · exact hts_eval hex.choose i
          · exact hdefT i
        · rw [hsub, RTreeTerm.subst_node]
          refine congrArg (RTree.node g) (funext fun j => ?_)
          have hcongr :
              (ch' j).subst (fun i => h.apply (ts i)) =
              (ch' j).subst (fun i => h.apply (ts_j j i)) := by
            refine RTreeTerm.subst_congr fun i hi => ?_
            have hex : ∃ j', (ch' j').OccursIn i := ⟨j, hi⟩
            have huniq : hex.choose = j := by
              by_contra hne
              exact hdisj hex.choose j hne i ⟨hex.choose_spec, hi⟩
            simp only [ts, hex, ↓reduceDIte, huniq]
          rw [hcongr, hts_eq j]
  | eps s st st' _ heps ih =>
    cases st with
    | inl q =>
      cases st' with
      | inl q' =>
        rw [Finset.mem_filter] at heps
        exact heps.2.elim
      | inr st'' =>
        rcases st'' with ⟨k, qs, p⟩
        rw [Finset.mem_filter] at heps
        rcases heps.2 with ⟨hreach, i₀, hvar, hq⟩
        rcases ih with ⟨t₀, ht₀, hs₀⟩
        choose defT hdefT using fun i => (M.mem_reachableStates_iff (qs i)).mp (hreach i)
        let ts : Fin (A.rank (eA.symm k)) → RTree A := fun i =>
          if i = i₀ then t₀ else defT i
        refine ⟨hreach, ts, fun i => ?_, ?_⟩
        · simp only [ts]
          split_ifs with hi
          · subst hi
            exact ht₀.trans hq.symm
          · exact hdefT i
        · rw [(TermPos.asVar_eq_some_iff _ p i₀).mp hvar, RTreeTerm.subst_var]
          simp [ts, hs₀]
    | inr st'' =>
      rcases st'' with ⟨k, qs, p⟩
      cases st' with
      | inr _ =>
        rw [Finset.mem_filter] at heps
        exact heps.2.elim
      | inl q =>
        rw [Finset.mem_filter] at heps
        rcases heps.2 with ⟨_, rfl, rfl⟩
        rcases ih with ⟨_, ts, hts_eval, hts_eq⟩
        rw [TermPos.subterm_root] at hts_eq
        refine ⟨.node (eA.symm k) ts, ?_, ?_⟩
        · simp only [TreeAutomaton.eval_node]
          exact congrArg (M.delta (eA.symm k)) (funext hts_eval)
        · exact hts_eq

/-- **Closure of regular tree languages under linear tree homomorphisms**
[ComonEtAl2008, Theorem 1.4.3; GecsegSteinby1997, §7]: if `h : TreeHom A B` is linear (possibly
erasing or variable-only) and `L` is a regular tree language over `A`, then `h.apply '' L` is
regular over `B`. -/
theorem IsRegular.image_treeHom_of_isLinear {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (h : TreeHom A B) (hlin : h.IsLinear) {L : Set (RTree A)} (hL : IsRegular L) :
    IsRegular (h.apply '' L) := by
  classical
  rcases hL with ⟨M, rfl⟩
  let eA := Fintype.equivFin A.Symbol
  refine (isRegular_iff_exists_epsNFTA _).mpr ⟨imageEpsNFTA M h eA, Set.ext fun s => ?_⟩
  constructor
  · rintro ⟨st, hacc, hr⟩
    rw [Finset.mem_image] at hacc
    rcases hacc with ⟨q, hq, rfl⟩
    rcases imageEpsNFTA_sound M h hlin eA hr with ⟨t, rfl, rfl⟩
    exact ⟨t, hq, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Sum.inl (M.eval t), Finset.mem_image_of_mem Sum.inl ht,
      imageEpsNFTA_complete M h eA t⟩

end LinearImage

/-! ### Non-Closure Under General (Non-Linear) Tree Homomorphisms -/

section NonLinearCounterexample

private inductive SrcSym : Type
  | a | g | d
  deriving DecidableEq

private instance : Fintype SrcSym where
  elems := {.a, .g, .d}
  complete x := by cases x <;> simp

private abbrev srcAlpha : RankedAlphabet.{0} where
  Symbol := SrcSym
  rank
    | .a => 0
    | .g => 1
    | .d => 1

private inductive DstSym : Type
  | a | g | f
  deriving DecidableEq

private instance : Fintype DstSym where
  elems := {.a, .g, .f}
  complete x := by cases x <;> simp

private abbrev dstAlpha : RankedAlphabet.{0} where
  Symbol := DstSym
  rank
    | .a => 0
    | .g => 1
    | .f => 2

private abbrev srcLeaf : RTree srcAlpha := .node (A := srcAlpha) SrcSym.a Fin.elim0

private def srcChain : ℕ → RTree srcAlpha
  | 0 => srcLeaf
  | n + 1 => .node (A := srcAlpha) SrcSym.g fun _ => srcChain n

private abbrev dstLeaf : RTree dstAlpha := .node (A := dstAlpha) DstSym.a Fin.elim0

private def dstChain : ℕ → RTree dstAlpha
  | 0 => dstLeaf
  | n + 1 => .node (A := dstAlpha) DstSym.g fun _ => dstChain n

private abbrev dstAppF (l r : RTree dstAlpha) : RTree dstAlpha :=
  .node (A := dstAlpha) DstSym.f fun i => if i.val = 0 then l else r

private theorem dstChain_size (n : ℕ) : (dstChain n).size = n + 1 := by
  induction n with
  | zero => simp [dstChain]
  | succ n ih =>
    have h1 : (Finset.univ : Finset (Fin (dstAlpha.rank DstSym.g))).card = 1 := by decide
    simp only [dstChain, RTree.size_node, Finset.sum_const, h1, smul_eq_mul, one_mul, ih]
    omega

/-- **Non-closure of regular tree languages under general (non-linear) tree homomorphisms**
[ComonEtAl2008, §1.4; GecsegSteinby1997, §7]: there exist finite ranked alphabets `A, B`, a
(non-linear) tree homomorphism `h : TreeHom A B`, and a regular tree language `L` over `A` whose
image `h.apply '' L` is not regular. -/
theorem exists_treeHom_isRegular_not_isRegular_image :
    ∃ (A B : RankedAlphabet.{0}) (h : TreeHom A B) (L : Set (RTree A)),
      IsRegular L ∧ ¬ IsRegular (h.apply '' L) := by
  let dupHom : TreeHom srcAlpha dstAlpha :=
    { map
        | .a => .node (A := dstAlpha) DstSym.a Fin.elim0
        | .g => .node (A := dstAlpha) DstSym.g fun i => .var i
        | .d => .node (A := dstAlpha) DstSym.f fun _ => .var ⟨0, by decide⟩ }
  let N : NFTA srcAlpha :=
    { State := Bool
      delta
        | .a, _ => {false}
        | .g, qs => if qs ⟨0, by decide⟩ = false then {false} else ∅
        | .d, qs => if qs ⟨0, by decide⟩ = false then {true} else ∅
      accept := {true} }
  have hdup_chain : ∀ n, dupHom.apply (srcChain n) = dstChain n := by
    intro n
    induction n with
    | zero => exact congrArg (RTree.node (A := dstAlpha) DstSym.a) (funext fun i => Fin.elim0 i)
    | succ n ih =>
      simp only [srcChain, dstChain, TreeHom.apply_node, dupHom, RTreeTerm.subst_node,
        RTreeTerm.subst_var]
      exact congrArg (RTree.node (A := dstAlpha) DstSym.g) (funext fun _ => ih)
  have hreach_chain : ∀ n, N.Reaches (srcChain n) false := by
    intro n
    induction n with
    | zero =>
      exact NFTA.Reaches.node (N := N) SrcSym.a Fin.elim0 Fin.elim0 false
        (fun i => Fin.elim0 i) (Finset.mem_singleton_self _)
    | succ n ih =>
      refine NFTA.Reaches.node (N := N) SrcSym.g _ (fun _ => false) false (fun _ => ih) ?_
      simp [N]
  have hreach_false : ∀ {t : RTree srcAlpha} {q : N.State}, N.Reaches t q →
      q = false → ∃ n, t = srcChain n := by
    intro t q hr
    induction hr with
    | node s ch qs q _ hstep ih =>
      intro hq
      subst hq
      cases s with
      | a => exact ⟨0, congrArg (RTree.node (A := srcAlpha) SrcSym.a) (funext fun i => Fin.elim0 i)⟩
      | g =>
        simp only [N] at hstep
        split_ifs at hstep with h0
        · rcases ih ⟨0, by decide⟩ h0 with ⟨n, hn⟩
          refine ⟨n + 1, congrArg (RTree.node (A := srcAlpha) SrcSym.g) (funext fun i => ?_)⟩
          fin_cases i
          exact hn
        · exact (Finset.notMem_empty _ hstep).elim
      | d =>
        simp only [N] at hstep
        split_ifs at hstep
        · exact absurd (Finset.mem_singleton.mp hstep) (by decide)
        · exact (Finset.notMem_empty _ hstep).elim
  have himage :
      dupHom.apply '' N.language = {t | ∃ n, t = dstAppF (dstChain n) (dstChain n)} := by
    ext s
    constructor
    · rintro ⟨t, ⟨q, hq, ⟨sym, ch, qs, _, hch, hstep⟩⟩, rfl⟩
      have hqt : (q : Bool) = true := Finset.mem_singleton.mp hq
      subst hqt
      cases sym with
      | a => exact absurd (Finset.mem_singleton.mp hstep) (by decide)
      | g =>
        simp only [N] at hstep
        split_ifs at hstep
        · exact absurd (Finset.mem_singleton.mp hstep) (by decide)
        · exact (Finset.notMem_empty _ hstep).elim
      | d =>
        simp only [N] at hstep
        split_ifs at hstep with h0
        · rcases hreach_false (hch ⟨0, by decide⟩) h0 with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [TreeHom.apply_node]
          refine congrArg (RTree.node (A := dstAlpha) DstSym.f) (funext fun i => ?_)
          fin_cases i <;> exact (congrArg dupHom.apply hn).trans (hdup_chain n)
        · exact (Finset.notMem_empty _ hstep).elim
    · rintro ⟨n, rfl⟩
      refine ⟨.node (A := srcAlpha) SrcSym.d fun _ => srcChain n, ?_, ?_⟩
      · refine ⟨true, Finset.mem_singleton_self _,
          NFTA.Reaches.node (N := N) SrcSym.d _ (fun _ => false) true (fun _ => hreach_chain n) ?_⟩
        simp [N]
      · rw [TreeHom.apply_node]
        exact congrArg (RTree.node (A := dstAlpha) DstSym.f)
          (funext fun i => by fin_cases i <;> exact hdup_chain n)
  refine ⟨srcAlpha, dstAlpha, dupHom, N.language,
    (isRegular_iff_exists_nfta _).mpr ⟨N, rfl⟩, fun hreg => ?_⟩
  rw [himage, isRegular_iff_finite_nerodeQuotient] at hreg
  have hinj : Function.Injective
      (fun n : ℕ => Quotient.mk
        (nerodeSetoid {t | ∃ k, t = dstAppF (dstChain k) (dstChain k)}) (dstChain n)) := by
    intro m n hmn
    let c : Context dstAlpha := .node (A := dstAlpha) DstSym.f ⟨0, by decide⟩ .hole
      fun _ _ => dstChain m
    have hm : c.subst (dstChain m) ∈ {t | ∃ k, t = dstAppF (dstChain k) (dstChain k)} :=
      ⟨m, congrArg (RTree.node (A := dstAlpha) DstSym.f) (funext fun i => by fin_cases i <;> rfl)⟩
    rcases (Quotient.exact hmn c).mp hm with ⟨k, hk⟩
    change RTree.node (A := dstAlpha) DstSym.f _ = dstAppF (dstChain k) (dstChain k) at hk
    simp only [dstAppF, RTree.node.injEq, heq_eq_eq, true_and] at hk
    have h0 : (dstChain n).size = (dstChain k).size := by
      simpa using congrArg RTree.size (congrFun hk ⟨0, by decide⟩)
    have h1 : (dstChain m).size = (dstChain k).size := by
      have hne : (⟨1, by decide⟩ : Fin (dstAlpha.rank DstSym.f)) ≠ ⟨0, by decide⟩ := by decide
      simpa [hne] using congrArg RTree.size (congrFun hk ⟨1, by decide⟩)
    rw [dstChain_size, dstChain_size] at h0 h1
    omega
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Boundary witness exercising decidable emptiness on both a nonempty automaton and an empty
automaton. -/
private example :
    ({ State := Fin 2, delta := fun _ _ => 0, accept := {0} } :
        TreeAutomaton srcAlpha).language.Nonempty ∧
    ¬ ({ State := Fin 2, delta := fun _ _ => 0, accept := {1} } :
        TreeAutomaton srcAlpha).language.Nonempty := by
  refine ⟨⟨srcLeaf, ?_⟩, ?_⟩
  · change (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
    exact Finset.mem_singleton_self 0
  · rw [TreeAutomaton.nonempty_language_iff]
    decide

end NonLinearCounterexample

end Cslib.Automata.Tree
