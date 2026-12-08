/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.SecondOrder.Existential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Logics.SecondOrder.Coloring
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Monadic existential second-order logic (`MonadicESO` / `MonadicNP`)

An existential second-order sentence (`Cslib.Logic.ESO.Sentence`) is **monadic**
(`Cslib.Logic.ESO.Sentence.IsMonadic`) when every existentially quantified relation variable has
arity `1` (ranging over subsets of the domain rather than higher-arity relations)
[Fagin1975], [Immerman1999].

This module defines monadic existential second-order definability on general finite relational
structures (`MonadicDefinable`, `MonadicCoDefinable`) and on finite simple graphs
(`MonadicGraphDefinable`, `ConnectedSimpleGraphs`), proves closure under first-order definability,
intersection, union, and isomorphism, and constructs the two positive definability witnesses needed
for Fagin's 1975 separation theorems:

1. **Disconnectedness is monadic `ESO`-definable (`Sentence.disconnected`,
   `monadicGraphDefinable_not_connected`, `monadicDefinable_compl_connectedSimpleGraphs`):**
   a simple graph is disconnected if and only if it is empty or admits a nonempty proper vertex
   subset `U` with no edges crossing between `U` and `Uᶜ` (a single unary relation variable).
2. **Connectivity is full `ESO`-definable (`Sentence.connected`,
   `definable_connectedSimpleGraphs`):**
   a finite simple graph is connected if and only if it is nonempty and admits a strict linear
   order `<` (a single binary relation variable) in which every non-minimum vertex has a `<`-smaller
   neighbor (witnessed in one direction by BFS distance with arbitrary tie-breaking, and verified
   in the converse by well-founded induction along `<`).

## Main definitions

* `Cslib.Logic.ESO.Sentence.IsMonadic`: all existentially quantified relation variables have
  arity `1`.
* `Cslib.Logic.ESO.MonadicDefinable`, `Cslib.Logic.ESO.MonadicCoDefinable`: monadic `ESO` and
  monadic co-`ESO` definability on finite structures.
* `Cslib.Logic.ESO.MonadicGraphDefinable`: monadic `ESO` definability of a simple-graph property.
* `Cslib.Logic.ESO.ConnectedSimpleGraphs`: the class of finite simple graphs that are connected,
  as `Bundled Language.graph.Structure`.
* `Cslib.Logic.ESO.Sentence.disconnected`, `Cslib.Logic.ESO.Sentence.connected`: the monadic
  sentence defining disconnected simple graphs and the binary-relation `ESO` sentence defining
  connected finite simple graphs.

## Main results

* `Cslib.Logic.ESO.MonadicDefinable.definable`, `.of_fo`, `.inter`, `.union`, `.isoClosed`:
  structural closure properties of monadic `ESO`.
* `Cslib.Logic.ESO.monadicGraphDefinable_not_connected`,
  `Cslib.Logic.ESO.monadicDefinable_compl_connectedSimpleGraphs`: disconnectedness is in
  `MonadicNP` (equivalently, connectivity is in `MonadicCoNP`) [Fagin1975].
* `Cslib.Logic.ESO.definable_connectedSimpleGraphs`: connectivity of finite simple graphs is
  definable in full `ESO`.

## References

* [R. Fagin, *Monadic Generalized Spectra*][Fagin1975]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
-/

public section

universe u v w

open FirstOrder Language Structure CategoryTheory BoundedFormula

namespace Cslib.Logic.ESO

/-! ### Monadic ESO sentences and definability -/

namespace Sentence

/-- An existential second-order sentence is **monadic** when every existentially quantified
relation variable has arity `1` (subsets of the domain) [Fagin1975]. -/
@[expose] def IsMonadic {L : Language.{u, v}} (Φ : Sentence L) : Prop :=
  ∀ i : Φ.Var, Φ.arity i = 1

theorem isMonadic_ofSentence {L : Language.{u, v}} (φ : L.Sentence) :
    (ofSentence φ).IsMonadic :=
  fun i => i.elim

theorem IsMonadic.inf {L : Language.{u, v}} {Φ Ψ : Sentence L}
    (hΦ : Φ.IsMonadic) (hΨ : Ψ.IsMonadic) : (Φ ⊓ Ψ).IsMonadic := by
  rintro (i | j)
  · exact hΦ i
  · exact hΨ j

theorem IsMonadic.sup {L : Language.{u, v}} {Φ Ψ : Sentence L}
    (hΦ : Φ.IsMonadic) (hΨ : Ψ.IsMonadic) : (Φ ⊔ Ψ).IsMonadic := by
  rintro (i | j)
  · exact hΦ i
  · exact hΨ j

end Sentence

/-- A class of structures is **monadic existential second-order definable** (`MonadicNP` /
monadic generalized spectrum [Fagin1975]) when some monadic `ESO` sentence holds in exactly its
finite members. -/
@[expose] def MonadicDefinable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : Sentence L, Φ.IsMonadic ∧ ∀ (M : Bundled.{w} L.Structure) [Finite M], M ∈ K ↔ Φ.Realize M

/-- A class of structures is **monadic co-`ESO` definable** (`MonadicCoNP`) when its complement is
monadic `ESO` definable. -/
@[expose] def MonadicCoDefinable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  MonadicDefinable Kᶜ

namespace MonadicDefinable

variable {L : Language.{u, v}} {K K₁ K₂ : Set (Bundled.{w} L.Structure)}

theorem definable (hK : MonadicDefinable K) : Definable K :=
  let ⟨Φ, _, hΦ⟩ := hK; ⟨Φ, hΦ⟩

theorem of_fo (hK : FO.Definable K) : MonadicDefinable K := by
  obtain ⟨φ, hφ⟩ := hK
  exact ⟨.ofSentence φ, Sentence.isMonadic_ofSentence φ,
    fun M _ => by rw [hφ M, Sentence.realize_ofSentence]⟩

theorem inter (h₁ : MonadicDefinable K₁) (h₂ : MonadicDefinable K₂) :
    MonadicDefinable (K₁ ∩ K₂) := by
  obtain ⟨Φ₁, hm₁, hΦ₁⟩ := h₁
  obtain ⟨Φ₂, hm₂, hΦ₂⟩ := h₂
  exact ⟨Φ₁ ⊓ Φ₂, hm₁.inf hm₂,
    fun M _ => by rw [Set.mem_inter_iff, hΦ₁ M, hΦ₂ M, Sentence.realize_inf]⟩

theorem union (h₁ : MonadicDefinable K₁) (h₂ : MonadicDefinable K₂) :
    MonadicDefinable (K₁ ∪ K₂) := by
  obtain ⟨Φ₁, hm₁, hΦ₁⟩ := h₁
  obtain ⟨Φ₂, hm₂, hΦ₂⟩ := h₂
  exact ⟨Φ₁ ⊔ Φ₂, hm₁.sup hm₂,
    fun M _ => by rw [Set.mem_union, hΦ₁ M, hΦ₂ M, Sentence.realize_sup]⟩

theorem isoClosed (hK : MonadicDefinable K) : IsoClosed K :=
  hK.definable.isoClosed

end MonadicDefinable

/-! ### Simple-graph monadic definability and the class of connected simple graphs -/

/-- A property `P` of finite simple graphs is **monadic `ESO`-definable** (`MonadicNP` on pure
simple graphs over `FirstOrder.Language.graph`, with no built-in order) when some monadic `ESO`
sentence over `Language.graph` holds on `G.structure` if and only if `P V G`. -/
@[expose] def MonadicGraphDefinable (P : ∀ V : Type, SimpleGraph V → Prop) : Prop :=
  ∃ Φ : Sentence Language.graph, Φ.IsMonadic ∧
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      (letI := G.structure; Φ.Realize V) ↔ P V G

/-- The class of connected finite simple graphs as `Language.graph`-structures. -/
@[expose] def ConnectedSimpleGraphs : Set (Bundled.{0} Language.graph.Structure) :=
  {M | ∃ G : SimpleGraph M.α, M.str = G.structure ∧ G.Connected}

theorem mem_connectedSimpleGraphs_of_structure {V : Type} (G : SimpleGraph V) :
    (⟨V, G.structure⟩ : Bundled.{0} Language.graph.Structure) ∈ ConnectedSimpleGraphs ↔
      G.Connected := by
  constructor
  · rintro ⟨G', hEq, hconn⟩
    have hG : G = G' := by
      ext u v
      have h := congrArg (fun (s : Language.graph.Structure V) => s.RelMap adj ![u, v]) hEq
      exact iff_of_eq h
    rwa [hG]
  · exact fun h => ⟨G, rfl, h⟩

/-! ### Witness 1: Disconnectedness is monadic `ESO`-definable -/

namespace Sentence

/-- The unary relation symbol of the cut subset `U` in `disconnected`. -/
private abbrev cutRel : (Language.graph.sum (varLanguage fun _ : Unit => 1)).Relations 1 :=
  Sum.inr ⟨(), rfl⟩

/-- The edge relation symbol in `disconnected`. -/
private abbrev discEdge : (Language.graph.sum (varLanguage fun _ : Unit => 1)).Relations 2 :=
  Sum.inl adj

/-- First-order matrix for disconnectedness: either the domain is empty, or `U` is a nonempty
proper subset with no edge crossing between `U` and `Uᶜ`. -/
private noncomputable def disconnectedMatrix :
    (Language.graph.sum (varLanguage fun _ : Unit => 1)).Sentence :=
  (∀' ∼((&0 : (Language.graph.sum (varLanguage fun _ : Unit => 1)).Term _) =' &0)) ⊔
    ((∃' cutRel.boundedFormula₁ &0) ⊓ (∃' ∼(cutRel.boundedFormula₁ &0)) ⊓
      ∀' ∀' (discEdge.boundedFormula₂ &0 &1 ⟹
        (cutRel.boundedFormula₁ &0 ⇔ cutRel.boundedFormula₁ &1)))

/-- Monadic `ESO` sentence holding on a simple graph `G` iff `¬ G.Connected`. -/
noncomputable def disconnected : Sentence Language.graph where
  Var := Unit
  arity := fun _ => 1
  matrix := disconnectedMatrix

theorem isMonadic_disconnected : disconnected.IsMonadic := fun _ => rfl

private theorem relMap_discEdge {M : Type w} [Language.graph.Structure M]
    (R : Unit → Set (Fin 1 → M)) (x : Fin 2 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (varLanguage.structure R)) 2 discEdge x ↔ RelMap adj x :=
  Iff.rfl

private theorem relMap_cutRel {M : Type w} [Language.graph.Structure M]
    (R : Unit → Set (Fin 1 → M)) (x : Fin 1 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (varLanguage.structure R)) 1 cutRel x ↔ x ∈ R () :=
  Iff.rfl

/-- `disconnected` holds on `G.structure` if and only if `¬ G.Connected`. -/
theorem realize_disconnected_structure_iff {V : Type w} (G : SimpleGraph V) :
    (letI := G.structure; disconnected.Realize V) ↔ ¬ G.Connected := by
  let _ := G.structure
  change (∃ R : Unit → Set (Fin 1 → V),
    letI := varLanguage.structure (arity := fun _ : Unit => 1) R
    V ⊨ disconnectedMatrix) ↔ ¬ G.Connected
  have hmat (R : Unit → Set (Fin 1 → V)) :
      (letI := varLanguage.structure (arity := fun _ : Unit => 1) R; V ⊨ disconnectedMatrix) ↔
        (∀ _ : V, False) ∨
          (((∃ x : V, ![x] ∈ R ()) ∧ (∃ y : V, ![y] ∉ R ())) ∧
            ∀ x y : V, G.Adj x y → (![x] ∈ R () ↔ ![y] ∈ R ())) := by
    let _ := varLanguage.structure (arity := fun _ : Unit => 1) R
    fo_simp [disconnectedMatrix, relMap_discEdge, relMap_cutRel,
      FirstOrder.Language.Sentence.Realize, BoundedFormula.realize_ex]
    rfl
  simp_rw [hmat]
  constructor
  · rintro ⟨R, hemp | ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hcut⟩⟩ hconn
    · exact hconn.nonempty.elim hemp
    · obtain ⟨p⟩ := hconn x y
      have hstay : ∀ {u v : V}, G.Walk u v → ![u] ∈ R () → ![v] ∈ R () := by
        intro u v p hu
        induction p with
        | nil => exact hu
        | cons huv _ ih => exact ih ((hcut _ _ huv).mp hu)
      exact hy (hstay p hx)
  · intro hnot
    by_cases hne : Nonempty V
    · have hnotpre : ¬ G.Preconnected := fun hpre => hnot ⟨hpre⟩
      rw [SimpleGraph.Preconnected] at hnotpre
      push Not at hnotpre
      obtain ⟨x, y, hxy⟩ := hnotpre
      refine ⟨fun _ => {t | G.Reachable x (t 0)}, Or.inr ⟨⟨⟨x, SimpleGraph.Reachable.refl x⟩,
        ⟨y, hxy⟩⟩, fun u v huv => ?_⟩⟩
      exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
    · refine ⟨fun _ => ∅, Or.inl fun v => hne ⟨v⟩⟩

end Sentence

/-- **Disconnectedness is monadic `ESO`-definable** (`Disconnected ∈ MonadicNP`) [Fagin1975]. -/
theorem monadicGraphDefinable_not_connected :
    MonadicGraphDefinable (fun _ G => ¬ G.Connected) :=
  ⟨Sentence.disconnected, Sentence.isMonadic_disconnected,
    fun _ _ G => Sentence.realize_disconnected_structure_iff G⟩

/-- **The complement of `ConnectedSimpleGraphs` is monadic `ESO`-definable**
(`ConnectedSimpleGraphs ∈ MonadicCoNP`) [Fagin1975]. -/
theorem monadicDefinable_compl_connectedSimpleGraphs :
    MonadicCoDefinable ConnectedSimpleGraphs := by
  have hsplit : ConnectedSimpleGraphsᶜ =
      {M : Bundled.{0} Language.graph.Structure | ¬ (M ⊨ Theory.simpleGraph)} ∪
        ({M : Bundled.{0} Language.graph.Structure | M ⊨ Theory.simpleGraph} ∩
          {M : Bundled.{0} Language.graph.Structure | Sentence.disconnected.Realize M}) := by
    ext M
    rcases M with ⟨α, str⟩
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hs : @Theory.Model Language.graph α str Theory.simpleGraph
    · let _ : Language.graph.Structure α := str
      have _ : α ⊨ Theory.simpleGraph := hs
      have hG : (Language.simpleGraphOfStructure α).structure = str :=
        Language.structure_simpleGraphOfStructure
      generalize Language.simpleGraphOfStructure α = G at hG
      subst hG
      rw [mem_connectedSimpleGraphs_of_structure]
      simp only [hs, not_true_eq_false, false_or, true_and]
      exact (Sentence.realize_disconnected_structure_iff G).symm
    · simp only [hs, not_false_eq_true, true_or, iff_true]
      rintro ⟨G, hG, -⟩
      dsimp only at hG
      rw [hG] at hs
      exact hs (Language.simpleGraph_model G)
  rw [MonadicCoDefinable, hsplit]
  have hnotSG : FO.Definable
      {M : Bundled.{0} Language.graph.Structure | ¬ (M ⊨ Theory.simpleGraph)} :=
    ⟨∼(adj.irreflexive ⊓ adj.symmetric), fun M _ => by simp [Theory.simpleGraph]⟩
  have hdisc : MonadicDefinable
      {M : Bundled.{0} Language.graph.Structure | Sentence.disconnected.Realize M} :=
    ⟨Sentence.disconnected, Sentence.isMonadic_disconnected, fun _ _ => Iff.rfl⟩
  exact (MonadicDefinable.of_fo hnotSG).union
    ((MonadicDefinable.of_fo FO.Definable.simpleGraph).inter hdisc)

/-! ### Witness 2: Connectivity is full `ESO`-definable (via one binary relation) -/

namespace Sentence

/-- The binary strict-order relation symbol in `connected`. -/
private abbrev ordRel : (Language.graph.sum (varLanguage fun _ : Unit => 2)).Relations 2 :=
  Sum.inr ⟨(), rfl⟩

/-- The edge relation symbol in `connected`. -/
private abbrev connEdge : (Language.graph.sum (varLanguage fun _ : Unit => 2)).Relations 2 :=
  Sum.inl adj

/-- First-order matrix asserting that `ordRel` is a strict linear order on a nonempty domain in
which every non-minimum vertex has a smaller adjacent neighbor. -/
private noncomputable def connectedMatrix :
    (Language.graph.sum (varLanguage fun _ : Unit => 2)).Sentence :=
  (∃' ((&0 : (Language.graph.sum (varLanguage fun _ : Unit => 2)).Term _) =' &0)) ⊓
    (∀' ∼(ordRel.boundedFormula₂ &0 &0)) ⊓
    (∀' ∀' ∀' (ordRel.boundedFormula₂ &0 &1 ⟹
      ordRel.boundedFormula₂ &1 &2 ⟹ ordRel.boundedFormula₂ &0 &2)) ⊓
    (∀' ∀' ((&0 =' &1) ⊔ ordRel.boundedFormula₂ &0 &1 ⊔ ordRel.boundedFormula₂ &1 &0)) ⊓
    (∀' ((∀' ((&1 =' &0) ⊔ ordRel.boundedFormula₂ &0 &1)) ⊔
      (∃' (ordRel.boundedFormula₂ &1 &0 ⊓ connEdge.boundedFormula₂ &1 &0))))

/-- Existential second-order sentence (using a single binary relation variable) defining
connectivity on finite simple graphs. -/
noncomputable def connected : Sentence Language.graph where
  Var := Unit
  arity := fun _ => 2
  matrix := connectedMatrix

private theorem relMap_connEdge {M : Type w} [Language.graph.Structure M]
    (R : Unit → Set (Fin 2 → M)) (x : Fin 2 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (varLanguage.structure R)) 2 connEdge x ↔ RelMap adj x :=
  Iff.rfl

private theorem relMap_ordRel {M : Type w} [Language.graph.Structure M]
    (R : Unit → Set (Fin 2 → M)) (x : Fin 2 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (varLanguage.structure R)) 2 ordRel x ↔ x ∈ R () :=
  Iff.rfl

private theorem connected_of_strictOrder_pred {V : Type w} [Finite V] {G : SimpleGraph V}
    {R : Unit → Set (Fin 2 → V)} (hne : ∃ _ : V, True)
    (hirr : ∀ x : V, ![x, x] ∉ R ())
    (htrans : ∀ x y z : V, ![x, y] ∈ R () → ![y, z] ∈ R () → ![x, z] ∈ R ())
    (htrich : ∀ x y : V, (x = y ∨ ![x, y] ∈ R ()) ∨ ![y, x] ∈ R ())
    (hstep : ∀ y : V, (∀ z : V, z = y ∨ ![y, z] ∈ R ()) ∨ ∃ x : V, ![x, y] ∈ R () ∧ G.Adj x y) :
    G.Connected := by
  obtain ⟨v₀, _⟩ := hne
  have : Nonempty V := ⟨v₀⟩
  let lt : V → V → Prop := fun x y => ![x, y] ∈ R ()
  have : IsTrans V lt := ⟨fun _ _ _ => htrans _ _ _⟩
  have : Std.Irrefl lt := ⟨hirr⟩
  have hwf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl lt
  obtain ⟨r, -, hr_min'⟩ := hwf.has_min Set.univ ⟨v₀, Set.mem_univ v₀⟩
  have hr_min : ∀ z : V, ¬ lt z r := fun z => hr_min' z (Set.mem_univ z)
  have hreach : ∀ y : V, G.Reachable r y := fun y => by
    induction y using hwf.induction with
    | h y ih =>
      by_cases hyr : y = r
      · rw [hyr]
      · rcases hstep y with hmin | ⟨x, hxy, hadj⟩
        · rcases hmin r with hr | hry
          · exact absurd hr.symm hyr
          · rcases htrich r y with (hr | hrlt) | hylt
            · exact absurd hr.symm hyr
            · exact absurd (htrans _ _ _ hry hrlt) (hirr y)
            · exact absurd hylt (hr_min y)
        · exact (ih x hxy).trans hadj.reachable
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

private theorem exists_dist_lt_adj {V : Type w} {G : SimpleGraph V} {r y : V}
    (hconn : G.Connected) (hyr : y ≠ r) :
    ∃ x : V, G.dist r x < G.dist r y ∧ G.Adj x y := by
  obtain ⟨p, hp⟩ := (hconn r y).exists_walk_length_eq_dist
  have hpos : 0 < p.length := by
    cases p with
    | nil => exact absurd rfl hyr
    | cons _ _ => simp
  cases hrev : p.reverse with
  | nil =>
    have : p.reverse.length = 0 := by rw [hrev]; rfl
    rw [SimpleGraph.Walk.length_reverse] at this
    omega
  | @cons _ x _ hyx q =>
    have hlen_q : q.length + 1 = G.dist r y := by
      have := congrArg SimpleGraph.Walk.length hrev
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
      omega
    have hdx_le : G.dist r x ≤ q.length := by
      simpa [SimpleGraph.Walk.length_reverse] using G.dist_le q.reverse
    exact ⟨x, by omega, hyx.symm⟩

private theorem exists_strictOrder_pred_of_connected {V : Type w} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ R : Unit → Set (Fin 2 → V),
      ((((∃ _ : V, True) ∧ (∀ x : V, ![x, x] ∉ R ())) ∧
        (∀ x y z : V, ![x, y] ∈ R () → ![y, z] ∈ R () → ![x, z] ∈ R ())) ∧
        (∀ x y : V, (x = y ∨ ![x, y] ∈ R ()) ∨ ![y, x] ∈ R ())) ∧
        (∀ y : V, (∀ z : V, z = y ∨ ![y, z] ∈ R ()) ∨
          ∃ x : V, ![x, y] ∈ R () ∧ G.Adj x y) := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  let _ := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let lt : V → V → Prop := fun x y =>
    G.dist r x < G.dist r y ∨ (G.dist r x = G.dist r y ∧ e x < e y)
  refine ⟨fun _ => {t | lt (t 0) (t 1)}, ⟨⟨⟨⟨r, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x h
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, lt] at h
    omega
  · intro x y z hxy hyz
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, lt] at hxy hyz ⊢
    omega
  · intro x y
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, lt]
    rcases lt_trichotomy (G.dist r x) (G.dist r y) with h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases lt_trichotomy (e x) (e y) with he | he | he
      · exact Or.inl (Or.inr (Or.inr ⟨h, he⟩))
      · exact Or.inl (Or.inl (e.injective he))
      · exact Or.inr (Or.inr ⟨h.symm, he⟩)
    · exact Or.inr (Or.inl h)
  · intro y
    by_cases hyr : y = r
    · subst hyr
      refine Or.inl fun z => ?_
      by_cases hzr : z = y
      · exact Or.inl hzr
      · refine Or.inr ?_
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, lt,
          SimpleGraph.dist_self]
        have hpos : 0 < G.dist y z :=
          Nat.pos_of_ne_zero fun h0 => hzr ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
            h0).resolve_right (not_not.mpr (hconn y z))).symm
        exact Or.inl hpos
    · obtain ⟨x, hlt, hadj⟩ := exists_dist_lt_adj hconn hyr
      refine Or.inr ⟨x, ?_, hadj⟩
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, lt]
      exact Or.inl hlt

/-- On any finite simple graph `G`, `Sentence.connected` holds iff `G.Connected`. -/
theorem realize_connected_structure_iff {V : Type w} [Finite V] (G : SimpleGraph V) :
    (letI := G.structure; connected.Realize V) ↔ G.Connected := by
  let _ := G.structure
  change (∃ R : Unit → Set (Fin 2 → V),
    letI := varLanguage.structure (arity := fun _ : Unit => 2) R
    V ⊨ connectedMatrix) ↔ G.Connected
  have hmat (R : Unit → Set (Fin 2 → V)) :
      (letI := varLanguage.structure (arity := fun _ : Unit => 2) R; V ⊨ connectedMatrix) ↔
        ((((∃ _ : V, True) ∧ (∀ x : V, ![x, x] ∉ R ())) ∧
          (∀ x y z : V, ![x, y] ∈ R () → ![y, z] ∈ R () → ![x, z] ∈ R ())) ∧
          (∀ x y : V, (x = y ∨ ![x, y] ∈ R ()) ∨ ![y, x] ∈ R ())) ∧
          (∀ y : V, (∀ z : V, z = y ∨ ![y, z] ∈ R ()) ∨
            ∃ x : V, ![x, y] ∈ R () ∧ G.Adj x y) := by
    let _ := varLanguage.structure (arity := fun _ : Unit => 2) R
    fo_simp [connectedMatrix, relMap_connEdge, relMap_ordRel,
      FirstOrder.Language.Sentence.Realize, BoundedFormula.realize_ex]
    rfl
  simp_rw [hmat]
  exact ⟨fun ⟨_, ⟨⟨⟨hne, hirr⟩, htrans⟩, htrich⟩, hstep⟩ =>
      connected_of_strictOrder_pred hne hirr htrans htrich hstep,
    exists_strictOrder_pred_of_connected⟩

end Sentence

/-- **Connectivity of finite simple graphs is definable in full `ESO`** (using one binary
relation variable). -/
theorem definable_connectedSimpleGraphs : Definable ConnectedSimpleGraphs := by
  obtain ⟨Φsg, hΦsg⟩ := Definable.of_fo FO.Definable.simpleGraph
  refine ⟨Φsg ⊓ Sentence.connected, fun M _ => ?_⟩
  rcases M with ⟨α, str⟩
  rw [Sentence.realize_inf, ← hΦsg ⟨α, str⟩]
  simp only [Set.mem_ofPred_eq]
  by_cases hs : @Theory.Model Language.graph α str Theory.simpleGraph
  · let _ : Language.graph.Structure α := str
    have _ : α ⊨ Theory.simpleGraph := hs
    have hG : (Language.simpleGraphOfStructure α).structure = str :=
      Language.structure_simpleGraphOfStructure
    generalize Language.simpleGraphOfStructure α = G at hG
    subst hG
    rw [mem_connectedSimpleGraphs_of_structure]
    simp only [hs, true_and]
    exact (Sentence.realize_connected_structure_iff G).symm
  · simp only [hs, false_and, iff_false]
    rintro ⟨G, hG, -⟩
    dsimp only at hG
    rw [hG] at hs
    exact hs (Language.simpleGraph_model G)

end Cslib.Logic.ESO
