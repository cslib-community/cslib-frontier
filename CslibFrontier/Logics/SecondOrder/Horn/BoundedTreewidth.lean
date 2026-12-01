/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.CategoryTheory.ConcreteCategory.Bundled
public import CslibFrontier.Logics.FirstOrder.Locality.Gaifman
public import CslibFrontier.Logics.SecondOrder.Horn
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted

/-!
# Canonical `(k + 1)`-Consistency Datalog for Oligomorphic Structures

For any oligomorphic relational structure `C` over a finite relational signature `L` and any
treewidth bound `k : ℕ`, the canonical `(k + 1)`-consistency Datalog program
`canonicalDatalog C holig k` is a quantifier-free positive-guarded `ESO.Horn.Sentence L` whose
predicates index finite sets of `Aut(C)`-orbits of tuples of length at most `k + 1`.

## Main definitions

* `Cslib.Logic.ESO.Horn.structTreewidth`: the treewidth of a relational structure (the treewidth
  of its Gaifman graph `Cslib.Logic.FO.Locality.gaifmanGraph`, truncating to `0` on infinite
  structures).
* `Cslib.Logic.ESO.Horn.sameOrbitSetoid` and `Cslib.Logic.ESO.Horn.IsOligomorphic`:
  automorphism-orbit equivalence on `n`-tuples and oligomorphicity.
* `Cslib.Logic.ESO.Horn.CSP`: the constraint satisfaction problem parametrized by a template
  structure `C`.
* `Cslib.Logic.ESO.Horn.canonicalDatalog`: the canonical `(k + 1)`-consistency Datalog program as
  a quantifier-free `ESO.Horn.Sentence L`.

## Main results

* `Cslib.Logic.ESO.Horn.canonicalDatalog_isQF`: every guard is quantifier-free.
* `Cslib.Logic.ESO.Horn.canonicalDatalog_of_hom`: inverse homomorphism preservation.
* `Cslib.Logic.ESO.Horn.canonicalDatalog_sound`: soundness on all structures homomorphic to `C`.
* `Cslib.Logic.ESO.Horn.canonicalDatalog_complete_of_treewidth_le`: completeness on finite
  structures of treewidth at most `k`.
* `Cslib.Logic.ESO.Horn.canonicalDatalog_iff_of_homEquiv_treewidth_le`: exact characterization of
  `CSP L C` on finite structures homomorphically equivalent to a finite structure of treewidth at
  most `k`.
* `Cslib.Logic.ESO.Horn.canonicalDatalog_iff_of_treewidth_le`: exact characterization of `CSP L C`
  on finite structures of treewidth at most `k`.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], §4.1 (Definition 4.1), for the
  Gaifman graph (`Cslib.Logic.FO.Locality.gaifmanGraph`).
* [N. Robertson and P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986] and [M. Cygan et al., *Parameterized Algorithms*, Section
  7.2][CyganEtAl2015], for tree decompositions and treewidth.
* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.3, for the
  quantifier-free `Cslib.Logic.ESO.Horn.Sentence` target representation.
* The canonical `(k + 1)`-consistency Datalog completeness argument for oligomorphic templates via
  rooted tree decompositions is a self-contained formalization (specific primary-paper theorem
  locators are not cited here).
-/

public section

universe u v

open FirstOrder Language Structure CategoryTheory
open Cslib.Logic

namespace Cslib.Logic.ESO.Horn

/-- The treewidth of a relational structure `M` is the treewidth of its Gaifman graph
(`Cslib.Logic.FO.Locality.gaifmanGraph`). Matching `SimpleGraph.treewidth`, this gives the
textbook treewidth on finite structures and truncates to `0` on infinite structures. -/
@[expose]
noncomputable def structTreewidth {L : Language.{u, v}} (M : Type*) [L.Structure M] : ℕ :=
  (FO.Locality.gaifmanGraph L M).treewidth

/-- The equivalence relation of lying in the same `Aut(M)`-orbit on `n`-tuples `Fin n → M`. -/
@[expose]
def sameOrbitSetoid (L : Language.{u, v}) (M : Type*) [L.Structure M] (n : ℕ) :
    Setoid (Fin n → M) where
  r a b := ∃ g : M ≃[L] M, g ∘ a = b
  iseqv :=
    { refl := fun a => ⟨FirstOrder.Language.Equiv.refl L M, rfl⟩
      symm := by
        rintro a b ⟨g, rfl⟩
        exact ⟨g.symm, funext fun i => g.symm_apply_apply (a i)⟩
      trans := by
        rintro a b c ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₂.comp g₁, rfl⟩ }

/-- An `L`-structure `M` is oligomorphic if `Aut(M)` has finitely many orbits on `M^n` for every
`n : ℕ`. -/
@[expose]
def IsOligomorphic (L : Language.{u, v}) (M : Type*) [L.Structure M] : Prop :=
  ∀ n : ℕ, Finite (Quotient (sameOrbitSetoid L M n))

/-- The constraint satisfaction problem `CSP L C`: the class of all finite `L`-structures admitting
an `L`-homomorphism to `C`. -/
@[expose]
def CSP (L : Language.{u, v}) (C : Type) [L.Structure C] : Set (Bundled.{0} L.Structure) :=
  { A | Finite A ∧ Nonempty (A →[L] C) }

section CanonicalDatalog

variable {L : Language.{u, v}} [L.IsRelational] [Finite (Σ n, L.Relations n)]

private abbrev OrbitSpace (L : Language.{u, v}) (C : Type) [L.Structure C] (m : ℕ) : Type :=
  Quotient (sameOrbitSetoid L C m)

private def orbitComp {C : Type} [L.Structure C] {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂) :
    OrbitSpace L C m₂ → OrbitSpace L C m₁ :=
  Quotient.map (fun c => c ∘ f) fun c₁ c₂ ⟨g, hg⟩ => ⟨g, by rw [← hg]; rfl⟩

omit [L.IsRelational] [Finite (Σ n, L.Relations n)] in
private lemma orbitComp_mk {C : Type} [L.Structure C] {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    (c : Fin m₂ → C) :
    orbitComp f (Quotient.mk (sameOrbitSetoid L C m₂) c) =
      Quotient.mk (sameOrbitSetoid L C m₁) (c ∘ f) := rfl

private def orbitEq {C : Type} [L.Structure C] {m : ℕ} (i j : Fin m) :
    OrbitSpace L C m → Prop :=
  Quotient.lift (fun c : Fin m → C => c i = c j) fun c₁ c₂ ⟨g, hg⟩ => propext <| by
    rw [← hg]
    exact ⟨fun h => congrArg g h, fun h => g.injective h⟩

private def orbitRel {C : Type} [L.Structure C] {m n : ℕ} (r : L.Relations n)
    (π : Fin n → Fin m) : OrbitSpace L C m → Prop :=
  Quotient.lift (fun c : Fin m → C => RelMap r (c ∘ π)) fun c₁ c₂ ⟨g, hg⟩ => propext <| by
    rw [← hg]
    change RelMap r (c₁ ∘ π) ↔ RelMap r (g ∘ (c₁ ∘ π))
    exact (g.map_rel r (c₁ ∘ π)).symm

private abbrev DatalogVar (L : Language.{u, v}) (C : Type) [L.Structure C] (k : ℕ) : Type :=
  Σ m : Fin (k + 2), Finset (OrbitSpace L C m.val)

private abbrev datalogArity (L : Language.{u, v}) (C : Type) [L.Structure C] (k : ℕ) :
    DatalogVar L C k → ℕ :=
  fun p => p.1.val

@[instance_reducible]
private noncomputable def orbitFintype (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (m : ℕ) : Fintype (OrbitSpace L C m) :=
  @Fintype.ofFinite _ (holig m)

private def datalogAtomId (C : Type) [L.Structure C] (k : ℕ)
    (m : Fin (k + 2)) (S : Finset (OrbitSpace L C m.val)) :
    ESO.Horn.Atom (datalogArity L C k) (Fin m.val) :=
  ⟨⟨m, S⟩, id⟩

private noncomputable def initUnivClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) :
    List (ESO.Horn.Clause L (datalogArity L C k)) :=
  letI := orbitFintype C holig
  (Finset.univ : Finset (Fin (k + 2))).toList.map fun m =>
    ⟨m.val, ⊤, [], some (datalogAtomId C k m Finset.univ)⟩

private noncomputable def initEqClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) :
    List (ESO.Horn.Clause L (datalogArity L C k)) :=
  letI := Classical.propDecidable
  letI := orbitFintype C holig
  ((Finset.univ : Finset (Fin (k + 2))).toList).flatMap fun m =>
    ((Finset.univ : Finset (Fin m.val × Fin m.val)).toList).map fun ij =>
      ⟨m.val, (Term.var ij.1).equal (Term.var ij.2), [],
        some (datalogAtomId C k m (Finset.univ.filter (orbitEq ij.1 ij.2)))⟩

private noncomputable def initRelClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) :
    List (ESO.Horn.Clause L (datalogArity L C k)) :=
  letI := Classical.propDecidable
  letI := orbitFintype C holig
  letI : Fintype (Σ n, L.Relations n) := Fintype.ofFinite _
  ((Finset.univ : Finset (Fin (k + 2))).toList).flatMap fun m =>
    ((Finset.univ : Finset (Σ n, L.Relations n)).toList).flatMap fun r =>
      ((Finset.univ : Finset (Fin r.1 → Fin m.val)).toList).map fun π =>
        ⟨m.val, Relations.formula r.2 (Term.var ∘ π), [],
          some (datalogAtomId C k m (Finset.univ.filter (orbitRel r.2 π)))⟩

private noncomputable def meetClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) :
    List (ESO.Horn.Clause L (datalogArity L C k)) :=
  letI := Classical.propDecidable
  letI := orbitFintype C holig
  ((Finset.univ : Finset (Fin (k + 2))).toList).flatMap fun m =>
    ((Finset.univ : Finset (Finset (OrbitSpace L C m.val) ×
        Finset (OrbitSpace L C m.val))).toList).map fun p =>
      ⟨m.val, ⊤, [datalogAtomId C k m p.1, datalogAtomId C k m p.2],
        some (datalogAtomId C k m (p.1 ∩ p.2))⟩

private noncomputable def pullClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) :
    List (ESO.Horn.Clause L (datalogArity L C k)) :=
  letI := Classical.propDecidable
  letI := orbitFintype C holig
  ((Finset.univ : Finset (Fin (k + 2) × Fin (k + 2))).toList).flatMap fun mm =>
    ((Finset.univ : Finset ((Fin mm.1.val → Fin mm.2.val) ×
        Finset (OrbitSpace L C mm.1.val))).toList).map fun p =>
      ⟨mm.2.val, ⊤, [⟨⟨mm.1, p.2⟩, p.1⟩],
        some (datalogAtomId C k mm.2 (Finset.univ.filter fun o => orbitComp p.1 o ∈ p.2))⟩

private noncomputable def pushClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) :
    List (ESO.Horn.Clause L (datalogArity L C k)) :=
  letI := Classical.propDecidable
  letI := orbitFintype C holig
  ((Finset.univ : Finset (Fin (k + 2) × Fin (k + 2))).toList).flatMap fun mm =>
    ((Finset.univ : Finset ((Fin mm.1.val → Fin mm.2.val) ×
        Finset (OrbitSpace L C mm.2.val))).toList).map fun p =>
      ⟨mm.2.val, ⊤, [datalogAtomId C k mm.2 p.2],
        some ⟨⟨mm.1, p.2.image (orbitComp p.1)⟩, p.1⟩⟩

private def goalClause (C : Type) [L.Structure C] (k : ℕ) :
    ESO.Horn.Clause L (datalogArity L C k) :=
  ⟨0, ⊤, [datalogAtomId C k ⟨0, Nat.zero_lt_succ _⟩ ∅], none⟩

/-- The canonical `(k + 1)`-consistency Datalog program for an oligomorphic structure `C` and
treewidth bound `k`, represented as a quantifier-free positive-guarded `ESO.Horn.Sentence L`. -/
noncomputable def canonicalDatalog (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) : ESO.Horn.Sentence L where
  Var := DatalogVar L C k
  finite := by
    let _ := orbitFintype C holig
    infer_instance
  arity := datalogArity L C k
  clauses :=
    initUnivClauses C holig k ++ initEqClauses C holig k ++ initRelClauses C holig k ++
      meetClauses C holig k ++ pullClauses C holig k ++ pushClauses C holig k ++ [goalClause C k]

omit [L.IsRelational] in
private lemma mem_clauses_aux (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    cl ∈ initUnivClauses C holig k ++ initEqClauses C holig k ++ initRelClauses C holig k ++
      meetClauses C holig k ++ pullClauses C holig k ++ pushClauses C holig k ++
      [goalClause C k] ↔
      cl ∈ initUnivClauses C holig k ∨ cl ∈ initEqClauses C holig k ∨
      cl ∈ initRelClauses C holig k ∨ cl ∈ meetClauses C holig k ∨
      cl ∈ pullClauses C holig k ∨ cl ∈ pushClauses C holig k ∨
      cl = goalClause C k := by
  simp only [List.mem_append, List.mem_singleton, or_assoc]

omit [L.IsRelational] [Finite (Σ n, L.Relations n)] in
private lemma mem_initUnivClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    let _ := orbitFintype C holig
    cl ∈ initUnivClauses C holig k ↔
      ∃ m : Fin (k + 2), cl = ⟨m.val, ⊤, [], some (datalogAtomId C k m Finset.univ)⟩ := by
  dsimp only
  let _ := orbitFintype C holig
  unfold initUnivClauses
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]

omit [L.IsRelational] [Finite (Σ n, L.Relations n)] in
private lemma mem_initEqClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    let _ := Classical.propDecidable
    let _ := orbitFintype C holig
    cl ∈ initEqClauses C holig k ↔
      ∃ (m : Fin (k + 2)) (ij : Fin m.val × Fin m.val),
        cl = ⟨m.val, (Term.var ij.1).equal (Term.var ij.2), [],
          some (datalogAtomId C k m (Finset.univ.filter (orbitEq ij.1 ij.2)))⟩ := by
  dsimp only
  let _ := Classical.propDecidable
  let _ := orbitFintype C holig
  unfold initEqClauses
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]

omit [L.IsRelational] in
private lemma mem_initRelClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    let _ := Classical.propDecidable
    let _ := orbitFintype C holig
    cl ∈ initRelClauses C holig k ↔
      ∃ (m : Fin (k + 2)) (r : Σ n, L.Relations n) (π : Fin r.1 → Fin m.val),
        cl = ⟨m.val, Relations.formula r.2 (Term.var ∘ π), [],
          some (datalogAtomId C k m (Finset.univ.filter (orbitRel r.2 π)))⟩ := by
  dsimp only
  let _ := Classical.propDecidable
  let _ := orbitFintype C holig
  unfold initRelClauses
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]

omit [L.IsRelational] [Finite (Σ n, L.Relations n)] in
private lemma mem_meetClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    let _ := Classical.propDecidable
    cl ∈ meetClauses C holig k ↔
      ∃ (m : Fin (k + 2))
        (p : Finset (OrbitSpace L C m.val) × Finset (OrbitSpace L C m.val)),
        cl = ⟨m.val, ⊤, [datalogAtomId C k m p.1, datalogAtomId C k m p.2],
          some (datalogAtomId C k m (p.1 ∩ p.2))⟩ := by
  dsimp only
  let _ := Classical.propDecidable
  unfold meetClauses
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]

omit [L.IsRelational] [Finite (Σ n, L.Relations n)] in
private lemma mem_pullClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    let _ := Classical.propDecidable
    let _ := orbitFintype C holig
    cl ∈ pullClauses C holig k ↔
      ∃ (mm : Fin (k + 2) × Fin (k + 2))
        (p : (Fin mm.1.val → Fin mm.2.val) × Finset (OrbitSpace L C mm.1.val)),
        cl = ⟨mm.2.val, ⊤, [⟨⟨mm.1, p.2⟩, p.1⟩],
          some (datalogAtomId C k mm.2
            (Finset.univ.filter fun o => orbitComp p.1 o ∈ p.2))⟩ := by
  dsimp only
  let _ := Classical.propDecidable
  let _ := orbitFintype C holig
  unfold pullClauses
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]

omit [L.IsRelational] [Finite (Σ n, L.Relations n)] in
private lemma mem_pushClauses (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ)
    (cl : ESO.Horn.Clause L (datalogArity L C k)) :
    let _ := Classical.propDecidable
    cl ∈ pushClauses C holig k ↔
      ∃ (mm : Fin (k + 2) × Fin (k + 2))
        (p : (Fin mm.1.val → Fin mm.2.val) × Finset (OrbitSpace L C mm.2.val)),
        cl = ⟨mm.2.val, ⊤, [datalogAtomId C k mm.2 p.2],
          some ⟨⟨mm.1, p.2.image (orbitComp p.1)⟩, p.1⟩⟩ := by
  dsimp only
  let _ := Classical.propDecidable
  unfold pushClauses
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]

omit [L.IsRelational] in
/-- Every guard of `canonicalDatalog C holig k` is quantifier-free. -/
theorem canonicalDatalog_isQF (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) : (canonicalDatalog C holig k).IsQF := by
  intro cl hcl
  have hcl' := (mem_clauses_aux C holig k cl).mp hcl
  rcases hcl' with h | h | h | h | h | h | h
  · rcases (mem_initUnivClauses C holig k cl).mp h with ⟨_, rfl⟩
    exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  · rcases (mem_initEqClauses C holig k cl).mp h with ⟨_, _, rfl⟩
    exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
  · rcases (mem_initRelClauses C holig k cl).mp h with ⟨_, _, _, rfl⟩
    exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)
  · rcases (mem_meetClauses C holig k cl).mp h with ⟨_, _, rfl⟩
    exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  · rcases (mem_pullClauses C holig k cl).mp h with ⟨_, _, rfl⟩
    exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  · rcases (mem_pushClauses C holig k cl).mp h with ⟨_, _, rfl⟩
    exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  · subst h
    exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum

omit [L.IsRelational] in
/-- Inverse homomorphism preservation for `canonicalDatalog C holig k`. -/
theorem canonicalDatalog_of_hom (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) {A A' : Type} [L.Structure A] [L.Structure A']
    (g : A →[L] A') (hA' : (canonicalDatalog C holig k).Realize A') :
    (canonicalDatalog C holig k).Realize A := by
  obtain ⟨R', hR'⟩ := hA'
  refine ⟨fun p => {x | g ∘ x ∈ R' p}, fun cl hcl v hguard hbody => ?_⟩
  have hguard' : cl.guard.Realize (g ∘ v) := by
    have hcl' := (mem_clauses_aux C holig k cl).mp hcl
    rcases hcl' with h | h | h | h | h | h | h
    · rcases (mem_initUnivClauses C holig k cl).mp h with ⟨_, rfl⟩
      exact Formula.realize_top.mpr True.intro
    · rcases (mem_initEqClauses C holig k cl).mp h with ⟨_, _, rfl⟩
      simp only [Formula.realize_equal, Term.realize_var, Function.comp_apply] at hguard ⊢
      exact congrArg g hguard
    · rcases (mem_initRelClauses C holig k cl).mp h with ⟨_, _, _, rfl⟩
      simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
        Term.realize_relabel, Sum.elim_inl, Function.comp_apply, Term.realize_var] at hguard ⊢
      exact g.map_rel _ _ hguard
    · rcases (mem_meetClauses C holig k cl).mp h with ⟨_, _, rfl⟩
      exact Formula.realize_top.mpr True.intro
    · rcases (mem_pullClauses C holig k cl).mp h with ⟨_, _, rfl⟩
      exact Formula.realize_top.mpr True.intro
    · rcases (mem_pushClauses C holig k cl).mp h with ⟨_, _, rfl⟩
      exact Formula.realize_top.mpr True.intro
    · subst h; exact Formula.realize_top.mpr True.intro
  have hbody' : ∀ a ∈ cl.body, a.Holds R' (g ∘ v) := fun a ha => by
    have h := hbody a ha
    simpa only [ESO.Horn.Atom.Holds, Set.mem_ofPred_eq, Function.comp_assoc] using h
  have hres := hR' cl hcl (g ∘ v) hguard' hbody'
  cases hh : cl.head with
  | none =>
    rw [hh] at hres
    exact hres
  | some a =>
    rw [hh] at hres
    simpa only [ESO.Horn.Atom.Holds, Set.mem_ofPred_eq, Function.comp_assoc] using hres

omit [L.IsRelational] in
/-- Soundness of `canonicalDatalog`: if `A` admits a homomorphism to `C`, then
`canonicalDatalog C holig k` holds in `A`. -/
theorem canonicalDatalog_sound (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) {A : Type} [L.Structure A]
    (h : A →[L] C) : (canonicalDatalog C holig k).Realize A := by
  let _ := Classical.propDecidable
  let _ := orbitFintype C holig
  let R : ∀ p : DatalogVar L C k, Set (Fin p.1.val → A) :=
    fun p => {x | Quotient.mk (sameOrbitSetoid L C p.1.val) (h ∘ x) ∈ p.2}
  refine ⟨R, ?_⟩
  change ∀ cl : ESO.Horn.Clause L (datalogArity L C k),
    cl ∈ initUnivClauses C holig k ++ initEqClauses C holig k ++ initRelClauses C holig k ++
      meetClauses C holig k ++ pullClauses C holig k ++ pushClauses C holig k ++
      [goalClause C k] → cl.Holds R
  intro cl hcl v hguard hbody
  have hcl' := (mem_clauses_aux C holig k cl).mp hcl
  rcases hcl' with hc | hc | hc | hc | hc | hc | hc
  · rcases (mem_initUnivClauses C holig k cl).mp hc with ⟨m, rfl⟩
    exact @Finset.mem_univ _ (orbitFintype C holig m.val) _
  · rcases (mem_initEqClauses C holig k cl).mp hc with ⟨m, ij, rfl⟩
    simp only [Formula.realize_equal, Term.realize_var] at hguard
    dsimp only [Option.elim, ESO.Horn.Atom.Holds, datalogAtomId, R]
    rw [Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, congrArg h hguard⟩
  · rcases (mem_initRelClauses C holig k cl).mp hc with ⟨m, r, π, rfl⟩
    simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
      Term.realize_relabel, Sum.elim_inl, Function.comp_apply, Term.realize_var] at hguard
    dsimp only [Option.elim, ESO.Horn.Atom.Holds, datalogAtomId, R]
    rw [Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h.map_rel r.2 (v ∘ π) hguard⟩
  · rcases (mem_meetClauses C holig k cl).mp hc with ⟨m, p, rfl⟩
    have h1 := hbody _ List.mem_cons_self
    have h2 := hbody _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [Option.elim, ESO.Horn.Atom.Holds, datalogAtomId, R]
    rw [Set.mem_ofPred_eq, Finset.mem_inter]
    exact ⟨h1, h2⟩
  · rcases (mem_pullClauses C holig k cl).mp hc with ⟨mm, p, rfl⟩
    have h1 := hbody _ List.mem_cons_self
    dsimp only [Option.elim, ESO.Horn.Atom.Holds, datalogAtomId, R]
    rw [Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h1⟩
  · rcases (mem_pushClauses C holig k cl).mp hc with ⟨mm, p, rfl⟩
    have h1 := hbody _ List.mem_cons_self
    dsimp only [Option.elim, ESO.Horn.Atom.Holds, datalogAtomId, R]
    rw [Set.mem_ofPred_eq, Finset.mem_image]
    exact ⟨Quotient.mk (sameOrbitSetoid L C mm.2.val) (h ∘ v), h1, rfl⟩
  · subst hc
    have h1 := hbody _ List.mem_cons_self
    exact Finset.notMem_empty _ h1

/-- Completeness of `canonicalDatalog` on bounded-treewidth structures: if `A` is a finite
`L`-structure of treewidth at most `k` satisfying `canonicalDatalog C holig k`, then there exists
a homomorphism `A →[L] C`. -/
theorem canonicalDatalog_complete_of_treewidth_le (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) {A : Type} [L.Structure A] [Finite A]
    (htw : structTreewidth (L := L) A ≤ k)
    (hreal : (canonicalDatalog C holig k).Realize A) : Nonempty (A →[L] C) := by
  let _ := Classical.propDecidable
  let _ := orbitFintype C holig
  let _ : Fintype (Σ n, L.Relations n) := Fintype.ofFinite _
  obtain ⟨R, hR⟩ := hreal
  have htop {m : ℕ} (v : Fin m → A) : (⊤ : L.Formula (Fin m)).Realize v :=
    Formula.realize_top.mpr trivial
  -- The derived relations are closed under the rules of the program.
  have hUniv (m : Fin (k + 2)) (v : Fin m.val → A) : v ∈ R ⟨m, Finset.univ⟩ :=
    hR _ ((mem_clauses_aux C holig k _).mpr <| .inl <|
      (mem_initUnivClauses C holig k _).mpr ⟨m, rfl⟩) v (htop v) nofun
  have hRelRule (m : Fin (k + 2)) (r : Σ n, L.Relations n) (π : Fin r.1 → Fin m.val)
      (v : Fin m.val → A) (hrel : RelMap r.2 (v ∘ π)) :
      v ∈ R ⟨m, Finset.univ.filter (orbitRel r.2 π)⟩ :=
    hR _ ((mem_clauses_aux C holig k _).mpr <| .inr <| .inr <| .inl <|
      (mem_initRelClauses C holig k _).mpr ⟨m, r, π, rfl⟩) v (by
        simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
          Term.realize_relabel, Sum.elim_inl, Function.comp_apply, Term.realize_var]
        exact hrel) nofun
  have hMeet (m : Fin (k + 2)) (S₁ S₂ : Finset (OrbitSpace L C m.val)) (v : Fin m.val → A)
      (h₁ : v ∈ R ⟨m, S₁⟩) (h₂ : v ∈ R ⟨m, S₂⟩) : v ∈ R ⟨m, S₁ ∩ S₂⟩ :=
    hR _ ((mem_clauses_aux C holig k _).mpr <| .inr <| .inr <| .inr <| .inl <|
      (mem_meetClauses C holig k _).mpr ⟨m, (S₁, S₂), rfl⟩) v (htop v)
      (List.forall_mem_cons.mpr ⟨h₁, List.forall_mem_singleton.mpr h₂⟩)
  have hPull (m₁ m₂ : Fin (k + 2)) (f : Fin m₁.val → Fin m₂.val)
      (S₁ : Finset (OrbitSpace L C m₁.val)) (v : Fin m₂.val → A) (hv : v ∘ f ∈ R ⟨m₁, S₁⟩) :
      v ∈ R ⟨m₂, Finset.univ.filter fun o => orbitComp f o ∈ S₁⟩ :=
    hR _ ((mem_clauses_aux C holig k _).mpr <| .inr <| .inr <| .inr <| .inr <| .inl <|
      (mem_pullClauses C holig k _).mpr ⟨(m₁, m₂), (f, S₁), rfl⟩) v (htop v)
      (List.forall_mem_singleton.mpr hv)
  have hPush (m₁ m₂ : Fin (k + 2)) (f : Fin m₁.val → Fin m₂.val)
      (S₂ : Finset (OrbitSpace L C m₂.val)) (v : Fin m₂.val → A) (hv : v ∈ R ⟨m₂, S₂⟩) :
      v ∘ f ∈ R ⟨m₁, S₂.image (orbitComp f)⟩ :=
    hR _ ((mem_clauses_aux C holig k _).mpr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
      (mem_pushClauses C holig k _).mpr ⟨(m₁, m₂), (f, S₂), rfl⟩) v (htop v)
      (List.forall_mem_singleton.mpr hv)
  have hGoal (v : Fin 0 → A) : v ∉ R ⟨⟨0, Nat.zero_lt_succ _⟩, ∅⟩ := fun hv =>
    hR _ ((mem_clauses_aux C holig k _).mpr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr rfl)
      v (htop v) (List.forall_mem_singleton.mpr hv)
  -- The orbits allowed for a tuple: the least set derived for it.
  let Allowed (m : Fin (k + 2)) (v : Fin m.val → A) : Finset (OrbitSpace L C m.val) :=
    (Finset.univ.filter fun S : Finset (OrbitSpace L C m.val) => v ∈ R ⟨m, S⟩).inf id
  have hAllowed_sub (m : Fin (k + 2)) (v : Fin m.val → A) (S : Finset (OrbitSpace L C m.val))
      (hS : v ∈ R ⟨m, S⟩) : Allowed m v ⊆ S :=
    Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  have hAllowed_mem (m : Fin (k + 2)) (v : Fin m.val → A) : v ∈ R ⟨m, Allowed m v⟩ :=
    Finset.inf_induction (hUniv m v) (fun S₁ h₁ S₂ h₂ => hMeet m S₁ S₂ v h₁ h₂)
      fun S hS => (Finset.mem_filter.mp hS).2
  have hAllowed_nonempty (m : Fin (k + 2)) (v : Fin m.val → A) : (Allowed m v).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hp := hPush ⟨0, Nat.zero_lt_succ _⟩ m Fin.elim0 (Allowed m v) v (hAllowed_mem m v)
    rw [hemp, Finset.image_empty] at hp
    exact hGoal (v ∘ Fin.elim0) hp
  have hAllowed_pull (m₁ m₂ : Fin (k + 2)) (f : Fin m₁.val → Fin m₂.val) (v : Fin m₂.val → A)
      (o : OrbitSpace L C m₂.val) (ho : o ∈ Allowed m₂ v) : orbitComp f o ∈ Allowed m₁ (v ∘ f) :=
    (Finset.mem_filter.mp (hAllowed_sub m₂ v _
      (hPull m₁ m₂ f _ v (hAllowed_mem m₁ (v ∘ f))) ho)).2
  -- An allowed assignment of a subtuple extends to an allowed assignment of the whole tuple.
  have hExtend (m₁ m₂ : Fin (k + 2)) (f : Fin m₁.val → Fin m₂.val) (v : Fin m₂.val → A)
      (c : Fin m₁.val → C) (hc : Quotient.mk _ c ∈ Allowed m₁ (v ∘ f)) :
      ∃ c' : Fin m₂.val → C, Quotient.mk _ c' ∈ Allowed m₂ v ∧ c' ∘ f = c := by
    obtain ⟨o, ho, hoc⟩ := Finset.mem_image.mp
      (hAllowed_sub m₁ (v ∘ f) _ (hPush m₁ m₂ f _ v (hAllowed_mem m₂ v)) hc)
    obtain ⟨c₀, rfl⟩ := Quotient.exists_rep o
    obtain ⟨α, hα⟩ := Quotient.exact hoc
    refine ⟨α ∘ c₀, ?_, hα⟩
    rwa [← Quotient.sound (s := sameOrbitSetoid L C m₂.val) ⟨α, rfl⟩]
  -- Glue allowed assignments of the bags of a rooted tree decomposition of width at most `k`.
  obtain ⟨N, T, hTwidth⟩ := SimpleGraph.treewidth_le_iff_exists_rooted.mp htw
  have hcard_lt {s : Finset A} (i : Fin (N + 1)) (hs : s ⊆ T.bag i) : s.card < k + 2 :=
    Nat.lt_succ_of_le ((Finset.card_le_card hs).trans (T.width_le_iff.mp hTwidth i))
  let bagLen (i : Fin (N + 1)) : Fin (k + 2) := ⟨(T.bag i).card, hcard_lt i subset_rfl⟩
  let bagEnum (i : Fin (N + 1)) : Fin (bagLen i).val ≃ T.bag i := (T.bag i).equivFin.symm
  let bagTuple (i : Fin (N + 1)) : Fin (bagLen i).val → A := fun t => (bagEnum i t).val
  obtain ⟨g, hg⟩ := T.exists_forall_of_extend
    (P := fun i f => Quotient.mk _ (f ∘ bagEnum i) ∈ Allowed (bagLen i) (bagTuple i))
    (by
      obtain ⟨o, ho⟩ := hAllowed_nonempty (bagLen 0) (bagTuple 0)
      obtain ⟨c, rfl⟩ := Quotient.exists_rep o
      exact ⟨c ∘ (bagEnum 0).symm, by rwa [Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]⟩)
    (fun i _ fp hfp => by
      -- The bags of `i` and its parent `p` share the tuple enumerating `I = bag i ∩ bag p`.
      let p := T.parent i
      let I := T.bag i ∩ T.bag p
      let mI : Fin (k + 2) := ⟨I.card, hcard_lt i Finset.inter_subset_left⟩
      let enumI : Fin mI.val ≃ I := I.equivFin.symm
      let fIi : Fin mI.val → Fin (bagLen i).val := fun t =>
        (bagEnum i).symm ⟨(enumI t).val, (Finset.mem_inter.mp (enumI t).property).1⟩
      let fIp : Fin mI.val → Fin (bagLen p).val := fun t =>
        (bagEnum p).symm ⟨(enumI t).val, (Finset.mem_inter.mp (enumI t).property).2⟩
      have htuple : bagTuple i ∘ fIi = bagTuple p ∘ fIp := funext fun t => by
        simp only [Function.comp_apply, bagTuple, fIi, fIp, Equiv.apply_symm_apply]
      have hc := hAllowed_pull mI (bagLen p) fIp (bagTuple p) _ hfp
      rw [← htuple] at hc
      obtain ⟨c', hc', hc'f⟩ := hExtend mI (bagLen i) fIi (bagTuple i) _ hc
      refine ⟨c' ∘ (bagEnum i).symm, by rwa [Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id], fun a hai hap => ?_⟩
      have h := congrFun hc'f (enumI.symm ⟨a, Finset.mem_inter.mpr ⟨hai, hap⟩⟩)
      simpa only [Function.comp_apply, fIi, fIp, p, Equiv.apply_symm_apply] using h)
  -- Every relation tuple of `A` is a clique of the Gaifman graph, hence lies in a single bag.
  refine ⟨{ toFun := g, map_fun' := fun fn => isEmptyElim fn, map_rel' := fun {n} r x hx => ?_ }⟩
  let K : Finset A := Finset.univ.image x
  have hKclique : (FO.Locality.gaifmanGraph L A).IsClique (K : Set A) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨t₁, _, rfl⟩ := hu
    obtain ⟨t₂, _, rfl⟩ := hv
    exact FO.Locality.gaifmanGraph_adj.mpr ⟨huv, n, r, x, hx, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
  obtain ⟨i, hiK⟩ := T.exists_subset_bag_of_isClique hKclique
  have hx_mem (t : Fin n) : x t ∈ T.bag i := hiK (Finset.mem_image_of_mem x (Finset.mem_univ t))
  let π : Fin n → Fin (bagLen i).val := fun t => (bagEnum i).symm ⟨x t, hx_mem t⟩
  have hsub := hAllowed_sub (bagLen i) (bagTuple i) _ (hRelRule (bagLen i) ⟨n, r⟩ π (bagTuple i)
    (by simpa only [Function.comp_def, bagTuple, π, Equiv.apply_symm_apply] using hx))
  have hrel : RelMap r (((fun a : T.bag i => g a) ∘ bagEnum i) ∘ π) :=
    (Finset.mem_filter.mp (hsub (hg i))).2
  simpa only [Function.comp_def, π, Equiv.apply_symm_apply] using hrel

/-- Core-treewidth characterization: if a finite `L`-structure `A` is homomorphically equivalent to
a finite `L`-structure `A'` of treewidth at most `k`, then `canonicalDatalog C holig k` holds in `A`
if and only if `A ∈ CSP L C`. -/
theorem canonicalDatalog_iff_of_homEquiv_treewidth_le (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) (A : Bundled.{0} L.Structure) [Finite A]
    (hcore : ∃ A' : Bundled.{0} L.Structure, Finite A' ∧
      structTreewidth (L := L) A' ≤ k ∧ Nonempty (A →[L] A') ∧ Nonempty (A' →[L] A)) :
    (canonicalDatalog C holig k).Realize A ↔ A ∈ CSP L C := by
  obtain ⟨A', hA'fin, htw', ⟨gAA'⟩, ⟨gA'A⟩⟩ := hcore
  constructor
  · intro hA
    have hA' := canonicalDatalog_of_hom C holig k gA'A hA
    obtain ⟨hA'C⟩ := canonicalDatalog_complete_of_treewidth_le C holig k htw' hA'
    exact ⟨inferInstance, ⟨hA'C.comp gAA'⟩⟩
  · rintro ⟨_, ⟨hAC⟩⟩
    exact canonicalDatalog_sound C holig k hAC

/-- On any finite `L`-structure `A` of treewidth at most `k`, `canonicalDatalog C holig k` holds in
`A` if and only if `A ∈ CSP L C`. -/
theorem canonicalDatalog_iff_of_treewidth_le (C : Type) [L.Structure C]
    (holig : IsOligomorphic L C) (k : ℕ) (A : Bundled.{0} L.Structure) [Finite A]
    (htw : structTreewidth (L := L) A ≤ k) :
    (canonicalDatalog C holig k).Realize A ↔ A ∈ CSP L C :=
  canonicalDatalog_iff_of_homEquiv_treewidth_le C holig k A
    ⟨A, inferInstance, htw, ⟨Hom.id L A⟩, ⟨Hom.id L A⟩⟩

end CanonicalDatalog

end Cslib.Logic.ESO.Horn
