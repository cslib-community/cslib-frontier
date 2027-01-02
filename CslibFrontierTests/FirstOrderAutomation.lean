/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Problems.SizedGraph
import CslibFrontier.Logics.FirstOrder.Projection.Graph
import CslibFrontier.Logics.FirstOrder.Subformula
import CslibFrontier.Tactic.FirstOrder
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# First-order automation, projections, and `fo_simp`/`fo_realize` tests

Consolidated tactic, projection, and axiom-guard tests for first-order automation.
-/

set_option linter.privateModule false

/-! ## Tests for first-order automation -/
namespace Section_FirstOrderAutomation
namespace CslibFrontierTests.FirstOrderAutomation

open FirstOrder Language Structure CategoryTheory Cslib.Logic Cslib.Logic.FO sizedGraph

/-! ### `fo_qf` -/

section QF

variable {L : Language} (R : L.Relations 2) (S : L.Relations 1)

example : (∼(rel₂ R (0 : Fin 2) 1) ⊔ varEq 0 1 ⇔ rel₁ S 0 ⊓ ⊤ : L.Formula (Fin 2)).IsQF := by
  fo_qf

example :
    (Formula.iInf fun i : Fin 3 => (rel₂ R i 0).relabel Fin.succ : L.Formula (Fin 4)).IsQF := by
  fo_qf

example : (le R (0 : Fin 2) 1 ⟹ lt R 1 0 : L.Formula (Fin 2)).IsQF := by
  fo_qf

example {φ : L.Formula (Fin 1)} (hφ : φ.IsQF) : (atVar φ (2 : Fin 3) ⊓ ∼(atVar φ 0)).IsQF := by
  fo_qf

example {L' : Language} [L'.IsRelational] {I : Interpretation L L' (Fin 2)} (hI : I.IsQF)
    {φ : L'.Formula (Fin 3)} (hφ : φ.IsQF) :
    (I.onFormula φ ⊓ I.domain.relabel fun i => (0, i)).IsQF := by
  fo_qf

example [L.IsRelational] : ((Interpretation.id L).comp (Interpretation.id L)).IsQF := by
  fo_qf

example {L' : Language} {I : Interpretation L L' (Fin 2)} (hI : I.IsQF) {n : ℕ}
    (R' : L'.Relations n) : (I.rel R' ⟹ ∼(I.rel R')).IsQF := by
  fo_qf

example {N N' L' : Language} {I : Projection N N' L L' (Fin 2)} (hI : I.IsQF) {n : ℕ}
    (R' : L'.Relations n) : ((I.rel R').not.relabel id).IsQF ∧ I.numeric.IsQF := by
  exact ⟨by fo_qf, by fo_qf⟩

/-- Without a hypothesis, an abstract interpretation is not known to be quantifier-free. -/
example {L' : Language} (_I : Interpretation L L' (Fin 2)) : True := by
  fail_if_success have : _I.IsQF := by fo_qf
  trivial

/-- A quantified formula is not quantifier-free, and `fo_qf` fails on it. -/
example : ¬ (∀' R.boundedFormula₂ &0 &0 : L.Sentence).IsQF := by
  fail_if_success have : (∀' R.boundedFormula₂ &0 &0 : L.Sentence).IsQF := by fo_qf
  exact BoundedFormula.not_all_isQF _

end QF

/-! ### Unfolding hints -/

private def namedGuard {L : Language} (R : L.Relations 2) : L.Formula (Fin 2) :=
  rel₂ R 0 1 ⊓ ∼(varEq 0 1)

-- A hint applies only to its own call: the unhinted search does not unfold `namedGuard`.
example {L : Language} (R : L.Relations 2) :
    (namedGuard R).IsQF ∧ (namedGuard R).IsQF := by
  constructor
  · fo_qf [namedGuard]
  · fail_if_success fo_qf
    fo_qf [namedGuard]

private def quantifiedGuard {L : Language} (R : L.Relations 2) : L.Sentence :=
  ∀' R.boundedFormula₂ &0 &0

/-- error: Unknown constant `noSuchGuard` -/
#guard_msgs in
example {L : Language} (R : L.Relations 2) : (namedGuard R).IsQF := by
  fo_qf [noSuchGuard]

/-- error: Declaration 'Cslib.Logic.FO.ProjectionFormula.isQF_leaf' cannot be unfolded. -/
#guard_msgs in
example {L : Language} (R : L.Relations 2) : (namedGuard R).IsQF := by
  fo_qf [ProjectionFormula.isQF_leaf]

-- A hint that occurs in no goal of the search is not reported.
example {L : Language} (R : L.Relations 2) : (namedGuard R).IsQF := by
  fo_qf [namedGuard, quantifiedGuard]

/-- Note: fo_qf proves quantifier-freeness from the rules of the Aesop rule set `FirstOrder` -/
#guard_msgs (whitespace := lax, substring := true) in
example {L : Language} (R : L.Relations 2) : (quantifiedGuard R).IsQF := by
  fo_qf [quantifiedGuard]

private def matchLetGuard {L : Language} (R : L.Relations 2) (flag : Bool) : L.Formula (Fin 2) :=
  let base := rel₂ R 0 1
  match flag with
  | true => base ⊓ ∼(varEq 0 1)
  | false =>
    let eq := varEq 0 1
    eq ⟹ base

-- Unfolding hints handle definitions combining `let` bindings and `match` expressions.
example {L : Language} (R : L.Relations 2) :
    (matchLetGuard R true).IsQF ∧ (matchLetGuard R false).IsQF :=
  ⟨by fo_qf [matchLetGuard], by fo_qf [matchLetGuard]⟩

-- `fo_qf` discharges goals from `Interpretation.IsQF` and `Projection.IsQF` context hypotheses,
-- including compound formulas and two-step projections through `Projection.numeric`.
example {N N' L L' : Language}
    {I : Interpretation L L' (Fin 2)} (hI : I.IsQF)
    {P : Projection N N' L L' (Fin 2)} (hP : P.IsQF) (R' : L'.Relations 2) :
    (I.domain.relabel (fun i => ((0 : Fin 2), i)) ⊓ I.rel R').IsQF ∧
    (P.numeric.IsQF ∧ (P.rel R').IsQF) ∧
    P.numeric.domain.IsQF :=
  ⟨by fo_qf, ⟨by fo_qf, by fo_qf⟩, by fo_qf⟩

-- Goals with outer metavariables bypass the fast path and match `Aesop.search`:
-- an unassigned `?φ.IsQF` is not silently instantiated, and once instantiated `fo_qf` closes it.
example {L : Language} : ∃ φ : L.Formula (Fin 2), φ.IsQF ∧ φ = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  swap
  fail_if_success fo_qf
  swap
  · exact ⊤
  · fo_qf
  · rfl

-- An outer metavariable in context also bypasses the fast path and matches `Aesop.search`
-- (which refuses to leave `?refine_1` unassigned under `terminal := true`).
example {L : Language} : ∃ n : ℕ, (n = 0 → (⊤ : L.Formula (Fin 2)).IsQF) ∧ n = 1 := by
  refine ⟨?_, ?_, ?_⟩
  swap
  · intro _
    fail_if_success fo_qf
    exact BoundedFormula.IsQF.top
  · exact 1
  · rfl

-- Hypotheses requiring Aesop's product destruction fall back cleanly from the fast path.
example {L : Language} {φ ψ : L.Formula (Fin 2)} (h : φ.IsQF ∧ ψ.IsQF) :
    (φ ⊓ ψ).IsQF := by
  fo_qf

/-- Concrete interpretations are split by relation symbol and unfolded, and closure under
isomorphism is registered in the same rule set. -/
example (N : Language) :
    complementEdges.IsQF ∧
    (complementEdges.comp complementSize).IsQF ∧
    (Projection.offDiagonalComplement N).toInterpretation.IsQF ∧
    ((Projection.offDiagonalComplement Language.empty).comp
      (Projection.offDiagonalComplement Language.empty)).IsQF ∧
    IsoClosed Clique.{0} :=
  ⟨by fo_qf, by fo_qf, by fo_qf, by fo_qf, by fo_iso_closed⟩

/-- Restrict a structure to the elements of its size relation. -/
def restrictToSize : Interpretation sizedGraph sizedGraph Unit where
  domain := rel₁ sizedGraph.size ()
  rel
    | .adj => rel₂ sizedGraph.adj (0, ()) (1, ())
    | .size => rel₁ sizedGraph.size (0, ())

/-- A two-dimensional interpretation on ordered pairs of vertices. -/
def pairs : Interpretation sizedGraph sizedGraph (Fin 2) where
  domain := ⊤
  rel
    | .adj => rel₂ sizedGraph.adj (0, 0) (1, 0) ⊓ rel₂ sizedGraph.adj (0, 1) (1, 1)
    | .size => rel₁ sizedGraph.size (0, 0) ⊓ rel₁ sizedGraph.size (0, 1)

/-! ### `fo_simp` -/

section Simp

variable {M : Type*} [sizedGraph.Structure M]

example (x : Fin 2 → M) :
    (∼(rel₂ sizedGraph.adj 0 1) ⊓ varEq 0 1 ⊔ rel₁ sizedGraph.size 1 :
      sizedGraph.Formula (Fin 2)).Realize x ↔
      ¬ RelMap sizedGraph.adj ![x 0, x 1] ∧ x 0 = x 1 ∨ RelMap sizedGraph.size ![x 1] := by
  fo_simp

example (x y : M) :
    (complementEdges.unitStructure M).RelMap sizedGraph.adj ![x, y] ↔
      ¬ RelMap sizedGraph.adj ![x, y] ∧ x ≠ y := by
  fo_simp

example (x : complementSize.Model M) :
    RelMap sizedGraph.size ![x] ↔ ¬ RelMap sizedGraph.size ![x.val ()] := by
  fo_simp

example (x y : M) (h : (complementSize.unitStructure M).RelMap sizedGraph.adj ![x, y]) :
    RelMap sizedGraph.adj ![x, y] := by
  fo_simp at h
  exact h

/-- A discharger passes through to `simp`: the side condition `1 < n` needs `omega`. -/
example (x : Fin 2 → M) (n : ℕ) (hn : 2 < n)
    (h : ∀ k, 1 < k → (RelMap sizedGraph.size ![x 1] ↔ k ≠ 0)) :
    (rel₁ sizedGraph.size 1 : sizedGraph.Formula (Fin 2)).Realize x ↔ n ≠ 0 := by
  fail_if_success (fo_simp [h n]; done)
  fo_simp (disch := omega) [h n]

/-- A configuration passes through to `simp`. -/
example (x : Fin 2 → M) :
    ((rel₁ sizedGraph.size 0).imp (rel₁ sizedGraph.size 0) :
      sizedGraph.Formula (Fin 2)).Realize x := by
  fail_if_success (fo_simp; done)
  fo_simp +contextual

/-- The relations of a composite are those of the iterated interpretation. -/
example (x y : (complementEdges.comp complementSize).Model M) :
    RelMap sizedGraph.adj ![x, y] ↔
      ¬ RelMap sizedGraph.adj ![x.val ((), ()), y.val ((), ())] ∧
          x.val ((), ()) ≠ y.val ((), ()) := by
  fo_simp

/-- The domain and relation formulas of a composite interpretation simplify directly. -/
example (x : Unit × Unit → M) :
    (complementEdges.comp complementSize).domain.Realize x := by
  fo_simp

example (x : Fin 2 × (Unit × Unit) → M) :
    ((complementEdges.comp complementSize).rel sizedGraph.adj).Realize x ↔
      ¬ RelMap sizedGraph.adj ![x (0, ((), ())), x (1, ((), ()))] ∧
        x (0, ((), ())) ≠ x (1, ((), ())) := by
  fo_simp

example (x y : Unit × Unit → M) :
    ((complementEdges.comp complementSize).tupleStructure M).RelMap sizedGraph.adj ![x, y] ↔
      ¬ RelMap sizedGraph.adj ![x ((), ()), y ((), ())] ∧ x ((), ()) ≠ y ((), ()) := by
  fo_simp

/-- A composite with a restricted inner domain simplifies to the inner domain and relation
propositions. -/
example (x : Unit × Unit → M) :
    (complementEdges.comp restrictToSize).domain.Realize x ↔
      RelMap sizedGraph.size ![x ((), ())] := by
  fo_simp

example (x y : (complementEdges.comp restrictToSize).Model M) :
    RelMap sizedGraph.adj ![x, y] ↔
      ¬ RelMap sizedGraph.adj ![x.val ((), ()), y.val ((), ())] ∧
          x.val ((), ()) ≠ y.val ((), ()) := by
  fo_simp

/-- Higher-dimensional interpretations simplify on the full tuple domain. -/
example (x y : Fin 2 → M) :
    (pairs.tupleStructure M).RelMap sizedGraph.adj ![x, y] ↔
      RelMap sizedGraph.adj ![x 0, y 0] ∧ RelMap sizedGraph.adj ![x 1, y 1] := by
  fo_simp

example (x : Fin 2 → M) :
    (pairs.tupleStructure M).RelMap sizedGraph.size ![x] ↔
      RelMap sizedGraph.size ![x 0] ∧ RelMap sizedGraph.size ![x 1] := by
  fo_simp

/-- The input relations of a composite projection simplify on formulas, numeric models and full
tuple domains. -/
example (N : Language) [N.IsRelational] {G : Type*} [N.Structure G] [Language.graph.Structure G]
    (x : Fin 2 × (Unit × Unit) → G) :
    (((Projection.offDiagonalComplement N).comp (Projection.offDiagonalComplement N)).rel
      Language.adj).toFormula.Realize x ↔
      x (0, ((), ())) ≠ x (1, ((), ())) ∧
        ¬(x (0, ((), ())) ≠ x (1, ((), ())) ∧
          ¬RelMap Language.adj (fun i => x (i, ((), ())))) := by
  fo_simp

example (N : Language) [N.IsRelational] {G : Type*} [N.Structure G] [Language.graph.Structure G]
    (x y : ((Projection.offDiagonalComplement N).comp
      (Projection.offDiagonalComplement N)).numeric.Model G) :
    (((Projection.offDiagonalComplement N).comp
      (Projection.offDiagonalComplement N)).inputStructure G).RelMap Language.adj ![x, y] ↔
      x.val ((), ()) ≠ y.val ((), ()) ∧
        ¬(x.val ((), ()) ≠ y.val ((), ()) ∧
          ¬RelMap Language.adj (fun i => (![x, y] i).val ((), ()))) := by
  fo_simp

example (N : Language) [N.IsRelational] {G : Type*} [N.Structure G] [Language.graph.Structure G]
    (x y : Unit × Unit → G) :
    (((Projection.offDiagonalComplement N).comp
      (Projection.offDiagonalComplement N)).tupleInputStructure G).RelMap Language.adj ![x, y] ↔
      x ((), ()) ≠ y ((), ()) ∧
        ¬(x ((), ()) ≠ y ((), ()) ∧
          ¬RelMap Language.adj (fun i => (![x, y] i) ((), ()))) := by
  fo_simp

/-- A bare constructor inside a formula is well typed only after unfolding the language, and
`fo_simp` makes no progress on it; the abbreviation `sizedGraph.adj` is rewritten. -/
example (x : Fin 2 → M) :
    (rel₂ (L := sizedGraph) .adj (0 : Fin 2) 1).Realize x ↔
      RelMap sizedGraph.adj ![x 0, x 1] := by
  fail_if_success fo_simp
  exact realize_rel₂ x _ 0 1

/-- `reduceFunVecCons` expands `Fin 1`, `Fin 2` and `Fin 3` lambdas over `Matrix.vecCons` into
explicit tuple literals, while leaving lambdas without `Matrix.vecCons` untouched. -/
example (u v : Fin 3 → M) :
    (fun i : Fin 1 => (![u] (![((0 : Fin 1), (2 : Fin 3))] i).1)
        (![((0 : Fin 1), (2 : Fin 3))] i).2) = ![u 2] ∧
    (fun i : Fin 2 => (![u, v] (![((0 : Fin 2), (0 : Fin 3)), (1, 2)] i).1)
        (![((0 : Fin 2), (0 : Fin 3)), (1, 2)] i).2) = ![u 0, v 2] ∧
    (fun i : Fin 3 => (![u, v] (![((0 : Fin 2), (0 : Fin 3)), (1, 1), (0, 2)] i).1)
        (![((0 : Fin 2), (0 : Fin 3)), (1, 1), (0, 2)] i).2) = ![u 0, v 1, u 2] := by
  fo_simp

example (f : Fin 2 → M) (h : (fun i : Fin 2 => f i) = ![f 0, f 1]) :
    (fun i : Fin 2 => f i) = ![f 0, f 1] := by
  fail_if_success fo_simp
  exact h

private def Fin2Alias : Type := Fin 2

/-- `reduceFunVecCons` skips dependent, proof-valued, predicate-valued, and opaque-domain lambdas
without throwing. -/
example {α : Type} {P : α → Type} (a b : α) (h : ∀ x, P x)
    (q : (∀ i : Fin 2, P (![a, b] i)) → Prop) (hq : q fun i : Fin 2 => h (![a, b] i)) :
    True ∧ q fun i : Fin 2 => h (![a, b] i) := by
  fo_simp
  guard_target =ₛ q fun i : Fin 2 => h (![a, b] i)
  exact hq

example {α : Type} {Q : Prop} (a b : α) (h : α → Q)
    (q : (Fin 2 → Q) → Prop) (hq : q fun i : Fin 2 => h (![a, b] i)) :
    True ∧ q fun i : Fin 2 => h (![a, b] i) := by
  fo_simp
  guard_target =ₛ q fun i : Fin 2 => h (![a, b] i)
  exact hq

example {α : Type} (P : α → Prop) (a b : α)
    (q : (Fin 2 → Prop) → Prop) (hq : q fun i : Fin 2 => P (![a, b] i)) :
    True ∧ q fun i : Fin 2 => P (![a, b] i) := by
  fo_simp
  guard_target =ₛ q fun i : Fin 2 => P (![a, b] i)
  exact hq

example (a b : M) (q : (Fin2Alias → M) → Prop) (hq : q fun i : Fin2Alias => ![a, b] i) :
    True ∧ q fun i : Fin2Alias => ![a, b] i := by
  fo_simp
  guard_target =ₛ q fun i : Fin2Alias => ![a, b] i
  exact hq

end Simp

/-! ### `fo_reduction` -/

/-- A first-order reduction which is not required to be quantifier-free. -/
example : Reduces IndependentSet.{0} Clique.{0} := by
  fo_reduction complementEdges [mem_IndependentSet, mem_Clique]
  exact fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h _ hx _ hy hxy => ⟨h hx hy hxy, hxy⟩, fun h _ hx _ hy hxy => (h hx hy hxy).1⟩

/-- A reduction through a composite of two concrete interpretations, proved directly by
`fo_reduction` via `QFReduces.of_tupleStructure`. -/
example : QFReduces Clique.{0} VertexCover.{0} := by
  fo_reduction (complementSize.comp complementEdges) [mem_Clique, mem_VertexCover]
  intro M _
  simp only [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj]
  let e : (Unit × Unit → M) ≃ M :=
    { toFun := fun f => f ((), ())
      invFun := fun x _ => x
      left_inv := fun f => funext fun ⟨(), ()⟩ => rfl
      right_inv := fun _ => rfl }
  have hcard (s : Set (Unit × Unit → M)) : s.ncard = (e '' s).ncard :=
    (Set.ncard_image_of_injective s e.injective).symm
  have hsize : {x : Unit × Unit → M | ¬RelMap sizedGraph.size ![x ((), ())]}.ncard =
      ({x : M | RelMap sizedGraph.size ![x]}ᶜ : Set M).ncard := by
    rw [hcard]
    congr 1
    ext x
    exact ⟨fun ⟨f, hf, hfx⟩ => hfx ▸ hf, fun hx => ⟨e.symm x, hx, rfl⟩⟩
  refine ⟨fun ⟨s, hs, hcl⟩ => ?_, fun ⟨t, ht, hcov⟩ => ?_⟩
  · refine ⟨e.symm '' sᶜ, ?_, fun x y hxy ⟨hnadj, _⟩ => ?_⟩
    · rw [Set.ncard_image_of_injective _ e.symm.injective, hsize]
      have := Set.ncard_add_ncard_compl s
      have := Set.ncard_add_ncard_compl {x : M | RelMap sizedGraph.size ![x]}
      omega
    · by_contra hc
      simp only [Set.mem_image, Equiv.symm_apply_eq, exists_eq_right, Set.mem_compl_iff,
        not_or, not_not] at hc
      exact hnadj (hcl hc.1 hc.2 (e.injective.ne hxy))
  · refine ⟨(e '' t)ᶜ, ?_, fun x hx y hy hxy => ?_⟩
    · have ht' : (e '' t).ncard = ({x : M | RelMap sizedGraph.size ![x]}ᶜ : Set M).ncard := by
        rw [← hcard, ht, hsize]
      have := Set.ncard_add_ncard_compl (e '' t)
      have := Set.ncard_add_ncard_compl {x : M | RelMap sizedGraph.size ![x]}
      omega
    · by_contra hnadj
      rcases hcov (e.symm x) (e.symm y) (e.symm.injective.ne hxy) ⟨hnadj, hxy⟩ with h | h
      · exact hx ⟨e.symm x, h, rfl⟩
      · exact hy ⟨e.symm y, h, rfl⟩

/-- All structures of the vocabulary `sizedGraph`. -/
abbrev allStructures : Set (Bundled.{0} sizedGraph.Structure) := Set.univ

/-- When the domain formula need not hold, the semantic goal is about the interpreted structure,
even though the target class is closed under isomorphism. -/
example (_hK : IsoClosed allStructures) : QFReduces allStructures allStructures := by
  fo_reduction restrictToSize
  guard_target =ₛ ∀ (M : Bundled.{0} sizedGraph.Structure) [Finite M], M ∈ allStructures ↔
    Bundled.of (c := sizedGraph.Structure) (restrictToSize.Model M) ∈ allStructures
  exact fun _ _ => Iff.rfl

/-- A composite with a restricted inner domain likewise leaves the semantic goal on `Model`. -/
example (_hK : IsoClosed allStructures) : QFReduces allStructures allStructures := by
  fo_reduction (complementEdges.comp restrictToSize)
  guard_target =ₛ ∀ (M : Bundled.{0} sizedGraph.Structure) [Finite M], M ∈ allStructures ↔
    Bundled.of (c := sizedGraph.Structure)
      ((complementEdges.comp restrictToSize).Model M) ∈ allStructures
  exact fun _ _ => Iff.rfl

/-- A two-dimensional interpretation whose domain formula always holds reduces the semantic goal to
the full tuple domain `Fin 2 → M`. -/
example (_hK : IsoClosed allStructures) : QFReduces allStructures allStructures := by
  fo_reduction pairs
  guard_target =ₛ ∀ (M : Bundled.{0} sizedGraph.Structure) [Finite M], M ∈ allStructures ↔
    (⟨Fin 2 → M, pairs.tupleStructure M⟩ : Bundled.{0} sizedGraph.Structure) ∈ allStructures
  exact fun _ _ => Iff.rfl

/-- An interpretation with a quantified relation: the edges of the complete graph on the
vertices with a neighbour. -/
noncomputable def hasNeighbour : Interpretation sizedGraph sizedGraph Unit where
  domain := ⊤
  rel
    | .adj => Formula.iExs (Fin 1) (rel₂ sizedGraph.adj (.inl (0, ())) (.inr 0))
    | .size => rel₁ sizedGraph.size (0, ())

/-- A quantified interpretation gives a first-order reduction; for a quantifier-free reduction
its quantifier-freeness is left open, both alone and in a composite. -/
example (_hK : IsoClosed allStructures) : Reduces allStructures allStructures := by
  fail_if_success
    have : QFReduces allStructures allStructures := by
      fo_reduction hasNeighbour [allStructures, Set.mem_univ]
  fail_if_success
    have : QFReduces allStructures allStructures := by
      fo_reduction (hasNeighbour.comp complementEdges) [allStructures, Set.mem_univ]
  fo_reduction (hasNeighbour.comp complementEdges) [allStructures, Set.mem_univ]

/-- Errors in the simp lemmas passed to `fo_reduction` are reported. -/
example : QFReduces IndependentSet.{0} Clique.{0} := by
  fail_if_success fo_reduction complementEdges [mem_IndependentSetTYPO]
  exact qfReduces_IndependentSet_Clique

/--
error: fo_reduction: expected `FO.Reduces K K'` or `FO.QFReduces K K'` through this interpretation
⊢ IsoClosed Clique
-/
#guard_msgs in
example : IsoClosed Clique.{0} := by
  fo_reduction complementEdges

/-! ### Nonvacuity of the classes -/

/-- Two vertices, adjacent exactly when `edge` holds, and in the size relation exactly when
`inSize` holds. -/
@[instance_reducible]
def twoVertices (edge inSize : Prop) : sizedGraph.Structure (Fin 2) where
  RelMap
    | .adj, x => edge ∧ x 0 ≠ x 1
    | .size, _ => inSize

private theorem eq_univ_of_encard_eq {s : Set (Fin 2)}
    (h : s.encard = (Set.univ : Set (Fin 2)).encard) : s = Set.univ := by
  rw [← (Set.toFinite s).cast_ncard_eq, ← (Set.toFinite Set.univ).cast_ncard_eq, Nat.cast_inj] at h
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ s) h.ge

/-- Without the edge, both vertices form an independent set but not a clique. -/
example : Bundled.mk (Fin 2) (twoVertices False True) ∈ IndependentSet.{0} ∧
    Bundled.mk (Fin 2) (twoVertices False True) ∉ Clique.{0} := by
  let _ := twoVertices False True
  refine ⟨⟨Set.univ, rfl, fun _ _ _ _ _ h => h.1⟩, fun ⟨s, hs, hcl⟩ => ?_⟩
  rw [eq_univ_of_encard_eq hs] at hcl
  exact (hcl (Set.mem_univ 0) (Set.mem_univ 1) (by decide)).1

/-- With the edge, both vertices form a clique but not an independent set. -/
example : Bundled.mk (Fin 2) (twoVertices True True) ∈ Clique.{0} ∧
    Bundled.mk (Fin 2) (twoVertices True True) ∉ IndependentSet.{0} := by
  let _ := twoVertices True True
  refine ⟨⟨Set.univ, rfl, fun _ _ _ _ h => ⟨trivial, by simpa using h⟩⟩, fun ⟨s, hs, hind⟩ => ?_⟩
  rw [eq_univ_of_encard_eq hs] at hind
  exact hind (Set.mem_univ 0) (Set.mem_univ 1) (by decide) ⟨trivial, by decide⟩

/-- With an empty size relation, the empty set covers the graph without edges but not the edge. -/
example : Bundled.mk (Fin 2) (twoVertices False False) ∈ VertexCover.{0} ∧
    Bundled.mk (Fin 2) (twoVertices True False) ∉ VertexCover.{0} := by
  refine ⟨⟨∅, rfl, fun _ _ _ h => h.1.elim⟩, fun ⟨s, hs, hcov⟩ => ?_⟩
  rw [Set.encard_eq_zero.1 (hs.trans (Set.encard_empty _))] at hcov
  simpa using hcov 0 1 (by decide) ⟨trivial, by decide⟩

/-! ### Axioms -/

/--
info: 'Cslib.Logic.FO.Interpretation.tupleModelEquiv' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interpretation.tupleModelEquiv

/--
info: 'Cslib.Logic.FO.Projection.tupleModelEquiv' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Projection.tupleModelEquiv


/-! ### Subformulas -/

section Subformulas

/-- `∀ x, ¬ x ~ x`: a graph has no loops. -/
private def noLoops : Language.graph.Sentence := ∀' ∼(adj.boundedFormula₂ &0 &0)

/-- Finiteness of `subformulas noLoops`, and membership of the body of the quantifier, its atom,
and `⊥`. -/
example :
    (subformulas noLoops).Finite ∧
    ⟨1, ∼(adj.boundedFormula₂ &0 &0)⟩ ∈ subformulas noLoops ∧
    ⟨1, adj.boundedFormula₂ &0 &0⟩ ∈ subformulas noLoops ∧
    ⟨1, ⊥⟩ ∈ subformulas noLoops :=
  ⟨finite_subformulas _,
    mem_subformulas_of_all (self_mem_subformulas _),
    mem_subformulas_of_imp_left (mem_subformulas_of_all (self_mem_subformulas _)),
    mem_subformulas_of_imp_right (mem_subformulas_of_all (self_mem_subformulas _))⟩

end Subformulas

end CslibFrontierTests.FirstOrderAutomation
end Section_FirstOrderAutomation

/-! ## Tests for first-order projections -/
namespace Section_FirstOrderProjection
namespace CslibFrontierTests.FirstOrderProjection

open FirstOrder Language Structure Cslib.Logic.FO

local instance {M : Type*} : Language.empty.Structure M := Language.emptyStructure

example : (Projection.offDiagonalComplement Language.empty).IsQF :=
  Projection.isQF_offDiagonalComplement _

example : ((Projection.offDiagonalComplement Language.empty).comp
    (Projection.offDiagonalComplement Language.empty)).IsQF :=
  (Projection.isQF_offDiagonalComplement _).comp (Projection.isQF_offDiagonalComplement _)

/-- Complement on the empty universe still has no elements: the output domain is not forced
nonempty by the interpretation API. -/
example : IsEmpty ((Projection.offDiagonalComplement Language.empty).numeric.Model (Fin 0)) := by
  exact ⟨fun x => (x.val ()).elim0⟩

section Graph

variable {M : Type*} [Language.graph.Structure M]

/-- Loops are removed, regardless of the input relation. -/
example (a : M) : ¬ ((Projection.offDiagonalComplement Language.empty).rel .adj).toFormula.Realize
    (fun _ => a) := by
  rw [Projection.realize_offDiagonalComplement]
  simp

/-- The positive off-diagonal case is satisfiable, for example for the empty graph on two
vertices. It is not merely an implication with an impossible hypothesis. -/
example (a b : M) (hne : a ≠ b) (hedge : ¬ RelMap Language.adj ![a, b]) :
    ((Projection.offDiagonalComplement Language.empty).rel .adj).toFormula.Realize
      (fun p => ![a, b] p.1) := by
  rw [Projection.realize_offDiagonalComplement]
  exact ⟨hne, hedge⟩

end Graph

example :
    letI := (⊥ : SimpleGraph (Fin 2)).structure
    ((Projection.offDiagonalComplement Language.empty).rel .adj).toFormula.Realize
      (fun p => p.1) := by
  let := (⊥ : SimpleGraph (Fin 2)).structure
  rw [Projection.realize_offDiagonalComplement]
  exact ⟨by decide, by simp [RelMap]⟩

inductive BitRel : ℕ → Type where
  | left : BitRel 0
  | right : BitRel 0

def bits : Language := ⟨fun _ => Empty, BitRel⟩
  deriving IsRelational

@[instance_reducible]
def bitStructure (a b : Bool) : bits.Structure Unit where
  RelMap
    | .left, _ => a = true
    | .right, _ => b = true

/-- No projection formula, even with quantified numeric guards, computes the conjunction of
two independent input bits on a fixed numeric universe. -/
theorem not_twoBitConjunction :
    ¬ ∃ p : ProjectionFormula Language.empty bits Empty, ∀ a b : Bool,
      letI := bitStructure a b
      p.toFormula.Realize (Empty.elim : Empty → Unit) ↔ a = true ∧ b = true := by
  rintro ⟨p, hp⟩
  have h (a b : Bool) :
      letI := bitStructure a b
      (p.select (M := Unit) Empty.elim).Realize (Empty.elim : Empty → Unit) ↔
        a = true ∧ b = true := by
    let := bitStructure a b
    exact (p.realize_toFormula Empty.elim).symm.trans (hp a b)
  generalize p.select (M := Unit) Empty.elim = l at h
  cases l with
  | const c =>
    have h₀ := h false false
    have h₁ := h true true
    simp only [InputLiteral.Realize, Bool.false_eq_true, and_self, iff_false,
      iff_true] at h₀ h₁
    exact h₀ h₁
  | rel R args neg =>
    cases R <;> cases neg <;>
      have h₀ := h false true <;> have h₁ := h true false <;> have h₂ := h true true <;>
      simp [InputLiteral.Realize, RelMap] at h₀ h₁ h₂

/--
info: 'Cslib.Logic.FO.Projection.modelEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Projection.modelEquiv

end CslibFrontierTests.FirstOrderProjection
end Section_FirstOrderProjection

/-! ## Ordinary-import regression tests for `fo_simp` and `fo_realize` -/
namespace Section_FirstOrderSimp
namespace CslibFrontierTests.FirstOrderSimp

open FirstOrder Language Structure

private def pairDistinctFormula {L : Language} (α : Type*) : L.Formula α :=
  ∃' ∀' ∼((&0 : L.Term (α ⊕ Fin 2)) =' &1)

private def unaryAllFormula {L : Language} {α : Type*} (R : L.Relations 1) : L.Formula α :=
  ∀' R.boundedFormula₁ (&0 : L.Term (α ⊕ Fin 1))

private def transitiveEqSentence (L : Language) : L.Sentence :=
  ∀' ∀' ∀' (((&0 : L.Term (Empty ⊕ Fin 3)) =' &1 ⊓ (&1 =' &2)) ⟹ (&0 =' &2))

private def substRelFormula {L : Language} {α : Type*} (R : L.Relations 3)
    (x y z : L.Term α) : L.Formula α :=
  (R.formula ![.var (0 : Fin 3), .var 1, .var 2]).subst ![x, y, z]

private noncomputable def relabeledExFormula {L : Language} {α : Type*}
    (R : L.Relations 2) (a : α) : L.Formula α :=
  Formula.iAlls Unit (Formula.iExs Unit
    (R.formula₂ ((Term.var a).relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))))

section

variable {L : Language} {M : Type*} [L.Structure M]

-- `formula_realize_ex`, `BoundedFormula.realize_all`, and `reduceFinSnoc` on `&0`, `&1`.
example {α : Type*} (v : α → M) :
    (pairDistinctFormula (L := L) α).Realize v ↔ ∃ x : M, ∀ y : M, x ≠ y := by
  fo_simp [pairDistinctFormula]

-- `sentence_realize_all`, nested `∀'` of depth 3, and `reduceFinSnoc` on `&0`, `&1`, `&2`.
example : M ⊨ transitiveEqSentence L ↔ ∀ a b c : M, a = b ∧ b = c → a = c := by
  fo_simp [transitiveEqSentence]

-- `formula_realize_all` and `reduceFinSnoc` at depth 1 (`n = 0`).
example {α : Type*} (R : L.Relations 1) (v : α → M) :
    (unaryAllFormula R).Realize v ↔ ∀ a : M, RelMap R ![a] := by
  fo_simp [unaryAllFormula]

-- `formula_realize_subst` and `Matrix.cons_val` at index 2.
example {α : Type*} (R : L.Relations 3) (a b c : α) (v : α → M) :
    (substRelFormula R (.var a) (.var b) (.var c)).Realize v ↔
      RelMap R (fun i => ![v a, v b, v c] i) := by
  fo_simp [substRelFormula]

-- `Function.comp_def` collapsing nested `Sum.inl ∘ Sum.inl` relabelings.
example {α : Type*} (R : L.Relations 2) (a : α) (v : α → M) :
    (relabeledExFormula R a).Realize v ↔ ∀ _ : Unit → M, ∃ y : Unit → M, RelMap R ![v a, y ()] := by
  fo_simp [relabeledExFormula]

-- `Sum.elim_comp_inl` avoids eta-expanded `fun x => v x` so `omega` equates `t.realize v` atoms.
example {α : Type*} (t : L.Term α) (v : α → ℕ) [L.Structure ℕ] :
    (Formula.iExs Unit ((t.relabel Sum.inl).equal (.var (.inr ())))).Realize v ↔
      ∃ u : Unit → ℕ, t.realize v + 1 = u () + 1 := by
  fo_simp
  exact exists_congr fun _ => by omega

-- Symbolic `Fin.snoc` indices are left untouched by `reduceFinSnoc`.
example (p : Fin 2 → M) (x : M) (i : Fin 3) (h : (Fin.snoc p x : Fin 3 → M) i = x) :
    (Fin.snoc p x : Fin 3 → M) i = x := by
  fail_if_success fo_simp
  exact h

end

end CslibFrontierTests.FirstOrderSimp
end Section_FirstOrderSimp
