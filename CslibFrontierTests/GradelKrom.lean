/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.GradelKrom
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reachability

set_option linter.privateModule false

/-!
# Tests for SO∃-Krom logic and Grädel's theorem (`SO∃-Krom = NL`)

Non-vacuity and boundary witnesses for:
1. `reachComplSentence` and `unaryKromDefinable_compl_Reach` on concrete 3-vertex directed graphs
   (disconnected `0 → 1` with explicit unary cut `U = {0, 1}` vs connected path `0 → 1 → 2`).
2. `stReachComplSentence` and `unaryKromDefinable_compl_STReach` on marked graphs via
   `mkMarkedGraph` (including reversed endpoints `(2, 0)` and the zero-step `s = t` boundary).
3. A non-Horn unary SO∃-Krom witness `twoColorableSentence` (`adj x y → ¬C x ∨ ¬C y` and
   `adj x y → C x ∨ C y`), proved satisfiable on the 4-cycle `C₄` and unsatisfiable on the
   triangle `K₃`, together with `NL`, `FO(TC)`, `SO∃-Horn`, and `ESO` consequences.
4. `KromDefinable.of_encodedLanguage_mem_NL` applied to `Reach` (`KromDefinable Reach`) and
   `STReach` (`KromDefinable STReach`).
-/

namespace Cslib.Tests.GradelKrom

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Cslib.Complexity

/-! ### Concrete directed graphs for `Reachᶜ` and `STReachᶜ` -/

private def mkDigraph (n : ℕ) (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool) :
    Ordered.Structure Language.graph where
  size := n
  size_ge_two := hn
  input.RelMap
    | .adj, xs => edge (xs 0) (xs 1) = true

/-- Directed path `0 → 1 → 2` on `Fin 3` (`max = 2` is reachable from `0`). -/
private def path3 : Ordered.Structure Language.graph :=
  mkDigraph 3 (by decide) fun x y => (x == 0 && y == 1) || (x == 1 && y == 2)

/-- Broken path `0 → 1` on `Fin 3` (`max = 2` is not reachable from `0`). -/
private def broken3 : Ordered.Structure Language.graph :=
  mkDigraph 3 (by decide) fun x y => x == 0 && y == 1

private theorem path3_mem_Reach : path3 ∈ Reach := by
  have h01 : graphAdj path3 0 1 := rfl
  have h12 : graphAdj path3 1 path3.maxElem := rfl
  exact (Relation.ReflTransGen.single h01).tail h12

private theorem broken3_notMem_Reach : broken3 ∉ Reach := by
  intro h
  have hstep : ∀ a b : Fin 3, (a == 0 && b == 1) = true → a = 0 ∧ b = 1 := by decide
  have hinv : ∀ y : Fin 3, Relation.ReflTransGen (graphAdj broken3) 0 y → y.val < 2 := by
    intro y hy
    induction hy with
    | refl => decide
    | @tail a b _ hab _ =>
      have h1 := (hstep a b hab).2
      rw [h1]
      decide
  exact absurd (hinv broken3.maxElem h) (by decide)

example : reachComplSentence.Realize broken3 :=
  (realize_reachComplSentence broken3).mpr broken3_notMem_Reach

example : ¬ reachComplSentence.Realize path3 :=
  fun h => (realize_reachComplSentence path3).mp h path3_mem_Reach

example : broken3 ∈ Reachᶜ := broken3_notMem_Reach
example : path3 ∉ Reachᶜ := fun h => h path3_mem_Reach

/-- Marked graph on `path3` with source `2` and target `0` (unreachable). -/
private def markedUnreach : Ordered.Structure stGraphLanguage :=
  mkMarkedGraph path3.size_ge_two path3.input 2 0

/-- Marked graph on `path3` with source `0` and target `2` (reachable). -/
private def markedReach : Ordered.Structure stGraphLanguage :=
  mkMarkedGraph path3.size_ge_two path3.input 0 2

/-- Marked graph on `broken3` with `s = t = 1` (zero-step reachable boundary). -/
private def markedSelf : Ordered.Structure stGraphLanguage :=
  mkMarkedGraph broken3.size_ge_two broken3.input 1 1

example : stReachComplSentence.Realize markedUnreach := by
  rw [realize_stReachComplSentence, Set.mem_compl_iff, markedUnreach, mem_STReach_mkMarkedGraph]
  intro h
  have hno : ∀ b : Fin 3, ¬ (((2 : Fin 3) == 0 && b == 1) || ((2 : Fin 3) == 1 && b == 2)) = true :=
    by decide
  have hinv : ∀ y : Fin 3,
      Relation.ReflTransGen (fun a b => path3.input.RelMap Language.adj ![a, b]) 2 y →
        y = 2 := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail a b _ hab ih =>
      subst ih
      exact False.elim (hno b hab)
  exact absurd (hinv 0 h) (by decide)

example : ¬ stReachComplSentence.Realize markedReach := by
  rw [realize_stReachComplSentence, Set.mem_compl_iff, markedReach, mem_STReach_mkMarkedGraph,
    not_not]
  exact path3_mem_Reach

example : ¬ stReachComplSentence.Realize markedSelf := by
  rw [realize_stReachComplSentence, Set.mem_compl_iff, markedSelf, mem_STReach_mkMarkedGraph,
    not_not]

/-! ### Non-Horn unary SO∃-Krom witness: graph 2-colorability -/

private abbrev colorArity : Unit → ℕ := fun _ => 1

private noncomputable def twoColorNegClause :
    ESO.Krom.Clause (language Language.graph) colorArity where
  width := 2
  guard := Relations.formula₂
    ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
    (.var 0) (.var 1)
  lit₁? := some ⟨⟨(), ![0]⟩, false⟩
  lit₂? := some ⟨⟨(), ![1]⟩, false⟩

private noncomputable def twoColorPosClause :
    ESO.Krom.Clause (language Language.graph) colorArity where
  width := 2
  guard := Relations.formula₂
    ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
    (.var 0) (.var 1)
  lit₁? := some ⟨⟨(), ![0]⟩, true⟩
  lit₂? := some ⟨⟨(), ![1]⟩, true⟩

/-- Unary quantifier-free SO∃-Krom sentence for graph 2-colorability:
`adj x y → (¬C x ∨ ¬C y)` and `adj x y → (C x ∨ C y)`.
Unlike Horn clauses, the second clause has two positive second-order literals. -/
private noncomputable def twoColorableSentence : ESO.Krom.Sentence (language Language.graph) where
  Var := Unit
  arity := colorArity
  clauses := [twoColorNegClause, twoColorPosClause]

private def twoColorableQuery : Query Language.graph :=
  {M | twoColorableSentence.Realize M}

private theorem unaryKromDefinable_twoColorable : UnaryKromDefinable twoColorableQuery :=
  ⟨twoColorableSentence, fun _ => rfl, fun _ => Iff.rfl⟩

/-- Undirected 4-cycle `C₄` on `Fin 4`: 2-colorable. -/
private def cycle4 : Ordered.Structure Language.graph :=
  mkDigraph 4 (by decide) fun x y =>
    (x.val + 1) % 4 == y.val || (y.val + 1) % 4 == x.val

/-- Undirected triangle `K₃` on `Fin 3`: not 2-colorable. -/
private def triangle3 : Ordered.Structure Language.graph :=
  mkDigraph 3 (by decide) fun x y => x != y

private theorem cycle4_mem_twoColorable : cycle4 ∈ twoColorableQuery := by
  have hnn : ∀ a b : Fin 4,
      ((a.val + 1) % 4 == b.val || (b.val + 1) % 4 == a.val) = true →
        ¬ (a.val % 2 = 0) ∨ ¬ (b.val % 2 = 0) := by decide
  have hpp : ∀ a b : Fin 4,
      ((a.val + 1) % 4 == b.val || (b.val + 1) % 4 == a.val) = true →
        a.val % 2 = 0 ∨ b.val % 2 = 0 := by decide
  refine ⟨fun _ => ({x : Fin 1 → cycle4 | (x 0).val % 2 = 0} : Set (Fin 1 → cycle4)), ?_⟩
  change ∀ C ∈ [twoColorNegClause, twoColorPosClause], C.Holds _
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨fun (v : Fin 2 → cycle4) hv => ?_, fun (v : Fin 2 → cycle4) hv => ?_⟩
  · change (Relations.formula₂
      ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
      (.var 0) (.var 1) : (language Language.graph).Formula (Fin 2)).Realize (M := cycle4) v at hv
    simp only [Formula.realize_rel₂, Term.realize_var] at hv
    exact hnn (v 0) (v 1) hv
  · change (Relations.formula₂
      ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
      (.var 0) (.var 1) : (language Language.graph).Formula (Fin 2)).Realize (M := cycle4) v at hv
    simp only [Formula.realize_rel₂, Term.realize_var] at hv
    exact hpp (v 0) (v 1) hv

private theorem triangle3_notMem_twoColorable : triangle3 ∉ twoColorableQuery := by
  rintro ⟨R, hR⟩
  let R' : Unit → Set (Fin 1 → triangle3) := R
  have hcomp1 {k : ℕ} (v : Fin k → triangle3) (i : Fin k) : v ∘ ![i] = ![v i] :=
    funext fun j => (Fin.eq_zero j).symm ▸ rfl
  change ∀ C ∈ [twoColorNegClause, twoColorPosClause], C.Holds R' at hR
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hR
  obtain ⟨hnn, hpp⟩ := hR
  have hneq (a b : triangle3) (hab : a ≠ b) : (![a] ∈ R' () ↔ ![b] ∉ R' ()) := by
    have hg : (Relations.formula₂
        ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
        (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))).Realize (M := triangle3) ![a, b] := by
      simp only [Formula.realize_rel₂, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact bne_iff_ne.mpr hab
    have h1 := hnn ![a, b] hg
    have h2 := hpp ![a, b] hg
    simp only [twoColorNegClause, twoColorPosClause, Option.elim_some, ESO.Krom.Lit.Holds,
      Bool.false_eq_true, ↓reduceIte, ESO.Horn.Atom.Holds, hcomp1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    tauto
  have h01 := hneq 0 1 (by decide)
  have h12 := hneq 1 2 (by decide)
  have h02 := hneq 0 2 (by decide)
  tauto

/-! ### Complexity and descriptive-logic consequences -/

example : twoColorableQuery.encodedLanguage graphVocabulary ∈ NL encStructure :=
  unaryKromDefinable_twoColorable.kromDefinable.encodedLanguage_mem_NL graphVocabulary

example : TCDefinable twoColorableQuery :=
  unaryKromDefinable_twoColorable.kromDefinable.tcDefinable

example : HornDefinable twoColorableQuery :=
  unaryKromDefinable_twoColorable.kromDefinable.hornDefinable graphVocabulary

example : ESODefinable twoColorableQuery :=
  unaryKromDefinable_twoColorable.kromDefinable.esoDefinable

example : KromDefinable Reach :=
  KromDefinable.of_encodedLanguage_mem_NL graphVocabulary reach_encodedLanguage_mem_NL

example : KromDefinable STReach :=
  KromDefinable.of_encodedLanguage_mem_NL stGraphVocabulary stReach_encodedLanguage_mem_NL

example : reachComplSentence.IsQF := isQF_reachComplSentence

example : stReachComplSentence.IsQF := isQF_stReachComplSentence

example : KromDefinable STReachᶜ :=
  KromDefinable.of_fullTupleInterpretation (by decide) stReachToReachInterpretation
    kromDefinable_compl_Reach fun M => not_congr (mem_Reach_stReachToReachInterpretation M).symm

example : UnaryKromDefinable Reachᶜ := unaryKromDefinable_compl_Reach

example : UnaryKromDefinable STReachᶜ := unaryKromDefinable_compl_STReach

example : KromDefinable twoColorableQuery ↔ TCDefinable twoColorableQuery :=
  kromDefinable_iff_tcDefinable graphVocabulary twoColorableQuery

example : KromDefinable twoColorableQuery ↔ PosTCDefinable twoColorableQuery :=
  kromDefinable_iff_posTCDefinable graphVocabulary twoColorableQuery

example : cycle4 ∈ twoColorableQuery ∧ triangle3 ∉ twoColorableQuery :=
  ⟨cycle4_mem_twoColorable, triangle3_notMem_twoColorable⟩

end Cslib.Tests.GradelKrom
