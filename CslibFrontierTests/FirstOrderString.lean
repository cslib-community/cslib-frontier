/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Diagonal
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.FirstOrderString
import CslibFrontier.Computability.Complexity.Reduction.Nontrivial

/-! Concrete string-query instances and edge/boundary behavior (short inputs ignored per query,
`⊥` domain yielding empty output with `m = 0 < 2`, `0`-ary query with singleton output,
singleton domain via equality with numeric `max`), non-reducibility of `∅` to `univ`, and
`exists_isDecidable_not_stringReduces` plus `≤ₘ` contrast instantiations for `{[]}`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.FirstOrderString

open Cslib.Logic.FO.Ordered Cslib.Complexity Turing.MultiTapeTM FirstOrder Language

abbrev w010 : List Bool := [false, true, false]
theorem hw010 : 2 ≤ w010.length := by decide

/-- Bit semantics and `eval_id` on a concrete word. -/
example : StringQuery.id.eval w010 hw010 = [false, true, false] ∧
    ¬Language.Structure.RelMap (M := ofString w010 hw010) stringBit1 ![(0 : Fin 3)] ∧
    Language.Structure.RelMap (M := ofString w010 hw010) stringBit1 ![(1 : Fin 3)] :=
  ⟨StringQuery.eval_id hw010, Bool.false_ne_true, rfl⟩

/-- Short words are sent to `[]` by `evalTotal`. -/
example : StringQuery.id.evalTotal [true] = [] ∧ StringQuery.id.evalTotal [] = [] :=
  ⟨StringQuery.evalTotal_of_lt_two _ (by decide), StringQuery.evalTotal_of_lt_two _ (by decide)⟩

/-- Boundary `m = 0`: `⊥` domain produces `[]` on every `|w| ≥ 2`. -/
def emptyQuery : StringQuery 2 := ⟨⊥, ⊤⟩

example {w : List Bool} (hw : 2 ≤ w.length) : emptyQuery.eval w hw = [] := by
  by_contra hc
  have hpos : 0 < emptyQuery.toDomainInterpretation.card (ofString w hw) := by
    rw [← StringQuery.length_eval]
    exact List.length_pos_iff.mpr hc
  exact Formula.realize_bot.mp (DomainInterpretation.realize_domain_unrank
    (I := emptyQuery.toDomainInterpretation) (M := ofString w hw) ⟨0, hpos⟩)

/-- Boundary `k = 0`: fixed-length with `φ₁ = ⊤` yields `[true]` regardless of `w`. -/
def constTrueQuery : StringQuery 0 := ⟨⊤, ⊤⟩

example {w : List Bool} (hw : 2 ≤ w.length) : constTrueQuery.eval w hw = [true] := by
  have hl : (constTrueQuery.eval w hw).length = 1 :=
    (constTrueQuery.length_eval_of_top rfl hw).trans (pow_zero _)
  refine List.ext_getElem (by simp [hl]) fun i hi hi' => ?_
  have hi0 : i = 0 := by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi'
    exact hi'
  subst hi0
  rw [List.getElem_cons_zero]
  let t : Fin (constTrueQuery.toDomainInterpretation.card (ofString w hw)) :=
    ⟨0, by simpa only [StringQuery.length_eval] using hi⟩
  exact (constTrueQuery.getElem_eval_eq_true_iff hw t).mpr (Formula.realize_top.mpr trivial)

/-- A query using canonical numeric `max` to pick the last input bit as singleton output domain. -/
def lastBitQuery : StringQuery 1 where
  domain := Term.equal (Term.var 0) (max stringLanguage)
  bit := StringQuery.id.bit

example : lastBitQuery.eval w010 hw010 = [false] := by
  let M := ofString w010 hw010
  have hd (x : Fin 1 → Fin M.size) :
      lastBitQuery.toDomainInterpretation.domain.Realize x ↔ x 0 = ⟨2, by decide⟩ := by
    change ((Term.var (0 : Fin 1)).equal (max stringLanguage)).Realize x ↔ _
    rw [Formula.realize_equal]
    rfl
  obtain ⟨hc, hu⟩ := DomainInterpretation.unrank_eq_of_strictMono
    (I := lastBitQuery.toDomainInterpretation) (M := M)
    (fun (_ : Fin 1) _ => (⟨2, by decide⟩ : Fin M.size))
    (fun _ => (hd _).mpr rfl)
    (fun x hx => ⟨0, funext fun j => by
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact ((hd x).mp hx).symm⟩)
    (fun a b hab => by omega)
  refine List.ext_getElem (by rw [StringQuery.length_eval, hc]; rfl) fun i hi hi' => ?_
  have hi0 : i = 0 := by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi'
    exact hi'
  subst hi0
  rw [List.getElem_cons_zero, ← Bool.not_eq_true]
  let t : Fin (lastBitQuery.toDomainInterpretation.card M) := ⟨0, by rw [hc]; decide⟩
  rw [show (lastBitQuery.eval w010 hw010)[0] = true ↔ _ from
    lastBitQuery.getElem_eval_eq_true_iff hw010 t, hu t]
  change ¬ StringQuery.id.bit.Realize _
  rw [StringQuery.id, Formula.realize_rel]
  exact Bool.false_ne_true

/-- Non-reducibility witness: `∅` does not `≤_fo`-reduce to `univ`. -/
example : ¬ StringReduces ∅ Set.univ := fun h => by
  obtain ⟨_, _, I, hI⟩ := h.exists_query_reduces
  exact ((hI w010 hw010).mpr (Set.mem_univ _)).elim

/-- Instantiation: there is a decidable language not reducible to `{[]}` by `≤_fo`,
but `≤ₘ`-reducible to `{[]}`. -/
example : ∃ D : Set (List Bool), IsDecidable D encBits ∧ ¬StringReduces D {[]} ∧
    MappingReducible encBits encBits D ({[]} : Set (List Bool)) := by
  have he : IsDecidable ({[]} : Set (List Bool)) encBits :=
    recursivelyPresentable_P.isDecidable_of_mem (Set.finite_singleton _).mem_P
  obtain ⟨D, hD, hn⟩ := exists_isDecidable_not_stringReduces he
  exact ⟨D, hD, hn, hD.mappingReducible_of_mem_notMem (b₁ := []) (b₀ := [true])
    rfl (by simp)⟩

end CslibFrontierTests.FirstOrderString
