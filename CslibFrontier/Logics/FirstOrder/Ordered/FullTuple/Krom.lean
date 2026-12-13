/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.DomainInterpretation
public import CslibFrontier.Logics.SecondOrder.Krom
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.Horn
import CslibFrontier.Logics.FirstOrder.Operator.Tuple

/-!
# Ordered full-tuple interpretations pull back SO∃-Krom sentences

A full-tuple ordered interpretation `I : FullTupleInterpretation L L' k` pulls back any SO∃-Krom
sentence `Φ` over `language L'` to an SO∃-Krom sentence `I.onKromSentence Φ` over `language L`.
Each relation variable of arity `r` becomes a relation variable of arity `r * k`, and each clause
of width `w` becomes a clause of width `w * k` whose guard is pulled back via `I.onFormula`.

Because `lexEquiv : (Fin k → Fin n) ≃ Fin (n ^ k)` is a bijection on the full tuple domain,
`Operator.Tuple.blockEquiv lexEquiv` identifies `r * k`-tuples over `Fin n` bijectively with
`r`-tuples over `Fin (n ^ k)`, preserving truth on the canonical rank universe `Fin (n ^ k)`
(`realize_onKromSentence`) and on the mapped structure `I.toDomainInterpretation.map`
(`realize_onKromSentence_map`).

## Main definitions

* `Cslib.Logic.FO.Ordered.FullTupleInterpretation.onKromSentence`: pull back an SO∃-Krom sentence
  along a full-tuple ordered interpretation.

## Main results

* `Cslib.Logic.FO.Ordered.FullTupleInterpretation.realize_onKromSentence`: the sentence pullback
  preserves truth on the canonical lexicographically ranked universe `Fin (n ^ k)`.
* `Cslib.Logic.FO.Ordered.FullTupleInterpretation.realize_onKromSentence_map`: the sentence
  pullback preserves truth on `I.toDomainInterpretation.map`.

## References

* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  for SO∃-Krom encodings over tuple universes. Section and theorem locators are unverified.
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Proposition 3.5 and Remark 1.32, for
  first-order tuple interpretations on canonical ordered structures.
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Ordered.FullTupleInterpretation

variable {L L' : Language} [L'.IsRelational] {k : ℕ}
  (I : FullTupleInterpretation L L' k)

private def scaleKromLit {V : Type} {arity : V → ℕ} {w : ℕ}
    (l : ESO.Krom.Lit arity (Fin w)) :
    ESO.Krom.Lit (fun i => arity i * k) (Fin (w * k)) where
  atom := scaleAtom (k := k) l.atom
  pol := l.pol

/-- Pull back a Krom clause over `language L'` along `I`, multiplying its variable width and every
relation arity by `k`. -/
private noncomputable def onKromClause {V : Type} {arity : V → ℕ}
    (C : ESO.Krom.Clause (language L') arity) :
    ESO.Krom.Clause (language L) (fun i => arity i * k) where
  width := C.width * k
  guard := (I.onFormula C.guard).relabel finProdFinEquiv
  lit₁? := C.lit₁?.map (scaleKromLit (k := k))
  lit₂? := C.lit₂?.map (scaleKromLit (k := k))

/-- Pull back an SO∃-Krom sentence along a full-tuple ordered interpretation, scaling every
relation arity and clause width by the tuple dimension `k`. -/
noncomputable def onKromSentence (Φ : ESO.Krom.Sentence (language L')) :
    ESO.Krom.Sentence (language L) where
  Var := Φ.Var
  arity i := Φ.arity i * k
  clauses := Φ.clauses.map I.onKromClause

private theorem holds_scaleKromLit {n : ℕ} {V : Type} {arity : V → ℕ} {w : ℕ}
    (l : ESO.Krom.Lit arity (Fin w))
    {Rs : ∀ i, Set (Fin (arity i * k) → Fin n)}
    {Rt : ∀ i, Set (Fin (arity i) → Fin (n ^ k))}
    (hrel : ∀ i xs, xs ∈ Rs i ↔ Operator.Tuple.blockEquiv lexEquiv (arity i) xs ∈ Rt i)
    (xs : Fin (w * k) → Fin n) :
    (scaleKromLit (k := k) l).Holds Rs xs ↔
      l.Holds Rt (Operator.Tuple.blockEquiv lexEquiv w xs) := by
  have hatom := holds_scaleAtom (k := k) l.atom hrel xs
  cases hp : l.pol
  · simp only [ESO.Krom.Lit.Holds, scaleKromLit, hp, Bool.false_eq_true, ↓reduceIte]
    exact not_congr hatom
  · simp only [ESO.Krom.Lit.Holds, scaleKromLit, hp, ↓reduceIte]
    exact hatom

variable {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]

private theorem holds_onKromClause (hk : 0 < k) {V : Type} {arity : V → ℕ}
    (C : ESO.Krom.Clause (language L') arity)
    {Rs : ∀ i, Set (Fin (arity i * k) → Fin n)}
    {Rt : ∀ i, Set (Fin (arity i) → Fin (n ^ k))}
    (hrel : ∀ i xs, xs ∈ Rs i ↔ Operator.Tuple.blockEquiv lexEquiv (arity i) xs ∈ Rt i) :
    letI := I.inputStructure (n := n)
    letI : Fact (2 ≤ n ^ k) := ⟨two_le_pow (n := n) hk⟩
    (I.onKromClause C).Holds Rs ↔ C.Holds Rt := by
  let _ := I.inputStructure (n := n)
  let _ : Fact (2 ≤ n ^ k) := ⟨two_le_pow (n := n) hk⟩
  let eW := Operator.Tuple.blockEquiv (lexEquiv (n := n) (k := k)) C.width
  refine eW.forall_congr fun xs => imp_congr ?_ (or_congr ?_ ?_)
  · simp only [onKromClause, Formula.realize_relabel]
    exact I.realize_onFormula hk C.guard fun i j => xs (finProdFinEquiv (i, j))
  · cases h : C.lit₁? <;>
      simp only [onKromClause, h, Option.map_none, Option.map_some, Option.elim_none,
        Option.elim_some, holds_scaleKromLit _ hrel xs, eW]
  · cases h : C.lit₂? <;>
      simp only [onKromClause, h, Option.map_none, Option.map_some, Option.elim_none,
        Option.elim_some, holds_scaleKromLit _ hrel xs, eW]

/-- **Full-tuple pullback preserves SO∃-Krom truth** on the canonical lexicographically ranked
universe `Fin (n ^ k)`. -/
theorem realize_onKromSentence (hk : 0 < k) (Φ : ESO.Krom.Sentence (language L')) :
    (I.onKromSentence Φ).Realize (Fin n) ↔
      letI := I.inputStructure (n := n)
      letI : Fact (2 ≤ n ^ k) := ⟨two_le_pow (n := n) hk⟩
      Φ.Realize (Fin (n ^ k)) := by
  let _ := I.inputStructure (n := n)
  let _ : Fact (2 ≤ n ^ k) := ⟨two_le_pow (n := n) hk⟩
  refine ⟨fun ⟨Rs, hRs⟩ => ?_, fun ⟨Rt, hRt⟩ => ?_⟩
  · have hrel (i : Φ.Var) (xs : Fin (Φ.arity i * k) → Fin n) : xs ∈ Rs i ↔
        Operator.Tuple.blockEquiv lexEquiv (Φ.arity i) xs ∈
          {ys | (Operator.Tuple.blockEquiv lexEquiv (Φ.arity i)).symm ys ∈ Rs i} :=
      iff_of_eq <| congrArg (· ∈ Rs i)
        ((Operator.Tuple.blockEquiv lexEquiv (Φ.arity i)).symm_apply_apply xs).symm
    exact ⟨_, fun C hC => (I.holds_onKromClause hk C hrel).mp (hRs _ (List.mem_map_of_mem hC))⟩
  · refine ⟨fun i => {xs | Operator.Tuple.blockEquiv lexEquiv (Φ.arity i) xs ∈ Rt i},
      fun C' hC' => ?_⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    exact (I.holds_onKromClause hk C fun _ _ => Iff.rfl).mpr (hRt C hC)

/-- **Full-tuple pullback preserves SO∃-Krom truth on mapped ordered structures.** -/
theorem realize_onKromSentence_map (hk : 0 < k) (Φ : ESO.Krom.Sentence (language L'))
    (M : Structure L) :
    (I.onKromSentence Φ).Realize M ↔
      Φ.Realize (I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hk) M) := by
  let _ := I.inputStructure (n := M.size)
  let _ : Fact (2 ≤ M.size ^ k) := ⟨two_le_pow (n := M.size) hk⟩
  exact (I.realize_onKromSentence (n := M.size) hk Φ).trans
    (Φ.realize_iff_of_equiv (I.mapInputEquiv hk M)).symm

end Cslib.Logic.FO.Ordered.FullTupleInterpretation
