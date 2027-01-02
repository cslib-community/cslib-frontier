/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MaxExactThreeLin
public import CslibFrontier.Computability.Complexity.Problems.MaxExactThreeSAT
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.DictatorTest.Loops
public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.DictatorTest.Soundness
public import CslibFrontier.Computability.PolyTime.CSP.ApproxDistinguish
public import CslibFrontier.Logics.Propositional.CSP.E3SatTest
public import CslibFrontier.Logics.Propositional.CSP.HastadTest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unique Games hardness from Dictator-vs.-No-Notables tests

This module formalizes [O'Donnell, Theorem 7.40, Corollary 7.43, and Corollary 7.44, pp. 192–193]
[ODonnell2014] (with the full reduction of Exercises 7.30 and 7.31), turning any
`(α, β)`-Dictator-vs.-No-Notables test using a finite Boolean predicate set `Ψ` into a
polynomial-time gap-preserving reduction from `GapUniqueGames` to distinct-variable `Max-CSP(Ψ)`.

## Main definitions

* `Cslib.Complexity.UniqueGames.ugReduceWithLoops`: polynomial-time Unique Games reduction with
  exact self-loop preprocessing (`optLoopCount`, `looplessPart`), mapping any
  `Graph (Fin q → Fin q)` to a distinct-variable `CSP Rel ℕ` instance.
* `Cslib.Complexity.UniqueGames.e3SatConstraintToClause`,
  `Cslib.Complexity.UniqueGames.e3SatCSPToCNF`: polynomial-time value-preserving translation from
  `Max-E3-Sat` CSP instances (`CSP (Fin 3 → Bool) ℕ`) to exact distinct-variable 3-CNF formulas
  (`CNF ℕ`).

## Main results

* `Cslib.Complexity.UniqueGames.computableInPolyTime_ugReduce`,
  `Cslib.Complexity.UniqueGames.computableInPolyTime_ugReduceWithLoops`: multi-tape Turing
  polynomial-time certificates for the reduction.
* `Cslib.Complexity.UniqueGames.GapCSP_npHard_of_isDictatorVsNoNotables`,
  `Cslib.Complexity.UniqueGames.P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables`:
  **Theorem 7.40** [ODonnell2014]: under `UniqueGamesConjecture`, any
  `(α, β)`-Dictator-vs.-No-Notables test yields NP-hardness of distinguishing `optVal ≥ β - δ`
  from `optVal < α + δ` on distinct-variable `Max-CSP(Ψ)` instances, and no deterministic
  polynomial-time `(α + δ, β - δ)`-approximation algorithm exists unless `P = NP`.
* `Cslib.Complexity.UniqueGames.GapMaxExactThreeSAT_npHard_of_uniqueGamesConjecture`,
  `Cslib.Complexity.UniqueGames.P_eq_NP_of_isApproxAlg_e3Sat`:
  **Corollary 7.43** [ODonnell2014]: UG-hardness of `(7/8 + δ, 1 - δ)`-approximating Max-E3-Sat.
* `Cslib.Complexity.UniqueGames.GapExactThreeLin_npHard_of_uniqueGamesConjecture`,
  `Cslib.Complexity.UniqueGames.P_eq_NP_of_isApproxAlg_e3Lin`:
  **Corollary 7.44** [ODonnell2014]: UG-hardness of `(1/2 + δ, 1 - δ)`-approximating Max-E3-Lin.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.4 (Theorem 7.40, Corollaries 7.43–7.44,
  pp. 192–193) and §7.5 (Exercises 7.30–7.31, pp. 201–203)][ODonnell2014]
* [S. Khot, *On the power of unique 2-prover 1-round games*][Khot2002]
-/

public section

namespace Cslib.Complexity.UniqueGames

open Filter Topology
open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.PCP Cslib.PCP.Encoded
open Cslib.Complexity Cslib.Complexity.CSP Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Self-loop preprocessing reduction -/

/-- Full executable reduction from `Graph (Fin q → Fin q)` to distinct-variable `CSP Rel ℕ`
handling self-loops via exact loop counting (`optLoopCount`) and a fixed low-value no-instance
`F_no`. -/
@[expose] def ugReduceWithLoops {Rel : Type*} {q : ℕ} (T_q : CSP Rel (Fin q → Bool))
    (r K M qε qδ : ℕ) (hq : 0 < q) (F_no : CSP Rel ℕ)
    (g : Graph (Fin q → Fin q)) : CSP Rel ℕ :=
  if g.edges.isEmpty then
    []
  else if decide (g.edges.length < qδ * optLoopCount g) then
    []
  else if decide (g.edges.length < qε * ((loopEdges g).length - optLoopCount g)) then
    F_no
  else
    ugReduce T_q r K M hq (looplessPart g)

/-! ### Polynomial-time computability of the Unique Games reduction -/

section PolyTime

private noncomputable abbrev encPerm (q : ℕ) : (Fin q → Fin q) ↪ List Bool :=
  encPi (encFinEnum (Fin q))

private noncomputable abbrev encUGEdge (q : ℕ) : Edge (Fin q → Fin q) ↪ List Bool :=
  Edge.encoding (encPerm q)

private noncomputable abbrev encUGGraph (q : ℕ) : Graph (Fin q → Fin q) ↪ List Bool :=
  Graph.encoding (encPerm q)

private noncomputable abbrev encUGVar (q : ℕ) : ℕ × (Fin q → Bool) ↪ List Bool :=
  encProd encUnary (encPi encBool)

private noncomputable abbrev encClonedVar (q M : ℕ) :
    (ℕ × (Fin q → Bool)) × Fin M ↪ List Bool :=
  encProd (encUGVar q) (encFinEnum (Fin M))

private theorem list_zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ) (xs : List α)
    (ys : List β) :
    xs.zipWith f ys = (xs.zip ys).map fun p => f p.1 p.2 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

private theorem computableInPolyTime_tupleList {α : Type} (enc : α ↪ List Bool) (r : ℕ) :
    ComputableInPolyTime (fun xs : List α => tupleList xs r)
      (encList enc) (encList (encList enc)) := by
  induction r with
  | zero =>
    simpa [tupleList] using
      (const (encIn := encList enc) (encOut := encList (encList enc)) [[]])
  | succ r ih =>
    have hbody : ComputableInPolyTime (fun p : List α × α =>
        (tupleList p.1 r).map (p.2 :: ·))
        (encProd (encList enc) enc) (encList (encList enc)) := by
      have hcons : ComputableInPolyTime (fun p : α × List α => p.1 :: p.2)
          (encProd enc (encList enc)) (encList enc) := by
        polytime
      exact mapWith hcons (snd (encList enc) enc) (ih.comp (fst (encList enc) enc))
    simpa [tupleList] using flatMapWithInput (id' (encIn := encList enc)) hbody

private theorem computableInPolyTime_halfEdges {q : ℕ} (hq : 0 < q) :
    ComputableInPolyTime (halfEdges hq) (encUGGraph q) (encList (encUGEdge q)) := by
  have hinv : ComputableInPolyTime (invFn hq) (encPerm q) (encPerm q) := of_finite _
  have hpair : ComputableInPolyTime
      (fun e : Edge (Fin q → Fin q) => [e, ⟨e.dst, e.src, invFn hq e.constraint⟩])
      (encUGEdge q) (encList (encUGEdge q)) := by
    have hrev : ComputableInPolyTime
        (fun e : Edge (Fin q → Fin q) => Edge.mk e.dst e.src (invFn hq e.constraint))
        (encUGEdge q) (encUGEdge q) := by
      polytime
    polytime
  have hfm : ComputableInPolyTime
      (fun es : List (Edge (Fin q → Fin q)) =>
        es.flatMap fun e => [e, ⟨e.dst, e.src, invFn hq e.constraint⟩])
      (encList (encUGEdge q)) (encList (encUGEdge q)) :=
    flatMapWith (hpair.comp (snd (encList (encUGEdge q)) (encUGEdge q)))
      (id' (encIn := encList (encUGEdge q))) (id' (encIn := encList (encUGEdge q)))
  exact hfm.comp (Graph.encoding_edges_polyTime (encPerm q) (id' (encIn := encUGGraph q)))

private theorem computableInPolyTime_activeVerts {q : ℕ} (hq : 0 < q) :
    ComputableInPolyTime (activeVerts hq) (encUGGraph q) (encList encUnary) := by
  unfold activeVerts
  have hsrcs : ComputableInPolyTime (fun g : Graph (Fin q → Fin q) =>
      (halfEdges hq g).map Edge.src) (encUGGraph q) (encList encUnary) := by
    have hsrc : ComputableInPolyTime
        (fun p : Graph (Fin q → Fin q) × Edge (Fin q → Fin q) => p.2.src)
        (encProd (encUGGraph q) (encUGEdge q)) encUnary :=
      Edge.encoding_src_polyTime (encPerm q) (snd (encUGGraph q) (encUGEdge q))
    exact mapWith hsrc (id' (encIn := encUGGraph q)) (computableInPolyTime_halfEdges hq)
  exact ComputableInPolyTime.dedup hsrcs

private theorem computableInPolyTime_incEdges {q : ℕ} (hq : 0 < q) :
    ComputableInPolyTime (fun p : Graph (Fin q → Fin q) × ℕ => incEdges hq p.1 p.2)
      (encProd (encUGGraph q) encUnary) (encList (encUGEdge q)) := by
  unfold incEdges
  have htest : ComputableInPolyTime
      (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) =>
        decide (p.2.src = p.1.2))
      (encProd (encProd (encUGGraph q) encUnary) (encUGEdge q)) encBool := by
    have h1 : ComputableInPolyTime
        (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) => p.2.src)
        (encProd (encProd (encUGGraph q) encUnary) (encUGEdge q)) encUnary :=
      Edge.encoding_src_polyTime (encPerm q) (snd _ _)
    have h2 : ComputableInPolyTime
        (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) => p.1.2)
        (encProd (encProd (encUGGraph q) encUnary) (encUGEdge q)) encUnary :=
      (snd _ _).comp (fst _ _)
    exact h1.decide_eq' h2
  exact filterWithInput ((computableInPolyTime_halfEdges hq).comp (fst _ _)) htest

private theorem computableInPolyTime_weightMult (r K : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => weightMult r K p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  cases r with
  | zero =>
    simpa [weightMult] using snd encUnary encUnary
  | succ r =>
    simp only [weightMult, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hnum : ComputableInPolyTime (fun p : ℕ × ℕ => K * p.1 ^ r)
        (encProd encUnary encUnary) encUnary :=
      unary_mul' (const K) ((unary_pow r).comp (fst encUnary encUnary))
    have hden : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ r)
        (encProd encUnary encUnary) encUnary :=
      (unary_pow r).comp (snd encUnary encUnary)
    exact unary_div' hnum hden

private theorem computableInPolyTime_zipWith_ug {q : ℕ} (hq : 0 < q)
    (xs : List (Fin q → Bool)) :
    ComputableInPolyTime
      (fun hs : List (Edge (Fin q → Fin q)) =>
        xs.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs)
      (encList (encUGEdge q)) (encList (encUGVar q)) := by
  have hstep : ComputableInPolyTime
      (fun p : (Fin q → Bool) × Edge (Fin q → Fin q) =>
        (p.2.dst, p.1 ∘ invFn hq p.2.constraint))
      (encProd (encPi encBool) (encUGEdge q)) (encUGVar q) := by
    have hdst : ComputableInPolyTime
        (fun p : (Fin q → Bool) × Edge (Fin q → Fin q) => p.2.dst)
        (encProd (encPi encBool) (encUGEdge q)) encUnary :=
      Edge.encoding_dst_polyTime (encPerm q) (snd _ _)
    have hcomp : ComputableInPolyTime
        (fun p : (Fin q → Bool) × (Fin q → Fin q) => p.1 ∘ invFn hq p.2)
        (encProd (encPi encBool) (encPerm q)) (encPi encBool) := of_finite _
    have hcst : ComputableInPolyTime
        (fun p : (Fin q → Bool) × Edge (Fin q → Fin q) => p.1 ∘ invFn hq p.2.constraint)
        (encProd (encPi encBool) (encUGEdge q)) (encPi encBool) :=
      hcomp.comp ((fst _ _).prod (Edge.encoding_constraint_polyTime (encPerm q) (snd _ _)))
    exact hdst.prod hcst
  have hzip : ComputableInPolyTime
      (fun hs : List (Edge (Fin q → Fin q)) => xs.zip hs)
      (encList (encUGEdge q)) (encList (encProd (encPi encBool) (encUGEdge q))) :=
    (zip (encPi encBool) (encUGEdge q)).comp
      ((const xs).prod (id' (encIn := encList (encUGEdge q))))
  have heq : (fun hs : List (Edge (Fin q → Fin q)) =>
        xs.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs) =
      (fun hs : List (Edge (Fin q → Fin q)) =>
        (xs.zip hs).map fun p => (p.2.dst, p.1 ∘ invFn hq p.2.constraint)) := by
    funext hs
    exact list_zipWith_eq_map_zip _ _ _
  rw [heq]
  exact mapWith (hstep.comp (snd _ _)) (id' (encIn := encList (encUGEdge q))) hzip

private theorem computableInPolyTime_ugReduceVertex {Rel : Type} {q : ℕ}
    (encRel : Rel ↪ List Bool) (T_q : CSP Rel (Fin q → Bool)) (r K : ℕ) (hq : 0 < q) :
    ComputableInPolyTime
      (fun p : ℕ × List (Edge (Fin q → Fin q)) => ugReduceVertex T_q r K p.1 hq p.2)
      (encProd encUnary (encList (encUGEdge q))) (encCSP encRel (encUGVar q)) := by
  have hblock : ComputableInPolyTime
      (fun inc : List (Edge (Fin q → Fin q)) =>
        T_q.flatMap fun c => (tupleList inc r).map fun hs =>
          Constraint.mk c.rel
            (c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs))
      (encList (encUGEdge q)) (encCSP encRel (encUGVar q)) := by
    refine flatMapConst T_q fun c _ => ?_
    have hmk : ComputableInPolyTime
        (fun hs : List (Edge (Fin q → Fin q)) =>
          Constraint.mk c.rel
            (c.scope.zipWith (fun x e => (e.dst, x ∘ invFn hq e.constraint)) hs))
        (encList (encUGEdge q)) (encConstraint encRel (encUGVar q)) :=
      encConstraint_mk_polyTime (const c.rel) (computableInPolyTime_zipWith_ug hq c.scope)
    exact mapWith (hmk.comp (snd _ _)) (id' (encIn := encList (encUGEdge q)))
      (computableInPolyTime_tupleList (encUGEdge q) r)
  have hmult : ComputableInPolyTime
      (fun p : ℕ × List (Edge (Fin q → Fin q)) => weightMult r K p.1 p.2.length)
      (encProd encUnary (encList (encUGEdge q))) encUnary :=
    (computableInPolyTime_weightMult r K).comp
      ((fst _ _).prod ((length_list (encUGEdge q)).comp (snd _ _)))
  have hrep : ComputableInPolyTime
      (fun p : ℕ × List (Edge (Fin q → Fin q)) =>
        List.replicate (weightMult r K p.1 p.2.length) ())
      (encProd encUnary (encList (encUGEdge q))) (encList (encFinEnum Unit)) :=
    replicate hmult (const ())
  simpa [ugReduceVertex] using
    flatMapWithInput hrep (hblock.comp ((snd _ _).comp (fst _ _)))

private theorem computableInPolyTime_ugReduceRaw {Rel : Type} {q : ℕ}
    (encRel : Rel ↪ List Bool) (T_q : CSP Rel (Fin q → Bool)) (r K : ℕ) (hq : 0 < q) :
    ComputableInPolyTime (ugReduceRaw T_q r K hq)
      (encUGGraph q) (encCSP encRel (encUGVar q)) := by
  unfold ugReduceRaw
  have h2m : ComputableInPolyTime (fun p : Graph (Fin q → Fin q) × ℕ => 2 * p.1.edges.length)
      (encProd (encUGGraph q) encUnary) encUnary :=
    unary_mul' (const 2)
      ((length_list (encUGEdge q)).comp
        (Graph.encoding_edges_polyTime (encPerm q) (fst (encUGGraph q) encUnary)))
  have hbody : ComputableInPolyTime
      (fun p : Graph (Fin q → Fin q) × ℕ =>
        ugReduceVertex T_q r K (2 * p.1.edges.length) hq (incEdges hq p.1 p.2))
      (encProd (encUGGraph q) encUnary) (encCSP encRel (encUGVar q)) :=
    (computableInPolyTime_ugReduceVertex encRel T_q r K hq).comp
      (h2m.prod (computableInPolyTime_incEdges hq))
  exact flatMapWithInput (computableInPolyTime_activeVerts hq) hbody

private theorem computableInPolyTime_cloneCSP {Rel V : Type}
    (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) (r M : ℕ) :
    ComputableInPolyTime (cloneCSP (Rel := Rel) (V := V) r M)
      (encCSP encRel encV) (encCSP encRel (encProd encV (encFinEnum (Fin M)))) := by
  have hclone : ComputableInPolyTime (cloneConstraint (Rel := Rel) (V := V) r M)
      (encConstraint encRel encV) (encCSP encRel (encProd encV (encFinEnum (Fin M)))) := by
    unfold cloneConstraint
    refine mapConst (tupleList (List.finRange M) r) fun js _ => ?_
    have hzip : ComputableInPolyTime (fun c : Constraint Rel V => c.scope.zip js)
        (encConstraint encRel encV) (encList (encProd encV (encFinEnum (Fin M)))) :=
      (zip encV (encFinEnum (Fin M))).comp
        ((encConstraint_scope_polyTime (id' (encIn := encConstraint encRel encV))).prod (const js))
    have hrel : ComputableInPolyTime (fun c : Constraint Rel V => c.rel)
        (encConstraint encRel encV) encRel :=
      encConstraint_rel_polyTime (id' (encIn := encConstraint encRel encV))
    exact encConstraint_mk_polyTime hrel hzip
  unfold cloneCSP
  exact flatMapWith (hclone.comp (snd _ _)) (id' (encIn := encCSP encRel encV))
    (id' (encIn := encCSP encRel encV))

private theorem computableInPolyTime_dedupScopes {Rel V : Type} [DecidableEq V]
    (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (dedupScopes (Rel := Rel) (V := V))
      (encCSP encRel encV) (encCSP encRel encV) := by
  unfold dedupScopes
  exact ComputableInPolyTime.filter
    (ComputableInPolyTime.decide_nodup
      (encConstraint_scope_polyTime (id' (encIn := encConstraint encRel encV))))

private theorem computableInPolyTime_varCode (q M : ℕ) :
    ComputableInPolyTime (varCode q M) (encClonedVar q M) encUnary := by
  have heq : varCode q M = fun p => p.1.1 * (M * 2 ^ q) + p.2.val * 2 ^ q + bitCode p.1.2 := by
    funext ⟨⟨_, _⟩, _⟩; rfl
  rw [heq]
  have hv : ComputableInPolyTime (fun p : (ℕ × (Fin q → Bool)) × Fin M => p.1.1 * (M * 2 ^ q))
      (encClonedVar q M) encUnary :=
    unary_mul' ((fst _ _).comp (fst _ _)) (const (M * 2 ^ q))
  have hj_val : ComputableInPolyTime (fun j : Fin M => j.val) (encFinEnum (Fin M)) encUnary :=
    of_finite _
  have hj : ComputableInPolyTime (fun p : (ℕ × (Fin q → Bool)) × Fin M => p.2.val * 2 ^ q)
      (encClonedVar q M) encUnary :=
    unary_mul' (hj_val.comp (snd _ _)) (const (2 ^ q))
  have hb_fn : ComputableInPolyTime (bitCode (q := q)) (encPi encBool) encUnary := of_finite _
  have hb : ComputableInPolyTime (fun p : (ℕ × (Fin q → Bool)) × Fin M => bitCode p.1.2)
      (encClonedVar q M) encUnary :=
    hb_fn.comp ((snd _ _).comp (fst _ _))
  exact unary_add' (unary_add' hv hj) hb

/-- **Polynomial-time computability of `ugReduce`** into binary-encoded `CSP Rel ℕ`. -/
theorem computableInPolyTime_ugReduce {Rel : Type} {q : ℕ} (encRel : Rel ↪ List Bool)
    (T_q : CSP Rel (Fin q → Bool)) (r K M : ℕ) (hq : 0 < q) :
    ComputableInPolyTime (ugReduce T_q r K M hq)
      (Graph.encoding (encPi (encFinEnum (Fin q)))) (encCSP encRel encNat) := by
  have hunary : ComputableInPolyTime (ugReduce T_q r K M hq)
      (encUGGraph q) (encCSP encRel encUnary) := by
    unfold ugReduce
    have hrelabel : ComputableInPolyTime
        (CSP.relabel (Rel := Rel) (varCode q M))
        (encCSP encRel (encClonedVar q M)) (encCSP encRel encUnary) := by
      have hcr : ComputableInPolyTime (Constraint.relabel (Rel := Rel) (varCode q M))
          (encConstraint encRel (encClonedVar q M)) (encConstraint encRel encUnary) := by
        unfold Constraint.relabel
        have hmap : ComputableInPolyTime
            (fun c : Constraint Rel ((ℕ × (Fin q → Bool)) × Fin M) =>
              c.scope.map (varCode q M))
            (encConstraint encRel (encClonedVar q M)) (encList encUnary) :=
          mapWith ((computableInPolyTime_varCode q M).comp (snd _ _))
            (id' (encIn := encConstraint encRel (encClonedVar q M)))
            (encConstraint_scope_polyTime (id' (encIn := encConstraint encRel (encClonedVar q M))))
        exact encConstraint_mk_polyTime
          (encConstraint_rel_polyTime (id' (encIn := encConstraint encRel (encClonedVar q M)))) hmap
      unfold CSP.relabel
      exact mapWith (hcr.comp (snd _ _)) (id' (encIn := encCSP encRel (encClonedVar q M)))
        (id' (encIn := encCSP encRel (encClonedVar q M)))
    exact hrelabel.comp ((computableInPolyTime_dedupScopes encRel (encClonedVar q M)).comp
      ((computableInPolyTime_cloneCSP encRel (encUGVar q) r M).comp
        (computableInPolyTime_ugReduceRaw encRel T_q r K hq)))
  exact (computableInPolyTime_unary_to_binary encRel).comp hunary

private theorem computableInPolyTime_loopEdges (q : ℕ) :
    ComputableInPolyTime (loopEdges (q := q)) (encUGGraph q) (encList (encUGEdge q)) := by
  unfold loopEdges
  have htest : ComputableInPolyTime (fun e : Edge (Fin q → Fin q) => decide (e.src = e.dst))
      (encUGEdge q) encBool :=
    (Edge.encoding_src_polyTime (encPerm q) (id' (encIn := encUGEdge q))).decide_eq'
      (Edge.encoding_dst_polyTime (encPerm q) (id' (encIn := encUGEdge q)))
  exact (ComputableInPolyTime.filter htest).comp
    (Graph.encoding_edges_polyTime (encPerm q) (id' (encIn := encUGGraph q)))

private theorem computableInPolyTime_looplessPart (q : ℕ) :
    ComputableInPolyTime (looplessPart (q := q)) (encUGGraph q) (encUGGraph q) := by
  unfold looplessPart nonLoopEdges
  have htest : ComputableInPolyTime (fun e : Edge (Fin q → Fin q) => decide (e.src ≠ e.dst))
      (encUGEdge q) encBool := by
    have heq : (fun e : Edge (Fin q → Fin q) => decide (e.src ≠ e.dst)) =
        (fun e => if decide (e.src = e.dst) then false else true) := by
      funext e; by_cases h : e.src = e.dst <;> simp [h]
    rw [heq]
    exact ((Edge.encoding_src_polyTime (encPerm q) (id' (encIn := encUGEdge q))).decide_eq'
      (Edge.encoding_dst_polyTime (encPerm q) (id' (encIn := encUGEdge q)))).ite
      (const false) (const true)
  have hedges : ComputableInPolyTime
      (fun g : Graph (Fin q → Fin q) => g.edges.filter fun e => decide (e.src ≠ e.dst))
      (encUGGraph q) (encList (encUGEdge q)) :=
    (ComputableInPolyTime.filter htest).comp
      (Graph.encoding_edges_polyTime (encPerm q) (id' (encIn := encUGGraph q)))
  exact Graph.encoding_mk_polyTime (encPerm q)
    (Graph.encoding_vertices_polyTime (encPerm q) (id' (encIn := encUGGraph q))) hedges

private theorem computableInPolyTime_foldr_max_const {γ ι : Type} {encIn : γ ↪ List Bool}
    (as : List ι) {f : ι → γ → ℕ}
    (hf : ∀ a, ComputableInPolyTime (f a) encIn encUnary) :
    ComputableInPolyTime (fun x : γ => (as.map fun a => f a x).foldr max 0)
      encIn encUnary := by
  induction as with
  | nil => simpa using (const (encIn := encIn) (encOut := encUnary) 0)
  | cons a as ih =>
    exact unary_max.comp ((hf a).prod ih)

private theorem computableInPolyTime_optLoopCount (q : ℕ) :
    ComputableInPolyTime (optLoopCount (q := q)) (encUGGraph q) encUnary := by
  have hat : ComputableInPolyTime
      (fun p : Graph (Fin q → Fin q) × ℕ => optLoopCountAt p.1 p.2)
      (encProd (encUGGraph q) encUnary) encUnary := by
    unfold optLoopCountAt
    refine computableInPolyTime_foldr_max_const (List.finRange q) fun a => ?_
    have hfix : ComputableInPolyTime (fun π : Fin q → Fin q => decide (π a = a))
        (encPerm q) encBool := of_finite _
    have htest : ComputableInPolyTime
        (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) =>
          decide (p.2.src = p.1.2 ∧ p.2.constraint a = a))
        (encProd (encProd (encUGGraph q) encUnary) (encUGEdge q)) encBool := by
      have hsrc : ComputableInPolyTime
          (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) =>
            decide (p.2.src = p.1.2))
          (encProd (encProd (encUGGraph q) encUnary) (encUGEdge q)) encBool :=
        (Edge.encoding_src_polyTime (encPerm q) (snd _ _)).decide_eq'
          ((snd _ _).comp (fst _ _))
      have hcon : ComputableInPolyTime
          (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) =>
            decide (p.2.constraint a = a))
          (encProd (encProd (encUGGraph q) encUnary) (encUGEdge q)) encBool :=
        hfix.comp (Edge.encoding_constraint_polyTime (encPerm q) (snd _ _))
      have heq : (fun p : (Graph (Fin q → Fin q) × ℕ) × Edge (Fin q → Fin q) =>
            decide (p.2.src = p.1.2 ∧ p.2.constraint a = a)) =
          (fun p => if decide (p.2.src = p.1.2) then decide (p.2.constraint a = a) else false) := by
        funext p; by_cases h : p.2.src = p.1.2 <;> simp [h]
      rw [heq]
      exact hsrc.ite hcon (const false)
    exact countPWithInput ((computableInPolyTime_loopEdges q).comp (fst _ _)) htest
  have hverts : ComputableInPolyTime (loopVerts (q := q)) (encUGGraph q) (encList encUnary) := by
    unfold loopVerts
    have hsrcs : ComputableInPolyTime
        (fun g : Graph (Fin q → Fin q) => (loopEdges g).map Edge.src)
        (encUGGraph q) (encList encUnary) :=
      mapWith (Edge.encoding_src_polyTime (encPerm q) (snd _ _))
        (id' (encIn := encUGGraph q)) (computableInPolyTime_loopEdges q)
    exact ComputableInPolyTime.dedup hsrcs
  unfold optLoopCount
  exact unary_sum.comp (mapWith hat (id' (encIn := encUGGraph q)) hverts)

/-- **Polynomial-time computability of `ugReduceWithLoops`** into binary-encoded `CSP Rel ℕ`. -/
theorem computableInPolyTime_ugReduceWithLoops {Rel : Type} {q : ℕ} (encRel : Rel ↪ List Bool)
    (T_q : CSP Rel (Fin q → Bool)) (r K M qε qδ : ℕ) (hq : 0 < q) (F_no : CSP Rel ℕ) :
    ComputableInPolyTime (ugReduceWithLoops T_q r K M qε qδ hq F_no)
      (Graph.encoding (encPi (encFinEnum (Fin q)))) (encCSP encRel encNat) := by
  unfold ugReduceWithLoops
  have hm : ComputableInPolyTime (fun g : Graph (Fin q → Fin q) => g.edges.length)
      (encUGGraph q) encUnary :=
    (length_list (encUGEdge q)).comp
      (Graph.encoding_edges_polyTime (encPerm q) (id' (encIn := encUGGraph q)))
  have hL : ComputableInPolyTime (fun g : Graph (Fin q → Fin q) => (loopEdges g).length)
      (encUGGraph q) encUnary :=
    (length_list (encUGEdge q)).comp (computableInPolyTime_loopEdges q)
  have hopt : ComputableInPolyTime (optLoopCount (q := q)) (encUGGraph q) encUnary :=
    computableInPolyTime_optLoopCount q
  have hEmpty : ComputableInPolyTime (fun g : Graph (Fin q → Fin q) => g.edges.isEmpty)
      (encUGGraph q) encBool := by
    have heq : (fun g : Graph (Fin q → Fin q) => g.edges.isEmpty) =
        (fun g => decide (g.edges.length = 0)) := by
      funext g; cases g.edges <;> simp
    rw [heq]
    exact hm.decide_eq' (const 0)
  have hC1 : ComputableInPolyTime
      (fun g : Graph (Fin q → Fin q) => decide (g.edges.length < qδ * optLoopCount g))
      (encUGGraph q) encBool :=
    unary_lt' hm (unary_mul' (const qδ) hopt)
  have hC2 : ComputableInPolyTime
      (fun g : Graph (Fin q → Fin q) =>
        decide (g.edges.length < qε * ((loopEdges g).length - optLoopCount g)))
      (encUGGraph q) encBool :=
    unary_lt' hm (unary_mul' (const qε) (unary_sub' hL hopt))
  have hMain : ComputableInPolyTime
      (fun g : Graph (Fin q → Fin q) => ugReduce T_q r K M hq (looplessPart g))
      (encUGGraph q) (encCSP encRel encNat) :=
    (computableInPolyTime_ugReduce encRel T_q r K M hq).comp (computableInPolyTime_looplessPart q)
  exact hEmpty.ite (const []) (hC1.ite (const []) (hC2.ite (const F_no) hMain))

end PolyTime

/-! ### Theorem 7.40: Unique Games hardness from Dictator-vs.-No-Notables tests -/

private theorem ne_nil_of_isDictatorVsNoNotables {Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β : ℝ} {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hT : IsDictatorVsNoNotables arity sem α β T) {q : ℕ} (hq : 0 < q) : T q ≠ [] := by
  obtain ⟨err, herr, hsound⟩ := hT.exists_error
  have hgap : 0 < 1 - α := by linarith [hT.lt, hT.le_one]
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (Metric.tendsto_nhds.1 herr (1 - α) hgap)
  set ε : ℝ := min (η / 2) 1
  have hε0 : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have herr_lt : err ε < 1 - α := by
    have hdist : dist (err ε) 0 < 1 - α := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (by linarith), hε0⟩
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  intro hnil
  have h0 : (T q).expectedSatFraction sem (fun _ => (0 : ℝ)) ≤ α + err ε := by
    refine hsound ε hε0 hε1 q hq (fun _ => 0) (fun _ => by simp) fun i => ?_
    have hfc : ∀ S : Finset (Fin q), fourierCoeff (fun _ : Fin q → Bool => (0 : ℝ)) S = 0 :=
      fun S => by simp [fourierCoeff]
    rw [stableInfluence_eq_sum]
    simp [hfc, hε0.le]
  rw [hnil, expectedSatFraction_nil] at h0
  linarith

private theorem exists_ug_params {Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β : ℝ} {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hT : IsDictatorVsNoNotables arity sem α β T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r K M qε qδ : ℕ) (err : ℝ → ℝ) (ε γ : ℝ),
      (∀ q, 0 < q → ∀ c ∈ T q, c.scope.length ≤ r) ∧
      0 < K ∧ 0 < M ∧ r ≤ M ∧ 4 ≤ qε ∧ 4 ≤ qδ ∧
      0 < ε ∧ ε ≤ 1 ∧ 0 < γ ∧
      (∀ q, 0 < q → ∀ g : (Fin q → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
        (∀ i, stableInfluence (1 - ε) i g ≤ ε) → (T q).expectedSatFraction sem g ≤ α + err ε) ∧
      α + err ε + γ + 1 / (K : ℝ) + (r : ℝ) ^ 2 / M < α + δ ∧
      β - δ ≤ β - (r : ℝ) * (2 * (1 / (qε : ℝ))) - 1 / (K : ℝ) - (r : ℝ) ^ 2 / M ∧
      2 * (1 / (qδ : ℝ)) < γ * ε ^ 5 / 18 := by
  have : Finite Rel := hT.finite
  let _ := Fintype.ofFinite Rel
  let r : ℕ := Finset.univ.sup arity
  have hr : ∀ q, 0 < q → ∀ c ∈ T q, c.scope.length ≤ r := fun q hq c hc => by
    rw [hT.wellFormed q hq c hc]
    exact Finset.le_sup (Finset.mem_univ c.rel)
  obtain ⟨err, herr, hsound⟩ := hT.exists_error
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (Metric.tendsto_nhds.1 herr (δ / 4) (by positivity))
  let ε : ℝ := min (η / 2) 1
  have hε0 : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have herr_lt : err ε < δ / 4 := by
    have hdist : dist (err ε) 0 < δ / 4 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (by linarith), hε0⟩
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  let γ : ℝ := δ / 4
  have hγ : 0 < γ := by positivity
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 4)
  let K : ℕ := k0 + 1
  have hK : 0 < K := Nat.succ_pos _
  have hK_le : 1 / (K : ℝ) ≤ δ / 4 := by simpa [K] using hk0.le
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (r : ℝ) (4 * (r : ℝ) ^ 2 / δ))
  have hM : 0 < M := by
    have h0r : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    exact_mod_cast (h0r.trans (le_max_left _ _)).trans_lt hM_gt
  have hrM : r ≤ M := by exact_mod_cast ((le_max_left _ _).trans_lt hM_gt).le
  have hM_le : (r : ℝ) ^ 2 / M ≤ δ / 4 := by
    have hgt : 4 * (r : ℝ) ^ 2 / δ < M := (le_max_right _ _).trans_lt hM_gt
    rw [div_le_iff₀ (Nat.cast_pos.2 hM)]
    have h1 : 4 * (r : ℝ) ^ 2 < M * δ := (div_lt_iff₀ hδ).1 hgt
    linarith
  obtain ⟨qε, hqε_gt⟩ := exists_nat_gt (max (4 : ℝ) (4 * (r : ℝ) / δ))
  have hqε4 : 4 ≤ qε := by exact_mod_cast ((le_max_left _ _).trans_lt hqε_gt).le
  have hqε_le : (r : ℝ) * (2 * (1 / (qε : ℝ))) ≤ δ / 2 := by
    have hqpos : (0 : ℝ) < qε := by positivity
    have hgt : 4 * (r : ℝ) / δ < qε := (le_max_right _ _).trans_lt hqε_gt
    have h1 : 4 * (r : ℝ) < qε * δ := (div_lt_iff₀ hδ).1 hgt
    rw [show (r : ℝ) * (2 * (1 / (qε : ℝ))) = (2 * r) / qε by ring, div_le_iff₀ hqpos]
    linarith
  obtain ⟨qδ, hqδ_gt⟩ := exists_nat_gt (max (4 : ℝ) (36 / (γ * ε ^ 5)))
  have hqδ4 : 4 ≤ qδ := by exact_mod_cast ((le_max_left _ _).trans_lt hqδ_gt).le
  have hqδ_lt : 2 * (1 / (qδ : ℝ)) < γ * ε ^ 5 / 18 := by
    have hqpos : (0 : ℝ) < qδ := by positivity
    have hge5 : 0 < γ * ε ^ 5 := by positivity
    have hgt : 36 / (γ * ε ^ 5) < qδ := (le_max_right _ _).trans_lt hqδ_gt
    have h1 : 36 < qδ * (γ * ε ^ 5) := (div_lt_iff₀ hge5).1 hgt
    rw [show 2 * (1 / (qδ : ℝ)) = 2 / qδ by ring, div_lt_iff₀ hqpos]
    linarith
  exact ⟨r, K, M, qε, qδ, err, ε, γ, hr, hK, hM, hrM, hqε4, hqδ4, hε0, hε1, hγ,
    fun q hq => hsound ε hε0 hε1 q hq, by dsimp only [γ]; linarith, by linarith, hqδ_lt⟩

private theorem ugReduceWithLoops_maps_yes {Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β δ : ℝ} {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hT : IsDictatorVsNoNotables arity sem α β T)
    {r K M qε qδ L : ℕ} (hK : 0 < K) (hM : 0 < M) (hrM : r ≤ M)
    (hqε4 : 4 ≤ qε) (hqδ4 : 4 ≤ qδ) (hL : 0 < L)
    (hr : ∀ q, 0 < q → ∀ c ∈ T q, c.scope.length ≤ r)
    (hcomp : β - δ ≤ β - (r : ℝ) * (2 * (1 / (qε : ℝ))) - 1 / (K : ℝ) - (r : ℝ) ^ 2 / M)
    {F_no : CSP Rel ℕ} {g : Graph (Fin L → Fin L)}
    (hg : g ∈ (GapUniqueGames (Fin L) (1 - 1 / (qε : ℝ)) (1 / (qδ : ℝ))).yes) :
    let P : CSP Rel ℕ → Prop := fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup
    P (ugReduceWithLoops (T L) r K M qε qδ hL F_no g) ∧
      β - δ ≤ (ugReduceWithLoops (T L) r K M qε qδ hL F_no g).optVal sem := by
  have hval : 1 - 1 / (qε : ℝ) ≤ 1 - (g.toGraph permutationEval).unsatVal := hg.1
  have hUG : IsUniqueGame g := hg.2
  have hβ1 : β - δ ≤ 1 := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have hqεpos : (0 : ℝ) < qε := Nat.cast_pos.2 (by omega)
    have h1 : 0 ≤ (r : ℝ) * (2 * (1 / (qε : ℝ))) := by positivity
    have h2 : 0 ≤ 1 / (K : ℝ) := by positivity
    have h3 : 0 ≤ (r : ℝ) ^ 2 / M := by positivity
    linarith [hT.le_one]
  unfold ugReduceWithLoops
  split_ifs with hem hC1 hC2
  · exact ⟨⟨by simp [CSP.WellFormed], by simp⟩, by simpa [CSP.optVal_nil] using hβ1⟩
  · exact ⟨⟨by simp [CSP.WellFormed], by simp⟩, by simpa [CSP.optVal_nil] using hβ1⟩
  · exfalso
    have hne : g.edges ≠ [] := List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hem)
    have hlt : g.edges.length < qε * ((loopEdges g).length - optLoopCount g) :=
      of_decide_eq_true hC2
    have hqεpos : (0 : ℝ) < qε := Nat.cast_pos.2 (by omega)
    have hmpos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
    have hgt : 1 / (qε : ℝ) <
        (((loopEdges g).length - optLoopCount g : ℕ) : ℝ) / g.edges.length := by
      rw [div_lt_div_iff₀ hqεpos hmpos, one_mul, mul_comm]
      exact_mod_cast hlt
    linarith [loopUnsat_div_le_unsatVal hL hne]
  · have hne : g.edges ≠ [] := List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hem)
    have h1 : qδ * optLoopCount g ≤ g.edges.length := not_lt.1 (of_decide_eq_false
      (Bool.eq_false_iff.2 hC1))
    have h2 : qε * ((loopEdges g).length - optLoopCount g) ≤ g.edges.length :=
      not_lt.1 (of_decide_eq_false (Bool.eq_false_iff.2 hC2))
    have hle_loop := optLoopCount_le_length_loopEdges hL g
    have hhalf : 2 * (loopEdges g).length ≤ g.edges.length := by
      have h4a : 4 * optLoopCount g ≤ g.edges.length :=
        (Nat.mul_le_mul_right _ hqδ4).trans h1
      have h4b : 4 * ((loopEdges g).length - optLoopCount g) ≤ g.edges.length :=
        (Nat.mul_le_mul_right _ hqε4).trans h2
      omega
    obtain ⟨_, hll_u, _⟩ := unsatVal_looplessPart_bounds hL hne hhalf
    have hll_val : 1 - 2 * (1 / (qε : ℝ)) ≤
        1 - ((looplessPart g).toGraph permutationEval).unsatVal := by linarith
    refine ⟨⟨wellFormed_ugReduce (hT.wellFormed L hL) (hr L hL) hL _,
        fun _ hc => nodup_of_mem_ugReduce hL _ hc⟩, hcomp.trans ?_⟩
    exact le_optVal_ugReduce sem (T L) hK hM hrM (hr L hL) hL hT.le_one
      (hT.le_satFraction_dictator L) (isUniqueGame_looplessPart hUG) hll_val

private theorem ugReduceWithLoops_maps_no {Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β δ : ℝ} {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hT : IsDictatorVsNoNotables arity sem α β T)
    {r K M qε qδ L : ℕ} {err : ℝ → ℝ} {ε γ : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hrM : r ≤ M)
    (hqε4 : 4 ≤ qε) (hqδ4 : 4 ≤ qδ) (hL : 0 < L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr : ∀ q, 0 < q → ∀ c ∈ T q, c.scope.length ≤ r)
    (hsound : ∀ q, 0 < q → ∀ g : (Fin q → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ i, stableInfluence (1 - ε) i g ≤ ε) → (T q).expectedSatFraction sem g ≤ α + err ε)
    (hsnd_lt : α + err ε + γ + 1 / (K : ℝ) + (r : ℝ) ^ 2 / M < α + δ)
    (hqδ_lt : 2 * (1 / (qδ : ℝ)) < γ * ε ^ 5 / 18)
    {F_no : CSP Rel ℕ}
    (hFno_P : F_no.WellFormed arity ∧ ∀ c ∈ F_no, c.scope.Nodup)
    (hFno_opt : F_no.optVal sem < α + δ)
    {g : Graph (Fin L → Fin L)}
    (hg : g ∈ (GapUniqueGames (Fin L) (1 - 1 / (qε : ℝ)) (1 / (qδ : ℝ))).no) :
    let P : CSP Rel ℕ → Prop := fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup
    P (ugReduceWithLoops (T L) r K M qε qδ hL F_no g) ∧
      (ugReduceWithLoops (T L) r K M qε qδ hL F_no g).optVal sem < α + δ := by
  have hval : 1 - (g.toGraph permutationEval).unsatVal ≤ 1 / (qδ : ℝ) := hg.1.1
  have hUG : IsUniqueGame g := hg.2
  have hqδpos : (0 : ℝ) < qδ := Nat.cast_pos.2 (by omega)
  have hne : g.edges ≠ [] := by
    intro hnil
    have hlen0 : g.edges.length = 0 := by simp [hnil]
    have : IsEmpty (Fin g.edges.length) := ⟨fun i => by have := i.isLt; omega⟩
    have : Nonempty (ℕ → Fin L) := ⟨fun _ => ⟨0, hL⟩⟩
    have h0 : (g.toGraph permutationEval).unsatVal = 0 :=
      (g.toGraph permutationEval).unsatVal_of_isEmpty
    rw [h0] at hval
    have hq4 : (4 : ℝ) ≤ qδ := by exact_mod_cast hqδ4
    have : 1 / (qδ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
    linarith
  unfold ugReduceWithLoops
  split_ifs with hem hC1 hC2
  · exact absurd (List.isEmpty_iff.1 hem) hne
  · exfalso
    have hlt : g.edges.length < qδ * optLoopCount g := of_decide_eq_true hC1
    have hmpos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
    have hgt : 1 / (qδ : ℝ) < (optLoopCount g : ℝ) / g.edges.length := by
      rw [div_lt_div_iff₀ hqδpos hmpos, one_mul, mul_comm]
      exact_mod_cast hlt
    linarith [optLoopCount_div_le_one_sub_unsatVal hL hne]
  · exact ⟨hFno_P, hFno_opt⟩
  · have h1 : qδ * optLoopCount g ≤ g.edges.length := not_lt.1 (of_decide_eq_false
      (Bool.eq_false_iff.2 hC1))
    have h2 : qε * ((loopEdges g).length - optLoopCount g) ≤ g.edges.length :=
      not_lt.1 (of_decide_eq_false (Bool.eq_false_iff.2 hC2))
    have hle_loop := optLoopCount_le_length_loopEdges hL g
    have hhalf : 2 * (loopEdges g).length ≤ g.edges.length := by
      have h4a : 4 * optLoopCount g ≤ g.edges.length :=
        (Nat.mul_le_mul_right _ hqδ4).trans h1
      have h4b : 4 * ((loopEdges g).length - optLoopCount g) ≤ g.edges.length :=
        (Nat.mul_le_mul_right _ hqε4).trans h2
      omega
    obtain ⟨hll_ne, _, hll_s⟩ := unsatVal_looplessPart_bounds hL hne hhalf
    refine ⟨⟨wellFormed_ugReduce (hT.wellFormed L hL) (hr L hL) hL _,
      fun _ hc => nodup_of_mem_ugReduce hL _ hc⟩, ?_⟩
    by_contra hge
    push Not at hge
    have hbound := le_one_sub_unsatVal_of_le_optVal_ugReduce sem (T L) hK hM hrM (hr L hL) hL
      (ne_nil_of_isDictatorVsNoNotables hT hL) (isUniqueGame_looplessPart hUG)
      (loopless_looplessPart g) hll_ne hε0 hε1 (hsound L hL) (hsnd_lt.le.trans hge)
    linarith

/-- **Theorem 7.40 (Gap-problem NP-hardness form)** [O'Donnell, Theorem 7.40, p. 192]
[ODonnell2014]: assuming the Unique Games Conjecture (`UniqueGamesConjecture`), if `T` is an
`(α, β)`-Dictator-vs.-No-Notables test using predicate set `(arity, sem)`, then for every `δ > 0`
with `α + δ ≤ β - δ`, the distinct-variable gap problem `GapCSP sem P (β - δ) (α + δ)` is
NP-hard. -/
theorem GapCSP_npHard_of_isDictatorVsNoNotables {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β : ℝ} {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hUGC : UniqueGamesConjecture) (hT : IsDictatorVsNoNotables arity sem α β T)
    (encRel : Rel ↪ List Bool) {δ : ℝ} (hδ : 0 < δ) (hgap : α + δ ≤ β - δ) :
    PromiseProblem.NPHard (encCSP encRel encNat)
      (GapCSP sem (fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup) (β - δ) (α + δ) hgap) := by
  obtain ⟨r, K, M, qε, qδ, err, ε, γ, hr, hK, hM, hrM, hqε4, hqδ4, hε0, hε1, _, hsound,
    hsnd_lt, hcomp, hqδ_lt⟩ := exists_ug_params hT hδ
  have hqεpos : (0 : ℝ) < qε := Nat.cast_pos.2 (by omega)
  have hqδpos : (0 : ℝ) < qδ := Nat.cast_pos.2 (by omega)
  have hqε_le4 : 1 / (qε : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hqε4)
  have hqδ_le4 : 1 / (qδ : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hqδ4)
  obtain ⟨L, hL_hard⟩ := hUGC (1 / (qε : ℝ)) (1 / (qδ : ℝ)) (by positivity) (by positivity)
    (by linarith)
  have hqδ_pos : 0 < qδ := by omega
  let F_no : CSP Rel ℕ := ugReduce (T qδ) r K M hqδ_pos (bipartiteCyclicUG qδ)
  have hFno_P : F_no.WellFormed arity ∧ ∀ c ∈ F_no, c.scope.Nodup :=
    ⟨wellFormed_ugReduce (hT.wellFormed qδ hqδ_pos) (hr qδ hqδ_pos) hqδ_pos _,
      fun _ hc => nodup_of_mem_ugReduce hqδ_pos _ hc⟩
  have hFno_opt : F_no.optVal sem < α + δ := by
    by_contra hge
    push Not at hge
    have hbound := le_one_sub_unsatVal_of_le_optVal_ugReduce sem (T qδ) hK hM hrM
      (hr qδ hqδ_pos) hqδ_pos (ne_nil_of_isDictatorVsNoNotables hT hqδ_pos)
      (isUniqueGame_bipartiteCyclicUG qδ) (loopless_bipartiteCyclicUG qδ)
      (edges_ne_nil_bipartiteCyclicUG hqδ_pos) hε0 hε1 (hsound qδ hqδ_pos) (hsnd_lt.le.trans hge)
    have hcyc := one_sub_unsatVal_bipartiteCyclicUG_le hqδ_pos
    have hpos_q : (0 : ℝ) < 1 / (qδ : ℝ) := by positivity
    linarith
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine hL_hard.trans ⟨fun _ => F_no, const F_no, fun g hg => ?_, fun _ _ => ⟨hFno_P, hFno_opt⟩⟩
    exfalso
    have : IsEmpty (ℕ → Fin 0) := ⟨fun f => (f 0).elim0⟩
    have h1 : (g.toGraph permutationEval).unsatVal = 1 :=
      (g.toGraph permutationEval).unsatVal_eq_one_of_isEmpty
    have hg1 : 1 - 1 / (qε : ℝ) ≤ 1 - (g.toGraph permutationEval).unsatVal := hg.1
    linarith
  · exact hL_hard.trans ⟨ugReduceWithLoops (T L) r K M qε qδ hL F_no,
      computableInPolyTime_ugReduceWithLoops encRel (T L) r K M qε qδ hL F_no,
      fun _ hg => ugReduceWithLoops_maps_yes hT hK hM hrM hqε4 hqδ4 hL hr hcomp hg,
      fun _ hg => ugReduceWithLoops_maps_no hT hK hM hrM hqε4 hqδ4 hL hε0 hε1 hr hsound
        hsnd_lt hqδ_lt hFno_P hFno_opt hg⟩

private theorem computableInPolyTime_checkedSem {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime
      (fun p : Rel × List Bool => if p.2.length = arity p.1 then sem p.1 p.2 else false)
      (encSemInput encRel encBool) encBool := by
  have hbranch : ∀ r : Rel, ComputableInPolyTime
      (fun p : Rel × List Bool => if p.2.length = arity r then sem r p.2 else false)
      (encSemInput encRel encBool) encBool := fun r => by
    let trueLists : List (List Bool) := (tupleList [false, true] (arity r)).filter (sem r)
    have hmem_tuple : ∀ bs : List Bool, bs ∈ tupleList [false, true] (arity r) ↔
        bs.length = arity r := fun bs => by
      rw [mem_tupleList_iff]
      exact and_iff_left fun b _ => by cases b <;> simp
    have heq : (fun p : Rel × List Bool =>
          if p.2.length = arity r then sem r p.2 else false) =
        (fun p : Rel × List Bool => trueLists.any fun bs => decide (p.2 = bs)) := by
      funext ⟨_, vs⟩
      by_cases hlen : vs.length = arity r
      · simp only [hlen, ↓reduceIte]
        cases hsem : sem r vs
        · refine Eq.symm (List.any_eq_false.2 fun bs hbs => ?_)
          have hbf := List.mem_filter.1 hbs
          simp only [decide_eq_true_eq]
          intro h
          rw [← h, hsem] at hbf
          exact Bool.false_ne_true hbf.2
        · refine Eq.symm (List.any_eq_true.2 ⟨vs, List.mem_filter.2
            ⟨(hmem_tuple vs).2 hlen, hsem⟩, by simp⟩)
      · simp only [hlen, ↓reduceIte]
        refine Eq.symm (List.any_eq_false.2 fun bs hbs => ?_)
        have hbs_len := (hmem_tuple bs).1 (List.mem_filter.1 hbs).1
        simp only [decide_eq_true_eq]
        intro h
        exact hlen (h ▸ hbs_len)
    rw [heq]
    exact anyConst trueLists fun bs _ =>
      (snd encRel (encList encBool)).decide_eq' (const bs)
  exact finite_cases (fst encRel (encList encBool)) hbranch

/-- **Theorem 7.40 (Approximation-algorithm form)** [O'Donnell, Theorem 7.40, p. 192][ODonnell2014]:
assuming the Unique Games Conjecture (`UniqueGamesConjecture`), if `T` is an
`(α, β)`-Dictator-vs.-No-Notables test using predicate set `(arity, sem)`, then for EVERY `δ > 0`,
the existence of a deterministic polynomial-time `(α + δ, β - δ)`-approximation algorithm for
distinct-variable `Max-CSP(Ψ)` implies `P enc = NP enc` for every encoding `enc`. -/
theorem P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β : ℝ} {T : ∀ n : ℕ, CSP Rel (Fin n → Bool)}
    (hUGC : UniqueGamesConjecture) (hT : IsDictatorVsNoNotables arity sem α β T)
    (encRel : Rel ↪ List Bool) {δ : ℝ} (hδ : 0 < δ) {A : CSP Rel ℕ → List (ℕ × Bool)}
    (hA : IsApproxAlg sem encRel encBool false
      (fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup) (α + δ) (β - δ) A)
    {ι : Type*} (enc : ι ↪ List Bool) :
    P enc = NP enc := by
  have : Finite Rel := hT.finite
  let P_adm : CSP Rel ℕ → Prop := fun F => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup
  let sem' : Rel → List Bool → Bool := fun r vs => if vs.length = arity r then sem r vs else false
  have hsem'_eval : ∀ F : CSP Rel ℕ, F.WellFormed arity → ∀ σ : ℕ → Bool,
      F.satFraction sem' σ = F.satFraction sem σ := fun F hwf σ => by
    by_cases hF : F = []
    · simp [hF, CSP.satFraction_nil]
    · rw [CSP.satFraction_of_ne_nil sem' σ hF, CSP.satFraction_of_ne_nil sem σ hF]
      congr 2
      refine List.countP_congr fun c hc => ?_
      simp only [Constraint.eval, sem', List.length_map, hwf c hc, ↓reduceIte]
  have hsem'_opt : ∀ F : CSP Rel ℕ, F.WellFormed arity → F.optVal sem' = F.optVal sem :=
    fun F hwf => by
      simp only [CSP.optVal_eq_iSup]
      congr 1; funext σ; exact hsem'_eval F hwf σ
  let δ' : ℝ := min (δ / 2) ((β - α) / 4)
  have hδ' : 0 < δ' := lt_min (by linarith) (by linarith [hT.lt])
  have hgap : α + δ' ≤ β - δ' := by
    have : δ' ≤ (β - α) / 4 := min_le_right _ _
    linarith [hT.lt]
  have hhard := GapCSP_npHard_of_isDictatorVsNoNotables hUGC hT encRel hδ' hgap
  have hA' : IsApproxAlg sem' encRel encBool false P_adm (α + δ) (β - δ') A :=
    ⟨hA.polyTime, fun F hP hβ' => by
      rw [hsem'_opt F hP.1] at hβ'
      rw [hsem'_eval F hP.1]
      have hle : β - δ ≤ β - δ' := by linarith [min_le_left (δ / 2) ((β - α) / 4)]
      exact hA.approx F hP (hle.trans hβ')⟩
  have hlt : α + δ' < α + δ := by linarith [min_le_left (δ / 2) ((β - α) / 4)]
  obtain ⟨dec, hdec⟩ := exists_isDistinguishAlg_of_isApproxAlg hlt
    (computableInPolyTime_checkedSem arity sem encRel) hA'
  have hmem' : GapCSP sem' P_adm (β - δ') (α + δ') hgap ∈ PromiseP (encCSP encRel encNat) :=
    hdec.mem_PromiseP hgap
  have heq_gap : GapCSP sem P_adm (β - δ') (α + δ') hgap =
      GapCSP sem' P_adm (β - δ') (α + δ') hgap := by
    ext F
    · simp only [mem_yes_GapCSP]; exact and_congr_right fun hP => by rw [hsem'_opt F hP.1]
    · simp only [mem_no_GapCSP]; exact and_congr_right fun hP => by rw [hsem'_opt F hP.1]
  rw [← heq_gap] at hmem'
  exact hhard.P_eq_NP_of_mem_PromiseP hmem' enc

/-! ### Corollary 7.44: UG-hardness of Max-E3-Lin -/

/-- **Corollary 7.44 (Gap-problem NP-hardness form)** [O'Donnell, Corollary 7.44, p. 193]
[ODonnell2014]: assuming the Unique Games Conjecture, for every `δ > 0` with `1 / 2 + δ < 1 - δ`,
`GapExactThreeLin (1 - δ) (1 / 2 + δ)` is NP-hard. -/
theorem GapExactThreeLin_npHard_of_uniqueGamesConjecture (hUGC : UniqueGamesConjecture)
    {δ : ℝ} (hδ : 0 < δ) (hgap : 1 / 2 + δ < 1 - δ) :
    PromiseProblem.NPHard (encCSP encBool encNat) (GapExactThreeLin (1 - δ) (1 / 2 + δ)) := by
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  obtain ⟨T, hT⟩ := exists_isDictatorVsNoNotables_e3Lin hδ2_pos hδ2_lt
  have hgap' : 1 / 2 + δ / 2 ≤ (1 - δ / 2) - δ / 2 := by linarith
  have hhard := GapCSP_npHard_of_isDictatorVsNoNotables hUGC hT encBool hδ2_pos hgap'
  refine hhard.mono (fun F hF => ?_) (fun F hF => ?_)
  · rw [mem_yes_GapExactThreeLin]
    rw [mem_yes_GapCSP, CSP.optVal_def] at hF
    exact ⟨fun e he => ⟨hF.1.1 e he, hF.1.2 e he⟩, by linarith [hF.2]⟩
  · rw [mem_no_GapExactThreeLin hgap]
    rw [mem_no_GapCSP, CSP.optVal_def] at hF
    exact ⟨fun e he => ⟨hF.1.1 e he, hF.1.2 e he⟩, by linarith [hF.2]⟩

/-- **Corollary 7.44 (Approximation-algorithm form)** [O'Donnell, Corollary 7.44, p. 193]
[ODonnell2014]: assuming the Unique Games Conjecture, for EVERY `δ > 0`, a deterministic
polynomial-time `(1 / 2 + δ, 1 - δ)`-approximation algorithm for distinct-variable Max-E3-Lin
implies `P enc = NP enc` for every encoding `enc`. -/
theorem P_eq_NP_of_isApproxAlg_e3Lin (hUGC : UniqueGamesConjecture) {δ : ℝ} (hδ : 0 < δ)
    {A : CSP Bool ℕ → List (ℕ × Bool)}
    (hA : IsApproxAlg paritySem encBool encBool false
      (fun F => F.WellFormed e3LinArity ∧ ∀ c ∈ F, c.scope.Nodup) (1 / 2 + δ) (1 - δ) A)
    {ι : Type*} (enc : ι ↪ List Bool) :
    P enc = NP enc := by
  let δ' : ℝ := min (δ / 2) (1 / 8)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'_lt : δ' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨T, hT⟩ := exists_isDictatorVsNoNotables_e3Lin hδ'_pos hδ'_lt
  have hA' : IsApproxAlg paritySem encBool encBool false
      (fun F => F.WellFormed e3LinArity ∧ ∀ c ∈ F, c.scope.Nodup)
      (1 / 2 + δ') ((1 - δ') - δ') A :=
    ⟨hA.polyTime, fun F hP hβ => by
      have h1 : 1 - δ ≤ (1 - δ') - δ' := by linarith [min_le_left (δ / 2) (1 / 8)]
      have h2 : 1 / 2 + δ' ≤ 1 / 2 + δ := by linarith [min_le_left (δ / 2) (1 / 8)]
      exact h2.trans (hA.approx F hP (h1.trans hβ))⟩
  exact P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables hUGC hT encBool hδ'_pos hA' enc

/-! ### Corollary 7.43: UG-hardness of Max-E3-Sat -/

/-- Translate a `Max-E3-Sat` CSP constraint `⟨p, [v₀, v₁, v₂]⟩` into the 3-literal CNF clause
`[(v₀, p 0), (v₁, p 1), (v₂, p 2)]`. -/
@[expose] def e3SatConstraintToClause (c : Constraint (Fin 3 → Bool) ℕ) : Clause ℕ :=
  c.scope.zip (List.ofFn c.rel)

/-- Translate a `Max-E3-Sat` CSP instance into a CNF formula. -/
@[expose] def e3SatCSPToCNF (F : CSP (Fin 3 → Bool) ℕ) : CNF ℕ :=
  F.map e3SatConstraintToClause

/-- On well-formed 3-literal constraints, `e3SatConstraintToClause` preserves evaluation. -/
theorem eval_e3SatConstraintToClause {c : Constraint (Fin 3 → Bool) ℕ}
    (hc : c.scope.length = 3) (σ : ℕ → Bool) :
    (e3SatConstraintToClause c).eval σ = c.eval e3SatSem σ := by
  rcases c with ⟨rel, sc⟩
  match sc, hc with
  | [v₀, v₁, v₂], _ =>
    simp [e3SatConstraintToClause, Constraint.eval, e3SatSem, MaxCSP.clauseSem,
      Clause.eval, Literal.eval, List.ofFn_succ, Bool.beq_comm]

/-- On well-formed distinct-variable constraints, `e3SatConstraintToClause` produces an exact
3-clause with three distinct variables. -/
theorem isExactThreeDistinct_e3SatConstraintToClause {c : Constraint (Fin 3 → Bool) ℕ}
    (hlen : c.scope.length = 3) (hnd : c.scope.Nodup) :
    (e3SatConstraintToClause c).IsExactThreeDistinct := by
  rcases c with ⟨rel, sc⟩
  match sc, hlen with
  | [v₀, v₁, v₂], _ =>
    simp only [e3SatConstraintToClause, List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons,
      List.zip_nil_right, Clause.IsExactThreeDistinct, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, true_and]
    exact hnd

/-- On well-formed `Max-E3-Sat` CSP instances, `e3SatCSPToCNF` preserves the maximization value:
`1 - (e3SatCSPToCNF F).unsatVal = F.optVal e3SatSem`. -/
theorem one_sub_unsatVal_e3SatCSPToCNF {F : CSP (Fin 3 → Bool) ℕ}
    (hwf : F.WellFormed e3SatArity) :
    1 - (e3SatCSPToCNF F).unsatVal = F.optVal e3SatSem := by
  rw [CSP.optVal_def]
  congr 1
  have hcount : ∀ σ : ℕ → Bool, (e3SatCSPToCNF F).countUnsat σ =
      F.countP (fun c => !Constraint.eval e3SatSem σ c) := fun σ => by
    simp only [CNF.countUnsat, e3SatCSPToCNF, List.countP_map]
    refine List.countP_congr fun c hc => ?_
    simp [eval_e3SatConstraintToClause (hwf c hc) σ]
  have hlen : (e3SatCSPToCNF F).length = F.length := List.length_map _
  have : Nonempty (ℕ → Bool) := ⟨fun _ => false⟩
  simp only [CNF.unsatVal, CSP.unsatVal, this, ↓reduceIte, hcount, hlen]

/-- `e3SatCSPToCNF` is computable in polynomial time from `encCSP (encPi encBool) encNat` to
`encCNF`. -/
theorem computableInPolyTime_e3SatCSPToCNF :
    ComputableInPolyTime e3SatCSPToCNF (encCSP (encPi encBool) encNat) encCNF := by
  have hofFn : ComputableInPolyTime (List.ofFn (α := Bool) (n := 3))
      (encPi encBool) (encList encBool) := of_finite _
  have hclause : ComputableInPolyTime e3SatConstraintToClause
      (encConstraint (encPi encBool) encNat) (encList (encProd encNat encBool)) := by
    unfold e3SatConstraintToClause
    exact (zip encNat encBool).comp
      ((encConstraint_scope_polyTime (id' (encIn := encConstraint (encPi encBool) encNat))).prod
        (hofFn.comp (encConstraint_rel_polyTime
          (id' (encIn := encConstraint (encPi encBool) encNat)))))
  unfold e3SatCSPToCNF encCNF
  exact mapWith (hclause.comp (snd _ _)) (id' (encIn := encCSP (encPi encBool) encNat))
    (id' (encIn := encCSP (encPi encBool) encNat))

/-- **Corollary 7.43 (Gap-problem NP-hardness form)** [O'Donnell, Corollary 7.43, p. 193]
[ODonnell2014]: assuming the Unique Games Conjecture, for every `δ > 0` with `7 / 8 + δ < 1 - δ`,
`GapMaxExactThreeSAT (1 - δ) (7 / 8 + δ)` is NP-hard. -/
theorem GapMaxExactThreeSAT_npHard_of_uniqueGamesConjecture (hUGC : UniqueGamesConjecture)
    {δ : ℝ} (hδ : 0 < δ) (hgap : 7 / 8 + δ < 1 - δ) :
    PromiseProblem.NPHard encCNF (GapMaxExactThreeSAT (1 - δ) (7 / 8 + δ)) := by
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 / 8 := by linarith
  obtain ⟨T, hT⟩ := exists_isDictatorVsNoNotables_e3Sat hδ2_pos hδ2_lt
  have hgap' : (7 / 8 + δ / 2) + δ / 2 ≤ 1 - δ / 2 := by linarith
  have hhard := GapCSP_npHard_of_isDictatorVsNoNotables hUGC hT (encPi encBool) hδ2_pos hgap'
  refine hhard.trans ⟨e3SatCSPToCNF, computableInPolyTime_e3SatCSPToCNF, fun F hF => ?_,
    fun F hF => ?_⟩
  · rw [mem_yes_GapMaxExactThreeSAT, one_sub_unsatVal_e3SatCSPToCNF hF.1.1]
    refine ⟨fun cl hcl => ?_, by linarith [hF.2]⟩
    rcases List.mem_map.1 hcl with ⟨c, hcF, rfl⟩
    exact isExactThreeDistinct_e3SatConstraintToClause (hF.1.1 c hcF) (hF.1.2 c hcF)
  · rw [mem_no_GapMaxExactThreeSAT hgap, one_sub_unsatVal_e3SatCSPToCNF hF.1.1]
    refine ⟨fun cl hcl => ?_, by linarith [hF.2]⟩
    rcases List.mem_map.1 hcl with ⟨c, hcF, rfl⟩
    exact isExactThreeDistinct_e3SatConstraintToClause (hF.1.1 c hcF) (hF.1.2 c hcF)

/-- **Corollary 7.43 (Approximation-algorithm form)** [O'Donnell, Corollary 7.43, p. 193]
[ODonnell2014]: assuming the Unique Games Conjecture, for EVERY `δ > 0`, a deterministic
polynomial-time `(7 / 8 + δ, 1 - δ)`-approximation algorithm for distinct-variable Max-E3-Sat
implies `P enc = NP enc` for every encoding `enc`. -/
theorem P_eq_NP_of_isApproxAlg_e3Sat (hUGC : UniqueGamesConjecture) {δ : ℝ} (hδ : 0 < δ)
    {A : CSP (Fin 3 → Bool) ℕ → List (ℕ × Bool)}
    (hA : IsApproxAlg e3SatSem (encPi encBool) encBool false
      (fun F => F.WellFormed e3SatArity ∧ ∀ c ∈ F, c.scope.Nodup) (7 / 8 + δ) (1 - δ) A)
    {ι : Type*} (enc : ι ↪ List Bool) :
    P enc = NP enc := by
  let δ' : ℝ := min (δ / 2) (1 / 32)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'_lt : δ' < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨T, hT⟩ := exists_isDictatorVsNoNotables_e3Sat hδ'_pos hδ'_lt
  have hA' : IsApproxAlg e3SatSem (encPi encBool) encBool false
      (fun F => F.WellFormed e3SatArity ∧ ∀ c ∈ F, c.scope.Nodup)
      ((7 / 8 + δ') + δ') (1 - δ') A :=
    ⟨hA.polyTime, fun F hP hβ => by
      have h1 : 1 - δ ≤ 1 - δ' := by linarith [min_le_left (δ / 2) (1 / 32)]
      have h2 : (7 / 8 + δ') + δ' ≤ 7 / 8 + δ := by linarith [min_le_left (δ / 2) (1 / 32)]
      exact h2.trans (hA.approx F hP (h1.trans hβ))⟩
  exact P_eq_NP_of_isApproxAlg_of_isDictatorVsNoNotables hUGC hT (encPi encBool) hδ'_pos hA' enc

end Cslib.Complexity.UniqueGames
