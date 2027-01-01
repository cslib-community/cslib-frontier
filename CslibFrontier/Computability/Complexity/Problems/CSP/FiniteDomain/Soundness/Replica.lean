/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Covers
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Expanded

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover

/-!
# Replica Transport and Terminal-Box Core Lifting

Internal support module for `MainInduction` providing:
1. Generic `Replica` transport across injective variable embeddings (`subdirect_of_replicas`,
   `linear_of_replicas`, and `embed_linked_witness`).
2. Finite-box terminal-theory selection (`exists_terminal_box`), expanded-covering `BoxTest`
   packaging (`exists_auxiliary_test`), and dividing-fibre descent (`dividing_fibre_descent`).
3. Core assignment lifting (`CoreLift`) through disjoint union, simultaneous blocking-tree
   attachment, `Δ`-coherence constraints, and crucial-weakening extraction (`join_separated_tests`,
   `attach_separated_tests`, `extract_lifted_core`, `retained_core_copy`).

## Main definitions

* `Cslib.Complexity.FinCSP.Replica`
* `Cslib.Complexity.FinCSP.BoxTest`
* `Cslib.Complexity.FinCSP.BoxTest.Hit`
* `Cslib.Complexity.FinCSP.FromCore`
* `Cslib.Complexity.FinCSP.CoreLift`
* `Cslib.Complexity.FinCSP.FibreCoherent`

## Main results

* `Cslib.Complexity.FinCSP.subdirect_of_replicas`
* `Cslib.Complexity.FinCSP.linear_of_replicas`
* `Cslib.Complexity.FinCSP.exists_terminal_box`
* `Cslib.Complexity.FinCSP.dividing_fibre_descent`
* `Cslib.Complexity.FinCSP.extract_lifted_core`
* `Cslib.Complexity.FinCSP.retained_core_copy`
* `Cslib.Complexity.FinCSP.embed_linked_witness`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

section Replica

variable {d m : ℕ} {V U : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
  {ι : Fin V.numVars → Fin U.numVars}

public section

/-- A constraint after variable embedding and permutation, with no relation enlargement. -/
@[expose] def Replica (d : ℕ) {n l : ℕ} (u : Fin n → Fin l) (b c : MultiConstraint) : Prop :=
  ∃ e : Fin c.scope.length ≃ Fin b.scope.length,
    (∀ i, ∃ h : b.scope[(e i).val] < n, c.scope[i.val] = (u ⟨b.scope[(e i).val], h⟩).val) ∧
    ∀ r : Fin b.scope.length → Fin d, r ∈ b.relSet d ↔ r ∘ e ∈ c.relSet d

end

/-- A copied path contains every pair realized on the original path. -/
theorem path_of_replicas
    (fwd : ∀ b ∈ V.constraints, ∃ c ∈ U.constraints, Replica d ι b c)
    {p : List PathStep} {x y : Fin V.numVars} (hp : V.IsPath x.val y.val p) :
    ∃ q, U.IsPath (ι x).val (ι y).val q ∧ pathRel d p ⊆ pathRel d q := by
  induction p generalizing x with
  | nil => exact ⟨[], congrArg (fun v => (ι v).val) (Fin.ext hp), Set.Subset.rfl⟩
  | cons s ps ih =>
    obtain ⟨z, ⟨hb, ⟨hi, hx⟩, ⟨hj, hz⟩⟩, rest⟩ := hp
    obtain ⟨c, hc, e, sc, rel⟩ := fwd _ hb
    let i : Fin s.constraint.scope.length := ⟨s.srcPos, hi⟩
    let j : Fin s.constraint.scope.length := ⟨s.dstPos, hj⟩
    have atPos (k : Fin s.constraint.scope.length) : ∃ h : s.constraint.scope[k.val] < V.numVars,
        c.scope[(e.symm k).val] = (ι ⟨_, h⟩).val := by
      simpa only [e.apply_symm_apply] using sc (e.symm k)
    obtain ⟨hv, ev⟩ := atPos j
    let v : Fin V.numVars := ⟨z, hz ▸ hv⟩
    obtain ⟨q, hq, sub⟩ := ih (x := v) rest
    let step : PathStep := ⟨c, (e.symm i).val, (e.symm j).val⟩
    refine ⟨step :: q, ⟨(ι v).val, ⟨hc, ⟨(e.symm i).isLt, (atPos i).choose_spec.trans
      (congrArg (fun a => (ι a).val) (Fin.ext hx))⟩, ⟨(e.symm j).isLt, ev.trans
      (congrArg (fun a => (ι a).val) (Fin.ext hz))⟩⟩, hq⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨r, ⟨_, _, t, ht, ha, hr⟩, tail⟩
    refine ⟨r, ⟨(e.symm i).isLt, (e.symm j).isLt, t ∘ e, (rel t).mp ht, ?_, ?_⟩, sub tail⟩
    · exact (congrArg t (e.apply_symm_apply i)).trans ha
    · exact (congrArg t (e.apply_symm_apply j)).trans hr

/-- Active connectivity and linkage survive unused extra vertices. -/
theorem linked_of_replicas (dom : ∀ x, U.domSet d (ι x).val = V.domSet d x.val)
    (fwd : ∀ b ∈ V.constraints, ∃ c ∈ U.constraints, Replica d ι b c)
    (back : ∀ c ∈ U.constraints, ∃ b ∈ V.constraints, Replica d ι b c)
    (link : V.IsActiveLinked d) : U.IsActiveLinked d := by
  have active (c) (hc : c ∈ U.constraints) (x) (hx : x ∈ c.scope) :
      ∃ v : Fin V.numVars, x = (ι v).val ∧ ∃ b ∈ V.constraints, v.val ∈ b.scope := by
    obtain ⟨b, hb, e, sc, _⟩ := back c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    let i : Fin c.scope.length := ⟨j, hj⟩
    exact ⟨_, (sc i).choose_spec, b, hb, List.getElem_mem (e i).isLt⟩
  constructor
  · intro c hc x hx c' hc' y hy
    obtain ⟨u, rfl, b, hb, hu⟩ := active c hc x hx
    obtain ⟨v, rfl, b', hb', hv⟩ := active c' hc' y hy
    obtain ⟨p, hp⟩ := link.1 b hb _ hu b' hb' _ hv
    obtain ⟨q, hq, _⟩ := path_of_replicas fwd (x := u) (y := v) hp
    exact ⟨q, hq⟩
  intro c hc x hx a ha b hb
  obtain ⟨u, rfl, r, hr, hu⟩ := active c hc x hx
  obtain ⟨_, _, p, hp, h⟩ := link.2 r hr _ hu a ((dom u).subset ha) b ((dom u).subset hb)
  obtain ⟨q, hq, sub⟩ := path_of_replicas fwd (x := u) (y := u) hp
  exact ⟨ha, hb, q, hq, sub h⟩

public section

/-- Restrict solutions to reflect subdirectness. -/
theorem subdirect_of_replicas (dom : ∀ x, U.domSet d (ι x).val = V.domSet d x.val)
    (fwd : ∀ b ∈ V.constraints, ∃ c ∈ U.constraints, Replica d ι b c)
    (sub : IsSubdirectSolutionSet d U) : IsSubdirectSolutionSet d V := by
  intro x a
  obtain ⟨s, hs, h⟩ := sub (ι x) ⟨a.val, (dom x).symm.subset a.property⟩
  refine ⟨s ∘ ι, ⟨fun v => (dom v).subset (hs.1 _), fun b hb => ?_⟩, h⟩
  obtain ⟨c, hc, e, sc, rel⟩ := fwd b hb
  obtain ⟨h', ht⟩ := hs.2 c hc
  have f (i : Fin b.scope.length) : b.scope[i.val] < V.numVars := by
    simpa only [e.apply_symm_apply] using (sc (e.symm i)).choose
  refine ⟨f, (rel _).mpr ?_⟩
  have eq : (fun i => (s ∘ ι) ⟨_, f i⟩) ∘ e = fun j => s ⟨_, h' j⟩ :=
    funext fun j => congrArg s (Fin.ext (sc j).choose_spec.symm)
  rwa [eq]

end

variable [NeZero m] {hi : ∀ a : Fin d, w (fun _ => a) = a}

/-- Two-coordinate form of the bridge property, independent of equality casts. -/
def MatchingBridge (E : Set (Fin d)) (X : IdemAlg (wnuSig m) E) (R : SetRel E E)
    (F : Set (Fin d)) (Y : IdemAlg (wnuSig m) F) (T : SetRel F F) : Prop :=
  ∃ δ : SetRel (E × E) (F × F), (∀ (a : E) (b : F), a.val = b.val → ((a, a), (b, b)) ∈ δ) ∧
    IsCongBridge X Y R T δ

/-- Recover the reflexive-bridge formulation for equal variables. -/
theorem matchingBridge_iff {p : V.HasPolymorphism d w} (idem : ∀ a, w (fun _ => a) = a)
    (x y : ℕ) (hx : x < V.numVars) (hy : y < V.numVars) (eq : x = y)
    (R : SetRel (V.domSet d x) (V.domSet d x)) (T : SetRel (V.domSet d y) (V.domSet d y)) :
    let X := V.domWNUAlg d w idem p ⟨x, hx⟩
    MatchingBridge _ X R _ (V.domWNUAlg d w idem p ⟨y, hy⟩) T ↔
      ∃ δ : SetRel (V.domSet d x × V.domSet d x) (V.domSet d x × V.domSet d x),
        (∀ a, ((a, a), (a, a)) ∈ δ) ∧ IsCongBridge X X R
          (show SetRel (V.domSet d x) (V.domSet d x) from eq ▸ T) δ := by
  subst y
  exact ⟨fun ⟨δ, h, g⟩ => ⟨δ, fun a => h a a rfl, g⟩,
    fun ⟨δ, h, g⟩ => ⟨δ, fun a b hab => (Subtype.ext hab : a = b) ▸ h a, g⟩⟩

public section

/-- Transfer both coordinates independently before recovering the shared-variable cast. -/
theorem linear_of_replicas (inj : Function.Injective ι)
    (dom : ∀ x, U.domSet d (ι x).val = V.domSet d x.val)
    (back : ∀ c ∈ U.constraints, ∃ b ∈ V.constraints, Replica d ι b c)
    {fv : V.WellFormed d} {pv : V.HasPolymorphism d w}
    (fu : U.WellFormed d) (pu : U.HasPolymorphism d w)
    (lin : IsConnectedLinearType V w hi fv pv) : IsConnectedLinearType U w hi fu pu := by
  have src (c) (hc : c ∈ U.constraints) :
      ∃ k : Fin V.constraints.length, Replica d ι V.constraints[k] c := by
    obtain ⟨b, hb, h⟩ := back c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨k, hk⟩, h⟩
  have dm {b c : MultiConstraint} {e : Fin c.scope.length ≃ Fin b.scope.length}
      (sc : ∀ i, ∃ h : b.scope[(e i).val] < V.numVars,
        c.scope[i.val] = (ι ⟨b.scope[(e i).val], h⟩).val) (i) :
      U.domSet d c.scope[i.val] = V.domSet d b.scope[(e i).val] :=
    (congrArg (U.domSet d) (sc i).choose_spec).trans (dom _)
  refine ⟨?_, ?_, ?_⟩
  · intro c hc i
    obtain ⟨b, hb, e, sc, rel⟩ := back c hc
    exact isRectangularAt_of_perm e (dm (b := b) (c := c) sc) rel i (lin.1 _ hb _)
  · intro j _ _ i
    obtain ⟨k, e, sc, rel⟩ := src _ (List.getElem_mem j.isLt)
    exact (copy_coordinate (I := V) (J := U) (b := V.constraints[k]) (c := U.constraints[j]) e
      (dm (b := V.constraints[k]) (c := U.constraints[j]) sc) rel
      (fv.2.2 _ (List.getElem_mem k.isLt)).1 (fu.2.2 _ (List.getElem_mem j.isLt)).1 pv pu hi
      (fun _ X R => X.IsLinearCong R) i).mpr (lin.2.1 k (e i))
  intro j l i r eq
  obtain ⟨k, e, sc, rel⟩ := src _ (List.getElem_mem j.isLt)
  obtain ⟨n, f, sc', rel'⟩ := src _ (List.getElem_mem l.isLt)
  let b := V.constraints[k]
  let a := V.constraints[n]
  let c := U.constraints[j]
  let t := U.constraints[l]
  have bk := (fv.2.2 b (List.getElem_mem k.isLt)).1
  have an := (fv.2.2 a (List.getElem_mem n.isLt)).1
  have cj := (fu.2.2 c (List.getElem_mem j.isLt)).1
  have tl := (fu.2.2 t (List.getElem_mem l.isLt)).1
  have same : b.scope[(e i).val] = a.scope[(f r).val] := congrArg Fin.val (inj (Fin.ext
    ((sc i).choose_spec.symm.trans (eq.trans (sc' r).choose_spec)) :
    ι ⟨_, (sc i).choose⟩ = ι ⟨_, (sc' r).choose⟩))
  have br := (matchingBridge_iff (V := V) (p := pv) hi _ _ (sc i).choose (sc' r).choose same
    (conAt (b.domRelSet d V) (e i)) (conAt (a.domRelSet d V) (f r))).mpr
      (lin.2.2 k n (e i) (f r) same)
  have left := (copy_coordinate (I := V) (J := U) (b := b) (c := c) e
    (dm (b := b) (c := c) sc) rel bk cj pv pu hi (fun E X R =>
      MatchingBridge E X R _ (a.scopeAlg d V w hi pv an (f r))
        (conAt (a.domRelSet d V) (f r))) i).mpr br
  have both := (copy_coordinate (I := V) (J := U) (b := a) (c := t) f
    (dm (b := a) (c := t) sc') rel' an tl pv pu hi
    (MatchingBridge _ (c.scopeAlg d U w hi pu cj i) (conAt (c.domRelSet d U) i)) r).mpr left
  exact (matchingBridge_iff (V := U) (p := pu) hi _ _ (cj _ (List.getElem_mem i.isLt))
    (tl _ (List.getElem_mem r.isLt)) eq (conAt (c.domRelSet d U) i)
    (conAt (t.domRelSet d U) r)).mp both

end

end Replica

public section

/-- Choose a maximal realized theory of tests above a given point. Any test failing there is
separated from it, pointwise, by tests true there. -/
theorem exists_terminal_box {α β : Type*} (U : Finset α) (hit : β → α → Prop)
    (b : α) (hb : b ∈ U) :
    ∃ a ∈ U, (∀ t, hit t b → hit t a) ∧
      ∀ t, ¬ hit t a → ∀ c ∈ U, hit t c → ∃ s, hit s a ∧ ¬ hit s c := by
  classical
  let le (x y : α) := ∀ t, hit t x → hit t y
  let cone (x : α) := U.filter (le x)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (cone b) (fun x => (cone x).card)
    ⟨b, Finset.mem_filter.mpr ⟨hb, fun _ => id⟩⟩
  obtain ⟨hau, hba⟩ := Finset.mem_filter.mp ha
  refine ⟨a, hau, hba, fun t hta c hc htc => ?_⟩
  by_contra! h
  have hsub : cone c ⊆ cone a := by
    intro x hx
    obtain ⟨hx, hcx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, fun s hs => hcx s (h s hs)⟩
  have hlt : cone c ⊂ cone a := ⟨hsub, fun hrev => hta
    ((Finset.mem_filter.mp (hrev (Finset.mem_filter.mpr ⟨hau, fun _ => id⟩))).2 t htc)⟩
  exact (Finset.card_lt_card hlt).not_ge
    (hmin c (Finset.mem_filter.mpr ⟨hc, fun s hs => h s (hba s hs)⟩))

/-- Transport satisfaction of same-variable weakenings by testing expanded coverings. Crucial
extraction at the missed box supplies duplicate-free scopes. -/
theorem lift_weakening_box {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    {B C : Fin I.numVars → Set (Fin d)}
    (lift : ∀ (T : MultiSortedCSP) (S : Fin T.numVars → Fin I.numVars),
      T.WellFormed d → T.Is1Consistent d → T.HasPolymorphism d w → IsExpandedCovering d T I S →
      (T.solutionSet d ∩ {s | ∀ x, s x ∈ B (S x)}).Nonempty →
      (T.solutionSet d ∩ {s | ∀ x, s x ∈ C (S x)}).Nonempty)
    {J : MultiSortedCSP} (wf : J.WellFormed d) (one : J.Is1Consistent d)
    (poly : J.HasPolymorphism d w) (weak : J.IsWeakeningOf d I) :
    (J.solutionSet d ∩ {s | ∀ x, s x ∈ B (x.cast weak.1)}).Nonempty →
    (J.solutionSet d ∩ {s | ∀ x, s x ∈ C (x.cast weak.1)}).Nonempty := by
  rintro ⟨s, hs, hb⟩
  by_contra hn
  obtain ⟨cs, wf', poly', weak', one', _, _, cr⟩ := J.exists_crucial_weakening w hi wf one poly
    _ (Set.not_nonempty_iff_eq_empty.mp hn)
  let T : MultiSortedCSP := ⟨J.numVars, J.domains, cs⟩
  have he : IsExpandedCovering d T I (Fin.cast weak.1) := by
    refine ⟨fun x => (MultiSortedCSP.isWeakeningOf_spec weak).1 x.val, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have mem : T.constraints[j] ∈ T.constraints := List.getElem_mem hj
    obtain ⟨a, ha, g, hg, hga⟩ := weak'.2.2 _ mem
    obtain ⟨b, hbm, f, hf, hfb⟩ := weak.2.2 _ ha
    refine Or.inl ⟨fun i => (wf'.2.2 _ mem).1 _ (List.getElem_mem i.isLt), ?_, b, hbm,
      f ∘ g, fun i => (hf (g i)).trans (hg i), fun u hu => hga _ (hfb u hu)⟩
    intro i l e
    exact List.nodup_iff_injective_getElem.mp (cr.2 ⟨j, hj⟩).1 (congrArg Fin.val e)
  exact Set.not_nonempty_iff_eq_empty.mpr cr.1 (lift T _ wf' one' poly' he
    ⟨s, (MultiSortedCSP.isWeakeningOf_spec weak').2.1 s hs, hb⟩)

/-- A 1-consistent, `w`-invariant expanded covering test for boxes on `I`. -/
structure BoxTest {d m : ℕ} (I : MultiSortedCSP) (w : (Fin m → Fin d) → Fin d) where
  /-- Underlying CSP instance. -/
  obj : MultiSortedCSP
  /-- Variable projection into `I`. -/
  proj : Fin obj.numVars → Fin I.numVars
  /-- Well-formedness of `obj`. -/
  wf : obj.WellFormed d
  /-- 1-consistency of `obj`. -/
  one : obj.Is1Consistent d
  /-- Polymorphism invariance of `obj`. -/
  poly : obj.HasPolymorphism d w
  /-- Expanded-covering morphism into `I`. -/
  exp : IsExpandedCovering d obj I proj

/-- Feasibility of a `BoxTest` in the pulled-back box. -/
@[expose] def BoxTest.Hit {d m : ℕ} {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (P : BoxTest I w) (B : Fin I.numVars → Set (Fin d)) : Prop :=
  (P.obj.solutionSet d ∩ {s | ∀ x, s x ∈ B (P.proj x)}).Nonempty

/-- Package all pointwise separators in a single auxiliary instance. Keeps a trivial component
over the original variables to make the projection surjective even for a singleton `U`. -/
theorem exists_auxiliary_test {d m : ℕ} {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (wf : I.WellFormed d) (poly : I.HasPolymorphism d w)
    (U : Finset (Fin I.numVars → Set (Fin d))) {A : Fin I.numVars → Set (Fin d)}
    (ha : A ∈ U) (hne : ∀ x, (A x).Nonempty) (hsub : ∀ x, A x ⊆ I.domSet d x.val)
    (sep : ∀ T : BoxTest I w, ¬ T.Hit A → ∀ C ∈ U, T.Hit C →
      ∃ P : BoxTest I w, P.Hit A ∧ ¬ P.Hit C) :
    ∃ Q : BoxTest I w, Function.Surjective Q.proj ∧ Q.Hit A ∧
      ∀ C ∈ U, Q.Hit C → ∀ T : BoxTest I w, T.Hit C → T.Hit A := by
  classical
  let blank : BoxTest I w := ⟨⟨I.numVars, I.domains, []⟩, id,
    ⟨wf.1, wf.2.1, by simp⟩, ⟨by simp, by simp⟩, ⟨poly.1, by simp⟩, ⟨fun _ => rfl, by simp⟩⟩
  have hb : blank.Hit A := by
    choose s hs using hne
    exact ⟨s, ⟨fun x => hsub x (hs x), fun _ h => nomatch h⟩, hs⟩
  have pick (C : ↥U) : ∃ P : BoxTest I w, P.Hit A ∧
      (C.val = A → Function.Surjective P.proj) ∧
      (P.Hit C.val → ∀ T : BoxTest I w, T.Hit C.val → T.Hit A) := by
    by_cases h : ∀ T : BoxTest I w, T.Hit C.val → T.Hit A
    · exact ⟨blank, hb, fun _ => Function.surjective_id, fun _ => h⟩
    push Not at h
    obtain ⟨T, ht, hn⟩ := h
    obtain ⟨P, hp, hpc⟩ := sep T hn C.val C.property ht
    exact ⟨P, hp, fun e => (hn (e ▸ ht)).elim, fun hc => (hpc hc).elim⟩
  choose P hp hsur htest using pick
  let e := (Fintype.equivFin ↥U).symm
  let G (i) := P (e i)
  obtain ⟨K, S, ι, wfK, oneK, expK, proj, _, _, allK, sol, glue, _, _, polyK⟩ :=
    exists_disjointUnion_expanded (I := I) (fun i => (G i).obj) (fun i => (G i).proj)
      (fun i => (G i).wf) (fun i => (G i).one) (fun i => (G i).exp)
  let Q : BoxTest I w := ⟨K, S, wfK, oneK, polyK (fun i => (G i).poly), expK⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := e.surjective ⟨A, ha⟩
    obtain ⟨v, hv⟩ := hsur (e i) (congrArg Subtype.val hi) x
    exact ⟨ι i v, (proj i v).trans hv⟩
  · have hit (i) := hp (e i)
    unfold BoxTest.Hit at hit
    choose f hf using hit
    obtain ⟨s, hs, he⟩ := glue f (fun i => (hf i).1)
    refine ⟨s, hs, fun z => ?_⟩
    obtain ⟨i, v, rfl⟩ := allK z
    change (s ∘ ι i) v ∈ A (S (ι i v))
    rw [he i, proj i v]
    exact (hf i).2 v
  · rintro C hc ⟨s, hs, hbox⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨C, hc⟩
    have haux : (G i).Hit C := by
      refine ⟨s ∘ ι i, (sol s).mp hs i, fun v => ?_⟩
      exact (proj i v) ▸ (show s (ι i v) ∈ C (S (ι i v)) from hbox _)
    have hc' : (e i).val = C := congrArg Subtype.val hi
    have ht := htest (e i)
    rw [hc'] at ht
    exact ht haux

/-- Nonempty closures of dividing fibres are strictly smaller global strong reductions. -/
theorem dividing_fibre_descent {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (h1 : I.Is1Consistent d) (poly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hi poly x).HasTaylorTerm)
    {D B : Fin I.numVars → Set (Fin d)} (hD : IsGlobalStrongReduction I w hi poly D)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hdiv : (I.domWNUAlg d w hi poly z).IsDividingCong σ {a | a.val ∈ D z})
    (hb : ∃ a₀ : I.domSet d z.val, a₀.val ∈ D z ∧
      let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      B = arcConsistentClosure d I (Function.update D z cls) ∧ ∀ x, (B x).Nonempty) :
    IsGlobalStrongReduction I w hi poly B ∧ totalBoxCard B < totalBoxCard D := by
  obtain ⟨a₀, ha, he, hn⟩ := hb
  let F := {a : Fin d | ∃ h : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, h⟩) ∈ σ}
  have hs : (I.domWNUAlg d w hi poly z).IsDividingStep σ {a | a.val ∈ D z}
      {a | a.val ∈ F} := by
    refine ⟨hdiv, a₀, ha, Set.ext fun a => ?_⟩
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨a.property, h⟩⟩
  have st := hs.toGlobalStrongStep
  have top (x) : (I.domWNUAlg d w hi poly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ Function.update D z F x} := by
    by_cases hx : x = z
    · subst x
      rw [Function.update_self]
      exact (hD.2 z).trans (.step st (.refl st.2.1 st.2.2.2.1))
    rw [Function.update_of_ne hx]
    exact hD.2 x
  have sub (x) : B x ⊆ Function.update D z F x := by
    rw [he]
    exact arcRound_iter_subset (I := I) _ (I.numVars * d + 1) x
  have sz : B z ⊆ F := by simpa only [Function.update_self] using sub z
  have le (x) : B x ⊆ D x := by
    by_cases hx : x = z
    · subst x
      exact fun _ h => (sz h).choose_spec.1
    simpa only [Function.update_of_ne hx] using sub x
  have lt : B z ⊂ D z := ⟨le z, fun h => st.2.2.1.2 fun _ h' => sz (h h')⟩
  refine ⟨?_, Finset.sum_lt_sum (fun x _ => Set.ncard_le_ncard (le x) (Set.toFinite _))
    ⟨z, Finset.mem_univ z, Set.ncard_lt_ncard lt (Set.toFinite _)⟩⟩
  rw [he] at hn ⊢
  exact cor_existence_of_tree_coverings hi wf (isLocallyNonempty_of_isOneConsistentFamily wf hD.1)
    h1 poly ht top hn

end

/-- A union with no common feasible closed box cannot have a class-coherent solution once the
universal blocking trees are attached. Surjectivity rules out empty closures. -/
theorem not_coherent_after_attachment {d m : ℕ} [NeZero m] {I J K : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hi : ∀ a, w (fun _ => a) = a}
    {poly : I.HasPolymorphism d w} {D : Fin I.numVars → Set (Fin d)}
    (hD : IsGlobalStrongReduction I w hi poly D)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (U : Finset (Fin I.numVars → Set (Fin d)))
    (hu : ∀ B : Fin I.numVars → Set (Fin d), B ∈ U ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D z cls) ∧ ∀ x, (B x).Nonempty)
    {S : Fin J.numVars → Fin I.numVars} (onto : Function.Surjective S)
    (miss : ∀ B ∈ U, ∀ s ∈ J.solutionSet d, (∀ y, s y ∈ B (S y)) → False)
    {SK : Fin K.numVars → Fin I.numVars} (ι : Fin J.numVars → Fin K.numVars)
    (proj : ∀ y, SK (ι y) = S y)
    (t : Fin K.numVars → Fin d) (sol : t ∘ ι ∈ J.solutionSet d)
    (block : ∀ a₀ : I.domSet d z.val, a₀.val ∈ D z →
      let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      let F := Function.update D z cls
      (∀ v, t v ∈ F (SK v)) → ∀ y, t (ι y) ∈ arcConsistentClosure d I F (S y))
    (box : ∀ v, t v ∈ D (SK v))
    (coh : ∀ x y, SK x = z → SK y = z →
      ∀ (hx : t x ∈ I.domSet d z.val) (hy : t y ∈ I.domSet d z.val),
        (⟨t x, hx⟩, ⟨t y, hy⟩) ∈ σ) : False := by
  obtain ⟨y, hy⟩ := onto z
  have hz := (proj y).trans hy
  have hzD : t (ι y) ∈ D z := hz ▸ box (ι y)
  let a₀ : I.domSet d z.val := ⟨t (ι y), hD.1.2.1 z hzD⟩
  let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  let F := Function.update D z cls
  have inside (v) : t v ∈ F (SK v) := by
    by_cases hv : SK v = z
    · rw [hv, show F z = cls from Function.update_self ..]
      have h : t v ∈ D z := hv ▸ box v
      exact ⟨hD.1.2.1 z h, h, coh _ _ hz hv a₀.property _⟩
    exact (Function.update_of_ne hv cls D).symm.subset (box v)
  have roots := block a₀ hzD inside
  have mem : arcConsistentClosure d I F ∈ U := by
    refine (hu _).mpr ⟨a₀, hzD, rfl, fun x => ?_⟩
    obtain ⟨u, rfl⟩ := onto x
    exact ⟨_, roots u⟩
  exact miss _ mem _ sol roots

/-- Glue arbitrary box assignments, not just solutions: the distinguished assignment may fail one
constraint. -/
theorem glue_relaxed_boxes {d r : ℕ} {I J : MultiSortedCSP}
    {L : Fin r → MultiSortedCSP}
    {S : ∀ i, Fin (L i).numVars → Fin I.numVars}
    {SJ : Fin J.numVars → Fin I.numVars}
    (ι : ∀ i : Fin r, Fin (L i).numVars → Fin J.numVars)
    (proj : ∀ i v, SJ (ι i v) = S i v)
    (inj : ∀ i, Function.Injective (ι i))
    (disj : ∀ i j v u, ι i v = ι j u → i = j)
    (cover : ∀ z : Fin J.numVars, ∃ i v, ι i v = z)
    {A : Fin I.numVars → Set (Fin d)} (f : ∀ i, Fin (L i).numVars → Fin d)
    (hf : ∀ i v, f i v ∈ A (S i v)) :
    ∃ s : Fin J.numVars → Fin d, (∀ i, s ∘ ι i = f i) ∧ ∀ z, s z ∈ A (SJ z) := by
  choose ix vx h using cover
  let s (z) := f (ix z) (vx z)
  refine ⟨s, fun i => funext fun v => ?_, fun z => ?_⟩
  · have agree (j) (u : Fin (L j).numVars) (hu : ι j u = ι i v) : f j u = f i v := by
      have e := disj j i u v hu
      subst j
      exact congrArg (f i) (inj i hu)
    exact agree _ _ (h (ι i v))
  · have eq : SJ z = S (ix z) (vx z) := (congrArg SJ (h z)).symm.trans (proj _ _)
    rw [eq]
    exact hf _ _

section CoreLift

variable {d m : ℕ} {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}

public section

/-- An occurrence is implied by one constraint of the distinguished component. -/
@[expose] def FromCore (P : MultiSortedCSP) {n : ℕ} (ι : Fin P.numVars → Fin n)
    (d : ℕ) (c : MultiConstraint) : Prop :=
  ∃ k : Fin P.constraints.length, ∃ g : Fin c.scope.length → Fin P.constraints[k].scope.length,
    (∀ i, ∃ h : P.constraints[k].scope[(g i).val] < P.numVars,
      c.scope[i.val] = (ι ⟨P.constraints[k].scope[(g i).val], h⟩).val) ∧
    ∀ t : Fin P.constraints[k].scope.length → Fin d,
      t ∈ P.constraints[k].relSet d → t ∘ g ∈ c.relSet d

/-- All constraints outside the image can be made true, even on a non-solution. -/
@[expose] def CoreLift (P J : BoxTest I w) (ι : Fin P.obj.numVars → Fin J.obj.numVars)
    (A B : Fin I.numVars → Set (Fin d)) : Prop :=
  ∀ s : Fin P.obj.numVars → Fin d, (∀ x, s x ∈ A (P.proj x)) →
    ∃ t : Fin J.obj.numVars → Fin d, t ∘ ι = s ∧ (∀ x, t x ∈ B (J.proj x)) ∧
      ∀ c ∈ J.obj.constraints, FromCore P.obj ι d c ∨
        ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < J.obj.numVars,
          (fun i => t ⟨c.scope[i.val], h i⟩) ∈ c.relSet d

end

/-- Pass the alternative through an ordered copy of a constraint. -/
theorem copy_or_accept {P J : MultiSortedCSP} {n : ℕ} {ι : Fin P.numVars → Fin J.numVars}
    (u : Fin J.numVars → Fin n) (t : Fin n → Fin d) {b c : MultiConstraint}
    (e : c.scope.length = b.scope.length)
    (sc : ∀ i : Fin b.scope.length, ∃ h : b.scope[i.val] < J.numVars,
      c.scope[i.val]'(by omega) = (u ⟨b.scope[i.val], h⟩).val)
    (rel : ∀ r, r ∈ b.relSet d ↔ (fun i : Fin c.scope.length => r (i.cast e)) ∈ c.relSet d)
    (alt : FromCore P ι d b ∨ ∃ h : ∀ i : Fin b.scope.length, b.scope[i.val] < J.numVars,
      (fun i => t (u ⟨b.scope[i.val], h i⟩)) ∈ b.relSet d) :
    FromCore P (u ∘ ι) d c ∨ ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < n,
      (fun i => t ⟨c.scope[i.val], h i⟩) ∈ c.relSet d := by
  choose h hs using sc
  rcases alt with ⟨k, g, hg, hr⟩ | ⟨hb, ht⟩
  · left
    refine ⟨k, g ∘ Fin.cast e, fun i => ?_, fun r h' => (rel _).mp (hr r h')⟩
    obtain ⟨hk, he⟩ := hg (i.cast e)
    exact ⟨hk, (hs (i.cast e)).trans (congrArg (fun v => (u v).val) (Fin.ext he))⟩
  · right
    have hc (i : Fin c.scope.length) : c.scope[i.val] < n :=
      (hs (i.cast e)).symm ▸ (u ⟨_, h (i.cast e)⟩).isLt
    refine ⟨hc, ?_⟩
    have eq : (fun i => t ⟨c.scope[i.val], hc i⟩) =
        fun i : Fin c.scope.length => t (u ⟨_, hb (i.cast e)⟩) :=
      funext fun i => congrArg t (Fin.ext (hs (i.cast e)))
    rw [eq]
    exact (rel _).mp ht

public section

/-- Join two tests and retain all assignments of the first at the private box. -/
theorem join_separated_tests (P Q : BoxTest I w) {A : Fin I.numVars → Set (Fin d)}
    (onto : Function.Surjective Q.proj) (hit : Q.Hit A) :
    ∃ (J : BoxTest I w) (ι : Fin P.obj.numVars → Fin J.obj.numVars),
      Function.Injective ι ∧ (∀ x, J.proj (ι x) = P.proj x) ∧ Function.Surjective J.proj ∧
      (∀ B, J.Hit B → P.Hit B ∧ Q.Hit B) ∧ CoreLift P J ι A A := by
  let L : Fin 2 → BoxTest I w := Fin.cases P (fun _ => Q)
  obtain ⟨K, S, u, wf, one, exp, proj, inj, sep, cover, sol, _, _, src, pol⟩ :=
    exists_disjointUnion_expanded (I := I) (fun i => (L i).obj) (fun i => (L i).proj)
      (fun i => (L i).wf) (fun i => (L i).one) (fun i => (L i).exp)
  let J : BoxTest I w := ⟨K, S, wf, one, pol (fun i => (L i).poly), exp⟩
  refine ⟨J, u 0, inj 0, proj 0, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := onto x
    exact ⟨u 1 v, (proj 1 v).trans hv⟩
  · rintro B ⟨s, hs, hb⟩
    have h (i) : (L i).Hit B := ⟨_, (sol s).mp hs i, fun v => by
      change s (u i v) ∈ B ((L i).proj v)
      rw [← proj]
      exact hb _⟩
    exact ⟨h 0, h 1⟩
  intro s hs
  obtain ⟨q, hq, hqa⟩ := hit
  let f : ∀ i, Fin (L i).obj.numVars → Fin d := Fin.cases s (fun _ => q)
  have hf : ∀ i v, f i v ∈ A ((L i).proj v) := Fin.cases hs (fun _ => hqa)
  obtain ⟨t, ht, ha⟩ := glue_relaxed_boxes (L := fun i => (L i).obj) (S := fun i => (L i).proj)
    (I := I) (J := K) u proj inj sep cover f hf
  refine ⟨t, ht 0, ha, fun c hc => ?_⟩
  obtain ⟨i, b, hb, e, sc, rel⟩ := src c hc
  cases i using Fin.cases with
  | zero =>
    apply copy_or_accept (P := P.obj) (J := P.obj) (ι := id) (u 0) t e sc rel
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact Or.inl ⟨⟨k, hk⟩, id, fun i => ⟨(P.wf.2.2 _ (List.getElem_mem hk)).1 _
      (List.getElem_mem i.isLt), rfl⟩, fun _ h => h⟩
  | succ i =>
    have solq : t ∘ u i.succ ∈ Q.obj.solutionSet d := (ht i.succ).symm ▸ hq
    obtain ⟨h, hh⟩ := solq.2 b hb
    choose h' eq using sc
    have hc' (j : Fin c.scope.length) : c.scope[j.val] < K.numVars :=
      (eq (j.cast e)).symm ▸ (u i.succ ⟨_, h' (j.cast e)⟩).isLt
    right
    refine ⟨hc', ?_⟩
    have he : (fun j => t ⟨c.scope[j.val], hc' j⟩) =
        fun j : Fin c.scope.length => t (u i.succ ⟨_, h (j.cast e)⟩) :=
      funext fun j => congrArg t (Fin.ext (eq (j.cast e)))
    rw [he]
    exact (rel _).mp hh

end

variable [NeZero m] {hi : ∀ a : Fin d, w (fun _ => a) = a} {poly : I.HasPolymorphism d w}
  {A D : Fin I.numVars → Set (Fin d)}

public section

/-- Coherence of the values at all copies of the dividing variable. -/
@[expose] def FibreCoherent (z : Fin I.numVars)
    (σ : SetRel (I.domSet d z.val) (I.domSet d z.val))
    (J : BoxTest I w) (s : Fin J.obj.numVars → Fin d) : Prop :=
  ∀ x y, J.proj x = z → J.proj y = z →
    ∀ (hx : s x ∈ I.domSet d z.val) (hy : s y ∈ I.domSet d z.val),
      (⟨s x, hx⟩, ⟨s y, hy⟩) ∈ σ

/-- Attach all blocking trees at once. Assignment lifts solve the trees, not necessarily any of
the constraints of the original component. -/
theorem attach_separated_tests (wf : I.WellFormed d) (one : I.Is1Consistent d)
    (hD : IsGlobalStrongReduction I w hi poly D) (hA : IsOneConsistentFamily d I A)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (U : Finset (Fin I.numVars → Set (Fin d)))
    (hu : ∀ B : Fin I.numVars → Set (Fin d), B ∈ U ↔
      ∃ a₀ : I.domSet d z.val, a₀.val ∈ D z ∧
        let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
        B = arcConsistentClosure d I (Function.update D z cls) ∧ ∀ x, (B x).Nonempty)
    (P J : BoxTest I w) {ι : Fin P.obj.numVars → Fin J.obj.numVars}
    (inj : Function.Injective ι) (pr : ∀ x, J.proj (ι x) = P.proj x)
    (onto : Function.Surjective J.proj) (miss : ∀ B ∈ U, ¬ J.Hit B)
    (lift : CoreLift P J ι A A) :
    ∃ (K : BoxTest I w) (u : Fin P.obj.numVars → Fin K.obj.numVars),
      Function.Injective u ∧ (∀ x, K.proj (u x) = P.proj x) ∧ CoreLift P K u A A ∧
      ∀ t ∈ K.obj.solutionSet d, (∀ x, t x ∈ D (K.proj x)) → ¬ FibreCoherent z σ K t := by
  classical
  let F (a₀ : I.domSet d z.val) := Function.update D z
    {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
  let V := Finset.univ.filter (fun a : I.domSet d z.val => a.val ∈ D z)
  have loc := isLocallyNonempty_of_isOneConsistentFamily wf hD.1
  choose T φ root ok using fun x => exists_universal_blocking_tree wf loc one x V F
  obtain ⟨L, S, u, v, fl, ol, el, _, pu, pv, iu, _, eq, _, _, sol, ext, _, src, pol⟩ :=
    exists_bot_attachment wf one J.wf J.one J.exp T φ root (fun x => (ok x).2.2.2.2.2.2.1)
      (fun x => (ok x).1) (fun x => (ok x).2.2.2.1) (fun x => (ok x).2.2.2.2.2.1)
  let K : BoxTest I w := ⟨L, S, fl, ol, pol J.poly poly, el⟩
  refine ⟨K, u ∘ ι, iu.comp inj, fun x => (pu _).trans (pr x), ?_, ?_⟩
  · intro s hs
    obtain ⟨r, er, ar, alt⟩ := lift s hs
    obtain ⟨t, et, trees, at'⟩ := ext A hA r ar
    refine ⟨t, (congrArg (fun f => f ∘ ι) et).trans er, at', fun c hc => ?_⟩
    rcases src c hc with ⟨b, hb, e, sc, rel⟩ | ⟨y, _, hp⟩
    · apply copy_or_accept (J := J.obj) u t e sc rel
      change FromCore P.obj ι d b ∨ ∃ h : ∀ i : Fin b.scope.length, b.scope[i.val] < J.obj.numVars,
        (fun i => (t ∘ u) ⟨b.scope[i.val], h i⟩) ∈ b.relSet d
      rw [et]
      exact alt b hb
    · exact Or.inr (hp t (trees y))
  intro t ht box coh
  obtain ⟨r, trees⟩ := (sol t).mp ht
  refine not_coherent_after_attachment hD z U hu (J := J.obj) (K := L) onto
    (fun B hb s hs ha => miss B hb ⟨s, hs, ha⟩) u pu t r ?_ box coh
  intro a ha cls E inside y
  rw [eq y]
  apply (ok (J.proj y)).2.2.2.2.2.2.2 a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    _ (trees y)
  intro l
  rw [← pv y l]
  exact inside _

end

omit [NeZero m] in
/-- Every assignment in a closed dividing fibre lies below the global box and is coherent,
including the values at auxiliary tree vertices. -/
theorem coherent_in_fibre (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (eqv : Equivalence (fun a b => (a, b) ∈ σ))
    (ha : ∃ a₀ : I.domSet d z.val, a₀.val ∈ D z ∧
      let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      A = arcConsistentClosure d I (Function.update D z cls) ∧ ∀ x, (A x).Nonempty)
    (K : BoxTest I w) (t : Fin K.obj.numVars → Fin d) (ht : ∀ x, t x ∈ A (K.proj x)) :
    (∀ x, t x ∈ D (K.proj x)) ∧ FibreCoherent z σ K t := by
  obtain ⟨a, _, e, _⟩ := ha
  let C := {b : Fin d | ∃ h : b ∈ I.domSet d z.val, b ∈ D z ∧ (a, ⟨b, h⟩) ∈ σ}
  have sub (x) : A x ⊆ Function.update D z C x := by
    rw [e]
    exact arcRound_iter_subset (I := I) _ (I.numVars * d + 1) x
  have hz : A z ⊆ C := by simpa only [Function.update_self] using sub z
  have h (x) (hx : K.proj x = z) : t x ∈ C := hz (hx ▸ ht x)
  constructor
  · intro x
    by_cases hx : K.proj x = z
    · rw [hx]
      exact (h x hx).choose_spec.1
    simpa only [Function.update_of_ne hx] using sub _ (ht x)
  intro x y hx hy dx dy
  exact eqv.trans (eqv.symm (h x hx).choose_spec.2) (h y hy).choose_spec.2

public section

/-- Lift into the crucial weakening of the coherence construction. The equalities are satisfied on
the entire small fibre, so a violation can only come from the core. -/
theorem extract_lifted_core (one : I.Is1Consistent d) (hD : IsGlobalStrongReduction I w hi poly D)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hc : (I.domWNUAlg d w hi poly z).IsCong σ)
    (ha : ∃ a₀ : I.domSet d z.val, a₀.val ∈ D z ∧
      let cls := {a : Fin d | ∃ ha : a ∈ I.domSet d z.val, a ∈ D z ∧ (a₀, ⟨a, ha⟩) ∈ σ}
      A = arcConsistentClosure d I (Function.update D z cls) ∧ ∀ x, (A x).Nonempty)
    (P K : BoxTest I w) {ι : Fin P.obj.numVars → Fin K.obj.numVars}
    (inj : Function.Injective ι) (pr : ∀ x, K.proj (ι x) = P.proj x)
    (lift : CoreLift P K ι A A)
    (miss : ∀ t ∈ K.obj.solutionSet d, (∀ x, t x ∈ D (K.proj x)) → ¬ FibreCoherent z σ K t) :
    ∃ (M : BoxTest I w) (u : Fin P.obj.numVars → Fin M.obj.numVars),
      Function.Injective u ∧ (∀ x, M.proj (u x) = P.proj x) ∧ CoreLift P M u A D ∧
      M.obj.IsCrucialFor d w hi M.wf M.poly {t | ∀ x, t x ∈ D (M.proj x)} := by
  obtain ⟨cs, fl, ol, pl, el, delta, sol⟩ :=
    exists_delta_expanded hi K.wf K.one K.exp poly K.poly z hc
  let L : MultiSortedCSP := ⟨K.obj.numVars, K.obj.domains, K.obj.constraints ++ cs⟩
  have no : L.solutionSet d ∩ {t | ∀ x, t x ∈ D (K.proj x)} = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨t, ht, hd⟩
    obtain ⟨hk, he⟩ := (sol t).mp ht
    exact miss t hk hd he
  obtain ⟨ms, fm, pm, wk, om, _, _, cr, em, _⟩ :=
    extract_crucial_expanded one hD.1.1 hD.1.2.1 el fl ol pl hi no
  let M : BoxTest I w := ⟨⟨K.obj.numVars, K.obj.domains, ms⟩, K.proj, fm, om, pm, em⟩
  refine ⟨M, ι, inj, pr, ?_, cr⟩
  intro s hs
  obtain ⟨t, et, ht, alt⟩ := lift s hs
  obtain ⟨hd, coh⟩ := coherent_in_fibre z hc.1 ha K t ht
  have dom (x) := (K.exp.1 x).symm.subset (hD.1.2.1 _ (hd x))
  refine ⟨t, et, hd, fun c hmem => ?_⟩
  obtain ⟨b, hb, g, sc, rel⟩ := wk.2.2 c hmem
  have src : FromCore P.obj ι d b ∨ ∃ h : ∀ i : Fin b.scope.length, b.scope[i.val] < K.obj.numVars,
      (fun i => t ⟨b.scope[i.val], h i⟩) ∈ b.relSet d := by
    rcases List.mem_append.mp hb with h | h
    · exact alt b h
    · exact Or.inr (delta b h t dom coh)
  rcases src with ⟨k, f, hf, hr⟩ | ⟨h, ht'⟩
  · left
    refine ⟨k, f ∘ g, fun i => ?_, fun r h' => rel _ (hr _ h')⟩
    obtain ⟨h', eq⟩ := hf (g i)
    exact ⟨h', (sc i).symm.trans eq⟩
  · right
    have hc' (i : Fin c.scope.length) := (M.wf.2.2 c hmem).1 _ (List.getElem_mem i.isLt)
    refine ⟨hc', ?_⟩
    have eq : (fun i => t ⟨c.scope[i.val], hc' i⟩) =
        fun i => t ⟨b.scope[(g i).val], h (g i)⟩ := funext fun i => congrArg t (Fin.ext (sc i).symm)
    rw [eq]
    exact rel _ ht'

/-- At a dropped constraint, even one failed occurrence in the lift must be a full permuted copy.
Only the component needs to be crucial at the smaller box. -/
theorem retained_core_copy (subD : ∀ x, D x ⊆ I.domSet d x.val)
    (P M : BoxTest I w) {ι : Fin P.obj.numVars → Fin M.obj.numVars}
    (pr : ∀ x, M.proj (ι x) = P.proj x) (lift : CoreLift P M ι A D)
    (cp : P.obj.IsCrucialFor d w hi P.wf P.poly {t | ∀ x, t x ∈ A (P.proj x)})
    (cm : M.obj.IsCrucialFor d w hi M.wf M.poly {t | ∀ x, t x ∈ D (M.proj x)})
    (k : Fin P.obj.constraints.length) :
    let b := P.obj.constraints[k]
    ∃ c ∈ M.obj.constraints, ∃ e : Fin c.scope.length ≃ Fin b.scope.length,
      (∀ i, ∃ h : b.scope[(e i).val] < P.obj.numVars,
        c.scope[i.val] = (ι ⟨b.scope[(e i).val], h⟩).val) ∧
      ∀ r : Fin b.scope.length → Fin d, r ∈ b.relSet d ↔ r ∘ e ∈ c.relSet d := by
  intro b
  obtain ⟨_, crit, drop⟩ := cp.2 k
  obtain ⟨hs, hlt, hmin⟩ := crit.2.1.uniqueCover_spec
  obtain ⟨s, ha, ds, rest, small⟩ := drop _ hs hlt
  obtain ⟨t, et, hd, alt⟩ := lift s ha
  have dt (v) : t v ∈ M.obj.domSet d v.val := by
    rw [M.exp.1]
    exact subD _ (hd v)
  have bad : ∃ c ∈ M.obj.constraints, ¬ ∃ h : ∀ i : Fin c.scope.length,
      c.scope[i.val] < M.obj.numVars,
      (fun i => t ⟨c.scope[i.val], h i⟩) ∈ c.relSet d := by
    by_contra! all
    exact Set.not_nonempty_iff_eq_empty.mpr cm.1 ⟨t, ⟨dt, all⟩, hd⟩
  obtain ⟨c, hc, fail⟩ := bad
  obtain ⟨j, g, sc, rel⟩ := (alt c hc).resolve_right fail
  have cf (i : Fin c.scope.length) := (M.wf.2.2 c hc).1 _ (List.getElem_mem i.isLt)
  have eq (i) : (⟨c.scope[i.val], cf i⟩ : Fin M.obj.numVars) = ι ⟨_, (sc i).choose⟩ :=
    Fin.ext (sc i).choose_spec
  have miss : (fun i => s ⟨_, (sc i).choose⟩) ∉ c.relSet d := by
    intro h
    apply fail
    refine ⟨cf, ?_⟩
    have e : (fun i => t ⟨c.scope[i.val], cf i⟩) = fun i => s ⟨_, (sc i).choose⟩ :=
      funext fun i => (congrArg t (eq i)).trans (congrFun et _)
    rwa [e]
  have jk : j = k := by
    by_contra ne
    exact miss (rel _ (rest j ne))
  subst j
  let R := {r : ∀ l : Fin b.scope.length, P.obj.domSet d b.scope[l.val] |
    (fun i => (r (g i)).val) ∈ c.relSet d}
  have le : b.domRelSet d P.obj ⊆ R := fun r h => rel (fun l => (r l).val) h
  have same : b.domRelSet d P.obj = R := by
    by_contra ne
    have sub : (IdemAlg.pi (b.scopeAlg d P.obj w hi P.poly
        (P.wf.2.2 _ (List.getElem_mem k.isLt)).1)).IsSubalg R := by
      rintro n ⟨rfl⟩ v hv
      exact M.poly.2 c hc (fun l i => (v l (g i)).val) hv
    exact miss (hmin R sub (le.ssubset_of_ne ne) small)
  have inj : Function.Injective g := by
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hc
    intro i j h
    apply List.nodup_iff_injective_getElem.mp (cm.2 ⟨l, hl⟩).1
    exact (sc i).choose_spec.trans ((congrArg (fun v => (ι v).val) (Fin.ext
      (congrArg (fun p : Fin b.scope.length => b.scope[p.val]) h))).trans (sc j).choose_spec.symm)
  have sur := onto_of_essential (I := P.obj) (b := b) (c := c) g crit.2.2
    (fun r => Set.ext_iff.mp same r)
  refine ⟨c, hc, Equiv.ofBijective g ⟨inj, sur⟩, sc, fun r => ⟨rel r, fun hr => ?_⟩⟩
  have dom (l : Fin b.scope.length) : r l ∈ P.obj.domSet d b.scope[l.val] := by
    obtain ⟨i, rfl⟩ := sur l
    have he := ((M.exp.1 ⟨_, cf i⟩).trans (by rw [eq i, pr])).trans
      (P.exp.1 ⟨_, (sc i).choose⟩).symm
    exact he.subset ((M.one.1 c hc _ hr).1 i)
  exact (Set.ext_iff.mp same fun l => ⟨r l, dom l⟩).mpr hr

end

end CoreLift

section EmbedWitness

variable {d m : ℕ} [NeZero m] {V : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
  {hi : ∀ a : Fin d, w (fun _ => a) = a}

public section

/-- Package the surviving constraints as a linked non-subdirect subinstance, allowing additional
isolated variables. -/
theorem embed_linked_witness {I : MultiSortedCSP} (M : BoxTest I w)
    (cc : I.IsCycleConsistent d) (loc : M.obj.isLocallyNonempty = true)
    (u : Fin V.numVars → Fin M.obj.numVars) (inj : Function.Injective u)
    (dom : ∀ x, M.obj.domSet d (u x).val = V.domSet d x.val)
    (copies : ∀ b ∈ V.constraints, ∃ c ∈ M.obj.constraints, Replica d u b c)
    {fv : V.WellFormed d} {pv : V.HasPolymorphism d w}
    (link : V.IsActiveLinked d) (ne : V.constraints ≠ []) (ns : ¬ IsSubdirectSolutionSet d V)
    (lin : IsConnectedLinearType V w hi fv pv) :
    ∃ (U : MultiSortedCSP) (fu : U.WellFormed d) (pu : U.HasPolymorphism d w),
      U.numVars = M.obj.numVars ∧ U.domains = M.obj.domains ∧
      (∀ c ∈ U.constraints, c ∈ M.obj.constraints) ∧ U.IsCycleConsistent d ∧
      U.isLocallyNonempty = true ∧ U.IsActiveLinked d ∧ U.constraints ≠ [] ∧
      ¬ IsSubdirectSolutionSet d U ∧ IsConnectedLinearType U w hi fu pu := by
  choose C hC rep using fun j : Fin V.constraints.length => copies _ (List.getElem_mem j.isLt)
  let U : MultiSortedCSP := ⟨M.obj.numVars, M.obj.domains, List.ofFn C⟩
  have sub (c) (hc : c ∈ U.constraints) : c ∈ M.obj.constraints := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact hC i
  have back (c) (hc : c ∈ U.constraints) : ∃ b ∈ V.constraints, Replica d u b c := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨_, List.getElem_mem i.isLt, rep i⟩
  have fwd (b) (hb : b ∈ V.constraints) : ∃ c ∈ U.constraints, Replica d u b c := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨_, List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩, rep ⟨j, hj⟩⟩
  have wf : U.WellFormed d := ⟨M.wf.1, M.wf.2.1, fun c hc => M.wf.2.2 c (sub c hc)⟩
  have poly : U.HasPolymorphism d w := ⟨M.poly.1, fun c hc => M.poly.2 c (sub c hc)⟩
  have one : U.Is1Consistent d := ⟨fun c hc => M.one.1 c (sub c hc),
    fun c hc => M.one.2 c (sub c hc)⟩
  have localU : U.isLocallyNonempty = true := by
    have h := (M.obj.isLocallyNonempty_iff M.wf).mp loc
    exact (U.isLocallyNonempty_iff wf).mpr ⟨h.1, fun c hc => h.2 c (sub c hc)⟩
  have neU : U.constraints ≠ [] := by
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨c, hc, _⟩ := fwd b hb
    exact List.ne_nil_of_mem hc
  exact ⟨U, wf, poly, rfl, rfl, sub,
    (M.exp.subinstance (K := U) rfl rfl sub).isCycleConsistent one cc,
    localU, linked_of_replicas (U := U) (V := V) dom fwd back link, neU,
    fun h => ns (subdirect_of_replicas (U := U) (V := V) dom fwd h),
    linear_of_replicas (V := V) (U := U) inj dom back wf poly lin⟩

end

end EmbedWitness

end Cslib.Complexity.FinCSP
