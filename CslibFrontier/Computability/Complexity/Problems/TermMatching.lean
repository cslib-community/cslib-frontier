/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermMatching.Encoding
public import CslibFrontier.Foundations.TermRewriting.TermGraph.Matching
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
import CslibFrontier.Foundations.TermRewriting.TermGraph.Correspondence
import CslibFrontier.Computability.Complexity.Classes.LogSpace.EquivalenceClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Circuit
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.TruthTableClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# One-sided matching of first-order terms on DAGs

Can a substitution on the left alone make the two terms equal? For example,
`x` matches `f(x, x)` even when both sides refer to the same variable. The
reverse match fails.

## Main definitions

* `matching` and `nonmatching` contain exactly the canonical encodings of valid
  DAGs giving the indicated answer. A malformed word belongs to neither.
* `simpleMatching` and `simpleNonmatching` require that only leaves are shared.
  Both use the general encoding and check the restriction on the input graph.

## Main results

* `nonmatching_mem_NL` and `simpleNonmatching_mem_L` give the two bounds in
  [DworkKanellakisMitchell1984], Theorem 3 (p. 48).
* `simpleMatching_mem_L` gives the positive case on p. 49.
* `matching_mem_NL` gives the general positive case by NL complementation.
* `matching_mem_logspaceUniformNC_two` gives a uniform circuit bound on all
  words, measured in bits.

## Proof guide

In §5 DKM close the pair of selected vertices under corresponding children,
take the equivalence closure and close under corresponding children again.
`TermGraph.Valid.matches_iff_homogeneous` proves their Lemma 1 for a ground
target. Here `TermGraph.Valid.matches_iff` compares the images of repeated
pattern vertices directly. It also handles target variables as rigid names.

* `aligned` uses reachability on ordered pairs (Lemma 2). The graph has one
  vertex per pair of rows, even when the unfolded terms are exponentially large.
* `path_simple` uses the same unique predecessor property as DKM. We reduce
  to undirected connectivity in place of their depth-first enumeration.
* `acyclic` runs the path test on diagonal pairs over the entire table.
  `consistent` compares corresponding labels and checks that all targets
  paired with the same pattern vertex agree along their common paths.
* `classify` combines these checks. We use closure of NL under complement
  and the multitape and circuit bounds. DKM use RAM conventions in §2.3.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984],
  §§2.1–2.3 and 5, pp. 37–40 and 46–49.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting
open Turing.MultiTapeTM.ComputableInLogSpace

namespace Cslib.Complexity.TermMatching

/-- Canonical words encoding valid DAGs in which the pattern matches the target. -/
@[expose] def matching : Set (List Bool) :=
  encGraph '' {G | ∃ h : G.Valid, h.Matches}

/-- Valid DAGs that do not match. Malformed words are in neither decision language. -/
@[expose] def nonmatching : Set (List Bool) :=
  encGraph '' {G | ∃ h : G.Valid, ¬h.Matches}

/-- Matching with sharing confined to leaves. -/
@[expose] def simpleMatching : Set (List Bool) :=
  encGraph '' {G | G.Simple ∧ ∃ h : G.Valid, h.Matches}

/-- Nonmatching with sharing confined to leaves. -/
@[expose] def simpleNonmatching : Set (List Bool) :=
  encGraph '' {G | G.Simple ∧ ∃ h : G.Valid, ¬h.Matches}

/-! ### Bounded tests

The parameter `det` selects L on simple graphs or NL on general graphs.
`Checks det e ok p` supplies a language that decides `p` whenever `ok` holds.
For example, the simple path test relies on uniqueness of predecessors.
`andThen` discharges that condition using an earlier check. At the outermost
level `ok` is `True`, so the bound covers every input. -/

private def spaceClass (det : Bool) {α : Type} (e : α ↪ List Bool) : Set (Set α) :=
  if det then L e else NL e

private def Checks (det : Bool) {α : Type} (e : α ↪ List Bool) (ok p : α → Prop) : Prop :=
  ∃ A ∈ spaceClass det e, ∀ a, ok a → (a ∈ A ↔ p a)

namespace Checks

variable {det : Bool} {α β : Type} {e : α ↪ List Bool} {e' : β ↪ List Bool}
  {ok p q : α → Prop} {r : α → ℕ}

private theorem of_L (h : {a | p a} ∈ L e) : Checks det e ok p := by
  refine ⟨{a | p a}, ?_, fun _ _ => Iff.rfl⟩
  cases det
  · exact L_subset_NL h
  · exact h

private theorem dec [∀ a, Decidable (p a)]
    (h : ComputableInLogSpace (fun a => decide (p a)) e encBool) : Checks det e ok p :=
  of_L ⟨_, h, fun _ => (decide_eq_true_iff).symm⟩

private theorem finish (h : Checks det e (fun _ => True) p) : {a | p a} ∈ spaceClass det e := by
  obtain ⟨A, hA, spec⟩ := h
  rwa [show {a | p a} = A from Set.ext fun a => (spec a trivial).symm]

private theorem congr (h : Checks det e ok p) (hpq : ∀ a, ok a → (p a ↔ q a)) :
    Checks det e ok q := by
  obtain ⟨A, hA, spec⟩ := h
  exact ⟨A, hA, fun a ha => (spec a ha).trans (hpq a ha)⟩

private theorem neg (h : Checks det e ok p) : Checks det e ok (fun a => ¬p a) := by
  obtain ⟨A, hA, spec⟩ := h
  refine ⟨Aᶜ, ?_, fun a ha => not_congr (spec a ha)⟩
  cases det
  · exact compl_mem_NL hA
  · exact compl_mem_L hA

private theorem andThen {ok' : α → Prop} (hp : Checks det e ok p) (hq : Checks det e ok' q)
    (guard : ∀ a, ok a → p a → ok' a) : Checks det e ok (fun a => p a ∧ q a) := by
  obtain ⟨A, hA, ha⟩ := hp
  obtain ⟨B, hB, hb⟩ := hq
  refine ⟨A ∩ B, ?_, fun a h =>
    (and_congr_left' (ha a h)).trans (and_congr_right fun hpa => hb a (guard a h hpa))⟩
  cases det
  · exact inter_mem_NL hA hB
  · obtain ⟨f, hf, hfa⟩ := hA
    obtain ⟨g, hg, hgb⟩ := hB
    exact ⟨_, hf.bool_and hg, fun a => by simp [hfa a, hgb a]⟩

private theorem and (hp : Checks det e ok p) (hq : Checks det e ok q) :
    Checks det e ok (fun a => p a ∧ q a) :=
  hp.andThen hq fun _ h _ => h

private theorem imp (hp : Checks det e ok p) (hq : Checks det e ok q) :
    Checks det e ok (fun a => p a → q a) :=
  (hp.and hq.neg).neg.congr fun _ _ => by simp

private theorem all {P : α → ℕ → Prop} (hr : ComputableInLogSpace r e encUnary)
    (h : Checks det (encProd e encUnary) (fun z => ok z.1 ∧ z.2 < r z.1)
      (fun z => P z.1 z.2)) : Checks det e ok (fun a => ∀ i < r a, P a i) := by
  obtain ⟨A, hA, spec⟩ := h
  refine ⟨{a | ∀ i < r a, (a, i) ∈ A}, ?_,
    fun a ha => forall_congr' fun i => forall_congr' fun hi => spec (a, i) ⟨ha, hi⟩⟩
  cases det
  · exact LogSpaceCTTReducible.mem_NL ⟨r, id, ⟨hr, .id⟩, fun _ => Iff.rfl⟩ hA
  · obtain ⟨f, hf, hfa⟩ := hA
    exact ⟨_, (bitsAll id).comp' (hr.mapToBits_range hf), fun a => by
      simp [List.all_eq_true, hfa]⟩

private theorem ex {P : α → ℕ → Prop} (hr : ComputableInLogSpace r e encUnary)
    (h : Checks det (encProd e encUnary) (fun z => ok z.1 ∧ z.2 < r z.1)
      (fun z => P z.1 z.2)) : Checks det e ok (fun a => ∃ i < r a, P a i) :=
  (all (P := fun a i => ¬P a i) hr h.neg).neg.congr fun _ _ => by simp

private theorem or (hp : Checks det e ok p) (hq : Checks det e ok q) :
    Checks det e ok (fun a => p a ∨ q a) :=
  (hp.neg.imp hq).congr fun _ _ => by simp [imp_iff_not_or]

private theorem query {B : Set β} {f : α → β} (h : B ∈ L e')
    (hf : ComputableInLogSpace f e e') : Checks det e ok (fun a => f a ∈ B) :=
  of_L (LogSpaceReducible.mem_L ⟨f, hf, fun _ => Iff.rfl⟩ h)

end Checks

open Relation

/-! ### Directed paths

Test the last edge separately. Within the undirected part of the search we omit
edges entering the source and those ending at a sink. -/

/-- In a relation with unique predecessors at non-sinks, remove incoming edges at
the source and at every sink. Undirected connectivity in what remains can recover
every directed path except possibly its last edge. This holds even in the presence
of cycles. -/
private theorem reflTransGen_iff_cut {α : Type*} {R : α → α → Prop}
    (uniq : ∀ ⦃a b c d⦄, R a c → R b c → R c d → a = b) (s t : α) :
    ReflTransGen R s t ↔ t = s ∨
      ∃ p, EqvGen (fun x y => R x y ∧ y ≠ s ∧ ∃ z, R y z) s p ∧ R p t := by
  let cut := fun x y => R x y ∧ y ≠ s ∧ ∃ z, R y z
  have forward {p : α} (h : ReflTransGen R s p) : ∀ z, R p z → EqvGen cut s p := by
    induction h with
    | refl => exact fun _ _ => .refl _
    | @tail x y _ e ih =>
      intro z f
      by_cases hy : y = s
      · subst y
        exact .refl _
      · exact .trans _ x _ (ih y e) (.rel x y ⟨e, hy, z, f⟩)
  have backward {p : α} (h : EqvGen cut s p) : ReflTransGen R s p := by
    rw [← reflTransGen_symmGen] at h
    induction h with
    | refl => exact .refl
    | @tail x y _ e ih =>
      rcases e with e | ⟨e, ne, z, f⟩
      · exact ih.tail e.1
      · obtain h | ⟨w, path, last⟩ := ih.cases_tail
        · exact (ne h).elim
        · exact uniq last e f ▸ path
  constructor
  · intro h
    exact h.cases_tail.imp_right fun ⟨p, path, e⟩ => ⟨p, forward path _ e, e⟩
  · rintro (rfl | ⟨p, h, e⟩)
    · exact .refl
    · exact (backward h).tail e

private def cut {α : Type} (N s : α → ℕ) (E : Set (α × ℕ × ℕ)) : Set (α × ℕ × ℕ) :=
  {(a, x, y) | (a, x, y) ∈ E ∧ y ≠ s a ∧ ∃ i < N a, (a, y, i) ∈ E}

variable {α : Type} {e : α ↪ List Bool} {ok : α → Prop} {N s t : α → ℕ}
  {E : Set (α × ℕ × ℕ)}

private theorem cut_mem_L (hN : ComputableInLogSpace N e encUnary)
    (hs : ComputableInLogSpace s e encUnary)
    (hE : E ∈ L (encProd e (encProd encUnary encUnary))) :
    cut N s E ∈ L (encProd e (encProd encUnary encUnary)) := by
  unfold cut
  apply Checks.finish (det := true)
  refine Checks.and (.of_L hE) (.and (.neg (.dec ?_)) (.ex ?_ ?_))
  · fun_prop
  · fun_prop
  · refine Checks.query hE ?_
    fun_prop

private theorem path_simple (hN : ComputableInLogSpace N e encUnary)
    (hs : ComputableInLogSpace s e encUnary) (ht : ComputableInLogSpace t e encUnary)
    (hE : E ∈ L (encProd e (encProd encUnary encUnary)))
    (bounds : ∀ a, ok a → s a < N a ∧ t a < N a)
    (uniq : ∀ a, ok a → ∀ ⦃x y z w⦄, (a, x, z) ∈ E → (a, y, z) ∈ E → (a, z, w) ∈ E → x = y) :
    Checks true e ok (fun a =>
      ReflTransGen (fun x y => x < N a ∧ y < N a ∧ (a, x, y) ∈ E) (s a) (t a)) := by
  refine Checks.congr (p := fun a => t a = s a ∨ ∃ p < N a,
    EqvGen (fun x y => x < N a ∧ y < N a ∧ (a, x, y) ∈ cut N s E) (s a) p ∧
    (a, p, t a) ∈ E) ?_ ?_
  · refine Checks.or (.dec (ht.unaryEq hs)) (.ex hN (.and ?_ ?_))
    · have ha := ComputableInLogSpace.fst e encUnary
      have hp := ComputableInLogSpace.snd e encUnary
      have hc := cut_mem_L hN hs hE
      -- The last predecessor p is a terminal, independent of the edge test.
      have reach := eqvGen_mem_L (hN.comp' ha) (hs.comp' ha) hp
        (E := {z | (z.1.1, z.2) ∈ cut N s E})
        (LogSpaceReducible.mem_L ⟨fun z => (z.1.1, z.2), by fun_prop, fun _ => Iff.rfl⟩ hc)
      exact ⟨_, reach, fun a h => ⟨fun p => p.2.2,
        fun p => ⟨(bounds _ h.1).1, h.2, p⟩⟩⟩
    · refine Checks.query hE ?_
      fun_prop
  · intro a h
    rw [reflTransGen_iff_cut (fun _ _ _ _ r r' q => uniq a h r.2.2 r'.2.2 q.2.2)]
    have eq : (fun x y => (x < N a ∧ y < N a ∧ (a, x, y) ∈ E) ∧
        y ≠ s a ∧ ∃ z, y < N a ∧ z < N a ∧ (a, y, z) ∈ E) =
        fun x y => x < N a ∧ y < N a ∧ (a, x, y) ∈ cut N s E := by
      ext x y
      simp only [cut, Set.mem_ofPred_eq, and_assoc]
      grind
    rw [eq]
    simp only [(bounds _ h).2, true_and, and_left_comm]

@[local fun_prop]
private theorem size_logSpace {α : Type} {e : α ↪ List Bool} {g : α → Input}
    (hg : ComputableInLogSpace g e encGraph) :
    ComputableInLogSpace (fun a => (g a).rows.length) e encUnary :=
  listLength.comp' (encGraph_rows_logSpace.comp' hg)

/-! ### Local checks -/

private theorem wellFormed (det : Bool) :
    Checks det encGraph (fun _ => True) TermGraph.WellFormed := by
  change Checks det encGraph (fun _ => True) (fun g => g.WellFormed)
  simp_rw [TermGraph.wellFormed_iff]
  refine Checks.and (.dec ?_) (.and (.dec ?_) (.and ?_ (.and ?_ ?_)))
  · fun_prop
  · fun_prop
  · refine Checks.all ?_ (.imp (.dec ?_) (.dec ?_)) <;> fun_prop
  · refine Checks.all ?_ (.all ?_ (.imp (.dec ?_) (.imp (.dec ?_) (.imp (.dec ?_) (.dec ?_)))))
    all_goals fun_prop
  · refine Checks.all ?_ (.all ?_ (.dec ?_)) <;> fun_prop

private theorem simple : Checks true encGraph (fun _ => True) TermGraph.Simple := by
  unfold TermGraph.Simple
  refine Checks.all ?_ (.all ?_ (.all ?_ (.all ?_
    (.imp (.dec ?_) (.imp (.dec ?_) (.and (.dec ?_) (.dec ?_)))))))
  all_goals fun_prop

variable {det : Bool} {g : α → Input} {x y u v : α → ℕ}

private theorem pairEdge_mem_L (hg : ComputableInLogSpace g e encGraph) :
    {(a, i, j) | (g a).pairEdge i j} ∈ L (encProd e (encProd encUnary encUnary)) := by
  simp only [TermGraph.pairEdge, TermGraph.Step, Prod.mk.injEq]
  apply Checks.finish (det := true)
  refine Checks.and (.dec ?_) (.and (.dec ?_)
    (.ex ?_ (.and (.dec ?_) (.and (.dec ?_) (.dec ?_)))))
  all_goals fun_prop

private def Ready (det : Bool) (G : Input) : Prop :=
  G.WellFormed ∧ (det → G.Simple)

private theorem aligned (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary)
    (hu : ComputableInLogSpace u e encUnary) (hv : ComputableInLogSpace v e encUnary)
    (pre : ∀ a, ok a → Ready det (g a))
    (src : ∀ a, ok a → x a < (g a).rows.length ∧ y a < (g a).rows.length)
    (dst : ∀ a, ok a → u a < (g a).rows.length ∧ v a < (g a).rows.length) :
    Checks det e ok (fun a => (g a).Aligned (x a) (y a) (u a) (v a)) := by
  let n a := (g a).rows.length
  have hn := size_logSpace hg
  have hN := hn.unaryMul hn
  have hs := (hn.unaryMul hx).unaryAdd hy
  have ht := (hn.unaryMul hu).unaryAdd hv
  have bounds : ∀ a, ok a → n a * x a + y a < n a * n a ∧ n a * u a + v a < n a * n a :=
    fun a h => ⟨Nat.mul_add_lt_mul_of_lt_of_lt (src a h).1 (src a h).2,
      Nat.mul_add_lt_mul_of_lt_of_lt (dst a h).1 (dst a h).2⟩
  refine Checks.congr (p := fun a =>
    ReflTransGen (fun b c => b < n a * n a ∧ c < n a * n a ∧ (g a).pairEdge b c)
      (n a * x a + y a) (n a * u a + v a)) ?_ fun a h =>
    ((pre a h).1.aligned_iff (src a h).2 (dst a h).2).symm
  cases det
  · exact ⟨_, reflTransGen_mem_NL hN hs ht (L_subset_NL (pairEdge_mem_L hg)),
      fun a h => ⟨fun p => p.2.2, fun p => ⟨(bounds a h).1, (bounds a h).2, p⟩⟩⟩
  · exact path_simple hN hs ht (pairEdge_mem_L hg) bounds
      fun a h _ _ _ _ => ((pre a h).2 rfl).pairEdge_unique

private theorem acyclic :
    Checks det encGraph (Ready det) (fun G => Acyclic G.Edge) := by
  simp_rw [TermGraph.acyclic_iff]
  refine Checks.all (by fun_prop) (.all (by fun_prop) (.neg ?_))
  refine aligned (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ h => h.1.1) ?_ (fun _ h => ⟨h.1.2, h.1.2⟩)
  intro z h
  have b := h.1.1.1.closed _ h.1.2 _ h.2
  exact ⟨b, b⟩

private theorem sameHead (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary) :
    Checks det e ok (fun a => (g a).SameHead (x a) (y a)) := by
  unfold TermGraph.SameHead
  refine Checks.and (.dec ?_) (.and (.dec ?_) (.dec ?_)) <;> fun_prop

private theorem agree (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary)
    (pre : ∀ a, ok a → Ready det (g a))
    (src : ∀ a, ok a → x a < (g a).rows.length ∧ y a < (g a).rows.length) :
    Checks det e ok (fun a => (g a).Agree (x a) (y a)) := by
  unfold TermGraph.Agree
  refine Checks.all (by fun_prop) (.all (by fun_prop) (.imp ?_ ?_))
  · refine aligned ?_ ?_ ?_ ?_ ?_ (fun _ h => pre _ h.1.1)
      (fun _ h => src _ h.1.1) (fun _ h => ⟨h.1.2, h.2⟩) <;> fun_prop
  · refine sameHead ?_ ?_ ?_ <;> fun_prop

private theorem fromRoots (hg : ComputableInLogSpace g e encGraph)
    (hx : ComputableInLogSpace x e encUnary) (hy : ComputableInLogSpace y e encUnary)
    (pre : ∀ a, ok a → Ready det (g a))
    (dst : ∀ a, ok a → x a < (g a).rows.length ∧ y a < (g a).rows.length) :
    Checks det e ok (fun a => (g a).Aligned (g a).lhs (g a).rhs (x a) (y a)) :=
  aligned hg (encGraph_lhs_logSpace.comp' hg) (encGraph_rhs_logSpace.comp' hg) hx hy pre
    (fun a h => ⟨(pre a h).1.left, (pre a h).1.right⟩) dst

-- Check the head at each aligned pair, then compare all images of the left vertex.
private theorem consistent :
    Checks det encGraph (Ready det) TermGraph.Consistent := by
  unfold TermGraph.Consistent
  refine Checks.all (by fun_prop) (.all (by fun_prop) (.imp ?_ (.and ?_ ?_)))
  · refine fromRoots ?_ ?_ ?_ (fun _ h => h.1.1) (fun _ h => ⟨h.1.2, h.2⟩) <;> fun_prop
  · refine Checks.imp (.dec ?_) (sameHead ?_ ?_ ?_) <;> fun_prop
  · refine Checks.all (by fun_prop) (.imp ?_ ?_)
    · refine fromRoots ?_ ?_ ?_ (fun _ h => h.1.1.1) (fun _ h => ⟨h.1.1.2, h.2⟩) <;> fun_prop
    · refine agree ?_ ?_ ?_ (fun _ h => h.1.1.1) (fun _ h => ⟨h.1.2, h.2⟩) <;> fun_prop

/-! ### From graph tests to languages on all bit strings -/

private theorem ready (det : Bool) : Checks det encGraph (fun _ => True) (Ready det) := by
  cases det
  · exact (wellFormed false).congr fun _ _ => by simp [Ready]
  · exact ((wellFormed true).and simple).congr fun _ _ => by simp [Ready]

-- A total decoder can also parse junk. Test exact re-encoding before using its output.
private theorem of_graph_test {P : Input → Prop}
    (h : Checks det encGraph (fun _ => True) P) :
    encGraph '' {G | P G} ∈ spaceClass det encBits := by
  have H : Checks det encBits (fun _ => True) (fun w => P (decoder.decode w)) := by
    have red : LogSpaceReducible encBits encGraph {w | P (decoder.decode w)} {G | P G} :=
      ⟨decoder.decode, decoder_logSpace, fun _ => Iff.rfl⟩
    refine ⟨{w | P (decoder.decode w)}, ?_, fun _ _ => Iff.rfl⟩
    cases det
    · exact red.mem_NL h.finish
    · exact red.mem_L h.finish
  have raw : ComputableInLogSpace id encBits encBits := .id
  have roundTrip : Checks det encBits (fun _ => True)
      (fun w => encGraph (decoder.decode w) = w) :=
    .dec (decoder_logSpace.encoding_comp.equal raw)
  have inv : Function.LeftInverse decoder.decode encGraph := decoder.decode_enc
  have canonical : Checks det encBits (fun _ => True) (fun w => w ∈ Set.range encGraph) :=
    roundTrip.congr fun _ _ => ⟨fun eq => ⟨_, eq⟩, fun h => inv.rightInvOn_range h⟩
  rw [inv.image_eq]
  exact (canonical.and H).finish

private theorem classify (det : Bool) (answer : Prop → Prop)
    (test : Checks det encGraph (Ready det) (fun G => answer G.Consistent)) :
    encGraph '' {G | (det → G.Simple) ∧ ∃ h : G.Valid, answer h.Matches} ∈
      spaceClass det encBits := by
  apply of_graph_test
  refine ((ready det).andThen (acyclic.and test) (fun _ _ h => h)).congr ?_
  intro G _
  constructor
  · rintro ⟨⟨w, d⟩, c, m⟩
    refine ⟨d, ⟨w, c⟩, ?_⟩
    rwa [TermGraph.Valid.matches_iff]
  · rintro ⟨d, h, m⟩
    rw [h.matches_iff] at m
    exact ⟨⟨h.toWellFormed, d⟩, h.acyclic, m⟩

/-! ### Space and circuit bounds -/

/-- Theorem 3 of [DworkKanellakisMitchell1984], general case. -/
theorem nonmatching_mem_NL : nonmatching ∈ NL encBits := by
  simpa [nonmatching, spaceClass] using classify false Not consistent.neg

/-- General matching is itself in NL, using closure under complement in the bounded tests. -/
theorem matching_mem_NL : matching ∈ NL encBits := by
  simpa [matching, spaceClass] using classify false id consistent

/-- Theorem 3 of [DworkKanellakisMitchell1984], simple case. -/
theorem simpleNonmatching_mem_L : simpleNonmatching ∈ L encBits := by
  simpa [simpleNonmatching, spaceClass] using classify true Not consistent.neg

/-- Matching on simple DAGs in deterministic logspace, including the simplicity test. -/
theorem simpleMatching_mem_L : simpleMatching ∈ L encBits := by
  simpa [simpleMatching, spaceClass] using classify true id consistent

/-- One-sided matching on shared term DAGs has logspace-uniform, polynomial-size
circuits with fan-in two and depth `O(log² n)` in the input word length. -/
theorem matching_mem_logspaceUniformNC_two : matching ∈ Circuits.Boolean.LogspaceUniformNC 2 :=
  NL_subset_logspaceUniformNC_two matching_mem_NL

/-! ### Boundary cases -/

open FirstOrder

section

attribute [local instance] Nat.decidableBallLT

-- The target can contain the pattern variable itself. The same pair in reverse fails.
private example :
    let rows : List (TermGraph.Row (List Bool)) := [⟨false, [], [1, 1]⟩, ⟨true, [], []⟩]
    encGraph ⟨1, 0, rows⟩ ∈ simpleMatching ∧ encGraph ⟨0, 1, rows⟩ ∈ simpleNonmatching := by
  intro rows
  let G := TermGraph.mk 0 1 rows
  have targets : ∀ x < G.rows.length, ∀ i < G.arity x,
      x < G.child x i ∧ G.arity (G.child x i) = 0 := by
    unfold G rows
    decide
  have ok : Acyclic G.Edge := by
    apply acyclic_of_rank (f := id)
    rintro a b ⟨ha, i, hi, rfl⟩
    exact (targets a ha i hi).1
  have h₁ : (TermGraph.mk 1 0 rows).Valid := by
    refine ⟨?_, ok⟩
    unfold rows
    constructor <;> decide
  have h₂ : G.Valid := by
    refine ⟨?_, ok⟩
    unfold G rows
    constructor <;> decide
  have simple : G.Simple := fun a ha i hi _ _ _ _ _ h =>
    (Nat.ne_of_gt h (targets a ha i hi).2).elim
  constructor
  · refine ⟨TermGraph.mk 1 0 rows, ⟨simple, h₁, ?_⟩, rfl⟩
    refine ⟨fun a => if a = [] then h₁.term 0 else .var a, ?_, ?_⟩
    · exact (Set.finite_singleton []).subset fun a ha =>
        Classical.byContradiction fun hn => ha (ite_eq_right hn)
    · rw [h₁.term_eq h₁.left]
      rfl
  · refine ⟨_, ⟨simple, h₂, ?_⟩, rfl⟩
    rintro ⟨σ, _, eq⟩
    rw [h₂.term_eq h₂.left, h₂.term_eq h₂.right] at eq
    simp [TermGraph.row, Language.Term.subst, G, rows] at eq

-- Two different slots of the same parent count as two arcs.
private example : ¬(TermGraph.mk 0 1
    [⟨false, [], [1, 1]⟩, ⟨false, [], [2]⟩, ⟨true, [], []⟩] : Input).Simple := by
  intro simple
  exact Nat.zero_ne_one (simple 0 (by decide) 0 (by decide) 0 (by decide) 1
    (by decide) rfl (by decide)).2

end

-- Every positive unary index starts with a framed one.
private example (suffix : List Bool) : true :: false :: suffix ∉ matching := by
  rintro ⟨⟨l, r, rows⟩, _, eq⟩
  cases l <;> simp [encGraph_apply, encGraphFields, Cslib.Encoding.delimit,
    List.replicate_succ] at eq

-- Even a cycle outside both selected subgraphs invalidates the table.
private example :
    let G : Input := ⟨0, 0, [⟨false, [], []⟩, ⟨false, [], [1]⟩]⟩
    encGraph G ∉ matching := by
  intro G
  rintro ⟨H, ⟨h, _⟩, eq⟩
  obtain rfl := encGraph.injective eq
  exact h.acyclic.irrefl 1 (.single ⟨by decide, 0, by decide, rfl⟩)

end Cslib.Complexity.TermMatching
