/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.TuringJump
public import Mathlib.Computability.Halting
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# The low basis theorem

**The Jockusch–Soare low basis theorem.** Every computable, prefix-closed, infinite binary tree
`T : Set (List Bool)` has an infinite path `x : ℕ → Bool` that is *low*: its Turing jump `x'` is
Turing equivalent to the halting problem `∅'`. Paths are as in
`CslibFrontier.Foundations.Computability.KleeneTree`: `x` is a path of `T` when every prefix
`List.ofFn fun i : Fin k => x i` lies in `T`. By `Nat.Partrec.Code.kleeneTree` such a tree can have
no computable path, so this is the best possible bound on the degree of a path in general.

## Source and statement mapping

[JockuschSoare1972], §2, Theorem 2.1, p. 36 (proof pp. 36–37): every nonempty recursively bounded
`Π⁰₁` class `𝒮` contains a function `f` with `f' = 0'`. The source's `𝒮` is the set `T*` of
infinite paths through a recursively bounded recursive tree `T`. Here:

* the tree is binary (bound `1`, so `T*` is a subset of Cantor space), given as a set of finite
  Boolean strings with computable membership (`ComputablePred`) that is closed under prefixes;
* "nonempty" is replaced by "infinite", stated as a node of every length; for binary trees the two
  are equivalent by König's lemma, which the source also uses;
* the path `x : ℕ → Bool` is read as the oracle `fun n => (x n).toNat`, with `false = 0` and
  `true = 1`;
* `x'` is `Nat.RecursiveIn.jump` of that oracle, and `0'` is the diagonal halting set
  `Nat.RecursiveIn.KleenePost.halting`; both are compared through their `{0, 1}`-valued
  characteristic functions under Mathlib's `TuringEquivalent`.

A textbook exposition is [Odifreddi1989], Theorem V.5.32, which defines `Π⁰₁` classes as the
sets of infinite branches of infinite recursive binary trees, as here (locator not verified).

The reduction `∅' ≤ᵀ x'` holds for every `x` (`Nat.RecursiveIn.halting_le_jump`); the content of
the theorem is `x' ≤ᵀ ∅'`.

## Proof

This is the source's forcing argument with `Π⁰₁` classes. Write `Conv e σ` when the oracle code
`e` converges on input `e` within `|σ|` steps reading only the oracle prefix `σ`. A finite list
`b` of decisions determines the subtree of the nodes `σ ∈ T` with `¬ Conv i σ` for every `i` with
`b[i] = true`. Starting from the empty list, stage `e` asks whether the subtree obtained by also
forcing `e` to diverge is infinite; it records `true` if so and `false` otherwise, and each stage's
tree stays infinite. This question is `Π⁰₁`, since the strings of a given length can be listed,
so `∅'` answers it (`Nat.RecursiveIn.KleenePost.exists_primrec_dom_iff_mem_halting`), and the
whole sequence of decisions is computable from `∅'`. The stage trees decrease, so by compactness of
Cantor space some `x` is a path of all of them. If stage `e` recorded `true`, no prefix of `x`
makes `e` converge, so `e ∉ x'`; if it recorded `false`, every long enough node of the stage-`e`
tree, in particular a prefix of `x`, makes `e` converge, so `e ∈ x'`. Hence `x'` is read off the
decisions, and `x' ≤ᵀ ∅'`.

## Main results

* `Nat.RecursiveIn.exists_path_jump_turingEquivalent_halting`: the low basis theorem.

## References

* [C. G. Jockusch, Jr. and R. I. Soare, *Π⁰₁ classes and degrees of theories*][JockuschSoare1972]
* [P. Odifreddi, *Classical Recursion Theory*][Odifreddi1989]
-/

public section

open Encodable Denumerable
open scoped Computability

namespace Nat.RecursiveIn

open Code

namespace LowBasis

/-! ### Convergence on finite oracle prefixes -/

/-- The length-`k` prefix of `x`. -/
private def pre (x : ℕ → Bool) (k : ℕ) : List Bool := (List.range k).map x

private theorem length_pre (x : ℕ → Bool) (k : ℕ) : (pre x k).length = k := by simp [pre]

private theorem pre_prefix (x : ℕ → Bool) {k m : ℕ} (h : k ≤ m) : pre x k <+: pre x m := by
  simp [List.prefix_iff_eq_take, pre, ← List.map_take, List.take_range, min_eq_left h]

private theorem ofFn_eq_pre (x : ℕ → Bool) (k : ℕ) :
    (List.ofFn fun i : Fin k => x i) = pre x k :=
  List.ext_getElem (by simp [pre]) fun i _ _ => by simp [pre]

/-- `conv e σ`: the oracle code numbered `e` converges on input `e` within `|σ|` steps, reading
the oracle prefix `σ` with `false = 0` and `true = 1`. -/
private def conv (e : ℕ) (σ : List Bool) : Bool :=
  (evaln (σ.map Bool.toNat) σ.length (ofNat Code e) e).isSome

private theorem conv_mono {e : ℕ} {σ τ : List Bool} (h : σ <+: τ) (hσ : conv e σ) :
    conv e τ := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hσ
  exact Option.isSome_iff_exists.2 ⟨v, evaln_mono (h.map _) h.length_le hv⟩

open _root_.Primrec in
private theorem primrec_conv : Primrec₂ conv :=
  option_isSome.comp <| primrec_evaln.comp <|
    (list_map snd ((dom_bool Bool.toNat).comp snd).to₂).pair
      (((list_length.comp snd).pair ((_root_.Primrec.ofNat Code).comp fst)).pair fst)

/-- A computation relative to the path `x` converges iff it converges on some prefix of `x`. -/
private theorem dom_iff_exists_conv (x : ℕ → Bool) (e : ℕ) :
    (eval ((fun n => (x n).toNat : ℕ → ℕ) : ℕ →. ℕ) (ofNat Code e) e).Dom ↔
      ∃ k, conv e (pre x k) := by
  have hmap : ∀ k, (pre x k).map Bool.toNat = prefixOf (fun n => (x n).toNat) k := fun k => by
    simp [pre, prefixOf]
  simp only [conv, hmap, length_pre, Part.dom_iff_mem, Option.isSome_iff_exists,
    mem_eval_iff_exists_evaln, Option.mem_def]
  exact ⟨fun ⟨v, s, hs⟩ => ⟨s, v, hs⟩, fun ⟨s, v, hs⟩ => ⟨v, s, hs⟩⟩

/-! ### The stage trees -/

variable {T : Set (List Bool)}

/-- The tree of the decision list `b`: the nodes `σ ∈ T` that do not converge on any index `i`
with `b[i] = true`. -/
private def Node (T : Set (List Bool)) (b σ : List Bool) : Prop :=
  σ ∈ T ∧ ∀ i, b[i]? = some true → conv i σ = false

/-- A set of strings has a member of every length. -/
private def Infinite (S : List Bool → Prop) : Prop := ∀ k, ∃ σ, σ.length = k ∧ S σ

private theorem getElem?_append_singleton_eq_some_true {b : List Bool} {c : Bool} {i : ℕ} :
    (b ++ [c])[i]? = some true ↔ b[i]? = some true ∨ (i = b.length ∧ c = true) := by
  rcases lt_trichotomy i b.length with h | rfl | h
  · simp [List.getElem?_append_left h, h.ne]
  · simp
  · have h' : (b ++ [c]).length ≤ i := by simp; omega
    simp [List.getElem?_eq_none h', List.getElem?_eq_none h.le, h.ne']

private theorem node_append {b σ : List Bool} {c : Bool} :
    Node T (b ++ [c]) σ ↔ Node T b σ ∧ (c = true → conv b.length σ = false) := by
  simp only [Node, getElem?_append_singleton_eq_some_true]
  constructor
  · rintro ⟨hT, h⟩
    exact ⟨⟨hT, fun i hi => h i (Or.inl hi)⟩, fun hc => h _ (Or.inr ⟨rfl, hc⟩)⟩
  · rintro ⟨⟨hT, h⟩, hc⟩
    refine ⟨hT, fun i hi => ?_⟩
    rcases hi with hi | ⟨rfl, hct⟩
    exacts [h i hi, hc hct]

private theorem node_of_prefix {b b' σ : List Bool} (h : b <+: b') (hσ : Node T b' σ) :
    Node T b σ := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨hσ.1, fun i hi => hσ.2 i ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi]

private theorem node_mono (hpre : ∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T)
    {b σ τ : List Bool} (h : σ <+: τ) (hτ : Node T b τ) : Node T b σ :=
  ⟨hpre σ τ h hτ.1, fun i hi => by
    have := hτ.2 i hi
    by_contra hc
    exact absurd (conv_mono h (by simpa using hc)) (by simp [this])⟩

open Classical in
/-- The decision list after `n` stages: entry `e` records whether forcing `e` to diverge leaves
the tree infinite. -/
private noncomputable def decisions (T : Set (List Bool)) : ℕ → List Bool
  | 0 => []
  | n + 1 => decisions T n ++ [decide (Infinite (Node T (decisions T n ++ [true])))]

private theorem length_decisions (n : ℕ) : (decisions T n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [decisions, ih]

private theorem decisions_prefix {n m : ℕ} (h : n ≤ m) : decisions T n <+: decisions T m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

private theorem decisions_succ_of_infinite {n : ℕ}
    (h : Infinite (Node T (decisions T n ++ [true]))) :
    decisions T (n + 1) = decisions T n ++ [true] := by
  simp [decisions, h]

private theorem decisions_succ_of_not_infinite {n : ℕ}
    (h : ¬Infinite (Node T (decisions T n ++ [true]))) :
    decisions T (n + 1) = decisions T n ++ [false] := by
  simp [decisions, h]

private theorem infinite_decisions (hinf : ∀ k, ∃ σ ∈ T, σ.length = k) :
    ∀ n, Infinite (Node T (decisions T n))
  | 0 => fun k => by
    obtain ⟨σ, hσ, rfl⟩ := hinf k
    exact ⟨σ, rfl, hσ, by simp [decisions]⟩
  | n + 1 => by
    by_cases h : Infinite (Node T (decisions T n ++ [true]))
    · rwa [decisions_succ_of_infinite h]
    · rw [decisions_succ_of_not_infinite h]
      intro k
      obtain ⟨σ, hl, hσ⟩ := infinite_decisions hinf n k
      exact ⟨σ, hl, node_append.2 ⟨hσ, by simp⟩⟩

/-- Compactness of Cantor space: some `x` is a path of every stage tree. -/
private theorem exists_path (hpre : ∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T)
    (hinf : ∀ k, ∃ σ ∈ T, σ.length = k) :
    ∃ x : ℕ → Bool, ∀ n k, Node T (decisions T n) (pre x k) := by
  let D : ℕ → Set (ℕ → Bool) := fun n => {x | Node T (decisions T n) (pre x n)}
  have hclosed : ∀ n, IsClosed (D n) := fun n => by
    have hD : D n = (fun x : ℕ → Bool => fun i : Fin n => x i) ⁻¹'
        {f | Node T (decisions T n) (List.ofFn f)} := by
      ext x; simp [D, ofFn_eq_pre]
    rw [hD]
    exact (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply _)
  have hmono : ∀ n, D (n + 1) ⊆ D n := fun n _ hx =>
    node_mono hpre (pre_prefix _ n.le_succ) (node_of_prefix (decisions_prefix n.le_succ) hx)
  have hne : ∀ n, (D n).Nonempty := fun n => by
    obtain ⟨σ, hl, hσ⟩ := infinite_decisions hinf n n
    refine ⟨fun i => σ.getD i false, ?_⟩
    have : pre (fun i => σ.getD i false) n = σ :=
      List.ext_getElem (by simp [pre, hl]) fun i _ h => by
        simp [pre, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    change Node T (decisions T n) (pre _ n)
    rw [this]
    exact hσ
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hmono
    hne (hclosed 0).isCompact hclosed
  refine ⟨x, fun n k => ?_⟩
  have := Set.mem_iInter.1 hx (max n k)
  exact node_mono hpre (pre_prefix _ (le_max_right _ _))
    (node_of_prefix (decisions_prefix (le_max_left _ _)) this)

/-- On a path of every stage tree, `e ∈ x'` iff stage `e` found that forcing divergence of `e`
leaves a finite tree. -/
private theorem mem_jump_iff {x : ℕ → Bool} (hx : ∀ n k, Node T (decisions T n) (pre x k))
    (e : ℕ) :
    e ∈ jump ((fun n => (x n).toNat : ℕ → ℕ) : ℕ →. ℕ) ↔
      ¬Infinite (Node T (decisions T e ++ [true])) := by
  rw [jump, Set.mem_ofPred_eq, dom_iff_exists_conv]
  constructor
  · rintro ⟨k, hk⟩ hinf
    have := hx (e + 1) k
    rw [decisions_succ_of_infinite hinf] at this
    have := (node_append.1 this).2 rfl
    rw [length_decisions] at this
    simp [this] at hk
  · intro hfin
    obtain ⟨k, hk⟩ : ∃ k, ∀ σ, σ.length = k → ¬Node T (decisions T e ++ [true]) σ := by
      simpa [Infinite] using hfin
    refine ⟨k, ?_⟩
    by_contra hc
    exact hk (pre x k) (length_pre x k)
      (node_append.2 ⟨hx e k, fun _ => by simpa [length_decisions] using hc⟩)

/-! ### Computing the decisions from `∅'` -/

/-- The strings of length `k`. -/
private def strings (k : ℕ) : List (List Bool) :=
  Nat.rec (motive := fun _ => List (List Bool)) [[]]
    (fun _ L => L.flatMap fun σ => [false :: σ, true :: σ]) k

private theorem mem_strings {σ : List Bool} {k : ℕ} : σ ∈ strings k ↔ σ.length = k := by
  induction k generalizing σ with
  | zero => simp [strings, List.length_eq_zero_iff]
  | succ k ih =>
    change σ ∈ (strings k).flatMap _ ↔ _
    rcases σ with _ | ⟨a, σ⟩
    · simp
    · cases a <;> simp [ih]

open _root_.Primrec in
private theorem primrec_strings : _root_.Primrec strings :=
  nat_rec₁ [[]] <| (list_flatMap snd
    (list_cons.comp (list_cons.comp (const false) snd)
      (list_cons.comp (list_cons.comp (const true) snd) (const []))).to₂).to₂

/-- Membership in the tree of the decision list `b`, as a Boolean test from a decider `p` of `T`.
-/
private def nodeB (p : List Bool → Bool) (b σ : List Bool) : Bool :=
  p σ && (List.range b.length).all fun i => !b.getD i false || !conv i σ

private theorem getD_eq_true_iff {b : List Bool} {i : ℕ} :
    b.getD i false = true ↔ b[i]? = some true := by
  rw [List.getD_eq_getElem?_getD]
  cases b[i]? <;> simp

private theorem nodeB_iff {p : List Bool → Bool} (hp : ∀ σ, p σ = true ↔ σ ∈ T)
    {b σ : List Bool} : nodeB p b σ = true ↔ Node T b σ := by
  simp only [nodeB, Bool.and_eq_true, hp, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Node]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i _ => ?_⟩
  · have hlt := (List.getElem?_eq_some_iff.1 hi).1
    exact (h i hlt).resolve_left (by rw [getD_eq_true_iff.2 hi]; simp)
  · by_cases hi : b[i]? = some true
    · exact Or.inr (h i hi)
    · exact Or.inl (Bool.eq_false_iff.2 (mt getD_eq_true_iff.1 hi))

/-- `List.all` of a list and a test that are only computable is computable. -/
private theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} {q : α → β → Bool} (hf : Computable f) (hq : Computable₂ q) :
    Computable fun a => (f a).all (q a) := by
  have h := Computable.nat_rec (h := fun a (p : ℕ × Bool) => p.2 && q a ((f a).getD p.1 default))
    (Computable.list_length.comp hf) (Computable.const true)
    (_root_.Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hq.comp Computable.fst ((_root_.Primrec.list_getD default).to_comp.comp
        (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)))).to₂
  refine h.of_eq fun a => ?_
  suffices ∀ n ≤ (f a).length, Nat.rec (motive := fun _ => Bool) true
      (fun i acc => acc && q a ((f a).getD i default)) n = ((f a).take n).all (q a) by
    simpa using this _ le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < (f a).length := by omega
    have htake : (f a).take (n + 1) = (f a).take n ++ [(f a).getD n default] := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [htake, List.all_append, ← ih (by omega)]
    simp only [List.all_cons, List.all_nil, Bool.and_true]

open _root_.Primrec in
private theorem computable₂_nodeB {p : List Bool → Bool} (hp : Computable p) :
    Computable₂ (nodeB p) :=
  (_root_.Primrec.and.to_comp.comp (hp.comp Computable.snd) <| to_comp <|
    list_all (list_range.comp (list_length.comp fst)) <|
      (_root_.Primrec.or.comp
        (_root_.Primrec.not.comp ((list_getD false).comp (fst.comp fst) snd))
        (_root_.Primrec.not.comp (primrec_conv.comp snd (snd.comp fst)))).to₂)

/-- The test that the tree of `b ++ [true]` has no node of length `k`. -/
private def finB (p : List Bool → Bool) (b : List Bool) (k : ℕ) : Bool :=
  (strings k).all fun σ => !nodeB p (b ++ [true]) σ

private theorem finB_iff {p : List Bool → Bool} (hp : ∀ σ, p σ = true ↔ σ ∈ T)
    {b : List Bool} {k : ℕ} :
    finB p b k = true ↔ ∀ σ, σ.length = k → ¬Node T (b ++ [true]) σ := by
  simp only [finB, List.all_eq_true, Bool.not_eq_true', mem_strings]
  refine forall_congr' fun σ => imp_congr_right fun _ => ?_
  rw [← nodeB_iff hp]
  simp

/-- Whether forcing one more divergence leaves an infinite tree is decidable from `∅'`,
uniformly in the decision list. -/
private theorem exists_primrec_infinite_iff (hT : ComputablePred (· ∈ T)) :
    ∃ K : List Bool → ℕ, _root_.Primrec K ∧
      ∀ b, Infinite (Node T (b ++ [true])) ↔ K b ∉ KleenePost.halting := by
  obtain ⟨p, hp, hpT⟩ := ComputablePred.computable_iff.1 hT
  have hp' : ∀ σ, p σ = true ↔ σ ∈ T := fun σ => by
    rw [congrFun hpT σ]
  have hfin : Computable₂ (finB p) :=
    computable_list_all (primrec_strings.to_comp.comp Computable.snd)
      ((_root_.Primrec.not.to_comp.comp ((computable₂_nodeB hp).comp
        ((Computable.list_append.comp (Computable.fst.comp Computable.fst)
          (Computable.const [true]))) Computable.snd)).to₂)
  obtain ⟨K, hK, hKiff⟩ := KleenePost.exists_primrec_dom_iff_mem_halting
    (_root_.Partrec.rfind hfin.partrec₂)
  refine ⟨K, hK, fun b => ?_⟩
  rw [← hKiff, Nat.rfind_dom]
  simp only [PFun.coe_val, Part.mem_some_iff, Part.some_dom, implies_true, and_true,
    eq_comm (a := true), finB_iff hp', Infinite]
  push Not
  rfl

/-- A sequence whose next term is computed primitive recursively from the previous term and the
answer of the total oracle `o` at a query computed primitive recursively from the previous term
is recursive in `o`. -/
private theorem recursiveIn_seq {o f q : ℕ → ℕ} {G : ℕ → ℕ → ℕ} (hq : Nat.Primrec q)
    (hG : Primrec₂ G) (hf : ∀ n, f (n + 1) = G (f n) (o (q (f n)))) :
    Nat.RecursiveIn {(o : ℕ →. ℕ)} fun n => Part.some (f n) := by
  have hi : Nat.Primrec fun r : ℕ => r.unpair.2.unpair.2 :=
    Nat.Primrec.right.comp Nat.Primrec.right
  have hask : Nat.RecursiveIn {(o : ℕ →. ℕ)}
      fun r => (Part.some (q r.unpair.2.unpair.2)).bind (o : ℕ →. ℕ) :=
    (Nat.RecursiveIn.oracle _ rfl).comp (hq.comp hi).recursiveIn
  have hG' : Nat.Primrec fun t : ℕ => G t.unpair.2.unpair.2.unpair.2 t.unpair.1 := by
    open _root_.Primrec in
    exact nat_iff.1 <| hG.comp
      (snd.comp <| _root_.Primrec.unpair.comp <| snd.comp <| _root_.Primrec.unpair.comp <|
        snd.comp _root_.Primrec.unpair)
      (fst.comp _root_.Primrec.unpair)
  have hstep := hG'.recursiveIn.comp (hask.pair Nat.Primrec.id.recursiveIn)
  have hrec := (Nat.RecursiveIn.prec (Nat.Primrec.const (f 0)).recursiveIn hstep).comp
    (Nat.Primrec.pair Nat.Primrec.zero Nat.Primrec.id).recursiveIn
  refine hrec.of_eq fun n => ?_
  simp only [Part.coe_some, Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair, id]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only at ih ⊢
    rw [ih]
    simp only [Seq.seq, Part.bind_some, Part.map_eq_map, Part.bind_map]
    change (((Part.some (q (f n))).bind fun a => Part.some (o a)).bind
        fun y => Part.some (Nat.pair y (Nat.pair 0 (Nat.pair n (f n))))).bind
        (fun m => Part.some (G m.unpair.2.unpair.2.unpair.2 m.unpair.1)) = Part.some (f (n + 1))
    simp only [Part.bind_some, Nat.unpair_pair, hf]

end LowBasis

open LowBasis in
/-- **The Jockusch–Soare low basis theorem** ([JockuschSoare1972], §2, Theorem 2.1, p. 36). Every
computable, prefix-closed binary tree `T` with a node of every length has an infinite path `x`
whose Turing jump `x'` is Turing equivalent to `∅'`. The path is read as the oracle
`fun n => (x n).toNat`; `x'` is `Nat.RecursiveIn.jump` of that oracle and `∅'` is
`Nat.RecursiveIn.KleenePost.halting`, both as characteristic functions. The source states the
theorem for nonempty recursively bounded `Π⁰₁` classes; this is the binary case, with
nonemptiness of the class stated as infiniteness of the tree. -/
theorem exists_path_jump_turingEquivalent_halting {T : Set (List Bool)}
    (hT : ComputablePred (· ∈ T)) (hpre : ∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T)
    (hinf : ∀ k, ∃ σ ∈ T, σ.length = k) :
    ∃ x : ℕ → Bool, (∀ k, (List.ofFn fun i : Fin k => x i) ∈ T) ∧
      (fun e => (jump (fun n => (x n).toNat : ℕ → ℕ)).indicator 1 e : ℕ → ℕ) ≡ᵀ
        (fun n => KleenePost.halting.indicator 1 n : ℕ → ℕ) := by
  obtain ⟨x, hx⟩ := exists_path hpre hinf
  refine ⟨x, fun k => by simpa [ofFn_eq_pre] using (hx 0 k).1, ?_, halting_le_jump _⟩
  obtain ⟨K, hK, hKiff⟩ := exists_primrec_infinite_iff hT
  -- the decision lists, encoded as numbers, are computable from `∅'`
  let dl : ℕ → List Bool := fun i => (decode (α := List Bool) i).getD []
  have hdl : _root_.Primrec dl :=
    _root_.Primrec.option_getD.comp _root_.Primrec.decode (_root_.Primrec.const [])
  let h : ℕ → ℕ := fun n => KleenePost.halting.indicator 1 n
  have hdec : ∀ b, Infinite (Node T (b ++ [true])) ↔ h (K b) = 0 := fun b => by
    rw [hKiff]
    by_cases hm : K b ∈ KleenePost.halting <;> simp [h, hm]
  have hstage : Nat.RecursiveIn {(h : ℕ →. ℕ)} fun n => Part.some (encode (decisions T n)) := by
    refine recursiveIn_seq (q := fun i => K (dl i)) (G := fun i v => encode (dl i ++ [v == 0]))
      (_root_.Primrec.nat_iff.1 (hK.comp hdl)) ?_ fun n => ?_
    · open _root_.Primrec in
      exact (_root_.Primrec.encode.comp <| list_append.comp (hdl.comp fst) <|
        list_cons.comp (_root_.Primrec.beq.comp snd (const 0)) (const [])).to₂
    · by_cases hi : Infinite (Node T (decisions T n ++ [true]))
      · simp [dl, decisions_succ_of_infinite hi, (hdec _).1 hi]
      · simp [dl, decisions_succ_of_not_infinite hi, (hdec _).not.1 hi]
  -- the jump of `x` is read off the decisions
  have hread : _root_.Primrec fun t : ℕ => (!(dl t.unpair.2).getD t.unpair.1 false).toNat := by
    open _root_.Primrec in
    exact (dom_bool Bool.toNat).comp <| _root_.Primrec.not.comp <|
      (list_getD false).comp (hdl.comp (snd.comp _root_.Primrec.unpair))
        (fst.comp _root_.Primrec.unpair)
  have harg : Nat.RecursiveIn {(h : ℕ →. ℕ)}
      fun e => Part.some (Nat.pair e (encode (decisions T (e + 1)))) :=
    (Nat.Primrec.id.recursiveIn.pair (hstage.comp Nat.Primrec.succ.recursiveIn)).of_eq
      fun e => by simp [Seq.seq]
  refine RecursiveIn.iff_nat.2 <|
    ((_root_.Primrec.nat_iff.1 hread).recursiveIn.comp harg).of_eq fun e => ?_
  by_cases hi : Infinite (Node T (decisions T e ++ [true]))
  · have hget : (decisions T (e + 1))[e]? = some true := by
      simp [decisions_succ_of_infinite hi, length_decisions]
    simp [PFun.coe_val, dl, Encodable.encodek, hget, mem_jump_iff hx, hi]
  · have hget : (decisions T (e + 1))[e]? = some false := by
      simp [decisions_succ_of_not_infinite hi, length_decisions]
    simp [PFun.coe_val, dl, Encodable.encodek, hget, mem_jump_iff hx, hi]

end Nat.RecursiveIn
