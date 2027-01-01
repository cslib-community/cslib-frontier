/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WithBot

/-!
# Salted Hash-Tree Universal Accumulator: Data Model, Completeness, and Collision Extraction

This module defines a salted, domain-separated interval-partition Merkle-tree universal accumulator
over an ordered element type `Elem`, digest type `Out`, and salt type `Salt`, using a random oracle
`H : Salt x AccInput Elem Out -> Out`.

Each finite set `S : Finset Elem` is sorted into `e_0 < e_1 < ... < e_{m-1}` and partitions
`(bot, top)` into leaves `(bot, some e_0), (some e_0, some e_1), ..., (some e_{m-1}, top)`.
Internal nodes hash `(split, leftDigest, rightDigest)` with domain separation from leaves. A
membership witness for `x` opens a leaf with lower endpoint `some x`; a non-membership witness for
`x` opens a leaf `(lo, hi)` with `lo < some x` and `some x < hi`. Verifiers check `x < split` on
left steps and `split <= x` on right steps.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAccumulator.AccInput`: domain-separated hash input (`leaf` or `node`).
* `Cslib.Crypto.AIROM.SaltedAccumulator.AccStep`, `AccWitness`, `AccOpen`: path steps, witnesses,
  and root-to-leaf traced openings.
* `Cslib.Crypto.AIROM.SaltedAccumulator.extractAccCollision`: deterministic collision extractor.
* `Cslib.Crypto.AIROM.SaltedAccumulator.AccTree`, `buildAccTree`, `evalTree`, `accRoot`,
  `openTree`, `proveMem`, `proveNonMem`: balanced interval-partition tree and honest generators.
* `Cslib.Crypto.AIROM.SaltedAccumulator.verifyMemPure`, `verifyNonMemPure`: pure verifiers.

## Main results

* `Cslib.Crypto.AIROM.SaltedAccumulator.isCollision_extractAccCollision`: contradictory accepted
  openings for the same `(a, root, x)` yield a salt-`a` collision of `H`.
* `Cslib.Crypto.AIROM.SaltedAccumulator.verifyMemPure_proveMem`,
  `verifyNonMemPure_proveNonMem`: completeness for every finite set `S` and element `x`.
* `Cslib.Crypto.AIROM.SaltedAccumulator.steps_length_proveMem_le`,
  `steps_length_proveNonMem_le`: witness length bounds (`<= S.card`).
* `Cslib.Crypto.AIROM.SaltedAccumulator.openTree_mem_spec`, `openTree_nonMem_spec`:
  soundness specifications for honest traced openings.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedAccumulator

/-- Domain-separated input to the salted accumulator hash oracle `H : Salt x AccInput -> Out`. -/
inductive AccInput (Elem Out : Type) : Type
  /-- Interval leaf covering `(lo, hi)`. -/
  | leaf (lo : WithBot Elem) (hi : WithTop Elem)
  /-- Internal split node separating values `< split` (left) from values `>= split` (right). -/
  | node (split : Elem) (left right : Out)
  deriving DecidableEq

/-- Explicit equivalence exhibiting `AccInput` as a sum of products for `Fintype`. -/
def accInputEquiv (Elem Out : Type) :
    AccInput Elem Out ≃ (Option Elem × Option Elem) ⊕ (Elem × Out × Out) where
  toFun
    | .leaf lo hi => .inl (lo, hi)
    | .node w l r => .inr (w, l, r)
  invFun
    | .inl (lo, hi) => .leaf lo hi
    | .inr (w, l, r) => .node w l r
  left_inv x := by
    cases x with
    | leaf _ _ => rfl
    | node _ _ _ => rfl
  right_inv x := by
    rcases x with ⟨_, _⟩ | ⟨_, _, _⟩
    · rfl
    · rfl

instance instFintypeAccInput {Elem Out : Type} [Fintype Elem] [Fintype Out] :
    Fintype (AccInput Elem Out) :=
  Fintype.ofEquiv _ (accInputEquiv Elem Out).symm

/-- `AccInput` is always inhabited by the empty-set leaf `(bot, top)`. -/
instance instNonemptyAccInput (Elem Out : Type) : Nonempty (AccInput Elem Out) :=
  ⟨.leaf ⊥ ⊤⟩

/-- One step in an accumulator authentication path, from leaf toward root. -/
inductive AccStep (Elem Out : Type) : Type
  /-- Current subtree is the left child of `node split cur sibling` (requires `x < split`). -/
  | goLeft (split : Elem) (sibling : Out)
  /-- Current subtree is the right child of `node split sibling cur` (requires `split <= x`). -/
  | goRight (split : Elem) (sibling : Out)
  deriving DecidableEq

/-- Membership or non-membership witness opening a leaf interval `(lo, hi)` along `steps`. -/
structure AccWitness (Elem Out : Type) where
  /-- Lower endpoint of the opened leaf interval. -/
  lo : WithBot Elem
  /-- Upper endpoint of the opened leaf interval. -/
  hi : WithTop Elem
  /-- Authentication steps from the leaf toward the root. -/
  steps : List (AccStep Elem Out)
  deriving DecidableEq

/-- A fully traced accumulator opening in root-to-leaf order. -/
inductive AccOpen (Elem Out : Type) : Type
  /-- Base leaf `(lo, hi)` with hash digest `digest`. -/
  | leaf (lo : WithBot Elem) (hi : WithTop Elem) (digest : Out)
  /-- Left-branching internal step with child digest `child` and sibling digest `sib`. -/
  | stepLeft (split : Elem) (child sib digest : Out) (sub : AccOpen Elem Out)
  /-- Right-branching internal step with sibling digest `sib` and child digest `child`. -/
  | stepRight (split : Elem) (sib child digest : Out) (sub : AccOpen Elem Out)

namespace AccOpen

/-- The digest at the root of a traced opening. -/
@[expose] def root {Elem Out : Type} : AccOpen Elem Out → Out
  | .leaf _ _ d => d
  | .stepLeft _ _ _ d _ => d
  | .stepRight _ _ _ d _ => d

/-- Lower endpoint of the leaf at the bottom of a traced opening. -/
@[expose] def leafLo {Elem Out : Type} : AccOpen Elem Out → WithBot Elem
  | .leaf lo _ _ => lo
  | .stepLeft _ _ _ _ sub => sub.leafLo
  | .stepRight _ _ _ _ sub => sub.leafLo

/-- Upper endpoint of the leaf at the bottom of a traced opening. -/
@[expose] def leafHi {Elem Out : Type} : AccOpen Elem Out → WithTop Elem
  | .leaf _ hi _ => hi
  | .stepLeft _ _ _ _ sub => sub.leafHi
  | .stepRight _ _ _ _ sub => sub.leafHi

/-- Validity predicate for a traced opening against oracle `H`, salt `a`, and query element `x`. -/
def Valid {Salt Elem Out : Type} [Preorder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) : AccOpen Elem Out → Prop
  | .leaf lo hi d => H (a, .leaf lo hi) = d
  | .stepLeft w c s d sub =>
    x < w ∧ H (a, .node w c s) = d ∧ sub.root = c ∧ sub.Valid a H x
  | .stepRight w s c d sub =>
    w ≤ x ∧ H (a, .node w s c) = d ∧ sub.root = c ∧ sub.Valid a H x

end AccOpen

/-- Deterministic collision extractor walking two contradictory openings from the root down. -/
def extractAccCollision {Elem Out : Type} [DecidableEq Elem] [DecidableEq Out] :
    AccOpen Elem Out → AccOpen Elem Out → AccInput Elem Out × AccInput Elem Out
  | .leaf lo₁ hi₁ _, .leaf lo₂ hi₂ _ => (.leaf lo₁ hi₁, .leaf lo₂ hi₂)
  | .leaf lo hi _, .stepLeft w c s _ _ => (.leaf lo hi, .node w c s)
  | .leaf lo hi _, .stepRight w s c _ _ => (.leaf lo hi, .node w s c)
  | .stepLeft w c s _ _, .leaf lo hi _ => (.node w c s, .leaf lo hi)
  | .stepRight w s c _ _, .leaf lo hi _ => (.node w s c, .leaf lo hi)
  | .stepLeft w₁ c₁ s₁ _ sub₁, .stepLeft w₂ c₂ s₂ _ sub₂ =>
    if AccInput.node w₁ c₁ s₁ ≠ .node w₂ c₂ s₂ then (.node w₁ c₁ s₁, .node w₂ c₂ s₂)
    else extractAccCollision sub₁ sub₂
  | .stepRight w₁ s₁ c₁ _ sub₁, .stepRight w₂ s₂ c₂ _ sub₂ =>
    if AccInput.node w₁ s₁ c₁ ≠ .node w₂ s₂ c₂ then (.node w₁ s₁ c₁, .node w₂ s₂ c₂)
    else extractAccCollision sub₁ sub₂
  | .stepLeft w₁ c₁ s₁ _ _, .stepRight w₂ s₂ c₂ _ _ =>
    (.node w₁ c₁ s₁, .node w₂ s₂ c₂)
  | .stepRight w₁ s₁ c₁ _ _, .stepLeft w₂ c₂ s₂ _ _ =>
    (.node w₁ s₁ c₁, .node w₂ c₂ s₂)

/-- **Deterministic Collision Extraction.** If a membership opening and a non-membership opening for
the same element `x` and salt `a` are both valid and share a root digest, `extractAccCollision`
returns two distinct inputs colliding under `H (a, .)`. -/
theorem isCollision_extractAccCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] {a : Salt} {H : Salt × AccInput Elem Out → Out} {x : Elem}
    {o₁ o₂ : AccOpen Elem Out} (hv₁ : o₁.Valid a H x) (hv₂ : o₂.Valid a H x)
    (hroot : o₁.root = o₂.root) (hmem : o₁.leafLo = (x : WithBot Elem))
    (hnon : o₂.leafLo < (x : WithBot Elem)) :
    (extractAccCollision o₁ o₂).1 ≠ (extractAccCollision o₁ o₂).2 ∧
      H (a, (extractAccCollision o₁ o₂).1) = H (a, (extractAccCollision o₁ o₂).2) := by
  induction o₁ generalizing o₂ with
  | leaf lo₁ hi₁ d₁ =>
    cases o₂ with
    | leaf lo₂ hi₂ d₂ =>
      have hne : lo₁ ≠ lo₂ := fun h => ne_of_lt hnon (h.symm.trans hmem)
      exact ⟨by simp [extractAccCollision, hne], hv₁.trans (hroot.trans hv₂.symm)⟩
    | stepLeft w c s d sub =>
      exact ⟨by simp [extractAccCollision], hv₁.trans (hroot.trans hv₂.2.1.symm)⟩
    | stepRight w s c d sub =>
      exact ⟨by simp [extractAccCollision], hv₁.trans (hroot.trans hv₂.2.1.symm)⟩
  | stepLeft w₁ c₁ s₁ d₁ sub₁ ih =>
    cases o₂ with
    | leaf lo hi d =>
      exact ⟨by simp [extractAccCollision], hv₁.2.1.trans (hroot.trans hv₂.symm)⟩
    | stepLeft w₂ c₂ s₂ d₂ sub₂ =>
      dsimp only [extractAccCollision]
      by_cases hne : AccInput.node w₁ c₁ s₁ ≠ .node w₂ c₂ s₂
      · rw [ite_eq_left hne]
        exact ⟨hne, hv₁.2.1.trans (hroot.trans hv₂.2.1.symm)⟩
      · rw [ite_eq_right hne]
        push Not at hne
        cases hne
        exact ih hv₁.2.2.2 hv₂.2.2.2 (hv₁.2.2.1.trans hv₂.2.2.1.symm) hmem hnon
    | stepRight w₂ s₂ c₂ d₂ sub₂ =>
      refine ⟨fun h => ?_, hv₁.2.1.trans (hroot.trans hv₂.2.1.symm)⟩
      cases h
      exact not_lt_of_ge hv₂.1 hv₁.1
  | stepRight w₁ s₁ c₁ d₁ sub₁ ih =>
    cases o₂ with
    | leaf lo hi d =>
      exact ⟨by simp [extractAccCollision], hv₁.2.1.trans (hroot.trans hv₂.symm)⟩
    | stepLeft w₂ c₂ s₂ d₂ sub₂ =>
      dsimp only [extractAccCollision, AccOpen.root] at hroot ⊢
      refine ⟨fun h => ?_, hv₁.2.1.trans (hroot.trans hv₂.2.1.symm)⟩
      cases h
      exact not_lt_of_ge hv₁.1 hv₂.1
    | stepRight w₂ s₂ c₂ d₂ sub₂ =>
      dsimp only [extractAccCollision]
      by_cases hne : AccInput.node w₁ s₁ c₁ ≠ .node w₂ s₂ c₂
      · rw [ite_eq_left hne]
        exact ⟨hne, hv₁.2.1.trans (hroot.trans hv₂.2.1.symm)⟩
      · rw [ite_eq_right hne]
        push Not at hne
        cases hne
        exact ih hv₁.2.2.2 hv₂.2.2.2 (hv₁.2.2.1.trans hv₂.2.2.1.symm) hmem hnon

/-! ### Pure Trace, Evaluation, and Verification -/

/-- Fold authentication steps upward from an existing opening `cur`, checking order guards. -/
@[expose] def traceStepsAux {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    AccOpen Elem Out → List (AccStep Elem Out) → Option (AccOpen Elem Out)
  | cur, [] => some cur
  | cur, .goLeft w sib :: rest =>
    if x < w then
      traceStepsAux a H x (.stepLeft w cur.root sib (H (a, .node w cur.root sib)) cur) rest
    else none
  | cur, .goRight w sib :: rest =>
    if w ≤ x then
      traceStepsAux a H x (.stepRight w sib cur.root (H (a, .node w sib cur.root)) cur) rest
    else none

/-- Trace a full witness `wit` for element `x` against oracle `H` and salt `a`. -/
@[expose] def traceWitness {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) (wit : AccWitness Elem Out) :
    Option (AccOpen Elem Out) :=
  traceStepsAux a H x (.leaf wit.lo wit.hi (H (a, .leaf wit.lo wit.hi))) wit.steps

/-- Soundness invariant of `traceStepsAux`. -/
theorem traceStepsAux_valid {Salt Elem Out : Type} [LinearOrder Elem] {a : Salt}
    {H : Salt × AccInput Elem Out → Out} {x : Elem}
    {steps : List (AccStep Elem Out)} :
    ∀ {cur res : AccOpen Elem Out},
      cur.Valid a H x → traceStepsAux a H x cur steps = some res →
        res.Valid a H x ∧ res.leafLo = cur.leafLo ∧ res.leafHi = cur.leafHi := by
  induction steps with
  | nil =>
    intro cur res hcur hres
    simp only [traceStepsAux, Option.some.injEq] at hres
    subst hres
    exact ⟨hcur, rfl, rfl⟩
  | cons s rest ih =>
    intro cur res hcur hres
    cases s with
    | goLeft w sib =>
      simp only [traceStepsAux] at hres
      by_cases hlt : x < w
      · rw [ite_eq_left hlt] at hres
        exact ih (cur := .stepLeft w cur.root sib (H (a, .node w cur.root sib)) cur)
          ⟨hlt, rfl, rfl, hcur⟩ hres
      · rw [ite_eq_right hlt] at hres
        simp at hres
    | goRight w sib =>
      simp only [traceStepsAux] at hres
      by_cases hle : w ≤ x
      · rw [ite_eq_left hle] at hres
        exact ih (cur := .stepRight w sib cur.root (H (a, .node w sib cur.root)) cur)
          ⟨hle, rfl, rfl, hcur⟩ hres
      · rw [ite_eq_right hle] at hres
        simp at hres

/-- Trace validity for `traceWitness`. -/
theorem traceWitness_valid {Salt Elem Out : Type} [LinearOrder Elem] {a : Salt}
    {H : Salt × AccInput Elem Out → Out} {x : Elem} {wit : AccWitness Elem Out}
    {res : AccOpen Elem Out} (hres : traceWitness a H x wit = some res) :
    res.Valid a H x ∧ res.leafLo = wit.lo ∧ res.leafHi = wit.hi :=
  traceStepsAux_valid (cur := .leaf wit.lo wit.hi (H (a, .leaf wit.lo wit.hi))) rfl hres

/-- Appending steps composes `traceStepsAux`. -/
theorem traceStepsAux_append {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) (cur : AccOpen Elem Out)
    (s₁ s₂ : List (AccStep Elem Out)) :
    traceStepsAux a H x cur (s₁ ++ s₂) =
      (traceStepsAux a H x cur s₁).bind fun o => traceStepsAux a H x o s₂ := by
  induction s₁ generalizing cur with
  | nil => simp [traceStepsAux]
  | cons s rest ih =>
    cases s with
    | goLeft w sib =>
      simp only [List.cons_append, traceStepsAux]
      split_ifs
      · exact ih _
      · rfl
    | goRight w sib =>
      simp only [List.cons_append, traceStepsAux]
      split_ifs
      · exact ih _
      · rfl

/-- Pure evaluation of authentication steps from a leaf digest `h`. -/
@[expose] def evalSteps {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    Out → List (AccStep Elem Out) → Option Out
  | h, [] => some h
  | h, .goLeft w sib :: rest =>
    if x < w then evalSteps a H x (H (a, .node w h sib)) rest else none
  | h, .goRight w sib :: rest =>
    if w ≤ x then evalSteps a H x (H (a, .node w sib h)) rest else none

/-- `evalSteps` matches the root digest of `traceStepsAux`. -/
theorem map_root_traceStepsAux {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) (cur : AccOpen Elem Out)
    (steps : List (AccStep Elem Out)) :
    (traceStepsAux a H x cur steps).map AccOpen.root = evalSteps a H x cur.root steps := by
  induction steps generalizing cur with
  | nil => simp [traceStepsAux, evalSteps]
  | cons s rest ih =>
    cases s with
    | goLeft w sib =>
      simp only [traceStepsAux, evalSteps]
      split_ifs
      · simpa only [AccOpen.root] using ih _
      · rfl
    | goRight w sib =>
      simp only [traceStepsAux, evalSteps]
      split_ifs
      · simpa only [AccOpen.root] using ih _
      · rfl

/-- Pure membership verifier: `wit.lo = x` and the path recomputes `root`. -/
@[expose] def verifyMemPure {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) : Bool :=
  decide (wit.lo = (x : WithBot Elem)) &&
    (evalSteps a H x (H (a, .leaf wit.lo wit.hi)) wit.steps == some root)

/-- Pure non-membership verifier: `wit.lo < x < wit.hi` and the path recomputes `root`. -/
@[expose] def verifyNonMemPure {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) : Bool :=
  decide (wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi) &&
    (evalSteps a H x (H (a, .leaf wit.lo wit.hi)) wit.steps == some root)

/-- Membership verification succeeds iff `traceWitness` yields a valid opening to `root` with
lower endpoint `some x`. -/
theorem verifyMemPure_eq_true_iff {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    {a : Salt} {H : Salt × AccInput Elem Out → Out} {root : Out} {x : Elem}
    {wit : AccWitness Elem Out} :
    verifyMemPure a H root x wit = true ↔
      wit.lo = (x : WithBot Elem) ∧ ∃ o, traceWitness a H x wit = some o ∧ o.root = root := by
  unfold verifyMemPure traceWitness
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hm := map_root_traceStepsAux a H x (.leaf wit.lo wit.hi (H (a, .leaf wit.lo wit.hi)))
    wit.steps
  rw [AccOpen.root] at hm
  rw [← hm]
  simp [Option.map_eq_some_iff]

/-- Non-membership verification succeeds iff `traceWitness` yields a valid opening to `root` whose
leaf interval strictly brackets `x`. -/
theorem verifyNonMemPure_eq_true_iff {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    {a : Salt} {H : Salt × AccInput Elem Out → Out} {root : Out} {x : Elem}
    {wit : AccWitness Elem Out} :
    verifyNonMemPure a H root x wit = true ↔
      (wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi) ∧
        ∃ o, traceWitness a H x wit = some o ∧ o.root = root := by
  unfold verifyNonMemPure traceWitness
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hm := map_root_traceStepsAux a H x (.leaf wit.lo wit.hi (H (a, .leaf wit.lo wit.hi)))
    wit.steps
  rw [AccOpen.root] at hm
  rw [← hm]
  simp [Option.map_eq_some_iff]

/-! ### Balanced Interval-Partition Tree, Honest Witnesses, and Completeness -/

/-- Structural skeleton of an interval-partition hash tree. -/
inductive AccTree (Elem : Type) : Type
  /-- Interval leaf covering `(lo, hi)`. -/
  | leaf (lo : WithBot Elem) (hi : WithTop Elem)
  /-- Internal split node separating `< split` (left) and `>= split` (right). -/
  | branch (split : Elem) (left right : AccTree Elem)

/-- Number of oracle queries needed to evaluate an `AccTree`. -/
@[expose] def AccTree.size {Elem : Type} : AccTree Elem → ℕ
  | .leaf _ _ => 1
  | .branch _ L R => L.size + R.size + 1

/-- Build a balanced interval-partition tree over `(lo, hi)` from a sorted list `es`. -/
def buildAccTree {Elem : Type} (lo : WithBot Elem) (hi : WithTop Elem) (es : List Elem) :
    AccTree Elem :=
  if h : es = [] then
    .leaf lo hi
  else
    let m := es.length / 2
    have hm : m < es.length := Nat.div_lt_self (List.length_pos_of_ne_nil h) (by decide)
    have hL : (es.take m).length < es.length := by
      rw [List.length_take]
      omega
    have hR : (es.drop (m + 1)).length < es.length := by
      rw [List.length_drop]
      omega
    .branch es[m] (buildAccTree lo (es[m] : WithTop Elem) (es.take m))
      (buildAccTree (es[m] : WithBot Elem) hi (es.drop (m + 1)))
termination_by es.length

/-- Unfolding lemma for `buildAccTree` on the empty list. -/
@[simp] theorem buildAccTree_nil {Elem : Type} (lo : WithBot Elem) (hi : WithTop Elem) :
    buildAccTree lo hi [] = .leaf lo hi := by
  rw [buildAccTree]
  simp

/-- Unfolding lemma for `buildAccTree` on a nonempty list. -/
theorem buildAccTree_ne_nil {Elem : Type} (lo : WithBot Elem) (hi : WithTop Elem)
    {es : List Elem} (h : es ≠ []) :
    let m := es.length / 2
    have hm : m < es.length := Nat.div_lt_self (List.length_pos_of_ne_nil h) (by decide)
    buildAccTree lo hi es =
      .branch es[m] (buildAccTree lo (es[m] : WithTop Elem) (es.take m))
        (buildAccTree (es[m] : WithBot Elem) hi (es.drop (m + 1))) := by
  dsimp only
  rw [buildAccTree]
  simp [h]

private theorem split_at_mid {Elem : Type} {es : List Elem} (h : es ≠ []) :
    let m := es.length / 2
    have hm : m < es.length := Nat.div_lt_self (List.length_pos_of_ne_nil h) (by decide)
    es = es.take m ++ es[m] :: es.drop (m + 1) ∧
      (es.take m).length < es.length ∧ (es.drop (m + 1)).length < es.length ∧
      (es.take m).length + (es.drop (m + 1)).length + 1 = es.length := by
  dsimp only
  have hm : es.length / 2 < es.length :=
    Nat.div_lt_self (List.length_pos_of_ne_nil h) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.cons_getElem_drop_succ (h := hm), List.take_append_drop]
  · rw [List.length_take]
    omega
  · rw [List.length_drop]
    omega
  · rw [List.length_take, List.length_drop]
    omega

/-- Evaluate the hash digest at the root of an `AccTree`. -/
@[expose] def evalTree {Salt Elem Out : Type} (a : Salt) (H : Salt × AccInput Elem Out → Out) :
    AccTree Elem → Out
  | .leaf lo hi => H (a, .leaf lo hi)
  | .branch w L R => H (a, .node w (evalTree a H L) (evalTree a H R))

/-- Accumulator root digest of a finite set `S` under salt `a` and oracle `H`. -/
@[expose] def accRoot {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (S : Finset Elem) : Out :=
  evalTree a H (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))

/-- Generate a membership witness for `x` in an `AccTree`. -/
def proveMemTree {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) : AccTree Elem → AccWitness Elem Out
  | .leaf lo hi => ⟨lo, hi, []⟩
  | .branch w L R =>
    if x < w then
      let sub := proveMemTree a H x L
      ⟨sub.lo, sub.hi, sub.steps ++ [.goLeft w (evalTree a H R)]⟩
    else
      let sub := proveMemTree a H x R
      ⟨sub.lo, sub.hi, sub.steps ++ [.goRight w (evalTree a H L)]⟩

/-- Generate a non-membership witness for `x` in an `AccTree`. -/
def proveNonMemTree {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) : AccTree Elem → AccWitness Elem Out
  | .leaf lo hi => ⟨lo, hi, []⟩
  | .branch w L R =>
    if x < w then
      let sub := proveNonMemTree a H x L
      ⟨sub.lo, sub.hi, sub.steps ++ [.goLeft w (evalTree a H R)]⟩
    else
      let sub := proveNonMemTree a H x R
      ⟨sub.lo, sub.hi, sub.steps ++ [.goRight w (evalTree a H L)]⟩

/-- Honest membership witness for `x` in finite set `S`. -/
@[expose] def proveMem {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (S : Finset Elem) (x : Elem) : AccWitness Elem Out :=
  proveMemTree a H x (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))

/-- Honest non-membership witness for `x` in finite set `S`. -/
@[expose] def proveNonMem {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (S : Finset Elem) (x : Elem) : AccWitness Elem Out :=
  proveNonMemTree a H x (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))

/-- Pure opening generator following element `x` through an `AccTree`. -/
@[expose] def openTree {Salt Elem Out : Type} [LinearOrder Elem] (a : Salt)
    (H : Salt × AccInput Elem Out → Out) (x : Elem) : AccTree Elem → AccOpen Elem Out
  | .leaf lo hi => .leaf lo hi (H (a, .leaf lo hi))
  | .branch w L R =>
    if x < w then
      let oL := openTree a H x L
      let hR := evalTree a H R
      .stepLeft w oL.root hR (H (a, .node w oL.root hR)) oL
    else
      let hL := evalTree a H L
      let oR := openTree a H x R
      .stepRight w hL oR.root (H (a, .node w hL oR.root)) oR

/-- Size of `buildAccTree lo hi es` equals `2 * es.length + 1`. -/
theorem size_buildAccTree {Elem : Type} :
    ∀ (n : ℕ) (es : List Elem), es.length ≤ n →
      ∀ (lo : WithBot Elem) (hi : WithTop Elem),
        (buildAccTree lo hi es).size = 2 * es.length + 1
  | _, [], _, lo, hi => by simp [AccTree.size]
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, e :: es, hlen, lo, hi => by
    have hne : e :: es ≠ [] := List.cons_ne_nil e es
    have ⟨_, hL, hR, hsum⟩ := split_at_mid hne
    rw [buildAccTree_ne_nil lo hi hne]
    dsimp only [AccTree.size]
    rw [size_buildAccTree n _ (by omega), size_buildAccTree n _ (by omega)]
    omega

private theorem sorted_split_bounds {Elem : Type} [LinearOrder Elem]
    {L R : List Elem} {w : Elem} (hsort : (L ++ w :: R).Pairwise (· < ·)) :
    L.Pairwise (· < ·) ∧ R.Pairwise (· < ·) ∧
      (∀ y ∈ L, y < w) ∧ (∀ y ∈ R, w < y) := by
  rw [List.pairwise_append, List.pairwise_cons] at hsort
  exact ⟨hsort.1, hsort.2.1.2,
    fun y hy => hsort.2.2 y hy w (List.mem_cons_self),
    hsort.2.1.1⟩

private theorem mem_split_of_lt {Elem : Type} [LinearOrder Elem] {x w : Elem}
    {lo : WithBot Elem} {es L R : List Elem} (heq : es = L ++ w :: R)
    (hWltR : ∀ y ∈ R, w < y) (hx : (x : WithBot Elem) = lo ∨ x ∈ es) (hxw : x < w) :
    (x : WithBot Elem) = lo ∨ x ∈ L := by
  rcases hx with h | hm
  · exact Or.inl h
  · rw [heq, List.mem_append, List.mem_cons] at hm
    rcases hm with hL | rfl | hR
    · exact Or.inr hL
    · exact absurd hxw (lt_irrefl _)
    · exact absurd hxw (not_lt_of_gt (hWltR x hR))

private theorem mem_split_of_not_lt {Elem : Type} [LinearOrder Elem] {x w : Elem}
    {lo : WithBot Elem} {es L R : List Elem} (heq : es = L ++ w :: R)
    (hLltW : ∀ y ∈ L, y < w) (hloW : lo < (w : WithBot Elem))
    (hx : (x : WithBot Elem) = lo ∨ x ∈ es) (hxw : ¬ x < w) :
    (x : WithBot Elem) = (w : WithBot Elem) ∨ x ∈ R := by
  rcases hx with h | hm
  · exact absurd (WithBot.coe_lt_coe.mp (h.symm ▸ hloW)) hxw
  · rw [heq, List.mem_append, List.mem_cons] at hm
    rcases hm with hL | rfl | hR
    · exact absurd (hLltW x hL) hxw
    · exact Or.inl rfl
    · exact Or.inr hR

private theorem proveMemTree_spec {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (n : ℕ) (es : List Elem), es.length ≤ n →
      ∀ (lo : WithBot Elem) (hi : WithTop Elem),
        es.Pairwise (· < ·) → (∀ y ∈ es, lo < (y : WithBot Elem)) →
        ((x : WithBot Elem) = lo ∨ x ∈ es) →
        let t := buildAccTree lo hi es
        let wit := proveMemTree a H x t
        wit.lo = (x : WithBot Elem) ∧
          (∃ o, traceWitness a H x wit = some o ∧ o.root = evalTree a H t) ∧
          wit.steps.length ≤ es.length
  | _, [], _, lo, hi, _, _, hx => by
    simp only [List.not_mem_nil, or_false] at hx
    exact ⟨by simp [proveMemTree, hx],
      ⟨.leaf lo hi (H (a, .leaf lo hi)), by simp [traceWitness, traceStepsAux, proveMemTree],
        by simp [evalTree, AccOpen.root]⟩, by simp [proveMemTree]⟩
  | 0, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, e :: es, hlen, lo, hi, hsort, hloB, hx => by
    have hne : e :: es ≠ [] := List.cons_ne_nil e es
    have ⟨heq, hLlt, hRlt, _⟩ := split_at_mid hne
    set m := (e :: es).length / 2
    set L := (e :: es).take m
    set R := (e :: es).drop (m + 1)
    set w := (e :: es)[m]'(Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by decide))
    obtain ⟨hLs, hRs, hLltW, hWltR⟩ := sorted_split_bounds (heq ▸ hsort)
    have hmemW : w ∈ e :: es := by simp [heq]
    have hloW : lo < (w : WithBot Elem) := hloB w hmemW
    rw [buildAccTree_ne_nil lo hi hne]
    dsimp only [proveMemTree]
    by_cases hxw : x < w
    · have hxL := mem_split_of_lt heq hWltR hx hxw
      have hloL : ∀ y ∈ L, lo < (y : WithBot Elem) := fun y hy => hloB y (by simp [heq, hy])
      obtain ⟨hlo, ⟨o, ho, hroot⟩, hdepth⟩ :=
        proveMemTree_spec a H x n L (by omega) lo (w : WithTop Elem) hLs hloL hxL
      rw [ite_eq_left hxw]
      refine ⟨hlo, ⟨.stepLeft w o.root (evalTree a H (buildAccTree (w : WithBot Elem) hi R)) _ o,
        ?_, rfl⟩, ?_⟩
      · unfold traceWitness at ho ⊢
        rw [traceStepsAux_append, ho, Option.bind_some, traceStepsAux, ite_eq_left hxw,
          traceStepsAux, hroot]
      · simp only [List.length_append, List.length_singleton]
        change (proveMemTree a H x (buildAccTree lo (w : WithTop Elem) L)).steps.length + 1 ≤
          (e :: es).length
        omega
    · have hxR := mem_split_of_not_lt heq hLltW hloW hx hxw
      obtain ⟨hlo, ⟨o, ho, hroot⟩, hdepth⟩ :=
        proveMemTree_spec a H x n R (by omega) (w : WithBot Elem) hi hRs
          (fun y hy => WithBot.coe_lt_coe.mpr (hWltR y hy)) hxR
      rw [ite_eq_right hxw]
      refine ⟨hlo, ⟨.stepRight w (evalTree a H (buildAccTree lo (w : WithBot Elem) L)) o.root _ o,
        ?_, rfl⟩, ?_⟩
      · unfold traceWitness at ho ⊢
        rw [traceStepsAux_append, ho, Option.bind_some, traceStepsAux, ite_eq_left (not_lt.mp hxw),
          traceStepsAux, hroot]
        rfl
      · simp only [List.length_append, List.length_singleton]
        change (proveMemTree a H x (buildAccTree (w : WithBot Elem) hi R)).steps.length + 1 ≤
          (e :: es).length
        omega

private theorem proveNonMemTree_spec {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (n : ℕ) (es : List Elem), es.length ≤ n →
      ∀ (lo : WithBot Elem) (hi : WithTop Elem),
        es.Pairwise (· < ·) → lo < (x : WithBot Elem) → (x : WithTop Elem) < hi → x ∉ es →
        let t := buildAccTree lo hi es
        let wit := proveNonMemTree a H x t
        (wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi) ∧
          (∃ o, traceWitness a H x wit = some o ∧ o.root = evalTree a H t) ∧
          wit.steps.length ≤ es.length
  | _, [], _, lo, hi, _, hlo, hhi, _ =>
    ⟨by simp [proveNonMemTree, hlo, hhi],
      ⟨.leaf lo hi (H (a, .leaf lo hi)), by simp [traceWitness, traceStepsAux, proveNonMemTree],
        by simp [evalTree, AccOpen.root]⟩, by simp [proveNonMemTree]⟩
  | 0, _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | n + 1, e :: es, hlen, lo, hi, hsort, hlo, hhi, hnot => by
    have hne : e :: es ≠ [] := List.cons_ne_nil e es
    have ⟨heq, hLlt, hRlt, _⟩ := split_at_mid hne
    set m := (e :: es).length / 2
    set L := (e :: es).take m
    set R := (e :: es).drop (m + 1)
    set w := (e :: es)[m]'(Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by decide))
    obtain ⟨hLs, hRs, _, _⟩ := sorted_split_bounds (heq ▸ hsort)
    have hnotL : x ∉ L := fun hm => hnot (by simp [heq, hm])
    have hnotR : x ∉ R := fun hm => hnot (by simp [heq, hm])
    have hneW : x ≠ w := fun h => hnot (by simp [heq, h])
    rw [buildAccTree_ne_nil lo hi hne]
    dsimp only [proveNonMemTree]
    by_cases hxw : x < w
    · have ih := proveNonMemTree_spec a H x n L (by omega) lo (w : WithTop Elem) hLs
        hlo (WithTop.coe_lt_coe.mpr hxw) hnotL
      obtain ⟨hbr, ⟨o, ho, hroot⟩, hdepth⟩ := ih
      rw [ite_eq_left hxw]
      refine ⟨hbr, ⟨.stepLeft w o.root (evalTree a H (buildAccTree (w : WithBot Elem) hi R)) _ o,
        ?_, rfl⟩, ?_⟩
      · unfold traceWitness at ho ⊢
        rw [traceStepsAux_append, ho, Option.bind_some, traceStepsAux, ite_eq_left hxw,
          traceStepsAux, hroot]
      · simp only [List.length_append, List.length_singleton]
        change (proveNonMemTree a H x (buildAccTree lo (w : WithTop Elem) L)).steps.length + 1 ≤
          (e :: es).length
        omega
    · have hwx : w < x := lt_of_le_of_ne (not_lt.mp hxw) hneW.symm
      have ih := proveNonMemTree_spec a H x n R (by omega) (w : WithBot Elem) hi hRs
        (WithBot.coe_lt_coe.mpr hwx) hhi hnotR
      obtain ⟨hbr, ⟨o, ho, hroot⟩, hdepth⟩ := ih
      rw [ite_eq_right hxw]
      refine ⟨hbr, ⟨.stepRight w (evalTree a H (buildAccTree lo (w : WithTop Elem) L)) o.root _ o,
        ?_, rfl⟩, ?_⟩
      · unfold traceWitness at ho ⊢
        rw [traceStepsAux_append, ho, Option.bind_some, traceStepsAux, ite_eq_left (not_lt.mp hxw),
          traceStepsAux, hroot]
      · simp only [List.length_append, List.length_singleton]
        change (proveNonMemTree a H x (buildAccTree (w : WithBot Elem) hi R)).steps.length + 1 ≤
          (e :: es).length
        omega

private theorem pairwise_lt_sort {Elem : Type} [LinearOrder Elem] (S : Finset Elem) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

/-- **Membership Completeness.** Honest membership proofs verify against `accRoot a H S`. -/
theorem verifyMemPure_proveMem {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) {S : Finset Elem} {x : Elem} (hx : x ∈ S) :
    verifyMemPure a H (accRoot a H S) x (proveMem a H S x) = true := by
  have hspec := proveMemTree_spec a H x (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl ⊥ ⊤
    (pairwise_lt_sort S) (fun _ _ => WithBot.bot_lt_coe _)
    (Or.inr ((Finset.mem_sort (· ≤ ·)).mpr hx))
  exact verifyMemPure_eq_true_iff.mpr ⟨hspec.1, hspec.2.1⟩

/-- **Membership Witness Length Bound.** Honest membership witnesses have length `<= S.card`. -/
theorem steps_length_proveMem_le {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) {S : Finset Elem} {x : Elem} (hx : x ∈ S) :
    (proveMem a H S x).steps.length ≤ S.card := by
  have hspec := proveMemTree_spec a H x (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl ⊥ ⊤
    (pairwise_lt_sort S) (fun _ _ => WithBot.bot_lt_coe _)
    (Or.inr ((Finset.mem_sort (· ≤ ·)).mpr hx))
  simpa only [proveMem, Finset.length_sort] using hspec.2.2

/-- **Non-Membership Completeness.** Honest non-membership proofs verify against `accRoot a H S`. -/
theorem verifyNonMemPure_proveNonMem {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) {S : Finset Elem} {x : Elem} (hx : x ∉ S) :
    verifyNonMemPure a H (accRoot a H S) x (proveNonMem a H S x) = true := by
  have hspec := proveNonMemTree_spec a H x (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl ⊥ ⊤
    (pairwise_lt_sort S) (WithBot.bot_lt_coe x) (WithTop.coe_lt_top x)
    (fun hm => hx ((Finset.mem_sort (· ≤ ·)).mp hm))
  exact verifyNonMemPure_eq_true_iff.mpr ⟨hspec.1, hspec.2.1⟩

/-- **Non-Membership Witness Length Bound.** Honest non-membership witnesses have length
`<= S.card`. -/
theorem steps_length_proveNonMem_le {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) {S : Finset Elem} {x : Elem} (hx : x ∉ S) :
    (proveNonMem a H S x).steps.length ≤ S.card := by
  have hspec := proveNonMemTree_spec a H x (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl ⊥ ⊤
    (pairwise_lt_sort S) (WithBot.bot_lt_coe x) (WithTop.coe_lt_top x)
    (fun hm => hx ((Finset.mem_sort (· ≤ ·)).mp hm))
  simpa only [proveNonMem, Finset.length_sort] using hspec.2.2

private theorem openTree_valid_root {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (t : AccTree Elem), (openTree a H x t).Valid a H x ∧ (openTree a H x t).root = evalTree a H t
  | .leaf _ _ => ⟨rfl, rfl⟩
  | .branch w L R => by
    have ⟨hvL, hrL⟩ := openTree_valid_root a H x L
    have ⟨hvR, hrR⟩ := openTree_valid_root a H x R
    dsimp only [openTree]
    split_ifs with hxw
    · exact ⟨⟨hxw, rfl, rfl, hvL⟩, by rw [AccOpen.root, evalTree, hrL]⟩
    · exact ⟨⟨not_lt.mp hxw, rfl, rfl, hvR⟩, by rw [AccOpen.root, evalTree, hrR]⟩

private theorem openTree_leafLo_mem {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (n : ℕ) (es : List Elem), es.length ≤ n →
      ∀ (lo : WithBot Elem) (hi : WithTop Elem),
        es.Pairwise (· < ·) → (∀ y ∈ es, lo < (y : WithBot Elem)) →
        ((x : WithBot Elem) = lo ∨ x ∈ es) →
        (openTree a H x (buildAccTree lo hi es)).leafLo = (x : WithBot Elem)
  | _, [], _, _, _, _, _, hx => by
    simp only [List.not_mem_nil, or_false] at hx
    simp [openTree, AccOpen.leafLo, hx]
  | 0, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, e :: es, hlen, lo, hi, hsort, hloB, hx => by
    have hne : e :: es ≠ [] := List.cons_ne_nil e es
    have ⟨heq, hLlt, hRlt, _⟩ := split_at_mid hne
    set m := (e :: es).length / 2
    set L := (e :: es).take m
    set R := (e :: es).drop (m + 1)
    set w := (e :: es)[m]'(Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by decide))
    obtain ⟨hLs, hRs, hLltW, hWltR⟩ := sorted_split_bounds (heq ▸ hsort)
    have hloW : lo < (w : WithBot Elem) := hloB w (by simp [heq])
    rw [buildAccTree_ne_nil lo hi hne]
    dsimp only [openTree]
    by_cases hxw : x < w
    · rw [ite_eq_left hxw]
      exact openTree_leafLo_mem a H x n L (by omega) lo (w : WithTop Elem) hLs
        (fun y hy => hloB y (by simp [heq, hy])) (mem_split_of_lt heq hWltR hx hxw)
    · rw [ite_eq_right hxw]
      exact openTree_leafLo_mem a H x n R (by omega) (w : WithBot Elem) hi hRs
        (fun y hy => WithBot.coe_lt_coe.mpr (hWltR y hy))
        (mem_split_of_not_lt heq hLltW hloW hx hxw)

private theorem openTree_leafLo_nonMem {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (n : ℕ) (es : List Elem), es.length ≤ n →
      ∀ (lo : WithBot Elem) (hi : WithTop Elem),
        es.Pairwise (· < ·) → lo < (x : WithBot Elem) → x ∉ es →
        (openTree a H x (buildAccTree lo hi es)).leafLo < (x : WithBot Elem)
  | _, [], _, _, _, _, hlo, _ => by simp [openTree, AccOpen.leafLo, hlo]
  | 0, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, e :: es, hlen, lo, hi, hsort, hlo, hnot => by
    have hne : e :: es ≠ [] := List.cons_ne_nil e es
    have ⟨heq, hLlt, hRlt, _⟩ := split_at_mid hne
    set m := (e :: es).length / 2
    set L := (e :: es).take m
    set R := (e :: es).drop (m + 1)
    set w := (e :: es)[m]'(Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by decide))
    obtain ⟨hLs, hRs, _, _⟩ := sorted_split_bounds (heq ▸ hsort)
    rw [buildAccTree_ne_nil lo hi hne]
    dsimp only [openTree]
    by_cases hxw : x < w
    · rw [ite_eq_left hxw]
      exact openTree_leafLo_nonMem a H x n L (by omega) lo (w : WithTop Elem) hLs hlo
        (fun hm => hnot (by simp [heq, hm]))
    · rw [ite_eq_right hxw]
      have hwx : w < x := lt_of_le_of_ne (not_lt.mp hxw) (fun h => hnot (by simp [heq, h]))
      exact openTree_leafLo_nonMem a H x n R (by omega) (w : WithBot Elem) hi hRs
        (WithBot.coe_lt_coe.mpr hwx) (fun hm => hnot (by simp [heq, hm]))

/-- Specification of `openTree` on `buildAccTree bot top (S.sort)` for `x in S`. -/
theorem openTree_mem_spec {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) {S : Finset Elem} {x : Elem} (hx : x ∈ S) :
    let o := openTree a H x (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))
    o.Valid a H x ∧ o.root = accRoot a H S ∧ o.leafLo = (x : WithBot Elem) := by
  have ⟨hv, hr⟩ := openTree_valid_root a H x (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))
  have hlo := openTree_leafLo_mem a H x (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl ⊥ ⊤
    (pairwise_lt_sort S) (fun _ _ => WithBot.bot_lt_coe _)
    (Or.inr ((Finset.mem_sort (· ≤ ·)).mpr hx))
  exact ⟨hv, hr, hlo⟩

/-- Specification of `openTree` on `buildAccTree bot top (S.sort)` for `x not in S`. -/
theorem openTree_nonMem_spec {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) {S : Finset Elem} {x : Elem} (hx : x ∉ S) :
    let o := openTree a H x (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))
    o.Valid a H x ∧ o.root = accRoot a H S ∧ o.leafLo < (x : WithBot Elem) := by
  have ⟨hv, hr⟩ := openTree_valid_root a H x (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))
  have hlo := openTree_leafLo_nonMem a H x (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl ⊥ ⊤
    (pairwise_lt_sort S) (WithBot.bot_lt_coe x) (fun hm => hx ((Finset.mem_sort (· ≤ ·)).mp hm))
  exact ⟨hv, hr, hlo⟩

end Cslib.Crypto.AIROM.SaltedAccumulator
