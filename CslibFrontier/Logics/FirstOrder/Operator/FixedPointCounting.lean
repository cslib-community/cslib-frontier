/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Operator.InflationaryFixedPoint
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Order

/-!
# Fixed-point logic with counting

Fixed-point logic with counting (FPC, also IFP + C) extends first-order logic by inflationary fixed
points and by counting. To speak about cardinalities, a formula over a finite relational structure
`M` is evaluated on the disjoint union of `M` and the numbers `0, …, |M|` with their order. The
counting operator says that at least `i` elements of `M` satisfy a formula, where `i` is a variable
whose value is a number. So one sentence can compare two definable sets of any size: every number
`i` is a lower bound for the size of the first set exactly when it is one for the second. The first
example at the end of the file checks this sentence. The second one defines reachability by a fixed
point.

The syntax is `Operator.Formula` with two kinds of operators, and the fixed points are those of
`IFP.interpretation`.

## Conventions

* There is one sort of variables. It ranges over `Dom M n`, the disjoint union of `M` and
  `0, …, n`. For `n = |M|` this is the universe in the definitions of Grädel and Otto
  [GradelOtto1993], Section 2.1, and of Anderson and Dawar [AndersonDawar2017] (Section 2.1, p. 4 of
  arXiv:1401.1125). Both sources give every variable a sort, and they count with a term `#x φ`, the
  number of elements that satisfy `φ`. Grädel and Otto call the definition with terms and the one
  with the quantifier "at least `i`" equivalent. Their fixed points have some places for elements
  and some for numbers, and they have constants for the first and the last number.
* In the version of Dawar [Dawar2015], Section 2, the number variables range over `ℕ`, and a term
  bounds each number quantifier.
* That one of these logics with two sorts defines the same classes of finite structures as the logic
  of this file is not proved here.
* Every quantifier and every fixed point ranges over elements and numbers. For example,
  `∃ x y, x ≠ y` holds on a structure with one element, which has the numbers `0` and `1`. Since
  `x ≤ x` holds exactly for numbers, a formula can restrict a variable to either sort.
* An input relation holds only between elements, and `≤` holds only between numbers. There is no
  order on the elements.

## Main definitions

* `Cslib.Logic.FO.FPC.Dom`, `Cslib.Logic.FO.FPC.language`: the disjoint union of the elements and
  the numbers, and its vocabulary.
* `Cslib.Logic.FO.FPC.Formula`, `Cslib.Logic.FO.FPC.interpretation`: syntax and semantics of the
  fixed-point and counting operators.
* `Cslib.Logic.FO.FPC.Holds`: truth of a formula whose free variables are elements.

## References

* [E. Grädel, M. Otto, *Inductive definability with counting on finite
  structures*][GradelOtto1993], Section 2.1.
* [M. Anderson, A. Dawar, *On Symmetric Circuits and Fixed-Point Logics*][AndersonDawar2017],
  Section 2.
* [A. Dawar, *The nature and power of fixed-point logic with counting*][Dawar2015], Section 2.
-/

public section

universe u v w z

open FirstOrder Language Structure

namespace Cslib.Logic.FO.FPC

/-- The operators of fixed-point logic with counting. -/
inductive Op
  /-- The inflationary fixed point of an `m`-ary relation. -/
  | ifp (m : ℕ)
  /-- The counting quantifier "at least `i` elements `x` satisfy `φ x`", for a number `i`. -/
  | atLeast

/-- A fixed point binds an `m`-ary relation and `m` variables. The counting operator binds one
variable and is applied to one term, the number. -/
abbrev shape : Op → Operator.Shape
  | .ifp m => LFP.shape m
  | .atLeast => ⟨1, 1, fun _ => ⟨[], 1⟩⟩

/-- The disjoint union of the elements of `M` and the numbers `0, …, n`. Quantifiers of FPC range
over all of it. -/
inductive Dom (M : Type z) (n : ℕ) : Type z
  /-- An element of the structure. -/
  | elt (a : M)
  /-- A number between `0` and `n`. -/
  | num (i : Fin (n + 1))

/-- The vocabulary `L` with one more binary symbol, the order of the numbers. -/
abbrev language (L : Language.{u, v}) : Language.{u, v} :=
  L.sum Language.order

/-- Formulas of fixed-point logic with counting, with relation variables of arities `Γ` and free
variables in `α`. -/
abbrev Formula (L : Language.{u, v}) (Γ : List ℕ) (α : Type w) :=
  Operator.Formula (language L) shape Γ α

/-- A relation of `L` holds only between elements, and `≤` holds only between numbers. -/
instance {L : Language.{u, v}} [L.IsRelational] {M : Type z} [L.Structure M] {n : ℕ} :
    (language L).Structure (Dom M n) where
  funMap f := isEmptyElim f
  RelMap {l} R xs := match l, R, xs with
    | _, .inl R, xs => ∃ ys, xs = Dom.elt ∘ ys ∧ RelMap R ys
    | _, .inr .le, xs => ∃ i j, xs 0 = .num i ∧ xs 1 = .num j ∧ i ≤ j

/-- Semantics of the operators over the elements of `M` and the numbers `0, …, n`. The counting
operator is true at `x` when `x` is a number `i` and at least `i` elements satisfy the body. -/
@[expose] def interpretation (M : Type z) (n : ℕ) : Operator.Interpretation shape (Dom M n)
  | .ifp m, F, xs => IFP.interpretation m F xs
  | .atLeast, F, xs => ∃ i : Fin (n + 1), xs 0 = .num i ∧
      ((i : ℕ) : ℕ∞) ≤ {a : M | F (0 : Fin 1) ScopedEnv.empty fun _ => .elt a}.encard

/-- The formula `φ` of fixed-point logic with counting holds in `M` when its free variables are the
elements `v`. The numbers are `0, …, |M|`.

For finite `M` these are the numbers of Grädel and Otto and of Anderson and Dawar. On an infinite
structure `Nat.card M = 0`, so `0` is the only number, and the value has no meaning in the
cited papers. -/
@[expose] def Holds {L : Language.{u, v}} [L.IsRelational] {α : Type w} (φ : Formula L [] α)
    {M : Type z} [L.Structure M] (v : α → M) : Prop :=
  φ.Realize (interpretation M (Nat.card M)) ScopedEnv.empty (Dom.elt ∘ v)

/-! ### Example: two sets of the same size -/

/-- At least `i` elements satisfy `R`, for the free variable `i`. -/
private def countAtLeast {L : Language.{u, v}} (R : L.Relations 1) : Formula L [] (Option Empty) :=
  .op .atLeast (fun _ => .ofFO (rel₁ (LHom.sumInl.onRelation R) (.inr (0 : Fin 1)))) fun _ =>
    .var none

/-- For every `i`, at least `i` elements satisfy `P` exactly when at least `i` elements satisfy
`Q`. -/
private def sameSize {L : Language.{u, v}} (P Q : L.Relations 1) : Formula L [] Empty :=
  .all (.conj (.disj (.neg (countAtLeast P)) (countAtLeast Q))
    (.disj (.neg (countAtLeast Q)) (countAtLeast P)))

example {L : Language.{u, v}} [L.IsRelational] {M : Type z} [L.Structure M] [Finite M]
    (P Q : L.Relations 1) : Holds (sameSize P Q) (Empty.elim : Empty → M) ↔
      {a : M | RelMap P ![a]}.ncard = {a : M | RelMap Q ![a]}.ncard := by
  have hcount (R : L.Relations 1) (v : Option Empty → Dom M (Nat.card M)) :
      (countAtLeast R).Realize (interpretation M _) ScopedEnv.empty v ↔
        ∃ i, v none = .num i ∧ i ≤ {a : M | RelMap R ![a]}.ncard := by
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [← Nat.cast_le (α := ℕ∞), (Set.toFinite _).cast_ncard_eq]
    refine iff_of_eq (congrArg (_ ≤ Set.encard ·) (Set.ext fun a => (realize_rel₁ _ _ _).trans ?_))
    refine ⟨fun ⟨ys, h, hys⟩ => ?_, fun h => ⟨![a], funext (Fin.forall_fin_one.2 rfl), h⟩⟩
    rwa [Set.mem_ofPred_eq, show ![a] = ys from
      funext (Fin.forall_fin_one.2 (Dom.elt.inj (congrFun h 0)))]
  simp only [Holds, sameSize, Operator.Formula.realize_all, Operator.Formula.realize_conj,
    Operator.Formula.realize_disj, Operator.Formula.realize_neg, hcount, Option.elim_none]
  refine ⟨fun h => ?_, fun h x => h ▸ ⟨em' _, em' _⟩⟩
  have hle (s : Set M) : s.ncard < Nat.card M + 1 := Nat.lt_succ_of_le (Set.ncard_le_card s)
  have hP := (h (.num ⟨_, hle {a | RelMap P ![a]}⟩)).1
  have hQ := (h (.num ⟨_, hle {a | RelMap Q ![a]}⟩)).2
  simp only [Dom.num.injEq, exists_eq_left', le_refl, not_true_eq_false, false_or] at hP hQ
  exact le_antisymm hP hQ

/-! ### Example: reachability -/

/-- "`y` is in the least set that contains `x` and all `E`-successors of its members", for the free
variables `x = 0` and `y = 1`. -/
private def reachable {L : Language.{u, v}} (E : L.Relations 2) : Formula L [] (Fin 2) :=
  .op (.ifp 1) (fun _ => .disj (.ofFO (Term.equal (.var (.inr (0 : Fin 1))) (.var (.inl 0))))
    (.ex (.conj (.rel .here fun _ => .var none)
      (.ofFO (rel₂ (LHom.sumInl.onRelation E) none (some (.inr (0 : Fin 1))))))))
    fun _ => .var 1

example {L : Language.{u, v}} [L.IsRelational] {M : Type z} [L.Structure M] (E : L.Relations 2)
    (a b : M) : Holds (reachable E) ![a, b] ↔
      Relation.ReflTransGen (fun c d => RelMap E ![c, d]) a b := by
  let F (R : Set (Fin 1 → Dom M (Nat.card M))) : Set (Fin 1 → Dom M (Nat.card M)) :=
    {ys | ys 0 = .elt a ∨ ∃ x, (fun _ => x) ∈ R ∧ ∃ c d, x = .elt c ∧ ys 0 = .elt d ∧
      RelMap E ![c, d]}
  have hF (b : M) : Holds (reachable E) ![a, b] ↔ (fun _ => .elt b) ∈ IFP.ifpVal F := by
    refine iff_of_eq (congrArg (fun G => _ ∈ IFP.ifpVal G) (funext fun R => Set.ext fun ys => ?_))
    refine (Operator.Formula.realize_disj ..).trans <| or_congr Iff.rfl <|
      (Operator.Formula.realize_ex ..).trans <| exists_congr fun x =>
        (Operator.Formula.realize_conj ..).trans <| and_congr_right fun _ => ?_
    refine (realize_rel₂ ..).trans ⟨fun ⟨zs, h, hE⟩ => ?_, fun ⟨c, d, hc, hd, hE⟩ => ?_⟩
    · refine ⟨zs 0, zs 1, congrFun h 0, congrFun h 1, ?_⟩
      rwa [show ![zs 0, zs 1] = zs from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
    · exact ⟨![c, d], funext (Fin.forall_fin_two.2 ⟨hc, hd⟩), hE⟩
  refine (hF b).trans <| IFP.mem_ifpVal.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨t, ht⟩
    induction t generalizing b with
    | zero => exact ht.elim
    | succ t ih =>
      rw [IFP.stage_succ] at ht
      obtain ht | ht | ⟨_, hx, c, d, rfl, hd, hE⟩ := ht
      · exact ih b ht
      · exact Dom.elt.inj ht ▸ .refl
      · exact Dom.elt.inj hd ▸ (ih c hx).tail hE
  · induction h with
    | refl => exact ⟨1, (IFP.stage_one F).ge (.inl rfl)⟩
    | tail _ hE ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, (IFP.stage_succ F t).ge (.inr (.inr ⟨_, ht, _, _, rfl, rfl, hE⟩))⟩

end Cslib.Logic.FO.FPC
