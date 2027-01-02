/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.Basic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Basic
import CslibFrontier.Logics.FirstOrder.QuantifierFree
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Tactic.FinCases

/-!
# Cook's Universal Theory `PV₁`, Cobham Combinators, and Axiomatized `BASIC` Reduct

This module formalizes Cook's polynomial-time function vocabulary `PVFunc` (and oracle-relativized
`PVFuncRel O`), the first-order language `pvLang` (`pvRelLang O`), Cobham limited-recursion
combinators (`pvSuccF`, `pvLenF`, `pvShiftRF`, `pvRevBitsF`, `pvAddRevF`, `pvAddF`, `pvMulF`) with
standard `ℕ` soundness, the explicit language embedding `ls2ToPVRelLHom : ls2Lang →ᴸ pvRelLang O`,
the purely universal theory `pv1RelTheory O` / `pv1Theory`, its standard `ℕ` model
`nat_models_pv1RelTheory` / `nat_models_pv1Theory`, and the `L_{S_2}` reduct projection
`pv1Rel_models_basicTheory` together with core `PV₁(O)` model lemmas.

Two explicit scope qualifications apply:
* `(ls2ToPVRelLHom O).onSentence '' basicTheory` is included directly among the axioms of
  `pv1RelTheory O` (and `pv1BaseAxiom O` has no standalone axioms for `smash` or `≤`), so
  `pv1Rel_models_basicTheory` is a direct axiom-membership projection; deriving Buss's 32 `BASIC`
  axioms solely from Cobham's defining equations and open-`PIND` as in Buss (1986) §6.1
  (printed p. 105 / PDF p. 111) remains open.
* `PVFuncRel O` and `pv1RelTheory O` adjoin unbounded function oracles `O : ℕ → Type` with no
  `{0, 1}`-range or polynomial output-length bounding axioms (and `nat_models_pv1RelTheory`
  quantifies over arbitrary `oInterp`), so the polynomial-time / polynomial-growth correspondence
  with Jeřábek's `PV₁(α)` (Jeřábek 2007, §1, p. 4) holds for empty `O` (`PVFunc` / `pv1Theory`) or
  polynomially length-bounded oracle interpretations.

## Main definitions

* `PVFuncRel`, `PVFunc`, `PVRel`, `pvRelLang`, `pvLang`, `natLimRecAux`, `natEvalPV`,
  `natPVRelStructure`, `natPVStructure`: Cobham's poly-time function symbols (with unbounded
  function oracles `O`), `PV` language, and standard `ℕ` model.
* `pvSuccF`, `pvLenF`, `pvShiftRF`, `pvRevBitsF`, `pvAddRevF`, `pvAddF`, `pvMulF`,
  `ls2ToPVRelLHom`, `ls2ToPVLHom`: Cobham combinators and embedding of `L_{S_2}` into `L_{PV}(O)`.
* `pindWitStepF`, `pindWitF`, `pv1BaseAxiom`, `pv1ProjAxiom`, `pv1CompAxiom`,
  `pv1LimRecZeroAxiom`, `pv1LimRecS0Axiom`, `pv1LimRecS1Axiom`, `pv1OpenPindAxiom`,
  `pv1RelTheory`, `pv1Theory`: purely universal axiomatization of `PV₁(O)` (with unbounded
  function oracles `O` and directly included `BASIC` axioms) and unrelativized `PV₁`.

## Main results

* `natEvalPV_pvSuccF`, `natEvalPV_pvLenF`, `natEvalPV_pvShiftRF`, `natEvalPV_pvAddF`,
  `natEvalPV_pvMulF`, `natEvalPV_pindWitF`: standard `ℕ` soundness of Cobham combinators and
  open-`PIND` witnessing functions.
* `isUniversal_pv1RelTheory`, `nat_models_pv1RelTheory`, `nat_models_pv1Theory`: universality and
  standard `ℕ` soundness of `PV₁(O)` (for arbitrary oracle interpretations `oInterp`) and `PV₁`.
* `pv1Rel_models_basicTheory`: every model of `pv1RelTheory O` models `BASIC` via `ls2ToPVRelLHom`
  (direct axiom-membership projection from the included `basicTheory` axioms).

## References

* [S. A. Cook, *Feasibly Constructive Proofs and the Propositional Calculus*][Cook1975];
  S. R. Buss, *Bounded Arithmetic* (1986), §6.1 (printed pp. 104-106 / PDF pp. 110-112;
  Proposition 1 and §6.2 begin on printed p. 107 / PDF p. 113; deriving `BASIC` solely from
  Cobham's equations and open-`PIND` as on printed p. 105 remains open);
  [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*][Krajicek1995];
  E. Jeřábek, *Approximate Counting in Bounded Arithmetic* (2007), §1 (pp. 3-4; note p. 4 defines
  `PV₁(α)` for `{0, 1}`-valued predicate oracles or polynomially length-bounded function oracles,
  whereas `PVFuncRel O` / `pv1RelTheory O` leave `O` unbounded);
  compare the two-sorted analogue `VPV` in [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (Sept. 3, 2008 draft), §8B (Definitions 8.17-8.18, printed
  pp. 200-201 / PDF pp. 209-210).
* Direct repository dependencies and references:
  * Davide Paglieri, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/FirstOrder/KPTWitnessing/Basic.lean`, commit
    `f197661dc778dafa5ab2855a0bc4eadedcb23d06` (reused read-only for `isUniversal_closeAll`).
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
    `cc40325c6eb885d36fc476337a7fc609326ccc66` (reference for bounded-arithmetic conventions).
-/

namespace Cslib.Logic.BoundedArithmetic.SingleSorted

open FirstOrder Language Cslib.Logic.FO

public section

/-! ### 1. Cook's `PV` Function Vocabulary, Relativization, and Standard `ℕ` Semantics -/

/-- Cobham-Cook polynomial-time function symbols relativized by unbounded function oracles
`O : ℕ → Type` ([Cook1975]; Buss 1986, §6.1; Jeřábek 2007, §1, pp. 3-4). No `{0, 1}`-range or
polynomial output-length bounding axioms are imposed on `O` in `pv1RelTheory O`, so the
polynomial-time / polynomial-growth correspondence with Jeřábek's `PV₁(α)` holds for empty `O`
(`PVFunc`) or polynomially length-bounded oracle interpretations. -/
inductive PVFuncRel (O : ℕ → Type) : ℕ → Type
  | zero : PVFuncRel O 0
  | s0 : PVFuncRel O 1
  | s1 : PVFuncRel O 1
  | half : PVFuncRel O 1
  | cond : PVFuncRel O 3
  | smash : PVFuncRel O 2
  | less : PVFuncRel O 2
  | eq : PVFuncRel O 2
  | proj {n : ℕ} (i : Fin n) : PVFuncRel O n
  | comp {m n : ℕ} (f : PVFuncRel O m) (gs : Fin m → PVFuncRel O n) : PVFuncRel O n
  | limRec {n : ℕ} (g : PVFuncRel O n) (h0 h1 : PVFuncRel O (n + 2))
      (b : PVFuncRel O (n + 1)) : PVFuncRel O (n + 1)
  | oracle {n : ℕ} (o : O n) : PVFuncRel O n

/-- Unrelativized Cook `PV` function symbols. -/
abbrev PVFunc : ℕ → Type := PVFuncRel (fun _ => PEmpty)

/-- Relation symbols of `pvRelLang O`: binary order `≤`. -/
inductive PVRel : ℕ → Type
  | le : PVRel 2

/-- Relativized first-order language `L_{PV}(O)` for `PV₁(O)` (unbounded function oracles `O`). -/
abbrev pvRelLang (O : ℕ → Type) : Language.{0, 0} := ⟨PVFuncRel O, PVRel⟩

/-- Unrelativized first-order language `L_{PV}` for `PV₁`. -/
abbrev pvLang : Language.{0, 0} := pvRelLang (fun _ => PEmpty)

/-- Non-dependent `Fin.cons` helper for term and symbol tuples. -/
abbrev finCons {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons (α := fun _ => α) a f

/-- Head projection of `finCons`. -/
@[simp] theorem finCons_zero {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) :
    finCons a f 0 = a := rfl
/-- Index `1` projection of `finCons`. -/
@[simp] theorem finCons_one {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    finCons a f 1 = f 0 := rfl
/-- Index `2` projection of `finCons`. -/
@[simp] theorem finCons_two {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    finCons a f 2 = f 1 := rfl
/-- Index `3` projection of `finCons`. -/
@[simp] theorem finCons_three {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 3) → α) :
    finCons a f 3 = f 2 := rfl
/-- Successor projection of `finCons`. -/
@[simp] theorem finCons_succ {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (i : Fin n) :
    finCons a f i.succ = f i := rfl

/-- Realization of a `finCons` tuple of first-order terms. -/
theorem realize_finCons {L : Language.{0, 0}} {α M : Type*} [L.Structure M] {n : ℕ}
    (t : L.Term α) (ts : Fin n → L.Term α) (v : α → M) :
    (fun i : Fin (n + 1) => Term.realize v (finCons t ts i)) =
      finCons (t.realize v) (fun j => (ts j).realize v) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

section PVTermCombinators
variable {O : ℕ → Type} {α : Type}
/-- Constant term `0` in `L_{PV}(O)`. -/
@[expose] def pvZero : (pvRelLang O).Term α := Term.func PVFuncRel.zero Fin.elim0
/-- Binary successor `s₀(t) = 2t`. -/
@[expose] def pvS0 (t : (pvRelLang O).Term α) : (pvRelLang O).Term α := Term.func .s0 ![t]
/-- Binary successor `s₁(t) = 2t + 1`. -/
@[expose] def pvS1 (t : (pvRelLang O).Term α) : (pvRelLang O).Term α := Term.func .s1 ![t]
/-- Constant term `1 = s₁(0)`. -/
@[expose] def pvOne : (pvRelLang O).Term α := pvS1 pvZero
/-- Halving term `⌊t / 2⌋`. -/
@[expose] def pvHalf (t : (pvRelLang O).Term α) : (pvRelLang O).Term α := Term.func .half ![t]
/-- Conditional term `cond(c, a, b)` (returns `b` when `c = 0`, `a` otherwise). -/
@[expose] def pvCond (c a b : (pvRelLang O).Term α) : (pvRelLang O).Term α :=
  Term.func .cond ![c, a, b]
/-- Smash term `t₁ # t₂`. -/
@[expose] def pvSmash (t₁ t₂ : (pvRelLang O).Term α) : (pvRelLang O).Term α :=
  Term.func .smash ![t₁, t₂]
/-- Strict-order characteristic term `less(t₁, t₂)`. -/
@[expose] def pvLess (t₁ t₂ : (pvRelLang O).Term α) : (pvRelLang O).Term α :=
  Term.func .less ![t₁, t₂]
/-- Equality characteristic term `eq(t₁, t₂)`. -/
@[expose] def pvEq (t₁ t₂ : (pvRelLang O).Term α) : (pvRelLang O).Term α :=
  Term.func .eq ![t₁, t₂]
/-- Minimum term `min(a, b) := cond(less(a, b), a, b)`. -/
@[expose] def pvMin (a b : (pvRelLang O).Term α) : (pvRelLang O).Term α :=
  pvCond (pvLess a b) a b
/-- Atomic bounded-formula inequality `t₁ ≤ t₂` in `L_{PV}(O)`. -/
@[expose] def pvLeBD {n : ℕ} (t₁ t₂ : (pvRelLang O).Term (α ⊕ Fin n)) :
    (pvRelLang O).BoundedFormula α n :=
  BoundedFormula.rel (PVRel.le : (pvRelLang O).Relations 2) ![t₁, t₂]
/-- Atomic formula `t₁ ≤ t₂` in `L_{PV}(O)`. -/
@[expose] def pvLe (t₁ t₂ : (pvRelLang O).Term α) : (pvRelLang O).Formula α :=
  Relations.formula (PVRel.le : (pvRelLang O).Relations 2) ![t₁, t₂]
end PVTermCombinators

section PVStructureOps
variable {O : ℕ → Type} {M : Type*} [(pvRelLang O).Structure M]
/-- Semantic `0` in an `L_{PV}(O)`-structure. -/
@[expose] def pvZ : M := Structure.funMap (L := pvRelLang O) PVFuncRel.zero Fin.elim0
/-- Semantic `s₀(x)`. -/
@[expose] def pvS0Val (x : M) : M := Structure.funMap (L := pvRelLang O) PVFuncRel.s0 ![x]
/-- Semantic `s₁(x)`. -/
@[expose] def pvS1Val (x : M) : M := Structure.funMap (L := pvRelLang O) PVFuncRel.s1 ![x]
/-- Semantic `1 = s₁(0)`. -/
@[expose] def pvOneVal : M := pvS1Val (O := O) (pvZ (O := O))
/-- Semantic `⌊x / 2⌋`. -/
@[expose] def pvHalfVal (x : M) : M := Structure.funMap (L := pvRelLang O) PVFuncRel.half ![x]
/-- Semantic `cond(c, a, b)`. -/
@[expose] def pvCondVal (c a b : M) : M :=
  Structure.funMap (L := pvRelLang O) PVFuncRel.cond ![c, a, b]
/-- Semantic `x # y`. -/
@[expose] def pvSmashVal (x y : M) : M :=
  Structure.funMap (L := pvRelLang O) PVFuncRel.smash ![x, y]
/-- Semantic `less(x, y)`. -/
@[expose] def pvLessVal (x y : M) : M :=
  Structure.funMap (L := pvRelLang O) PVFuncRel.less ![x, y]
/-- Semantic `eq(x, y)`. -/
@[expose] def pvEqVal (x y : M) : M := Structure.funMap (L := pvRelLang O) PVFuncRel.eq ![x, y]
/-- Semantic `min(a, b)`. -/
@[expose] def pvMinVal (a b : M) : M := pvCondVal (O := O) (pvLessVal (O := O) a b) a b
/-- Semantic `x ≤ y` in `L_{PV}(O)`. -/
@[expose] def pvLeRel (x y : M) : Prop :=
  Structure.RelMap (L := pvRelLang O) (PVRel.le : (pvRelLang O).Relations 2) ![x, y]
variable {α : Type} (v : α → M) (t t₁ t₂ t₃ : (pvRelLang O).Term α)
/-- Realization of `pvZero`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvZero :
    (pvZero (O := O) : (pvRelLang O).Term α).realize v = pvZ (O := O) :=
  congrArg (Structure.funMap (L := pvRelLang O) PVFuncRel.zero) (Subsingleton.elim _ _)
/-- Realization of `pvS0`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvS0 :
    (pvS0 t).realize v = pvS0Val (O := O) (t.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)
/-- Realization of `pvS1`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvS1 :
    (pvS1 t).realize v = pvS1Val (O := O) (t.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)
/-- Realization of `pvOne`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvOne :
    (pvOne (O := O) : (pvRelLang O).Term α).realize v = pvOneVal (O := O) := by
  simp only [pvOne, realize_pvS1, realize_pvZero, pvOneVal]
/-- Realization of `pvHalf`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvHalf :
    (pvHalf t).realize v = pvHalfVal (O := O) (t.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)
/-- Realization of `pvCond`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvCond :
    (pvCond t₁ t₂ t₃).realize v = pvCondVal (O := O) (t₁.realize v) (t₂.realize v) (t₃.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
/-- Realization of `pvSmash`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvSmash :
    (pvSmash t₁ t₂).realize v = pvSmashVal (O := O) (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Realization of `pvLess`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvLess :
    (pvLess t₁ t₂).realize v = pvLessVal (O := O) (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Realization of `pvEq`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvEq :
    (pvEq t₁ t₂).realize v = pvEqVal (O := O) (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Realization of `pvMin`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvMin :
    (pvMin t₁ t₂).realize v = pvMinVal (O := O) (t₁.realize v) (t₂.realize v) := by
  simp only [pvMin, realize_pvCond, realize_pvLess, pvMinVal]
/-- Realization of `pvLe`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvLe :
    (pvLe t₁ t₂).Realize v ↔ pvLeRel (O := O) (t₁.realize v) (t₂.realize v) :=
  Formula.realize_rel.trans (iff_of_eq (congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)))
/-- Realization of `pvLeBD`. -/
@[simp, scoped grind =, fo_realize] theorem realize_pvLeBD {n : ℕ} (xs : Fin n → M)
    (u₁ u₂ : (pvRelLang O).Term (α ⊕ Fin n)) : (pvLeBD u₁ u₂).Realize v xs ↔
      pvLeRel (O := O) (u₁.realize (Sum.elim v xs)) (u₂.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel.trans
    (iff_of_eq (congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)))
end PVStructureOps

/-- Standard `ℕ` limited recursion on notation used to evaluate `PVFuncRel.limRec`. -/
@[expose] def natLimRecAux {n : ℕ} (fg : (Fin n → ℕ) → ℕ)
    (fh0 fh1 : (Fin (n + 2) → ℕ) → ℕ) (fb : (Fin (n + 1) → ℕ) → ℕ)
    (p : Fin n → ℕ) (x : ℕ) : ℕ :=
  if hx : x = 0 then fg p
  else
    have : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by omega)
    let r := natLimRecAux fg fh0 fh1 fb p (x / 2)
    let step := if x % 2 = 0 then fh0 (finCons (x / 2) (finCons r p))
      else fh1 (finCons (x / 2) (finCons r p))
    min step (fb (finCons x p))
termination_by x

/-- Base equation `natLimRecAux ... p 0 = fg p`. -/
@[simp] theorem natLimRecAux_zero {n : ℕ} (fg : (Fin n → ℕ) → ℕ)
    (fh0 fh1 : (Fin (n + 2) → ℕ) → ℕ) (fb : (Fin (n + 1) → ℕ) → ℕ) (p : Fin n → ℕ) :
    natLimRecAux fg fh0 fh1 fb p 0 = fg p := by
  rw [natLimRecAux]
  rfl

/-- Unfolding equation for `natLimRecAux` at nonzero `x`. -/
theorem natLimRecAux_ne_zero {n : ℕ} (fg : (Fin n → ℕ) → ℕ)
    (fh0 fh1 : (Fin (n + 2) → ℕ) → ℕ) (fb : (Fin (n + 1) → ℕ) → ℕ) (p : Fin n → ℕ)
    {x : ℕ} (hx : x ≠ 0) :
    natLimRecAux fg fh0 fh1 fb p x =
      min (if x % 2 = 0 then
          fh0 (finCons (x / 2) (finCons (natLimRecAux fg fh0 fh1 fb p (x / 2)) p))
        else fh1 (finCons (x / 2) (finCons (natLimRecAux fg fh0 fh1 fb p (x / 2)) p)))
        (fb (finCons x p)) := by
  conv_lhs => rw [natLimRecAux]
  simp only [hx, ↓reduceDIte]

/-- Standard `ℕ` evaluation of `PVFuncRel O` given oracle interpretations `oInterp`. -/
@[expose] def natEvalPV {O : ℕ → Type} (oInterp : ∀ {n : ℕ}, O n → (Fin n → ℕ) → ℕ) :
    ∀ {n : ℕ}, PVFuncRel O n → (Fin n → ℕ) → ℕ
  | _, .zero, _ => 0 | _, .s0, v => 2 * v 0 | _, .s1, v => 2 * v 0 + 1 | _, .half, v => v 0 / 2
  | _, .cond, v => if v 0 = 0 then v 2 else v 1
  | _, .smash, v => 2 ^ ((v 0).size * (v 1).size)
  | _, .less, v => if v 0 < v 1 then 1 else 0 | _, .eq, v => if v 0 = v 1 then 1 else 0
  | _, .proj i, v => v i
  | _, .comp f gs, v => natEvalPV oInterp f (fun j => natEvalPV oInterp (gs j) v)
  | _, .limRec g h0 h1 b, v =>
      natLimRecAux (natEvalPV oInterp g) (natEvalPV oInterp h0) (natEvalPV oInterp h1)
        (natEvalPV oInterp b) (Fin.tail v) (v 0)
  | _, .oracle o, v => oInterp o v

/-- Standard `ℕ` structure for `pvRelLang O` given oracle functions `oInterp`. -/
@[expose, instance_reducible] def natPVRelStructure {O : ℕ → Type}
    (oInterp : ∀ {n : ℕ}, O n → (Fin n → ℕ) → ℕ) : (pvRelLang O).Structure ℕ where
  funMap f v := natEvalPV oInterp f v
  RelMap | .le, v => v 0 ≤ v 1

/-- Standard `ℕ` structure for unrelativized `pvLang`. -/
@[expose, instance_reducible] def natPVStructure : pvLang.Structure ℕ :=
  natPVRelStructure (fun {_} e => PEmpty.elim e)

/-! ### 2. Cobham `PV` Combinators and Embedding of `L_{S_2}` into `L_{PV}(O)` -/

section CobhamDefs
variable {O : ℕ → Type}
/-- Constant `0` function of arity `n`. -/
@[expose] def pvConst0 (n : ℕ) : PVFuncRel O n := .comp .zero Fin.elim0
/-- Constant `1` function of arity `n`. -/
@[expose] def pvConst1 (n : ℕ) : PVFuncRel O n := .comp .s1 ![pvConst0 n]
/-- Unary composition `f ∘ g`. -/
@[expose] def pvComp1 {n : ℕ} (f : PVFuncRel O 1) (g : PVFuncRel O n) : PVFuncRel O n :=
  .comp f ![g]
/-- Binary composition `f(g₁, g₂)`. -/
@[expose] def pvComp2 {n : ℕ} (f : PVFuncRel O 2) (g₁ g₂ : PVFuncRel O n) : PVFuncRel O n :=
  .comp f ![g₁, g₂]
/-- Ternary composition `f(g₁, g₂, g₃)`. -/
@[expose] def pvComp3 {n : ℕ} (f : PVFuncRel O 3) (g₁ g₂ g₃ : PVFuncRel O n) : PVFuncRel O n :=
  .comp f ![g₁, g₂, g₃]
/-- Boolean negation `not(f) = cond(f, 0, 1)`. -/
@[expose] def pvNotF {n : ℕ} (f : PVFuncRel O n) : PVFuncRel O n :=
  pvComp3 .cond f (pvConst0 n) (pvConst1 n)
/-- Boolean parity `odd(f) = not(eq(s₀(half(f)), f))`. -/
@[expose] def pvOddF {n : ℕ} (f : PVFuncRel O n) : PVFuncRel O n :=
  pvNotF (pvComp2 .eq (pvComp1 .s0 (pvComp1 .half f)) f)
/-- Boolean XOR `xor(f, g)`. -/
@[expose] def pvXorF {n : ℕ} (f g : PVFuncRel O n) : PVFuncRel O n :=
  pvComp3 .cond f (pvNotF g) g
/-- Boolean majority `maj(f, g, h)`. -/
@[expose] def pvMajF {n : ℕ} (f g h : PVFuncRel O n) : PVFuncRel O n :=
  pvComp3 .cond f (pvComp3 .cond g (pvConst1 n) h) (pvComp3 .cond g h (pvConst0 n))
/-- Maximum `max(f, g) = cond(less(f, g), g, f)`. -/
@[expose] def pvMaxF {n : ℕ} (f g : PVFuncRel O n) : PVFuncRel O n :=
  pvComp3 .cond (pvComp2 .less f g) g f

/-- Cobham `PV` definition of successor `x ↦ x + 1`. -/
@[expose] def pvSuccF : PVFuncRel O 1 :=
  .limRec (pvConst1 0) (pvComp1 .s1 (.proj 0)) (pvComp1 .s0 (.proj 1))
    (pvComp2 .smash (pvConst1 1) (.proj 0))
/-- Cobham `PV` definition of binary length `x ↦ |x|`. -/
@[expose] def pvLenF : PVFuncRel O 1 :=
  .limRec .zero (pvComp1 pvSuccF (.proj 1)) (pvComp1 pvSuccF (.proj 1)) (.proj 0)
/-- Cobham `PV` right shift `(w, a) ↦ ⌊a / 2^{|w|}⌋`. -/
@[expose] def pvShiftRF : PVFuncRel O 2 :=
  .limRec (.proj 0) (pvComp1 .half (.proj 1)) (pvComp1 .half (.proj 1)) (.proj 1)
/-- `|w'|`-th bit of `u`: `⌊u / 2^{|w'|}⌋ mod 2`. -/
@[expose] def pvBitF {n : ℕ} (w' u : PVFuncRel O n) : PVFuncRel O n :=
  pvOddF (pvComp2 pvShiftRF w' u)
/-- Reversed-bit accumulator `(w, u) ↦ rev_{|w|}(u)`. -/
@[expose] def pvRevBitsF : PVFuncRel O 2 :=
  let step : PVFuncRel O 3 :=
    pvComp3 .cond (pvBitF (.proj 0) (.proj 2)) (pvComp1 .s1 (.proj 1)) (pvComp1 .s0 (.proj 1))
  .limRec (pvConst0 1) step step (pvComp2 .smash (pvConst1 2) (.proj 0))
/-- Reversed-bit addition accumulator `(w, x, y) ↦ 2 · rev_{|w|}(x+y) + carry`. -/
@[expose] def pvAddRevF : PVFuncRel O 3 :=
  let c : PVFuncRel O 4 := pvOddF (.proj 1)
  let acc : PVFuncRel O 4 := pvComp1 .half (.proj 1)
  let bx : PVFuncRel O 4 := pvBitF (.proj 0) (.proj 2)
  let by_ : PVFuncRel O 4 := pvBitF (.proj 0) (.proj 3)
  let newAcc : PVFuncRel O 4 :=
    pvComp3 .cond (pvXorF (pvXorF bx by_) c) (pvComp1 .s1 acc) (pvComp1 .s0 acc)
  let step : PVFuncRel O 4 :=
    pvComp3 .cond (pvMajF bx by_ c) (pvComp1 .s1 newAcc) (pvComp1 .s0 newAcc)
  .limRec (pvConst0 2) step step
    (pvComp1 .s0 (pvComp1 .s0 (pvComp2 .smash (pvConst1 3) (.proj 0))))
/-- Cobham `PV` definition of addition `(x, y) ↦ x + y`. -/
@[expose] def pvAddF : PVFuncRel O 2 :=
  let bound : PVFuncRel O 2 := pvComp1 .s1 (pvMaxF (.proj 0) (.proj 1))
  pvComp2 pvRevBitsF bound (pvComp1 .half (pvComp3 pvAddRevF bound (.proj 0) (.proj 1)))
/-- Cobham `PV` definition of multiplication `(x, y) ↦ x · y`. -/
@[expose] def pvMulF : PVFuncRel O 2 :=
  .limRec (pvConst0 1) (pvComp1 .s0 (.proj 1))
    (pvComp2 pvAddF (pvComp1 .s0 (.proj 1)) (.proj 2))
    (pvComp2 .smash (pvComp1 .s1 (.proj 0)) (pvComp1 .s1 (.proj 1)))
/-- Canonical language homomorphism embedding `L_{S_2}` into `L_{PV}(O)`. -/
@[expose] def ls2ToPVRelLHom (O : ℕ → Type) : ls2Lang →ᴸ pvRelLang O where
  onFunction
    | _, .zero => .zero | _, .succ => pvSuccF | _, .add => pvAddF | _, .mul => pvMulF
    | _, .half => .half | _, .len => pvLenF | _, .smash => .smash
  onRelation | _, .le => .le | _, .oracle e => PEmpty.elim e
/-- Canonical language homomorphism embedding `L_{S_2}` into `L_{PV}`. -/
abbrev ls2ToPVLHom : ls2Lang →ᴸ pvLang := ls2ToPVRelLHom (fun _ => PEmpty)
end CobhamDefs

section NatCobhamSoundness
variable {O : ℕ → Type} (oInterp : ∀ {n : ℕ}, O n → (Fin n → ℕ) → ℕ)

/-- Standard `ℕ` evaluation of `pvSuccF`: `x ↦ x + 1`. -/
@[simp] theorem natEvalPV_pvSuccF (v : Fin 1 → ℕ) : natEvalPV oInterp pvSuccF v = v 0 + 1 := by
  change natLimRecAux _ _ _ _ (Fin.tail v) (v 0) = v 0 + 1
  generalize v 0 = x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [natLimRecAux_zero]
      rfl
    · rw [natLimRecAux_ne_zero _ _ _ _ _ hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      have hlt : n < 2 ^ n.size := Nat.lt_size_self n
      have h1 : (1 : ℕ).size = 1 := rfl
      simp only [natEvalPV, pvComp1, pvComp2, pvConst1, pvConst0, finCons_zero, finCons_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, one_mul]
      split_ifs <;> omega

/-- Standard `ℕ` evaluation of `pvLenF`: `x ↦ x.size`. -/
@[simp] theorem natEvalPV_pvLenF (v : Fin 1 → ℕ) : natEvalPV oInterp pvLenF v = (v 0).size := by
  change natLimRecAux _ _ _ _ (Fin.tail v) (v 0) = (v 0).size
  generalize v 0 = x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [natLimRecAux_zero]
      rfl
    · rw [natLimRecAux_ne_zero _ _ _ _ _ hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      have hsz := (Nat.size_div_two_add_one hn).symm
      have hle : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [natEvalPV, pvComp1, natEvalPV_pvSuccF, finCons_zero, finCons_one,
        Matrix.cons_val_zero, ite_self]
      omega

/-- Standard `ℕ` evaluation of `pvShiftRF`: `(w, a) ↦ a / 2 ^ w.size`. -/
@[simp] theorem natEvalPV_pvShiftRF (v : Fin 2 → ℕ) :
    natEvalPV oInterp pvShiftRF v = v 1 / 2 ^ (v 0).size := by
  change natLimRecAux _ _ _ _ (Fin.tail v) (v 0) = v 1 / 2 ^ (v 0).size
  have ht : Fin.tail v 0 = v 1 := rfl
  generalize v 0 = x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [natLimRecAux_zero]
      simp [natEvalPV, ht]
    · rw [natLimRecAux_ne_zero _ _ _ _ _ hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      simp only [natEvalPV, pvComp1, finCons_zero, finCons_one, Matrix.cons_val_zero, ite_self,
        ht, (Nat.size_div_two_add_one hn).symm, Nat.pow_succ, Nat.div_div_eq_div_mul]
      exact Nat.min_eq_left (Nat.div_le_self _ _)

/-- Standard `ℕ` evaluation of Boolean negation `pvNotF`. -/
@[simp] theorem natEvalPV_pvNotF {n : ℕ} (f : PVFuncRel O n) (v : Fin n → ℕ) :
    natEvalPV oInterp (pvNotF f) v = if natEvalPV oInterp f v = 0 then 1 else 0 := by
  simp only [pvNotF, pvComp3, pvConst0, pvConst1, natEvalPV, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]

/-- Standard `ℕ` evaluation of parity `pvOddF`. -/
@[simp] theorem natEvalPV_pvOddF {n : ℕ} (f : PVFuncRel O n) (v : Fin n → ℕ) :
    natEvalPV oInterp (pvOddF f) v = natEvalPV oInterp f v % 2 := by
  simp only [pvOddF, natEvalPV_pvNotF, pvComp1, pvComp2, natEvalPV, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set q := natEvalPV oInterp f v
  by_cases h : 2 * (q / 2) = q
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]
    omega
  · simp only [h, ↓reduceIte]
    omega

/-- Standard `ℕ` evaluation of Boolean XOR `pvXorF` on `{0, 1}` inputs. -/
theorem natEvalPV_pvXorF {n : ℕ} (f g : PVFuncRel O n) (v : Fin n → ℕ)
    (hf : natEvalPV oInterp f v ≤ 1) (hg : natEvalPV oInterp g v ≤ 1) :
    natEvalPV oInterp (pvXorF f g) v = (natEvalPV oInterp f v + natEvalPV oInterp g v) % 2 := by
  simp only [pvXorF, pvComp3, natEvalPV, natEvalPV_pvNotF, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  split_ifs <;> omega

/-- Standard `ℕ` evaluation of Boolean majority `pvMajF` on `{0, 1}` inputs. -/
theorem natEvalPV_pvMajF {n : ℕ} (f g h : PVFuncRel O n) (v : Fin n → ℕ)
    (hf : natEvalPV oInterp f v ≤ 1) (hg : natEvalPV oInterp g v ≤ 1)
    (hh : natEvalPV oInterp h v ≤ 1) :
    natEvalPV oInterp (pvMajF f g h) v =
      (natEvalPV oInterp f v + natEvalPV oInterp g v + natEvalPV oInterp h v) / 2 := by
  simp only [pvMajF, pvComp3, pvConst0, pvConst1, natEvalPV, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  split_ifs <;> omega

/-- Standard `ℕ` evaluation of `pvBitF`. -/
@[simp] theorem natEvalPV_pvBitF {n : ℕ} (w' u : PVFuncRel O n) (v : Fin n → ℕ) :
    natEvalPV oInterp (pvBitF w' u) v =
      (natEvalPV oInterp u v / 2 ^ (natEvalPV oInterp w' v).size) % 2 := by
  simp only [pvBitF, natEvalPV_pvOddF, pvComp2, natEvalPV, natEvalPV_pvShiftRF,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private def revNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => 2 * revNat k m + (m / 2 ^ k) % 2

private lemma revNat_lt_two_pow (k m : ℕ) : revNat k m < 2 ^ k := by
  induction k with
  | zero => simp [revNat]
  | succ k ih =>
    rw [revNat, Nat.pow_succ]
    omega

private lemma revNat_congr {k a b : ℕ} (h : a % 2 ^ k = b % 2 ^ k) : revNat k a = revNat k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : a % 2 ^ k = b % 2 ^ k := by
      have := congrArg (· % 2 ^ k) h
      rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ k)),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ k))] at this
    have hbit : (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2 := by
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) (by omega)
    simp only [revNat, ih hk, hbit]

private lemma revNat_two_mul_add (k u b : ℕ) (hb : b ≤ 1) :
    revNat (k + 1) (2 * u + b) = revNat k u + b * 2 ^ k := by
  induction k with
  | zero =>
    simp only [revNat, Nat.pow_zero, Nat.div_one, mul_zero, zero_add, mul_one]
    omega
  | succ k ih =>
    have hdiv : (2 * u + b) / 2 ^ (k + 1) = u / 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
      exact congrArg (· / 2 ^ k) (by omega)
    rw [revNat, ih, hdiv, revNat, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm 2 b, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
    omega

private lemma revNat_involutive (k m : ℕ) (hm : m < 2 ^ k) : revNat k (revNat k m) = m := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.pow_zero, revNat] at hm ⊢
    omega
  | succ k ih =>
    have hq : m / 2 ^ k ≤ 1 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.pow_succ 2 k ▸ hm))
    rw [show revNat (k + 1) (revNat (k + 1) m) = revNat (k + 1) (2 * revNat k m + m / 2 ^ k % 2)
        from rfl, revNat_two_mul_add k _ _ (by omega),
      revNat_congr (a := m) (b := m % 2 ^ k) (Nat.mod_mod _ _).symm,
      ih _ (Nat.mod_lt m (Nat.two_pow_pos k)), Nat.mod_eq_of_lt (by omega : m / 2 ^ k < 2)]
    have := Nat.div_add_mod m (2 ^ k)
    rw [Nat.mul_comm] at this
    omega

private lemma natEvalPV_pvRevBitsF (v : Fin 2 → ℕ) :
    natEvalPV oInterp pvRevBitsF v = revNat (v 0).size (v 1) := by
  change natLimRecAux _ _ _ _ (Fin.tail v) (v 0) = revNat (v 0).size (v 1)
  generalize v 0 = x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · exact hn ▸ natLimRecAux_zero _ _ _ _ _
    · rw [natLimRecAux_ne_zero _ _ _ _ _ hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      have hlt := revNat_lt_two_pow n.size (v 1)
      simp only [natEvalPV, pvComp1, pvComp2, pvComp3, pvConst1, pvConst0, natEvalPV_pvBitF,
        finCons_zero, finCons_one, finCons_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        ite_self, show Fin.tail v 0 = v 1 from rfl, show (1 : ℕ).size = 1 from rfl, one_mul,
        (Nat.size_div_two_add_one hn).symm, revNat] at hlt ⊢
      split_ifs <;> omega

private lemma natEvalPV_pvAddRevF_step (k x y : ℕ) :
    revNat (k + 1) (x % 2 ^ (k + 1) + y % 2 ^ (k + 1)) =
        2 * revNat k (x % 2 ^ k + y % 2 ^ k) +
          (x / 2 ^ k % 2 + y / 2 ^ k % 2 + (x % 2 ^ k + y % 2 ^ k) / 2 ^ k) % 2 ∧
      (x % 2 ^ (k + 1) + y % 2 ^ (k + 1)) / 2 ^ (k + 1) =
        (x / 2 ^ k % 2 + y / 2 ^ k % 2 + (x % 2 ^ k + y % 2 ^ k) / 2 ^ k) / 2 := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsum : x % 2 ^ (k + 1) + y % 2 ^ (k + 1) =
      (x % 2 ^ k + y % 2 ^ k) % 2 ^ k +
        (x / 2 ^ k % 2 + y / 2 ^ k % 2 + (x % 2 ^ k + y % 2 ^ k) / 2 ^ k) * 2 ^ k := by
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
    have hcr := Nat.mul_comm (2 ^ k) _ ▸ Nat.div_add_mod (x % 2 ^ k + y % 2 ^ k) (2 ^ k)
    simp only [Nat.add_mul, Nat.mul_comm (2 ^ k) (x / 2 ^ k % 2),
      Nat.mul_comm (2 ^ k) (y / 2 ^ k % 2)]
    omega
  exact ⟨by
      rw [revNat, revNat_congr (a := x % 2 ^ (k + 1) + y % 2 ^ (k + 1)) (b := x % 2 ^ k + y % 2 ^ k)
          (by rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_mod]),
        hsum, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), zero_add],
    by rw [hsum, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt (Nat.mod_lt _ hpos), zero_add]⟩

private lemma natEvalPV_pvAddRevF (v : Fin 3 → ℕ) :
    natEvalPV oInterp pvAddRevF v =
      2 * revNat (v 0).size (v 1 % 2 ^ (v 0).size + v 2 % 2 ^ (v 0).size) +
        (v 1 % 2 ^ (v 0).size + v 2 % 2 ^ (v 0).size) / 2 ^ (v 0).size := by
  change natLimRecAux _ _ _ _ (Fin.tail v) (v 0) = _
  generalize v 0 = x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · exact hn ▸ (natLimRecAux_zero _ _ _ _ _).trans
        (by simp [natEvalPV, pvConst0, revNat, Nat.mod_one])
    · rw [natLimRecAux_ne_zero _ _ _ _ _ hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      set k := (n / 2).size
      have hc : (v 1 % 2 ^ k + v 2 % 2 ^ k) / 2 ^ k ≤ 1 := Nat.le_of_lt_succ
        (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (Nat.add_lt_add
          (Nat.mod_lt (v 1) (Nat.two_pow_pos k)) (Nat.mod_lt (v 2) (Nat.two_pow_pos k)))
          (by omega)))
      have hacc := revNat_lt_two_pow k (v 1 % 2 ^ k + v 2 % 2 ^ k)
      have hsz := (Nat.size_div_two_add_one hn).symm
      rw [hsz, (natEvalPV_pvAddRevF_step k (v 1) (v 2)).1,
        (natEvalPV_pvAddRevF_step k (v 1) (v 2)).2]
      simp only [natEvalPV, pvComp1, pvComp2, pvComp3, pvConst0, pvConst1,
        natEvalPV_pvOddF, natEvalPV_pvBitF, natEvalPV_pvXorF, natEvalPV_pvMajF,
        finCons_zero, finCons_one, finCons_two, finCons_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, ite_self, show Fin.tail v 0 = v 1 from rfl,
        show Fin.tail v 1 = v 2 from rfl, show (1 : ℕ).size = 1 from rfl, one_mul, hsz,
        show (n / 2).size = k from rfl, show ∀ a : ℕ, a % 2 ≤ 1 from fun _ => by omega]
      have hbd : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hbx : v 1 / 2 ^ k % 2 ≤ 1 := by omega
      have hby : v 2 / 2 ^ k % 2 ≤ 1 := by omega
      generalize revNat k (v 1 % 2 ^ k + v 2 % 2 ^ k) = acc at hacc ⊢
      generalize v 1 / 2 ^ k % 2 = bx at hbx ⊢
      generalize v 2 / 2 ^ k % 2 = by_ at hby ⊢
      generalize (v 1 % 2 ^ k + v 2 % 2 ^ k) / 2 ^ k = c at hc ⊢
      rw [show (2 * acc + c) / 2 = acc by omega, show (2 * acc + c) % 2 = c by omega,
        show ((bx + by_) % 2 + c) % 2 = (bx + by_ + c) % 2 by omega,
        Nat.min_eq_left (by split_ifs <;> omega)]
      split_ifs <;> omega

/-- Standard `ℕ` evaluation of `pvAddF`: `(x, y) ↦ x + y`. -/
@[simp] theorem natEvalPV_pvAddF (v : Fin 2 → ℕ) : natEvalPV oInterp pvAddF v = v 0 + v 1 := by
  simp only [pvAddF, pvComp1, pvComp2, pvComp3, pvMaxF, natEvalPV, natEvalPV_pvRevBitsF,
    natEvalPV_pvAddRevF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  set m := if (if v 0 < v 1 then 1 else 0) = 0 then v 0 else v 1
  have hm : v 0 ≤ m ∧ v 1 ≤ m := by
    by_cases h : v 0 < v 1 <;> simp only [m, h, ↓reduceIte, Nat.one_ne_zero] <;> omega
  have h1 : (2 * m + 1).size = m.size + 1 :=
    (Nat.size_div_two_add_one (by omega)).symm.trans
      (congrArg (fun u : ℕ => u.size + 1) (by omega))
  have hsum : v 0 + v 1 < 2 ^ (2 * m + 1).size := by
    have := Nat.lt_size_self m
    rw [h1, Nat.pow_succ]
    omega
  rw [Nat.mod_eq_of_lt (by omega : v 0 < 2 ^ (2 * m + 1).size),
    Nat.mod_eq_of_lt (by omega : v 1 < 2 ^ (2 * m + 1).size),
    Nat.div_eq_of_lt hsum, add_zero, Nat.mul_div_cancel_left _ (by omega)]
  exact revNat_involutive _ _ hsum

/-- Standard `ℕ` evaluation of `pvMulF`: `(x, y) ↦ x * y`. -/
@[simp] theorem natEvalPV_pvMulF (v : Fin 2 → ℕ) : natEvalPV oInterp pvMulF v = v 0 * v 1 := by
  change natLimRecAux _ _ _ _ (Fin.tail v) (v 0) = v 0 * v 1
  have hy : Fin.tail v 0 = v 1 := rfl
  generalize v 0 = x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [natLimRecAux_zero]
      simp [natEvalPV, pvConst0]
    · rw [natLimRecAux_ne_zero _ _ _ _ _ hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      simp only [natEvalPV, pvComp1, pvComp2, natEvalPV_pvAddF, finCons_zero, finCons_one,
        finCons_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy]
      have hmul_lt : n * v 1 < 2 ^ ((2 * n + 1).size * (2 * v 1 + 1).size) := by
        have h1 : n * v 1 < 2 ^ (n.size + (v 1).size) := by
          rw [Nat.pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self n) (Nat.lt_size_self (v 1))
        have hn1 : (2 * n + 1).size = n.size + 1 := by
          rw [← Nat.size_div_two_add_one (by omega), show (2 * n + 1) / 2 = n by omega]
        have hy1 : (2 * v 1 + 1).size = (v 1).size + 1 := by
          rw [← Nat.size_div_two_add_one (by omega), show (2 * v 1 + 1) / 2 = v 1 by omega]
        refine lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) ?_)
        rw [hn1, hy1, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      split_ifs with hev
      · have hstep : 2 * (n / 2 * v 1) = n * v 1 := by
          rw [← Nat.mul_assoc, show 2 * (n / 2) = n by omega]
        rw [hstep]
        exact Nat.min_eq_left (le_of_lt hmul_lt)
      · have hstep : 2 * (n / 2 * v 1) + v 1 = n * v 1 := by
          rw [show 2 * (n / 2 * v 1) + v 1 = (2 * (n / 2) + 1) * v 1 by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc],
            show 2 * (n / 2) + 1 = n by omega]
        rw [hstep]
        exact Nat.min_eq_left (le_of_lt hmul_lt)
end NatCobhamSoundness

/-! ### 3. Purely Universal Theory `PV₁(O)` / `PV₁` and Standard `ℕ` Model -/

/-- Step function for open-`PIND` witnessing `pindWitF`. -/
@[expose] def pindWitStepF {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1))
    (s : PVFuncRel O 1) : PVFuncRel O (k + 2) :=
  let tailP : Fin k → PVFuncRel O (k + 2) := fun i => .proj i.succ.succ
  let w := pvComp1 s (.proj 0)
  let fx := PVFuncRel.comp f (finCons (.proj 0) tailP)
  let fw := PVFuncRel.comp f (finCons w tailP)
  pvComp3 .cond fx (pvComp3 .cond fw (.proj 1) w) (.proj 1)

/-- Witnessing `PV` function for open-`PIND` on `f : PVFuncRel O (k + 1)`: finds `w ≤ y` where
`f(⌊w/2⌋, p) ≠ 0` and `f(w, p) = 0` whenever `f(0, p) ≠ 0` and `f(y, p) = 0`. -/
@[expose] def pindWitF {O : ℕ → Type} {k : ℕ} (f : PVFuncRel O (k + 1)) : PVFuncRel O (k + 1) :=
  .limRec (pvConst0 k) (pindWitStepF f .s0) (pindWitStepF f .s1) (.proj 0)

section PV1Axioms
variable (O : ℕ → Type)
local notation:max "v₀" => Term.var (0 : Fin _)
local notation:max "v₁" => Term.var (1 : Fin _)
local notation:max "v₂" => Term.var (2 : Fin _)
local infix:72 " =ₜ " => Term.equal

/-- Base universal axioms of `PV₁(O)` covering `0 ≠ 1`, `s₀/s₁/half` dichotomy, `cond`, `eq`,
and `less`. -/
@[expose] noncomputable def pv1BaseAxiom : Fin 11 → (pvRelLang O).Sentence
  | ⟨0, _⟩ => closeAll Empty (∼(pvOne (O := O) =ₜ pvZero))
  | ⟨1, _⟩ => closeAll Empty (pvS0 (O := O) pvZero =ₜ pvZero)
  | ⟨2, _⟩ => closeAll Empty (pvHalf (O := O) pvZero =ₜ pvZero)
  | ⟨3, _⟩ => closeAll (Fin 1) (pvHalf (pvS0 v₀) =ₜ v₀)
  | ⟨4, _⟩ => closeAll (Fin 1) (pvHalf (pvS1 v₀) =ₜ v₀)
  | ⟨5, _⟩ => closeAll (Fin 2) (∼(pvS0 v₀ =ₜ pvS1 v₁))
  | ⟨6, _⟩ => closeAll (Fin 1) (v₀ =ₜ pvS0 (pvHalf v₀) ⊔ v₀ =ₜ pvS1 (pvHalf v₀))
  | ⟨7, _⟩ => closeAll (Fin 3) (v₀ =ₜ pvZero ⟹ pvCond v₀ v₁ v₂ =ₜ v₂)
  | ⟨8, _⟩ => closeAll (Fin 3) (∼(v₀ =ₜ pvZero) ⟹ pvCond v₀ v₁ v₂ =ₜ v₁)
  | ⟨9, _⟩ => closeAll (Fin 2) ((∼(pvEq v₀ v₁ =ₜ pvZero)).iff (v₀ =ₜ v₁))
  | ⟨10, _⟩ => closeAll (Fin 2) ((∼(pvLess v₀ v₁ =ₜ pvZero)).iff (pvLe v₀ v₁ ⊓ ∼(v₀ =ₜ v₁)))

/-- Defining universal equation for projection `proj i`. -/
@[expose] noncomputable def pv1ProjAxiom {n : ℕ} (i : Fin n) : (pvRelLang O).Sentence :=
  closeAll (Fin n) ((Term.func (PVFuncRel.proj i) Term.var).equal (Term.var i))

/-- Defining universal equation for composition `comp f gs`. -/
@[expose] noncomputable def pv1CompAxiom {m n : ℕ} (f : PVFuncRel O m)
    (gs : Fin m → PVFuncRel O n) : (pvRelLang O).Sentence :=
  closeAll (Fin n) ((Term.func (PVFuncRel.comp f gs) Term.var).equal
    (Term.func f (fun j => Term.func (gs j) Term.var)))

/-- Defining universal equation for `limRec` at `0`. -/
@[expose] noncomputable def pv1LimRecZeroAxiom {n : ℕ} (g : PVFuncRel O n)
    (h0 h1 : PVFuncRel O (n + 2)) (b : PVFuncRel O (n + 1)) : (pvRelLang O).Sentence :=
  closeAll (Fin n) ((Term.func (PVFuncRel.limRec g h0 h1 b) (finCons pvZero Term.var)).equal
    (Term.func g Term.var))

/-- Defining universal equation for `limRec` at `s₀(x)` (`x ≠ 0`). -/
@[expose] noncomputable def pv1LimRecS0Axiom {n : ℕ} (g : PVFuncRel O n)
    (h0 h1 : PVFuncRel O (n + 2)) (b : PVFuncRel O (n + 1)) : (pvRelLang O).Sentence :=
  let x : (pvRelLang O).Term (Unit ⊕ Fin n) := Term.var (Sum.inl ())
  let p : Fin n → (pvRelLang O).Term (Unit ⊕ Fin n) := fun i => Term.var (Sum.inr i)
  let f := PVFuncRel.limRec g h0 h1 b
  closeAll (Unit ⊕ Fin n) (∼(x.equal pvZero) ⟹
    (Term.func f (finCons (pvS0 x) p)).equal
      (pvMin (Term.func h0 (finCons x (finCons (Term.func f (finCons x p)) p)))
        (Term.func b (finCons (pvS0 x) p))))

/-- Defining universal equation for `limRec` at `s₁(x)`. -/
@[expose] noncomputable def pv1LimRecS1Axiom {n : ℕ} (g : PVFuncRel O n)
    (h0 h1 : PVFuncRel O (n + 2)) (b : PVFuncRel O (n + 1)) : (pvRelLang O).Sentence :=
  let x : (pvRelLang O).Term (Unit ⊕ Fin n) := Term.var (Sum.inl ())
  let p : Fin n → (pvRelLang O).Term (Unit ⊕ Fin n) := fun i => Term.var (Sum.inr i)
  let f := PVFuncRel.limRec g h0 h1 b
  closeAll (Unit ⊕ Fin n) ((Term.func f (finCons (pvS1 x) p)).equal
    (pvMin (Term.func h1 (finCons x (finCons (Term.func f (finCons x p)) p)))
      (Term.func b (finCons (pvS1 x) p))))

/-- Universal quantifier-free open-`PIND` witnessing axiom for `f : PVFuncRel O (k + 1)`
(Buss 1986, §6.1; Jeřábek 2007, §1; compare the two-sorted `VPV` analogue in
[CookNguyen2010] (Sept. 3, 2008 draft), §8B). -/
@[expose] noncomputable def pv1OpenPindAxiom {k : ℕ} (f : PVFuncRel O (k + 1)) :
    (pvRelLang O).Sentence :=
  let y : (pvRelLang O).Term (Unit ⊕ Fin k) := Term.var (Sum.inl ())
  let p : Fin k → (pvRelLang O).Term (Unit ⊕ Fin k) := fun i => Term.var (Sum.inr i)
  let w := Term.func (pindWitF f) (finCons y p)
  closeAll (Unit ⊕ Fin k)
    ((∼((Term.func f (finCons pvZero p)).equal pvZero) ⊓
      (Term.func f (finCons y p)).equal pvZero) ⟹
      (∼((Term.func f (finCons (pvHalf w) p)).equal pvZero) ⊓
        (Term.func f (finCons w p)).equal pvZero))

/-- Purely universal relativized theory `PV₁(O)` ([Cook1975]; Buss 1986, §6.1; [Krajicek1995];
Jeřábek 2007, §1, pp. 3-4; compare two-sorted `VPV` in [CookNguyen2010] (Sept. 3, 2008 draft),
§8B): base axioms, directly included `(ls2ToPVRelLHom O).onSentence '' basicTheory` axioms (not
derived from Cobham equations and open-`PIND`), Cobham equations, and universal open-`PIND`
axioms. Imposes no `{0, 1}`-range or polynomial output-length bounding axioms on oracle symbols `O`,
so polynomial-time / polynomial-growth correspondence with Jeřábek's `PV₁(α)` (p. 4) holds for
empty `O` or polynomially length-bounded oracle interpretations. -/
@[expose] noncomputable def pv1RelTheory : (pvRelLang O).Theory :=
  Set.range (pv1BaseAxiom O) ∪
    (ls2ToPVRelLHom O).onSentence '' basicTheory ∪
    { ψ | ∃ (n : ℕ) (i : Fin n), ψ = pv1ProjAxiom O i } ∪
    { ψ | ∃ (m n : ℕ) (f : PVFuncRel O m) (gs : Fin m → PVFuncRel O n),
        ψ = pv1CompAxiom O f gs } ∪
    { ψ | ∃ (n : ℕ) (g : PVFuncRel O n) (h0 h1 : PVFuncRel O (n + 2)) (b : PVFuncRel O (n + 1)),
        ψ = pv1LimRecZeroAxiom O g h0 h1 b ∨
        ψ = pv1LimRecS0Axiom O g h0 h1 b ∨
        ψ = pv1LimRecS1Axiom O g h0 h1 b } ∪
    { ψ | ∃ (k : ℕ) (f : PVFuncRel O (k + 1)), ψ = pv1OpenPindAxiom O f }

/-- Unrelativized universal theory `PV₁`. -/
noncomputable abbrev pv1Theory : pvLang.Theory := pv1RelTheory (fun _ => PEmpty)
end PV1Axioms

private lemma isUniversal_onBoundedFormula {L₁ L₂ : Language.{0, 0}} (g : L₁ →ᴸ L₂)
    {α : Type} {n : ℕ} {φ : L₁.BoundedFormula α n} (h : φ.IsUniversal) :
    (g.onBoundedFormula φ).IsUniversal := by
  induction h with
  | of_isQF hqf =>
    exact (Cslib.ForMathlib.FirstOrder.Language.BoundedFormula.IsQF.onBoundedFormula hqf g)
      |>.isUniversal
  | all _ ih => exact ih.all

/-- `pv1RelTheory O` is a purely universal first-order theory. -/
instance isUniversal_pv1RelTheory (O : ℕ → Type) : (pv1RelTheory O).IsUniversal := by
  have hE {α} (a b : (pvRelLang O).Term α) : (a.equal b).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have hL {α} (a b : (pvRelLang O).Term α) : (pvLe a b).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hI {α} {a b : (pvRelLang O).Formula α} (ha : a.IsQF) (hb : b.IsQF) :
      (a.iff b).IsQF := (ha.imp hb).inf (hb.imp ha)
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with (((((hBase | hBasic) | hProj) | hComp) | hRec) | hPind)
  · rcases hBase with ⟨k, rfl⟩
    fin_cases k <;> exact isUniversal_closeAll _ (by
      first
      | exact hE _ _
      | exact (hE _ _).not
      | exact (hE _ _).sup (hE _ _)
      | exact (hE _ _).imp (hE _ _)
      | exact hI (hE _ _).not (hE _ _)
      | exact hI (hE _ _).not ((hL _ _).inf (hE _ _).not))
  · rcases hBasic with ⟨ψ, hψ, rfl⟩
    exact isUniversal_onBoundedFormula (ls2ToPVRelLHom O)
      ((isUniversal_basicRelTheory (fun _ => PEmpty)).isUniversal_of_mem hψ)
  · rcases hProj with ⟨_, _, rfl⟩
    exact isUniversal_closeAll _ (hE _ _)
  · rcases hComp with ⟨_, _, _, _, rfl⟩
    exact isUniversal_closeAll _ (hE _ _)
  · rcases hRec with ⟨_, _, _, _, _, rfl | rfl | rfl⟩
    · exact isUniversal_closeAll _ (hE _ _)
    · exact isUniversal_closeAll _ ((hE _ _).not.imp (hE _ _))
    · exact isUniversal_closeAll _ (hE _ _)
  · rcases hPind with ⟨_, _, rfl⟩
    exact isUniversal_closeAll _
      (((hE _ _).not.inf (hE _ _)).imp ((hE _ _).not.inf (hE _ _)))

/-- Standard `ℕ` correctness of the open-`PIND` witness function `pindWitF f`. -/
theorem natEvalPV_pindWitF {O : ℕ → Type} (oInterp : ∀ {n : ℕ}, O n → (Fin n → ℕ) → ℕ)
    {k : ℕ} (f : PVFuncRel O (k + 1)) (p : Fin k → ℕ) (y : ℕ) :
    natEvalPV oInterp (pindWitF f) (finCons y p) ≤ y ∧
      (natEvalPV oInterp f (finCons 0 p) ≠ 0 → natEvalPV oInterp f (finCons y p) = 0 →
        natEvalPV oInterp f (finCons (natEvalPV oInterp (pindWitF f) (finCons y p) / 2) p) ≠ 0 ∧
        natEvalPV oInterp f (finCons (natEvalPV oInterp (pindWitF f) (finCons y p)) p) = 0) := by
  induction y using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      have h0 : natEvalPV oInterp (pindWitF f) (finCons 0 p) = 0 := by
        change natLimRecAux _ _ _ _ p 0 = 0
        rw [natLimRecAux_zero]
        rfl
      rw [h0]
      exact ⟨le_refl 0, fun hne heq => absurd heq hne⟩
    · obtain ⟨hrle, hrih⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))
      have heval : natEvalPV oInterp (pindWitF f) (finCons n p) =
          min (if natEvalPV oInterp f (finCons (n / 2) p) = 0 then
              natEvalPV oInterp (pindWitF f) (finCons (n / 2) p)
            else if natEvalPV oInterp f (finCons n p) = 0 then n
            else natEvalPV oInterp (pindWitF f) (finCons (n / 2) p)) n := by
        change natLimRecAux _ _ _ _ (Fin.tail (finCons n p)) n = _
        rw [Fin.tail_cons, natLimRecAux_ne_zero _ _ _ _ _ hn]
        have hcomp (u r : ℕ) :
            (fun j : Fin (k + 1) => natEvalPV oInterp
              (finCons (PVFuncRel.proj 0) (fun i : Fin k => PVFuncRel.proj i.succ.succ) j)
              (finCons u (finCons r p))) = finCons u p :=
          funext fun j => Fin.cases rfl (fun _ => rfl) j
        have hcompS (s : PVFuncRel O 1) (u r : ℕ) :
            (fun j : Fin (k + 1) => natEvalPV oInterp
              (finCons (PVFuncRel.comp s ![PVFuncRel.proj 0])
                (fun i : Fin k => PVFuncRel.proj i.succ.succ) j)
              (finCons u (finCons r p))) = finCons (natEvalPV oInterp s ![u]) p :=
          funext fun j => Fin.cases
            (congrArg (natEvalPV oInterp s) (funext fun | ⟨0, _⟩ => rfl)) (fun _ => rfl) j
        have hrec : natLimRecAux (natEvalPV oInterp (pvConst0 k))
            (natEvalPV oInterp (pindWitStepF f .s0)) (natEvalPV oInterp (pindWitStepF f .s1))
            (natEvalPV oInterp (.proj 0)) p (n / 2) =
            natEvalPV oInterp (pindWitF f) (finCons (n / 2) p) := rfl
        rw [hrec]
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte, pindWitStepF, natEvalPV, pvComp3, pvComp1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, finCons_zero, finCons_one, hcomp, hcompS,
            show 2 * (n / 2) = n by omega]
        · simp only [hev, ↓reduceIte, pindWitStepF, natEvalPV, pvComp3, pvComp1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, finCons_zero, finCons_one, hcomp, hcompS,
            show 2 * (n / 2) + 1 = n by omega]
      rw [heval]
      refine ⟨Nat.min_le_right _ _, fun h0 hfn => ?_⟩
      by_cases hfhalf : natEvalPV oInterp f (finCons (n / 2) p) = 0
      · rw [ite_eq_left_iff.mpr (fun hn' => absurd hfhalf hn'),
          Nat.min_eq_left (le_trans hrle (Nat.div_le_self n 2))]
        exact hrih h0 hfhalf
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hfhalf),
          ite_eq_left_iff.mpr (fun hn' => absurd hfn hn'), min_self]
        exact ⟨hfhalf, hfn⟩

/-- Standard `ℕ` models `pv1RelTheory O` for arbitrary oracle function interpretations `oInterp`
(no `{0, 1}`-range or polynomial output-length bound is enforced by `pv1RelTheory O`). -/
theorem nat_models_pv1RelTheory {O : ℕ → Type}
    (oInterp : ∀ {n : ℕ}, O n → (Fin n → ℕ) → ℕ) :
    @Theory.Model (pvRelLang O) ℕ (natPVRelStructure oInterp) (pv1RelTheory O) := by
  let _ : (pvRelLang O).Structure ℕ := natPVRelStructure oInterp
  let _ : ls2Lang.Structure ℕ := natLS2Structure
  have _ : (ls2ToPVRelLHom O).IsExpansionOn ℕ := {
    map_onFunction := fun f v => by
      cases f with
      | zero | half | smash => rfl
      | succ => exact natEvalPV_pvSuccF oInterp v
      | add => exact natEvalPV_pvAddF oInterp v
      | mul => exact natEvalPV_pvMulF oInterp v
      | len => exact natEvalPV_pvLenF oInterp v
    map_onRelation := fun r _ => by
      cases r with | le => rfl | oracle e => exact PEmpty.elim e }
  have hmin (a b : ℕ) : (if (if a < b then 1 else 0) = 0 then b else a) = min a b := by
    by_cases h : a < b
    · simp [h, Nat.min_eq_left (le_of_lt h)]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
  rw [Theory.model_iff]
  rintro φ (((((hBase | hBasic) | hProj) | hComp) | hRec) | hPind)
  · rcases hBase with ⟨k, rfl⟩
    fin_cases k <;>
      fo_simp [pv1BaseAxiom, pvZ, pvS0Val, pvS1Val, pvOneVal, pvHalfVal, pvCondVal, pvEqVal,
        pvLessVal, pvLeRel, Structure.funMap, Structure.RelMap, natPVRelStructure, natEvalPV]
    all_goals try exact fun _ h => by simp [h]
    all_goals try exact fun _ => by omega
    · exact fun v => by by_cases h : v 0 = v 1 <;> simp [h]
    · exact fun v => by by_cases h : v 0 < v 1 <;> simp [h] <;> omega
  · rcases hBasic with ⟨ψ, hψ, rfl⟩
    rw [LHom.realize_onSentence (M := ℕ) (ls2ToPVRelLHom O) ψ]
    exact (Theory.model_iff basicTheory).mp nat_models_basicTheory ψ hψ
  · rcases hProj with ⟨_, _, rfl⟩
    fo_simp [pv1ProjAxiom, Term.realize_func, Term.realize_var, Structure.funMap,
      natPVRelStructure, natEvalPV]
  · rcases hComp with ⟨_, _, _, _, rfl⟩
    fo_simp [pv1CompAxiom, Term.realize_func, Term.realize_var, Structure.funMap,
      natPVRelStructure, natEvalPV]
  · rcases hRec with ⟨_, g, h0, h1, b, rfl | rfl | rfl⟩
    · fo_simp [pv1LimRecZeroAxiom, Term.realize_func, Term.realize_var, realize_finCons,
        finCons_zero, Structure.funMap, natPVRelStructure, natEvalPV, pvZ, natLimRecAux_zero,
        Fin.tail_cons]
    · fo_simp [pv1LimRecS0Axiom, Term.realize_func, Term.realize_var, realize_finCons,
        finCons_zero, pvZ, pvS0Val, pvMinVal, pvCondVal, pvLessVal, Structure.funMap,
        natPVRelStructure, natEvalPV, Fin.tail_cons]
      intro v hv
      rw [natLimRecAux_ne_zero _ _ _ _ _ (by omega : 2 * v (Sum.inl ()) ≠ 0)]
      simp only [show 2 * v (Sum.inl ()) / 2 = v (Sum.inl ()) by omega,
        show 2 * v (Sum.inl ()) % 2 = 0 by omega, ↓reduceIte, hmin]
    · fo_simp [pv1LimRecS1Axiom, Term.realize_func, Term.realize_var, realize_finCons,
        finCons_zero, pvZ, pvS1Val, pvMinVal, pvCondVal, pvLessVal, Structure.funMap,
        natPVRelStructure, natEvalPV, Fin.tail_cons]
      intro v
      rw [natLimRecAux_ne_zero _ _ _ _ _ (by omega : 2 * v (Sum.inl ()) + 1 ≠ 0)]
      simp only [show (2 * v (Sum.inl ()) + 1) / 2 = v (Sum.inl ()) by omega,
        show (2 * v (Sum.inl ()) + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        hmin]
  · rcases hPind with ⟨_, f, rfl⟩
    fo_simp [pv1OpenPindAxiom, Term.realize_func, Term.realize_var, realize_finCons, pvZ,
      pvHalfVal, Structure.funMap, natPVRelStructure, natEvalPV]
    exact fun v ⟨h0, hy⟩ =>
      (natEvalPV_pindWitF oInterp f (fun i => v (Sum.inr i)) (v (Sum.inl ()))).2 h0 hy

/-- Standard `ℕ` models unrelativized `pv1Theory`. -/
theorem nat_models_pv1Theory : @Theory.Model pvLang ℕ natPVStructure pv1Theory :=
  nat_models_pv1RelTheory _

/-! ### 4. Axiomatized `BASIC` Reduct and Core `PV₁(O)` Model Lemmas -/

section PV1ModelProps
variable {O : ℕ → Type} {M : Type*} [(pvRelLang O).Structure M] [hM : M ⊨ pv1RelTheory O]

/-- Every model of `pv1RelTheory O` models `BASIC` via the `L_{S_2}` reduct `ls2ToPVRelLHom O`
(direct axiom-membership projection from `(ls2ToPVRelLHom O).onSentence '' basicTheory` included in
`pv1RelTheory O`; deriving `BASIC` solely from Cobham's defining equations and open-`PIND` as in
Buss (1986) §6.1, printed p. 105, remains open). -/
theorem pv1Rel_models_basicTheory :
    @Theory.Model ls2Lang M ((ls2ToPVRelLHom O).reduct M) basicTheory := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : (ls2ToPVRelLHom O).IsExpansionOn M := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [Theory.model_iff]
  intro ψ hψ
  rw [← LHom.realize_onSentence (M := M) (ls2ToPVRelLHom O) ψ]
  exact (Theory.model_iff (pv1RelTheory O)).mp hM _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ ⟨ψ, hψ, rfl⟩)))))

private lemma pv1_base {V : Type} [Finite V] {φ : (pvRelLang O).Formula V}
    (k : Fin 11) (hk : pv1BaseAxiom O k = closeAll V φ) (v : V → M) : φ.Realize v :=
  (realize_closeAll V φ).mp (hk ▸ (Theory.model_iff (pv1RelTheory O)).mp hM _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ ⟨k, rfl⟩)))))) v

/-- `1 ≠ 0` in every model of `PV₁(O)`. -/
theorem pv1_one_ne_zero : pvOneVal (O := O) (M := M) ≠ pvZ (O := O) := by
  simpa using pv1_base (O := O) 0 rfl Empty.elim
/-- `s₀(0) = 0` in every model of `PV₁(O)`. -/
@[simp, scoped grind =] theorem pv1_s0_zero :
    pvS0Val (O := O) (pvZ (O := O) : M) = pvZ (O := O) := by
  simpa using pv1_base (O := O) 1 rfl Empty.elim
/-- `⌊0 / 2⌋ = 0` in every model of `PV₁(O)`. -/
@[simp, scoped grind =] theorem pv1_half_zero :
    pvHalfVal (O := O) (pvZ (O := O) : M) = pvZ (O := O) := by
  simpa using pv1_base (O := O) 2 rfl Empty.elim
/-- `⌊s₀(x) / 2⌋ = x` in every model of `PV₁(O)`. -/
@[simp, scoped grind =] theorem pv1_half_s0 (x : M) :
    pvHalfVal (O := O) (pvS0Val (O := O) x) = x := by
  simpa using pv1_base (O := O) 3 rfl ![x]
/-- `⌊s₁(x) / 2⌋ = x` in every model of `PV₁(O)`. -/
@[simp, scoped grind =] theorem pv1_half_s1 (x : M) :
    pvHalfVal (O := O) (pvS1Val (O := O) x) = x := by
  simpa using pv1_base (O := O) 4 rfl ![x]
/-- `s₀(x) ≠ s₁(y)` in every model of `PV₁(O)`. -/
theorem pv1_s0_ne_s1 (x y : M) : pvS0Val (O := O) x ≠ pvS1Val (O := O) y := by
  simpa using pv1_base (O := O) 5 rfl ![x, y]
/-- Binary dichotomy `x = s₀(⌊x/2⌋) ∨ x = s₁(⌊x/2⌋)` in every model of `PV₁(O)`. -/
theorem pv1_half_dichotomy (x : M) :
    x = pvS0Val (O := O) (pvHalfVal (O := O) x) ∨ x = pvS1Val (O := O) (pvHalfVal (O := O) x) := by
  simpa using pv1_base (O := O) 6 rfl ![x]
/-- `cond(0, a, b) = b` in every model of `PV₁(O)`. -/
theorem pv1_cond_zero {c a b : M} (hc : c = pvZ (O := O)) : pvCondVal (O := O) c a b = b := by
  simpa [hc, Matrix.cons_val_two] using pv1_base (O := O) 7 rfl ![c, a, b]
/-- `cond(c, a, b) = a` when `c ≠ 0` in every model of `PV₁(O)`. -/
theorem pv1_cond_ne_zero {c a b : M} (hc : c ≠ pvZ (O := O)) : pvCondVal (O := O) c a b = a := by
  simpa [hc, Matrix.cons_val_two] using pv1_base (O := O) 8 rfl ![c, a, b]
/-- `eq(x, y) ≠ 0 ↔ x = y` in every model of `PV₁(O)`. -/
theorem pv1_eq_ne_zero_iff (x y : M) : pvEqVal (O := O) x y ≠ pvZ (O := O) ↔ x = y := by
  simpa using pv1_base (O := O) 9 rfl ![x, y]
/-- `less(x, y) ≠ 0 ↔ x ≤ y ∧ x ≠ y` in every model of `PV₁(O)`. -/
theorem pv1_less_ne_zero_iff (x y : M) :
    pvLessVal (O := O) x y ≠ pvZ (O := O) ↔ pvLeRel (O := O) x y ∧ x ≠ y := by
  simpa using pv1_base (O := O) 10 rfl ![x, y]

/-- Projection equation `proj i v = v i` in every model of `PV₁(O)`. -/
@[simp] theorem pv1_proj {n : ℕ} (i : Fin n) (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (PVFuncRel.proj i) v = v i := by
  have h := (Theory.model_iff (pv1RelTheory O)).mp hM (pv1ProjAxiom O i)
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ ⟨n, i, rfl⟩))))
  have h' := (realize_closeAll (Fin n) _).mp h v
  fo_simp [Term.realize_func, Term.realize_var] at h'
  exact h'

/-- Composition equation `comp f gs v = f (gs · v)` in every model of `PV₁(O)`. -/
theorem pv1_comp {m n : ℕ} (f : PVFuncRel O m) (gs : Fin m → PVFuncRel O n) (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (PVFuncRel.comp f gs) v =
      Structure.funMap (L := pvRelLang O) f
        (fun j => Structure.funMap (L := pvRelLang O) (gs j) v) := by
  have h := (Theory.model_iff (pv1RelTheory O)).mp hM (pv1CompAxiom O f gs)
    (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ ⟨m, n, f, gs, rfl⟩)))
  have h' := (realize_closeAll (Fin n) _).mp h v
  fo_simp [Term.realize_func, Term.realize_var] at h'
  exact h'

/-- Evaluation of `pvConst0` in any model of `PV₁(O)`. -/
@[simp] theorem pv1_const0 {n : ℕ} (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (pvConst0 n) v = pvZ (O := O) := by
  rw [pvConst0, pv1_comp]
  exact congrArg _ (Subsingleton.elim _ _)
/-- Evaluation of `pvConst1` in any model of `PV₁(O)`. -/
@[simp] theorem pv1_const1 {n : ℕ} (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (pvConst1 n) v = pvOneVal (O := O) := by
  rw [pvConst1, pv1_comp]
  exact congrArg (Structure.funMap (L := pvRelLang O) PVFuncRel.s1)
    (funext fun | ⟨0, _⟩ => pv1_const0 v)
/-- Evaluation of unary composition `pvComp1` in any model of `PV₁(O)`. -/
@[simp] theorem pv1_comp1 {n : ℕ} (f : PVFuncRel O 1) (g : PVFuncRel O n) (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (pvComp1 f g) v =
      Structure.funMap (L := pvRelLang O) f ![Structure.funMap (L := pvRelLang O) g v] := by
  rw [pvComp1, pv1_comp]
  exact congrArg (Structure.funMap (L := pvRelLang O) f) (funext fun | ⟨0, _⟩ => rfl)
/-- Evaluation of binary composition `pvComp2` in any model of `PV₁(O)`. -/
@[simp] theorem pv1_comp2 {n : ℕ} (f : PVFuncRel O 2) (g₁ g₂ : PVFuncRel O n)
    (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (pvComp2 f g₁ g₂) v =
      Structure.funMap (L := pvRelLang O) f
        ![Structure.funMap (L := pvRelLang O) g₁ v, Structure.funMap (L := pvRelLang O) g₂ v] := by
  rw [pvComp2, pv1_comp]
  exact congrArg (Structure.funMap (L := pvRelLang O) f)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Evaluation of ternary composition `pvComp3` in any model of `PV₁(O)`. -/
@[simp] theorem pv1_comp3 {n : ℕ} (f : PVFuncRel O 3) (g₁ g₂ g₃ : PVFuncRel O n)
    (v : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (pvComp3 f g₁ g₂ g₃) v =
      Structure.funMap (L := pvRelLang O) f
        ![Structure.funMap (L := pvRelLang O) g₁ v, Structure.funMap (L := pvRelLang O) g₂ v,
          Structure.funMap (L := pvRelLang O) g₃ v] := by
  rw [pvComp3, pv1_comp]
  exact congrArg (Structure.funMap (L := pvRelLang O) f)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

private lemma pv1_mem_limRec {n : ℕ} (g : PVFuncRel O n) (h0 h1 : PVFuncRel O (n + 2))
    (b : PVFuncRel O (n + 1)) (ψ : (pvRelLang O).Sentence)
    (hψ : ψ = pv1LimRecZeroAxiom O g h0 h1 b ∨ ψ = pv1LimRecS0Axiom O g h0 h1 b ∨
      ψ = pv1LimRecS1Axiom O g h0 h1 b) : M ⊨ ψ :=
  (Theory.model_iff (pv1RelTheory O)).mp hM ψ
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨n, g, h0, h1, b, hψ⟩))

/-- Evaluation of `limRec` at `0` in any model of `PV₁(O)`. -/
theorem pv1_limRec_zero {n : ℕ} (g : PVFuncRel O n) (h0 h1 : PVFuncRel O (n + 2))
    (b : PVFuncRel O (n + 1)) (p : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g h0 h1 b)
      (finCons (pvZ (O := O)) p) = Structure.funMap (L := pvRelLang O) g p := by
  have h := (realize_closeAll (Fin n) _).mp
    (pv1_mem_limRec (O := O) (M := M) g h0 h1 b (pv1LimRecZeroAxiom O g h0 h1 b) (Or.inl rfl)) p
  fo_simp [Term.realize_func, Term.realize_var, realize_finCons] at h
  exact h

/-- Evaluation of `limRec` at `s₀(x)` (`x ≠ 0`) in any model of `PV₁(O)`. -/
theorem pv1_limRec_s0 {n : ℕ} (g : PVFuncRel O n) (h0 h1 : PVFuncRel O (n + 2))
    (b : PVFuncRel O (n + 1)) {x : M} (hx : x ≠ pvZ (O := O)) (p : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g h0 h1 b)
      (finCons (pvS0Val (O := O) x) p) =
      pvMinVal (O := O) (Structure.funMap (L := pvRelLang O) h0
        (finCons x (finCons (Structure.funMap (L := pvRelLang O)
          (PVFuncRel.limRec g h0 h1 b) (finCons x p)) p)))
        (Structure.funMap (L := pvRelLang O) b (finCons (pvS0Val (O := O) x) p)) := by
  have h := (realize_closeAll (Unit ⊕ Fin n) _).mp
    (pv1_mem_limRec (O := O) (M := M) g h0 h1 b (pv1LimRecS0Axiom O g h0 h1 b)
      (Or.inr (Or.inl rfl))) (Sum.elim (fun _ => x) p)
  fo_simp [Term.realize_func, Term.realize_var, realize_finCons] at h
  exact h hx

/-- Evaluation of `limRec` at `s₁(x)` in any model of `PV₁(O)`. -/
theorem pv1_limRec_s1 {n : ℕ} (g : PVFuncRel O n) (h0 h1 : PVFuncRel O (n + 2))
    (b : PVFuncRel O (n + 1)) (x : M) (p : Fin n → M) :
    Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g h0 h1 b)
      (finCons (pvS1Val (O := O) x) p) =
      pvMinVal (O := O) (Structure.funMap (L := pvRelLang O) h1
        (finCons x (finCons (Structure.funMap (L := pvRelLang O)
          (PVFuncRel.limRec g h0 h1 b) (finCons x p)) p)))
        (Structure.funMap (L := pvRelLang O) b (finCons (pvS1Val (O := O) x) p)) := by
  have h := (realize_closeAll (Unit ⊕ Fin n) _).mp
    (pv1_mem_limRec (O := O) (M := M) g h0 h1 b (pv1LimRecS1Axiom O g h0 h1 b)
      (Or.inr (Or.inr rfl))) (Sum.elim (fun _ => x) p)
  fo_simp [Term.realize_func, Term.realize_var, realize_finCons] at h
  exact h

/-- `x ≤ y ↔ less(y, x) = 0` in every model of `PV₁(O)`. -/
theorem pv1_le_iff_less_eq_zero (x y : M) :
    pvLeRel (O := O) x y ↔ pvLessVal (O := O) y x = pvZ (O := O) := by
  let _ : ls2Lang.Structure M := (ls2ToPVRelLHom O).reduct M
  have _ : M ⊨ basicTheory := pv1Rel_models_basicTheory
  constructor
  · intro hxy
    by_contra hne
    obtain ⟨hyx, hyne⟩ := (pv1_less_ne_zero_iff (O := O) y x).mp hne
    exact hyne (basic_le_antisymm (R := fun _ => PEmpty) hyx hxy)
  · intro h0
    rcases basic_le_total (R := fun _ => PEmpty) y x with hxy | hyx
    · exact hxy
    · by_cases heq : y = x
      · exact heq ▸ basic_le_refl (R := fun _ => PEmpty) x
      · exact absurd h0 ((pv1_less_ne_zero_iff (O := O) y x).mpr ⟨hyx, heq⟩)

/-- `min(a, b) = a` when `a ≤ b` in every model of `PV₁(O)`. -/
theorem pv1_min_eq_left {a b : M} (h : pvLeRel (O := O) a b) :
    pvMinVal (O := O) a b = a := by
  by_cases heq : a = b
  · subst heq
    by_cases hl : pvLessVal (O := O) a a = pvZ (O := O)
    · exact pv1_cond_zero hl
    · exact pv1_cond_ne_zero hl
  · exact pv1_cond_ne_zero ((pv1_less_ne_zero_iff a b).mpr ⟨h, heq⟩)

/-- Branching helper for evaluating `limRec` at a nonzero argument `w` in `PV₁(O)`. -/
theorem pv1_limRec_cases {n : ℕ} (g : PVFuncRel O n)
    (hStep : PVFuncRel O 1 → PVFuncRel O (n + 2)) (b : PVFuncRel O (n + 1)) {w : M}
    (hw : w ≠ pvZ (O := O)) (p : Fin n → M) {P : M → Prop}
    (h : ∀ s : PVFuncRel O 1,
      Structure.funMap (L := pvRelLang O) s ![pvHalfVal (O := O) w] = w →
      let val := Structure.funMap (L := pvRelLang O) (hStep s)
        (finCons (pvHalfVal (O := O) w)
          (finCons (Structure.funMap (L := pvRelLang O)
            (PVFuncRel.limRec g (hStep .s0) (hStep .s1) b)
            (finCons (pvHalfVal (O := O) w) p)) p))
      pvLeRel (O := O) val (Structure.funMap (L := pvRelLang O) b (finCons w p)) ∧ P val) :
    P (Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g (hStep .s0) (hStep .s1) b)
      (finCons w p)) := by
  rcases pv1_half_dichotomy (O := O) w with hev | hod
  · have hhne : pvHalfVal (O := O) w ≠ pvZ (O := O) :=
      fun hz => hw (hev.trans (by rw [hz, pv1_s0_zero]))
    obtain ⟨hle, hp⟩ := h .s0 hev.symm
    have h0 := pv1_limRec_s0 g (hStep .s0) (hStep .s1) b hhne p
    rw [← hev, pv1_min_eq_left hle] at h0
    rw [h0]
    exact hp
  · obtain ⟨hle, hp⟩ := h .s1 hod.symm
    have h0 := pv1_limRec_s1 g (hStep .s0) (hStep .s1) b (pvHalfVal (O := O) w) p
    rw [← hod, pv1_min_eq_left hle] at h0
    rw [h0]
    exact hp

/-- Unfolding a parity-uniform `limRec` at nonzero `w` when the step value is within the bound. -/
theorem pv1_limRec_eq_step {n : ℕ} (g : PVFuncRel O n) (h : PVFuncRel O (n + 2))
    (b : PVFuncRel O (n + 1)) {w : M} (hw : w ≠ pvZ (O := O)) (p : Fin n → M)
    (hle : pvLeRel (O := O)
      (Structure.funMap (L := pvRelLang O) h
        (finCons (pvHalfVal (O := O) w)
          (finCons (Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g h h b)
            (finCons (pvHalfVal (O := O) w) p)) p)))
      (Structure.funMap (L := pvRelLang O) b (finCons w p))) :
    Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g h h b) (finCons w p) =
      Structure.funMap (L := pvRelLang O) h
        (finCons (pvHalfVal (O := O) w)
          (finCons (Structure.funMap (L := pvRelLang O) (PVFuncRel.limRec g h h b)
            (finCons (pvHalfVal (O := O) w) p)) p)) :=
  pv1_limRec_cases g (fun _ => h) b hw p (P := (· = _)) fun _ _ => ⟨hle, rfl⟩

/-- Functional open-`PIND` rule derived from `pv1OpenPindAxiom` in every model of `PV₁(O)`. -/
theorem pv1_openPind_func {k : ℕ} (f : PVFuncRel O (k + 1)) (p : Fin k → M)
    (h0 : Structure.funMap (L := pvRelLang O) f (finCons (pvZ (O := O)) p) ≠ pvZ (O := O))
    (hstep : ∀ x : M,
      Structure.funMap (L := pvRelLang O) f (finCons (pvHalfVal (O := O) x) p) ≠ pvZ (O := O) →
      Structure.funMap (L := pvRelLang O) f (finCons x p) ≠ pvZ (O := O))
    (y : M) : Structure.funMap (L := pvRelLang O) f (finCons y p) ≠ pvZ (O := O) := by
  intro hy
  have hax := (Theory.model_iff (pv1RelTheory O)).mp hM (pv1OpenPindAxiom O f)
    (Set.mem_union_right _ ⟨k, f, rfl⟩)
  have hw := (realize_closeAll (Unit ⊕ Fin k) _).mp hax (Sum.elim (fun _ => y) p)
  fo_simp [Term.realize_func, Term.realize_var, realize_finCons] at hw
  obtain ⟨hw1, hw2⟩ := hw ⟨h0, hy⟩
  exact hstep _ hw1 hw2

/-- `pvSuccF(0) = 1` in every model of `PV₁(O)`. -/
@[simp] theorem pv1_succ_zero :
    Structure.funMap (L := pvRelLang O) (pvSuccF (O := O)) (![pvZ (O := O)] : Fin 1 → M) =
      pvOneVal (O := O) := by
  have h0 := pv1_limRec_zero (O := O) (M := M) (pvConst1 0) (pvComp1 .s1 (.proj 0))
    (pvComp1 .s0 (.proj 1)) (pvComp2 .smash (pvConst1 1) (.proj 0)) Fin.elim0
  rw [show finCons (pvZ (O := O) (M := M)) Fin.elim0 = ![pvZ (O := O)] from
      funext fun | ⟨0, _⟩ => rfl, pv1_const1] at h0
  exact h0
end PV1ModelProps

end

end Cslib.Logic.BoundedArithmetic.SingleSorted
