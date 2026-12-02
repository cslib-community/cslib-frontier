/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.RAM.Cost
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# CostedIR core: a typed first-order language with declared cost annotations

Defines `CostedIR`, a typed first-order intermediate representation for pure expressions (`Expr`)
and for probabilistic computations with oracle access (`Comp`) over `Cslib.ProbComp` and
`Cslib.OracleComp`.

**Scope note (declared annotations, not running-time bounds):** `Expr.cost`, `Expr.costAt`,
`Comp.cost`, `Comp.costAt`, `Comp.queries` and `Comp.queriesAt` are declared annotations computed
from the syntax of a program. They are meant as the cost specification of a compilation into
`Cslib.WordRAM` in follow-up work. This module proves no running-time bound on any machine model
and no bound on the number of oracle calls or coin draws of an evaluation.

## Design overview

1. **Syntax and semantics are separate.** Types (`Ty B`), operation signatures (`OpSig B`),
   sampler signatures (`SampSig B`), oracle interface signatures (`IfaceSig B`), expressions
   (`Expr O Γ t`) and programs (`Comp O I Γ t`) depend only on sort tags `B : Type` and on the
   signatures `(O, I)`, never on carrier types or oracle implementations. Interpretations
   (`SortInterp`, `OpsInterp`, `SampInterp`, `IfaceInterp`) enter only in evaluation (`Expr.eval`,
   `Comp.eval`) and in the input-specialized annotations (`Expr.costAt`, `Comp.costAt`,
   `Comp.queriesAt`).
2. **Opaque sorts and finite maps.** A base sort `.base b` has no eliminator in `Expr` other than
   `Expr.op`. The map type `Ty.map cap k v` fixes the capacity `cap` in the type, and a map node
   carries a key equality test and a strict order `(eqE, ltE)` as expressions in
   `Expr O [k, k] .bool`, so no `Classical.decEq` on an opaque sort is needed. `Expr.eval` works
   on association lists clamped to `cap`, through the list operations `mapLookup` and `mSetVal`:
   a lookup returns the first matching entry among the first `cap` entries; an update of a
   present key removes its entries and puts the new entry at the front, so the order of the list
   changes; an update of an absent key adds the entry at the front below capacity and leaves the
   clamped list unchanged at capacity. On lists that satisfy `MapWellFormed`, under one comparator
   satisfying `LawfulMapOrd`, these operations obey the laws of a persistent dictionary up to
   `MapEquiv` (`MapWellFormed.mSetVal`, `mapLookup_mSetVal`, `MapEquiv.mSetVal`, all in
   `CslibFrontier/Computability/CostedIR/Widths.lean`), so the order of the list is not
   observable through `Expr.mGet` and `Expr.mSet`. The empty list is well-formed and updates
   keep a list well-formed; a map value that enters through the environment or is returned by
   an interpretation need not be well-formed, and the laws do not apply to it. The
   interpretations receive a map value as its list, so an atomic operation (`OpsInterp`), a
   sampler (`SampInterp`), and the encoding and decoding of an oracle query (`IfaceInterp`) can
   observe the order. A balanced-tree implementation in follow-up work therefore needs one
   consistent comparator per map, well-formed map values wherever they enter from outside, and
   interpretations that respect `MapEquiv`; its correctness is a statement up to `MapEquiv`,
   not an equality of lists.
3. **Every expression node is charged.** Each `Expr` constructor adds at least one unit to the
   cost of its subexpressions; in particular `Expr.op` adds `O.cost o + 1`. Operations declared
   at cost zero therefore cannot form arbitrarily long chains of constant cost.
4. **Input-specialized annotations.** `Expr.costAt`, `Comp.costAt` and `Comp.queriesAt` follow
   the branch taken at the environment `ρ` in conditionals and matches and evaluate `let`-bound
   values. Loop bodies stay charged with their static annotation. A `Comp.bind` specializes its
   continuation only when `Comp.pureEval?` returns the value of its first part; otherwise the
   continuation is charged with its static annotation.
5. **Query annotations are syntactic weights.** `Comp.queries` and `Comp.queriesAt` add a weight
   `w g` for each query node and `ws s` for each sampler node on a path. They do not count the
   coin draws that a sampler or the forwarding of a coin draw makes.

## Main definitions

- `Ty`, `Var`, `OpSig`, `SampSig`, `IfaceSig`: types, variables and signatures.
- `Expr`, `Comp`, `MapKeyOrd`: expressions, programs and bundled key comparators.
- `Expr.cost`, `Comp.cost`, `Comp.queries`: static annotations.
- `SortInterp`, `Ty.denote`, `Env`, `OpsInterp`, `SampInterp`, `IfaceInterp`: interpretations.
- `Expr.eval`, `Comp.eval`: evaluation into values and into `Cslib.OracleComp`.
- `mapLookup`, `mSetVal`: the list operations behind `Expr.mGet` and `Expr.mSet`.
- `Expr.costAt`, `Comp.pureEval?`, `Comp.costAt`, `Comp.queriesAt`: input-specialized annotations.

## Main results

- `Expr.costAt_le_cost`: the input-specialized cost of an expression is at most `Expr.cost`.
- `Comp.costAt_le_cost`: the input-specialized cost of a program is at most `Comp.cost`.
- `Comp.queriesAt_le_queries`: the input-specialized query weight is at most `Comp.queries`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Syntactic Types, Variables, and Signatures -/

/-- First-order value types over syntactic base-sort tags `B`. The map type `.map cap k v` carries
its capacity `cap` in the type, so every operation on a map uses the same capacity. -/
inductive Ty (B : Type) where
  /-- Opaque base sort indexed by `b : B`. -/
  | base (b : B)
  /-- Unit type. -/
  | unit
  /-- Boolean type. -/
  | bool
  /-- Natural number type. -/
  | nat
  /-- Optional value type. -/
  | opt (t : Ty B)
  /-- Product type. -/
  | prod (t u : Ty B)
  /-- Disjoint sum type. -/
  | sum (t u : Ty B)
  /-- Finite list type. -/
  | list (t : Ty B)
  /-- Finite map type with keys `k`, values `v` and at most `cap` entries. -/
  | map (cap : ℕ) (k v : Ty B)
  deriving DecidableEq, Repr

/-- Typed de Bruijn variables in context `Γ`. -/
inductive Var {B : Type} : List (Ty B) → Ty B → Type where
  /-- Innermost bound variable. -/
  | zero {Γ t} : Var (t :: Γ) t
  /-- Shifted variable in an extended context. -/
  | succ {Γ t u} : Var Γ t → Var (u :: Γ) t

/-- Purely syntactic signature of atomic operations over sort tags `B`.
Contains no `eval` field, so ASTs over `OpSig B` cannot depend on runtime primitive instances. -/
structure OpSig (B : Type) where
  /-- Index type of atomic operation tags. -/
  Op : Type
  /-- Domain type of each operation. -/
  dom : Op → Ty B
  /-- Codomain type of each operation. -/
  cod : Op → Ty B
  /-- Declared syntactic cost annotation of each operation. -/
  cost : Op → ℕ

/-- Purely syntactic signature of coin-only samplers over `B`. -/
structure SampSig (B : Type) where
  /-- Index type of sampler tags. -/
  Samp : Type
  /-- Input domain type of each sampler. -/
  sDom : Samp → Ty B
  /-- Output type of each sampler. -/
  sTy : Samp → Ty B
  /-- Declared syntactic cost annotation of each sampler. -/
  sCost : Samp → ℕ

/-- Empty sampler signature. -/
@[expose] def SampSig.empty (B : Type) : SampSig B where
  Samp := Empty
  sDom := Empty.elim
  sTy := Empty.elim
  sCost := Empty.elim

/-- Purely syntactic signature of an external oracle interface over `B`. -/
structure IfaceSig (B : Type) where
  /-- Index type of external oracle query tags. -/
  Tag : Type
  /-- Query domain type for each oracle tag. -/
  dom : Tag → Ty B
  /-- Response codomain type for each oracle tag. -/
  cod : Tag → Ty B
  /-- Declared cost annotation for invoking each oracle tag. -/
  qCost : Tag → ℕ
  /-- Coin-only internal samplers available under this interface. -/
  smp : SampSig B

/-- Coin-only interface signature (`Tag = Empty`) with samplers `X`. -/
@[expose] def IfaceSig.coinOnly {B : Type} (X : SampSig B) : IfaceSig B where
  Tag := Empty
  dom := Empty.elim
  cod := Empty.elim
  qCost := Empty.elim
  smp := X

/-! ## 2. Pure Expressions (`Expr`) and Syntactic Annotations -/

/-- Pure expressions over `O : OpSig B` in context `Γ`.
- `.base b` is eliminated only via `Expr.op`.
- Multiplication, division, and modulus use static constant operands (`mulK`, `divK`, `modK`).
- Map lookups (`mGet`) and updates (`mSet`) carry explicit key-equality and strict-order
  expressions `(eqE, ltE : Expr O [k, k] .bool)`, enforcing sort opacity without
  `Classical.decEq`; their capacity is the index `cap` of the map type `.map cap k v`. -/
inductive Expr {B : Type} (O : OpSig B) : List (Ty B) → Ty B → Type where
  /-- Variable reference. -/
  | var {Γ t} : Var Γ t → Expr O Γ t
  /-- Unit literal. -/
  | unit {Γ} : Expr O Γ .unit
  /-- Boolean literal. -/
  | bool {Γ} : Bool → Expr O Γ .bool
  /-- Natural number literal. -/
  | nat {Γ} : ℕ → Expr O Γ .nat
  /-- Natural number addition. -/
  | add {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .nat
  /-- Truncating natural number subtraction. -/
  | sub {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .nat
  /-- Multiplication by a static constant `k`. -/
  | mulK {Γ} : ℕ → Expr O Γ .nat → Expr O Γ .nat
  /-- Division by a static constant `k`. -/
  | divK {Γ} : ℕ → Expr O Γ .nat → Expr O Γ .nat
  /-- Modulo by a static constant `k`. -/
  | modK {Γ} : ℕ → Expr O Γ .nat → Expr O Γ .nat
  /-- Strict less-than comparison on naturals. -/
  | lt {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .bool
  /-- Equality test on naturals. -/
  | eqN {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .bool
  /-- Boolean negation. -/
  | not {Γ} : Expr O Γ .bool → Expr O Γ .bool
  /-- Boolean conjunction. -/
  | and {Γ} : Expr O Γ .bool → Expr O Γ .bool → Expr O Γ .bool
  /-- Conditional expression. -/
  | ite {Γ t} : Expr O Γ .bool → Expr O Γ t → Expr O Γ t → Expr O Γ t
  /-- Pair construction. -/
  | pair {Γ t u} : Expr O Γ t → Expr O Γ u → Expr O Γ (.prod t u)
  /-- First projection. -/
  | fst {Γ t u} : Expr O Γ (.prod t u) → Expr O Γ t
  /-- Second projection. -/
  | snd {Γ t u} : Expr O Γ (.prod t u) → Expr O Γ u
  /-- Left sum injection. -/
  | inl {Γ t u} : Expr O Γ t → Expr O Γ (.sum t u)
  /-- Right sum injection. -/
  | inr {Γ t u} : Expr O Γ u → Expr O Γ (.sum t u)
  /-- `Option.none` constructor. -/
  | none {Γ t} : Expr O Γ (.opt t)
  /-- `Option.some` constructor. -/
  | some {Γ t} : Expr O Γ t → Expr O Γ (.opt t)
  /-- Pattern match on `Option`. -/
  | caseOpt {Γ t u} : Expr O Γ (.opt t) → Expr O Γ u → Expr O (t :: Γ) u → Expr O Γ u
  /-- Pattern match on `Sum`. -/
  | caseSum {Γ t u v} : Expr O Γ (.sum t u) → Expr O (t :: Γ) v → Expr O (u :: Γ) v →
      Expr O Γ v
  /-- Local pure `let`-binding. -/
  | letE {Γ t u} : Expr O Γ t → Expr O (t :: Γ) u → Expr O Γ u
  /-- Application of an atomic operation from `O`. -/
  | op {Γ} (o : O.Op) : Expr O Γ (O.dom o) → Expr O Γ (O.cod o)
  /-- Empty list literal. -/
  | nil {Γ t} : Expr O Γ (.list t)
  /-- List cons. -/
  | cons {Γ t} : Expr O Γ t → Expr O Γ (.list t) → Expr O Γ (.list t)
  /-- List length. -/
  | len {Γ t} : Expr O Γ (.list t) → Expr O Γ .nat
  /-- Clamped prefix `take (min n K) l`. -/
  | take (K : ℕ) {Γ t} : Expr O Γ .nat → Expr O Γ (.list t) → Expr O Γ (.list t)
  /-- Clamped list append `(a ++ b).take K`. -/
  | appendL {Γ t} (K : ℕ) : Expr O Γ (.list t) → Expr O Γ (.list t) → Expr O Γ (.list t)
  /-- Bounded pure `find?` over the first `K` elements. -/
  | findB {Γ t} (K : ℕ) : Expr O Γ (.list t) → Expr O (t :: Γ) .bool → Expr O Γ (.opt t)
  /-- Bounded pure `any` over the first `K` elements. -/
  | anyB {Γ t} (K : ℕ) : Expr O Γ (.list t) → Expr O (t :: Γ) .bool → Expr O Γ .bool
  /-- Bounded pure `map` over the first `K` elements. -/
  | mapB {Γ t u} (K : ℕ) : Expr O Γ (.list t) → Expr O (t :: Γ) u → Expr O Γ (.list u)
  /-- Bounded pure `foldr` over the first `K` elements. -/
  | foldrB {Γ t u} (K : ℕ) : Expr O Γ (.list t) → Expr O Γ u → Expr O (t :: u :: Γ) u →
      Expr O Γ u
  /-- Empty map literal. -/
  | mEmpty {Γ cap k v} : Expr O Γ (.map cap k v)
  /-- Map lookup with explicit comparators `(eqE, ltE)`; the capacity comes from the type. -/
  | mGet {Γ cap k v} (eqE ltE : Expr O [k, k] .bool) :
      Expr O Γ (.map cap k v) → Expr O Γ k → Expr O Γ (.opt v)
  /-- Map insert or update with explicit comparators `(eqE, ltE)`; the capacity comes from the
  type. -/
  | mSet {Γ cap k v} (eqE ltE : Expr O [k, k] .bool) :
      Expr O Γ (.map cap k v) → Expr O Γ k → Expr O Γ v → Expr O Γ (.map cap k v)

section ExprHelpers

variable {B : Type} {O : OpSig B}

/-- De Bruijn variable `0` (innermost binder). -/
@[expose] def Expr.v0 {Γ t} : Expr O (t :: Γ) t := .var .zero

/-- De Bruijn variable `1`. -/
@[expose] def Expr.v1 {Γ t a} : Expr O (a :: t :: Γ) t := .var (.succ .zero)

/-- Reusable bundle of equality and strict-order expressions on the key type `k` of a map type
`.map cap k v`. -/
structure MapKeyOrd (O : OpSig B) (k : Ty B) where
  /-- Syntactic key-equality test in context `[k, k]`. -/
  eqE : Expr O [k, k] .bool
  /-- Syntactic strict key-order test in context `[k, k]`. -/
  ltE : Expr O [k, k] .bool

/-- Map lookup shorthand using `ord : MapKeyOrd O k`. -/
@[expose] def Expr.mapGet {Γ cap k v} (ord : MapKeyOrd O k)
    (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k) : Expr O Γ (.opt v) :=
  .mGet ord.eqE ord.ltE m key

/-- Map insert or update shorthand using `ord : MapKeyOrd O k`. -/
@[expose] def Expr.mapSet {Γ cap k v} (ord : MapKeyOrd O k)
    (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k) (val : Expr O Γ v) :
    Expr O Γ (.map cap k v) :=
  .mSet ord.eqE ord.ltE m key val

/-- Built-in key comparator on `.nat`. -/
@[expose] def MapKeyOrd.nat (O : OpSig B) : MapKeyOrd O .nat where
  eqE := .eqN .v0 .v1
  ltE := .lt .v0 .v1

end ExprHelpers

/-- Declared cost-annotation overhead of a map lookup at capacity `cap` (budgeted for a balanced
search tree whose height is at most twice the bit length of `cap`). -/
@[expose] def mapGetOverhead (cap eqCost ltCost : ℕ) : ℕ :=
  (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 4) + 1

/-- Declared cost-annotation overhead of a map update at capacity `cap` (budgeted for
path-copying insertion and rebalancing). -/
@[expose] def mapSetOverhead (cap eqCost ltCost : ℕ) : ℕ :=
  2 * (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 8) + 1

/-- Declared static cost annotation of an expression: branches take `max`, bounded list loops
multiply by `K`, and `.mGet`/`.mSet` add `mapGetOverhead` / `mapSetOverhead` at the capacity of
the map type. Every node adds at least one unit to the cost of its subexpressions; an atomic
operation adds its declared cost `O.cost o` and one more unit, so operations declared at cost
zero cannot form arbitrarily long chains of constant cost. This is a declared annotation, not a
running-time bound. -/
@[expose] def Expr.cost {B : Type} {O : OpSig B} : {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → ℕ
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .bool _ => 1
  | _, _, .nat n => RAM.bitLength n
  | _, _, .add a b => a.cost + b.cost + 1
  | _, _, .sub a b => a.cost + b.cost + 1
  | _, _, .mulK k a => a.cost + RAM.bitLength k
  | _, _, .divK k a => a.cost + RAM.bitLength k
  | _, _, .modK k a => a.cost + RAM.bitLength k
  | _, _, .lt a b => a.cost + b.cost + 1
  | _, _, .eqN a b => a.cost + b.cost + 1
  | _, _, .not a => a.cost + 1
  | _, _, .and a b => a.cost + b.cost + 1
  | _, _, .ite c a b => c.cost + max a.cost b.cost + 1
  | _, _, .pair a b => a.cost + b.cost + 1
  | _, _, .fst a => a.cost + 1
  | _, _, .snd a => a.cost + 1
  | _, _, .inl a => a.cost + 1
  | _, _, .inr a => a.cost + 1
  | _, _, .none => 1
  | _, _, .some a => a.cost + 1
  | _, _, .caseOpt e n s => e.cost + max n.cost s.cost + 1
  | _, _, .caseSum e l r => e.cost + max l.cost r.cost + 1
  | _, _, .letE e b => e.cost + b.cost + 1
  | _, _, .op o a => a.cost + O.cost o + 1
  | _, _, .nil => 1
  | _, _, .cons x l => x.cost + l.cost + 1
  | _, _, .len l => l.cost + 1
  | _, _, .take K n l => n.cost + l.cost + K + 1
  | _, _, .appendL K a b => a.cost + b.cost + K + 1
  | _, _, .findB K l p => l.cost + K * (p.cost + 1) + 1
  | _, _, .anyB K l p => l.cost + K * (p.cost + 1) + 1
  | _, _, .mapB K l f => l.cost + K * (f.cost + 1) + 1
  | _, _, .foldrB K l z f => l.cost + z.cost + K * (f.cost + 1) + 1
  | _, _, .mEmpty => 1
  | _, _, .mGet (cap := cap) eqE ltE m key =>
      m.cost + key.cost + mapGetOverhead cap eqE.cost ltE.cost
  | _, _, .mSet (cap := cap) eqE ltE m key val =>
      m.cost + key.cost + val.cost + mapSetOverhead cap eqE.cost ltE.cost

/-! ## 3. Monadic Programs (`Comp`) and Syntactic Annotations -/

/-- Monadic programs over syntactic `(O : OpSig B)` and `(I : IfaceSig B)`. -/
inductive Comp {B : Type} (O : OpSig B) (I : IfaceSig B) : List (Ty B) → Ty B → Type where
  /-- Pure return. -/
  | ret {Γ t} : Expr O Γ t → Comp O I Γ t
  /-- Monadic sequencing. -/
  | bind {Γ t u} : Comp O I Γ t → Comp O I (t :: Γ) u → Comp O I Γ u
  /-- Monadic conditional. -/
  | ite {Γ t} : Expr O Γ .bool → Comp O I Γ t → Comp O I Γ t → Comp O I Γ t
  /-- Monadic `Option` match. -/
  | caseOpt {Γ t u} : Expr O Γ (.opt t) → Comp O I Γ u → Comp O I (t :: Γ) u → Comp O I Γ u
  /-- Monadic `Sum` match. -/
  | caseSum {Γ t u v} : Expr O Γ (.sum t u) → Comp O I (t :: Γ) v → Comp O I (u :: Γ) v →
      Comp O I Γ v
  /-- Internal coin-only sampler invocation. -/
  | sample {Γ} (s : I.smp.Samp) : Expr O Γ (I.smp.sDom s) → Comp O I Γ (I.smp.sTy s)
  /-- External oracle query. -/
  | query {Γ} (g : I.Tag) : Expr O Γ (I.dom g) → Comp O I Γ (I.cod g)
  /-- Bounded `n`-step monadic iteration. -/
  | iter {Γ t} (n : ℕ) : Expr O Γ t → Comp O I (t :: Γ) t → Comp O I Γ t
  /-- Bounded monadic `find?` over the first `K` elements. -/
  | findM {Γ t} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) .bool → Comp O I Γ (.opt t)
  /-- Bounded monadic `any` over the first `K` elements. -/
  | anyM {Γ t} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) .bool → Comp O I Γ .bool
  /-- Bounded monadic `map` over the first `K` elements. -/
  | mapM {Γ t u} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) u → Comp O I Γ (.list u)
  /-- Bounded monadic scan marking the first matching element. -/
  | consumeFirstM {Γ t} (K : ℕ) : Expr O Γ (.list t) → Comp O I (t :: Γ) .bool →
      Expr O (t :: Γ) t → Comp O I Γ (.prod .bool (.list t))
  /-- Bounded monadic left fold over the first `K` elements. -/
  | foldM {Γ t u} (K : ℕ) : Expr O Γ (.list t) → Expr O Γ u → Comp O I (t :: u :: Γ) u →
      Comp O I Γ u

/-- Declared static worst-case cost annotation of a program. A `sample` or `query` node adds its
declared cost `sCost` or `qCost`, which may be zero, to the cost of its argument expression. This
is a declared annotation, not a running-time bound. -/
@[expose] def Comp.cost {B : Type} {O : OpSig B} {I : IfaceSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → ℕ
  | _, _, .ret e => e.cost + 1
  | _, _, .bind c k => c.cost + k.cost + 1
  | _, _, .ite b c d => b.cost + max c.cost d.cost + 1
  | _, _, .caseOpt e n s => e.cost + max n.cost s.cost + 1
  | _, _, .caseSum e l r => e.cost + max l.cost r.cost + 1
  | _, _, .sample s e => e.cost + I.smp.sCost s
  | _, _, .query g e => e.cost + I.qCost g
  | _, _, .iter n e body => e.cost + n * (body.cost + 1) + 1
  | _, _, .findM K l p => l.cost + K * (p.cost + 1) + 1
  | _, _, .anyM K l p => l.cost + K * (p.cost + 1) + 1
  | _, _, .mapM K l f => l.cost + K * (f.cost + 1) + 1
  | _, _, .consumeFirstM K l p mk => l.cost + K * (p.cost + mk.cost + 1) + 1
  | _, _, .foldM K l z f => l.cost + z.cost + K * (f.cost + 1) + 1

/-- Declared static query annotation of a program: the largest total of the syntactic weights
`w g` of the query nodes and `ws s` of the sampler nodes along a path, with loop bodies counted
once per iteration. It weighs syntactic invocations; it does not bound the number of coin draws
that a sampler, or the forwarding of a coin draw to the target interface, makes. -/
@[expose] def Comp.queries {B : Type} {O : OpSig B} {I : IfaceSig B}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → ℕ
  | _, _, .ret _ => 0
  | _, _, .bind c k => c.queries w ws + k.queries w ws
  | _, _, .ite _ c d => max (c.queries w ws) (d.queries w ws)
  | _, _, .caseOpt _ n s => max (n.queries w ws) (s.queries w ws)
  | _, _, .caseSum _ l r => max (l.queries w ws) (r.queries w ws)
  | _, _, .sample s _ => ws s
  | _, _, .query g _ => w g
  | _, _, .iter n _ body => n * body.queries w ws
  | _, _, .findM K _ p => K * p.queries w ws
  | _, _, .anyM K _ p => K * p.queries w ws
  | _, _, .mapM K _ f => K * f.queries w ws
  | _, _, .consumeFirstM K _ p _ => K * p.queries w ws
  | _, _, .foldM K _ _ f => K * f.queries w ws

/-! ## 4. Semantic Interpretations, Environments, and Evaluation -/

/-- Semantic interpretation of base-sort tags `B`: carrier types `den` and a size measure
`words`. -/
structure SortInterp (B : Type) where
  /-- Carrier type for each base sort tag. -/
  den : B → Type
  /-- Size measure on each base sort carrier. -/
  words : (b : B) → den b → ℕ

/-- Denotation of a first-order type `t : Ty B` under `S : SortInterp B`. A map type
`.map cap k v` denotes association lists `List (k.denote S × v.denote S)`. The capacity does not
change the carrier; it takes effect in `Expr.eval`, where a lookup reads at most `cap` entries
and an update returns at most `cap` entries. -/
@[expose, reducible] def Ty.denote {B : Type} (S : SortInterp B) : Ty B → Type
  | .base b => S.den b
  | .unit => Unit
  | .bool => Bool
  | .nat => ℕ
  | .opt t => Option (t.denote S)
  | .prod t u => t.denote S × u.denote S
  | .sum t u => t.denote S ⊕ u.denote S
  | .list t => List (t.denote S)
  | .map _ k v => List (k.denote S × v.denote S)

/-- Typed evaluation environment under `S : SortInterp B`. -/
inductive Env {B : Type} (S : SortInterp B) : List (Ty B) → Type where
  /-- Empty environment. -/
  | nil : Env S []
  /-- Extended environment binding the head variable. -/
  | cons {Γ t} : t.denote S → Env S Γ → Env S (t :: Γ)

/-- Variable lookup in a typed environment. -/
@[expose] def Env.get {B : Type} {S : SortInterp B} :
    {Γ : List (Ty B)} → {t : Ty B} → Env S Γ → Var Γ t → t.denote S
  | _, _, .cons x _, .zero => x
  | _, _, .cons _ ρ, .succ v => ρ.get v

/-- Semantic interpretation of `O : OpSig B` over `S : SortInterp B`. -/
structure OpsInterp {B : Type} (S : SortInterp B) (O : OpSig B) where
  /-- Pure evaluator for each atomic operation tag. -/
  eval : (o : O.Op) → (O.dom o).denote S → (O.cod o).denote S

/-- Semantic interpretation of coin-only samplers `X : SampSig B`. -/
structure SampInterp {B : Type} (S : SortInterp B) (X : SampSig B) where
  /-- Probabilistic `ProbComp` sampler for each sampler tag. -/
  samp : (s : X.Samp) → (X.sDom s).denote S → ProbComp ((X.sTy s).denote S)

/-- Semantic interpretation of `I : IfaceSig B` into target `OracleComp T`. -/
structure IfaceInterp {B : Type} (S : SortInterp B) (I : IfaceSig B)
    {ι : Type} (T : OracleSpec ι) where
  /-- Forwarder mapping a uniform coin draw `Fin (n + 1)` into the target `OracleComp T`. -/
  fwdU : (n : ℕ) → OracleComp T (Fin (n + 1))
  /-- Encodes a syntactic oracle tag and argument into a target query in `ι`. -/
  enc : (g : I.Tag) → (I.dom g).denote S → ι
  /-- Decodes the target oracle response `T (enc g x)` into `(I.cod g).denote S`. -/
  dec : (g : I.Tag) → (x : (I.dom g).denote S) → T (enc g x) → (I.cod g).denote S
  /-- Semantic interpretation of internal coin-only samplers `I.smp`. -/
  smp : SampInterp S I.smp

/-- Coin-only target interpretation on `unifSpec` (`ProbComp`). -/
@[expose] def IfaceInterp.coinOnly {B : Type} {S : SortInterp B} {X : SampSig B}
    (SI : SampInterp S X) : IfaceInterp S (IfaceSig.coinOnly X) unifSpec where
  fwdU n := ProbComp.unifFin n
  enc g := g.elim
  dec g := g.elim
  smp := SI

/-- Pure expression evaluator given `OI : OpsInterp S O`. Maps are association lists clamped to
the capacity `cap` of their type. The `.mGet` and `.mSet` arms are the bodies of `mapLookup` and
`mSetVal` written out: those two functions evaluate the comparator with `Expr.eval`, so they can
only be defined after it. `Expr.eval_mGet` and `Expr.eval_mSet` state the two identities. -/
@[expose] def Expr.eval {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Env S Γ → t.denote S
  | _, _, .var v, ρ => ρ.get v
  | _, _, .unit, _ => ()
  | _, _, .bool b, _ => b
  | _, _, .nat n, _ => n
  | _, _, .add a b, ρ => a.eval OI ρ + b.eval OI ρ
  | _, _, .sub a b, ρ => a.eval OI ρ - b.eval OI ρ
  | _, _, .mulK k a, ρ => k * a.eval OI ρ
  | _, _, .divK k a, ρ => a.eval OI ρ / k
  | _, _, .modK k a, ρ => a.eval OI ρ % k
  | _, _, .lt a b, ρ => decide (a.eval OI ρ < b.eval OI ρ)
  | _, _, .eqN a b, ρ => decide (a.eval OI ρ = b.eval OI ρ)
  | _, _, .not a, ρ => !(a.eval OI ρ)
  | _, _, .and a b, ρ => a.eval OI ρ && b.eval OI ρ
  | _, _, .ite c a b, ρ => if c.eval OI ρ then a.eval OI ρ else b.eval OI ρ
  | _, _, .pair a b, ρ => (a.eval OI ρ, b.eval OI ρ)
  | _, _, .fst a, ρ => (a.eval OI ρ).1
  | _, _, .snd a, ρ => (a.eval OI ρ).2
  | _, _, .inl a, ρ => Sum.inl (a.eval OI ρ)
  | _, _, .inr a, ρ => Sum.inr (a.eval OI ρ)
  | _, _, .none, _ => Option.none
  | _, _, .some a, ρ => Option.some (a.eval OI ρ)
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.eval OI ρ
    | Option.some x => s.eval OI (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.eval OI (.cons x ρ)
    | Sum.inr y => r.eval OI (.cons y ρ)
  | _, _, .letE e b, ρ => b.eval OI (.cons (e.eval OI ρ) ρ)
  | _, _, .op o a, ρ => OI.eval o (a.eval OI ρ)
  | _, _, .nil, _ => []
  | _, _, .cons x l, ρ => x.eval OI ρ :: l.eval OI ρ
  | _, _, .len l, ρ => (l.eval OI ρ).length
  | _, _, .take K n l, ρ => (l.eval OI ρ).take (min (n.eval OI ρ) K)
  | _, _, .appendL K a b, ρ => (a.eval OI ρ ++ b.eval OI ρ).take K
  | _, _, .findB K l p, ρ => ((l.eval OI ρ).take K).find? fun x => p.eval OI (.cons x ρ)
  | _, _, .anyB K l p, ρ => ((l.eval OI ρ).take K).any fun x => p.eval OI (.cons x ρ)
  | _, _, .mapB K l f, ρ => ((l.eval OI ρ).take K).map fun x => f.eval OI (.cons x ρ)
  | _, _, .foldrB K l z f, ρ =>
    ((l.eval OI ρ).take K).foldr (fun x acc => f.eval OI (.cons x (.cons acc ρ))) (z.eval OI ρ)
  | _, _, .mEmpty, _ => []
  | _, _, .mGet (cap := cap) eqE _ m key, ρ =>
    (((m.eval OI ρ).take cap).find? fun entry =>
      eqE.eval OI (.cons entry.1 (.cons (key.eval OI ρ) .nil))).map Prod.snd
  | _, _, .mSet (cap := cap) eqE _ m key val, ρ =>
    let l' := (m.eval OI ρ).take cap
    let filtered := l'.filter fun entry =>
      !(eqE.eval OI (.cons entry.1 (.cons (key.eval OI ρ) .nil)))
    if filtered.length < l'.length then (key.eval OI ρ, val.eval OI ρ) :: filtered
    else if l'.length < cap then (key.eval OI ρ, val.eval OI ρ) :: l'
    else l'

section MapOperations

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}

/-- Lookup in an association list: the value of the first entry whose key the equality test
`eqE` matches with `key`. -/
@[expose] def mapLookup (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) : Option (v.denote S) :=
  (l.find? fun entry => eqE.eval OI (.cons entry.1 (.cons key .nil))).map Prod.snd

/-- Update of an association list at capacity `cap`. The list is first clamped to its first `cap`
entries. If an entry matches `key`, all matching entries are removed and `(key, val)` is put at
the front, so the updated key moves to the front. If no entry matches, `(key, val)` is put at the
front when fewer than `cap` entries are present, and the clamped list is returned unchanged
otherwise. -/
@[expose] def mSetVal (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S) :
    List (k.denote S × v.denote S) :=
  let l' := l.take cap
  let filtered := l'.filter fun entry => !(eqE.eval OI (.cons entry.1 (.cons key .nil)))
  if filtered.length < l'.length then (key, val) :: filtered
  else if l'.length < cap then (key, val) :: l'
  else l'

/-- A map lookup evaluates to `mapLookup` on the map clamped to the capacity of its type. -/
@[simp] theorem Expr.eval_mGet (OI : OpsInterp S O) {Γ : List (Ty B)} {cap : ℕ}
    (eqE ltE : Expr O [k, k] .bool) (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    (ρ : Env S Γ) :
    (Expr.mGet eqE ltE m key).eval OI ρ =
      mapLookup OI eqE ((m.eval OI ρ).take cap) (key.eval OI ρ) := rfl

/-- A map update evaluates to `mSetVal` at the capacity of the map type. -/
@[simp] theorem Expr.eval_mSet (OI : OpsInterp S O) {Γ : List (Ty B)} {cap : ℕ}
    (eqE ltE : Expr O [k, k] .bool) (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    (val : Expr O Γ v) (ρ : Env S Γ) :
    (Expr.mSet eqE ltE m key val).eval OI ρ =
      mSetVal OI cap eqE (m.eval OI ρ) (key.eval OI ρ) (val.eval OI ρ) := rfl

end MapOperations

/-- Monadic scan that applies `mark` to the first element satisfying `p`. It returns whether an
element matched, together with the list in which only that first match is marked, and it runs no
effect of `p` after the first match. No single operation of the list library provides the flag,
the marked list and this early stop together, which is why it is defined here. -/
@[expose] def consumeFirstML {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool)
    (mark : α → α) : List α → m (Bool × List α)
  | [] => pure (false, [])
  | x :: xs => do
    if ← p x then pure (true, mark x :: xs)
    else do let r ← consumeFirstML p mark xs; pure (r.1, x :: r.2)

/-- Evaluates a program `c : Comp O I Γ t` into `OracleComp T (t.denote S)`. A sampler node runs
its `ProbComp` sampler with every coin draw forwarded through `II.fwdU`; the loop nodes are the
library operations `OracleComp.iterate`, `List.findM?`, `List.anyM`, `List.mapM` and
`List.foldlM` on the list clamped to its bound, and `consumeFirstML`. -/
@[expose] def Comp.eval {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → OracleComp T (t.denote S)
  | _, _, .ret e, ρ => pure (e.eval OI ρ)
  | _, _, .bind c k, ρ => do
    let x ← c.eval OI II ρ
    k.eval OI II (.cons x ρ)
  | _, _, .ite b c d, ρ => if b.eval OI ρ then c.eval OI II ρ else d.eval OI II ρ
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.eval OI II ρ
    | Option.some x => s.eval OI II (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.eval OI II (.cons x ρ)
    | Sum.inr y => r.eval OI II (.cons y ρ)
  | _, _, .sample s e, ρ => OracleComp.interpret II.fwdU (II.smp.samp s (e.eval OI ρ))
  | _, _, .query g e, ρ =>
    let x := e.eval OI ρ
    II.dec g x <$> OracleComp.query (spec := T) (II.enc g x)
  | _, _, .iter n e body, ρ =>
    OracleComp.iterate n (fun a => body.eval OI II (.cons a ρ)) (e.eval OI ρ)
  | _, _, .findM K l p, ρ => ((l.eval OI ρ).take K).findM? fun x => p.eval OI II (.cons x ρ)
  | _, _, .anyM K l p, ρ => ((l.eval OI ρ).take K).anyM fun x => p.eval OI II (.cons x ρ)
  | _, _, .mapM K l f, ρ => ((l.eval OI ρ).take K).mapM fun x => f.eval OI II (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ =>
    consumeFirstML (fun x => p.eval OI II (.cons x ρ)) (fun x => mk.eval OI (.cons x ρ))
      ((l.eval OI ρ).take K)
  | _, _, .foldM K l z f, ρ =>
    ((l.eval OI ρ).take K).foldlM (fun acc x => f.eval OI II (.cons x (.cons acc ρ)))
      (z.eval OI ρ)

/-! ## 5. Input-Specialized Annotations (`costAt`, `queriesAt`) -/

/-- Declared input-specialized cost annotation of `e` at `ρ`: on `ite`, `caseOpt` and `caseSum`
it charges the arm taken at `ρ`, and it charges the body of a `letE` at the value bound. The
bodies of the bounded list loops stay charged with their static cost `Expr.cost`. This is a
declared annotation, not a running-time bound. -/
@[expose] def Expr.costAt {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Env S Γ → ℕ
  | _, _, .var _, _ => 1
  | _, _, .unit, _ => 1
  | _, _, .bool _, _ => 1
  | _, _, .nat n, _ => RAM.bitLength n
  | _, _, .add a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .sub a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .mulK k a, ρ => a.costAt OI ρ + RAM.bitLength k
  | _, _, .divK k a, ρ => a.costAt OI ρ + RAM.bitLength k
  | _, _, .modK k a, ρ => a.costAt OI ρ + RAM.bitLength k
  | _, _, .lt a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .eqN a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .not a, ρ => a.costAt OI ρ + 1
  | _, _, .and a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .ite c a b, ρ =>
      c.costAt OI ρ + (if c.eval OI ρ then a.costAt OI ρ else b.costAt OI ρ) + 1
  | _, _, .pair a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .fst a, ρ => a.costAt OI ρ + 1
  | _, _, .snd a, ρ => a.costAt OI ρ + 1
  | _, _, .inl a, ρ => a.costAt OI ρ + 1
  | _, _, .inr a, ρ => a.costAt OI ρ + 1
  | _, _, .none, _ => 1
  | _, _, .some a, ρ => a.costAt OI ρ + 1
  | _, _, .caseOpt e n s, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Option.none => n.costAt OI ρ
        | Option.some x => s.costAt OI (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Sum.inl x => l.costAt OI (.cons x ρ)
        | Sum.inr y => r.costAt OI (.cons y ρ)) + 1
  | _, _, .letE e b, ρ => e.costAt OI ρ + b.costAt OI (.cons (e.eval OI ρ) ρ) + 1
  | _, _, .op o a, ρ => a.costAt OI ρ + O.cost o + 1
  | _, _, .nil, _ => 1
  | _, _, .cons x l, ρ => x.costAt OI ρ + l.costAt OI ρ + 1
  | _, _, .len l, ρ => l.costAt OI ρ + 1
  | _, _, .take K n l, ρ => n.costAt OI ρ + l.costAt OI ρ + K + 1
  | _, _, .appendL K a b, ρ => a.costAt OI ρ + b.costAt OI ρ + K + 1
  | _, _, .findB K l p, ρ => l.costAt OI ρ + K * (p.cost + 1) + 1
  | _, _, .anyB K l p, ρ => l.costAt OI ρ + K * (p.cost + 1) + 1
  | _, _, .mapB K l f, ρ => l.costAt OI ρ + K * (f.cost + 1) + 1
  | _, _, .foldrB K l z f, ρ => l.costAt OI ρ + z.costAt OI ρ + K * (f.cost + 1) + 1
  | _, _, .mEmpty, _ => 1
  | _, _, .mGet (cap := cap) eqE ltE m key, ρ =>
      m.costAt OI ρ + key.costAt OI ρ + mapGetOverhead cap eqE.cost ltE.cost
  | _, _, .mSet (cap := cap) eqE ltE m key val, ρ =>
      m.costAt OI ρ + key.costAt OI ρ + val.costAt OI ρ + mapSetOverhead cap eqE.cost ltE.cost

/-- Evaluates `c` in `ρ` as long as it is free of effects: returns and the branches taken of
binds, conditionals and matches. It returns `none` at any sample, query or loop node, also for a
loop of zero iterations. -/
@[expose] def Comp.pureEval? {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → Option (t.denote S)
  | _, _, .ret e, ρ => Option.some (e.eval OI ρ)
  | _, _, .bind c k, ρ => (c.pureEval? OI ρ).bind fun x => k.pureEval? OI (.cons x ρ)
  | _, _, .ite b c d, ρ => if b.eval OI ρ then c.pureEval? OI ρ else d.pureEval? OI ρ
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.pureEval? OI ρ
    | Option.some x => s.pureEval? OI (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.pureEval? OI (.cons x ρ)
    | Sum.inr y => r.pureEval? OI (.cons y ρ)
  | _, _, .sample _ _, _ => Option.none
  | _, _, .query _ _, _ => Option.none
  | _, _, .iter _ _ _, _ => Option.none
  | _, _, .findM _ _ _, _ => Option.none
  | _, _, .anyM _ _ _, _ => Option.none
  | _, _, .mapM _ _ _, _ => Option.none
  | _, _, .consumeFirstM _ _ _ _, _ => Option.none
  | _, _, .foldM _ _ _ _, _ => Option.none

/-- Declared input-specialized cost annotation of `c` at `ρ`: it charges the arm taken at `ρ` in
conditionals and matches. A `bind` charges its continuation at the value of its first part when
`Comp.pureEval?` returns one, and with the static cost `Comp.cost` of the continuation otherwise.
Loop bodies stay charged with their static cost. This is a declared annotation, not a
running-time bound. -/
@[expose] def Comp.costAt {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → ℕ
  | _, _, .ret e, ρ => e.costAt OI ρ + 1
  | _, _, .bind c k, ρ =>
      c.costAt OI ρ + (match c.pureEval? OI ρ with
        | Option.some x => k.costAt OI (.cons x ρ)
        | Option.none => k.cost) + 1
  | _, _, .ite b c d, ρ =>
      b.costAt OI ρ + (if b.eval OI ρ then c.costAt OI ρ else d.costAt OI ρ) + 1
  | _, _, .caseOpt e n s, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Option.none => n.costAt OI ρ
        | Option.some x => s.costAt OI (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Sum.inl x => l.costAt OI (.cons x ρ)
        | Sum.inr y => r.costAt OI (.cons y ρ)) + 1
  | _, _, .sample s e, ρ => e.costAt OI ρ + I.smp.sCost s
  | _, _, .query g e, ρ => e.costAt OI ρ + I.qCost g
  | _, _, .iter n e body, ρ => e.costAt OI ρ + n * (body.cost + 1) + 1
  | _, _, .findM K l p, ρ => l.costAt OI ρ + K * (p.cost + 1) + 1
  | _, _, .anyM K l p, ρ => l.costAt OI ρ + K * (p.cost + 1) + 1
  | _, _, .mapM K l f, ρ => l.costAt OI ρ + K * (f.cost + 1) + 1
  | _, _, .consumeFirstM K l p mk, ρ => l.costAt OI ρ + K * (p.cost + mk.cost + 1) + 1
  | _, _, .foldM K l z f, ρ => l.costAt OI ρ + z.costAt OI ρ + K * (f.cost + 1) + 1

/-- Declared input-specialized query annotation of `c` at `ρ`: the syntactic weights of
`Comp.queries`, following the arm taken at `ρ` in conditionals and matches. A `bind` specializes
its continuation when `Comp.pureEval?` returns the value of its first part and uses the static
`Comp.queries` of the continuation otherwise; loop bodies keep their static weight. Like
`Comp.queries`, it weighs syntactic invocations and does not count coin draws. -/
@[expose] def Comp.queriesAt {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → Env S Γ → ℕ
  | _, _, .ret _, _ => 0
  | _, _, .bind c k, ρ =>
      c.queriesAt OI w ws ρ + match c.pureEval? OI ρ with
        | Option.some x => k.queriesAt OI w ws (.cons x ρ)
        | Option.none => k.queries w ws
  | _, _, .ite b c d, ρ =>
      if b.eval OI ρ then c.queriesAt OI w ws ρ else d.queriesAt OI w ws ρ
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.queriesAt OI w ws ρ
    | Option.some x => s.queriesAt OI w ws (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.queriesAt OI w ws (.cons x ρ)
    | Sum.inr y => r.queriesAt OI w ws (.cons y ρ)
  | _, _, .sample s _, _ => ws s
  | _, _, .query g _, _ => w g
  | _, _, .iter n _ body, _ => n * body.queries w ws
  | _, _, .findM K _ p, _ => K * p.queries w ws
  | _, _, .anyM K _ p, _ => K * p.queries w ws
  | _, _, .mapM K _ f, _ => K * f.queries w ws
  | _, _, .consumeFirstM K _ p _, _ => K * p.queries w ws
  | _, _, .foldM K _ _ f, _ => K * f.queries w ws

/-! ## 6. Input-Specialized Annotations Never Exceed Static Annotations -/

/-- Input-specialized expression cost never exceeds the static cost `Expr.cost`. -/
theorem Expr.costAt_le_cost {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (ρ : Env S Γ) :
    e.costAt OI ρ ≤ e.cost := by
  induction e with
  | var | unit | bool | nat | none | nil | mEmpty =>
    simp only [Expr.costAt, Expr.cost, le_refl]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih
  | findB _ _ _ ih _ | anyB _ _ _ ih _ | mapB _ _ _ ih _ =>
    have := ih ρ; simp only [Expr.costAt, Expr.cost]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2
  | take _ _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | foldrB _ _ _ _ ih1 ih2 _ | mGet _ _ _ _ _ _ ih1 ih2 =>
    have := ih1 ρ; have := ih2 ρ; simp only [Expr.costAt, Expr.cost]; omega
  | mSet _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    have := ih1 ρ; have := ih2 ρ; have := ih3 ρ; simp only [Expr.costAt, Expr.cost]; omega
  | letE e b ihe ihb =>
    have := ihe ρ; have := ihb (.cons (e.eval OI ρ) ρ); simp only [Expr.costAt, Expr.cost]; omega
  | ite c a b ihc iha ihb =>
    have := ihc ρ; have := iha ρ; have := ihb ρ
    simp only [Expr.costAt, Expr.cost]; split <;> omega
  | caseOpt e n s ihe ihn ihs =>
    have := ihe ρ; have := ihn ρ
    simp only [Expr.costAt, Expr.cost]
    split
    · omega
    · next x _ => have := ihs (.cons x ρ); omega
  | caseSum e l r ihe ihl ihr =>
    have := ihe ρ
    simp only [Expr.costAt, Expr.cost]
    split
    · next x _ => have := ihl (.cons x ρ); omega
    · next y _ => have := ihr (.cons y ρ); omega

/-- Input-specialized computation cost never exceeds the static cost `Comp.cost`. -/
theorem Comp.costAt_le_cost {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    c.costAt OI ρ ≤ c.cost := by
  induction c with
  | ret e | sample _ e | query _ e | iter _ e _ | findM _ e _ | anyM _ e _
  | mapM _ e _ | consumeFirstM _ e _ _ =>
    have := e.costAt_le_cost OI ρ; simp only [Comp.costAt, Comp.cost]; omega
  | foldM _ l z _ =>
    have := l.costAt_le_cost OI ρ; have := z.costAt_le_cost OI ρ
    simp only [Comp.costAt, Comp.cost]; omega
  | bind c k ihc ihk =>
    have := ihc ρ; simp only [Comp.costAt, Comp.cost]
    split
    · next x _ => have := ihk (.cons x ρ); omega
    · omega
  | ite b c d ihc ihd =>
    have := b.costAt_le_cost OI ρ; have := ihc ρ; have := ihd ρ
    simp only [Comp.costAt, Comp.cost]; split <;> omega
  | caseOpt e n s ihn ihs =>
    have := e.costAt_le_cost OI ρ; have := ihn ρ
    simp only [Comp.costAt, Comp.cost]
    split
    · omega
    · next x _ => have := ihs (.cons x ρ); omega
  | caseSum e l r ihl ihr =>
    have := e.costAt_le_cost OI ρ
    simp only [Comp.costAt, Comp.cost]
    split
    · next x _ => have := ihl (.cons x ρ); omega
    · next y _ => have := ihr (.cons y ρ); omega

/-- Input-specialized weighted query count never exceeds the static count `Comp.queries`. -/
theorem Comp.queriesAt_le_queries {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    c.queriesAt OI w ws ρ ≤ c.queries w ws := by
  induction c with
  | ret | sample | query | iter | findM | anyM | mapM | consumeFirstM | foldM =>
    simp only [Comp.queriesAt, Comp.queries, le_refl]
  | bind c k ihc ihk =>
    have := ihc ρ; simp only [Comp.queriesAt, Comp.queries]
    split
    · next x _ => have := ihk (.cons x ρ); omega
    · omega
  | ite b c d ihc ihd =>
    have := ihc ρ; have := ihd ρ
    simp only [Comp.queriesAt, Comp.queries]; split <;> omega
  | caseOpt e n s ihn ihs =>
    have := ihn ρ
    simp only [Comp.queriesAt, Comp.queries]
    split
    · omega
    · next x _ => have := ihs (.cons x ρ); omega
  | caseSum e l r ihl ihr =>
    simp only [Comp.queriesAt, Comp.queries]
    split
    · next x _ => have := ihl (.cons x ρ); omega
    · next y _ => have := ihr (.cons y ρ); omega

end Cslib.Computability.CostedIR
