/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.RAM.Cost

/-!
# CostedIR core: a typed first-order expression language with declared cost annotations

Defines the pure expression core of `CostedIR`, a typed first-order intermediate representation
(`Expr`) with explicit operation signatures (`OpSig`), explicit map key comparators (`MapKeyOrd`),
and declared static and input-specialized cost annotations (`Expr.cost`, `Expr.costAt`).

**Scope note (declared annotations, not running-time bounds):** `Expr.cost` and `Expr.costAt`
are declared annotations computed from the syntax of an expression. They are meant as the cost
specification for compiling `CostedIR` expressions (and, in follow-up work tracked under #2205,
monadic oracle programs and balanced-tree maps) into `Cslib.WordRAM`. This module proves no
running-time bound on any machine model.

## Design overview

1. **Syntax and semantics are separate.** Types (`Ty B`), operation signatures (`OpSig B`), and
   expressions (`Expr O Γ t`) depend only on sort tags `B : Type` and on the signature `O`, never
   on carrier types or primitive implementations. Interpretations (`SortInterp`, `OpsInterp`)
   enter only in evaluation (`Expr.eval`) and in the input-specialized cost annotation
   (`Expr.costAt`).
2. **Opaque sorts and finite maps.** A base sort `.base b` has no eliminator in `Expr` other than
   `Expr.op`. The map type `Ty.map cap k v` fixes the capacity `cap` in the type, and a map node
   carries a key equality test and a strict order `(eqE, ltE)` as expressions in
   `Expr O [k, k] .bool`, so no `Classical.decEq` on an opaque sort is needed. `Expr.eval` works
   on association lists clamped to `cap`, through the list operations `mapLookup` and `mSetVal`:
   a lookup returns the first matching entry among the first `cap` entries; an update of a
   present key removes its entries and puts the new entry at the front, so the order of the list
   changes; an update of an absent key adds the entry at the front below capacity and leaves the
   clamped list unchanged at capacity. On lists that satisfy `MapWellFormed`, under a key equality
   test satisfying `LawfulMapEq`, these operations obey the laws of a persistent dictionary up to
   `MapEquiv` (`MapWellFormed.mSetVal`, `mapLookup_mSetVal`, `MapEquiv.length_eq`,
   `MapEquiv.mSetVal`, all in `CslibFrontier/Computability/CostedIR/Widths.lean`), so the order of
   the list is not observable through `Expr.mGet` and `Expr.mSet`. The empty list is well-formed
   and updates keep a list well-formed; a map value that enters through the environment or is
   returned by an interpretation need not be well-formed, and the laws do not apply to it. An
   atomic operation (`OpsInterp`) receives a map value as its list and can observe the order. A
   balanced-tree implementation in follow-up work (#2205) therefore needs one consistent
   comparator satisfying `LawfulMapOrd` per map, well-formed map values wherever they enter from
   outside, and interpretations that respect `MapEquiv`; its correctness is a statement up to
   `MapEquiv`, not an equality of lists.
3. **Every expression node is charged.** Each `Expr` constructor adds at least one unit to the
   cost of its subexpressions; in particular `Expr.op` adds `O.cost o + 1`. Operations declared
   at cost zero therefore cannot form arbitrarily long chains of constant cost.
4. **Input-specialized annotations.** `Expr.costAt` follows the branch taken at the environment
   `ρ` in conditionals and matches and evaluates `let`-bound values. Bounded list loop bodies stay
   charged with their static annotation `Expr.cost`.

## Main definitions

- `Ty`, `Var`, `OpSig`: types, de Bruijn variables, and atomic operation signatures.
- `Expr`, `Expr.v0`, `Expr.v1`: pure expressions and de Bruijn variable shorthands.
- `MapKeyOrd`, `MapKeyOrd.nat`: bundled key comparators and the built-in comparator on `.nat`.
- `mapGetOverhead`, `mapSetOverhead`, `Expr.cost`: static cost annotations and map overhead
  formulas.
- `SortInterp`, `Ty.denote`, `Env`, `Env.get`, `OpsInterp`: semantic interpretations and typed
  environments.
- `Expr.eval`, `mapLookup`, `mSetVal`: expression evaluation and the list operations behind
  `Expr.mGet` and `Expr.mSet`.
- `Expr.costAt`: input-specialized cost annotation.

## Main results

- `Expr.costAt_le_cost`: the input-specialized cost of an expression is at most `Expr.cost`.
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
  /-- Finite map type with keys `k` and values `v`. Well-formed maps have at most `cap` entries. -/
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

/-! ## 3. Semantic Interpretations, Environments, and Evaluation -/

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

/-! ## 4. Input-Specialized Cost Annotation (`Expr.costAt`) -/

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

/-! ## 5. Input-Specialized Cost Never Exceeds Static Cost -/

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

end Cslib.Computability.CostedIR
