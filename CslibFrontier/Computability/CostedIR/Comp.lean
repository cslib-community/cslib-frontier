/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Widths
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# CostedIR monadic programs: probabilistic and oracle computations with cost and query soundness

Extends the pure expression core of `CslibFrontier/Computability/CostedIR/Core.lean` with monadic
probabilistic programs with external oracle access (`Comp`) evaluated into `Cslib.OracleComp` and
`Cslib.ProbComp`, together with their semantic soundness theorems.

**Scope note (declared annotations vs. machine running time):** `Comp.cost` and `Comp.costAt` are
declared syntactic annotations computed from the program AST; compilation to randomized and
oracle-extended `Cslib.WordRAM` machines is tracked in #2205. This module proves no machine
running-time bound. By contrast, `Comp.isCostBounded_eval` grounds `Comp.queriesAt` (and hence
`Comp.queries`) in the library's semantic query budget `Cslib.OracleComp.IsCostBounded`, and
`Comp.fits_eval_at` bounds the `Ty.Fits` size of every possible output in `(c.eval OI II ρ).support`
by `W + c.costAt OI ρ` under size-honest interpretations.

## Main definitions

- `SampSig`, `SampSig.empty`: syntactic signatures of coin-only samplers and the empty signature.
- `IfaceSig`, `IfaceSig.coinOnly`: syntactic signatures of external oracle interfaces and the
  coin-only interface.
- `Comp`: monadic programs over `(O : OpSig B)` and `(I : IfaceSig B)`.
- `Comp.cost`, `Comp.queries`: static cost and weighted query annotations.
- `SampInterp`, `IfaceInterp`, `IfaceInterp.coinOnly`: semantic interpretations of samplers and
  oracle interfaces into `Cslib.ProbComp` and `Cslib.OracleComp`.
- `consumeFirstML`, `Comp.eval`: early-stopping monadic mark-first scan and program evaluation.
- `Comp.pureEval?`, `Comp.costAt`, `Comp.queriesAt`: effect-free prefix evaluation and
  input-specialized cost and query annotations.
- `SampInterp.SizeHonest`, `IfaceInterp.SizeHonest`: size-honesty obligations on sampler and
  oracle-interface interpretations.

## Main results

- `Comp.costAt_le_cost`: input-specialized program cost never exceeds `Comp.cost`.
- `Comp.queriesAt_le_queries`: input-specialized query weight never exceeds `Comp.queries`.
- `Comp.pureEval?_sound`: whenever `Comp.pureEval?` returns `some x`, `Comp.eval` equals `pure x`.
- `Comp.eval_sample_coinOnly`: under `IfaceInterp.coinOnly SI`, a `.sample` node evaluates
  directly to `SI.samp`.
- `Comp.isCostBounded_eval`: semantic query-budget soundness via `Cslib.OracleComp.IsCostBounded`.
- `Comp.exists_eval_eq_pure_coinOnly_empty`: programs over `IfaceSig.coinOnly (SampSig.empty B)`
  are deterministic (`∃ v, c.eval OI II ρ = pure v`), even when they contain bounded loops.
- `Comp.fits_eval_at`: every possible result of `Comp.eval` fits at `W + c.costAt OI ρ` under
  size-honest interpretations.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Sampler and Oracle Interface Signatures -/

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

/-! ## 2. Monadic Programs (`Comp`) and Static Annotations -/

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
declared cost `sCost` or `qCost` to the cost of its argument expression `e` (without an extra
`+ 1`; because every `Expr` satisfies `e.cost ≥ 1`, no zero-cost chain can arise even when `sCost`
or `qCost` is zero). This is a declared annotation, not a running-time bound. -/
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
once per iteration. -/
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

/-! ## 3. Semantic Interpretations and Evaluation -/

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

/-- Monadic scan that applies `mark` to the first element satisfying `p`. It returns whether an
element matched, together with the list in which only that first match is marked, and it runs no
effect of `p` after the first match. -/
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

/-! ## 4. Input-Specialized Annotations (`pureEval?`, `costAt`, `queriesAt`) -/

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
`Comp.queries` of the continuation otherwise; loop bodies keep their static weight. -/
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

/-! ## 5. Annotation Bounds and Semantic Soundness -/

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

/-- Whenever `Comp.pureEval?` succeeds with `some x`, full evaluation `Comp.eval` equals `pure x`
under every oracle interface interpretation `II`. -/
theorem Comp.pureEval?_sound {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) {x : t.denote S}
    (h : c.pureEval? OI ρ = some x) : c.eval OI II ρ = pure x := by
  induction c with
  | ret e =>
    simp only [Comp.pureEval?, Option.some.injEq] at h
    simp only [Comp.eval, h]
  | bind c k ihc ihk =>
    simp only [Comp.pureEval?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hx⟩ := h
    simp only [Comp.eval, ihc ρ ha, pure_bind, ihk (.cons a ρ) hx]
  | ite b c d ihc ihd =>
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    split at h <;> simp_all
  | caseOpt e n s ihn ihs =>
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    rcases he : e.eval OI ρ with _ | a <;> simp only [he] at h ⊢
    · exact ihn ρ h
    · exact ihs (.cons a ρ) h
  | caseSum e l r ihl ihr =>
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    rcases he : e.eval OI ρ with a | b <;> simp only [he] at h ⊢
    · exact ihl (.cons a ρ) h
    · exact ihr (.cons b ρ) h
  | sample | query | iter | findM | anyM | mapM | consumeFirstM | foldM => cases h

/-- Under the coin-only interpretation `IfaceInterp.coinOnly SI`, evaluating a `.sample` node
returns the sampler's `ProbComp` directly without redundant coin-forwarding. -/
theorem Comp.eval_sample_coinOnly {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    (OI : OpsInterp S O) (SI : SampInterp S X) {Γ : List (Ty B)} (s : X.Samp)
    (e : Expr O Γ (X.sDom s)) (ρ : Env S Γ) :
    (Comp.sample (I := IfaceSig.coinOnly X) s e).eval OI (IfaceInterp.coinOnly SI) ρ =
      SI.samp s (e.eval OI ρ) :=
  ProbComp.interpret_unifFin _

private theorem isCostBounded_anyM {ι α : Type} {spec : OracleSpec.{0, 0} ι} {cost : ι → ℕ}
    {p : α → OracleComp spec Bool} {n : ℕ} {xs : List α}
    (h : ∀ a ∈ xs, OracleComp.IsCostBounded cost (p a) n) :
    OracleComp.IsCostBounded cost (xs.anyM p) (xs.length * n) := by
  induction xs with
  | nil => rw [List.anyM_nil]; exact .pure false _
  | cons a xs ih =>
    rw [List.anyM_cons, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine (h a List.mem_cons_self).bind fun b => ?_
    cases b
    · exact ih fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    · exact .pure true _

private theorem isCostBounded_consumeFirstML {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {cost : ι → ℕ} {p : α → OracleComp spec Bool} {mark : α → α} {n : ℕ} {xs : List α}
    (h : ∀ a ∈ xs, OracleComp.IsCostBounded cost (p a) n) :
    OracleComp.IsCostBounded cost (consumeFirstML p mark xs) (xs.length * n) := by
  induction xs with
  | nil => exact .pure _ _
  | cons a xs ih =>
    rw [consumeFirstML, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine (h a List.mem_cons_self).bind fun b => ?_
    cases b
    · exact (ih fun a' ha' => h a' (List.mem_cons_of_mem a ha')).bind fun r => .pure _ 0
    · exact .pure _ _

/-- **Semantic query-budget soundness.** If each external query `g` has target cost at most `w g`
and each forwarded sampler `s` is cost-bounded by `ws s`, then `c.eval OI II ρ` obeys
`Cslib.OracleComp.IsCostBounded cost` with budget `c.queriesAt OI w ws ρ`. -/
theorem Comp.isCostBounded_eval {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (cost : ι → ℕ) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hq : ∀ g x, cost (II.enc g x) ≤ w g)
    (hs : ∀ s x, OracleComp.IsCostBounded cost (OracleComp.interpret II.fwdU (II.smp.samp s x))
      (ws s))
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (ρ : Env S Γ) :
    OracleComp.IsCostBounded cost (c.eval OI II ρ) (c.queriesAt OI w ws ρ) := by
  induction c with
  | ret e => exact .pure _ 0
  | bind c k ihc ihk =>
    simp only [Comp.eval, Comp.queriesAt]
    rcases hp : c.pureEval? OI ρ with _ | a
    · exact (ihc ρ).bind fun a => (ihk (.cons a ρ)).mono (k.queriesAt_le_queries OI w ws _)
    · rw [c.pureEval?_sound OI II ρ hp, pure_bind]
      exact (ihk (.cons a ρ)).mono (Nat.le_add_left _ _)
  | ite b c d ihc ihd =>
    simp only [Comp.eval, Comp.queriesAt]
    split <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.eval, Comp.queriesAt]
    rcases e.eval OI ρ with _ | a
    · exact ihn ρ
    · exact ihs (.cons a ρ)
  | caseSum e l r ihl ihr =>
    simp only [Comp.eval, Comp.queriesAt]
    rcases e.eval OI ρ with a | b
    · exact ihl (.cons a ρ)
    · exact ihr (.cons b ρ)
  | sample s e => exact hs s (e.eval OI ρ)
  | query g e =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).2
      ((OracleComp.IsCostBounded.query (II.enc g (e.eval OI ρ))).mono (hq g _))
  | iter n e body ih =>
    exact OracleComp.IsCostBounded.iterate
      (fun a => (ih (.cons a ρ)).mono (body.queriesAt_le_queries OI w ws _)) n _
  | findM K l p ih =>
    exact (OracleComp.IsCostBounded.findM?
      (fun a _ => (ih (.cons a ρ)).mono (p.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | anyM K l p ih =>
    exact (isCostBounded_anyM
      (fun a _ => (ih (.cons a ρ)).mono (p.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | mapM K l f ih =>
    exact (OracleComp.IsCostBounded.mapM
      (fun a _ => (ih (.cons a ρ)).mono (f.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | consumeFirstM K l p mk ih =>
    exact (isCostBounded_consumeFirstML
      (fun a _ => (ih (.cons a ρ)).mono (p.queriesAt_le_queries OI w ws _))).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | foldM K l z f ih =>
    exact (OracleComp.IsCostBounded.foldlM
      (fun acc a => (ih (.cons a (.cons acc ρ))).mono (f.queriesAt_le_queries OI w ws _)) _ _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le K _))

private theorem Comp.queries_zero_of_zero {B : Type} {O : OpSig B} {I : IfaceSig B}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g, w g = 0) (hws : ∀ s, ws s = 0)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) : c.queries w ws = 0 := by
  induction c with
  | ret => rfl
  | bind _ _ ih1 ih2 => simp [Comp.queries, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [Comp.queries, ih1, ih2]
  | sample s _ => exact hws s
  | query g _ => exact hw g
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [Comp.queries, ih]

/-- Any program over `IfaceSig.coinOnly (SampSig.empty B)` is deterministic: its evaluation equals
`pure v` for some `v` under every interpretation `II`, even when `c` contains bounded loops where
`Comp.pureEval?` returns `none`. -/
theorem Comp.exists_eval_eq_pure_coinOnly_empty {B : Type} {S : SortInterp B} {O : OpSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O)
    (II : IfaceInterp S (IfaceSig.coinOnly (SampSig.empty B)) T)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O (IfaceSig.coinOnly (SampSig.empty B)) Γ t)
    (ρ : Env S Γ) : ∃ v, c.eval OI II ρ = pure v := by
  have h := c.isCostBounded_eval OI II (fun _ => 1) Empty.elim Empty.elim
    (fun g => g.elim) (fun s => s.elim) ρ
  have hz : c.queriesAt OI Empty.elim Empty.elim ρ = 0 :=
    Nat.eq_zero_of_le_zero <| (c.queriesAt_le_queries OI Empty.elim Empty.elim ρ).trans_eq
      (c.queries_zero_of_zero Empty.elim Empty.elim
        (fun g : Empty => nomatch g) (fun s : Empty => nomatch s))
  rw [hz] at h
  generalize c.eval OI II ρ = p at h ⊢
  cases h with
  | pure a _ => exact ⟨a, rfl⟩

/-! ## 6. Result-Size Soundness (`Comp.fits_eval_at`) -/

/-- Size-honesty obligation on `SI : SampInterp S X`: every possible output of sampler `s` grows
`Ty.Fits` by at most `X.sCost s`. -/
@[expose] def SampInterp.SizeHonest {B : Type} {S : SortInterp B} {X : SampSig B}
    (SI : SampInterp S X) : Prop :=
  ∀ s x W, (X.sDom s).Fits S W x →
    ∀ y ∈ (SI.samp s x).support, (X.sTy s).Fits S (W + X.sCost s) y

/-- Size-honesty obligation on `II : IfaceInterp S I T`: its internal samplers are size-honest and
every decoded oracle response grows `Ty.Fits` by at most `I.qCost g`. -/
@[expose] def IfaceInterp.SizeHonest {B : Type} {S : SortInterp B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (II : IfaceInterp S I T) : Prop :=
  II.smp.SizeHonest ∧
    ∀ g x W, (I.dom g).Fits S W x →
      ∀ r : T (II.enc g x), (I.cod g).Fits S (W + I.qCost g) (II.dec g x r)

private theorem mem_support_findM?_some {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {p : α → OracleComp spec Bool} {xs : List α} {a : α}
    (h : some a ∈ (xs.findM? p).support) : a ∈ xs := by
  rw [List.findM?_eq_findSomeM?] at h
  induction xs with
  | nil =>
    rw [List.findSomeM?_nil] at h
    cases OracleComp.eq_of_mem_supportWith_pure h
  | cons x xs ih =>
    rw [List.findSomeM?_cons, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨opt, hopt, hb⟩ := h
    rw [OracleComp.mem_supportWith_bind_iff] at hopt
    obtain ⟨b, -, hopt⟩ := hopt
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hopt
    cases b with
    | false => exact List.mem_cons_of_mem x (ih hb)
    | true =>
      have hax := Option.some.inj (OracleComp.eq_of_mem_supportWith_pure hb)
      exact hax ▸ List.mem_cons_self

private theorem mem_support_consumeFirstML {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {p : α → OracleComp spec Bool} {mark : α → α} {xs : List α} {r : Bool × List α}
    (h : r ∈ (consumeFirstML p mark xs).support) :
    r.2.length = xs.length ∧ ∀ y ∈ r.2, y ∈ xs ∨ ∃ x ∈ xs, y = mark x := by
  induction xs generalizing r with
  | nil =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact ⟨rfl, fun _ hy => nomatch hy⟩
  | cons x xs ih =>
    rw [consumeFirstML, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨b, -, hb⟩ := h
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb
    · rw [OracleComp.mem_supportWith_bind_iff] at hb
      obtain ⟨r', hr', hr⟩ := hb
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hr
      obtain ⟨hlen, hmem⟩ := ih hr'
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inl List.mem_cons_self
      · rcases hmem y hy with h1 | ⟨a, ha, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem x h1)
        · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, rfl⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hb
      refine ⟨rfl, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem x hy)

private theorem mem_support_foldlM {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {f : β → α → OracleComp spec β} {P : ℕ → β → Prop} {xs : List α} {z : β}
    (hz : P 0 z) (hstep : ∀ i b a, a ∈ xs → P i b → ∀ b' ∈ (f b a).support, P (i + 1) b') :
    ∀ b ∈ (xs.foldlM f z).support, P xs.length b := by
  induction xs generalizing z P with
  | nil =>
    intro b hb
    exact (OracleComp.eq_of_mem_supportWith_pure hb) ▸ hz
  | cons x xs ih =>
    intro b hb
    rw [List.foldlM_cons, OracleComp.mem_supportWith_bind_iff] at hb
    obtain ⟨z', hz', hb⟩ := hb
    exact ih (P := fun i y => P (i + 1) y) (hstep 0 z x List.mem_cons_self hz z' hz')
      (fun i b a ha => hstep (i + 1) b a (List.mem_cons_of_mem x ha)) b hb

private theorem mem_support_mapM {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {f : α → OracleComp spec β} {xs : List α} {ys : List β}
    (h : ys ∈ (xs.mapM f).support) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, y ∈ (f x).support := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact ⟨rfl, fun _ hy => nomatch hy⟩
  | cons x xs ih =>
    rw [List.mapM_cons, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨b, hb, hy⟩ := h
    rw [OracleComp.mem_supportWith_bind_iff] at hy
    obtain ⟨bs, hbs, hcons⟩ := hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hcons
    obtain ⟨hlen, hmem⟩ := ih hbs
    refine ⟨by simp [hlen], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨a, ha, hab⟩ := hmem y hy
      exact ⟨a, List.mem_cons_of_mem x ha, hab⟩

private theorem fits_eval_mapM {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {OI : OpsInterp S O} {II : IfaceInterp S I T}
    {Γ : List (Ty B)} {t u : Ty B} {K W Wl : ℕ} {xs : List (t.denote S)}
    {f : Comp O I (t :: Γ) u} {ρ : Env S Γ} (hρ : Env.Fits S W ρ) (hWl : W ≤ Wl)
    (hxs : (Ty.list t).Fits S Wl xs)
    (ih : ∀ W' (ρ' : Env S (t :: Γ)), Env.Fits S W' ρ' →
      ∀ y ∈ (f.eval OI II ρ').support, u.Fits S (W' + f.costAt OI ρ') y)
    {ys : List (u.denote S)}
    (hys : ys ∈ ((xs.take K).mapM fun x => f.eval OI II (.cons x ρ)).support) :
    (Ty.list u).Fits S (Wl + K * (f.cost + 1) + 1) ys := by
  obtain ⟨hlen, hmem⟩ := mem_support_mapM hys
  have htk := List.length_take_le K xs
  have hKmul := Nat.le_mul_of_pos_right K (by omega : 0 < f.cost + 1)
  refine ⟨by omega, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := hmem y hy
  have hK : 1 ≤ K := by cases K with | zero => simp at hx | succ _ => omega
  have hmul := Nat.le_mul_of_pos_left (f.cost + 1) hK
  have hfc := f.costAt_le_cost OI (.cons x ρ)
  exact Ty.fits_mono (by omega) _ _
    (ih Wl (.cons x ρ) ⟨hxs.2 x (List.mem_of_mem_take hx), Env.fits_mono hWl ρ hρ⟩ y hyx)

private theorem fits_eval_consumeFirstM {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {OI : OpsInterp S O} {II : IfaceInterp S I T}
    (hO : OI.SizeHonest) {Γ : List (Ty B)} {t : Ty B} {K W Wl : ℕ} {xs : List (t.denote S)}
    {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t} {ρ : Env S Γ}
    (hρ : Env.Fits S W ρ) (hWl : W ≤ Wl) (hxs : (Ty.list t).Fits S Wl xs)
    {r : Bool × List (t.denote S)}
    (hr : r ∈ (consumeFirstML (fun x => p.eval OI II (.cons x ρ))
      (fun x => mk.eval OI (.cons x ρ)) (xs.take K)).support) :
    (Ty.prod .bool (.list t)).Fits S (Wl + K * (p.cost + mk.cost + 1) + 1) r := by
  obtain ⟨hlen, hmem⟩ := mem_support_consumeFirstML hr
  have htk := List.length_take_le K xs
  have hKmul := Nat.le_mul_of_pos_right K (by omega : 0 < p.cost + mk.cost + 1)
  refine ⟨trivial, by omega, fun y hy => ?_⟩
  rcases hmem y hy with h1 | ⟨x, hx, rfl⟩
  · exact Ty.fits_mono (by omega) _ _ (hxs.2 y (List.mem_of_mem_take h1))
  · have hK : 1 ≤ K := by cases K with | zero => simp at hx | succ _ => omega
    have hmul := Nat.le_mul_of_pos_left (p.cost + mk.cost + 1) hK
    have hmk := mk.costAt_le_cost OI (.cons x ρ)
    exact Ty.fits_mono (by omega) _ _
      (Expr.fits_eval_at hO mk Wl (.cons x ρ)
        ⟨hxs.2 x (List.mem_of_mem_take hx), Env.fits_mono hWl ρ hρ⟩)

private theorem fits_eval_foldM {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {OI : OpsInterp S O} {II : IfaceInterp S I T}
    {Γ : List (Ty B)} {t u : Ty B} {K W W₀ : ℕ} {xs : List (t.denote S)} {z : u.denote S}
    {f : Comp O I (t :: u :: Γ) u} {ρ : Env S Γ} (hρ : Env.Fits S W ρ) (hW₀ : W ≤ W₀)
    (hxs : (Ty.list t).Fits S W₀ xs) (hz : u.Fits S W₀ z)
    (ih : ∀ W' (ρ' : Env S (t :: u :: Γ)), Env.Fits S W' ρ' →
      ∀ y ∈ (f.eval OI II ρ').support, u.Fits S (W' + f.costAt OI ρ') y)
    {y : u.denote S}
    (hy : y ∈ ((xs.take K).foldlM (fun acc x => f.eval OI II (.cons x (.cons acc ρ))) z).support) :
    u.Fits S (W₀ + K * (f.cost + 1) + 1) y := by
  have hres := mem_support_foldlM
    (P := fun i b => u.Fits S (W₀ + i * (f.cost + 1)) b)
    (Ty.fits_mono (by omega) _ _ hz) (fun i b a ha hb b' hb' => by
      have hfc := f.costAt_le_cost OI (.cons a (.cons b ρ))
      have haF := Ty.fits_mono (W' := W₀ + i * (f.cost + 1)) (by omega) _ _
        (hxs.2 a (List.mem_of_mem_take ha))
      exact Ty.fits_mono (by rw [Nat.succ_mul]; omega) _ _
        (ih _ (.cons a (.cons b ρ)) ⟨haF, hb, Env.fits_mono (by omega) ρ hρ⟩ b' hb')) y hy
  have hmul := Nat.mul_le_mul_right (f.cost + 1) (List.length_take_le K xs)
  exact Ty.fits_mono (by omega) _ _ hres

private theorem fits_eval_iter {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {OI : OpsInterp S O} {II : IfaceInterp S I T}
    {Γ : List (Ty B)} {t : Ty B} {n W W₀ : ℕ} {init : t.denote S}
    {body : Comp O I (t :: Γ) t} {ρ : Env S Γ} (hρ : Env.Fits S W ρ) (hW₀ : W ≤ W₀)
    (hinit : t.Fits S W₀ init)
    (ih : ∀ W' (ρ' : Env S (t :: Γ)), Env.Fits S W' ρ' →
      ∀ y ∈ (body.eval OI II ρ').support, t.Fits S (W' + body.costAt OI ρ') y)
    {y : t.denote S}
    (hy : y ∈ (OracleComp.iterate n (fun a => body.eval OI II (.cons a ρ)) init).support) :
    t.Fits S (W₀ + n * (body.cost + 1) + 1) y :=
  Ty.fits_mono (by omega) _ _
    (OracleComp.iterate_invariant (fun i s => t.Fits S (W₀ + i * (body.cost + 1)) s)
      (by simpa using hinit) (fun i s _ hs s' hs' => by
        have hb := body.costAt_le_cost OI (.cons s ρ)
        exact Ty.fits_mono (by rw [Nat.succ_mul]; omega) _ _
          (ih _ (.cons s ρ) ⟨hs, Env.fits_mono (by omega) ρ hρ⟩ s' hs')) y hy)

/-- **Result-size soundness for monadic programs.** Evaluating `c` in an environment that fits at
`W`, under size-honest interpretations `OI` and `II`, produces only outputs in
`(c.eval OI II ρ).support` that fit at `W + c.costAt OI ρ`. -/
theorem Comp.fits_eval_at {B : Type} {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} {OI : OpsInterp S O} {II : IfaceInterp S I T}
    (hO : OI.SizeHonest) (hI : II.SizeHonest)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O I Γ t) (W : ℕ) (ρ : Env S Γ) (hρ : Env.Fits S W ρ) :
    ∀ y ∈ (c.eval OI II ρ).support, t.Fits S (W + c.costAt OI ρ) y := by
  induction c generalizing W with
    (intro y hy; simp only [Comp.eval, Comp.costAt] at hy ⊢)
  | ret e =>
    exact Ty.fits_mono (by omega) _ _
      (OracleComp.eq_of_mem_supportWith_pure hy ▸ Expr.fits_eval_at hO e W ρ hρ)
  | bind c k ihc ihk =>
    rcases hp : c.pureEval? OI ρ with _ | a <;> dsimp only
    · obtain ⟨a, ha, hy⟩ := OracleComp.mem_supportWith_bind_iff.1 hy
      have := k.costAt_le_cost OI (.cons a ρ)
      exact Ty.fits_mono (by omega) _ _
        (ihk _ (.cons a ρ) ⟨ihc W ρ hρ a ha, Env.fits_mono (by omega) ρ hρ⟩ y hy)
    · rw [c.pureEval?_sound OI II ρ hp, pure_bind] at hy
      exact Ty.fits_mono (by omega) _ _ (ihk _ (.cons a ρ)
        ⟨ihc W ρ hρ a (by rw [c.pureEval?_sound OI II ρ hp]; rfl), Env.fits_mono (by omega) ρ hρ⟩
        y hy)
  | ite b _ _ ihc ihd =>
    cases hb : b.eval OI ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy ⊢ <;>
      [exact Ty.fits_mono (by omega) _ _ (ihd W ρ hρ y hy);
       exact Ty.fits_mono (by omega) _ _ (ihc W ρ hρ y hy)]
  | caseOpt e _ _ ihn ihs =>
    rcases he : e.eval OI ρ with _ | a <;> simp only [he] at hy ⊢
    · exact Ty.fits_mono (by omega) _ _ (ihn W ρ hρ y hy)
    · exact Ty.fits_mono (by omega) _ _
        (ihs _ (.cons a ρ) ⟨he ▸ Expr.fits_eval_at hO e W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩ y hy)
  | caseSum e _ _ ihl ihr =>
    rcases he : e.eval OI ρ with a | b <;> simp only [he] at hy ⊢
    · exact Ty.fits_mono (by omega) _ _
        (ihl _ (.cons a ρ) ⟨he ▸ Expr.fits_eval_at hO e W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩ y hy)
    · exact Ty.fits_mono (by omega) _ _
        (ihr _ (.cons b ρ) ⟨he ▸ Expr.fits_eval_at hO e W ρ hρ, Env.fits_mono (by omega) ρ hρ⟩ y hy)
  | sample s e =>
    rw [OracleComp.support, OracleComp.supportWith_interpret] at hy
    have hsub := OracleComp.supportWith_mono (fun _ => Set.subset_univ _) _ hy
    exact Ty.fits_mono (by omega) _ _ (hI.1 s _ _ (Expr.fits_eval_at hO e W ρ hρ) y hsub)
  | query g e =>
    obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.1 hy
    exact Ty.fits_mono (by omega) _ _ (hI.2 g _ _ (Expr.fits_eval_at hO e W ρ hρ) r)
  | iter _ e _ ih =>
    exact Ty.fits_mono (by omega) _ _
      (fits_eval_iter hρ (Nat.le_add_right W _) (Expr.fits_eval_at hO e W ρ hρ) ih hy)
  | findM _ l _ _ =>
    exact Ty.fits_opt_iff.2 fun a ha => Ty.fits_mono (by omega) _ _ ((Expr.fits_eval_at hO l W ρ
      hρ).2 a (List.mem_of_mem_take (mem_support_findM?_some (Option.mem_def.1 ha ▸ hy))))
  | anyM _ _ _ _ => trivial
  | mapM _ l _ ih =>
    exact Ty.fits_mono (by omega) _ _
      (fits_eval_mapM hρ (Nat.le_add_right W _) (Expr.fits_eval_at hO l W ρ hρ) ih hy)
  | consumeFirstM _ l _ _ _ =>
    exact Ty.fits_mono (by omega) _ _
      (fits_eval_consumeFirstM hO hρ (Nat.le_add_right W _) (Expr.fits_eval_at hO l W ρ hρ) hy)
  | foldM _ l z _ ih =>
    exact Ty.fits_mono (by omega) _ _
      (fits_eval_foldM (W₀ := W + l.costAt OI ρ + z.costAt OI ρ) hρ (by omega)
        (Ty.fits_mono (by omega) _ _ (Expr.fits_eval_at hO l W ρ hρ))
        (Ty.fits_mono (by omega) _ _ (Expr.fits_eval_at hO z W ρ hρ)) ih hy)

end Cslib.Computability.CostedIR
