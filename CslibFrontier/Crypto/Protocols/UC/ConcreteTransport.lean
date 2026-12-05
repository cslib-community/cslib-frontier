/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.AttackResources
public import CslibFrontier.Crypto.Game.Transport
public import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Concrete UC Resource Budgets, Call Schedules, and `UCBudget` Cost Transformers

Provides the UC-specific concrete resource structures separated from model-independent game
transport (`CslibFrontier.Crypto.Game.Transport`) and from static-corruption UC execution
(`CslibFrontier.Crypto.Protocols.UC.Concrete`):

* `Cslib.Crypto.Protocols.UC.UCBudget`: interface-indexed concrete resource budget with independent
  coordinates `(time, codeSize, workspace, queries, maxMsgLen)` and componentwise partial order
  `UCBudget.Fits`, plus an explicit one-way monotone bridge `UCBudget.ofAttackResources` from
  `Game.AttackResources.Fits` and an explicit full-reply-length bound `fullReplyBits` (since
  `Game.AttackResources.execution.replyBits` bounds only the reply prefix read by the attack).
* `Cslib.Crypto.Protocols.UC.CallBudget`: preordered wrapper around polynomial total-call
  schedules `Polynomial ℕ` (`OracleComp.IsQueryBounded`, counting all `OracleComp` calls including
  private coin samples), kept strictly separate from per-port `UCBudget.queries`.
* `UCBudget` combinators on `Game.CostTransformer`: `addConst`, `scale`, and `relabel` with
  `UCBudget.IsPolynomial` preservation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCBudget`, `Cslib.Crypto.Protocols.UC.UCBudget.Fits`,
  `Cslib.Crypto.Protocols.UC.UCBudget.IsPolynomial`,
  `Cslib.Crypto.Protocols.UC.UCBudget.ofAttackResources`.
* `Cslib.Crypto.Protocols.UC.CallBudget`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCBudget.fits_of_attackResources_fits`,
  `Cslib.Crypto.Protocols.UC.UCBudget.isPolynomial_ofAttackResources`: explicit monotone and
  polynomial-preserving bridge from `Game.AttackResources` and explicit full-reply bounds to
  `UCBudget`.
* `Cslib.Crypto.Game.CostTransformer.addConst`, `.scale`, `.relabel` and their `Preserves`
  theorems for `UCBudget.IsPolynomial`.

All definitions and theorems here are original composition infrastructure (#11047, #4088).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Interface-indexed concrete UC budgets -/

/-- Interface-indexed concrete UC resource budget. Each coordinate carries independent units:
execution steps (`time`), static description bits (`codeSize`), peak workspace bits (`workspace`),
per-port query count (`queries`), and per-port maximum message bit-length (`maxMsgLen`). No scalar
total across unrelated units is formed. -/
@[ext] structure UCBudget (Port : Type) where
  /-- Maximum online execution steps. -/
  time : ℕ
  /-- Maximum static description size in bits. -/
  codeSize : ℕ
  /-- Maximum peak workspace in bits. -/
  workspace : ℕ
  /-- Maximum number of queries issued on each port. -/
  queries : Port → ℕ
  /-- Maximum encoded message bit-length on each port. -/
  maxMsgLen : Port → ℕ

namespace UCBudget

variable {Port : Type}

/-- `used` fits `budget` when every coordinate of `used` is bounded by the corresponding
coordinate of `budget` (componentwise, with no cross-unit aggregation). -/
structure Fits (used budget : UCBudget Port) : Prop where
  /-- Time bound fits. -/
  time : used.time ≤ budget.time
  /-- Code-size bound fits. -/
  codeSize : used.codeSize ≤ budget.codeSize
  /-- Workspace bound fits. -/
  workspace : used.workspace ≤ budget.workspace
  /-- Per-port query counts fit. -/
  queries : ∀ p, used.queries p ≤ budget.queries p
  /-- Per-port maximum message lengths fit. -/
  maxMsgLen : ∀ p, used.maxMsgLen p ≤ budget.maxMsgLen p

instance [Fintype Port] (used budget : UCBudget Port) : Decidable (used.Fits budget) :=
  decidable_of_iff
    (used.time ≤ budget.time ∧ used.codeSize ≤ budget.codeSize ∧
      used.workspace ≤ budget.workspace ∧ (∀ p, used.queries p ≤ budget.queries p) ∧
      (∀ p, used.maxMsgLen p ≤ budget.maxMsgLen p))
    ⟨fun ⟨ht, hc, hw, hq, hm⟩ => ⟨ht, hc, hw, hq, hm⟩,
      fun h => ⟨h.time, h.codeSize, h.workspace, h.queries, h.maxMsgLen⟩⟩

instance : PartialOrder (UCBudget Port) where
  le := Fits
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨h₁.time.trans h₂.time, h₁.codeSize.trans h₂.codeSize, h₁.workspace.trans h₂.workspace,
      fun p => (h₁.queries p).trans (h₂.queries p),
      fun p => (h₁.maxMsgLen p).trans (h₂.maxMsgLen p)⟩
  le_antisymm a b hab hba := by
    ext p
    · exact Nat.le_antisymm hab.time hba.time
    · exact Nat.le_antisymm hab.codeSize hba.codeSize
    · exact Nat.le_antisymm hab.workspace hba.workspace
    · exact Nat.le_antisymm (hab.queries p) (hba.queries p)
    · exact Nat.le_antisymm (hab.maxMsgLen p) (hba.maxMsgLen p)

/-- Ordering on `UCBudget Port` is componentwise `Fits`. -/
theorem le_iff_fits (used budget : UCBudget Port) : used ≤ budget ↔ used.Fits budget :=
  Iff.rfl

/-- Every budget fits itself. -/
theorem fits_refl (b : UCBudget Port) : b.Fits b := (le_iff_fits b b).mp le_rfl

instance : Zero (UCBudget Port) where
  zero := ⟨0, 0, 0, fun _ => 0, fun _ => 0⟩

instance : Bot (UCBudget Port) where
  bot := 0

instance : OrderBot (UCBudget Port) where
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

instance : SemilatticeSup (UCBudget Port) where
  sup a b := ⟨max a.time b.time, max a.codeSize b.codeSize, max a.workspace b.workspace,
    fun p => max (a.queries p) (b.queries p), fun p => max (a.maxMsgLen p) (b.maxMsgLen p)⟩
  le_sup_left _ _ := ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _,
    fun _ => le_max_left _ _, fun _ => le_max_left _ _⟩
  le_sup_right _ _ := ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun _ => le_max_right _ _, fun _ => le_max_right _ _⟩
  sup_le _ _ _ ha hb := ⟨max_le ha.time hb.time, max_le ha.codeSize hb.codeSize,
    max_le ha.workspace hb.workspace,
    fun p => max_le (ha.queries p) (hb.queries p),
    fun p => max_le (ha.maxMsgLen p) (hb.maxMsgLen p)⟩

instance : Add (UCBudget Port) where
  add a b := ⟨a.time + b.time, a.codeSize + b.codeSize, a.workspace + b.workspace,
    fun p => a.queries p + b.queries p, fun p => a.maxMsgLen p + b.maxMsgLen p⟩

instance : SMul ℕ (UCBudget Port) where
  smul c b := ⟨c * b.time, c * b.codeSize, c * b.workspace,
    fun p => c * b.queries p, fun p => c * b.maxMsgLen p⟩

@[simp] theorem zero_time : (0 : UCBudget Port).time = 0 := rfl
@[simp] theorem zero_codeSize : (0 : UCBudget Port).codeSize = 0 := rfl
@[simp] theorem zero_workspace : (0 : UCBudget Port).workspace = 0 := rfl
@[simp] theorem zero_queries (p : Port) : (0 : UCBudget Port).queries p = 0 := rfl
@[simp] theorem zero_maxMsgLen (p : Port) : (0 : UCBudget Port).maxMsgLen p = 0 := rfl

@[simp] theorem add_time (a b : UCBudget Port) : (a + b).time = a.time + b.time := rfl
@[simp] theorem add_codeSize (a b : UCBudget Port) :
    (a + b).codeSize = a.codeSize + b.codeSize := rfl
@[simp] theorem add_workspace (a b : UCBudget Port) :
    (a + b).workspace = a.workspace + b.workspace := rfl
@[simp] theorem add_queries (a b : UCBudget Port) (p : Port) :
    (a + b).queries p = a.queries p + b.queries p := rfl
@[simp] theorem add_maxMsgLen (a b : UCBudget Port) (p : Port) :
    (a + b).maxMsgLen p = a.maxMsgLen p + b.maxMsgLen p := rfl

@[simp] theorem smul_time (c : ℕ) (b : UCBudget Port) : (c • b).time = c * b.time := rfl
@[simp] theorem smul_codeSize (c : ℕ) (b : UCBudget Port) :
    (c • b).codeSize = c * b.codeSize := rfl
@[simp] theorem smul_workspace (c : ℕ) (b : UCBudget Port) :
    (c • b).workspace = c * b.workspace := rfl
@[simp] theorem smul_queries (c : ℕ) (b : UCBudget Port) (p : Port) :
    (c • b).queries p = c * b.queries p := rfl
@[simp] theorem smul_maxMsgLen (c : ℕ) (b : UCBudget Port) (p : Port) :
    (c • b).maxMsgLen p = c * b.maxMsgLen p := rfl

@[simp] theorem sup_time (a b : UCBudget Port) : (a ⊔ b).time = max a.time b.time := rfl
@[simp] theorem sup_codeSize (a b : UCBudget Port) :
    (a ⊔ b).codeSize = max a.codeSize b.codeSize := rfl
@[simp] theorem sup_workspace (a b : UCBudget Port) :
    (a ⊔ b).workspace = max a.workspace b.workspace := rfl
@[simp] theorem sup_queries (a b : UCBudget Port) (p : Port) :
    (a ⊔ b).queries p = max (a.queries p) (b.queries p) := rfl
@[simp] theorem sup_maxMsgLen (a b : UCBudget Port) (p : Port) :
    (a ⊔ b).maxMsgLen p = max (a.maxMsgLen p) (b.maxMsgLen p) := rfl

/-- Componentwise budget addition is monotone in both arguments. -/
theorem add_le_add {a₁ a₂ b₁ b₂ : UCBudget Port} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ :=
  ⟨Nat.add_le_add ha.time hb.time, Nat.add_le_add ha.codeSize hb.codeSize,
    Nat.add_le_add ha.workspace hb.workspace,
    fun p => Nat.add_le_add (ha.queries p) (hb.queries p),
    fun p => Nat.add_le_add (ha.maxMsgLen p) (hb.maxMsgLen p)⟩

/-- Componentwise scalar scaling is monotone in both the scalar and the budget. -/
theorem smul_le_smul {c₁ c₂ : ℕ} {b₁ b₂ : UCBudget Port} (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) :
    c₁ • b₁ ≤ c₂ • b₂ :=
  ⟨Nat.mul_le_mul hc hb.time, Nat.mul_le_mul hc hb.codeSize, Nat.mul_le_mul hc hb.workspace,
    fun p => Nat.mul_le_mul hc (hb.queries p), fun p => Nat.mul_le_mul hc (hb.maxMsgLen p)⟩

/-- Pull back a `Port₁`-indexed budget along a port map `f : Port₂ → Port₁`. -/
@[expose] def relabel {Port₁ Port₂ : Type} (f : Port₂ → Port₁) (b : UCBudget Port₁) :
    UCBudget Port₂ where
  time := b.time
  codeSize := b.codeSize
  workspace := b.workspace
  queries p := b.queries (f p)
  maxMsgLen p := b.maxMsgLen (f p)

/-- Relabeling preserves the componentwise partial order. -/
theorem relabel_mono {Port₁ Port₂ : Type} (f : Port₂ → Port₁) {b₁ b₂ : UCBudget Port₁}
    (h : b₁ ≤ b₂) : b₁.relabel f ≤ b₂.relabel f :=
  ⟨h.time, h.codeSize, h.workspace, fun p => h.queries (f p), fun p => h.maxMsgLen (f p)⟩

/-- A `UCBudget` schedule `r : ℕ → UCBudget Port` is polynomial when every coordinate (including
each port's query count and maximum message length) is independently polynomially bounded. -/
structure IsPolynomial (r : ℕ → UCBudget Port) : Prop where
  /-- Time schedule is polynomially bounded. -/
  time : PolynomiallyBounded fun κ => (r κ).time
  /-- Code-size schedule is polynomially bounded. -/
  codeSize : PolynomiallyBounded fun κ => (r κ).codeSize
  /-- Workspace schedule is polynomially bounded. -/
  workspace : PolynomiallyBounded fun κ => (r κ).workspace
  /-- Each port's query-count schedule is polynomially bounded. -/
  queries : ∀ p, PolynomiallyBounded fun κ => (r κ).queries p
  /-- Each port's message-length schedule is polynomially bounded. -/
  maxMsgLen : ∀ p, PolynomiallyBounded fun κ => (r κ).maxMsgLen p

/-- A constant budget is polynomial. -/
theorem IsPolynomial.const (b : UCBudget Port) : IsPolynomial (fun _ => b) where
  time := .const _
  codeSize := .const _
  workspace := .const _
  queries _ := .const _
  maxMsgLen _ := .const _

/-- The zero budget schedule is polynomial. -/
theorem IsPolynomial.zero : IsPolynomial (fun _ => (0 : UCBudget Port)) :=
  IsPolynomial.const 0

/-- A schedule pointwise dominated by a polynomial schedule is polynomial. -/
theorem IsPolynomial.mono {r₁ r₂ : ℕ → UCBudget Port} (h : IsPolynomial r₂)
    (hle : ∀ κ, r₁ κ ≤ r₂ κ) : IsPolynomial r₁ where
  time := h.time.mono_of_le fun κ => (hle κ).time
  codeSize := h.codeSize.mono_of_le fun κ => (hle κ).codeSize
  workspace := h.workspace.mono_of_le fun κ => (hle κ).workspace
  queries p := (h.queries p).mono_of_le fun κ => (hle κ).queries p
  maxMsgLen p := (h.maxMsgLen p).mono_of_le fun κ => (hle κ).maxMsgLen p

/-- Pointwise sums of polynomial budget schedules are polynomial. -/
theorem IsPolynomial.add {r₁ r₂ : ℕ → UCBudget Port} (h₁ : IsPolynomial r₁)
    (h₂ : IsPolynomial r₂) : IsPolynomial (fun κ => r₁ κ + r₂ κ) where
  time := h₁.time.add h₂.time
  codeSize := h₁.codeSize.add h₂.codeSize
  workspace := h₁.workspace.add h₂.workspace
  queries p := (h₁.queries p).add (h₂.queries p)
  maxMsgLen p := (h₁.maxMsgLen p).add (h₂.maxMsgLen p)

/-- Pointwise suprema of polynomial budget schedules are polynomial. -/
theorem IsPolynomial.sup {r₁ r₂ : ℕ → UCBudget Port} (h₁ : IsPolynomial r₁)
    (h₂ : IsPolynomial r₂) : IsPolynomial (fun κ => r₁ κ ⊔ r₂ κ) where
  time := h₁.time.max h₂.time
  codeSize := h₁.codeSize.max h₂.codeSize
  workspace := h₁.workspace.max h₂.workspace
  queries p := (h₁.queries p).max (h₂.queries p)
  maxMsgLen p := (h₁.maxMsgLen p).max (h₂.maxMsgLen p)

/-- Scaling a polynomial budget schedule by a polynomially bounded scalar is polynomial. -/
theorem IsPolynomial.smul {c : ℕ → ℕ} {r : ℕ → UCBudget Port} (hc : PolynomiallyBounded c)
    (hr : IsPolynomial r) : IsPolynomial (fun κ => c κ • r κ) where
  time := hc.mul hr.time
  codeSize := hc.mul hr.codeSize
  workspace := hc.mul hr.workspace
  queries p := hc.mul (hr.queries p)
  maxMsgLen p := hc.mul (hr.maxMsgLen p)

/-- Relabeling preserves polynomial budget schedules. -/
theorem IsPolynomial.relabel {Port₁ Port₂ : Type} (f : Port₂ → Port₁) {r : ℕ → UCBudget Port₁}
    (h : IsPolynomial r) : IsPolynomial (fun κ => (r κ).relabel f) where
  time := h.time
  codeSize := h.codeSize
  workspace := h.workspace
  queries p := h.queries (f p)
  maxMsgLen p := h.maxMsgLen (f p)

/-! ### Explicit bridge from `Game.AttackResources` to `UCBudget` -/

/-- Coarse one-way projection from `Game.AttackResources` and an explicit full-reply-length bound
`fullReplyBits` into a per-port `UCBudget Port`.
`Game.AttackResources.Fits` tracks retained artifact inventories and named online execution phases
separately, while `r.execution.replyBits` bounds only the reply prefix read by the attack (a one-bit
read from a longer oracle reply fits small `replyBits` without bounding the full reply). To claim
per-port `maxMsgLen`, callers supply explicit full-reply-length evidence `fullReplyBits` alongside
`r`. -/
@[expose] def ofAttackResources (Port : Type) (r : Game.AttackResources) (fullReplyBits : ℕ) :
    UCBudget Port where
  time := r.execution.onlineTime
  codeSize := r.adversaryBits + r.reducerBits + r.programBits + r.generatedProgramBits +
    r.generatorBits + r.compilerBits + r.interpreterBits + r.controllerBits +
    r.handlerBits + r.tableBits
  workspace := r.execution.onlineWorkspace
  queries _ := r.execution.classicalQueries
  maxMsgLen _ := max r.execution.requestBits fullReplyBits

/-- `Game.AttackResources.Fits` together with a full-reply-length bound implies componentwise
`UCBudget.Fits` under `ofAttackResources`. -/
theorem fits_of_attackResources_fits (Port : Type) {used budget : Game.AttackResources}
    {usedFullReply budgetFullReply : ℕ} (h : used.Fits budget)
    (hrep : usedFullReply ≤ budgetFullReply) :
    (ofAttackResources Port used usedFullReply).Fits
      (ofAttackResources Port budget budgetFullReply) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, htime, hws, _, _, _, _, hq,
    _, _, _, hreq, _, _⟩
  refine ⟨htime, ?_, hws, fun _ => hq, fun _ => max_le_max hreq hrep⟩
  dsimp only [ofAttackResources]
  omega

/-- Polynomial `Game.AttackResources` and full-reply schedules project to `UCBudget.IsPolynomial`
schedules. -/
theorem isPolynomial_ofAttackResources (Port : Type) {r : ℕ → Game.AttackResources}
    {fullReply : ℕ → ℕ} (h : Game.AttackResources.IsPolynomial r)
    (hrep : PolynomiallyBounded fullReply) :
    IsPolynomial (fun κ => ofAttackResources Port (r κ) (fullReply κ)) where
  time := h.onlineTime
  codeSize :=
    ((((((((h.adversaryBits.add h.reducerBits).add h.programBits).add
      h.generatedProgramBits).add h.generatorBits).add h.compilerBits).add
      h.interpreterBits).add h.controllerBits).add h.handlerBits).add h.tableBits
  workspace := h.onlineWorkspace
  queries _ := h.classicalQueries
  maxMsgLen _ := h.requestBits.max hrep

end UCBudget

/-! ### Preordered total-call schedules -/

/-- Preordered wrapper around total-call schedules `Polynomial ℕ` (`OracleComp.IsQueryBounded`,
counting all calls including private coin samples), ordered pointwise on `ℕ`. Kept strictly
separate from per-port `UCBudget.queries`. -/
@[ext] structure CallBudget where
  /-- Polynomial total-call bound per security parameter. -/
  poly : Polynomial ℕ

instance : Preorder CallBudget where
  le p q := ∀ κ, p.poly.eval κ ≤ q.poly.eval κ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ κ := (h₁ κ).trans (h₂ κ)

end Cslib.Crypto.Protocols.UC

/-! ### `UCBudget` transformers on `Game.CostTransformer` -/

namespace Cslib.Crypto.Game.CostTransformer

section UCBudgetTransformers

open Cslib.Crypto.Protocols.UC

variable {Port Port₁ Port₂ : Type}

/-- Add a parameter-indexed overhead budget `b κ` to the incoming `UCBudget`. -/
@[expose] def addConst (b : ℕ → UCBudget Port) :
    CostTransformer (UCBudget Port) (UCBudget Port) :=
  fun κ => ⟨fun r => r + b κ, fun _ _ h => UCBudget.add_le_add h le_rfl⟩

/-- Adding a polynomial overhead budget preserves `UCBudget.IsPolynomial`. -/
theorem preserves_addConst {b : ℕ → UCBudget Port} (hb : UCBudget.IsPolynomial b) :
    (addConst b).Preserves UCBudget.IsPolynomial UCBudget.IsPolynomial :=
  fun _ hr => hr.add hb

/-- Scale the incoming `UCBudget` by a parameter-indexed factor `c κ`. -/
@[expose] def scale (c : ℕ → ℕ) : CostTransformer (UCBudget Port) (UCBudget Port) :=
  fun κ => ⟨fun r => c κ • r, fun _ _ h => UCBudget.smul_le_smul le_rfl h⟩

/-- Scaling by a polynomially bounded factor preserves `UCBudget.IsPolynomial`. -/
theorem preserves_scale {c : ℕ → ℕ} (hc : PolynomiallyBounded c) :
    (scale (Port := Port) c).Preserves UCBudget.IsPolynomial UCBudget.IsPolynomial :=
  fun _ hr => hr.smul hc

/-- Pull back a `UCBudget` along a port map `f : Port₂ → Port₁`. -/
@[expose] def relabel (f : Port₂ → Port₁) :
    CostTransformer (UCBudget Port₁) (UCBudget Port₂) :=
  ofOrderHom ⟨UCBudget.relabel f, fun _ _ h => UCBudget.relabel_mono f h⟩

/-- Port relabeling preserves `UCBudget.IsPolynomial`. -/
theorem preserves_relabel (f : Port₂ → Port₁) :
    (relabel f).Preserves UCBudget.IsPolynomial UCBudget.IsPolynomial :=
  fun _ hr => hr.relabel f

end UCBudgetTransformers

end Cslib.Crypto.Game.CostTransformer
