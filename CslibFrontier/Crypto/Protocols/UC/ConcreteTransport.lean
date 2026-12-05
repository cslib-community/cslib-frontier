/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.AttackResources
public import Cslib.Foundations.Data.Polynomial.Monotone
public import Mathlib.Order.Hom.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Model-Independent Concrete UC Budgets, Order-Hom Transformers, and Game Transport

This module separates the model-independent concrete resource algebra and game-transport laws from
the fixed-party, static-corruption UC execution (`ConcreteTest`, `Finset (Fin n)`, `Environment`,
`Sampler`, and `exec` in `CslibFrontier.Crypto.Protocols.UC.Concrete`).

It provides four model-independent building blocks reusable across static UC, adaptive and
dynamic-session UC, and global-setup UC:

* `Cslib.Crypto.Protocols.UC.UCBudget`: interface-indexed concrete resource budget with independent
  coordinates `(time, codeSize, workspace, queries, maxMsgLen)` and componentwise partial order
  `UCBudget.Fits`, plus an explicit one-way monotone bridge `UCBudget.ofAttackResources` from
  `Game.AttackResources.Fits` without conflating retained artifact inventories and per-port bounds.
* `Cslib.Crypto.Protocols.UC.CallBudget`: preordered wrapper around polynomial call schedules
  `Polynomial ℕ`, ordered pointwise on `ℕ`.
* `Cslib.Crypto.Protocols.UC.CostTransformer`: security-parameter-indexed monotone resource maps
  defined directly as Mathlib's `ℕ → (R₁ →o R₂)` (`OrderHom`), reusing Mathlib's `OrderHom.id`,
  `OrderHom.comp`, `OrderHom.const`, and pointwise preorder/partial-order instances.
* `Cslib.Crypto.Protocols.UC.GameTransport`: model-independent concrete game-and-admission transport
  over an abstract test space `Test` and resource preorders `Res₁`, `Res₂`, with reflexivity,
  monotonicity, transitivity, parameter-and-budget-indexed test pullback (`GameTransport.pullback`),
  multi-hop hybrid chaining (`GameTransport.hybrid`), and asymptotic schedule lifting
  (`GameTransport.indistinguishable`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCBudget`, `Cslib.Crypto.Protocols.UC.UCBudget.Fits`,
  `Cslib.Crypto.Protocols.UC.UCBudget.IsPolynomial`,
  `Cslib.Crypto.Protocols.UC.UCBudget.ofAttackResources`.
* `Cslib.Crypto.Protocols.UC.CallBudget`.
* `Cslib.Crypto.Protocols.UC.CostTransformer`,
  `Cslib.Crypto.Protocols.UC.CostTransformer.Preserves`.
* `Cslib.Crypto.Protocols.UC.GameTransport`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCBudget.fits_of_attackResources_fits`,
  `Cslib.Crypto.Protocols.UC.UCBudget.isPolynomial_ofAttackResources`: explicit monotone and
  polynomial-preserving bridge from `Game.AttackResources` to `UCBudget`.
* `Cslib.Crypto.Protocols.UC.GameTransport.refl`, `.mono`, `.trans`, `.pullback`, `.hybrid`,
  `.indistinguishable`: model-independent concrete transport and composition laws.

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

/-- Coarse one-way projection from `Game.AttackResources` into a per-port `UCBudget Port`.
`Game.AttackResources.Fits` tracks per-kind retained artifact inventories and named online
execution phases separately, whereas `UCBudget Port` tracks per-port query/message upper bounds.
This explicit bridge sums retained artifact bits into `codeSize` and broadcasts `classicalQueries`
and `max requestBits replyBits` as uniform per-port upper bounds without conflating the two
representations. -/
@[expose] def ofAttackResources (Port : Type) (r : Game.AttackResources) : UCBudget Port where
  time := r.execution.onlineTime
  codeSize := r.adversaryBits + r.reducerBits + r.programBits + r.generatedProgramBits +
    r.generatorBits + r.compilerBits + r.interpreterBits + r.controllerBits +
    r.handlerBits + r.tableBits
  workspace := r.execution.onlineWorkspace
  queries _ := r.execution.classicalQueries
  maxMsgLen _ := max r.execution.requestBits r.execution.replyBits

/-- `Game.AttackResources.Fits` implies componentwise `UCBudget.Fits` under `ofAttackResources`. -/
theorem fits_of_attackResources_fits (Port : Type) {used budget : Game.AttackResources}
    (h : used.Fits budget) :
    (ofAttackResources Port used).Fits (ofAttackResources Port budget) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, htime, hws, _, _, _, _, hq,
    _, _, _, hreq, hrep, _⟩
  refine ⟨htime, ?_, hws, fun _ => hq, fun _ => max_le_max hreq hrep⟩
  dsimp only [ofAttackResources]
  omega

/-- Polynomial `Game.AttackResources` schedules project to `UCBudget.IsPolynomial` schedules. -/
theorem isPolynomial_ofAttackResources (Port : Type) {r : ℕ → Game.AttackResources}
    (h : Game.AttackResources.IsPolynomial r) :
    IsPolynomial (fun κ => ofAttackResources Port (r κ)) where
  time := h.onlineTime
  codeSize :=
    ((((((((h.adversaryBits.add h.reducerBits).add h.programBits).add
      h.generatedProgramBits).add h.generatorBits).add h.compilerBits).add
      h.interpreterBits).add h.controllerBits).add h.handlerBits).add h.tableBits
  workspace := h.onlineWorkspace
  queries _ := h.classicalQueries
  maxMsgLen _ := h.requestBits.max h.replyBits

end UCBudget

/-! ### Preordered polynomial call schedules -/

/-- Preordered wrapper around polynomial call schedules `Polynomial ℕ`, ordered pointwise on `ℕ`.
Shared across static, adaptive, and global-setup call-bounded UC adapters. -/
@[ext] structure CallBudget where
  /-- Polynomial call-count bound per security parameter. -/
  poly : Polynomial ℕ

instance : Preorder CallBudget where
  le p q := ∀ κ, p.poly.eval κ ≤ q.poly.eval κ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ κ := (h₁ κ).trans (h₂ κ)

/-! ### Monotone cost transformers via Mathlib `OrderHom` -/

/-- Security-parameter-indexed monotone resource transformer mapping budgets in `R₁` to
budgets in `R₂`, defined directly as a pointwise family of Mathlib `OrderHom`s (`ℕ → R₁ →o R₂`).
Reuses Mathlib's `OrderHom.id`, `OrderHom.comp`, `OrderHom.const`, and pointwise `Preorder` and
`PartialOrder` instances. -/
abbrev CostTransformer (R₁ R₂ : Type*) [Preorder R₁] [Preorder R₂] :=
  ℕ → R₁ →o R₂

namespace CostTransformer

section Basic

variable {R R₁ R₂ R₃ : Type*} [Preorder R] [Preorder R₁] [Preorder R₂] [Preorder R₃]

/-- Monotonicity of a cost transformer at security parameter `κ`. -/
theorem mono (Φ : CostTransformer R₁ R₂) (κ : ℕ) {r₁ r₂ : R₁} (h : r₁ ≤ r₂) :
    Φ κ r₁ ≤ Φ κ r₂ :=
  (Φ κ).monotone h

/-- The identity cost transformer (`fun _ => OrderHom.id`). -/
@[expose] def id : CostTransformer R R :=
  fun _ => OrderHom.id

/-- Pointwise `OrderHom.comp` of two cost transformers (`(Ψ.comp Φ) κ r = Ψ κ (Φ κ r)`). -/
@[expose] def comp (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂) :
    CostTransformer R₁ R₃ :=
  fun κ => (Ψ κ).comp (Φ κ)

/-- Constant cost transformer ignoring the source budget (`fun κ => OrderHom.const _ (f κ)`). -/
@[expose] def const (f : ℕ → R₂) : CostTransformer R₁ R₂ :=
  fun κ => OrderHom.const R₁ (f κ)

/-- Lift a parameter-independent `OrderHom` to a `CostTransformer`. -/
@[expose] def ofOrderHom (f : R₁ →o R₂) : CostTransformer R₁ R₂ :=
  fun _ => f

@[simp] theorem id_apply (κ : ℕ) (r : R) :
    (CostTransformer.id : CostTransformer R R) κ r = r :=
  rfl

@[simp] theorem comp_apply (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂)
    (κ : ℕ) (r : R₁) : (Ψ.comp Φ) κ r = Ψ κ (Φ κ r) :=
  rfl

@[simp] theorem const_apply (f : ℕ → R₂) (κ : ℕ) (r : R₁) :
    (CostTransformer.const f : CostTransformer R₁ R₂) κ r = f κ :=
  rfl

@[simp] theorem ofOrderHom_apply (f : R₁ →o R₂) (κ : ℕ) (r : R₁) :
    (CostTransformer.ofOrderHom f) κ r = f r :=
  rfl

/-- Composition of cost transformers is associative. -/
theorem comp_assoc {R₄ : Type*} [Preorder R₄]
    (Ξ : CostTransformer R₃ R₄) (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂) :
    (Ξ.comp Ψ).comp Φ = Ξ.comp (Ψ.comp Φ) :=
  rfl

@[simp] theorem comp_id (Φ : CostTransformer R₁ R₂) : Φ.comp CostTransformer.id = Φ :=
  funext fun κ => OrderHom.comp_id (Φ κ)

@[simp] theorem id_comp (Φ : CostTransformer R₁ R₂) : CostTransformer.id.comp Φ = Φ :=
  funext fun κ => OrderHom.id_comp (Φ κ)

/-- A cost transformer preserves a schedule class `P₁` into `P₂` when mapping every `P₁`-schedule
pointwise yields a `P₂`-schedule. -/
@[expose] def Preserves (Φ : CostTransformer R₁ R₂)
    (P₁ : (ℕ → R₁) → Prop) (P₂ : (ℕ → R₂) → Prop) : Prop :=
  ∀ r : ℕ → R₁, P₁ r → P₂ (fun κ => Φ κ (r κ))

/-- The identity cost transformer preserves any schedule class. -/
theorem Preserves.id (P : (ℕ → R) → Prop) :
    (CostTransformer.id : CostTransformer R R).Preserves P P :=
  fun _ hr => hr

/-- Composition of schedule-preserving cost transformers preserves schedules. -/
theorem Preserves.comp {P₁ : (ℕ → R₁) → Prop} {P₂ : (ℕ → R₂) → Prop} {P₃ : (ℕ → R₃) → Prop}
    {Ψ : CostTransformer R₂ R₃} {Φ : CostTransformer R₁ R₂}
    (hΨ : Ψ.Preserves P₂ P₃) (hΦ : Φ.Preserves P₁ P₂) :
    (Ψ.comp Φ).Preserves P₁ P₃ :=
  fun r hr => hΨ (fun κ => Φ κ (r κ)) (hΦ r hr)

end Basic

section UCBudgetTransformers

variable {Port Port₁ Port₂ : Type}

/-- Add a parameter-indexed overhead budget `b κ` to the incoming budget. -/
@[expose] def addConst (b : ℕ → UCBudget Port) :
    CostTransformer (UCBudget Port) (UCBudget Port) :=
  fun κ => ⟨fun r => r + b κ, fun _ _ h => UCBudget.add_le_add h le_rfl⟩

/-- Adding a polynomial overhead budget preserves `UCBudget.IsPolynomial`. -/
theorem preserves_addConst {b : ℕ → UCBudget Port} (hb : UCBudget.IsPolynomial b) :
    (addConst b).Preserves UCBudget.IsPolynomial UCBudget.IsPolynomial :=
  fun _ hr => hr.add hb

/-- Scale the incoming budget by a parameter-indexed factor `c κ`. -/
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

end CostTransformer

/-! ### Model-independent concrete game-and-admission transport -/

/-- Model-independent concrete game-and-admission transport between two abstract test-indexed
Boolean experiments `exec₁` and `exec₂` over resource preorders `Res₁` and `Res₂`.
Packages:
* `carry`: monotone resource reindexing of test admission from `(κ, r)` to `(κ, Φ κ r)` via
  `Φ : CostTransformer Res₁ Res₂`;
* `close`: concrete indistinguishability `Game.IndistinguishableWithin exec₁ exec₂ Admits₁ ε`.

This layer fixes neither `Finset (Fin n)`, `Environment`, `Sampler`, nor `exec`, so it is shared
across static UC (`ConcreteWitness`), adaptive UC (`AdaptiveEmulatesWithin`), global-setup UC
(`GEmulatesWithin`), and dynamic-session hopping. -/
structure GameTransport {Test : Type*} {Res₁ Res₂ : Type*} [Preorder Res₁] [Preorder Res₂]
    (exec₁ exec₂ : Test → ℕ → Game)
    (Admits₁ : ℕ → Res₁ → Test → Prop) (Admits₂ : ℕ → Res₂ → Test → Prop)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  /-- Every admitted source test at `(κ, r)` remains admitted at `(κ, Φ κ r)`. -/
  carry : ∀ κ r test, Admits₁ κ r test → Admits₂ κ (Φ κ r) test
  /-- Every admitted source test at `(κ, r)` has distinguishing advantage at most `ε κ r`. -/
  close : Game.IndistinguishableWithin exec₁ exec₂ Admits₁ ε

namespace GameTransport

variable {Test TestOut TestIn TestHop : Type*}
  {Res Res₁ Res₂ Res₃ ResOut ResOutIdeal ResIn ResInIdeal ResHop : Type*}
  [Preorder Res] [Preorder Res₁] [Preorder Res₂] [Preorder Res₃]
  [Preorder ResOut] [Preorder ResOutIdeal] [Preorder ResIn] [Preorder ResInIdeal] [Preorder ResHop]

/-- Every experiment concretely transports to itself with `Φ = id` and `ε = 0`. -/
theorem refl (exec : Test → ℕ → Game) (Admits : ℕ → Res → Test → Prop) :
    GameTransport exec exec Admits Admits CostTransformer.id (fun _ _ => 0) where
  carry _ _ _ h := h
  close := Game.IndistinguishableWithin.refl exec Admits

/-- Enlarging the cost transformer (given monotone target admission) and error surface preserves
`GameTransport`. -/
theorem mono {exec₁ exec₂ : Test → ℕ → Game}
    {Admits₁ : ℕ → Res₁ → Test → Prop} {Admits₂ : ℕ → Res₂ → Test → Prop}
    {Φ Φ' : CostTransformer Res₁ Res₂} {ε ε' : ℕ → Res₁ → ℝ≥0}
    (h : GameTransport exec₁ exec₂ Admits₁ Admits₂ Φ ε)
    (hmono : ∀ κ {r₁ r₂ : Res₂}, r₁ ≤ r₂ → ∀ test, Admits₂ κ r₁ test → Admits₂ κ r₂ test)
    (hΦ : Φ ≤ Φ') (hε : ∀ κ r, ε κ r ≤ ε' κ r) :
    GameTransport exec₁ exec₂ Admits₁ Admits₂ Φ' ε' where
  carry κ r test ht := hmono κ (hΦ κ r) test (h.carry κ r test ht)
  close := h.close.mono hε

/-- Chain two model-independent game transports through an intermediate experiment and admission
predicate, composing cost transformers as `Φ₂.comp Φ₁` and adding errors `ε₁ κ r + ε₂ κ (Φ₁ κ r)`.
-/
theorem trans {exec₁ exec₂ exec₃ : Test → ℕ → Game}
    {Admits₁ : ℕ → Res₁ → Test → Prop}
    {Admits₂ : ℕ → Res₂ → Test → Prop}
    {Admits₃ : ℕ → Res₃ → Test → Prop}
    {Φ₁ : CostTransformer Res₁ Res₂} {Φ₂ : CostTransformer Res₂ Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : GameTransport exec₁ exec₂ Admits₁ Admits₂ Φ₁ ε₁)
    (second : GameTransport exec₂ exec₃ Admits₂ Admits₃ Φ₂ ε₂) :
    GameTransport exec₁ exec₃ Admits₁ Admits₃
      (Φ₂.comp Φ₁) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) where
  carry κ r test ht := second.carry κ (Φ₁ κ r) test (first.carry κ r test ht)
  close := first.close.trans (second.close.of_within (fun κ r => Φ₁ κ r) first.carry)

/-- Pull back a `GameTransport` across an arbitrary parameter- and budget-indexed test
transformation `mapTest : ℕ → ResOut → TestOut → TestIn` and outer-to-inner absorber `Φ_absorb`,
given endpoint execution equalities on admitted outer tests. -/
theorem pullback {execOut₁ execOut₂ : TestOut → ℕ → Game} {execIn₁ execIn₂ : TestIn → ℕ → Game}
    {AdmitsOut₁ : ℕ → ResOut → TestOut → Prop}
    {AdmitsOut₂ : ℕ → ResOutIdeal → TestOut → Prop}
    {AdmitsIn₁ : ℕ → ResIn → TestIn → Prop}
    {AdmitsIn₂ : ℕ → ResInIdeal → TestIn → Prop}
    {Φ_in : CostTransformer ResIn ResInIdeal} {ε_in : ℕ → ResIn → ℝ≥0}
    (inner : GameTransport execIn₁ execIn₂ AdmitsIn₁ AdmitsIn₂ Φ_in ε_in)
    (mapTest : ℕ → ResOut → TestOut → TestIn)
    (Φ_absorb : CostTransformer ResOut ResIn)
    (Φ_out : CostTransformer ResOut ResOutIdeal)
    (habsorb : ∀ κ r test, AdmitsOut₁ κ r test →
      AdmitsIn₁ κ (Φ_absorb κ r) (mapTest κ r test))
    (hcarry : ∀ κ r test, AdmitsOut₁ κ r test →
      AdmitsIn₂ κ (Φ_in κ (Φ_absorb κ r)) (mapTest κ r test) →
      AdmitsOut₂ κ (Φ_out κ r) test)
    (hreal : ∀ κ r test, AdmitsOut₁ κ r test →
      execOut₁ test κ = execIn₁ (mapTest κ r test) κ)
    (hideal : ∀ κ r test, AdmitsOut₁ κ r test →
      execOut₂ test κ = execIn₂ (mapTest κ r test) κ) :
    GameTransport execOut₁ execOut₂ AdmitsOut₁ AdmitsOut₂
      Φ_out (fun κ r => ε_in κ (Φ_absorb κ r)) where
  carry κ r test ht :=
    hcarry κ r test ht (inner.carry κ (Φ_absorb κ r) (mapTest κ r test) (habsorb κ r test ht))
  close κ r test ht := by
    rw [hreal κ r test ht, hideal κ r test ht]
    exact inner.close κ (Φ_absorb κ r) (mapTest κ r test) (habsorb κ r test ht)

/-- Multi-hop concrete game transport: if each hop `i < hops κ` reduces `(hyb i, hyb (i + 1))`
through a parameter-, budget-, and hop-indexed test transformation `mapTest κ r i` and absorber
`Φ_hop i`, then `hyb 0` and `hyb (hops ·)` are concretely indistinguishable with error
`∑ i ∈ Finset.range (hops κ), ε_hop i κ (Φ_hop i κ r)`. -/
theorem hybrid (hyb : ℕ → Test → ℕ → Game) (hops : ℕ → ℕ)
    (Admits : ℕ → Res → Test → Prop) (AdmitsHop : ℕ → ℕ → ResHop → TestHop → Prop)
    (execHop₁ execHop₂ : ℕ → TestHop → ℕ → Game)
    (mapTest : ℕ → Res → ℕ → Test → TestHop)
    (Φ_hop : ℕ → CostTransformer Res ResHop)
    (ε_hop : ℕ → ℕ → ResHop → ℝ≥0)
    (hstep : ∀ i, Game.IndistinguishableWithin (execHop₁ i) (execHop₂ i) (AdmitsHop i) (ε_hop i))
    (habsorb : ∀ κ r i, i < hops κ → ∀ test, Admits κ r test →
      AdmitsHop i κ (Φ_hop i κ r) (mapTest κ r i test))
    (hreal : ∀ κ r i, i < hops κ → ∀ test, Admits κ r test →
      hyb i test κ = execHop₁ i (mapTest κ r i test) κ)
    (hideal : ∀ κ r i, i < hops κ → ∀ test, Admits κ r test →
      hyb (i + 1) test κ = execHop₂ i (mapTest κ r i test) κ) :
    Game.IndistinguishableWithin (hyb 0) (fun test κ => hyb (hops κ) test κ) Admits
      (fun κ r => ∑ i ∈ Finset.range (hops κ), ε_hop i κ (Φ_hop i κ r)) := by
  refine Game.IndistinguishableWithin.hybrid hyb hops fun κ r i hi test had => ?_
  rw [hreal κ r i hi test had, hideal κ r i hi test had]
  exact hstep i κ (Φ_hop i κ r) (mapTest κ r i test) (habsorb κ r i hi test had)

/-- Model-independent asymptotic schedule bridge, delegating directly to
`Game.IndistinguishableWithin.indistinguishable`. -/
theorem indistinguishable {exec₁ exec₂ : Test → ℕ → Game}
    {Admits₁ : ℕ → Res₁ → Test → Prop} {Admits₂ : ℕ → Res₂ → Test → Prop}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    {Admissible : Test → Prop}
    (PolyRes : (ℕ → Res₁) → Prop)
    (h : GameTransport exec₁ exec₂ Admits₁ Admits₂ Φ ε)
    (hsched : ∀ test, Admissible test → ∃ r : ℕ → Res₁, PolyRes r ∧ ∀ κ, Admits₁ κ (r κ) test)
    (hneg : ∀ r : ℕ → Res₁, PolyRes r → Negligible (fun κ => ε κ (r κ))) :
    Game.Indistinguishable exec₁ exec₂ Admissible :=
  h.close.indistinguishable PolyRes hsched hneg

end GameTransport

end Cslib.Crypto.Protocols.UC
