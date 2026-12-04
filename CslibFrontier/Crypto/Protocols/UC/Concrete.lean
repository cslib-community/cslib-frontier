/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Emulation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Machine-Polymorphic Concrete UC Security, Interface-Indexed Budgets, and Unification Bridges

This module provides a machine-polymorphic concrete security core for Universally Composable (UC)
emulation, parameterized by an abstract resource preorder `Res`. It complements asymptotic
`UC.Computational.EmulatesOn` (uniform strict-PPT word-port UC) and call-bounded
`UC.EmulatesWithin` (`CslibFrontier/Crypto/Protocols/UC/Emulation.lean`), and unifies both via
explicit lifting theorems.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCBudget`: interface-indexed concrete resource budget with independent
  coordinates `(time, codeSize, workspace, queries, maxMsgLen)` and componentwise partial order
  `UCBudget.Fits` (no scalar total across unrelated units).
* `Cslib.Crypto.Protocols.UC.UCBudget.IsPolynomial`,
  `Cslib.Crypto.Protocols.UC.UCBudget.IsUniformPolynomial`: independent polynomial schedule
  predicates over `UCBudget`.
* `Cslib.Crypto.Protocols.UC.CostTransformer`: security-parameter-indexed monotone resource maps
  `Φ : ℕ → R₁ → R₂` with `id`, `comp`, `Preserves`, and `PreservesPolynomial`.
* `Cslib.Crypto.Protocols.UC.ConcreteProfile`, `Cslib.Crypto.Protocols.UC.ConcreteWitness`,
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWith`, `Cslib.Crypto.Protocols.UC.ConcreteEmulates`,
  `Cslib.Crypto.Protocols.UC.ConcreteRealizesWith`, `Cslib.Crypto.Protocols.UC.ConcreteRealizes`:
  machine-polymorphic concrete UC profiles, simulation witnesses, and emulation/realization notions.
* `Cslib.Crypto.Protocols.UC.ComputationalBudget`,
  `Cslib.Crypto.Protocols.UC.ComputationalBudget.IsPolynomial`,
  `Cslib.Crypto.Protocols.UC.computationalConcreteProfile`: concrete budget pairing `UCBudget`
  with a uniform oracle-clock polynomial degree exponent, lifting `UC.Computational.Profile` for
  uniform strict-PPT word-port executions.
* `Cslib.Crypto.Protocols.UC.CallBudget`, `Cslib.Crypto.Protocols.UC.callConcreteProfile`,
  `Cslib.Crypto.Protocols.UC.callBudgetProfile`: call-bounded concrete profiles matching
  `UC.EmulatesWithin`.

## Main results

* `Cslib.Crypto.Protocols.UC.ConcreteWitness.refl`, `.mono`, `.trans`, and
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWith.refl`, `.mono`, `.trans`: concrete UC algebra
  with exact composed cost transformer `Φ₂.comp Φ₁` and error `ε₁ κ r + ε₂ κ (Φ₁ κ r)`.
* `Cslib.Crypto.Protocols.UC.oneChildWitness`,
  `Cslib.Crypto.Protocols.UC.oneChild_of_emulatesWith`,
  `Cslib.Crypto.Protocols.UC.oneChild_of_emulates`: exact single-child concrete composition via
  `Computational.real_endpoint` and `Computational.ideal_endpoint` with outer error
  `ε_child κ (Φ_absorb κ r)`.
* `Cslib.Crypto.Protocols.UC.ConcreteWitness.toComputationalWitness`,
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWith.toEmulatesOn`,
  `Cslib.Crypto.Protocols.UC.computationalConcreteProfile_toEmulatesOn`: asymptotic bridges to
  `UC.Computational.EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.toConcreteEmulatesWith`,
  `Cslib.Crypto.Protocols.UC.concreteEmulatesWith_callProfile_iff_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.ucBudgetConcreteEmulatesWith_toEmulatesWithin`: call-bounded bridges
  to `UC.EmulatesWithin`.

All definitions and theorems here are original infrastructure for Frontier's fixed-party,
static-corruption UC model, aligned with the architecture discussed on #11047 (#6043, #8377,
#4088).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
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

instance : Lattice (UCBudget Port) where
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
  inf a b := ⟨min a.time b.time, min a.codeSize b.codeSize, min a.workspace b.workspace,
    fun p => min (a.queries p) (b.queries p), fun p => min (a.maxMsgLen p) (b.maxMsgLen p)⟩
  inf_le_left _ _ := ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _,
    fun _ => min_le_left _ _, fun _ => min_le_left _ _⟩
  inf_le_right _ _ := ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _,
    fun _ => min_le_right _ _, fun _ => min_le_right _ _⟩
  le_inf _ _ _ ha hb := ⟨le_min ha.time hb.time, le_min ha.codeSize hb.codeSize,
    le_min ha.workspace hb.workspace,
    fun p => le_min (ha.queries p) (hb.queries p),
    fun p => le_min (ha.maxMsgLen p) (hb.maxMsgLen p)⟩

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

/-- A `UCBudget` schedule has uniform polynomial bounds across all ports when one polynomial
schedule bounds all per-port query counts and one polynomial schedule bounds all per-port message
lengths. -/
structure IsUniformPolynomial (r : ℕ → UCBudget Port) : Prop where
  /-- Time schedule is polynomially bounded. -/
  time : PolynomiallyBounded fun κ => (r κ).time
  /-- Code-size schedule is polynomially bounded. -/
  codeSize : PolynomiallyBounded fun κ => (r κ).codeSize
  /-- Workspace schedule is polynomially bounded. -/
  workspace : PolynomiallyBounded fun κ => (r κ).workspace
  /-- Existence of a uniform polynomial query-count majorant across all ports. -/
  queries_poly : ∃ qB : ℕ → ℕ, PolynomiallyBounded qB ∧ ∀ κ p, (r κ).queries p ≤ qB κ
  /-- Existence of a uniform polynomial message-length majorant across all ports. -/
  maxMsgLen_poly : ∃ mB : ℕ → ℕ, PolynomiallyBounded mB ∧ ∀ κ p, (r κ).maxMsgLen p ≤ mB κ

/-- Uniformly polynomially bounded port schedules are `UCBudget.IsPolynomial`. -/
theorem IsUniformPolynomial.isPolynomial {r : ℕ → UCBudget Port}
    (h : IsUniformPolynomial r) : IsPolynomial r where
  time := h.time
  codeSize := h.codeSize
  workspace := h.workspace
  queries p := by
    obtain ⟨qB, hqB, hle⟩ := h.queries_poly
    exact hqB.mono_of_le fun κ => hle κ p
  maxMsgLen p := by
    obtain ⟨mB, hmB, hle⟩ := h.maxMsgLen_poly
    exact hmB.mono_of_le fun κ => hle κ p

private theorem polynomiallyBounded_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ)
    (hf : ∀ i ∈ s, PolynomiallyBounded (f i)) :
    PolynomiallyBounded (fun κ => ∑ i ∈ s, f i κ) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert a s ha ih =>
    have hsum : (fun κ => ∑ i ∈ insert a s, f i κ) =
        fun κ => f a κ + ∑ i ∈ s, f i κ := by
      funext κ; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Over a finite port type, per-port polynomial bounds (`IsPolynomial`) yield uniform polynomial
bounds across all ports (`IsUniformPolynomial`). -/
theorem IsPolynomial.isUniformPolynomial [Finite Port] {r : ℕ → UCBudget Port}
    (h : IsPolynomial r) : IsUniformPolynomial r := by
  classical
  let : Fintype Port := Fintype.ofFinite Port
  refine ⟨h.time, h.codeSize, h.workspace,
    ⟨fun κ => ∑ p : Port, (r κ).queries p,
      polynomiallyBounded_finset_sum Finset.univ (fun p κ => (r κ).queries p)
        (fun p _ => h.queries p),
      fun κ p => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)⟩,
    ⟨fun κ => ∑ p : Port, (r κ).maxMsgLen p,
      polynomiallyBounded_finset_sum Finset.univ (fun p κ => (r κ).maxMsgLen p)
        (fun p _ => h.maxMsgLen p),
      fun κ p => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)⟩⟩

/-- Over a finite port type, `IsPolynomial` and `IsUniformPolynomial` coincide. -/
theorem isPolynomial_iff_isUniformPolynomial [Finite Port] {r : ℕ → UCBudget Port} :
    IsPolynomial r ↔ IsUniformPolynomial r :=
  ⟨IsPolynomial.isUniformPolynomial, IsUniformPolynomial.isPolynomial⟩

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

/-- Pointwise infima of polynomial budget schedules are polynomial. -/
theorem IsPolynomial.inf {r₁ r₂ : ℕ → UCBudget Port} (h₁ : IsPolynomial r₁)
    (_h₂ : IsPolynomial r₂) : IsPolynomial (fun κ => r₁ κ ⊓ r₂ κ) :=
  h₁.mono fun _ => inf_le_left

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

end UCBudget

/-! ### Monotone cost transformers -/

/-- Security-parameter-indexed monotone resource transformer mapping budgets in `R₁` to
budgets in `R₂`. -/
@[ext] structure CostTransformer (R₁ R₂ : Type*) [Preorder R₁] [Preorder R₂] where
  /-- Resource transformation at security parameter `κ`. -/
  toFun : ℕ → R₁ → R₂
  /-- Larger source budgets map to larger target budgets at each security parameter. -/
  mono' : ∀ κ {r₁ r₂ : R₁}, r₁ ≤ r₂ → toFun κ r₁ ≤ toFun κ r₂

namespace CostTransformer

section Basic

variable {R R₁ R₂ R₃ : Type*} [Preorder R] [Preorder R₁] [Preorder R₂] [Preorder R₃]

instance : CoeFun (CostTransformer R₁ R₂) (fun _ => ℕ → R₁ → R₂) :=
  ⟨CostTransformer.toFun⟩

/-- Monotonicity of a cost transformer at any security parameter `κ`. -/
theorem mono (Φ : CostTransformer R₁ R₂) (κ : ℕ) {r₁ r₂ : R₁} (h : r₁ ≤ r₂) :
    Φ κ r₁ ≤ Φ κ r₂ :=
  Φ.mono' κ h

/-- The identity cost transformer. -/
@[expose] def id : CostTransformer R R where
  toFun _ r := r
  mono' _ _ _ h := h

/-- Plain function composition of two cost transformers (`(Ψ.comp Φ) κ r = Ψ κ (Φ κ r)`). -/
@[expose] def comp (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂) :
    CostTransformer R₁ R₃ where
  toFun κ r := Ψ κ (Φ κ r)
  mono' κ _ _ h := Ψ.mono κ (Φ.mono κ h)

@[simp] theorem id_apply (κ : ℕ) (r : R) : (CostTransformer.id : CostTransformer R R) κ r = r :=
  rfl

@[simp] theorem comp_apply (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂)
    (κ : ℕ) (r : R₁) : (Ψ.comp Φ) κ r = Ψ κ (Φ κ r) :=
  rfl

/-- Composition of cost transformers is associative. -/
theorem comp_assoc {R₄ : Type*} [Preorder R₄]
    (Ξ : CostTransformer R₃ R₄) (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂) :
    (Ξ.comp Ψ).comp Φ = Ξ.comp (Ψ.comp Φ) :=
  rfl

@[simp] theorem comp_id (Φ : CostTransformer R₁ R₂) : Φ.comp CostTransformer.id = Φ := by
  ext; rfl

@[simp] theorem id_comp (Φ : CostTransformer R₁ R₂) : CostTransformer.id.comp Φ = Φ := by
  ext; rfl

instance : Preorder (CostTransformer R₁ R₂) where
  le Φ Ψ := ∀ κ r, Φ κ r ≤ Ψ κ r
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ κ r := (h₁ κ r).trans (h₂ κ r)

/-- Constant cost transformer ignoring the source budget. -/
@[expose] def const (f : ℕ → R₂) : CostTransformer R₁ R₂ where
  toFun κ _ := f κ
  mono' _ _ _ _ := le_rfl

/-- Lift any parameter-independent monotone map to a `CostTransformer`. -/
@[expose] def ofMono (f : R₁ → R₂) (hf : Monotone f) : CostTransformer R₁ R₂ where
  toFun _ r := f r
  mono' _ _ _ h := hf h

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

section PartialOrder

variable {R₁ R₂ : Type*} [Preorder R₁] [PartialOrder R₂]

instance : PartialOrder (CostTransformer R₁ R₂) where
  le_antisymm _ _ h₁ h₂ := by
    ext κ r
    exact le_antisymm (h₁ κ r) (h₂ κ r)

end PartialOrder

section UCBudgetTransformers

variable {Port Port₁ Port₂ Port₃ : Type}

/-- A cost transformer on `UCBudget` preserves polynomial schedules when it maps every
`UCBudget.IsPolynomial` schedule to a `UCBudget.IsPolynomial` schedule. -/
@[expose] def PreservesPolynomial
    (Φ : CostTransformer (UCBudget Port₁) (UCBudget Port₂)) : Prop :=
  Φ.Preserves UCBudget.IsPolynomial UCBudget.IsPolynomial

/-- The identity `UCBudget` transformer preserves polynomial schedules. -/
theorem PreservesPolynomial.id :
    (CostTransformer.id : CostTransformer (UCBudget Port) (UCBudget Port)).PreservesPolynomial :=
  Preserves.id _

/-- Composing polynomial-preserving `UCBudget` transformers preserves polynomial schedules. -/
theorem PreservesPolynomial.comp
    {Ψ : CostTransformer (UCBudget Port₂) (UCBudget Port₃)}
    {Φ : CostTransformer (UCBudget Port₁) (UCBudget Port₂)}
    (hΨ : Ψ.PreservesPolynomial) (hΦ : Φ.PreservesPolynomial) :
    (Ψ.comp Φ).PreservesPolynomial :=
  Preserves.comp hΨ hΦ

/-- Add a parameter-indexed overhead budget `b κ` to the incoming budget. -/
@[expose] def addConst (b : ℕ → UCBudget Port) :
    CostTransformer (UCBudget Port) (UCBudget Port) where
  toFun κ r := r + b κ
  mono' _ _ _ h := UCBudget.add_le_add h le_rfl

/-- Adding a polynomial overhead budget preserves polynomial schedules. -/
theorem preservesPolynomial_addConst {b : ℕ → UCBudget Port} (hb : UCBudget.IsPolynomial b) :
    (addConst b).PreservesPolynomial :=
  fun _ hr => hr.add hb

/-- Scale the incoming budget by a parameter-indexed factor `c κ`. -/
@[expose] def scale (c : ℕ → ℕ) : CostTransformer (UCBudget Port) (UCBudget Port) where
  toFun κ r := c κ • r
  mono' _ _ _ h := UCBudget.smul_le_smul le_rfl h

/-- Scaling by a polynomially bounded factor preserves polynomial schedules. -/
theorem preservesPolynomial_scale {c : ℕ → ℕ} (hc : PolynomiallyBounded c) :
    (scale (Port := Port) c).PreservesPolynomial :=
  fun _ hr => hr.smul hc

/-- Pull back a `UCBudget` along a port map `f : Port₂ → Port₁`. -/
@[expose] def relabel (f : Port₂ → Port₁) :
    CostTransformer (UCBudget Port₁) (UCBudget Port₂) :=
  ofMono (UCBudget.relabel f) (fun _ _ h => UCBudget.relabel_mono f h)

/-- Port relabeling preserves polynomial schedules. -/
theorem preservesPolynomial_relabel (f : Port₂ → Port₁) :
    (relabel f).PreservesPolynomial :=
  fun _ hr => hr.relabel f

end UCBudgetTransformers

end CostTransformer

/-! ### Machine-polymorphic concrete UC core -/

/-- Concrete tester context bundling a static corruption set, a UC environment, and an
auxiliary-input sampler. -/
structure ConcreteTest (n : ℕ) (I O Q R : Type) where
  /-- Statically corrupted parties. -/
  corrupted : Finset (Fin n)
  /-- Distinguishing environment. -/
  env : Environment n I O Q R
  /-- Auxiliary-input sampler. -/
  sampler : Computational.Sampler

/-- Machine-polymorphic concrete UC profile over an abstract resource preorder `Res`.
Specifies adversary admission and monotone resource-indexed tester and sampler admission. -/
structure ConcreteProfile (n : ℕ) (I O NQ NR Q R : Type) (Res : Type*) [Preorder Res] where
  /-- Admission condition on the entire adversary family. -/
  adversary : ExecAdversary n I O NQ NR Q R → Prop
  /-- Resource-indexed admission condition on a tester `(C, Z)` interacting with `A`. -/
  tester : ℕ → Res → ExecAdversary n I O NQ NR Q R → Finset (Fin n) → Environment n I O Q R → Prop
  /-- Monotonicity of tester admission in the resource budget. -/
  tester_mono : ∀ κ {r₁ r₂ : Res}, r₁ ≤ r₂ → ∀ A C Z, tester κ r₁ A C Z → tester κ r₂ A C Z
  /-- Resource-indexed admission condition on auxiliary-input samplers. -/
  sampler : ℕ → Res → Computational.Sampler → Prop
  /-- Monotonicity of sampler admission in the resource budget. -/
  sampler_mono : ∀ κ {r₁ r₂ : Res}, r₁ ≤ r₂ → ∀ draw, sampler κ r₁ draw → sampler κ r₂ draw

namespace ConcreteProfile

variable {n : ℕ} {I O NQ NR Q R : Type} {Res : Type*} [Preorder Res]

/-- A concrete test `(C, Z, draw)` is admitted at `(κ, r)` for adversary `A` when both `(A, C, Z)`
and `draw` meet their resource bounds. -/
@[expose] def Admits (p : ConcreteProfile n I O NQ NR Q R Res)
    (A : ExecAdversary n I O NQ NR Q R) (κ : ℕ) (r : Res) (ctx : ConcreteTest n I O Q R) : Prop :=
  p.tester κ r A ctx.corrupted ctx.env ∧ p.sampler κ r ctx.sampler

/-- Monotonicity of `Admits` in the resource budget. -/
theorem admits_mono (p : ConcreteProfile n I O NQ NR Q R Res)
    {A : ExecAdversary n I O NQ NR Q R} {κ : ℕ} {r₁ r₂ : Res} (hr : r₁ ≤ r₂)
    {ctx : ConcreteTest n I O Q R} (h : p.Admits A κ r₁ ctx) : p.Admits A κ r₂ ctx :=
  ⟨p.tester_mono κ hr A ctx.corrupted ctx.env h.1, p.sampler_mono κ hr ctx.sampler h.2⟩

end ConcreteProfile

section Security

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ N₃ R₃ Q R : Type}
  {Res₁ Res₂ Res₃ : Type*} [Preorder Res₁] [Preorder Res₂] [Preorder Res₃]

/-- Concrete UC simulation witness for a fixed simulator `S`, monotone cost transformer `Φ`, and
concrete distinguishing-error surface `ε : ℕ → Res₁ → ℝ≥0`. -/
structure ConcreteWitness
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (A : ExecAdversary n I O N₁ R₁ Q R) (S : ExecAdversary n I O N₂ R₂ Q R)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  /-- The simulator qualifies as an adversary for the ideal profile. -/
  eligible : t.adversary S
  /-- Every admitted real tester `(A, C, Z)` at `(κ, r)` transports to `(S, C, Z)` at
  `(κ, Φ κ r)`. -/
  carry_tester : ∀ κ r C Z, p.tester κ r A C Z → t.tester κ (Φ κ r) S C Z
  /-- Every admitted real sampler `draw` at `(κ, r)` transports to `(κ, Φ κ r)`. -/
  carry_sampler : ∀ κ r draw, p.sampler κ r draw → t.sampler κ (Φ κ r) draw
  /-- Every admitted real test context has distinguishing advantage at most `ε κ r`. -/
  close : Game.IndistinguishableWithin
    (fun ctx κ => Computational.sampled (exec X A ctx.corrupted ctx.env) ctx.sampler κ)
    (fun ctx κ => Computational.sampled (exec F S ctx.corrupted ctx.env) ctx.sampler κ)
    (p.Admits A) ε

/-- Combined admission transport for a concrete witness. -/
theorem ConcreteWitness.carry
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (κ : ℕ) (r : Res₁) (ctx : ConcreteTest n I O Q R)
    (h : p.Admits A κ r ctx) : t.Admits S κ (Φ κ r) ctx :=
  ⟨w.carry_tester κ r ctx.corrupted ctx.env h.1, w.carry_sampler κ r ctx.sampler h.2⟩

/-- Unpacked distinguishing advantage bound for a concrete witness. -/
theorem ConcreteWitness.close_for
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) (draw : Computational.Sampler)
    (κ : ℕ) (r : Res₁) (hZ : p.tester κ r A C Z) (hdraw : p.sampler κ r draw) :
    Game.advantage
      (Computational.sampled (exec X A C Z) draw κ)
      (Computational.sampled (exec F S C Z) draw κ) ≤ ε κ r :=
  w.close κ r ⟨C, Z, draw⟩ ⟨hZ, hdraw⟩

/-- View `ConcreteWitness.close` at fixed `(C, Z)` directly as a `Game.IndistinguishableWithin`
statement over auxiliary-input samplers, exposing all `Game.IndistinguishableWithin` combinators. -/
theorem ConcreteWitness.indistinguishableWithin_sampler
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (C : Finset (Fin n)) (Z : Environment n I O Q R) :
    Game.IndistinguishableWithin
      (Computational.sampled (exec X A C Z))
      (Computational.sampled (exec F S C Z))
      (fun κ r draw => p.tester κ r A C Z ∧ p.sampler κ r draw) ε :=
  fun κ r draw ⟨hZ, hdraw⟩ => w.close_for C Z draw κ r hZ hdraw

/-- Concrete UC emulation with explicit monotone cost transformer `Φ` and error surface `ε`. -/
@[expose] def ConcreteEmulatesWith
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ∀ A, p.adversary A → ∃ S, ConcreteWitness p t X F A S Φ ε

/-- Existential concrete UC emulation: there exist a monotone cost transformer `Φ` and concrete
error surface `ε` witnessing `ConcreteEmulatesWith`. -/
@[expose] def ConcreteEmulates
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂) : Prop :=
  ∃ (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0),
    ConcreteEmulatesWith p t X F Φ ε

/-- Concrete UC realization of an ideal functionality `F` with explicit `(Φ, ε)`. -/
abbrev ConcreteRealizesWith {BackQ BackR : Type}
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O BackQ BackR Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : IdealFunctionality n I O BackQ BackR)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ConcreteEmulatesWith p t X F.toProtocol Φ ε

/-- Existential concrete UC realization of an ideal functionality `F`. -/
abbrev ConcreteRealizes {BackQ BackR : Type}
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O BackQ BackR Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : IdealFunctionality n I O BackQ BackR) : Prop :=
  ConcreteEmulates p t X F.toProtocol

namespace ConcreteWitness

/-- Every protocol concretely simulates itself via its own adversary with `Φ = id` and `ε = 0`. -/
theorem refl (p : ConcreteProfile n I O N₁ R₁ Q R Res₁) (X : Protocol n I O N₁ R₁)
    {A : ExecAdversary n I O N₁ R₁ Q R} (hA : p.adversary A) :
    ConcreteWitness p p X X A A CostTransformer.id (fun _ _ => 0) where
  eligible := hA
  carry_tester _ _ _ _ hz := hz
  carry_sampler _ _ _ hd := hd
  close := Game.IndistinguishableWithin.refl _ _

/-- Enlarging the cost transformer and error surface preserves a concrete simulation witness. -/
theorem mono {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ Φ' : CostTransformer Res₁ Res₂} {ε ε' : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (hΦ : Φ ≤ Φ') (hε : ∀ κ r, ε κ r ≤ ε' κ r) :
    ConcreteWitness p t X F A S Φ' ε' where
  eligible := w.eligible
  carry_tester κ r C Z hz := t.tester_mono κ (hΦ κ r) S C Z (w.carry_tester κ r C Z hz)
  carry_sampler κ r draw hd := t.sampler_mono κ (hΦ κ r) draw (w.carry_sampler κ r draw hd)
  close := w.close.mono hε

/-- Chain two concrete simulation witnesses through an intermediate profile and protocol, composing
cost transformers as `Φ₂.comp Φ₁` and adding errors `ε₁ κ r + ε₂ κ (Φ₁ κ r)`. -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {T : ExecAdversary n I O N₃ R₃ Q R}
    {Φ₁ : CostTransformer Res₁ Res₂} {Φ₂ : CostTransformer Res₂ Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : ConcreteWitness p t X F A S Φ₁ ε₁)
    (second : ConcreteWitness t u F G S T Φ₂ ε₂) :
    ConcreteWitness p u X G A T (Φ₂.comp Φ₁) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) where
  eligible := second.eligible
  carry_tester κ r C Z hz := second.carry_tester κ (Φ₁ κ r) C Z (first.carry_tester κ r C Z hz)
  carry_sampler κ r draw hd :=
    second.carry_sampler κ (Φ₁ κ r) draw (first.carry_sampler κ r draw hd)
  close := first.close.trans (second.close.of_within (Φ₁ · ·) fun κ r ctx => first.carry κ r ctx)

end ConcreteWitness

namespace ConcreteEmulatesWith

/-- Reflexivity of concrete emulation with `Φ = id` and `ε = 0`. -/
theorem refl (p : ConcreteProfile n I O N₁ R₁ Q R Res₁) (X : Protocol n I O N₁ R₁) :
    ConcreteEmulatesWith p p X X CostTransformer.id (fun _ _ => 0) :=
  fun _ hA => ⟨_, ConcreteWitness.refl p X hA⟩

/-- Weakening the cost transformer and error surface preserves `ConcreteEmulatesWith`. -/
theorem mono {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ Φ' : CostTransformer Res₁ Res₂} {ε ε' : ℕ → Res₁ → ℝ≥0}
    (h : ConcreteEmulatesWith p t X F Φ ε)
    (hΦ : Φ ≤ Φ') (hε : ∀ κ r, ε κ r ≤ ε' κ r) :
    ConcreteEmulatesWith p t X F Φ' ε' :=
  fun A hA => let ⟨S, w⟩ := h A hA; ⟨S, w.mono hΦ hε⟩

/-- Transitivity of concrete emulation with exact composed cost transformer `Φ₂.comp Φ₁` and error
`ε₁ κ r + ε₂ κ (Φ₁ κ r)`. -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    {Φ₁ : CostTransformer Res₁ Res₂} {Φ₂ : CostTransformer Res₂ Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : ConcreteEmulatesWith p t X F Φ₁ ε₁)
    (second : ConcreteEmulatesWith t u F G Φ₂ ε₂) :
    ConcreteEmulatesWith p u X G (Φ₂.comp Φ₁) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) := by
  intro A hA
  obtain ⟨S, w₁⟩ := first A hA
  obtain ⟨T, w₂⟩ := second S w₁.eligible
  exact ⟨T, w₁.trans w₂⟩

end ConcreteEmulatesWith

namespace ConcreteEmulates

/-- Reflexivity of existential concrete UC emulation. -/
theorem refl (p : ConcreteProfile n I O N₁ R₁ Q R Res₁) (X : Protocol n I O N₁ R₁) :
    ConcreteEmulates p p X X :=
  ⟨CostTransformer.id, fun _ _ => 0, ConcreteEmulatesWith.refl p X⟩

/-- Transitivity of existential concrete UC emulation. -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    (first : ConcreteEmulates p t X F) (second : ConcreteEmulates t u F G) :
    ConcreteEmulates p u X G := by
  obtain ⟨Φ₁, ε₁, h₁⟩ := first
  obtain ⟨Φ₂, ε₂, h₂⟩ := second
  exact ⟨Φ₂.comp Φ₁, fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r), h₁.trans h₂⟩

end ConcreteEmulates

end Security

/-! ### Single-child concrete UC composition -/

section OneChild

variable {n : ℕ} {I O N B J K XQ XR FQ FR Q R : Type}
  {ResP ResT ResX ResF : Type*} [Preorder ResP] [Preorder ResT] [Preorder ResX] [Preorder ResF]
  (P : HybridProtocol n I O N B J K) (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)

/-- Lift a designated concrete dummy-adversary witness for a child protocol through a parent hybrid
protocol `P` and outer adversary `A`. The outer-to-inner absorber `Φ_absorb` maps outer resources
to child resources, yielding exact outer error `ε_child κ (Φ_absorb κ r)`. -/
theorem oneChildWitness
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (p : ConcreteProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R ResP)
    (t : ConcreteProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R ResT)
    (px : ConcreteProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResX)
    (pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResF)
    {Φ_child : CostTransformer ResX ResF} {ε_child : ℕ → ResX → ℝ≥0}
    (child : ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (Φ_absorb : CostTransformer ResP ResX) (Φ_outer : CostTransformer ResP ResT)
    (sim : t.adversary (compSim (hybridSim D) A))
    (absorb_tester : ∀ κ r C Z, p.tester κ r A C Z →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (Computational.innerTester P C A Z))
    (absorb_sampler : ∀ κ r draw, p.sampler κ r draw → px.sampler κ (Φ_absorb κ r) draw)
    (carry_tester : ∀ κ r C Z, p.tester κ r A C Z →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) D C (Computational.innerTester P C A Z) →
      t.tester κ (Φ_outer κ r) (compSim (hybridSim D) A) C Z)
    (carry_sampler : ∀ κ r draw, p.sampler κ r draw →
      pf.sampler κ (Φ_child κ (Φ_absorb κ r)) draw → t.sampler κ (Φ_outer κ r) draw) :
    ConcreteWitness p t (compose P X) (compose P F) A (compSim (hybridSim D) A)
      Φ_outer (fun κ r => ε_child κ (Φ_absorb κ r)) where
  eligible := sim
  carry_tester κ r C Z hz :=
    carry_tester κ r C Z hz (child.carry_tester κ (Φ_absorb κ r) C _ (absorb_tester κ r C Z hz))
  carry_sampler κ r draw hd :=
    carry_sampler κ r draw hd
      (child.carry_sampler κ (Φ_absorb κ r) draw (absorb_sampler κ r draw hd))
  close κ r ctx had := by
    have hchild := child.close_for ctx.corrupted
      (Computational.innerTester P ctx.corrupted A ctx.env) ctx.sampler κ (Φ_absorb κ r)
      (absorb_tester κ r ctx.corrupted ctx.env had.1) (absorb_sampler κ r ctx.sampler had.2)
    simpa only [Computational.ideal_endpoint P F D A, Computational.real_endpoint P X A]
      using hchild

/-- Lift explicit concrete child emulation `ConcreteEmulatesWith` through a parent hybrid protocol
`P` using `Φ_absorb` and `Φ_outer`, giving exact outer error `ε_child κ (Φ_absorb κ r)`. -/
theorem oneChild_of_emulatesWith
    (p : ConcreteProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R ResP)
    (t : ConcreteProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R ResT)
    (px : ConcreteProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResX)
    (pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResF)
    {Φ_child : CostTransformer ResX ResF} {ε_child : ℕ → ResX → ℝ≥0}
    (child : ConcreteEmulatesWith px pf X F Φ_child ε_child)
    (hdummy : px.adversary (dummyAdversary n _ _))
    (Φ_absorb : CostTransformer ResP ResX) (Φ_outer : CostTransformer ResP ResT)
    (sim : ∀ D, ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child →
      ∀ A, p.adversary A → t.adversary (compSim (hybridSim D) A))
    (absorb_tester : ∀ A, p.adversary A → ∀ κ r C Z, p.tester κ r A C Z →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (Computational.innerTester P C A Z))
    (absorb_sampler : ∀ κ r draw, p.sampler κ r draw → px.sampler κ (Φ_absorb κ r) draw)
    (carry_tester : ∀ D, ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child →
      ∀ A, p.adversary A → ∀ κ r C Z, p.tester κ r A C Z →
        pf.tester κ (Φ_child κ (Φ_absorb κ r)) D C (Computational.innerTester P C A Z) →
        t.tester κ (Φ_outer κ r) (compSim (hybridSim D) A) C Z)
    (carry_sampler : ∀ κ r draw, p.sampler κ r draw →
      pf.sampler κ (Φ_child κ (Φ_absorb κ r)) draw → t.sampler κ (Φ_outer κ r) draw) :
    ConcreteEmulatesWith p t (compose P X) (compose P F)
      Φ_outer (fun κ r => ε_child κ (Φ_absorb κ r)) := by
  obtain ⟨D, witness⟩ := child _ hdummy
  intro A hA
  exact ⟨compSim (hybridSim D) A,
    oneChildWitness P X F D p t px pf witness A Φ_absorb Φ_outer
      (sim D witness A hA) (absorb_tester A hA) absorb_sampler
      (carry_tester D witness A hA) carry_sampler⟩

/-- Lift existential concrete child emulation `ConcreteEmulates` through a parent hybrid protocol
`P`. -/
theorem oneChild_of_emulates
    (p : ConcreteProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R ResP)
    (t : ConcreteProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R ResT)
    (px : ConcreteProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResX)
    (pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResF)
    (child : ConcreteEmulates px pf X F)
    (hdummy : px.adversary (dummyAdversary n _ _))
    (Φ_absorb : CostTransformer ResP ResX) (Φ_outer : CostTransformer ResP ResT)
    (sim : ∀ D Φ_child ε_child,
      ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child →
      ∀ A, p.adversary A → t.adversary (compSim (hybridSim D) A))
    (absorb_tester : ∀ A, p.adversary A → ∀ κ r C Z, p.tester κ r A C Z →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (Computational.innerTester P C A Z))
    (absorb_sampler : ∀ κ r draw, p.sampler κ r draw → px.sampler κ (Φ_absorb κ r) draw)
    (carry_tester : ∀ D Φ_child ε_child,
      ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child →
      ∀ A, p.adversary A → ∀ κ r C Z, p.tester κ r A C Z →
        pf.tester κ (Φ_child κ (Φ_absorb κ r)) D C (Computational.innerTester P C A Z) →
        t.tester κ (Φ_outer κ r) (compSim (hybridSim D) A) C Z)
    (carry_sampler : ∀ Φ_child : CostTransformer ResX ResF, ∀ κ r draw, p.sampler κ r draw →
      pf.sampler κ (Φ_child κ (Φ_absorb κ r)) draw → t.sampler κ (Φ_outer κ r) draw) :
    ConcreteEmulates p t (compose P X) (compose P F) := by
  obtain ⟨Φ_child, ε_child, hchild⟩ := child
  exact ⟨Φ_outer, fun κ r => ε_child κ (Φ_absorb κ r),
    oneChild_of_emulatesWith P X F p t px pf hchild hdummy Φ_absorb Φ_outer
      (fun D => sim D Φ_child ε_child) absorb_tester absorb_sampler
      (fun D => carry_tester D Φ_child ε_child) (carry_sampler Φ_child)⟩

end OneChild

/-! ### Unification bridge 1: asymptotic `UC.Computational.EmulatesOn` -/

section AsymptoticBridge

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}

/-- General machine-polymorphic concrete-to-asymptotic witness bridge. Any concrete simulation
witness whose admitted tests and PPT samplers admit joinable resource schedules in `PolyRes₁`,
and whose concrete error surface `ε` is negligible along every `PolyRes₁`-schedule, yields an
asymptotic `UC.Computational.Witness`. -/
theorem ConcreteWitness.toComputationalWitness
    {Res₁ Res₂ : Type*} [Preorder Res₁] [Preorder Res₂]
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {t : Computational.Profile n I O N₂ R₂ Q R}
    {cp : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {ct : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness cp ct X F A S Φ ε)
    (PolyRes₁ : (ℕ → Res₁) → Prop)
    (h_join : ∀ r₁ r₂, PolyRes₁ r₁ → PolyRes₁ r₂ →
      ∃ r, PolyRes₁ r ∧ (∀ κ, r₁ κ ≤ r κ) ∧ (∀ κ, r₂ κ ≤ r κ))
    (h_elig_tgt : ct.adversary S → t.Eligible control S)
    (h_test_sched : ∀ C Z, p.Tests party control A C Z →
      ∃ r : ℕ → Res₁, PolyRes₁ r ∧ ∀ κ, cp.tester κ (r κ) A C Z)
    (h_test_back : ∀ C Z, p.Tests party control A C Z →
      (∀ κ r, cp.tester κ r A C Z → ct.tester κ (Φ κ r) S C Z) → t.Tests party control S C Z)
    (h_sampler_sched : ∀ draw, IsPPTOn encUnary encBits draw →
      ∃ r : ℕ → Res₁, PolyRes₁ r ∧ ∀ κ, cp.sampler κ (r κ) draw)
    (hneg : ∀ r : ℕ → Res₁, PolyRes₁ r → Negligible (fun κ => ε κ (r κ))) :
    Computational.Witness party control p t X F A S where
  eligible := h_elig_tgt w.eligible
  carry C Z hz := h_test_back C Z hz (fun κ r => w.carry_tester κ r C Z)
  close C Z hz draw hdraw := by
    obtain ⟨r₁, hr₁, hZ⟩ := h_test_sched C Z hz
    refine (w.indistinguishableWithin_sampler C Z).indistinguishable PolyRes₁
      (fun d hd => ?_) hneg draw hdraw
    obtain ⟨r₂', hr₂', hD'⟩ := h_sampler_sched d hd
    obtain ⟨r', hr', hle₁', hle₂'⟩ := h_join r₁ r₂' hr₁ hr₂'
    exact ⟨r', hr', fun κ => ⟨cp.tester_mono κ (hle₁' κ) A C Z (hZ κ),
      cp.sampler_mono κ (hle₂' κ) d (hD' κ)⟩⟩

/-- General machine-polymorphic concrete-to-asymptotic emulation bridge: lifts
`ConcreteEmulatesWith` to `UC.Computational.EmulatesOn`. -/
theorem ConcreteEmulatesWith.toEmulatesOn
    {Res₁ Res₂ : Type*} [Preorder Res₁] [Preorder Res₂]
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {t : Computational.Profile n I O N₂ R₂ Q R}
    {cp : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {ct : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (h : ConcreteEmulatesWith cp ct X F Φ ε)
    (PolyRes₁ : (ℕ → Res₁) → Prop)
    (h_join : ∀ r₁ r₂, PolyRes₁ r₁ → PolyRes₁ r₂ →
      ∃ r, PolyRes₁ r ∧ (∀ κ, r₁ κ ≤ r κ) ∧ (∀ κ, r₂ κ ≤ r κ))
    (h_elig_src : ∀ A, p.Eligible control A → cp.adversary A)
    (h_elig_tgt : ∀ S, ct.adversary S → t.Eligible control S)
    (h_test_sched : ∀ A C Z, p.Eligible control A → p.Tests party control A C Z →
      ∃ r : ℕ → Res₁, PolyRes₁ r ∧ ∀ κ, cp.tester κ (r κ) A C Z)
    (h_test_back : ∀ A S C Z, p.Tests party control A C Z →
      (∀ κ r, cp.tester κ r A C Z → ct.tester κ (Φ κ r) S C Z) → t.Tests party control S C Z)
    (h_sampler_sched : ∀ draw, IsPPTOn encUnary encBits draw →
      ∃ r : ℕ → Res₁, PolyRes₁ r ∧ ∀ κ, cp.sampler κ (r κ) draw)
    (hneg : ∀ r : ℕ → Res₁, PolyRes₁ r → Negligible (fun κ => ε κ (r κ))) :
    Computational.EmulatesOn party control p t X F := by
  intro A hA
  obtain ⟨S, w⟩ := h A (h_elig_src A hA)
  exact ⟨S, w.toComputationalWitness PolyRes₁ h_join (h_elig_tgt S)
    (fun C Z hz => h_test_sched A C Z hA hz) (h_test_back A S) h_sampler_sched hneg⟩

/-- Concrete resource budget for lifted uniform strict-PPT UC executions: a componentwise
`UCBudget Port` paired with an explicit polynomial-degree exponent `degree` for oracle tester
clocks. Keeping `degree` separate from `budget.codeSize` preserves `codeSize` as static bit length
and ensures polynomial schedules keep `degree` uniformly bounded by a constant. -/
@[ext] structure ComputationalBudget (Port : Type) where
  /-- Componentwise concrete time, code-size, workspace, and per-port bounds. -/
  budget : UCBudget Port
  /-- Constant degree exponent in `budget.time * (replyBound + |aux| + 1) ^ degree`. -/
  degree : ℕ

instance {Port : Type} : PartialOrder (ComputationalBudget Port) where
  le a b := a.budget ≤ b.budget ∧ a.degree ≤ b.degree
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ hab hba :=
    ComputationalBudget.ext (le_antisymm hab.1 hba.1) (Nat.le_antisymm hab.2 hba.2)

instance {Port : Type} : SemilatticeSup (ComputationalBudget Port) where
  sup a b := ⟨a.budget ⊔ b.budget, max a.degree b.degree⟩
  le_sup_left _ _ := ⟨le_sup_left, le_max_left _ _⟩
  le_sup_right _ _ := ⟨le_sup_right, le_max_right _ _⟩
  sup_le _ _ _ ha hb := ⟨sup_le ha.1 hb.1, max_le ha.2 hb.2⟩

/-- A `ComputationalBudget` schedule is polynomial when its `UCBudget` coordinates are
polynomially bounded and its oracle-clock degree `degree` is uniformly bounded by a constant. -/
@[expose] def ComputationalBudget.IsPolynomial {Port : Type}
    (r : ℕ → ComputationalBudget Port) : Prop :=
  UCBudget.IsPolynomial (fun κ => (r κ).budget) ∧ ∃ D : ℕ, ∀ κ, (r κ).degree ≤ D

/-- Pointwise suprema of polynomial `ComputationalBudget` schedules are polynomial. -/
theorem ComputationalBudget.IsPolynomial.sup {Port : Type}
    {r₁ r₂ : ℕ → ComputationalBudget Port}
    (h₁ : ComputationalBudget.IsPolynomial r₁) (h₂ : ComputationalBudget.IsPolynomial r₂) :
    ComputationalBudget.IsPolynomial (fun κ => r₁ κ ⊔ r₂ κ) := by
  obtain ⟨hb₁, D₁, hD₁⟩ := h₁
  obtain ⟨hb₂, D₂, hD₂⟩ := h₂
  exact ⟨hb₁.sup hb₂, max D₁ D₂, fun κ =>
    max_le ((hD₁ κ).trans (le_max_left _ _)) ((hD₂ κ).trans (le_max_right _ _))⟩

/-- Canonical `ComputationalBudget`-indexed concrete profile lifted from a
`UC.Computational.Profile`. Tester resources track halting oracle realization time via
`budget.time` and polynomial degree via `degree`; sampler resources track halting time via
`budget.time` and output length via `budget.workspace`. -/
@[expose] def computationalConcreteProfile
    (p : Computational.Profile n I O N₁ R₁ Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R) :
    ConcreteProfile n I O N₁ R₁ Q R
      (ComputationalBudget (WordInterface.exec party control).Channel) where
  adversary A := p.Eligible control A
  tester κ b A C Z := p.tester A C Z ∧ ∃ tZ : EnvParam → ℕ,
    ComputesOracleInTimeOn encEnvParam encBool tZ
      (fun e => ProbOracleComp.lowerWith (WordInterface.exec party control) e.replyBound
        (Z e.secParam e.aux)) ∧
    ∀ e : EnvParam, e.secParam = κ →
      tZ e ≤ b.budget.time * (e.replyBound + e.aux.length + 1) ^ b.degree
  tester_mono κ {b₁ b₂} hb A C Z h := by
    rcases h with ⟨ht, tZ, hcomp, hle⟩
    refine ⟨ht, tZ, hcomp, fun e he => (hle e he).trans ?_⟩
    exact Nat.mul_le_mul hb.1.time
      (Nat.pow_le_pow_right (Nat.succ_pos _) hb.2)
  sampler κ b draw := ∃ tS : ℕ → ℕ,
    ComputesInTimeOn encUnary encBits tS draw ∧
    tS κ ≤ b.budget.time ∧
    ∀ w ∈ (ProbComp.eval (draw κ)).support, w.length ≤ b.budget.workspace
  sampler_mono κ {b₁ b₂} hb draw h := by
    rcases h with ⟨tS, hcomp, htime, hlen⟩
    exact ⟨tS, hcomp, htime.trans hb.1.time, fun w hw => (hlen w hw).trans hb.1.workspace⟩

private theorem length_encEnvParam_add_one_le (e : EnvParam) :
    (encEnvParam e).length + 1 ≤
      (4 * e.secParam + 5) * (e.replyBound + e.aux.length + 1) := by
  simp only [encEnvParam_apply, encEnvParamFields, length_encProd,
    encUnary_apply, List.length_replicate, encBits_apply]
  nlinarith

/-- Every `UC.Computational` admitted tester `(C, Z)` satisfies `computationalConcreteProfile`
along a `ComputationalBudget.IsPolynomial` schedule. -/
theorem computationalConcreteProfile_tester_of_isPPT
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {A : ExecAdversary n I O N₁ R₁ Q R} {C : Finset (Fin n)} {Z : Environment n I O Q R}
    (hZ : p.Tests party control A C Z) :
    ∃ r : ℕ → ComputationalBudget (WordInterface.exec party control).Channel,
      ComputationalBudget.IsPolynomial r ∧
      ∀ κ, (computationalConcreteProfile p party control).tester κ (r κ) A C Z := by
  obtain ⟨tZ, htZ, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ.1
  obtain ⟨c, d, hcd⟩ := htZ.exists_le
  let r : ℕ → ComputationalBudget (WordInterface.exec party control).Channel := fun κ =>
    ⟨⟨c * (4 * κ + 5) ^ d, 0, 0, fun _ => 0, fun _ => 0⟩, d⟩
  have hr : ComputationalBudget.IsPolynomial r := by
    refine ⟨⟨?_, .const 0, .const 0, fun _ => .const 0, fun _ => .const 0⟩, d, fun _ => le_rfl⟩
    exact (PolynomiallyBounded.const c).mul
      (((PolynomiallyBounded.const 4).mul .id |>.add (.const 5)).pow d)
  refine ⟨r, hr, fun κ => ⟨hZ.2, tZ, hcomp, fun e he => ?_⟩⟩
  subst he
  calc tZ e ≤ c * ((encEnvParam e).length + 1) ^ d := hcd e
    _ ≤ c * ((4 * e.secParam + 5) * (e.replyBound + e.aux.length + 1)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (length_encEnvParam_add_one_le e) d)
    _ = (r e.secParam).budget.time *
        (e.replyBound + e.aux.length + 1) ^ (r e.secParam).degree := by
      simp only [r, mul_pow, mul_assoc]

/-- Every uniform strict-PPT auxiliary-input sampler satisfies `computationalConcreteProfile`
along a `ComputationalBudget.IsPolynomial` schedule. -/
theorem computationalConcreteProfile_sampler_of_isPPT
    (p : Computational.Profile n I O N₁ R₁ Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ r : ℕ → ComputationalBudget (WordInterface.exec party control).Channel,
      ComputationalBudget.IsPolynomial r ∧
      ∀ κ, (computationalConcreteProfile p party control).sampler κ (r κ) draw := by
  obtain ⟨tS, htS, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdraw
  obtain ⟨c, d, hcd⟩ := htS.exists_le
  have hpoly : PolynomiallyBounded tS :=
    PolynomiallyBounded.of_forall_le c d fun κ => by
      simpa only [encUnary_apply, List.length_replicate] using hcd κ
  refine ⟨fun κ => ⟨⟨tS κ, 0, tS κ, fun _ => 0, fun _ => 0⟩, 0⟩,
    ⟨⟨hpoly, .const 0, hpoly, fun _ => .const 0, fun _ => .const 0⟩, 0, fun _ => le_rfl⟩,
    fun κ => ⟨tS, hcomp, le_rfl, fun w hw => by
      simpa only [encBits_apply] using hcomp.length_le κ hw⟩⟩

/-- Specialized concrete-to-asymptotic witness bridge on `computationalConcreteProfile`: whenever
the error surface `ε` is negligible along every `ComputationalBudget.IsPolynomial` schedule, a
concrete witness yields `UC.Computational.Witness`. -/
theorem computationalConcreteProfile_toWitness
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {t : Computational.Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer
      (ComputationalBudget (WordInterface.exec party control).Channel)
      (ComputationalBudget (WordInterface.exec party control).Channel)}
    {ε : ℕ → ComputationalBudget (WordInterface.exec party control).Channel → ℝ≥0}
    (w : ConcreteWitness (computationalConcreteProfile p party control)
      (computationalConcreteProfile t party control) X F A S Φ ε)
    (hneg : ∀ r : ℕ → ComputationalBudget (WordInterface.exec party control).Channel,
      ComputationalBudget.IsPolynomial r → Negligible (fun κ => ε κ (r κ))) :
    Computational.Witness party control p t X F A S :=
  w.toComputationalWitness ComputationalBudget.IsPolynomial
    (fun r₁ r₂ hr₁ hr₂ => ⟨fun κ => r₁ κ ⊔ r₂ κ, hr₁.sup hr₂,
      fun _ => le_sup_left, fun _ => le_sup_right⟩)
    (fun hs => hs)
    (fun _ _ hz => computationalConcreteProfile_tester_of_isPPT hz)
    (fun C Z hz hcarry => by
      obtain ⟨r, _, hr⟩ := computationalConcreteProfile_tester_of_isPPT hz
      exact ⟨hz.1, (hcarry 0 (r 0) (hr 0)).1⟩)
    (fun _ hd => computationalConcreteProfile_sampler_of_isPPT p party control hd)
    hneg

/-- Specialized concrete-to-asymptotic emulation bridge on `computationalConcreteProfile`:
whenever `ε` is negligible along every `ComputationalBudget.IsPolynomial` schedule,
`ConcreteEmulatesWith` yields `UC.Computational.EmulatesOn`. -/
theorem computationalConcreteProfile_toEmulatesOn
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {t : Computational.Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : CostTransformer
      (ComputationalBudget (WordInterface.exec party control).Channel)
      (ComputationalBudget (WordInterface.exec party control).Channel)}
    {ε : ℕ → ComputationalBudget (WordInterface.exec party control).Channel → ℝ≥0}
    (h : ConcreteEmulatesWith (computationalConcreteProfile p party control)
      (computationalConcreteProfile t party control) X F Φ ε)
    (hneg : ∀ r : ℕ → ComputationalBudget (WordInterface.exec party control).Channel,
      ComputationalBudget.IsPolynomial r → Negligible (fun κ => ε κ (r κ))) :
    Computational.EmulatesOn party control p t X F := fun A hA =>
  let ⟨S, w⟩ := h A hA
  ⟨S, computationalConcreteProfile_toWitness w hneg⟩

end AsymptoticBridge

/-! ### Unification bridge 2: call-bounded `UC.EmulatesWithin` -/

section CallBoundedBridge

/-- Preordered wrapper around polynomial call schedules `Polynomial ℕ`, ordered pointwise on `ℕ`.
-/
@[ext] structure CallBudget where
  /-- Polynomial call-count bound per security parameter. -/
  poly : Polynomial ℕ

instance : Preorder CallBudget where
  le p q := ∀ κ, p.poly.eval κ ≤ q.poly.eval κ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ κ := (h₁ κ).trans (h₂ κ)

/-- Call-bounded `ConcreteProfile` admitting adversaries with call budget `pA` and environments
with polynomial call budget `r.poly`. Auxiliary-input samplers are unrestricted. -/
@[expose] def callConcreteProfile (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type)
    (pA : Polynomial ℕ) :
    ConcreteProfile n In Out NetQ NetR AdvQ AdvR CallBudget where
  adversary A := A.PolyBounded pA
  tester _ r _ _ Z := Z.PolyBounded r.poly
  tester_mono _ _ _ hr _ _ _ hZ := hZ.mono hr
  sampler _ _ _ := True
  sampler_mono _ _ _ _ _ h := h

/-- `UC.EmulatesWithin` instantiates `ConcreteEmulatesWith` on `callConcreteProfile` for every
control interface `(AdvQ, AdvR)` and adversary call budget `pA`. -/
theorem EmulatesWithin.toConcreteEmulatesWith {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesWithin π φ g ε) (AdvQ AdvR : Type) (pA : Polynomial ℕ) :
    ConcreteEmulatesWith
      (callConcreteProfile n In Out NetQ₁ NetR₁ AdvQ AdvR pA)
      (callConcreteProfile n In Out NetQ₂ NetR₂ AdvQ AdvR (g.comp (Polynomial.X + pA)))
      π φ CostTransformer.id (fun κ r => ε pA r.poly κ) := by
  intro A hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, hS.mono hSg.le_eval_comp, fun _ _ _ _ hz => hz, fun _ _ _ hs => hs, ?_⟩
  intro κ r ctx ⟨hZ, _⟩
  exact Game.advantage_bind_le_nnreal (ctx.sampler κ).eval _ _
    fun z => hadv ctx.corrupted ctx.env r.poly hZ κ z

/-- `UC.RealizesWithin` instantiates `ConcreteRealizesWith` on `callConcreteProfile`. -/
theorem RealizesWithin.toConcreteRealizesWith {n : ℕ}
    {In Out NetQ NetR BackQ BackR : Type}
    {π : Protocol n In Out NetQ NetR} {F : IdealFunctionality n In Out BackQ BackR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : RealizesWithin π F g ε) (AdvQ AdvR : Type) (pA : Polynomial ℕ) :
    ConcreteRealizesWith
      (callConcreteProfile n In Out NetQ NetR AdvQ AdvR pA)
      (callConcreteProfile n In Out BackQ BackR AdvQ AdvR (g.comp (Polynomial.X + pA)))
      π F CostTransformer.id (fun κ r => ε pA r.poly κ) :=
  EmulatesWithin.toConcreteEmulatesWith h AdvQ AdvR pA

/-- Recover `UC.EmulatesWithin` from `ConcreteEmulatesWith` over `callConcreteProfile` across all
control interfaces and adversary call budgets. -/
theorem concreteEmulatesWith_callProfile_to_emulatesWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : ∀ AdvQ AdvR (pA : Polynomial ℕ), ConcreteEmulatesWith
      (callConcreteProfile n In Out NetQ₁ NetR₁ AdvQ AdvR pA)
      (callConcreteProfile n In Out NetQ₂ NetR₂ AdvQ AdvR (g.comp (Polynomial.X + pA)))
      π φ CostTransformer.id (fun κ r => ε pA r.poly κ)) :
    EmulatesWithin π φ g ε := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, w⟩ := h AdvQ AdvR pA A hA
  refine ⟨S, g.comp (Polynomial.X + pA), w.eligible, fun κ => ?_, fun C Z pZ hZ κ z => ?_⟩
  · rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  · have had := w.close_for C Z (fun _ => pure z) κ ⟨pZ⟩ hZ trivial
    simpa only [advantage, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using had

/-- Exact equivalence between `UC.EmulatesWithin` and `ConcreteEmulatesWith` over
`callConcreteProfile`. -/
theorem concreteEmulatesWith_callProfile_iff_emulatesWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    (∀ AdvQ AdvR (pA : Polynomial ℕ), ConcreteEmulatesWith
      (callConcreteProfile n In Out NetQ₁ NetR₁ AdvQ AdvR pA)
      (callConcreteProfile n In Out NetQ₂ NetR₂ AdvQ AdvR (g.comp (Polynomial.X + pA)))
      π φ CostTransformer.id (fun κ r => ε pA r.poly κ)) ↔
    EmulatesWithin π φ g ε :=
  ⟨concreteEmulatesWith_callProfile_to_emulatesWithin,
    fun h AdvQ AdvR pA => h.toConcreteEmulatesWith AdvQ AdvR pA⟩

/-- `UCBudget Unit`-indexed concrete profile for call-bounded protocols: at security parameter `κ`,
`b.queries ()` bounds the environment's oracle calls per execution across all auxiliary words. -/
@[expose] def callBudgetProfile (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type)
    (pA : Polynomial ℕ) :
    ConcreteProfile n In Out NetQ NetR AdvQ AdvR (UCBudget Unit) where
  adversary A := A.PolyBounded pA
  tester κ b _ _ Z := ∀ z : List Bool, OracleComp.IsQueryBounded (Z κ z) (b.queries ())
  tester_mono _ _ _ hb _ _ _ hZ z := (hZ z).mono (hb.queries ())
  sampler _ _ _ := True
  sampler_mono _ _ _ _ _ h := h

/-- Bridge helper: any `UC.EmulatesWithin` bound whose error depends on the environment's call
bound `pZ.eval κ` at `κ` instantiates `ConcreteEmulatesWith` on `callBudgetProfile`
(`UCBudget Unit`). -/
theorem EmulatesWithin.toUCBudgetConcreteEmulatesWith {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {δ : Polynomial ℕ → ℕ → ℕ → ℝ≥0}
    (h : EmulatesWithin π φ g (fun pA pZ κ => δ pA (pZ.eval κ) κ))
    (AdvQ AdvR : Type) (pA : Polynomial ℕ) :
    ConcreteEmulatesWith
      (callBudgetProfile n In Out NetQ₁ NetR₁ AdvQ AdvR pA)
      (callBudgetProfile n In Out NetQ₂ NetR₂ AdvQ AdvR (g.comp (Polynomial.X + pA)))
      π φ CostTransformer.id (fun κ b => δ pA (b.queries ()) κ) := by
  intro A hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, hS.mono hSg.le_eval_comp, fun _ _ _ _ hz => hz, fun _ _ _ hs => hs, ?_⟩
  intro κ b ctx ⟨hZ, _⟩
  let Z' : Environment n In Out AdvQ AdvR := fun _ z => ctx.env κ z
  have hZ' : Z'.PolyBounded (Polynomial.C (b.queries ())) := fun _ z => by
    simpa only [Z', Polynomial.eval_C] using hZ z
  refine Game.advantage_bind_le_nnreal (ctx.sampler κ).eval _ _ fun z => ?_
  have hle := hadv ctx.corrupted Z' (Polynomial.C (b.queries ())) hZ' κ z
  simpa only [exec, Z', advantage, Polynomial.eval_C] using hle

/-- Recover `UC.EmulatesWithin` from `ConcreteEmulatesWith` on `callBudgetProfile`
(`UCBudget Unit`). -/
theorem ucBudgetConcreteEmulatesWith_toEmulatesWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {δ : Polynomial ℕ → ℕ → ℕ → ℝ≥0}
    (h : ∀ AdvQ AdvR (pA : Polynomial ℕ), ConcreteEmulatesWith
      (callBudgetProfile n In Out NetQ₁ NetR₁ AdvQ AdvR pA)
      (callBudgetProfile n In Out NetQ₂ NetR₂ AdvQ AdvR (g.comp (Polynomial.X + pA)))
      π φ CostTransformer.id (fun κ b => δ pA (b.queries ()) κ)) :
    EmulatesWithin π φ g (fun pA pZ κ => δ pA (pZ.eval κ) κ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, w⟩ := h AdvQ AdvR pA A hA
  refine ⟨S, g.comp (Polynomial.X + pA), w.eligible, fun κ => ?_, fun C Z pZ hZ κ z => ?_⟩
  · rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  · let b : UCBudget Unit := ⟨0, 0, 0, fun _ => pZ.eval κ, fun _ => 0⟩
    have hz_b : (callBudgetProfile n In Out NetQ₁ NetR₁ AdvQ AdvR pA).tester κ b A C Z :=
      fun z' => by simpa only [b] using hZ κ z'
    have had := w.close_for C Z (fun _ => pure z) κ b hz_b trivial
    simpa only [b, advantage, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using had

end CallBoundedBridge

end Cslib.Crypto.Protocols.UC
