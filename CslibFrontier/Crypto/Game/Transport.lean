/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Order.Hom.Basic

/-!
# Model-Independent Order-Hom Cost Transformers and Concrete Game Transport

Provides model-independent resource-reindexing and concrete game-transport infrastructure built
directly over `Game.IndistinguishableWithin` and Mathlib's `OrderHom`:

* `Cslib.Crypto.Game.CostTransformer`: security-parameter-indexed monotone resource maps defined
  directly as `ℕ → (R₁ →o R₂)` (`OrderHom`), reusing `OrderHom.id`, `OrderHom.comp`,
  `OrderHom.const`, and Mathlib's pointwise preorder/partial-order instances, together with
  schedule-class preservation `CostTransformer.Preserves`.
* `Cslib.Crypto.Game.GameTransport`: model-independent concrete game-and-admission transport over an
  abstract test space `Test` and resource preorders `Res₁`, `Res₂`, with reflexivity, monotonicity,
  transitivity, parameter-and-budget-indexed test pullback (`GameTransport.pullback`), and multi-hop
  hybrid chaining (`GameTransport.hybrid`).

Consumed directly by call-bounded UC transitivity (`UC.EmulatesWithin.trans`), static concrete UC
composition (`UC.ConcreteWitness`, `UC.ConcreteEmulatesWith`, `UC.oneChildWitness`), and tested
against adaptive, global-setup, and multi-hop clients.

All definitions and theorems here are original infrastructure (#11047).
-/

public section

namespace Cslib.Crypto.Game

open scoped NNReal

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

/-- The identity cost transformer (`fun _ => OrderHom.id`). -/
@[expose] def id : CostTransformer R R :=
  fun _ => OrderHom.id

/-- Pointwise `OrderHom.comp` of two cost transformers (`(Ψ.comp Φ) κ r = Ψ κ (Φ κ r)`). -/
@[expose] def comp (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂) :
    CostTransformer R₁ R₃ :=
  fun κ => (Ψ κ).comp (Φ κ)

/-- Lift a parameter-independent `OrderHom` to a `CostTransformer`. -/
@[expose] def ofOrderHom (f : R₁ →o R₂) : CostTransformer R₁ R₂ :=
  fun _ => f

@[simp] theorem id_apply (κ : ℕ) (r : R) :
    (CostTransformer.id : CostTransformer R R) κ r = r :=
  rfl

@[simp] theorem comp_apply (Ψ : CostTransformer R₂ R₃) (Φ : CostTransformer R₁ R₂)
    (κ : ℕ) (r : R₁) : (Ψ.comp Φ) κ r = Ψ κ (Φ κ r) :=
  rfl

@[simp] theorem ofOrderHom_apply (f : R₁ →o R₂) (κ : ℕ) (r : R₁) :
    (CostTransformer.ofOrderHom f) κ r = f r :=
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

end CostTransformer

/-! ### Model-independent concrete game-and-admission transport -/

/-- Model-independent concrete game-and-admission transport between two abstract test-indexed
Boolean experiments `exec₁` and `exec₂` over resource preorders `Res₁` and `Res₂`.
Packages:
* `carry`: monotone resource reindexing of test admission from `(κ, r)` to `(κ, Φ κ r)` via
  `Φ : CostTransformer Res₁ Res₂`;
* `close`: concrete indistinguishability `Game.IndistinguishableWithin exec₁ exec₂ Admits₁ ε`.

This layer fixes neither `Finset (Fin n)`, `Environment`, `Sampler`, nor `exec`, so it is shared
across call-bounded `EmulatesWithin.trans`, static UC (`ConcreteWitness`), adaptive UC,
global-setup UC, and dynamic-session hopping. -/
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

end GameTransport

end Cslib.Crypto.Game
