/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteTransport
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Emulation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Static Concrete UC Profiles, Single-Child Composition, and Unification Bridges

Instantiates the model-independent budget and game-transport core in
`CslibFrontier.Crypto.Protocols.UC.ConcreteTransport` for Frontier's fixed-party, static-corruption
UC execution (`ConcreteTest`, `Finset (Fin n)`, `Environment`, `Computational.Sampler`, and `exec`),
and provides explicit unification bridges to both asymptotic `UC.Computational.EmulatesOn`
(one-way) and call-bounded `UC.EmulatesWithin` (two-way).

In this static instantiation, `Φ : CostTransformer Res₁ Res₂` transports resource-indexed `tester`
and `sampler` admission independently (`carry_tester` holds even when no sampler is admitted, and
`carry_sampler` holds even when no tester is admitted), while adversary and simulator eligibility
(`p.adversary`, `t.adversary`) are resource-independent predicates selected by their profiles.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ConcreteTest`, `Cslib.Crypto.Protocols.UC.ConcreteProfile`,
  `Cslib.Crypto.Protocols.UC.ConcreteProfile.Admits`: static-corruption UC test context and
  resource-indexed profile.
* `Cslib.Crypto.Protocols.UC.ConcreteWitness`,
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWith`,
  `Cslib.Crypto.Protocols.UC.ConcreteRealizesWith`: explicit-error concrete UC simulation
  witness, emulation, and ideal-functionality realization.
* `Cslib.Crypto.Protocols.UC.ClockOutputBudget`,
  `Cslib.Crypto.Protocols.UC.ClockOutputBudget.IsPolynomial`,
  `Cslib.Crypto.Protocols.UC.computationalConcreteProfile`: honest clock/output budget matching
  the exact oracle-clock and sampler-output certificates checked by the strict-PPT UC adapter.
* `Cslib.Crypto.Protocols.UC.callConcreteProfile`,
  `Cslib.Crypto.Protocols.UC.callBudgetProfile`: call-bounded concrete profiles over `CallBudget`
  and `UCBudget Unit`.

## Main results

* `Cslib.Crypto.Protocols.UC.ConcreteWitness.toGameTransport`, `.refl`, `.mono`, `.trans`, and
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWith.refl`, `.mono`, `.trans`: static concrete UC
  algebra delegating closeness transport to `GameTransport` with exact composed transformer
  `Φ₂.comp Φ₁` and error `ε₁ κ r + ε₂ κ (Φ₁ κ r)`.
* `Cslib.Crypto.Protocols.UC.oneChildWitness`,
  `Cslib.Crypto.Protocols.UC.oneChild_of_emulatesWith`: exact single-child concrete composition
  via `GameTransport.pullback`, `Computational.real_endpoint`, and `Computational.ideal_endpoint`
  with outer error `ε_child κ (Φ_absorb κ r)`.
* `Cslib.Crypto.Protocols.UC.ConcreteWitness.toComputationalWitness`,
  `Cslib.Crypto.Protocols.UC.ConcreteEmulatesWith.toEmulatesOn`,
  `Cslib.Crypto.Protocols.UC.computationalConcreteProfile_toWitness`,
  `Cslib.Crypto.Protocols.UC.computationalConcreteProfile_toEmulatesOn`: one-way asymptotic
  bridges to `UC.Computational.EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.toConcreteEmulatesWith`,
  `Cslib.Crypto.Protocols.UC.concreteEmulatesWith_callProfile_iff_emulatesWithin`,
  `Cslib.Crypto.Protocols.UC.emulatesWithin_trans_via_concrete`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.toUCBudgetConcreteEmulatesWith`,
  `Cslib.Crypto.Protocols.UC.ucBudgetConcreteEmulatesWith_toEmulatesWithin`: two-way call-bounded
  bridges to `UC.EmulatesWithin` and call-bounded transitivity derived through the shared concrete
  composition law.

All definitions and theorems here are original infrastructure for Frontier's fixed-party,
static-corruption UC model (#11047, #6043, #8377, #4088).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Static-corruption concrete UC core -/

/-- Static-corruption concrete tester context bundling a fixed corruption set, a static UC
environment, and an auxiliary-input sampler. Model-independent budget and game transport live in
`CslibFrontier.Crypto.Protocols.UC.ConcreteTransport`. -/
structure ConcreteTest (n : ℕ) (I O Q R : Type) where
  /-- Statically corrupted parties. -/
  corrupted : Finset (Fin n)
  /-- Distinguishing environment. -/
  env : Environment n I O Q R
  /-- Auxiliary-input sampler. -/
  sampler : Computational.Sampler

/-- Static-corruption concrete UC profile over an abstract resource preorder `Res`.
`adversary` is a resource-independent eligibility predicate on the adversary/simulator family,
while `tester` and `sampler` are monotone resource-indexed admission predicates transported
independently by cost transformers `Φ`. -/
structure ConcreteProfile (n : ℕ) (I O NQ NR Q R : Type) (Res : Type*) [Preorder Res] where
  /-- Resource-independent admission condition on the entire adversary/simulator family. -/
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

/-- Explicit-error concrete UC simulation witness for a fixed simulator `S`, monotone cost
transformer `Φ`, and concrete distinguishing-error surface `ε : ℕ → Res₁ → ℝ≥0`.
Here `eligible` checks resource-independent simulator admission in `t`, while `Φ` transports
`tester` and `sampler` admission independently (preserving each carry even when only one
component is admitted). -/
structure ConcreteWitness
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (A : ExecAdversary n I O N₁ R₁ Q R) (S : ExecAdversary n I O N₂ R₂ Q R)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  /-- The simulator satisfies the resource-independent adversary predicate of `t`. -/
  eligible : t.adversary S
  /-- Every admitted real tester `(A, C, Z)` at `(κ, r)` transports to `(S, C, Z)` at
  `(κ, Φ κ r)` independently of sampler admission. -/
  carry_tester : ∀ κ r C Z, p.tester κ r A C Z → t.tester κ (Φ κ r) S C Z
  /-- Every admitted real sampler `draw` at `(κ, r)` transports to `(κ, Φ κ r)` independently of
  tester admission. -/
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

/-- Project a static `ConcreteWitness` onto the model-independent `GameTransport` layer. -/
theorem ConcreteWitness.toGameTransport
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer Res₁ Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε) :
    GameTransport
      (fun ctx κ => Computational.sampled (exec X A ctx.corrupted ctx.env) ctx.sampler κ)
      (fun ctx κ => Computational.sampled (exec F S ctx.corrupted ctx.env) ctx.sampler κ)
      (p.Admits A) (t.Admits S) Φ ε :=
  ⟨w.carry, w.close⟩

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

/-- Explicit-error concrete UC emulation with monotone cost transformer `Φ` and error surface `ε`.
Chooses one simulator `S` per eligible adversary `A` before quantifying over `κ`, the budget `r`,
the corruption set `C`, the tester `Z`, and the sampler `draw`. -/
@[expose] def ConcreteEmulatesWith
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ∀ A, p.adversary A → ∃ S, ConcreteWitness p t X F A S Φ ε

/-- Explicit-error concrete UC realization of an ideal functionality `F`. -/
abbrev ConcreteRealizesWith {BackQ BackR : Type}
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O BackQ BackR Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : IdealFunctionality n I O BackQ BackR)
    (Φ : CostTransformer Res₁ Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ConcreteEmulatesWith p t X F.toProtocol Φ ε

namespace ConcreteWitness

/-- Every protocol concretely simulates itself via its own adversary with `Φ = id` and `ε = 0`. -/
theorem refl (p : ConcreteProfile n I O N₁ R₁ Q R Res₁) (X : Protocol n I O N₁ R₁)
    {A : ExecAdversary n I O N₁ R₁ Q R} (hA : p.adversary A) :
    ConcreteWitness p p X X A A CostTransformer.id (fun _ _ => 0) where
  eligible := hA
  carry_tester _ _ _ _ hz := hz
  carry_sampler _ _ _ hd := hd
  close := (GameTransport.refl _ (p.Admits A)).close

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
  close := (w.toGameTransport.mono (fun _ {_ _} hr _ => t.admits_mono hr) hΦ hε).close

/-- Chain two concrete simulation witnesses through an intermediate profile and protocol, composing
cost transformers as `Φ₂.comp Φ₁` and adding errors `ε₁ κ r + ε₂ κ (Φ₁ κ r)` via
`GameTransport.trans`. -/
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
  close := (first.toGameTransport.trans second.toGameTransport).close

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

end Security

/-! ### Single-child concrete UC composition -/

section OneChild

variable {n : ℕ} {I O N B J K XQ XR FQ FR Q R : Type}
  {ResP ResT ResX ResF : Type*} [Preorder ResP] [Preorder ResT] [Preorder ResX] [Preorder ResF]
  (P : HybridProtocol n I O N B J K) (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)

/-- Lift a designated concrete dummy-adversary witness for a child protocol through a parent hybrid
protocol `P` and outer adversary `A` via `GameTransport.pullback`. The outer-to-inner absorber
`Φ_absorb` maps outer resources to child resources, yielding exact outer error
`ε_child κ (Φ_absorb κ r)`. -/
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
  close := (child.toGameTransport.pullback
    (AdmitsOut₂ := t.Admits (compSim (hybridSim D) A))
    (fun _ _ (ctx : ConcreteTest n I O Q R) =>
      (⟨ctx.corrupted, Computational.innerTester P ctx.corrupted A ctx.env,
        ctx.sampler⟩ : ConcreteTest n J K (RoutedNetQ n J XQ) (RoutedNetR K XR)))
    Φ_absorb Φ_outer
    (fun κ r ctx had => ⟨absorb_tester κ r ctx.corrupted ctx.env had.1,
      absorb_sampler κ r ctx.sampler had.2⟩)
    (fun κ r ctx had hin => ⟨carry_tester κ r ctx.corrupted ctx.env had.1 hin.1,
      carry_sampler κ r ctx.sampler had.2 hin.2⟩)
    (fun _ _ _ _ => by simp only [Computational.real_endpoint P X A])
    (fun _ _ _ _ => by simp only [Computational.ideal_endpoint P F D A])).close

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

end OneChild

/-! ### Unification bridge 1 (one-way): asymptotic `UC.Computational.EmulatesOn` -/

section AsymptoticBridge

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}

/-- General one-way concrete-to-asymptotic witness bridge. Under the stated admission hypotheses
(joinable `PolyRes₁` schedules, simulator eligibility `h_elig_tgt`, tester/sampler schedule
extraction `h_test_sched`/`h_sampler_sched`, tester carry-back `h_test_back`, and negligibility of
`ε` along every `PolyRes₁`-schedule), a `ConcreteWitness` yields `UC.Computational.Witness`. -/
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

/-- General one-way concrete-to-asymptotic emulation bridge: lifts `ConcreteEmulatesWith` to
`UC.Computational.EmulatesOn` under explicit admission and negligibility hypotheses. -/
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

/-- Honest concrete clock, finite-control, and sampler-output budget for the strict-PPT UC adapter.
Every field corresponds directly to a quantity certified by `computationalConcreteProfile`:
* `testerClockCoeff`, `testerDegree`: at security parameter `κ`, the tester's realizing oracle
  machine halts in at most `testerClockCoeff * (e.replyBound + e.aux.length + 1) ^ testerDegree`
  steps on `e : EnvParam` with `e.secParam = κ` (with `e.replyBound` and `e.aux.length` supplied
  per call);
* `testerTapes`, `testerStates`: tape count `k` and finite-control state count `Nat.card Control`
  of the tester's realizing oracle machine at `κ`;
* `samplerTime`: halting step bound of the auxiliary-input sampler at `κ`;
* `samplerOutputBits`: maximum bit-length of auxiliary words in the support of `draw κ`;
* `samplerTapes`, `samplerStates`: tape count `k` and finite-control state count `Nat.card State`
  of the sampler's realizing machine at `κ`.

Unlike `UCBudget`, this budget makes no uncertified claims about peak `workspace`, per-port
`queries`, or per-port `maxMsgLen`. -/
@[ext] structure ClockOutputBudget where
  /-- Multiplicative clock coefficient for the tester oracle machine at `κ`. -/
  testerClockCoeff : ℕ
  /-- Constant polynomial degree exponent for the tester oracle-clock majorant. -/
  testerDegree : ℕ
  /-- Tape count upper bound for the tester oracle machine at `κ`. -/
  testerTapes : ℕ
  /-- Finite-control state count upper bound (`Nat.card Control`) for the tester at `κ`. -/
  testerStates : ℕ
  /-- Halting step bound for the auxiliary-input sampler at `κ`. -/
  samplerTime : ℕ
  /-- Maximum output bit-length of auxiliary words emitted by the sampler at `κ`. -/
  samplerOutputBits : ℕ
  /-- Tape count upper bound for the auxiliary-input sampler machine at `κ`. -/
  samplerTapes : ℕ
  /-- Finite-control state count upper bound (`Nat.card State`) for the sampler at `κ`. -/
  samplerStates : ℕ

instance : PartialOrder ClockOutputBudget where
  le a b := a.testerClockCoeff ≤ b.testerClockCoeff ∧ a.testerDegree ≤ b.testerDegree ∧
    a.testerTapes ≤ b.testerTapes ∧ a.testerStates ≤ b.testerStates ∧
    a.samplerTime ≤ b.samplerTime ∧ a.samplerOutputBits ≤ b.samplerOutputBits ∧
    a.samplerTapes ≤ b.samplerTapes ∧ a.samplerStates ≤ b.samplerStates
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨hc₁, hd₁, htt₁, hts₁, ht₁, ho₁, hst₁, hss₁⟩
    rcases h₂ with ⟨hc₂, hd₂, htt₂, hts₂, ht₂, ho₂, hst₂, hss₂⟩
    exact ⟨hc₁.trans hc₂, hd₁.trans hd₂, htt₁.trans htt₂, hts₁.trans hts₂,
      ht₁.trans ht₂, ho₁.trans ho₂, hst₁.trans hst₂, hss₁.trans hss₂⟩
  le_antisymm _ _ hab hba := by
    rcases hab with ⟨hc₁, hd₁, htt₁, hts₁, ht₁, ho₁, hst₁, hss₁⟩
    rcases hba with ⟨hc₂, hd₂, htt₂, hts₂, ht₂, ho₂, hst₂, hss₂⟩
    exact ClockOutputBudget.ext (Nat.le_antisymm hc₁ hc₂) (Nat.le_antisymm hd₁ hd₂)
      (Nat.le_antisymm htt₁ htt₂) (Nat.le_antisymm hts₁ hts₂)
      (Nat.le_antisymm ht₁ ht₂) (Nat.le_antisymm ho₁ ho₂)
      (Nat.le_antisymm hst₁ hst₂) (Nat.le_antisymm hss₁ hss₂)

instance : SemilatticeSup ClockOutputBudget where
  sup a b := ⟨max a.testerClockCoeff b.testerClockCoeff, max a.testerDegree b.testerDegree,
    max a.testerTapes b.testerTapes, max a.testerStates b.testerStates,
    max a.samplerTime b.samplerTime, max a.samplerOutputBits b.samplerOutputBits,
    max a.samplerTapes b.samplerTapes, max a.samplerStates b.samplerStates⟩
  le_sup_left _ _ := ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
  le_sup_right _ _ := ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
  sup_le _ _ _ ha hb := by
    rcases ha with ⟨hc₁, hd₁, htt₁, hts₁, ht₁, ho₁, hst₁, hss₁⟩
    rcases hb with ⟨hc₂, hd₂, htt₂, hts₂, ht₂, ho₂, hst₂, hss₂⟩
    exact ⟨max_le hc₁ hc₂, max_le hd₁ hd₂, max_le htt₁ htt₂, max_le hts₁ hts₂,
      max_le ht₁ ht₂, max_le ho₁ ho₂, max_le hst₁ hst₂, max_le hss₁ hss₂⟩

/-- A `ClockOutputBudget` schedule is polynomial when `testerClockCoeff`, `samplerTime`, and
`samplerOutputBits` are polynomially bounded in `κ`, and the oracle-clock degree `testerDegree`
together with all four finite-control machine dimensions (`testerTapes`, `testerStates`,
`samplerTapes`, `samplerStates`) are uniformly bounded by constants independent of `κ`. -/
structure ClockOutputBudget.IsPolynomial (r : ℕ → ClockOutputBudget) : Prop where
  /-- Tester clock-coefficient schedule is polynomially bounded. -/
  testerClockCoeff : PolynomiallyBounded fun κ => (r κ).testerClockCoeff
  /-- Tester polynomial degree exponent is uniformly bounded by a constant. -/
  testerDegree : ∃ D : ℕ, ∀ κ, (r κ).testerDegree ≤ D
  /-- Tester tape count is uniformly bounded by a constant. -/
  testerTapes : ∃ T : ℕ, ∀ κ, (r κ).testerTapes ≤ T
  /-- Tester finite-control state count is uniformly bounded by a constant. -/
  testerStates : ∃ S : ℕ, ∀ κ, (r κ).testerStates ≤ S
  /-- Sampler halting-time schedule is polynomially bounded. -/
  samplerTime : PolynomiallyBounded fun κ => (r κ).samplerTime
  /-- Sampler output-length schedule is polynomially bounded. -/
  samplerOutputBits : PolynomiallyBounded fun κ => (r κ).samplerOutputBits
  /-- Sampler tape count is uniformly bounded by a constant. -/
  samplerTapes : ∃ T : ℕ, ∀ κ, (r κ).samplerTapes ≤ T
  /-- Sampler finite-control state count is uniformly bounded by a constant. -/
  samplerStates : ∃ S : ℕ, ∀ κ, (r κ).samplerStates ≤ S

private theorem exists_constBound_max {f g : ℕ → ℕ}
    (hf : ∃ B : ℕ, ∀ κ, f κ ≤ B) (hg : ∃ B : ℕ, ∀ κ, g κ ≤ B) :
    ∃ B : ℕ, ∀ κ, max (f κ) (g κ) ≤ B := by
  obtain ⟨B₁, hB₁⟩ := hf
  obtain ⟨B₂, hB₂⟩ := hg
  exact ⟨max B₁ B₂, fun κ => max_le ((hB₁ κ).trans (le_max_left _ _))
    ((hB₂ κ).trans (le_max_right _ _))⟩

/-- Pointwise suprema of polynomial `ClockOutputBudget` schedules are polynomial. -/
theorem ClockOutputBudget.IsPolynomial.sup
    {r₁ r₂ : ℕ → ClockOutputBudget}
    (h₁ : ClockOutputBudget.IsPolynomial r₁) (h₂ : ClockOutputBudget.IsPolynomial r₂) :
    ClockOutputBudget.IsPolynomial (fun κ => r₁ κ ⊔ r₂ κ) :=
  ⟨h₁.testerClockCoeff.max h₂.testerClockCoeff,
    exists_constBound_max h₁.testerDegree h₂.testerDegree,
    exists_constBound_max h₁.testerTapes h₂.testerTapes,
    exists_constBound_max h₁.testerStates h₂.testerStates,
    h₁.samplerTime.max h₂.samplerTime,
    h₁.samplerOutputBits.max h₂.samplerOutputBits,
    exists_constBound_max h₁.samplerTapes h₂.samplerTapes,
    exists_constBound_max h₁.samplerStates h₂.samplerStates⟩

/-- Canonical `ClockOutputBudget`-indexed concrete profile lifted from a
`UC.Computational.Profile`.
* `adversary`: resource-independent `p.Eligible control A`.
* `tester κ b A C Z`: `p.tester A C Z` together with a realizing oracle machine at `κ` having
  at most `b.testerTapes` work tapes, `b.testerStates` finite-control states (`Nat.card Control`),
  and halting in at most `b.testerClockCoeff * (e.replyBound + e.aux.length + 1) ^ b.testerDegree`
  steps for all `e : EnvParam` with `e.secParam = κ`. Bounding finite control alongside the clock
  prevents unbounded per-`κ` control-table cheating along `ClockOutputBudget.IsPolynomial`, while
  `computationalConcreteProfile_toEmulatesOn` still retains the uniform strict-PPT tester
  certificate `Z.IsPPT` on both sides.
* `sampler κ b draw`: a realizing machine for `draw` with at most `b.samplerTapes` work tapes and
  `b.samplerStates` finite-control states (`Nat.card State`), halting at `κ` within `b.samplerTime`
  steps and emitting words of bit-length at most `b.samplerOutputBits`. -/
@[expose] def computationalConcreteProfile
    (p : Computational.Profile n I O N₁ R₁ Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R) :
    ConcreteProfile n I O N₁ R₁ Q R ClockOutputBudget where
  adversary A := p.Eligible control A
  tester κ b A C Z := p.tester A C Z ∧ ∃ (tZ : EnvParam → ℕ)
    (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control (WordInterface.exec party control).Channel),
    k ≤ b.testerTapes ∧
    Nat.card Control ≤ b.testerStates ∧
    (∀ e : EnvParam, e.secParam = κ →
      tZ e ≤ b.testerClockCoeff * (e.replyBound + e.aux.length + 1) ^ b.testerDegree) ∧
    ∀ (e : EnvParam) (State : Type)
      (oracle : (WordInterface.exec party control).Channel × List Bool →
        StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle
          (encBool <$> ProbOracleComp.lowerWith (WordInterface.exec party control) e.replyBound
            (Z e.secParam e.aux)) s =
        ProbOracleComp.runWith oracle (machine.runOracle (tZ e) (encEnvParam e)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (tZ e) (machine.initialConfig (encEnvParam e))) s).support,
        final.1.tapes.state = none
  tester_mono κ {b₁ b₂} hb A C Z h := by
    rcases hb with ⟨hcoeff, hdeg, htapes, hstates, _⟩
    rcases h with ⟨ht, tZ, k, Control, hfin, machine, hk, hctrl, hle, hmachine⟩
    refine ⟨ht, tZ, k, Control, hfin, machine, hk.trans htapes, hctrl.trans hstates,
      fun e he => (hle e he).trans ?_, hmachine⟩
    exact Nat.mul_le_mul hcoeff (Nat.pow_le_pow_right (Nat.succ_pos _) hdeg)
  sampler κ b draw := ∃ (tS : ℕ → ℕ)
    (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State),
    k ≤ b.samplerTapes ∧
    Nat.card State ≤ b.samplerStates ∧
    tS κ ≤ b.samplerTime ∧
    (∀ w ∈ (ProbComp.eval (draw κ)).support, w.length ≤ b.samplerOutputBits) ∧
    ∀ a, (ProbComp.eval (draw a)).map encBits =
      ProbComp.eval (machine.runClosed (tS a) (encUnary a)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (tS a) (machine.initialConfig (encUnary a)))).support,
        final.tapes.state = none
  sampler_mono κ {b₁ b₂} hb draw h := by
    rcases hb with ⟨_, _, _, _, htimeB, houtB, htapes, hstates⟩
    rcases h with ⟨tS, k, State, hfin, machine, hk, hst, htime, hlen, hmachine⟩
    exact ⟨tS, k, State, hfin, machine, hk.trans htapes, hst.trans hstates,
      htime.trans htimeB, fun w hw => (hlen w hw).trans houtB, hmachine⟩

private theorem length_encEnvParam_add_one_le (e : EnvParam) :
    (encEnvParam e).length + 1 ≤
      (4 * e.secParam + 5) * (e.replyBound + e.aux.length + 1) := by
  simp only [encEnvParam_apply, encEnvParamFields, length_encProd,
    encUnary_apply, List.length_replicate, encBits_apply]
  nlinarith

/-- Every `UC.Computational` admitted tester `(C, Z)` satisfies `computationalConcreteProfile`
along a `ClockOutputBudget.IsPolynomial` schedule. -/
theorem computationalConcreteProfile_tester_of_isPPT
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {A : ExecAdversary n I O N₁ R₁ Q R} {C : Finset (Fin n)} {Z : Environment n I O Q R}
    (hZ : p.Tests party control A C Z) :
    ∃ r : ℕ → ClockOutputBudget,
      ClockOutputBudget.IsPolynomial r ∧
      ∀ κ, (computationalConcreteProfile p party control).tester κ (r κ) A C Z := by
  obtain ⟨tZ, htZ, _, k, Control, hfin, machine, hmachine⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ.1
  obtain ⟨c, d, hcd⟩ := htZ.exists_le
  let r : ℕ → ClockOutputBudget :=
    fun κ => ⟨c * (4 * κ + 5) ^ d, d, k, Nat.card Control, 0, 0, 0, 0⟩
  have hr : ClockOutputBudget.IsPolynomial r := by
    refine ⟨?_, ⟨d, fun _ => le_rfl⟩, ⟨k, fun _ => le_rfl⟩, ⟨Nat.card Control, fun _ => le_rfl⟩,
      .const 0, .const 0, ⟨0, fun _ => le_rfl⟩, ⟨0, fun _ => le_rfl⟩⟩
    exact (PolynomiallyBounded.const c).mul
      (((PolynomiallyBounded.const 4).mul .id |>.add (.const 5)).pow d)
  refine ⟨r, hr, fun κ => ⟨hZ.2, tZ, k, Control, hfin, machine, le_rfl, le_rfl, fun e he => ?_,
    hmachine⟩⟩
  subst he
  calc tZ e ≤ c * ((encEnvParam e).length + 1) ^ d := hcd e
    _ ≤ c * ((4 * e.secParam + 5) * (e.replyBound + e.aux.length + 1)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (length_encEnvParam_add_one_le e) d)
    _ = (r e.secParam).testerClockCoeff *
        (e.replyBound + e.aux.length + 1) ^ (r e.secParam).testerDegree := by
      simp only [r, mul_pow, mul_assoc]

/-- Every uniform strict-PPT auxiliary-input sampler satisfies `computationalConcreteProfile`
along a `ClockOutputBudget.IsPolynomial` schedule. -/
theorem computationalConcreteProfile_sampler_of_isPPT
    (p : Computational.Profile n I O N₁ R₁ Q R)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ r : ℕ → ClockOutputBudget,
      ClockOutputBudget.IsPolynomial r ∧
      ∀ κ, (computationalConcreteProfile p party control).sampler κ (r κ) draw := by
  obtain ⟨tS, htS, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdraw
  obtain ⟨c, d, hcd⟩ := htS.exists_le
  have hpoly : PolynomiallyBounded tS :=
    PolynomiallyBounded.of_forall_le c d fun κ => by
      simpa only [encUnary_apply, List.length_replicate] using hcd κ
  have hlen : ∀ κ w, w ∈ (ProbComp.eval (draw κ)).support → w.length ≤ tS κ := fun κ w hw => by
    simpa only [encBits_apply] using hcomp.length_le κ hw
  obtain ⟨k, State, hfin, machine, hmachine⟩ := hcomp
  exact ⟨fun κ => ⟨0, 0, 0, 0, tS κ, tS κ, k, Nat.card State⟩,
    ⟨.const 0, ⟨0, fun _ => le_rfl⟩, ⟨0, fun _ => le_rfl⟩, ⟨0, fun _ => le_rfl⟩, hpoly, hpoly,
      ⟨k, fun _ => le_rfl⟩, ⟨Nat.card State, fun _ => le_rfl⟩⟩,
    fun κ => ⟨tS, k, State, hfin, machine, le_rfl, le_rfl, le_rfl, hlen κ, hmachine⟩⟩

/-- One-way concrete-to-asymptotic witness bridge on `computationalConcreteProfile`: whenever `ε`
is negligible along every `ClockOutputBudget.IsPolynomial` schedule, a concrete witness yields
`UC.Computational.Witness` (retaining the uniform PPT tester certificate `Z.IsPPT` on both sides
and relying on independent `carry_tester`). -/
theorem computationalConcreteProfile_toWitness
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {t : Computational.Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : CostTransformer ClockOutputBudget ClockOutputBudget}
    {ε : ℕ → ClockOutputBudget → ℝ≥0}
    (w : ConcreteWitness (computationalConcreteProfile p party control)
      (computationalConcreteProfile t party control) X F A S Φ ε)
    (hneg : ∀ r : ℕ → ClockOutputBudget,
      ClockOutputBudget.IsPolynomial r → Negligible (fun κ => ε κ (r κ))) :
    Computational.Witness party control p t X F A S :=
  w.toComputationalWitness ClockOutputBudget.IsPolynomial
    (fun r₁ r₂ hr₁ hr₂ => ⟨fun κ => r₁ κ ⊔ r₂ κ, hr₁.sup hr₂,
      fun _ => le_sup_left, fun _ => le_sup_right⟩)
    (fun hs => hs)
    (fun _ _ hz => computationalConcreteProfile_tester_of_isPPT hz)
    (fun C Z hz hcarry => by
      obtain ⟨r, _, hr⟩ := computationalConcreteProfile_tester_of_isPPT hz
      exact ⟨hz.1, (hcarry 0 (r 0) (hr 0)).1⟩)
    (fun _ hd => computationalConcreteProfile_sampler_of_isPPT p party control hd)
    hneg

/-- One-way concrete-to-asymptotic emulation bridge on `computationalConcreteProfile`: whenever `ε`
is negligible along every `ClockOutputBudget.IsPolynomial` schedule, `ConcreteEmulatesWith` yields
`UC.Computational.EmulatesOn`. -/
theorem computationalConcreteProfile_toEmulatesOn
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Computational.Profile n I O N₁ R₁ Q R}
    {t : Computational.Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : CostTransformer ClockOutputBudget ClockOutputBudget}
    {ε : ℕ → ClockOutputBudget → ℝ≥0}
    (h : ConcreteEmulatesWith (computationalConcreteProfile p party control)
      (computationalConcreteProfile t party control) X F Φ ε)
    (hneg : ∀ r : ℕ → ClockOutputBudget,
      ClockOutputBudget.IsPolynomial r → Negligible (fun κ => ε κ (r κ))) :
    Computational.EmulatesOn party control p t X F := fun A hA =>
  let ⟨S, w⟩ := h A hA
  ⟨S, computationalConcreteProfile_toWitness w hneg⟩

end AsymptoticBridge

/-! ### Unification bridge 2 (two-way): call-bounded `UC.EmulatesWithin` -/

section CallBoundedBridge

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
control interface `(AdvQ, AdvR)` and adversary call budget `pA`, normalizing the simulator's
certificate to the advertised polynomial `g.comp (Polynomial.X + pA)`. -/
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

/-- Exact two-way equivalence between `UC.EmulatesWithin` and `ConcreteEmulatesWith` over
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

/-- Call-bounded transitivity for `UC.EmulatesWithin` derived directly through the shared concrete
composition law `ConcreteEmulatesWith.trans` (and `GameTransport.trans`). Normalizing the middle
simulator's certificate to `g₁₂.comp (Polynomial.X + pA)` keeps the intermediate tester budget
fixed (`CostTransformer.id`) and instantiates `h₂₃` at the normalized adversary budget directly,
avoiding any monotonicity hypothesis on `ε₂₃`. -/
theorem emulatesWithin_trans_via_concrete {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
    {π₁ : Protocol n In Out NetQ₁ NetR₁}
    {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {g₁₂ g₂₃ : Polynomial ℕ}
    {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : EmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : EmulatesWithin π₂ π₃ g₂₃ ε₂₃) :
    EmulatesWithin π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  refine concreteEmulatesWith_callProfile_to_emulatesWithin fun AdvQ AdvR pA => ?_
  let pMid : Polynomial ℕ := g₁₂.comp (Polynomial.X + pA)
  have hcomp := (h₁₂.toConcreteEmulatesWith AdvQ AdvR pA).trans
    (h₂₃.toConcreteEmulatesWith AdvQ AdvR pMid)
  have hbound : SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA
      (g₂₃.comp (Polynomial.X + pMid)) :=
    SimPolyBound.trans (pS₂ := pMid)
      (fun κ => by simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        le_rfl])
      (fun κ => by simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
  intro A hA
  obtain ⟨T, w⟩ := hcomp A hA
  exact ⟨T, w.eligible.mono hbound.le_eval_comp, w.carry_tester, w.carry_sampler, w.close⟩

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
