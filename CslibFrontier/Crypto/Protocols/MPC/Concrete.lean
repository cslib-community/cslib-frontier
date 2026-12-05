/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `Game.IndistinguishableWithin` security and composition for MPC

This module lifts the concrete semi-honest advantage framework of
`CslibFrontier.Crypto.Protocols.MPC.Advantage`, `Composition.Advantage`, and
`Composition.HybridGame` into `Game.IndistinguishableWithin` (`CslibFrontier.Crypto.Game.Concrete`)
and pairs it with concrete input-length-indexed halting-time predicates for `Environment`
(`Environment.WithinTime`), plus uniform concrete-to-asymptotic bridges to
`ProtocolFamily.SemiHonestSecure` (`CslibFrontier.Crypto.Protocols.MPC.Asymptotic`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Environment.WithinTime`: concrete halting-step budget predicate for a
  two-stage `Environment` indexed by encoded input lengths.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestWithin`: concrete
  `Game.IndistinguishableWithin` semi-honest security of a `ProtocolFamily` with a PPT simulator
  family.
* `Cslib.Crypto.Protocols.MPC.semiHonestRealGame`,
  `Cslib.Crypto.Protocols.MPC.semiHonestIdealGame`: per-instance real and ideal games on
  distinguishers.

## Main results

* `Cslib.Crypto.Protocols.MPC.Environment.IsPPT.withinTime`: extracting a polynomial-bounded
  `Environment.WithinTime` schedule from `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestWithin.semiHonestSecure`: concrete
  `Environment.WithinTime` security with negligible error per polynomial budget implies
  `ProtocolFamily.SemiHonestSecure`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestWithin.of_perfect`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestWithin.of_close_sim`: perfect and
  statistically close concrete security.
* `Cslib.Crypto.Protocols.MPC.compose_indistinguishableWithin_add`,
  `Cslib.Crypto.Protocols.MPC.compose_indistinguishableWithin_of_perfect_sub`,
  `Cslib.Crypto.Protocols.MPC.compose_indistinguishableWithin_hybrid`,
  `Cslib.Crypto.Protocols.MPC.compose_indistinguishableWithin_hybrid_const`,
  `Cslib.Crypto.Protocols.MPC.bind_compose_indistinguishableWithin_hybrid`: concrete
  `Game.IndistinguishableWithin` composition theorems for `Protocol.compose`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete halting-time predicate for two-stage `Environment`s -/

namespace Environment

variable {m : ℕ} {P : ProtocolFamily m} {I : Finset (Fin m)}

/-- At security parameter `n`, environment `Z` runs within input-length-indexed halting step
schedules `r = (tChoose, tGuess)` when one pair of uniform halting machines realizes `Z.choose`
and `Z.guess` across all inputs and halts at `n` within
`r.1 (encProd encUnary E.desc (n, d)).length` and `r.2 (encGuessInput E y).length` steps
respectively. -/
@[expose] def WithinTime (E : P.Encoding) (n : ℕ) (r : (ℕ → ℕ) × (ℕ → ℕ))
    (Z : Environment P I) : Prop :=
  (∃ T₁ : ℕ × P.Desc → ℕ,
    (∀ d, T₁ (n, d) ≤ r.1 (encProd encUnary E.desc (n, d)).length) ∧
    ComputesInTimeOn (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits) T₁
      fun (k, d) =>
        (fun c => ((fun i => E.input.rep k d i (c.inputs i)), c.state)) <$> Z.choose k d) ∧
  (∃ T₂ : GuessInput P I → ℕ,
    (∀ y : GuessInput P I, y.secParam = n → T₂ y ≤ r.2 (encGuessInput E y).length) ∧
    ComputesInTimeOn (encGuessInput E) encBool T₂
      fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs))

/-- Enlarging either halting-step budget preserves `Environment.WithinTime`. -/
theorem WithinTime.mono {E : P.Encoding} {n : ℕ} {r₁ r₂ : (ℕ → ℕ) × (ℕ → ℕ)}
    {Z : Environment P I} (h : Z.WithinTime E n r₁)
    (hle₁ : ∀ l, r₁.1 l ≤ r₂.1 l) (hle₂ : ∀ l, r₁.2 l ≤ r₂.2 l) :
    Z.WithinTime E n r₂ := by
  rcases h with ⟨⟨T₁, hleT₁, hcomp₁⟩, ⟨T₂, hleT₂, hcomp₂⟩⟩
  exact ⟨⟨T₁, fun d => (hleT₁ d).trans (hle₁ _), hcomp₁⟩,
    ⟨T₂, fun y hy => (hleT₂ y hy).trans (hle₂ _), hcomp₂⟩⟩

/-- Any uniform strict PPT environment admits a fixed pair of polynomially bounded length-indexed
halting budgets covering `Environment.WithinTime` at every security parameter `n`. -/
theorem IsPPT.withinTime {E : P.Encoding} {Z : Environment P I} (hZ : Z.IsPPT E) :
    ∃ r : (ℕ → ℕ) × (ℕ → ℕ),
      PolynomiallyBounded r.1 ∧ PolynomiallyBounded r.2 ∧
      ∀ n, Z.WithinTime E n r := by
  obtain ⟨T₁, hT₁, hcomp₁⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hZ.choose
  obtain ⟨T₂, hT₂, hcomp₂⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hZ.guess
  obtain ⟨c₁, d₁, hle₁⟩ := hT₁.exists_le
  obtain ⟨c₂, d₂, hle₂⟩ := hT₂.exists_le
  let r₁ : ℕ → ℕ := fun l => c₁ * (l + 1) ^ d₁
  let r₂ : ℕ → ℕ := fun l => c₂ * (l + 1) ^ d₂
  have hr₁ : PolynomiallyBounded r₁ :=
    (PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁)
  have hr₂ : PolynomiallyBounded r₂ :=
    (PolynomiallyBounded.const c₂).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₂)
  refine ⟨(r₁, r₂), hr₁, hr₂, fun n => ⟨⟨T₁, fun d => hle₁ (n, d), hcomp₁⟩,
    ⟨T₂, fun y _ => hle₂ y, hcomp₂⟩⟩⟩

end Environment

/-! ### Concrete `Game.IndistinguishableWithin` security for `ProtocolFamily` -/

namespace ProtocolFamily

variable {m : ℕ}

/-- Concrete `Game.IndistinguishableWithin` semi-honest security of protocol family `P` under setup
`setup` against coalition `I`, with a uniform strict PPT simulator family for `E` and concrete
advantage bound `ε n r` against every environment in `Within n r`. -/
@[expose] def SemiHonestWithin {Resource : Type*} (P : ProtocolFamily m)
    (setup : ℕ → PMF P.Desc) (I : Finset (Fin m)) (E : P.Encoding)
    (Within : ℕ → Resource → Environment P I → Prop) (ε : ℕ → Resource → ℝ≥0) : Prop :=
  ∃ S : SimulatorFamily P I, S.IsPPT E ∧
    Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S) Within ε

/-- Enlarging the concrete error bound preserves `SemiHonestWithin`. -/
theorem SemiHonestWithin.mono {Resource : Type*} {P : ProtocolFamily m}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {Within : ℕ → Resource → Environment P I → Prop} {ε₁ ε₂ : ℕ → Resource → ℝ≥0}
    (h : P.SemiHonestWithin setup I E Within ε₁) (hle : ∀ n r, ε₁ n r ≤ ε₂ n r) :
    P.SemiHonestWithin setup I E Within ε₂ :=
  let ⟨S, hS, hind⟩ := h
  ⟨S, hS, hind.mono hle⟩

/-- Contravariantly refine the resource predicate and error map of `SemiHonestWithin`. -/
theorem SemiHonestWithin.of_within {SourceResource TargetResource : Type*}
    {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {SourceWithin : ℕ → SourceResource → Environment P I → Prop}
    {TargetWithin : ℕ → TargetResource → Environment P I → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h : P.SemiHonestWithin setup I E SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hsub : ∀ n r Z, TargetWithin n r Z → SourceWithin n (mapRes n r) Z) :
    P.SemiHonestWithin setup I E TargetWithin (fun n r => ε n (mapRes n r)) :=
  let ⟨S, hS, hind⟩ := h
  ⟨S, hS, hind.of_within mapRes hsub⟩

/-- Perfect privacy with a PPT simulator family yields `0`-error concrete `SemiHonestWithin`
for any resource predicate `Within`. -/
theorem SemiHonestWithin.of_perfect {Resource : Type*} {P : ProtocolFamily m}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {S : SimulatorFamily P I} (hS : S.IsPPT E)
    (Within : ℕ → Resource → Environment P I → Prop)
    (h : ∀ n d x, ProbComp.eval (idealJoint (P.functionality n d) I (S n d) x) =
      (P.protocol n d).realJoint (P.world n d) I x) :
    P.SemiHonestWithin setup I E Within (fun _ _ => 0) :=
  ⟨S, hS, fun n _ Z _ => by
    simp only [realGame_eq_idealGame h, Game.advantage_self, le_rfl]⟩

/-- Replacing the simulator family by a statistically close PPT family adds at most `δ n`. -/
theorem SemiHonestWithin.of_close_sim {Resource : Type*} {P : ProtocolFamily m}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {S S' : SimulatorFamily P I}
    {Within : ℕ → Resource → Environment P I → Prop} {ε : ℕ → Resource → ℝ≥0}
    {δ : ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (P.realGame setup I) (P.idealGame setup I S) Within ε)
    (hS' : S'.IsPPT E)
    (hclose : ∀ n d xI yI
      (k : ((i : I) → PartyView (P.In n d) (P.Coins n d) (P.sc n d) i) → Game),
      Game.advantage ((ProbComp.eval (S n d xI yI)).bind k)
        ((ProbComp.eval (S' n d xI yI)).bind k) ≤ δ n) :
    P.SemiHonestWithin setup I E Within (fun n r => ε n r + δ n) := by
  refine ⟨S', hS', fun n r Z hZ => ?_⟩
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add (h n r Z hZ) (advantage_idealGame_le (hclose n) Z))

/-- General concrete-to-asymptotic bridge for `SemiHonestWithin`: when every PPT environment is
covered by some resource schedule in `PolyResource` and `ε` is negligible along every such
schedule, `SemiHonestWithin` implies `ProtocolFamily.SemiHonestSecure`. -/
theorem SemiHonestWithin.semiHonestSecure_of_schedule {Resource : Type*}
    {P : ProtocolFamily m} {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {Within : ℕ → Resource → Environment P I → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : P.SemiHonestWithin setup I E Within ε)
    (hsched : ∀ Z, Z.IsPPT E →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) Z)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    P.SemiHonestSecure setup I E := by
  obtain ⟨S, hS, hind⟩ := h
  exact ⟨S, hS, hind.indistinguishable PolyResource hsched hneg⟩

/-- Concrete `(Environment.WithinTime, ε)` security with negligible error along every polynomial
pair `(r₁, r₂)` implies asymptotic `ProtocolFamily.SemiHonestSecure`. -/
theorem SemiHonestWithin.semiHonestSecure {P : ProtocolFamily m}
    {setup : ℕ → PMF P.Desc} {I : Finset (Fin m)} {E : P.Encoding}
    {ε : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℝ≥0}
    (h : P.SemiHonestWithin setup I E (Environment.WithinTime E) ε)
    (hneg : ∀ r₁ r₂ : ℕ → ℕ, PolynomiallyBounded r₁ → PolynomiallyBounded r₂ →
      Negligible fun n => ε n (r₁, r₂)) :
    P.SemiHonestSecure setup I E :=
  h.semiHonestSecure_of_schedule
    (fun r : ℕ → (ℕ → ℕ) × (ℕ → ℕ) =>
      ∃ r₁ r₂, r = (fun _ => (r₁, r₂)) ∧ PolynomiallyBounded r₁ ∧ PolynomiallyBounded r₂)
    (fun Z hZ => by
      obtain ⟨r, hr₁, hr₂, hw⟩ := hZ.withinTime
      exact ⟨fun _ => (r.1, r.2), ⟨r.1, r.2, rfl, hr₁, hr₂⟩, hw⟩)
    (fun r ⟨r₁, r₂, hr, hr₁, hr₂⟩ => hr ▸ hneg r₁ r₂ hr₁ hr₂)

end ProtocolFamily

/-! ### Per-instance `Game.IndistinguishableWithin` composition for `Protocol.compose` -/

section Composition

variable {m : ℕ} {spec₁ spec₂ : MultiOracleSpec} {sc₁ : Schedule m spec₁}
  {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂} {In Coins₁ Out : Fin m → Type}
  {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}

/-- The real execution game of protocol `P` in world `W` for coalition `I` on input `x`, evaluated
by distinguisher `D`. -/
@[expose] noncomputable def semiHonestRealGame (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (W : MultiOracleWorld spec₁) (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    Game :=
  (P.realJoint W I x).bind fun r => ProbComp.eval (D r)

/-- The ideal execution game of functionality `f` with simulator `S` for coalition `I` on input
`x`, evaluated by distinguisher `D`. -/
@[expose] noncomputable def semiHonestIdealGame (f : Functionality m In Out)
    (I : Finset (Fin m)) (S : CoalitionSimulator sc₁ In Coins₁ Out I)
    (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    Game :=
  ProbComp.eval (idealJoint f I S x >>= D)

private theorem advantage_semiHonestIdealGame_realGame (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (W : MultiOracleWorld spec₁) (f : Functionality m In Out) (I : Finset (Fin m))
    (S : CoalitionSimulator sc₁ In Coins₁ Out I) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    Game.advantage (semiHonestIdealGame f I S x D) (semiHonestRealGame P W I x D) =
      semiHonestAdvantage P W f I S x D :=
  rfl

/-- **Concrete protocol composition with an explicit replacement gap.** Outer
`Game.IndistinguishableWithin` security of `P` in `W₁` transfers to `P.compose Sub` in `W₂` via
`composeDistinguisher`, adding the concrete subprotocol-replacement error bound `εGap`. -/
theorem compose_indistinguishableWithin_add {OuterRes CompRes : Type*}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (x : (i : Fin m) → In i)
    {WithinOuter : ℕ → OuterRes →
      (((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {WithinComp : ℕ → CompRes →
      (((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
        (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {εOuter : ℕ → OuterRes → ℝ≥0} {εGap : ℕ → CompRes → ℝ≥0}
    (mapOuter : ℕ → CompRes → OuterRes)
    (hOuter : Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I S₁ x D)
      (fun D _ => semiHonestRealGame P W₁ I x D) WithinOuter εOuter)
    (hMap : ∀ n r D, WithinComp n r D →
      WithinOuter n (mapOuter n r) (composeDistinguisher P S₂ I x D))
    (hGap : ∀ n r D, WithinComp n r D →
      Game.advantage
        (semiHonestRealGame P W₁ I x (composeDistinguisher P S₂ I x D))
        (semiHonestRealGame (P.compose Sub) W₂ I x D) ≤ εGap n r) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I (composeSim P S₁ S₂) x D)
      (fun D _ => semiHonestRealGame (P.compose Sub) W₂ I x D)
      WithinComp (fun n r => εOuter n (mapOuter n r) + εGap n r) := by
  intro n r D hD
  refine (semiHonestAdvantage_compose_le P W₁ W₂ f I S₁ Sub S₂ x D).trans ?_
  exact add_le_add (hOuter n (mapOuter n r) _ (hMap n r D hD)) (hGap n r D hD)

/-- **Concrete composition with perfectly private subprotocols (`0` extra error).** -/
theorem compose_indistinguishableWithin_of_perfect_sub {OuterRes CompRes : Type*}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (hSub : ∀ op, PerfectSemiHonestPrivate (Sub op) W₂ (W₁ op) (S₂ op))
    (x : (i : Fin m) → In i)
    {WithinOuter : ℕ → OuterRes →
      (((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {WithinComp : ℕ → CompRes →
      (((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
        (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {εOuter : ℕ → OuterRes → ℝ≥0}
    (mapOuter : ℕ → CompRes → OuterRes)
    (hOuter : Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I S₁ x D)
      (fun D _ => semiHonestRealGame P W₁ I x D) WithinOuter εOuter)
    (hMap : ∀ n r D, WithinComp n r D →
      WithinOuter n (mapOuter n r) (composeDistinguisher P S₂ I x D)) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I (composeSim P S₁ S₂) x D)
      (fun D _ => semiHonestRealGame (P.compose Sub) W₂ I x D)
      WithinComp (fun n r => εOuter n (mapOuter n r)) := by
  intro n r D hD
  rw [advantage_semiHonestIdealGame_realGame, semiHonestAdvantage_compose hSub]
  exact hOuter n (mapOuter n r) _ (hMap n r D hD)

/-- **Concrete hybrid composition over challenged oracle rounds (`MPC.Composition.HybridGame`).**
Combines outer concrete `Game.IndistinguishableWithin` security (`εOuter`) with concrete per-round
hybrid error bounds (`εRound`) across all `sc₁.oracleRounds` oracle invocations. -/
theorem compose_indistinguishableWithin_hybrid {OuterRes CompRes : Type*}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (J : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out J)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (x : (i : Fin m) → In i)
    {WithinOuter : ℕ → OuterRes →
      (((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {WithinComp : ℕ → CompRes →
      (((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
        (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {εOuter : ℕ → OuterRes → ℝ≥0} {εRound : ℕ → CompRes → ℕ → ℝ≥0}
    (mapOuter : ℕ → CompRes → OuterRes)
    (hOuter : Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I (S₁ I) x D)
      (fun D _ => semiHonestRealGame P W₁ I x D) WithinOuter εOuter)
    (hMap : ∀ n r D, WithinComp n r D →
      WithinOuter n (mapOuter n r) (composeDistinguisher P S₂ I x D))
    (hRounds : ∀ n r j, j < sc₁.oracleRounds → ∀ D, WithinComp n r D →
      Game.advantage
        ((composeRoundEnv P W₁ W₂ Sub S₂ I x D j).bind
          (Composition.roundGame fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S₂ op J) q)))
        ((composeRoundEnv P W₁ W₂ Sub S₂ I x D j).bind
          (Composition.roundGame fun op J q => (Sub op).realJoint W₂ J q)) ≤ εRound n r j) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I (composeSim P (S₁ I) S₂) x D)
      (fun D _ => semiHonestRealGame (P.compose Sub) W₂ I x D)
      WithinComp
      (fun n r => εOuter n (mapOuter n r) +
        ∑ j ∈ Finset.range sc₁.oracleRounds, εRound n r j) := by
  intro n r D hD
  refine (semiHonestAdvantage_compose_le_sum_roundGame P W₁ W₂ Sub S₂ I x D f S₁).trans ?_
  refine add_le_add (hOuter n (mapOuter n r) _ (hMap n r D hD)) ?_
  exact Finset.sum_le_sum fun j hj =>
    hRounds n r j (Finset.mem_range.mp hj) D hD

/-- Constant-per-round specialization of `compose_indistinguishableWithin_hybrid`, accumulating an
additive concrete hybrid overhead `sc₁.oracleRounds * εSub n r`. -/
theorem compose_indistinguishableWithin_hybrid_const {OuterRes CompRes : Type*}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (J : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out J)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (x : (i : Fin m) → In i)
    {WithinOuter : ℕ → OuterRes →
      (((i : I) → PartyView In Coins₁ sc₁ i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {WithinComp : ℕ → CompRes →
      (((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
        (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {εOuter : ℕ → OuterRes → ℝ≥0} {εSub : ℕ → CompRes → ℝ≥0}
    (mapOuter : ℕ → CompRes → OuterRes)
    (hOuter : Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I (S₁ I) x D)
      (fun D _ => semiHonestRealGame P W₁ I x D) WithinOuter εOuter)
    (hMap : ∀ n r D, WithinComp n r D →
      WithinOuter n (mapOuter n r) (composeDistinguisher P S₂ I x D))
    (hRounds : ∀ n r j, j < sc₁.oracleRounds → ∀ D, WithinComp n r D →
      Game.advantage
        ((composeRoundEnv P W₁ W₂ Sub S₂ I x D j).bind
          (Composition.roundGame fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S₂ op J) q)))
        ((composeRoundEnv P W₁ W₂ Sub S₂ I x D j).bind
          (Composition.roundGame fun op J q => (Sub op).realJoint W₂ J q)) ≤ εSub n r) :
    Game.IndistinguishableWithin
      (fun D _ => semiHonestIdealGame f I (composeSim P (S₁ I) S₂) x D)
      (fun D _ => semiHonestRealGame (P.compose Sub) W₂ I x D)
      WithinComp
      (fun n r => εOuter n (mapOuter n r) + sc₁.oracleRounds * εSub n r) := by
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    compose_indistinguishableWithin_hybrid P W₁ W₂ f I S₁ Sub S₂ x mapOuter hOuter hMap hRounds

/-- **Setup-averaged concrete `Game.IndistinguishableWithin` composition** lifting
`advantage_bind_compose_le_add_sum_roundGame`: when an `n`-indexed common outer stage `p n` picks
parameters `a : α` with at most `N n` oracle rounds, outer and per-round concrete advantages compose
additively under explicit resource bounds. -/
theorem bind_compose_indistinguishableWithin_hybrid {α : Type} {m : α → ℕ}
    {spec₁ spec₂ : α → MultiOracleSpec}
    {sc₁ : (a : α) → Schedule (m a) (spec₁ a)}
    {sc₂ : (a : α) → (op : (spec₁ a).Op) → Schedule ((spec₁ a).arity op) (spec₂ a)}
    {In Coins₁ Out : (a : α) → Fin (m a) → Type}
    {Coins₂ : (a : α) → (op : (spec₁ a).Op) → Fin ((spec₁ a).arity op) → Type}
    {Dist Resource : Type*}
    (p : ℕ → PMF (Bool ⊕ α))
    (P : (a : α) → Protocol (m a) (spec₁ a) (sc₁ a) (In a) (Coins₁ a) (Out a))
    (W₁ : (a : α) → MultiOracleWorld (spec₁ a)) (W₂ : (a : α) → MultiOracleWorld (spec₂ a))
    (f : (a : α) → Functionality (m a) (In a) (Out a))
    (S₁ : (a : α) → (I : Finset (Fin (m a))) →
      CoalitionSimulator (sc₁ a) (In a) (Coins₁ a) (Out a) I)
    (Sub : (a : α) → (op : (spec₁ a).Op) →
      Protocol ((spec₁ a).arity op) (spec₂ a) (sc₂ a op) ((spec₁ a).Query op) (Coins₂ a op)
        ((spec₁ a).Answer op))
    (S₂ : (a : α) → (op : (spec₁ a).Op) → (J : Finset (Fin ((spec₁ a).arity op))) →
      CoalitionSimulator (sc₂ a op) ((spec₁ a).Query op) (Coins₂ a op) ((spec₁ a).Answer op) J)
    (I : (a : α) → Finset (Fin (m a))) (x : (a : α) → (i : Fin (m a)) → In a i)
    (evalD : Dist → (a : α) → ((i : I a) → PartyView (In a)
        (Schedule.ComposedCoins (Coins₂ a) (Coins₁ a) (sc₁ a))
        (Schedule.compose (sc₂ a) (sc₁ a)) i) × ((i : Fin (m a)) → Out a i) → ProbComp Bool)
    (N : ℕ → ℕ) (hN : ∀ n a, (sc₁ a).oracleRounds ≤ N n)
    (Within : ℕ → Resource → Dist → Prop)
    (εOuter : ℕ → Resource → ℝ≥0) (εRound : ℕ → Resource → ℕ → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin
      (fun D n => (p n).bind (Sum.elim PMF.pure fun a =>
        (ProbComp.eval (idealJoint (f a) (I a) (S₁ a (I a)) (x a))).bind fun r =>
          ProbComp.eval (composeDistinguisher (P a) (S₂ a) (I a) (x a) (evalD D a) r)))
      (fun D n => (p n).bind (Sum.elim PMF.pure fun a =>
        ((P a).realJoint (W₁ a) (I a) (x a)).bind fun r =>
          ProbComp.eval (composeDistinguisher (P a) (S₂ a) (I a) (x a) (evalD D a) r)))
      Within εOuter)
    (hRounds : ∀ n r j, j < N n → ∀ D, Within n r D →
      Game.advantage
        ((p n).bind (Sum.elim PMF.pure fun a =>
          (composeRoundEnv (P a) (W₁ a) (W₂ a) (Sub a) (S₂ a) (I a) (x a) (evalD D a) j).bind
            (Composition.roundGame fun op J q =>
              ProbComp.eval (idealJoint (W₁ a op) J (S₂ a op J) q))))
        ((p n).bind (Sum.elim PMF.pure fun a =>
          (composeRoundEnv (P a) (W₁ a) (W₂ a) (Sub a) (S₂ a) (I a) (x a) (evalD D a) j).bind
            (Composition.roundGame fun op J q => (Sub a op).realJoint (W₂ a) J q))) ≤
        εRound n r j) :
    Game.IndistinguishableWithin
      (fun D n => (p n).bind (Sum.elim PMF.pure fun a =>
        (ProbComp.eval (idealJoint (f a) (I a) (composeSim (P a) (S₁ a (I a)) (S₂ a))
          (x a))).bind fun r => ProbComp.eval (evalD D a r)))
      (fun D n => (p n).bind (Sum.elim PMF.pure fun a =>
        ((P a).compose (Sub a)).realJoint (W₂ a) (I a) (x a) |>.bind fun r =>
          ProbComp.eval (evalD D a r)))
      Within (fun n r => εOuter n r + ∑ j ∈ Finset.range (N n), εRound n r j) := by
  intro n r D hD
  refine (advantage_bind_compose_le_add_sum_roundGame (p n) P W₁ W₂ f S₁ Sub S₂ I x
    (evalD D) (N n) (hN n)).trans ?_
  exact add_le_add (hOuter n r D hD)
    (Finset.sum_le_sum fun j hj => hRounds n r j (Finset.mem_range.mp hj) D hD)

end Composition

end Cslib.Crypto.Protocols.MPC
