/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Security Bounds and Key-Leakage Breaks for `fke`

This module provides **original library characterizations** (no cited theorem) over
`Game.SuccWithin` and `Game.IndistinguishableWithin` for the ideal two-party key exchange
functionality `fke` (`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyExchange.lean`, authored by
Karn Seth), in the **statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`):

1. **Key agreement & domain validity (`keAgreeGame`, `fkeAgree_succWithin`):** passive monitoring
   of `fke keyGen dom` (`fkeAgree`) shows that for every static corruption set `C ⊆ Fin 2`, every
   `ExecAdversary`, and every environment, no two delivered party outputs ever disagree and in
   corrupted mode (`C.Nonempty`) no delivered key ever violates `dom κ` (`Game.SuccWithin` error `0`
   over arbitrary `{Resource : Type*}` and `Within`).
2. **Honest-key challenge secrecy (`keChallengeGame`, `fkeChallenge_indistinguishableWithin`):**
   wrapping party outputs of `fke keyGen dom` to `Option Unit` (`keHiddenFunctionality`, matching
   `faeChallenge` in `AuthenticatedEncryptionConcrete.lean`; without masking party outputs, calling
   `.deliver 0` and querying party `0` reads the real key off `fke`'s party port) exposes all
   `KeState` transitions, `req0`/`req1` flags, delivery notifications, and `KeBackdoor` queries
   while making the sampled honest key completely invisible to `A` and `Z` at `C = ∅`. Real-key
   (`true`) and fresh-key (`false`) executions coincide identically, yielding
   `Game.IndistinguishableWithin` error `0` over arbitrary `A`, `{Resource : Type*}`, and `Within`.
3. **Concrete key-guessing bound (`keGuessGame`, `fkeChallenge_guess_succWithin`):** at `C = ∅`,
   whenever `∀ k, (keyGen κ).eval k ≤ ε κ` (for instance `(2 ^ κ)⁻¹` for uniform `κ`-bit keys),
   no adversary `A` and environment `Z` running against
   `keHiddenFunctionality keyGen (KeState.backdoor dom)` guesses the sampled key with probability
   exceeding `ε κ` (`Game.SuccWithin` over arbitrary `{Resource : Type*}` and `Within`).
4. **Sharpness & key-leakage separations:**
   - **Leaky backdoor (`keLeakyBackdoor`):** modifying only `.status` to expose `s.key` gives
     explicit `1`-query attacks `keLeakyGuessAttack` (`Game.succProbability = 1`, refuting `< 1`
     via `Game.SuccWithin.not_of_lt`) and `keLeakyChallengeAttack`
     (`Game.advantage = 1 - Pr[kReal = kFresh]`, refuting tighter bounds via
     `Game.IndistinguishableWithin.not_of_lt`).
   - **Tight constant guess (`keConstGuessAttack`):** a `1`-query constant guesser against
     `keHiddenFunctionality keyGen (KeState.backdoor dom)` achieves exact
     `Game.succProbability = ((keyGen κ).eval k₀).toNNReal`, matching
     `fkeChallenge_guess_succWithin` tightly (combinable with `Game.SuccWithin.not_of_lt`).
5. **Key-sampler closeness (`fke_closeTo_indistinguishableWithin`):** replacing the key sampler of
   `fke` by one whose key law is `ε κ`-close changes every execution by at most `ε κ`, for every
   adversary, corruption set, `{Resource : Type*}`, and `Within`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.KeAgreeState`,
  `Cslib.Crypto.Protocols.UC.KeAgreeState.input`,
  `Cslib.Crypto.Protocols.UC.KeAgreeState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fkeAgree`,
  `Cslib.Crypto.Protocols.UC.KeExecInstance`,
  `Cslib.Crypto.Protocols.UC.keAgreeGame`: passive agreement/domain-validity monitor for `fke`.
* `Cslib.Crypto.Protocols.UC.keHiddenFunctionality`,
  `Cslib.Crypto.Protocols.UC.keLeakyBackdoor`,
  `Cslib.Crypto.Protocols.UC.keChallengeGame`,
  `Cslib.Crypto.Protocols.UC.keGuessGame`: key-hidden and leaky `fke` challenge and guessing games.
* `Cslib.Crypto.Protocols.UC.keLeakyGuessAttack`,
  `Cslib.Crypto.Protocols.UC.keLeakyChallengeAttack`,
  `Cslib.Crypto.Protocols.UC.keConstGuessAttack`: explicit `1`-query sharpness witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.keAgreeGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fkeAgree_succWithin`: unconditional `0`-error agreement and domain
  validity across all corruption sets `C ⊆ Fin 2` and arbitrary `{Resource : Type*}` / `Within`.
* `Cslib.Crypto.Protocols.UC.keChallengeGame_eq`,
  `Cslib.Crypto.Protocols.UC.fkeChallenge_indistinguishableWithin`: unconditional `0`-error
  real-vs-fresh key challenge secrecy at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.succProbability_keGuessGame_le`,
  `Cslib.Crypto.Protocols.UC.fkeChallenge_guess_succWithin`: concrete `ε κ` key-guessing bound at
  `C = ∅` over arbitrary `A`, `{Resource : Type*}`, and `Within`.
* `Cslib.Crypto.Protocols.UC.keLeakyGuessAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_keLeakyGuessAttack_eq_one`,
  `Cslib.Crypto.Protocols.UC.keLeakyChallengeAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_keLeakyChallengeAttack_eq`,
  `Cslib.Crypto.Protocols.UC.keConstGuessAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_keConstGuessAttack_eq`: `1`-query bounds and exact
  attack probabilities for `Game.SuccWithin.not_of_lt` / `Game.IndistinguishableWithin.not_of_lt`.
* `Cslib.Crypto.Protocols.UC.fke_closeTo_indistinguishableWithin`: statistical closeness of key
  samplers transfers to `Game.IndistinguishableWithin` for `fke` against every adversary.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: background motivation for the ideal key-exchange functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions (all concrete bounds and breaks below are original to this library).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Key agreement and corrupted-mode domain validity (`fkeAgree`, `keAgreeGame`) -/

/-- State of `fkeAgree`: the underlying `KeState`, the first key ever delivered on a party port
(`firstKey`), and a sticky fault flag raised on output disagreement or invalid corrupted domain. -/
structure KeAgreeState : Type where
  /-- The underlying key-exchange state of `fke`. -/
  ke : KeState
  /-- First key delivered on any party port, if one has been delivered. -/
  firstKey : Option (List Bool) := none
  /-- Raised iff two delivered keys disagree or a corrupted-mode delivered key fails `dom κ`. -/
  bad : Bool := false
  deriving DecidableEq, Repr

/-- Monitored party-port transition of `fkeAgree`: produces the exact same output as
`KeState.input` while raising `bad` if a delivered key violates agreement or corrupted `dom`. -/
@[expose] def KeAgreeState.input (dom : ℕ → List Bool → Bool) (i : Fin 2) (s : KeAgreeState) :
    Option (List Bool) × KeAgreeState :=
  let p := KeState.input i s.ke
  let mismatch := match p.1, s.firstKey with
    | some k, some k₀ => decide (k ≠ k₀)
    | _, _ => false
  let badDom := match p.1 with
    | some k => s.ke.external && !dom s.ke.secParam k
    | none => false
  (p.1, { ke := p.2, firstKey := s.firstKey <|> p.1, bad := s.bad || mismatch || badDom })

/-- Monitored backdoor transition of `fkeAgree`: runs `KeState.backdoor` verbatim on `s.ke`. -/
@[expose] def KeAgreeState.backdoor (dom : ℕ → List Bool → Bool) (q : KeBackdoor)
    (s : KeAgreeState) : (Bool × Bool) × KeAgreeState :=
  let p := KeState.backdoor dom q s.ke
  (p.1, { s with ke := p.2 })

/-- Passively instrumented `fke` sharing `fke`'s initial distribution, party outputs, and backdoor
replies while tracking agreement and corrupted-mode domain validity in `KeAgreeState`. -/
@[expose] def fkeAgree (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 Unit (List Bool) KeBackdoor (Bool × Bool) where
  State := KeAgreeState
  init κ C := (fun ke => ({ ke } : KeAgreeState)) <$> (fke keyGen dom).init κ C
  onInput i _ s := pure (KeAgreeState.input dom i s)
  onBackdoor q s := pure (KeAgreeState.backdoor dom q s)

/-- Execution instance bundling an adversary `adv`, environment body `env`, and auxiliary input
`aux` against `fkeAgree`. -/
structure KeExecInstance (AdvQ AdvR : Type) : Type 1 where
  /-- Protocol adversary interacting with `fkeAgree` via the routed network port. -/
  adv : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR
  /-- Environment driving party ports and adversary ports. -/
  env : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit (List Bool) AdvQ AdvR) Unit
  /-- Auxiliary input string supplied to `env`. -/
  aux : List Bool

/-- Concrete key-agreement and domain-validity game for `fkeAgree`: outputs `true` iff two
delivered party outputs disagree or a corrupted-mode delivered key fails `dom κ`. -/
@[expose] noncomputable def keAgreeGame (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) {AdvQ AdvR : Type}
    (cfg : KeExecInstance AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let sP₀ ← (fkeAgree keyGen dom).init κ C
    let sA₀ ← (liftAdversary (cfg.adv κ C)).init
    let (_, _, sP) ← Machine.closeProgram
      ((execMachine (fkeAgree keyGen dom).toProtocol cfg.adv κ C).runFrom
        (cfg.env κ cfg.aux) (sA₀, sP₀))
    pure sP.bad

private def KeAgreeInv (dom : ℕ → List Bool → Bool) (κ : ℕ) (s : KeAgreeState) : Prop :=
  s.ke.secParam = κ ∧ s.bad = false ∧
    (∀ k, s.ke.external = true → s.ke.key = some k → dom κ k = true) ∧
    (∀ k, s.firstKey = some k → s.ke.key = some k)

private theorem keAgreeInv_input (dom : ℕ → List Bool → Bool) (κ : ℕ) (i : Fin 2)
    {s : KeAgreeState} (hs : KeAgreeInv dom κ s) :
    KeAgreeInv dom κ (KeAgreeState.input dom i s).2 := by
  obtain ⟨⟨sec, ext, k?, r0, r1, o0, o1⟩, fk, bad⟩ := s
  obtain ⟨rfl, rfl, hdom, hfk⟩ := hs
  cases k? with
  | none =>
    fin_cases i <;> cases o0 <;> cases o1 <;> simp_all [KeAgreeState.input, KeState.input,
      KeState.setReq, KeState.out, KeAgreeInv]
  | some k =>
    have hfk' : fk = none ∨ fk = some k := by
      cases fk with
      | none => exact Or.inl rfl
      | some k₀ => exact Or.inr (congrArg some (Option.some.inj (hfk k₀ rfl)).symm)
    rcases hfk' with rfl | rfl <;> fin_cases i <;> cases o0 <;> cases o1 <;>
      cases ext <;> simp_all [KeAgreeState.input, KeState.input, KeState.setReq, KeState.out,
        KeAgreeInv]

private theorem keAgreeInv_backdoor (dom : ℕ → List Bool → Bool) (κ : ℕ) (q : KeBackdoor)
    {s : KeAgreeState} (hs : KeAgreeInv dom κ s) :
    KeAgreeInv dom κ (KeAgreeState.backdoor dom q s).2 := by
  obtain ⟨⟨sec, ext, k?, r0, r1, o0, o1⟩, fk, bad⟩ := s
  obtain ⟨rfl, rfl, hdom, hfk⟩ := hs
  cases q with
  | status => exact ⟨rfl, rfl, hdom, hfk⟩
  | deliver i =>
    cases k? <;> fin_cases i <;>
      simp_all [KeAgreeState.backdoor, KeState.backdoor, KeState.setOut, KeAgreeInv]
  | setKey k =>
    cases k? <;> cases ext <;> by_cases hd : dom sec k = true <;>
      simp_all [KeAgreeState.backdoor, KeState.backdoor, KeAgreeInv]

/-- For every `keyGen`, `dom`, corruption set `C`, adversary, and environment, `keAgreeGame`
evaluates to `PMF.pure false`. -/
theorem keAgreeGame_eq_pure_false (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) {AdvQ AdvR : Type}
    (cfg : KeExecInstance AdvQ AdvR) (κ : ℕ) :
    keAgreeGame keyGen dom C cfg κ = PMF.pure false := by
  have hrun : ∀ (sP₀ : KeAgreeState), KeAgreeInv dom κ sP₀ →
      ∀ sA₀ (res : Unit × (execMachine (fkeAgree keyGen dom).toProtocol cfg.adv κ C).State),
        res ∈ (Machine.closeEval
          ((execMachine (fkeAgree keyGen dom).toProtocol cfg.adv κ C).runFrom
            (cfg.env κ cfg.aux) (sA₀, sP₀))).support →
        res.2.2.bad = false := by
    intro sP₀ hsP₀ sA₀ res hres
    refine (execMachine_invariant_of_mem_support_runFrom (fkeAgree keyGen dom).toProtocol cfg.adv
      κ C (fun a b => KeAgreeInv dom κ a → KeAgreeInv dom κ b) (fun _ h => h)
      (fun h₁ h₂ h => h₂ (h₁ h))
      (fun q₀ s₀ r₀ hr₀ => ?_) (cfg.env κ cfg.aux) (sA₀, sP₀) hres hsP₀).2.1
    rcases q₀ with ⟨i, ⟨⟩⟩ | q <;>
      simp only [fkeAgree, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        Machine.closeEval_pure] at hr₀ <;>
      erw [PMF.mem_support_pure_iff] at hr₀ <;> cases hr₀
    · exact fun h => keAgreeInv_input dom κ i h
    · exact fun h => keAgreeInv_backdoor dom κ q h
  have hinit : ∀ (sP₀ : KeAgreeState),
      sP₀ ∈ ((fkeAgree keyGen dom).init κ C).eval.support → KeAgreeInv dom κ sP₀ := by
    intro sP₀ hsP₀
    dsimp only [fkeAgree, fke] at hsP₀
    rw [ProbComp.eval_map] at hsP₀
    erw [PMF.mem_support_map_iff] at hsP₀
    obtain ⟨ke, hke, rfl⟩ := hsP₀
    by_cases hC : C = ∅
    · simp only [hC, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hke
      obtain ⟨k, _, rfl⟩ := hke
      exact ⟨rfl, rfl, by simp, by simp⟩
    · simp only [hC, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hke
      subst hke
      exact ⟨rfl, rfl, by simp, by simp⟩
  uc_norm [keAgreeGame]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun sP₀ hsP₀ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun sA₀ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres =>
      congrArg PMF.pure (hrun sP₀ (hinit sP₀ hsP₀) sA₀ res hres)

/-- **Concrete `0`-error key agreement and corrupted-mode domain validity (`fkeAgree`).** Holds for
every corruption set `C ⊆ Fin 2` and every `{Resource : Type*}` / `Within` predicate. -/
theorem fkeAgree_succWithin {Resource : Type*} (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) {AdvQ AdvR : Type}
    (Within : ℕ → Resource → KeExecInstance AdvQ AdvR → Prop) :
    Game.SuccWithin (keAgreeGame keyGen dom C) Within (fun _ _ => 0) :=
  fun κ _ cfg _ => by simp [keAgreeGame_eq_pure_false, Game.succProbability]

/-! ### Honest-key challenge secrecy and concrete guessing bounds (`C = ∅`) -/

/-- Key-hidden `fke` skeleton sharing `fke`'s initial state while masking party outputs (`List Bool`
to `Unit`) and allowing parameterized backdoor behavior `onBack`. -/
@[expose] def keHiddenFunctionality {BackR : Type} (keyGen : ℕ → ProbComp (List Bool))
    (onBack : KeBackdoor → KeState → BackR × KeState) :
    IdealFunctionality 2 Unit Unit KeBackdoor BackR where
  State := KeState
  init κ C := (fke keyGen (fun _ _ => false)).init κ C
  onInput i _ s := let p := KeState.input i s; pure (p.1.map fun _ => (), p.2)
  onBackdoor q s := pure (onBack q s)

/-- Leaky backdoor returning `s.key` on `.status` while preserving `KeState.backdoor` flags. -/
@[expose] def keLeakyBackdoor (dom : ℕ → List Bool → Bool) (q : KeBackdoor) (s : KeState) :
    (Option (List Bool) × (Bool × Bool)) × KeState :=
  let p := KeState.backdoor dom q s
  ((match q with | .status => s.key | _ => none, p.1), p.2)

/-- Real-vs-fresh key challenge game at `C = ∅`: draws `kReal` (stored in `fke`) and independent
`kFresh` from `keyGen κ`, and hands `if realKey then kReal else kFresh` to `Z`. -/
@[expose] noncomputable def keChallengeGame {BackR AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool))
    (onBack : KeBackdoor → KeState → BackR × KeState) (realKey : Bool)
    (A : ExecAdversary 2 Unit Unit KeBackdoor BackR AdvQ AdvR) (z : List Bool)
    (Z : ℕ → List Bool → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) Bool)
    (κ : ℕ) : Game :=
  ProbComp.eval do
    let kReal ← keyGen κ
    let kFresh ← keyGen κ
    let sA₀ ← (liftAdversary (A κ ∅)).init
    Machine.closeProgram (Prod.fst <$>
      (execMachine (keHiddenFunctionality keyGen onBack).toProtocol A κ ∅).runFrom
        (Z κ z (if realKey then kReal else kFresh))
        (sA₀, { secParam := κ, external := false, key := some kReal }))

/-- Key-guessing game at `C = ∅`: draws `kReal` in `fke`, runs `A` and `Z`, and checks whether `Z`'s
output matches the key stored in the functionality's final state. -/
@[expose] noncomputable def keGuessGame {BackR AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool))
    (onBack : KeBackdoor → KeState → BackR × KeState)
    (A : ExecAdversary 2 Unit Unit KeBackdoor BackR AdvQ AdvR) (z : List Bool)
    (Z : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) (List Bool))
    (κ : ℕ) : Game :=
  ProbComp.eval do
    let kReal ← keyGen κ
    let sA₀ ← (liftAdversary (A κ ∅)).init
    let (g, _, sP) ← Machine.closeProgram
      ((execMachine (keHiddenFunctionality keyGen onBack).toProtocol A κ ∅).runFrom
        (Z κ z) (sA₀, { secParam := κ, external := false, key := some kReal }))
    pure (decide (sP.key = some g))

private def KeKeyIndep (s₁ s₂ : KeState) : Prop :=
  s₁.secParam = s₂.secParam ∧ s₁.external = false ∧ s₂.external = false ∧
    s₁.key.isSome = true ∧ s₂.key.isSome = true ∧ s₁.req0 = s₂.req0 ∧
    s₁.req1 = s₂.req1 ∧ s₁.out0 = s₂.out0 ∧ s₁.out1 = s₂.out1

private theorem keKeyIndep_input (i : Fin 2) {s₁ s₂ : KeState} (h : KeKeyIndep s₁ s₂) :
    (KeState.input i s₁).1.map (fun _ => ()) = (KeState.input i s₂).1.map (fun _ => ()) ∧
      KeKeyIndep (KeState.input i s₁).2 (KeState.input i s₂).2 := by
  obtain ⟨sec₁, ext₁, k₁, r0₁, r1₁, o0₁, o1₁⟩ := s₁
  obtain ⟨sec₂, ext₂, k₂, r0₂, r1₂, o0₂, o1₂⟩ := s₂
  obtain ⟨rfl, rfl, rfl, hk₁, hk₂, rfl, rfl, rfl, rfl⟩ := h
  rcases Option.isSome_iff_exists.mp hk₁ with ⟨k₁, rfl⟩
  rcases Option.isSome_iff_exists.mp hk₂ with ⟨k₂, rfl⟩
  fin_cases i <;> cases o0₁ <;> cases o1₁ <;>
    simp_all [KeState.input, KeState.setReq, KeState.out, KeKeyIndep]

private theorem keKeyIndep_backdoor (dom : ℕ → List Bool → Bool) (q : KeBackdoor)
    {s₁ s₂ : KeState} (h : KeKeyIndep s₁ s₂) :
    (KeState.backdoor dom q s₁).1 = (KeState.backdoor dom q s₂).1 ∧
      KeKeyIndep (KeState.backdoor dom q s₁).2 (KeState.backdoor dom q s₂).2 := by
  obtain ⟨sec₁, ext₁, k₁, r0₁, r1₁, o0₁, o1₁⟩ := s₁
  obtain ⟨sec₂, ext₂, k₂, r0₂, r1₂, o0₂, o1₂⟩ := s₂
  obtain ⟨rfl, rfl, rfl, hk₁, hk₂, rfl, rfl, rfl, rfl⟩ := h
  rcases Option.isSome_iff_exists.mp hk₁ with ⟨k₁, rfl⟩
  rcases Option.isSome_iff_exists.mp hk₂ with ⟨k₂, rfl⟩
  cases q with
  | status => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | deliver i =>
    fin_cases i <;> simp_all [KeState.backdoor, KeState.setOut, KeKeyIndep]
  | setKey k => simp_all [KeState.backdoor, KeKeyIndep]

private theorem corruptRouter_keHidden_runFrom_intertwine {α β : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 Unit Unit (RoutedNetQ 2 Unit KeBackdoor)
      (RoutedNetR Unit (Bool × Bool))) α)
    (s₁ s₂ : KeState) (h : KeKeyIndep s₁ s₂)
    (f g : α × KeState → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a a₁ a₂, KeKeyIndep a₁ a₂ → f (a, a₁) = g (a, a₂)) :
    ((corruptRouter ∅ ((keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol κ
        ∅)).runFrom prog s₁ >>= f) =
      ((corruptRouter ∅ ((keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol κ
          ∅)).runFrom prog s₂ >>= g) := by
  refine Machine.runFrom_intertwine
    (corruptRouter ∅ ((keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol κ ∅))
    (corruptRouter ∅ ((keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol κ ∅))
    (fun _ => True)
    KeKeyIndep prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s₁ s₂ h f g hfg fun q a₁ a₂ k₁ k₂ _ ha hk => ?_
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | bq⟩
  · have hr₁ := keKeyIndep_input i ha
    rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
    uc_norm [keHiddenFunctionality, IdealFunctionality.toProtocol, StateT.run]
    exact hr₁.1 ▸ hk _ _ _ hr₁.2
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
    uc_norm
    exact hk (Sum.inl none) a₁ a₂ ha
  · have hb := keKeyIndep_backdoor dom bq ha
    uc_norm [corruptRouter_handle_inr_inr]
    uc_norm [keHiddenFunctionality, IdealFunctionality.toProtocol, StateT.run]
    exact hb.1 ▸ hk _ _ _ hb.2

private theorem execMachine_keHidden_runFrom_eq {AdvQ AdvR α : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 Unit Unit KeBackdoor (Bool × Bool) AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α)
    (sA₀ : (liftAdversary (A κ ∅)).State) (k₁ k₂ : List Bool) :
    (Prod.fst <$> (execMachine (keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol A
        κ ∅).runFrom prog (sA₀, { secParam := κ, external := false, key := some k₁ })) =
      (Prod.fst <$> (execMachine (keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol A
        κ ∅).runFrom prog (sA₀, { secParam := κ, external := false, key := some k₂ })) := by
  dsimp only [execMachine]
  erw [Machine.runFrom_comp, Machine.runFrom_comp, Functor.map_map, Functor.map_map,
    ← bind_pure_comp, ← bind_pure_comp]
  exact corruptRouter_keHidden_runFrom_intertwine keyGen dom κ
    ((liftAdversary (A κ ∅)).runFrom prog sA₀)
    { secParam := κ, external := false, key := some k₁ }
    { secParam := κ, external := false, key := some k₂ }
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun x => pure x.1.1) (fun x => pure x.1.1) (fun _ _ _ _ => rfl)

/-- When `C = ∅`, real-key (`true`) and fresh-key (`false`) executions of `keChallengeGame` have
identical distributions for every adversary `A` and environment `Z`. -/
theorem keChallengeGame_eq (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 Unit Unit KeBackdoor (Bool × Bool) AdvQ AdvR)
    (z : List Bool)
    (Z : ℕ → List Bool → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) Bool)
    (κ : ℕ) :
    keChallengeGame keyGen (KeState.backdoor dom) false A z Z κ =
      keChallengeGame keyGen (KeState.backdoor dom) true A z Z κ := by
  let fixed (kChal : List Bool) : PMF Bool :=
    ((liftAdversary (A κ ∅)).init).eval.bind fun sA₀ =>
      Machine.closeEval (Prod.fst <$>
        (execMachine (keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol A
          κ ∅).runFrom
          (Z κ z kChal) (sA₀, { secParam := κ, external := false, key := some [] }))
  have hstep : ∀ kReal kChal : List Bool,
      (((liftAdversary (A κ ∅)).init).eval.bind fun sA₀ =>
        ProbComp.eval (Machine.closeProgram (Prod.fst <$>
          (execMachine (keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol A
            κ ∅).runFrom (Z κ z kChal)
            (sA₀, { secParam := κ, external := false, key := some kReal })))) = fixed kChal := by
    intro kReal kChal
    refine congrArg _ (funext fun sA₀ => ?_)
    exact congrArg Machine.closeEval
      (execMachine_keHidden_runFrom_eq keyGen dom A κ (Z κ z kChal) sA₀ kReal [])
  have hreal : keChallengeGame keyGen (KeState.backdoor dom) true A z Z κ =
      (keyGen κ).eval.bind fixed := by
    simp only [keChallengeGame, ↓reduceIte, ProbComp.eval_bind, hstep, PMF.bind_const]
  have hfresh : keChallengeGame keyGen (KeState.backdoor dom) false A z Z κ =
      (keyGen κ).eval.bind fixed := by
    simp only [keChallengeGame, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, hstep,
      PMF.bind_const]
  exact hfresh.trans hreal.symm

/-- **Concrete `0`-error honest-key challenge secrecy (`keChallengeGame`).** Holds at `C = ∅` for
every adversary `A`, every `{Resource : Type*}`, and every resource predicate `Within`. -/
theorem fkeChallenge_indistinguishableWithin {Resource : Type*}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 Unit Unit KeBackdoor (Bool × Bool) AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) Bool) → Prop) :
    Game.IndistinguishableWithin
      (keChallengeGame keyGen (KeState.backdoor dom) false A z)
      (keChallengeGame keyGen (KeState.backdoor dom) true A z)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [keChallengeGame_eq keyGen dom A z Z κ, Game.advantage_self]

private theorem execMachine_keHidden_key_preserved {BackR AdvQ AdvR α : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (onBack : KeBackdoor → KeState → BackR × KeState)
    (A : ExecAdversary 2 Unit Unit KeBackdoor BackR AdvQ AdvR)
    (hback : ∀ q (s : KeState),
      s.external = false → (onBack q s).2.external = false ∧ (onBack q s).2.key = s.key)
    (κ : ℕ) (prog : ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) α)
    (sA₀ : (liftAdversary (A κ ∅)).State) (k₀ : List Bool)
    {res : α × (execMachine (keHiddenFunctionality keyGen onBack).toProtocol A κ ∅).State}
    (hres : res ∈ (Machine.closeEval
      ((execMachine (keHiddenFunctionality keyGen onBack).toProtocol A κ ∅).runFrom
        prog (sA₀, { secParam := κ, external := false, key := some k₀ }))).support) :
    res.2.2.key = some k₀ := by
  have h := execMachine_invariant_of_mem_support_runFrom
    (keHiddenFunctionality keyGen onBack).toProtocol A κ ∅
    (fun (a b : KeState) => a.external = false → b.external = false ∧ b.key = a.key)
    (fun _ ha => ⟨ha, rfl⟩)
    (fun h₁ h₂ ha => ⟨(h₂ (h₁ ha).1).1, (h₂ (h₁ ha).1).2.trans (h₁ ha).2⟩)
    (fun q₀ s₀ r₀ hr₀ => ?_) prog (sA₀, { secParam := κ, external := false, key := some k₀ })
    hres rfl
  · exact h.2
  · rcases q₀ with ⟨i, ⟨⟩⟩ | bq <;>
      simp only [keHiddenFunctionality, IdealFunctionality.toProtocol, StateT.run,
        ProbOracleComp.sample_pure, Machine.closeEval_pure] at hr₀ <;>
      erw [PMF.mem_support_pure_iff] at hr₀
    · rcases hr₀ with rfl
      intro hs
      by_cases h0 : i = 0 <;> simp [KeState.input, KeState.setReq, h0, hs]
    · rcases hr₀ with rfl
      exact fun hs => hback bq s₀ hs

private theorem keState_backdoor_honest_preserves (dom : ℕ → List Bool → Bool)
    (q : KeBackdoor) (s : KeState) (hs : s.external = false) :
    (KeState.backdoor dom q s).2.external = false ∧ (KeState.backdoor dom q s).2.key = s.key := by
  cases q with
  | status => exact ⟨hs, rfl⟩
  | deliver i =>
    cases hk : s.key <;> fin_cases i <;> simp [KeState.backdoor, KeState.setOut, hk, hs]
  | setKey k => simp [KeState.backdoor, hs]

private theorem keGuessGame_eq_bind {AdvQ AdvR : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 Unit Unit KeBackdoor (Bool × Bool) AdvQ AdvR) (z : List Bool)
    (Z : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) (List Bool))
    (κ : ℕ) :
    keGuessGame keyGen (KeState.backdoor dom) A z Z κ =
      (keyGen κ).eval.bind fun kReal =>
        (((liftAdversary (A κ ∅)).init).eval.bind fun sA₀ =>
          Machine.closeEval (Prod.fst <$>
            (execMachine (keHiddenFunctionality keyGen (KeState.backdoor dom)).toProtocol A
              κ ∅).runFrom (Z κ z) (sA₀, { secParam := κ, external := false, key := some [] }))).map
          fun g => decide (some kReal = some g) := by
  simp only [keGuessGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun kReal => ?_)
  rw [PMF.map_bind]
  refine congrArg _ (funext fun sA₀ => ?_)
  rw [← execMachine_keHidden_runFrom_eq keyGen dom A κ (Z κ z) sA₀ kReal []]
  uc_norm [PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun res hres => ?_
  have hk := execMachine_keHidden_key_preserved keyGen (KeState.backdoor dom) A
    (keState_backdoor_honest_preserves dom) κ (Z κ z) sA₀ kReal hres
  rcases res with ⟨g, _, sP⟩
  dsimp only at hk
  uc_norm [hk]

/-- Guessing probability upper bound in `keGuessGame`: whenever `∀ k, (keyGen κ).eval k ≤ ε`,
no adversary `A` and environment `Z` succeeds with probability above `ε`. -/
theorem succProbability_keGuessGame_le (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 Unit Unit KeBackdoor (Bool × Bool) AdvQ AdvR) (z : List Bool)
    (Z : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) (List Bool))
    (κ : ℕ) {ε : ℝ≥0} (hε : ∀ k, (keyGen κ).eval k ≤ ε) :
    Game.succProbability (keGuessGame keyGen (KeState.backdoor dom) A z Z κ) ≤ ε := by
  rw [Game.succProbability, keGuessGame_eq_bind]
  set μ : PMF (List Bool) := ((liftAdversary (A κ ∅)).init).eval.bind fun sA₀ =>
    Machine.closeEval (Prod.fst <$> (execMachine (keHiddenFunctionality keyGen
      (KeState.backdoor dom)).toProtocol A κ ∅).runFrom
      (Z κ z) (sA₀, { secParam := κ, external := false, key := some [] }))
  refine ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans ?_)
  dsimp only [PMF.map]
  rw [PMF.bind_comm, PMF.bind_apply]
  simp only [Function.comp_apply, Option.some.injEq,
    Probability.PMF.bind_pure_decide_eq_apply_true']
  exact Probability.PMF.tsum_mul_le_of_forall_le μ hε

/-- **Concrete key-guessing bound at `C = ∅`.** Whenever `∀ k, (keyGen κ).eval k ≤ ε κ`, every
adversary `A` and environment `Z` succeeds in `keGuessGame` with probability at most `ε κ`, over
arbitrary `{Resource : Type*}` and `Within`. -/
theorem fkeChallenge_guess_succWithin {Resource : Type*}
    (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 Unit Unit KeBackdoor (Bool × Bool) AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec 2 Unit Unit AdvQ AdvR) (List Bool)) → Prop)
    (ε : ℕ → ℝ≥0) (hε : ∀ κ k, (keyGen κ).eval k ≤ ε κ) :
    Game.SuccWithin (keGuessGame keyGen (KeState.backdoor dom) A z) Within (fun κ _ => ε κ) :=
  fun κ _ Z _ => succProbability_keGuessGame_le keyGen dom A z Z κ (hε κ)

/-! ### Sharpness: leaky `.status` backdoor and tight constant-guess witnesses -/

/-- `1`-query environment against `keLeakyBackdoor` guessing the leaked key directly. -/
@[expose] def keLeakyGuessAttack :
    ℕ → List Bool → ProbOracleComp (execSpec 2 Unit Unit (RoutedNetQ 2 Unit KeBackdoor)
      (RoutedNetR Unit (Option (List Bool) × (Bool × Bool)))) (List Bool) :=
  fun _ _ => do
    let r ← queryAdv (.inr .status)
    match r with
    | .inr (some k, _) => pure k
    | _ => pure []

/-- `keLeakyGuessAttack` makes at most `1` oracle query. -/
theorem keLeakyGuessAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (keLeakyGuessAttack κ z).IsQueryBounded 1 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => ?_
  rcases r with _ | ⟨_ | k, _⟩ <;> exact .pure _ 0

/-- `1`-query distinguisher against `keLeakyBackdoor` comparing `.status` against the challenge key.
-/
@[expose] def keLeakyChallengeAttack :
    ℕ → List Bool → List Bool → ProbOracleComp (execSpec 2 Unit Unit (RoutedNetQ 2 Unit KeBackdoor)
      (RoutedNetR Unit (Option (List Bool) × (Bool × Bool)))) Bool :=
  fun _ _ kChal => do
    let r ← queryAdv (.inr .status)
    pure (decide (r = .inr (some kChal, (false, false))))

/-- `keLeakyChallengeAttack` makes at most `1` oracle query. -/
theorem keLeakyChallengeAttack_isQueryBounded (κ : ℕ) (z kChal : List Bool) :
    (keLeakyChallengeAttack κ z kChal).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- `1`-query constant-guess attack: queries `.status` once and returns `k₀`. -/
@[expose] def keConstGuessAttack (k₀ : List Bool) :
    ℕ → List Bool → ProbOracleComp (execSpec 2 Unit Unit (RoutedNetQ 2 Unit KeBackdoor)
      (RoutedNetR Unit (Bool × Bool))) (List Bool) :=
  fun _ _ => do
    let _ ← queryAdv (.inr .status)
    pure k₀

/-- `keConstGuessAttack k₀` makes at most `1` oracle query. -/
theorem keConstGuessAttack_isQueryBounded (k₀ : List Bool) (κ : ℕ) (z : List Bool) :
    (keConstGuessAttack k₀ κ z).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem execMachine_dummy_status_handle {BackR : Type}
    (keyGen : ℕ → ProbComp (List Bool)) (onBack : KeBackdoor → KeState → BackR × KeState)
    (κ : ℕ) (s : KeState) :
    ((execMachine (keHiddenFunctionality keyGen onBack).toProtocol
        (dummyAdversary 2 _ _) κ ∅).handle (.inr (.inr .status))).run (PUnit.unit, s) =
      pure (.inr (onBack .status s).1, (PUnit.unit, (onBack .status s).2)) := by
  erw [execMachine_handle_inr]
  dsimp only [dummyAdversary, Machine.id, StateT.run]
  uc_norm [liftNet, queryNet, corruptRouter_handle_inr_inr]

/-- Against `keLeakyBackdoor`, `keLeakyGuessAttack` recovers `kReal` with probability `1` (combine
with `Game.SuccWithin.not_of_lt` to refute any bound `< 1`). -/
theorem succProbability_keLeakyGuessAttack_eq_one (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (z : List Bool) (κ : ℕ) :
    Game.succProbability (keGuessGame keyGen (keLeakyBackdoor dom)
      (dummyAdversary 2 _ _) z keLeakyGuessAttack κ) = 1 := by
  have hgame : keGuessGame keyGen (keLeakyBackdoor dom) (dummyAdversary 2 _ _) z
      keLeakyGuessAttack κ = PMF.pure true := by
    uc_norm [keGuessGame, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kReal _ => ?_
    uc_norm [keLeakyGuessAttack, queryAdv]
    erw [execMachine_dummy_status_handle]
    uc_norm [keLeakyBackdoor, KeState.backdoor, decide_true]
  rw [hgame, Game.succProbability]
  simp

/-- Exact distinguishing advantage of `keLeakyChallengeAttack` against `keLeakyBackdoor`:
`1 - Pr[kReal = kFresh]` (combine with `Game.IndistinguishableWithin.not_of_lt` to refute tighter
bounds). -/
theorem advantage_keLeakyChallengeAttack_eq (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (keChallengeGame keyGen (keLeakyBackdoor dom) false
        (dummyAdversary 2 _ _) z keLeakyChallengeAttack κ)
      (keChallengeGame keyGen (keLeakyBackdoor dom) true
        (dummyAdversary 2 _ _) z keLeakyChallengeAttack κ) =
      1 - (∑' k : List Bool, (keyGen κ).eval k * (keyGen κ).eval k).toNNReal := by
  have heval : ∀ b : Bool, keChallengeGame keyGen (keLeakyBackdoor dom) b
      (dummyAdversary 2 _ _) z keLeakyChallengeAttack κ =
      (keyGen κ).eval.bind fun kReal => (keyGen κ).eval.map fun kFresh =>
        decide (kReal = if b then kReal else kFresh) := fun b => by
    uc_norm [keChallengeGame, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    refine congrArg _ (funext fun kReal => congrArg _ (funext fun kFresh => ?_))
    uc_norm [keLeakyChallengeAttack, queryAdv]
    erw [execMachine_dummy_status_handle]
    uc_norm [keLeakyBackdoor, KeState.backdoor]
    cases b <;> simp
  have htrue : keChallengeGame keyGen (keLeakyBackdoor dom) true
      (dummyAdversary 2 _ _) z keLeakyChallengeAttack κ = PMF.pure true := by
    rw [heval true, PMF.ext_iff]
    intro x
    cases x <;> simp [PMF.map_apply, PMF.pure_apply, PMF.tsum_coe]
  have hcol : (keChallengeGame keyGen (keLeakyBackdoor dom) false
      (dummyAdversary 2 _ _) z keLeakyChallengeAttack κ) true =
      ∑' k : List Bool, (keyGen κ).eval k * (keyGen κ).eval k := by
    rw [heval false, PMF.bind_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine tsum_congr fun kReal => congrArg ((keyGen κ).eval kReal * ·) ?_
    simpa only [eq_comm] using Probability.PMF.map_decide_eq_apply_true (keyGen κ).eval kReal
  rw [htrue, Game.advantage, Game.succProbability, Game.succProbability, hcol]
  have hpure1 : (PMF.pure true true).toNNReal = 1 := by simp [PMF.pure_apply]
  have hle : ((∑' k : List Bool, (keyGen κ).eval k * (keyGen κ).eval k).toNNReal) ≤ 1 :=
    ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans (hcol ▸ PMF.coe_le_one _ true))
  rw [hpure1, nnDist_comm, NNReal.nnDist_eq, tsub_eq_zero_iff_le.mpr hle]
  simp

/-- Against `keHiddenFunctionality keyGen (KeState.backdoor dom)`, the `1`-query constant guesser
`keConstGuessAttack k₀` succeeds with exact probability `((keyGen κ).eval k₀).toNNReal` (combine
with `Game.SuccWithin.not_of_lt` to witness tightness of `fkeChallenge_guess_succWithin`). -/
theorem succProbability_keConstGuessAttack_eq (keyGen : ℕ → ProbComp (List Bool))
    (dom : ℕ → List Bool → Bool) (k₀ z : List Bool) (κ : ℕ) :
    Game.succProbability (keGuessGame keyGen (KeState.backdoor dom)
      (dummyAdversary 2 _ _) z (keConstGuessAttack k₀) κ) =
      ((keyGen κ).eval k₀).toNNReal := by
  have hgame : keGuessGame keyGen (KeState.backdoor dom) (dummyAdversary 2 _ _) z
      (keConstGuessAttack k₀) κ = (keyGen κ).eval.map fun kReal => decide (kReal = k₀) := by
    uc_norm [keGuessGame, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    refine congrArg _ (funext fun kReal => ?_)
    uc_norm [keConstGuessAttack, queryAdv]
    erw [execMachine_dummy_status_handle]
    uc_norm [KeState.backdoor, Option.some.injEq, Function.comp_apply]
  rw [Game.succProbability, hgame, Probability.PMF.map_decide_eq_apply_true]

/-! ### Key-sampler closeness -/

/-- Replacing the key sampler of `fke` by a sampler whose key law is `ε κ`-close in `CloseTo`
changes the execution with any adversary `A` by at most `ε κ`, across all static corruption sets,
arbitrary `{Resource : Type*}`, and arbitrary `Within`. -/
theorem fke_closeTo_indistinguishableWithin {keyGen₁ keyGen₂ : ℕ → ProbComp (List Bool)}
    {dom : ℕ → List Bool → Bool} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, Probability.CloseTo (keyGen₁ κ).eval (keyGen₂ κ).eval (ε κ))
    {AdvQ AdvR : Type} (A : ExecAdversary 2 Unit (List Bool) KeBackdoor (Bool × Bool) AdvQ AdvR)
    {Resource : Type*} {Within : ℕ → Resource → UCTest 2 Unit (List Bool) AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin
      (ucGame (fke keyGen₁ dom).toProtocol A) (ucGame (fke keyGen₂ dom).toProtocol A)
      Within (fun κ _ => ε κ) := by
  rintro κ _ ⟨C, Z, z⟩ _
  change Game.advantage (exec (fke keyGen₁ dom).toProtocol A C Z κ z).eval
    (exec (fke keyGen₂ dom).toProtocol A C Z κ z).eval ≤ ε κ
  rw [exec_eq_exec_dummy _ A, exec_eq_exec_dummy _ A, exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  generalize absorbAdversary C A Z κ z = prog
  by_cases hC : C = ∅
  · have hinit (kg : ℕ → ProbComp (List Bool)) :
        (corruptRouter C ((fke kg dom).toProtocol κ C)).init.eval =
          (kg κ).eval.map fun k =>
            (({ secParam := κ, external := false, key := some k } : KeState) :
              (corruptRouter C ((fke kg dom).toProtocol κ C)).State) := by
      change ((if C = ∅ then
        (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$> kg κ
        else pure _).eval) = _
      simp [hC, ProbComp.eval_map]
    have hbm (kg : ℕ → ProbComp (List Bool)) :
        (corruptRouter C ((fke kg dom).toProtocol κ C)).init.eval.bind
          (fun s => (Machine.closeEval ((corruptRouter C
            ((fke kg dom).toProtocol κ C)).runFrom prog s)).map Prod.fst) =
        (kg κ).eval.bind fun k =>
          (Machine.closeEval ((corruptRouter C ((fke keyGen₁ dom).toProtocol κ C)).runFrom
            prog { secParam := κ, external := false, key := some k })).map Prod.fst := by
      erw [hinit kg, PMF.bind_map]
      rfl
    change Game.advantage
      ((corruptRouter C ((fke keyGen₁ dom).toProtocol κ C)).init.eval.bind
        (fun s => (Machine.closeEval ((corruptRouter C
          ((fke keyGen₁ dom).toProtocol κ C)).runFrom prog s)).map Prod.fst))
      ((corruptRouter C ((fke keyGen₂ dom).toProtocol κ C)).init.eval.bind
        (fun s => (Machine.closeEval ((corruptRouter C
          ((fke keyGen₂ dom).toProtocol κ C)).runFrom prog s)).map Prod.fst)) ≤ ε κ
    rw [hbm keyGen₁, hbm keyGen₂]
    exact Game.advantage_bind_le_of_closeTo (hclose κ) fun k =>
      (Machine.closeEval ((corruptRouter C ((fke keyGen₁ dom).toProtocol κ C)).runFrom
        prog { secParam := κ, external := false, key := some k })).map Prod.fst
  · have heq : corruptRouter C ((fke keyGen₁ dom).toProtocol κ C) =
        corruptRouter C ((fke keyGen₂ dom).toProtocol κ C) := by
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fke]
      simp only [hC, ↓reduceIte]
    rw [heq, Game.advantage_self]
    exact bot_le

end Cslib.Crypto.Protocols.UC
