/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Subroutine replacement and statistical call-bounded UC composition

This module proves composition for this library's novel call-bounded port-model emulation notions,
in which environments, adversaries, and simulators are query-bounded with unbounded local
computation: statistical, single-subroutine, static-corruption composition, a step toward Canetti's
computational UC composition theorem ([Canetti2020], Section 2.3, Theorem 3 and
Corollaries (a)–(b)) but not that theorem (#6043). A *hybrid protocol*
`ρ : UC.HybridProtocol n In Out NetQ NetR SubIn SubOut` is an `n`-party
protocol whose machines also call the party port of a subroutine with inputs `SubIn` and outputs
`SubOut`. Subroutine replacement `UC.compose ρ σ` (written `ρ^σ` below) answers those calls with the
protocol `σ : UC.Protocol n SubIn SubOut NQ NR`, run for the same parties, security parameter and
corrupted parties `C` behind the static-corruption router `UC.corruptRouter C`. The network port of
`ρ^σ` is `ρ`'s own network port beside the routed network port of `σ`, so the adversary of `ρ^σ`
schedules `σ`'s network and plays the corrupted parties of `σ`. With `σ = F.toProtocol` this is the
`F`-hybrid protocol `ρ^F`; with `σ = π` it is the protocol in which `ρ` calls `π` instead.

The statistical, call-bounded composition theorem (`UC.Emulates.compose`, #6043) says that
single-subroutine replacement preserves `UC.Emulates`: if `π` emulates `φ`, then `ρ^π` emulates
`ρ^φ` for every hybrid protocol `ρ` with a polynomial call budget. In particular, if `π` realizes
`F` in the sense of `UC.Realizes` then `ρ^π` emulates `ρ^F` (`UC.Realizes.compose`), and if
moreover `ρ^F` realizes `G` then `ρ^π` realizes `G` (`UC.Realizes.compose_trans`). The concrete
versions keep track of budgets and errors:
`UC.EmulatesDummyWithin.compose` turns a simulator `S` with budget `pD` for the dummy adversary of
`π` into the simulator `UC.hybridSim S` with budget `pD + 1` for the dummy adversary of `ρ^π`, with
the error evaluated at the environment budget `UC.absorbPoly pZ pρ`, and `UC.EmulatesWithin.compose`
is the corresponding statement for arbitrary adversaries.

The proof follows the dummy-adversary proof of the composition theorem. The environment
`UC.absorbHybrid C ρ Z` of the subroutine runs `ρ` internally together with an environment `Z` of
`ρ^π`. Running `ρ^π` with the dummy adversary is running `π` with the dummy adversary and this
environment, as an equation of programs (`UC.exec_compose_dummy`). Running `ρ^φ` with the composed
simulator, which forwards the queries for `ρ` and lets `S` answer those for the subroutine, has the
same output distribution as running `φ` with `S` and the same environment
(`UC.eval_exec_compose_hybridSim`). Here the two executions make the same calls in the same order,
and differ only in the order in which the independent initial states of `ρ` and `S` are sampled; the
comparison of the activations uses the state-representation lemma
`Cslib.Crypto.Protocols.UC.Machine.runFrom_map_state`.

## Scope

As in `CslibFrontier.Crypto.Protocols.UC.Execution`, corruptions are static and budgets count calls,
not running time, so these are composition theorems for interaction-bounded, computationally
unbounded participants. The composition replaces one subroutine instance whose parties are the
parties of `ρ`, with the same corrupted parties; a fixed number of sessions is handled in
`CslibFrontier.Crypto.Protocols.UC.MultiSession` and dynamic ones are not covered. The corrupted
parties of the composed protocol act through the outer router `UC.corruptRouter C`, and the
adversary reaches their subroutine inputs through the routed network port of the subroutine.

The source is the journal version of Canetti's paper [Canetti2020]. `UC.Emulates.compose` adapts
Theorem 3 in its Section 2.3 (universal composition for the restricted model, where a single session
of the subroutine protocol is replaced), and `UC.Realizes.compose` and `UC.Realizes.compose_trans`
adapt the corollaries (a) and (b) stated after that theorem. The adaptation is to typed machines,
one subroutine instance fixed in advance, and statistical security against participants whose
calls, not running times, are polynomially bounded. The general theorem of the paper is Theorem 22
of Section 6.1, with Corollaries 23 and 24. Its setting of probabilistic polynomial-time interactive
Turing machines (running-time bounds, computational indistinguishability) is not modeled here
(#6043), and neither are its dynamic-session premises (a compliant calling protocol,
subroutine-respecting and subroutine-exposing protocols, identity-bounded environments) or its
operation that replaces many sessions in one step.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HybridProtocol`,
  `Cslib.Crypto.Protocols.UC.HybridProtocol.PolyBounded`: protocols calling a subroutine, and their
  budgets.
* `Cslib.Crypto.Protocols.UC.routeCorrupt`: static-corruption routing for machines with imports.
* `Cslib.Crypto.Protocols.UC.hybridWrapWith`, `Cslib.Crypto.Protocols.UC.hybridWrap`,
  `Cslib.Crypto.Protocols.UC.compose`: parameterized and single-subroutine hybrid wrappers and
  subroutine replacement.
* `Cslib.Crypto.Protocols.UC.absorbHybrid`: the subroutine's environment that runs the hybrid
  protocol internally.
* `Cslib.Crypto.Protocols.UC.hybridSim`: the composed simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.routeCorrupt_comp`,
  `Cslib.Crypto.Protocols.UC.routeCorrupt_comp_handle`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_comp`: routing in front of a composition routes the outer
  machine.
* `Cslib.Crypto.Protocols.UC.liftParty_pure`, `Cslib.Crypto.Protocols.UC.liftParty_bind`,
  `Cslib.Crypto.Protocols.UC.liftParty_sample`, `Cslib.Crypto.Protocols.UC.liftParty_query`,
  `Cslib.Crypto.Protocols.UC.closeEval_runFrom_liftParty`,
  `Cslib.Crypto.Protocols.UC.closeEval_runFrom_liftParty_sample_bind`: `liftParty` commutes with
  program constructors and closed machine runs.
* `Cslib.Crypto.Protocols.UC.hybridWrap_handle_inl`,
  `Cslib.Crypto.Protocols.UC.hybridWrap_handle_inr_inl`,
  `Cslib.Crypto.Protocols.UC.hybridWrap_handle_inr_inr`,
  `Cslib.Crypto.Protocols.UC.isBounded_hybridWrapWith`,
  `Cslib.Crypto.Protocols.UC.routeCorrupt_hybridWrapWith_handle_swap`: handler equations, budget
  bounds, and shared activation-swap lemma for `hybridWrapWith` / `hybridWrap`.
* `Cslib.Crypto.Protocols.UC.exec_compose_dummy`,
  `Cslib.Crypto.Protocols.UC.eval_exec_compose_hybridSim`,
  `Cslib.Crypto.Protocols.UC.advantage_compose`: absorbing the hybrid protocol into the environment.
* `Cslib.Crypto.Protocols.UC.absorbHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.hybridSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.compose_polyBounded`: budgets.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.compose`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.compose`, `Cslib.Crypto.Protocols.UC.Emulates.compose`:
  statistical, call-bounded single-subroutine static-corruption composition (#6043).
* `Cslib.Crypto.Protocols.UC.Realizes.compose`, `Cslib.Crypto.Protocols.UC.Realizes.compose_trans`:
  statistical, call-bounded single-subroutine ideal-functionality replacement (#6043).
* `Cslib.Crypto.Protocols.UC.RealizesWithin.compose_trans`: concrete single-subroutine
  modular ideal-functionality composition (#6043).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 2.3 (Theorem 3 and the corollaries after it, with the dummy-adversary proof sketch), which
  the composition theorems here adapt, and Section 6.1 (Theorem 22 and Corollaries 23 and 24), the
  general statement whose polynomial-time and dynamic-session premises are not modeled here.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Machines that a program passes through -/

namespace Machine

variable {ιI ιE ιK : Type} {I : ιI → Type} {E : ιE → Type} {K : ιK → Type} {α : Type}

/-- If a machine answers each replacement call `h₁ q` by the program `h₂ q` without changing its
state, then it answers every program whose calls are replaced by `h₁` by the program whose calls are
replaced by `h₂`, again without changing its state. -/
theorem runFrom_interpret_of_forward (M : Machine I E)
    (h₁ : (q : ℕ ⊕ ιK) → ProbOracleComp E (probOracleSpec K q))
    (h₂ : (q : ℕ ⊕ ιK) → ProbOracleComp I (probOracleSpec K q))
    (h : ∀ q s, M.runFrom (h₁ q) s = (fun a => (a, s)) <$> h₂ q)
    (program : ProbOracleComp K α) (s : M.State) :
    M.runFrom (OracleComp.interpret h₁ program) s =
      (fun a => (a, s)) <$> OracleComp.interpret h₂ program := by
  rw [runFrom, OracleComp.interpret_interpret,
    show (fun q => OracleComp.interpret M.handler (h₁ q)) = fun q s => (fun a => (a, s)) <$> h₂ q
      from funext₂ h,
    OracleComp.run_interpret_stateless]

end Machine

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ α : Type}

/-! ### Hybrid protocols and subroutine replacement -/

/-- An `n`-party protocol in the hybrid model of a subroutine with party inputs `SubIn` and outputs
`SubOut`: for every security parameter and set of corrupted parties, a machine with a party port and
a network port that calls the party port of the subroutine. -/
abbrev HybridProtocol (n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) : Type 1 :=
  ℕ → Finset (Fin n) → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)

/-- Every activation of the hybrid protocol at security parameter `κ` makes at most `p.eval κ`
calls, counting private samples and subroutine calls. -/
@[expose] def HybridProtocol.PolyBounded (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (ρ κ C).IsBounded (p.eval κ)

/-- A program calling only the party port, as a program calling the ports of a protocol. -/
@[expose] def liftParty (program : ProbOracleComp (partySpec n In Out) α) :
    ProbOracleComp (protocolSpec n In Out NetQ NetR) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (protocolSpec n In Out NetQ NetR))
        (Sum.inl k))
      fun p => queryParty p.1 p.2)
    program

/-- Parameterized wrapper for a hybrid protocol machine `M : Machine I (protocolSpec n In Out NetQ
NetR)`: lifts `M`'s party and outer-network activations along `lift`, and forwards subroutine
network queries (identified via `splitNet`) to `subQuery`. -/
abbrev hybridWrapWith {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type}
    {CompNetQ SubQ NR : Type}
    (lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α)
    (splitNet : CompNetQ → NetQ ⊕ SubQ)
    (subQuery : SubQ → ProbOracleComp O NR)
    (M : Machine I (protocolSpec n In Out NetQ NetR)) :
    Machine O (protocolSpec n In Out CompNetQ (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => lift ((M.handle (.inl p)).run s)
    | .inr q => match splitNet q with
      | .inl oq => fun s => lift ((Sum.inl <$> M.handle (.inr oq)).run s)
      | .inr sq => StateT.lift (Sum.inr <$> subQuery sq)

/-- The machine of a hybrid protocol with its subroutine calls sent to the party port of an
imported protocol, whose network port is exposed beside the hybrid protocol's own. -/
@[expose] def hybridWrap
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (protocolSpec n SubIn SubOut NQ NR) (protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR)) :=
  hybridWrapWith liftParty (fun x => x) queryAdv M

/-- Static-corruption routing in front of a machine that may make calls, as `corruptRouter` does
for closed machines. -/
@[expose] def routeCorrupt {ιI : Type} {I : ιI → Type} (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) :
    Machine I (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) where
  State := P.State
  init := P.init
  handle
    | .inl (i, x) => if i ∈ C then pure none else P.handle (.inl (i, x))
    | .inr q => routeNet C (fun i x => P.handle (.inl (i, x))) (fun b => P.handle (.inr b)) q

/-- Subroutine replacement `ρ^σ`: the hybrid protocol `ρ` with its subroutine calls answered by the
protocol `σ` behind static-corruption routing, for the same parties and corruptions. The network
port of `ρ^σ` is `ρ`'s network port beside the routed network port of `σ`, through which the
adversary also reaches the party port of `σ` for corrupted parties. -/
@[expose] def compose (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR) :=
  fun κ C => (hybridWrap (ρ κ C)).comp (corruptRouter C (σ κ C))

/-- Postprocessing an activation of the outer machine of a composition postprocesses the
composition's activation. -/
private theorem prodAssoc_runFrom_run_map {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type}
    {σ β γ : Type} (P : Machine I J) (x : StateT σ (ProbOracleComp J) β) (f : β → γ) (sA : σ)
    (sP : P.State) :
    Equiv.prodAssoc _ _ _ <$> P.runFrom ((f <$> x).run sA) sP =
      (fun p => (f p.1, p.2)) <$> (Equiv.prodAssoc _ _ _ <$> P.runFrom (x.run sA) sP) := by
  rw [StateT.run_map, Machine.runFrom_map, Functor.map_map, Functor.map_map]
  rfl

/-- Corruption routing in front of a composition routes the outer machine, activation by
activation. -/
theorem routeCorrupt_comp_handle {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type}
    (C : Finset (Fin n)) (M : Machine J (protocolSpec n In Out NetQ NetR)) (P : Machine I J)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : M.State × P.State) :
    ((routeCorrupt C (M.comp P)).handle q).run s =
      (((routeCorrupt C M).comp P).handle q).run s := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C <;> simp only [routeCorrupt, Machine.comp, hi, ↓reduceIte]
    rfl
  · by_cases hi : i ∈ C <;> simp only [routeCorrupt, routeNet, Machine.comp, hi, ↓reduceIte]
    exacts [(StateT.run_map _ _ _).trans (prodAssoc_runFrom_run_map P _ _ _ _).symm, rfl]
  · simp only [routeCorrupt, routeNet, Machine.comp]
    exact (StateT.run_map _ _ _).trans (prodAssoc_runFrom_run_map P _ _ _ _).symm

/-- Corruption routing in front of a composition routes the outer machine, for an open inner
machine `P`. -/
theorem routeCorrupt_comp {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type} (C : Finset (Fin n))
    (M : Machine J (protocolSpec n In Out NetQ NetR)) (P : Machine I J) :
    routeCorrupt C (M.comp P) = (routeCorrupt C M).comp P := by
  simp only [routeCorrupt, Machine.comp]
  congr 1 with q s : 2
  exact routeCorrupt_comp_handle C M P q s

/-- Corruption routing in front of a composition routes the outer machine. -/
theorem corruptRouter_comp {ιJ : Type} {J : ιJ → Type} (C : Finset (Fin n))
    (M : Machine J (protocolSpec n In Out NetQ NetR)) (P : Machine OracleSpec.empty J) :
    corruptRouter C (M.comp P) = (routeCorrupt C M).comp P :=
  routeCorrupt_comp C M P

/-! ### The subroutine's environment -/

/-- The environment of the subroutine that runs the hybrid protocol `ρ` internally, for the
corrupted parties `C`, together with an environment `Z` of `ρ^σ`. It talks to the party port of the
subroutine on behalf of `ρ` and forwards `Z`'s queries for the subroutine's routed network port. -/
@[expose] def absorbHybrid (C : Finset (Fin n)) (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR) :=
  fun κ z => (routeCorrupt C (hybridWrap (ρ κ C))).link (Z κ z)

/-- Running `ρ^π` with the dummy adversary is running `π` with the dummy adversary and the
hybrid protocol absorbed into the environment. This is an equation of programs. -/
theorem exec_compose_dummy (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) (κ : ℕ) (z : List Bool) :
    exec (compose ρ π) (dummyAdversary n _ _) C Z κ z =
      exec π (dummyAdversary n _ _) C (absorbHybrid C ρ Z) κ z := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, compose, corruptRouter_comp, absorbHybrid]

/-! ### The composed simulator -/

/-- A reply of the composed network port, read as a reply of the subroutine's routed network port.
Replies of `ρ`'s own ports do not occur where it is used. -/
@[expose] def subReply : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR) → RoutedNetR SubOut NR
  | .inr (.inr r) => r
  | _ => .inl none

/-- Generalized outer network reply forwarding across arbitrary inner subroutine reply summands
`OuterR₂ → OuterR₁`: for `ρ^φ` vs. `ρ^π`, forwards outer party/network replies and sends subroutine
replies (which do not occur at forwarding call sites) to `.inl none`. -/
@[expose] def outerReply {Out NetR OuterR₁ OuterR₂ : Type} :
    RoutedNetR Out (NetR ⊕ OuterR₂) → RoutedNetR Out (NetR ⊕ OuterR₁)
  | .inl o => .inl o
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr _) => .inl none

/-- A program calling the subroutine's routed network port, as a program calling the composed
network port: the call `q` becomes `.inr (.inr q)`. -/
@[expose] def liftSubNet
    (program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    ProbOracleComp (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (netSpec
        (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))) (Sum.inl k))
      fun q => subReply <$> queryNet (.inr (.inr q)))
    program

/-- The composed simulator's machine: queries for `ρ` are forwarded, and queries for the
subroutine are answered by the subroutine simulator `S`. -/
@[expose] def hybridSimMachine
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    Machine (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)))
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := S.State
  init := S.init
  handle
    | .inl p => StateT.lift (outerReply <$> queryNet (.inl p))
    | .inr (.inl q) => StateT.lift (outerReply <$> queryNet (.inr (.inl q)))
    | .inr (.inr q) => fun s =>
        liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$> S.handle q).run s)

/-- The composed simulator for `ρ^π` against `ρ^φ`, built from a simulator `S` for the dummy
adversary of `π` against `φ`. -/
@[expose] def hybridSim
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) (RoutedNetQ n SubIn NQ₂)
      (RoutedNetR SubOut NR₂)) :
    Adversary n (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  fun κ C => hybridSimMachine (S κ C)

/-! ### Moving the subroutine simulator past the hybrid protocol -/

section Swap

/-- A private sample of a program run against a machine stays a private sample. -/
theorem runFrom_query_sample {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (k : ℕ) (s : M.State) :
    M.runFrom (OracleComp.query (spec := probOracleSpec E) (Sum.inl k)) s =
      (fun a => (a, s)) <$> OracleComp.query (spec := probOracleSpec I) (Sum.inl k) := by
  rw [Machine.runFrom_call]
  exact (StateT.run_lift _ s).trans (by rw [bind_pure_comp]; rfl)

/-- Specialization of `Machine.runFrom_interpret_of_forward` to `sumHandler` preserving private
coin samples. -/
theorem Machine.runFrom_interpret_sumHandler_of_forward {ιI ιE ιK : Type} {I : ιI → Type}
    {E : ιE → Type} {K : ιK → Type} (M : Machine I E)
    (h₁ : (q : ιK) → ProbOracleComp E (K q)) (h₂ : (q : ιK) → ProbOracleComp I (K q))
    (h : ∀ q s, M.runFrom (h₁ q) s = (fun a => (a, s)) <$> h₂ q)
    (program : ProbOracleComp K α) (s : M.State) :
    M.runFrom (OracleComp.interpret (sumHandler (fun k => OracleComp.query (.inl k)) h₁)
        program) s =
      (fun a => (a, s)) <$>
        OracleComp.interpret (sumHandler (fun k => OracleComp.query (.inl k)) h₂) program :=
  M.runFrom_interpret_of_forward _ _ (fun q s => by
    cases q with
    | inl k => exact runFrom_query_sample M k s
    | inr q => exact h q s) program s

/-- A program on the party port passes through an adversary in front of the network unchanged. -/
private theorem runFrom_liftAdversary_liftParty {AdvQ AdvR : Type}
    (S : Machine (netSpec NQ₂ NR₂) (netSpec AdvQ AdvR))
    (program : ProbOracleComp (partySpec n SubIn SubOut) α) (s : S.State) :
    (liftAdversary (n := n) (In := SubIn) (Out := SubOut) S).runFrom (liftParty program) s =
      (fun a => (a, s)) <$> liftParty program :=
  Machine.runFrom_interpret_sumHandler_of_forward (liftAdversary S) _ _
    (fun p s => by
      rw [Machine.runFrom_query]
      exact (StateT.run_lift _ s).trans (bind_pure_comp _ _))
    program s

/-! #### Activations, one case at a time -/

theorem liftAdversary_handle_inl {AdvQ AdvR : Type}
    (A : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)) (p : Fin n × In) (s : A.State) :
    ((liftAdversary (n := n) (In := In) (Out := Out) A).handle (.inl p)).run s =
      (fun a => (a, s)) <$>
        ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR) (Sum.inl p) :=
  (StateT.run_lift _ s).trans (by rw [bind_pure_comp])

theorem liftAdversary_handle_inr {AdvQ AdvR : Type}
    (A : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)) (q : AdvQ) (s : A.State) :
    ((liftAdversary (n := n) (In := In) (Out := Out) A).handle (.inr q)).run s =
      Machine.liftRightProgram (partySpec n In Out) ((A.handle q).run s) := rfl

theorem routeCorrupt_handle_inl {ιI : Type} {I : ιI → Type} (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) (i : Fin n) (x : In) (s : P.State) :
    ((routeCorrupt C P).handle (.inl (i, x))).run s =
      if i ∈ C then pure (none, s) else (P.handle (.inl (i, x))).run s := by
  dsimp only [routeCorrupt]
  split_ifs <;> rfl

theorem routeCorrupt_handle_inr_inl {ιI : Type} {I : ιI → Type} (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) (i : Fin n) (x : In) (s : P.State) :
    ((routeCorrupt C P).handle (.inr (.inl (i, x)))).run s =
      if i ∈ C then (fun p => (Sum.inl p.1, p.2)) <$> (P.handle (.inl (i, x))).run s
      else pure (.inl none, s) := by
  by_cases hi : i ∈ C <;> simp [routeCorrupt, routeNet, hi, StateT.run_map]

theorem routeCorrupt_handle_inr_inr {ιI : Type} {I : ιI → Type} (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) (q : NetQ) (s : P.State) :
    ((routeCorrupt C P).handle (.inr (.inr q))).run s =
      (fun p => (Sum.inr p.1, p.2)) <$> (P.handle (.inr q)).run s :=
  StateT.run_map _ _ _

/-- Mapping over a party-interface program commutes with `liftParty`. -/
theorem liftParty_map {β : Type} (f : α → β)
    (program : ProbOracleComp (partySpec n In Out) α) :
    liftParty (NetQ := NetQ) (NetR := NetR) (f <$> program) = f <$> liftParty program :=
  OracleComp.interpret_map _ _ _

/-- A returned value passes through `liftParty` unchanged. -/
theorem liftParty_pure (a : α) :
    liftParty (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (pure a) = pure a :=
  rfl

/-- Sequencing a party-interface program commutes with `liftParty`. -/
theorem liftParty_bind {β : Type} (program : ProbOracleComp (partySpec n In Out) α)
    (next : α → ProbOracleComp (partySpec n In Out) β) :
    liftParty (NetQ := NetQ) (NetR := NetR) (program >>= next) =
      liftParty program >>= fun a => liftParty (next a) :=
  OracleComp.interpret_bind _ _ _

/-- A private sample passes through `liftParty` unchanged. -/
theorem liftParty_sample (program : ProbComp α) :
    liftParty (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (ProbOracleComp.sample program) = ProbOracleComp.sample program := by
  rw [liftParty, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- A call of party `i` on the party port becomes `queryParty i x`. -/
theorem liftParty_query (i : Fin n) (x : In) :
    liftParty (NetQ := NetQ) (NetR := NetR)
      (ProbOracleComp.query (spec := partySpec n In Out) (i, x)) = queryParty i x :=
  OracleComp.interpret_query _ _

/-- Closed evaluation of a party-port program `liftParty prog` run against a machine `M` with
party and network ports is `ProbOracleComp.runWith` of `prog` on the closed evaluation of `M`'s
party port. -/
theorem closeEval_runFrom_liftParty
    (M : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (prog : ProbOracleComp (partySpec n In Out) α) (s : M.State) :
    Machine.closeEval (M.runFrom (liftParty (NetQ := NetQ) (NetR := NetR) prog) s) =
      ProbOracleComp.runWith
        (fun q t => Machine.closeEval ((M.handle (.inl q)).run t)) prog s := by
  rw [liftParty, closeEval_runFrom_interpret_sumHandler]
  simp only [queryParty, Machine.runFrom_query]

/-- Private samples lifted through `liftParty` marginalize out of closed evaluation. -/
theorem closeEval_runFrom_liftParty_sample_bind {β : Type}
    (M : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (p : ProbComp α) (k : α → ProbOracleComp (partySpec n In Out) β) (s : M.State) :
    Machine.closeEval (M.runFrom (liftParty (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.sample p >>= k)) s) =
      p.eval.bind fun a =>
        Machine.closeEval (M.runFrom (liftParty (NetQ := NetQ) (NetR := NetR) (k a)) s) :=
  closeEval_runFrom_interpret_sumHandler_sample_bind M _ p k s

section HybridWrapWith

variable {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type} {CompNetQ SubQ NR : Type}
  {lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α}
  {splitNet : CompNetQ → NetQ ⊕ SubQ} {subQuery : SubQ → ProbOracleComp O NR}
  {M : Machine I (protocolSpec n In Out NetQ NetR)}

private theorem hybridWrapWith_handle_inl (p : Fin n × In) (s : M.State) :
    ((hybridWrapWith lift splitNet subQuery M).handle (.inl p)).run s =
      lift ((M.handle (.inl p)).run s) := rfl

private theorem hybridWrapWith_handle_inr_inl
    (hlift_map : ∀ {α β : Type} (f : α → β) (p : ProbOracleComp I α), lift (f <$> p) = f <$> lift p)
    {q : CompNetQ} {oq : NetQ} (hq : splitNet q = .inl oq) (s : M.State) :
    ((hybridWrapWith lift splitNet subQuery M).handle (.inr q)).run s =
      (fun p => (Sum.inl p.1, p.2)) <$> lift ((M.handle (.inr oq)).run s) := by
  dsimp only [hybridWrapWith]
  rw [hq]
  exact (congrArg lift (StateT.run_map _ _ _)).trans (hlift_map _ _)

private theorem hybridWrapWith_handle_inr_inr
    {q : CompNetQ} {sq : SubQ} (hq : splitNet q = .inr sq) (s : M.State) :
    ((hybridWrapWith lift splitNet subQuery M).handle (.inr q)).run s =
      (fun a => (Sum.inr a, s)) <$> subQuery sq := by
  dsimp only [hybridWrapWith]
  rw [hq]
  exact StateT.run_lift_map _ _ s

/-- Forwarding a subroutine network query through `routeCorrupt C (hybridWrapWith ...)` and
projecting its reply with `subReply` leaves `M`'s state untouched and runs `subQuery sq`. -/
theorem map_subReply_routeCorrupt_hybridWrapWith_handle_inr_inr
    {subQuery : SubQ → ProbOracleComp O (RoutedNetR SubOut NR)} (C : Finset (Fin n))
    {q : CompNetQ} {sq : SubQ} (hq : splitNet q = .inr sq) (s : M.State) :
    Prod.map subReply _root_.id <$>
        ((routeCorrupt C (hybridWrapWith lift splitNet subQuery M)).handle (.inr (.inr q))).run s =
      (fun a => (a, s)) <$> subQuery sq := by
  rw [routeCorrupt_handle_inr_inr, hybridWrapWith_handle_inr_inr hq s]
  change Prod.map subReply _root_.id <$> ((fun p : (NetR ⊕ RoutedNetR SubOut NR) × M.State =>
      (Sum.inr p.1, p.2)) <$> ((fun a => (Sum.inr a, s)) <$> subQuery sq)) = _
  rw [Functor.map_map, Functor.map_map]
  rfl

/-- A subroutine network program lifted by `subReply <$> queryNet (.inr (embedSub q))` passes
through `liftNet` and `routeCorrupt C (hybridWrapWith ...)` without touching `M`'s state. -/
theorem runFrom_routeCorrupt_hybridWrapWith_liftNet_sub {ιK : Type}
    {subQuery : SubQ → ProbOracleComp O (RoutedNetR SubOut NR)} (C : Finset (Fin n))
    (embedSub : ιK → CompNetQ) (toSub : ιK → SubQ)
    (hsplit : ∀ q, splitNet (embedSub q) = .inr (toSub q))
    (program : ProbOracleComp (netSpec ιK (RoutedNetR SubOut NR)) α) (s : M.State) :
    (routeCorrupt C (hybridWrapWith lift splitNet subQuery M)).runFrom
        (liftNet (OracleComp.interpret
          (sumHandler (fun k => OracleComp.query (.inl k))
            (fun q => subReply <$> queryNet (.inr (embedSub q)))) program)) s =
      (fun a => (a, s)) <$>
        OracleComp.interpret
          (sumHandler (fun k => OracleComp.query (.inl k)) (fun q => subQuery (toSub q)))
          program := by
  dsimp only [liftNet, Machine.liftRightProgram]
  rw [OracleComp.interpret_interpret, OracleComp.interpret_sumHandler]
  simp only [OracleComp.interpret_query]
  refine Machine.runFrom_interpret_sumHandler_of_forward
    (routeCorrupt C (hybridWrapWith lift splitNet subQuery M)) _ _ (fun q s => ?_) program s
  simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
    Machine.runFrom_map, Machine.runFrom_query]
  exact map_subReply_routeCorrupt_hybridWrapWith_handle_inr_inr C (hsplit q) s

/-- Wrapping a `t`-bounded hybrid machine via `hybridWrapWith` gives a `(t + 1)`-bounded machine
whenever `lift` preserves query bounds and maps, and each forwarded subroutine network query makes
at most one call. -/
theorem isBounded_hybridWrapWith {t : ℕ} (hM : M.IsBounded t)
    (hlift : ∀ {α : Type} {p : ProbOracleComp I α} {m : ℕ},
      p.IsQueryBounded m → (lift p).IsQueryBounded m)
    (hlift_map : ∀ {α β : Type} (f : α → β) (p : ProbOracleComp I α), lift (f <$> p) = f <$> lift p)
    (hsub : ∀ sq, (subQuery sq).IsQueryBounded 1) :
    (hybridWrapWith lift splitNet subQuery M).IsBounded (t + 1) := by
  refine ⟨hM.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | q
  · exact (hlift (hM.2 (.inl p) s)).mono (Nat.le_succ t)
  · cases hq : splitNet q with
    | inl oq =>
      rw [hybridWrapWith_handle_inr_inl hlift_map hq s]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((hlift (hM.2 (.inr oq) s)).mono (Nat.le_succ t))
    | inr sq =>
      rw [hybridWrapWith_handle_inr_inr hq s]
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hsub sq)).mono (Nat.le_add_left 1 t)

end HybridWrapWith

/-- Party-input handler equation for `hybridWrap`. -/
theorem hybridWrap_handle_inl
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) (p : Fin n × In)
    (s : M.State) :
    ((hybridWrap (NQ := NQ) (NR := NR) M).handle (.inl p)).run s =
      liftParty ((M.handle (.inl p)).run s) := rfl

/-- Outer network handler equation for `hybridWrap`. -/
theorem hybridWrap_handle_inr_inl
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) (q : NetQ)
    (s : M.State) :
    ((hybridWrap (NQ := NQ) (NR := NR) M).handle (.inr (.inl q))).run s =
      (fun p => (Sum.inl p.1, p.2)) <$> liftParty ((M.handle (.inr q)).run s) :=
  hybridWrapWith_handle_inr_inl (splitNet := fun x => x) (subQuery := queryAdv) liftParty_map rfl s

/-- Subroutine network handler equation for `hybridWrap`. -/
theorem hybridWrap_handle_inr_inr
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) (q : NQ)
    (s : M.State) :
    ((hybridWrap (NR := NR) M).handle (.inr (.inr q))).run s =
      (fun a => (Sum.inr a, s)) <$>
        ProbOracleComp.query (spec := protocolSpec n SubIn SubOut NQ NR) (Sum.inr q) :=
  hybridWrapWith_handle_inr_inr (lift := liftParty) (splitNet := fun x => x) rfl s

private theorem hybridSimMachine_handle_inr_inr
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) (q : RoutedNetQ n SubIn NQ₁)
    (s : S.State) :
    ((hybridSimMachine (In := In) (NetQ := NetQ) (NetR := NetR) (Out := Out) S).handle
        (.inr (.inr q))).run s =
      (fun p => (Sum.inr (Sum.inr p.1), p.2)) <$> liftSubNet ((S.handle q).run s) :=
  (congrArg liftSubNet (StateT.run_map _ _ _)).trans (OracleComp.interpret_map _ _ _)

/-- Running a party query through `liftAdversary A` and `M` evaluates `M.handle (.inl p)` without
changing `A`'s state. -/
theorem runFrom_liftAdversary_handle_inl {AdvQ AdvR ιO : Type} {O : ιO → Type}
    (M : Machine O (protocolSpec n In Out NetQ NetR))
    (A : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)) (p : Fin n × In) (sS : A.State)
    (sM : M.State) :
    M.runFrom (((liftAdversary (n := n) (In := In) (Out := Out) A).handle (.inl p)).run sS) sM =
      (fun x => ((x.1, sS), x.2)) <$> (M.handle (.inl p)).run sM := by
  refine (congrArg (fun prog => M.runFrom (α := Option Out × A.State) prog sM)
    (liftAdversary_handle_inl A p sS)).trans ?_
  rw [Machine.runFrom_map, Machine.runFrom_query]
  rfl

/-- Running a single right-port query lifted by `StateT.lift (f <$> query q)` through
`Machine.liftRightProgram L` against `M` invokes `M.handle (.inr q)` and maps the reply by `f`. -/
theorem runFrom_liftRight_lift_map_query {ιE ιL ιR σ : Type} {E : ιE → Type}
    {L : ιL → Type} {R : ιR → Type} (M : Machine E (L ⊕ₒ R)) (q : ιR) (f : R q → α)
    (sS : σ) (sM : M.State) :
    M.runFrom (Machine.liftRightProgram L ((StateT.lift (f <$> ProbOracleComp.query q)).run sS))
        sM =
      (fun x => ((f x.1, sS), x.2)) <$> (M.handle (.inr q)).run sM := by
  rw [StateT.run_lift_map, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
    Machine.runFrom_map, Machine.runFrom_query]
  rfl

/-- Shared four-case activation swap for a routed `hybridWrapWith` machine against a composed
simulator activation `lhs` and subroutine simulator `B`. Covers single-session, global-setup
(`passRight`), and multi-session hybrid composition. -/
theorem routeCorrupt_hybridWrapWith_handle_swap
    {ιI ιO₁ ιO₂ : Type} {I : ιI → Type} {O₁ : ιO₁ → Type} {O₂ : ιO₂ → Type}
    {CompNetQ₁ CompNetQ₂ SubQ₁ SubQ₂ SubR₁ SubR₂ : Type}
    {lift₁ : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O₁ α}
    {lift₂ : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O₂ α}
    (hlift₁_map : ∀ {α β : Type} (f : α → β) (p : ProbOracleComp I α),
      lift₁ (f <$> p) = f <$> lift₁ p)
    (hlift₂_map : ∀ {α β : Type} (f : α → β) (p : ProbOracleComp I α),
      lift₂ (f <$> p) = f <$> lift₂ p)
    {split₁ : CompNetQ₁ → NetQ ⊕ SubQ₁} {split₂ : CompNetQ₂ → NetQ ⊕ SubQ₂}
    {subQ₁ : SubQ₁ → ProbOracleComp O₁ SubR₁} {subQ₂ : SubQ₂ → ProbOracleComp O₂ SubR₂}
    (embedOuter : NetQ → CompNetQ₂) (hsplit_outer : ∀ oq, split₂ (embedOuter oq) = .inl oq)
    {C : Finset (Fin n)} {M : Machine I (protocolSpec n In Out NetQ NetR)}
    {B : Machine O₂ O₁} {sρ : M.State} {sS : B.State}
    (lhs : (q : (Fin n × In) ⊕ RoutedNetQ n In CompNetQ₁) →
      ProbOracleComp O₂
        ((protocolSpec n In Out (RoutedNetQ n In CompNetQ₁)
          (RoutedNetR Out (NetR ⊕ SubR₁)) q × B.State) × M.State))
    (hB_lift : ∀ {α : Type} (p : ProbOracleComp I α),
      B.runFrom (lift₁ p) sS = (fun a => (a, sS)) <$> lift₂ p)
    (hA_party : ∀ p : Fin n × In,
      lhs (.inl p) = (fun x : Option Out × M.State => ((x.1, sS), x.2)) <$>
        ((routeCorrupt C (hybridWrapWith lift₂ split₂ subQ₂ M)).handle (.inl p)).run sρ)
    (hA_corrupt : ∀ p : Fin n × In,
      lhs (.inr (.inl p)) =
        (fun x : RoutedNetR Out (NetR ⊕ SubR₂) × M.State => ((outerReply x.1, sS), x.2)) <$>
          ((routeCorrupt C (hybridWrapWith lift₂ split₂ subQ₂ M)).handle (.inr (.inl p))).run sρ)
    (hA_outer : ∀ (q : CompNetQ₁) (oq : NetQ), split₁ q = .inl oq →
      lhs (.inr (.inr q)) =
        (fun x : RoutedNetR Out (NetR ⊕ SubR₂) × M.State => ((outerReply x.1, sS), x.2)) <$>
          ((routeCorrupt C (hybridWrapWith lift₂ split₂ subQ₂ M)).handle
            (.inr (.inr (embedOuter oq)))).run sρ)
    (hA_sub : ∀ (q : CompNetQ₁) (sq : SubQ₁), split₁ q = .inr sq →
      lhs (.inr (.inr q)) =
        (fun x => ((Sum.inr (Sum.inr x.1), x.2), sρ)) <$> B.runFrom (subQ₁ sq) sS)
    (q : (Fin n × In) ⊕ RoutedNetQ n In CompNetQ₁) :
    Equiv.prodAssoc _ B.State M.State <$> lhs q =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ M.State B.State <$>
        B.runFrom (α := _ × M.State)
          (((routeCorrupt C (hybridWrapWith lift₁ split₁ subQ₁ M)).handle q).run sρ) sS) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rw [hA_party, routeCorrupt_handle_inl, routeCorrupt_handle_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · simp only [map_pure, Machine.runFrom_pure]
      rfl
    · rw [hybridWrapWith_handle_inl (splitNet := split₁) (subQuery := subQ₁),
        hybridWrapWith_handle_inl (splitNet := split₂) (subQuery := subQ₂), hB_lift]
      simp only [Functor.map_map]
      rfl
  · rw [hA_corrupt, routeCorrupt_handle_inr_inl, routeCorrupt_handle_inr_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · rw [hybridWrapWith_handle_inl (splitNet := split₁) (subQuery := subQ₁),
        hybridWrapWith_handle_inl (splitNet := split₂) (subQuery := subQ₂),
        Machine.runFrom_map, hB_lift]
      simp only [Functor.map_map]
      rfl
    · simp only [map_pure, Machine.runFrom_pure]
      rfl
  · cases hq : split₁ q with
    | inl oq =>
      rw [hA_outer q oq hq, routeCorrupt_handle_inr_inr, routeCorrupt_handle_inr_inr,
        hybridWrapWith_handle_inr_inl hlift₁_map hq sρ,
        hybridWrapWith_handle_inr_inl hlift₂_map (hsplit_outer oq) sρ]
      dsimp only [protocolSpec, netSpec, OracleSpec.sum, Sum.elim]
      rw [Machine.runFrom_map, Machine.runFrom_map, hB_lift]
      simp only [Functor.map_map]
      rfl
    | inr sq =>
      rw [hA_sub q sq hq, routeCorrupt_handle_inr_inr, hybridWrapWith_handle_inr_inr hq sρ]
      dsimp only [protocolSpec, netSpec, OracleSpec.sum, Sum.elim]
      rw [Machine.runFrom_map, Machine.runFrom_map]
      simp only [Functor.map_map]
      rfl

/-- Behind a closed machine, the order in which two independent initial states are sampled does
not change the output distribution. -/
private theorem eval_run_sample_bind_swap {ιJ : Type} {J : ιJ → Type} {σ τ : Type}
    (R : Machine OracleSpec.empty J) (p : ProbComp σ) (q : ProbComp τ)
    (k : τ × σ → ProbOracleComp J α) :
    (R.run (ProbOracleComp.sample (do
        let a ← p
        let b ← q
        return (b, a)) >>= k)).eval =
      (R.run (ProbOracleComp.sample (do
        let b ← q
        let a ← p
        return (a, b)) >>= fun s => k s.swap)).eval := by
  simp only [Machine.run, Machine.link, Machine.runFrom_bind, Machine.runFrom_sample,
    bind_map_left, map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
    Prod.swap_prod_mk, ProbComp.eval_bind]
  congr 1 with sR : 1
  exact PMF.bind_comm _ _ _

variable (C : Finset (Fin n))
  (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
  (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))

/-- One activation of the composed simulator in front of the routed hybrid protocol is one
activation of the routed hybrid protocol in front of the subroutine simulator, with the two states
swapped. -/
private theorem handle_swap
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (sρ : M.State) (sS : S.State) :
    Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (hybridWrap (NQ := RoutedNetQ n SubIn NQ₂)
        (NR := RoutedNetR SubOut NR₂) M)).runFrom
          (((liftAdversary (n := n) (In := In) (Out := Out) (hybridSimMachine S)).handle q).run
            sS) sρ =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (liftAdversary (n := n) (In := SubIn) (Out := SubOut) S).runFrom
          (((routeCorrupt C (hybridWrap (NQ := RoutedNetQ n SubIn NQ₁)
            (NR := RoutedNetR SubOut NR₁) M)).handle q).run sρ) sS) := by
  dsimp only [hybridWrap]
  let R₂ := routeCorrupt C (hybridWrapWith (NR := RoutedNetR SubOut NR₂)
    liftParty (fun x => x) (queryAdv (AdvQ := RoutedNetQ n SubIn NQ₂)) M)
  refine routeCorrupt_hybridWrapWith_handle_swap
    liftParty_map liftParty_map Sum.inl (fun _ => rfl)
    (fun q => R₂.runFrom (((liftAdversary (hybridSimMachine S)).handle q).run sS) sρ)
    (fun p => runFrom_liftAdversary_liftParty S p sS)
    (fun p => runFrom_liftAdversary_handle_inl R₂ (hybridSimMachine S) p sS sρ)
    (fun p => runFrom_liftRight_lift_map_query R₂ (.inl p) outerReply sS sρ) ?_ ?_ q
  · rintro _ oq rfl
    exact runFrom_liftRight_lift_map_query R₂ (.inr (.inl oq)) outerReply sS sρ
  · rintro _ sq rfl
    exact (congrArg (fun p => R₂.runFrom (liftNet p) sρ)
        (hybridSimMachine_handle_inr_inr S sq sS)).trans <|
      (congrArg (R₂.runFrom · sρ) (Machine.liftRightProgram_map _ _ _)).trans <|
      (Machine.runFrom_map R₂ _ _ sρ).trans <|
      (congrArg _ (runFrom_routeCorrupt_hybridWrapWith_liftNet_sub C Sum.inr _root_.id
        (fun _ => rfl) ((S.handle sq).run sS) sρ)).trans <|
      (Functor.map_map _ _ _).trans
        (congrArg _ (Machine.runFrom_query (liftAdversary S) (.inr sq) sS)).symm

/-- Linking a program against `X₁.comp Y₁`, or against `Y₂.comp X₂` with the component state
spaces reversed via `fX` and `fY`, gives the same closed behaviour behind any closed machine `R`,
provided `fX <$> X₂.init = X₁.init`, `fY <$> Y₂.init = Y₁.init`, and the activations agree under
`(fX s.2, fY s.1)`. -/
theorem eval_run_link_swap {ιI ιJ₁ ιJ₂ ιE α : Type}
    {I : ιI → Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type} {E : ιE → Type}
    (X₁ : Machine J₁ E) (Y₁ : Machine I J₁)
    (Y₂ : Machine J₂ E) (X₂ : Machine I J₂)
    (fX : X₂.State → X₁.State) (fY : Y₂.State → Y₁.State)
    (hX : fX <$> X₂.init = X₁.init) (hY : fY <$> Y₂.init = Y₁.init)
    (hswap : ∀ q (s : (Y₂.comp X₂).State),
      ((X₁.comp Y₁).handle q).run (fX s.2, fY s.1) =
        Prod.map _root_.id (fun s => (fX s.2, fY s.1)) <$> ((Y₂.comp X₂).handle q).run s)
    (R : Machine OracleSpec.empty I) (Z : ProbOracleComp E α) :
    (R.run ((X₁.comp Y₁).link Z)).eval = (R.run ((Y₂.comp X₂).link Z)).eval := by
  let A := X₁.comp Y₁
  let B := Y₂.comp X₂
  have hB : B.link Z = ProbOracleComp.sample B.init >>=
      fun s => Prod.fst <$> A.runFrom Z (fX s.2, fY s.1) :=
    bind_congr fun s => by
      rw [Machine.runFrom_map_state A B (fun s => (fX s.2, fY s.1)) hswap Z s, Functor.map_map]
      rfl
  have hA : A.link Z =
      ProbOracleComp.sample (do let a ← Y₂.init; let b ← X₂.init; return (b, a)) >>=
        fun s => Prod.fst <$> A.runFrom Z (fX s.1, fY s.2) := by
    dsimp only [A, Machine.link, Machine.comp]
    rw [← hY, ← hX]
    simp only [← bind_pure_comp, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
      bind_assoc, pure_bind]
  rw [hA, hB]
  exact eval_run_sample_bind_swap R Y₂.init X₂.init
    (fun s => Prod.fst <$> A.runFrom Z (fX s.1, fY s.2))

end Swap

/-- Running `ρ^φ` with the composed simulator `hybridSim S` has the same output distribution as
running `φ` with `S` and the hybrid protocol absorbed into the environment. -/
theorem eval_exec_compose_hybridSim (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) (RoutedNetQ n SubIn NQ₂)
      (RoutedNetR SubOut NR₂)) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) (κ : ℕ) (z : List Bool) :
    (exec (compose ρ φ) (hybridSim S) C Z κ z).eval =
      (exec φ S C (absorbHybrid C ρ Z) κ z).eval := by
  simp only [exec, execMachine, compose, corruptRouter_comp, hybridSim, absorbHybrid,
    Machine.run_comp]
  rw [← Machine.link_comp, ← Machine.link_comp]
  refine eval_run_link_swap (liftAdversary (n := n) (In := In) (Out := Out)
      (hybridSimMachine (S κ C)))
    (routeCorrupt C (hybridWrap (NQ := RoutedNetQ n SubIn NQ₂)
      (NR := RoutedNetR SubOut NR₂) (ρ κ C)))
    (routeCorrupt C (hybridWrap (NQ := RoutedNetQ n SubIn NQ₁)
      (NR := RoutedNetR SubOut NR₁) (ρ κ C)))
    (liftAdversary (n := n) (In := SubIn) (Out := SubOut) (S κ C))
    _root_.id _root_.id (id_map _) (id_map _) ?_ _ _
  exact fun q s => handle_swap C (ρ κ C) (S κ C) q s.1 s.2

/-- The advantage of an environment against `ρ^π` with the dummy adversary and `ρ^φ` with the
composed simulator is the advantage of the absorbed environment against `π` with the dummy adversary
and `φ` with the subroutine simulator. -/
theorem advantage_compose (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) (RoutedNetQ n SubIn NQ₂)
      (RoutedNetR SubOut NR₂)) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) (κ : ℕ) (z : List Bool) :
    advantage (compose ρ π) (compose ρ φ) (dummyAdversary n _ _) (hybridSim S) C Z κ z =
      advantage π φ (dummyAdversary n _ _) S C (absorbHybrid C ρ Z) κ z := by
  rw [advantage, advantage, exec_compose_dummy, eval_exec_compose_hybridSim]

/-! ### Budgets -/

/-- Lifting to the party port makes the same number of calls. -/
theorem isQueryBounded_liftParty {program : ProbOracleComp (partySpec n In Out) α} {m : ℕ}
    (h : program.IsQueryBounded m) :
    (liftParty (NetQ := NetQ) (NetR := NetR) program).IsQueryBounded m :=
  h.interpret fun | .inl _ => .query _ | .inr _ => .query _

/-- Lifting to the composed network port makes the same number of calls. -/
private theorem isQueryBounded_liftSubNet
    {program : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α}
    {m : ℕ} (h : program.IsQueryBounded m) :
    (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) program).IsQueryBounded
      m :=
  h.interpret fun
    | .inl _ => .query _
    | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-- Wrapping a hybrid protocol with `t` calls per activation gives at most `t + 1` calls per
activation: a query for the subroutine's network port is one call. -/
theorem isBounded_hybridWrap
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)} {t : ℕ}
    (h : M.IsBounded t) : (hybridWrap (NQ := NQ) (NR := NR) M).IsBounded (t + 1) :=
  isBounded_hybridWrapWith h (fun hp => isQueryBounded_liftParty hp)
    (fun f p => liftParty_map f p) (fun _ => .query _)

/-- Corruption routing adds no call. -/
theorem isBounded_routeCorrupt {ιI : Type} {I : ιI → Type} (C : Finset (Fin n))
    {P : Machine I (protocolSpec n In Out NetQ NetR)} {t : ℕ} (h : P.IsBounded t) :
    (routeCorrupt C P).IsBounded t := by
  refine ⟨h.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · erw [routeCorrupt_handle_inl]
    split_ifs
    exacts [.pure _ _, h.2 _ s]
  · erw [routeCorrupt_handle_inr_inl]
    split_ifs
    exacts [(OracleComp.isCostBounded_map_iff _ _ _).mpr (h.2 _ s), .pure _ _]
  · erw [routeCorrupt_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h.2 _ s)

/-- Absorbing a hybrid protocol with budget `pρ` into an environment with budget `pZ` gives an
environment with budget `absorbPoly pZ pρ`. -/
theorem absorbHybrid_polyBounded (C : Finset (Fin n))
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))} {pρ pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    (absorbHybrid C ρ Z).PolyBounded (absorbPoly pZ pρ) := fun κ z =>
  (Machine.isQueryBounded_link (isBounded_routeCorrupt C (isBounded_hybridWrap (hρ κ C)))
    (hZ κ z)).mono (eval_absorbPoly pZ pρ κ).ge

/-- The composed simulator of a subroutine simulator with budget `pS` has budget `pS + 1`. -/
theorem hybridSim_polyBounded
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) (RoutedNetQ n SubIn NQ₂)
      (RoutedNetR SubOut NR₂)} {pS : Polynomial ℕ} (hS : S.PolyBounded pS) :
    (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (pS + 1) := fun κ C => by
  rw [Polynomial.eval_add, Polynomial.eval_one]
  refine ⟨(hS κ C).1.mono (Nat.le_succ _), fun q s => ?_⟩
  rcases q with p | q | q
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query
      (E := netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inl p) outerReply s).mono (by omega)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query
      (E := netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inr (.inl q)) outerReply s).mono
      (by omega)
  · erw [hybridSimMachine_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isQueryBounded_liftSubNet ((hS κ C).2 q s)).mono (Nat.le_succ _))

/-- Subroutine replacement preserves polynomial budgets. -/
theorem compose_polyBounded {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {σ : Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ)
    (hσ : σ.PolyBounded pσ) : (compose ρ σ).PolyBounded ((pρ + 1) * (pσ + 1) + pσ) :=
  fun κ C => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    exact (isBounded_hybridWrap (NQ := RoutedNetQ n SubIn NQ) (NR := RoutedNetR SubOut NR)
      (hρ κ C)).comp (isBounded_routeCorrupt C (hσ κ C))

/-! ### The composition theorem -/

variable {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}

/-- Composition for `EmulatesDummyWithin`, this library's novel call-bounded, fixed-`n`-party,
port-model emulation of the dummy adversary, a step toward Canetti's computational UC composition
theorem but not that theorem (#6043): if `S` simulates the dummy adversary of `π` in `φ` with
budget `pD` and error `ε`, then the composed simulator simulates the dummy adversary of `ρ^π` in
`ρ^φ` with budget `pD + 1` and error `ε` evaluated at the absorbed environment's budget
`absorbPoly pZ pρ`. -/
theorem EmulatesDummyWithin.compose {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (compose ρ π) (compose ρ φ) (pD + 1) (fun pZ => ε (absorbPoly pZ pρ)) := by
  obtain ⟨S, hS, hadv⟩ := h
  exact ⟨hybridSim S, hybridSim_polyBounded hS, fun C Z pZ hZ κ z =>
    (advantage_compose ..).trans_le (hadv C _ _ (absorbHybrid_polyBounded C hρ hZ) κ z)⟩

/-- Concrete composition for `EmulatesWithin`, this library's novel call-bounded, fixed-`n`-party,
port-model emulation notion, a step toward Canetti's computational UC composition theorem but not
that theorem (#6043): if `π` emulates `φ` with simulator overhead `g` and error `ε`, then `ρ^π`
emulates `ρ^φ` with the overhead below and error `ε 1` evaluated at the environment budget that
absorbs both the adversary and the hybrid protocol. -/
theorem EmulatesWithin.compose {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (hρ : ρ.PolyBounded pρ)
    (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (compose ρ π) (compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) :=
  (h.emulatesDummyWithin_comp.compose hρ).emulatesWithin

/-- Composition for `Emulates`, this library's novel call-bounded, fixed-`n`-party, port-model
emulation notion, which is related to but is not UC emulation (Definition 9 of [Canetti2020]): a
step toward the computational UC composition theorem, Theorem 3 of Section 2.3, but not that
theorem (#6043; see the module docstring for the model). If `π` emulates `φ`, then `ρ^π` emulates
`ρ^φ` for every hybrid protocol `ρ` with a polynomial budget. -/
theorem Emulates.compose {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (h : Emulates π φ) :
    Emulates (compose ρ π) (compose ρ φ) := by
  rw [emulates_iff_emulatesDummy] at h ⊢
  obtain ⟨S, pD, hS, hadv⟩ := h
  refine ⟨hybridSim S, pD + 1, hybridSim_polyBounded hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbPoly pZ pρ)
  exact ⟨ν, hν, fun C Z hZ κ z =>
    (advantage_compose ..).trans_le (hbound C _ (absorbHybrid_polyBounded C hρ hZ) κ z)⟩

/-- Replacing an ideal functionality by a protocol that realizes it in the sense of `Realizes`,
this library's novel call-bounded, fixed-`n`-party, port-model notion: a step after corollary (a)
of Theorem 3 of Section 2.3 of [Canetti2020], not that corollary (#6043). If `π` realizes `F`, then
`ρ^π` emulates the `F`-hybrid protocol `ρ^F` in the sense of `Emulates`. -/
theorem Realizes.compose {BackQ BackR : Type} {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR} {pρ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (h : Realizes π F) :
    Emulates (compose ρ π) (compose ρ F.toProtocol) :=
  Emulates.compose hρ h

/-- Modular protocol design for `Realizes`, this library's novel call-bounded, fixed-`n`-party,
port-model notion: a step after corollary (b) of Theorem 3 of Section 2.3 of [Canetti2020], not
that corollary (#6043). If `ρ^F` realizes `G` in the `F`-hybrid model and `π` realizes `F`, then
`ρ^π` realizes `G`. -/
theorem Realizes.compose_trans {BackQ BackR GQ GR : Type} {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR} {G : IdealFunctionality n In Out GQ GR}
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hπ : Realizes π F)
    (hρG : Realizes (UC.compose ρ F.toProtocol) G) : Realizes (UC.compose ρ π) G :=
  (hπ.compose hρ).trans hρG

/-- Concrete modular protocol design for `RealizesWithin`, this library's novel call-bounded,
fixed-`n`-party, port-model notion: a step after corollary (b) of Theorem 3 of Section 2.3 of
[Canetti2020], not that corollary (#6043). If `ρ^F` realizes `G` with overhead `g'` and error `ε'`,
and `π` realizes `F` with overhead `g` and error `ε`, then `ρ^π` realizes `G`. -/
theorem RealizesWithin.compose_trans {BackQ BackR GQ GR : Type}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR} {G : IdealFunctionality n In Out GQ GR}
    {pρ g g' : Polynomial ℕ} {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : RealizesWithin π F g ε)
    (hρG : RealizesWithin (UC.compose ρ F.toProtocol) G g' ε') :
    RealizesWithin (UC.compose ρ π) G
      (g'.comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ) κ +
        ε' ((compSimPoly (g.comp (Polynomial.X + 1) + 1)).comp (Polynomial.X + pA)) pZ κ) :=
  (EmulatesWithin.compose hρ hπ).trans hρG

end Cslib.Crypto.Protocols.UC
