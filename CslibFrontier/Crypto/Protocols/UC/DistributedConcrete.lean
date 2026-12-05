/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DistributedProtocol
public import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Statistical replacement inside distributed protocols

A `DistributedProtocol` is given by four samplers: the initial state of each party, the initial
network state, the input activation of a party and the network activation. This module shows that
replacing these samplers by statistically close ones changes the static-corruption execution of
the compiled protocol by a concrete amount, stated on the samplers themselves.

Let `fP` and `fN` map the party and network states of `P₁` to those of `P₂`. If each party's
initial state is `εP`-close, the initial network state is `εN`-close, and every input and network
activation is `ε`-close, all along these maps, then `P₁.toProtocol` emulates `P₂.toProtocol` with
the dummy adversary as its own simulator and error `n * εP κ + εN κ + pZ κ * ε κ` against
environments with call bound `pZ κ`. The `n` initial party states are independent, so their errors
add; an activation touches one party's state and the network state, so each query costs `ε`.

The bound `pZ κ` of `Environment.PolyBounded` counts all calls of the environment, its private
samples included, while only its queries reach the protocol. The error is stated in that coarser
count; `UC.MachineClosenessConcrete` has the statements that count queries directly.

The statements are statistical and use no computational assumption. Only the static compilation
`DistributedProtocol.toProtocol` is treated; the snapshot-adaptive compilation
`DistributedProtocol.toAdaptive` is not.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DistributedState.map`: apply maps to the party states and the network
  state.

## Main results

* `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_toMachine_init`: the initial states of the
  compiled machines are `n * εP + εN`-close.
* `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_closeEval_toMachine_handle`: the
  activations of the compiled machines are `ε`-close.
* `Cslib.Crypto.Protocols.UC.DistributedProtocol.emulatesDummyWithin_toProtocol`: statistical
  emulation of the compiled static protocols.

## References

These bounds are original infrastructure for `UC.DistributedProtocol` (#11047, #8377).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal NNReal

/-- Apply `f` to every party state and `g` to the network state. -/
@[expose] def DistributedState.map {n : ℕ} {A A' B B' : Type} (f : A → A') (g : B → B')
    (s : DistributedState n A B) : DistributedState n A' B' :=
  ⟨fun i => f (s.parties i), g s.net⟩

namespace DistributedProtocol

variable {n : ℕ} {In Out NetQ NetR : Type} (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
  (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)

/-- The law of the initial state of the compiled machine: independent party states, then the
network state. -/
private theorem eval_toMachine_init (P : DistributedProtocol n In Out NetQ NetR) (κ : ℕ) :
    ((P.toMachine κ).init.eval : PMF (DistributedState n P.PartyState P.NetState)) =
      (PMF.piFin fun i => (P.initParty κ i).eval).bind fun ps =>
        (P.initNet κ).eval.bind fun ns => PMF.pure ⟨ps, ns⟩ := by
  change ProbComp.eval ((OracleComp.pi (P.initParty κ)) >>= fun parties =>
    P.initNet κ >>= fun net =>
      pure (⟨parties, net⟩ : DistributedState n P.PartyState P.NetState)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_eq_piFin]
  rfl

/-- **Close initial states.** If each party's initial state is `εP`-close and the initial network
state is `εN`-close, along `fP` and `fN`, then the initial states of the compiled machines are
`n * εP + εN`-close. -/
theorem closeTo_toMachine_init (κ : ℕ) {εP εN : ℝ≥0∞}
    (hP : ∀ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval εP)
    (hN : CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval εN) :
    CloseTo ((P₁.toMachine κ).init.eval.map (DistributedState.map fP fN))
      (P₂.toMachine κ).init.eval (n * εP + εN) := by
  have hpi : CloseTo ((PMF.piFin fun i => (P₁.initParty κ i).eval).map fun v j => fP (v j))
      (PMF.piFin fun i => (P₂.initParty κ i).eval) (n * εP) := by
    rw [← PMF.piFin_map]
    exact CloseTo.piFin hP
  have h := hpi.bind
    (f := fun ps => ((P₁.initNet κ).eval.map fN).bind fun ns =>
      PMF.pure (⟨ps, ns⟩ : DistributedState n P₂.PartyState P₂.NetState))
    (g := fun ps => (P₂.initNet κ).eval.bind fun ns => PMF.pure ⟨ps, ns⟩)
    fun ps _ => hN.bind_left _
  have h' : CloseTo
      (((PMF.piFin fun i => (P₁.initParty κ i).eval).bind fun ps =>
        (P₁.initNet κ).eval.bind fun ns =>
          PMF.pure (⟨ps, ns⟩ : DistributedState n P₁.PartyState P₁.NetState)).map
        (DistributedState.map fP fN))
      ((PMF.piFin fun i => (P₂.initParty κ i).eval).bind fun ps =>
        (P₂.initNet κ).eval.bind fun ns => PMF.pure ⟨ps, ns⟩) (n * εP + εN) := by
    simp only [PMF.bind_map, Function.comp_def] at h
    simp only [PMF.map_bind, PMF.pure_map]
    exact h
  rw [eval_toMachine_init P₁, eval_toMachine_init P₂]
  exact h'

/-- The law of an input activation of the compiled machine. -/
private theorem closeEval_toMachine_handle_inl (P : DistributedProtocol n In Out NetQ NetR)
    (κ : ℕ) (i : Fin n) (x : In) (s : DistributedState n P.PartyState P.NetState) :
    Machine.closeEval (((P.toMachine κ).handle (.inl (i, x))).run s) =
      ((P.onInput κ i x).run (s.parties i, s.net)).eval.map fun r =>
        (r.1, ⟨Function.update s.parties i r.2.1, r.2.2⟩) := by
  change Machine.closeEval (ProbOracleComp.sample ((P.onInput κ i x).run (s.parties i, s.net))
    >>= fun (out, (ps', ns')) =>
      pure (out, (⟨Function.update s.parties i ps', ns'⟩ :
        DistributedState n P.PartyState P.NetState))) = _
  rw [Machine.closeEval_bind, Machine.closeEval_sample, ← PMF.bind_pure_comp]
  rfl

/-- The law of a network activation of the compiled machine. -/
private theorem closeEval_toMachine_handle_inr (P : DistributedProtocol n In Out NetQ NetR)
    (κ : ℕ) (q : NetQ) (s : DistributedState n P.PartyState P.NetState) :
    Machine.closeEval (((P.toMachine κ).handle (.inr q)).run s) =
      ((P.onNet κ q).run s.net).eval.map fun r => (r.1, ⟨s.parties, r.2⟩) := by
  change Machine.closeEval (ProbOracleComp.sample ((P.onNet κ q).run s.net)
    >>= fun (r, ns') =>
      pure (r, (⟨s.parties, ns'⟩ : DistributedState n P.PartyState P.NetState))) = _
  rw [Machine.closeEval_bind, Machine.closeEval_sample, ← PMF.bind_pure_comp]
  rfl

/-- **Close activations.** If every input activation and every network activation is `ε`-close
along `fP` and `fN`, then every activation of the compiled machines is `ε`-close along
`DistributedState.map fP fN`. -/
theorem closeTo_closeEval_toMachine_handle (κ : ℕ) {ε : ℝ≥0∞}
    (hIn : ∀ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval ε)
    (hNet : ∀ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval ε)
    (q : (Fin n × In) ⊕ NetQ) (s : DistributedState n P₁.PartyState P₁.NetState) :
    CloseTo
      ((Machine.closeEval (((P₁.toMachine κ).handle q).run s)).map
        (Prod.map id (DistributedState.map fP fN)))
      (Machine.closeEval (((P₂.toMachine κ).handle q).run (DistributedState.map fP fN s))) ε := by
  rcases q with ⟨i, x⟩ | q
  · have key : (((P₁.onInput κ i x).run (s.parties i, s.net)).eval.map fun r =>
        (r.1, (⟨Function.update s.parties i r.2.1, r.2.2⟩ :
          DistributedState n P₁.PartyState P₁.NetState))).map
          (Prod.map id (DistributedState.map fP fN)) =
        (((P₁.onInput κ i x).run (s.parties i, s.net)).eval.map
          (Prod.map id (Prod.map fP fN))).map fun r =>
            (r.1, (⟨Function.update (fun j => fP (s.parties j)) i r.2.1, r.2.2⟩ :
              DistributedState n P₂.PartyState P₂.NetState)) := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext r
      exact Prod.ext rfl (DistributedState.ext (Function.comp_update fP s.parties i r.2.1) rfl)
    erw [closeEval_toMachine_handle_inl P₁, closeEval_toMachine_handle_inl P₂, key]
    exact (hIn i x (s.parties i) s.net).map _
  · erw [closeEval_toMachine_handle_inr P₁, closeEval_toMachine_handle_inr P₂, PMF.map_comp]
    have h := (hNet q s.net).map fun r =>
      (r.1, (⟨fun j => fP (s.parties j), r.2⟩ : DistributedState n P₂.PartyState P₂.NetState))
    rwa [PMF.map_comp] at h

/-- **Statistical emulation of distributed protocols.** Let the samplers of `P₁` be close to those
of `P₂` along `fP` and `fN` at every security parameter: party initialization by `εP κ`, network
initialization by `εN κ`, and every activation by `ε κ`. Then `P₁.toProtocol` emulates
`P₂.toProtocol` with the dummy adversary as its own simulator, with error
`n * εP κ + εN κ + pZ κ * ε κ` against environments with call bound `pZ κ`, which counts their
private samples as well as their queries. No computational assumption is used. -/
theorem emulatesDummyWithin_toProtocol {εP εN ε : ℕ → ℝ≥0}
    (hP : ∀ κ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP κ))
    (hN : ∀ κ, CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval (εN κ))
    (hIn : ∀ κ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval (ε κ))
    (hNet : ∀ κ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval (ε κ)) :
    EmulatesDummyWithin P₁.toProtocol P₂.toProtocol 1
      (fun pZ κ => n * εP κ + εN κ + pZ.eval κ * ε κ) :=
  emulatesDummyWithin_of_closeTo_handle (π₁ := P₁.toProtocol) (π₂ := P₂.toProtocol)
    (fun _ _ => DistributedState.map fP fN)
    (fun κ _ => (closeTo_toMachine_init P₁ P₂ fP fN κ (hP κ) (hN κ)).mono (le_of_eq (by
      simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast])))
    (fun κ _ => closeTo_closeEval_toMachine_handle P₁ P₂ fP fN κ (hIn κ) (hNet κ))

end DistributedProtocol

end Cslib.Crypto.Protocols.UC
