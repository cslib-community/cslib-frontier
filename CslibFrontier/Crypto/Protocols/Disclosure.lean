/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Statistical simulation from private tests

A disclosure describes what a client sees and what an online simulator is allowed to see.
Coins are a parameter of the real program. Supply their joint law *after* composing programs.
This makes it possible to reason about calls that consume arbitrarily correlated coins.

## Main definitions

* `Cslib.Crypto.Disclosure`, `Disclosure.round`, `Disclosure.seq`: a round releases a function
  of its input to the simulator. The next input may depend on the reply.
* `Disclosure.Private`: one strategy for all client inputs, including adaptive plans.
* `Disclosure.Probe`: a private test whose decoded value has a known law on every ideal reply.

## Main results

* `Disclosure.Probe.private_iff`: when the reference source admits perfect simulation, privacy
  with error at most ε is exactly closeness to that source at the same ε.
* `Disclosure.Probe.together`: simultaneous releases with an unrestricted joint simulator.
* `Disclosure.Probe.seq`: independent tests compose even though the simulator can use the
  entire preceding public history and the real source need not factor.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped ENNReal

universe u v w z

/-- A statistical experiment with client input `X`, effective coins `R`, reply `V` and
public history `H`. The client may itself be a contingent plan. The simulator receives
only the releases specified by the constructors. `congr` lets a test hide its private
input by fixing the public history for every possible reply. -/
structure Disclosure (X R V : Type u) (H : Type v) where
  /-- Real transcript for a fixed choice of coins. -/
  view : X → R → V
  /-- Public history available to later simulators, in addition to the transcript. -/
  release : X → V → H
  /-- Admissible simulator strategies. -/
  Strategy : Type (max u v)
  /-- Law of the simulated transcript, given the client's plan. -/
  ideal : Strategy → X → PMF V
  /-- Plans with identical public behavior induce identical simulated laws. -/
  congr : ∀ s x y, (∀ v, release x v = release y v) → ideal s x = ideal s y

namespace Disclosure

variable {X R V Y T W : Type u} {H : Type v} {J : Type w}

/-- The simulator knows only the declared leakage and can randomize its answer arbitrarily. -/
@[expose] def round (leak : X → H) (send : X → R → V) : Disclosure X R V H where
  view := send
  release x _ := leak x
  Strategy := H → PMF V
  ideal s x := s (leak x)
  congr s x _ h := congrArg s (h (s (leak x)).support_nonempty.choose)

/-- One simulator must work on every input. The error is total variation on the full reply. -/
@[expose] def Private (P : Disclosure X R V H) (μ : PMF R) (ε : ℝ≥0∞) : Prop :=
  ∃ s, ∀ x, CloseTo (μ.map (P.view x)) (P.ideal s x) ε

/-- Two simultaneous sends. A single simulator sees both releases and may correlate both
answers arbitrarily. This differs from a sequence in which it must commit to the first reply. -/
@[expose] def together (l : X → H) (f : X → R → V) (m : Y → J) (g : Y → T → W) :
    Disclosure (X × Y) (R × T) (V × W) (H × J) :=
  round (Prod.map l m) (fun x => Prod.map (f x.1) (g x.2))

/-- The second input is chosen after seeing the first reply. The simulator for the
second stage knows the first public history and the first reply, never the private plan. -/
@[expose] noncomputable def seq (P : Disclosure X R V H) (Q : Disclosure Y T W J) :
    Disclosure (X × (V → Y)) (R × T) (V × W) (H × J) where
  view x k :=
    let v := P.view x.1 k.1
    (v, Q.view (x.2 v) k.2)
  release x v := (P.release x.1 v.1, Q.release (x.2 v.1) v.2)
  Strategy := P.Strategy × (H → V → Q.Strategy)
  ideal s x := (P.ideal s.1 x.1).bind fun v =>
    (Q.ideal (s.2 (P.release x.1 v) v) (x.2 v)).map (Prod.mk v)
  congr s x y h := by
    have fst (v : V) : P.release x.1 v = P.release y.1 v :=
      congrArg Prod.fst (h (v, (Q.ideal (s.2 (P.release x.1 v) v) (x.2 v)).support_nonempty.choose))
    rw [P.congr _ _ _ fst]
    congr 1 with v
    rw [fst, Q.congr _ (x.2 v) (y.2 v) (fun w => congrArg Prod.snd (h (v, w)))]

variable {P : Disclosure X R V H} {Q : Disclosure Y T W J}
  {μ ν : PMF R} {ρ : PMF T} {ε δ : ℝ≥0∞}

/-- Independent calls add errors, even for an adaptive second input. -/
theorem Private.seq (hp : P.Private μ ε) (hq : Q.Private ρ δ) :
    (P.seq Q).Private (μ.bind fun r => ρ.map (Prod.mk r)) (ε + δ) := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  refine ⟨⟨s, fun _ _ => t⟩, fun x => ?_⟩
  have hd := (hs x.1).bind (f := fun v => (ρ.map (Q.view (x.2 v))).map (Prod.mk v))
    (fun v _ => (ht (x.2 v)).map (Prod.mk v))
  simpa only [Disclosure.seq, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hd

/-- Rebracketing three calls preserves privacy for every joint law. A client on the
right chooses a whole two-stage plan after the first reply. On the left this is exactly
a choice of the second input and a function of both replies. The same currying works
for the simulator, with public histories in place of client inputs. -/
theorem seq_assoc {Z U A : Type u} {K : Type z} {D : Disclosure Z U A K}
    {π : PMF ((R × T) × U)} :
    ((P.seq Q).seq D).Private π ε ↔
      (P.seq (Q.seq D)).Private (π.map (Equiv.prodAssoc R T U)) ε := by
  constructor
  · rintro ⟨⟨⟨s, t⟩, d⟩, h⟩
    refine ⟨⟨s, fun a v => (t a v, fun b w => d (a, b) (v, w))⟩, fun x => ?_⟩
    have hc := (h ((x.1, fun v => (x.2 v).1), fun vw => (x.2 vw.1).2 vw.2)).map
      (Equiv.prodAssoc V W A)
    simpa only [seq, PMF.map_comp, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def,
      Equiv.prodAssoc_apply] using hc
  · rintro ⟨⟨s, t⟩, h⟩
    refine ⟨⟨(s, fun a v => (t a v).1), fun ab vw => (t ab.1 vw.1).2 ab.2 vw.2⟩, fun x => ?_⟩
    have hc := (h (x.1.1, fun v => (x.1.2 v, fun w => x.2 (v, w)))).map
      (Equiv.prodAssoc V W A).symm
    simpa only [seq, PMF.map_comp, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply] using hc

variable {l : X → H} {f : X → R → V} {m : Y → J} {g : Y → T → W}

/-- An online simulator also suffices for simultaneous releases, by testing constant
continuations. This implication does not require independent coins or probes. -/
theorem Private.together {π : PMF (R × T)}
    (hp : ((round l f).seq (round m g)).Private π ε) :
    (Disclosure.together l f m g).Private π ε := by
  obtain ⟨s, hs⟩ := hp
  exact ⟨fun h => (s.1 h.1).bind fun v => (s.2 h.1 v h.2).map (Prod.mk v),
    fun x => hs (x.1, fun _ => x.2)⟩

/-- A test samples a private challenge, sends it as a client input, then decodes the reply.
The test fixes the public behavior and recovers the effective coins for every real execution.
Against *any fixed reply*, including invalid replies, decoding instead gives the law `ν`. -/
structure Probe (P : Disclosure X R V H) (ν : PMF R) where
  /-- Private challenge space, possibly smaller than the space of client strategies. -/
  Seed : Type u
  /-- Distribution of the private challenge. -/
  draw : PMF Seed
  /-- Client strategy selected by the challenge. -/
  ask : Seed → X
  /-- Decode a reply using the challenge. -/
  read : Seed → V → R
  /-- The challenge does not influence any release along a fixed transcript. -/
  hidden : ∀ a b v, P.release (ask a) v = P.release (ask b) v
  /-- Decode the actual coins, even when their law is unknown. -/
  recover : ∀ a r, read a (P.view (ask a) r) = r
  /-- Every fixed reply decodes to the same reference law. -/
  blind : ∀ v, draw.map (fun a => read a v) = ν

namespace Probe

/-- Against any simulator, the decoded law is the reference law. -/
theorem ideal_eq (p : P.Probe ν) (s : P.Strategy) :
    (p.draw.bind fun a => (P.ideal s (p.ask a)).map (p.read a)) = ν := by
  obtain ⟨b, _⟩ := p.draw.support_nonempty
  have h (a) := P.congr s _ _ (p.hidden a b)
  simp only [h, PMF.map]
  rw [PMF.bind_comm]
  exact (congrArg (P.ideal s (p.ask b)).bind (funext p.blind)).trans (PMF.bind_const _ _)

/-- The probe converts *any* successful simulation into the same bound on the source. -/
theorem closeTo (p : P.Probe ν) (hp : P.Private μ ε) : CloseTo μ ν ε := by
  obtain ⟨s, hs⟩ := hp
  have hd := CloseTo.bind_right p.draw (fun a _ => (hs (p.ask a)).map (p.read a))
  have hid : μ.map (fun x => x) = μ := μ.map_id
  simpa only [PMF.map_comp, Function.comp_def, p.recover, hid, PMF.bind_const, p.ideal_eq] using hd

/-- Exact for every tolerance, including zero. The same reference simulator works on all
sources satisfying the bound. The converse allows a different simulator for each source. -/
theorem private_iff (p : P.Probe ν) (hν : P.Private ν 0) :
    P.Private μ ε ↔ CloseTo μ ν ε := by
  refine ⟨p.closeTo, fun h => ?_⟩
  obtain ⟨s, hs⟩ := hν
  exact ⟨s, fun x => eq_of_closeTo_zero (hs x) ▸ h.map (P.view x)⟩

private theorem blind_pair (p : P.Probe ν) (q : Q.Probe ρ) (v : V × W) :
    (p.draw.bind fun a => q.draw.map (Prod.mk a)).map
      (fun a => (p.read a.1 v.1, q.read a.2 v.2)) = ν.bind fun r => ρ.map (Prod.mk r) := by
  conv_rhs => rw [← p.blind v.1, ← q.blind v.2, PMF.bind_map]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- A product of hidden tests remains hidden from the online simulator. The converse only
needs constant continuations while the forward privacy guarantee covers adaptive clients. -/
noncomputable def seq (p : P.Probe ν) (q : Q.Probe ρ) :
    (P.seq Q).Probe (ν.bind fun r => ρ.map (Prod.mk r)) where
  Seed := p.Seed × q.Seed
  draw := p.draw.bind fun a => q.draw.map (Prod.mk a)
  ask a := (p.ask a.1, fun _ => q.ask a.2)
  read a v := (p.read a.1 v.1, q.read a.2 v.2)
  hidden _ _ _ := Prod.ext (p.hidden ..) (q.hidden ..)
  recover _ _ := Prod.ext (p.recover ..) (q.recover ..)
  blind := p.blind_pair q

/-- Pair the tests for simultaneous sends. Hiding both releases makes the converse
valid even against a joint simulator that need not factor. -/
noncomputable def together (p : (round l f).Probe ν) (q : (round m g).Probe ρ) :
    (Disclosure.together l f m g).Probe (ν.bind fun r => ρ.map (Prod.mk r)) where
  Seed := p.Seed × q.Seed
  draw := p.draw.bind fun a => q.draw.map (Prod.mk a)
  ask a := (p.ask a.1, q.ask a.2)
  read a v := (p.read a.1 v.1, q.read a.2 v.2)
  hidden a b v := Prod.ext (p.hidden a.1 b.1 v.1) (q.hidden a.2 b.2 v.2)
  recover _ _ := Prod.ext (p.recover ..) (q.recover ..)
  blind := p.blind_pair q

/-- For two rounds with probes and perfect reference simulations, allowing the client
to react to the first reply and forcing the simulator to answer online costs exactly zero.
The real source can be any joint law, even with incorrect marginals. -/
theorem seq_iff_together (p : (round l f).Probe ν) (q : (round m g).Probe ρ)
    (hp : (round l f).Private ν 0) (hq : (round m g).Private ρ 0) {π : PMF (R × T)} :
    ((round l f).seq (round m g)).Private π ε ↔
      (Disclosure.together l f m g).Private π ε := by
  refine ⟨Private.together, fun h => ?_⟩
  exact ((p.seq q).private_iff (by simpa using hp.seq hq)).mpr ((p.together q).closeTo h)

end Probe
end Disclosure
end Cslib.Crypto
