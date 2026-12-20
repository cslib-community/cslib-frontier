/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceOutput
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible

/-!
# Computational quantum UC with authenticated setup access

The protocol, adversary and tester can call the same setup. A deployment reserves
positions for the protocol and specifies who owns them. The execution authenticates
each call using the caller's permissions for the static corruption set.

At parameter `k`, the game runs the `k`th family member at `k`. Adversary and
tester certificates cover the resulting word programs, including the origin on
each setup request. They do not bound the cost of the protocol, setup or whole
linked execution.

## Main definitions

* `Profile.Eligible` and `Profile.Tests` require uniform strict QPT on the stamped
  interfaces. Additional profile predicates may restrict either class, even to
  the empty set. `Profile.all` imposes no extra restrictions.
* `UniformTester` allows advice that depends on the classical auxiliary word.
  One polynomial width and one controller must work for every word family.
  Extra work wires start at zero. `FullRegisterTester` allows arbitrary initial
  states on an entire polynomially bounded layout.
* `EmulatesOn` asks for one simulator per eligible adversary. It must work for
  every static corruption set, admitted tester and polynomial-length auxiliary
  input family. `Witness` records the simulator's eligibility, preservation of
  tests and negligible advantage in the common setup.

## Main results

* `EmulatesOn.trans` uses the same setup and intermediate admission profile.
* `Witness.uniform` gives a common threshold over bounded words and full-register
  advice for a fixed test program under `Profile.all`.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum DepWordInterface
open Cslib.Crypto.Protocols.UC.GlobalPort

/-- Public setup interface and static deployment. The setup sees the authenticated
origin on a classical port, regardless of the contents of the borrowed register. -/
structure Deployment (n : ℕ) where
  /-- Setup positions available at each family index. -/
  position : ℕ → Type
  /-- Positions reserved for the protocol. -/
  held : ∀ k, Set (position k)
  /-- Party owning each position, if any. -/
  owner : ∀ k, position k → Option (Fin n)
  /-- Setup requests before adding the authenticated origin. -/
  query : ℕ → Type
  /-- Reply type for each request. -/
  reply : (k : ℕ) → query k → Type
  /-- Wires lent to the setup at family index `k` and execution parameter `j`. -/
  lend : (k : ℕ) → ℕ → query k → Type
  /-- Word encodings and lending order of the stamped setup interface on the diagonal. -/
  port : Presentation (fun k => Stamped (position k) (lend k k))
    (fun k => Stamped (position k) (reply k))

variable {n : ℕ} (d : Deployment n) (B : Boundary n) (N : Network)

/-- The same setup family supplies the shared resource in both games. -/
abbrev Setup := ∀ k, QGlobalSetup (fun j => Stamped (d.position k) (d.lend k j))
    (Stamped (d.position k) (d.reply k))

/-- A protocol family can only select positions in its reservation. -/
structure Family where
  /-- Private protocol registers indexed by family and execution parameters. -/
  reg : ℕ → ℕ → Type
  /-- A finite wire layout at each pair of parameters. -/
  [wires : ∀ k j, Wires (reg k j)]
  /-- A protocol whose setup requests identify positions within the reservation. -/
  protocol : ∀ k, QGlobalProtocol n (B.input k) (B.output k) (N.query k) (N.reply k)
    (fun j => Inside (d.held k) (d.lend k j)) (Inside (d.held k) (d.reply k))
    (reg k) (B.partyLend k) (N.lend k)

attribute [instance] Family.wires

/-- The adversary may call the global setup without waiting for the protocol. -/
abbrev Adversary := ∀ k, Quantum.GlobalPort.ScopedAdv n (d.held k) (d.owner k)
  (B.input k) (B.output k) (N.query k) (N.reply k) (B.query k) (B.reply k)
  (d.lend k) (d.reply k) (B.partyLend k) (N.lend k) (B.controlLend k)

/-- The tester may also use the adversary's origins and positions outside
the reservation. Its setup interface depends on the static corruption set. -/
abbrev Tester (C : Corruptions n) := ∀ k,
  QGlobalEnvironment n (B.input k) (B.output k) (B.query k) (B.reply k)
    (fun j => Inside (outside (d.held k) (d.owner k) C) (d.lend k j))
    (Inside (outside (d.held k) (d.owner k) C) (d.reply k))
    (B.partyLend k) (B.controlLend k)

/-- Additional restrictions can account for calls or reachable replies. -/
structure Profile where
  /-- Word presentation of the network after routing corrupt parties. -/
  network : RoutedPort B N
  /-- Extra admission condition on a scoped adversary. -/
  adversary : Adversary d B N → Prop
  /-- Extra admission condition for a tester interacting with this adversary. -/
  tester : Adversary d B N → ∀ C, Tester d B C → Prop

variable {d B N} {N' N'' : Network}

/-- Admit every certified participant, with no additional budget predicates. -/
@[expose] def Profile.all (w : RoutedPort B N) : Profile d B N where
  network := w
  adversary _ := True
  tester _ _ _ := True

/-- Certify one uniform interpreter across every parameter and corruption set.
The interpreter pays for the full stamped query and all local computation. -/
@[expose] def Profile.Eligible (p : Profile d B N) (A : Adversary d B N) : Prop :=
  QMachine.IsDepQPTFamily (fun k C => (Quantum.GlobalPort.routeAccess (A k)) k C)
    (p.network.words.sum d.port.words) B.control.words
    (lendSum p.network.lend d.port.lend) B.control.lend ∧ p.adversary A

section Advice

variable {ι : ℕ → Type} {L S : (k : ℕ) → ι k → Type}
  {cardS : ∀ k, ι k → ℕ}

/-- A tester with polynomially bounded wire positions admits arbitrary initial
states on the entire register. -/
@[expose] def FullRegisterTester (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    (lendS : ∀ k s, L k s ≃ Fin (cardS k s)) : Prop :=
  Z.HasQPTController iS lendS fun own =>
    ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧ ∀ k v, own k v < size k

/-- One uniform program and wire placement work for every auxiliary word. The advice
has a common polynomial width independent of that word. Additional work wires start
at zero, as witnessed by `QuantumAdvice.Placed`. They may be used by an absorbed machine. -/
@[expose] def UniformTester (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    (lendS : ∀ k s, L k s ≃ Fin (cardS k s)) : Prop :=
  Z.HasQPTController iS lendS fun own =>
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ ∀ z : ℕ → List Bool,
      ∃ a : QuantumAdvice, a.width = width ∧ ∀ k, a.Placed k (own k) (Z.init k (z k))

variable {Z : DepQEnvironmentOn L S} {iS : DepWordInterface S}
  {lendS : ∀ k s, L k s ≃ Fin (cardS k s)}

/-- Every tester on a polynomially bounded register remains admissible. -/
theorem FullRegisterTester.uniform
    (h : FullRegisterTester Z iS lendS) : UniformTester Z iS lendS := by
  obtain ⟨own, hp, helem, size, hpoly, hsize⟩ := h
  exact ⟨own, hp, helem, size, hpoly,
    fun z => QuantumAdvice.exists_placed own size hpoly hsize (fun κ => Z.init κ (z κ))⟩

/-- A single advice state per parameter also works for testers that ignore the
auxiliary word when preparing their register. Fresh work wires may be present. -/
theorem UniformTester.of_advice {a : QuantumAdvice}
    (h : Z.IsQPTWithAdvice iS lendS a) : UniformTester Z iS lendS := by
  obtain ⟨own, hp, helem, hi⟩ := h
  exact ⟨own, hp, helem, a.width, a.poly, fun z => ⟨a, rfl, fun k => hi k (z k)⟩⟩

/-- Fixing any auxiliary input family yields one advice state per parameter,
without any preparation algorithm for that state. -/
theorem UniformTester.specialize
    (h : UniformTester Z iS lendS) (z : ℕ → List Bool) :
    ∃ advice : QuantumAdvice,
      ({ Z with init := fun k _ => Z.init k (z k) } : DepQEnvironmentOn L S).IsQPTWithAdvice
        iS lendS advice := by
  obtain ⟨own, hp, helem, _, _, hinit⟩ := h
  obtain ⟨a, _, ha⟩ := hinit z
  exact ⟨a, own, hp, helem, fun k _ => ha k⟩

end Advice

/-- The diagonal program including the authenticated origin of each setup request. -/
abbrev Tester.stamped {C : Corruptions n} (Z : Tester d B C) :=
  DepQEnvironmentOn.diagonal (fun k =>
    Quantum.GlobalPort.bindEnv (LG := d.lend k) (B := d.reply k)
      (outside (d.held k) (d.owner k) C) (Z k))

/-- Check the environment on the same three interfaces in both executions. -/
@[expose] def Profile.Tests (p : Profile d B N) (A : Adversary d B N) (C : Corruptions n)
    (Z : Tester d B C) : Prop :=
  UniformTester (Tester.stamped Z)
    ((B.party.words.sum B.control.words).sum d.port.words)
    (lendSum (lendSum B.party.lend B.control.lend) d.port.lend) ∧ p.tester A C Z

/-- Admit a tester with a polynomially bounded layout. The profile's additional
condition may still depend on the chosen initial state. -/
@[expose] def Profile.FullTests (p : Profile d B N) (A : Adversary d B N) (C : Corruptions n)
    (Z : Tester d B C) : Prop :=
  FullRegisterTester (Tester.stamped Z)
    ((B.party.words.sum B.control.words).sum d.port.words)
    (lendSum (lendSum B.party.lend B.control.lend) d.port.lend) ∧ p.tester A C Z

/-- Full-register admission implies ordinary admission with the same profile. -/
theorem Profile.FullTests.tests {p : Profile d B N} {A : Adversary d B N}
    {C : Corruptions n} {Z : Tester d B C} (h : p.FullTests A C Z) :
    p.Tests A C Z := ⟨h.1.uniform, h.2⟩

/-- The environment's observable output bit, with a single shared setup. -/
@[expose] def run (G : Setup d) (X : Family d B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) : Run :=
  fun k z => Quantum.GlobalPort.exec (G k) (X.protocol k) (A k) C (Z k) k z

/-- The chosen simulator must work for every admitted environment with its original
quantum input. `AdviceClose` quantifies over the classical word family. -/
structure Witness (G : Setup d) (p : Profile d B N) (t : Profile d B N')
    (X : Family d B N) (F : Family d B N') (A : Adversary d B N)
    (S : Adversary d B N') : Prop where
  /-- The designated simulator is admitted at the target. -/
  eligible : t.Eligible S
  /-- The same tester remains admitted under each corruption set. -/
  carry : ∀ C Z, p.Tests A C Z → t.Tests S C Z
  /-- Every admitted test yields negligible advantage on common auxiliary inputs. -/
  close : ∀ C Z, p.Tests A C Z → AdviceClose (run G X A C Z) (run G F S C Z)

/-- Computational emulation with authenticated setup access and quantum advice.
One simulator must work across corruption sets, testers, initial states admitted
by the tester policy, security parameters and auxiliary inputs.

This is a library definition for caller-supplied protocol families and profiles.
Unlike local `Computational.WitnessWith`, it compares authenticated executions,
uses a corruption-dependent tester interface and admits quantum advice.
It fixes `AdviceClose` for the classical auxiliary input. -/
@[expose] def EmulatesOn (G : Setup d) (p : Profile d B N) (t : Profile d B N')
    (X : Family d B N) (F : Family d B N') : Prop :=
  ∀ A, p.Eligible A → ∃ S, Witness G p t X F A S

/-- Transitivity keeps the deployment and resource fixed. Admission of the middle
test is supplied by the first witness. -/
theorem EmulatesOn.trans {G : Setup d} {p : Profile d B N} {t : Profile d B N'}
    {u : Profile d B N''} {X : Family d B N} {F : Family d B N'} {Y : Family d B N''}
    (h : EmulatesOn G p t X F) (g : EmulatesOn G t u F Y) : EmulatesOn G p u X Y := by
  intro A ha
  obtain ⟨S, hs⟩ := h A ha
  obtain ⟨T, ht⟩ := g S hs.eligible
  refine ⟨T, ht.eligible, fun C Z hz => ht.carry C Z (hs.carry C Z hz), ?_⟩
  intro C Z hz z hlen
  have h₁ := hs.close C Z hz z hlen
  have h₂ := ht.close C Z (hs.carry C Z hz) z hlen
  negligible using fun k => Game.advantage_triangle (run G X A C Z k (z k))
    (run G F S C Z k (z k)) (run G Y T C Z k (z k))

open Filter
open scoped NNReal

/-- Fix the input of the instance at index `k`. At execution only the diagonal
entry is used. Full-register admission permits every density operator on those wires. -/
abbrev Tester.Initial {C : Corruptions n} (Z : Tester d B C) (k : ℕ) :=
  ∀ j, DeviceState (Wires.card ((Z k).Reg j)) Unit Unit

/-- Observe the same program on a specified initial state. -/
@[expose] def observe (G : Setup d) (X : Family d B N) (A : Adversary d B N)
    (C : Corruptions n) (Z : Tester d B C) (k : ℕ) (ρ : Tester.Initial Z k) (z : List Bool) :
    Game :=
  Quantum.GlobalPort.exec (G k) (X.protocol k) (A k) C
    { Z k with init := fun j _ => ρ j } k z

/-- Fix a witness, corruption set, full-register test program, polynomial
length bound and inverse power. One threshold then works for every word within
that bound and every initial state, including states chosen as a function of the
word. The source profile is unrestricted so changing the initial state preserves
test admission. -/
theorem Witness.uniform {G : Setup d} {w : RoutedPort B N} {t : Profile d B N'}
    {X : Family d B N} {F : Family d B N'} {A : Adversary d B N} {S : Adversary d B N'}
    (h : Witness G (Profile.all w) t X F A S) (C : Corruptions n) (Z : Tester d B C)
    (hz : (Profile.all w).FullTests A C Z) (c d' p : ℕ) :
    ∀ᶠ k in atTop, ∀ z : List Bool, z.length ≤ c * (k + 1) ^ d' →
      ∀ ρ : Tester.Initial Z k, Game.advantage (observe G X A C Z k ρ z)
        (observe G F S C Z k ρ z) ≤ 1 / (k : ℝ≥0) ^ p := by
  classical
  let good (k : ℕ) (z : List Bool) (ρ : Tester.Initial Z k) :=
    Game.advantage (observe G X A C Z k ρ z) (observe G F S C Z k ρ z) ≤ 1 / (k : ℝ≥0) ^ p
  -- Pick a violating word and state at each parameter where any pair violates the bound.
  have pick (k : ℕ) : ∃ z : List Bool, ∃ ρ : Tester.Initial Z k,
      z.length ≤ c * (k + 1) ^ d' ∧ (good k z ρ →
        ∀ y : List Bool, y.length ≤ c * (k + 1) ^ d' → ∀ σ, good k y σ) := by
    by_cases hall : ∀ y : List Bool, y.length ≤ c * (k + 1) ^ d' → ∀ σ, good k y σ
    · exact ⟨[], fun j => (Z k).init j [], Nat.zero_le _, fun _ => hall⟩
    · push Not at hall
      obtain ⟨y, hy, σ, hσ⟩ := hall
      exact ⟨y, σ, hy, fun hg => (hσ hg).elim⟩
  choose z ρ hlen hgood using pick
  let Z' : Tester d B C := fun k => { Z k with init := fun j _ => ρ k j }
  have close := h.close C Z' (Profile.FullTests.tests ⟨hz.1, trivial⟩) z
    (PolynomiallyBounded.of_forall_le c d' hlen)
  exact (negligible_iff_eventually_le_inv_pow.mp close p).mono hgood

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
