/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Simulation
public import CslibFrontier.Crypto.Protocols.UC.Composition

/-!
# One statistical UC simulator across a family of protocols

A hidden parameter may select the real protocol, the ideal protocol and the hybrid
calling them. A selection is fixed for a whole execution. It may vary arbitrarily
with the security parameter. The simulator must be chosen before the selection.

## Main results

* `uniformEmulates_const` recovers the library's full call-bounded `Emulates`.
* `uniformEmulates_iff_dummy` and `UniformEmulates.compose` use one simulator even
  when the caller depends on the same hidden parameter as the subroutine.
* `uniformEmulates_iff_reference` and `simulatesDummy_withRelease_iff_of_emulates` characterize
  sharing and initial disclosures for a fixed ideal service.
* `uniformEmulates_iff_anchor` needs just one ordinary UC proof and one uniform
  bound on distinguishing the real machines from the reference machine.

## References

This family construction is an extension of the library's static-corruption statistical
port model. The dummy and hybrid transformations are those of `UC.DummyAdversary` and
`UC.Composition`. See the comparisons there with [Canetti2020]. The local computation
of call-bounded parties is unrestricted.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {W : Type*} {n : ℕ} {I O N R B D E G Q T : Type}

/-- Choose a protocol at each security parameter, before the corruption set,
the environment and any internal randomness. There is no selection port. -/
@[expose] def along (π : W → Protocol n I O N R) (w : ℕ → W) : Protocol n I O N R :=
  fun k => π (w k) k

/-- The environment clause of statistical emulation with the two machines fixed.
The error is uniform over all environments with the given budget. -/
@[expose] def ExecClose (π : Protocol n I O N R) (φ : Protocol n I O B D)
    (A : ExecAdversary n I O N R Q T) (S : ExecAdversary n I O B D Q T) : Prop :=
  ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
    ∀ (C : Finset (Fin n)) (Z : Environment n I O Q T),
      Z.PolyBounded pZ → ∀ k z, advantage π φ A S C Z k z ≤ ν k

/-- The simulator and its call bound do not depend on the selected member.
Each selection can initially have its own negligible error. -/
@[expose] def UniformEmulates (π : W → Protocol n I O N R) (φ : W → Protocol n I O B D) : Prop :=
  ∀ (Q T : Type) (A : ExecAdversary n I O N R Q T) (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : ExecAdversary n I O B D Q T) (pS : Polynomial ℕ), S.PolyBounded pS ∧
      ∀ w : ℕ → W, ExecClose (along π w) (along φ w) A S

variable {π : W → Protocol n I O N R} {φ : W → Protocol n I O B D}
  {ψ : W → Protocol n I O E G}

/-- Fixing the selection yields ordinary statistical UC emulation. -/
theorem UniformEmulates.along (h : UniformEmulates π φ) (w : ℕ → W) :
    Emulates (UC.along π w) (UC.along φ w) := by
  intro Q T A pA hA
  obtain ⟨S, pS, hs, ht⟩ := h Q T A pA hA
  exact ⟨S, pS, hs, ht w⟩

/-- A singleton family, or any nonempty constant family, is exactly ordinary UC. -/
theorem uniformEmulates_const [Nonempty W] (P : Protocol n I O N R) (F : Protocol n I O B D) :
    UniformEmulates (fun _ : W => P) (fun _ => F) ↔ Emulates P F := by
  refine ⟨fun h => h.along (fun _ => Classical.arbitrary W), ?_⟩
  intro h Q T A pA hA
  obtain ⟨S, pS, hs, ht⟩ := h Q T A pA hA
  exact ⟨S, pS, hs, fun _ => ht⟩

/-- Statistical indistinguishability is preserved through an intermediate execution. -/
theorem ExecClose.trans {P : Protocol n I O N R} {F : Protocol n I O B D}
    {H : Protocol n I O E G} {A : ExecAdversary n I O N R Q T}
    {S : ExecAdversary n I O B D Q T} {U : ExecAdversary n I O E G Q T}
    (h : ExecClose P F A S) (g : ExecClose F H S U) : ExecClose P H A U := by
  intro pZ
  obtain ⟨a, ha, ea⟩ := h pZ
  obtain ⟨b, hb, eb⟩ := g pZ
  exact ⟨a + b, ha.add hb, fun C Z hz k z =>
    (advantage_triangle P F H A S U C Z k z).trans
      (add_le_add (ea C Z hz k z) (eb C Z hz k z))⟩

/-- The middle simulator is a single admissible adversary for the next step. -/
theorem UniformEmulates.trans (h : UniformEmulates π φ) (g : UniformEmulates φ ψ) :
    UniformEmulates π ψ := by
  intro Q T A pA hA
  obtain ⟨S, pS, hs, ht⟩ := h Q T A pA hA
  obtain ⟨U, pU, hu, hv⟩ := g Q T S pS hs
  exact ⟨U, pU, hu, fun w => (ht w).trans (hv w)⟩

/-- A simulator for the forwarding adversary, with one polynomial call bound.
It can depend on the security parameter and the static corruption set. -/
abbrev BoundedSimulator (n : ℕ) (I O N R B D : Type) :=
  {s : ExecAdversary n I O B D (RoutedNetQ n I N) (RoutedNetR O R) //
    ∃ p : Polynomial ℕ, s.PolyBounded p}

/-- The fixed simulator's obligation at one pair of protocols. -/
@[expose] def SimulatesDummy (P : Protocol n I O N R) (F : Protocol n I O B D)
    (s : BoundedSimulator n I O N R B D) : Prop :=
  ExecClose P F (dummyAdversary n _ _) s.val

/-- The ordinary dummy-adversary reduction preserves the order of quantification.
Neither the adversary nor its simulator gets the hidden selection as an argument. -/
theorem uniformEmulates_iff_dummy :
    UniformEmulates π φ ↔
      Simulation.Uniform fun w => SimulatesDummy (along π w) (along φ w) := by
  constructor
  · intro h
    obtain ⟨s, p, hs, ht⟩ := h _ _ _ 1 (dummyAdversary_polyBounded n _ _)
    exact ⟨⟨s, p, hs⟩, ht⟩
  · rintro ⟨⟨s, p, hs⟩, ht⟩ Q T A pA hA
    refine ⟨compSim s A, pA * (p + 1) + p, compSim_polyBounded hs hA, fun w pZ => ?_⟩
    obtain ⟨ν, hν, hbound⟩ := ht w (absorbPoly pZ pA)
    refine ⟨ν, hν, fun C Z hZ k z => ?_⟩
    rw [advantage_compSim]
    exact hbound C _ (absorbAdversary_polyBounded C hA hZ) k z

/-- A hybrid and its subroutine may depend on the same hidden parameter.
One polynomial must bound every hybrid. The simulator transformer is independent
of the hybrid code. Thus it can be chosen before the selection. -/
theorem UniformEmulates.compose {I' O' : Type}
    (ρ : W → HybridProtocol n I' O' Q T I O) {pρ : Polynomial ℕ}
    (hρ : ∀ i, (ρ i).PolyBounded pρ) (h : UniformEmulates π φ) :
    UniformEmulates (fun i => UC.compose (ρ i) (π i))
      (fun i => UC.compose (ρ i) (φ i)) := by
  rw [uniformEmulates_iff_dummy] at h ⊢
  obtain ⟨⟨s, p, hs⟩, hsim⟩ := h
  refine ⟨⟨hybridSim s, p + 1, hybridSim_polyBounded hs⟩, fun w pZ => ?_⟩
  let caller : HybridProtocol n I' O' Q T I O := fun k => ρ (w k) k
  have hc : caller.PolyBounded pρ := fun k C => hρ (w k) k C
  obtain ⟨ν, hν, hbound⟩ := hsim w (absorbPoly pZ pρ)
  exact ⟨ν, hν, fun C Z hZ k z =>
    (advantage_compose caller (UC.along π w) (UC.along φ w) s C Z k z).trans_le
      (hbound C _ (absorbHybrid_polyBounded C hc hZ) k z)⟩

/-- Statistical indistinguishability is symmetric for fixed executions. -/
theorem ExecClose.symm {P : Protocol n I O N R} {F : Protocol n I O B D}
    {A : ExecAdversary n I O N R Q T} {S : ExecAdversary n I O B D Q T}
    (h : ExecClose P F A S) : ExecClose F P S A := by
  intro pZ
  obtain ⟨ν, hν, hbound⟩ := h pZ
  exact ⟨ν, hν, fun C Z hZ k z => (advantage_comm ..).trans_le (hbound C Z hZ k z)⟩

variable (π) (F : Protocol n I O B D)

/-- When the ideal service is fixed, simulations that meet at one real
execution can be transferred along three indistinguishability comparisons. -/
theorem simulatesDummy_difunctional :
    Simulation.Difunctional fun w => SimulatesDummy (along π w) F := by
  intro x y s t hxs hys hxt
  unfold SimulatesDummy at *
  exact (hys.trans hxs.symm).trans hxt

/-- Against a fixed target it is enough to separately simulate each selection
together with one reference selection. The local simulators and their budgets
are allowed to depend on the pair. The conclusion has a single simulator
and a single polynomial budget for the family. -/
theorem uniformEmulates_iff_reference (a : ℕ → W) :
    UniformEmulates π (fun _ => F) ↔ ∀ w : ℕ → W,
      ∃ s, SimulatesDummy (along π a) F s ∧ SimulatesDummy (along π w) F s := by
  rw [uniformEmulates_iff_dummy]
  exact (simulatesDummy_difunctional π F).uniform_iff a

/-- For a fixed ideal service, being told a label before choosing the simulator
suffices exactly when no two selections with the same label can be told apart by
the real dummy experiment. Each selection must individually emulate the target.
Giving out a label selects a whole simulator, with its own polynomial bound. -/
theorem simulatesDummy_withRelease_iff_of_emulates {L : Type*}
    (possible : ∀ w, Emulates (along π w) F) (label : (ℕ → W) → L) :
    (Simulation.WithRelease (fun w => SimulatesDummy (along π w) F) label) ↔
      ∀ x y, label x = label y →
        ExecClose (along π x) (along π y) (dummyAdversary n _ _) (dummyAdversary n _ _) := by
  have hp (w) : ∃ s, SimulatesDummy (along π w) F s := by
    obtain ⟨s, p, hs, h⟩ := (emulates_iff_emulatesDummy _ _).mp (possible w)
    exact ⟨⟨s, p, hs⟩, h⟩
  rw [(simulatesDummy_difunctional π F).withRelease_iff hp]
  constructor
  · intro h x y e
    obtain ⟨s, hs⟩ := hp x
    have ht : SimulatesDummy (along π y) F s := h x y e ▸ hs
    exact ExecClose.trans hs (ExecClose.symm ht)
  · intro h x y e
    exact funext fun s => propext
      ⟨fun hs => (h x y e).symm.trans hs, fun hs => (h x y e).trans hs⟩

/-- Pick one index whose tests come within a factor two of the supremum.
No finiteness or attainment of the supremum is assumed. -/
private theorem near_sup [Nonempty W] (f : W → Set ℝ≥0)
    (bound : ∀ i, ∀ x ∈ f i, x ≤ 1) :
    ∃ i, ∀ c, (∀ x ∈ f i, x ≤ c) → ∀ j, ∀ x ∈ f j, x ≤ c + c := by
  let U := ⋃ i, f i
  have hu : BddAbove U := ⟨1, fun _ hx => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact bound i _ hi⟩
  have le (i) (x) (hx : x ∈ f i) : x ≤ sSup U :=
    le_csSup hu (Set.mem_iUnion.mpr ⟨i, hx⟩)
  by_cases h : sSup U = 0
  · exact ⟨Classical.arbitrary W, fun _ _ j x hx => (le j x hx).trans (h.trans_le bot_le)⟩
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup' (half_lt_self (pos_of_ne_zero h))
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, fun c hc j y hy => (le j y hy).trans ?_⟩
  rw [← two_mul, mul_comm]
  exact (div_le_iff₀ zero_lt_two).mp (hlt.le.trans (hc x hi))

variable {π}

/-- Uniformity over selectors is equivalent to one negligible bound for all hidden
values at once. The hard direction chooses a near-worst value at each security
parameter and applies the hypothesis to that single selection. -/
theorem execClose_along_iff (A : ExecAdversary n I O N R Q T)
    (S : ExecAdversary n I O B D Q T) :
    (∀ w, ExecClose (along π w) (along φ w) A S) ↔
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ i (C : Finset (Fin n)) (Z : Environment n I O Q T),
          Z.PolyBounded pZ → ∀ k z, advantage (π i) (φ i) A S C Z k z ≤ ν k := by
  constructor
  · intro h pZ
    rcases isEmpty_or_nonempty W with h₀ | hW
    · exact ⟨_, negligible_zero, fun i => isEmptyElim i⟩
    let f (k : ℕ) (i : W) : Set ℝ≥0 :=
      {a | ∃ C Z, Environment.PolyBounded Z pZ ∧ ∃ z, advantage (π i) (φ i) A S C Z k z = a}
    have hb (k) : ∀ i, ∀ a ∈ f k i, a ≤ 1 := by
      rintro i _ ⟨C, Z, _, z, rfl⟩
      exact Game.advantage_le_one _ _
    choose w hw using fun k => near_sup (f k) (hb k)
    obtain ⟨ν, hn, ht⟩ := h w pZ
    refine ⟨ν + ν, hn.add hn, fun i C Z hZ k z =>
      hw k (ν k) ?_ i _ ⟨C, Z, hZ, z, rfl⟩⟩
    rintro _ ⟨C', Z', hZ', z', rfl⟩
    exact ht C' Z' hZ' k z'
  · intro h w pZ
    obtain ⟨ν, hn, ht⟩ := h pZ
    exact ⟨ν, hn, fun C Z hZ k z => ht (w k) C Z hZ k z⟩

/-- One ordinary UC emulation proof suffices for the whole family precisely when
the real machines look like the reference to the forwarding adversary's environment.
The remaining comparison mentions neither an ideal machine nor a simulator.
A single negligible bound per test budget must hold across all family members. -/
theorem uniformEmulates_iff_anchor (i : W) :
    UniformEmulates π (fun _ => F) ↔ Emulates (π i) F ∧
      ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
        ∀ j C (Z : Environment n I O (RoutedNetQ n I N) (RoutedNetR O R)),
          Z.PolyBounded pZ → ∀ k z,
          advantage (π j) (π i) (dummyAdversary n _ _) (dummyAdversary n _ _) C Z k z ≤ ν k := by
  rw [← execClose_along_iff (π := π) (φ := fun _ => π i)]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := uniformEmulates_iff_dummy.mp h
    exact ⟨h.along (fun _ => i),
      fun w => ExecClose.trans (hs w) (ExecClose.symm (hs (fun _ => i)))⟩
  · rintro ⟨hi, hc⟩
    obtain ⟨s, p, hp, hs⟩ := (emulates_iff_emulatesDummy _ _).mp hi
    exact uniformEmulates_iff_dummy.mpr ⟨⟨s, p, hp⟩, fun w => (hc w).trans hs⟩

end Cslib.Crypto.Protocols.UC
