/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Uniform
public import CslibFrontier.Crypto.Protocols.UC.Computational

/-!
# Shared simulators at strict-PPT UC profiles

Select a pair of protocols before each execution, with the choice allowed to vary
arbitrarily with the security parameter. One eligible simulator must work for all
selection functions. Quantifying over selections does not grant the environment,
the adversary or the simulator a selection oracle.

## Main results

* `uniformEmulatesOn_const` recovers exactly the library's `EmulatesOn`.
* `uniformEmulatesOn_iff_reference` tests pairs of selections against a fixed target.
* `uniformEmulatesOn_iff_anchor` isolates the extra real-world tests beyond one UC proof.
* `UniformEmulatesOn.oneChild` transports a common simulator through UC composition
  given admission of composed simulators and absorbed tests.

## References

This is a family extension of Frontier's `UC.Computational`. It retains its auxiliary-input
samplers, static corruptions, machine certificates and profile-specific restrictions.
As there, efficiency of protocol code and of the untruncated execution is separate.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

variable {W : Type*} {n : ℕ} {I O N B J K XQ XR FQ FR GQ GR Q R : Type}

/-- For each admitted adversary choose one simulator, before the selection.
The simulator must be eligible even if the family is empty. `Witness`
enforces test transport and sampled indistinguishability at each selection. -/
@[expose] def UniformEmulatesOn (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) (p : Profile n I O XQ XR Q R) (t : Profile n I O FQ FR Q R)
    (X : W → Protocol n I O XQ XR) (F : W → Protocol n I O FQ FR) : Prop :=
  ∀ A, p.Eligible control A → Simulation.Uniform fun w (S : {s // t.Eligible control s}) =>
    Witness party control p t (along X w) (along F w) A S.val

section Families

variable {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {p : Profile n I O XQ XR Q R} {t : Profile n I O FQ FR Q R} {u : Profile n I O GQ GR Q R}
  {X : W → Protocol n I O XQ XR} {F : W → Protocol n I O FQ FR}
  {G : W → Protocol n I O GQ GR}

/-- Specializing the selection gives the corresponding original witness. -/
theorem UniformEmulatesOn.along (h : UniformEmulatesOn party control p t X F) (w : ℕ → W) :
    EmulatesOn party control p t (UC.along X w) (UC.along F w) := by
  intro A ha
  obtain ⟨S, hs⟩ := h A ha
  exact ⟨S.val, hs w⟩

/-- In particular take the hidden parameter type to be Unit. -/
theorem uniformEmulatesOn_const [Nonempty W] (P : Protocol n I O XQ XR)
    (H : Protocol n I O FQ FR) :
    UniformEmulatesOn party control p t (fun _ : W => P) (fun _ => H) ↔
      EmulatesOn party control p t P H := by
  refine ⟨fun h => h.along (fun _ => Classical.arbitrary W), ?_⟩
  intro h A ha
  obtain ⟨S, hs⟩ := h A ha
  exact ⟨⟨S, hs.eligible⟩, fun _ => hs⟩

/-- Profile transport through the middle simulator is uniform in the parameter. -/
theorem UniformEmulatesOn.trans (h : UniformEmulatesOn party control p t X F)
    (g : UniformEmulatesOn party control t u F G) :
    UniformEmulatesOn party control p u X G := by
  intro A ha
  obtain ⟨S, hs⟩ := h A ha
  obtain ⟨T, ht⟩ := g S.val S.property
  exact ⟨T, fun w => (hs w).trans (ht w)⟩

/-- For a fixed target service, reusing the third simulator preserves target
eligibility and test admission. All three comparisons use the same real tests. -/
theorem uniformEmulatesOn_iff_reference (H : Protocol n I O FQ FR) (a : ℕ → W) :
    UniformEmulatesOn party control p t X (fun _ => H) ↔
      ∀ A, p.Eligible control A → ∀ w : ℕ → W,
        ∃ S, Witness party control p t (along X a) H A S ∧
          Witness party control p t (along X w) H A S := by
  apply forall_congr'
  intro A
  apply forall_congr'
  intro _
  have d : Simulation.Difunctional fun w S => Witness party control p t (along X w) H A S := by
    intro x y s r hxs hys hxr
    refine ⟨hxr.eligible, hxr.carry, fun C Z hz => ?_⟩
    exact Game.Indistinguishable.trans (hys.close C Z hz)
      (Game.Indistinguishable.trans (Game.Indistinguishable.symm (hxs.close C Z hz))
        (hxr.close C Z hz))
  refine Iff.trans ?_ (d.uniform_iff a)
  constructor
  · rintro ⟨S, hs⟩
    exact ⟨S.val, hs⟩
  · rintro ⟨S, hs⟩
    exact ⟨⟨S, (hs a).eligible⟩, hs⟩

/-- Reuse any one ordinary computational UC proof. It suffices, and is
necessary, that every eligible adversary in the real world yields indistinguishable
experiments across selections under all its admitted tests and samplers. -/
theorem uniformEmulatesOn_iff_anchor (H : Protocol n I O FQ FR) (i : W) :
    UniformEmulatesOn party control p t X (fun _ => H) ↔
      EmulatesOn party control p t (X i) H ∧
        ∀ A, p.Eligible control A → ∀ w C Z, p.Tests party control A C Z →
          Close (exec (along X w) A C Z) (exec (X i) A C Z) := by
  constructor
  · intro h
    refine ⟨h.along (fun _ => i), fun A ha w C Z hz => ?_⟩
    obtain ⟨S, hs⟩ := h A ha
    exact Game.Indistinguishable.trans ((hs w).close C Z hz)
      (Game.Indistinguishable.symm ((hs (fun _ => i)).close C Z hz))
  · rintro ⟨hi, hc⟩ A ha
    obtain ⟨S, hs⟩ := hi A ha
    exact ⟨⟨S, hs.eligible⟩, fun w => ⟨hs.eligible, hs.carry,
      fun C Z hz => Game.Indistinguishable.trans (hc A ha w C Z hz) (hs.close C Z hz)⟩⟩

end Families

/-- Replace one child even if the caller depends on the same selection. The
admission proofs can depend on that selection. The outer simulator cannot.
This rule is conditional. A selected caller may fail the tester conditions,
for example if selection makes its code noncomputable.
As in `oneChild_of_emulates`, the hypotheses cover the simulator's resources,
the absorbed tester and the return of test admission. -/
theorem UniformEmulatesOn.oneChild
    (P : W → HybridProtocol n I O N B J K)
    (X : W → Protocol n J K XQ XR) (F : W → Protocol n J K FQ FR)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (childParty : WordPort (Fin n × J) (Option K))
    (childControl : WordPort (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (p : Profile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (t : Profile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R)
    (px : Profile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (pf : Profile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    (child : UniformEmulatesOn childParty childControl px pf X F)
    (hdummy : px.Eligible childControl (dummyAdversary n _ _))
    (sim : ∀ S, pf.Eligible childControl S →
      (∀ w, Witness childParty childControl px pf (UC.along X w) (UC.along F w)
        (dummyAdversary n _ _) S) →
      ∀ A, p.Eligible control A → t.Eligible control (compSim (hybridSim S) A))
    (absorb : ∀ (w : ℕ → W) A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
      px.Tests childParty childControl (dummyAdversary n _ _) C
        (innerTester (fun k => P (w k) k) C A Z))
    (carry : ∀ S, (∀ w, Witness childParty childControl px pf (UC.along X w) (UC.along F w)
        (dummyAdversary n _ _) S) →
      ∀ (w : ℕ → W) A, p.Eligible control A → ∀ C Z, p.Tests party control A C Z →
        pf.Tests childParty childControl S C (innerTester (fun k => P (w k) k) C A Z) →
      t.Tests party control (compSim (hybridSim S) A) C Z) :
    UniformEmulatesOn party control p t
      (fun w => compose (P w) (X w)) (fun w => compose (P w) (F w)) := by
  obtain ⟨⟨S, he⟩, hs⟩ := child _ hdummy
  intro A ha
  have hsim := sim S he hs A ha
  refine ⟨⟨compSim (hybridSim S) A, hsim⟩, fun w => ?_⟩
  let parent : HybridProtocol n I O N B J K := fun k => P (w k) k
  exact oneChildWitness parent (UC.along X w) (UC.along F w) S party control childParty childControl
    p t px pf (hs w) A hsim (absorb w A ha) (carry S hs w A ha)

end Cslib.Crypto.Protocols.UC.Computational
