/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator

/-!
# Boundary budgets for a quantum simulator and its environment
-/

namespace Cslib.Crypto.Protocols.UC.Quantum.ReplacementChecks

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O : ℕ → Type}
  [∀ k, Wires (O k)]
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}

/-- A forwarder in front of another forwarder allows three calls under the
generic composition bound, even when the network lends quantum wires. -/
example :
    (qCompSim (qDummyAdversary n NetQ NetR LN) (qDummyAdversary n NetQ NetR LN)).PolyBounded 3 := by
  have h := qDummyAdversary_polyBounded n NetQ NetR LN
  convert qCompSim_polyBounded h h using 1
  norm_num

/-- Even when both original programs have budget zero, the relay is allowed one call. -/
example {AdvQ AdvR : Type} {LA : ℕ → AdvQ → Type}
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (Out NetR : Type)
    {S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k))}
    {A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA}
    (hS : S.PolyBounded 0) (hA : A.PolyBounded 0) :
    (qCompSim (qHybridSim LP LN Out NetR S) A).PolyBounded 1 := by
  simpa only [zero_mul, zero_add] using
    qCompSim_polyBounded (qHybridSim_polyBounded LP LN Out NetR hS) hA

/-- The actual doubly absorbed test has budget at most three at zero input budgets.
The bound includes both initialization charges. -/
example {AdvQ AdvR : Type} {LA : ℕ → AdvQ → Type}
    {A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA}
    {Z : QEnvironment n In Out AdvQ AdvR LP LA} (C : Finset (Fin n))
    (hρ : ρ.PolyBounded 0) (hA : A.PolyBounded 0) (hZ : Z.PolyBounded 0) :
    (qAbsorbHybrid C ρ (qAbsorbAdversary C A Z)).PolyBounded 3 := by
  refine (qAbsorbHybrid_polyBounded C hρ (qAbsorbAdversary_polyBounded C hA hZ)).mono ?_
  intro k
  norm_num

end Cslib.Crypto.Protocols.UC.Quantum.ReplacementChecks
