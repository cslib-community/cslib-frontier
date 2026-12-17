/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Forwarding costs for a shared setup

A call either invokes the private handler or passes through to the setup. Only a
nonempty setup needs a forwarding allowance. The two branches share this allowance.
After child replacement, the dummy simulator already has a positive budget.
This gives the same overhead as `EmulatesWithin.compose` for ordinary shared setups.
The bound counts calls per activation and does not charge for local computation.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Ambient

open Classical in
/-- The worst of the private and forwarding branches, indexed by the setup request type. -/
@[expose] def forwardBound (Q : Type) (b : ℕ) : ℕ :=
  if Nonempty Q then max b 1 else b

/-- The cost of attaching an adversary of budget `a` to a simulator of budget `b`. -/
@[expose] def simBound (Q : Type) (b a : ℕ) : ℕ :=
  a * (forwardBound Q b + 1) + forwardBound Q b

variable {Q : Type} {b : ℕ}

/-- No setup query can occur. -/
@[simp] theorem forwardBound_empty (Q : Type) [IsEmpty Q] (b : ℕ) :
    forwardBound Q b = b := by
  simp [forwardBound]

/-- A live setup needs a single call on the forwarding branch. -/
@[simp] theorem forwardBound_live (Q : Type) [Nonempty Q] (b : ℕ) :
    forwardBound Q b = max b 1 := by simp [forwardBound]

/-- Once the simulator can make a call, forwarding needs no additional allowance. -/
theorem forwardBound_pos (Q : Type) (hb : 1 ≤ b) : forwardBound Q b = b := by
  simp [forwardBound, max_eq_left hb]

/-- One extra call always pays for forwarding, even at zero private budget. -/
theorem forwardBound_le_succ (Q : Type) (b : ℕ) : forwardBound Q b ≤ b + 1 := by
  unfold forwardBound
  split
  · exact max_le (Nat.le_succ _) (Nat.le_add_left _ _)
  · exact Nat.le_succ _

/-- Lift any upper bound on the two branches through adversary attachment. -/
theorem simBound_le_of_le {t : ℕ} (a : ℕ) (h : forwardBound Q b ≤ t) :
    simBound Q b a ≤ a * (t + 1) + t :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) h

/-- The pointwise cost stays within the original `gCompSim_isBounded_at` envelope. -/
theorem simBound_le (Q : Type) (b a : ℕ) :
    simBound Q b a ≤ a * (b + 2) + (b + 1) :=
  simBound_le_of_le a (forwardBound_le_succ Q b)

/-- Exposing only the setup branch preserves every positive private call budget. -/
theorem passRight_bound {J K : Type} {I : J → Type} {E : K → Type} {B : Q → Type}
    {D : Machine (I ⊕ₒ B) E} (hD : D.IsBounded b) :
    (passRight D).IsBounded (forwardBound Q b) := by
  have h : b ≤ forwardBound Q b := by
    unfold forwardBound
    split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨hD.1.mono h, ?_⟩
  rintro (e | q) s
  · exact (hD.2 e s).mono h
  · have : Nonempty Q := ⟨q⟩
    rw [forwardBound_live]
    exact (ProbOracleComp.isQueryBounded_run_lift_query (Sum.inr q) s).mono (le_max_right _ _)

/-- The setup branch of the attached simulator forwards without activating its private
network. This also covers zero private budget at the empty setup. -/
theorem gCompSim_bound {n : ℕ} {N R U V X Y : Type} {B : Q → Type}
    {D : GlobalAdversary n N R U V B} {A : GlobalAdversary n X Y N R B}
    {k a : ℕ} {C : Finset (Fin n)}
    (hD : (D k C).IsBounded b) (hA : (A k C).IsBounded a) :
    (gCompSim D A k C).IsBounded (simBound Q b a) :=
  hA.comp (passRight_bound hD)

end Cslib.Crypto.Protocols.UC.Ambient

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {Q In Out N R U V X Y M L : Type} {B : Q → Type}
    {G : GlobalSetup B} {π : GlobalProtocol n X Y N R B} {φ : GlobalProtocol n X Y U V B}
    {ρ : GlobalHybridProtocol n In Out M L X Y B}

/-- Attach the actual adversary to the dummy simulator. Any polynomial covering the
two alternative branches suffices, including the original budget at an empty setup. -/
theorem GEmulatesDummyWithin.attach {pD p : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyWithin G π φ pD ε)
    (hp : ∀ k, Ambient.forwardBound Q (pD.eval k) ≤ p.eval k) :
    GEmulatesWithin G π φ (compSimPoly p) (fun pA pZ => ε (absorbPoly pZ pA)) := by
  obtain ⟨D, hD, he⟩ := h.gEmulatesBlackBoxWithin
  intro AQ AR A pA hA
  refine ⟨gCompSim D A, pA * (p + 1) + p, ?_, simPolyBound_compSim p pA, he AQ AR A pA hA⟩
  intro k C
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact (Ambient.gCompSim_bound (D := D) (A := A) (k := k) (C := C) (hD k C) (hA k C)).mono
    (Ambient.simBound_le_of_le _ (hp k))

/-- Replacing one child sharing the setup has the same overhead and advantage
transformation as `EmulatesWithin.compose`. No monotonicity assumption on the error
function is needed. -/
theorem GEmulatesWithin.compose_tight {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : GEmulatesWithin G π φ g ε)
    (hρ : ρ.PolyBounded pρ) :
    GEmulatesWithin G (gCompose ρ π) (gCompose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  obtain ⟨pD, hg, hD⟩ := h.gEmulatesDummyWithin
  apply (hD.compose hρ).attach
  intro k
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  rw [Ambient.forwardBound_pos Q (Nat.le_add_left 1 _)]
  exact Nat.succ_le_succ (hg.le_eval_comp k)

end Cslib.Crypto.Protocols.UC
