/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.CurryHoward
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Kripke
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Strengthening

open Cslib LambdaCalculus.LocallyNameless Stlc Untyped Context Ty

-- Positive witness: the identity schema `a → a` is Hilbert-provable and inhabited.
example (a : Ty Nat) : HilbertProvable [] (a ⤳ a) :=
  (HilbertProvable.hyp (List.mem_singleton_self a)).deduction

-- Negative witness: Peirce's law for distinct atoms is not Hilbert-provable.
example : ¬ HilbertProvable ([] : List (Ty Nat))
    (((.base 0 ⤳ .base 1) ⤳ .base 0) ⤳ .base 0) := by
  intro hp
  have hwf : HasWellFormed.wf ([] : Context Nat (Ty Nat)) := List.nodupKeys_nil
  obtain ⟨t, ht⟩ := (inhabited_iff_hilbertProvable (Var := Nat) hwf _).mpr hp
  exact not_typing_peirce (by decide : (0 : Nat) ≠ 1) t ht

-- Boundary witness: `HasWellFormed.wf Γ` is required; duplicate keys block `Typing`
-- but not `HilbertProvable`.
example :
    let Γ : Context Nat (Ty Nat) := [⟨0, .base 0⟩, ⟨0, .base 1⟩]
    HilbertProvable (Γ.map Sigma.snd) (.base 0) ∧ ¬ ∃ t : Term Nat, Γ ⊢ t ∶ (.base 0) := by
  intro Γ
  refine ⟨.hyp (by simp [Γ]), fun ⟨_, ht⟩ => ?_⟩
  have hwf : List.NodupKeys ([⟨0, .base 0⟩, ⟨0, .base 1⟩] : Context Nat (Ty Nat)) := ht.wf
  simp [List.nodupKeys_cons] at hwf
