/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Tactic.Space

/-!
# Native loading of a decoded local block

The loader receives runtime binary input length, block width and the positive and negative parts
of the input block origin. The supplied explicit windows are retained exactly. Work heads are
centered in the middle block, and the input head uses the native blank boundary convention.
No runtime-width list or table is allocated from the binary width.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Load

open MultiTapeTM MultiTapeTM.ComputableInSpace

variable {k : ℕ} {Q : Type}

/-- Input length, local width, signed input-block origin and decoded explicit local data. -/
abbrev Args (k : ℕ) (Q : Type) := ℕ × ℕ × (ℕ × ℕ) × RawResult k Q

/-- Native input-head coordinate. An out-of-range signed coordinate is the blank left boundary.
Zero width is supported by the arithmetic, although semantic block replay uses positive widths. -/
@[expose] def inputPos (N b positive negative residue : ℕ) : ℕ :=
  let lo := b * negative
  let hi := b * positive + residue % b + 1
  if lo ≤ hi ∧ hi - lo < N + 2 then hi - lo else 0

/-- Load exactly the supplied windows, with binary positions and a runtime duration counter. -/
@[expose] def load : Args k Q → Config k Q :=
  fun (N, b, (positive, negative), (control, residues, track, cells)) =>
    { inputLength := N
      width := b
      remaining := b
      inputPos := inputPos N b positive negative (residues none)
      control := control
      heads := fun h => b + residues (some h) % b
      cells := cells
      track := track }

variable [Finite Q]

/-- Every numeric argument is binary; the decoded windows remain explicit fixed tape families. -/
@[expose] noncomputable def encArgs : Args k Q ↪ List Bool :=
  encProd encNat (encProd encNat (encProd (encProd encNat encNat) encRawResult))

/-- All initialization is charged to actual encoded arguments. The certificate is uniform in
input length, block width and both binary parts of the signed origin. -/
theorem load_inSpace : ComputableInSpace (load (k := k) (Q := Q)) encArgs encConfig
    (fun a => (encArgs a).length) := by
  classical
  let E := encArgs (k := k) (Q := Q)
  have hresidues : ComputableInSpace (fun a : Args k Q => a.2.2.2.2.1) E (encPi encNat)
      (fun a => (E a).length) := by
    unfold E encArgs encRawResult
    space
  have := budget_comp_linear (of_inO (ComputableInO.pi_apply encNat (none : Option (Fin k))))
    hresidues
  have hheads : ComputableInSpace
      (fun a : Args k Q => fun h : Fin k => a.2.1 + a.2.2.2.2.1 (some h) % a.2.1)
      E (encPi encNat) (fun a => (E a).length) := pi_linear fun h => by
    have := budget_comp_linear (of_inO (ComputableInO.pi_apply encNat (some h))) hresidues
    unfold E encArgs encRawResult
    space
  let encOut := encProd encNat (encProd encNat (encProd encNat (encProd encNat
    (encProd (encFinite (Option Q)) (encProd (encPi (Index := Fin k) encNat)
      (encProd (encPi (Index := Fin k) (encList encNat)) (encFinite OutputSummary)))))))
  have htuple : ComputableInSpace
      (fun a : Args k Q => (a.1, a.2.1, a.2.1, inputPos a.1 a.2.1 a.2.2.1.1 a.2.2.1.2
        (a.2.2.2.2.1 none), a.2.2.2.1, fun h => a.2.1 + a.2.2.2.2.1 (some h) % a.2.1,
        a.2.2.2.2.2.2, a.2.2.2.2.2.1)) E encOut (fun a => (E a).length) := by
    unfold E encArgs encRawResult
    space [inputPos]
  exact htuple.of_enc_eq fun ⟨_, _, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Load
