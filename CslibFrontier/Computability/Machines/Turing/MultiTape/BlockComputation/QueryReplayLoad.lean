/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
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

/-- Internal structured view of `Args k Q` unpacking `RawResult k Q` into named fields while
preserving the exact `encArgs` wire layout. -/
private structure LoadArgs (k : ℕ) (Q : Type) where
  /-- Length of the original input word in binary. -/
  inputLength : ℕ
  /-- Runtime block width in binary. -/
  width : ℕ
  /-- Signed input-block origin as `(positive, negative)` in binary. -/
  origin : ℕ × ℕ
  /-- Current control state tag (`none` when halted). -/
  control : Option Q
  /-- Modulo-width head residues indexed by input (`none`) and work tapes (`some i`). -/
  residues : Option (Fin k) → ℕ
  /-- Output-tape summary tag. -/
  track : OutputSummary
  /-- Explicit local work-window cell code lists. -/
  cells : Fin k → List ℕ

variable [Finite Q]

noncomputable section

/-- Every numeric argument is binary; the decoded windows remain explicit fixed tape families. -/
@[expose] def encArgs : Args k Q ↪ List Bool :=
  encProd encNat (encProd encNat (encProd (encProd encNat encNat) encRawResult))

/-- Right-nested `encProd` layout of `LoadArgs k Q`:
`(inputLength, (width, (origin, (control, (residues, (track, cells))))))`, matching `encArgs`
bit-for-bit (`encNat`, `encNat`, `encProd encNat encNat`, `encFinite (Option Q)`,
`encPi encNat`, `encFinite OutputSummary`, `encPi (encList encNat)`). -/
private enc_structure encLoadArgs : LoadArgs k Q where
  inputLength : encNat, width : encNat, origin : (encProd encNat encNat),
  control : (encFinite (Option Q)), residues : (encPi (Index := Option (Fin k)) encNat),
  track : (encFinite OutputSummary), cells : (encPi (Index := Fin k) (encList encNat))

/-- All initialization is charged to actual encoded arguments. The certificate is uniform in
input length, block width and both binary parts of the signed origin. -/
theorem load_inSpace : ComputableInSpace (load (k := k) (Q := Q)) encArgs encConfig
    (fun a => (encArgs a).length) := by
  classical
  have hheads : ComputableInSpace
      (fun a : LoadArgs k Q => fun h : Fin k => a.width + a.residues (some h) % a.width)
      (encLoadArgs (k := k) (Q := Q)) (encPi encNat) (fun a => (encLoadArgs a).length) :=
    pi_linear fun _ => by space
  let encOut := encProd encNat (encProd encNat (encProd encNat (encProd encNat
    (encProd (encFinite (Option Q)) (encProd (encPi (Index := Fin k) encNat)
      (encProd (encPi (Index := Fin k) (encList encNat)) (encFinite OutputSummary)))))))
  have htuple : ComputableInSpace
      (fun a : LoadArgs k Q => (a.inputLength, a.width, a.width,
        inputPos a.inputLength a.width a.origin.1 a.origin.2 (a.residues none),
        a.control, fun h => a.width + a.residues (some h) % a.width, a.cells, a.track))
      (encLoadArgs (k := k) (Q := Q)) encOut (fun a => (encLoadArgs a).length) := by
    space [inputPos]
  have hof : ComputableInSpace
      (fun (N, b, orig, ctrl, res, tr, cells) =>
        (⟨N, b, orig, ctrl, res, tr, cells⟩ : LoadArgs k Q))
      encArgs (encLoadArgs (k := k) (Q := Q)) (fun a => (encArgs a).length) :=
    (budget_id (.refl _)).of_enc_eq fun ⟨_, _, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl
  exact (budget_comp_linear htuple hof).of_enc_eq fun ⟨_, _, ⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl

end

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Load
