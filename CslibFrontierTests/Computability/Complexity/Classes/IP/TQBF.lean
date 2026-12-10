/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredReduction
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Interpolation
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod

/-!
# IP TQBF Protocol Concrete Witnesses

Consolidated concrete tests for anchored instances, language padding, modular interpolation, and
claim verifier.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredInstance

open Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Logic.PL Turing.MultiTapeTM

/-- The record encoding of the raw fields is the pair encoding of the five fields in order. -/
example (r : RawInstance) :
    encRaw r = encProd encQBF (encProd encBits (encProd encUnary
      (encProd (encList encBits) encBits))) (r.formula, r.start, r.len, r.point, r.bit) := by
  rw [encRaw_apply]

/-- The closed formula `¬⊤`. -/
abbrev notTop : QBF ℕ := .not .top

/-- The anchor: the whole arithmetization of `¬⊤`, at the origin, asking for bit `0`. -/
def anchor : AnchoredInstance := ⟨notTop, 0, 2, [0, 0], 0⟩

/-- The child: the block of `⊤` after the negation, at the point `(1, 0)`, asking for bit `1`. -/
def child : AnchoredInstance := ⟨notTop, 1, 1, [1, 0], 1⟩

/-- The modulus of `¬⊤` is above `primeBound = 12 * 2 ^ 2 * 3 = 144`. -/
theorem lt_modulus_notTop : 144 < modulus notTop := by
  have h := lt_modulus notTop
  rwa [show primeBound notTop = 144 by decide] at h

/-- The block of the anchor is that of the arithmetization `¬⊤` of the formula. -/
theorem anchor_isFor : anchor.IsFor (ArithQBF.not .top) := ⟨[], by decide, by decide⟩

/-- **The anchor is valid.** -/
theorem anchor_valid : anchor.Valid :=
  anchor_isFor.valid (by decide) (by decide) (fun v hv => by
    simp only [anchor, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact lt_trans (by norm_num) lt_modulus_notTop)
    (lt_trans (by decide) lt_modulus_notTop)

/-- The block of the child is that of `⊤`, the argument of the negation. -/
theorem child_isFor : child.IsFor ArithQBF.top := anchor_isFor.not [1, 0] 1

/-- **The child is valid and its word is strictly shorter** than the word of the anchor. -/
theorem child_valid_lt : child.Valid ∧ (encAnchored child).length < (encAnchored anchor).length :=
  AnchoredInstance.IsFor.length_lt anchor_valid anchor_isFor child_isFor (IsChild.not _) rfl
    (by decide) (fun v hv => by
      simp only [child, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact lt_trans (by norm_num) lt_modulus_notTop)
    (lt_trans (by decide) lt_modulus_notTop)

/-- Counting the `true`s of the padded fields of the word recovers both instances. -/
example : anchor.rawOf.toInstance = anchor ∧ child.rawOf.toInstance = child :=
  ⟨AnchoredInstance.rawOf_toInstance _, AnchoredInstance.rawOf_toInstance _⟩

/-- The padded start of the child is one `true` padded to the two tokens of `¬⊤`. -/
example : child.rawOf.start = [true, false] := by decide

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredInstance

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage

open Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Logic.PL Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Padding of words -/

/-- A number above the width is not truncated: all of its `true`s are kept. -/
example : padUnary 2 3 = [true, true, true] ∧ (padUnary 2 3).length = 3 := by decide

example : padTo 4 [false, true] = [true, true, false, true] := by decide

/-- `padTo` does not truncate a word longer than the target. -/
example : padTo 1 [false, true, true] = [false, true, true] := by decide

/-! ### The reduction from `TQBF` -/

/-- A formula with a free variable is sent to the fixed word `[false]`. -/
example : tqbfToAnchored (.var 0) = [false] := by
  simp [tqbfToAnchored, Cslib.Logic.PL.QBF.Closed]

/-! ### Validity of anchored instances -/

/-- The block of a wrong length is not valid: the first formula of `⊤`'s tokens has one token,
not five. -/
example : ¬ (AnchoredInstance.mk .top 0 5 [0] 0).Valid := fun h => by
  have e : (loopInput QBF.top).tokens = [(.top, 0)] := by
    decide
  have := h.firstLen_eq
  simp only [List.drop_zero, e] at this
  revert this
  decide

/-- The block of the right length passes the Boolean validity check. -/
example : validB (AnchoredInstance.mk .top 0 1 [0] 0) = true := by decide

/-! ### Linear circuit-size growth -/

/-- The single-step linear growth bound implies the `sup`-over-smaller-lengths bound. -/
example :
    ∃ c : ℕ, ∀ m ≥ 1,
      complexity interpretation (single (anchoredLanguage.slice m)) ≤
        (m + 1) ^ c *
          ((Finset.range m).sup (fun j =>
            complexity interpretation (single (anchoredLanguage.slice j))) + 1) := by
  obtain ⟨c, hc⟩ := exists_smoothGrowth_anchoredLanguage
  refine ⟨c, fun m hm => (hc m hm).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1))⟩
  exact Finset.le_sup
    (f := fun j => complexity interpretation (single (anchoredLanguage.slice j)))
    (Finset.mem_range.2 (by omega))

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Interpolation

open Cslib.Complexity.QBFProtocol
open Turing.MultiTapeTM (powMod)

/-- `powMod 5 _ (5 - 2)` inverts each nonzero residue modulo `5`. -/
example : (List.range 4).map (fun a => a + 1) = [1, 2, 3, 4] ∧
    ((List.range 4).map fun a => (a + 1) * powMod 5 (a + 1) (5 - 2) % 5) = [1, 1, 1, 1] := by
  decide

/-- `powMod 7 3 (7 - 2) = 5`, as `3 * 5 = 15 = 1 (mod 7)`. -/
example : powMod 7 3 (7 - 2) = 5 := by decide

/-- The values `1, 2, 0` at `0, 1, 2` modulo `5` interpolate to `1 + X ^ 2`. -/
example : interpMod 5 2 [1, 2, 0] = [1, 0, 1] := by decide

/-- The result has `D + 1` entries below the modulus. -/
example : (interpMod 5 2 [1, 2, 0]).length = 3 ∧ ∀ a ∈ interpMod 5 2 [1, 2, 0], a < 5 := by
  decide

/-- A value list is interpolated at its length: `[0, 1, 4]` is `X ^ 2` modulo `7`. -/
example : interpMod 7 2 [0, 1, 4] = [0, 0, 1] := by decide

/-- Missing values read as `0`: the interpolant of `[1]` at `D = 2` is `(X - 1) (X - 2) / 2`. -/
example : interpMod 5 2 [1] = [1, 1, 3] := by decide

/-- The interpolant of constant values is the constant polynomial. -/
example : interpMod 7 3 [4, 4, 4, 4] = [4, 0, 0, 0] := by decide

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Interpolation

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Verifier

open Cslib Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Complexity.QBFProtocol.Machine
open Turing Turing.MultiTapeTM

/-- The record encoding of a claim input is the pair encoding of its two fields. -/
example (J : ClaimInput) :
    encClaimInput J = encProd encLoopInput encClaim (J.input, J.claim) := by
  rw [encClaimInput_apply]

/-- The machine is the machine started at the claim of value `1` at the origin. -/
example (I : LoopInput) : loop I = loopFrom ⟨I, originClaim I⟩ := rfl

/-- That claim puts every variable of the parameters at `0`. -/
example : originClaim { xs := [3, 5], modulusPred := 6, degree := 2, tokens := [] } =
    ⟨[(3, 0), (5, 0)], 1⟩ := rfl

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Verifier
