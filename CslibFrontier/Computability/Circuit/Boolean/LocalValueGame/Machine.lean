/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.LocalValueGame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.WordGameTime

/-!
# Native multitape machines for local Boolean value queries

This connects local Boolean semantics to the finite multitape alternating machine compiler
(`Turing.MultiTapeATM.exists_wordGame`). Preparation and each local update carry plain
`ComputableInTimeAndSpace` certificates. Each nonterminal move pays its update clock, encoded
claim length, and control overhead from a proof-only potential; the resulting alternating machine
runs within `C * (tI c + budget c.wire + 1)` steps for a uniform machine-dependent constant `C`.
Neither the decoder nor random access is provided for free.

The result is conditional on these implementation certificates and their branch charges. It does
not supply a succinct arithmetic decoder or a tensor-contraction construction.

## Main definitions

* `Cslib.Circuits.Boolean.LocalValueGame.Move`,
  `Cslib.Circuits.Boolean.LocalValueGame.encMove`: a typed local move and its unframed prefix
  encoding matching `wordGame`.
* `Cslib.Circuits.Boolean.LocalValueGame.step`: one decoded local update.

## Main results

* `Cslib.Circuits.Boolean.LocalValueGame.exists_machine`: one finite multitape alternating
  machine decides every encoded claim and obeys the charged potential time bound.
-/

public section

namespace Cslib.Circuits.Boolean.LocalValueGame

open Turing Turing.MultiTapeTM Turing.MultiTapeATM WordGame

/-- A typed local move: the word-game player and selected bit followed by its claim. -/
structure Move (α : Type) where
  /-- The current player bit. -/
  player : Bool
  /-- The selected child bit. -/
  bit : Bool
  /-- The claim being advanced. -/
  claim : Claim α
  deriving DecidableEq, Fintype

variable {α : Type} (D : Decoder α) (encC : Claim α ↪ List Bool)

/-- Two unframed bits (player, move) precede the supplied claim encoding. This custom prefix
layout is required by `wordGame`; the fields are not encoded as a framed tuple. -/
@[expose] def encMove : Move α ↪ List Bool where
  toFun m := m.player :: m.bit :: encC m.claim
  inj' := by
    intro x y h
    obtain ⟨hx, ht⟩ := List.cons.inj h
    obtain ⟨hb, hc⟩ := List.cons.inj ht
    have hc' := encC.injective hc
    cases x
    cases y
    simp_all

/-- The two control bits are followed by the claim with no additional framing. -/
@[simp] theorem encMove_apply (m : Move α) :
    encMove encC m = m.player :: m.bit :: encC m.claim := rfl

/-- A typed move adds exactly two bits to its claim. -/
@[simp] theorem length_encMove (m : Move α) :
    (encMove encC m).length = (encC m.claim).length + 2 := by
  simp only [encMove_apply, List.length_cons]

/-- One decoded update follows the selected child and prepares its next query. -/
@[expose] def step (m : Move α) : List Bool := position D encC (next D m.claim m.bit)

/-- Native implementation of local value queries. Every nonterminal move pays its own machine
clock, encoded claim length, and control overhead from the potential. Constants are handled by the
charged preparation or preceding update. The same finite machine handles all encoded claims, with
a uniform machine-dependent constant `C`. -/
theorem exists_machine (value : α → Bool)
    (hv : ∀ a, value a = D.eval value a)
    {tI sI : Claim α → ℕ} {tF sF : Move α → ℕ}
    (hI : ComputableInTimeAndSpace (position D encC) encC encBits tI sI)
    (hF : ComputableInTimeAndSpace (step D encC) (encMove encC) encBits tF sF)
    (budget : α → ℕ)
    (hcost : ∀ (c : Claim α) (b : Bool), (∀ v, D.op c.wire ≠ .const v) →
      tF ⟨player D c, b, c⟩ + (encC c).length + 1 + budget (next D c b).wire ≤ budget c.wire) :
    ∃ (C k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State),
      ∀ c, (atm.Accepts (encC c) ↔ value c.wire = c.value) ∧
        atm.toPTM.toNTM.RunsInTime (encC c) (C * (tI c + budget c.wire + 1)) := by
  have hd : D.Descends budget := by
    intro a b
    cases ho : D.op a with
    | const _ => trivial
    | not | and | or =>
      have hc : ∀ v, D.op (Claim.mk a false).wire ≠ .const v := by intro v; simp [ho]
      have h := hcost ⟨a, false⟩ b hc
      simp only [next, ho] at h
      omega
  obtain ⟨C, k, State, hfin, atm, h⟩ := exists_wordGame hI hF
    (fun _ w => 3 * potential encC budget w) (by
      intro c₀ u x r b hr
      obtain ⟨c, he, _⟩ := reach_position hd hr
      obtain ⟨hc, hu, henc⟩ := position_eq_cons he.symm
      subst hu henc
      refine ⟨⟨player D c, b, c⟩, rfl, (update_cons c (player D c) b).symm, ?_⟩
      rw [potential_cons, length_encMove]
      have hp := potential_position_le (D := D) (encC := encC) budget (next D c b)
      have ht := hcost c b hc
      change _ + 3 * potential encC budget (position D encC (next D c b)) ≤ _
      dsimp only
      omega)
  refine ⟨3 * C, k, State, hfin, atm, fun c => ⟨?_, ?_⟩⟩
  · exact (h c).1.trans (wins_position_iff hd value hv c)
  · exact (h c).2.mono (by
      have := potential_position_le (D := D) (encC := encC) budget c
      nlinarith)

end Cslib.Circuits.Boolean.LocalValueGame
