/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Moved
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Product

/-!
# The product of a product line as a counter program with calls

A product line of a descriptor reads its left row at the cursor `x` and its right row at the
position `z` that the port of the left row reaches from `x` (`Desc.lineDigits`): the product
of the two rows, or the zero stream if the port has no position. Here the core of this read, the
digits of the product of the two rows (`NumExpr.digits` of `.mul (.leaf false) (.leaf true)`),
is a digit procedure of a counter program with calls (`Turing.CounterProgram.WithCalls`), from

* a *move* procedure that moves the cursor in the global registers through the port of the left
  row to its position, with a token, and back with the token;
* digit procedures of the left row at the cursor and of the right row at the moved cursor.

The procedures are composed of `probeBody` (is there a position?), the product of digit streams
`prodBody`, and `movedBody` (the right row at the position, then back). The cursor is never kept
in a local register: every waiting frame has a width bounded by the token bound `K` and the place,
so with operands of budget `D * t + b` the product has budget
`D * t + (max b nM + 2 * movedCost K + 16 * D + 2000)`, where `nM` is the budget of the move. A
product whose right row is again read through a product thus costs a constant more per level.

The positions are those of the reads (`DescriptorRead.position`). For the reads built budget by
budget (`cappedReads`), they are the capped positions `cappedPos` (`cappedReads_position`,
`cappedPositionRead_ofTask`); at a row of correction kind, the left factor of a product, the move
is then the capped move, which a predecessor tour undoes from a token below `K`.

## Main definitions

* `Matrix.HierarchyParams.H4RankEnvironment.ProductPortIdx`: the numbers of the procedures.

## Main results

* `Matrix.HierarchyParams.H4RankEnvironment.productPort_digitProc`: the procedure answers the
  digits of the product of the left row at the cursor and the right row at the position of the
  left port.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing Turing.CounterProgram.WithCalls
  Turing.CounterProgram.WithCalls.Digits Matrix.FourthRootHierarchyParams

/-- The numbers of the procedures of the product of a product line: the procedure itself, the
product of the two operands, the right operand at the moved cursor, the move, the digit
procedures of the left and the right row, and the global register of the left port. -/
structure ProductPortIdx where
  /-- The procedure itself: a probe of the move, then the product. -/
  self : ℕ
  /-- The product of the left row and the right operand. -/
  prod : ℕ
  /-- The right row at the moved cursor. -/
  mid : ℕ
  /-- The move through the left port. -/
  move : ℕ
  /-- The digits of the left row at the cursor. -/
  left : ℕ
  /-- The digits of the right row at the cursor. -/
  right : ℕ
  /-- The global register of the left port. -/
  port : ℕ

variable {m : ℕ} {P : Turing.CounterProgram.WithCalls} {w : List Bool} {W G : ℕ}

/-- The difference digits of the product approximation of two signed-digit streams with values in
`[-1, 1]` are signed digits. -/
private theorem signed_mul {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (hvx : |streamVal x| ≤ 1) (hvy : |streamVal y| ≤ 1) :
    IsSignedStream (diffDigit (mulApprox x y)) := by
  have h : |streamVal x * streamVal y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hvx hvy (abs_nonneg _) zero_le_one).trans (by norm_num)
  exact diffDigit_isSignedStream h (mulApprox_isScaledApprox hx hy)

/-- **The product of a product line as a digit procedure.** Let the program have the bodies of
the product at the numbers `a`, a move procedure that meets
`Turing.CounterProgram.WithCalls.Digits.MovedHyp` with the move `up` of cursors, whose targets
are the positions `read.position rL` of the left port, and digit procedures of the left row `rL`
at the cursor and of the right row `rR` at the cursor, with values in `[-1, 1]`. Then procedure
`a.self` answers the digits of the product of the left row at the cursor `x` and the right row at
the position of the left port, or zero if there is none, at the places up to `J'` with
`J' + 18 ≤ J`. -/
theorem productPort_digitProc {read : DescriptorRead m} {rL rR : RowCallData m} {a : ProductPortIdx}
    {pl J J' D b B p K nM : ℕ} {Ok : List ℕ → Prop} {get : List ℕ → ℕ}
    {set : List ℕ → ℕ → List ℕ} {up : ℕ → Option (ℕ × ℕ)} {SM : Spec}
    (hself : P.body a.self = probeBody ⟨a.move, a.prod, a.port⟩)
    (hprod : P.body a.prod = prodBody pl a.left a.mid)
    (hmid : P.body a.mid = movedBody ⟨a.move, a.right, a.port⟩)
    (hM : ∀ d, MovedHyp P w W G ⟨a.move, d, a.port⟩ pl Ok get set up p K SM nM)
    (hup : ∀ g, Ok g → (up (get g)).map Prod.snd = read.position rL (get g))
    (hget : ∀ g z, get (set g z) = z)
    (hL : DigitProc P w W G pl a.left (fun g => Ok g ∧ (up (get g)).isSome)
      (fun g j => (read.row rL (get g) j).val) J D b)
    (hR : DigitProc P w W G pl a.right (MovedOk (fun g => Ok g ∧ (up (get g)).isSome) get set up)
      (fun g j => (read.row rR (get g) j).val) J D b)
    (hvL : ∀ x, |streamVal fun j => (read.row rL x j).val| ≤ 1)
    (hvR : ∀ z, |streamVal fun j => (read.row rR z j).val| ≤ 1)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (CounterProgram.write g pl j) ≤ G)
    (hWK : 2 * (2 * (MultiTapeTM.encNat (K + 12)).length + 1) ≤ W)
    (hW : 16 * (2 * B + 1) ≤ W) (hD : 8 ≤ D) (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B)
    (hJ : J' + 18 ≤ J) :
    DigitProc P w W G pl a.self Ok (fun g j =>
      (((read.position rL (get g)).map fun z =>
        NumExpr.digits (fun b => if b then read.row rR z else read.row rL (get g))
          (.mul (.leaf false) (.leaf true)) j).getD zeroDig).val) J' D
      (max b nM + 2 * movedCost K + 16 * D + 2000) := by
  obtain ⟨xM, hxM⟩ : ∃ xM : List ℕ → ℕ → ℤ, xM = fun g j =>
      (up (get g)).elim 0 fun r => (read.row rR (get (set g r.2)) j).val := ⟨_, rfl⟩
  have hMs : ∀ g, IsSignedStream (xM g) := fun g j => by
    subst hxM
    dsimp only
    rcases up (get g) with _ | ⟨q, z⟩
    · simp [IsSignedDigit]
    · exact isSignedStream_val (read.row rR _) j
  have hMv : ∀ g, Ok g ∧ (up (get g)).isSome → |streamVal (xM g)| ≤ 1 := fun g hg => by
    obtain ⟨-, hs⟩ := hg
    subst hxM
    rcases hu : up (get g) with _ | ⟨q, z⟩
    · simp [hu] at hs
    · simpa [hu, hget] using hvR z
  have hmidp := movedBody_digitProc hmid
    ((hM a.right).mono (Ok' := fun g => Ok g ∧ (up (get g)).isSome) fun _ h => h.1) hR
    (fun _ _ => isSignedStream_val _) (fun g hg => hG g hg.1) hWK
  have hprodp := prodBody_digitProc (B := B) (J' := J') hprod
    (hL.mono (b' := max b nM + movedCost K) (by omega)) (hxM ▸ hmidp)
    (fun _ _ => isSignedStream_val _)
    (fun g _ => hMs g) (fun g _ => hvL _) hMv hD (fun g hg => hG g hg.1) hW hJB hB hJ
  have hself' := probeBody_digitProc hself (hM a.prod) hprodp
    (fun g hg hs => signed_mul (isSignedStream_val _) (hMs g) (hvL _) (hMv g ⟨hg, hs⟩))
    (fun g hg j hj => hG g hg j (by omega)) hWK
  have heq : ∀ g, Ok g → ∀ t,
      ((up (get g)).elim 0 fun _ =>
        diffDigit (mulApprox (fun j => (read.row rL (get g) j).val) (xM g)) t) =
      (((read.position rL (get g)).map fun z =>
        NumExpr.digits (fun b => if b then read.row rR z else read.row rL (get g))
          (.mul (.leaf false) (.leaf true)) t).getD zeroDig).val := by
    intro g hg t
    have hpos := hup g hg
    rcases hu : up (get g) with _ | ⟨q, z⟩
    · rw [hu] at hpos
      simp [← hpos, zeroDig]
    · rw [hu, Option.map_some] at hpos
      rw [← hpos, Option.map_some, Option.getD_some, Option.elim_some]
      simp only [NumExpr.digits, Bool.false_eq_true, ↓reduceIte, ofApprox, hxM, hu, hget,
        Option.elim_some]
      exact (toDig_val (signed_mul (isSignedStream_val _) (isSignedStream_val _) (hvL _)
        (hvR z) t)).symm
  exact fun g hg t ht => ((hself' g hg t ht).mono (by omega)).conseq (fun _ h => h) fun y hy =>
    ⟨hy.1, hy.2.trans (by beta_reduce; rw [heq g hg t])⟩

end Matrix.HierarchyParams.H4RankEnvironment
