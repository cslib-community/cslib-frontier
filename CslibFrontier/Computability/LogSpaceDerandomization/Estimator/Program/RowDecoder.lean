/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Reciprocal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The row decoder as a digit procedure

The bin and correction outputs of a row pass through the row decoder (`rowDecoderExpr`): `64`
times the entry, times the row gate, times the reciprocal of the clipped second signal
(`rowDecoderDen`). Fixed expressions are compiled only without reciprocals
(`Turing.CounterProgram.WithCalls.Digits.Compiled`). So the decoder is split as a substitution
(`rowDecoderExpr_eq_bind`) into the plain product with `64` of two leaves: the plain product of
the entry and the gate, and the reciprocal (`recipBody`) of the plain denominator. The
reciprocal doubles the cost of a place, so the product with `64` runs at the cost `2 D`.

## Main definitions

* `RowDecoderProcs`, `RowDecoderProcs.Wired`: the procedures of the decoder and their bodies.

## Main results

* `rowDecoder_digitProc`: from procedures of the entry product and of the denominator over
  operands in `[-1, 1]`, the decoder answers its digits.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The procedures of the row decoder**: the compiled product with `64` and its two leaves, the
procedure of the entry product, and the reciprocal of the denominator. -/
structure RowDecoderProcs where
  /-- The nodes of the product with `64`. -/
  ix : List ℕ → ℕ
  /-- Its leaves: the entry product (`false`) and the reciprocal (`true`). -/
  lf : Bool → ℕ
  /-- The entry times the row gate. -/
  e : ℕ
  /-- The reciprocal of the denominator. -/
  rc : RecipProcs

/-- **The bodies of the row decoder** in the program `Q`. -/
structure RowDecoderProcs.Wired (V : RowDecoderProcs) (Q : WithCalls) (pl : ℕ) : Prop where
  outer : Compiled Q pl V.ix V.lf [] (NumExpr.scale 64 (.mul (.leaf false) (.leaf true)))
  lfE : V.lf false = V.e
  lfR : V.lf true = V.rc.r
  rc : V.rc.Wired Q pl

variable {Q : WithCalls} {w : List Bool} {W G pl : ℕ}

/-- The two leaves of the decoder are normalized on normalized operands with an entry in half
the unit. -/
private theorem rowDecoderLeaf_valid (s ζBits : ℕ) {entry : NumExpr RowOutputInput}
    {a : RowOutputInput → ℝ} (he : entry.Valid a) (hv : |a .second| ≤ 1) (hr : |a .rank| ≤ 1)
    (b : Bool) : (rowDecoderLeaf s ζBits entry b).Valid a := by
  cases b
  · exact ⟨he, (exprρ_spec s (show (NumExpr.leaf RowOutputInput.rank).Valid a from hr)).1⟩
  · obtain ⟨hd, hval⟩ := rowDecoderDen_spec s ζBits hv
    have hc := clip_bounds (2 ^ (s + ζBits) * a .second)
    exact ⟨hd, by rw [hval]; constructor <;> linarith⟩

/-- **The row decoder as a digit procedure.** Let the procedures `V.e` and `V.rc.d` answer the
product of the entry and the row gate at the cost `2 D` from requests whose clock register is `0`,
and the denominator, over operands `x` whose second signal and rank are in `[-1, 1]` and on which
the entry is normalized and in half the unit (`hev`). If writing the clock register keeps the
requests and the operands (`hck`), the product with `64` answers the digits of the decoder at the
cost `2 D` of a place, from requests whose clock register is `0`. -/
theorem rowDecoder_digitProc {V : RowDecoderProcs} {s ζBits J J' JR B D b bE : ℕ}
    {entry : NumExpr RowOutputInput} {Ok : List ℕ → Prop} {x : List ℕ → RowOutputInput → ℕ → Dig}
    (hV : V.Wired Q pl)
    (hE : DigitProc Q w W G pl V.e (fun g => Ok g ∧ g.getD V.rc.ck 0 = 0 ∧ V.rc.ck < g.length)
      (fun g t => ((NumExpr.mul entry (exprρ s (.leaf .rank))).digits (x g) t).val) JR (2 * D)
      bE)
    (hDn : DigitProc Q w W G pl V.rc.d Ok
      (fun g t => ((rowDecoderDen s ζBits).digits (x g) t).val) J D b)
    (hxs : ∀ g, Ok g → |streamVal fun t => (x g .second t).val| ≤ 1)
    (hxr : ∀ g, Ok g → |streamVal fun t => (x g .rank t).val| ≤ 1)
    (hev : ∀ g, Ok g → entry.Valid (fun i => streamVal fun t => (x g i t).val) ∧
      |entry.eval fun i => streamVal fun t => (x g i t).val| ≤ 1 / 2)
    (hck : ∀ g v, Ok g → v ≤ JR → Ok (write g V.rc.ck v) ∧ x (write g V.rc.ck v) = x g)
    (hpc : pl ≠ V.rc.ck) (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hJB : 2 * J + 24 ≤ B) (hJ : JR + 33 ≤ J)
    (hJ' : J' + exprNeed (NumExpr.scale 64 (.mul (.leaf false) (.leaf true)) :
      NumExpr Bool) ≤ JR) :
    DigitProc Q w W G pl (V.ix []) (fun g => Ok g ∧ g.getD V.rc.ck 0 = 0 ∧ V.rc.ck < g.length)
      (fun g t => ((rowDecoderExpr s ζBits entry).digits (x g) t).val) J' (2 * D)
      (max bE (b + 40 * D + 2400) + exprCost (2 * D)
        (NumExpr.scale 64 (.mul (.leaf false) (.leaf true)) : NumExpr Bool)) := by
  set a : List ℕ → RowOutputInput → ℝ := fun g i => streamVal fun t => (x g i t).val
  have hlv : ∀ g, Ok g → ∀ c, (rowDecoderLeaf s ζBits entry c).Valid (a g) := fun g h =>
    rowDecoderLeaf_valid s ζBits (hev g h).1 (hxs g h) (hxr g h)
  have hden : ∀ g, Ok g → streamVal (fun t => ((rowDecoderDen s ζBits).digits (x g) t).val) ∈
      Set.Icc (1 / 4 : ℝ) 1 := fun g h => by
    rw [NumExpr.streamVal_digits _ (hlv g h true).1]
    exact (hlv g h true).2
  have hleaf : ∀ c, True → DigitProc Q w W G pl (V.lf c)
      (fun g => Ok g ∧ g.getD V.rc.ck 0 = 0 ∧ V.rc.ck < g.length)
      (fun g t => ((rowDecoderLeaf s ζBits entry c).digits (x g) t).val) JR (2 * D)
      (max bE (b + 40 * D + 2400)) := by
    rintro (_ | _) -
    · rw [hV.lfE]
      exact hE.mono (le_max_left _ _)
    · rw [hV.lfR]
      exact (RecipProcs.digitProc hV.rc hDn hden hck hpc hD hW hJB hJ).mono (le_max_right _ _)
  refine ((Compiled.digitProc hleaf (by omega) (fun _ h _ hj => hE.width_write_le h hj) hW
    (by omega) _ [] J' (NumExpr.plain_scale _ (by simp [NumExpr.Plain])) hV.outer
    (fun g h => ?_) hJ').congr fun g _ => ?_)
  · have hv := (rowDecoderExpr_spec s ζBits (hev g h.1).1 (hev g h.1).2 (hxs g h.1)
      (hxr g h.1)).1
    rw [rowDecoderExpr_eq_bind] at hv
    convert hv.of_bind using 2 with c
    exact NumExpr.streamVal_digits _ (hlv g h.1 c)
  · rw [rowDecoderExpr_eq_bind, NumExpr.digits_bind]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
