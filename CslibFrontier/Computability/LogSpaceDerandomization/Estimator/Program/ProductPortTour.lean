/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.ProductPort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.TourMove

/-!
# The product of a product line over the capped move of a tour

The product of a product line (`Matrix.HierarchyParams.H4RankEnvironment.productPort_digitProc`)
assumes a move procedure that moves the cursor to the positions of its left row
(`Turing.CounterProgram.WithCalls.Digits.MovedHyp`). Here that procedure is the move procedure of
a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.moveBody`), whose capped move reaches
the positions: for a row of correction kind this is the tour of the exposed ports of the row
(`capLow`, `capTour_position`). What remains assumed is the edge procedure of the tour
(`Turing.CounterProgram.WithCalls.Tour.EdgeHyp`) and the layout of the global registers.

The number of exposed ports at a target, capped at `K + 1`, is the count of the same tour
(`Turing.CounterProgram.WithCalls.Tour.countBody`); `capTour_count` matches it to the count of
`cappedPos`.

## Main results

* `capLow_eq`: the capped move of a row is the capped move of its tour.
* `capTour_position`: the capped move of the tour of a row of correction kind reaches the
  positions read.
* `capTour_count`: the count of the tour is the number of exposed ports at the target, capped.
* `productPort_digitProc_of_tour`: the product of a product line over the move procedure of a
  tour.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Matrix.HierarchyParams.H4RankEnvironment
open Finset Cslib Cslib.RowCompression NormalizedMoments Cslib.SignedDigitStream Turing
  Turing.CounterProgram.WithCalls
  Turing.CounterProgram.WithCalls.Digits Matrix.FourthRootHierarchyParams

variable {P : ℕ} [Fact P.Prime]

section Tour

variable (P) (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision K : ℕ) (base : Move ℕ) (tokens : ℕ)

/-- A row whose task is defined: its source is not its terminal and `a ≤ t`. -/
def ProperRow (R : RowCallData concreteParams.m) : Prop :=
  R.task.frame.source ≠ R.task.frame.terminal ∧ R.task.frame.a ≤ R.task.frame.t

/-- The root row of the tour of a proper row. -/
noncomputable def capRoot (R : RowCallData concreteParams.m) (hR : ProperRow R) : DescentRow P :=
  ⟨R.task.toTask hR.1 hR.2, R.clock, toEnv P R.environment⟩

/-- The capped moves of the rows of smaller budget, along the lines of the tour of `R`. -/
noncomputable def capLowBelow (R : RowCallData concreteParams.m) :
    RowCallData concreteParams.m → Move ℕ := fun R' =>
  if R'.clock < R.clock then
    capLow (P := P) read p N ζBits ηBits c margin precision K base tokens R'
  else stuckMove

/-- The tour of the exposed ports of a proper row. -/
noncomputable abbrev capTour (R : RowCallData concreteParams.m) (hR : ProperRow R) :
    Tour ℕ PositionDescent.Node :=
  expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base)
    (low := capLowBelow P read p N ζBits ηBits c margin precision K base tokens R)
    (M₀ := R.clock) (tokens := tokens) (capRoot P R hR)

/-- The height bound of the tour of a proper row. -/
noncomputable abbrev capTourHeight (R : RowCallData concreteParams.m) (hR : ProperRow R) : ℕ :=
  expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base)
    (low := capLowBelow P read p N ζBits ηBits c margin precision K base tokens R)
    (M₀ := R.clock) (tokens := tokens) (capRoot P R hR)

/-- The legal states of the tour of a proper row. -/
noncomputable abbrev capTourLegal (R : RowCallData concreteParams.m) (hR : ProperRow R) :
    ℕ × PositionDescent.Node → Prop :=
  (expDescent (precision := precision) (K := K) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base)
    (low := capLowBelow P read p N ζBits ηBits c margin precision K base tokens R)
    (M₀ := R.clock) (tokens := tokens) (capRoot P R hR)).Legal (capRoot P R hR) (· < P)

/-- The capped move of a proper row is the capped move of its tour. -/
theorem capLow_eq (R : RowCallData concreteParams.m) (hR : ProperRow R) :
    capLow (P := P) read p N ζBits ηBits c margin precision K base tokens R =
      (capTour P read p N ζBits ηBits c margin precision K base tokens R hR).capMove
        (capTourHeight P read p N ζBits ηBits c margin precision K base tokens R hR) K
        .start (.done []) := by
  rw [capLow, dite_eq_left_of_eq_true (eq_true (show _ ∧ _ from hR))]
  rfl

end Tour

variable {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin precision K : ℕ} {base : Move ℕ} {tokens : ℕ}

section Spec

variable [NeZero N]
  (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
  (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
  (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)
  (hK : compatibleCapacity concreteParams.K 1 0 ≤ K) (hKt : K ≤ tokens)
include hfix hbase hbaseV hN hK hKt

/-- The capped moves of the rows of smaller budget are valid. -/
theorem capLowBelow_valid (R R' : RowCallData concreteParams.m) :
    (capLowBelow P read p N ζBits ηBits c margin precision K base tokens R R').Valid tokens
      (· < P) := by
  unfold capLowBelow
  split_ifs
  · exact (capLow_spec hfix hbase hbaseV hN hK hKt R'.clock R' rfl).1
  · exact stuckMove_valid _ _

/-- The capped moves of the rows of smaller budget are the positions read. -/
theorem capLowBelow_position (R r : RowCallData concreteParams.m) (hr : r.clock < R.clock)
    (hc : r.task.kind.isCorrection = true) {x : ℕ} (hx : x < P) :
    read.position r x =
      ((capLowBelow P read p N ζBits ηBits c margin precision K base tokens R r).up r.port
        x).map Prod.snd := by
  simp only [capLowBelow, hr, ↓reduceIte]
  exact (capLow_spec hfix hbase hbaseV hN hK hKt r.clock r rfl).2 hc x hx

/-- The tour of a proper row meets `Tour.Hyp`. -/
theorem capTour_hyp (R : RowCallData concreteParams.m) (hR : ProperRow R) :
    (capTour P read p N ζBits ηBits c margin precision K base tokens R hR).Hyp
      (capTourLegal P read p N ζBits ηBits c margin precision K base tokens R hR) (· < P)
      .start (.done []) PositionDescent.port K 5
      (capTourHeight P read p N ζBits ηBits c margin precision K base tokens R hR) :=
  expTour_hyp hbaseV (capLowBelow_valid hfix hbase hbaseV hN hK hKt R) hN _

open Classical in
/-- **The starts at the sink of the tour of a proper row** are as many as the exposed ports of
`cappedPos` with final position `y`. -/
theorem capTour_marks_length (R : RowCallData concreteParams.m) (hR : ProperRow R)
    (y : ZMod P) :
    ((capTour P read p N ζBits ηBits c margin precision K base tokens R hR).marks true
      (capTourHeight P read p N ζBits ηBits c margin precision K base tokens R hR)
        (y.val, .done [])).length =
      #{q : ZMod P × Fin N |
        capCut read p N ζBits ηBits c margin (capRoot P R hR).task R.clock
          (capRoot P R hR).env q.1 q.2 = some y ∧
        capExposed read p N ζBits ηBits c margin precision (capRoot P R hR).task R.clock
          (capRoot P R hR).env q.1 y} :=
  expTour_marks_length hfix hbase (capLowBelow_position hfix hbase hbaseV hN hK hKt R)
    hbaseV (capLowBelow_valid hfix hbase hbaseV hN hK hKt R) hN le_rfl hK y

end Spec

/-- **The capped move of the tour of a row of correction kind reaches the positions read**, for
self-answering reads whose base ports follow `base`. -/
theorem capTour_position [NeZero N]
    (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
    (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
    (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)
    (hK : compatibleCapacity concreteParams.K 1 0 ≤ K) (hKt : K ≤ tokens)
    (R : RowCallData concreteParams.m) (hR : ProperRow R) (hc : R.task.kind.isCorrection = true)
    {x : ℕ} (hx : x < P) :
    (((capTour P read p N ζBits ηBits c margin precision K base tokens R hR).capMove
      (capTourHeight P read p N ζBits ηBits c margin precision K base tokens R hR) K
        .start (.done [])).up R.port x).map Prod.snd = read.position R x := by
  rw [← capLow_eq]
  exact ((capLow_spec hfix hbase hbaseV hN hK hKt R.clock R rfl).2 hc x hx).symm

/-- **The product of a product line over the move procedure of a tour.** As
`productPort_digitProc`, with the move procedure `a.move` the move procedure `moveBody E K` of
the tour of the left row `rL`, a proper row of correction kind with port below `K`, instead of a
move assumed to reach the positions. Assumed are the edge procedure `E` of the tour
(`Turing.CounterProgram.WithCalls.Tour.EdgeHyp`) and the layout of the global registers: the
procedures that the move reaches (`D`) store only registers in `St`; the base registers `Ok`
hold a cursor below `P` at every place; `set` writes a cursor into registers in `St`; and a
cursor and the registers outside `St` determine the global registers. -/
theorem productPort_digitProc_of_tour [NeZero N]
    (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
    (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
    (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)
    (hK : compatibleCapacity concreteParams.K 1 0 ≤ K) (hKt : K ≤ tokens)
    {rL rR : RowCallData concreteParams.m} (hR : ProperRow rL)
    (hc : rL.task.kind.isCorrection = true) (hpK : rL.port < K)
    {Q : Turing.CounterProgram.WithCalls} {w : List Bool} {W G : ℕ} {S : Spec}
    {Rn : List ℕ → ℕ × PositionDescent.Node → Prop} {Rb : List ℕ → ℕ → Prop} {E n s : ℕ}
    (hE : Tour.EdgeHyp S Q w W G
      (capTour P read p N ζBits ηBits c margin precision K base tokens rL hR)
      (capTourLegal P read p N ζBits ηBits c margin precision K base tokens rL hR) (· < P) Rn Rb
      .start (.done []) PositionDescent.port K E n)
    (hWs : 16 * (2 * s + 1) ≤ W) (hs : 2 * K + 5 + 6 ≤ 2 ^ s) {a : ProductPortIdx}
    (hmove : Q.body a.move = Tour.moveBody E K) {D St : ℕ → Prop}
    (hD : ∀ q, D q → (∀ q' ∈ (Q.body q).calls, D q') ∧ ∀ j ∈ (Q.body q).stores, St j)
    (hMD : D a.move) {pl J J' Dd b B : ℕ} {Ok : List ℕ → Prop} {get : List ℕ → ℕ}
    {set : List ℕ → ℕ → List ℕ}
    (hport : ∀ {g} j, Ok g → (CounterProgram.write g pl j).getD a.port 0 = rL.port)
    (hOk : ∀ {g}, Ok g → get g < P ∧ ∀ j, Rb (CounterProgram.write g pl j) (get g))
    (hset : ∀ {g z}, Ok g → ∀ j, z < P → Rb (CounterProgram.write (set g z) pl j) z)
    (hsetSt : ∀ {g z} j, ¬ St j → (set g z).getD j 0 = g.getD j 0)
    (hget : ∀ g z, get (set g z) = z)
    (hRb : ∀ {g x x'}, Rb g x → Rb g x' → x = x')
    (hdet : ∀ {g g' x}, Rb g x → Rb g' x → (∀ j, ¬ St j → g.getD j 0 = g'.getD j 0) → g = g')
    (hL : DigitProc Q w W G pl a.left
      (fun g => Ok g ∧ (((capTour P read p N ζBits ηBits c margin precision K base tokens rL
        hR).capMove (capTourHeight P read p N ζBits ηBits c margin precision K base tokens rL
          hR) K .start (.done [])).up rL.port (get g)).isSome)
      (fun g j => (read.row rL (get g) j).val) J Dd b)
    (hRr : DigitProc Q w W G pl a.right
      (MovedOk (fun g => Ok g ∧ (((capTour P read p N ζBits ηBits c margin precision K base
        tokens rL hR).capMove (capTourHeight P read p N ζBits ηBits c margin precision K base
          tokens rL hR) K .start (.done [])).up rL.port (get g)).isSome) get set
        (((capTour P read p N ζBits ηBits c margin precision K base tokens rL hR).capMove
          (capTourHeight P read p N ζBits ηBits c margin precision K base tokens rL hR) K
            .start (.done [])).up rL.port))
      (fun g j => (read.row rR (get g) j).val) J Dd b)
    (hself : Q.body a.self = probeBody ⟨a.move, a.prod, a.port⟩)
    (hprod : Q.body a.prod = prodBody pl a.left a.mid)
    (hmid : Q.body a.mid = movedBody ⟨a.move, a.right, a.port⟩)
    (hvL : ∀ x, |streamVal fun j => (read.row rL x j).val| ≤ 1)
    (hvR : ∀ z, |streamVal fun j => (read.row rR z j).val| ≤ 1)
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (CounterProgram.write g pl j) ≤ G)
    (hWK : 2 * (2 * (MultiTapeTM.encNat (K + 12)).length + 1) ≤ W)
    (hW : 16 * (2 * B + 1) ≤ W) (hDd : 8 ≤ Dd) (hJB : J < 2 ^ B) (hB : J / 4 + 24 ≤ B)
    (hJ : J' + 18 ≤ J) :
    DigitProc Q w W G pl a.self Ok (fun g j =>
      (((read.position rL (get g)).map fun z =>
        NumExpr.digits (fun b => if b then read.row rR z else read.row rL (get g))
          (.mul (.leaf false) (.leaf true)) j).getD zeroDig).val) J' Dd
      (max b (16 * (2 * s + 1) + 1 + n) + 2 * movedCost K + 16 * Dd + 2000) := by
  have hT := capTour_hyp hfix hbase hbaseV hN hK hKt rL hR
  have hV := Tour.capMove_valid hT
    (h := capTourHeight P read p N ζBits ηBits c margin precision K base tokens rL hR)
  refine productPort_digitProc hself hprod hmid (fun d => Tour.movedHyp hT hE hWs hs
    (a := ⟨a.move, d, a.port⟩) hmove hD hMD hpK hport
    (fun hg => ⟨(hOk hg).1, (hOk hg).2⟩) (fun hg hu j => hset hg j (hV.up_eq hpK (hOk hg).1 hu).2.1)
    hsetSt hRb hdet) (fun g hg => capTour_position hfix hbase hbaseV hN hK hKt rL hR hc (hOk hg).1)
    hget hL hRr hvL hvR hG hWK hW hDd hJB hB hJ

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
