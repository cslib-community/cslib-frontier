/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactCatalog
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkLeaf
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactMapMaterialize
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectedCopyCounts

/-!
# Soundness of the compact shrinking leaf compiler

`CompactShrinkLeaf` compiles one shrinking leaf at an output position `v` into register
instructions and a compact shrinking operation. This file proves that the operation, materialized
from the catalog `BinaryLane.numberedCatalog` with the register values of the run of the program,
pushes the recipe of `BinaryLane.ShrinkVertexStep.shrinkStageData`.

The proof combines the soundness lemmas of the five register emitters, which name the value each
emitted register holds, with `BinaryLane.compactMapSpec_materialize_eq_shrinkMap` for the party
maps. The width and payload registers need to hold their values only for the darts and motifs read
at `v` (`NeedDart ∅ {v}` and `NeedMotif ∅ {v}`), as in `compileShrinkLeaf_bounded`. The caps of the
emitters follow from one product bound on the `out + out` received half-wires: there are at most
`4 * roleCount j` private words, the output degree is at least that, and at grid power `0` every
width read at `v` is `0`.

## Main results

* `BinaryLane.ShrinkVertexStep.compileShrinkLeaf_sound`: the compiled operation yields the recipe
  of `shrinkStageData`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout
open Cslib.ForMathlib.Fin (balancedBlockSize sum_balancedBlockSize)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

section Materialize

variable {K D : Type} [CommSemiring K] [Fintype D] (label : K → ℕ) (T : BlockTables K D)
  (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (payReg : step.geometry.Motif → Supply → ℕ)
  (fib : ShrinkFiberRegs O.ownerCount (2 ^ j)) (priv : ShrinkPrivRegs O.privCount)
  (outR : ShrinkOutRegs out) (dirR : ShrinkMapDirRegs O.mapCount)
  (padR : ShrinkMapPadRegs O.mapCount) (bound : ℕ) (regs : List ℕ)

local notation "old " m => BundleOrder.demandAt (relativeBundleOrder step.geometry)
  (WidthNetwork.width (step.inputNetwork N)) m
local notation "mot " k => LocalMap.motif (O.mapOrder.symm k)
local notation "LM" => step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)

/-- The compact pieces of a record materialize to its pieces when the registers hold the widths,
offsets and paddings they name. -/
private theorem map_materialize_shrinkRecPieces
    (horder : term.order = relativeBundleOrder step.geometry)
    (hzero : regVal bound regs fib.zeroR = 0)
    (hhalf : ∀ o i, (CompactPiece.hid (fib.halfOff (finProdFinEquiv (o, i)))
        (inReg (step.ownerHalfArc v O.owners o i))).materialize bound regs =
      .hid (step.halfOffset N v O.owners o i) (step.halfWidth N v O.owners o i))
    (hprivOff : ∀ i, regVal bound regs (priv.privOff i) =
      step.privOffset N term v O.owners O.privOrder i)
    (hprivW : ∀ i, regVal bound regs (priv.privW i) = step.privWidth N term v O.privOrder i)
    (hrecv : ∀ s, regVal bound regs (outR.recvOff s) =
      Packing.offset (levelRecWidth B v (step.outputNumbering.network term.network).width) id s)
    (houtW : ∀ s, regVal bound regs (outR.outHalfW s) =
      levelRecWidth B v (step.outputNumbering.network term.network).width s)
    (habOff : ∀ k, regVal bound regs (dirR.abOff k) =
      Packing.offset (balancedBlockSize
        (∑ i, (relativeBundleOrder step.geometry).abWidths (step.inputNetwork N).width (mot k) i)
        (3 * quarter (2 ^ j))) id ((relativeBundleOrder step.geometry).motifOrder.symm (mot k)).2)
    (hdemAb : ∀ k, regVal bound regs (dirR.demAb k) = (old (mot k)) .ab)
    (hcd : ∀ m : LM, regVal bound regs (inReg (step.motifArc m.motif)) = (old m.motif) .cd)
    (hpad : ∀ m : LM, regVal bound regs (padR.pad (O.mapOrder m)) =
      gridCopies (old m.motif) T.grid.resolution T.grid.power *
          targetWidth (fun e => T.grid.power *
            gridDirection (old m.motif) T.grid.resolution T.grid.power e) m.party -
        targetWidth (old m.motif) m.party)
    (hsupW : ∀ (m : LM) e, regVal bound regs (padR.supW (O.mapOrder m) e) = term.width m.motif e)
    (item : step.Records v) :
    (step.shrinkRecPieces v O inReg fib priv outR dirR padR item).map
        (CompactPiece.materialize bound regs) =
      step.recordPieces N term v O.owners O.privOrder O.order T.grid grid item := by
  match item with
  | .inl _ => exact congrArg (fun x => [x]) (congrArg₂ Piece.recv (hrecv _) (houtW _))
  | .inr (.inl _) => exact congrArg (fun x => [x]) (hhalf _ _)
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    dsimp only [shrinkRecPieces, recordPieces, demandPieces, LocalMap.party]
    cases p <;>
      simp only [abSlice, cdSlice, List.map_cons, List.map_nil, CompactPiece.materialize,
        targetWidth, LocalMap.party, grid.direction_eq, horder, habOff, hdemAb, hcd, hpad, hzero,
        Equiv.symm_apply_apply]
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    dsimp only [shrinkRecPieces, recordPieces, supplyPieces]
    by_cases habs : firstGroup e.val = step.layout <;>
      simp only [habs, ↓reduceDIte, List.map_cons, List.map_nil, CompactPiece.materialize,
        privPiece, hprivOff, hprivW, hsupW, hzero]
  | .inr (.inr ⟨⟨_, _, .inr (.inr (.inr _))⟩, _⟩) =>
    simp only [shrinkRecPieces, recordPieces, privPiece, List.map_cons, List.map_nil,
      CompactPiece.materialize, hprivOff, hprivW]

/-- The compact shrinking operation materializes to the stage data of `shrinkStageData` when the
registers hold the widths, offsets, paddings, copy counts, grid directions and payload words it
names, the incident supplies are numbered as the catalog numbers them, and the scalar numbers
agree with `label`. -/
private theorem yields_buildShrinkOp (horder : term.order = relativeBundleOrder step.geometry)
    (hinc : ∀ p e, ((O.inc p).symm e).val = Finite.equivFin (Incident p) e)
    (number : ∀ m, ((step.preparedTerm N term T.grid grid).mapParameters v m).Parameter → ℕ)
    (hnumber : ∀ (m : LM) (a : T.grid.PartyParameters (grid.direction m.motif)),
      a.party = m.party → number m a = label (T.grid.scalar (grid.direction m.motif) a))
    (hzero : regVal bound regs fib.zeroR = 0)
    (hhalf : ∀ o i, (CompactPiece.hid (fib.halfOff (finProdFinEquiv (o, i)))
        (inReg (step.ownerHalfArc v O.owners o i))).materialize bound regs =
      .hid (step.halfOffset N v O.owners o i) (step.halfWidth N v O.owners o i))
    (hhidden : regVal bound regs priv.hiddenR =
      step.fiberWidth N v O.owners + step.privateWidth N term v O.privOrder)
    (hprivOff : ∀ i, regVal bound regs (priv.privOff i) =
      step.privOffset N term v O.owners O.privOrder i)
    (hprivW : ∀ i, regVal bound regs (priv.privW i) = step.privWidth N term v O.privOrder i)
    (hrecv : ∀ s, regVal bound regs (outR.recvOff s) =
      Packing.offset (levelRecWidth B v (step.outputNumbering.network term.network).width) id s)
    (houtW : ∀ s, regVal bound regs (outR.outHalfW s) =
      levelRecWidth B v (step.outputNumbering.network term.network).width s)
    (habOff : ∀ k, regVal bound regs (dirR.abOff k) =
      Packing.offset (balancedBlockSize
        (∑ i, (relativeBundleOrder step.geometry).abWidths (step.inputNetwork N).width (mot k) i)
        (3 * quarter (2 ^ j))) id ((relativeBundleOrder step.geometry).motifOrder.symm (mot k)).2)
    (hdemAb : ∀ k, regVal bound regs (dirR.demAb k) = (old (mot k)) .ab)
    (hcd : ∀ m : LM, regVal bound regs (inReg (step.motifArc m.motif)) = (old m.motif) .cd)
    (hpad : ∀ m : LM, regVal bound regs (padR.pad (O.mapOrder m)) =
      gridCopies (old m.motif) T.grid.resolution T.grid.power *
          targetWidth (fun e => T.grid.power *
            gridDirection (old m.motif) T.grid.resolution T.grid.power e) m.party -
        targetWidth (old m.motif) m.party)
    (hsupW : ∀ (m : LM) e, regVal bound regs (padR.supW (O.mapOrder m) e) = term.width m.motif e)
    (hcop : ∀ k, regVal bound regs (dirR.cop k) =
      gridCopies (old (mot k)) T.grid.resolution T.grid.power)
    (hdirAb : ∀ k, regs.getD (dirR.dirAb k) 0 =
      gridDirection (old (mot k)) T.grid.resolution T.grid.power .ab)
    (hdirCd : ∀ k, regs.getD (dirR.dirCd k) 0 =
      gridDirection (old (mot k)) T.grid.resolution T.grid.power .cd)
    (hchecks : ∀ k e, regVal bound regs (payReg (mot k) e) = ((grid.choice (mot k)).val e).val) :
    ((step.buildShrinkOp v O inReg payReg fib priv outR dirR padR).materialize
        (numberedCatalog label T) bound regs).Yields
      (step.shrinkStageData N term v O.owners O.privOrder O.order T.grid grid O.mapOrder O.inc
        number).recipe := by
  obtain ⟨count, order, oc, owners, pc, privOrder, mc, mapOrder, c, inc⟩ := O
  obtain rfl : c = fun p => Nat.card (Incident p) :=
    funext fun p => (Nat.card_eq_of_equiv_fin (inc p).symm).symm
  obtain rfl : inc = fun p => (Finite.equivFin (Incident p)).symm :=
    funext fun p => Equiv.symm_bijective.injective (Equiv.ext fun e => Fin.ext (hinc p e))
  refine fun stack => congrArg (StageData.recipe · :: stack) ?_
  dsimp only [CompactStageSpec.materialize, shrinkStageData, buildShrinkOp]
  congr 1
  · rw [shrinkFields, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => step.map_materialize_shrinkRecPieces T N term grid v
      _ inReg fib priv outR dirR padR bound regs horder hzero hhalf hprivOff hprivW hrecv houtW
      habOff hdemAb hcd hpad hsupW _)
  · rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun k => ?_)
    refine compactMapSpec_materialize_eq_shrinkMap label T step N term grid v _ _ _ (hnumber _)
      bound regs _ rfl ?_ (by rw [horder]; exact hcop k) rfl rfl rfl
      fun i => (congrArg (regVal bound regs) (by fin_cases i <;> rfl)).trans (hchecks k _)
    simp only [List.map_cons, List.map_nil, hdirAb, hdirCd, grid.direction_eq, horder]
  · simp only [List.map_ofFn, Function.comp_def, halfPiece, Equiv.apply_symm_apply]
    exact congrArg List.ofFn (funext fun o => congrArg List.ofFn (funext (hhalf o)))

end Materialize

/-- `compileShrinkLeaf_sound` under the cap premises of main's five register emitters, stated
with a width bound `Wmax` and a word bound `WordMax`. -/
private theorem sound_of_caps {K D : Type} [CommSemiring K] [Fintype D]
    (label : K → ℕ) (T : BlockTables K D) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
    (hinc : ∀ p e, ((O.inc p).symm e).val = Finite.equivFin (Incident p) e)
    (number : ∀ m, ((step.preparedTerm N term T.grid grid).mapParameters v m).Parameter → ℕ)
    (hnumber : ∀ (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
      (a : T.grid.PartyParameters (grid.direction m.motif)), a.party = m.party →
        number m a = label (T.grid.scalar (grid.direction m.motif) a))
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (payReg : step.geometry.Motif → Supply → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.compileShrinkLeaf T.grid.resolution T.grid.power v O inReg payReg prog).2 <+:
      prog')
    (hin : ∀ a, step.NeedDart ∅ {v} (step.inputNumbering.edges a) →
      RegHolds bound halo prog (inReg a) (N.width a) ∧ N.width a ≤ Wmax)
    (hpay : ∀ m, step.NeedMotif ∅ {v} m → ∀ e,
      RegHolds bound halo prog (payReg m e) ((grid.choice m).val e).val ∧
        ((grid.choice m).val e).val ≤ WordMax)
    (hhidden : step.fiberWidth N v O.owners +
      O.privCount * ((Wmax + 1) * T.grid.power + WordMax) ≤ bound)
    (hout : (out + out) * ((Wmax + 1) * T.grid.power + WordMax) ≤ bound)
    (hdir : max (quarter (2 ^ j) * Wmax) (Wmax + 1) ≤ bound)
    (hpad : Wmax + max (T.grid.power + WordMax) Wmax ≤ bound) :
    ((step.compileShrinkLeaf T.grid.resolution T.grid.power v O inReg payReg prog).1.materialize
        (numberedCatalog label T) bound (runCompactRegs bound halo prog')).Yields
      (step.shrinkStageData N term v O.owners O.privOrder O.order T.grid grid O.mapOrder O.inc
        number).recipe := by
  obtain ⟨hread, half⟩ := step.reads_of_need v O.owners hin hpay
  unfold compileShrinkLeaf at hpref ⊢
  extract_lets fib priv outR dirR padR at hpref
  have hp_0f : prog <+: fib.prog := step.emitShrinkFiberRegs_prefix ..
  have hp_fp : fib.prog <+: priv.prog := step.emitShrinkPrivRegs_prefix ..
  have hp_fd : fib.prog <+: dirR.prog :=
    (hp_fp.trans (step.emitShrinkOutRegs_prefix ..)).trans (step.emitShrinkMapDirRegs_prefix ..)
  have hp_0p := hp_0f.trans hp_fp
  have hp_0o : prog <+: outR.prog := hp_0p.trans (step.emitShrinkOutRegs_prefix ..)
  have hp_0d := hp_0f.trans hp_fd
  have hdir' : dirR.prog <+: prog' := (step.emitShrinkMapPadRegs_prefix ..).trans hpref
  have hout' : outR.prog <+: prog' := (step.emitShrinkMapDirRegs_prefix ..).trans hdir'
  have hpriv' : priv.prog <+: prog' := (step.emitShrinkOutRegs_prefix ..).trans hout'
  have hfib' : fib.prog <+: prog' := (step.emitShrinkPrivRegs_prefix ..).trans hpriv'
  have h0' := hp_0f.trans hfib'
  have mono {p} (h : prog <+: p) {x y W : ℕ} (hx : RegHolds bound halo prog x y ∧ y ≤ W) :
      RegHolds bound halo p x y ∧ y ≤ W := hx.imp_left (·.mono h)
  have hpriv (i : Fin O.privCount) := hread _ ⟨_, (O.privOrder.symm i).1.property⟩
  have hmap (k : Fin O.mapCount) := hread _ ⟨_, (O.mapOrder.symm k).roleSite_eq⟩
  obtain ⟨hfibR, hzeroR, hhalfR⟩ := step.emitShrinkFiberRegs_sound N v O.owners inReg
    (fun o i => (half o i).1) ((Nat.le_add_right ..).trans hhidden)
  obtain ⟨hprivR, hprivOffR, hhiddenR⟩ :=
    step.emitShrinkPrivRegs_sound T.grid N term horder grid v O.owners O.privOrder
      inReg payReg fib.fiberW hfibR (fun i k => mono hp_0f ((hpriv i).1 k))
      (fun i => mono hp_0f (hpriv i).2.1) (fun i => mono hp_0f ((hpriv i).2.2 _))
      (le_of_max_le_left hdir) hhidden
  obtain ⟨houtHalfR, hrecvR⟩ :=
    step.emitShrinkOutRegs_sound T.grid N term horder grid v inReg payReg
      (fun _ _ m _ hs k => mono hp_0p ((hread m (step.exists_roleSite_of_halfArc v _ hs)).1 k))
      (fun _ _ m _ hs => mono hp_0p (hread m (step.exists_roleSite_of_halfArc v _ hs)).2.1)
      (fun _ e m _ hs => mono hp_0p ((hread m (step.exists_roleSite_of_halfArc v _ hs)).2.2 e))
      hout
  obtain ⟨hdemR, hcopR, hdirAbR, hdirCdR, habOffR⟩ :=
    step.emitShrinkMapDirRegs_sound T.grid.resolution T.grid.power N
      (fun k => (O.mapOrder.symm k).motif) inReg (fun k i => mono hp_0o ((hmap k).1 i))
      (fun k => mono hp_0o (hmap k).2.1) hdir
  obtain ⟨hpadR, hsupWR⟩ :=
    step.emitShrinkMapPadRegs_sound T.grid.resolution T.grid.power
      (fun k => (O.mapOrder.symm k).motif) (fun k => (O.mapOrder.symm k).party) inReg payReg
      fib.zeroR dirR _ (fun k e => ((grid.choice (O.mapOrder.symm k).motif).val e).val)
      (hzeroR.mono hp_fd) hdemR
      (fun k => by simpa only [← step.demandAt_cd_eq N] using (hmap k).2.1.1.mono hp_0d)
      hcopR hdirAbR hdirCdR (fun k e => mono hp_0d ((hmap k).2.2 e))
      (fun k e => Demand.casesOn e ((step.motifBounds 0 0 N _ (fun i => ((hmap k).1 i).2)
        (hmap k).2.1.2).ab) ((step.demandAt_cd_eq N _).trans_le (hmap k).2.1.2)) hpad
  exact step.yields_buildShrinkOp label T N term grid v O inReg payReg fib priv outR dirR padR
    bound _ horder hinc number hnumber (hzeroR.regVal hfib')
    (fun o i => congrArg₂ Piece.hid ((hhalfR o i).regVal hfib')
      (((half o i).1.regVal h0').trans (step.width_ownerHalfArc ..)))
    (hhiddenR.regVal hpriv') (fun i => (hprivOffR i).regVal hpriv')
    (fun i => (hprivR i).regVal hpriv') (fun s => (hrecvR s).regVal hout')
    (fun s => (houtHalfR s).regVal hout') (fun k => (habOffR k).regVal hdir')
    (fun k => (hdemR k).regVal hdir')
    (fun m => ((hread _ ⟨_, m.roleSite_eq⟩).2.1.1.regVal h0').trans (step.demandAt_cd_eq N _).symm)
    (fun m => by simpa using (hpadR (O.mapOrder m)).regVal hpref)
    (fun m e => by
      simpa using ((hsupWR (O.mapOrder m) e).regVal hpref).trans
        (step.term_width_eq_grid T.grid N term horder grid _ e).symm)
    (fun k => (hcopR k).regVal hdir') (fun k => (hdirAbR k).getD hdir')
    (fun k => (hdirCdR k).getD hdir') (fun k e => ((hmap k).2.2 e).1.regVal h0')

/-! ### Deriving the caps -/

/-- There are `4 * roleCount j` private supply words at `v`: each of the four supplies of the group
of the layout is private at one site. -/
private theorem privCount_le (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (O : step.ShrinkOrders v) : O.privCount ≤ 4 * roleCount j := by
  let e : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) ≃
      {a : (s : Site) × step.geometry.Motif × Private step.layout s //
        step.geometry.recordSite step.layout id a = step.outputNumbering.nodes.symm v} :=
    { toFun := fun x => ⟨⟨x.1.val.2, x.1.val.1, x.2⟩, x.1.property⟩
      invFun := fun y => ⟨⟨(y.val.2.1, y.val.1), y.property⟩, y.val.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h4 : ∀ b, ∑ s, Fintype.card (Private b s) = 4 := by decide
  rw [← Nat.card_eq_of_equiv_fin O.privOrder, Nat.card_congr e, step.geometry.card_roleRecords]
  simp only [Nat.card_eq_fintype_card, h4, Nat.mul_comm _ 4, le_refl]

/-- The output degree is at least `4 * roleCount j`: each of the four shared supplies of a motif
keeps an output slot at the site of its source. -/
private theorem four_roleCount_le_out {K : Type} {N : A.Network K}
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))) :
    4 * roleCount j ≤ out := by
  have h4 : ∀ b, 4 ≤ ∑ e : Supply, if firstGroup e = b then 0 else 1 := by decide
  have hsum : 4 ≤ ∑ e, Geometry.keptCount (2 ^ j) out step.layout e := by
    refine (h4 step.layout).trans (Finset.sum_le_sum fun e _ => ?_)
    by_cases h : firstGroup e = step.layout
    · simp only [h, ↓reduceIte, Nat.zero_le]
    · simp only [h, ↓reduceIte]
      exact term.kept_pos ⟨e, h⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ hsum).trans (Geometry.slotDegree_le step.layout out)

/-- At grid power `0` the grid term fits only zero demands, so every dart read at `v` has width
`0`. -/
private theorem width_eq_zero (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {K D : Type}
    [CommSemiring K] [Fintype D]
    (T : BlockTables K D) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term) (h0 : T.grid.power = 0)
    (a : Arc n (2 ^ j) (shrinkBits j r)) (ha : step.NeedDart ∅ {v} (step.inputNumbering.edges a)) :
    N.width a = 0 := by
  let O := relativeBundleOrder step.geometry
  have hdem (m) : O.demandAt (step.inputNetwork N).width m .ab = 0 ∧
      O.demandAt (step.inputNetwork N).width m .cd = 0 := by
    have ha := grid.fits m .a
    have hc := grid.fits m .c
    simp only [targetWidth, h0, zero_mul, Finset.sum_const_zero, Nat.le_zero, horder] at ha hc
    exact ⟨ha, hc⟩
  have hdart (m) (e) (hd : O.DemandDart m e) : (step.inputNetwork N).width e = 0 := by
    rcases hd with ⟨i, rfl⟩ | rfl
    · have hk : 0 < 3 * quarter (2 ^ j) := by have := two_le_quarter j; omega
      have hsum : ∑ i, (step.inputNetwork N).width (O.abArc (O.motifOrder.symm m).1 i) = 0 := by
        refine (sum_balancedBlockSize _ hk).symm.trans (Finset.sum_eq_zero fun k _ => ?_)
        simpa [BundleOrder.demandAt, BundleOrder.demandWidths, pairWidth] using
          (hdem (O.motifOrder ((O.motifOrder.symm m).1, k))).1
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hsum.le)
    · simpa [BundleOrder.demandAt, BundleOrder.demandWidths, pairWidth] using (hdem m).2
  have h := ha.elim (fun ⟨_, _, ht⟩ => (O.exists_localMap_demandDart step.layout _ _ ht).elim
    fun lm hd => hdart _ _ hd) fun ⟨m, _, hd⟩ => hdart m _ hd
  change N.width (step.inputNumbering.edges.symm (step.inputNumbering.edges a)) = 0 at h
  rwa [Equiv.symm_apply_apply] at h

/-- The width of the fiber is at most `W` per half-wire. -/
private theorem fiberWidth_le (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {K : Type}
    (N : A.Network K) {oc W : ℕ}
    (owners : {u // step.place u = v} ≃ Fin oc)
    (hw : ∀ o i, N.width (step.ownerHalfArc v owners o i) ≤ W) :
    step.fiberWidth N v owners ≤ oc * ((2 ^ j + 2 ^ j) * W) := by
  have owner (o) : step.ownerWidth N v owners o ≤ (2 ^ j + 2 ^ j) * W := by
    simpa [ownerWidth, step.width_ownerHalfArc] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw o i)
  simpa [fiberWidth] using Finset.sum_le_sum (s := Finset.univ) (fun o _ => owner o)

/-- The `fiberCount j` owners have `2 ^ j + 2 ^ j` half-wires each, at most `4 * roleCount j` in
all. -/
private theorem fiberCount_mul_le : fiberCount j * (2 ^ j + 2 ^ j) ≤ 4 * roleCount j := by
  obtain ⟨c, hc⟩ : 4 ∣ fiberCount j := Dvd.dvd.mul_right
    (Nat.pow_dvd_pow 2 (by have := Nat.one_le_two_pow (n := j); omega : 2 ≤ 2 * 2 ^ j + 1)) _
  rw [roleCount, hc, Nat.mul_div_cancel_left c (by decide)]
  nlinarith [Nat.one_le_two_pow (n := j)]

/-- **Soundness of `compileShrinkLeaf`.** Suppose that in the run of `prog` capped at `bound`, the
register `inReg a` of every input arc read at `v` (`NeedDart ∅ {v}`) holds its width, at most
`Wmax`, and the register `payReg m e` of every motif read at `v` (`NeedMotif ∅ {v}`) holds the
payload word of the selected grid term, at most `WordMax`. Suppose that the term uses the canonical
bundle order (`horder`), that the incident orders of `O` are the orders `Finite.equivFin` listed by
the catalog (`hinc`), and that `number` numbers the scalars of the party of every map by `label`
(`hnumber`). If `bound` is positive and at least `out + out` times
`(Wmax + 1) * T.grid.power + WordMax` (`hout`), then in the run of every program `prog'` extending
the compiled one, the compiled operation, materialized from `numberedCatalog label T`, yields the
recipe of `shrinkStageData`. -/
theorem compileShrinkLeaf_sound {K D : Type} [CommSemiring K] [Fintype D]
    (label : K → ℕ) (T : BlockTables K D) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
    (hinc : ∀ p e, ((O.inc p).symm e).val = Finite.equivFin (Incident p) e)
    (number : ∀ m, ((step.preparedTerm N term T.grid grid).mapParameters v m).Parameter → ℕ)
    (hnumber : ∀ (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
      (a : T.grid.PartyParameters (grid.direction m.motif)), a.party = m.party →
        number m a = label (T.grid.scalar (grid.direction m.motif) a))
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (payReg : step.geometry.Motif → Supply → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.compileShrinkLeaf T.grid.resolution T.grid.power v O inReg payReg prog).2 <+:
      prog')
    (hin : ∀ a, step.NeedDart ∅ {v} (step.inputNumbering.edges a) →
      RegHolds bound halo prog (inReg a) (N.width a) ∧ N.width a ≤ Wmax)
    (hpay : ∀ m, step.NeedMotif ∅ {v} m → ∀ e,
      RegHolds bound halo prog (payReg m e) ((grid.choice m).val e).val ∧
        ((grid.choice m).val e).val ≤ WordMax)
    (hout : (out + out) * ((Wmax + 1) * T.grid.power + WordMax) ≤ bound) (hbound : 0 < bound) :
    ((step.compileShrinkLeaf T.grid.resolution T.grid.power v O inReg payReg prog).1.materialize
        (numberedCatalog label T) bound (runCompactRegs bound halo prog')).Yields
      (step.shrinkStageData N term v O.owners O.privOrder O.order T.grid grid O.mapOrder O.inc
        number).recipe := by
  have hR := step.four_roleCount_le_out term
  have hpc := step.privCount_le v O
  have hfc := fiberCount_mul_le (j := j)
  have hq : quarter (2 ^ j) ≤ roleCount j :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j) |>.trans' (Nat.le_mul_of_pos_left _ (by decide))
  have hq2 := two_le_quarter j
  generalize roleCount j = R at hR hpc hfc hq
  have hoc := (step.shrinkOrders_bounds v O).1
  rw [add_mul] at hout
  rcases Nat.eq_zero_or_pos T.grid.power with h0 | hP
  · have hz := step.width_eq_zero v T N term horder grid h0
    have hfib := step.fiberWidth_le v N (W := 0) O.owners
      (step.reads_of_need v O.owners (Q := fun _ _ => True) (fun a ha => (hz a ha).le)
        fun _ _ _ => trivial).2
    have := Nat.mul_le_mul_right WordMax (hpc.trans hR)
    have := Nat.le_mul_of_pos_left WordMax (show 0 < out by omega)
    simp only [h0, mul_zero, zero_add] at hout hfib
    refine step.sound_of_caps label T N term horder grid v O hinc number hnumber inReg payReg
      (Wmax := 0) hpref (fun a ha => ⟨(hin a ha).1, (hz a ha).le⟩) hpay ?_ ?_ ?_ ?_ <;>
      simp only [h0, mul_zero, zero_add, add_mul, max_le_iff] <;> omega
  have hE : Wmax + T.grid.power ≤ (Wmax + 1) * T.grid.power := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hP) _
  have hfib := (step.fiberWidth_le v N O.owners (step.reads_of_need v O.owners
    (Q := fun _ _ => True) (fun a ha => (hin a ha).2) fun _ _ _ => trivial).2).trans_eq
      (by rw [hoc, ← Nat.mul_assoc])
  have hWE : Wmax ≤ (Wmax + 1) * T.grid.power + WordMax := by omega
  have h1 := (Nat.mul_le_mul_right Wmax hfc).trans (Nat.mul_le_mul_left (4 * R) hWE)
  have h2 := Nat.mul_le_mul_right ((Wmax + 1) * T.grid.power + WordMax) (hpc.trans hR)
  have h3 := Nat.mul_le_mul_right ((Wmax + 1) * T.grid.power + WordMax) hR
  have h4 := Nat.mul_le_mul (show quarter (2 ^ j) ≤ 4 * R by omega) hWE
  have h5 := Nat.le_mul_of_pos_left ((Wmax + 1) * T.grid.power + WordMax) (show 0 < out by omega)
  refine step.sound_of_caps label T N term horder grid v O hinc number hnumber inReg payReg
    hpref hin hpay (by omega) (by rw [add_mul]; omega) (max_le (by omega) (by omega)) ?_
  rw [← max_add_add_left]
  exact max_le (by omega) (by omega)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
