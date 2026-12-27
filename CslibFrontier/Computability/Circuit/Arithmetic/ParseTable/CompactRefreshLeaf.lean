/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRefreshRecvRegisters
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Compact refresh leaf

A refresh of a numbered binary level `L` (`RefreshNumbering`) restores each port `v` of the
refreshed level with one refresh stage: the immediate records at `v` in the address order of a
`RefreshNumbering.RefreshOrders`, one grouped port map, and the hidden word of the original
tensor. A compact head describes such a stage by a `Recipe.CompactOp.refresh`, whose numbers are
register indices and record addresses, together with a register program that computes the
widths and offsets those registers hold.

This module compiles one refresh leaf. `RefreshNumbering.compileRefreshLeafAt` appends the
registers of the hidden word (`RefreshNumbering.emitRefreshHidRegs`) and of the refresh map
(`RefreshNumbering.emitRefreshRecvRegs`) to a program, and builds the compact refresh op from
them:

* each record becomes the compact pieces of its field (`RefreshNumbering.refreshRecPieces`): a
  received half-wire for a bundle, restored slot or incident expander arc, a hidden half-field
  for an old half-field, and a hidden half-field or a segment of an external bundle for a tie
  end;
* the map reads the copy count, the tie directions and the refresh-word registers of every
  port and direction, and lists the addresses of the incident arcs and of the tie ends;
* the old output is the whole hidden word.

The compiler appends a number of registers that depends only on `p` and `d₀`, and it keeps a
bounded program bounded and the op bounded once the registers it reads are bounded. That the
compiled op materializes to the recipe of the refresh stage is left to a later file.

## Main definitions

* `RefreshNumbering.refreshRecPieces`: the compact pieces of the field of one record.
* `RefreshNumbering.buildRefreshOp`: the compact refresh op from the emitted registers.
* `RefreshNumbering.compileRefreshLeafAt`: emit the registers and build the op.
* `RefreshNumbering.refreshLeafRegCount`: the number of registers it appends
  (`RefreshNumbering.compileRefreshLeafAt_length`).

## Main results

* `RefreshNumbering.compileRefreshLeafAt_bounded`: the extended program and the op are bounded.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap BundlePlan.NativeRegionAdmission

variable {D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v)
  (slots : Slot D pad ≃ Fin d₀)

/-- The compact pieces of the field of one immediate record at the restored port `v`, reading
the widths of the old darts from the registers `midReg`, the hidden-word registers from `hid`
and the refresh-map registers from `rcv`. A bundle, a restored slot or an incident expander arc
is a received half-wire; an old half-field is a hidden half-field; a tie end is a hidden
half-field at its source end, and a segment of the outgoing or incoming external bundle at its
destination end. The local map has no field. -/
@[expose] def refreshRecPieces (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀) :
    Records (ports := ports) (pad := pad) v → List CompactPiece :=
  let here := (output L ports hn nl slots).nodes.symm v
  let recv (s : Fin d₀ ⊕ Fin d₀) : CompactPiece :=
    .recv (rcv.recvOff (finSumFinEquiv s)) (rcv.restoredW (finSumFinEquiv s))
  let half (side : Fin 2) (k : Fin (2 ^ p)) : CompactPiece :=
    if side = 0 then .hid (hid.outOff k) (midReg (outHalfArc L ports hn nl slots v k))
    else .hid (hid.inOff k) (midReg (inHalfArc L ports hn nl slots v k))
  fun
  | .localMap => []
  | .bundle side => [recv (if side = 0 then .inl (slots (.inl ())) else .inr (slots (.inl ())))]
  | .half side k => [half side k]
  | .restored side slot => [recv (if side = 0 then .inl (slots slot) else .inr (slots slot))]
  | .tie (t, j, k) l =>
    [if l.val = 0 then half t k
      else if t = 0 then .recv (rcv.outTieOff j) (midReg ((input L).edges.symm (here, j)))
      else
        let src := (base L).symm here
        .recv (rcv.incTieOff j) (midReg ((input L).edges.symm (src, (arrival L src).symm j)))]
  | .arc e => [recv (arcSide ports slots e)]

/-- The compact refresh op at the restored port `v`, from the hidden-word registers `hid` and
the refresh-map registers `rcv`. Its fields are the pieces of the records in the address order
`O.order`. Its one map has the port of `v`, the copy-count and tie-direction registers, as anchor
the position in `O.inc` of the expander arc leaving `v` in direction `anchor`, the addresses of
the incident expander arcs and of the tie ends, the refresh-word register `refWordReg a d` of
every port `a` and direction `d`, and the register of the old dart of each tie end. Its old output
is the hidden word. -/
@[expose] def buildRefreshOp (anchor : D) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : Fin (2 ^ p) → D → ℕ) (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀) :
    CompactOp :=
  let here := (output L ports hn nl slots).nodes.symm v
  .refresh
    { hiddenReg := hid.hiddenR
      fieldSpecs := List.ofFn fun i : Fin O.count =>
        refreshRecPieces L ports hn nl slots v midReg hid rcv (O.order.symm i)
      maps :=
        [{ portIdx := (finProdFinEquiv.symm v.1).2.val
           copiesReg := rcv.copiesR
           dirRegs := List.ofFn rcv.dirRegs
           anchor := (O.inc.symm ⟨((finProdFinEquiv.symm v.1).2, anchor), Or.inl rfl⟩).val
           supply := List.ofFn fun k => (O.order (.arc (O.inc k))).val
           payloadRegs := (List.finRange (2 ^ p)).flatMap fun a =>
             List.ofFn fun d : Fin O.dirCount => refWordReg a (O.dirs.symm d)
           tieFields := List.ofFn fun q => (O.order (.tie (O.ties q).1 (O.ties q).2)).val
           tieWidthRegs := List.ofFn fun q => midReg (planTieArc L here.1 (O.ties q).1) }]
      oldOut := [[.hid hid.zeroR hid.hiddenR]] }

/-- The number of registers `compileRefreshLeafAt` appends: those of the hidden word and those
of the refresh map. -/
@[expose] def refreshLeafRegCount (p d₀ : ℕ) : ℕ :=
  refreshHidRegCount p + refreshRecvRegCount p d₀

/-- The old arc of an outgoing half-field at `v` leaves the region of `v`. -/
private theorem outHalfArc_mem_incidentArcs (v : Fin (n * 2 ^ p) × BitString r)
    (k : Fin (2 ^ p)) :
    outHalfArc L ports hn nl slots v k ∈
      incidentArcs L {((output L ports hn nl slots).nodes.symm v).1} := by
  simp [incidentArcs, outHalfArc]

/-- The old arc of an incoming half-field at `v` enters the region of `v`. -/
private theorem inHalfArc_mem_incidentArcs (v : Fin (n * 2 ^ p) × BitString r)
    (k : Fin (2 ^ p)) :
    inHalfArc L ports hn nl slots v k ∈
      incidentArcs L {((output L ports hn nl slots).nodes.symm v).1} := by
  simp [incidentArcs, inHalfArc]

/-- The refresh op is bounded when the registers it names and the port of `v` are at most `M`,
the record addresses and the anchor position lie below `M + 1`, `1 ≤ L'`, and its lists, of the
records, tie directions, incident arcs, refresh words and tie ends, have length at most `L'`. -/
private theorem buildRefreshOp_bounded (anchor : D) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : Fin (2 ^ p) → D → ℕ) (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀)
    {M L' : ℕ}
    (hmid : ∀ a ∈ incidentArcs L {((output L ports hn nl slots).nodes.symm v).1}, midReg a ≤ M)
    (href : ∀ k d, refWordReg k d ≤ M)
    (hhid : hid.hiddenR ≤ M ∧ hid.zeroR ≤ M ∧ (∀ k, hid.outOff k ≤ M) ∧ ∀ k, hid.inOff k ≤ M)
    (hrcv : rcv.copiesR ≤ M ∧ (∀ i, rcv.dirRegs i ≤ M) ∧ (∀ s, rcv.restoredW s ≤ M) ∧
      (∀ s, rcv.recvOff s ≤ M) ∧ (∀ j, rcv.outTieOff j ≤ M) ∧ ∀ j, rcv.incTieOff j ≤ M)
    (hport : (finProdFinEquiv.symm v.1).2.val ≤ M) (hincM : O.incCount ≤ M + 1)
    (hfields : O.count ≤ M + 1) (h1 : 1 ≤ L') (hcount : O.count ≤ L')
    (hties : (tieEnum (2 ^ p)).length ≤ L') (hinc : O.incCount ≤ L')
    (htie : O.tieCount ≤ L') (hdirs : 2 ^ p * O.dirCount ≤ L') :
    (buildRefreshOp L ports hn nl slots anchor v O midReg refWordReg hid rcv).Bounded M L' := by
  obtain ⟨hhidR, hzeroR, houtOff, hinOff⟩ := hhid
  obtain ⟨hcop, hdir, hrestW, hrecvO, houtT, hincT⟩ := hrcv
  have hout (k) := hmid _ (outHalfArc_mem_incidentArcs L ports hn nl slots v k)
  have hin (k) := hmid _ (inHalfArc_mem_incidentArcs L ports hn nl slots v k)
  -- The tie segments read the old darts leaving the port of `v` and those entering it.
  have hsrc (j) : midReg ((input L).edges.symm ((output L ports hn nl slots).nodes.symm v, j)) ≤
      M := hmid _ (by simp [incidentArcs])
  have hdst (j) : midReg ((input L).edges.symm
      ((base L).symm ((output L ports hn nl slots).nodes.symm v), j)) ≤ M :=
    hmid _ (by simp [incidentArcs])
  have hidx (i : Fin O.count) : i.val ≤ M := Nat.lt_succ_iff.mp (i.isLt.trans_le hfields)
  unfold buildRefreshOp
  dsimp only [CompactOp.Bounded, CompactCopyStageSpec.Bounded, CompactCopyMapSpec.Bounded,
    CompactPiece.Bounded]
  simp only [List.forall_mem_singleton, List.length_singleton, List.flatMap_ofFn_prod,
    List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨hhidR, hcount, fun i => ?_, h1, ⟨hport, hcop, hties, hdir,
    Nat.lt_succ_iff.mp ((Fin.isLt _).trans_le hincM), hinc, fun _ => hidx _, hdirs,
    fun _ => href _ _, htie, fun _ => hidx _, htie,
    fun _ => hmid _ (demandOrder_symm_mem_incidentArcs L _ _)⟩, h1, h1, hzeroR, hhidR⟩
  match O.order.symm i with
  | .localMap => simp [refreshRecPieces]
  | .bundle _ | .restored _ _ | .arc _ =>
    simp [refreshRecPieces, h1, hrecvO, hrestW]
  | .half side _ =>
    by_cases hs : side = 0 <;>
      simp [refreshRecPieces, hs, h1, houtOff, hinOff, hout, hin]
  | .tie (t, _, _) l =>
    by_cases hl : l.val = 0 <;> by_cases ht : t = 0 <;>
      simp [refreshRecPieces, hl, ht, h1, houtOff, hinOff, houtT, hincT,
        hout, hin, hsrc, hdst]

variable (res power : ℕ) (anchor : D) (v : Fin (n * 2 ^ p) × BitString r)
  (O : RefreshOrders ports pad v) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
  (refWordReg : Fin (2 ^ p) → D → ℕ) (prog : List CompactReg)

/-- Compile the refresh leaf at the restored port `v`: append the hidden-word and refresh-map
registers to `prog`, reading the widths of the old darts from the registers `midReg` and the
refresh words from the registers `refWordReg`, with grid resolution `res` and power `power` for
the copy count and tie directions, and build the compact refresh op from them in the orders `O`,
anchored at the expander arc leaving `v` in direction `anchor`. -/
@[expose] def compileRefreshLeafAt : CompactOp × List CompactReg :=
  let hid := emitRefreshHidRegs L ports hn nl slots v midReg prog
  let rcv := emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg hid.prog
  (buildRefreshOp L ports hn nl slots anchor v O midReg refWordReg hid rcv, rcv.prog)

/-- `compileRefreshLeafAt` only appends to the program. -/
theorem compileRefreshLeafAt_prefix :
    prog <+: (compileRefreshLeafAt L ports hn nl slots res power anchor v O midReg refWordReg
      prog).2 :=
  (emitRefreshHidRegs_prefix ..).trans (emitRefreshRecvRegs_prefix ..)

/-- `compileRefreshLeafAt` appends `refreshLeafRegCount p d₀` registers. -/
theorem compileRefreshLeafAt_length :
    (compileRefreshLeafAt L ports hn nl slots res power anchor v O midReg refWordReg
      prog).2.length = prog.length + refreshLeafRegCount p d₀ := by
  unfold compileRefreshLeafAt refreshLeafRegCount
  dsimp only
  rw [emitRefreshRecvRegs_length, emitRefreshHidRegs_length, Nat.add_assoc]

/-- Compiling a refresh leaf keeps a bounded program bounded, and the compiled op is bounded,
when the registers of the old darts leaving or entering the region of `v` and every
refresh-word register are at most `M`, `res * power` and `power` are at most `M`, the emitted
registers, which lie below `prog.length + refreshLeafRegCount p d₀`, are at most `M`, and the
number of ties, the number of records and `2 ^ p` times the number of directions are at most
`L'`. -/
theorem compileRefreshLeafAt_bounded {M L' B : ℕ} (hp : ∀ g ∈ prog, g.Bounded M L' B)
    (hmid : ∀ a ∈ incidentArcs L {((output L ports hn nl slots).nodes.symm v).1}, midReg a ≤ M)
    (href : ∀ k d, refWordReg k d ≤ M) (hties : (tieEnum (2 ^ p)).length ≤ L')
    (hcount : O.count ≤ L') (hdirs : 2 ^ p * O.dirCount ≤ L') (hcop : res * power ≤ M)
    (hpow : power ≤ M) (hM : prog.length + refreshLeafRegCount p d₀ ≤ M + 1) :
    let c := compileRefreshLeafAt L ports hn nl slots res power anchor v O midReg refWordReg
      prog
    (∀ g ∈ c.2, g.Bounded M L' B) ∧ c.1.Bounded M L' := by
  -- The counts of the records, slots, incident arcs and tie ends at `v`.
  have hrec : O.count = refreshRecordCount (2 ^ p) d₀ O.dirCount :=
    Fin.equiv_iff_eq.mp ⟨O.order.symm.trans (ports.refreshRecordOrder _ (nl _) slots O.dirs)⟩
  have hslot : d₀ = 1 + (O.dirCount + pad) := Fin.equiv_iff_eq.mp
    ⟨slots.symm.trans (((finOneEquiv.symm.sumCongr (O.dirs.sumCongr (.refl _))).trans
      ((Equiv.refl _).sumCongr finSumFinEquiv)).trans finSumFinEquiv)⟩
  have hinc : O.incCount = O.dirCount + O.dirCount := Fin.equiv_iff_eq.mp
    ⟨O.inc.trans ((ports.portArcNumbers _ (nl _)).symm.trans
      ((O.dirs.sumCongr O.dirs).trans finSumFinEquiv))⟩
  have htie : O.tieCount = 2 * (2 ^ p + 2 ^ p) := Fin.equiv_iff_eq.mp
    ⟨O.ties.trans ((tieEndNumbers _).symm.trans
      (((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv))⟩
  have hlen : (tieEnum (2 ^ p)).length = 2 * (2 ^ p * 2 ^ p) := by simp [tieEnum]
  have hsq : 2 * 2 ^ p ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul_right _ hn
  have hdir2 : 2 * O.dirCount ≤ 2 ^ p * O.dirCount := Nat.mul_le_mul_right _ hn
  unfold refreshRecordCount at hrec
  unfold refreshLeafRegCount refreshHidRegCount refreshRecvRegCount at hM
  unfold compileRefreshLeafAt
  extract_lets hid rcv
  obtain ⟨hidRegs, hhid⟩ :=
    emitRefreshHidRegs_bounded L ports hn nl slots v midReg prog hp
      (fun k => hmid _ (outHalfArc_mem_incidentArcs L ports hn nl slots v k))
      (fun k => hmid _ (inHalfArc_mem_incidentArcs L ports hn nl slots v k)) (by omega)
      (by unfold refreshHidRegCount; omega)
  obtain ⟨rcvRegs, hrcv⟩ :=
    emitRefreshRecvRegs_bounded L ports hn nl slots res power v midReg refWordReg hid.prog
      hidRegs hmid (fun k d _ => href k d) hties (by omega) hcop hpow
      (by rw [emitRefreshHidRegs_length]; unfold refreshHidRegCount refreshRecvRegCount; omega)
  exact ⟨rcvRegs, buildRefreshOp_bounded L ports hn nl slots anchor v O midReg refWordReg hid
    rcv hmid href hhid hrcv (by have := (finProdFinEquiv.symm v.1).2.isLt; omega) (by omega)
    (by omega) (by omega) hcount hties (by omega) (by omega) hdirs⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
