/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactCatalog
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRefreshLeaf
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactMapMaterialize
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftReceivedWidths
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Soundness of the compact refresh leaf

A refresh of a numbered binary level `L` restores each port `v` of the refreshed level with one
refresh stage, `RefreshNumbering.refreshStageData`: the immediate records at `v`, one grouped
port map, and the hidden word of the original tensor. The compiler
`RefreshNumbering.compileRefreshLeafAt` describes this stage by a compact refresh op, whose
numbers are register indices and record addresses, and appends to a register program the
registers of the hidden word (`RefreshNumbering.emitRefreshHidRegs`) and of the refresh map
(`RefreshNumbering.emitRefreshRecvRegs`). This file shows that the compiled op materializes to
the recipe of the stage:

* `RefreshNumbering.emitRefreshRecvRegs_sound`: the refresh-map registers hold the number of
  copies, the grid direction of each tie, the restored width and received offset of each
  oriented half-wire at `v`, and the received offset of each tie segment of the two external
  bundles, once the registers they read hold the widths of the old darts at the region of `v`
  and the payload of its template, the copies have the header bits of the template, and the grid
  directions and the received word of `v` are at most the register cap.
* `RefreshNumbering.compileRefreshLeafAt_sound`: materialized from the fixed catalog
  `BinaryLane.numberedCatalog` of the block tables, the compiled op pushes the recipe of
  `RefreshNumbering.refreshStageData`, in any address order of the records and in the incident,
  tie and direction orders `Finite.equivFin` of the catalog. The register facts give the record
  pieces, and `BinaryLane.compactCopyMapSpec_materialize_eq_refreshCopyMap` gives the map.

## Main results

* `RefreshNumbering.emitRefreshRecvRegs_sound`: the refresh-map registers hold their values.
* `RefreshNumbering.compileRefreshLeafAt_sound`: the compiled refresh op yields the recipe of the
  refresh stage.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap BundlePlan.NativeRegionAdmission

section Registers

variable {K D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v)
  (slots : Slot D pad ≃ Fin d₀) (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K))

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v
local notation "next" => L.refresh ports hn nl slots
local notation "wide" => fun a => BundlePlan.slotWidth (plan L N)
  (BundlePlan.PortTerm.width term) (Equiv.symm (Numbering.edges (output L ports hn nl slots)) a)

/-- The restored width of the outgoing external bundle at `v` is the sum of the widths of the
old darts leaving the port of `v`. -/
private theorem levelRecWidth_outBundle :
    levelRecWidth (next) v (wide) (finSumFinEquiv (.inl (slots (.inl ())))) =
      ∑ k, (plan L N).width (here) k := by
  simp only [levelRecWidth, Equiv.symm_apply_apply, halfArc_outSide]
  rfl

/-- The restored width of the incoming external bundle at `v` is the sum of the widths of the
old darts entering the port of `v`. -/
private theorem levelRecWidth_incBundle :
    levelRecWidth (next) v (wide) (finSumFinEquiv (.inr (slots (.inl ())))) =
      ∑ k, (plan L N).width ((plan L N).base.symm (here)) k := by
  simp only [levelRecWidth, Equiv.symm_apply_apply, halfArc_incSide]
  rfl

/-- The grid copy count `c` of the region of `v` is at most the cap once the grid directions and
the received word of `v` are, and `c * power` is the header bits of the copies of the template.
At power `0` the count and every direction are `1`. Otherwise `c ≤ c * power`, and the header
bits fit in the restored width of the half-wire of the anchor arc at `v`. -/
private theorem copies_le_of_recv (res power : ℕ) {bound : ℕ}
    (hcw : WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power *
      power = (term.template (here).1).copies * (term.template (here).1).headerWidth)
    (hdir : ∀ a, WireEnergyGrid.direction ((plan L N).blockWidth (here).1 a)
      (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power ≤ bound)
    (hrecv : ∑ s, levelRecWidth (next) v (wide) s ≤ bound) :
    WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power ≤
      bound := by
  rcases Nat.eq_zero_or_pos power with rfl | hpos
  · simpa [WireEnergyGrid.copies, WireEnergyGrid.direction] using
      hdir (0, ⟨0, Nat.two_pow_pos p⟩, ⟨0, Nat.two_pow_pos p⟩)
  let e : ports.PortArcs (finProdFinEquiv.symm v.1).2 :=
    ⟨((finProdFinEquiv.symm v.1).2, (term.template (here).1).anchor), .inl rfl⟩
  have hw : levelRecWidth (next) v (wide) (finSumFinEquiv (arcSide ports slots e)) =
      term.width (here).1 e.val := by
    simp only [levelRecWidth, Equiv.symm_apply_apply, halfArc_arcSide]
    rfl
  calc _ ≤ _ * power := Nat.le_mul_of_pos_right _ hpos
    _ ≤ term.width (here).1 e.val := by
      rw [hcw, (term.template (here).1).width_eq]
      exact Nat.le_add_right ..
    _ ≤ ∑ s, levelRecWidth (next) v (wide) s :=
      hw ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ bound := hrecv

/-- The restored-width instruction of the half-wire `s` at `v` evaluates to its restored width,
on registers that agree with `prog`, when the copy-count register holds `c`, with `c * power`
the header bits of the copies of the template of the region of `v`, the registers `midReg` hold
the widths of the old darts of the two external bundles at `v`, and the refresh-word registers of
the pairs incident to the port of `v` hold the payload of that template. -/
private theorem evalRaw_refreshRestoredReg (power c copiesR : ℕ)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ) {bound : ℕ}
    {inp : List Bool} {prog : List CompactReg} {rs : List ℕ}
    (hrs : ∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound inp prog).getD k 0)
    (hcopies : RegHolds bound inp prog copiesR c)
    (hbundle : ∀ vp, (vp = here ∨ base L vp = here) → ∀ k,
      RegHolds bound inp prog (midReg ((input L).edges.symm (vp, k))) ((plan L N).width vp k))
    (href : ∀ k d, (k = (here).2 ∨ ports.neighbor k d = (here).2) →
      RegHolds bound inp prog (refWordReg k d) ((term.template (here).1).payload (k, d)))
    (hcw : c * power = (term.template (here).1).copies * (term.template (here).1).headerWidth)
    (s : Fin (d₀ + d₀)) :
    (refreshRestoredReg L ports hn nl slots power copiesR v midReg refWordReg s).evalRaw inp rs =
      levelRecWidth (next) v (wide) s := by
  have hv := halfArc_incident L ports hn nl slots v (finSumFinEquiv.symm s)
  unfold refreshRestoredReg levelRecWidth
  dsimp only at hv ⊢
  cases ha : (output L ports hn nl slots).edges.symm
      ((next).halfArc v (finSumFinEquiv.symm s)) with
  | mk vp sl =>
    rw [ha] at hv
    rcases sl with ⟨⟩ | d | _
    · exact CompactReg.evalRaw_sum_ofFn fun k =>
        let h := hbundle vp hv k; getD_of_prefix_agreement hrs (List.prefix_refl _) h.1 h.2
    · have hvp : vp.1 = (here).1 := hv.elim (congrArg Prod.fst)
        (fun h => by simpa [PortRefresh.route] using congrArg Prod.fst h)
      have h := href vp.2 d (hv.imp (congrArg Prod.snd)
        (fun h => by simpa [PortRefresh.route, RotationMap.neighbor_def] using congrArg Prod.snd h))
      simp only [CompactReg.evalRaw]
      rw [getD_of_prefix_agreement hrs (List.prefix_refl _) hcopies.1 hcopies.2,
        getD_of_prefix_agreement hrs (List.prefix_refl _) h.1 h.2, hcw]
      change _ = term.width vp.1 (vp.2, d)
      rw [hvp, (term.template (here).1).width_eq]
    · rfl

/-- **The refresh-map registers hold their values.** Let the registers `midReg` hold the widths
of the old darts leaving or entering the region of `v`, and let the refresh-word registers
`refWordReg k d` with `k` the port of `v`, or `ports.neighbor k d` the port of `v`, hold the
payload of the template of `term` at that region. If the grid copy count `c` of the region, at
resolution `res` and power `power`, gives `c * power` header bits, as many as the copies of the
template, and the grid direction of each tie and the received word of `v` (the restored
widths of its `d₀ + d₀` half-wires in `term`) are at most the cap `bound`, then the emitted
registers hold `c`, the grid directions, the restored widths and received offsets of the
half-wires, and the received offsets of the tie segments of the outgoing and incoming external
bundles. -/
theorem emitRefreshRecvRegs_sound (res power : ℕ) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : Fin (2 ^ p) → D → ℕ) {bound : ℕ} {inp : List Bool} {prog : List CompactReg}
    (hmid : ∀ a ∈ incidentArcs L {(here).1}, RegHolds bound inp prog (midReg a) (N.width a))
    (href : ∀ k d, (k = (here).2 ∨ ports.neighbor k d = (here).2) →
      RegHolds bound inp prog (refWordReg k d) ((term.template (here).1).payload (k, d)))
    (hcw : WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power *
      power = (term.template (here).1).copies * (term.template (here).1).headerWidth)
    (hdir : ∀ a, WireEnergyGrid.direction ((plan L N).blockWidth (here).1 a)
      (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power ≤ bound)
    (hrecv : ∑ s, levelRecWidth (next) v (wide) s ≤ bound) :
    let rcv := emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg prog
    let w := levelRecWidth (next) v (wide)
    RegHolds bound inp rcv.prog rcv.copiesR
      (WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power) ∧
    (∀ i, RegHolds bound inp rcv.prog (rcv.dirRegs i)
      (WireEnergyGrid.direction ((plan L N).blockWidth (here).1 (tieEnum (2 ^ p))[i])
        (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power)) ∧
    (∀ s, RegHolds bound inp rcv.prog (rcv.restoredW s) (w s)) ∧
    (∀ s, RegHolds bound inp rcv.prog (rcv.recvOff s) (Packing.offset w id s)) ∧
    (∀ j, RegHolds bound inp rcv.prog (rcv.outTieOff j)
      (Packing.offset w id (finSumFinEquiv (.inl (slots (.inl ())))) +
        Packing.offset ((plan L N).width (here)) id j)) ∧
    ∀ j, RegHolds bound inp rcv.prog (rcv.incTieOff j)
      (Packing.offset w id (finSumFinEquiv (.inr (slots (.inl ())))) +
        Packing.offset ((plan L N).width ((plan L N).base.symm (here))) id
          (((plan L N).arrival ((plan L N).base.symm (here))).symm j)) := by
  intro rcv w
  have hbundle (vp : (Fin n × BitString r) × Fin (2 ^ p)) (hv : vp = here ∨ base L vp = here)
      (k : Fin (2 ^ p)) :
      RegHolds bound inp prog (midReg ((input L).edges.symm (vp, k))) ((plan L N).width vp k) :=
    hmid _ (by
      simp only [incidentArcs, Set.mem_ofPred_eq, Equiv.apply_symm_apply, Set.mem_singleton_iff]
      exact hv.imp (congrArg Prod.fst) (congrArg Prod.fst))
  have hmid_tie (a) := hmid _ (demandOrder_symm_mem_incidentArcs L (here).1 a)
  unfold rcv emitRefreshRecvRegs
  extract_lets here' r6 r7 r8 r9 r10 r11
  have hr6 := emitRegionCopies_sound L N res power (here).1 midReg hmid_tie
    (copies_le_of_recv L N ports hn nl slots v term res power hcw hdir hrecv)
  have hr7 (i) : RegHolds bound inp r7.2 (r7.1 i)
      (WireEnergyGrid.direction ((plan L N).blockWidth (here).1 (tieEnum (2 ^ p))[i])
        (Finset.univ.sup ((plan L N).blockWidth (here).1)) res power) := by
    simp only [WireEnergyGrid.direction, blockWidth_eq_planTieArc] at hdir ⊢
    exact RegHolds.emitFinRegs_gridDir (fun i => (hmid_tie _).mono (emitReg_prefix ..))
      (fun _ => hr6) (fun i => hdir _) i
  have hp07 : prog <+: r7.2 := (emitReg_prefix ..).trans (emitFinRegs_prefix ..)
  have hr8 (s) : RegHolds bound inp r8.2 (r8.1 s) (w s) :=
    .of_emitFinRegs _ w
      (fun s _ hrs => evalRaw_refreshRestoredReg L N ports hn nl slots v term power _ _ midReg
        refWordReg hrs (hr6.mono (emitFinRegs_prefix ..))
        (fun vp hv k => (hbundle vp hv k).mono hp07) (fun k d h => (href k d h).mono hp07) hcw s)
      (fun s => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hrecv)
      s
  have hr9 (s) : RegHolds bound inp r9.2 (r9.1 s) (Packing.offset w id s) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsets r8.1 w hr8 hrecv s⟩
  have hp09 : prog <+: r9.2 := (hp07.trans (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)
  have hties {q : List CompactReg} (hq : r9.2 <+: q) (side : Fin d₀ ⊕ Fin d₀)
      (vp : (Fin n × BitString r) × Fin (2 ^ p)) (hv : vp = here ∨ base L vp = here)
      (order : Fin (2 ^ p) → Fin (2 ^ p))
      (hside : w (finSumFinEquiv side) = ∑ k, (plan L N).width vp k) :=
    getD_runCompactRegs_offsetsFrom (r9.1 (finSumFinEquiv side))
      (fun k => midReg ((input L).edges.symm (vp, k))) ((plan L N).width vp) order
      hq (hp09.trans hq) (hr9 _).1 (hr9 _).2 (hbundle vp hv)
      (hside ▸ (Packing.offset_add_le_sum w id _).trans hrecv)
  have h10 : r10.2 <+: r11.2 := emitFinRegs_prefix ..
  have h9 : r9.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h10
  have h8 : r8.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h9
  have h7 : r7.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h8
  exact ⟨hr6.mono ((emitFinRegs_prefix ..).trans h7), fun i => (hr7 i).mono h7,
    fun s => (hr8 s).mono h8, fun s => (hr9 s).mono h9,
    fun j => RegHolds.mono h10 ⟨emitFinRegs_lt .., hties (List.prefix_refl _) _ here (.inl rfl)
      id (levelRecWidth_outBundle L N ports hn nl slots v term) j⟩,
    fun j => ⟨emitFinRegs_lt .., hties (emitFinRegs_prefix ..) _ ((base L).symm here)
      (.inr (Equiv.apply_symm_apply ..)) (arrival L ((base L).symm here)).symm
      (levelRecWidth_incBundle L N ports hn nl slots v term) j⟩⟩

/-- The pieces of a record of the compiled refresh op materialize to the pieces of the record in
the recipe layer, `recordPieces`, when the registers they read hold the half-field offsets of
the hidden word, the widths of the old darts at the region of `v`, the restored widths and
received offsets of the half-wires at `v`, and the received offsets of the tie segments. -/
private theorem materialize_refreshRecPieces (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀) (bound : ℕ) (regs : List ℕ)
    (hmid : ∀ a ∈ incidentArcs L {(here).1}, regVal bound regs (midReg a) = N.width a)
    (hout : ∀ k, regVal bound regs (hid.outOff k) =
      Packing.offset (outHalfWidth L N ports hn nl slots v) id k)
    (hin : ∀ k, regVal bound regs (hid.inOff k) = ∑ k', outHalfWidth L N ports hn nl slots v k' +
      Packing.offset (inHalfWidth L N ports hn nl slots v) id k)
    (hrestW : ∀ s, regVal bound regs (rcv.restoredW s) = levelRecWidth (next) v (wide) s)
    (hrecvO : ∀ s, regVal bound regs (rcv.recvOff s) =
      Packing.offset (levelRecWidth (next) v (wide)) id s)
    (houtT : ∀ j, regVal bound regs (rcv.outTieOff j) =
      Packing.offset (levelRecWidth (next) v (wide)) id (finSumFinEquiv (.inl (slots (.inl ())))) +
        Packing.offset ((plan L N).width (here)) id j)
    (hincT : ∀ j, regVal bound regs (rcv.incTieOff j) =
      Packing.offset (levelRecWidth (next) v (wide)) id (finSumFinEquiv (.inr (slots (.inl ())))) +
        Packing.offset ((plan L N).width ((plan L N).base.symm (here))) id
          (((plan L N).arrival ((plan L N).base.symm (here))).symm j))
    (key : Records (ports := ports) (pad := pad) v) :
    (refreshRecPieces L ports hn nl slots v midReg hid rcv key).map
        (CompactPiece.materialize bound regs) =
      recordPieces L N ports hn nl slots v term key := by
  have hsrc (j) := hmid ((input L).edges.symm (here, j)) (by simp [incidentArcs])
  have hdst (j) := hmid ((input L).edges.symm ((base L).symm (here), j)) (by simp [incidentArcs])
  have received (s : Fin d₀ ⊕ Fin d₀) :
      CompactPiece.materialize bound regs
        (.recv (rcv.recvOff (finSumFinEquiv s)) (rcv.restoredW (finSumFinEquiv s))) =
      recvPiece (next) v (wide) s :=
    congrArg₂ Piece.recv (hrecvO _) (hrestW _)
  have half (side : Fin 2) (k : Fin (2 ^ p)) :
      CompactPiece.materialize bound regs
        (if side = 0 then .hid (hid.outOff k) (midReg (outHalfArc L ports hn nl slots v k))
          else .hid (hid.inOff k) (midReg (inHalfArc L ports hn nl slots v k))) =
      halfPiece L N ports hn nl slots v side k := by
    unfold halfPiece
    split
    · exact congrArg₂ Piece.hid (hout k) (hmid _ (by simp [incidentArcs, outHalfArc]))
    · exact congrArg₂ Piece.hid (hin k) (hmid _ (by simp [incidentArcs, inHalfArc]))
  cases key with
  | localMap => rfl
  | bundle side => exact congrArg (fun p => [p]) (received _)
  | half side k => exact congrArg (fun p => [p]) (half side k)
  | restored side slot => exact congrArg (fun p => [p]) (received _)
  | arc e => exact congrArg (fun p => [p]) (received _)
  | tie e l =>
    obtain ⟨t, j, k⟩ := e
    refine congrArg (fun p => [p]) ?_
    dsimp only [refreshRecPieces, tiePiece]
    split
    · exact half t k
    · split
      · exact congrArg₂ Piece.recv (houtT j) (hsrc j)
      · exact congrArg₂ Piece.recv (hincT j) (hdst _)

end Registers

section Leaf

variable {K D : Type} [Fintype D] (label : K → ℕ) (T : BlockTables K D) {n r : ℕ}
  (L : Level n (2 ^ T.port) (T.port + r)) (N : L.Network K)
  (hn : 2 ≤ 2 ^ T.port) (nl : ∀ j i, T.graph.neighbor j i ≠ j)
  (v : Fin (n * 2 ^ T.port) × BitString r)
  (term : (plan L N).PortTerm (G := T.graph) (K := K))

local notation "here" =>
  Equiv.symm (Numbering.nodes (RefreshNumbering.output L T.graph hn nl T.slots)) v
local notation "tmpl" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "next" => L.refresh T.graph hn nl T.slots
local notation "wide" => fun a => BundlePlan.slotWidth (plan L N)
  (BundlePlan.PortTerm.width term) (Equiv.symm (Numbering.edges (output L T.graph hn nl T.slots)) a)

/-- **The compiled refresh op yields the recipe of the refresh stage.** Let the template of
`term` at the region of `v` have `T.power` header bits, the anchor `anchor`, as many copies as
the grid copy count of the region, and the base widths and table of the table `T.table z` of
a direction `z` whose value at each tie is the grid direction of the tie. Compile the refresh
leaf at `v` with the resolution and power of `T`, in the address order `order` of the records
and the incident, tie and direction orders `Finite.equivFin` of the catalog, onto `prog`, and
run any extension `prog'` of the result. If the registers `midReg` hold the widths of the old
darts leaving or entering the region of `v`, every refresh-word register `refWordReg k d` holds
the payload of the template at `(k, d)`, and the hidden width, each value of `z` and the
received word of `v` are at most the cap `bound`, then the compiled op,
materialized from the catalog `numberedCatalog label T`, pushes the recipe of the refresh stage
at `v` in these orders, numbered by any `number` that numbers each parameter at the port of `v`
by `label` of its scalar. -/
theorem compileRefreshLeafAt_sound (anchor : D) {count : ℕ}
    (order : Records (ports := T.graph) (pad := 2 ^ T.degrees.headD T.port - (1 + Fintype.card D))
      v ≃ Fin count)
    (number : (tmpl).table.PortParameter → ℕ)
    (hnumber : ∀ x : (tmpl).table.PortParameter, x.port = (finProdFinEquiv.symm v.1).2 →
      number x = label ((tmpl).parameters.scalar x))
    (z : RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1))
    (hz : ∀ a, (z a).val = WireEnergyGrid.direction ((plan L N).blockWidth (here).1 a)
      (Finset.univ.sup ((plan L N).blockWidth (here).1)) T.resolution T.power)
    (hcopies : WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (here).1))
      T.resolution T.power = (tmpl).copies)
    (hheader : T.power = (tmpl).headerWidth) (hanchor : (tmpl).anchor = anchor)
    (hbase : (tmpl).base = fun a => T.power * (z a).val) (htable : HEq (tmpl).table (T.table z))
    (midReg : Arc n (2 ^ T.port) (T.port + r) → ℕ) (refWordReg : Fin (2 ^ T.port) → D → ℕ)
    {bound : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (compileRefreshLeafAt L T.graph hn nl T.slots T.resolution T.power anchor v
      ⟨count, order, _, (Finite.equivFin _).symm, _, (Finite.equivFin _).symm, _,
        Finite.equivFin D⟩ midReg refWordReg prog).2 <+: prog')
    (hmid : ∀ a ∈ incidentArcs L {(here).1}, RegHolds bound halo prog (midReg a) (N.width a))
    (href : ∀ k d, RegHolds bound halo prog (refWordReg k d) ((tmpl).payload (k, d)))
    (hhid : hiddenWidth L N T.graph hn nl T.slots v ≤ bound)
    (hdir : ∀ a, (z a).val ≤ bound) (hrecv : ∑ s, levelRecWidth (next) v (wide) s ≤ bound) :
    ((compileRefreshLeafAt L T.graph hn nl T.slots T.resolution T.power anchor v
        ⟨count, order, _, (Finite.equivFin _).symm, _, (Finite.equivFin _).symm, _,
          Finite.equivFin D⟩ midReg refWordReg prog).1.materialize
        (numberedCatalog label T) bound (runCompactRegs bound halo prog')).Yields
      (refreshStageData L N T.graph hn nl T.slots v term order (Finite.equivFin _).symm
        (Finite.equivFin _).symm (Finite.equivFin D) number).recipe := by
  unfold compileRefreshLeafAt buildRefreshOp at hpref ⊢
  extract_lets hid rcv at hpref
  dsimp only
  have h0 : prog <+: hid.prog := emitRefreshHidRegs_prefix ..
  have h1 : hid.prog <+: prog' := (emitRefreshRecvRegs_prefix ..).trans hpref
  have hval {g x : ℕ} (h : RegHolds bound halo prog g x) :
      regVal bound (runCompactRegs bound halo prog') g = x := h.regVal (h0.trans h1)
  obtain ⟨hhidR, hzero, hout, hin⟩ :=
    emitRefreshHidRegs_sound L N T.graph hn nl T.slots v midReg
      (fun k => hmid _ (by simp [incidentArcs, outHalfArc]))
      (fun k => hmid _ (by simp [incidentArcs, inHalfArc])) hhid
  obtain ⟨hcopR, hdirR, hrestW, hrecvO, houtT, hincT⟩ :=
    emitRefreshRecvRegs_sound L N T.graph hn nl T.slots v term T.resolution T.power midReg
      refWordReg (fun a ha => (hmid a ha).mono h0) (fun k d _ => (href k d).mono h0)
      (by rw [hcopies, hheader]) (fun a => hz a ▸ hdir a) hrecv
  intro stack
  refine congrArg (fun data : CopyStageData => data.recipe :: stack) ?_
  simp only [CompactCopyStageSpec.materialize, refreshStageData, CopyStageData.mk.injEq]
  refine ⟨hhidR.regVal h1, ?_, ?_, congrArg (fun x => [[x]])
    (congrArg₂ Piece.hid (hzero.regVal h1) (hhidR.regVal h1))⟩
  · rw [refreshFields, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i =>
      materialize_refreshRecPieces L N T.graph hn nl T.slots v term midReg hid rcv bound _
        (fun a ha => hval (hmid a ha)) (fun k => (hout k).regVal h1) (fun k => (hin k).regVal h1)
        (fun s => (hrestW s).regVal hpref) (fun s => (hrecvO s).regVal hpref)
        (fun j => (houtT j).regVal hpref) (fun j => (hincT j).regVal hpref) _)
  · refine congrArg (fun m => [m]) (compactCopyMapSpec_materialize_eq_refreshCopyMap label T L N
      hn nl v term order number hnumber z hheader hbase htable bound _ _ rfl ?_
      (hcopies ▸ (hcopR.regVal hpref)) (by rw [hanchor]; rfl) rfl ?_ rfl ?_)
    · rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get (tieEnum (2 ^ T.port)), List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => ((hdirR i).getD hpref).trans (hz _).symm)
    · intro a d
      refine (congrArg (regVal bound _)
        (List.getD_flatMap_ofFn (fun a' d' => refWordReg a' ((Finite.equivFin D).symm d')) 0 a
          d)).trans (hval (href _ _))
    · intro q
      rw [List.getD_ofFn_of_lt _ q.isLt, blockWidth_eq_planTieArc]
      exact hval (hmid _ (demandOrder_symm_mem_incidentArcs L (here).1 _))

end Leaf

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

end
