/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactCatalog
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Materializing compact maps from the fixed catalog

A compact map specification (`Recipe.CompactMapSpec`, `Recipe.CompactCopyMapSpec`) stores only
structural indices, field addresses and register indices. Materializing it reads the grid shape
and scalar table of the stage from the catalog `BinaryLane.numberedCatalog` of the block tables,
at the key given by its party or port and the values of its direction registers. This file shows
that the materialized map is the map of the recipe layer: the selector map
`ShrinkVertexStep.shrinkMap` of a shrinking stage, and the port map
`RefreshNumbering.refreshCopyMap` of a refresh stage, in the incident, tie and direction orders
`Finite.equivFin` that the catalog lists. The premises fix the fields of the compact
specification one at a time (its key, copy count, anchor and addresses, and the values its
registers hold), and ask the numbering of the scalars, and for a refresh stage the template, to
agree with the catalog.

## Main results

* `BinaryLane.compactMapSpec_materialize_eq_shrinkMap`: a compact shrinking map materializes to
  `ShrinkVertexStep.shrinkMap`.
* `BinaryLane.compactCopyMapSpec_materialize_eq_refreshCopyMap`: a compact refresh map
  materializes to `RefreshNumbering.refreshCopyMap`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap
open PortRefresh.BundlePlan.NativeRegionAdmission (tieEnum)

/-! ### Shrinking maps -/

/-- **A compact shrinking map materializes to `shrinkMap`.** Let `cm` hold the constructor index of
the party of `m` and registers holding the two grid directions of `m`, so that its key is the
catalog key of that party and direction; registers whose values, capped at `bound`, are the copy
count and the eight checked payload words of `m`; the index of the anchor among the incident
supplies, in the incident order `Finite.equivFin` of the catalog; and the addresses that `address`
gives the incident supplies, in that order, and the demand. If `number` numbers each parameter at
the party of `m` by `label` of its scalar, then `cm` materializes from the catalog of `T` to the
shrinking map of `m` with these addresses and numbers. -/
theorem compactMapSpec_materialize_eq_shrinkMap {K D : Type} [CommSemiring K] [Fintype D]
    (label : K → ℕ) (T : BlockTables K D) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (address : step.Records v → ℕ)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (number : T.grid.PartyParameters (grid.direction m.motif) → ℕ)
    (hnumber : ∀ a, a.party = m.party →
      number a = label (T.grid.scalar (grid.direction m.motif) a))
    (bound : ℕ) (regs : List ℕ) (cm : CompactMapSpec)
    (hparty : cm.partyIdx = m.party.ctorIdx)
    (hdirs : cm.dirRegs.map (regs.getD · 0) =
      [(grid.direction m.motif .ab).val, (grid.direction m.motif .cd).val])
    (hcopies : regVal bound regs cm.copiesReg =
      gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
        T.grid.resolution T.grid.power)
    (hanchor : cm.anchor = Finite.equivFin (Incident m.party) (anchor m.party))
    (hsupply : cm.supply = List.ofFn fun i => address
      (step.partyKey v m (.inr (.inr (.inl ((Finite.equivFin (Incident m.party)).symm i))))))
    (hdemand : cm.demand = address (step.partyKey v m (.inr (.inl ()))))
    (hchecks : ∀ i : Fin 8, regVal bound regs (cm.checkRegs.getD i 0) =
      ((grid.choice m.motif).val (supplyOrder i)).val) :
    cm.materialize (numberedCatalog label T) bound regs =
      step.shrinkMap N term v T.grid grid address m (Finite.equivFin (Incident m.party)).symm
        number := by
  have hkey : cm.partyIdx :: cm.dirRegs.map (regs.getD · 0) =
      shrinkCatalogKey m.party (grid.direction m.motif) := by
    rw [hparty, hdirs]; rfl
  unfold CompactMapSpec.materialize
  simp only [hkey, lookup_numberedCatalog_shrink, Option.getD_some, shrinkCatalogEntry]
  rw [hcopies, hanchor, hsupply, hdemand]
  unfold ShrinkVertexStep.shrinkMap MapSpec.partyMap
  congr 1
  · refine List.ext_getElem (by simp) fun i _ hi => ?_
    have hi : i < 8 := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine Prod.ext ?_ (hchecks ⟨i, hi⟩)
    rw [List.getD_ofFn_of_lt _ hi]
  · exact (step.table_shrinkMap N term v T.grid grid address m _ number label hnumber).symm

/-! ### Refresh maps -/

/-- Two refresh tables related by `HEq` along equal base widths have the same selector count and
the same width rows. -/
private theorem refreshTable_count_widthRow_of_heq {D K : Type} {p : ℕ}
    {ports : RotationMap (Fin (2 ^ p)) D} {b₁ b₂ : RefreshTie (Fin (2 ^ p)) → ℕ}
    (hb : b₁ = b₂) {R₁ : RefreshTable ports b₁ K} {R₂ : RefreshTable ports b₂ K}
    (hR : HEq R₁ R₂) :
    R₁.count = R₂.count ∧ ∀ e : Fin (2 ^ p) × D,
      (List.ofFn fun sel => R₁.width sel e) = (List.ofFn fun sel => R₂.width sel e) := by
  subst hb
  cases hR
  exact ⟨rfl, fun _ => rfl⟩

section Refresh

variable {K D : Type} [Fintype D] (label : K → ℕ) (T : BlockTables K D) {n r : ℕ}
  (L : Level n (2 ^ T.port) (T.port + r)) (N : L.Network K)
  (hn : 2 ≤ 2 ^ T.port) (nl : ∀ j i, T.graph.neighbor j i ≠ j)
  (v : Fin (n * 2 ^ T.port) × BitString r)
  (term : (RefreshNumbering.plan L N).PortTerm (G := T.graph) (K := K))

local notation "here" =>
  Equiv.symm (Numbering.nodes (RefreshNumbering.output L T.graph hn nl T.slots)) v
local notation "port" => Prod.snd (Equiv.symm finProdFinEquiv (Prod.fst v))
local notation "tmpl" => BundlePlan.PortTerm.template term (Prod.fst (here))

/-- **A compact refresh map materializes to `refreshCopyMap`.** Let the template of `term` at the
old region of `v` have header width `T.power`, and the base widths and table of the table
`T.table z` of a direction `z`. Let `cm` hold the index of the port of `v` and registers holding the
values of `z`, so that its key is the catalog key of that port and direction; registers whose
values, capped at `bound`, are the copy count of the template, its payload at every port and
expander direction, and the width of every tie end; the index of the template's anchor arc among the
incident arcs; and the addresses that `order` gives the incident arcs and the tie ends. The incident
arcs, tie ends and expander directions are in the orders `Finite.equivFin` of the catalog. If
`number` numbers each parameter at the port by `label` of its scalar, then `cm` materializes from
the catalog of `T` to the port map with these addresses and numbers. -/
theorem compactCopyMapSpec_materialize_eq_refreshCopyMap
    {count : ℕ}
    (order : RefreshNumbering.Records (ports := T.graph)
      (pad := 2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v ≃ Fin count)
    (number : (tmpl).table.PortParameter → ℕ)
    (hnumber : ∀ x : (tmpl).table.PortParameter, x.port = port →
      number x = label ((tmpl).parameters.scalar x))
    (z : RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1))
    (hheader : T.power = (tmpl).headerWidth)
    (hbase : (tmpl).base = fun a => T.power * (z a).val)
    (htable : HEq (tmpl).table (T.table z))
    (bound : ℕ) (regs : List ℕ) (cm : CompactCopyMapSpec)
    (hport : cm.portIdx = (port).val)
    (hdirs : cm.dirRegs.map (regs.getD · 0) = (tieEnum (2 ^ T.port)).map fun a => (z a).val)
    (hcopies : regVal bound regs cm.copiesReg = (tmpl).copies)
    (hanchor : cm.anchor = Finite.equivFin (T.graph.PortArcs port) ⟨(port, (tmpl).anchor),
      Or.inl rfl⟩)
    (hsupply : cm.supply = List.ofFn fun i =>
      (order (.arc ((Finite.equivFin (T.graph.PortArcs port)).symm i))).val)
    (hpay : ∀ (a : Fin (2 ^ T.port)) (d : Fin (Nat.card D)),
      regVal bound regs (cm.payloadRegs.getD (a.val * Nat.card D + d.val) 0) =
        (tmpl).payload (a, (Finite.equivFin D).symm d))
    (htieFields : cm.tieFields = List.ofFn fun q =>
      (order (.tie ((Finite.equivFin (RefreshTable.TieEnd port)).symm q).1
        ((Finite.equivFin (RefreshTable.TieEnd port)).symm q).2)).val)
    (htieWidths : ∀ q : Fin (Nat.card (RefreshTable.TieEnd port)),
      regVal bound regs (cm.tieWidthRegs.getD q 0) =
        (RefreshNumbering.plan L N).blockWidth (here).1
          ((Finite.equivFin (RefreshTable.TieEnd port)).symm q).1) :
    cm.materialize (numberedCatalog label T) bound regs =
      RefreshNumbering.refreshCopyMap L N T.graph hn nl T.slots v term order
        (Finite.equivFin _).symm (Finite.equivFin _).symm (Finite.equivFin D) number := by
  have htable' := RefreshNumbering.table_refreshCopyMap L N T.graph hn nl T.slots v term order
    (Finite.equivFin _).symm (Finite.equivFin _).symm (Finite.equivFin D) number label hnumber
  unfold CompactCopyMapSpec.materialize RefreshNumbering.refreshCopyMap SelectorMap.tabulatedPort
  have hkey : cm.portIdx :: cm.dirRegs.map (regs.getD · 0) = refreshCatalogKey port z := by
    rw [hport, hdirs]; rfl
  simp only [hkey, lookup_numberedCatalog_refresh, Option.getD_some, refreshCatalogEntry]
  obtain ⟨hcount, hwidthRow⟩ := refreshTable_count_widthRow_of_heq hbase.symm htable.symm
  congr 1
  case e_widths => exact congrArg List.ofFn (funext fun i => hwidthRow _)
  case e_table =>
    exact (RefreshTable.portCatalog_congr _ _ _ hbase.symm htable.symm).trans htable'.symm
  case e_checks =>
    congr 1
    simp only [List.flatMap_ofFn_prod, List.length_ofFn]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
      fun i hi _ => ?_
    rw [List.length_map, List.length_range] at hi
    let p : Fin (2 ^ T.port * Nat.card D) := ⟨i, hi⟩
    let ad := finProdFinEquiv.symm p
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_ofFn_of_lt _ hi]
    refine Prod.ext (hwidthRow (ad.1, (Finite.equivFin D).symm ad.2)) ?_
    have hidx : ad.1.val * Nat.card D + ad.2.val = i := by
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
    have hcell := hpay ad.1 ad.2; rw [hidx] at hcell; exact hcell
  case e_demand =>
    rw [hcopies]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rw [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold CompactCopyMapSpec.demandCopy RefreshNumbering.demandPieces
    congr 1
    rw [htieFields, List.length_ofFn]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
      fun q hq _ => ?_
    rw [List.length_map, List.length_range] at hq
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_ofFn_of_lt _ hq, List.getD_ofFn_of_lt (n := Nat.card _) _ hq,
      htieWidths ⟨q, hq⟩, congrFun hbase ((Finite.equivFin _).symm ⟨q, hq⟩).1]

end Refresh

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

end
