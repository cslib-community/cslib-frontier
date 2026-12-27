/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactLocalDecode
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshMap
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkMap
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# The fixed compact catalog of a compressor

A compact head (`Recipe.CompactHead`) reads the grid shapes and scalar tables of its stages from a
catalog (`Recipe.CompactCatalog`) fixed by the compressor: an association list of shrinking
entries, keyed by a party and the values of the two demand directions, and one of refresh
entries, keyed by a port and the values of all tie directions. This file builds that catalog for
the tables `T : BlockTables K D` of a block, numbering every scalar by `label : K → ℕ`. Incident
supplies, incident expander arcs, tie ends and expander directions are listed in the classical
numbering `Finite.equivFin`, the one `canonicalOrders` uses. Since every key determines its
direction, each lookup returns the entry of that direction.

## Main definitions

* `BinaryLane.shrinkCatalogKey`, `BinaryLane.shrinkCatalogEntry`: the key and the entry of the
  shrinking map of a party at a direction.
* `BinaryLane.refreshCatalogKey`, `BinaryLane.refreshCatalogEntry`: the key of the refresh map
  of a port at a direction, and the entry of a port of a refresh table.
* `BinaryLane.numberedCatalog`: the catalog of all these entries.

## Main results

* `BinaryLane.lookup_numberedCatalog_shrink`, `BinaryLane.lookup_numberedCatalog_refresh`: the
  catalog returns the entry of every key.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe SixPartyLayout PortRefresh RotationMap RefreshTable
open PortRefresh.BundlePlan.NativeRegionAdmission (tieEnum mem_tieEnum)

/-! ### Keys and entries -/

/-- The catalog key of the shrinking map of party `p` at direction `z`: the constructor index of
`p` and the values of the two demand directions. -/
@[expose]
def shrinkCatalogKey {res : ℕ} (p : Party) (z : Demand → Fin (res + 1)) : List ℕ :=
  [p.ctorIdx, (z .ab).val, (z .cd).val]

private theorem shrinkCatalogKey_injective {res : ℕ} :
    Function.Injective fun x : Party × (Demand → Fin (res + 1)) => shrinkCatalogKey x.1 x.2 := by
  rintro ⟨p₁, z₁⟩ ⟨p₂, z₂⟩ h
  simp only [shrinkCatalogKey, List.cons.injEq, and_true] at h
  obtain ⟨hp, hab, hcd⟩ := h
  refine Prod.ext (Function.LeftInverse.injective Party.ofNat_ctorIdx hp) (funext fun e => ?_)
  cases e
  exacts [Fin.ext hab, Fin.ext hcd]

/-- The catalog entry of the shrinking map of party `p` at direction `z` of the grid `S`, with
the incident supplies of `p` in the order `Finite.equivFin` and the checked supplies in the
order `supplyOrder`. -/
@[expose]
noncomputable def shrinkCatalogEntry {K : Type} (label : K → ℕ) (S : ShrinkGrid K) (p : Party)
    (z : Demand → Fin (S.resolution + 1)) : ShrinkCatalogEntry where
  headerBits := S.power
  selectors := (S.shape z).count
  widths := List.ofFn fun i => List.ofFn fun sel =>
    (S.shape z).width sel ((Finite.equivFin (Incident p)).symm i)
  checkWidths := List.ofFn fun i => List.ofFn fun sel => (S.shape z).width sel (supplyOrder i)
  chunk := targetWidth (fun e => S.power * (z e).val) p
  table := S.partyCatalog z (Finite.equivFin (Incident p)).symm label

/-- The catalog key of the refresh map of port `portIdx` at direction `z`: the port and the
values of all tie directions in the order `tieEnum`. -/
@[expose]
def refreshCatalogKey {n res : ℕ} (portIdx : Fin n) (z : RefreshTie (Fin n) → Fin (res + 1)) :
    List ℕ :=
  portIdx.val :: (tieEnum n).map fun a => (z a).val

private theorem refreshCatalogKey_injective {n res : ℕ} :
    Function.Injective fun x : Fin n × (RefreshTie (Fin n) → Fin (res + 1)) =>
      refreshCatalogKey x.1 x.2 := by
  rintro ⟨i₁, z₁⟩ ⟨i₂, z₂⟩ h
  simp only [refreshCatalogKey, List.cons.injEq] at h
  obtain ⟨hi, hz⟩ := h
  exact Prod.ext (Fin.ext hi) (funext fun a => Fin.ext (List.map_inj_left.mp hz a (mem_tieEnum a)))

/-- The catalog entry of the refresh map of port `portIdx` of the table `R`, whose header has
`power` bits, with the incident expander arcs, the tie ends and the expander directions in the
order `Finite.equivFin`. -/
@[expose]
noncomputable def refreshCatalogEntry {K D : Type} [Finite D] {n : ℕ}
    {G : RotationMap (Fin n) D} {base : RefreshTie (Fin n) → ℕ}
    (label : K → ℕ) (power : ℕ) (R : RefreshTable G base K) (portIdx : Fin n) :
    RefreshCatalogEntry where
  headerBits := power
  selectors := R.count
  widths := List.ofFn fun i => List.ofFn fun sel =>
    R.width sel ((Finite.equivFin (G.PortArcs portIdx)).symm i).val
  baseWidths := List.ofFn fun q => base ((Finite.equivFin (TieEnd portIdx)).symm q).1
  checkWidths := (List.finRange n).flatMap fun a =>
    List.ofFn fun d : Fin (Nat.card D) =>
      List.ofFn fun sel => R.width sel (a, (Finite.equivFin D).symm d)
  table := R.portCatalog (Finite.equivFin (G.PortArcs portIdx)).symm
    (Finite.equivFin (TieEnd portIdx)).symm label

/-! ### The catalog -/

/-- **The compact catalog of the tables `T`**, with every scalar numbered by `label`: the
shrinking entries of every party and direction of `T.grid`, and the refresh entries of every
port of the table `T.table z` of every direction `z`. -/
noncomputable def numberedCatalog {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) : CompactCatalog where
  shrink := (Finset.univ : Finset (Party × (Demand → Fin (T.grid.resolution + 1)))).toList.map
    fun x => (shrinkCatalogKey x.1 x.2, shrinkCatalogEntry label T.grid x.1 x.2)
  refresh := (Finset.univ : Finset (Fin (2 ^ T.port) ×
      (RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)))).toList.map
    fun x => (refreshCatalogKey x.1 x.2, refreshCatalogEntry label T.power (T.table x.2) x.1)

/-- In a list mapped through an injective key, the key of every member looks up its value. -/
private theorem lookup_map_of_injective_of_mem {J α : Type*} {key : J → List ℕ}
    (hkey : Function.Injective key) (val : J → α) {l : List J} {j : J} (hj : j ∈ l) :
    (l.map fun j => (key j, val j)).lookup (key j) = some (val j) := by
  classical
  simpa [List.map_map, Function.comp_def, List.lookup_graph _ hj] using
    List.lookup_map_of_injective hkey val (l.map fun j => (j, j)) j

/-- **The catalog returns the shrinking entry** of party `p` at direction `z`. -/
theorem lookup_numberedCatalog_shrink {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) (p : Party) (z : Demand → Fin (T.grid.resolution + 1)) :
    (numberedCatalog label T).shrink.lookup (shrinkCatalogKey p z) =
      some (shrinkCatalogEntry label T.grid p z) :=
  lookup_map_of_injective_of_mem shrinkCatalogKey_injective
    (fun x => shrinkCatalogEntry label T.grid x.1 x.2)
    (Finset.mem_toList.2 (Finset.mem_univ (p, z)))

/-- **The catalog returns the refresh entry** of port `portIdx` at direction `z`. -/
theorem lookup_numberedCatalog_refresh {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) (portIdx : Fin (2 ^ T.port))
    (z : RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)) :
    (numberedCatalog label T).refresh.lookup (refreshCatalogKey portIdx z) =
      some (refreshCatalogEntry label T.power (T.table z) portIdx) :=
  lookup_map_of_injective_of_mem refreshCatalogKey_injective
    (fun x => refreshCatalogEntry label T.power (T.table x.2) x.1)
    (Finset.mem_toList.2 (Finset.mem_univ (portIdx, z)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

end
