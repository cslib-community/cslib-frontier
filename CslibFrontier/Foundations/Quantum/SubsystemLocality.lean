/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.SubsystemCode
public import CslibFrontier.Foundations.Quantum.GeometricLocality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric locality tradeoffs for Pauli subsystem codes

This module generalizes `Cslib.Quantum.GeometricLocality` from Pauli stabilizer codes to arbitrary
geometrically local Pauli **subsystem codes** embedded on the `D`-dimensional periodic lattice
`(ℤ/Lℤ)^D` (subsuming open boundary conditions `[0, L)^D`) with at most `ρ` physical qubits per
site and gauge generators of `ℓ_∞`-diameter at most `r`:

1. **Local subsystem codes (`LocalSubsystemCode`, `LocalSubsystemCode.ofOpenBoundary`,
   `LocalSubsystemCode.qubitsIn`, `LocalStabilizerCode.toLocalSubsystemCode`):**
   A `LocalSubsystemCode D L r ρ n` equips a `SubsystemCode n` with a finite `r`-local generating
   set of `code.gauge` and a lattice placement `pos : Fin n → (Fin D → Fin L)` of site capacity at
   most `ρ`. Every `LocalStabilizerCode` embeds canonically via `toLocalSubsystemCode`.
2. **Subsystem Bravyi–Terhal distance bound (`subsystem_bravyi_terhal_distance_bound`):**
   Iterating the subsystem local-cleaning Expansion Lemma slice-by-slice across one lattice axis
   proves the sharp bound `d ≤ ρ * (2 * r + 1) * L ^ (D - 1)` whenever `0 < k` (subsystem
   generalization of [BravyiTerhal2009, Theorem 1]; [Bravyi2011, Sections VI–VIII]).
3. **Subsystem hypercube bare-correctability (`isBareCorrectable_toricBox`):**
   Instantiating `pred_toricBox_of_local_expansion` with `isBareCorrectable_union_of_boundary_lt`
   shows that every shifted hypercube `toricBox o ℓ` is bare-correctable whenever
   `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d` ([Bravyi2011, Sections VI–VIII]).
4. **Bravyi (2011) 2D subsystem tradeoff and `D`-dimensional generalization
   (`bravyiSubsystemConst`, `bravyi_subsystem_tradeoff_nat`, `bravyi_subsystem_tradeoff_2d`,
   `bravyi_subsystem_tradeoff`):**
   Taking a single region `A` of pairwise-decoupled bare-correctable hypercube cores whose
   complement `R = Aᶜ` consists of `D` coordinate walls of density `O(D (r + 1) / P)`, applying the
   bare-complement bound `k ≤ |R|` averaged over all `L^D` lattice shifts, and choosing the maximal
   bare-correctable scale `P` proves Bravyi's 2D main bound
   `k * d ≤ bravyiSubsystemConst 2 r ρ * n` ([Bravyi2011, Sections VI–VIII]) together with its
   `D`-dimensional generalization (`D ≥ 2`) in polynomial `ℕ` form
   `k ^ (D - 1) * d ≤ bravyiSubsystemConst D r ρ * n ^ (D - 1)` and real-exponent form
   `k * d ^ (1 / (D - 1)) ≤ C(D, r, ρ) * n`.

## Main definitions

* `Cslib.Quantum.LocalSubsystemCode`, `Cslib.Quantum.LocalSubsystemCode.ofOpenBoundary`,
  `Cslib.Quantum.LocalSubsystemCode.qubitsIn`: geometrically local Pauli subsystem codes on
  `(ℤ/Lℤ)^D` (and `[0, L)^D`).
* `Cslib.Quantum.LocalStabilizerCode.toLocalSubsystemCode`: canonical embedding of local stabilizer
  codes into local subsystem codes.
* `Cslib.Quantum.bravyiSubsystemConst`: explicit polynomial constant for the Bravyi (2011)
  subsystem rate–distance tradeoff.

## Main results

* `Cslib.Quantum.subsystem_bravyi_terhal_distance_bound`: sharp subsystem Bravyi–Terhal
  `d ≤ ρ * (2 * r + 1) * L ^ (D - 1)` distance bound (subsystem generalization of
  [BravyiTerhal2009, Theorem 1]; [Bravyi2011, Sections VI–VIII]).
* `Cslib.Quantum.isBareCorrectable_toricBox`: subsystem hypercube bare-correctability
  ([Bravyi2011, Sections VI–VIII]).
* `Cslib.Quantum.bravyi_subsystem_tradeoff_2d`: Bravyi's 2D `k * d = O(n)` subsystem rate–distance
  tradeoff ([Bravyi2011, Sections VI–VIII]).
* `Cslib.Quantum.bravyi_subsystem_tradeoff_nat`, `Cslib.Quantum.bravyi_subsystem_tradeoff`:
  `D`-dimensional generalization (`D ≥ 2`) `k ^ (D - 1) * d = O(n ^ (D - 1))` /
  `k * d ^ (1 / (D - 1)) = O(n)` of [Bravyi2011, Sections VI–VIII].

## References

* [S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*][BravyiTerhal2009]
* [S. Bravyi, D. Poulin, and B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*][BravyiPoulinTerhal2010]
* [S. Bravyi, *Subsystem codes with spatially local generators*][Bravyi2011]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### 1. Geometrically local Pauli subsystem codes -/

/-- A `D`-dimensional geometrically local Pauli subsystem code on `n` physical qubits embedded on
the periodic lattice `(ℤ/Lℤ)^D` with at most `ρ` qubits per site and gauge generators of periodic
`ℓ_∞`-diameter at most `r` ([Bravyi2011, Section II]). -/
structure LocalSubsystemCode (D L r ρ n : ℕ) where
  /-- The underlying Pauli subsystem code on `n` qubits. -/
  code : SubsystemCode n
  /-- Finite generating set of `code.gauge`. -/
  gens : Finset (PauliVec n)
  /-- `gens` spans the gauge subspace `code.gauge`. -/
  span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.gauge
  /-- Lattice site assigned to each physical qubit. -/
  pos : Fin n → (Fin D → Fin L)
  /-- At most `ρ` qubits occupy any single lattice site. -/
  site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ
  /-- Every gauge generator in `gens` has periodic `ℓ_∞`-diameter at most `r`. -/
  local_gens : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
    toricLinfDist (pos u) (pos v) ≤ r

namespace LocalSubsystemCode

variable {D L r ρ n : ℕ}

/-- Every open-boundary `r`-local subsystem code on `[0, L)^D` is automatically a periodic
`LocalSubsystemCode` with the same parameters. -/
@[expose] def ofOpenBoundary (code : SubsystemCode n) (gens : Finset (PauliVec n))
    (span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.gauge)
    (pos : Fin n → (Fin D → Fin L))
    (site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (local_gens_open : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
      openLinfDist (pos u) (pos v) ≤ r) :
    LocalSubsystemCode D L r ρ n where
  code := code
  gens := gens
  span_gens := span_gens
  pos := pos
  site_cap := site_cap
  local_gens g hg u hu v hv :=
    (toricLinfDist_le_openLinfDist _ _).trans (local_gens_open g hg u hu v hv)

/-- The set of physical qubits whose lattice sites lie in `S ⊆ (Fin L)^D`. -/
@[expose] def qubitsIn (C : LocalSubsystemCode D L r ρ n) (S : Finset (Fin D → Fin L)) :
    Finset (Fin n) :=
  Finset.univ.filter fun q => C.pos q ∈ S

/-- Membership in `C.qubitsIn S`. -/
@[simp] theorem mem_qubitsIn (C : LocalSubsystemCode D L r ρ n) (S : Finset (Fin D → Fin L))
    (q : Fin n) : q ∈ C.qubitsIn S ↔ C.pos q ∈ S := by
  simp only [qubitsIn, Finset.mem_filter, Finset.mem_univ, true_and]

private def translate (C : LocalSubsystemCode D L r ρ n) (o : Fin D → Fin L) :
    LocalSubsystemCode D L r ρ n where
  code := C.code
  gens := C.gens
  span_gens := C.span_gens
  pos q i := toricShift (o i) (C.pos q i)
  site_cap x := site_cap_toricShift C.site_cap o x
  local_gens g hg u hu v hv := by
    rw [toricLinfDist_shift]
    exact C.local_gens g hg u hu v hv

end LocalSubsystemCode

/-- Every geometrically local Pauli stabilizer code embeds canonically into `LocalSubsystemCode`
with the same lattice placement, site capacity, and generator locality. -/
@[expose] def LocalStabilizerCode.toLocalSubsystemCode {D L r ρ n : ℕ}
    (C : LocalStabilizerCode D L r ρ n) : LocalSubsystemCode D L r ρ n where
  code := C.code.toSubsystemCode
  gens := C.gens
  span_gens := C.span_gens
  pos := C.pos
  site_cap := C.site_cap
  local_gens := C.local_gens

/-! ### 2. Subsystem Bravyi–Terhal `D`-dimensional distance bound -/

/-- **Subsystem Bravyi–Terhal Distance Bound** (subsystem generalization of
[BravyiTerhal2009, Theorem 1]; [Bravyi2011, Sections VI–VIII]):
every `D`-dimensional `r`-local Pauli subsystem code on `(ℤ/Lℤ)^D` (or `[0, L)^D`) with at most
`ρ` qubits per site, `k = logicalDim > 0`, and dressed distance `d` satisfies
`d ≤ ρ * (2 * r + 1) * L ^ (D - 1)`. -/
theorem subsystem_bravyi_terhal_distance_bound {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ ρ * (2 * r + 1) * L ^ (D - 1) := by
  by_cases hD0 : D = 0
  · subst hD0
    have hdn : d ≤ n := C.code.distance_le_n hk hD
    have hn : n ≤ ρ * L ^ 0 := n_le_mul_pow_of_site_cap C.pos C.site_cap
    simp only [Nat.zero_sub, pow_zero, mul_one] at hn ⊢
    calc d ≤ ρ := hdn.trans hn
      _ = ρ * 1 := (mul_one ρ).symm
      _ ≤ ρ * (2 * r + 1) := Nat.mul_le_mul_left ρ (by omega)
  · by_contra hgt
    push Not at hgt
    let i0 : Fin D := ⟨0, by omega⟩
    let slabPrefix : ℕ → Finset (Fin D → Fin L) := fun t =>
      Finset.univ.filter fun x => (x i0).val < t
    have hind : ∀ t : ℕ, C.code.IsBareCorrectable (C.qubitsIn (slabPrefix t)) := by
      intro t
      induction t with
      | zero =>
        have hempty : C.qubitsIn (slabPrefix 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          have hlt := (Finset.mem_filter.mp ((C.mem_qubitsIn _ q).mp hq)).2
          omega
        rw [hempty]
        exact C.code.isBareCorrectable_empty
      | succ t ih =>
        let St : Finset (Fin D → Fin L) := Finset.univ.filter fun x => (x i0).val = t
        have hunion :
            C.qubitsIn (slabPrefix (t + 1)) = C.qubitsIn (slabPrefix t) ∪ C.qubitsIn St := by
          ext q
          simp only [LocalSubsystemCode.mem_qubitsIn, Finset.mem_union, slabPrefix, St,
            Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hunion]
        refine C.code.isBareCorrectable_union_of_boundary_lt C.span_gens hD ih ?_
        let M := C.qubitsIn (slabPrefix t)
        let Gin := C.gens.filter fun g => ¬ Disjoint (pauliSupp g) M
        let A1 : Finset (Fin L) := Finset.univ.filter fun b => b.val = t
        let A2 : Finset (Fin L) := Finset.univ.filter fun b =>
          ¬ b.val < t ∧ ∃ a : Fin L, a.val < t ∧ toricCoordDist L a b ≤ r
        let bandSites : Finset (Fin D → Fin L) := Finset.univ.filter fun y => y i0 ∈ A1 ∪ A2
        have hsub_q : C.qubitsIn St ∪ (Gin.biUnion pauliSupp \ M) ⊆ C.qubitsIn bandSites := by
          intro q hq
          rw [C.mem_qubitsIn]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hq with hSt | hbd
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp ((C.mem_qubitsIn St q).mp hSt)).2⟩)
          · rcases Finset.mem_sdiff.mp hbd with ⟨hgin, hnotM⟩
            rcases Finset.mem_biUnion.mp hgin with ⟨g, hg, hqg⟩
            rcases Finset.mem_filter.mp hg with ⟨hgG, hndisj⟩
            rw [Finset.not_disjoint_iff] at hndisj
            rcases hndisj with ⟨u, hug, huM⟩
            have hu_lt : (C.pos u i0).val < t :=
              (Finset.mem_filter.mp ((C.mem_qubitsIn _ u).mp huM)).2
            have hq_nlt : ¬ (C.pos q i0).val < t := fun hlt =>
              hnotM ((C.mem_qubitsIn _ q).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
            have hdist : toricCoordDist L (C.pos u i0) (C.pos q i0) ≤ r :=
              (toricLinfDist_le_iff _ _ r).mp (C.local_gens g hgG u hug q hqg) i0
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_nlt, C.pos u i0, hu_lt, hdist⟩)
        have hA1 : A1.card ≤ 1 := by
          have heq : A1 = Finset.univ.filter fun b : Fin L => t ≤ b.val ∧ b.val < t + 1 := by
            ext b; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq]
          simpa only [Nat.add_sub_cancel_left] using card_interval_fin_le (L := L) t (t + 1)
        have hA2 : A2.card ≤ 2 * r := card_toric_extBd_1d_le t r
        have hA : (A1 ∪ A2).card ≤ 2 * r + 1 := by
          have hu := Finset.card_union_le A1 A2; omega
        have hband : bandSites.card ≤ (2 * r + 1) * L ^ (D - 1) :=
          (card_filter_one_coord_le i0 (A1 ∪ A2)).trans (Nat.mul_le_mul_right _ hA)
        calc (C.qubitsIn St ∪ (Gin.biUnion pauliSupp \ M)).card
            ≤ (C.qubitsIn bandSites).card := Finset.card_le_card hsub_q
          _ ≤ ρ * bandSites.card := card_filter_pos_mem_le C.pos C.site_cap bandSites
          _ ≤ ρ * ((2 * r + 1) * L ^ (D - 1)) := Nat.mul_le_mul_left ρ hband
          _ = ρ * (2 * r + 1) * L ^ (D - 1) := by ring
          _ < d := hgt
    have huniv : C.qubitsIn (slabPrefix L) = Finset.univ := by
      ext q
      simp only [LocalSubsystemCode.mem_qubitsIn, slabPrefix, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact iff_true_intro (C.pos q i0).isLt
    have hall : C.code.IsBareCorrectable Finset.univ := huniv ▸ hind L
    have hk0 := C.code.logicalDim_le_card_compl_of_isBareCorrectable hall
    rw [Finset.compl_univ, Finset.card_empty] at hk0
    omega

/-! ### 3. Subsystem hypercube bare-correctability -/

/-- **Subsystem Hypercube Bare-Correctability Lemma** ([Bravyi2011, Sections VI–VIII]; subsystem
analogue of the hypercube-correctability step in [BravyiPoulinTerhal2010]):
for any `D ≥ 1`, any shifted hypercube `toricBox o ℓ` of side length `ℓ` on `(ℤ/Lℤ)^D` is
bare-correctable whenever `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d`. -/
theorem isBareCorrectable_toricBox {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n) (hD : C.code.HasDistance d)
    (hDpos : 1 ≤ D) (o : Fin D → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d) :
    C.code.IsBareCorrectable (C.qubitsIn (toricBox o ℓ)) :=
  pred_toricBox_of_local_expansion C.site_cap C.local_gens C.code.isBareCorrectable_empty
    (fun _ _ hM hbd => C.code.isBareCorrectable_union_of_boundary_lt C.span_gens hD hM hbd)
    hDpos o ℓ hsize

/-! ### 4. Bravyi (2011) 2D subsystem tradeoff and `D`-dimensional generalization -/

/-- Explicit polynomial constant for the Bravyi (2011) 2D subsystem rate–distance tradeoff and its
`D`-dimensional generalization:
`bravyiSubsystemConst D r ρ = ρ * (2 * D * r + 1) * (8 * D * (r + 1)) ^ (D - 1)`. -/
@[expose] def bravyiSubsystemConst (D r ρ : ℕ) : ℕ :=
  ρ * (2 * D * r + 1) * (8 * D * (r + 1)) ^ (D - 1)

private lemma bravyi_subsystem_fixed_scale_bound {D L r ρ n d P : ℕ}
    (C : LocalSubsystemCode D L r ρ n)
    (hD2 : 2 ≤ D) (hD : C.code.HasDistance d)
    (hP_lo : 2 * (r + 1) ≤ P) (hP_hi : P ≤ L)
    (hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d) :
    C.code.logicalDim * P ≤ D * (r + 1) * n := by
  set w : ℕ := r + 1
  have hPpos : 1 ≤ P := by omega
  have hLpos : 1 ≤ L := by omega
  set m : ℕ := L / P
  have hmP_le : m * P ≤ L := Nat.div_mul_le_self L P
  let wall1D : Fin m → Finset (Fin L) := fun u =>
    Finset.univ.filter fun a =>
      toricCellEnd L P m u.val - w ≤ a.val ∧ a.val < toricCellEnd L P m u.val
  let core1D : Fin m → Finset (Fin L) := fun u =>
    Finset.univ.filter fun a =>
      toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val - w
  have hcell : ∀ u : Fin m,
      toricCellStart P u.val + P ≤ toricCellEnd L P m u.val ∧
      toricCellEnd L P m u.val ≤ toricCellStart P u.val + 2 * P - 1 ∧
      toricCellEnd L P m u.val ≤ L :=
    fun u => toricCell_bounds rfl hP_hi hPpos u.isLt
  let cellA : (Fin D → Fin m) → Finset (Fin D → Fin L) := fun u =>
    Finset.univ.filter fun x => ∀ i : Fin D, x i ∈ core1D (u i)
  let A_sites : Finset (Fin D → Fin L) := Finset.univ.biUnion cellA
  let R_sites : Finset (Fin D → Fin L) := A_sitesᶜ
  have hcellA_sub_box : ∀ u : Fin D → Fin m,
      ∃ o : Fin D → Fin L, cellA u ⊆ toricBox o (2 * P) := by
    intro u
    refine ⟨fun i => ⟨toricCellStart P (u i).val, by have := hcell (u i); omega⟩, fun x hx => ?_⟩
    have hx' := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have hxi := (Finset.mem_filter.mp (hx' i)).2
    have hc := hcell (u i)
    change ((x i).val + L - toricCellStart P (u i).val) % L < 2 * P
    have heq : (x i).val + L - toricCellStart P (u i).val =
        ((x i).val - toricCellStart P (u i).val) + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have hshift_bound : ∀ o : Fin D → Fin L,
      C.code.logicalDim ≤ ((C.translate o).qubitsIn R_sites).card := by
    intro o
    let Co := C.translate o
    have hA_corr : Co.code.IsBareCorrectable (Co.qubitsIn A_sites) := by
      have hbi : Co.qubitsIn A_sites = Finset.univ.biUnion fun u => Co.qubitsIn (cellA u) := by
        ext q
        simp only [LocalSubsystemCode.mem_qubitsIn, A_sites, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
      rw [hbi]
      refine Co.code.isBareCorrectable_biUnion_of_pairwise_decoupled Co.span_gens Finset.univ _
        (fun u _ => ?_)
        (fun u₁ _ u₂ _ hne => isDecoupled_filter_pos_of_dist_gt Co.local_gens fun x hx y hy => ?_)
      · rcases hcellA_sub_box u with ⟨o', hsub⟩
        exact Co.code.isBareCorrectable_mono
          (fun q hq => (Co.mem_qubitsIn _ q).mpr (hsub ((Co.mem_qubitsIn _ q).mp hq)))
          (isBareCorrectable_toricBox Co hD (by omega) o' (2 * P) hbox)
      · have hex : ∃ i : Fin D, u₁ i ≠ u₂ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        have hlt := toricCore1D_sep rfl hP_hi hPpos hi
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).2 i)).2
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hy).2 i)).2
        exact lt_of_lt_of_le hlt
          (Finset.le_sup (f := fun j => toricCoordDist L (x j) (y j)) (Finset.mem_univ i))
    have hcompl : (Co.qubitsIn A_sites)ᶜ = Co.qubitsIn R_sites := by
      ext q; simp only [Finset.mem_compl, LocalSubsystemCode.mem_qubitsIn, R_sites]
    have hle := Co.code.logicalDim_le_card_compl_of_isBareCorrectable hA_corr
    rwa [hcompl] at hle
  have havg : L ^ D * C.code.logicalDim ≤ n * R_sites.card := by
    have hsum_le : ∑ _o : Fin D → Fin L, C.code.logicalDim ≤
        ∑ o : Fin D → Fin L, ((C.translate o).qubitsIn R_sites).card :=
      Finset.sum_le_sum fun o _ => hshift_bound o
    have hLHS : ∑ _o : Fin D → Fin L, C.code.logicalDim = L ^ D * C.code.logicalDim := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
    have hRHS :
        ∑ o : Fin D → Fin L, ((C.translate o).qubitsIn R_sites).card = n * R_sites.card :=
      sum_card_filter_toricShift_eq C.pos R_sites
    rw [hLHS, hRHS] at hsum_le
    exact hsum_le
  let wallAll : Finset (Fin L) := Finset.univ.biUnion wall1D
  have hwallAll_card : wallAll.card ≤ m * w := by
    calc wallAll.card ≤ ∑ u : Fin m, (wall1D u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin m, w := Finset.sum_le_sum fun u _ => by
          have hc := hcell u
          have hle : (wall1D u).card ≤
              toricCellEnd L P m u.val - (toricCellEnd L P m u.val - w) :=
            card_interval_fin_le (L := L)
              (toricCellEnd L P m u.val - w) (toricCellEnd L P m u.val)
          omega
      _ = m * w := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hR_sub : R_sites ⊆
      Finset.univ.biUnion fun i : Fin D => Finset.univ.filter fun x => x i ∈ wallAll := by
    intro x hx
    have hnotA : x ∉ A_sites := Finset.mem_compl.mp hx
    choose u hu1 hu2 using fun i => toricCell_cover (m := m) rfl hP_hi hPpos (x i)
    have hex_i : ∃ i : Fin D, x i ∈ wall1D (u i) := by
      by_contra hall; push Not at hall; apply hnotA
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => ?_⟩⟩
      have hnw := hall i
      simp only [wall1D, Finset.mem_filter, Finset.mem_univ, true_and] at hnw
      have h1i := hu1 i; have h2i := hu2 i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1i, by omega⟩
    rcases hex_i with ⟨i, hiw⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨u i, Finset.mem_univ _, hiw⟩⟩⟩
  have hR_card : R_sites.card ≤ D * (m * w) * L ^ (D - 1) := by
    calc R_sites.card
        ≤ (Finset.univ.biUnion fun i : Fin D =>
            Finset.univ.filter fun x : Fin D → Fin L => x i ∈ wallAll).card :=
          Finset.card_le_card hR_sub
      _ ≤ ∑ i : Fin D, (Finset.univ.filter fun x : Fin D → Fin L => x i ∈ wallAll).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin D, ((m * w) * L ^ (D - 1)) :=
          Finset.sum_le_sum fun i _ =>
            (card_filter_one_coord_le i wallAll).trans (Nat.mul_le_mul_right _ hwallAll_card)
      _ = D * ((m * w) * L ^ (D - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = D * (m * w) * L ^ (D - 1) := by ring
  have hR_P : R_sites.card * P ≤ D * w * L ^ D := by
    have hLD : L * L ^ (D - 1) = L ^ D := by
      conv_rhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
    calc R_sites.card * P
        ≤ D * (m * w) * L ^ (D - 1) * P := Nat.mul_le_mul_right P hR_card
      _ = D * w * ((m * P) * L ^ (D - 1)) := by ring
      _ ≤ D * w * (L * L ^ (D - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmP_le)
      _ = D * w * L ^ D := by rw [hLD]
  have hmul : L ^ D * (C.code.logicalDim * P) ≤ L ^ D * (D * w * n) := by
    calc L ^ D * (C.code.logicalDim * P)
        = (L ^ D * C.code.logicalDim) * P := by ring
      _ ≤ (n * R_sites.card) * P := Nat.mul_le_mul_right P havg
      _ = n * (R_sites.card * P) := by ring
      _ ≤ n * (D * w * L ^ D) := Nat.mul_le_mul_left n hR_P
      _ = L ^ D * (D * w * n) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) D)

/-- **`D`-Dimensional Subsystem Rate–Distance Tradeoff (polynomial `ℕ` form)** (`D`-dimensional
generalization (`D ≥ 2`) of [Bravyi2011, Sections VI–VIII]):
every `D`-dimensional `r`-local Pauli subsystem code on `(ℤ/Lℤ)^D` (or `[0, L)^D`) with at most
`ρ` qubits per site and dressed distance `d` satisfies
`k ^ (D - 1) * d ≤ bravyiSubsystemConst D r ρ * n ^ (D - 1)`. -/
theorem bravyi_subsystem_tradeoff_nat {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    C.code.logicalDim ^ (D - 1) * d ≤ bravyiSubsystemConst D r ρ * n ^ (D - 1) := by
  by_cases hk0 : C.code.logicalDim = 0
  · rw [hk0, zero_pow (by omega), zero_mul]; exact Nat.zero_le _
  · have hk : 0 < C.code.logicalDim := Nat.pos_of_ne_zero hk0
    have hn_pos : 0 < n := lt_of_lt_of_le hk C.code.logicalDim_le
    have hρ_pos : 0 < ρ := by
      by_contra h0
      have hn0 := n_le_mul_pow_of_site_cap C.pos C.site_cap
      rw [show ρ = 0 by omega, zero_mul] at hn0; omega
    set w : ℕ := r + 1
    set M : ℕ := ρ * (2 * D * r + 1)
    have hM_pos : 0 < M := Nat.mul_pos hρ_pos (by omega)
    by_cases hsmall : d ≤ M * (8 * w) ^ (D - 1)
    · have hk_le : C.code.logicalDim ^ (D - 1) ≤ n ^ (D - 1) :=
        Nat.pow_le_pow_left C.code.logicalDim_le (D - 1)
      have h8 : 8 * w ≤ 8 * D * w := by
        calc 8 * w = 8 * 1 * w := by ring
          _ ≤ 8 * D * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 8 (by omega))
      calc C.code.logicalDim ^ (D - 1) * d
          ≤ n ^ (D - 1) * (M * (8 * w) ^ (D - 1)) := Nat.mul_le_mul hk_le hsmall
        _ ≤ n ^ (D - 1) * (M * (8 * D * w) ^ (D - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M (Nat.pow_le_pow_left h8 (D - 1)))
        _ = bravyiSubsystemConst D r ρ * n ^ (D - 1) := by unfold bravyiSubsystemConst; ring
    · push Not at hsmall
      rcases exists_max_scale_of_pow_lt (P0 := 2 * w) hM_pos (by omega : 1 ≤ D - 1)
          (by simpa [show 4 * (2 * w) = 8 * w by ring] using hsmall) with
        ⟨P, hP_lo, hP_lt, hP_ge⟩
      have hP_le_L : P ≤ L := by
        by_contra hgt; push Not at hgt
        have hBT := subsystem_bravyi_terhal_distance_bound C hk hD
        have h1 : 2 * r + 1 ≤ 2 * D * r + 1 := by
          have hDr : r ≤ D * r := Nat.le_mul_of_pos_left r (by omega)
          have h2Dr : 2 * D * r = 2 * (D * r) := mul_assoc 2 D r
          omega
        have h4 : 1 ≤ 4 ^ (D - 1) := Nat.one_le_pow (D - 1) 4 (by omega)
        have hL_lt : ρ * (2 * r + 1) * L ^ (D - 1) < d := by
          calc ρ * (2 * r + 1) * L ^ (D - 1)
              ≤ M * L ^ (D - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left ρ h1)
            _ = M * (1 * L ^ (D - 1)) := by ring
            _ ≤ M * (4 ^ (D - 1) * L ^ (D - 1)) :=
                Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ h4)
            _ = M * (4 * L) ^ (D - 1) := by rw [← mul_pow]
            _ ≤ M * (4 * P) ^ (D - 1) :=
                Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) _)
            _ < d := hP_lt
        omega
      have hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d :=
        lt_of_le_of_lt (Nat.mul_le_mul_left M
          (Nat.pow_le_pow_left (by omega : 2 * P + 2 * r ≤ 4 * P) (D - 1))) hP_lt
      have hkP := bravyi_subsystem_fixed_scale_bound C hD2 hD hP_lo hP_le_L hbox
      have hd_le : d ≤ M * 8 ^ (D - 1) * P ^ (D - 1) := by
        calc d ≤ M * (4 * (P + 1)) ^ (D - 1) := hP_ge
          _ ≤ M * (8 * P) ^ (D - 1) :=
              Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) (D - 1))
          _ = M * 8 ^ (D - 1) * P ^ (D - 1) := by rw [mul_pow]; ring
      calc C.code.logicalDim ^ (D - 1) * d
          ≤ C.code.logicalDim ^ (D - 1) * (M * 8 ^ (D - 1) * P ^ (D - 1)) :=
            Nat.mul_le_mul_left _ hd_le
        _ = M * 8 ^ (D - 1) * (C.code.logicalDim * P) ^ (D - 1) := by rw [mul_pow]; ring
        _ ≤ M * 8 ^ (D - 1) * (D * w * n) ^ (D - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkP (D - 1))
        _ = M * (8 * (D * w)) ^ (D - 1) * n ^ (D - 1) := by
            rw [mul_pow (D * w) n, ← mul_assoc, mul_assoc M, ← mul_pow 8 (D * w)]
        _ = bravyiSubsystemConst D r ρ * n ^ (D - 1) := by
            unfold bravyiSubsystemConst; congr 1; congr 2; ring

/-- **Bravyi (2011) 2D Subsystem Rate–Distance Tradeoff** ([Bravyi2011, Sections VI–VIII], main 2D
bound): every 2D `r`-local Pauli subsystem code on `n` qubits with at most `ρ` qubits per site
satisfies `k * d ≤ bravyiSubsystemConst 2 r ρ * n`. -/
theorem bravyi_subsystem_tradeoff_2d {L r ρ n d : ℕ}
    (C : LocalSubsystemCode 2 L r ρ n) (hD : C.code.HasDistance d) :
    C.code.logicalDim * d ≤ bravyiSubsystemConst 2 r ρ * n := by
  simpa only [Nat.reduceSub, pow_one] using bravyi_subsystem_tradeoff_nat C le_rfl hD

/-- **`D`-Dimensional Subsystem Rate–Distance Tradeoff (real-exponent form)** (`D`-dimensional
generalization (`D ≥ 2`) of [Bravyi2011, Sections VI–VIII]):
`k * d ^ (1 / (D - 1)) ≤ (ρ * (2 * D * r + 1)) ^ (1 / (D - 1)) * (8 * D * (r + 1)) * n`. -/
theorem bravyi_subsystem_tradeoff {D L r ρ n d : ℕ}
    (C : LocalSubsystemCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    (C.code.logicalDim : ℝ) * (d : ℝ) ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤
      ((ρ * (2 * D * r + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) *
        ((8 * D * (r + 1) : ℕ) : ℝ) * (n : ℝ) := by
  simpa only [Nat.cast_one] using
    real_tradeoff_of_nat_pow (e := 1) (by omega : 0 < D - 1)
      (by simpa only [pow_one, bravyiSubsystemConst] using bravyi_subsystem_tradeoff_nat C hD2 hD)

end Cslib.Quantum
