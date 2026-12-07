/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bravyi–Terhal (2009) and Bravyi–Poulin–Terhal (2010) geometric locality tradeoffs

This module formalizes the geometric locality tradeoffs for `D`-dimensional local Pauli stabilizer
codes embedded on a `D`-dimensional lattice `(ℤ/Lℤ)^D` (periodic boundary conditions, subsuming
open boundary conditions `[0, L)^D`) with at most `ρ` physical qubits per lattice site and
stabilizer generators of `ℓ_∞`-diameter at most `r`:

1. **Lattice metrics and local stabilizer codes (`openCoordDist`, `toricCoordDist`, `openLinfDist`,
   `toricLinfDist`, `LocalStabilizerCode`, `LocalStabilizerCode.ofOpenBoundary`):**
   Periodic and open `ℓ_∞` metrics on `Fin D → Fin L`, translation invariance on the torus, and
   qubit-to-site capacity bounds (`|qubitsIn S| ≤ ρ * |S|`).
2. **Bravyi–Terhal distance bound (`bravyi_terhal_distance_bound`,
   `bravyi_terhal_distance_bound_1d`, `bravyi_terhal_distance_bound_2d`):**
   Partitioning the torus along one axis into an even number of alternating slabs of width in
   `[r + 1, 2 (r + 1)]` and applying the Union Lemma + Correctable-Pair Dimension Bound yields
   `d ≤ 2 * ρ * (r + 1) * L ^ (D - 1)` whenever `0 < k` ([BravyiTerhal2009, Theorem 1]),
   including the 1D constant-distance bound `d ≤ 2 * ρ * (r + 1)` and 2D linear bound
   `d ≤ 2 * ρ * (r + 1) * L`.
3. **Hypercube correctability (`isCorrectable_toricBox`):**
   Iterating the abstract local-cleaning Expansion Lemma across `(D - 1)`-dimensional slices shows
   that every `D`-dimensional hypercube of side `ℓ` is correctable whenever
   `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d` (the stabilizer-code hypercube-correctability
   step for [BravyiPoulinTerhal2010]).
4. **Bravyi–Poulin–Terhal rate–distance tradeoff (`bpt_rate_distance_tradeoff_nat`,
   `bpt_rate_distance_tradeoff_2d`, `bpt_rate_distance_tradeoff`):**
   Decomposing the torus into decoupled hypercube cores `A`, decoupled face-wall segments `B`, and
   a codimension-2 skeleton `C` of density `O(D (D - 1) (r + 1)² / P²)`, then averaging over all
   `L^D` lattice translations and choosing the maximal correctable cell scale `P`, proves
   the 2D tradeoff `k * d ^ 2 ≤ bptConst 2 r ρ * n` ([BravyiPoulinTerhal2010], main theorem)
   together with its unconditional `D`-dimensional generalization (`D ≥ 2`) noted in
   [BravyiPoulinTerhal2010], in both polynomial `ℕ` form
   `k ^ (D - 1) * d ^ 2 ≤ bptConst D r ρ * n ^ (D - 1)` and real-exponent form
   `k * d ^ (2 / (D - 1)) ≤ C(D, r, ρ) * n`.

## Main definitions

* `Cslib.Quantum.openCoordDist`, `Cslib.Quantum.toricCoordDist`, `Cslib.Quantum.openLinfDist`,
  `Cslib.Quantum.toricLinfDist`: open and periodic `ℓ_∞` distances on `(Fin L)^D`
  (with `toricLinfDist_le_openLinfDist`).
* `Cslib.Quantum.LocalStabilizerCode`, `Cslib.Quantum.LocalStabilizerCode.ofOpenBoundary`,
  `Cslib.Quantum.LocalStabilizerCode.qubitsIn`: geometrically local Pauli stabilizer codes on
  `(ℤ/Lℤ)^D` (and `[0, L)^D`).
* `Cslib.Quantum.bptConst`: explicit polynomial constant for the Bravyi–Poulin–Terhal tradeoff.

## Main results

* `Cslib.Quantum.bravyi_terhal_distance_bound`, `Cslib.Quantum.bravyi_terhal_distance_bound_1d`,
  `Cslib.Quantum.bravyi_terhal_distance_bound_2d`: Bravyi–Terhal `d = O(L^{D-1})` distance bounds
  ([BravyiTerhal2009, Theorem 1]).
* `Cslib.Quantum.isCorrectable_toricBox`: stabilizer-code hypercube correctability
  (supporting [BravyiPoulinTerhal2010]).
* `Cslib.Quantum.bpt_rate_distance_tradeoff_nat`, `Cslib.Quantum.bpt_rate_distance_tradeoff_2d`,
  `Cslib.Quantum.bpt_rate_distance_tradeoff`: Bravyi–Poulin–Terhal 2D `k d² = O(n)` tradeoff and
  its `D`-dimensional generalization `k d^{2/(D-1)} = O(n)` (`D ≥ 2`) ([BravyiPoulinTerhal2010]).

## References

* [S. Bravyi and B. Terhal, *A no-go theorem for a two-dimensional self-correcting quantum memory
  based on stabilizer codes*][BravyiTerhal2009]
* [S. Bravyi, D. Poulin, and B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*][BravyiPoulinTerhal2010]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### 1. Open and periodic lattice metrics on `(Fin L)^D` -/

/-- Open-boundary 1D coordinate distance `|a - b|` on `Fin L`. -/
@[expose] def openCoordDist {L : ℕ} (a b : Fin L) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else a.val - b.val

/-- Periodic (toric) 1D coordinate distance `min(|a - b|, L - |a - b|)` on `Fin L`. -/
@[expose] def toricCoordDist (L : ℕ) (a b : Fin L) : ℕ :=
  min (openCoordDist a b) (L - openCoordDist a b)

private lemma toricCoordDist_le_openCoordDist {L : ℕ} (a b : Fin L) :
    toricCoordDist L a b ≤ openCoordDist a b :=
  min_le_left _ _

/-- `toricCoordDist` is symmetric. -/
theorem toricCoordDist_comm (L : ℕ) (a b : Fin L) :
    toricCoordDist L a b = toricCoordDist L b a := by
  have hopen : openCoordDist a b = openCoordDist b a := by
    unfold openCoordDist
    split_ifs <;> omega
  simp only [toricCoordDist, hopen]

/-- `toricCoordDist` vanishes on equal coordinates. -/
theorem toricCoordDist_self (L : ℕ) (a : Fin L) : toricCoordDist L a a = 0 := by
  simp only [toricCoordDist, openCoordDist, le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_min]

/-- Open-boundary `ℓ_∞` distance on `(Fin L)^D`. -/
@[expose] def openLinfDist {D L : ℕ} (x y : Fin D → Fin L) : ℕ :=
  Finset.univ.sup fun i => openCoordDist (x i) (y i)

/-- Periodic (toric) `ℓ_∞` distance on `(Fin L)^D`. -/
@[expose] def toricLinfDist {D L : ℕ} (x y : Fin D → Fin L) : ℕ :=
  Finset.univ.sup fun i => toricCoordDist L (x i) (y i)

/-- Characterization of `toricLinfDist x y ≤ r` coordinatewise. -/
theorem toricLinfDist_le_iff {D L : ℕ} (x y : Fin D → Fin L) (r : ℕ) :
    toricLinfDist x y ≤ r ↔ ∀ i : Fin D, toricCoordDist L (x i) (y i) ≤ r := by
  simp only [toricLinfDist, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Periodic `ℓ_∞` distance is bounded by open `ℓ_∞` distance. -/
theorem toricLinfDist_le_openLinfDist {D L : ℕ} (x y : Fin D → Fin L) :
    toricLinfDist x y ≤ openLinfDist x y := by
  refine Finset.sup_le fun i _ => ?_
  exact (toricCoordDist_le_openCoordDist (x i) (y i)).trans
    (Finset.le_sup (f := fun j => openCoordDist (x j) (y j)) (Finset.mem_univ i))

/-- Cyclic translation of a 1D torus coordinate `x` by `o` modulo `L`. -/
@[expose] def toricShift {L : ℕ} (o x : Fin L) : Fin L :=
  ⟨(x.val + o.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- Inverse cyclic translation of a 1D torus coordinate `x` by `-o` modulo `L`. -/
@[expose] def toricUnshift {L : ℕ} (o x : Fin L) : Fin L :=
  ⟨(x.val + L - o.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- Explicit value formula for `toricShift`. -/
theorem toricShift_val {L : ℕ} (o x : Fin L) :
    (toricShift o x).val = if x.val + o.val < L then x.val + o.val else x.val + o.val - L := by
  have hx := x.isLt; have ho := o.isLt
  change (x.val + o.val) % L = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : x.val + o.val = (x.val + o.val - L) + L := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Explicit value formula for `toricUnshift`. -/
theorem toricUnshift_val {L : ℕ} (o x : Fin L) :
    (toricUnshift o x).val = if o.val ≤ x.val then x.val - o.val else x.val + L - o.val := by
  have hx := x.isLt; have ho := o.isLt
  change (x.val + L - o.val) % L = _
  split_ifs with h
  · have heq : x.val + L - o.val = (x.val - o.val) + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- `toricUnshift o` is a left inverse to `toricShift o`. -/
theorem toricUnshift_toricShift {L : ℕ} (o x : Fin L) :
    toricUnshift o (toricShift o x) = x := by
  apply Fin.ext
  have hx := x.isLt; have ho := o.isLt
  rw [toricUnshift_val, toricShift_val]
  split_ifs <;> omega

/-- `toricUnshift o` is a right inverse to `toricShift o`. -/
theorem toricShift_toricUnshift {L : ℕ} (o x : Fin L) :
    toricShift o (toricUnshift o x) = x := by
  apply Fin.ext
  have hx := x.isLt; have ho := o.isLt
  rw [toricShift_val, toricUnshift_val]
  split_ifs <;> omega

/-- `toricCoordDist` is invariant under cyclic translation. -/
theorem toricCoordDist_toricShift {L : ℕ} (o a b : Fin L) :
    toricCoordDist L (toricShift o a) (toricShift o b) = toricCoordDist L a b := by
  have ha := a.isLt; have hb := b.isLt; have ho := o.isLt
  unfold toricCoordDist openCoordDist
  rw [toricShift_val, toricShift_val]
  split_ifs <;> omega

/-- `toricLinfDist` is invariant under coordinatewise cyclic translation. -/
theorem toricLinfDist_shift {D L : ℕ} (o x y : Fin D → Fin L) :
    toricLinfDist (fun i => toricShift (o i) (x i)) (fun i => toricShift (o i) (y i)) =
      toricLinfDist x y := by
  unfold toricLinfDist
  refine Finset.sup_congr rfl fun i _ => ?_
  exact toricCoordDist_toricShift (o i) (x i) (y i)

/-- Site-capacity cardinality bound for any placement `pos : Fin n → (Fin D → Fin L)`. -/
theorem card_filter_pos_mem_le {D L ρ n : ℕ} (pos : Fin n → (Fin D → Fin L))
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (S : Finset (Fin D → Fin L)) :
    (Finset.univ.filter fun q : Fin n => pos q ∈ S).card ≤ ρ * S.card := by
  have hpart : (Finset.univ.filter fun q : Fin n => pos q ∈ S).card =
      ∑ x ∈ S, (Finset.univ.filter fun q : Fin n => pos q = x).card := by
    have hbi : (Finset.univ.filter fun q : Fin n => pos q ∈ S) =
        S.biUnion fun x => Finset.univ.filter fun q : Fin n => pos q = x := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨pos q, h, rfl⟩, fun ⟨x, hx, hq⟩ => hq ▸ hx⟩
    rw [hbi, Finset.card_biUnion]
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqx hqy
    exact hxy ((Finset.mem_filter.mp hqx).2.symm.trans (Finset.mem_filter.mp hqy).2)
  rw [hpart]
  calc ∑ x ∈ S, (Finset.univ.filter fun q : Fin n => pos q = x).card
      ≤ ∑ _x ∈ S, ρ := Finset.sum_le_sum fun x _ => hcap x
    _ = S.card * ρ := Finset.sum_const_nat fun _ _ => rfl
    _ = ρ * S.card := mul_comm _ _

/-- Total qubit count bound `n ≤ ρ * L ^ D` from site capacity `ρ`. -/
theorem n_le_mul_pow_of_site_cap {D L ρ n : ℕ} (pos : Fin n → (Fin D → Fin L))
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ) :
    n ≤ ρ * L ^ D := by
  have h := card_filter_pos_mem_le pos hcap (Finset.univ : Finset (Fin D → Fin L))
  have huniv : (Finset.univ.filter fun q : Fin n => pos q ∈ (Finset.univ : Finset _)) =
      Finset.univ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, and_self]
  rw [huniv, Finset.card_fin, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Two site regions separated by `toricLinfDist > r` induce decoupled qubit sets for any
`r`-local generator set `gens`. -/
theorem isDecoupled_filter_pos_of_dist_gt {D L r n : ℕ} {gens : Finset (PauliVec n)}
    {pos : Fin n → (Fin D → Fin L)}
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, toricLinfDist (pos u) (pos v) ≤ r)
    {S₁ S₂ : Finset (Fin D → Fin L)}
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, r < toricLinfDist x y) :
    IsDecoupled gens (Finset.univ.filter fun q => pos q ∈ S₁)
      (Finset.univ.filter fun q => pos q ∈ S₂) := by
  refine ⟨Finset.disjoint_left.mpr fun q hq1 hq2 => ?_, fun g hg => ?_⟩
  · have hlt := hsep (pos q) (Finset.mem_filter.mp hq1).2 (pos q) (Finset.mem_filter.mp hq2).2
    have h0 : toricLinfDist (pos q) (pos q) = 0 := by
      rw [← Nat.le_zero, toricLinfDist_le_iff]; intro i; rw [toricCoordDist_self]
    omega
  · by_cases h1 : Disjoint (pauliSupp g) (Finset.univ.filter fun q => pos q ∈ S₁)
    · exact Or.inl h1
    · refine Or.inr (Finset.disjoint_left.mpr fun v hvg hv2 => ?_)
      rw [Finset.not_disjoint_iff] at h1
      rcases h1 with ⟨u, hug, hu1⟩
      have hle := hloc g hg u hug v hvg
      have hgt := hsep (pos u) (Finset.mem_filter.mp hu1).2 (pos v) (Finset.mem_filter.mp hv2).2
      omega

/-- Cyclic translation preserves the site-capacity bound `ρ`. -/
theorem site_cap_toricShift {D L ρ n : ℕ} {pos : Fin n → (Fin D → Fin L)}
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (o : Fin D → Fin L) (x : Fin D → Fin L) :
    (Finset.univ.filter fun q : Fin n => (fun i => toricShift (o i) (pos q i)) = x).card ≤ ρ := by
  let x' : Fin D → Fin L := fun i => toricUnshift (o i) (x i)
  have hfilt :
      (Finset.univ.filter fun q : Fin n => (fun i => toricShift (o i) (pos q i)) = x) =
      Finset.univ.filter fun q : Fin n => pos q = x' := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; funext i; rw [← toricUnshift_toricShift (o i) (pos q i), congrFun h i]
    · intro h; funext i; rw [h]; exact toricShift_toricUnshift (o i) (x i)
  rw [hfilt]
  exact hcap x'

/-- Exact torus shift-averaging identity: summing the number of shifted qubits landing in `R`
over all `L ^ D` lattice translations `o` equals `n * R.card`. -/
theorem sum_card_filter_toricShift_eq {D L n : ℕ} (pos : Fin n → (Fin D → Fin L))
    (R : Finset (Fin D → Fin L)) :
    ∑ o : Fin D → Fin L,
        (Finset.univ.filter fun q : Fin n => (fun i => toricShift (o i) (pos q i)) ∈ R).card =
      n * R.card := by
  have hcard_eq : ∀ o : Fin D → Fin L,
      (Finset.univ.filter fun q : Fin n => (fun i => toricShift (o i) (pos q i)) ∈ R).card =
        ∑ q : Fin n, if (fun i => toricShift (o i) (pos q i)) ∈ R then 1 else 0 := fun o => by
    rw [← Finset.card_filter]
  simp_rw [hcard_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ q : Fin n,
      (∑ o : Fin D → Fin L, if (fun i => toricShift (o i) (pos q i)) ∈ R then 1 else 0) =
        R.card := by
    intro q
    let e : (Fin D → Fin L) ≃ (Fin D → Fin L) :=
      { toFun := fun o i => toricShift (o i) (pos q i)
        invFun := fun y i => toricUnshift (pos q i) (y i)
        left_inv := fun o => funext fun i => by
          dsimp only
          have h1 : toricShift (o i) (pos q i) = toricShift (pos q i) (o i) :=
            Fin.ext (by
              change ((pos q i).val + (o i).val) % L = ((o i).val + (pos q i).val) % L
              rw [add_comm])
          rw [h1, toricUnshift_toricShift]
        right_inv := fun y => funext fun i => by
          dsimp only
          have h1 : toricShift (toricUnshift (pos q i) (y i)) (pos q i) =
              toricShift (pos q i) (toricUnshift (pos q i) (y i)) :=
            Fin.ext (by
              change ((pos q i).val + (toricUnshift (pos q i) (y i)).val) % L =
                ((toricUnshift (pos q i) (y i)).val + (pos q i).val) % L
              rw [add_comm])
          rw [h1, toricShift_toricUnshift] }
    have hsum_eq :
        (∑ o : Fin D → Fin L, if (fun i => toricShift (o i) (pos q i)) ∈ R then 1 else 0) =
        ∑ o : Fin D → Fin L, if e o ∈ R then 1 else 0 := rfl
    rw [hsum_eq, Fintype.sum_equiv e _ (fun y => if y ∈ R then 1 else 0) (fun _ => rfl)]
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### 2. Geometrically local Pauli stabilizer codes -/

/-- A `D`-dimensional geometrically local Pauli stabilizer code on `n` physical qubits embedded on
the periodic lattice `(ℤ/Lℤ)^D` with at most `ρ` qubits per site and stabilizer generators of
periodic `ℓ_∞`-diameter at most `r`. -/
structure LocalStabilizerCode (D L r ρ n : ℕ) where
  /-- The underlying Pauli stabilizer code on `n` qubits. -/
  code : StabilizerCode n
  /-- Finite generating set of `code.stab`. -/
  gens : Finset (PauliVec n)
  /-- `gens` spans the stabilizer subspace `code.stab`. -/
  span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.stab
  /-- Lattice site assigned to each physical qubit. -/
  pos : Fin n → (Fin D → Fin L)
  /-- At most `ρ` qubits occupy any single lattice site. -/
  site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ
  /-- Every generator in `gens` has periodic `ℓ_∞`-diameter at most `r`. -/
  local_gens : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
    toricLinfDist (pos u) (pos v) ≤ r

namespace LocalStabilizerCode

variable {D L r ρ n : ℕ}

/-- Every open-boundary `r`-local stabilizer code on `[0, L)^D` is automatically a periodic
`LocalStabilizerCode` with the same parameters. -/
@[expose] def ofOpenBoundary (code : StabilizerCode n) (gens : Finset (PauliVec n))
    (span_gens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = code.stab)
    (pos : Fin n → (Fin D → Fin L))
    (site_cap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (local_gens_open : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
      openLinfDist (pos u) (pos v) ≤ r) :
    LocalStabilizerCode D L r ρ n where
  code := code
  gens := gens
  span_gens := span_gens
  pos := pos
  site_cap := site_cap
  local_gens g hg u hu v hv :=
    (toricLinfDist_le_openLinfDist _ _).trans (local_gens_open g hg u hu v hv)

/-- The set of physical qubits whose lattice sites lie in `S ⊆ (Fin L)^D`. -/
@[expose] def qubitsIn (C : LocalStabilizerCode D L r ρ n) (S : Finset (Fin D → Fin L)) :
    Finset (Fin n) :=
  Finset.univ.filter fun q => C.pos q ∈ S

/-- Membership in `C.qubitsIn S`. -/
@[simp] theorem mem_qubitsIn (C : LocalStabilizerCode D L r ρ n) (S : Finset (Fin D → Fin L))
    (q : Fin n) : q ∈ C.qubitsIn S ↔ C.pos q ∈ S := by
  simp only [qubitsIn, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_qubitsIn_le (C : LocalStabilizerCode D L r ρ n) (S : Finset (Fin D → Fin L)) :
    (C.qubitsIn S).card ≤ ρ * S.card :=
  card_filter_pos_mem_le C.pos C.site_cap S

private lemma n_le_site_cap (C : LocalStabilizerCode D L r ρ n) : n ≤ ρ * L ^ D :=
  n_le_mul_pow_of_site_cap C.pos C.site_cap

private lemma isDecoupled_qubitsIn_of_dist_gt (C : LocalStabilizerCode D L r ρ n)
    {S₁ S₂ : Finset (Fin D → Fin L)}
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, r < toricLinfDist x y) :
    IsDecoupled C.gens (C.qubitsIn S₁) (C.qubitsIn S₂) :=
  isDecoupled_filter_pos_of_dist_gt C.local_gens hsep

/-- Shifting all qubit coordinates on the torus by `o : Fin D → Fin L` yields an isomorphic
`LocalStabilizerCode` with the same underlying stabilizer code and generators. -/
private def translate (C : LocalStabilizerCode D L r ρ n) (o : Fin D → Fin L) :
    LocalStabilizerCode D L r ρ n where
  code := C.code
  gens := C.gens
  span_gens := C.span_gens
  pos q i := toricShift (o i) (C.pos q i)
  site_cap x := site_cap_toricShift C.site_cap o x
  local_gens g hg u hu v hv := by
    rw [toricLinfDist_shift]
    exact C.local_gens g hg u hu v hv

end LocalStabilizerCode

/-! ### 3. Coordinate counting helpers on `(Fin L)^D` -/

/-- Cardinality of a product filter on `(Fin L)^D`. -/
theorem card_filter_coords_le {D L : ℕ} (S : Fin D → Finset (Fin L)) :
    (Finset.univ.filter fun x : Fin D → Fin L => ∀ i : Fin D, x i ∈ S i).card ≤
      ∏ i : Fin D, (S i).card := by
  have heq : (Finset.univ.filter fun x : Fin D → Fin L => ∀ i : Fin D, x i ∈ S i) =
      Fintype.piFinset S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]

/-- Cardinality of a single-coordinate slab filter on `(Fin L)^D`. -/
theorem card_filter_one_coord_le {D L : ℕ} (i0 : Fin D) (A : Finset (Fin L)) :
    (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A).card ≤ A.card * L ^ (D - 1) := by
  let S : Fin D → Finset (Fin L) := fun i => if i = i0 then A else Finset.univ
  have hsub : (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A) ⊆
      Finset.univ.filter fun x : Fin D → Fin L => ∀ i : Fin D, x i ∈ S i := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
    intro i
    split_ifs with h
    · subst h; exact hx
    · exact Finset.mem_univ _
  have hprod : ∏ i : Fin D, (S i).card = A.card * L ^ (D - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (S i).card) (Finset.mem_univ i0)]
    have h0 : (S i0).card = A.card := by simp only [S, ↓reduceIte]
    have hrest : ∏ i ∈ Finset.univ.erase i0, (S i).card = L ^ (D - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i0, (S i).card =
          ∏ _i ∈ Finset.univ.erase i0, L := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp only [S, ite_eq_right hne, Finset.card_univ, Fintype.card_fin]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
  exact (Finset.card_le_card hsub).trans ((card_filter_coords_le S).trans hprod.le)

/-- Cardinality of a two-coordinate intersection filter on `(Fin L)^D`. -/
theorem card_filter_two_coords_le {D L : ℕ} {i0 j0 : Fin D} (hne : i0 ≠ j0)
    (A B : Finset (Fin L)) :
    (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A ∧ x j0 ∈ B).card ≤
      A.card * B.card * L ^ (D - 2) := by
  let S : Fin D → Finset (Fin L) := fun i =>
    if i = i0 then A else if i = j0 then B else Finset.univ
  have hsub : (Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ A ∧ x j0 ∈ B) ⊆
      Finset.univ.filter fun x : Fin D → Fin L => ∀ i : Fin D, x i ∈ S i := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
    intro i
    split_ifs with h1 h2
    · subst h1; exact hx.1
    · subst h2; exact hx.2
    · exact Finset.mem_univ _
  have hprod : ∏ i : Fin D, (S i).card = A.card * B.card * L ^ (D - 2) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (S i).card) (Finset.mem_univ i0)]
    have hjmem : j0 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j0⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i0) (fun i => (S i).card) hjmem]
    have h0 : (S i0).card = A.card := by simp only [S, ↓reduceIte]
    have h1 : (S j0).card = B.card := by simp only [S, ite_eq_right hne.symm, ↓reduceIte]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase j0, (S i).card = L ^ (D - 2) := by
      have hcongr : ∏ i ∈ (Finset.univ.erase i0).erase j0, (S i).card =
          ∏ _i ∈ (Finset.univ.erase i0).erase j0, L := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hnj : i ≠ j0 := (Finset.mem_erase.mp hi).1
        have hni : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp only [S, ite_eq_right hni, ite_eq_right hnj, Finset.card_univ, Fintype.card_fin]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hjmem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        Nat.sub_sub]
    rw [h0, h1, hrest, mul_assoc]
  exact (Finset.card_le_card hsub).trans ((card_filter_coords_le S).trans hprod.le)

/-- Cardinality bound for a half-open integer interval inside `Fin L`. -/
theorem card_interval_fin_le {L : ℕ} (a b : ℕ) :
    (Finset.univ.filter fun x : Fin L => a ≤ x.val ∧ x.val < b).card ≤ b - a := by
  let s : Finset (Fin L) := Finset.univ.filter fun x : Fin L => a ≤ x.val ∧ x.val < b
  have hinj : Set.InjOn (fun x : Fin L => x.val - a) (s : Set (Fin L)) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hxa := (Finset.mem_filter.mp hx).2.1
    have hya := (Finset.mem_filter.mp hy).2.1
    exact Fin.ext (by omega)
  have hsub : s.image (fun x : Fin L => x.val - a) ⊆ Finset.range (b - a) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    have hxb := (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  calc s.card = (s.image (fun x : Fin L => x.val - a)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (b - a)).card := Finset.card_le_card hsub
    _ = b - a := Finset.card_range (b - a)

/-! ### 4. Bravyi–Terhal (2009) distance bound `d ≤ 2 * ρ * (r + 1) * L ^ (D - 1)` -/

private def btSlabStart (L w k j : ℕ) : ℕ :=
  if j < 2 * k - 1 then j * w
  else if j = 2 * k - 1 then (2 * k - 2) * w + (L - (2 * k - 2) * w) / 2
  else L

private lemma btSlabStart_zero (L w k : ℕ) (hk : 1 ≤ k) : btSlabStart L w k 0 = 0 := by
  unfold btSlabStart
  rw [ite_eq_left (by omega), zero_mul]

private lemma btSlabStart_end (L w k : ℕ) (hk : 1 ≤ k) : btSlabStart L w k (2 * k) = L := by
  unfold btSlabStart
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma btSlabStart_mono (L w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (hL1 : 2 * k * w ≤ L) (hL2 : L < 2 * (k + 1) * w) {j : ℕ} (hj : j < 2 * k) :
    btSlabStart L w k j + w ≤ btSlabStart L w k (j + 1) ∧
    btSlabStart L w k (j + 1) - btSlabStart L w k j ≤ 2 * w := by
  have hrem1 : 2 * w ≤ L - (2 * k - 2) * w := by
    have : 2 * k * w = (2 * k - 2) * w + 2 * w := by
      have h2k : 2 * k = (2 * k - 2) + 2 := by omega
      nth_rw 1 [h2k]; rw [add_mul]
    omega
  have hrem2 : L - (2 * k - 2) * w < 4 * w := by
    have : 2 * (k + 1) * w = (2 * k - 2) * w + 4 * w := by
      have h2k : 2 * (k + 1) = (2 * k - 2) + 4 := by omega
      nth_rw 1 [h2k]; rw [add_mul]
    omega
  unfold btSlabStart
  by_cases h1 : j + 1 < 2 * k - 1
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    have hmul : (j + 1) * w = j * w + w := by ring
    omega
  · by_cases h2 : j + 1 = 2 * k - 1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h2]
      have hj_eq : j = 2 * k - 2 := by omega
      rw [hj_eq]
      omega
    · have hj_eq : j = 2 * k - 1 := by omega
      rw [ite_eq_right (by omega), ite_eq_left hj_eq, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      omega

private lemma btSlabStart_le_of_le (L w k : ℕ) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (hL1 : 2 * k * w ≤ L) (hL2 : L < 2 * (k + 1) * w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * k) :
    btSlabStart L w k a ≤ btSlabStart L w k b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · rw [hEq]
    · have hstep := (btSlabStart_mono L w k hw hk hL1 hL2 (j := b) (by omega)).1
      exact (ih (by omega) (by omega)).trans (by omega)

/-- **Bravyi–Terhal (2009) Distance Bound** ([BravyiTerhal2009, Theorem 1]):
every `D`-dimensional `r`-local Pauli stabilizer code on `(ℤ/Lℤ)^D` (or `[0, L)^D`) with at most
`ρ` qubits per site, `k = logicalDim > 0`, and distance `d` satisfies
`d ≤ 2 * ρ * (r + 1) * L ^ (D - 1)`. -/
theorem bravyi_terhal_distance_bound {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ 2 * ρ * (r + 1) * L ^ (D - 1) := by
  have hdn : d ≤ n := C.code.distance_le_n hk hD
  have hn : n ≤ ρ * L ^ D := C.n_le_site_cap
  by_cases hD0 : D = 0
  · subst hD0
    simp only [Nat.zero_sub, pow_zero, mul_one] at hn ⊢
    have h1 : 1 ≤ 2 * (r + 1) := by omega
    calc d ≤ ρ := hdn.trans hn
      _ = ρ * 1 := (mul_one ρ).symm
      _ ≤ ρ * (2 * (r + 1)) := Nat.mul_le_mul_left ρ h1
      _ = 2 * ρ * (r + 1) := by ring
  · set w : ℕ := r + 1
    have hw : 1 ≤ w := by omega
    by_cases hLsmall : L < 2 * w
    · have hLD : L ^ D = L * L ^ (D - 1) := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
      have h1 : ρ * L ^ D ≤ 2 * ρ * w * L ^ (D - 1) := by
        rw [hLD]
        calc ρ * (L * L ^ (D - 1)) = (ρ * L) * L ^ (D - 1) := by ring
          _ ≤ (ρ * (2 * w)) * L ^ (D - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left ρ hLsmall.le)
          _ = 2 * ρ * w * L ^ (D - 1) := by ring
      exact hdn.trans (hn.trans h1)
    · have hLge : 2 * w ≤ L := by omega
      set k : ℕ := L / (2 * w)
      have hk_pos : 1 ≤ k := Nat.div_pos hLge (by omega)
      have hL1 : 2 * k * w ≤ L := by
        have hdm := Nat.div_mul_le_self L (2 * w)
        calc 2 * k * w = k * (2 * w) := by ring
          _ ≤ L := hdm
      have hL2 : L < 2 * (k + 1) * w := by
        have hlt := Nat.lt_div_mul_add (a := L) (b := 2 * w) (by omega)
        calc L < k * (2 * w) + 2 * w := hlt
          _ = 2 * (k + 1) * w := by ring
      by_contra hgt
      push Not at hgt
      let i0 : Fin D := ⟨0, by omega⟩
      let slab : Fin (2 * k) → Finset (Fin D → Fin L) := fun j =>
        Finset.univ.filter fun x =>
          btSlabStart L w k j.val ≤ (x i0).val ∧ (x i0).val < btSlabStart L w k (j.val + 1)
      have hslab_corr : ∀ j : Fin (2 * k), C.code.IsCorrectable (C.qubitsIn (slab j)) := by
        intro j
        refine C.code.isCorrectable_of_card_lt hD ?_
        have hstep := (btSlabStart_mono L w k hw hk_pos hL1 hL2 j.isLt).2
        have hcoord : (slab j).card ≤ (2 * w) * L ^ (D - 1) := by
          let I : Finset (Fin L) := Finset.univ.filter fun a =>
            btSlabStart L w k j.val ≤ a.val ∧ a.val < btSlabStart L w k (j.val + 1)
          have hI : I.card ≤ 2 * w := (card_interval_fin_le _ _).trans hstep
          have hcard := card_filter_one_coord_le (D := D) (L := L) i0 I
          have hEq : slab j = Finset.univ.filter fun x : Fin D → Fin L => x i0 ∈ I := by
            ext x; simp only [slab, I, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hEq]
          exact hcard.trans (Nat.mul_le_mul_right _ hI)
        have hq := C.card_qubitsIn_le (slab j)
        have hbound : ρ * ((2 * w) * L ^ (D - 1)) = 2 * ρ * w * L ^ (D - 1) := by ring
        calc (C.qubitsIn (slab j)).card ≤ ρ * (slab j).card := hq
          _ ≤ ρ * ((2 * w) * L ^ (D - 1)) := Nat.mul_le_mul_left ρ hcoord
          _ = 2 * ρ * w * L ^ (D - 1) := hbound
          _ < d := hgt
      have hpair_sep : ∀ (j₁ j₂ : Fin (2 * k)), j₁.val % 2 = j₂.val % 2 → j₁ ≠ j₂ →
          ∀ x ∈ slab j₁, ∀ y ∈ slab j₂, r < toricLinfDist x y := by
        have hord : ∀ (j₁ j₂ : Fin (2 * k)), j₁.val % 2 = j₂.val % 2 → j₁.val < j₂.val →
            ∀ x ∈ slab j₁, ∀ y ∈ slab j₂, r < toricCoordDist L (x i0) (y i0) := by
          intro j₁ j₂ hpar hlt x hx y hy
          have hxI := (Finset.mem_filter.mp hx).2
          have hyI := (Finset.mem_filter.mp hy).2
          have hj2 : j₁.val + 2 ≤ j₂.val := by omega
          have hmid1 := (btSlabStart_mono L w k hw hk_pos hL1 hL2 (j := j₁.val + 1) (by omega)).1
          rw [show j₁.val + 1 + 1 = j₁.val + 2 by omega] at hmid1
          have hmid2 := btSlabStart_le_of_le L w k hw hk_pos hL1 hL2 hj2 j₂.isLt.le
          have hfwd : w ≤ (y i0).val - (x i0).val := by omega
          have hwrap : w ≤ L - ((y i0).val - (x i0).val) := by
            by_cases hlast : j₂.val + 1 < 2 * k
            · have htail1 :=
                (btSlabStart_mono L w k hw hk_pos hL1 hL2 (j := j₂.val + 1) hlast).1
              rw [show j₂.val + 1 + 1 = j₂.val + 2 by omega] at htail1
              have htail2 := btSlabStart_le_of_le L w k hw hk_pos hL1 hL2
                (a := j₂.val + 2) (b := 2 * k) (by omega) le_rfl
              rw [btSlabStart_end L w k hk_pos] at htail2
              omega
            · have hj2_eq : j₂.val = 2 * k - 1 := by omega
              have hj1_pos : 1 ≤ j₁.val := by omega
              have hhead1 := (btSlabStart_mono L w k hw hk_pos hL1 hL2 (j := 0) (by omega)).1
              rw [btSlabStart_zero L w k hk_pos, show (0 : ℕ) + 1 = 1 by rfl] at hhead1
              have hhead2 := btSlabStart_le_of_le L w k hw hk_pos hL1 hL2
                (a := 1) (b := j₁.val) hj1_pos j₁.isLt.le
              have hyLt := (y i0).isLt
              omega
          have hxy : (x i0).val ≤ (y i0).val := by
            have hle := btSlabStart_le_of_le L w k hw hk_pos hL1 hL2 (by omega) j₂.isLt.le
            omega
          unfold toricCoordDist openCoordDist
          rw [ite_eq_left hxy]
          omega
        intro j₁ j₂ hpar hne x hx y hy
        have hlt_coord : r < toricCoordDist L (x i0) (y i0) := by
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt'
          · exact hord j₁ j₂ hpar hlt x hx y hy
          · rw [toricCoordDist_comm]
            exact hord j₂ j₁ hpar.symm hgt' y hy x hx
        exact lt_of_lt_of_le hlt_coord
          (Finset.le_sup (f := fun i => toricCoordDist L (x i) (y i)) (Finset.mem_univ i0))
      let evens : Finset (Fin (2 * k)) := Finset.univ.filter fun j => j.val % 2 = 0
      let odds : Finset (Fin (2 * k)) := Finset.univ.filter fun j => j.val % 2 = 1
      let A : Finset (Fin n) := evens.biUnion fun j => C.qubitsIn (slab j)
      let B : Finset (Fin n) := odds.biUnion fun j => C.qubitsIn (slab j)
      have hA : C.code.IsCorrectable A :=
        C.code.isCorrectable_biUnion_of_pairwise_decoupled C.span_gens evens
          (fun j => C.qubitsIn (slab j))
          (fun j _ => hslab_corr j)
          (fun j₁ hj₁ j₂ hj₂ hne =>
            C.isDecoupled_qubitsIn_of_dist_gt
              (hpair_sep j₁ j₂
                ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm) hne))
      have hB : C.code.IsCorrectable B :=
        C.code.isCorrectable_biUnion_of_pairwise_decoupled C.span_gens odds
          (fun j => C.qubitsIn (slab j))
          (fun j _ => hslab_corr j)
          (fun j₁ hj₁ j₂ hj₂ hne =>
            C.isDecoupled_qubitsIn_of_dist_gt
              (hpair_sep j₁ j₂
                ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm) hne))
      have hcov : ∀ q : Fin n, q ∈ A ∨ q ∈ B ∨ q ∈ (∅ : Finset (Fin n)) := by
        intro q
        have hv : (C.pos q i0).val < btSlabStart L w k (2 * k) := by
          rw [btSlabStart_end L w k hk_pos]; exact (C.pos q i0).isLt
        have hex : ∃ j : Fin (2 * k),
            btSlabStart L w k j.val ≤ (C.pos q i0).val ∧
            (C.pos q i0).val < btSlabStart L w k (j.val + 1) := by
          have haux : ∀ m : ℕ, m ≤ 2 * k → (C.pos q i0).val < btSlabStart L w k m →
              ∃ j : ℕ, j < m ∧ btSlabStart L w k j ≤ (C.pos q i0).val ∧
                (C.pos q i0).val < btSlabStart L w k (j + 1) := by
            intro m
            induction m with
            | zero =>
              intro _ hlt0
              rw [btSlabStart_zero L w k hk_pos] at hlt0
              omega
            | succ m ih =>
              intro hm hlt
              by_cases hprev : (C.pos q i0).val < btSlabStart L w k m
              · rcases ih (by omega) hprev with ⟨j, hjm, h1, h2⟩
                exact ⟨j, by omega, h1, h2⟩
              · exact ⟨m, Nat.lt_succ_self m, by omega, hlt⟩
          rcases haux (2 * k) le_rfl hv with ⟨j, hjk, h1, h2⟩
          exact ⟨⟨j, hjk⟩, h1, h2⟩
        rcases hex with ⟨j, hj1, hj2⟩
        have hqslab : q ∈ C.qubitsIn (slab j) := by
          rw [C.mem_qubitsIn]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
        by_cases hp : j.val % 2 = 0
        · exact Or.inl (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hqslab⟩)
        · exact Or.inr (Or.inl (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hqslab⟩))
      have hk0 := C.code.logicalDim_le_card_of_correctable_pair hA hB hcov
      rw [Finset.card_empty] at hk0
      omega

/-- **Bravyi–Terhal 1D constant-distance bound** ([BravyiTerhal2009, §1]):
no 1D `r`-local stabilizer code can have distance growing with `L`: `d ≤ 2 * ρ * (r + 1)`. -/
theorem bravyi_terhal_distance_bound_1d {L r ρ n d : ℕ}
    (C : LocalStabilizerCode 1 L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ 2 * ρ * (r + 1) := by
  simpa only [Nat.sub_self, pow_zero, mul_one] using bravyi_terhal_distance_bound C hk hD

/-- **Bravyi–Terhal 2D linear distance bound** ([BravyiTerhal2009, Theorem 1]):
every 2D `r`-local stabilizer code with `k > 0` satisfies `d ≤ 2 * ρ * (r + 1) * L`. -/
theorem bravyi_terhal_distance_bound_2d {L r ρ n d : ℕ}
    (C : LocalStabilizerCode 2 L r ρ n)
    (hk : 0 < C.code.logicalDim) (hD : C.code.HasDistance d) :
    d ≤ 2 * ρ * (r + 1) * L := by
  simpa only [Nat.reduceSub, pow_one] using bravyi_terhal_distance_bound C hk hD

/-! ### 5. Hypercube correctability (stabilizer-code expansion for Bravyi–Poulin–Terhal 2010) -/

/-- The `D`-dimensional shifted hypercube of side length `ℓ` starting at `o` on `(Fin L)^D`. -/
@[expose] def toricBox {D L : ℕ} (o : Fin D → Fin L) (ℓ : ℕ) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun x => ∀ i : Fin D, ((x i).val + L - (o i).val) % L < ℓ

/-- Exterior 1D periodic `r`-boundary of `[0, m)` has cardinality at most `2 * r`. -/
theorem card_toric_extBd_1d_le {L : ℕ} (m r : ℕ) :
    (Finset.univ.filter fun b : Fin L =>
      ¬ b.val < m ∧ ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r).card ≤ 2 * r := by
  let S : Finset (Fin L) := Finset.univ.filter fun b : Fin L =>
    ¬ b.val < m ∧ ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r
  let R1 : Finset (Fin L) := Finset.univ.filter fun b : Fin L => m ≤ b.val ∧ b.val < m + r
  let R2 : Finset (Fin L) := Finset.univ.filter fun b : Fin L => L - r ≤ b.val ∧ b.val < L
  have hsub : S ⊆ R1 ∪ R2 := by
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨hnb, a, ham, hdist⟩
    have hlt : a.val ≤ b.val := by omega
    unfold toricCoordDist openCoordDist at hdist
    rw [ite_eq_left hlt] at hdist
    have hbL := b.isLt
    rcases min_le_iff.mp hdist with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hbL⟩)
  have h1 : R1.card ≤ r := by
    simpa only [Nat.add_sub_cancel_left] using card_interval_fin_le (L := L) m (m + r)
  have h2 : R2.card ≤ r := by
    have hle : R2.card ≤ L - (L - r) := card_interval_fin_le (L := L) (L - r) L
    omega
  calc S.card ≤ (R1 ∪ R2).card := Finset.card_le_card hsub
    _ ≤ R1.card + R2.card := Finset.card_union_le R1 R2
    _ ≤ 2 * r := by omega

/-- Closed 1D periodic `r`-neighborhood of `[0, m)` has cardinality at most `m + 2 * r`. -/
theorem card_toric_nbhd_1d_le {L : ℕ} (m r : ℕ) :
    (Finset.univ.filter fun b : Fin L =>
      ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r).card ≤ m + 2 * r := by
  let N : Finset (Fin L) := Finset.univ.filter fun b : Fin L =>
    ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r
  let I : Finset (Fin L) := Finset.univ.filter fun b : Fin L => 0 ≤ b.val ∧ b.val < m
  let E : Finset (Fin L) := Finset.univ.filter fun b : Fin L =>
    ¬ b.val < m ∧ ∃ a : Fin L, a.val < m ∧ toricCoordDist L a b ≤ r
  have hsub : N ⊆ I ∪ E := by
    intro b hb
    have hnb := (Finset.mem_filter.mp hb).2
    by_cases hm : b.val < m
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hm⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hnb⟩)
  have hI : I.card ≤ m := by
    simpa only [Nat.sub_zero] using card_interval_fin_le (L := L) 0 m
  have hE : E.card ≤ 2 * r := card_toric_extBd_1d_le m r
  calc N.card ≤ (I ∪ E).card := Finset.card_le_card hsub
    _ ≤ I.card + E.card := Finset.card_union_le I E
    _ ≤ m + 2 * r := by omega

/-- Generic slice-by-slice hypercube expansion on `(ℤ/Lℤ)^D`: any region predicate `P` holding on
`∅` and preserved under adding `S` whenever `S ∪ extBoundary(gens, M)` has cardinality `< d`
holds on the qubits inside every shifted hypercube `toricBox o ℓ` satisfying
`ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d`. -/
theorem pred_toricBox_of_local_expansion {D L r ρ n d : ℕ}
    {gens : Finset (PauliVec n)} {pos : Fin n → (Fin D → Fin L)}
    (hcap : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos q = x).card ≤ ρ)
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, toricLinfDist (pos u) (pos v) ≤ r)
    {P : Finset (Fin n) → Prop} (hEmpty : P ∅)
    (hExpand : ∀ M S : Finset (Fin n), P M →
      (S ∪ ((gens.filter fun g => ¬ Disjoint (pauliSupp g) M).biUnion pauliSupp \ M)).card < d →
      P (M ∪ S))
    (hDpos : 1 ≤ D) (o : Fin D → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d) :
    P (Finset.univ.filter fun q => pos q ∈ toricBox o ℓ) := by
  let oNeg : Fin D → Fin L := fun i =>
    ⟨(L - (o i).val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt (o i).isLt)⟩
  let pos' : Fin n → (Fin D → Fin L) := fun q i => toricShift (oNeg i) (pos q i)
  have hcap' : ∀ x : Fin D → Fin L, (Finset.univ.filter fun q => pos' q = x).card ≤ ρ :=
    site_cap_toricShift hcap oNeg
  have hloc' : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g,
      toricLinfDist (pos' u) (pos' v) ≤ r := fun g hg u hu v hv => by
    change toricLinfDist (fun i => toricShift (oNeg i) (pos u i))
      (fun i => toricShift (oNeg i) (pos v i)) ≤ r
    rw [toricLinfDist_shift]
    exact hloc g hg u hu v hv
  let qIn : Finset (Fin D → Fin L) → Finset (Fin n) := fun S =>
    Finset.univ.filter fun q => pos' q ∈ S
  let i0 : Fin D := ⟨0, by omega⟩
  let sliceBox : ℕ → Finset (Fin D → Fin L) := fun t =>
    Finset.univ.filter fun x => (x i0).val < t ∧ ∀ i : Fin D, i ≠ i0 → (x i).val < ℓ
  have hind : ∀ t : ℕ, t ≤ ℓ → P (qIn (sliceBox t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hempty : qIn (sliceBox 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2.1
        omega
      rw [hempty]
      exact hEmpty
    | succ t ih =>
      intro ht
      have hM : P (qIn (sliceBox t)) := ih (by omega)
      let St : Finset (Fin D → Fin L) :=
        Finset.univ.filter fun x => (x i0).val = t ∧ ∀ i : Fin D, i ≠ i0 → (x i).val < ℓ
      have hunion : qIn (sliceBox (t + 1)) = qIn (sliceBox t) ∪ qIn St := by
        ext q
        simp only [qIn, Finset.mem_union, sliceBox, St, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hlt, hrest⟩
          by_cases heq : (pos' q i0).val = t
          · exact Or.inr ⟨heq, hrest⟩
          · exact Or.inl ⟨by omega, hrest⟩
        · rintro (⟨hlt, hrest⟩ | ⟨heq, hrest⟩)
          · exact ⟨by omega, hrest⟩
          · exact ⟨by omega, hrest⟩
      rw [hunion]
      refine hExpand (qIn (sliceBox t)) (qIn St) hM ?_
      let M := qIn (sliceBox t)
      let Gin := gens.filter fun g => ¬ Disjoint (pauliSupp g) M
      let extBdSites : Finset (Fin D → Fin L) :=
        Finset.univ.filter fun y =>
          y ∉ sliceBox t ∧ ∃ x ∈ sliceBox t, toricLinfDist x y ≤ r
      have hsub_q : qIn St ∪ (Gin.biUnion pauliSupp \ M) ⊆ qIn (St ∪ extBdSites) := by
        intro q hq
        simp only [qIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rcases Finset.mem_union.mp hq with hSt | hbd
        · exact Or.inl (Finset.mem_filter.mp hSt).2
        · right
          rcases Finset.mem_sdiff.mp hbd with ⟨hgin, hnotM⟩
          rcases Finset.mem_biUnion.mp hgin with ⟨g, hg, hqg⟩
          rcases Finset.mem_filter.mp hg with ⟨hgG, hndisj⟩
          rw [Finset.not_disjoint_iff] at hndisj
          rcases hndisj with ⟨u, hug, huM⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            pos' u, (Finset.mem_filter.mp huM).2, hloc' g hgG u hug q hqg⟩
          intro hposM
          exact hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposM⟩)
      have hSt_card : St.card ≤ (ℓ + 2 * r) ^ (D - 1) := by
        let F : Fin D → Finset (Fin L) := fun i =>
          if i = i0 then Finset.univ.filter fun a => a.val = t
          else Finset.univ.filter fun a => 0 ≤ a.val ∧ a.val < ℓ
        have hsub : St ⊆ Finset.univ.filter fun x => ∀ i : Fin D, x i ∈ F i := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨h0, hrest⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          dsimp only [F]
          split_ifs with hi
          · subst hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hrest i hi⟩
        have hF0 : (F i0).card ≤ 1 := by
          dsimp only [F]; rw [ite_eq_left rfl]
          have heq : (Finset.univ.filter fun a : Fin L => a.val = t) =
              Finset.univ.filter fun a : Fin L => t ≤ a.val ∧ a.val < t + 1 := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq]
          simpa only [Nat.add_sub_cancel_left] using card_interval_fin_le (L := L) t (t + 1)
        have hFrest : ∀ i ∈ Finset.univ.erase i0, (F i).card ≤ ℓ + 2 * r := by
          intro i hi
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          dsimp only [F]; rw [ite_eq_right hne]
          have hle := card_interval_fin_le (L := L) 0 ℓ
          omega
        calc St.card ≤ ∏ i : Fin D, (F i).card :=
              (Finset.card_le_card hsub).trans (card_filter_coords_le F)
          _ = (F i0).card * ∏ i ∈ Finset.univ.erase i0, (F i).card :=
              (Finset.mul_prod_erase Finset.univ (fun i => (F i).card) (Finset.mem_univ i0)).symm
          _ ≤ 1 * ∏ _i ∈ Finset.univ.erase i0, (ℓ + 2 * r) :=
              Nat.mul_le_mul hF0 (Finset.prod_le_prod fun i hi => hFrest i hi)
          _ = (ℓ + 2 * r) ^ (D - 1) := by
              rw [one_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                Finset.card_univ, Fintype.card_fin]
      have hExt_card : extBdSites.card ≤ 2 * D * r * (ℓ + 2 * r) ^ (D - 1) := by
        let failAt : Fin D → Finset (Fin D → Fin L) := fun j =>
          Finset.univ.filter fun y =>
            (¬ (y j).val < (if j = i0 then t else ℓ) ∧
              ∃ a : Fin L, a.val < (if j = i0 then t else ℓ) ∧ toricCoordDist L a (y j) ≤ r) ∧
            ∀ i : Fin D, i ≠ j →
              ∃ a : Fin L, a.val < ℓ ∧ toricCoordDist L a (y i) ≤ r
        have hsub : extBdSites ⊆ Finset.univ.biUnion failAt := by
          intro y hy
          rcases (Finset.mem_filter.mp hy).2 with ⟨hnotM, x, hxM, hdist⟩
          have hxprop := (Finset.mem_filter.mp hxM).2
          have hdist' := (toricLinfDist_le_iff x y r).mp hdist
          have hexj : ∃ j : Fin D, ¬ (y j).val < (if j = i0 then t else ℓ) := by
            by_contra hall; push Not at hall; apply hnotM
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · simpa only [↓reduceIte] using hall i0
            · intro i hi; simpa only [ite_eq_right hi] using hall i
          rcases hexj with ⟨j, hnj⟩
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨hnj, x j, ?_, hdist' j⟩, fun i _ => ⟨x i, ?_, hdist' i⟩⟩⟩
          · split_ifs with hj
            · subst hj; exact hxprop.1
            · exact hxprop.2 j hj
          · by_cases hi : i = i0
            · subst hi; omega
            · exact hxprop.2 i hi
        have hfail_card : ∀ j : Fin D, (failAt j).card ≤ 2 * r * (ℓ + 2 * r) ^ (D - 1) := by
          intro j
          let mj : ℕ := if j = i0 then t else ℓ
          let F : Fin D → Finset (Fin L) := fun i =>
            if i = j then
              Finset.univ.filter fun b =>
                ¬ b.val < mj ∧ ∃ a : Fin L, a.val < mj ∧ toricCoordDist L a b ≤ r
            else
              Finset.univ.filter fun b => ∃ a : Fin L, a.val < ℓ ∧ toricCoordDist L a b ≤ r
          have hsub_j : failAt j ⊆ Finset.univ.filter fun y => ∀ i : Fin D, y i ∈ F i := by
            intro y hy
            rcases (Finset.mem_filter.mp hy).2 with ⟨hj, hrest⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
            dsimp only [F]
            split_ifs with hi
            · subst hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest i hi⟩
          have hFj : (F j).card ≤ 2 * r := by
            dsimp only [F]; rw [ite_eq_left rfl]; exact card_toric_extBd_1d_le mj r
          have hFrest : ∀ i ∈ Finset.univ.erase j, (F i).card ≤ ℓ + 2 * r := by
            intro i hi
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            dsimp only [F]; rw [ite_eq_right hne]; exact card_toric_nbhd_1d_le ℓ r
          calc (failAt j).card ≤ ∏ i : Fin D, (F i).card :=
                (Finset.card_le_card hsub_j).trans (card_filter_coords_le F)
            _ = (F j).card * ∏ i ∈ Finset.univ.erase j, (F i).card :=
                (Finset.mul_prod_erase Finset.univ (fun i => (F i).card) (Finset.mem_univ j)).symm
            _ ≤ (2 * r) * ∏ _i ∈ Finset.univ.erase j, (ℓ + 2 * r) :=
                Nat.mul_le_mul hFj (Finset.prod_le_prod fun i hi => hFrest i hi)
            _ = 2 * r * (ℓ + 2 * r) ^ (D - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_univ, Fintype.card_fin]
        calc extBdSites.card ≤ (Finset.univ.biUnion failAt).card := Finset.card_le_card hsub
          _ ≤ ∑ j : Fin D, (failAt j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin D, (2 * r * (ℓ + 2 * r) ^ (D - 1)) :=
              Finset.sum_le_sum fun j _ => hfail_card j
          _ = D * (2 * r * (ℓ + 2 * r) ^ (D - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = 2 * D * r * (ℓ + 2 * r) ^ (D - 1) := by ring
      have htot_sites : (St ∪ extBdSites).card ≤ (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) := by
        calc (St ∪ extBdSites).card ≤ St.card + extBdSites.card := Finset.card_union_le _ _
          _ ≤ (ℓ + 2 * r) ^ (D - 1) + 2 * D * r * (ℓ + 2 * r) ^ (D - 1) :=
              Nat.add_le_add hSt_card hExt_card
          _ = (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) := by ring
      calc (qIn St ∪ (Gin.biUnion pauliSupp \ M)).card
          ≤ (qIn (St ∪ extBdSites)).card := Finset.card_le_card hsub_q
        _ ≤ ρ * (St ∪ extBdSites).card := card_filter_pos_mem_le pos' hcap' _
        _ ≤ ρ * ((2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1)) := Nat.mul_le_mul_left ρ htot_sites
        _ = ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) := by ring
        _ < d := hsize
  have hcorr := hind ℓ le_rfl
  have hqeq : qIn (sliceBox ℓ) = Finset.univ.filter fun q => pos q ∈ toricBox o ℓ := by
    ext q
    simp only [qIn, sliceBox, toricBox, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : ∀ i : Fin D,
        (pos' q i).val = ((pos q i).val + L - (o i).val) % L := fun i => by
      have hpos := (pos q i).isLt; have ho := (o i).isLt
      change ((pos q i).val + (L - (o i).val) % L) % L = _
      by_cases ho0 : (o i).val = 0
      · rw [ho0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.sub_zero, Nat.add_mod_right]
      · have hltL : L - (o i).val < L := by omega
        rw [Nat.mod_eq_of_lt hltL]; congr 1; omega
    simp_rw [hmod]
    constructor
    · rintro ⟨h0, hrest⟩ i
      by_cases hi : i = i0
      · subst hi; exact h0
      · exact hrest i hi
    · intro hall; exact ⟨hall i0, fun i _ => hall i⟩
  rwa [hqeq] at hcorr

/-- **Hypercube Correctability Lemma** (stabilizer-code hypercube-correctability step derived by
iterating `isCorrectable_union_of_boundary_lt`, supporting [BravyiPoulinTerhal2010]):
for any `D ≥ 1`, any shifted hypercube `toricBox o ℓ` of side length `ℓ` on `(ℤ/Lℤ)^D` is
correctable whenever `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d`. -/
theorem isCorrectable_toricBox {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hD : C.code.HasDistance d)
    (hDpos : 1 ≤ D) (o : Fin D → Fin L) (ℓ : ℕ)
    (hsize : ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d) :
    C.code.IsCorrectable (C.qubitsIn (toricBox o ℓ)) :=
  pred_toricBox_of_local_expansion C.site_cap C.local_gens C.code.isCorrectable_empty
    (fun _ _ hM hbd => C.code.isCorrectable_union_of_boundary_lt C.span_gens hD hM hbd)
    hDpos o ℓ hsize

/-! ### 6. Bravyi–Poulin–Terhal (2010) rate–distance tradeoff -/

/-- Explicit polynomial constant for the Bravyi–Poulin–Terhal (2010) rate–distance tradeoff:
`bptConst D r ρ = (ρ * (2 * D * r + 1)) ^ 2 * (192 * D * (D - 1) * (r + 1) ^ 2) ^ (D - 1)`. -/
@[expose] def bptConst (D r ρ : ℕ) : ℕ :=
  (ρ * (2 * D * r + 1)) ^ 2 * (192 * D * (D - 1) * (r + 1) ^ 2) ^ (D - 1)

/-- Start index `u * P` of cell `u` in a `P`-scale torus partition of `[0, L)`. -/
@[expose] def toricCellStart (P u : ℕ) : ℕ := u * P

/-- End index of cell `u` in an `m`-cell `P`-scale partition of `[0, L)` (absorbing the tail into
the last cell). -/
@[expose] def toricCellEnd (L P m u : ℕ) : ℕ :=
  if u + 1 < m then (u + 1) * P else L

/-- Length and range bounds for each cell in a `P`-scale partition of `[0, L)`. -/
theorem toricCell_bounds {L P m u : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    (hu : u < m) :
    toricCellStart P u + P ≤ toricCellEnd L P m u ∧
    toricCellEnd L P m u ≤ toricCellStart P u + 2 * P - 1 ∧
    toricCellEnd L P m u ≤ L := by
  have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.div_pos hPL hPpos
  have hL1 : m * P ≤ L := by rw [hm]; exact Nat.div_mul_le_self L P
  have hL2 : L < (m + 1) * P := by
    rw [hm]
    have hlt := Nat.lt_div_mul_add (a := L) (b := P) (by omega)
    calc L < L / P * P + P := hlt
      _ = (L / P + 1) * P := by ring
  unfold toricCellStart toricCellEnd
  split_ifs with h
  · have h1 : (u + 1) * P = u * P + P := by ring
    have h2 : (u + 1) * P ≤ m * P := Nat.mul_le_mul_right P (by omega)
    omega
  · have hu_eq : u = m - 1 := by omega
    have h1 : m * P = (m - 1) * P + P := by
      have hm' : m = (m - 1) + 1 := by omega
      nth_rw 1 [hm']; rw [add_mul, one_mul]
    have h2 : (m + 1) * P = (m - 1) * P + 2 * P := by
      have hm' : m + 1 = (m - 1) + 2 := by omega
      nth_rw 1 [hm']; rw [add_mul]
    rw [hu_eq]
    omega

/-- Monotonicity between consecutive cells:
`u₁ < u₂ → toricCellEnd L P m u₁ ≤ toricCellStart P u₂`. -/
theorem toricCellEnd_le_start {L P m u₁ u₂ : ℕ} (hlt : u₁ < u₂) (hu₂ : u₂ < m) :
    toricCellEnd L P m u₁ ≤ toricCellStart P u₂ := by
  unfold toricCellEnd toricCellStart
  rw [ite_eq_left (by omega)]
  exact Nat.mul_le_mul_right P (by omega)

/-- Every coordinate `a : Fin L` falls in some cell `[toricCellStart P u, toricCellEnd L P m u)`. -/
theorem toricCell_cover {L P m : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P) (a : Fin L) :
    ∃ u : Fin m, toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val := by
  have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.div_pos hPL hPpos
  by_cases hlt : a.val / P < m
  · refine ⟨⟨a.val / P, hlt⟩, Nat.div_mul_le_self a.val P, ?_⟩
    unfold toricCellEnd
    split_ifs with h
    · have := Nat.lt_div_mul_add (a := a.val) (b := P) (by omega)
      calc a.val < a.val / P * P + P := this
        _ = (a.val / P + 1) * P := by ring
    · exact a.isLt
  · refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · have hge : m * P ≤ a.val :=
        (Nat.mul_le_mul_right P (by omega : m ≤ a.val / P)).trans (Nat.div_mul_le_self a.val P)
      unfold toricCellStart
      exact (Nat.mul_le_mul_right P (Nat.sub_le m 1)).trans hge
    · unfold toricCellEnd
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      change a.val < if (m - 1) + 1 < m then ((m - 1) + 1) * P else L
      rw [ite_eq_right hnot]
      exact a.isLt

/-- Any two distinct 1D cell cores separated by width `r + 1` walls lie at periodic distance
`> r`. -/
theorem toricCore1D_sep {L P m r : ℕ} (hm : m = L / P) (hPL : P ≤ L) (hPpos : 1 ≤ P)
    {u₁ u₂ : Fin m} (hne : u₁ ≠ u₂) {a b : Fin L}
    (ha : toricCellStart P u₁.val ≤ a.val ∧ a.val < toricCellEnd L P m u₁.val - (r + 1))
    (hb : toricCellStart P u₂.val ≤ b.val ∧ b.val < toricCellEnd L P m u₂.val - (r + 1)) :
    r < toricCoordDist L a b := by
  have hord : ∀ {v₁ v₂ : Fin m}, v₁.val < v₂.val →
      ∀ {x y : Fin L},
        toricCellStart P v₁.val ≤ x.val ∧ x.val < toricCellEnd L P m v₁.val - (r + 1) →
        toricCellStart P v₂.val ≤ y.val ∧ y.val < toricCellEnd L P m v₂.val - (r + 1) →
        r < toricCoordDist L x y := by
    intro v₁ v₂ hlt x y hx hy
    have h12 := toricCellEnd_le_start (L := L) (P := P) hlt v₂.isLt
    have hc2 := toricCell_bounds hm hPL hPpos v₂.isLt
    have hle : x.val ≤ y.val := by omega
    unfold toricCoordDist openCoordDist
    rw [ite_eq_left hle]
    omega
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact hord hlt ha hb
  · rw [toricCoordDist_comm]; exact hord hgt hb ha

/-- Maximal integer scale `P ≥ P0` satisfying `M * (4 * P) ^ e < d`. -/
theorem exists_max_scale_of_pow_lt {M d P0 e : ℕ} (hM : 0 < M) (he : 1 ≤ e)
    (h0 : M * (4 * P0) ^ e < d) :
    ∃ P : ℕ, P0 ≤ P ∧ M * (4 * P) ^ e < d ∧ d ≤ M * (4 * (P + 1)) ^ e := by
  have hupper : ∀ P : ℕ, d ≤ P → ¬ (M * (4 * P) ^ e < d) := fun P hP => by
    have h1 : P ≤ 4 * P := by omega
    have h2 : 4 * P ≤ (4 * P) ^ e := Nat.le_self_pow (by omega) (4 * P)
    have h3 : (4 * P) ^ e ≤ M * (4 * P) ^ e := Nat.le_mul_of_pos_left _ hM
    omega
  have hwf : ∀ m j : ℕ, d - (P0 + j) = m → M * (4 * (P0 + j)) ^ e < d →
      ∃ P : ℕ, P0 + j ≤ P ∧ M * (4 * P) ^ e < d ∧ d ≤ M * (4 * (P + 1)) ^ e := by
    intro m
    induction m with
    | zero => intro j hdiff hlt; exact absurd hlt (hupper (P0 + j) (by omega))
    | succ m ih =>
      intro j hdiff hlt
      by_cases hnext : M * (4 * (P0 + j + 1)) ^ e < d
      · rcases ih (j + 1) (by omega) (by rwa [show P0 + (j + 1) = P0 + j + 1 by omega]) with
          ⟨P, hP1, hP2, hP3⟩
        exact ⟨P, by omega, hP2, hP3⟩
      · exact ⟨P0 + j, le_rfl, hlt, by omega⟩
  rcases hwf (d - (P0 + 0)) 0 rfl (by simpa using h0) with ⟨P, hP1, hP2, hP3⟩
  exact ⟨P, by omega, hP2, hP3⟩

/-- Taking `m`-th roots converts a polynomial `ℕ` tradeoff `k ^ m * d ^ e ≤ M ^ e * C ^ m * n ^ m`
into the real-exponent bound `k * d ^ (e / m) ≤ M ^ (e / m) * C * n`. -/
theorem real_tradeoff_of_nat_pow {k d M C n m e : ℕ} (hm : 0 < m)
    (h : k ^ m * d ^ e ≤ M ^ e * C ^ m * n ^ m) :
    (k : ℝ) * (d : ℝ) ^ ((e : ℝ) / (m : ℝ)) ≤
      (M : ℝ) ^ ((e : ℝ) / (m : ℝ)) * (C : ℝ) * (n : ℝ) := by
  have hreal : ((k : ℝ) ^ m) * ((d : ℝ) ^ e) ≤ ((M : ℝ) ^ e) * ((C : ℝ) ^ m) * ((n : ℝ) ^ m) := by
    exact_mod_cast h
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hrpow := Real.rpow_le_rpow (by positivity) hreal (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  have hL : (((k : ℝ) ^ m) * ((d : ℝ) ^ e)) ^ (1 / (m : ℝ)) =
      (k : ℝ) * (d : ℝ) ^ ((e : ℝ) / (m : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (k : ℝ) m,
      ← Real.rpow_natCast (d : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_ne, Real.rpow_one, mul_one_div]
  have hR : (((M : ℝ) ^ e) * ((C : ℝ) ^ m) * ((n : ℝ) ^ m)) ^ (1 / (m : ℝ)) =
      (M : ℝ) ^ ((e : ℝ) / (m : ℝ)) * (C : ℝ) * (n : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (M : ℝ) e,
      ← Real.rpow_natCast (C : ℝ) m, ← Real.rpow_natCast (n : ℝ) m,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_ne, Real.rpow_one,
      Real.rpow_one, mul_one_div]
  rwa [hL, hR] at hrpow

private lemma bpt_fixed_scale_bound {D L r ρ n d P : ℕ}
    (C : LocalStabilizerCode D L r ρ n)
    (hD2 : 2 ≤ D) (hD : C.code.HasDistance d)
    (hP_lo : 3 * (r + 1) ≤ P) (hP_hi : P ≤ L)
    (hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d) :
    C.code.logicalDim * P ^ 2 ≤ 3 * D * (D - 1) * (r + 1) ^ 2 * n := by
  set w : ℕ := r + 1
  have hw : 1 ≤ w := by omega
  have hPpos : 1 ≤ P := by omega
  have hLpos : 1 ≤ L := by omega
  set m : ℕ := L / P
  have hm_pos : 1 ≤ m := Nat.div_pos hP_hi hPpos
  have hmP_le : m * P ≤ L := Nat.div_mul_le_self L P
  let wall1D : Fin m → Finset (Fin L) := fun u =>
    Finset.univ.filter fun a =>
      toricCellEnd L P m u.val - w ≤ a.val ∧ a.val < toricCellEnd L P m u.val
  let core1D : Fin m → Finset (Fin L) := fun u =>
    Finset.univ.filter fun a =>
      toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val - w
  let inner1D : Fin m → Finset (Fin L) := fun u =>
    Finset.univ.filter fun a =>
      toricCellStart P u.val + w ≤ a.val ∧ a.val < toricCellEnd L P m u.val - 2 * w
  -- Key 1D separation lemmas
  have hcell : ∀ u : Fin m,
      toricCellStart P u.val + P ≤ toricCellEnd L P m u.val ∧
      toricCellEnd L P m u.val ≤ toricCellStart P u.val + 2 * P - 1 ∧
      toricCellEnd L P m u.val ≤ L :=
    fun u => toricCell_bounds rfl hP_hi hPpos u.isLt
  have hend_le_start : ∀ {u₁ u₂ : Fin m}, u₁.val < u₂.val →
      toricCellEnd L P m u₁.val ≤ toricCellStart P u₂.val :=
    fun hlt => toricCellEnd_le_start hlt (by omega)
  have hcore_sep : ∀ {u₁ u₂ : Fin m}, u₁ ≠ u₂ →
      ∀ a ∈ core1D u₁, ∀ b ∈ core1D u₂, r < toricCoordDist L a b :=
    fun hne _ ha _ hb =>
      toricCore1D_sep rfl hP_hi hPpos hne (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hwall_sep : ∀ {u₁ u₂ : Fin m}, u₁ ≠ u₂ →
      ∀ a ∈ wall1D u₁, ∀ b ∈ wall1D u₂, r < toricCoordDist L a b := by
    have hord : ∀ {u₁ u₂ : Fin m}, u₁.val < u₂.val →
        ∀ a ∈ wall1D u₁, ∀ b ∈ wall1D u₂, r < toricCoordDist L a b := by
      intro u₁ u₂ hlt a ha b hb
      have haI := (Finset.mem_filter.mp ha).2
      have hbI := (Finset.mem_filter.mp hb).2
      have h12 := hend_le_start hlt
      have hc1 := hcell u₁
      have hc2 := hcell u₂
      have hle : a.val ≤ b.val := by omega
      unfold toricCoordDist openCoordDist
      rw [ite_eq_left hle]
      omega
    intro u₁ u₂ hne a ha b hb
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hord hlt a ha b hb
    · rw [toricCoordDist_comm]; exact hord hgt b hb a ha
  have hinner_sep : ∀ {u₁ u₂ : Fin m}, u₁ ≠ u₂ →
      ∀ a ∈ inner1D u₁, ∀ b ∈ inner1D u₂, r < toricCoordDist L a b := by
    intro u₁ u₂ hne a ha b hb
    have haC : a ∈ core1D u₁ := by
      have haI := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hbC : b ∈ core1D u₂ := by
      have hbI := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    exact hcore_sep hne a haC b hbC
  have hwall_inner_sep : ∀ (u₁ u₂ : Fin m),
      ∀ a ∈ wall1D u₁, ∀ b ∈ inner1D u₂, r < toricCoordDist L a b := by
    intro u₁ u₂ a ha b hb
    have haI := (Finset.mem_filter.mp ha).2
    have hbI := (Finset.mem_filter.mp hb).2
    have hc1 := hcell u₁
    have hc2 := hcell u₂
    by_cases hlt : u₁.val < u₂.val
    · have h12 := hend_le_start hlt
      have hab : a.val ≤ b.val := by omega
      unfold toricCoordDist openCoordDist
      rw [ite_eq_left hab]
      omega
    · by_cases hgt : u₂.val < u₁.val
      · have h21 := hend_le_start hgt
        have hba : b.val ≤ a.val := by omega
        rw [toricCoordDist_comm]
        unfold toricCoordDist openCoordDist
        rw [ite_eq_left hba]
        omega
      · have heq : u₁ = u₂ := Fin.ext (by omega)
        subst heq
        have hba : b.val ≤ a.val := by omega
        rw [toricCoordDist_comm]
        unfold toricCoordDist openCoordDist
        rw [ite_eq_left hba]
        omega
  -- Define A, B, C site sets on (Fin L)^D
  let cellA : (Fin D → Fin m) → Finset (Fin D → Fin L) := fun u =>
    Finset.univ.filter fun x => ∀ i : Fin D, x i ∈ core1D (u i)
  let cellB : (Fin D × (Fin D → Fin m)) → Finset (Fin D → Fin L) := fun p =>
    Finset.univ.filter fun x =>
      x p.fst ∈ wall1D (p.snd p.fst) ∧ ∀ i : Fin D, i ≠ p.fst → x i ∈ inner1D (p.snd i)
  let A_sites : Finset (Fin D → Fin L) := Finset.univ.biUnion cellA
  let B_sites : Finset (Fin D → Fin L) := Finset.univ.biUnion cellB
  let C_sites : Finset (Fin D → Fin L) := (A_sites ∪ B_sites)ᶜ
  -- Each cell fits inside a shifted `toricBox` of side `2 * P`
  have hcellA_sub_box : ∀ u : Fin D → Fin m, ∃ o : Fin D → Fin L, cellA u ⊆ toricBox o (2 * P) := by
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
  have hcellB_sub_box : ∀ p : Fin D × (Fin D → Fin m),
      ∃ o : Fin D → Fin L, cellB p ⊆ toricBox o (2 * P) := by
    intro ⟨k, u⟩
    refine ⟨fun i => ⟨toricCellStart P (u i).val, by have := hcell (u i); omega⟩, fun x hx => ?_⟩
    have hx' := (Finset.mem_filter.mp hx).2
    dsimp only at hx'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have hc := hcell (u i)
    have hxi_bounds : toricCellStart P (u i).val ≤ (x i).val ∧
        (x i).val < toricCellEnd L P m (u i).val := by
      by_cases hi : i = k
      · subst hi
        have hw' := (Finset.mem_filter.mp hx'.1).2
        omega
      · have hin' := (Finset.mem_filter.mp (hx'.2 i hi)).2
        omega
    change ((x i).val + L - toricCellStart P (u i).val) % L < 2 * P
    have heq : (x i).val + L - toricCellStart P (u i).val =
        ((x i).val - toricCellStart P (u i).val) + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Prove that for EVERY translation C_o = C.translate o, logicalDim ≤ (C_o.qubitsIn C_sites).card
  have hshift_bound : ∀ o : Fin D → Fin L,
      C.code.logicalDim ≤ ((C.translate o).qubitsIn C_sites).card := by
    intro o
    let Co := C.translate o
    have hA_corr : Co.code.IsCorrectable (Co.qubitsIn A_sites) := by
      have hbi : Co.qubitsIn A_sites = Finset.univ.biUnion fun u => Co.qubitsIn (cellA u) := by
        ext q
        simp only [LocalStabilizerCode.mem_qubitsIn, A_sites, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
      rw [hbi]
      refine Co.code.isCorrectable_biUnion_of_pairwise_decoupled Co.span_gens Finset.univ _
        (fun u _ => ?_)
        (fun u₁ _ u₂ _ hne => Co.isDecoupled_qubitsIn_of_dist_gt fun x hx y hy => ?_)
      · rcases hcellA_sub_box u with ⟨o', hsub⟩
        exact Co.code.isCorrectable_mono
          (fun q hq => (Co.mem_qubitsIn _ q).mpr (hsub ((Co.mem_qubitsIn _ q).mp hq)))
          (isCorrectable_toricBox Co hD (by omega) o' (2 * P) hbox)
      · have hex : ∃ i : Fin D, u₁ i ≠ u₂ i := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hex with ⟨i, hi⟩
        have hlt := hcore_sep hi (x i) ((Finset.mem_filter.mp hx).2 i)
          (y i) ((Finset.mem_filter.mp hy).2 i)
        exact lt_of_lt_of_le hlt
          (Finset.le_sup (f := fun j => toricCoordDist L (x j) (y j)) (Finset.mem_univ i))
    have hB_corr : Co.code.IsCorrectable (Co.qubitsIn B_sites) := by
      have hbi : Co.qubitsIn B_sites = Finset.univ.biUnion fun p => Co.qubitsIn (cellB p) := by
        ext q
        simp only [LocalStabilizerCode.mem_qubitsIn, B_sites, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
      rw [hbi]
      refine Co.code.isCorrectable_biUnion_of_pairwise_decoupled Co.span_gens Finset.univ _
        (fun p _ => ?_)
        (fun p₁ _ p₂ _ hne => Co.isDecoupled_qubitsIn_of_dist_gt fun x hx y hy => ?_)
      · rcases hcellB_sub_box p with ⟨o', hsub⟩
        exact Co.code.isCorrectable_mono
          (fun q hq => (Co.mem_qubitsIn _ q).mpr (hsub ((Co.mem_qubitsIn _ q).mp hq)))
          (isCorrectable_toricBox Co hD (by omega) o' (2 * P) hbox)
      · rcases p₁ with ⟨k₁, u₁⟩
        rcases p₂ with ⟨k₂, u₂⟩
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        by_cases hk : k₁ = k₂
        · subst hk
          have hu_ne : u₁ ≠ u₂ := fun h => hne (by rw [h])
          have hex : ∃ i : Fin D, u₁ i ≠ u₂ i := by
            by_contra hall; push Not at hall; exact hu_ne (funext hall)
          rcases hex with ⟨i, hi⟩
          have hlt : r < toricCoordDist L (x i) (y i) := by
            by_cases hik : i = k₁
            · subst hik; exact hwall_sep hi (x i) hx'.1 (y i) hy'.1
            · exact hinner_sep hi (x i) (hx'.2 i hik) (y i) (hy'.2 i hik)
          exact lt_of_lt_of_le hlt
            (Finset.le_sup (f := fun j => toricCoordDist L (x j) (y j)) (Finset.mem_univ i))
        · have hlt := hwall_inner_sep (u₁ k₁) (u₂ k₁) (x k₁) hx'.1 (y k₁) (hy'.2 k₁ hk)
          exact lt_of_lt_of_le hlt
            (Finset.le_sup (f := fun j => toricCoordDist L (x j) (y j)) (Finset.mem_univ k₁))
    have hcov : ∀ q : Fin n, q ∈ Co.qubitsIn A_sites ∨ q ∈ Co.qubitsIn B_sites ∨
        q ∈ Co.qubitsIn C_sites := by
      intro q
      simp only [LocalStabilizerCode.mem_qubitsIn, C_sites, Finset.mem_compl, Finset.mem_union]
      by_cases hA : Co.pos q ∈ A_sites
      · exact Or.inl hA
      · by_cases hB : Co.pos q ∈ B_sites
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr fun h => h.elim hA hB)
    exact Co.code.logicalDim_le_card_of_correctable_pair hA_corr hB_corr hcov
  -- Step 2: Shift-averaging over all o : Fin D → Fin L
  have havg : L ^ D * C.code.logicalDim ≤ n * C_sites.card := by
    have hsum_le : ∑ _o : Fin D → Fin L, C.code.logicalDim ≤
        ∑ o : Fin D → Fin L, ((C.translate o).qubitsIn C_sites).card :=
      Finset.sum_le_sum fun o _ => hshift_bound o
    have hLHS : ∑ _o : Fin D → Fin L, C.code.logicalDim = L ^ D * C.code.logicalDim := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul]
    have hRHS :
        ∑ o : Fin D → Fin L, ((C.translate o).qubitsIn C_sites).card = n * C_sites.card :=
      sum_card_filter_toricShift_eq C.pos C_sites
    rw [hLHS, hRHS] at hsum_le
    exact hsum_le
  -- Step 3: Upper bound C_sites.card ≤ 3 * D * (D - 1) * m^2 * w^2 * L^(D - 2)
  let wallAll : Finset (Fin L) := Finset.univ.biUnion wall1D
  let notInnerAll : Finset (Fin L) := (Finset.univ.biUnion inner1D)ᶜ
  have hwallAll_card : wallAll.card ≤ m * w := by
    calc wallAll.card ≤ ∑ u : Fin m, (wall1D u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin m, w := Finset.sum_le_sum fun u _ => by
          have hc := hcell u
          have hle : (wall1D u).card ≤
              toricCellEnd L P m u.val - (toricCellEnd L P m u.val - w) :=
            card_interval_fin_le (L := L) (toricCellEnd L P m u.val - w) (toricCellEnd L P m u.val)
          omega
      _ = m * w := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcell_cover : ∀ a : Fin L, ∃ u : Fin m,
      toricCellStart P u.val ≤ a.val ∧ a.val < toricCellEnd L P m u.val :=
    toricCell_cover rfl hP_hi hPpos
  have hnotInner_card : notInnerAll.card ≤ 3 * m * w := by
    let margin1D : Fin m → Finset (Fin L) := fun u =>
      (Finset.univ.filter fun a =>
        toricCellStart P u.val ≤ a.val ∧ a.val < toricCellStart P u.val + w) ∪
      (Finset.univ.filter fun a => toricCellEnd L P m u.val - 2 * w ≤ a.val ∧
        a.val < toricCellEnd L P m u.val)
    have hsub : notInnerAll ⊆ Finset.univ.biUnion margin1D := by
      intro a ha
      have hnot : ∀ u : Fin m, a ∉ inner1D u := fun u hu =>
        (Finset.mem_compl.mp ha) (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩)
      rcases hcell_cover a with ⟨u, hu1, hu2⟩
      have hnu := hnot u
      simp only [inner1D, Finset.mem_filter, Finset.mem_univ, true_and] at hnu
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
      by_cases hlow : a.val < toricCellStart P u.val + w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hlow⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hu2⟩)
    calc notInnerAll.card ≤ (Finset.univ.biUnion margin1D).card := Finset.card_le_card hsub
      _ ≤ ∑ u : Fin m, (margin1D u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin m, (3 * w) := Finset.sum_le_sum fun u _ => by
          have hc := hcell u
          have h1 := card_interval_fin_le (L := L) (toricCellStart P u.val)
            (toricCellStart P u.val + w)
          have h2 := card_interval_fin_le (L := L) (toricCellEnd L P m u.val - 2 * w)
            (toricCellEnd L P m u.val)
          have hu : (margin1D u).card ≤
              (Finset.univ.filter fun a : Fin L =>
                toricCellStart P u.val ≤ a.val ∧ a.val < toricCellStart P u.val + w).card +
              (Finset.univ.filter fun a : Fin L =>
                toricCellEnd L P m u.val - 2 * w ≤ a.val ∧
                  a.val < toricCellEnd L P m u.val).card :=
            Finset.card_union_le _ _
          omega
      _ = 3 * m * w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hC_sub : C_sites ⊆
      (Finset.univ.filter fun p : Fin D × Fin D => p.fst ≠ p.snd).biUnion fun p =>
        Finset.univ.filter fun x : Fin D → Fin L => x p.fst ∈ wallAll ∧ x p.snd ∈ notInnerAll := by
    intro x hx
    have hnotA : x ∉ A_sites := fun h => (Finset.mem_compl.mp hx) (Finset.mem_union_left _ h)
    have hnotB : x ∉ B_sites := fun h => (Finset.mem_compl.mp hx) (Finset.mem_union_right _ h)
    choose u hu1 hu2 using fun i => hcell_cover (x i)
    have hex_i : ∃ i : Fin D, x i ∈ wall1D (u i) := by
      by_contra hall
      push Not at hall
      apply hnotA
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => ?_⟩⟩
      have hnw := hall i
      simp only [wall1D, Finset.mem_filter, Finset.mem_univ, true_and] at hnw
      have h1i := hu1 i
      have h2i := hu2 i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1i, by omega⟩
    rcases hex_i with ⟨i, hiw⟩
    have hex_j : ∃ j : Fin D, j ≠ i ∧ x j ∈ notInnerAll := by
      by_contra hall
      push Not at hall
      apply hnotB
      have hinner_all : ∀ j : Fin D, j ≠ i → ∃ v : Fin m, x j ∈ inner1D v := by
        intro j hj
        have hnot := hall j hj
        rw [Finset.mem_compl, not_not, Finset.mem_biUnion] at hnot
        rcases hnot with ⟨v, _, hv⟩
        exact ⟨v, hv⟩
      choose v hv using hinner_all
      let u' : Fin D → Fin m := fun j => if hj : j = i then u i else v j hj
      refine Finset.mem_biUnion.mpr ⟨(i, u'), Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, fun j hj => ?_⟩⟩
      · simpa only [u', ↓reduceDIte] using hiw
      · simpa only [u', dite_eq_right hj] using hv j hj
    rcases hex_j with ⟨j, hji, hjn⟩
    refine Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨u i, Finset.mem_univ _, hiw⟩, hjn⟩⟩
  have hpairs_card : (Finset.univ.filter fun p : Fin D × Fin D => p.fst ≠ p.snd).card =
      D * (D - 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin D × Fin D))) (p := fun p => p.fst = p.snd)
    have hdiag : (Finset.univ.filter fun p : Fin D × Fin D => p.fst = p.snd).card = D := by
      have himg : (Finset.univ.filter fun p : Fin D × Fin D => p.fst = p.snd) =
          Finset.univ.image fun i : Fin D => (i, i) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨i, h1, h2⟩ => h1.symm.trans h2⟩
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have htot : (Finset.univ : Finset (Fin D × Fin D)).card = D * D := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [hdiag, htot] at hsplit
    have hmul : D + D * (D - 1) = D * D := by
      have hD' : (D - 1) + 1 = D := by omega
      calc D + D * (D - 1) = D * ((D - 1) + 1) := by ring
        _ = D * D := by rw [hD']
    change (Finset.univ.filter fun p : Fin D × Fin D => ¬ p.fst = p.snd).card = D * (D - 1)
    omega
  have hC_card : C_sites.card ≤ 3 * D * (D - 1) * (m * w) ^ 2 * L ^ (D - 2) := by
    calc C_sites.card
        ≤ ((Finset.univ.filter fun p : Fin D × Fin D => p.fst ≠ p.snd).biUnion fun p =>
            Finset.univ.filter fun x : Fin D → Fin L =>
              x p.fst ∈ wallAll ∧ x p.snd ∈ notInnerAll).card := Finset.card_le_card hC_sub
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.fst ≠ p.snd),
            (Finset.univ.filter fun x : Fin D → Fin L =>
              x p.fst ∈ wallAll ∧ x p.snd ∈ notInnerAll).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.fst ≠ p.snd),
            ((m * w) * (3 * m * w) * L ^ (D - 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hne : p.fst ≠ p.snd := (Finset.mem_filter.mp hp).2
          exact (card_filter_two_coords_le hne wallAll notInnerAll).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul hwallAll_card hnotInner_card))
      _ = D * (D - 1) * ((m * w) * (3 * m * w) * L ^ (D - 2)) := by
          rw [Finset.sum_const, hpairs_card, smul_eq_mul]
      _ = 3 * D * (D - 1) * (m * w) ^ 2 * L ^ (D - 2) := by ring
  have hC_P2 : C_sites.card * P ^ 2 ≤ 3 * D * (D - 1) * w ^ 2 * L ^ D := by
    have hLD : L ^ 2 * L ^ (D - 2) = L ^ D := by
      rw [← pow_add, show 2 + (D - 2) = D by omega]
    calc C_sites.card * P ^ 2
        ≤ 3 * D * (D - 1) * (m * w) ^ 2 * L ^ (D - 2) * P ^ 2 :=
            Nat.mul_le_mul_right _ hC_card
      _ = 3 * D * (D - 1) * w ^ 2 * ((m * P) ^ 2 * L ^ (D - 2)) := by ring
      _ ≤ 3 * D * (D - 1) * w ^ 2 * (L ^ 2 * L ^ (D - 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmP_le 2))
      _ = 3 * D * (D - 1) * w ^ 2 * L ^ D := by rw [hLD]
  have hmul : L ^ D * (C.code.logicalDim * P ^ 2) ≤
      L ^ D * (3 * D * (D - 1) * w ^ 2 * n) := by
    calc L ^ D * (C.code.logicalDim * P ^ 2)
        = (L ^ D * C.code.logicalDim) * P ^ 2 := by ring
      _ ≤ (n * C_sites.card) * P ^ 2 := Nat.mul_le_mul_right _ havg
      _ = n * (C_sites.card * P ^ 2) := by ring
      _ ≤ n * (3 * D * (D - 1) * w ^ 2 * L ^ D) := Nat.mul_le_mul_left n hC_P2
      _ = L ^ D * (3 * D * (D - 1) * w ^ 2 * n) := by ring
  have hLD_pos : 0 < L ^ D := pow_pos (by omega) D
  exact Nat.le_of_mul_le_mul_left hmul hLD_pos

/-- **Bravyi–Poulin–Terhal (2010) Rate–Distance Tradeoff (polynomial `ℕ` form)**
([BravyiPoulinTerhal2010], `D`-dimensional generalization of the main 2D theorem):
for every `D ≥ 2`, every `D`-dimensional `r`-local Pauli stabilizer code on `(ℤ/Lℤ)^D` (or
`[0, L)^D`) with at most `ρ` qubits per site and distance `d` satisfies
`k ^ (D - 1) * d ^ 2 ≤ bptConst D r ρ * n ^ (D - 1)`. -/
theorem bpt_rate_distance_tradeoff_nat {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    C.code.logicalDim ^ (D - 1) * d ^ 2 ≤ bptConst D r ρ * n ^ (D - 1) := by
  by_cases hk0 : C.code.logicalDim = 0
  · rw [hk0, zero_pow (by omega), zero_mul]
    exact Nat.zero_le _
  · have hk : 0 < C.code.logicalDim := Nat.pos_of_ne_zero hk0
    have hn_pos : 0 < n := lt_of_lt_of_le hk C.code.logicalDim_le
    have hρ_pos : 0 < ρ := by
      by_contra h0
      have hρ0 : ρ = 0 := by omega
      have hn0 := C.n_le_site_cap
      rw [hρ0, zero_mul] at hn0
      omega
    set w : ℕ := r + 1
    set M : ℕ := ρ * (2 * D * r + 1)
    have hM_pos : 0 < M := Nat.mul_pos hρ_pos (by omega)
    by_cases hsmall : d ≤ M * (12 * w) ^ (D - 1)
    · have hk_le : C.code.logicalDim ^ (D - 1) ≤ n ^ (D - 1) :=
        Nat.pow_le_pow_left C.code.logicalDim_le (D - 1)
      have hd2 : d ^ 2 ≤ M ^ 2 * (144 * w ^ 2) ^ (D - 1) := by
        calc d ^ 2 ≤ (M * (12 * w) ^ (D - 1)) ^ 2 := Nat.pow_le_pow_left hsmall 2
          _ = M ^ 2 * ((12 * w) ^ 2) ^ (D - 1) := by
              rw [mul_pow, ← pow_mul, mul_comm (D - 1) 2, pow_mul]
          _ = M ^ 2 * (144 * w ^ 2) ^ (D - 1) := by congr 2; ring
      have hc_le : 144 * w ^ 2 ≤ 192 * D * (D - 1) * w ^ 2 := by
        have hDprod : 2 ≤ D * (D - 1) := by
          have : 1 ≤ D - 1 := by omega
          calc 2 = 2 * 1 := (mul_one 2).symm
            _ ≤ D * (D - 1) := Nat.mul_le_mul hD2 this
        have h144 : 144 ≤ 192 * (D * (D - 1)) := by omega
        calc 144 * w ^ 2 ≤ (192 * (D * (D - 1))) * w ^ 2 := Nat.mul_le_mul_right _ h144
          _ = 192 * D * (D - 1) * w ^ 2 := by ring
      calc C.code.logicalDim ^ (D - 1) * d ^ 2
          ≤ n ^ (D - 1) * (M ^ 2 * (144 * w ^ 2) ^ (D - 1)) := Nat.mul_le_mul hk_le hd2
        _ ≤ n ^ (D - 1) * (M ^ 2 * (192 * D * (D - 1) * w ^ 2) ^ (D - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc_le _))
        _ = bptConst D r ρ * n ^ (D - 1) := by unfold bptConst; ring
    · push Not at hsmall
      -- Pick maximal P with M * (4 * P)^(D - 1) < d
      rcases exists_max_scale_of_pow_lt (P0 := 3 * w) hM_pos (by omega : 1 ≤ D - 1)
          (by simpa [show 4 * (3 * w) = 12 * w by ring] using hsmall) with
        ⟨P, hP_lo, hP_lt, hP_ge⟩
      have hP_le_L : P ≤ L := by
        by_contra hgt
        push Not at hgt
        have hBT := bravyi_terhal_distance_bound C hk hD
        have h4 : 4 ≤ 4 ^ (D - 1) := by
          have : 1 ≤ D - 1 := by omega
          calc 4 = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ (D - 1) := Nat.pow_le_pow_right (by omega) this
        have hM_ge : 2 * ρ * w ≤ M * 4 ^ (D - 1) := by
          have h1 : 2 * w ≤ (2 * D * r + 1) * 4 := by
            have hDr : 2 * r ≤ D * r := Nat.mul_le_mul_right r hD2
            have h2Dr : 2 * D * r = 2 * (D * r) := mul_assoc 2 D r
            omega
          calc 2 * ρ * w = ρ * (2 * w) := by ring
            _ ≤ ρ * ((2 * D * r + 1) * 4) := Nat.mul_le_mul_left ρ h1
            _ ≤ ρ * ((2 * D * r + 1) * 4 ^ (D - 1)) :=
                Nat.mul_le_mul_left ρ (Nat.mul_le_mul_left _ h4)
            _ = M * 4 ^ (D - 1) := by ring
        have hL_lt : 2 * ρ * w * L ^ (D - 1) < d := by
          calc 2 * ρ * w * L ^ (D - 1)
              ≤ (M * 4 ^ (D - 1)) * L ^ (D - 1) := Nat.mul_le_mul_right _ hM_ge
            _ = M * (4 * L) ^ (D - 1) := by rw [mul_pow, mul_assoc]
            _ ≤ M * (4 * P) ^ (D - 1) :=
                Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega) _)
            _ < d := hP_lt
        have hBT' : d ≤ 2 * ρ * w * L ^ (D - 1) := hBT
        omega
      have hbox : ρ * (2 * D * r + 1) * (2 * P + 2 * r) ^ (D - 1) < d := by
        have h2r : 2 * P + 2 * r ≤ 4 * P := by omega
        exact lt_of_le_of_lt
          (Nat.mul_le_mul_left M (Nat.pow_le_pow_left h2r (D - 1))) hP_lt
      have hkP2 := bpt_fixed_scale_bound C hD2 hD hP_lo hP_le_L hbox
      have hd_le : d ≤ M * (8 * P) ^ (D - 1) := by
        have h48 : 4 * (P + 1) ≤ 8 * P := by omega
        exact hP_ge.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left h48 (D - 1)))
      have hd2 : d ^ 2 ≤ M ^ 2 * 64 ^ (D - 1) * (P ^ 2) ^ (D - 1) := by
        calc d ^ 2 ≤ (M * (8 * P) ^ (D - 1)) ^ 2 := Nat.pow_le_pow_left hd_le 2
          _ = M ^ 2 * ((8 * P) ^ 2) ^ (D - 1) := by
              rw [mul_pow, ← pow_mul, mul_comm (D - 1) 2, pow_mul]
          _ = M ^ 2 * (64 * P ^ 2) ^ (D - 1) := by congr 2; ring
          _ = M ^ 2 * 64 ^ (D - 1) * (P ^ 2) ^ (D - 1) := by
              rw [mul_pow 64 (P ^ 2), mul_assoc]
      calc C.code.logicalDim ^ (D - 1) * d ^ 2
          ≤ C.code.logicalDim ^ (D - 1) * (M ^ 2 * 64 ^ (D - 1) * (P ^ 2) ^ (D - 1)) :=
              Nat.mul_le_mul_left _ hd2
        _ = M ^ 2 * 64 ^ (D - 1) * (C.code.logicalDim * P ^ 2) ^ (D - 1) := by
              rw [mul_pow]; ring
        _ ≤ M ^ 2 * 64 ^ (D - 1) * (3 * D * (D - 1) * w ^ 2 * n) ^ (D - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkP2 (D - 1))
        _ = M ^ 2 * (64 * (3 * D * (D - 1) * w ^ 2)) ^ (D - 1) * n ^ (D - 1) := by
              rw [mul_pow (3 * D * (D - 1) * w ^ 2) n, ← mul_assoc, mul_assoc (M ^ 2),
                ← mul_pow 64 (3 * D * (D - 1) * w ^ 2)]
        _ = bptConst D r ρ * n ^ (D - 1) := by
              unfold bptConst; congr 1; congr 2; ring

/-- **Bravyi–Poulin–Terhal 2D tradeoff** ([BravyiPoulinTerhal2010], main theorem):
every 2D `r`-local Pauli stabilizer code on `n` qubits with at most `ρ` qubits per site satisfies
`k * d ^ 2 ≤ bptConst 2 r ρ * n`. -/
theorem bpt_rate_distance_tradeoff_2d {L r ρ n d : ℕ}
    (C : LocalStabilizerCode 2 L r ρ n) (hD : C.code.HasDistance d) :
    C.code.logicalDim * d ^ 2 ≤ bptConst 2 r ρ * n := by
  simpa only [Nat.reduceSub, pow_one] using bpt_rate_distance_tradeoff_nat C le_rfl hD

/-- **Bravyi–Poulin–Terhal (2010) Rate–Distance Tradeoff (real-exponent form)**
([BravyiPoulinTerhal2010], `D`-dimensional generalization of the main 2D theorem):
for every `D ≥ 2`, `k * d ^ (2 / (D - 1)) ≤ C(D, r, ρ) * n` with explicit constant
`(ρ * (2 * D * r + 1)) ^ (2 / (D - 1)) * (192 * D * (D - 1) * (r + 1) ^ 2)`. -/
theorem bpt_rate_distance_tradeoff {D L r ρ n d : ℕ}
    (C : LocalStabilizerCode D L r ρ n) (hD2 : 2 ≤ D) (hD : C.code.HasDistance d) :
    (C.code.logicalDim : ℝ) * (d : ℝ) ^ ((2 : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤
      ((ρ * (2 * D * r + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / ((D - 1 : ℕ) : ℝ)) *
        ((192 * D * (D - 1) * (r + 1) ^ 2 : ℕ) : ℝ) * (n : ℝ) := by
  simpa only [Nat.cast_ofNat] using
    real_tradeoff_of_nat_pow (e := 2) (by omega : 0 < D - 1)
      (by simpa only [bptConst] using bpt_rate_distance_tradeoff_nat C hD2 hD)

end Cslib.Quantum
