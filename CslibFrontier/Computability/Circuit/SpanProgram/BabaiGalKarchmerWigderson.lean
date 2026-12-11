/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

/-!
# Gál Critical-Spread Rank, Self-Avoiding Families, MSP Dualization & `BGKW` Reed–Solomon Bounds

All-field monotone span-program theory over arbitrary fields `[Field F]` without intermediate real
or complex embeddings (Karchmer and Wigderson, 1993; Beimel, Gál, and Paterson, *Comput.
Complexity* 6:29–45, 1997; Fehr, 1998; Babai, Gál, and Wigderson, *Combinatorica* 19:301–319, 1999;
Gál, *Comput. Complexity* 10:277–296, 2001): Gál's critical-spread disjointness rank theorem,
unit-exact self-avoiding lower bounds over every field (including `ZMod 2`), row-dimension-exact
MSP dualization, superpolynomial `N ^ (Ω(log N / log log N))` Reed–Solomon bounds, and `O(m ^ 3)`
graphic-matroid connectedness span programs.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.familySpread`: Beimel–Gál–Paterson critical spread
  `S_x(T) = (⋃_{u : x u ∩ T ≠ ∅} x u) \ T`.
* `Cslib.Circuits.MonotoneSpanProgram.disjointnessMatrix`: set-disjointness obstruction matrix
  `D_{x, φ}(u, v) = [Disjoint (x u) (φ v)]`.
* `Cslib.Circuits.MonotoneSpanProgram.IsSelfAvoidingFamily`: coalition family with unique cores
  whose subset spreads avoid containing any family member.
* `Cslib.Circuits.MonotoneSpanProgram.mintermAccessFn`,
  `Cslib.Circuits.MonotoneSpanProgram.hittingAccessFn`: primal minterm and dual hitting-set
  monotone Boolean access predicates.
* `Cslib.Circuits.MonotoneSpanProgram.IsBipartiteShattering`,
  `Cslib.Circuits.MonotoneSpanProgram.neighborhoodMinterm`: bipartite `(k, t)`-shattering and
  Babai–Gál–Wigderson neighborhood minterms `Δ_G(A)`.
* `Cslib.Circuits.MonotoneSpanProgram.RSParty`,
  `Cslib.Circuits.MonotoneSpanProgram.rsShatteringGraph`,
  `Cslib.Circuits.MonotoneSpanProgram.rsNeighborhoodFn`,
  `Cslib.Circuits.MonotoneSpanProgram.rsMinPrime`: explicit Reed–Solomon bipartite shattering graph
  over `ZMod p`, its induced monotone function, and the least prime above `k ^ 3`.
* `Cslib.Circuits.MonotoneSpanProgram.CompleteGraphEdge`,
  `Cslib.Circuits.MonotoneSpanProgram.IsConnectedEdgeSet`: off-diagonal `Sym2 (Fin m)` edges of
  `K_m` and global undirected vertex reachability from vertex `0`.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.rank_disjointnessMatrix_le_size`: Gál's critical-spread
  disjointness matrix rank bound over every field `F`.
* `Cslib.Circuits.MonotoneSpanProgram.card_le_size_of_isSelfAvoidingFamily`,
  `Cslib.Circuits.MonotoneSpanProgram.card_le_size_of_computes_mintermAccessFn`: unit-exact
  all-field lower bound `|U| ≤ P.size` for self-avoiding coalition families.
* `Cslib.Circuits.MonotoneSpanProgram.exists_dual_monotoneSpanProgram`: row-dimension-preserving
  dualization of monotone span programs over any field.
* `Cslib.Circuits.MonotoneSpanProgram.card_le_size_of_computes_hittingAccessFn`: all-field dual
  hitting-set lower bound for self-avoiding families.
* `Cslib.Circuits.MonotoneSpanProgram.choose_le_size_of_isBipartiteShattering`: BGKW
  shattering-to-MSP `(Fintype.card L).choose k ≤ P.size` lower bound for primal and dual functions.
* `Cslib.Circuits.MonotoneSpanProgram.rsShatteringGraph_and_msp_lowerBound`,
  `Cslib.Circuits.MonotoneSpanProgram.forall_pow_lt_size_rsNeighborhoodFn`: Reed–Solomon `(k, k)`
  shattering for prime `p > k ^ 3` and field-uniform superpolynomial `N ^ d < P.size` bounds.
* `Cslib.Circuits.MonotoneSpanProgram.exists_linearMatroid_monotoneSpanProgram`: exact
  `r * |Party|` monotone span program recognizing full-column-span subsets of an `r × |Party|`
  matrix.
* `Cslib.Circuits.MonotoneSpanProgram.exists_graphConnected_msp_and_exp_minterms`: all-field
  `(m - 1) * m.choose 2` MSP for global connectedness of `K_m` alongside `2 ^ (m - 2)` minimal
  connected spanning trees.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Circuits.MonotoneSpanProgram

open Finset
open scoped BigOperators Matrix

/-- **Beimel–Gál–Paterson (1997) spread** `S_x(T) = (⋃_{u : x u ∩ T ≠ ∅} x u) \ T`. -/
@[expose] def familySpread {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x : U → Finset Party) (T : Finset Party) : Finset Party :=
  (univ.biUnion fun u : U => if Disjoint (x u) T then ∅ else x u) \ T

/-- Set-disjointness obstruction matrix `D_{x, φ}(u, v) = [Disjoint (x u) (φ v)]` over `F`. -/
@[expose] def disjointnessMatrix (F : Type*) {Party U V : Type*} [Zero F] [One F]
    [DecidableEq Party] (x : U → Finset Party) (φ : V → Finset Party) : Matrix U V F :=
  Matrix.of fun u v => if Disjoint (x u) (φ v) then 1 else 0

private theorem exists_extended_vecMul {F Party : Type*} [Field F] [Fintype Party]
    (P : MonotoneSpanProgram F Party) {s : Finset Party} (hs : P.Accepts s) :
    ∃ w : (i : Party) → Fin (P.rowDim i) → F,
      (∀ i ∉ s, w i = 0) ∧ ∑ i : Party, Matrix.vecMul (w i) (P.matrix i) = P.target := by
  classical
  obtain ⟨w₀, hw₀⟩ := (P.accepts_iff_exists_vecMul s).mp hs
  let w (i : Party) : Fin (P.rowDim i) → F := if hi : i ∈ s then w₀ ⟨i, hi⟩ else 0
  refine ⟨w, fun i hi => by simp only [w, hi, ↓reduceDIte], ?_⟩
  rw [← hw₀]
  have hattach : (∑ i : s, Matrix.vecMul (w₀ i) (P.matrix i.val)) =
      ∑ i ∈ s, Matrix.vecMul (w i) (P.matrix i) := by
    rw [← Finset.sum_attach s (fun i => Matrix.vecMul (w i) (P.matrix i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, i.property, ↓reduceDIte]
  rw [hattach]
  refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
  simp only [w, hi, ↓reduceDIte, Matrix.zero_vecMul]

/-- **Gál's (2001, Theorem 3.1) critical-spread disjointness rank bound** over every field `F`. -/
theorem rank_disjointnessMatrix_le_size {F Party U V : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U] [Finite V]
    (P : MonotoneSpanProgram F Party) (x : U → Finset Party)
    (y φ : V → Finset Party) (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (hspread : ∀ v, familySpread x (φ v) ⊆ y v) :
    (disjointnessMatrix F x φ).rank ≤ P.size := by
  classical
  let Idx := Σ i : Party, Fin (P.rowDim i)
  choose w hw_out hw_sum using fun u => exists_extended_vecMul P (hx u)
  choose z hz0 hz_null using fun v => P.exists_nullVector_of_not_accepts (hy v)
  let leftMat : Matrix U Idx F := Matrix.of fun u p => w u p.1 p.2
  let rightMat : Matrix Idx V F := Matrix.of fun p v =>
    if p.1 ∈ φ v then 0 else Matrix.mulVec (P.matrix p.1) (z v) p.2
  have hfac : disjointnessMatrix F x φ = leftMat * rightMat := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [disjointnessMatrix, leftMat, rightMat, Matrix.of_apply]
    by_cases hdisj : Disjoint (x u) (φ v)
    · simp only [hdisj, ↓reduceIte]
      have hterm : ∀ i : Party,
          (∑ r : Fin (P.rowDim i), w u i r *
            (if i ∈ φ v then 0 else Matrix.mulVec (P.matrix i) (z v) r)) =
            dotProduct (Matrix.vecMul (w u i) (P.matrix i)) (z v) := by
        intro i
        by_cases hi : i ∈ x u
        · have hiφ : i ∉ φ v := Finset.disjoint_left.mp hdisj hi
          simp only [hiφ, ↓reduceIte]
          change dotProduct (w u i) (Matrix.mulVec (P.matrix i) (z v)) = _
          rw [Matrix.dotProduct_mulVec]
        · rw [hw_out u i hi]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Matrix.zero_vecMul,
            zero_dotProduct]
      simp_rw [hterm, ← sum_dotProduct, hw_sum u, target, single_one_dotProduct, hz0 v]
    · simp only [hdisj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hi : i ∈ x u
      · by_cases hiφ : i ∈ φ v
        · simp only [hiφ, ↓reduceIte, mul_zero]
        · have hmem_spread : i ∈ familySpread x (φ v) := by
            rw [familySpread, Finset.mem_sdiff, Finset.mem_biUnion]
            refine ⟨⟨u, Finset.mem_univ u, ?_⟩, hiφ⟩
            simp only [hdisj, ↓reduceIte, hi]
          have hzero := hz_null v i (hspread v hmem_spread)
          simp only [hiφ, ↓reduceIte, hzero, Pi.zero_apply, mul_zero]
      · rw [hw_out u i hi]
        simp only [Pi.zero_apply, zero_mul]
  rw [hfac]
  calc (leftMat * rightMat).rank
      ≤ leftMat.rank := leftMat.rank_mul_le_left rightMat
    _ ≤ Fintype.card Idx := leftMat.rank_le_card_width
    _ = P.size := by simp only [Idx, Fintype.card_sigma, Fintype.card_fin, size]

private theorem sum_neg_one_pow_card_powerset {α F : Type*} [DecidableEq α] [Ring F]
    (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : F) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := (Finset.insert_nonempty a s).ne_empty
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_iff_ne.mpr fun x hx y hy hxy => by
        rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hx (hxy ▸ Finset.mem_insert_self a z)))]
    rw [Finset.sum_image fun x hx y hy hxy => by
      have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      have hy' : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
      simpa only [Finset.erase_insert hx', Finset.erase_insert hy'] using
        congrArg (fun t => t.erase a) hxy]
    have hneg : ∑ x ∈ s.powerset, (-1 : F) ^ (insert a x).card =
        -(∑ x ∈ s.powerset, (-1 : F) ^ x.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      rw [Finset.card_insert_of_notMem hx', pow_succ, mul_neg_one]
    rw [hneg, add_neg_cancel]

/-- **Self-avoiding coalition family** with core assignment `core` (Beimel–Gál–Paterson, 1997). -/
structure IsSelfAvoidingFamily {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x core : U → Finset Party) : Prop where
  /-- Every core lies in its member set. -/
  core_subset : ∀ u, core u ⊆ x u
  /-- Every core uniquely identifies its member set. -/
  core_unique : ∀ u u', core u ⊆ x u' → u' = u
  /-- Every spread of a core subset avoids containing any family member. -/
  spread_avoids : ∀ u, ∀ T ⊆ core u, ∀ w, ¬ (x w ⊆ familySpread x T)

/-- **All-field unit-exact self-avoiding family lower bound** (including `ZMod 2`). -/
theorem card_le_size_of_isSelfAvoidingFamily {F Party U : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U]
    (P : MonotoneSpanProgram F Party) {x core : U → Finset Party}
    (hsa : IsSelfAvoidingFamily x core)
    (hacc : ∀ u, P.Accepts (x u))
    (hrej : ∀ u, ∀ T ⊆ core u, ¬ P.Accepts (familySpread x T)) :
    Fintype.card U ≤ P.size := by
  classical
  let V := Σ u : U, {T : Finset Party // T ∈ (core u).powerset}
  let φ : V → Finset Party := fun v => v.2.val
  let y : V → Finset Party := fun v => familySpread x v.2.val
  let invMat : Matrix V U F :=
    Matrix.of fun v a => if v.1 = a then (-1 : F) ^ v.2.val.card else 0
  have hmul : disjointnessMatrix F x φ * invMat = (1 : Matrix U U F) := by
    ext u a
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
    simp only [disjointnessMatrix, invMat, Matrix.of_apply]
    rw [Finset.sum_eq_single a (fun w _ hwa =>
        Finset.sum_eq_zero fun T _ => by simp only [hwa, ↓reduceIte, mul_zero])
      (fun ha => absurd (Finset.mem_univ a) ha)]
    simp only [↓reduceIte]
    have hsub_sum :
        (∑ T : {T : Finset Party // T ∈ (core a).powerset},
          (if Disjoint (x u) (φ ⟨a, T⟩) then (1 : F) else 0) * (-1 : F) ^ T.val.card) =
        ∑ T ∈ (core a \ x u).powerset, (-1 : F) ^ T.card := by
      have h1 :
          (∑ T : {T : Finset Party // T ∈ (core a).powerset},
            (if Disjoint (x u) (φ ⟨a, T⟩) then (1 : F) else 0) * (-1 : F) ^ T.val.card) =
          ∑ T ∈ (core a).powerset,
            if Disjoint (x u) T then (-1 : F) ^ T.card else 0 := by
        rw [← Finset.sum_attach (core a).powerset
          (fun T => if Disjoint (x u) T then (-1 : F) ^ T.card else 0)]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hd : Disjoint (x u) T.val <;> simp only [φ, hd, ↓reduceIte, one_mul, zero_mul]
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, disjoint_comm]
    rw [hsub_sum, sum_neg_one_pow_card_powerset]
    simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases hua : u = a
    · subst hua
      simp only [hsa.core_subset u, ↓reduceIte]
    · have hnot : ¬ core a ⊆ x u := fun hsub => hua (hsa.core_unique a u hsub)
      simp only [hnot, hua, ↓reduceIte]
  have hrank_one : Fintype.card U ≤ (disjointnessMatrix F x φ).rank := by
    calc Fintype.card U
        = (1 : Matrix U U F).rank := Matrix.rank_one.symm
      _ = (disjointnessMatrix F x φ * invMat).rank := by rw [hmul]
      _ ≤ (disjointnessMatrix F x φ).rank := (disjointnessMatrix F x φ).rank_mul_le_left invMat
  exact hrank_one.trans (rank_disjointnessMatrix_le_size P x y φ hacc
    (fun v => hrej v.1 v.2.val (Finset.mem_powerset.mp v.2.property)) (fun _ => Subset.rfl))

/-- Canonical monotone access predicate accepting `s` iff `∃ u, x u ⊆ s`. -/
@[expose] def mintermAccessFn {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x : U → Finset Party) (s : Finset Party) : Bool :=
  decide (∃ u : U, x u ⊆ s)

/-- Every monotone span program over any field `F` computing `mintermAccessFn x` for a
self-avoiding family has size `≥ Fintype.card U`. -/
theorem card_le_size_of_computes_mintermAccessFn {F Party U : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U]
    (P : MonotoneSpanProgram F Party) {x core : U → Finset Party}
    (hsa : IsSelfAvoidingFamily x core)
    (hcomp : ∀ s : Finset Party, P.Accepts s ↔ mintermAccessFn x s = true) :
    Fintype.card U ≤ P.size := by
  refine card_le_size_of_isSelfAvoidingFamily P hsa (fun u => ?_) (fun u T hT hacc => ?_)
  · exact (hcomp (x u)).mpr (decide_eq_true ⟨u, Subset.rfl⟩)
  · rcases of_decide_eq_true ((hcomp (familySpread x T)).mp hacc) with ⟨w, hw⟩
    exact hsa.spread_avoids u T hT w hw

/-- **Exact monotone span-program dualization** (Karchmer and Wigderson, 1993; Fehr, 1998):
preserves `rowDim` and `size` while computing `s ↦ ¬ P.Accepts (univ \ s)`. -/
theorem exists_dual_monotoneSpanProgram {F Party : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] (P : MonotoneSpanProgram F Party)
    (huniv : P.Accepts univ) :
    ∃ P_dual : MonotoneSpanProgram F Party,
      P_dual.rowDim = P.rowDim ∧ P_dual.size = P.size ∧
        ∀ s : Finset Party, P_dual.Accepts s ↔ ¬ P.Accepts (univ \ s) := by
  classical
  let Acc := {a : Finset Party // P.Accepts a}
  let aUniv : Acc := ⟨univ, huniv⟩
  let eAcc : Acc ≃ Fin (Fintype.card Acc) := Fintype.equivFin Acc
  choose wExt hw_out hw_sum using fun a : Acc => exists_extended_vecMul P a.property
  let P_dual : MonotoneSpanProgram F Party :=
    { tailDim := Fintype.card Acc
      rowDim := P.rowDim
      matrix := fun i => Matrix.of fun r =>
        Fin.cases (wExt aUniv i r) (fun k => wExt (eAcc.symm k) i r - wExt aUniv i r) }
  refine ⟨P_dual, rfl, rfl, fun s => ⟨fun hs hcompl => ?_, fun hnot => ?_⟩⟩
  · let aCompl : Acc := ⟨univ \ s, hcompl⟩
    let kCompl : Fin (Fintype.card Acc) := eAcc aCompl
    let z : Fin (Fintype.card Acc + 1) → F := Pi.single 0 1 + Pi.single kCompl.succ 1
    have hz0 : z 0 = 1 := by
      simp only [z, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.succ_ne_zero kCompl).symm, add_zero]
    refine P_dual.not_accepts_of_exists_nullVector z hz0 (fun i hi => ?_) hs
    ext r
    have hnotMem : i ∉ aCompl.val := by
      simp only [aCompl, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact hi
    have hw_zero : wExt aCompl i r = 0 := by rw [hw_out aCompl i hnotMem, Pi.zero_apply]
    have hmul : Matrix.mulVec (P_dual.matrix i) z r =
        P_dual.matrix i r 0 + P_dual.matrix i r kCompl.succ := by
      simp only [z, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hmul, Pi.zero_apply]
    change wExt aUniv i r + (wExt (eAcc.symm (eAcc aCompl)) i r - wExt aUniv i r) = 0
    rw [Equiv.symm_apply_apply, hw_zero, zero_sub, add_neg_cancel]
  · obtain ⟨v, hv0, hv_null⟩ := P.exists_nullVector_of_not_accepts hnot
    have hpair : ∀ a : Acc,
        ∑ i : s, dotProduct (Matrix.mulVec (P.matrix i.val) v) (wExt a i.val) = 1 := by
      intro a
      have hfull : (∑ i : s, dotProduct (Matrix.mulVec (P.matrix i.val) v) (wExt a i.val)) =
          ∑ i : Party, dotProduct (Matrix.mulVec (P.matrix i) v) (wExt a i) := by
        change (∑ i ∈ s.attach,
            dotProduct (Matrix.mulVec (P.matrix i.val) v) (wExt a i.val)) = _
        rw [Finset.sum_attach s (fun i => dotProduct (Matrix.mulVec (P.matrix i) v) (wExt a i))]
        refine Finset.sum_subset (Finset.subset_univ s) fun i _ his => ?_
        have his' : i ∈ univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, his⟩
        rw [hv_null i his', zero_dotProduct]
      have hcomm : ∀ i : Party, dotProduct (Matrix.mulVec (P.matrix i) v) (wExt a i) =
          dotProduct (Matrix.vecMul (wExt a i) (P.matrix i)) v := by
        intro i
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
      simp_rw [hfull, hcomm, ← sum_dotProduct, hw_sum a, target, single_one_dotProduct, hv0]
    rw [P_dual.accepts_iff_exists_vecMul]
    refine ⟨fun i => Matrix.mulVec (P.matrix i.val) v, ?_⟩
    ext j
    rw [Finset.sum_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [P_dual, target, Pi.single_eq_same, Matrix.vecMul, Matrix.of_apply]
      simpa only [dotProduct, Fin.cases_zero] using hpair aUniv
    · simp only [P_dual, target, Pi.single_eq_of_ne (Fin.succ_ne_zero k), Matrix.vecMul,
        Matrix.of_apply]
      have hsub : (∑ i : s, dotProduct (Matrix.mulVec (P.matrix i.val) v)
            (fun r => Fin.cases (wExt aUniv i.val r)
              (fun k' => wExt (eAcc.symm k') i.val r - wExt aUniv i.val r) k.succ)) =
          (∑ i : s, dotProduct (Matrix.mulVec (P.matrix i.val) v) (wExt (eAcc.symm k) i.val)) -
          (∑ i : s, dotProduct (Matrix.mulVec (P.matrix i.val) v) (wExt aUniv i.val)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.cases_succ]
        exact dotProduct_sub (Matrix.mulVec (P.matrix i.val) v)
          (wExt (eAcc.symm k) i.val) (wExt aUniv i.val)
      rw [hsub, hpair (eAcc.symm k), hpair aUniv, sub_self]

/-- Dual hitting-set (maxterm) monotone access predicate `s ↦ ∀ u, ¬ Disjoint s (x u)`. -/
@[expose] def hittingAccessFn {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x : U → Finset Party) (s : Finset Party) : Bool :=
  decide (∀ u : U, ¬ Disjoint s (x u))

/-- **All-field dual self-avoiding hitting-set lower bound** via MSP dualization. -/
theorem card_le_size_of_computes_hittingAccessFn {F Party U : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U]
    (P : MonotoneSpanProgram F Party) {x core : U → Finset Party}
    (hsa : IsSelfAvoidingFamily x core)
    (hcomp : ∀ s : Finset Party, P.Accepts s ↔ hittingAccessFn x s = true) :
    Fintype.card U ≤ P.size := by
  have huniv : P.Accepts univ := by
    refine (hcomp univ).mpr (decide_eq_true fun u => ?_)
    have hne : (x u).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsub : x u ⊆ familySpread x ∅ := by
        rw [hemp]
        exact Finset.empty_subset _
      exact hsa.spread_avoids u ∅ (Finset.empty_subset _) u hsub
    rcases hne with ⟨p, hp⟩
    exact Finset.not_disjoint_iff.mpr ⟨p, Finset.mem_univ p, hp⟩
  obtain ⟨P_dual, _, hsize, hdual⟩ := exists_dual_monotoneSpanProgram P huniv
  rw [← hsize]
  refine card_le_size_of_computes_mintermAccessFn P_dual hsa fun s => ?_
  rw [hdual s, hcomp (univ \ s), hittingAccessFn, mintermAccessFn, decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · intro hnot
    rcases Classical.not_forall.mp hnot with ⟨u, hu⟩
    refine ⟨u, fun p hp => ?_⟩
    by_contra hps
    exact (not_not.mp hu |> Finset.disjoint_left.mp) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hps⟩)
      hp
  · rintro ⟨u, hu⟩ hall
    refine hall u (Finset.disjoint_left.mpr fun p hps hpx => ?_)
    exact (Finset.mem_sdiff.mp hps).2 (hu hpx)

/-- Bipartite `(k, t)`-shattering: separates every `k`-set from every disjoint `≤ t`-set. -/
@[expose] def IsBipartiteShattering {L R : Type*}
    (G : L → R → Bool) (k t : ℕ) : Prop :=
  ∀ B T : Finset L, B.card = k → T.Nonempty → T.card ≤ t → Disjoint B T →
    ∃ r : R, (∀ b ∈ B, G b r = true) ∧ (∀ a ∈ T, G a r = false)

/-- **BGKW neighborhood minterm** `Δ_G(A) = inl(A) ∪ inr(Γ_G(A)) ⊆ L ⊕ R` (Babai–Gál–Wigderson). -/
@[expose] def neighborhoodMinterm {L R : Type*} [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : L → R → Bool) (A : Finset L) : Finset (L ⊕ R) :=
  A.map Function.Embedding.inl ∪
    (univ.filter fun r : R => ∀ a ∈ A, G a r = true).map Function.Embedding.inr

private theorem card_kSubset {L : Type*} [Fintype L] (k : ℕ) :
    Fintype.card {S : Finset L // S.card = k} = (Fintype.card L).choose k := by
  classical
  have heq : {S : Finset L // S.card = k} ≃
      {S : Finset L // S ∈ (univ : Finset L).powersetCard k} :=
    Equiv.subtypeEquivRight fun S => by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

private theorem isSelfAvoidingFamily_neighborhoodMinterm {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : L → R → Bool} {k : ℕ} (hk : 1 ≤ k)
    (hshat : IsBipartiteShattering G k k) :
    IsSelfAvoidingFamily
      (fun A : {S : Finset L // S.card = k} => neighborhoodMinterm G A.val)
      (fun A : {S : Finset L // S.card = k} => A.val.map Function.Embedding.inl) where
  core_subset _ := Finset.subset_union_left
  core_unique A A' hsub := by
    apply Subtype.ext
    refine (Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [A.property, A'.property])).symm
    have hinl : (Sum.inl a : L ⊕ R) ∈ neighborhoodMinterm G A'.val :=
      hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
    simp only [neighborhoodMinterm, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, or_false] at hinl
    exact hinl
  spread_avoids A T hT B hB := by
    let T₀ : Finset L := univ.filter fun a : L => (Sum.inl a : L ⊕ R) ∈ T
    have hT_eq : T = T₀.map Function.Embedding.inl := by
      ext p
      rcases p with a | r
      · simp only [T₀, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
          exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and]
      · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
          exists_false, iff_false]
        intro hr
        rcases Finset.mem_map.mp (hT hr) with ⟨a, _, hEq⟩
        rw [Function.Embedding.inl_apply] at hEq
        exact nomatch hEq
    have hT₀_sub : T₀ ⊆ A.val := by
      intro a ha
      have hinl : (Sum.inl a : L ⊕ R) ∈ A.val.map Function.Embedding.inl :=
        hT ((Finset.mem_filter.mp ha).2)
      simpa only [Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
        exists_eq_right] using hinl
    by_cases hT₀_emp : T₀ = ∅
    · have hT_emp : T = ∅ := by simp only [hT_eq, hT₀_emp, Finset.map_empty]
      have hspread_emp :
          familySpread (fun C : {S : Finset L // S.card = k} => neighborhoodMinterm G C.val) T =
            ∅ := by
        ext p
        simp only [hT_emp, familySpread, Finset.disjoint_empty_right, ↓reduceIte,
          Finset.mem_sdiff, Finset.mem_biUnion, Finset.notMem_empty, and_false, exists_false,
          false_and]
      rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (B.property ▸ hk)) with ⟨b, hb⟩
      have hmem : (Sum.inl b : L ⊕ R) ∈ neighborhoodMinterm G B.val :=
        Finset.subset_union_left (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      exact Finset.notMem_empty _ (hspread_emp ▸ hB hmem)
    · have hT₀_ne : T₀.Nonempty := Finset.ne_empty_iff_nonempty.mp hT₀_emp
      have hT₀_card : T₀.card ≤ k := (Finset.card_le_card hT₀_sub).trans A.property.le
      have hdisj_BT₀ : Disjoint B.val T₀ := by
        refine Finset.disjoint_left.mpr fun b hb hbT₀ => ?_
        have hinT : (Sum.inl b : L ⊕ R) ∈ T := (Finset.mem_filter.mp hbT₀).2
        have hinB : (Sum.inl b : L ⊕ R) ∈ neighborhoodMinterm G B.val :=
          Finset.subset_union_left (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
        exact (Finset.mem_sdiff.mp (hB hinB)).2 hinT
      obtain ⟨r, hrB, hrT₀⟩ := hshat B.val T₀ B.property hT₀_ne hT₀_card hdisj_BT₀
      have hinrB : (Sum.inr r : L ⊕ R) ∈ neighborhoodMinterm G B.val := by
        simp only [neighborhoodMinterm, Finset.mem_union, Finset.mem_map,
          Function.Embedding.inr_apply, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨r, hrB, rfl⟩
      have hinrS := hB hinrB
      rw [familySpread, Finset.mem_sdiff, Finset.mem_biUnion] at hinrS
      rcases hinrS.1 with ⟨C, _, hC⟩
      by_cases hdC : Disjoint (neighborhoodMinterm G C.val) T
      · simp only [hdC, ↓reduceIte, Finset.notMem_empty] at hC
      · simp only [hdC, ↓reduceIte] at hC
        rcases Finset.not_disjoint_iff.mp hdC with ⟨p, hpC, hpT⟩
        rw [hT_eq] at hpT
        rcases Finset.mem_map.mp hpT with ⟨a, haT₀, rfl⟩
        have haC : a ∈ C.val := by
          simp only [neighborhoodMinterm, Finset.mem_union, Finset.mem_map,
            Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
            exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hpC
          exact hpC
        have hrC : G a r = true := by
          simp only [neighborhoodMinterm, Finset.mem_union, Finset.mem_map,
            Function.Embedding.inl_apply, Function.Embedding.inr_apply, reduceCtorEq, and_false,
            exists_false, Sum.inr.injEq, exists_eq_right, false_or, Finset.mem_filter,
            Finset.mem_univ, true_and] at hC
          exact hC a haC
        exact Bool.false_ne_true ((hrT₀ a haT₀).symm.trans hrC)

/-- **BGKW shattering-to-MSP theorem:** every `(k, k)`-shattering graph (`k ≥ 1`) forces
`(Fintype.card L).choose k ≤ P.size` over every field for both primal and dual access functions. -/
theorem choose_le_size_of_isBipartiteShattering {F L R : Type*} [Field F]
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : L → R → Bool} {k : ℕ} (hk : 1 ≤ k) (hshat : IsBipartiteShattering G k k)
    (P : MonotoneSpanProgram F (L ⊕ R))
    (hcomp : (∀ s, P.Accepts s ↔
        mintermAccessFn (fun A : {S : Finset L // S.card = k} =>
          neighborhoodMinterm G A.val) s = true) ∨
      (∀ s, P.Accepts s ↔
        hittingAccessFn (fun A : {S : Finset L // S.card = k} =>
          neighborhoodMinterm G A.val) s = true)) :
    (Fintype.card L).choose k ≤ P.size := by
  have hsa := isSelfAvoidingFamily_neighborhoodMinterm hk hshat
  rw [← card_kSubset (L := L) k]
  rcases hcomp with hmin | hhit
  · exact card_le_size_of_computes_mintermAccessFn P hsa hmin
  · exact card_le_size_of_computes_hittingAccessFn P hsa hhit

/-- Balanced bipartite variable universe of size `2 * p ^ (k + 1)` over `ZMod p`. -/
abbrev RSParty (p k : ℕ) : Type :=
  (Fin (k + 1) → ZMod p) ⊕ (ZMod p × (Fin k → ZMod p))

/-- **Explicit Reed–Solomon shattering bipartite graph** over `ZMod p`. -/
@[expose] def rsShatteringGraph (p k : ℕ) (g : Fin (k + 1) → ZMod p)
    (r : ZMod p × (Fin k → ZMod p)) : Bool :=
  let val : ZMod p := ∑ d : Fin (k + 1), g d * r.1 ^ d.val
  decide (∀ j : Fin k, val ≠ r.2 j)

/-- Explicit monotone Boolean access function induced by `rsShatteringGraph p k`. -/
@[expose] def rsNeighborhoodFn (p k : ℕ) [NeZero p] (s : Finset (RSParty p k)) : Bool :=
  mintermAccessFn (fun A : {S : Finset (Fin (k + 1) → ZMod p) // S.card = k} =>
    neighborhoodMinterm (rsShatteringGraph p k) A.val) s

private noncomputable def rsPoly {p k : ℕ} (g : Fin (k + 1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ d : Fin (k + 1), Polynomial.C (g d) * Polynomial.X ^ d.val

private theorem eval_sum_poly {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private theorem coeff_sum_poly {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem eval_rsPoly {p k : ℕ} (g : Fin (k + 1) → ZMod p) (x : ZMod p) :
    (rsPoly g).eval x = ∑ d : Fin (k + 1), g d * x ^ d.val := by
  rw [rsPoly, eval_sum_poly]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem coeff_rsPoly {p k : ℕ} (g : Fin (k + 1) → ZMod p) (d : Fin (k + 1)) :
    (rsPoly g).coeff d.val = g d := by
  rw [rsPoly, coeff_sum_poly]
  rw [Finset.sum_eq_single d (fun d' _ hd' => by
      have hne : d.val ≠ d'.val := Fin.val_ne_of_ne hd'.symm
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ↓reduceIte, mul_zero])
    (fun hd => absurd (Finset.mem_univ d) hd)]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]

private theorem natDegree_rsPoly_le {p k : ℕ} (g : Fin (k + 1) → ZMod p) :
    (rsPoly g).natDegree ≤ k := by
  refine (Polynomial.natDegree_sum_le univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun d _ => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le (g d) d.val).trans (Nat.lt_succ_iff.mp d.isLt)

/-- For `k ≥ 1` and prime `p > k ^ 3`, `rsShatteringGraph p k` is `(k, k)`-shattering and forces
all-field MSP size `≥ (p ^ (k + 1)).choose k` over `2 * p ^ (k + 1)` variables. -/
theorem rsShatteringGraph_and_msp_lowerBound {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hp : k ^ 3 < p) :
    Fintype.card (RSParty p k) = 2 * p ^ (k + 1) ∧
      IsBipartiteShattering (rsShatteringGraph p k) k k ∧
      ∀ {F : Type*} [Field F] (P : MonotoneSpanProgram F (RSParty p k)),
        (∀ s, P.Accepts s ↔ rsNeighborhoodFn p k s = true) →
          (p ^ (k + 1)).choose k ≤ P.size := by
  have hcardL : Fintype.card (Fin (k + 1) → ZMod p) = p ^ (k + 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard : Fintype.card (RSParty p k) = 2 * p ^ (k + 1) := by
    dsimp only [RSParty]
    rw [Fintype.card_sum, hcardL, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_succ', two_mul]
  have hshat : IsBipartiteShattering (rsShatteringGraph p k) k k := by
    intro B T hB hT_ne hT_le hdisj
    let badPair (q : (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p)) : Finset (ZMod p) :=
      univ.filter fun x : ZMod p => (rsPoly q.1).eval x = (rsPoly q.2).eval x
    have hbad_pair_le : ∀ q ∈ B ×ˢ T, (badPair q).card ≤ k := by
      rintro ⟨b, a⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hb, ha⟩
      have hba : b ≠ a := fun hEq => Finset.disjoint_left.mp hdisj hb (hEq ▸ ha)
      have hpoly_ne : rsPoly b - rsPoly a ≠ 0 := by
        intro hsub
        have hEq : rsPoly b = rsPoly a := sub_eq_zero.mp hsub
        apply hba
        ext d
        rw [← coeff_rsPoly b d, ← coeff_rsPoly a d, hEq]
      have hsub_roots : badPair (b, a) ⊆ (rsPoly b - rsPoly a).roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, sub_eq_zero]
        exact (Finset.mem_filter.mp hx).2
      calc (badPair (b, a)).card
          ≤ (rsPoly b - rsPoly a).roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ (rsPoly b - rsPoly a).roots.card := Multiset.toFinset_card_le _
        _ ≤ (rsPoly b - rsPoly a).natDegree := Polynomial.card_roots' _
        _ ≤ max (rsPoly b).natDegree (rsPoly a).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ k := max_le (natDegree_rsPoly_le b) (natDegree_rsPoly_le a)
    let badAll : Finset (ZMod p) := (B ×ˢ T).biUnion badPair
    have hbad_lt : badAll.card < (univ : Finset (ZMod p)).card := by
      have hbi : badAll.card ≤ (B ×ˢ T).card * k := by
        calc badAll.card
            ≤ ∑ q ∈ B ×ˢ T, (badPair q).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ B ×ˢ T, k := Finset.sum_le_sum hbad_pair_le
          _ = (B ×ˢ T).card * k := by rw [Finset.sum_const, smul_eq_mul]
      have hprod : (B ×ˢ T).card * k ≤ k ^ 3 := by
        rw [Finset.card_product, hB]
        calc k * T.card * k ≤ k * k * k :=
              Nat.mul_le_mul_right k (Nat.mul_le_mul_left k hT_le)
          _ = k ^ 3 := by ring
      rw [Finset.card_univ, ZMod.card]
      exact (hbi.trans hprod).trans_lt hp
    have hgood_ne : (univ \ badAll).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact (Nat.lt_irrefl _) (hbad_lt.trans_le (Finset.card_le_card hsub))
    rcases hgood_ne with ⟨x₀, hx₀⟩
    have hx₀_sep : ∀ b ∈ B, ∀ a ∈ T, (rsPoly b).eval x₀ ≠ (rsPoly a).eval x₀ := by
      intro b hb a ha hEq
      have hmem_bad : x₀ ∈ badAll := Finset.mem_biUnion.mpr
        ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hEq⟩⟩
      exact (Finset.mem_sdiff.mp hx₀).2 hmem_bad
    let vals : Finset (ZMod p) := T.image fun a => (rsPoly a).eval x₀
    rcases hT_ne with ⟨a₀, ha₀⟩
    let v₀ : ZMod p := (rsPoly a₀).eval x₀
    have hv₀_mem : v₀ ∈ vals := Finset.mem_image_of_mem _ ha₀
    let valList : List (ZMod p) := vals.toList
    have hlen_le : valList.length ≤ k := by
      rw [Finset.length_toList]
      exact Finset.card_image_le.trans hT_le
    let y : Fin k → ZMod p := fun j =>
      if hj : j.val < valList.length then valList[j.val] else v₀
    refine ⟨(x₀, y), fun b hb => ?_, fun a ha => ?_⟩
    · rw [rsShatteringGraph, decide_eq_true_eq]
      intro j
      dsimp only
      rw [← eval_rsPoly b x₀]
      have hy_mem : y j ∈ vals := by
        by_cases hj : j.val < valList.length
        · simp only [y, hj, ↓reduceDIte]
          exact Finset.mem_toList.mp (List.getElem_mem hj)
        · simp only [y, hj, ↓reduceDIte]
          exact hv₀_mem
      rcases Finset.mem_image.mp hy_mem with ⟨a, ha, hya⟩
      rw [← hya]
      exact hx₀_sep b hb a ha
    · rw [rsShatteringGraph, decide_eq_false_iff_not]
      intro hall
      have hmem_list : (rsPoly a).eval x₀ ∈ valList :=
        Finset.mem_toList.mpr (Finset.mem_image_of_mem _ ha)
      rcases List.getElem_of_mem hmem_list with ⟨idx, hidx, hget⟩
      let j : Fin k := ⟨idx, Nat.lt_of_lt_of_le hidx hlen_le⟩
      have hyj : y j = (rsPoly a).eval x₀ := by simp only [y, j, hidx, ↓reduceDIte, hget]
      refine hall j ?_
      dsimp only
      rw [← eval_rsPoly a x₀, hyj]
  refine ⟨hcard, hshat, fun P hcomp => ?_⟩
  rw [← hcardL]
  exact choose_le_size_of_isBipartiteShattering hk hshat P (Or.inl hcomp)

open scoped Classical in
/-- Smallest prime strictly exceeding `k ^ 3` (via `Nat.exists_infinite_primes`, zero-`Real`). -/
@[expose] noncomputable def rsMinPrime (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (k ^ 3 + 1))

private theorem pow_le_pow_mul_choose {M k : ℕ} (hkM : k ≤ M) :
    M ^ k ≤ k ^ k * M.choose k := by
  have hdesc : ∀ j : ℕ, j ≤ k → M ^ j * k.descFactorial j ≤ k ^ j * M.descFactorial j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : M * (k - j) ≤ k * (M - j) := by
        have hkj : k * j ≤ M * j := Nat.mul_le_mul_right j hkM
        have h1 : M * (k - j) + M * j = M * k := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_succ_le hj)]
        have h2 : k * (M - j) + k * j = M * k := by
          rw [← Nat.mul_add, Nat.sub_add_cancel ((Nat.le_of_succ_le hj).trans hkM), Nat.mul_comm]
        omega
      have hmul := Nat.mul_le_mul hstep (ih (Nat.le_of_succ_le hj))
      simpa only [pow_succ', Nat.descFactorial_succ, mul_assoc, mul_left_comm] using hmul
  have hfull := hdesc k le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hfull
  have hfull' : M ^ k * k.factorial ≤ (k ^ k * M.choose k) * k.factorial := by
    calc M ^ k * k.factorial
        ≤ k ^ k * (k.factorial * M.choose k) := hfull
      _ = (k ^ k * M.choose k) * k.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hfull' (Nat.factorial_pos k)

/-- **Field-uniform superpolynomial `N ^ (Ω(log N / log log N))` all-field MSP lower bound**
(Babai–Gál–Wigderson, 1999; Gál, 2001): for all `d`, `k ≥ d + 2`, prime `p > k ^ 3`, and every
field `F` of arbitrary characteristic, `(Fintype.card (RSParty p k)) ^ d < P.size`. -/
theorem forall_pow_lt_size_rsNeighborhoodFn (d : ℕ) :
    (rsMinPrime (d + 2)).Prime ∧ (d + 2) ^ 3 < rsMinPrime (d + 2) ∧
      ∀ {k p : ℕ} [Fact p.Prime], d + 2 ≤ k → k ^ 3 < p →
        ∀ {F : Type*} [Field F] (P : MonotoneSpanProgram F (RSParty p k)),
          (∀ s, P.Accepts s ↔ rsNeighborhoodFn p k s = true) →
            (Fintype.card (RSParty p k)) ^ d < P.size := by
  classical
  have hfind := Nat.find_spec (Nat.exists_infinite_primes ((d + 2) ^ 3 + 1))
  refine ⟨hfind.2, Nat.lt_of_succ_le hfind.1, fun {k p} _ hdk hp {F} _ P hcomp => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hcard, _, hmsp⟩ := rsShatteringGraph_and_msp_lowerBound (p := p) hk1 hp
  rw [hcard]
  have hk_lt_p : k < p := by
    have hk_le_cube : k ≤ k ^ 3 := by
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * (k * k) := Nat.mul_le_mul_left k (by nlinarith)
        _ = k ^ 3 := by ring
    exact hk_le_cube.trans_lt hp
  have h2_le_p : 2 ≤ p := by omega
  let M : ℕ := p ^ (k + 1)
  have hM_pos : 0 < M := pow_pos (by omega) (k + 1)
  have hkM : k ≤ M := by
    calc k ≤ p := hk_lt_p.le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hkk_lt : k ^ k * 2 ^ d < M ^ 2 := by
    have h1 : k ^ k < p ^ k := Nat.pow_lt_pow_left hk_lt_p (by omega)
    have h2 : 2 ^ d ≤ p ^ k :=
      (Nat.pow_le_pow_right (by omega) (by omega : d ≤ k)).trans (Nat.pow_le_pow_left h2_le_p k)
    calc k ^ k * 2 ^ d
        < p ^ k * p ^ k := Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos (by omega) k)
      _ = p ^ (2 * k) := by rw [← pow_add, two_mul]
      _ ≤ p ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = M ^ 2 := by simp only [M, ← pow_mul, mul_comm (k + 1) 2, mul_add, mul_one]
  have hM_sq_le : M ^ 2 ≤ M ^ (k - d) := Nat.pow_le_pow_right hM_pos (by omega)
  have hprod_lt : k ^ k * (2 * M) ^ d < k ^ k * M.choose k := by
    calc k ^ k * (2 * M) ^ d
        = (k ^ k * 2 ^ d) * M ^ d := by rw [mul_pow, mul_assoc]
      _ < M ^ (k - d) * M ^ d :=
          Nat.mul_lt_mul_of_lt_of_le (hkk_lt.trans_le hM_sq_le) le_rfl (pow_pos hM_pos d)
      _ = M ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega : d ≤ k)]
      _ ≤ k ^ k * M.choose k := pow_le_pow_mul_choose hkM
  exact (Nat.lt_of_mul_lt_mul_left hprod_lt).trans_le (hmsp P hcomp)

private theorem sum_relay_pair {F : Type*} [Ring F] {r : ℕ} (u : Fin (r - 1))
    (f g : Fin r → F) (hn : u.val + 1 < r) :
    (∑ x : Fin r, f x *
      (if x.val = u.val then g x else if x.val = u.val + 1 then -g x else 0)) =
      f ⟨u.val, Nat.lt_of_succ_lt hn⟩ * g ⟨u.val, Nat.lt_of_succ_lt hn⟩ -
        f ⟨u.val + 1, hn⟩ * g ⟨u.val + 1, hn⟩ := by
  let k₀ : Fin r := ⟨u.val, Nat.lt_of_succ_lt hn⟩
  let k₁ : Fin r := ⟨u.val + 1, hn⟩
  have hk₀₁ : k₀ ≠ k₁ := fun h => by simpa [k₀, k₁] using congrArg Fin.val h
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase (univ.erase k₀) _
      (Finset.mem_erase.mpr ⟨hk₀₁.symm, Finset.mem_univ k₁⟩)]
  have hrest : ∑ x ∈ (univ.erase k₀).erase k₁, f x *
      (if x.val = u.val then g x else if x.val = u.val + 1 then -g x else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx₁ : x ≠ k₁ := (Finset.mem_erase.mp hx).1
    have hx₀ : x ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hval₀ : x.val ≠ u.val := fun h => hx₀ (Fin.ext h)
    have hval₁ : x.val ≠ u.val + 1 := fun h => hx₁ (Fin.ext h)
    simp only [hval₀, hval₁, ↓reduceIte, mul_zero]
  rw [hrest, add_zero]
  have h10 : u.val + 1 ≠ u.val := Nat.succ_ne_self u.val
  dsimp only [k₀, k₁]
  simp only [h10, ↓reduceIte, mul_neg, sub_eq_add_neg]

private theorem sum_offDiag_entry {F : Type*} [Ring F] {r : ℕ} (k j : Fin r) (hjk : j ≠ k)
    (f : Fin r → F) (val : F) :
    (∑ k' : Fin r, f k' * (if k' = k ∧ j ≠ k' then val else 0)) = f k * val := by
  rw [Finset.sum_eq_single k (fun k' _ hk' => by
    have hnot : ¬ (k' = k ∧ j ≠ k') := fun h => hk' h.1
    simp only [hnot, ↓reduceIte, mul_zero])
    (fun hk' => absurd (Finset.mem_univ _) hk')]
  split_ifs with hcond
  · rfl
  · exact absurd ⟨rfl, hjk⟩ hcond

/-- **Linear-matroid full-column-span monotone span program** of exact size `r * |Party|`. -/
theorem exists_linearMatroid_monotoneSpanProgram {F Party : Type*} [Field F]
    [Fintype Party] {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin r) Party F) :
    ∃ P : MonotoneSpanProgram F Party,
      (∀ i, P.rowDim i = r) ∧ P.size = r * Fintype.card Party ∧
        ∀ s : Finset Party, P.Accepts s ↔
          Submodule.span F (Set.range fun i : s => fun j : Fin r => A j i.val) = ⊤ := by
  classical
  let Aux := Fin (r - 1) ⊕ (Fin r × Fin r)
  let eAux : Aux ≃ Fin (Fintype.card Aux) := Fintype.equivFin Aux
  let P : MonotoneSpanProgram F Party :=
    { tailDim := Fintype.card Aux
      rowDim := fun _ => r
      matrix := fun i => Matrix.of fun k =>
        Fin.cases (if k.val = 0 then A k i else 0) fun m =>
          match eAux.symm m with
          | Sum.inl u =>
              if k.val = u.val then A k i else if k.val = u.val + 1 then -A k i else 0
          | Sum.inr p =>
              if k = p.1 ∧ p.2 ≠ k then A p.2 i else 0 }
  have hsize : P.size = r * Fintype.card Party := by
    simp only [size, P, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  refine ⟨P, fun _ => rfl, hsize, fun s => ⟨fun hacc => ?_, fun htop => ?_⟩⟩
  · obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul s).mp hacc
    let vVec (k : Fin r) : Fin r → F := fun j => ∑ i : s, w i k * A j i.val
    have hv_mem : ∀ k : Fin r,
        vVec k ∈ Submodule.span F (Set.range fun i : s => fun j : Fin r => A j i.val) := by
      intro k
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => w i k, ?_⟩
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vVec]
    have hdiag0 : vVec ⟨0, hr⟩ ⟨0, hr⟩ = 1 := by
      have hcol0 := congrFun hw 0
      simp only [P, target, Pi.single_eq_same, Finset.sum_apply, Matrix.vecMul, dotProduct,
        Matrix.of_apply, Fin.cases_zero] at hcol0
      rw [← hcol0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single ⟨0, hr⟩ (fun k _ hk => by
        have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
        simp only [hk0, ↓reduceIte, mul_zero])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp only [↓reduceIte]
    have hdiag_step : ∀ n : ℕ, (hn : n < r) → vVec ⟨n, hn⟩ ⟨n, hn⟩ = 1 := by
      intro n hn
      induction n with
      | zero => exact hdiag0
      | succ n ih =>
        let u : Fin (r - 1) := ⟨n, by omega⟩
        have hcolu := congrFun hw (eAux (Sum.inl u)).succ
        simp only [P, target, Pi.single_eq_of_ne (Fin.succ_ne_zero _), Finset.sum_apply,
          Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.cases_succ,
          Equiv.symm_apply_apply] at hcolu
        have hrel : vVec ⟨n, Nat.lt_of_succ_lt hn⟩ ⟨n, Nat.lt_of_succ_lt hn⟩ -
            vVec ⟨n + 1, hn⟩ ⟨n + 1, hn⟩ = 0 := by
          rw [← hcolu]
          symm
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact sum_relay_pair u (w i) (fun k => A k i.val) hn
        exact (sub_eq_zero.mp hrel).symm.trans (ih (Nat.lt_of_succ_lt hn))
    have hoff : ∀ k j : Fin r, j ≠ k → vVec k j = 0 := by
      intro k j hjk
      have hcol := congrFun hw (eAux (Sum.inr (k, j))).succ
      simp only [P, target, Pi.single_eq_of_ne (Fin.succ_ne_zero _), Finset.sum_apply,
        Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.cases_succ, Equiv.symm_apply_apply] at hcol
      rw [← hcol]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (sum_offDiag_entry k j hjk (w i) (A j i.val)).symm
    have hv_eq : ∀ k : Fin r, vVec k = Pi.single k 1 := by
      intro k
      ext j
      by_cases hjk : j = k
      · subst hjk
        rw [Pi.single_eq_same]
        exact hdiag_step j.val j.isLt
      · rw [Pi.single_eq_of_ne hjk, hoff k j hjk]
    rw [eq_top_iff]
    intro y _
    rw [pi_eq_sum_univ' y]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (y k) ?_
    rw [← hv_eq k]
    exact hv_mem k
  · have hbasis : ∀ k : Fin r, ∃ c : s → F,
        ∑ i : s, c i • (fun j : Fin r => A j i.val) = Pi.single k 1 := by
      intro k
      rw [← Submodule.mem_span_range_iff_exists_fun, htop]
      exact Submodule.mem_top
    let c (k : Fin r) : s → F := (hbasis k).choose
    have hc_eval : ∀ (k j : Fin r),
        ∑ i : s, c k i * A j i.val = (Pi.single k (1 : F) : Fin r → F) j := by
      intro k j
      have h := congrFun (hbasis k).choose_spec j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c] using h
    rw [P.accepts_iff_exists_vecMul]
    refine ⟨fun i k => c k i, ?_⟩
    ext col
    rw [Finset.sum_apply]
    refine Fin.cases ?_ (fun m => ?_) col
    · simp only [P, target, Pi.single_eq_same, Matrix.vecMul, dotProduct, Matrix.of_apply,
        Fin.cases_zero]
      have hsum : (∑ i : s, ∑ k : Fin r, c k i * (if k.val = 0 then A k i.val else 0)) =
          ∑ i : s, c ⟨0, hr⟩ i * A ⟨0, hr⟩ i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single ⟨0, hr⟩ (fun k _ hk => by
          have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
          simp only [hk0, ↓reduceIte, mul_zero])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        simp only [↓reduceIte]
      rw [hsum, hc_eval ⟨0, hr⟩ ⟨0, hr⟩, Pi.single_eq_same]
    · simp only [P, target, Pi.single_eq_of_ne (Fin.succ_ne_zero m), Matrix.vecMul, dotProduct,
        Matrix.of_apply, Fin.cases_succ]
      rcases hcase : eAux.symm m with u | ⟨k₀, j₀⟩
      · have hn : u.val + 1 < r := by omega
        let k_u : Fin r := ⟨u.val, Nat.lt_of_succ_lt hn⟩
        let k_succ : Fin r := ⟨u.val + 1, hn⟩
        have hsum : (∑ i : s, ∑ k : Fin r, c k i *
              (if k.val = u.val then A k i.val else if k.val = u.val + 1 then -A k i.val else 0)) =
            (∑ i : s, c k_u i * A k_u i.val) - (∑ i : s, c k_succ i * A k_succ i.val) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact sum_relay_pair u (fun k => c k i) (fun k => A k i.val) hn
        rw [hsum, hc_eval k_u k_u, hc_eval k_succ k_succ, Pi.single_eq_same, Pi.single_eq_same,
          sub_self]
      · by_cases hjk : j₀ = k₀
        · subst hjk
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ (k = j₀ ∧ j₀ ≠ k) := fun h => h.2 h.1.symm
          simp only [hnot, ↓reduceIte, mul_zero]
        · have hsum : (∑ i : s, ∑ k : Fin r, c k i *
                (if k = k₀ ∧ j₀ ≠ k then A j₀ i.val else 0)) =
              ∑ i : s, c k₀ i * A j₀ i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact sum_offDiag_entry k₀ j₀ hjk (fun k => c k i) (A j₀ i.val)
          rw [hsum, hc_eval k₀ j₀, Pi.single_eq_of_ne hjk]

/-- Edge type of the complete simple graph on `Fin m` (`m.choose 2` edges). -/
abbrev CompleteGraphEdge (m : ℕ) : Type :=
  {e : Sym2 (Fin m) // ¬ e.IsDiag}

/-- Global undirected graph connectedness on `Fin m` using edge set `s`. -/
@[expose] def IsConnectedEdgeSet {m : ℕ} (hm : 2 ≤ m)
    (s : Finset (CompleteGraphEdge m)) : Prop :=
  ∀ u : Fin m, Relation.ReflTransGen
    (fun a b : Fin m => ∃ e ∈ s, e.val = s(a, b))
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ u

private def orientSym2 {m : ℕ} : Sym2 (Fin m) → Fin m × Fin m :=
  Sym2.lift ⟨fun a b => if a ≤ b then (a, b) else (b, a), fun a b => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [hab.le, not_le_of_gt hab, ↓reduceIte]
    · simp only [le_refl, ↓reduceIte]
    · simp only [not_le_of_gt hba, hba.le, ↓reduceIte]⟩

private theorem orientSym2_mk_eq {m : ℕ} (a b : Fin m) :
    orientSym2 s(a, b) = (a, b) ∨ orientSym2 s(a, b) = (b, a) := by
  change (if a ≤ b then (a, b) else (b, a)) = (a, b) ∨
    (if a ≤ b then (a, b) else (b, a)) = (b, a)
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte, true_or]
  · simp only [hab, ↓reduceIte, or_true]

private theorem sym2_eq_orientSym2 {m : ℕ} (e : Sym2 (Fin m)) :
    s((orientSym2 e).1, (orientSym2 e).2) = e := by
  refine Sym2.ind (fun a b => ?_) e
  rcases orientSym2_mk_eq a b with h | h
  · rw [h]
  · rw [h, Sym2.eq_swap]

private def reducedVertexVec (F : Type*) [Ring F] {m : ℕ} (u : Fin m) : Fin (m - 1) → F :=
  fun j => if u.val = j.val + 1 then 1 else 0

private theorem reducedVertexVec_zero (F : Type*) [Ring F] {m : ℕ} (hm : 2 ≤ m) :
    reducedVertexVec F (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ : Fin m) = 0 := by
  ext j
  have hne : (0 : ℕ) ≠ j.val + 1 := Nat.zero_ne_add_one j.val
  simp only [reducedVertexVec, hne, ↓reduceIte, Pi.zero_apply]

private def mkCompleteEdge {m : ℕ} (a b : Fin m) (hab : a ≠ b) : CompleteGraphEdge m :=
  ⟨s(a, b), by rwa [Sym2.mk_isDiag_iff]⟩

/-- **All-field `(m - 1) * C(m, 2)` MSP for global graph connectedness vs `2^(m - 2)` minterms.** -/
theorem exists_graphConnected_msp_and_exp_minterms {m : ℕ} (hm : 2 ≤ m) :
    (∀ (F : Type*) [Field F], ∃ P : MonotoneSpanProgram F (CompleteGraphEdge m),
      P.size = (m - 1) * m.choose 2 ∧
        ∀ s : Finset (CompleteGraphEdge m), P.Accepts s ↔ IsConnectedEdgeSet hm s) ∧
      ∃ M : Finset (Finset (CompleteGraphEdge m)),
        2 ^ (m - 2) ≤ M.card ∧
        ∀ s ∈ M, IsConnectedEdgeSet hm s ∧
          ∀ t : Finset (CompleteGraphEdge m), t ⊂ s → ¬ IsConnectedEdgeSet hm t := by
  classical
  let v0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let v1 : Fin m := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
  constructor
  · intro F _
    have hr : 1 ≤ m - 1 := by omega
    let incMat : Matrix (Fin (m - 1)) (CompleteGraphEdge m) F :=
      Matrix.of fun j e =>
        reducedVertexVec F (orientSym2 e.val).2 j - reducedVertexVec F (orientSym2 e.val).1 j
    obtain ⟨P, _, hsize, hspan_iff⟩ := exists_linearMatroid_monotoneSpanProgram hr incMat
    have hcard_edge : Fintype.card (CompleteGraphEdge m) = m.choose 2 := by
      dsimp only [CompleteGraphEdge]
      rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
    rw [hcard_edge] at hsize
    refine ⟨P, hsize, fun s => ?_⟩
    rw [hspan_iff s]
    let colSpan := Submodule.span F
      (Set.range fun e : s => fun j : Fin (m - 1) => incMat j e.val)
    let adj (a b : Fin m) : Prop := ∃ e ∈ s, e.val = s(a, b)
    constructor
    · intro htop u
      by_contra hnot
      change ¬ Relation.ReflTransGen adj v0 u at hnot
      have hu_ne : u ≠ v0 := fun hEq => hnot (hEq ▸ Relation.ReflTransGen.refl)
      have hu_pos : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr fun hz => hu_ne (Fin.ext hz)
      let j₀ : Fin (m - 1) := ⟨u.val - 1, by omega⟩
      let cutVec : Fin (m - 1) → F := fun j =>
        if Relation.ReflTransGen adj v0 ⟨j.val + 1, by omega⟩ then 0 else 1
      have hdot_vertex : ∀ w : Fin m,
          dotProduct (reducedVertexVec F w) cutVec =
            if Relation.ReflTransGen adj v0 w then 0 else 1 := by
        intro w
        by_cases hw0 : w.val = 0
        · have hwEq : w = v0 := Fin.ext hw0
          subst hwEq
          have hrefl : Relation.ReflTransGen adj v0 v0 := Relation.ReflTransGen.refl
          rw [reducedVertexVec_zero F hm, zero_dotProduct]
          simp only [hrefl, ↓reduceIte]
        · let jw : Fin (m - 1) := ⟨w.val - 1, by omega⟩
          have hw_single : reducedVertexVec F w = Pi.single jw 1 := by
            ext j
            by_cases hj : j = jw
            · subst hj
              have hval : w.val = jw.val + 1 := by dsimp only [jw]; omega
              simp only [reducedVertexVec, hval, ↓reduceIte, Pi.single_eq_same]
            · have hval : w.val ≠ j.val + 1 := fun h => hj (Fin.ext (by dsimp only [jw]; omega))
              simp only [reducedVertexVec, hval, ↓reduceIte, Pi.single_eq_of_ne hj]
          have hw_mk : (⟨jw.val + 1, by omega⟩ : Fin m) = w :=
            Fin.ext (by dsimp only [jw]; omega)
          rw [hw_single, single_one_dotProduct]
          simp only [cutVec, hw_mk]
      let cutMap : (Fin (m - 1) → F) →ₗ[F] F :=
        { toFun := fun x => dotProduct x cutVec
          map_add' := fun x y => add_dotProduct x y cutVec
          map_smul' := fun c x => by simp only [smul_dotProduct, RingHom.id_apply, smul_eq_mul] }
      have hker : colSpan ≤ LinearMap.ker cutMap := by
        rw [Submodule.span_le]
        rintro _ ⟨e, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change dotProduct (reducedVertexVec F (orientSym2 e.val.val).2 -
            reducedVertexVec F (orientSym2 e.val.val).1) cutVec = 0
        rw [sub_dotProduct, hdot_vertex, hdot_vertex, sub_eq_zero]
        have he_eq := sym2_eq_orientSym2 e.val.val
        have hiff : Relation.ReflTransGen adj v0 (orientSym2 e.val.val).2 ↔
            Relation.ReflTransGen adj v0 (orientSym2 e.val.val).1 := by
          constructor
          · intro h2
            exact h2.tail ⟨e.val, e.property, he_eq.symm.trans Sym2.eq_swap⟩
          · intro h1
            exact h1.tail ⟨e.val, e.property, he_eq.symm⟩
        by_cases hr1 : Relation.ReflTransGen adj v0 (orientSym2 e.val.val).1
        · have hr2 := hiff.mpr hr1
          simp only [hr1, hr2, ↓reduceIte]
        · have hr2 : ¬ Relation.ReflTransGen adj v0 (orientSym2 e.val.val).2 :=
            fun h2 => hr1 (hiff.mp h2)
          simp only [hr1, hr2, ↓reduceIte]
      have hmem_top : Pi.single j₀ (1 : F) ∈ colSpan := by
        dsimp only [colSpan]
        rw [htop]
        exact Submodule.mem_top
      have hzero_eval : cutMap (Pi.single j₀ 1) = 0 := hker hmem_top
      change dotProduct (Pi.single j₀ (1 : F)) cutVec = 0 at hzero_eval
      rw [single_one_dotProduct] at hzero_eval
      have hu_mk : (⟨j₀.val + 1, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [j₀]; omega)
      dsimp only [cutVec] at hzero_eval
      rw [hu_mk] at hzero_eval
      simp only [hnot, ↓reduceIte] at hzero_eval
      exact one_ne_zero hzero_eval
    · intro hconn
      have hreach_mem : ∀ u : Fin m, Relation.ReflTransGen adj v0 u →
          reducedVertexVec F u ∈ colSpan := by
        intro u hpath
        induction hpath with
        | refl =>
          rw [reducedVertexVec_zero F hm]
          exact Submodule.zero_mem _
        | tail _ hadj ih =>
          rename_i a b _
          rcases hadj with ⟨e, hes, he_eq⟩
          have hgen : (fun j : Fin (m - 1) => incMat j e) ∈ colSpan :=
            Submodule.subset_span ⟨⟨e, hes⟩, rfl⟩
          change (reducedVertexVec F (orientSym2 e.val).2 -
              reducedVertexVec F (orientSym2 e.val).1) ∈ colSpan at hgen
          rw [he_eq] at hgen
          rcases orientSym2_mk_eq a b with hor | hor
          · rw [hor] at hgen
            simpa only [sub_add_cancel] using Submodule.add_mem colSpan hgen ih
          · rw [hor] at hgen
            simpa only [sub_sub_cancel] using Submodule.sub_mem colSpan ih hgen
      rw [eq_top_iff]
      intro y _
      rw [pi_eq_sum_univ' y]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (y j) ?_
      let uj : Fin m := ⟨j.val + 1, by omega⟩
      have huj_eq : reducedVertexVec F uj = Pi.single j 1 := by
        ext j'
        by_cases hjj : j' = j
        · subst hjj
          simp only [reducedVertexVec, uj, ↓reduceIte, Pi.single_eq_same]
        · have hne : j.val + 1 ≠ j'.val + 1 := fun h => hjj (Fin.ext (by omega)).symm
          simp only [reducedVertexVec, uj, hne, ↓reduceIte, Pi.single_eq_of_ne hjj]
      rw [← huj_eq]
      exact hreach_mem uj (hconn uj)
  · have hv01 : v0 ≠ v1 := fun h => by simpa [v0, v1] using congrArg Fin.val h
    let e01 : CompleteGraphEdge m := mkCompleteEdge v0 v1 hv01
    let leafVert (i : Fin (m - 2)) : Fin m := ⟨i.val + 2, by omega⟩
    let hubVert (b : Bool) : Fin m := if b then v1 else v0
    have hhub_ne_leaf : ∀ (b : Bool) (i : Fin (m - 2)), hubVert b ≠ leafVert i := by
      intro b i hEq
      have hval := congrArg Fin.val hEq
      cases b
      · change 0 = i.val + 2 at hval; omega
      · change 1 = i.val + 2 at hval; omega
    let leafEdge (b : Fin (m - 2) → Bool) (i : Fin (m - 2)) : CompleteGraphEdge m :=
      mkCompleteEdge (hubVert (b i)) (leafVert i) (hhub_ne_leaf (b i) i)
    let treeOf (b : Fin (m - 2) → Bool) : Finset (CompleteGraphEdge m) :=
      insert e01 (univ.image (leafEdge b))
    have hinj : Function.Injective treeOf := by
      intro b₁ b₂ hEq
      ext i
      let probe : CompleteGraphEdge m := mkCompleteEdge v1 (leafVert i) (hhub_ne_leaf true i)
      have hprobe_iff : ∀ b : Fin (m - 2) → Bool, probe ∈ treeOf b ↔ b i = true := by
        intro b
        simp only [treeOf, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (h01 | ⟨j, hj⟩)
          · have hs := congrArg Subtype.val h01
            dsimp only [probe, e01, mkCompleteEdge] at hs
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hv01.symm
            · exact absurd h2.symm (hhub_ne_leaf false i)
          · have hs := congrArg Subtype.val hj
            dsimp only [leafEdge, probe, mkCompleteEdge] at hs
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨hhub, hleaf⟩ | ⟨_, hleaf_v1⟩
            · have hji : j = i := Fin.ext (by
                have hv := congrArg Fin.val hleaf; dsimp only [leafVert] at hv; omega)
              subst hji
              cases hb : b j
              · dsimp only [hubVert] at hhub
                rw [hb] at hhub
                exact absurd hhub hv01
              · rfl
            · exact absurd hleaf_v1.symm (hhub_ne_leaf true j)
        · intro hbi
          refine Or.inr ⟨i, Subtype.ext ?_⟩
          dsimp only [leafEdge, probe, mkCompleteEdge, hubVert]
          rw [hbi]
          rfl
      exact Bool.eq_iff_iff.mpr ((hprobe_iff b₁).symm.trans (by rw [hEq]; exact hprobe_iff b₂))
    let M : Finset (Finset (CompleteGraphEdge m)) := univ.image treeOf
    refine ⟨M, ?_, fun s hs => ?_⟩
    · rw [Finset.card_image_of_injective univ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    · rcases Finset.mem_image.mp hs with ⟨b, _, rfl⟩
      have hconn_tree : IsConnectedEdgeSet hm (treeOf b) := by
        intro u
        have h01_reach : Relation.ReflTransGen
            (fun x y : Fin m => ∃ e ∈ treeOf b, e.val = s(x, y)) v0 v1 :=
          Relation.ReflTransGen.single ⟨e01, Finset.mem_insert_self _ _, rfl⟩
        by_cases hu0 : u.val = 0
        · exact (Fin.ext hu0 : u = v0) ▸ Relation.ReflTransGen.refl
        · by_cases hu1 : u.val = 1
          · exact (Fin.ext hu1 : u = v1) ▸ h01_reach
          · let i : Fin (m - 2) := ⟨u.val - 2, by omega⟩
            have hui : leafVert i = u := Fin.ext (by dsimp only [leafVert, i]; omega)
            have hmem_leaf : leafEdge b i ∈ treeOf b :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            cases hbi : b i
            · refine Relation.ReflTransGen.single ⟨leafEdge b i, hmem_leaf, ?_⟩
              dsimp only [leafEdge, mkCompleteEdge, hubVert, v0]
              rw [hbi, hui]
              rfl
            · refine h01_reach.tail ⟨leafEdge b i, hmem_leaf, ?_⟩
              dsimp only [leafEdge, mkCompleteEdge, hubVert]
              rw [hbi, hui]
              rfl
      refine ⟨hconn_tree, fun t hts hconn_t => ?_⟩
      rcases Finset.exists_of_ssubset hts with ⟨e_miss, he_in, he_not_t⟩
      rcases Finset.mem_insert.mp he_in with rfl | he_img
      · let comp0 : Fin m → Prop := fun w =>
          w = v0 ∨ ∃ i : Fin (m - 2), b i = false ∧ w = leafVert i
        have hclosed : ∀ x y : Fin m, (∃ e ∈ t, e.val = s(x, y)) → comp0 x → comp0 y := by
          rintro x y ⟨e, het, hexy⟩ hx
          have he_tree := hts.1 het
          have he_ne01 : e ≠ e01 := fun hEq => he_not_t (hEq ▸ het)
          rcases Finset.mem_insert.mp he_tree with rfl | he_leaf
          · exact absurd rfl he_ne01
          · rcases Finset.mem_image.mp he_leaf with ⟨j, _, rfl⟩
            have hs : s(hubVert (b j), leafVert j) = s(x, y) := hexy
            rw [Sym2.eq_iff] at hs
            cases hbj : b j
            · dsimp only [hubVert] at hs
              rw [hbj] at hs
              rcases hs with ⟨_, hy⟩ | ⟨hy, _⟩
              · exact Or.inr ⟨j, hbj, hy.symm⟩
              · exact Or.inl hy.symm
            · dsimp only [hubVert] at hs
              rw [hbj] at hs
              exfalso
              have hx_bad : x = v1 ∨ x = leafVert j := by
                rcases hs with ⟨hx1, _⟩ | ⟨_, hxj⟩
                · exact Or.inl hx1.symm
                · exact Or.inr hxj.symm
              rcases hx with rfl | ⟨i, hbi, hxi⟩
              · rcases hx_bad with h01 | h0j
                · exact hv01 h01
                · exact hhub_ne_leaf false j h0j
              · rcases hx_bad with hi1 | hij
                · exact hhub_ne_leaf true i (hi1.symm.trans hxi)
                · have hji : i = j := Fin.ext (by
                    have hv := congrArg Fin.val (hxi.symm.trans hij)
                    dsimp only [leafVert] at hv; omega)
                  exact Bool.false_ne_true (hbi.symm.trans (hji ▸ hbj))
        have hpath_closed : ∀ w : Fin m,
            Relation.ReflTransGen (fun x y : Fin m => ∃ e ∈ t, e.val = s(x, y)) v0 w → comp0 w := by
          intro w hp
          induction hp with
          | refl => exact Or.inl rfl
          | tail _ hadj ih => exact hclosed _ _ hadj ih
        have hv1_in : comp0 v1 := hpath_closed v1 (hconn_t v1)
        rcases hv1_in with h10 | ⟨i, _, h1i⟩
        · exact hv01 h10.symm
        · exact hhub_ne_leaf true i h1i
      · rcases Finset.mem_image.mp he_img with ⟨i, _, rfl⟩
        rcases (hconn_t (leafVert i)).cases_tail with hleaf0 | ⟨c, _, ⟨e, het, hec⟩⟩
        · exact hhub_ne_leaf false i hleaf0.symm
        · have he_tree := hts.1 het
          rcases Finset.mem_insert.mp he_tree with rfl | he_leaf
          · dsimp only [e01, mkCompleteEdge] at hec
            rw [Sym2.eq_iff] at hec
            rcases hec with ⟨_, h1⟩ | ⟨h0, _⟩
            · exact hhub_ne_leaf true i h1
            · exact hhub_ne_leaf false i h0
          · rcases Finset.mem_image.mp he_leaf with ⟨j, _, rfl⟩
            have hs : s(hubVert (b j), leafVert j) = s(c, leafVert i) := hec
            rw [Sym2.eq_iff] at hs
            have hji : j = i := by
              rcases hs with ⟨_, hleaf⟩ | ⟨hhub_i, _⟩
              · exact Fin.ext (by
                  have hv := congrArg Fin.val hleaf; dsimp only [leafVert] at hv; omega)
              · exact absurd hhub_i (hhub_ne_leaf (b j) i)
            subst hji
            exact he_not_t het

end Cslib.Circuits.MonotoneSpanProgram
