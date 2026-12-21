/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KRWUniversal
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Universal-relation composition: carrier equivalence, splicing, and averaging

This module provides the shared infrastructure for unconditional KRW universal-relation and
function-with-universal composition lower bounds:

1. **Two-level carrier equivalence (`krwIterInputPairEquiv`, `krwIterOutputPairEquiv`,
   `ecomplexity_krwIterUniversalRel_pair_eq`)**: identifies `KRWIterUniversalRel [m, n]` with
   `KRWUniversalCompose m n`, equating their deterministic communication complexities.
2. **Submatrix splicing and leaf-bit averaging (`krwSplitSubMatrix`, `krwSplice`,
   `krwSplice_splitSubMatrix_symm`, `two_pow_mul_cost_le_of_bit_bound`)**:
   coordinate peeling on partial inner matrices `S → BitString n` and lifting per-bit piece bounds
   on an arbitrary subadditive rectangle cost to global cost lower bounds.

## Main definitions

* `Cslib.Communication.krwIterInputPairEquiv`, `.krwIterOutputPairEquiv`: explicit carrier
  equivalences between `KRWIterInput [m, n]` / `KRWIterOutput [m, n]` and
  `BitString m × (Fin m → BitString n)` / `Fin m × Fin n`.
* `Cslib.Communication.krwSplitSubMatrix`, `.krwSplice`: coordinate-peeling equivalence and
  background splicing on inner-block matrices.

## Main results

* `Cslib.Communication.ecomplexity_krwIterUniversalRel_pair_eq`:
  `CC(KRWIterUniversalRel [m, n]) = CC(KRWUniversalCompose m n)`.
* `Cslib.Communication.two_pow_mul_cost_le_of_bit_bound`: abstract leaf-bit averaging bound for
  subadditive rectangle costs.
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString

/-! ### Exact carrier equivalence `KRWIterUniversalRel [m, n] ↔ KRWUniversalCompose` -/

section CarrierEquiv

private theorem krwIterInputSingleton_eta {n : ℕ} (a : KRWIterInput [n]) :
    KRWIterInput.cons (match a with | .cons x _ => x) (fun _ => .nil) = a := by
  cases a with
  | cons x sub =>
    congr 1
    funext i
    cases sub i
    rfl

/-- Explicit input equivalence between two-level `KRWIterInput [m, n]` and the flat pair
`BitString m × (Fin m → BitString n)` used by `KRWUniversalCompose m n`. -/
def krwIterInputPairEquiv (m n : ℕ) :
    KRWIterInput [m, n] ≃ BitString m × (Fin m → BitString n) where
  toFun
    | .cons u X => (u, fun i => match X i with | .cons x _ => x)
  invFun p := .cons p.1 fun i => .cons (p.2 i) fun _ => .nil
  left_inv a := by
    cases a with
    | cons u X =>
      dsimp only
      congr 1
      funext i
      exact krwIterInputSingleton_eta (X i)
  right_inv p := by
    rcases p with ⟨u, X⟩
    rfl

@[simp] theorem krwIterInputPairEquiv_apply {m n : ℕ}
    (u : BitString m) (X : Fin m → KRWIterInput [n]) :
    krwIterInputPairEquiv m n (.cons u X) = (u, fun i => match X i with | .cons x _ => x) := by
  rfl

@[simp] theorem krwIterInputPairEquiv_symm_apply {m n : ℕ}
    (p : BitString m × (Fin m → BitString n)) :
    (krwIterInputPairEquiv m n).symm p = .cons p.1 fun i => .cons (p.2 i) fun _ => .nil := by
  rfl

/-- Explicit output equivalence between two-level `KRWIterOutput [m, n]` and `Fin m × Fin n`. -/
def krwIterOutputPairEquiv (m n : ℕ) :
    KRWIterOutput [m, n] ≃ Fin m × Fin n where
  toFun
    | .cons i (.cons j .nil) => (i, j)
  invFun p := .cons p.1 (.cons p.2 .nil)
  left_inv
    | .cons _ (.cons _ .nil) => rfl
  right_inv _ := rfl

@[simp] theorem krwIterOutputPairEquiv_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    krwIterOutputPairEquiv m n (.cons i (.cons j .nil)) = (i, j) := by
  rfl

@[simp] theorem krwIterOutputPairEquiv_symm_apply {m n : ℕ} (p : Fin m × Fin n) :
    (krwIterOutputPairEquiv m n).symm p = .cons p.1 (.cons p.2 .nil) := by
  rfl

/-- Two-level `KRWIterUniversalRel [m, n]` coincides with `KRWUniversalCompose m n` under the
explicit carrier equivalences `krwIterInputPairEquiv` and `krwIterOutputPairEquiv`. -/
theorem krwIterUniversalRel_pair_iff {m n : ℕ}
    (a b : KRWIterInput [m, n]) (out : KRWIterOutput [m, n]) :
    KRWIterUniversalRel [m, n] a b out ↔
      KRWUniversalCompose m n (krwIterInputPairEquiv m n a) (krwIterInputPairEquiv m n b)
        (krwIterOutputPairEquiv m n out) := by
  cases a with
  | cons u X =>
    cases b with
    | cons v Y =>
      cases out with
      | cons i rest =>
        cases rest with
        | cons j rest' =>
          cases rest'
          have hsub : ∀ r : Fin m,
              KRWConsistent (X r) (Y r) ↔
                (match X r with | .cons x _ => x) ≠ (match Y r with | .cons y _ => y) := fun r => by
            cases hXr : X r with
            | cons x subX =>
              cases hYr : Y r with
              | cons y subY =>
                simp only [krwConsistent_cons, and_iff_left_iff_imp]
                intro _ _ _
                cases subX _
                cases subY _
                exact krwConsistent_nil
          have hans : KRWIterAnswer (X i) (Y i) (.cons j .nil) ↔
              DiffersAt (match X i with | .cons x _ => x)
                (match Y i with | .cons y _ => y) j := by
            cases hXi : X i with
            | cons x subX =>
              cases hYi : Y i with
              | cons y subY =>
                simp only [krwIterAnswer_singleton]
          simp only [krwIterUniversalRel_iff, krwConsistent_cons, krwIterAnswer_cons_cons,
            krwUniversalCompose_iff, krwIterInputPairEquiv, krwIterOutputPairEquiv_apply,
            Equiv.coe_fn_mk, hsub, hans]

/-- **Exact two-level complexity equivalence:** `KRWIterUniversalRel [m, n]` and
`KRWUniversalCompose m n` have the exact same deterministic communication complexity. -/
theorem ecomplexity_krwIterUniversalRel_pair_eq (m n : ℕ) :
    Protocol.ecomplexity (KRWIterUniversalRel [m, n]) Set.univ Set.univ =
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  refine le_antisymm ?_ ?_
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    let q := (p.comap (krwIterInputPairEquiv m n) (krwIterInputPairEquiv m n)).map
      (krwIterOutputPairEquiv m n).symm
    have hq : q.Solves (KRWIterUniversalRel [m, n]) Set.univ Set.univ := by
      intro a _ b _
      rw [krwIterUniversalRel_pair_iff]
      simp only [q, Protocol.run_map, Protocol.run_comap, Equiv.apply_symm_apply]
      exact hp _ (Set.mem_univ _) _ (Set.mem_univ _)
    exact (Protocol.ecomplexity_le_depth hq).trans (by
      simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])
  · refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
    let q := (p.comap (krwIterInputPairEquiv m n).symm (krwIterInputPairEquiv m n).symm).map
      (krwIterOutputPairEquiv m n)
    have hq : q.Solves (KRWUniversalCompose m n) Set.univ Set.univ := by
      intro a _ b _
      have h := (krwIterUniversalRel_pair_iff ((krwIterInputPairEquiv m n).symm a)
        ((krwIterInputPairEquiv m n).symm b) (p.run ((krwIterInputPairEquiv m n).symm a)
          ((krwIterInputPairEquiv m n).symm b))).mp
        (hp _ (Set.mem_univ _) _ (Set.mem_univ _))
      simp only [Equiv.apply_symm_apply] at h
      simpa only [q, Protocol.run_map, Protocol.run_comap] using h
    exact (Protocol.ecomplexity_le_depth hq).trans (by
      simp only [q, Protocol.depth_map, Protocol.depth_comap, le_rfl])

end CarrierEquiv

/-! ### Submatrix splicing and leaf-bit averaging -/

section SplicingAndAveraging

/-- Splitting equivalence peeling coordinate `i ∈ S` off `S → BitString n`. -/
@[expose] def krwSplitSubMatrix {m n : ℕ} {S : Finset (Fin m)} (i : Fin m) (hiS : i ∈ S) :
    ({j : Fin m // j ∈ S} → BitString n) ≃
      BitString n × ({j : Fin m // j ∈ S.erase i} → BitString n) where
  toFun W := (W ⟨i, hiS⟩, fun j => W ⟨j.val, Finset.mem_of_mem_erase j.property⟩)
  invFun p j :=
    if hji : j.val = i then p.1
    else p.2 ⟨j.val, Finset.mem_erase.mpr ⟨hji, j.property⟩⟩
  left_inv W := by
    funext ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  right_inv := fun ⟨x, W'⟩ => by
    refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
    simp [Finset.ne_of_mem_erase hj]

/-- Splice a partial assignment `W` on `S` with background matrix `z` outside `S`. -/
@[expose] def krwSplice {m n : ℕ} (S : Finset (Fin m)) (z : Fin m → BitString n)
    (W : {j : Fin m // j ∈ S} → BitString n) : Fin m → BitString n :=
  fun j => if hj : j ∈ S then W ⟨j, hj⟩ else z j

/-- Splicing after peeling coordinate `i` off `S` equals splicing on `S.erase i` over the
updated background matrix `Function.update z i x`. -/
theorem krwSplice_splitSubMatrix_symm {m n : ℕ} {S : Finset (Fin m)} {i : Fin m}
    (hiS : i ∈ S) (z : Fin m → BitString n) (x : BitString n)
    (W' : {j : Fin m // j ∈ S.erase i} → BitString n) :
    krwSplice S z ((krwSplitSubMatrix i hiS).symm (x, W')) =
      krwSplice (S.erase i) (Function.update z i x) W' := by
  funext j
  dsimp only [krwSplice, krwSplitSubMatrix, Equiv.coe_fn_symm_mk]
  by_cases hji : j = i
  · subst hji
    simp only [hiS, ↓reduceDIte, Finset.notMem_erase, Function.update_self]
  · by_cases hjS : j ∈ S
    · have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hjS⟩
      simp only [hjS, hji, ↓reduceDIte, hje]
    · have hje : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
      simp only [hjS, hje, ↓reduceDIte, Function.update_of_ne hji]

/-- Abstract averaging of a subadditive rectangle cost `cost` across an `L`-piece rectangle cover
`(alice, bob, out)` by splitting each piece on the single bit `W (out r).1 (out r).2 ∈ {false,
true}`: a per-bit piece bound `C * (2 ^ n) ^ m` lifts to `2 ^ n * cost A₀ B₀ ≤ 2 * C * L`. -/
theorem two_pow_mul_cost_le_of_bit_bound {m n : ℕ}
    (cost : Set (BitString m) → Set (BitString m) → ℕ)
    (A₀ B₀ : Set (BitString m))
    (L : ℕ)
    (alice bob : Fin L → Set (BitString m × (Fin m → BitString n)))
    (out : Fin L → Fin m × Fin n)
    (hcover : ∀ W : Fin m → BitString n,
      cost A₀ B₀ ≤ ∑ r : Fin L,
        cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}))
    (C : ℕ)
    (hbit : ∀ (r : Fin L) (c : Bool),
      2 ^ n * ∑ W : Fin m → BitString n,
        cost
          {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = c}
          {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = c} ≤
        C * (2 ^ n) ^ m) :
    2 ^ n * cost A₀ B₀ ≤ 2 * C * L := by
  let Abit (r : Fin L) (c : Bool) (W : Fin m → BitString n) : Set (BitString m) :=
    {u | u ∈ A₀ ∧ (u, W) ∈ alice r ∧ W (out r).1 (out r).2 = c}
  let Bbit (r : Fin L) (c : Bool) (W : Fin m → BitString n) : Set (BitString m) :=
    {v | v ∈ B₀ ∧ (v, W) ∈ bob r ∧ W (out r).1 (out r).2 = c}
  have hpiece (r : Fin L) :
      2 ^ n * ∑ W : Fin m → BitString n,
        cost (A₀ ∩ {u | (u, W) ∈ alice r})
          (B₀ ∩ {v | (v, W) ∈ bob r}) ≤ 2 * C * (2 ^ n) ^ m := by
    have hsplitW (W : Fin m → BitString n) :
        cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) ≤
          cost (Abit r false W) (Bbit r false W) + cost (Abit r true W) (Bbit r true W) := by
      have hEq (c : Bool) (hW : W (out r).1 (out r).2 = c) :
          cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) =
            cost (Abit r c W) (Bbit r c W) := by
        congr 1
        · ext u
          simp only [Abit, Set.mem_inter_iff, Set.mem_ofPred_eq, hW, and_true]
        · ext v
          simp only [Bbit, Set.mem_inter_iff, Set.mem_ofPred_eq, hW, and_true]
      rcases Bool.eq_false_or_eq_true (W (out r).1 (out r).2) with hW | hW
      · rw [hEq true hW]
        exact Nat.le_add_left _ _
      · rw [hEq false hW]
        exact Nat.le_add_right _ _
    calc 2 ^ n * ∑ W : Fin m → BitString n,
          cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r})
        ≤ 2 ^ n * ∑ W : Fin m → BitString n,
            (cost (Abit r false W) (Bbit r false W) + cost (Abit r true W) (Bbit r true W)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hsplitW W)
      _ = 2 ^ n * ∑ W : Fin m → BitString n, cost (Abit r false W) (Bbit r false W) +
          2 ^ n * ∑ W : Fin m → BitString n, cost (Abit r true W) (Bbit r true W) := by
          rw [Finset.sum_add_distrib, Nat.mul_add]
      _ ≤ C * (2 ^ n) ^ m + C * (2 ^ n) ^ m := Nat.add_le_add (hbit r false) (hbit r true)
      _ = 2 * C * (2 ^ n) ^ m := by ring
  have htot : (2 ^ n) ^ m * (2 ^ n * cost A₀ B₀) ≤ (2 ^ n) ^ m * (2 * C * L) := by
    calc (2 ^ n) ^ m * (2 ^ n * cost A₀ B₀)
        = 2 ^ n * ∑ _W : Fin m → BitString n, cost A₀ B₀ := by
          sum_ring [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ 2 ^ n * ∑ W : Fin m → BitString n, ∑ r : Fin L,
            cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun W _ => hcover W)
      _ = ∑ r : Fin L, 2 ^ n * ∑ W : Fin m → BitString n,
            cost (A₀ ∩ {u | (u, W) ∈ alice r}) (B₀ ∩ {v | (v, W) ∈ bob r}) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _r : Fin L, 2 * C * (2 ^ n) ^ m := Finset.sum_le_sum fun r _ => hpiece r
      _ = (2 ^ n) ^ m * (2 * C * L) := by sum_ring [Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_left htot (pow_pos Nat.one_le_two_pow m)

end SplicingAndAveraging

end Cslib.Communication
