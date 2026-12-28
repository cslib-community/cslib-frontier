/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
import CslibFrontier.Algorithms.Lean.Matching.Blossom.Algorithm

/-!
# Minimum-weight perfect matching with forbidden pairs and integer costs

For Boolean pair permissions on `Fin n`, shift permitted integer costs by their maximum absolute
value `W` and charge `n * W + 1` for each forbidden pair. A permitted perfect matching has
shifted cost at most `n * W`. All perfect matchings have the same number of pairs, so the shift
preserves the ordering of permitted matchings by total cost.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

private def weightBound (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n => allowed e.1 e.2).sup
    fun e => (cost e.1 e.2).natAbs

private theorem natAbs_le_weightBound {allowed : Fin n → Fin n → Bool} (cost : Fin n → Fin n → ℤ)
    {a b : Fin n} (hab : allowed a b = true) : (cost a b).natAbs ≤ weightBound allowed cost :=
  Finset.le_sup (f := fun e : Fin n × Fin n => (cost e.1 e.2).natAbs)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)

private def sparseCost (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) :
    Fin n → Fin n → ℕ :=
  let W := weightBound allowed cost
  symmCost fun a b => if allowed a b then (cost a b + W).toNat else n * W + 1

/-- Compute a minimum-cost perfect matching on `Fin n` for symmetric Boolean permissions and
integer costs symmetric on permitted pairs. Return `none` if no permitted perfect matching exists,
including when `n` is odd. -/
def edmondsMinPerfectMatchingSparse (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) :
    Option (List (Fin n × Fin n)) :=
  if n % 2 = 0 then
    let M := edmondsMinPerfectMatching (sparseCost allowed cost)
    if M.all (fun e => allowed e.1 e.2) then some M else none
  else none

private theorem twice_length_eq {M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (List.finRange n)) : 2 * M.length = n := by
  simpa only [length_endpoints, List.length_finRange] using hM.length_eq

variable {allowed : Fin n → Fin n → Bool} {cost : Fin n → Fin n → ℤ}

private theorem sparseCost_le (hallowed : ∀ a b, allowed a b = allowed b a)
    {a b : Fin n} (hab : allowed a b = true) :
    sparseCost allowed cost a b ≤ 2 * weightBound allowed cost := by
  have bound (i j : Fin n) (hij : allowed i j = true) :
      (cost i j + weightBound allowed cost).toNat ≤ 2 * weightBound allowed cost := by
    have h := natAbs_le_weightBound cost hij
    have hi : cost i j ≤ (cost i j).natAbs := Int.le_natAbs
    omega
  unfold sparseCost symmCost
  dsimp only
  split
  · exact bound a b hab
  · have hba := (hallowed b a).trans hab
    rw [ite_eq_left hba]
    exact bound b a hba

private theorem sum_sparseCost_le (hallowed : ∀ a b, allowed a b = allowed b a)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (List.finRange n))
    (hperm : ∀ e ∈ M, allowed e.1 e.2 = true) :
    (M.map fun e => sparseCost allowed cost e.1 e.2).sum ≤ n * weightBound allowed cost := by
  have h := List.sum_le_length_nsmul (M.map fun e => sparseCost allowed cost e.1 e.2)
    (2 * weightBound allowed cost) (fun _ hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact sparseCost_le hallowed (hperm e he))
  rwa [List.length_map, nsmul_eq_mul, Nat.cast_id, ← Nat.mul_assoc, Nat.mul_comm M.length 2,
    twice_length_eq hM] at h

private theorem sum_sparseCost_eq (hallowed : ∀ a b, allowed a b = allowed b a)
    (hcost : ∀ a b, allowed a b = true → cost a b = cost b a)
    {M : List (Fin n × Fin n)} (hM : ∀ e ∈ M, allowed e.1 e.2 = true) :
    ((M.map fun e => sparseCost allowed cost e.1 e.2).sum : ℤ) =
      (M.map fun e => cost e.1 e.2).sum + M.length * (weightBound allowed cost : ℤ) := by
  have hedge (e : Fin n × Fin n) (he : e ∈ M) :
      (sparseCost allowed cost e.1 e.2 : ℤ) = cost e.1 e.2 + weightBound allowed cost := by
    have hab := hM e he
    have hba := (hallowed e.2 e.1).trans hab
    have hnonneg : 0 ≤ cost e.1 e.2 + weightBound allowed cost := by
      have h := natAbs_le_weightBound cost hab
      have hneg : -cost e.1 e.2 ≤ (-cost e.1 e.2).natAbs := Int.le_natAbs
      rw [Int.natAbs_neg] at hneg
      omega
    unfold sparseCost symmCost
    dsimp only
    split
    · exact Int.toNat_of_nonneg hnonneg
    · rw [← hcost _ _ hab, Int.toNat_of_nonneg hnonneg]
  rw [Nat.cast_list_sum, List.map_map, Function.comp_def, List.map_congr_left hedge]
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- A returned matching covers every vertex once, uses only permitted pairs, and minimizes
total integer cost among all permitted perfect matchings. -/
theorem edmondsMinPerfectMatchingSparse_some
    (hallowed : ∀ a b, allowed a b = allowed b a)
    (hcost : ∀ a b, allowed a b = true → cost a b = cost b a)
    {M : List (Fin n × Fin n)} (h : edmondsMinPerfectMatchingSparse allowed cost = some M) :
    (endpoints M).Perm (List.finRange n) ∧ (∀ e ∈ M, allowed e.1 e.2 = true) ∧
      ∀ M' : List (Fin n × Fin n), (endpoints M').Perm (List.finRange n) →
        (∀ e ∈ M', allowed e.1 e.2 = true) →
        (M.map fun e => cost e.1 e.2).sum ≤ (M'.map fun e => cost e.1 e.2).sum := by
  unfold edmondsMinPerfectMatchingSparse at h
  split at h
  next heven =>
    dsimp only at h
    split at h
    next hall =>
      obtain rfl := Option.some.inj h
      have hM := endpoints_edmondsMinPerfectMatching_perm
        (δ := sparseCost allowed cost) (Nat.even_iff.mpr heven)
      have hperm := List.all_eq_true.mp hall
      refine ⟨hM, hperm, fun M' hM' hperm' => ?_⟩
      have hle := Int.ofNat_le.mpr (sum_edmondsMinPerfectMatching_le
        (δ := sparseCost allowed cost) (symmCost_symm _) hM')
      rw [sum_sparseCost_eq hallowed hcost hperm, sum_sparseCost_eq hallowed hcost hperm'] at hle
      have hlen₁ := twice_length_eq hM
      have hlen₂ := twice_length_eq hM'
      have hlen : M'.length = (edmondsMinPerfectMatching (sparseCost allowed cost)).length := by
        omega
      rw [hlen] at hle
      exact le_of_add_le_add_right hle
    next => contradiction
  next => contradiction

/-- Failure is equivalent to nonexistence of a permitted perfect matching.
This characterization requires symmetry of permissions and holds for arbitrary costs. -/
theorem edmondsMinPerfectMatchingSparse_none_iff
    (hallowed : ∀ a b, allowed a b = allowed b a) :
    edmondsMinPerfectMatchingSparse allowed cost = none ↔
      ¬ ∃ M : List (Fin n × Fin n), (endpoints M).Perm (List.finRange n) ∧
        ∀ e ∈ M, allowed e.1 e.2 = true := by
  unfold edmondsMinPerfectMatchingSparse
  split
  next heven =>
    dsimp only
    split
    next hall =>
      simp only [Option.some_ne_none, false_iff, not_not]
      exact ⟨_, endpoints_edmondsMinPerfectMatching_perm (Nat.even_iff.mpr heven),
        List.all_eq_true.mp hall⟩
    next hnot =>
      simp only [true_iff]
      rintro ⟨M, hM, hperm⟩
      obtain ⟨e, he, hbad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr hnot)
      have hbad := Bool.eq_false_iff.mpr hbad
      have hpen : sparseCost allowed cost e.1 e.2 = n * weightBound allowed cost + 1 := by
        have hrev := (hallowed e.2 e.1).trans hbad
        unfold sparseCost symmCost
        dsimp only
        split
        · rfl
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte]
      have hmem := List.mem_map_of_mem (f := fun e => sparseCost allowed cost e.1 e.2) he
      have hlo := List.le_sum_of_mem hmem
      have hle := sum_edmondsMinPerfectMatching_le
        (δ := sparseCost allowed cost) (symmCost_symm _) hM
      have hhi := sum_sparseCost_le (cost := cost) hallowed hM hperm
      rw [hpen] at hlo
      omega
  next hodd =>
    simp only [true_iff]
    rintro ⟨M, hM, _⟩
    have := twice_length_eq hM
    omega

/-! ### Boundary witnesses -/

-- The empty graph succeeds even when every pair is forbidden.
private example : edmondsMinPerfectMatchingSparse (n := 0) (fun _ _ => false) (fun _ _ => 0) =
    some [] := by
  generalize h : edmondsMinPerfectMatchingSparse (n := 0) (fun _ _ => false) (fun _ _ => 0) = result
  cases result with
  | none =>
    exact ((edmondsMinPerfectMatchingSparse_none_iff (fun _ _ => rfl)).mp h
      ⟨[], List.Perm.nil, fun _ he => False.elim (List.not_mem_nil he)⟩).elim
  | some M =>
    obtain ⟨hM, _, _⟩ := edmondsMinPerfectMatchingSparse_some (fun _ _ => rfl) (fun _ _ _ => rfl) h
    have hlen := twice_length_eq hM
    rw [List.eq_nil_of_length_eq_zero (by omega : M.length = 0)]

-- The odd-order guard rejects even when all pairs are permitted.
private example : edmondsMinPerfectMatchingSparse (n := 3) (fun _ _ => true) (fun _ _ => 0) =
    none := rfl

-- At even order, forbidden pairs can prevent a perfect matching at zero cost bound.
private example : edmondsMinPerfectMatchingSparse (n := 2) (fun _ _ => false) (fun _ _ => 0) =
    none := by
  apply (edmondsMinPerfectMatchingSparse_none_iff (fun _ _ => rfl)).mpr
  rintro ⟨M, hM, hall⟩
  have hlen := twice_length_eq hM
  cases M with
  | nil => simp at hlen
  | cons e M => exact Bool.false_ne_true (hall e List.mem_cons_self)

-- The permitted four-cycle has perfect matchings of costs -6 and 2.
private def cycleAllowed (a b : Fin 4) : Bool := a.val % 2 != b.val % 2

private def cycleCost (a b : Fin 4) : ℤ := if a.val / 2 = b.val / 2 then -3 else 1

private example :
    ∃ M, edmondsMinPerfectMatchingSparse cycleAllowed cycleCost = some M ∧
      (M.map fun e => cycleCost e.1 e.2).sum = -6 := by
  have hallowed : ∀ a b, cycleAllowed a b = cycleAllowed b a := by decide
  have hcost : ∀ a b, cycleAllowed a b = true → cycleCost a b = cycleCost b a := by decide
  let best : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
  have hbest : (endpoints best).Perm (List.finRange 4) := List.Perm.refl _
  have hbestAllowed : ∀ e ∈ best, cycleAllowed e.1 e.2 = true := by decide
  generalize h : edmondsMinPerfectMatchingSparse cycleAllowed cycleCost = result
  cases result with
  | none =>
    exact ((edmondsMinPerfectMatchingSparse_none_iff hallowed).mp h
      ⟨best, hbest, hbestAllowed⟩).elim
  | some M =>
    obtain ⟨hM, _, hmin⟩ := edmondsMinPerfectMatchingSparse_some hallowed hcost h
    refine ⟨M, rfl, le_antisymm (hmin best hbest hbestAllowed) ?_⟩
    have hlen := twice_length_eq hM
    have hlo := List.length_nsmul_le_sum (M.map fun e => cycleCost e.1 e.2) (-3) (fun _ hz => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
      unfold cycleCost
      split <;> decide)
    rw [List.length_map, nsmul_eq_mul] at hlo
    omega

private example :
    let other : List (Fin 4 × Fin 4) := [(0, 3), (1, 2)]
    (endpoints other).Perm (List.finRange 4) ∧ (∀ e ∈ other, cycleAllowed e.1 e.2 = true) ∧
      (other.map fun e => cycleCost e.1 e.2).sum = 2 := by
  refine ⟨?_, by decide, rfl⟩
  exact (List.Perm.cons 0 ((List.Perm.swap 1 3 [2]).trans
    (List.Perm.cons 1 (List.Perm.swap 2 3 []))))

end Cslib.Algorithms.Lean.Matching
