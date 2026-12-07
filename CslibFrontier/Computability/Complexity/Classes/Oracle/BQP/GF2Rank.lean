/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-time GF(2) row reduction and kernel detection

Simon's quantum algorithm produces `m` bit strings `z_1, …, z_m ∈ {0, 1}^n` and accepts when they
share a nonzero orthogonal vector `s ∈ {0, 1}^n` (`∀ r, z_r ⬝ᵥ s = false`). This module implements
Gauss–Jordan elimination over `𝔽₂` on Boolean bit lists and certifies that testing for a nontrivial
orthogonal vector (`Cslib.Complexity.GF2Rank.hasKernel`) is computable in polynomial time.

Each basis entry `(q, b) : ℕ × List Bool` stores its pivot column `q < n` alongside a row `b` of
length `n` that is `true` at `q` and `false` at every other stored pivot column.
Inserting a row reduces it by the current basis, searches `0, …, n - 1` for a remaining `true`
entry `p`, and clears column `p` across existing basis rows before prepending `(p, r')`.

* When the reduced basis reaches size `n`, every column `< n` is a pivot column, so each basis row
  is a standard unit vector and the orthogonal complement is `{0}`.
* When the reduced basis has size strictly below `n`, choosing any non-pivot column `p₀ < n` and
  setting `s[p₀] = true` and `s[q] = b[p₀]` on each pivot `(q, b)` yields a nonzero vector
  orthogonal to every input row.

## Main definitions

* `Cslib.Complexity.GF2Rank.reduceByBasis`: clear stored pivot columns from a candidate row.
* `Cslib.Complexity.GF2Rank.rrefInsert`, `Cslib.Complexity.GF2Rank.rrefBasis`: incremental
  Gauss–Jordan basis construction over `𝔽₂`.
* `Cslib.Complexity.GF2Rank.hasKernel`: whether `m` rows of width `n` packed into a flat bit list
  have a nonzero common orthogonal vector.

## Main results

* `Cslib.Complexity.GF2Rank.hasKernel_ofFn_iff`: `hasKernel m n` characterizes existence of a
  nonzero `s : Fin n → Bool` orthogonal to every row of `zs : Fin m × Fin n → Bool`.
* `Cslib.Complexity.GF2Rank.computableInPolyTime_hasKernel`: `hasKernel` is computable in
  polynomial time from `(m, n)` in unary and the flat bit string.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
-/

public section

namespace Cslib.Complexity.GF2Rank

open Finset Turing.MultiTapeTM

/-! ### Gauss–Jordan row reduction on bit lists -/

/-- Reduce `row` by XORing each `(q, b) ∈ basis` whenever bit `q` of the running row is `true`. -/
@[expose] def reduceByBasis (basis : List (ℕ × List Bool)) (row : List Bool) : List Bool :=
  basis.foldl (fun r qb => if r.getD qb.1 false then r.zipWith Bool.xor qb.2 else r) row

/-- Insert one width-`n` row into a reduced row-echelon basis `(pivot, row)` over `𝔽₂`. -/
@[expose] def rrefInsert (n : ℕ) (basis : List (ℕ × List Bool)) (row : List Bool) :
    List (ℕ × List Bool) :=
  let r' := reduceByBasis basis (BitString.listRow n 0 row)
  ((List.range n).find? fun p => r'.getD p false).elim basis fun p =>
    (p, r') :: basis.map fun qb =>
      (qb.1, if qb.2.getD p false then qb.2.zipWith Bool.xor r' else qb.2)

/-- Reduced row-echelon basis of `rows` at width `n`. -/
@[expose] def rrefBasis (n : ℕ) (rows : List (List Bool)) : List (ℕ × List Bool) :=
  rows.foldl (rrefInsert n) []

/-- Test whether the `m` width-`n` rows of `bits` have a nonzero common orthogonal vector in
`{0, 1}^n`: equivalently, their reduced row-echelon basis has strictly fewer than `n` pivots. -/
@[expose] def hasKernel (m n : ℕ) (bits : List Bool) : Bool :=
  decide ((rrefBasis n (BitString.listRows m n bits)).length < n)

/-! ### Bitwise algebraic helpers -/

private theorem mem_of_find?_eq_some {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.find?_cons] at h
    cases hpa : p hd
    · rw [hpa] at h
      obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩
    · rw [hpa] at h
      injection h with h'
      subst h'
      exact ⟨List.mem_cons_self, hpa⟩

private theorem ofList_zipWith_xor {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) :
    BitString.ofList n (u.zipWith Bool.xor v) = BitString.ofList n u + BitString.ofList n v := by
  conv_lhs => rw [← BitString.ofFn_ofList hu, ← BitString.ofFn_ofList hv]
  rw [← BitString.ofFn_add, BitString.ofList_ofFn]

private theorem getD_zipWith_xor {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (k : ℕ) :
    (u.zipWith Bool.xor v).getD k false = (u.getD k false ^^ v.getD k false) := by
  by_cases hk : k < n
  · have h := congrFun (ofList_zipWith_xor hu hv) ⟨k, hk⟩
    simpa [BitString.ofList, Pi.add_apply, Bool.add_eq_xor] using h
  · have hlen : (u.zipWith Bool.xor v).length = n := by simp [hu, hv]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show (u.zipWith Bool.xor v).length ≤ k by omega),
      List.getElem?_eq_none (show u.length ≤ k by omega),
      List.getElem?_eq_none (show v.length ≤ k by omega)]

private theorem length_reduceByBasis_le (basis : List (ℕ × List Bool)) (row : List Bool) :
    (reduceByBasis basis row).length ≤ row.length := by
  induction basis generalizing row with
  | nil => exact le_rfl
  | cons qb rest ih =>
    simp only [reduceByBasis, List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs
    · rw [List.length_zipWith]; exact Nat.min_le_left _ _
    · exact le_rfl

private theorem length_reduceByBasis_eq {n : ℕ} {basis : List (ℕ × List Bool)} {row : List Bool}
    (hbasis : ∀ qb ∈ basis, qb.2.length = n) (hrow : row.length = n) :
    (reduceByBasis basis row).length = n := by
  induction basis generalizing row with
  | nil => exact hrow
  | cons qb rest ih =>
    simp only [reduceByBasis, List.foldl_cons]
    refine ih (fun u hu => hbasis u (List.mem_cons_of_mem _ hu)) ?_
    split_ifs
    · simp [hrow, hbasis qb List.mem_cons_self]
    · exact hrow

private theorem dotProduct_ofList_reduceByBasis {n : ℕ} {basis : List (ℕ × List Bool)}
    {row : List Bool} {s : Fin n → Bool}
    (hbasis : ∀ qb ∈ basis, qb.2.length = n)
    (hortho : ∀ qb ∈ basis, BitString.ofList n qb.2 ⬝ᵥ s = false)
    (hrow : row.length = n) :
    BitString.ofList n (reduceByBasis basis row) ⬝ᵥ s = BitString.ofList n row ⬝ᵥ s := by
  induction basis generalizing row with
  | nil => rfl
  | cons qb rest ih =>
    rw [reduceByBasis, List.foldl_cons, ← reduceByBasis]
    have hqb_len := hbasis qb List.mem_cons_self
    have hqb_orth := hortho qb List.mem_cons_self
    have hstep_len :
        (if row.getD qb.1 false then row.zipWith Bool.xor qb.2 else row).length = n := by
      split_ifs <;> simp [hrow, hqb_len]
    rw [ih (fun u hu => hbasis u (List.mem_cons_of_mem _ hu))
      (fun u hu => hortho u (List.mem_cons_of_mem _ hu)) hstep_len]
    split_ifs
    · rw [ofList_zipWith_xor hrow hqb_len, add_dotProduct, hqb_orth, Bool.add_eq_xor,
        Bool.xor_false]
    · rfl

private theorem getD_reduceByBasis_of_forall_false {n k : ℕ} {basis : List (ℕ × List Bool)}
    {row : List Bool} (hbasis : ∀ qb ∈ basis, qb.2.length = n ∧ qb.2.getD k false = false)
    (hrow : row.length = n) :
    (reduceByBasis basis row).getD k false = row.getD k false := by
  induction basis generalizing row with
  | nil => rfl
  | cons qb rest ih =>
    rw [reduceByBasis, List.foldl_cons, ← reduceByBasis]
    obtain ⟨hlen, hk0⟩ := hbasis qb List.mem_cons_self
    have hstep_len :
        (if row.getD qb.1 false then row.zipWith Bool.xor qb.2 else row).length = n := by
      split_ifs <;> simp [hrow, hlen]
    rw [ih (fun u hu => hbasis u (List.mem_cons_of_mem _ hu)) hstep_len]
    split_ifs
    · rw [getD_zipWith_xor hrow hlen k, hk0, Bool.xor_false]
    · rfl

/-! ### Reduced row-echelon invariant and orthogonal complement -/

/-- Reduced row-echelon invariant: each `(q, b)` has `q < n`, `b.length = n`, `b[q] = true`, and
distinct basis pairs have distinct pivots with `false` at each other's pivot columns. -/
private def IsRREF (n : ℕ) (basis : List (ℕ × List Bool)) : Prop :=
  (∀ qb ∈ basis, qb.1 < n ∧ qb.2.length = n ∧ qb.2.getD qb.1 false = true) ∧
    basis.Pairwise fun qb₁ qb₂ =>
      qb₁.1 ≠ qb₂.1 ∧ qb₁.2.getD qb₂.1 false = false ∧ qb₂.2.getD qb₁.1 false = false

private theorem isRREF_nil (n : ℕ) : IsRREF n [] :=
  ⟨by simp, List.Pairwise.nil⟩

private theorem getD_reduceByBasis_pivot {n : ℕ} {basis : List (ℕ × List Bool)} {row : List Bool}
    (hR : IsRREF n basis) (hrow : row.length = n) :
    ∀ qb ∈ basis, (reduceByBasis basis row).getD qb.1 false = false := by
  induction basis generalizing row with
  | nil => simp
  | cons qb₀ rest ih =>
    obtain ⟨hmem, hpair⟩ := hR
    obtain ⟨hrel, hpair_rest⟩ := List.pairwise_cons.mp hpair
    have hR_rest : IsRREF n rest := ⟨fun u hu => hmem u (List.mem_cons_of_mem _ hu), hpair_rest⟩
    obtain ⟨_, hlen₀, hpiv₀⟩ := hmem qb₀ List.mem_cons_self
    set r₁ := if row.getD qb₀.1 false then row.zipWith Bool.xor qb₀.2 else row
    have hr₁_len : r₁.length = n := by dsimp [r₁]; split_ifs <;> simp [hrow, hlen₀]
    have hr₁_piv : r₁.getD qb₀.1 false = false := by
      dsimp only [r₁]
      by_cases hbit : row.getD qb₀.1 false = true
      · rw [ite_eq_left hbit, getD_zipWith_xor hrow hlen₀ qb₀.1, hbit, hpiv₀, Bool.xor_self]
      · rw [ite_eq_right hbit]
        exact Bool.eq_false_iff.mpr hbit
    intro qb hqb
    rw [reduceByBasis, List.foldl_cons, ← reduceByBasis]
    change (reduceByBasis rest r₁).getD qb.1 false = false
    rcases List.mem_cons.mp hqb with rfl | hqb_rest
    · rw [getD_reduceByBasis_of_forall_false (n := n)
        (fun u hu => ⟨(hmem u (List.mem_cons_of_mem _ hu)).2.1, (hrel u hu).2.2⟩) hr₁_len,
        hr₁_piv]
    · exact ih hR_rest hr₁_len qb hqb_rest

private theorem pairwise_clear_col {n p : ℕ} {r' : List Bool} (hr'_len : r'.length = n)
    {basis : List (ℕ × List Bool)}
    (hlen : ∀ qb ∈ basis, qb.2.length = n)
    (hr'_zero : ∀ qb ∈ basis, r'.getD qb.1 false = false)
    (hpair : basis.Pairwise fun qb₁ qb₂ =>
      qb₁.1 ≠ qb₂.1 ∧ qb₁.2.getD qb₂.1 false = false ∧ qb₂.2.getD qb₁.1 false = false) :
    (basis.map fun qb =>
      (qb.1, if qb.2.getD p false then qb.2.zipWith Bool.xor r' else qb.2)).Pairwise
      fun qb₁ qb₂ =>
        qb₁.1 ≠ qb₂.1 ∧ qb₁.2.getD qb₂.1 false = false ∧ qb₂.2.getD qb₁.1 false = false := by
  induction basis with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hpair
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun u hu => ?_, ih (fun u hu => hlen u (List.mem_cons_of_mem _ hu))
      (fun u hu => hr'_zero u (List.mem_cons_of_mem _ hu)) htl⟩
    obtain ⟨hne, h12, h21⟩ := hrel u hu
    have hhd_len := hlen hd List.mem_cons_self
    have hu_len := hlen u (List.mem_cons_of_mem _ hu)
    have hr_u := hr'_zero u (List.mem_cons_of_mem _ hu)
    have hr_hd := hr'_zero hd List.mem_cons_self
    refine ⟨hne, ?_, ?_⟩
    · by_cases hbit : hd.2.getD p false = true
      · rw [ite_eq_left hbit, getD_zipWith_xor hhd_len hr'_len u.1, h12, hr_u]; rfl
      · rw [ite_eq_right hbit]; exact h12
    · by_cases hbit : u.2.getD p false = true
      · rw [ite_eq_left hbit, getD_zipWith_xor hu_len hr'_len hd.1, h21, hr_hd]; rfl
      · rw [ite_eq_right hbit]; exact h21

private theorem isRREF_rrefInsert {n : ℕ} {basis : List (ℕ × List Bool)} (row : List Bool)
    (hR : IsRREF n basis) : IsRREF n (rrefInsert n basis row) := by
  dsimp only [rrefInsert]
  set r₀ := BitString.listRow n 0 row
  have hr₀_len : r₀.length = n := BitString.length_listRow n 0 row
  set r' := reduceByBasis basis r₀
  have hr'_len : r'.length = n :=
    length_reduceByBasis_eq (fun qb hqb => (hR.1 qb hqb).2.1) hr₀_len
  have hr'_piv : ∀ qb ∈ basis, r'.getD qb.1 false = false :=
    getD_reduceByBasis_pivot hR hr₀_len
  cases hfind : (List.range n).find? fun p => r'.getD p false with
  | none => exact hR
  | some p =>
    simp only [Option.elim_some]
    obtain ⟨hp_mem, hp_true⟩ := mem_of_find?_eq_some hfind
    have hp_lt : p < n := List.mem_range.mp hp_mem
    refine ⟨fun qb hqb => ?_, List.pairwise_cons.mpr ⟨fun qb hqb => ?_,
      pairwise_clear_col hr'_len (fun u hu => (hR.1 u hu).2.1) hr'_piv hR.2⟩⟩
    · rcases List.mem_cons.mp hqb with rfl | hmem
      · exact ⟨hp_lt, hr'_len, hp_true⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨hu_lt, hu_len, hu_piv⟩ := hR.1 u hu
        refine ⟨hu_lt, by split_ifs <;> simp [hu_len, hr'_len], ?_⟩
        by_cases hbit : u.2.getD p false = true
        · rw [ite_eq_left hbit, getD_zipWith_xor hu_len hr'_len u.1, hu_piv, hr'_piv u hu]; rfl
        · rw [ite_eq_right hbit]; exact hu_piv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hqb
      obtain ⟨_, hu_len, _⟩ := hR.1 u hu
      have hp_ne : p ≠ u.1 := fun heq => by
        rw [heq, hr'_piv u hu] at hp_true; cases hp_true
      refine ⟨hp_ne, hr'_piv u hu, ?_⟩
      by_cases hbit : u.2.getD p false = true
      · rw [ite_eq_left hbit, getD_zipWith_xor hu_len hr'_len p, hbit, hp_true]; rfl
      · rw [ite_eq_right hbit]; exact Bool.eq_false_iff.mpr hbit

private theorem ortho_rrefInsert_iff {n : ℕ} {basis : List (ℕ × List Bool)} (row : List Bool)
    (hR : IsRREF n basis) (s : Fin n → Bool) :
    (∀ qb ∈ rrefInsert n basis row, BitString.ofList n qb.2 ⬝ᵥ s = false) ↔
      (BitString.ofList n row ⬝ᵥ s = false ∧
        ∀ qb ∈ basis, BitString.ofList n qb.2 ⬝ᵥ s = false) := by
  dsimp only [rrefInsert]
  set r₀ := BitString.listRow n 0 row
  have hr₀_len : r₀.length = n := BitString.length_listRow n 0 row
  have hr₀_ofList : BitString.ofList n r₀ = BitString.ofList n row := by
    dsimp only [r₀]
    rw [BitString.listRow_zero, BitString.ofList_ofFn]
  set r' := reduceByBasis basis r₀
  have hr'_len : r'.length = n :=
    length_reduceByBasis_eq (fun qb hqb => (hR.1 qb hqb).2.1) hr₀_len
  cases hfind : (List.range n).find? fun p => r'.getD p false with
  | none =>
    simp only [Option.elim_none]
    have hr'_zero : BitString.ofList n r' = 0 := by
      funext ⟨j, hj⟩
      simp only [BitString.ofList, Pi.zero_apply, Bool.zero_eq_false]
      by_contra htrue
      have hj_true : r'.getD j false = true := Bool.eq_true_of_not_eq_false htrue
      exact absurd hj_true (List.find?_eq_none.mp hfind j (List.mem_range.mpr hj))
    refine ⟨fun hall => ⟨?_, hall⟩, fun ⟨_, hall⟩ => hall⟩
    have hdot := dotProduct_ofList_reduceByBasis (fun qb hqb => (hR.1 qb hqb).2.1) hall hr₀_len
    rw [hr'_zero, zero_dotProduct, Bool.zero_eq_false, hr₀_ofList] at hdot
    exact hdot.symm
  | some p =>
    simp only [Option.elim_some, List.forall_mem_cons, List.forall_mem_map]
    refine ⟨fun ⟨hr'_orth, hmapped⟩ => ?_, fun ⟨hrow_orth, hbasis_orth⟩ => ?_⟩
    · have hbasis_orth : ∀ qb ∈ basis, BitString.ofList n qb.2 ⬝ᵥ s = false := by
        intro qb hqb
        have hm := hmapped qb hqb
        have hqb_len := (hR.1 qb hqb).2.1
        split_ifs at hm
        · rw [ofList_zipWith_xor hqb_len hr'_len, add_dotProduct, hr'_orth,
            Bool.add_eq_xor, Bool.xor_false] at hm
          exact hm
        · exact hm
      have hdot := dotProduct_ofList_reduceByBasis
        (fun qb hqb => (hR.1 qb hqb).2.1) hbasis_orth hr₀_len
      rw [hr'_orth, hr₀_ofList] at hdot
      exact ⟨hdot.symm, hbasis_orth⟩
    · have hdot := dotProduct_ofList_reduceByBasis
        (fun qb hqb => (hR.1 qb hqb).2.1) hbasis_orth hr₀_len
      rw [hr₀_ofList, hrow_orth] at hdot
      refine ⟨hdot, fun qb hqb => ?_⟩
      have hqb_len := (hR.1 qb hqb).2.1
      split_ifs
      · rw [ofList_zipWith_xor hqb_len hr'_len, add_dotProduct, hbasis_orth qb hqb, hdot,
          Bool.add_eq_xor, Bool.xor_self]
      · exact hbasis_orth qb hqb

private theorem isRREF_rrefBasis (n : ℕ) (rows : List (List Bool)) :
    IsRREF n (rrefBasis n rows) := by
  unfold rrefBasis
  have hgen : ∀ (basis : List (ℕ × List Bool)), IsRREF n basis →
      IsRREF n (rows.foldl (rrefInsert n) basis) := by
    induction rows with
    | nil => intro basis hR; exact hR
    | cons r rs ih => intro basis hR; exact ih _ (isRREF_rrefInsert r hR)
  exact hgen [] (isRREF_nil n)

private theorem ortho_rrefBasis_iff (n : ℕ) (rows : List (List Bool)) (s : Fin n → Bool) :
    (∀ qb ∈ rrefBasis n rows, BitString.ofList n qb.2 ⬝ᵥ s = false) ↔
      ∀ row ∈ rows, BitString.ofList n row ⬝ᵥ s = false := by
  unfold rrefBasis
  have hgen : ∀ (basis : List (ℕ × List Bool)), IsRREF n basis →
      ((∀ qb ∈ rows.foldl (rrefInsert n) basis, BitString.ofList n qb.2 ⬝ᵥ s = false) ↔
        ((∀ row ∈ rows, BitString.ofList n row ⬝ᵥ s = false) ∧
          ∀ qb ∈ basis, BitString.ofList n qb.2 ⬝ᵥ s = false)) := by
    induction rows with
    | nil => intro basis _; simp
    | cons r rs ih =>
      intro basis hR
      simp only [List.foldl_cons, List.forall_mem_cons]
      rw [ih _ (isRREF_rrefInsert r hR), ortho_rrefInsert_iff r hR s]
      tauto
  simpa using hgen [] (isRREF_nil n)

/-! ### Kernel characterization from `IsRREF` -/

private theorem nodup_pivots_of_isRREF {n : ℕ} {basis : List (ℕ × List Bool)}
    (hR : IsRREF n basis) : (basis.map Prod.fst).Nodup := by
  induction basis with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hR.2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih ⟨fun w hw => hR.1 w (List.mem_cons_of_mem _ hw), htl⟩⟩
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
    exact (hrel u hu).1 heq.symm

private theorem isRREF_eq_of_fst_eq {n : ℕ} {basis : List (ℕ × List Bool)}
    (hR : IsRREF n basis) {u v : ℕ × List Bool} (hu : u ∈ basis) (hv : v ∈ basis)
    (heq : u.1 = v.1) : u = v := by
  induction basis with
  | nil => simp at hu
  | cons hd tl ih =>
    obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hR.2
    rcases List.mem_cons.mp hu with rfl | hu_tl <;> rcases List.mem_cons.mp hv with rfl | hv_tl
    · rfl
    · exact absurd heq (hrel v hv_tl).1
    · exact absurd heq.symm (hrel u hu_tl).1
    · exact ih ⟨fun w hw => hR.1 w (List.mem_cons_of_mem _ hw), htl⟩ hu_tl hv_tl

private theorem isRREF_off_diag {n : ℕ} {basis : List (ℕ × List Bool)}
    (hR : IsRREF n basis) {u v : ℕ × List Bool} (hu : u ∈ basis) (hv : v ∈ basis)
    (hne : u.1 ≠ v.1) : u.2.getD v.1 false = false := by
  induction basis with
  | nil => simp at hu
  | cons hd tl ih =>
    obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hR.2
    rcases List.mem_cons.mp hu with rfl | hu_tl <;> rcases List.mem_cons.mp hv with rfl | hv_tl
    · exact absurd rfl hne
    · exact (hrel v hv_tl).2.1
    · exact (hrel u hu_tl).2.2
    · exact ih ⟨fun w hw => hR.1 w (List.mem_cons_of_mem _ hw), htl⟩ hu_tl hv_tl

private theorem length_le_of_isRREF {n : ℕ} {basis : List (ℕ × List Bool)}
    (hR : IsRREF n basis) : basis.length ≤ n := by
  have hnd := nodup_pivots_of_isRREF hR
  have hsub : (basis.map Prod.fst).toFinset ⊆ Finset.range n := by
    intro q hq
    obtain ⟨qb, hqb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact Finset.mem_range.mpr (hR.1 qb hqb).1
  calc
    basis.length = (basis.map Prod.fst).length := (List.length_map _).symm
    _ = #(basis.map Prod.fst).toFinset := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ #(Finset.range n) := Finset.card_le_card hsub
    _ = n := Finset.card_range n

private theorem exists_nonzero_ortho_iff_length_lt {n : ℕ} {basis : List (ℕ × List Bool)}
    (hR : IsRREF n basis) :
    (∃ s : Fin n → Bool, s ≠ 0 ∧ ∀ qb ∈ basis, BitString.ofList n qb.2 ⬝ᵥ s = false) ↔
      basis.length < n := by
  classical
  have hnd := nodup_pivots_of_isRREF hR
  have hsub : (basis.map Prod.fst).toFinset ⊆ Finset.range n := by
    intro q hq
    obtain ⟨qb, hqb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact Finset.mem_range.mpr (hR.1 qb hqb).1
  have hcard_eq : #(basis.map Prod.fst).toFinset = basis.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  constructor
  · rintro ⟨s, hs_ne, hall⟩
    by_contra hnot_lt
    have hlen_eq : basis.length = n := le_antisymm (length_le_of_isRREF hR) (not_lt.mp hnot_lt)
    have hset_eq : (basis.map Prod.fst).toFinset = Finset.range n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, Finset.card_range, hlen_eq])
    apply hs_ne
    funext i
    have hi_mem : i.val ∈ (basis.map Prod.fst).toFinset := by
      rw [hset_eq]; exact Finset.mem_range.mpr i.isLt
    obtain ⟨qb, hqb, hqb_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi_mem)
    have hunit : BitString.ofList n qb.2 = Pi.single i true := by
      funext j
      by_cases hij : j = i
      · subst hij
        simpa [BitString.ofList, ← hqb_eq] using (hR.1 qb hqb).2.2
      · have hj_mem : j.val ∈ (basis.map Prod.fst).toFinset := by
          rw [hset_eq]; exact Finset.mem_range.mpr j.isLt
        obtain ⟨qb', hqb', hqb'_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hj_mem)
        have hne : qb.1 ≠ qb'.1 := by
          rw [hqb_eq, hqb'_eq]; exact fun h => hij (Fin.ext h.symm)
        have hoff := isRREF_off_diag hR hqb hqb' hne
        rw [hqb'_eq] at hoff
        rw [BitString.ofList, hoff, Pi.single_eq_of_ne hij, Bool.zero_eq_false]
    have hdot := hall qb hqb
    rw [hunit, dotProduct, Finset.sum_eq_single i
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at hdot
    simpa [Bool.mul_eq_and, Bool.zero_eq_false] using hdot
  · intro hlt
    have hnot_sub : ¬Finset.range n ⊆ (basis.map Prod.fst).toFinset := by
      intro hrev
      have := Finset.card_le_card hrev
      rw [Finset.card_range, hcard_eq] at this
      omega
    obtain ⟨p₀, hp₀_range, hp₀_not⟩ := Finset.not_subset.mp hnot_sub
    have hp₀ : p₀ < n := Finset.mem_range.mp hp₀_range
    have hp₀_ne : ∀ qb ∈ basis, qb.1 ≠ p₀ := by
      intro qb hqb heq
      apply hp₀_not
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨qb, hqb, heq⟩
    let s : Fin n → Bool := fun i =>
      if h : ∃ b, (i.val, b) ∈ basis then h.choose.getD p₀ false
      else decide (i.val = p₀)
    have hs_p₀ : s ⟨p₀, hp₀⟩ = true := by
      have hno : ¬∃ b, (p₀, b) ∈ basis := fun ⟨b, hb⟩ => hp₀_ne (p₀, b) hb rfl
      simp [s, hno]
    refine ⟨s, ⟨fun hs0 => (by rw [hs0] at hs_p₀; cases hs_p₀), fun qb hqb => ?_⟩⟩
    obtain ⟨hq_lt, _, hq_piv⟩ := hR.1 qb hqb
    set i₁ : Fin n := ⟨qb.1, hq_lt⟩
    set i₀ : Fin n := ⟨p₀, hp₀⟩
    have hi_ne : i₁ ≠ i₀ := fun heq => hp₀_ne qb hqb (congrArg Fin.val heq)
    have hs_i₁ : s i₁ = qb.2.getD p₀ false := by
      have hex : ∃ b, (qb.1, b) ∈ basis := ⟨qb.2, hqb⟩
      have hch_eq : (qb.1, hex.choose) = qb := isRREF_eq_of_fst_eq hR hex.choose_spec hqb rfl
      have hb_eq : hex.choose = qb.2 := by simpa using congrArg Prod.snd hch_eq
      simp [s, i₁, hex, hb_eq]
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {i₁, i₀}) fun j _ hj => ?_,
      Finset.sum_pair hi_ne]
    · simp only [BitString.ofList, i₁, i₀, hq_piv, hs_i₁, hs_p₀, Bool.mul_eq_and,
        Bool.true_and, Bool.and_true, BooleanRing.add_self, Bool.zero_eq_false]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      obtain ⟨hne₁, hne₀⟩ := hj
      by_cases hex : ∃ b, (j.val, b) ∈ basis
      · have hoff : qb.2.getD j.val false = false :=
          isRREF_off_diag hR hqb hex.choose_spec fun heq => hne₁ (Fin.ext heq.symm)
        rw [BitString.ofList, hoff, Bool.mul_eq_and, Bool.false_and, Bool.zero_eq_false]
      · have hj_ne_p₀ : j.val ≠ p₀ := fun heq => hne₀ (Fin.ext heq)
        have hsj : s j = false := by simp [s, hex, hj_ne_p₀]
        rw [hsj, Bool.mul_eq_and, Bool.and_false, Bool.zero_eq_false]

/-- **`hasKernel` characterizes existence of a nonzero vector orthogonal to every row.** -/
theorem hasKernel_ofFn_iff {m n : ℕ} (zs : Fin m × Fin n → Bool) :
    hasKernel m n (List.ofFn (zs ∘ finProdFinEquiv.symm)) = true ↔
      ∃ s : Fin n → Bool, s ≠ 0 ∧ ∀ r : Fin m, Function.curry zs r ⬝ᵥ s = false := by
  have hrows : BitString.listRows m n (List.ofFn (zs ∘ finProdFinEquiv.symm)) =
      List.ofFn fun r : Fin m => List.ofFn (Function.curry zs r) := by
    rw [BitString.listRows_ofFn]
    refine List.ofFn_inj.mpr (funext fun r => List.ofFn_inj.mpr (funext fun j => ?_))
    simp [BitString.block]
  simp only [hasKernel, decide_eq_true_eq,
    ← exists_nonzero_ortho_iff_length_lt (isRREF_rrefBasis n _), ortho_rrefBasis_iff, hrows,
    List.forall_mem_ofFn_iff, BitString.ofList_ofFn]

/-! ### Polynomial-time certificate -/

private abbrev encPivotRow : (ℕ × List Bool) ↪ List Bool := encProd encUnary encBits

private abbrev encBasis : List (ℕ × List Bool) ↪ List Bool := encList encPivotRow

private theorem length_encBasis_map_clear (p : ℕ) (r' : List Bool)
    (basis : List (ℕ × List Bool)) :
    (encBasis (basis.map fun qb =>
      (qb.1, if qb.2.getD p false then qb.2.zipWith Bool.xor r' else qb.2))).length ≤
      (encBasis basis).length := by
  induction basis with
  | nil => rfl
  | cons qb tl ih =>
    simp only [encBasis, encPivotRow, List.map_cons, encList_cons, List.length_append,
      length_delimit, length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at ih ⊢
    have hrow : (if qb.2.getD p false then qb.2.zipWith Bool.xor r' else qb.2).length ≤
        qb.2.length := by
      split_ifs
      · rw [List.length_zipWith]; exact Nat.min_le_left _ _
      · exact le_rfl
    omega

private theorem computableInPolyTime_reduceByBasis :
    ComputableInPolyTime (fun p : List (ℕ × List Bool) × List Bool => reduceByBasis p.1 p.2)
      (encProd encBasis encBits) encBits := by
  apply ComputableInPolyTime.foldl_of_bounded_growth
    (encA := encPivotRow) (encB := encBits) (encL := encBasis) (growth := 0)
  · exact ComputableInPolyTime.fst encBasis encBits
  · exact ComputableInPolyTime.snd encBasis encBits
  · have hr := ComputableInPolyTime.fst encBits encPivotRow
    have hqb := ComputableInPolyTime.snd encBits encPivotRow
    have hq := (ComputableInPolyTime.fst encUnary encBits).comp hqb
    have hb := (ComputableInPolyTime.snd encUnary encBits).comp hqb
    exact (ComputableInPolyTime.bitsGetDWithInput hr hq false).ite
      (ComputableInPolyTime.bitsZipWithInput Bool.xor hr hb) hr
  · rintro r ⟨q, b⟩
    simp only [encBits_apply, Nat.add_zero]
    split_ifs
    · rw [List.length_zipWith]; exact Nat.min_le_left _ _
    · exact le_rfl

private theorem computableInPolyTime_rrefInsert :
    ComputableInPolyTime
      (fun x : (ℕ × List (ℕ × List Bool)) × List Bool => rrefInsert x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary encBasis) encBits) encBasis := by
  let encIn := encProd (encProd encUnary encBasis) encBits
  have hn : ComputableInPolyTime (fun x : (ℕ × List (ℕ × List Bool)) × List Bool => x.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBasis).comp (ComputableInPolyTime.fst _ _)
  have hbasis : ComputableInPolyTime (fun x : (ℕ × List (ℕ × List Bool)) × List Bool => x.1.2)
      encIn encBasis :=
    (ComputableInPolyTime.snd encUnary encBasis).comp (ComputableInPolyTime.fst _ _)
  have hrow : ComputableInPolyTime (fun x : (ℕ × List (ℕ × List Bool)) × List Bool => x.2)
      encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hr₀ := ComputableInPolyTime.bitsRowWithInput hn (.const 0) hrow
  have hr' := computableInPolyTime_reduceByBasis.comp (hbasis.prod hr₀)
  have hpiv : ComputableInPolyTime
      (fun x => (List.range x.1.1).find? fun p =>
        (reduceByBasis x.1.2 (BitString.listRow x.1.1 0 x.2)).getD p false)
      encIn (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hn)
      (ComputableInPolyTime.bitsGetDWithInput
        (hr'.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.snd encIn encUnary) false)
  refine ComputableInPolyTime.optionElimWithInput hpiv hbasis ?_
  let encXP := encProd encIn encUnary
  have hxp_x := ComputableInPolyTime.fst encIn encUnary
  have hxp_p := ComputableInPolyTime.snd encIn encUnary
  have hhead : ComputableInPolyTime
      (fun xp : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ =>
        (xp.2, reduceByBasis xp.1.1.2 (BitString.listRow xp.1.1.1 0 xp.1.2)))
      encXP encPivotRow :=
    hxp_p.prod (hr'.comp hxp_x)
  have htail : ComputableInPolyTime
      (fun xp : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ =>
        xp.1.1.2.map fun qb =>
          (qb.1,
            if qb.2.getD xp.2 false then
              qb.2.zipWith Bool.xor
                (reduceByBasis xp.1.1.2 (BitString.listRow xp.1.1.1 0 xp.1.2))
            else qb.2))
      encXP encBasis := by
    refine ComputableInPolyTime.mapWithInput (hbasis.comp hxp_x) ?_
    have hm_xp := ComputableInPolyTime.fst encXP encPivotRow
    have hm_qb := ComputableInPolyTime.snd encXP encPivotRow
    have hm_q := (ComputableInPolyTime.fst encUnary encBits).comp hm_qb
    have hm_b := (ComputableInPolyTime.snd encUnary encBits).comp hm_qb
    have hm_p := hxp_p.comp hm_xp
    have hm_r' := (hr'.comp hxp_x).comp hm_xp
    exact hm_q.prod ((ComputableInPolyTime.bitsGetDWithInput hm_b hm_p false).ite
      (ComputableInPolyTime.bitsZipWithInput Bool.xor hm_b hm_r') hm_b)
  exact (ComputableInPolyTime.cons encPivotRow).comp (hhead.prod htail)

private theorem computableInPolyTime_rrefBasis :
    ComputableInPolyTime (fun x : ℕ × List (List Bool) => rrefBasis x.1 x.2)
      (encProd encUnary (encList encBits)) encBasis := by
  let encIn := encProd encUnary (encList encBits)
  apply ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encIn) (encA := encBits) (encB := encBasis) (encL := encList encBits)
    (encP := encUnary) (par := Prod.fst) (list := Prod.snd) (init := fun _ => [])
    (step := rrefInsert)
    (ComputableInPolyTime.fst encUnary (encList encBits))
    (ComputableInPolyTime.snd encUnary (encList encBits))
    (.const [])
    computableInPolyTime_rrefInsert
    (growth := fun x => 6 * x.1 + 3)
  · refine PolyBounded.of_forall_le 6 1 fun x => ?_
    dsimp only [encIn]
    simp only [length_encProd, encUnary_apply, List.length_replicate, pow_one]
    omega
  · intro x state value _
    dsimp only [rrefInsert]
    set r' := reduceByBasis state (BitString.listRow x.1 0 value)
    have hr'_le : r'.length ≤ x.1 :=
      (length_reduceByBasis_le _ _).trans_eq (BitString.length_listRow x.1 0 value)
    cases hfind : (List.range x.1).find? fun p => r'.getD p false with
    | none => simp only [Option.elim_none]; omega
    | some p =>
      have hp_lt : p < x.1 := List.mem_range.mp (mem_of_find?_eq_some hfind).1
      have hmap := length_encBasis_map_clear p r' state
      simp only [encBasis, encPivotRow] at hmap
      simp only [Option.elim_some, encBasis, encPivotRow, encList_cons, List.length_append,
        length_delimit, length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
      omega

/-- **`hasKernel` is computable in polynomial time** from `(m, n)` in unary and the flat bit
list. -/
theorem computableInPolyTime_hasKernel :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => hasKernel x.1.1 x.1.2 x.2)
      (encProd (encProd encUnary encUnary) encBits) encBool := by
  let encIn := encProd (encProd encUnary encUnary) encBits
  have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => x.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => x.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hbits : ComputableInPolyTime (fun x : (ℕ × ℕ) × List Bool => x.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hrows := ComputableInPolyTime.bitsRowsWithInput hm hn hbits
  have hbasis := computableInPolyTime_rrefBasis.comp (hn.prod hrows)
  have hlen : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List Bool =>
        (rrefBasis x.1.2 (BitString.listRows x.1.1 x.1.2 x.2)).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encPivotRow).comp hbasis
  exact ComputableInPolyTime.unary_lt.comp (hlen.prod hn)

end Cslib.Complexity.GF2Rank
