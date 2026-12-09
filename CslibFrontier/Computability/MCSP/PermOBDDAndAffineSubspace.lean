/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Foundations.Data.BitString.AffineSubspace
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Computability.Kolmogorov.MKtP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard

/-!
# Polynomial-Time Word-RAM Algorithms for Unknown-Order OBDD, Affine-Subspace, and Linear-Junta MCSP

This module establishes deterministic polynomial-time (in truth-table length `N = 2 ^ n`)
Word-RAM decision procedures, `Complexity.P MCSP.encInstance` memberships, and constructive
`Cslib.Kolmogorov.levinKt` upper bounds for four restricted MCSP variants on total truth tables:

1. **Unknown-order 1-pass layered OBDD width MCSP (`PermOBDDWidthMCSP`)**: decided on the standard
   Word-RAM in `O((n + 1) * 3 ^ n) = O(N ^ (log₂ 3) * log N)` instructions via bottom-up canonical
   subfunction hashing across all `3 ^ n` subcubes and subset dynamic programming (after
   Friedman–Supowit 1990 and Sieling–Wegener 1993).
2. **Unknown-order 1-pass reduced OBDD node-count MCSP (`PermOBDDReducedNodeMCSP`)**: decided in
   `O((n + 1) * 3 ^ n)` instructions over the same canonical subcube table, counting non-redundant
   Bryant decision nodes at each level without conflating layered width and reduced node count.
3. **Affine-subspace indicator MCSP (`AffineSubspaceMCSP`)**: decided in `O(2 ^ n) = O(N)`
   instructions (`UniformLinearTime`) via incremental coset doubling over `𝔽₂ⁿ`.
4. **Linear-junta dimension MCSP (`LinearJuntaDimMCSP`)**: decided in `O((n + 1) * 2 ^ n)`
   instructions via offset-unsigned in-place Fast Walsh–Hadamard Transform (`FWHT`) and incremental
   `𝔽₂` pivot elimination on the Walsh support, using the Fourier duality identity
   `invarianceSubspace f = orthogonal (span {γ | wht f γ ≠ 0})` [ODonnell2014].

## Main definitions

* `Cslib.MCSP.PermOBDDAndAffineSubspace.encodeMCSPWords`,
  `Cslib.MCSP.PermOBDDAndAffineSubspace.outReg`: Word-RAM input encoding and output register.
* `Cslib.MCSP.reducedOBDDNodes`: Bryant reduced OBDD non-redundant decision-node count in standard
  variable order.
* `Cslib.MCSP.invarianceSubspace`: the `𝔽₂`-subspace of translational periods of a Boolean function.
* `Cslib.MCSP.PermOBDDWidthMCSP`, `Cslib.MCSP.PermOBDDReducedNodeMCSP`,
  `Cslib.MCSP.AffineSubspaceMCSP`, `Cslib.MCSP.LinearJuntaDimMCSP`: the four restricted MCSP sets.
* `Cslib.MCSP.permOBDDWidthCode`, `Cslib.MCSP.permOBDDReducedNodeCode`,
  `Cslib.MCSP.affineSubspaceCosetCode`, `Cslib.MCSP.linearJuntaFWHTCode`: structured Word-RAM
  deciders.

## Main results

* `Cslib.MCSP.permOBDDWidthCode_answers`, `Cslib.MCSP.permOBDDReducedNodeCode_answers`:
  checked `O((n + 1) * 3 ^ n)` Word-RAM deciders for unknown-order 1-pass OBDD width and reduced
  node count.
* `Cslib.MCSP.affineSubspaceCosetCode_answers`, `Cslib.MCSP.affineSubspaceMCSP_uniformLinearTime`:
  checked `O(2 ^ n)` coset-doubling Word-RAM decider for `AffineSubspaceMCSP`.
* `Cslib.MCSP.linearJuntaFWHTCode_answers`: checked `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot
  Word-RAM decider for `LinearJuntaDimMCSP`.
* `Cslib.MCSP.permOBDDWidthMCSP_mem_P`, `Cslib.MCSP.permOBDDReducedNodeMCSP_mem_P`,
  `Cslib.MCSP.affineSubspaceMCSP_mem_P`, `Cslib.MCSP.linearJuntaDimMCSP_mem_P`:
  all four problems belong to `Complexity.P MCSP.encInstance`.
* `Cslib.MCSP.exists_const_levinKt_le_of_mem_permOBDDWidthMCSP`,
  `Cslib.MCSP.exists_const_levinKt_le_of_mem_affineSubspaceMCSP`:
  constructive `levinKt` upper bounds for unknown-order OBDDs and affine subspaces.

## References

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [V. Kabanets, J.-Y. Cai, *Circuit minimization problem*][KabanetsCai2000]
* [L. A. Levin, *Universal sequential search problems*][Levin1973]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BranchingPrograms Cslib.BitString Cslib.Kolmogorov
open Cslib.WordRAM Turing.MultiTapeTM Cslib.Complexity

/-! ### Public problem definitions and Word-RAM input encoding -/

namespace PermOBDDAndAffineSubspace

/-- Word-RAM input word list for an `MCSP.Instance`: `[x.arity, x.threshold]` followed by the
`2 ^ x.arity` truth-table entries in `{0, 1}` in `BitString.equivFin` order. -/
@[expose] def encodeMCSPWords (x : MCSP.Instance) : List ℕ :=
  x.arity :: x.threshold :: List.ofFn fun i : Fin (2 ^ x.arity) => (x.table i).toNat

/-- Canonical output register (register `0`) for Word-RAM MCSP deciders. -/
abbrev outReg {r : ℕ} : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩

end PermOBDDAndAffineSubspace

open PermOBDDAndAffineSubspace

/-- Number of non-redundant Bryant reduced OBDD decision nodes of `g : BooleanFunction n` in the
standard variable order `0, 1, …, n - 1`: at each level `i`, count distinct subfunctions obtained
by fixing coordinates `< i` that genuinely depend on coordinate `i`. -/
@[expose] def reducedOBDDNodes {n : ℕ} (g : BooleanFunction n) : ℕ :=
  ∑ i : Fin n,
    ((subfunctions g (Finset.univ.filter fun j : Fin n => i.val ≤ j.val)).filter
      fun h => ∃ x : BitString n,
        h (Function.update x i false) ≠ h (Function.update x i true)).card

/-- The `𝔽₂`-subspace of translational invariance periods `{δ | ∀ x, f (x + δ) = f x}` of a
Boolean function `f : BooleanFunction n`. -/
@[expose] def invarianceSubspace {n : ℕ} (f : BooleanFunction n) :
    Submodule Bool (BitString n) where
  carrier := {δ | ∀ x : BitString n, f (x + δ) = f x}
  add_mem' {δ₁ δ₂} h₁ h₂ x := by rw [← add_assoc, h₂, h₁]
  zero_mem' x := by rw [add_zero]
  smul_mem' c {δ} hδ x := by
    cases c
    · change f (x + (0 : Bool) • δ) = f x
      rw [zero_smul, add_zero]
    · change f (x + (1 : Bool) • δ) = f x
      rw [one_smul, hδ]

/-- **Unknown-Order 1-Pass Layered OBDD Width MCSP (`PermOBDDWidthMCSP`)**: instances `(n, T, w)`
for which some variable permutation `π : Equiv.Perm (Fin n)` admits a canonical
`ReadOnceProgram n (Fin w) Bool` computing `x ↦ T (x ∘ π)` (after Friedman–Supowit 1990 and
Sieling–Wegener 1993). -/
@[expose] def PermOBDDWidthMCSP : Set MCSP.Instance :=
  {x | ∃ (π : Equiv.Perm (Fin x.arity)) (P : ReadOnceProgram x.arity (Fin x.threshold) Bool),
    ∀ a : BitString x.arity, P.eval (a ∘ π) = x.function a}

/-- **Unknown-Order 1-Pass Reduced OBDD Node-Count MCSP (`PermOBDDReducedNodeMCSP`)**: instances
`(n, T, s)` admitting a variable permutation `π : Equiv.Perm (Fin n)` under which the Bryant
reduced OBDD of `x.function ∘ (· ∘ π.symm)` has at most `s` non-redundant decision nodes
(after Friedman–Supowit 1990). -/
@[expose] def PermOBDDReducedNodeMCSP : Set MCSP.Instance :=
  {x | ∃ π : Equiv.Perm (Fin x.arity),
    reducedOBDDNodes (fun a => x.function (a ∘ π.symm)) ≤ x.threshold}

/-- **Affine Subspace Indicator MCSP (`AffineSubspaceMCSP`)**: instances `(n, T, s)` whose `true`
set `{a | x.function a = true}` is a non-empty `AffineSubspace Bool (BitString n)` of codimension
`n - Module.finrank Bool A.direction ≤ s`. -/
@[expose] def AffineSubspaceMCSP : Set MCSP.Instance :=
  {x | ∃ A : AffineSubspace Bool (BitString x.arity),
    (A : Set (BitString x.arity)).Nonempty ∧
      x.arity - Module.finrank Bool A.direction ≤ x.threshold ∧
      ∀ a : BitString x.arity, (x.function a = true ↔ a ∈ A)}

/-- **Linear-Junta Dimension MCSP (`LinearJuntaDimMCSP`)**: instances `(n, T, k)` factoring through
an `𝔽₂`-linear map of rank at most `k` (`n - finrank Bool (invarianceSubspace x.function) ≤ k`). -/
@[expose] def LinearJuntaDimMCSP : Set MCSP.Instance :=
  {x | x.arity - Module.finrank Bool (invarianceSubspace x.function) ≤ x.threshold}

/-! ### Section 1: Word-RAM input layout and bitmask / submask arithmetic -/

private theorem encodeMCSPWords_length (x : MCSP.Instance) :
    (encodeMCSPWords x).length = 2 ^ x.arity + 2 := by
  simp [encodeMCSPWords]

private theorem init_mem_one {r : ℕ} (x : MCSP.Instance) :
    (Data.init (encodeMCSPWords x) : Data r).mem 1 = x.arity := by
  simp [Data.init, encodeMCSPWords]

private theorem init_mem_two {r : ℕ} (x : MCSP.Instance) :
    (Data.init (encodeMCSPWords x) : Data r).mem 2 = x.threshold := by
  simp [Data.init, encodeMCSPWords]

private theorem init_mem_table {r : ℕ} (x : MCSP.Instance) {j : ℕ} (hj : j < 2 ^ x.arity) :
    (Data.init (encodeMCSPWords x) : Data r).mem (3 + j) = (x.table ⟨j, hj⟩).toNat := by
  have hsub : 3 + j - 1 = j + 2 := by omega
  simp only [Data.init, show 3 + j ≠ 0 by omega, ↓reduceIte, hsub, encodeMCSPWords,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_ofFn, hj, ↓reduceDIte,
    Option.getD_some]

private theorem init_mem_of_ge {r : ℕ} (x : MCSP.Instance) {a : ℕ} (ha : 2 ^ x.arity + 3 ≤ a) :
    (Data.init (encodeMCSPWords x) : Data r).mem a = 0 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have ha0 : a ≠ 0 := by omega
  have hlen : (encodeMCSPWords x).length ≤ a - 1 := by
    rw [encodeMCSPWords_length]; omega
  simp only [Data.init, ha0, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hlen, Option.getD_none]

/-- Splitting bit tests across `a + b * 2 ^ k` when `a < 2 ^ k`. -/
private theorem testBit_add_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (t : ℕ) :
    (a + b * 2 ^ k).testBit t = if t < k then a.testBit t else b.testBit (t - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with ht
  · have hsplit : 2 ^ k = 2 ^ (k - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht.le]
    have hdiv : (a + b * 2 ^ k) / 2 ^ t = a / 2 ^ t + b * 2 ^ (k - t) := by
      rw [hsplit, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
    have hpow2 : 2 ∣ 2 ^ (k - t) := dvd_pow_self 2 (by omega)
    obtain ⟨c, hc⟩ := hpow2
    rw [hdiv, hc, show b * (2 * c) = 2 * (b * c) by ring, Nat.add_mul_mod_self_left,
      ← Nat.testBit_eq_decide_div_mod_eq]
  · have hle : k ≤ t := Nat.le_of_not_lt ht
    have hsplit : 2 ^ t = 2 ^ k * 2 ^ (t - k) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    have hdiv : (a + b * 2 ^ k) / 2 ^ t = b / 2 ^ (t - k) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv, ← Nat.testBit_eq_decide_div_mod_eq]

/-- Interpret the lowest `n` bits of a natural number as a subset of `Fin n`. -/
private def maskToFinset {n : ℕ} (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => m.testBit i.val

/-- Encode a subset `S : Finset (Fin n)` as its `n`-bit integer bitmask. -/
private def finsetToMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private theorem sum_two_pow_fin (n : ℕ) : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

private theorem finsetToMask_lt {n : ℕ} (S : Finset (Fin n)) :
    finsetToMask S < 2 ^ n := by
  have hle : finsetToMask S ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [sum_two_pow_fin] at hle
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem testBit_val_equivFin_of_ge {n : ℕ} (a : BitString n) {k : ℕ} (hk : n ≤ k) :
    (BitString.equivFin n a : ℕ).testBit k = false :=
  Nat.testBit_lt_two_pow ((BitString.equivFin n a).isLt.trans_le
    (Nat.pow_le_pow_right Nat.two_pos hk))

private theorem finsetToMask_eq_val_equivFin {n : ℕ} (S : Finset (Fin n)) :
    finsetToMask S = (BitString.equivFin n (fun i => decide (i ∈ S)) : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, finsetToMask]
  have hterm : ∀ i : Fin n,
      (decide (i ∈ S)).toNat * 2 ^ i.val = if i ∈ S then 2 ^ i.val else 0 := by
    intro i; by_cases hi : i ∈ S <;> simp [hi]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]

private theorem testBit_finsetToMask {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (finsetToMask S).testBit i.val = decide (i ∈ S) := by
  rw [finsetToMask_eq_val_equivFin, BitString.testBit_equivFin]

private theorem maskToFinset_finsetToMask {n : ℕ} (S : Finset (Fin n)) :
    maskToFinset (finsetToMask S) = S := by
  ext i
  simp [maskToFinset, testBit_finsetToMask]

private theorem finsetToMask_maskToFinset {n : ℕ} {m : ℕ} (hm : m < 2 ^ n) :
    finsetToMask (maskToFinset (n := n) m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_finsetToMask _ ⟨k, hk⟩]
    simp [maskToFinset]
  · rw [Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (by omega))),
      Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]

private theorem testBit_two_pow_sub_one {n k : ℕ} (hk : k < n) :
    (2 ^ n - 1).testBit k = true := by
  have h := testBit_finsetToMask (n := n) Finset.univ ⟨k, hk⟩
  have huniv : finsetToMask (Finset.univ : Finset (Fin n)) = 2 ^ n - 1 := sum_two_pow_fin n
  rw [huniv] at h
  simpa using h

private theorem maskToFinset_compl {n : ℕ} {m : ℕ} (hm : m < 2 ^ n) :
    maskToFinset (n := n) (2 ^ n - 1 - m) = (maskToFinset (n := n) m)ᶜ := by
  have hsum : finsetToMask (maskToFinset (n := n) m) +
      finsetToMask (maskToFinset (n := n) m)ᶜ = 2 ^ n - 1 := by
    unfold finsetToMask
    rw [Finset.sum_add_sum_compl, sum_two_pow_fin]
  rw [finsetToMask_maskToFinset hm] at hsum
  have heq : 2 ^ n - 1 - m = finsetToMask (maskToFinset (n := n) m)ᶜ := by omega
  rw [heq, maskToFinset_finsetToMask]

private theorem maskToFinset_sub_two_pow {n S : ℕ} {fi : Fin n} (hS : S < 2 ^ n)
    (hfi : fi ∈ maskToFinset (n := n) S) :
    S - 2 ^ fi.val = finsetToMask ((maskToFinset (n := n) S).erase fi) ∧
    maskToFinset (n := n) (S - 2 ^ fi.val) = (maskToFinset (n := n) S).erase fi := by
  have hsum := Finset.add_sum_erase (maskToFinset (n := n) S) (fun v : Fin n => 2 ^ v.val) hfi
  change 2 ^ fi.val + finsetToMask ((maskToFinset (n := n) S).erase fi) =
    finsetToMask (maskToFinset (n := n) S) at hsum
  rw [finsetToMask_maskToFinset hS] at hsum
  have heq : S - 2 ^ fi.val = finsetToMask ((maskToFinset (n := n) S).erase fi) := by omega
  exact ⟨heq, by rw [heq, maskToFinset_finsetToMask]⟩

private theorem finsetFilter_lt_succ_of_notMem {n i : ℕ} {A : Finset (Fin n)} (hi : i < n)
    (hnot : (⟨i, hi⟩ : Fin n) ∉ A) :
    (A.filter fun v : Fin n => v.val < i + 1) = A.filter fun v : Fin n => v.val < i := by
  ext v; simp only [Finset.mem_filter]
  refine ⟨fun ⟨hv, hlt⟩ => ⟨hv, ?_⟩, fun ⟨hv, hlt⟩ => ⟨hv, by omega⟩⟩
  by_cases hvi : v.val = i
  · exact absurd ((Fin.ext hvi : v = ⟨i, hi⟩) ▸ hv) hnot
  · omega

private theorem finsetFilter_lt_succ_of_mem {n i : ℕ} {A : Finset (Fin n)} (hi : i < n)
    (hmem : (⟨i, hi⟩ : Fin n) ∈ A) :
    (A.filter fun v : Fin n => v.val < i + 1) =
      insert ⟨i, hi⟩ (A.filter fun v : Fin n => v.val < i) := by
  ext v; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hv, hlt⟩
    by_cases hvi : v.val = i
    · left; exact Fin.ext hvi
    · right; exact ⟨hv, by omega⟩
  · rintro (rfl | ⟨hv, hlt⟩)
    · exact ⟨hmem, Nat.lt_succ_self i⟩
    · exact ⟨hv, by omega⟩

private theorem inf'_insert_dite {α : Type*} [DecidableEq α] (a : α) (A : Finset α)
    (F : α → ℕ) (B : ℕ) (hB : F a ≤ B) :
    (if h : (insert a A).Nonempty then (insert a A).inf' h F else B) =
      min (F a) (if h : A.Nonempty then A.inf' h F else B) := by
  by_cases hA : A.Nonempty
  · rw [dite_eq_left (Finset.insert_nonempty _ _), dite_eq_left hA, Finset.inf'_insert]
  · rw [dite_eq_left (Finset.insert_nonempty _ _), dite_eq_right hA]
    have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hsing : (insert a A).inf' (Finset.insert_nonempty _ _) F = F a := by
      simp only [hempty]; exact Finset.inf'_singleton (b := a) (f := F)
    rw [hsing, min_eq_left hB]

private theorem eq_two_pow_add_mul_of_min_bit {m j : ℕ} (hj : m.testBit j = true)
    (hmod : m % 2 ^ j = 0) : m = 2 ^ j + (m / 2 ^ (j + 1)) * 2 ^ (j + 1) := by
  have hodd : (m / 2 ^ j) % 2 = 1 := by
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := m) (i := j)
    rw [hj] at hbit; exact of_decide_eq_true hbit.symm
  have h1 := Nat.div_add_mod m (2 ^ j)
  have h2 := Nat.div_add_mod (m / 2 ^ j) 2
  rw [hmod, add_zero] at h1
  rw [hodd, Nat.div_div_eq_div_mul, ← pow_succ] at h2
  calc m = 2 ^ j * (m / 2 ^ j) := h1.symm
    _ = 2 ^ j * (2 * (m / 2 ^ (j + 1)) + 1) := by rw [← h2]
    _ = 2 ^ j + (m / 2 ^ (j + 1)) * 2 ^ (j + 1) := by rw [pow_succ]; ring

private theorem testBit_sub_one_of_min {m j : ℕ} (hj : m.testBit j = true)
    (hmin : ∀ k < j, m.testBit k = false) (k : ℕ) :
    (m - 1).testBit k = if k < j then true else if k = j then false else m.testBit k := by
  have hmod : m % 2 ^ j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases ht : t < j
    · simp [ht, hmin t ht]
    · simp [ht]
  set q := m / 2 ^ (j + 1)
  have hm_eq : m = 2 ^ j + q * 2 ^ (j + 1) := eq_two_pow_add_mul_of_min_bit hj hmod
  have h1le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hm1_eq : m - 1 = (2 ^ j - 1) + q * 2 ^ (j + 1) := by omega
  have hlt1 : 2 ^ j - 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
  have hlt0 : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
  rw [hm1_eq, testBit_add_mul_two_pow hlt1]
  by_cases hkj : k < j
  · simp [hkj, show k < j + 1 by omega, testBit_two_pow_sub_one hkj]
  · by_cases heq : k = j
    · subst heq
      have hlt2 : 2 ^ k - 1 < 2 ^ k := by omega
      simp [Nat.testBit_lt_two_pow hlt2]
    · have hnot : ¬k < j + 1 := by omega
      rw [ite_eq_right hnot, ite_eq_right hkj, ite_eq_right heq, hm_eq,
        testBit_add_mul_two_pow hlt0, ite_eq_right hnot]

private theorem exists_min_testBit_of_pos {m : ℕ} (hm : 0 < m) :
    ∃ j : ℕ, m.testBit j = true ∧ ∀ k < j, m.testBit k = false := by
  have hex : ∃ j, m.testBit j = true := by
    by_contra hall
    push Not at hall
    have h0 : m = 0 := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (hall k)
    omega
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Bool.eq_false_iff.mpr (Nat.find_min hex hk)⟩

private theorem clear_lowest_bit {n U : ℕ} (hUpos : 0 < U) (hUlt : U < 2 ^ n) :
    ∃ j : Fin n,
      j ∈ maskToFinset (n := n) U ∧
      (U &&& (U - 1)) = U - 2 ^ j.val ∧
      U - (U &&& (U - 1)) = 2 ^ j.val ∧
      maskToFinset (n := n) (U &&& (U - 1)) = (maskToFinset (n := n) U).erase j := by
  obtain ⟨j, hj, hmin⟩ := exists_min_testBit_of_pos hUpos
  have hjlt : j < n := by
    by_contra hge
    have hle : n ≤ j := Nat.le_of_not_lt hge
    have hfalse := Nat.testBit_lt_two_pow (hUlt.trans_le (Nat.pow_le_pow_right Nat.two_pos hle))
    rw [hj] at hfalse
    exact Bool.noConfusion hfalse
  let jf : Fin n := ⟨j, hjlt⟩
  have hmem : jf ∈ maskToFinset (n := n) U := by simp [maskToFinset, jf, hj]
  have hsum := Finset.add_sum_erase (maskToFinset (n := n) U) (fun i : Fin n => 2 ^ i.val) hmem
  change 2 ^ j + finsetToMask ((maskToFinset (n := n) U).erase jf) =
    finsetToMask (maskToFinset (n := n) U) at hsum
  rw [finsetToMask_maskToFinset hUlt] at hsum
  have hsub_mask : finsetToMask ((maskToFinset (n := n) U).erase jf) = U - 2 ^ j := by omega
  have hand_eq : (U &&& (U - 1)) = U - 2 ^ j := by
    rw [← hsub_mask]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_sub_one_of_min hj hmin]
    by_cases hkn : k < n
    · rw [testBit_finsetToMask _ ⟨k, hkn⟩]
      by_cases hkj : k < j
      · simp [hkj, hmin k hkj, maskToFinset]
      · by_cases heq : k = j
        · subst heq; simp [jf]
        · have hne : (⟨k, hkn⟩ : Fin n) ≠ jf := by simp [jf, Fin.ext_iff, heq]
          simp [hkj, heq, hne, maskToFinset]
    · rw [Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega))),
        Nat.testBit_lt_two_pow (hUlt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      simp
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  refine ⟨jf, hmem, hand_eq, by dsimp only [jf]; omega, ?_⟩
  rw [hand_eq, ← hsub_mask, maskToFinset_finsetToMask]

/-- The set of all bitmasks `t` that are submasks of `S` (`t &&& S = t`). -/
private def submaskSet (S : ℕ) : Finset ℕ :=
  (Finset.range (S + 1)).filter fun t => t &&& S = t

private theorem mem_submaskSet_iff {S t : ℕ} :
    t ∈ submaskSet S ↔ t &&& S = t := by
  simp only [submaskSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hle : t ≤ S := by rw [← h]; exact Nat.and_le_right
  omega

private theorem mem_submaskSet_iff_subset {n S t : ℕ} (hS : S < 2 ^ n) :
    t ∈ submaskSet S ↔ t < 2 ^ n ∧ maskToFinset (n := n) t ⊆ maskToFinset (n := n) S := by
  rw [mem_submaskSet_iff]
  constructor
  · intro h
    have hle : t ≤ S := by rw [← h]; exact Nat.and_le_right
    refine ⟨lt_of_le_of_lt hle hS, fun i hi => ?_⟩
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := congrArg (fun x => x.testBit i.val) h
    rw [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · rintro ⟨ht, hsub⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < n
    · cases htk : t.testBit k
      · simp
      · have hi : (⟨k, hk⟩ : Fin n) ∈ maskToFinset (n := n) t := by simp [maskToFinset, htk]
        have hSi := hsub hi
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hSi
        simp [hSi]
    · rw [Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      simp

private theorem card_submaskSet {n S : ℕ} (hS : S < 2 ^ n) :
    (submaskSet S).card = 2 ^ (maskToFinset (n := n) S).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun t _ => maskToFinset (n := n) t) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powerset]
    exact ((mem_submaskSet_iff_subset hS).mp ht).2
  · intro t₁ ht₁ t₂ ht₂ h
    have h1 := ((mem_submaskSet_iff_subset hS).mp ht₁).1
    have h2 := ((mem_submaskSet_iff_subset hS).mp ht₂).1
    rw [← finsetToMask_maskToFinset h1, ← finsetToMask_maskToFinset h2, h]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨finsetToMask T, ?_, maskToFinset_finsetToMask T⟩
    rw [mem_submaskSet_iff_subset hS, maskToFinset_finsetToMask]
    exact ⟨finsetToMask_lt T, hT⟩

private theorem submask_step_spec {S sub : ℕ} (hsub : sub ∈ submaskSet S) (hpos : 0 < sub) :
    ((sub - 1) &&& S) ∈ submaskSet S ∧
    ((sub - 1) &&& S) < sub ∧
    ∀ t ∈ submaskSet S, t < sub → t ≤ ((sub - 1) &&& S) := by
  have hsub_and : sub &&& S = sub := mem_submaskSet_iff.mp hsub
  have hmem : ((sub - 1) &&& S) ∈ submaskSet S := by
    rw [mem_submaskSet_iff, Nat.and_assoc, Nat.and_self]
  have hlt : ((sub - 1) &&& S) < sub := by
    have : ((sub - 1) &&& S) ≤ sub - 1 := Nat.and_le_left
    omega
  refine ⟨hmem, hlt, fun t ht htsub => ?_⟩
  have ht_and : t &&& S = t := mem_submaskSet_iff.mp ht
  obtain ⟨j, hj, hmin⟩ := exists_min_testBit_of_pos hpos
  have hmod_sub : sub % 2 ^ j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hk : k < j
    · simp [hk, hmin k hk]
    · simp [hk]
  have hdiv_sub : 2 ^ j * (sub / 2 ^ j) = sub := by
    have := Nat.div_add_mod sub (2 ^ j)
    omega
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hsub_div_pos : 0 < sub / 2 ^ j := by nlinarith
  have h2j_le_sub : 2 ^ j ≤ sub := by nlinarith
  have hsub2_mul : sub - 2 ^ j = 2 ^ j * (sub / 2 ^ j - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hsub2_div : (sub - 2 ^ j) / 2 ^ j = sub / 2 ^ j - 1 := by
    rw [hsub2_mul, Nat.mul_div_cancel_left _ h2j_pos]
  have hnext_val : ((sub - 1) &&& S) = (sub - 2 ^ j) + (S % 2 ^ j) := by
    rw [Nat.add_comm, show sub - 2 ^ j = ((sub - 2 ^ j) / 2 ^ j) * 2 ^ j by
      rw [hsub2_div, mul_comm, hsub2_mul]]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_sub_one_of_min hj hmin,
      testBit_add_mul_two_pow (Nat.mod_lt S h2j_pos)]
    by_cases hkj : k < j
    · simp [hkj, Nat.testBit_mod_two_pow]
    · have hle : j ≤ k := Nat.le_of_not_lt hkj
      simp only [hkj, ↓reduceIte]
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hle]
      set q := sub / 2 ^ (j + 1)
      have hsub_rep : sub = 2 ^ j + q * 2 ^ (j + 1) := eq_two_pow_add_mul_of_min_bit hj hmod_sub
      have hsub2_rep : sub - 2 ^ j = 0 + q * 2 ^ (j + 1) := by omega
      by_cases hkeq : k = j
      · subst hkeq
        simp only [↓reduceIte, Bool.false_and]
        rw [hsub2_rep, testBit_add_mul_two_pow (Nat.two_pow_pos (k + 1)),
          ite_eq_left (Nat.lt_succ_self k), Nat.zero_testBit]
      · simp only [hkeq, ↓reduceIte]
        have hgt : ¬k < j + 1 := by omega
        have hSk := congrArg (fun x => x.testBit k) hsub_and
        rw [Nat.testBit_and] at hSk
        rw [hSk, hsub2_rep, testBit_add_mul_two_pow (Nat.two_pow_pos (j + 1)), ite_eq_right hgt,
          hsub_rep, testBit_add_mul_two_pow (by rw [pow_succ]; omega), ite_eq_right hgt]
  by_cases htlo : t < sub - 2 ^ j
  · omega
  · have htd : t / 2 ^ j = sub / 2 ^ j - 1 := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [mul_comm, ← hsub2_mul]
        omega
      · rw [Nat.sub_add_cancel hsub_div_pos, mul_comm, hdiv_sub]
        exact htsub
    have hrm_and : (t % 2 ^ j) &&& (S % 2 ^ j) = t % 2 ^ j := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hk : k < j
      · simp only [hk, decide_true, Bool.true_and]
        have := congrArg (fun x => x.testBit k) ht_and
        rwa [Nat.testBit_and] at this
      · simp [hk]
    have hrm_le : t % 2 ^ j ≤ S % 2 ^ j := hrm_and ▸ Nat.and_le_right
    have h2 := Nat.div_add_mod t (2 ^ j)
    rw [htd, ← hsub2_mul] at h2
    omega

private theorem sum_two_pow_sub_card (n : ℕ) :
    ∑ U ∈ Finset.range (2 ^ n), 2 ^ (n - (maskToFinset (n := n) U).card) = 3 ^ n := by
  have hbij : ∑ U ∈ Finset.range (2 ^ n), 2 ^ (n - (maskToFinset (n := n) U).card) =
      ∑ S : Finset (Fin n), 2 ^ S.card := by
    refine Finset.sum_bij (fun U _ => (maskToFinset (n := n) U)ᶜ) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro U₁ hU₁ U₂ hU₂ h
      have h1 := Finset.mem_range.mp hU₁
      have h2 := Finset.mem_range.mp hU₂
      have heq : maskToFinset (n := n) U₁ = maskToFinset (n := n) U₂ := compl_injective h
      rw [← finsetToMask_maskToFinset h1, ← finsetToMask_maskToFinset h2, heq]
    · intro S _
      refine ⟨finsetToMask Sᶜ, Finset.mem_range.mpr (finsetToMask_lt _), ?_⟩
      rw [maskToFinset_finsetToMask, compl_compl]
    · intro U _
      rw [Finset.card_compl, Fintype.card_fin]
  rw [hbij]
  have hpow := add_pow (2 : ℕ) 1 n
  simp only [one_pow, mul_one] at hpow
  rw [show (2 : ℕ) + 1 = 3 by decide] at hpow
  rw [hpow]
  have hgrp : ∑ S : Finset (Fin n), 2 ^ S.card =
      ∑ k ∈ Finset.range (n + 1), ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        2 ^ S.card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S |>.trans_eq (Fintype.card_fin n)),
        rfl⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun S h1 h2 =>
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hgrp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm, Nat.cast_id]

private theorem sum_level_submasks_mul_three (n : ℕ) :
    3 * ∑ S ∈ Finset.range (2 ^ n),
      ∑ _i ∈ maskToFinset (n := n) S, 2 ^ ((maskToFinset (n := n) S).card - 1) =
    n * 3 ^ n := by
  have hbij : ∑ S ∈ Finset.range (2 ^ n),
      ∑ _i ∈ maskToFinset (n := n) S, 2 ^ ((maskToFinset (n := n) S).card - 1) =
      ∑ S : Finset (Fin n), ∑ _i ∈ S, 2 ^ (S.card - 1) := by
    refine Finset.sum_bij (fun S _ => maskToFinset (n := n) S) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ h₁ S₂ h₂ h
      rw [← finsetToMask_maskToFinset (Finset.mem_range.mp h₁),
        ← finsetToMask_maskToFinset (Finset.mem_range.mp h₂), h]
    · intro S _
      exact ⟨finsetToMask S, Finset.mem_range.mpr (finsetToMask_lt _),
        maskToFinset_finsetToMask S⟩
    · intro _ _; rfl
  rw [hbij]
  have hswap : ∑ S : Finset (Fin n), ∑ _i ∈ S, 2 ^ (S.card - 1) =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (i ∈ ·),
        2 ^ (S.card - 1) := by
    trans ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then 2 ^ (S.card - 1) else 0
    · refine Finset.sum_congr rfl fun S _ => by simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  rw [hswap]
  cases n with
  | zero => simp
  | succ m =>
    have hinner (i : Fin (m + 1)) :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (i ∈ ·), 2 ^ (S.card - 1) =
          3 ^ m := by
      have hbi : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (i ∈ ·),
          2 ^ (S.card - 1) =
          ∑ T ∈ (Finset.univ.erase i).powerset, 2 ^ T.card := by
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S _
          rw [Finset.mem_powerset]
          exact Finset.erase_subset_erase i (Finset.subset_univ S)
        · intro S₁ h₁ S₂ h₂ h
          have hi₁ := (Finset.mem_filter.mp h₁).2
          have hi₂ := (Finset.mem_filter.mp h₂).2
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, h]
        · intro T hT
          have hiT : i ∉ T := fun h =>
            (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
          refine ⟨insert i T,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
            Finset.erase_insert hiT⟩
        · intro S hS
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2]
      rw [hbi]
      have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by finset_card
      have hsum_pow : ∑ T ∈ (Finset.univ.erase i).powerset, 2 ^ T.card =
          ∑ k ∈ Finset.range (m + 1), (m.choose k) * 2 ^ k := by
        have hgrp : ∑ T ∈ (Finset.univ.erase i).powerset, 2 ^ T.card =
            ∑ k ∈ Finset.range (m + 1),
              ∑ T ∈ (Finset.univ.erase i).powersetCard k, 2 ^ T.card := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext T
            simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_powersetCard]
            exact ⟨fun hT => ⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_card hT).trans_eq hcard),
              hT, rfl⟩, fun ⟨_, _, hT, _⟩ => hT⟩
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun T h1 h2 =>
              hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
        rw [hgrp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]),
          Finset.sum_const, Finset.card_powersetCard, hcard, smul_eq_mul]
      rw [hsum_pow]
      have hpow := add_pow (2 : ℕ) 1 m
      simp only [one_pow, mul_one] at hpow
      rw [show (2 : ℕ) + 1 = 3 by decide] at hpow
      rw [hpow]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [pow_succ]; ring

/-! ### Section 2: OBDD Myhill–Nerode and reduced-node characterizations -/

/-- The first `k` coordinates read by variable ordering `π : Equiv.Perm (Fin n)`. -/
@[expose] def prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => j.val < k).image π

theorem mem_prefixSet_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (v : Fin n) :
    v ∈ prefixSet π k ↔ (π.symm v).val < k := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, h⟩ => by rwa [← h, Equiv.symm_apply_apply],
    fun h => ⟨π.symm v, h, Equiv.apply_symm_apply π v⟩⟩

theorem prefixSet_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    prefixSet π 0 = ∅ := by
  ext v; simp [mem_prefixSet_iff]

theorem prefixSet_n {n : ℕ} (π : Equiv.Perm (Fin n)) :
    prefixSet π n = Finset.univ := by
  ext v; simp [mem_prefixSet_iff]

theorem prefixSet_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    prefixSet π (k + 1) = insert (π ⟨k, hk⟩) (prefixSet π k) := by
  ext v
  simp only [mem_prefixSet_iff, Finset.mem_insert]
  constructor
  · intro hv
    by_cases h : (π.symm v).val = k
    · left
      have : π.symm v = ⟨k, hk⟩ := Fin.ext h
      exact ((Equiv.eq_symm_apply π).mp this.symm).symm
    · right; omega
  · rintro (rfl | hv)
    · simp
    · omega

theorem notMem_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    π ⟨k, hk⟩ ∉ prefixSet π k := by
  simp [mem_prefixSet_iff]

private def roPrefixState {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X) :
    ℕ → (Fin L → X) → S
  | 0, _ => P.start
  | m + 1, x =>
    if hm : m < L then P.step ⟨m, hm⟩ (roPrefixState P m x) (x ⟨m, hm⟩) else roPrefixState P m x

private theorem roPrefixState_zero {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (x : Fin L → X) : roPrefixState P 0 x = P.start := rfl

private theorem roPrefixState_succ {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (m : ℕ) (x : Fin L → X) :
    roPrefixState P (m + 1) x =
      if hm : m < L then P.step ⟨m, hm⟩ (roPrefixState P m x) (x ⟨m, hm⟩)
      else roPrefixState P m x :=
  rfl

private theorem roPrefixState_agrees_of_lt {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (m : ℕ) {x y : Fin L → X} (h : ∀ i : Fin L, i.val < m → x i = y i) :
    roPrefixState P m x = roPrefixState P m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [roPrefixState_succ]
    split_ifs with hm
    · rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem roPrefixState_length {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (x : Fin L → X) : roPrefixState P L x = P.finalState x := by
  suffices h : ∀ m (hm : m ≤ L),
      roPrefixState P m x = Fin.foldl m (fun s i => P.step ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ s
        (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) P.start from h L le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [roPrefixState_succ, dite_eq_left (Nat.lt_of_succ_le hm), Fin.foldl_succ_last,
      ih (Nat.le_of_succ_le hm)]
    rfl

private theorem eval_eq_of_prefixState_eq {n : ℕ} {S : Type*} (P : ReadOnceProgram n S Bool)
    (k : ℕ) {x y : BitString n}
    (hpref : roPrefixState P k x = roPrefixState P k y)
    (hsuf : ∀ j : Fin n, k ≤ j.val → x j = y j) :
    P.eval x = P.eval y := by
  have hst : ∀ m, k ≤ m → roPrefixState P m x = roPrefixState P m y := by
    intro m hm
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; exact hpref
    | succ m ih =>
      by_cases hkm : k ≤ m
      · rw [roPrefixState_succ, roPrefixState_succ, ih hkm]
        split_ifs with hmn
        · rw [hsuf ⟨m, hmn⟩ hkm]
        · rfl
      · have : k = m + 1 := by omega
        subst this; exact hpref
  by_cases hkn : k ≤ n
  · rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← roPrefixState_length, ← roPrefixState_length,
      hst n hkn]
  · have hge : ∀ (z : BitString n) (m : ℕ), n ≤ m → roPrefixState P m z = P.finalState z := by
      intro z m hm
      induction m with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0; exact roPrefixState_length P z
      | succ m ih =>
        by_cases hnm : n ≤ m
        · rw [roPrefixState_succ, dite_eq_right (by omega), ih hnm]
        · have : n = m + 1 := by omega
          subst this; exact roPrefixState_length P z
    rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← hge x k (by omega), ← hge y k (by omega),
      hpref]

private theorem card_subfunctions_le_of_readOnceProgram {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) (hP : ∀ a : BitString n, P.eval (a ∘ π) = f a)
    (k : Fin (n + 1)) :
    (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w := by
  classical
  let S := prefixSet π k.val
  let Y := Sᶜ
  let pick (g : BooleanFunction n) : BitString n :=
    if h : g ∈ subfunctions f Y then Classical.choose (mem_subfunctions.mp h) else fun _ => false
  have hpick : ∀ g ∈ subfunctions f Y, (fun x => f (Y.piecewise x (pick g))) = g := fun g hg => by
    simp only [pick, hg, ↓reduceDIte]
    exact Classical.choose_spec (mem_subfunctions.mp hg)
  have hpref_pw (x z : BitString n) :
      roPrefixState P k.val ((Y.piecewise x z) ∘ π) = roPrefixState P k.val (z ∘ π) := by
    refine roPrefixState_agrees_of_lt P k.val fun j hj => ?_
    have hnotY : π j ∉ Y := by simp [Y, S, mem_prefixSet_iff, hj]
    simp [Function.comp_apply, Finset.piecewise, hnotY]
  calc (subfunctions f Y).card
      ≤ (Finset.univ : Finset (Fin w)).card := by
        refine Finset.card_le_card_of_injOn (fun g => roPrefixState P k.val (pick g ∘ π))
          (fun _ _ => Finset.mem_univ _) fun g₁ hg₁ g₂ hg₂ hst => ?_
        rw [← hpick g₁ hg₁, ← hpick g₂ hg₂]
        funext x
        rw [← hP, ← hP]
        refine eval_eq_of_prefixState_eq P k.val ?_ fun j hj => ?_
        · rw [hpref_pw, hpref_pw]
          exact hst
        · have hY : π j ∈ Y := by simp [Y, S, mem_prefixSet_iff]; omega
          simp [Function.comp_apply, Finset.piecewise, hY]
    _ = w := by simp

private theorem piecewise_update_prefixSet_succ {n : ℕ} (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k < n) (x z : BitString n) (b : Bool) :
    (prefixSet π k)ᶜ.piecewise (Function.update x (π ⟨k, hk⟩) b) z =
      (prefixSet π (k + 1))ᶜ.piecewise x (Function.update z (π ⟨k, hk⟩) b) := by
  funext v
  by_cases hv : v = π ⟨k, hk⟩
  · subst hv
    have hmem : π ⟨k, hk⟩ ∈ prefixSet π (k + 1) := by
      rw [prefixSet_succ π hk]
      exact Finset.mem_insert_self _ _
    simp [Finset.piecewise, hmem, notMem_prefixSet π hk]
  · have hiff : v ∈ (prefixSet π (k + 1))ᶜ ↔ v ∈ (prefixSet π k)ᶜ := by
      simp [prefixSet_succ π hk, hv]
    simp only [Finset.piecewise, hiff, Function.update_of_ne hv]

private theorem exists_readOnceProgram_of_forall_card_subfunctions_le {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n))
    (hcard : ∀ k : Fin (n + 1), (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w) :
    ∃ P : ReadOnceProgram n (Fin w) Bool, ∀ a : BitString n, P.eval (a ∘ π) = f a := by
  classical
  have h0_card : (subfunctions f (prefixSet π 0)ᶜ).card = 1 := by
    rw [prefixSet_zero, Finset.compl_empty]
    have hsf : subfunctions f Finset.univ = {f} := by
      ext g
      simp only [mem_subfunctions, Finset.mem_singleton]
      exact ⟨fun ⟨_, hz⟩ => hz ▸ funext fun _ => by simp,
        fun h => h ▸ ⟨fun _ => false, funext fun _ => by simp⟩⟩
    rw [hsf, Finset.card_singleton]
  have hw_pos : 0 < w := by
    have h0 : (subfunctions f (prefixSet π 0)ᶜ).card ≤ w := hcard ⟨0, Nat.succ_pos n⟩
    omega
  let w0 : Fin w := ⟨0, hw_pos⟩
  have hex_emb (k : Fin (n + 1)) :
      Nonempty ({g // g ∈ subfunctions f (prefixSet π k.val)ᶜ} ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hcard k)
  let emb (k : Fin (n + 1)) := Classical.choice (hex_emb k)
  let subAt (k : Fin (n + 1)) (a : BitString n) :
      {g // g ∈ subfunctions f (prefixSet π k.val)ᶜ} :=
    ⟨fun x => f ((prefixSet π k.val)ᶜ.piecewise x a), mem_subfunctions.mpr ⟨a, rfl⟩⟩
  have hstep_mem (i : Fin n) (g : {g // g ∈ subfunctions f (prefixSet π i.val)ᶜ}) (b : Bool) :
      (fun x => g.val (Function.update x (π i) b)) ∈
        subfunctions f (prefixSet π (i.val + 1))ᶜ := by
    obtain ⟨z, hz⟩ := mem_subfunctions.mp g.property
    refine mem_subfunctions.mpr ⟨Function.update z (π i) b, funext fun x => ?_⟩
    rw [← hz]
    exact congrArg f (piecewise_update_prefixSet_succ π i.isLt x z b).symm
  let P : ReadOnceProgram n (Fin w) Bool :=
    { start := emb ⟨0, Nat.succ_pos n⟩ (subAt ⟨0, Nat.succ_pos n⟩ (fun _ => false))
      step := fun i s b =>
        Function.extend (emb i.castSucc)
          (fun g => emb i.succ ⟨fun x => g.val (Function.update x (π i) b), hstep_mem i g b⟩)
          (fun _ => w0) s
      accept := Function.extend (emb (Fin.last n)) (fun g => g.val (fun _ => false))
        (fun _ => false) }
  refine ⟨P, fun a => ?_⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      roPrefixState P k (a ∘ π) =
        emb ⟨k, Nat.lt_succ_of_le hk⟩ (subAt ⟨k, Nat.lt_succ_of_le hk⟩ a) := by
    intro k hk
    induction k with
    | zero =>
      rw [roPrefixState_zero]
      refine congrArg (emb ⟨0, Nat.succ_pos n⟩) (Subtype.ext (funext fun x => ?_))
      dsimp only [subAt]
      exact congrArg f (funext fun j => by simp [Finset.piecewise, prefixSet_zero])
    | succ m ih =>
      have hm : m < n := by omega
      rw [roPrefixState_succ, dite_eq_left hm, ih (by omega)]
      change Function.extend (emb (⟨m, hm⟩ : Fin n).castSucc)
        (fun g => emb (⟨m, hm⟩ : Fin n).succ
          ⟨fun x => g.val (Function.update x (π ⟨m, hm⟩) (a (π ⟨m, hm⟩))),
            hstep_mem ⟨m, hm⟩ g (a (π ⟨m, hm⟩))⟩)
        (fun _ => w0) (emb (⟨m, hm⟩ : Fin n).castSucc (subAt (⟨m, hm⟩ : Fin n).castSucc a)) = _
      rw [Function.Injective.extend_apply (emb (⟨m, hm⟩ : Fin n).castSucc).injective]
      refine congrArg (emb ⟨m + 1, Nat.lt_succ_of_le hk⟩) (Subtype.ext (funext fun x => ?_))
      simp only [subAt, Fin.val_castSucc]
      rw [piecewise_update_prefixSet_succ π hm, Function.update_eq_self]
  rw [ReadOnceProgram.eval, ← roPrefixState_length, hpref n le_rfl]
  change Function.extend (emb (Fin.last n)) (fun g => g.val (fun _ => false)) (fun _ => false)
    (emb (Fin.last n) (subAt (Fin.last n) a)) = f a
  rw [Function.Injective.extend_apply (emb (Fin.last n)).injective]
  dsimp only [subAt]
  exact congrArg f (funext fun j => by simp [Finset.piecewise, prefixSet_n])

/-- **Myhill–Nerode characterization of fixed-order `ReadOnceProgram` width**: a Boolean function
`f` on `n` bits is computed by a width-`w` read-once program in variable order `π` if and only if
every prefix `prefixSet π k` induces at most `w` distinct subfunctions on the remaining variables.
-/
theorem exists_readOnceProgram_iff_forall_card_subfunctions_le {n w : ℕ}
    (f : BooleanFunction n) (π : Equiv.Perm (Fin n)) :
    (∃ P : ReadOnceProgram n (Fin w) Bool, ∀ a : BitString n, P.eval (a ∘ π) = f a) ↔
      ∀ k : Fin (n + 1), (subfunctions f (prefixSet π k.val)ᶜ).card ≤ w :=
  ⟨fun ⟨P, hP⟩ => card_subfunctions_le_of_readOnceProgram f π P hP,
    exists_readOnceProgram_of_forall_card_subfunctions_le f π⟩

/-- Exact subset-DP recurrence for minimum layered OBDD width across all orderings of `S`. -/
@[expose] def widthDP {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    max (subfunctions f Sᶜ).card
      (S.attach.inf' (Finset.attach_nonempty_iff.mpr h) fun i =>
        have : (S.erase i.val).card < S.card := Finset.card_erase_lt_of_mem i.property
        widthDP f (S.erase i.val))
  else
    (subfunctions f Sᶜ).card
termination_by S.card

theorem widthDP_empty {n : ℕ} (f : BooleanFunction n) :
    widthDP f ∅ = (subfunctions f Finset.univ).card := by
  rw [widthDP]
  simp

theorem widthDP_eq_of_nonempty {n : ℕ} (f : BooleanFunction n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    widthDP f S = max (subfunctions f Sᶜ).card (S.inf' hS fun i => widthDP f (S.erase i)) := by
  rw [widthDP, dite_eq_left hS]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hS _ fun i hi => ?_
    exact Finset.inf'_le (f := fun j : {x // x ∈ S} => widthDP f (S.erase j.val))
      (Finset.mem_attach S ⟨i, hi⟩)
  · refine Finset.le_inf' (Finset.attach_nonempty_iff.mpr hS) _ fun j _ => ?_
    exact Finset.inf'_le (f := fun i => widthDP f (S.erase i)) j.property

/-- Equivalence between `Fin n` and the subtype of `Finset.univ : Finset (Fin n)`. -/
private def equivFinsetUniv (n : ℕ) : Fin n ≃ (Finset.univ : Finset (Fin n)) where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem equiv_snoc_erase {n m : ℕ} {S : Finset (Fin n)} (hm : S.card = m + 1)
    {v : Fin n} (hvS : v ∈ S) (σ' : Fin m ≃ S.erase v) :
    ∃ σ : Fin (m + 1) ≃ S,
      (σ (Fin.last m)).val = v ∧
      (∀ k : Fin m, (σ k.castSucc).val = (σ' k).val) ∧
      (∀ k ≤ m,
        ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) =
          (Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m).image fun j => (σ j).val) =
        S.erase v ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).image fun j => (σ j).val) = S := by
  classical
  let toFun : Fin (m + 1) → S := fun j =>
    if h : j.val < m then
      let u := σ' ⟨j.val, h⟩
      ⟨u.val, Finset.mem_of_mem_erase u.property⟩
    else ⟨v, hvS⟩
  have hinj : Function.Injective toFun := by
    intro j₁ j₂ h
    dsimp only [toFun] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj (σ'.injective (Subtype.ext (Subtype.mk.inj h))))
    · have hmem := (σ' ⟨j₁.val, h1⟩).property
      rw [congrArg Subtype.val h] at hmem
      exact absurd rfl (Finset.mem_erase.mp hmem).1
    · have hmem := (σ' ⟨j₂.val, h2⟩).property
      rw [← congrArg Subtype.val h] at hmem
      exact absurd rfl (Finset.mem_erase.mp hmem).1
    · exact Fin.ext (by omega)
  let σ : Fin (m + 1) ≃ S := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hm]⟩)
  refine ⟨σ, by simp [σ, toFun], fun k => by simp [σ, toFun, k.isLt], fun k hk => ?_, ?_, ?_⟩
  · ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ =>
        ⟨⟨j.val, by omega⟩, hj, by simpa [σ, toFun, show j.val < m by omega] using h⟩,
      fun ⟨j, hj, h⟩ =>
        ⟨⟨j.val, by omega⟩, hj, by simpa [σ, toFun, show j.val < m by omega] using h⟩⟩
  · ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [σ, Equiv.ofBijective_apply, toFun, hj, ↓reduceDIte]
      exact (σ' ⟨j.val, hj⟩).property
    · intro hu
      let j' := σ'.symm ⟨u, hu⟩
      exact ⟨⟨j'.val, by omega⟩, j'.isLt, by simp [σ, toFun, j'.isLt, j']⟩
  · ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ (σ j).property,
      fun hu => ⟨σ.symm ⟨u, hu⟩, (σ.symm _).isLt, by simp⟩⟩

private theorem equiv_init_erase {n m : ℕ} {S : Finset (Fin n)} (hm : S.card = m + 1)
    (σ : Fin (m + 1) ≃ S) :
    let v : Fin n := (σ (Fin.last m)).val
    ∃ (_ : v ∈ S) (σ' : Fin m ≃ S.erase v),
      (∀ k : Fin m, (σ' k).val = (σ k.castSucc).val) ∧
      (∀ k ≤ m,
        ((Finset.univ.filter fun j : Fin m => j.val < k).image fun j => (σ' j).val) =
          (Finset.univ.filter fun j : Fin (m + 1) => j.val < k).image fun j => (σ j).val) ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m).image fun j => (σ j).val) =
        S.erase v ∧
      ((Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1).image fun j => (σ j).val) = S := by
  classical
  intro v
  have hvS : v ∈ S := (σ (Fin.last m)).property
  have hcard_erase : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hm]; omega
  let toFun' : Fin m → S.erase v := fun j =>
    let u := σ j.castSucc
    ⟨u.val, Finset.mem_erase.mpr ⟨fun heq => by
      have hval := congrArg Fin.val (σ.injective (Subtype.ext heq))
      simp only [Fin.val_castSucc, Fin.val_last] at hval; omega, u.property⟩⟩
  have hinj' : Function.Injective toFun' := fun j₁ j₂ h => by
    have hval := congrArg Fin.val (σ.injective (Subtype.ext (Subtype.mk.inj h)))
    simp only [Fin.val_castSucc] at hval; exact Fin.ext hval
  let σ' : Fin m ≃ S.erase v := Equiv.ofBijective toFun'
    ((Fintype.bijective_iff_injective_and_card toFun').mpr
      ⟨hinj', by rw [Fintype.card_fin, Fintype.card_coe, hcard_erase]⟩)
  refine ⟨hvS, σ', fun _ => rfl, fun k hk => ?_, ?_, ?_⟩
  · ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j.castSucc, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j.val, by omega⟩, hj, h⟩⟩
  · ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun heq => by
        have hval := congrArg Fin.val (σ.injective (Subtype.ext heq))
        simp only [Fin.val_last] at hval; omega, (σ j).property⟩
    · intro hu
      obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
      let j := σ.symm ⟨u, huS⟩
      have hjne : j ≠ Fin.last m := fun h => hne (by
        have := congrArg (fun a => (σ a).val) h; simpa [j, v] using this)
      exact ⟨j, by have : j.val ≠ m := fun h => hjne (Fin.ext h); omega, by simp [j]⟩
  · ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, _, h⟩ => h ▸ (σ j).property,
      fun hu => ⟨σ.symm ⟨u, hu⟩, (σ.symm _).isLt, by simp⟩⟩

private theorem prefixSet_eq_filter_image (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    let eCard : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr (by simp)
    let σ := eCard.trans (π.trans (equivFinsetUniv n))
    ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin n)).card =>
      j.val < k).image fun j => (σ j).val) = prefixSet π k := by
  intro eCard σ
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixSet_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    change (π.symm (π (eCard j))).val < k
    rw [Equiv.symm_apply_apply]; exact hj
  · intro hv
    refine ⟨eCard.symm (π.symm v), hv, ?_⟩
    change π (eCard (eCard.symm (π.symm v))) = v
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem widthDP_le_iff {n w : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    widthDP f S ≤ w ↔
      ∃ σ : Fin S.card ≃ S,
        ∀ k : Fin (S.card + 1),
          (subfunctions f ((Finset.univ.filter fun j : Fin S.card => j.val < k.val).image
            fun j => (σ j).val)ᶜ).card ≤ w := by
  classical
  generalize hm : S.card = m
  induction m generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hm
    subst hS
    rw [widthDP_empty]
    constructor
    · intro h
      refine ⟨Equiv.equivOfIsEmpty _ _, fun k => ?_⟩
      simpa using h
    · rintro ⟨_, h⟩
      simpa using h ⟨0, Nat.succ_pos 0⟩
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [widthDP_eq_of_nonempty f hne, max_le_iff, Finset.inf'_le_iff]
    constructor
    · rintro ⟨hScard, v, hvS, hprev⟩
      have hcard_erase : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hm]; omega
      obtain ⟨σ', hσ'⟩ := (ih (S.erase v) hcard_erase).mp hprev
      obtain ⟨σ, _, _, himg_le, _, himg_all⟩ := equiv_snoc_erase hm hvS σ'
      refine ⟨σ, fun k => ?_⟩
      by_cases hk : k.val ≤ m
      · rw [himg_le k.val hk]; exact hσ' ⟨k.val, by omega⟩
      · rw [show k.val = m + 1 by omega, himg_all]; exact hScard
    · rintro ⟨σ, hσ⟩
      obtain ⟨hvS, σ', _, himg_le, _, himg_all⟩ := equiv_init_erase hm σ
      have hScard : (subfunctions f Sᶜ).card ≤ w := by
        have hlast := hσ ⟨m + 1, Nat.lt_succ_self _⟩; rwa [himg_all] at hlast
      have hcard_erase : (S.erase (σ (Fin.last m)).val).card = m := by
        rw [Finset.card_erase_of_mem hvS, hm]; omega
      refine ⟨hScard, _, hvS, (ih _ hcard_erase).mpr ⟨σ', fun k => ?_⟩⟩
      rw [himg_le k.val (by omega)]; exact hσ ⟨k.val, by omega⟩

theorem mem_permOBDDWidthMCSP_iff_widthDP_le (x : MCSP.Instance) :
    x ∈ PermOBDDWidthMCSP ↔ widthDP x.function Finset.univ ≤ x.threshold := by
  rw [PermOBDDWidthMCSP, Set.mem_ofPred_eq, widthDP_le_iff]
  let eCard : Fin (Finset.univ : Finset (Fin x.arity)).card ≃ Fin x.arity := finCongr (by simp)
  let eUniv : Fin x.arity ≃ (Finset.univ : Finset (Fin x.arity)) := equivFinsetUniv x.arity
  constructor
  · rintro ⟨π, P, hP⟩
    have hcard := (exists_readOnceProgram_iff_forall_card_subfunctions_le x.function π).mp ⟨P, hP⟩
    refine ⟨eCard.trans (π.trans eUniv), fun k => ?_⟩
    rw [prefixSet_eq_filter_image x.arity k.val π]
    exact hcard ⟨k.val, by have := k.isLt; simp at this; omega⟩
  · rintro ⟨σ, hσ⟩
    let π : Equiv.Perm (Fin x.arity) := eCard.symm.trans (σ.trans eUniv.symm)
    have hσ_eq : eCard.trans (π.trans eUniv) = σ := by
      ext j; simp only [Equiv.trans_apply, π, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    refine ⟨π, (exists_readOnceProgram_iff_forall_card_subfunctions_le x.function π).mpr
      fun k => ?_⟩
    rw [← prefixSet_eq_filter_image x.arity k.val π, hσ_eq]
    exact hσ ⟨k.val, by simp [k.isLt]⟩

/-- Number of non-redundant Bryant OBDD decision nodes at variable `v` given fixed prefix `S'`. -/
@[expose] def levelNodes {n : ℕ} (f : BooleanFunction n) (S' : Finset (Fin n)) (v : Fin n) : ℕ :=
  ((subfunctions f S'ᶜ).filter fun h =>
    ∃ x : BitString n, h (Function.update x v false) ≠ h (Function.update x v true)).card

/-- Exact subset-DP recurrence for minimum reduced OBDD decision-node count across all orderings
of `S`. -/
@[expose] def nodeDP {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℕ :=
  if h : S.Nonempty then
    S.attach.inf' (Finset.attach_nonempty_iff.mpr h) fun v =>
      have : (S.erase v.val).card < S.card := Finset.card_erase_lt_of_mem v.property
      nodeDP f (S.erase v.val) + levelNodes f (S.erase v.val) v.val
  else 0
termination_by S.card

theorem nodeDP_empty {n : ℕ} (f : BooleanFunction n) : nodeDP f ∅ = 0 := by
  rw [nodeDP]; simp

theorem nodeDP_eq_of_nonempty {n : ℕ} (f : BooleanFunction n) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    nodeDP f S = S.inf' hS fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v := by
  rw [nodeDP, dite_eq_left hS]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hS _ fun v hv => ?_
    exact Finset.inf'_le
      (f := fun u : {x // x ∈ S} => nodeDP f (S.erase u.val) + levelNodes f (S.erase u.val) u.val)
      (Finset.mem_attach S ⟨v, hv⟩)
  · refine Finset.le_inf' (Finset.attach_nonempty_iff.mpr hS) _ fun u _ => ?_
    exact Finset.inf'_le (f := fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v)
      u.property

theorem reducedOBDDNodes_comp_perm {n : ℕ} (f : BooleanFunction n)
    (π : Equiv.Perm (Fin n)) :
    reducedOBDDNodes (fun a => f (a ∘ π.symm)) =
      ∑ i : Fin n, levelNodes f (prefixSet π i.val) (π i) := by
  unfold reducedOBDDNodes levelNodes
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n => i.val ≤ j.val
  let Y₂ : Finset (Fin n) := (prefixSet π i.val)ᶜ
  have hY : ∀ j : Fin n, j ∈ Y₁ ↔ π j ∈ Y₂ := by
    intro j
    simp only [Y₁, Y₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      mem_prefixSet_iff, Equiv.symm_apply_apply]
    omega
  refine Finset.card_bij (fun h _ => fun a => h (a ∘ π)) ?_ ?_ ?_
  · intro h hh
    obtain ⟨hh_sub, x, hx⟩ := Finset.mem_filter.mp hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh_sub
    refine Finset.mem_filter.mpr ⟨mem_subfunctions.mpr ⟨z ∘ π.symm, funext fun a => ?_⟩,
      x ∘ π.symm, ?_⟩
    · congr 1
      funext v
      have hiff : v ∈ Y₂ ↔ π.symm v ∈ Y₁ := by
        simpa only [Equiv.apply_symm_apply] using (hY (π.symm v)).symm
      by_cases hv : v ∈ Y₂
      · have hv1 : π.symm v ∈ Y₁ := hiff.mp hv
        change Y₂.piecewise a (z ∘ π.symm) v = Y₁.piecewise (a ∘ π) z (π.symm v)
        simp [Finset.piecewise, hv, hv1]
      · have hv1 : π.symm v ∉ Y₁ := fun h => hv (hiff.mpr h)
        change Y₂.piecewise a (z ∘ π.symm) v = Y₁.piecewise (a ∘ π) z (π.symm v)
        simp [Finset.piecewise, hv, hv1]
    · have hupd (b : Bool) : Function.update (x ∘ π.symm) (π i) b ∘ π = Function.update x i b := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · have hne : π j ≠ π i := fun h => hj (π.injective h)
          simp [hj, hne]
      simpa only [hupd] using hx
  · intro h₁ _ h₂ _ heq
    funext a
    have hcomp : (a ∘ π.symm) ∘ π = a := by
      funext j; simp [Function.comp_apply]
    have := congrFun heq (a ∘ π.symm)
    rwa [hcomp] at this
  · intro h hh
    obtain ⟨hh_sub, x, hx⟩ := Finset.mem_filter.mp hh
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hh_sub
    refine ⟨fun a => f (Y₂.piecewise (a ∘ π.symm) z), Finset.mem_filter.mpr ⟨?_, x ∘ π, ?_⟩,
      funext fun a => by
        have hcomp : (a ∘ π) ∘ π.symm = a := by funext v; simp [Function.comp_apply]
        dsimp only; rw [hcomp]⟩
    · rw [mem_subfunctions]
      refine ⟨z ∘ π, funext fun a => ?_⟩
      congr 1
      funext v
      have hiff : v ∈ Y₂ ↔ π.symm v ∈ Y₁ := by
        simpa only [Equiv.apply_symm_apply] using (hY (π.symm v)).symm
      by_cases hv : v ∈ Y₂
      · have hv1 : π.symm v ∈ Y₁ := hiff.mp hv
        change Y₁.piecewise a (z ∘ π) (π.symm v) = Y₂.piecewise (a ∘ π.symm) z v
        simp [Finset.piecewise, hv, hv1]
      · have hv1 : π.symm v ∉ Y₁ := fun h => hv (hiff.mpr h)
        change Y₁.piecewise a (z ∘ π) (π.symm v) = Y₂.piecewise (a ∘ π.symm) z v
        simp [Finset.piecewise, hv, hv1]
    · have hupd (b : Bool) : Function.update (x ∘ π) i b ∘ π.symm = Function.update x (π i) b := by
        funext v
        by_cases hv : v = π i
        · subst hv; simp
        · have hne : π.symm v ≠ i := fun h => hv (by rw [← h]; simp)
          simp [hv, hne]
      simpa only [hupd] using hx

theorem nodeDP_le_iff {n s : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    nodeDP f S ≤ s ↔
      ∃ σ : Fin S.card ≃ S,
        ∑ k : Fin S.card,
          levelNodes f
            ((Finset.univ.filter fun j : Fin S.card => j.val < k.val).image fun j => (σ j).val)
            (σ k).val ≤ s := by
  classical
  generalize hm : S.card = m
  induction m generalizing S s with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hm
    subst hS
    rw [nodeDP_empty]
    exact ⟨fun _ => ⟨Equiv.equivOfIsEmpty _ _, by simp⟩, fun _ => Nat.zero_le _⟩
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [nodeDP_eq_of_nonempty f hne, Finset.inf'_le_iff]
    constructor
    · rintro ⟨v, hvS, hle⟩
      have hcard_erase : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hm]; omega
      obtain ⟨σ', hσ'⟩ := (ih (S.erase v) (s := nodeDP f (S.erase v)) hcard_erase).mp le_rfl
      obtain ⟨σ, hlast, hcast, himg_le, himg_m, _⟩ := equiv_snoc_erase hm hvS σ'
      refine ⟨σ, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ k : Fin m, levelNodes f
          ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k.castSucc.val).image
            fun j => (σ j).val) (σ k.castSucc).val) =
          ∑ k : Fin m, levelNodes f
            ((Finset.univ.filter fun j : Fin m => j.val < k.val).image fun j => (σ' j).val)
            (σ' k).val :=
        Finset.sum_congr rfl fun k _ => by rw [hcast k, Fin.val_castSucc, himg_le k.val k.isLt.le]
      rw [h1, hlast, Fin.val_last, himg_m]; omega
    · rintro ⟨σ, hσ⟩
      obtain ⟨hvS, σ', hcast, himg_le, himg_m, _⟩ := equiv_init_erase hm σ
      let v : Fin n := (σ (Fin.last m)).val
      have hcard_erase : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hm]; omega
      rw [Fin.sum_univ_castSucc, Fin.val_last, himg_m] at hσ
      have h1 : (∑ k : Fin m, levelNodes f
          ((Finset.univ.filter fun j : Fin (m + 1) => j.val < k.castSucc.val).image
            fun j => (σ j).val) (σ k.castSucc).val) =
          ∑ k : Fin m, levelNodes f
            ((Finset.univ.filter fun j : Fin m => j.val < k.val).image fun j => (σ' j).val)
            (σ' k).val :=
        Finset.sum_congr rfl fun k _ => by
          rw [← hcast k, Fin.val_castSucc, ← himg_le k.val k.isLt.le]
      rw [h1] at hσ
      have hdp := (ih (S.erase v) hcard_erase).mpr ⟨σ', le_rfl⟩
      exact ⟨v, hvS, by dsimp only [v] at hdp ⊢; omega⟩

theorem mem_permOBDDReducedNodeMCSP_iff_nodeDP_le (x : MCSP.Instance) :
    x ∈ PermOBDDReducedNodeMCSP ↔ nodeDP x.function Finset.univ ≤ x.threshold := by
  rw [PermOBDDReducedNodeMCSP, Set.mem_ofPred_eq, nodeDP_le_iff]
  let eCard : Fin (Finset.univ : Finset (Fin x.arity)).card ≃ Fin x.arity := finCongr (by simp)
  let eUniv : Fin x.arity ≃ (Finset.univ : Finset (Fin x.arity)) := equivFinsetUniv x.arity
  constructor
  · rintro ⟨π, hπ⟩
    rw [reducedOBDDNodes_comp_perm] at hπ
    refine ⟨eCard.trans (π.trans eUniv), ?_⟩
    have hsum : ∑ k : Fin (Finset.univ : Finset (Fin x.arity)).card,
        levelNodes x.function
          ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin x.arity)).card =>
            j.val < k.val).image fun j => ((eCard.trans (π.trans eUniv)) j).val)
          ((eCard.trans (π.trans eUniv)) k).val =
        ∑ i : Fin x.arity, levelNodes x.function (prefixSet π i.val) (π i) :=
      Finset.sum_bij (fun k _ => eCard k) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eCard.injective h)
        (fun i _ => ⟨eCard.symm i, Finset.mem_univ _, Equiv.apply_symm_apply eCard i⟩)
        fun k _ => by rw [prefixSet_eq_filter_image x.arity k.val π]; rfl
    rw [hsum]; exact hπ
  · rintro ⟨σ, hσ⟩
    let π : Equiv.Perm (Fin x.arity) := eCard.symm.trans (σ.trans eUniv.symm)
    have hσ_eq : eCard.trans (π.trans eUniv) = σ := by
      ext j; simp only [Equiv.trans_apply, π, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    refine ⟨π, ?_⟩
    rw [reducedOBDDNodes_comp_perm]
    have hsum : ∑ i : Fin x.arity, levelNodes x.function (prefixSet π i.val) (π i) =
        ∑ k : Fin (Finset.univ : Finset (Fin x.arity)).card,
          levelNodes x.function
            ((Finset.univ.filter fun j : Fin (Finset.univ : Finset (Fin x.arity)).card =>
              j.val < k.val).image fun j => (σ j).val) (σ k).val :=
      Finset.sum_bij (fun i _ => eCard.symm i) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eCard.symm.injective h)
        (fun k _ => ⟨eCard k, Finset.mem_univ _, Equiv.symm_apply_apply eCard k⟩)
        fun i _ => by rw [← prefixSet_eq_filter_image x.arity i.val π, hσ_eq]; rfl
    rw [hsum]; exact hσ

theorem card_subfunctions_compl_le {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    (subfunctions f Sᶜ).card ≤ 2 ^ S.card := by
  classical
  let proj : (S → Bool) → BooleanFunction n := fun z x =>
    f (Sᶜ.piecewise x (fun i => if h : i ∈ S then z ⟨i, h⟩ else false))
  have hsub : subfunctions f Sᶜ ⊆ Finset.univ.image proj := by
    intro g hg
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hg
    refine Finset.mem_image.mpr ⟨fun i => z i.val, Finset.mem_univ _, funext fun x => ?_⟩
    dsimp only [proj]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
  calc (subfunctions f Sᶜ).card
      ≤ (Finset.univ.image proj).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (S → Bool)).card := Finset.card_image_le
    _ = 2 ^ S.card := by simp

theorem nodeDP_le_two_pow_sub_one {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    nodeDP f S ≤ 2 ^ S.card - 1 := by
  generalize hm : S.card = m
  induction m generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hm
    subst hS; rw [nodeDP_empty]; omega
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [nodeDP_eq_of_nonempty f hne]
    obtain ⟨v, hvS⟩ := hne
    refine (Finset.inf'_le
      (f := fun v => nodeDP f (S.erase v) + levelNodes f (S.erase v) v) hvS).trans ?_
    have hcard_erase : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hm]; omega
    have hih := ih (S.erase v) hcard_erase
    have hlev : levelNodes f (S.erase v) v ≤ 2 ^ m := by
      calc levelNodes f (S.erase v) v
          ≤ (subfunctions f (S.erase v)ᶜ).card := Finset.card_filter_le _ _
        _ ≤ 2 ^ (S.erase v).card := card_subfunctions_compl_le f (S.erase v)
        _ = 2 ^ m := by rw [hcard_erase]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-! ### Section 2b: Shared subcube canonicalizer and OBDD Word-RAM deciders -/

/-- Canonical subfunction induced by free-variable mask `U` and fixed-variable bitmask `sub`. -/
private def subfunAt {n : ℕ} (f : BooleanFunction n) (U sub : ℕ) : BooleanFunction n :=
  fun a => f ((maskToFinset (n := n) U).piecewise a (fun i => sub.testBit i.val))

private theorem testBit_add_two_pow_of_false {m j : ℕ} (h : m.testBit j = false) (k : ℕ) :
    (m + 2 ^ j).testBit k = if k = j then true else m.testBit k := by
  have heven : (m / 2 ^ j) % 2 = 0 := by
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := m) (i := j)
    rw [h] at hbit
    have hlt2 : (m / 2 ^ j) % 2 < 2 := Nat.mod_lt _ Nat.two_pos
    have hne : (m / 2 ^ j) % 2 ≠ 1 := of_decide_eq_false hbit.symm
    omega
  set q := m / 2 ^ j / 2
  have hm_eq : m = m % 2 ^ j + (2 * q) * 2 ^ j := by
    have h1 := Nat.div_add_mod m (2 ^ j)
    have h2 := Nat.div_add_mod (m / 2 ^ j) 2
    rw [heven, add_zero] at h2
    calc m = m % 2 ^ j + (m / 2 ^ j) * 2 ^ j := by rw [mul_comm]; omega
      _ = m % 2 ^ j + (2 * q) * 2 ^ j := by rw [← h2]
  have hm_add : m + 2 ^ j = m % 2 ^ j + (2 * q + 1) * 2 ^ j := by
    calc m + 2 ^ j = m % 2 ^ j + (2 * q) * 2 ^ j + 2 ^ j := by
          conv_lhs => rw [hm_eq]
      _ = m % 2 ^ j + (2 * q + 1) * 2 ^ j := by ring
  have hlt := Nat.mod_lt m (Nat.two_pow_pos j)
  rw [hm_add, testBit_add_mul_two_pow hlt]
  by_cases hkj : k < j
  · have hne : k ≠ j := by omega
    rw [ite_eq_left hkj, ite_eq_right hne, Nat.testBit_mod_two_pow]
    simp [hkj]
  · by_cases heq : k = j
    · subst heq
      rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl, Nat.sub_self,
        Nat.testBit_eq_decide_div_mod_eq]
      simp
    · have hnot : ¬k < j := hkj
      rw [ite_eq_right hnot, ite_eq_right heq, hm_eq, testBit_add_mul_two_pow hlt,
        ite_eq_right hnot]
      have hpos : 0 < k - j := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
      rw [hd, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv1 : (2 * q + 1) / 2 = q := by omega
      have hdiv2 : (2 * q) / 2 = q := by omega
      rw [hdiv1, hdiv2]

private theorem testBit_eq_false_of_submask_compl {n U sub : ℕ} (hU : U < 2 ^ n)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) {j : Fin n} (hj : j ∈ maskToFinset (n := n) U) :
    sub.testBit j.val = false := by
  have hsub' := ((mem_submaskSet_iff_subset (by omega : 2 ^ n - 1 - U < 2 ^ n)).mp hsub).2
  rw [maskToFinset_compl hU] at hsub'
  cases h : sub.testBit j.val with
  | false => rfl
  | true =>
    have hjmem : j ∈ maskToFinset (n := n) sub := by simp [maskToFinset, h]
    exact absurd hj (Finset.mem_compl.mp (hsub' hjmem))

private theorem add_two_pow_mem_submaskSet_of_erase {n U U' sub : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hU' : U' < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) :
    sub ∈ submaskSet (2 ^ n - 1 - U') ∧
      (sub + 2 ^ j.val) ∈ submaskSet (2 ^ n - 1 - U') := by
  have hS : 2 ^ n - 1 - U < 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  have hS' : 2 ^ n - 1 - U' < 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  obtain ⟨hsub_lt, hsub_ss⟩ := (mem_submaskSet_iff_subset hS).mp hsub
  rw [maskToFinset_compl hU] at hsub_ss
  have hsub_compl : (maskToFinset (n := n) U)ᶜ ⊆ (maskToFinset (n := n) U')ᶜ := by
    intro v hv
    rw [Finset.mem_compl, herase]
    exact fun h => Finset.mem_compl.mp hv (Finset.mem_of_mem_erase h)
  have h1 : sub ∈ submaskSet (2 ^ n - 1 - U') := by
    rw [mem_submaskSet_iff_subset hS', maskToFinset_compl hU']
    exact ⟨hsub_lt, hsub_ss.trans hsub_compl⟩
  have hjfalse : sub.testBit j.val = false := testBit_eq_false_of_submask_compl hU hsub hj
  have hmask_add : maskToFinset (n := n) (sub + 2 ^ j.val) =
      insert j (maskToFinset (n := n) sub) := by
    ext v
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      testBit_add_two_pow_of_false hjfalse]
    by_cases hv : v = j
    · subst hv; simp
    · have hne : v.val ≠ j.val := fun h => hv (Fin.ext h)
      simp [hv, hne]
  have hadd_lt : sub + 2 ^ j.val < 2 ^ n := by
    have hsum : finsetToMask (insert j (maskToFinset (n := n) sub)) = sub + 2 ^ j.val := by
      have hjnot : j ∉ maskToFinset (n := n) sub := by simp [maskToFinset, hjfalse]
      unfold finsetToMask
      rw [Finset.sum_insert hjnot]
      change 2 ^ j.val + finsetToMask (maskToFinset (n := n) sub) = sub + 2 ^ j.val
      rw [finsetToMask_maskToFinset hsub_lt, add_comm]
    rw [← hsum]
    exact finsetToMask_lt _
  have h2 : (sub + 2 ^ j.val) ∈ submaskSet (2 ^ n - 1 - U') := by
    rw [mem_submaskSet_iff_subset hS', maskToFinset_compl hU', hmask_add]
    refine ⟨hadd_lt, Finset.insert_subset ?_ (hsub_ss.trans hsub_compl)⟩
    rw [Finset.mem_compl, herase]
    exact Finset.notMem_erase j _
  exact ⟨h1, h2⟩

private theorem subfunAt_split_false {n : ℕ} (f : BooleanFunction n) {U U' sub : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) (a : BitString n) :
    subfunAt f U' sub a = subfunAt f U sub (Function.update a j false) := by
  have hjfalse := testBit_eq_false_of_submask_compl hU hsub hj
  unfold subfunAt
  congr 1
  funext v
  by_cases hv : v = j
  · subst hv
    have hnotU' : v ∉ maskToFinset (n := n) U' := by rw [herase]; exact Finset.notMem_erase v _
    simp [Finset.piecewise, hj, hnotU', hjfalse]
  · have hiff : v ∈ maskToFinset (n := n) U' ↔ v ∈ maskToFinset (n := n) U := by
      rw [herase, Finset.mem_erase]; exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    simp only [Finset.piecewise, hiff, Function.update_of_ne hv]

private theorem subfunAt_split_true {n : ℕ} (f : BooleanFunction n) {U U' sub : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) (a : BitString n) :
    subfunAt f U' (sub + 2 ^ j.val) a = subfunAt f U sub (Function.update a j true) := by
  have hjfalse := testBit_eq_false_of_submask_compl hU hsub hj
  unfold subfunAt
  congr 1
  funext v
  by_cases hv : v = j
  · subst hv
    have hnotU' : v ∉ maskToFinset (n := n) U' := by rw [herase]; exact Finset.notMem_erase v _
    simp [Finset.piecewise, hj, hnotU', testBit_add_two_pow_of_false hjfalse]
  · have hiff : v ∈ maskToFinset (n := n) U' ↔ v ∈ maskToFinset (n := n) U := by
      rw [herase, Finset.mem_erase]; exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    have hne : v.val ≠ j.val := fun h => hv (Fin.ext h)
    simp only [Finset.piecewise, hiff, Function.update_of_ne hv,
      testBit_add_two_pow_of_false hjfalse, hne, ↓reduceIte]

private theorem subfunAt_eq_iff_split {n : ℕ} (f : BooleanFunction n) {U U' : ℕ} {j : Fin n}
    (hU : U < 2 ^ n) (hj : j ∈ maskToFinset (n := n) U)
    (herase : maskToFinset (n := n) U' = (maskToFinset (n := n) U).erase j)
    {sub₁ sub₂ : ℕ} (h₁ : sub₁ ∈ submaskSet (2 ^ n - 1 - U))
    (h₂ : sub₂ ∈ submaskSet (2 ^ n - 1 - U)) :
    subfunAt f U sub₁ = subfunAt f U sub₂ ↔
      subfunAt f U' sub₁ = subfunAt f U' sub₂ ∧
        subfunAt f U' (sub₁ + 2 ^ j.val) = subfunAt f U' (sub₂ + 2 ^ j.val) := by
  constructor
  · intro heq
    refine ⟨funext fun a => ?_, funext fun a => ?_⟩
    · rw [subfunAt_split_false f hU hj herase h₁, subfunAt_split_false f hU hj herase h₂, heq]
    · rw [subfunAt_split_true f hU hj herase h₁, subfunAt_split_true f hU hj herase h₂, heq]
  · rintro ⟨h0, h1⟩
    funext a
    cases haj : a j with
    | false =>
      have hupd : Function.update a j false = a := Function.update_eq_self_iff.mpr haj.symm
      have := congrFun h0 a
      rwa [subfunAt_split_false f hU hj herase h₁, subfunAt_split_false f hU hj herase h₂,
        hupd] at this
    | true =>
      have hupd : Function.update a j true = a := Function.update_eq_self_iff.mpr haj.symm
      have := congrFun h1 a
      rwa [subfunAt_split_true f hU hj herase h₁, subfunAt_split_true f hU hj herase h₂,
        hupd] at this

private theorem image_subfunAt_eq_subfunctions {n : ℕ} (f : BooleanFunction n) {U : ℕ}
    (hU : U < 2 ^ n) :
    (submaskSet (2 ^ n - 1 - U)).image (subfunAt f U) =
      subfunctions f (maskToFinset (n := n) U) := by
  have hS : 2 ^ n - 1 - U < 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  ext g
  simp only [Finset.mem_image, mem_subfunctions]
  constructor
  · rintro ⟨sub, _, rfl⟩
    exact ⟨fun i => sub.testBit i.val, rfl⟩
  · rintro ⟨z, rfl⟩
    let T : Finset (Fin n) := (Finset.univ.filter fun i => z i = true) \ maskToFinset (n := n) U
    refine ⟨finsetToMask T, ?_, funext fun a => ?_⟩
    · rw [mem_submaskSet_iff_subset hS, maskToFinset_finsetToMask, maskToFinset_compl hU]
      refine ⟨finsetToMask_lt T, fun i hi => ?_⟩
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · unfold subfunAt
      congr 1
      funext i
      by_cases hi : i ∈ maskToFinset (n := n) U
      · simp [Finset.piecewise, hi]
      · simp only [Finset.piecewise, hi, ↓reduceIte, testBit_finsetToMask]
        have hmem : i ∈ T ↔ z i = true := by simp [T, hi]
        cases hzi : z i <;> simp [hmem, hzi]

private theorem subfunAt_zero_eq_const (x : MCSP.Instance) {sub : ℕ} (hsub : sub < 2 ^ x.arity)
    (a : BitString x.arity) :
    subfunAt x.function 0 sub a = x.table ⟨sub, hsub⟩ := by
  have hm0 : maskToFinset (n := x.arity) 0 = ∅ := by
    ext i; simp [maskToFinset, Nat.zero_testBit]
  unfold subfunAt
  rw [hm0]
  simp only [Finset.piecewise_empty, MCSP.Instance.function, MCSP.truthTable_symm_apply]
  congr 1
  apply Fin.ext
  have heq : (BitString.equivFin x.arity (fun i => sub.testBit i.val) : ℕ) = sub := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < x.arity
    · exact BitString.testBit_equivFin (fun i => sub.testBit i.val) ⟨k, hk⟩
    · rw [testBit_val_equivFin_of_ge _ (by omega),
        Nat.testBit_lt_two_pow (hsub.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
  exact heq

/-! #### Register bank and structured Word-RAM programs for unknown-order OBDD MCSP -/

private theorem setup_fits_common {n w : ℕ} (hw : n + 4 ≤ w) :
    Fits w 0 ∧ Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
      Fits w (2 ^ n) ∧ Fits w (2 ^ n + 4) ∧ Fits w (2 ^ n + 4 + 2 ^ n) := by
  have h1 : 16 * 2 ^ n = 2 ^ (n + 4) := by rw [pow_add]; ring
  have h2 : 2 ^ (n + 4) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  simp only [fits_iff]; omega

namespace OBDDReg

private abbrev rOut : Fin 28 := ⟨0, by omega⟩
private abbrev rN : Fin 28 := ⟨1, by omega⟩
private abbrev rThr : Fin 28 := ⟨2, by omega⟩
private abbrev rTwoN : Fin 28 := ⟨3, by omega⟩
private abbrev rAll : Fin 28 := ⟨4, by omega⟩
private abbrev rFourN : Fin 28 := ⟨5, by omega⟩
private abbrev rCntBase : Fin 28 := ⟨6, by omega⟩
private abbrev rDpBase : Fin 28 := ⟨7, by omega⟩
private abbrev rIdBase : Fin 28 := ⟨8, by omega⟩
private abbrev rStampBase : Fin 28 := ⟨9, by omega⟩
private abbrev rValBase : Fin 28 := ⟨10, by omega⟩
private abbrev rZero : Fin 28 := ⟨11, by omega⟩
private abbrev rOne : Fin 28 := ⟨12, by omega⟩
private abbrev rThree : Fin 28 := ⟨13, by omega⟩
private abbrev rU : Fin 28 := ⟨14, by omega⟩
private abbrev rS : Fin 28 := ⟨15, by omega⟩
private abbrev rSub : Fin 28 := ⟨16, by omega⟩
private abbrev rRowU : Fin 28 := ⟨17, by omega⟩
private abbrev rRowUp : Fin 28 := ⟨18, by omega⟩
private abbrev rBitJ : Fin 28 := ⟨19, by omega⟩
private abbrev rNextId : Fin 28 := ⟨20, by omega⟩
private abbrev rStamp : Fin 28 := ⟨21, by omega⟩
private abbrev rTmp1 : Fin 28 := ⟨22, by omega⟩
private abbrev rTmp2 : Fin 28 := ⟨23, by omega⟩
private abbrev rDone : Fin 28 := ⟨24, by omega⟩
private abbrev rTmp3 : Fin 28 := ⟨25, by omega⟩
private abbrev rTmp4 : Fin 28 := ⟨26, by omega⟩
private abbrev rEpoch : Fin 28 := ⟨27, by omega⟩

/-- Load instance parameters and compute array base pointers (`15` instructions). -/
private def setupCode : Code .standard 28 := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3;
  rN ← *rOne;
  rTmp1 ← #2;
  rThr ← *rTmp1;
  rTwoN ← rOne <<< rN;
  rAll ← rTwoN - rOne;
  rFourN ← rTwoN <<< rN;
  rTmp1 ← #4;
  rCntBase ← rTwoN + rTmp1;
  rDpBase ← rCntBase + rTwoN;
  rIdBase ← rDpBase + rTwoN;
  rStampBase ← rIdBase + rFourN;
  rValBase ← rStampBase + rFourN ]

/-- Single iteration of the `U = 0` initialization loop. -/
private def initU0Body : Code .standard 28 := ram[
  rTmp1 ← rThree + rSub;
  rTmp2 ← *rTmp1;
  rTmp1 ← rIdBase + rSub;
  *rTmp1 ← rTmp2;
  if rTmp2 = rZero then [ rTmp3 ← rOne ] else [ rTmp4 ← rOne ];
  rSub ← rSub + rOne ]

/-- Initialize `idTable[0, sub]` and `countArr[0]` for free-variable mask `U = 0`. -/
private def initU0Code : Code .standard 28 := ram[
  rSub ← #0;
  rTmp3 ← #0;
  rTmp4 ← #0;
  while rSub < rTwoN do [ ⟪initU0Body⟫ ];
  rTmp1 ← rTmp3 + rTmp4;
  *rCntBase ← rTmp1 ]

/-- First half of subcube canonicalization: hash `(id0, id1)` and write `idTable[U, sub]`. -/
private def canonHashStoreCode : Code .standard 28 := ram[
  rTmp1 ← rRowUp + rSub;
  rTmp3 ← *rTmp1;
  rTmp1 ← rTmp1 + rBitJ;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp3 <<< rN;
  rTmp1 ← rTmp1 + rTmp2;
  rTmp4 ← rStampBase + rTmp1;
  rTmp2 ← *rTmp4;
  rTmp1 ← rValBase + rTmp1;
  if rTmp2 = rStamp then [
    rTmp3 ← *rTmp1
  ] else [
    *rTmp4 ← rStamp;
    *rTmp1 ← rNextId;
    rTmp3 ← rNextId;
    rNextId ← rNextId + rOne
  ];
  rTmp1 ← rRowU + rSub;
  *rTmp1 ← rTmp3 ]

/-- Second half of subcube canonicalization: advance `sub` to the next submask of `S`. -/
private def canonSubStepCode : Code .standard 28 := ram[
  if rSub = rZero then [
    rDone ← rZero
  ] else [
    rSub ← rSub - rOne;
    rSub ← rSub &&& rS
  ] ]

/-- Single subcube canonicalization step for `(U, sub)`. -/
private def canonInnerBody : Code .standard 28 :=
  ram[ ⟪canonHashStoreCode⟫; ⟪canonSubStepCode⟫ ]

/-- Setup block of `canonOuterBody` before the submask loop (`12` instructions). -/
private def canonOuterSetupCode : Code .standard 28 := ram[
  rS ← rAll - rU;
  rTmp1 ← rU - rOne;
  rTmp2 ← rU &&& rTmp1;
  rBitJ ← rU - rTmp2;
  rTmp1 ← rU <<< rN;
  rRowU ← rIdBase + rTmp1;
  rTmp1 ← rTmp2 <<< rN;
  rRowUp ← rIdBase + rTmp1;
  rNextId ← #0;
  rStamp ← rU + rOne;
  rSub ← rS;
  rDone ← #1 ]

/-- Outer loop body canonicalizing all `2 ^ |S|` subcubes at free mask `U ≥ 1`. -/
private def canonOuterBody : Code .standard 28 := ram[
  ⟪canonOuterSetupCode⟫;
  while rZero < rDone do [ ⟪canonInnerBody⟫ ];
  rTmp1 ← rCntBase + rU;
  *rTmp1 ← rNextId;
  rU ← rU + rOne ]

/-- Full shared subcube canonicalizer over all `3 ^ n` subcubes. -/
private def canonicalizeCode : Code .standard 28 := ram[
  ⟪setupCode⟫;
  ⟪initU0Code⟫;
  rU ← #1;
  while rU < rTwoN do [ ⟪canonOuterBody⟫ ] ]

/-- Inner transition step for `widthDP` testing variable `i` (`rRowU`) in mask `S` (`rU`). -/
private def widthInnerBody : Code .standard 28 := ram[
  rTmp1 ← rU &&& rRowUp;
  if rTmp1 = rZero then [
    rRowU ← rRowU + rOne
  ] else [
    rTmp2 ← rU - rRowUp;
    rTmp1 ← rDpBase + rTmp2;
    rTmp2 ← *rTmp1;
    if rTmp2 < rSub then [ rSub ← rTmp2 ] else [ rTmp2 ← rTmp2 ];
    rRowU ← rRowU + rOne
  ];
  rRowUp ← rRowUp + rRowUp ]

/-- Outer step computing `dpArr[S] = widthDP f S` for `S = rU ≥ 1`. -/
private def widthOuterBody : Code .standard 28 := ram[
  rSub ← rTwoN + rOne;
  rRowU ← #0;
  rRowUp ← #1;
  while rRowU < rN do [ ⟪widthInnerBody⟫ ];
  rTmp1 ← rAll - rU;
  rTmp1 ← rCntBase + rTmp1;
  rTmp2 ← *rTmp1;
  if rSub < rTmp2 then [ rSub ← rTmp2 ] else [ rSub ← rSub ];
  rTmp1 ← rDpBase + rU;
  *rTmp1 ← rSub;
  rU ← rU + rOne ]

/-- Shared epilogue reading `dpArr[allM]` and comparing it against `rThr`. -/
private def dpDecisionCode : Code .standard 28 := ram[
  rTmp1 ← rDpBase + rAll;
  rTmp2 ← *rTmp1;
  if rThr < rTmp2 then [ rOut ← rZero ] else [ rOut ← rOne ] ]

/-- Phase 2 subset DP and threshold comparison for `PermOBDDWidthMCSP`. -/
private def widthDPCode : Code .standard 28 := ram[
  rTmp1 ← rCntBase + rAll;
  rTmp2 ← *rTmp1;
  *rDpBase ← rTmp2;
  rU ← #1;
  while rU < rTwoN do [ ⟪widthOuterBody⟫ ];
  ⟪dpDecisionCode⟫ ]

/-- First half of reduced-node inner step: check non-redundancy and deduplicate via `stampTable`. -/
private def nodeCheckCountCode : Code .standard 28 := ram[
  rTmp1 ← rRowUp + rStamp;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp1 + rBitJ;
  rTmp3 ← *rTmp1;
  if rTmp2 = rTmp3 then [
    rTmp1 ← rTmp1
  ] else [
    rTmp1 ← rTmp4 + rStamp;
    rTmp2 ← *rTmp1;
    rTmp1 ← rStampBase + rTmp2;
    rTmp3 ← *rTmp1;
    if rTmp3 = rEpoch then [
      rTmp1 ← rTmp1
    ] else [
      *rTmp1 ← rEpoch;
      rNextId ← rNextId + rOne
    ]
  ] ]

/-- Second half of reduced-node inner step: advance submask `rStamp` inside `rS`. -/
private def nodeSubStepCode : Code .standard 28 := ram[
  if rStamp = rZero then [
    rDone ← rZero
  ] else [
    rStamp ← rStamp - rOne;
    rStamp ← rStamp &&& rS
  ] ]

/-- Innermost submask step counting distinct non-redundant OBDD nodes for `(S', i)`. -/
private def nodeInnerBody : Code .standard 28 :=
  ram[ ⟪nodeCheckCountCode⟫; ⟪nodeSubStepCode⟫ ]

/-- Setup block of `nodeMidBody` when bit `i` belongs to mask `S` (`10` instructions). -/
private def nodeMidSetupCode : Code .standard 28 := ram[
  rS ← rU - rBitJ;
  rTmp1 ← rAll - rU;
  rTmp2 ← rTmp1 <<< rN;
  rRowUp ← rIdBase + rTmp2;
  rTmp1 ← rAll - rS;
  rTmp2 ← rTmp1 <<< rN;
  rTmp4 ← rIdBase + rTmp2;
  rNextId ← #0;
  rStamp ← rS;
  rDone ← #1 ]

/-- Epilogue block of `nodeMidBody` updating `rEpoch`, `rSub`, and `rRowU`. -/
private def nodeMidPostCode : Code .standard 28 := ram[
  rEpoch ← rEpoch + rOne;
  rTmp1 ← rDpBase + rS;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rNextId;
  if rTmp2 < rSub then [ rSub ← rTmp2 ] else [ rTmp2 ← rTmp2 ];
  rRowU ← rRowU + rOne ]

/-- Middle loop step testing candidate last variable `i` (`rRowU`) in `S` (`rU`). -/
private def nodeMidBody : Code .standard 28 := ram[
  rTmp1 ← rU &&& rBitJ;
  if rTmp1 = rZero then [
    rRowU ← rRowU + rOne
  ] else [
    ⟪nodeMidSetupCode⟫;
    while rZero < rDone do [ ⟪nodeInnerBody⟫ ];
    ⟪nodeMidPostCode⟫
  ];
  rBitJ ← rBitJ + rBitJ ]

/-- Outer step computing `dpArr[S] = nodeDP f S` for `S = rU ≥ 1`. -/
private def nodeOuterBody : Code .standard 28 := ram[
  rSub ← rTwoN;
  rRowU ← #0;
  rBitJ ← #1;
  while rRowU < rN do [ ⟪nodeMidBody⟫ ];
  rTmp1 ← rDpBase + rU;
  *rTmp1 ← rSub;
  rU ← rU + rOne ]

/-- Phase 2 subset DP and threshold comparison for `PermOBDDReducedNodeMCSP`. -/
private def nodeDPCode : Code .standard 28 := ram[
  *rDpBase ← rZero;
  rEpoch ← rTwoN + rOne;
  rU ← #1;
  while rU < rTwoN do [ ⟪nodeOuterBody⟫ ];
  ⟪dpDecisionCode⟫ ]

/-! #### Memory-layout constants and execution invariants for OBDD Word-RAM deciders -/

private def cntBase (n : ℕ) : ℕ := 2 ^ n + 4
private def dpBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4
private def idBase (n : ℕ) : ℕ := 3 * 2 ^ n + 4
private def stampBase (n : ℕ) : ℕ := 4 ^ n + 3 * 2 ^ n + 4
private def valBase (n : ℕ) : ℕ := 2 * 4 ^ n + 3 * 2 ^ n + 4

private theorem obdd_fits_bound {n w v : ℕ} (hw : 2 * n + 4 ≤ w) (hv : v < 16 * 4 ^ n) :
    Fits w v := by
  have h1 : 16 * 4 ^ n = 2 ^ (2 * n + 4) := by
    rw [pow_add, pow_mul]; norm_num; ring
  have h2 : 2 ^ (2 * n + 4) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  rw [fits_iff]; omega

private theorem obdd_two_pow_le_four_pow (n : ℕ) : 2 ^ n ≤ 4 ^ n :=
  Nat.pow_le_pow_left (by omega) n

private theorem obdd_addr_fits {n w a : ℕ} (hw : 2 * n + 4 ≤ w)
    (ha : a ≤ 3 * 4 ^ n + 3 * 2 ^ n + 4) : Fits w a := by
  have h1 := obdd_two_pow_le_four_pow n
  have h2 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
  exact obdd_fits_bound hw (by omega)

/-- Constant base registers preserved across all OBDD phases. -/
private structure BaseRegs (x : MCSP.Instance) (d : Data 28) : Prop where
  zero : d.regs rZero = 0
  one : d.regs rOne = 1
  three : d.regs rThree = 3
  n : d.regs rN = x.arity
  thr : d.regs rThr = x.threshold
  twoN : d.regs rTwoN = 2 ^ x.arity
  all : d.regs rAll = 2 ^ x.arity - 1
  fourN : d.regs rFourN = 4 ^ x.arity
  cntB : d.regs rCntBase = cntBase x.arity
  dpB : d.regs rDpBase = dpBase x.arity
  idB : d.regs rIdBase = idBase x.arity
  stampB : d.regs rStampBase = stampBase x.arity
  valB : d.regs rValBase = valBase x.arity

private theorem exec_setupCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 15 ∧
      BaseRegs x y ∧ y.mem = (Data.init (encodeMCSPWords x) : Data 28).mem := by
  have h4n : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by omega)
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hfcnt, hfdp⟩ :=
    setup_fits_common (n := x.arity) (by omega : x.arity + 4 ≤ w)
  have hfall : Fits w (2 ^ x.arity - 1) := obdd_addr_fits hw (by omega)
  have hf4n : Fits w (4 ^ x.arity) := obdd_addr_fits hw (by omega)
  have hfid : Fits w (2 ^ x.arity + 4 + 2 ^ x.arity + 2 ^ x.arity) := obdd_addr_fits hw (by omega)
  have hfst : Fits w (2 ^ x.arity + 4 + 2 ^ x.arity + 2 ^ x.arity + 4 ^ x.arity) :=
    obdd_addr_fits hw (by omega)
  have hfval : Fits w (2 ^ x.arity + 4 + 2 ^ x.arity + 2 ^ x.arity + 4 ^ x.arity + 4 ^ x.arity) :=
    obdd_addr_fits hw (by omega)
  have hsh1 : 1 <<< x.arity = 2 ^ x.arity := by rw [Nat.shiftLeft_eq, one_mul]
  have hsh2 : 2 ^ x.arity <<< x.arity = 4 ^ x.arity := by
    rw [Nat.shiftLeft_eq, ← pow_add, show x.arity + x.arity = 2 * x.arity by omega, pow_mul]
    norm_num
  have hmem1 : (Data.init (encodeMCSPWords x) : Data 28).mem 1 = x.arity := init_mem_one x
  have hmem2 : (Data.init (encodeMCSPWords x) : Data 28).mem 2 = x.threshold := init_mem_two x
  wram_exec [setupCode, hmem1, hmem2, hsh1, hsh2]
  refine ⟨?_, rfl⟩
  exact
    { zero := by wram_simp
      one := by wram_simp
      three := by wram_simp
      n := by wram_simp
      thr := by wram_simp
      twoN := by wram_simp
      all := by wram_simp
      fourN := by wram_simp
      cntB := by wram_simp [cntBase]
      dpB := by wram_simp [dpBase]; omega
      idB := by wram_simp [idBase]; omega
      stampB := by wram_simp [stampBase]; omega
      valB := by wram_simp [valBase]; omega }

private theorem BaseRegs.of_regs_eq {x : MCSP.Instance} {d y : Data 28} (hb : BaseRegs x d)
    (h : ∀ i : Fin 28, 1 ≤ i.val → i.val ≤ 13 → y.regs i = d.regs i) : BaseRegs x y where
  zero := (h rZero (by decide) (by decide)).trans hb.zero
  one := (h rOne (by decide) (by decide)).trans hb.one
  three := (h rThree (by decide) (by decide)).trans hb.three
  n := (h rN (by decide) (by decide)).trans hb.n
  thr := (h rThr (by decide) (by decide)).trans hb.thr
  twoN := (h rTwoN (by decide) (by decide)).trans hb.twoN
  all := (h rAll (by decide) (by decide)).trans hb.all
  fourN := (h rFourN (by decide) (by decide)).trans hb.fourN
  cntB := (h rCntBase (by decide) (by decide)).trans hb.cntB
  dpB := (h rDpBase (by decide) (by decide)).trans hb.dpB
  idB := (h rIdBase (by decide) (by decide)).trans hb.idB
  stampB := (h rStampBase (by decide) (by decide)).trans hb.stampB
  valB := (h rValBase (by decide) (by decide)).trans hb.valB

private theorem BaseRegs.st {x : MCSP.Instance} {d : Data 28} (hb : BaseRegs x d)
    {r : Fin 28} (hr : r.val = 0 ∨ 13 < r.val) (v : ℕ) : BaseRegs x (d.set r v) :=
  hb.of_regs_eq fun i h1 h2 => by
    have hne : i ≠ r := fun h => by subst h; omega
    wram_simp [hne]

private theorem BaseRegs.wr {x : MCSP.Instance} {d : Data 28} (hb : BaseRegs x d)
    (a v : ℕ) : BaseRegs x (d.write a v) :=
  hb.of_regs_eq fun _ _ _ => by wram_simp

private theorem obdd_shift_add_lt_four_pow {n U t : ℕ} (hU : U < 2 ^ n) (ht : t < 2 ^ n) :
    U <<< n + t < 4 ^ n := by
  have h4eq : 4 ^ n = 2 ^ n * 2 ^ n := by
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  rw [Nat.shiftLeft_eq]
  have hle := Nat.mul_le_mul_right (2 ^ n) hU
  rw [Nat.succ_mul] at hle; omega

private theorem obdd_row_lt_of_lt {n V U t : ℕ} (hVU : V < U) (ht : t < 2 ^ n) :
    idBase n + (V <<< n) + t < idBase n + (U <<< n) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hle := Nat.mul_le_mul_right (2 ^ n) hVU
  rw [Nat.succ_mul] at hle; omega

private theorem obdd_row_lt_stampBase {n U t : ℕ} (hU : U < 2 ^ n) (ht : t < 2 ^ n) :
    idBase n + (U <<< n) + t < stampBase n := by
  have hle := obdd_shift_add_lt_four_pow hU ht
  dsimp only [idBase, stampBase]; omega

/-- Any code preserving registers `1..13` preserves `BaseRegs`. -/
private theorem BaseRegs.of_preserves {x : MCSP.Instance} {w T : ℕ} {c : Code .standard 28}
    {d y : Data 28} (hb : BaseRegs x d) (he : ExecWithin w c d y T)
    (hpres : ∀ i : Fin 28, 1 ≤ i.val → i.val ≤ 13 → c.Preserves i) : BaseRegs x y :=
  hb.of_regs_eq fun i h1 h2 => he.regs_eq (hpres i h1 h2)

private theorem preserves_base_canonHashStore {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    canonHashStoreCode.Preserves i := by
  simp only [canonHashStoreCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, and_true, rTmp1, rTmp2, rTmp3, rTmp4, rNextId,
    Fin.ext_iff]
  omega

private theorem preserves_base_canonOuterSetup {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    canonOuterSetupCode.Preserves i := by
  simp only [canonOuterSetupCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    rS, rTmp1, rTmp2, rBitJ, rRowU, rRowUp, rNextId, rStamp, rSub, rDone, Fin.ext_iff]
  omega

private theorem preserves_base_canonSubStep {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    canonSubStepCode.Preserves i := by
  simp only [canonSubStepCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    rSub, rDone, Fin.ext_iff]
  omega

/-- Postcondition after canonicalizing all free-variable masks `U < limit`. -/
private structure CanonUpTo (x : MCSP.Instance) (limit : ℕ) (mem : ℕ → ℕ) : Prop where
  cnt : ∀ U < limit, mem (cntBase x.arity + U) =
    (subfunctions x.function (maskToFinset (n := x.arity) U)).card
  id_lt : ∀ U < limit, ∀ sub ∈ submaskSet (2 ^ x.arity - 1 - U),
    0 < x.arity → mem (idBase x.arity + (U <<< x.arity) + sub) < 2 ^ x.arity
  id_iff : ∀ U < limit, ∀ sub₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
    ∀ sub₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
      mem (idBase x.arity + (U <<< x.arity) + sub₁) =
        mem (idBase x.arity + (U <<< x.arity) + sub₂) ↔
          subfunAt x.function U sub₁ = subfunAt x.function U sub₂
  stamp_le : ∀ key < 4 ^ x.arity, mem (stampBase x.arity + key) ≤ limit
  table_eq : ∀ j (hj : j < 2 ^ x.arity), mem (3 + j) = (x.table ⟨j, hj⟩).toNat

private theorem maskToFinset_zero (n : ℕ) : maskToFinset (n := n) 0 = ∅ := by
  ext i
  simp [maskToFinset, Nat.zero_testBit]

private theorem maskToFinset_all (n : ℕ) : maskToFinset (n := n) (2 ^ n - 1) = Finset.univ := by
  ext i
  simp [maskToFinset]

private theorem and_two_pow_eq_zero_iff (S i : ℕ) : (S &&& 2 ^ i = 0) ↔ S.testBit i = false := by
  constructor
  · intro h0
    have := congrArg (fun v => v.testBit i) h0
    rwa [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
  · intro hf
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hki : i = k
    · subst hki
      simp [hf]
    · simp [hki]

private theorem iterate_add_one (k a : ℕ) : (· + 1)^[k] a = a + k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    omega

private theorem iterationSum_add_one (f : ℕ → ℕ) (k a : ℕ) :
    iterationSum (· + 1) f k a = ∑ i ∈ Finset.range k, f (a + i) := by
  induction k generalizing a with
  | zero => simp [iterationSum]
  | succ k ih =>
    rw [iterationSum, ih (a + 1), Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg f (by omega)

private theorem submask_filter_step_zero {S : ℕ} (h0 : 0 ∈ submaskSet S) :
    submaskSet S = insert 0 ((submaskSet S).filter (0 < ·)) := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_filter]
  constructor
  · intro ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr ⟨ht, hpos⟩
  · rintro (rfl | ⟨ht, _⟩)
    · exact h0
    · exact ht

private theorem submask_filter_step_pos {S sub : ℕ} (hsub : sub ∈ submaskSet S) (hpos : 0 < sub) :
    (submaskSet S).filter (((sub - 1) &&& S) < ·) =
      insert sub ((submaskSet S).filter (sub < ·)) := by
  obtain ⟨_, hstep_lt, hstep_max⟩ := submask_step_spec hsub hpos
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hgt⟩
    by_cases htsub : t = sub
    · exact Or.inl htsub
    · refine Or.inr ⟨ht, ?_⟩
      by_contra hle
      have := hstep_max t ht (by omega)
      omega
  · rintro (rfl | ⟨ht, hgt⟩)
    · exact ⟨hsub, hstep_lt⟩
    · exact ⟨ht, lt_trans hstep_lt hgt⟩

private theorem exec_dpDecisionCode (x : MCSP.Instance) {w v : ℕ} (hw : 2 * x.arity + 4 ≤ w)
    {d : Data 28} (hb : BaseRegs x d)
    (hv : d.mem (dpBase x.arity + (2 ^ x.arity - 1)) = v) :
    ∃ y, ExecWithin w dpDecisionCode d y 5 ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ v ≤ x.threshold) := by
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hfdpAll : Fits w (dpBase x.arity + (2 ^ x.arity - 1)) :=
    obdd_addr_fits hw (by dsimp only [dpBase]; omega)
  wram_exec [dpDecisionCode, hb.dpB, hb.all, hb.thr, hb.zero, hb.one, hv]
  · refine ⟨by wram_simp, ?_⟩
    have hlt_thr : x.threshold < v := ‹_›
    change (_ = 1) ↔ _
    wram_simp
    exact ⟨False.elim, fun h => by omega⟩
  · refine ⟨by wram_simp, ?_⟩
    have hge_thr : ¬x.threshold < v := ‹_›
    change (_ = 1) ↔ _
    wram_simp
    exact ⟨fun _ => by omega, fun _ => trivial⟩

private def InitU0Inv (x : MCSP.Instance) (j : ℕ) (d : Data 28) : Prop :=
  j ≤ 2 ^ x.arity ∧
  BaseRegs x d ∧
  d.regs rSub = j ∧
  d.regs rTmp3 = (if ∃ t < j, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false then 1 else 0) ∧
  d.regs rTmp4 = (if ∃ t < j, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true then 1 else 0) ∧
  (∀ t (_ : t < j) (htN : t < 2 ^ x.arity),
    d.mem (idBase x.arity + t) = (x.table ⟨t, htN⟩).toNat) ∧
  (∀ a, ¬(idBase x.arity ≤ a ∧ a < idBase x.arity + j) →
    d.mem a = (Data.init (encodeMCSPWords x) : Data 28).mem a)

private theorem exec_initU0Body (x : MCSP.Instance) {w j : ℕ} (hw : 2 * x.arity + 4 ≤ w)
    {y : Data 28} (hy : InitU0Inv x j y) (hjlt : j < 2 ^ x.arity) :
    ∃ z, ExecWithin w initU0Body y z 8 ∧ InitU0Inv x (j + 1) z ∧ z.regs rSub = j + 1 := by
  obtain ⟨_, hyb, hysub, hy3, hy4, hyid, hyfr⟩ := hy
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hf3j : Fits w (3 + j) := obdd_addr_fits hw (by omega)
  have hfidj : Fits w (idBase x.arity + j) := obdd_addr_fits hw (by dsimp only [idBase]; omega)
  have hfj1 : Fits w (j + 1) := obdd_addr_fits hw (by omega)
  have hmem_tab : y.mem (3 + j) = (x.table ⟨j, hjlt⟩).toNat := by
    rw [hyfr (3 + j) (by simp only [idBase]; omega)]
    exact init_mem_table x hjlt
  have hmem_upd :
      (∀ t (_ : t < j + 1) (htN : t < 2 ^ x.arity),
        Function.update y.mem (idBase x.arity + j) (x.table ⟨j, hjlt⟩).toNat
          (idBase x.arity + t) = (x.table ⟨t, htN⟩).toNat) ∧
      (∀ a, ¬(idBase x.arity ≤ a ∧ a < idBase x.arity + (j + 1)) →
        Function.update y.mem (idBase x.arity + j) (x.table ⟨j, hjlt⟩).toNat a =
          (Data.init (encodeMCSPWords x) : Data 28).mem a) := by
    refine ⟨fun t ht htN => ?_, fun a ha => ?_⟩
    · by_cases htj : t = j
      · subst htj
        rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hyid t (by omega) htN
    · rw [Function.update_of_ne (by omega)]
      exact hyfr a (by omega)
  have hiff_ne : ∀ b : Bool, x.table ⟨j, hjlt⟩ ≠ b →
      ((∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = b) ↔
        ∃ t < j, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = b) := fun b hne =>
    ⟨fun ⟨t, htj1, htN, htv⟩ =>
      if htj : t = j then absurd (htj ▸ htv) hne else ⟨t, by omega, htN, htv⟩,
     fun ⟨t, htj, htN, htv⟩ => ⟨t, by omega, htN, htv⟩⟩
  wram_exec [initU0Body, hyb.zero, hyb.one, hyb.three, hyb.n, hyb.thr, hyb.twoN, hyb.all,
    hyb.fourN, hyb.cntB, hyb.dpB, hyb.idB, hyb.stampB, hyb.valB, hysub, hmem_tab]
  · have hfalse : x.table ⟨j, hjlt⟩ = false := by
      have h0 : (x.table ⟨j, hjlt⟩).toNat = 0 := ‹_›
      cases ht : x.table ⟨j, hjlt⟩ <;> simp [ht] at h0 ⊢
    refine ⟨⟨by omega,
      by repeat (first | exact hyb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
      by wram_simp,
      by wram_simp [hyb.one, show ∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false from
        ⟨j, by omega, hjlt, hfalse⟩],
      by wram_simp [hy4, hiff_ne true (by rw [hfalse]; decide)],
      fun t ht htN => by simpa only [Data.set_mem, Data.write_mem] using hmem_upd.1 t ht htN,
      fun a ha => by simpa only [Data.set_mem, Data.write_mem] using hmem_upd.2 a ha⟩,
      by wram_simp⟩
  · have htrue : x.table ⟨j, hjlt⟩ = true := by
      have hne : (x.table ⟨j, hjlt⟩).toNat ≠ 0 := ‹_›
      cases ht : x.table ⟨j, hjlt⟩ <;> simp [ht] at hne ⊢
    refine ⟨⟨by omega,
      by repeat (first | exact hyb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
      by wram_simp,
      by wram_simp [hy3, hiff_ne false (by rw [htrue]; decide)],
      by wram_simp [hyb.one, show ∃ t < j + 1, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true from
        ⟨j, by omega, hjlt, htrue⟩],
      fun t ht htN => by simpa only [Data.set_mem, Data.write_mem] using hmem_upd.1 t ht htN,
      fun a ha => by simpa only [Data.set_mem, Data.write_mem] using hmem_upd.2 a ha⟩,
      by wram_simp⟩

private theorem card_subfunctions_zero_eq (x : MCSP.Instance) :
    (subfunctions x.function (maskToFinset (n := x.arity) 0)).card =
      (if ∃ t < 2 ^ x.arity, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = false then 1 else 0) +
      (if ∃ t < 2 ^ x.arity, ∃ ht : t < 2 ^ x.arity, x.table ⟨t, ht⟩ = true then 1 else 0) := by
  classical
  set N := 2 ^ x.arity
  rw [← image_subfunAt_eq_subfunctions x.function (Nat.two_pow_pos x.arity)]
  have hsub_all : submaskSet (N - 1 - 0) = Finset.range N := by
    ext t
    simp only [Nat.sub_zero,
      mem_submaskSet_iff_subset (by have := Nat.one_le_two_pow (n := x.arity); omega : N - 1 < N),
      Finset.mem_range]
    dsimp only [N]
    rw [maskToFinset_all]
    exact ⟨fun h => h.1, fun ht => ⟨ht, Finset.subset_univ _⟩⟩
  rw [hsub_all]
  let constFn (b : Bool) : BooleanFunction x.arity := fun _ => b
  have hmemB (b : Bool) : constFn b ∈ (Finset.range N).image (subfunAt x.function 0) ↔
      ∃ t < N, ∃ ht : t < N, x.table ⟨t, ht⟩ = b := by
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, hteq⟩
      have := congrFun hteq (fun _ => false)
      rw [subfunAt_zero_eq_const x ht] at this
      exact ⟨t, ht, ht, this⟩
    · rintro ⟨t, ht, _, htb⟩
      exact ⟨t, ht, funext fun _ => by rw [subfunAt_zero_eq_const x ht, htb]⟩
  have hsub_pair : (Finset.range N).image (subfunAt x.function 0) ⊆
      ({constFn false, constFn true} : Finset (BooleanFunction x.arity)) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have ht' : t < N := Finset.mem_range.mp ht
    have hfun : subfunAt x.function 0 t = constFn (x.table ⟨t, ht'⟩) :=
      funext fun a => subfunAt_zero_eq_const x ht' a
    rw [hfun]
    cases x.table ⟨t, ht'⟩ <;> simp
  have hneFT : constFn false ≠ constFn true :=
    fun h => Bool.noConfusion (congrFun h (fun _ => false))
  have hcard : ((Finset.range N).image (subfunAt x.function 0)).card =
      ∑ g ∈ ({constFn false, constFn true} : Finset (BooleanFunction x.arity)),
        if g ∈ (Finset.range N).image (subfunAt x.function 0) then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_pair]
  rw [hcard, Finset.sum_pair hneFT]
  simp only [hmemB, N]

private theorem exec_initU0Code (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) {d0 : Data 28} (hb : BaseRegs x d0)
    (hmem : d0.mem = (Data.init (encodeMCSPWords x) : Data 28).mem) :
    ∃ y, ExecWithin w initU0Code d0 y (10 * 2 ^ x.arity + 7) ∧
      BaseRegs x y ∧ CanonUpTo x 1 y.mem := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hf2 : Fits w 2 := obdd_fits_bound hw (by omega)
  set N := 2 ^ x.arity
  unfold initU0Code
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.all, hb.fourN,
    hb.cntB, hb.dpB, hb.idB, hb.stampB, hb.valB]
  refine WP.name fun d1 hd1 => ?_
  have hd1_sub : d1.regs rSub = 0 := by
    subst hd1
    wram_simp
  have hd1_I : InitU0Inv x 0 d1 := by
    subst hd1
    refine ⟨Nat.zero_le N, by repeat (first | exact hb | apply BaseRegs.st _ (by decide)),
      by wram_simp, ?_, ?_, fun _ h _ => by omega, fun a _ => by simp [Data.set_mem, hmem]⟩
    · wram_simp
      simp
    · wram_simp
      simp
  have hloop : ∃ z, ExecWithin w (.loop (.lt rSub rTwoN) initU0Body) d1 z
      ((N - 0) * (8 + 2) + 2) ∧ InitU0Inv x N z ∧ z.regs rSub = N := by
    rw [← hd1_sub]
    apply ExecWithin.loop_count (index := rSub) (limit := rTwoN) (N := N) (T := 8) (InitU0Inv x)
    · exact fun _ hy => hy.2.1.twoN
    · exact fun _ hy hlt => exec_initU0Body x hw hy hlt
    · omega
    · simpa only [hd1_sub] using hd1_I
  wram_call hloop with z ⟨⟨_, hzb, _, hz3, hz4, hzid, hzfr⟩, _⟩
  have hfsum : Fits w (z.regs rTmp3 + z.regs rTmp4) := by
    rw [hz3, hz4]
    split_ifs <;> exact obdd_fits_bound hw (by omega)
  have hsub_lt : ∀ sub ∈ submaskSet (N - 1 - 0), sub < N := fun sub hsub => by
    have := mem_submaskSet_iff.mp hsub
    rw [Nat.sub_zero] at this
    have : sub ≤ N - 1 := this ▸ Nat.and_le_right
    omega
  wram_exec [hzb.cntB]
  refine ⟨by repeat (first | exact hzb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain rfl : U = 0 := by omega
    simp only [Data.write_mem, Data.set_mem, Nat.add_zero, Function.update_self, hz3, hz4,
      card_subfunctions_zero_eq, N]
  · intro U hU sub hsub hn
    obtain rfl : U = 0 := by omega
    have hlt := hsub_lt sub hsub
    simp only [Data.write_mem, Data.set_mem, Nat.zero_shiftLeft, Nat.add_zero]
    rw [Function.update_of_ne (by dsimp only [idBase, cntBase]; omega), hzid sub hlt hlt]
    have hpow2 : 2 ≤ 2 ^ x.arity := by simpa using Nat.pow_le_pow_right Nat.two_pos hn
    cases x.table ⟨sub, hlt⟩
    · exact Nat.two_pow_pos _
    · exact lt_of_lt_of_le (by decide) hpow2
  · intro U hU sub₁ hsub₁ sub₂ hsub₂
    obtain rfl : U = 0 := by omega
    have hlt₁ := hsub_lt sub₁ hsub₁
    have hlt₂ := hsub_lt sub₂ hsub₂
    simp only [Data.write_mem, Data.set_mem, Nat.zero_shiftLeft, Nat.add_zero]
    rw [Function.update_of_ne (by dsimp only [idBase, cntBase]; omega),
      Function.update_of_ne (by dsimp only [idBase, cntBase]; omega),
      hzid sub₁ hlt₁ hlt₁, hzid sub₂ hlt₂ hlt₂]
    constructor
    · intro heq
      have hbeq : x.table ⟨sub₁, hlt₁⟩ = x.table ⟨sub₂, hlt₂⟩ := by
        cases h1 : x.table ⟨sub₁, hlt₁⟩ <;> cases h2 : x.table ⟨sub₂, hlt₂⟩ <;>
          simp [h1, h2] at heq ⊢
      exact funext fun _ => by
        rw [subfunAt_zero_eq_const x hlt₁, subfunAt_zero_eq_const x hlt₂, hbeq]
    · intro heq
      have := congrFun heq (fun _ => false)
      rw [subfunAt_zero_eq_const x hlt₁, subfunAt_zero_eq_const x hlt₂] at this
      rw [this]
  · intro key hkey
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by dsimp only [stampBase, cntBase]; omega),
      hzfr (stampBase x.arity + key) (by dsimp only [stampBase, idBase]; omega),
      init_mem_of_ge x (by dsimp only [stampBase]; omega)]
    omega
  · intro j hj
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by dsimp only [cntBase]; omega),
      hzfr (3 + j) (by dsimp only [idBase]; omega)]
    exact init_mem_table x hj

/-- Processed submask set during canonicalization at free-variable mask `U`. -/
private def canonProc (n U sub done : ℕ) : Finset ℕ :=
  if done = 1 then (submaskSet (2 ^ n - 1 - U)).filter (sub < ·)
  else submaskSet (2 ^ n - 1 - U)

/-- Context for the inner subcube canonicalization loop at free-variable mask `U`. -/
private structure CanonInnerInv (x : MCSP.Instance) (U U' bitJ : ℕ) (d0 : Data 28)
    (sub done : ℕ) (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = U
  rS_eq : d.regs rS = 2 ^ x.arity - 1 - U
  rRowU_eq : d.regs rRowU = idBase x.arity + (U <<< x.arity)
  rRowUp_eq : d.regs rRowUp = idBase x.arity + (U' <<< x.arity)
  rBitJ_eq : d.regs rBitJ = bitJ
  rStamp_eq : d.regs rStamp = U + 1
  rSub_eq : d.regs rSub = sub
  rDone_eq : d.regs rDone = done
  state_ok : done = 0 ∨ (done = 1 ∧ sub ∈ submaskSet (2 ^ x.arity - 1 - U))
  nextId_eq : d.regs rNextId =
    ((canonProc x.arity U sub done).image (subfunAt x.function U)).card
  proc_mem : ∀ t ∈ canonProc x.arity U sub done,
    let key := (d0.mem (idBase x.arity + (U' <<< x.arity) + t) <<< x.arity) +
      d0.mem (idBase x.arity + (U' <<< x.arity) + t + bitJ)
    d.mem (idBase x.arity + (U <<< x.arity) + t) < d.regs rNextId ∧
    d.mem (stampBase x.arity + key) = U + 1 ∧
    d.mem (valBase x.arity + key) = d.mem (idBase x.arity + (U <<< x.arity) + t)
  stamp_back : ∀ key < 4 ^ x.arity,
    d.mem (stampBase x.arity + key) = U + 1 →
      ∃ t ∈ canonProc x.arity U sub done,
        (d0.mem (idBase x.arity + (U' <<< x.arity) + t) <<< x.arity) +
          d0.mem (idBase x.arity + (U' <<< x.arity) + t + bitJ) = key ∧
        d.mem (valBase x.arity + key) = d.mem (idBase x.arity + (U <<< x.arity) + t)
  proc_iff : ∀ t₁ ∈ canonProc x.arity U sub done,
    ∀ t₂ ∈ canonProc x.arity U sub done,
      d.mem (idBase x.arity + (U <<< x.arity) + t₁) =
        d.mem (idBase x.arity + (U <<< x.arity) + t₂) ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂
  stamp_le : ∀ key < 4 ^ x.arity, d.mem (stampBase x.arity + key) ≤ U + 1
  frame : ∀ a, a < idBase x.arity + (U <<< x.arity) ∨
      (idBase x.arity + (U <<< x.arity) + 2 ^ x.arity ≤ a ∧ a < stampBase x.arity) →
    d.mem a = d0.mem a

/-- Pair hash key `(id0 <<< n) + id1` for subcube `(U, t)` split along bit `bitJ`. -/
private def canonPairKey (n U' bitJ : ℕ) (mem0 : ℕ → ℕ) (t : ℕ) : ℕ :=
  (mem0 (idBase n + (U' <<< n) + t) <<< n) + mem0 (idBase n + (U' <<< n) + t + bitJ)

private theorem canonPairKey_spec (x : MCSP.Instance) {U U' : ℕ} {j : Fin x.arity}
    (hUlt : U < 2 ^ x.arity) (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {mem0 : ℕ → ℕ} (hc : CanonUpTo x U mem0) :
    let S := 2 ^ x.arity - 1 - U
    (∀ t ∈ submaskSet S, canonPairKey x.arity U' (2 ^ j.val) mem0 t < 4 ^ x.arity) ∧
    (∀ t₁ ∈ submaskSet S, ∀ t₂ ∈ submaskSet S,
      canonPairKey x.arity U' (2 ^ j.val) mem0 t₁ =
        canonPairKey x.arity U' (2 ^ j.val) mem0 t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂) := by
  have hn_pos : 0 < x.arity := Fin.pos j
  have hU_ge : 2 ^ j.val ≤ U := by
    by_contra hlt
    have hf := Nat.testBit_lt_two_pow (by omega : U < 2 ^ j.val)
    simp [maskToFinset, hf] at hjU
  have hU'_lt : U' < U := by
    have := Nat.two_pow_pos j.val
    omega
  have hU'_ltN : U' < 2 ^ x.arity := lt_trans hU'_lt hUlt
  refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · obtain ⟨ht1, ht2⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht
    have h0lt := hc.id_lt U' hU'_lt t ht1 hn_pos
    have h1lt := hc.id_lt U' hU'_lt (t + 2 ^ j.val) ht2 hn_pos
    rw [← Nat.add_assoc] at h1lt
    dsimp only [canonPairKey]
    rw [Nat.shiftLeft_eq]
    have h4 : 4 ^ x.arity = 2 ^ x.arity * 2 ^ x.arity := by
      rw [← pow_add, show x.arity + x.arity = 2 * x.arity by omega, pow_mul]
      norm_num
    have hmul := Nat.mul_le_mul_right (2 ^ x.arity) h0lt
    rw [Nat.succ_mul] at hmul
    omega
  · obtain ⟨ht₁a, ht₁b⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht₁
    obtain ⟨ht₂a, ht₂b⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht₂
    have h0b := hc.id_lt U' hU'_lt (t₁ + 2 ^ j.val) ht₁b hn_pos
    have h1b := hc.id_lt U' hU'_lt (t₂ + 2 ^ j.val) ht₂b hn_pos
    rw [← Nat.add_assoc] at h0b h1b
    simp only [Nat.shiftLeft_eq] at h0b h1b
    rw [subfunAt_eq_iff_split x.function hUlt hjU hU'_mask ht₁ ht₂,
      ← hc.id_iff U' hU'_lt t₁ ht₁a t₂ ht₂a,
      ← hc.id_iff U' hU'_lt (t₁ + 2 ^ j.val) ht₁b (t₂ + 2 ^ j.val) ht₂b,
      ← Nat.add_assoc, ← Nat.add_assoc]
    dsimp only [canonPairKey]
    simp only [Nat.shiftLeft_eq]
    constructor
    · intro heq
      have hmod := congrArg (· % 2 ^ x.arity) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt h0b, Nat.mod_eq_of_lt h1b] at hmod
      have hdiv := congrArg (· / 2 ^ x.arity) heq
      rw [add_comm (mem0 _ * 2 ^ x.arity), add_comm (mem0 _ * 2 ^ x.arity),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt h0b, Nat.div_eq_of_lt h1b, zero_add, zero_add] at hdiv
      exact ⟨hdiv, hmod⟩
    · rintro ⟨hL, hR⟩
      rw [hL, hR]

private theorem canonProc_step {n U sub : ℕ} (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) :
    let S := 2 ^ n - 1 - U
    let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& S, 1)
    (st'.2 = 0 ∨ (st'.2 = 1 ∧ st'.1 ∈ submaskSet S)) ∧
    canonProc n U st'.1 st'.2 = insert sub (canonProc n U sub 1) := by
  by_cases hsub0 : sub = 0
  · subst hsub0
    refine ⟨Or.inl rfl, ?_⟩
    simp only [↓reduceIte, canonProc, show (0 : ℕ) ≠ 1 by decide]
    exact submask_filter_step_zero hsub
  · have hpos : 0 < sub := Nat.pos_of_ne_zero hsub0
    refine ⟨Or.inr ⟨by simp [hsub0], by simp [hsub0, (submask_step_spec hsub hpos).1]⟩, ?_⟩
    simp only [hsub0, ↓reduceIte, canonProc]
    exact submask_filter_step_pos hsub hpos

private theorem canonInnerInv_hit (x : MCSP.Instance) {U U' bitJ sub : ℕ}
    (hUlt : U < 2 ^ x.arity) {d0 d d' : Data 28}
    (hInv : CanonInnerInv x U U' bitJ d0 sub 1 d)
    (hsubS : sub ∈ submaskSet (2 ^ x.arity - 1 - U))
    (hpairKey_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' bitJ d0.mem t < 4 ^ x.arity)
    (hpairKey_iff : ∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
      ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
        canonPairKey x.arity U' bitJ d0.mem t₁ = canonPairKey x.arity U' bitJ d0.mem t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂)
    (hcur : d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) = U + 1)
    (hd'm : d'.mem = Function.update d.mem (idBase x.arity + (U <<< x.arity) + sub)
      (d.mem (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub)))
    (hd'b : BaseRegs x d') (hd'U : d'.regs rU = U) (hd'S : d'.regs rS = 2 ^ x.arity - 1 - U)
    (hd'RowU : d'.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hd'RowUp : d'.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hd'BitJ : d'.regs rBitJ = bitJ) (hd'Stamp : d'.regs rStamp = U + 1)
    (hd'Next : d'.regs rNextId = d.regs rNextId)
    (hd'Sub : d'.regs rSub =
      (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).1)
    (hd'Done : d'.regs rDone =
      (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).2) :
    let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)
    CanonInnerInv x U U' bitJ d0 st'.1 st'.2 d' := by
  intro st'
  have hS_lt : 2 ^ x.arity - 1 - U < 2 ^ x.arity := by
    have := Nat.one_le_two_pow (n := x.arity); omega
  have hsub_ltN : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  have hrowU_lt_st : idBase x.arity + (U <<< x.arity) + sub < stampBase x.arity :=
    obdd_row_lt_stampBase hUlt hsub_ltN
  have hst_lt_val : stampBase x.arity < valBase x.arity := by
    have : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by decide)
    dsimp only [stampBase, valBase]
    omega
  obtain ⟨hstate', hproc_step⟩ := canonProc_step (n := x.arity) hsubS
  have hne_sub : ∀ t ∈ canonProc x.arity U sub 1, t ≠ sub := fun t ht h => by
    subst h
    simp [canonProc] at ht
  obtain ⟨t0, ht0_proc, ht0_key, ht0_val⟩ :=
    hInv.stamp_back _ (hpairKey_lt sub hsubS) hcur
  have ht0_S : t0 ∈ submaskSet (2 ^ x.arity - 1 - U) := by
    simp only [canonProc, ↓reduceIte] at ht0_proc
    exact Finset.filter_subset _ _ ht0_proc
  have hsf_eq : subfunAt x.function U sub = subfunAt x.function U t0 :=
    (hpairKey_iff sub hsubS t0 ht0_S).mp ht0_key.symm
  have himg_eq : ((canonProc x.arity U st'.1 st'.2).image (subfunAt x.function U)) =
      (canonProc x.arity U sub 1).image (subfunAt x.function U) := by
    rw [hproc_step, Finset.image_insert, Finset.insert_eq_of_mem
      (hsf_eq ▸ Finset.mem_image_of_mem _ ht0_proc)]
  refine
    { base := hd'b, rU_eq := hd'U, rS_eq := hd'S, rRowU_eq := hd'RowU, rRowUp_eq := hd'RowUp
      rBitJ_eq := hd'BitJ, rStamp_eq := hd'Stamp, rSub_eq := hd'Sub, rDone_eq := hd'Done
      state_ok := hstate'
      nextId_eq := by rw [hd'Next, hInv.nextId_eq, himg_eq]
      proc_mem := fun t ht => ?_
      stamp_back := fun key hkey hst => ?_
      proc_iff := fun t₁ ht₁ t₂ ht₂ => ?_
      stamp_le := fun key hkey => by
        rw [hd'm, Function.update_of_ne (by omega)]
        exact hInv.stamp_le key hkey
      frame := fun a ha => by
        rw [hd'm, Function.update_of_ne (by omega)]
        exact hInv.frame a ha }
  · rw [hd'm, hd'Next]
    rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · change _ ∧ _ ∧ _
      refine ⟨by rw [Function.update_self, ht0_val]; exact (hInv.proc_mem t0 ht0_proc).1, ?_, ?_⟩
      · rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le hrowU_lt_st (Nat.le_add_right _ _)))]
        exact hcur
      · rw [Function.update_self, Function.update_of_ne
          (ne_of_gt (lt_of_lt_of_le (lt_trans hrowU_lt_st hst_lt_val) (Nat.le_add_right _ _)))]
        rfl
    · have hne := hne_sub t ht
      have hm := hInv.proc_mem t ht
      refine ⟨by rw [Function.update_of_ne (by omega)]; exact hm.1, ?_, ?_⟩
      · rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le hrowU_lt_st (Nat.le_add_right _ _)))]
        exact hm.2.1
      · rw [Function.update_of_ne
          (ne_of_gt (lt_of_lt_of_le (lt_trans hrowU_lt_st hst_lt_val) (Nat.le_add_right _ _))),
          Function.update_of_ne (by omega)]
        exact hm.2.2
  · rw [hd'm, Function.update_of_ne (by omega)] at hst
    obtain ⟨t, ht, htk, htv⟩ := hInv.stamp_back key hkey hst
    have hne := hne_sub t ht
    refine ⟨t, hproc_step ▸ Finset.mem_insert_of_mem ht, htk, ?_⟩
    rw [hd'm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact htv
  · rw [hd'm]
    rcases Finset.mem_insert.mp (hproc_step ▸ ht₁) with rfl | ht₁ <;>
      rcases Finset.mem_insert.mp (hproc_step ▸ ht₂) with rfl | ht₂
    · simp
    · have hne := hne_sub t₂ ht₂
      rw [Function.update_self, Function.update_of_ne (by omega), ht0_val, hsf_eq]
      exact hInv.proc_iff t0 ht0_proc t₂ ht₂
    · have hne := hne_sub t₁ ht₁
      rw [Function.update_self, Function.update_of_ne (by omega), ht0_val, hsf_eq]
      exact hInv.proc_iff t₁ ht₁ t0 ht0_proc
    · have hne1 := hne_sub t₁ ht₁
      have hne2 := hne_sub t₂ ht₂
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hInv.proc_iff t₁ ht₁ t₂ ht₂

private theorem canonInnerInv_miss (x : MCSP.Instance) {U U' bitJ sub : ℕ}
    (hUlt : U < 2 ^ x.arity) {d0 d d' : Data 28}
    (hInv : CanonInnerInv x U U' bitJ d0 sub 1 d)
    (hsubS : sub ∈ submaskSet (2 ^ x.arity - 1 - U))
    (hpairKey_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' bitJ d0.mem t < 4 ^ x.arity)
    (hpairKey_iff : ∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
      ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
        canonPairKey x.arity U' bitJ d0.mem t₁ = canonPairKey x.arity U' bitJ d0.mem t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂)
    (hcur_ne : d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) ≠ U + 1)
    (hd'm : d'.mem =
      Function.update
        (Function.update
          (Function.update d.mem
            (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) (U + 1))
          (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) (d.regs rNextId))
        (idBase x.arity + (U <<< x.arity) + sub) (d.regs rNextId))
    (hd'b : BaseRegs x d') (hd'U : d'.regs rU = U) (hd'S : d'.regs rS = 2 ^ x.arity - 1 - U)
    (hd'RowU : d'.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hd'RowUp : d'.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hd'BitJ : d'.regs rBitJ = bitJ) (hd'Stamp : d'.regs rStamp = U + 1)
    (hd'Next : d'.regs rNextId = d.regs rNextId + 1)
    (hd'Sub : d'.regs rSub =
      (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).1)
    (hd'Done : d'.regs rDone =
      (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).2) :
    let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)
    CanonInnerInv x U U' bitJ d0 st'.1 st'.2 d' := by
  intro st'
  set keyS := canonPairKey x.arity U' bitJ d0.mem sub
  have hS_lt : 2 ^ x.arity - 1 - U < 2 ^ x.arity :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
  have hrow_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      idBase x.arity + (U <<< x.arity) + t < stampBase x.arity := fun t ht =>
    obdd_row_lt_stampBase hUlt ((mem_submaskSet_iff_subset hS_lt).mp ht).1
  have hsub_ltN : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  have hrowU_lt_st := hrow_lt sub hsubS
  have hst_lt_val : ∀ k < 4 ^ x.arity, stampBase x.arity + k < valBase x.arity := fun k hk => by
    dsimp only [stampBase, valBase]
    omega
  have hstS_lt_val := hst_lt_val keyS (hpairKey_lt sub hsubS)
  obtain ⟨hstate', hproc_step⟩ := canonProc_step (n := x.arity) hsubS
  have hproc_sub : ∀ t ∈ canonProc x.arity U sub 1,
      t ∈ submaskSet (2 ^ x.arity - 1 - U) ∧ t ≠ sub := fun t ht => by
    simp only [canonProc, ↓reduceIte, Finset.mem_filter] at ht
    exact ⟨ht.1, ne_of_gt ht.2⟩
  have hsf_notmem : subfunAt x.function U sub ∉
      (canonProc x.arity U sub 1).image (subfunAt x.function U) := by
    rintro hmem
    obtain ⟨t0, ht0_proc, ht0_eq⟩ := Finset.mem_image.mp hmem
    have hkeq : canonPairKey x.arity U' bitJ d0.mem t0 = keyS :=
      (hpairKey_iff t0 (hproc_sub t0 ht0_proc).1 sub hsubS).mpr ht0_eq
    exact hcur_ne (hkeq ▸ (hInv.proc_mem t0 ht0_proc).2.1)
  have hwr_other : ∀ a, a ≠ idBase x.arity + (U <<< x.arity) + sub →
      a ≠ valBase x.arity + keyS → a ≠ stampBase x.arity + keyS → d'.mem a = d.mem a :=
    fun a h1 h2 h3 => by
      rw [hd'm, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hread_proc : ∀ t ∈ canonProc x.arity U sub 1,
      d'.mem (idBase x.arity + (U <<< x.arity) + t) =
        d.mem (idBase x.arity + (U <<< x.arity) + t) := fun t ht => by
    have hlt := hrow_lt t (hproc_sub t ht).1
    exact hwr_other _ (fun h => (hproc_sub t ht).2 (Nat.add_left_cancel h)) (by omega) (by omega)
  refine
    { base := hd'b, rU_eq := hd'U, rS_eq := hd'S, rRowU_eq := hd'RowU, rRowUp_eq := hd'RowUp
      rBitJ_eq := hd'BitJ, rStamp_eq := hd'Stamp, rSub_eq := hd'Sub, rDone_eq := hd'Done
      state_ok := hstate'
      nextId_eq := by
        rw [hd'Next, hproc_step, Finset.image_insert, Finset.card_insert_of_notMem hsf_notmem,
          hInv.nextId_eq]
      proc_mem := fun t ht => ?_, stamp_back := fun key hkey hst => ?_
      proc_iff := fun t₁ ht₁ t₂ ht₂ => ?_
      stamp_le := fun key hkey => by
        have := hst_lt_val key hkey
        by_cases hkeq : key = keyS
        · subst hkeq
          rw [hd'm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [hwr_other _ (by omega) (by omega) (by omega)]
          exact hInv.stamp_le key hkey
      frame := fun a ha => by
        have ha_lt : a < stampBase x.arity := by rcases ha with h1 | ⟨_, h2⟩ <;> omega
        rw [hwr_other a (by rcases ha with h1 | ⟨h1, _⟩ <;> omega) (by omega) (by omega)]
        exact hInv.frame a ha }
  · rw [hd'Next]
    rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · change d'.mem _ < _ ∧ d'.mem (stampBase x.arity + keyS) = U + 1 ∧
        d'.mem (valBase x.arity + keyS) = d'.mem _
      rw [hd'm]
      refine ⟨by simp, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
    · set keyT := canonPairKey x.arity U' bitJ d0.mem t
      change d'.mem _ < _ ∧ d'.mem (stampBase x.arity + keyT) = U + 1 ∧
        d'.mem (valBase x.arity + keyT) = d'.mem _
      have hkne : keyT ≠ keyS := fun h => hcur_ne (h ▸ (hInv.proc_mem t ht).2.1)
      have hst_t := hst_lt_val keyT (hpairKey_lt t (hproc_sub t ht).1)
      have hm := hInv.proc_mem t ht
      rw [hread_proc t ht, hwr_other (stampBase x.arity + keyT) (by omega) (by omega) (by omega),
        hwr_other (valBase x.arity + keyT) (by omega) (by omega) (by omega)]
      exact ⟨Nat.lt_succ_of_lt hm.1, hm.2.1, hm.2.2⟩
  · have := hst_lt_val key hkey
    by_cases hkeq : key = keyS
    · subst hkeq
      refine ⟨sub, hproc_step ▸ Finset.mem_insert_self _ _, rfl, ?_⟩
      rw [hd'm, Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    · rw [hwr_other _ (by omega) (by omega) (by omega)] at hst
      obtain ⟨t, ht, htk, htv⟩ := hInv.stamp_back key hkey hst
      refine ⟨t, hproc_step ▸ Finset.mem_insert_of_mem ht, htk, ?_⟩
      rw [hread_proc t ht, hwr_other (valBase x.arity + key) (by omega) (by omega) (by omega)]
      exact htv
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht₁) with rfl | ht₁ <;>
      rcases Finset.mem_insert.mp (hproc_step ▸ ht₂) with rfl | ht₂
    · simp
    · rw [hread_proc t₂ ht₂, hd'm, Function.update_self]
      exact ⟨fun h => absurd h (ne_of_gt (hInv.proc_mem t₂ ht₂).1),
        fun h => absurd (h ▸ Finset.mem_image_of_mem _ ht₂) hsf_notmem⟩
    · rw [hread_proc t₁ ht₁, hd'm, Function.update_self]
      exact ⟨fun h => absurd h (ne_of_lt (hInv.proc_mem t₁ ht₁).1),
        fun h => absurd (h.symm ▸ Finset.mem_image_of_mem _ ht₁) hsf_notmem⟩
    · rw [hread_proc t₁ ht₁, hread_proc t₂ ht₂]
      exact hInv.proc_iff t₁ ht₁ t₂ ht₂

/-- Standalone specification of `canonHashStoreCode` for a single subcube `(U, sub)`. -/
private theorem exec_canonHashStoreCode (x : MCSP.Instance) {w U U' sub : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {d0 d : Data 28} (hc : CanonUpTo x U d0.mem)
    (hInv : CanonInnerInv x U U' (2 ^ j.val) d0 sub 1 d) :
    let S := 2 ^ x.arity - 1 - U
    let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& S, 1)
    ∃ m, ExecWithin w canonHashStoreCode d m 17 ∧
      BaseRegs x m ∧
      m.regs rU = U ∧ m.regs rS = S ∧
      m.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      m.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      m.regs rBitJ = 2 ^ j.val ∧ m.regs rStamp = U + 1 ∧
      m.regs rSub = sub ∧ m.regs rDone = 1 ∧
      (∀ (d' : Data 28), d'.mem = m.mem →
        BaseRegs x d' → d'.regs rU = U → d'.regs rS = S →
        d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
        d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) →
        d'.regs rBitJ = 2 ^ j.val → d'.regs rStamp = U + 1 →
        d'.regs rNextId = m.regs rNextId →
        d'.regs rSub = st'.1 → d'.regs rDone = st'.2 →
        CanonInnerInv x U U' (2 ^ j.val) d0 st'.1 st'.2 d') := by
  have hn_pos : 0 < x.arity := Fin.pos j
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  have h_idB : idBase x.arity = 3 * 2 ^ x.arity + 4 := rfl
  have h_stB : stampBase x.arity = 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  have h_valB : valBase x.arity = 2 * 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  set N := 2 ^ x.arity
  set S := N - 1 - U
  let bitJ := 2 ^ j.val
  have hS_lt : S < N := by omega
  have hU'_lt : U' < U := hU'_eq ▸ Nat.sub_lt (by omega) (Nat.two_pow_pos j.val)
  have hU'_ltN : U' < N := lt_trans hU'_lt hUlt
  have hsubS : sub ∈ submaskSet S := (hInv.state_ok.resolve_left fun h => by omega).2
  have hsub_ltN : sub < N := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  obtain ⟨hpairKey_lt, hpairKey_iff⟩ := canonPairKey_spec x hUlt hjU hU'_eq hU'_mask hc
  obtain ⟨hsub1, hsub2⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask hsubS
  have hsub_add_ltN : sub + bitJ < N :=
    ((mem_submaskSet_iff_subset (by omega : N - 1 - U' < N)).mp hsub2).1
  have hread0 : d.mem (idBase x.arity + (U' <<< x.arity) + sub) =
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub) :=
    hInv.frame _ (Or.inl (obdd_row_lt_of_lt hU'_lt hsub_ltN))
  have hread1 : d.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ) =
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ) :=
    hInv.frame _ (Or.inl (add_assoc (idBase x.arity + (U' <<< x.arity)) sub bitJ ▸
      obdd_row_lt_of_lt hU'_lt hsub_add_ltN))
  dsimp only [bitJ] at hread1
  have hid0_lt := hc.id_lt U' hU'_lt sub hsub1 hn_pos
  have hkey_lt : d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity +
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ) < 4 ^ x.arity :=
    hpairKey_lt sub hsubS
  have hnext_lt : d.regs rNextId < N := by
    have hproc_ss : canonProc x.arity U sub 1 ⊂ submaskSet S :=
      (Finset.ssubset_iff_of_subset (by simp [canonProc, S, N])).mpr
        ⟨sub, hsubS, by simp [canonProc]⟩
    have h1 : d.regs rNextId < (submaskSet S).card :=
      hInv.nextId_eq ▸ Finset.card_image_le.trans_lt (Finset.card_lt_card hproc_ss)
    rw [card_submaskSet hS_lt] at h1
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity)))
  have hshU := obdd_shift_add_lt_four_pow hUlt hsub_ltN
  have hshU' := obdd_shift_add_lt_four_pow hU'_ltN hsub_ltN
  have hshU'1 := obdd_shift_add_lt_four_pow hU'_ltN hsub_add_ltN
  have hshId0 := obdd_shift_add_lt_four_pow hid0_lt (Nat.two_pow_pos x.arity)
  have hfa0 : Fits w (idBase x.arity + (U' <<< x.arity) + sub) := obdd_addr_fits hw (by omega)
  have hfa1 : Fits w (idBase x.arity + (U' <<< x.arity) + sub + bitJ) :=
    obdd_addr_fits hw (by omega)
  have hfsh0 : Fits w (d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity) :=
    obdd_addr_fits hw (by omega)
  have hfkey : Fits w (d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity +
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ)) := obdd_addr_fits hw (by omega)
  have hfsAddr : Fits w (stampBase x.arity +
      (d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity +
        d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ))) := obdd_addr_fits hw (by omega)
  have hfvAddr : Fits w (valBase x.arity +
      (d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity +
        d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ))) := obdd_addr_fits hw (by omega)
  have hfdst : Fits w (idBase x.arity + (U <<< x.arity) + sub) := obdd_addr_fits hw (by omega)
  have hfnext1 : Fits w (d.regs rNextId + 1) := obdd_addr_fits hw (by omega)
  have hdb := hInv.base
  let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& S, 1)
  refine (WP.mono' (Q := fun m t => t ≤ 17 ∧
      m.regs rU = U ∧ m.regs rS = S ∧ m.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      m.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧ m.regs rBitJ = bitJ ∧
      m.regs rStamp = U + 1 ∧ m.regs rSub = sub ∧ m.regs rDone = 1 ∧
      (∀ (d' : Data 28), d'.mem = m.mem → BaseRegs x d' → d'.regs rU = U → d'.regs rS = S →
        d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
        d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) → d'.regs rBitJ = bitJ →
        d'.regs rStamp = U + 1 → d'.regs rNextId = m.regs rNextId →
        d'.regs rSub = st'.1 → d'.regs rDone = st'.2 →
        CanonInnerInv x U U' bitJ d0 st'.1 st'.2 d')) ?_
    (fun m t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨ht, hdb.of_preserves he (fun _ => preserves_base_canonHashStore),
        h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)).exists_execWithin
  wram_exec [canonHashStoreCode, hdb.zero, hdb.one, hdb.three, hdb.n, hdb.thr, hdb.twoN,
    hdb.all, hdb.fourN, hdb.cntB, hdb.dpB, hdb.idB, hdb.stampB, hdb.valB,
    hInv.rU_eq, hInv.rS_eq, hInv.rRowU_eq, hInv.rRowUp_eq, hInv.rBitJ_eq, hInv.rStamp_eq,
    hInv.rSub_eq, hInv.rDone_eq, hread0, hread1]
  · exact ⟨by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq, S, N],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rRowUp_eq],
      by wram_simp [hInv.rBitJ_eq, bitJ], by wram_simp [hInv.rStamp_eq],
      by wram_simp [hInv.rSub_eq], by wram_simp [hInv.rDone_eq],
      fun d' hd'm hd'b hd'U hd'S hd'RowU hd'RowUp hd'BitJ hd'Stamp hd'Next hd'Sub hd'Done =>
        canonInnerInv_hit x hUlt hInv hsubS hpairKey_lt hpairKey_iff ‹_›
          (by simpa only [Data.write_mem, Data.set_mem, canonPairKey] using hd'm) hd'b hd'U hd'S
          hd'RowU hd'RowUp hd'BitJ hd'Stamp (hd'Next.trans (by wram_simp)) hd'Sub hd'Done⟩
  · exact ⟨by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq, S, N],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rRowUp_eq],
      by wram_simp [hInv.rBitJ_eq, bitJ], by wram_simp [hInv.rStamp_eq],
      by wram_simp [hInv.rSub_eq], by wram_simp [hInv.rDone_eq],
      fun d' hd'm hd'b hd'U hd'S hd'RowU hd'RowUp hd'BitJ hd'Stamp hd'Next hd'Sub hd'Done =>
        canonInnerInv_miss x hUlt hInv hsubS hpairKey_lt hpairKey_iff ‹_›
          (by simpa only [Data.write_mem, Data.set_mem, canonPairKey] using hd'm) hd'b hd'U hd'S
          hd'RowU hd'RowUp hd'BitJ hd'Stamp (hd'Next.trans (by wram_simp)) hd'Sub hd'Done⟩

/-- Standalone specification of `canonSubStepCode` advancing `(sub, 1)` to `st'`. -/
private theorem exec_canonSubStepCode (x : MCSP.Instance) {w U U' sub : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUlt : U < 2 ^ x.arity)
    {d0 m : Data 28} (hmb : BaseRegs x m)
    (hmU : m.regs rU = U) (hmS : m.regs rS = 2 ^ x.arity - 1 - U)
    (hmRowU : m.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hmRowUp : m.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hmBitJ : m.regs rBitJ = 2 ^ j.val) (hmStamp : m.regs rStamp = U + 1)
    (hmSub : m.regs rSub = sub) (hmDone : m.regs rDone = 1) (hsub_lt : sub < 2 ^ x.arity)
    (hlift : ∀ (d' : Data 28), d'.mem = m.mem →
      BaseRegs x d' → d'.regs rU = U → d'.regs rS = 2 ^ x.arity - 1 - U →
      d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
      d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) →
      d'.regs rBitJ = 2 ^ j.val → d'.regs rStamp = U + 1 →
      d'.regs rNextId = m.regs rNextId →
      d'.regs rSub = (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).1 →
      d'.regs rDone = (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).2 →
      CanonInnerInv x U U' (2 ^ j.val) d0
        (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).1
        (if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)).2 d') :
    let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)
    ∃ y, ExecWithin w canonSubStepCode m y 4 ∧
      CanonInnerInv x U U' (2 ^ j.val) d0 st'.1 st'.2 y := by
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hfsub1 : Fits w (sub - 1) := obdd_addr_fits hw (by omega)
  have hfsubnext : Fits w ((sub - 1) &&& (2 ^ x.arity - 1 - U)) := by
    have : (sub - 1) &&& (2 ^ x.arity - 1 - U) ≤ 2 ^ x.arity - 1 - U := Nat.and_le_right
    exact obdd_addr_fits hw (by omega)
  let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ x.arity - 1 - U), 1)
  refine (WP.mono' (Q := fun y t => t ≤ 4 ∧ y.mem = m.mem ∧
      y.regs rU = U ∧ y.regs rS = 2 ^ x.arity - 1 - U ∧
      y.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      y.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      y.regs rBitJ = 2 ^ j.val ∧ y.regs rStamp = U + 1 ∧
      y.regs rNextId = m.regs rNextId ∧ y.regs rSub = st'.1 ∧ y.regs rDone = st'.2) ?_
    (fun y t he ⟨ht, hmem, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨ht, hlift y hmem (hmb.of_preserves he (fun _ => preserves_base_canonSubStep))
        h1 h2 h3 h4 h5 h6 h7 h8 h9⟩)).exists_execWithin
  wram_exec [canonSubStepCode, hmb.zero, hmb.one, hmS, hmSub, hmDone]
  · refine ⟨rfl, by wram_simp [hmU], by wram_simp [hmS], by wram_simp [hmRowU],
      by wram_simp [hmRowUp], by wram_simp [hmBitJ], by wram_simp [hmStamp],
      by wram_simp, by wram_simp [st', ‹sub = 0›, hmSub], by wram_simp [st', ‹sub = 0›, hmb.zero]⟩
  · refine ⟨rfl, by wram_simp [hmU], by wram_simp [hmS], by wram_simp [hmRowU],
      by wram_simp [hmRowUp], by wram_simp [hmBitJ], by wram_simp [hmStamp],
      by wram_simp, by wram_simp [st', ‹¬sub = 0›], by wram_simp [st', ‹¬sub = 0›, hmDone]⟩

/-- Standalone specification of `canonOuterSetupCode` establishing `CanonInnerInv` at `(S, 1)`. -/
private theorem exec_canonOuterSetupCode (x : MCSP.Instance) {w U : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    {j : Fin x.arity} (hU'_eq : (U &&& (U - 1)) = U - 2 ^ j.val)
    (hbitJ_eq : U - (U &&& (U - 1)) = 2 ^ j.val)
    {d0 : Data 28} (hb : BaseRegs x d0) (hrU : d0.regs rU = U)
    (hc : CanonUpTo x U d0.mem) :
    ∃ d1, ExecWithin w canonOuterSetupCode d0 d1 12 ∧
      CanonInnerInv x U (U &&& (U - 1)) (2 ^ j.val) d0 (2 ^ x.arity - 1 - U) 1 d1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h4n : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by omega)
  have h24 := obdd_two_pow_le_four_pow x.arity
  set S := 2 ^ x.arity - 1 - U
  set U' := U &&& (U - 1)
  have hU'_lt : U' < U := by have : 0 < 2 ^ j.val := Nat.two_pow_pos j.val; omega
  have hU'_ltN : U' < 2 ^ x.arity := lt_trans hU'_lt hUlt
  have hS_sub : S ∈ submaskSet S := by rw [mem_submaskSet_iff, Nat.and_self]
  have hshU : U <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hUlt (Nat.two_pow_pos x.arity)
  have hshU' : U' <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hU'_ltN (Nat.two_pow_pos x.arity)
  have hfS : Fits w S := obdd_addr_fits hw (by omega)
  have hfU1 : Fits w (U - 1) := obdd_addr_fits hw (by omega)
  have hfU' : Fits w U' := obdd_addr_fits hw (by omega)
  have hfbitJ : Fits w (2 ^ j.val) := obdd_addr_fits hw (by omega)
  have hfshU : Fits w (U <<< x.arity) := obdd_addr_fits hw (by omega)
  have hfshU' : Fits w (U' <<< x.arity) := obdd_addr_fits hw (by omega)
  have hfrowU : Fits w (idBase x.arity + (U <<< x.arity)) :=
    obdd_addr_fits hw (by dsimp only [idBase]; omega)
  have hfrowUp : Fits w (idBase x.arity + (U' <<< x.arity)) :=
    obdd_addr_fits hw (by dsimp only [idBase]; omega)
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hfStamp : Fits w (U + 1) := obdd_addr_fits hw (by omega)
  have hproc0 : canonProc x.arity U S 1 = ∅ := by
    ext t
    simp only [canonProc, ↓reduceIte, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and, not_lt]
    intro ht
    have h := mem_submaskSet_iff.mp ht
    exact h ▸ Nat.and_le_right
  refine (WP.mono' (Q := fun d1 t => t ≤ 12 ∧ d1.mem = d0.mem ∧
      d1.regs rU = U ∧ d1.regs rS = S ∧
      d1.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      d1.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      d1.regs rBitJ = 2 ^ j.val ∧ d1.regs rStamp = U + 1 ∧
      d1.regs rSub = S ∧ d1.regs rDone = 1 ∧ d1.regs rNextId = 0) ?_
    (fun d1 t he ⟨ht, hmem, hU, hS', hRU, hRUp, hBJ, hSt, hSub, hDn, hNx⟩ =>
      ⟨ht,
        { base := hb.of_preserves he (fun _ => preserves_base_canonOuterSetup)
          rU_eq := hU, rS_eq := hS', rRowU_eq := hRU, rRowUp_eq := hRUp
          rBitJ_eq := hBJ, rStamp_eq := hSt, rSub_eq := hSub, rDone_eq := hDn
          state_ok := Or.inr ⟨rfl, hS_sub⟩
          nextId_eq := by simp [hNx, hproc0]
          proc_mem := fun _ h => by simp [hproc0] at h
          stamp_back := fun key hkey hst => by
            rw [hmem] at hst
            have := hc.stamp_le key hkey
            omega
          proc_iff := fun _ h => by simp [hproc0] at h
          stamp_le := fun key hkey => hmem ▸ (hc.stamp_le key hkey).trans (Nat.le_succ U)
          frame := fun a _ => congrFun hmem a }⟩)).exists_execWithin
  wram_exec [canonOuterSetupCode, hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.all,
    hb.fourN, hb.cntB, hb.dpB, hb.idB, hb.stampB, hb.valB, hrU, hbitJ_eq]
  refine ⟨rfl, by wram_simp [hrU], by wram_simp [S], by wram_simp, by wram_simp [U'],
    by wram_simp [U', hbitJ_eq], by wram_simp, by wram_simp [S], by wram_simp, by wram_simp⟩

/-- Standalone loop lemma for the inner submask loop of `canonOuterBody`. -/
private theorem exec_canonInnerLoop (x : MCSP.Instance) {w U U' : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {d0 d1 : Data 28} (hc : CanonUpTo x U d0.mem)
    (hd1 : CanonInnerInv x U U' (2 ^ j.val) d0 (2 ^ x.arity - 1 - U) 1 d1) :
    ∃ (st' : ℕ × ℕ) (z : Data 28),
      ExecWithin w (.loop (.lt rZero rDone) canonInnerBody) d1 z
        (2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) * (21 + 2) + 2) ∧
      CanonInnerInv x U U' (2 ^ j.val) d0 st'.1 st'.2 z ∧ ¬Cond.Holds (.lt rZero rDone) z := by
  set S := 2 ^ x.arity - 1 - U
  have hS_lt : S < 2 ^ x.arity := by have := Nat.one_le_two_pow (n := x.arity); omega
  let μ : ℕ × ℕ → ℕ := fun st =>
    if st.2 = 1 then ((submaskSet S).filter (· ≤ st.1)).card else 0
  have hμ_init : μ (S, 1) = 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) := by
    simp only [μ, ↓reduceIte]
    have hfilt : (submaskSet S).filter (· ≤ S) = submaskSet S := by
      ext t; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro ht; have := mem_submaskSet_iff.mp ht; rw [← this]; exact Nat.and_le_right
    rw [hfilt, card_submaskSet hS_lt, maskToFinset_compl hUlt, Finset.card_compl, Fintype.card_fin]
  rw [← hμ_init]
  refine ExecWithin.loop_invariant_state (T := 21)
    (fun st d => CanonInnerInv x U U' (2 ^ j.val) d0 st.1 st.2 d) μ (s := (S, 1)) (x := d1)
    ?_ hd1
  rintro ⟨sub, done⟩ d hInv hcond
  have hdone1 : done = 1 ∧ sub ∈ submaskSet S := by
    simp only [Cond.holds_lt, hInv.base.zero, hInv.rDone_eq] at hcond
    rcases hInv.state_ok with rfl | h
    · omega
    · exact h
  rcases hdone1 with ⟨rfl, hsubS⟩
  have hsub_ltN : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  let st' : ℕ × ℕ := if sub = 0 then (0, 0) else ((sub - 1) &&& S, 1)
  have hrem_dec : μ st' < μ (sub, 1) := by
    by_cases hsub0 : sub = 0
    · subst hsub0; simp only [st', ↓reduceIte, μ]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨hsubS, le_rfl⟩⟩
    · simp only [st', hsub0, ↓reduceIte, μ]
      obtain ⟨_, hstep_lt, _⟩ := submask_step_spec hsubS (by omega)
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨sub, Finset.mem_filter.mpr ⟨hsubS, le_rfl⟩,
          fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
      · intro t ht
        obtain ⟨htS, htle⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨htS, htle.trans hstep_lt.le⟩
  obtain ⟨m, hm_exec, hmb, hmU, hmS, hmRowU, hmRowUp, hmBitJ, hmStamp, hmSub, hmDone, hlift⟩ :=
    exec_canonHashStoreCode x hw hUpos hUlt hjU hU'_eq hU'_mask hc hInv
  obtain ⟨y, hy_exec, hy_inv⟩ :=
    exec_canonSubStepCode x hw hUlt hmb hmU hmS hmRowU hmRowUp hmBitJ hmStamp hmSub hmDone
      hsub_ltN hlift
  exact ⟨st', y, hm_exec.seq hy_exec, hy_inv, hrem_dec⟩

/-- Execution of `canonOuterBody` for a single positive free-variable mask `U` (`1 ≤ U < 2 ^ n`).
-/
private theorem exec_canonOuterBody (x : MCSP.Instance) {w U : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    {d0 : Data 28} (hb : BaseRegs x d0) (hrU : d0.regs rU = U)
    (hc : CanonUpTo x U d0.mem) :
    ∃ y, ExecWithin w canonOuterBody d0 y
        (23 * 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) + 17) ∧
      BaseRegs x y ∧ y.regs rU = U + 1 ∧ CanonUpTo x (U + 1) y.mem := by
  have hn_pos : 0 < x.arity := by
    by_contra h0
    have heq0 : x.arity = 0 := by omega
    rw [heq0, pow_zero] at hUlt
    omega
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  obtain ⟨j, hjU, hU'_eq, hbitJ_eq, hU'_mask⟩ := clear_lowest_bit (by omega) hUlt
  set N := 2 ^ x.arity
  set S := N - 1 - U
  have hS_lt : S < N := by omega
  have hsetup := exec_canonOuterSetupCode x hw hUpos hUlt hU'_eq hbitJ_eq hb hrU hc
  unfold canonOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_call hsetup with d1 hd1_inv
  obtain ⟨st', hinner'⟩ := exec_canonInnerLoop x hw hUpos hUlt hjU hU'_eq hU'_mask hc hd1_inv
  wram_call hinner' with z ⟨hInvZ, hstopZ⟩
  have hzb := hInvZ.base
  have hdone0 : st'.2 = 0 := by
    simp only [Cond.holds_lt, hzb.zero, hInvZ.rDone_eq] at hstopZ
    rcases hInvZ.state_ok with h | ⟨h, _⟩
    · exact h
    · omega
  have hproc_all : canonProc x.arity U st'.1 st'.2 = submaskSet S := by
    simp [canonProc, hdone0, S, N]
  have hcntU : z.regs rNextId = (subfunctions x.function (maskToFinset (n := x.arity) U)).card := by
    rw [hInvZ.nextId_eq, hproc_all, image_subfunAt_eq_subfunctions x.function hUlt]
  have hnext_leN : z.regs rNextId ≤ N := by
    rw [hcntU, ← image_subfunAt_eq_subfunctions x.function hUlt]
    calc ((submaskSet S).image (subfunAt x.function U)).card
        ≤ (submaskSet S).card := Finset.card_image_le
      _ = 2 ^ (maskToFinset (n := x.arity) S).card := card_submaskSet hS_lt
      _ ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity))
  have hfcntU : Fits w (cntBase x.arity + U) := obdd_addr_fits hw (by dsimp only [cntBase]; omega)
  have hfU1' : Fits w (U + 1) := obdd_addr_fits hw (by omega)
  have hcnt_lt_id : ∀ V < N, cntBase x.arity + V < idBase x.arity := fun V hV => by
    dsimp only [cntBase, idBase]
    omega
  have hcntU_lt_row (V sub : ℕ) : cntBase x.arity + U < idBase x.arity + (V <<< x.arity) + sub :=
    Nat.lt_of_lt_of_le (hcnt_lt_id U hUlt)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  wram_exec [hzb.cntB, hzb.one, hInvZ.rU_eq]
  refine ⟨by repeat (first | exact hzb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
    by wram_simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    simp only [Data.set_mem, Data.write_mem]
    by_cases hVU : V = U
    · subst hVU
      rw [Function.update_self, hcntU]
    · rw [Function.update_of_ne (by omega),
        hInvZ.frame _ (Or.inl (lt_of_lt_of_le (hcnt_lt_id V (by omega)) (Nat.le_add_right _ _)))]
      exact hc.cnt V (by omega)
  · intro V hV sub hsub _
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (ne_of_gt (hcntU_lt_row V sub))]
    by_cases hVU : V = U
    · subst hVU
      exact lt_of_lt_of_le (hInvZ.proc_mem sub (hproc_all ▸ hsub)).1 hnext_leN
    · have hsub_lt : sub < N := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub).1
      rw [hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hsub_lt))]
      exact hc.id_lt V (by omega) sub hsub hn_pos
  · intro V hV sub₁ hsub₁ sub₂ hsub₂
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (ne_of_gt (hcntU_lt_row V sub₁)),
      Function.update_of_ne (ne_of_gt (hcntU_lt_row V sub₂))]
    by_cases hVU : V = U
    · subst hVU
      exact hInvZ.proc_iff sub₁ (hproc_all ▸ hsub₁) sub₂ (hproc_all ▸ hsub₂)
    · have hlt₁ : sub₁ < N := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub₁).1
      have hlt₂ : sub₂ < N := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub₂).1
      rw [hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hlt₁)),
        hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hlt₂))]
      exact hc.id_iff V (by omega) sub₁ hsub₁ sub₂ hsub₂
  · intro key hkey
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by dsimp only [cntBase, stampBase]; omega)]
    exact hInvZ.stamp_le key hkey
  · intro t ht
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by dsimp only [cntBase]; omega),
      hInvZ.frame _ (Or.inl (lt_of_lt_of_le (by dsimp only [idBase]; omega)
        (Nat.le_add_right _ _)))]
    exact hc.table_eq t ht

/-- Execution of the shared `canonicalizeCode` across all `3 ^ x.arity` subcubes. -/
private theorem exec_canonicalizeCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w canonicalizeCode (.init (encodeMCSPWords x)) y
        (23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26) ∧
      BaseRegs x y ∧ CanonUpTo x (2 ^ x.arity) y.mem := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  unfold canonicalizeCode
  refine (WP.seq ?_).exists_execWithin
  wram_call (exec_setupCode x hw) with y1 ⟨hb1, hmem1⟩
  wram_call (exec_initU0Code x hw hb1 hmem1) with y2 ⟨hb2, hc2⟩
  wram_exec [hb2.zero, hb2.one, hb2.three, hb2.n, hb2.thr, hb2.twoN, hb2.all, hb2.fourN,
    hb2.cntB, hb2.dpB, hb2.idB, hb2.stampB, hb2.valB]
  refine WP.name fun d1 hd1 => ?_
  let N := 2 ^ x.arity
  let I : ℕ → ℕ → Data 28 → Prop := fun rem U d =>
    U + rem = N ∧ 1 ≤ U ∧ BaseRegs x d ∧ d.regs rU = U ∧ CanonUpTo x U d.mem
  let charge (U : ℕ) : ℕ := 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card)
  have hloop : ∃ z,
      ExecWithin w (.loop (.lt rU rTwoN) canonOuterBody) d1 z
        (23 * iterationSum (· + 1) charge (N - 1) 1 + (23 + 17 + 2) * (N - 1) + 2) ∧
      I 0 ((· + 1)^[N - 1] 1) z := by
    subst hd1
    apply ExecWithin.loop_invariant_state_additive (C := 23) (D := 17) I (· + 1) charge
    · intro U d ⟨hsum, _, hdb, hdU, _⟩
      simp only [Cond.holds_lt, hdU, hdb.twoN]
      omega
    · intro rem U d ⟨hsum, hU1, hdb, hdU, hcd⟩
      have hUlt : U < N := by omega
      refine ⟨by simp only [Cond.holds_lt, hdU, hdb.twoN]; exact hUlt, ?_⟩
      obtain ⟨y, hy, hyb, hyU, hyc⟩ := exec_canonOuterBody x hw hU1 hUlt hdb hdU hcd
      refine ⟨y, hy.mono (by dsimp only [charge]; omega), by omega, by omega, hyb, hyU, hyc⟩
    · refine ⟨by omega, le_rfl, ?_, by wram_simp, by wram_simp [hc2]⟩
      repeat (first | exact hb2 | apply BaseRegs.st _ (by decide))
  wram_call hloop with z ⟨hz_sum, _, hzb, _, hzc⟩
  have hsum_bound : iterationSum (· + 1) charge (N - 1) 1 + N = 3 ^ x.arity := by
    rw [iterationSum_add_one]
    have hsplit : ∑ U ∈ Finset.range N, charge U =
        charge 0 + ∑ i ∈ Finset.range (N - 1), charge (1 + i) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg charge (by omega)
    have hc0 : charge 0 = N := by simp [charge, maskToFinset_zero, N]
    have htot := sum_two_pow_sub_card x.arity
    change ∑ U ∈ Finset.range N, charge U = 3 ^ x.arity at htot
    omega
  rw [iterate_add_one, show 1 + (N - 1) = N by omega] at hzc
  refine ⟨?_, hzb, hzc⟩
  have h23 : 23 * iterationSum (· + 1) charge (N - 1) 1 + 23 * N = 23 * 3 ^ x.arity := by
    rw [← Nat.mul_add, hsum_bound]
  dsimp only [N] at h23 ⊢
  omega

private theorem widthDP_le_two_pow {n : ℕ} (f : BooleanFunction n) (T : Finset (Fin n)) :
    widthDP f T ≤ 2 ^ n := by
  generalize hk : T.card = k
  induction k generalizing T with
  | zero =>
    obtain rfl : T = ∅ := Finset.card_eq_zero.mp hk
    rw [widthDP_empty]
    have hsf : subfunctions f Finset.univ = {f} := by
      ext g
      simp only [mem_subfunctions, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h ▸ funext fun _ => by simp,
        fun h => ⟨fun _ => false, h ▸ funext fun _ => by simp⟩⟩
    rw [hsf, Finset.card_singleton]
    exact Nat.one_le_two_pow
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    rw [widthDP_eq_of_nonempty f hne, max_le_iff]
    refine ⟨(card_subfunctions_compl_le f T).trans (Nat.pow_le_pow_right Nat.two_pos
      ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))), ?_⟩
    obtain ⟨v, hv⟩ := hne
    exact (Finset.inf'_le (f := fun i => widthDP f (T.erase i)) hv).trans
      (ih (T.erase v) (by rw [Finset.card_erase_of_mem hv, hk]; omega))

private def WidthDPInv (x : MCSP.Instance) (lim : ℕ) (d : Data 28) : Prop :=
  1 ≤ lim ∧
  BaseRegs x d ∧
  d.regs rU = lim ∧
  (∀ S < lim, d.mem (dpBase x.arity + S) = widthDP x.function (maskToFinset (n := x.arity) S)) ∧
  (∀ U < 2 ^ x.arity, d.mem (cntBase x.arity + U) =
    (subfunctions x.function (maskToFinset (n := x.arity) U)).card)

private def widthMinUpTo (x : MCSP.Instance) (S i : ℕ) : ℕ :=
  if h : ((maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i).Nonempty
  then ((maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i).inf' h
    fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v)
  else 2 ^ x.arity + 1

private def WidthInnerInv (x : MCSP.Instance) (S : ℕ) (mem0 : ℕ → ℕ) (i : ℕ) (d : Data 28) : Prop :=
  BaseRegs x d ∧ d.regs rU = S ∧ d.regs rRowU = i ∧ d.regs rRowUp = 2 ^ i ∧
  d.regs rSub = widthMinUpTo x S i ∧ d.mem = mem0

private theorem exec_widthInnerBody (x : MCSP.Instance) {w S i : ℕ} {mem0 : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) (hilt : i < x.arity)
    (hydp : ∀ T < S, mem0 (dpBase x.arity + T) = widthDP x.function (maskToFinset (n := x.arity) T))
    {d : Data 28} (hd : WidthInnerInv x S mem0 i d) :
    ∃ z, ExecWithin w widthInnerBody d z 11 ∧
      WidthInnerInv x S mem0 (i + 1) z ∧ z.regs rRowU = i + 1 := by
  obtain ⟨hdb, hdU, hdi, hdbit, hdsub, hdmem⟩ := hd
  have h24 := obdd_two_pow_le_four_pow x.arity
  have h_dpB : dpBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  let fi : Fin x.arity := ⟨i, hilt⟩
  have h2i_lt : 2 ^ i < 2 ^ x.arity := Nat.pow_lt_pow_right Nat.one_lt_two hilt
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by
    rw [pow_succ]
    ring
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have hn_lt := Nat.lt_two_pow_self (n := x.arity)
  have h2i_le := Nat.pow_le_pow_right Nat.two_pos hilt
  have h2i_pos := Nat.two_pow_pos i
  have hfand : Fits w (S &&& 2 ^ i) := obdd_addr_fits hw (by omega)
  have hfi1 : Fits w (i + 1) := obdd_addr_fits hw (by omega)
  have hf2i1 : Fits w (2 ^ (i + 1)) := obdd_addr_fits hw (by omega)
  have hfSsub : Fits w (S - 2 ^ i) := obdd_addr_fits hw (by omega)
  have hfdpSub : Fits w (dpBase x.arity + (S - 2 ^ i)) := obdd_addr_fits hw (by omega)
  have hbit1 : ¬S &&& 2 ^ i = 0 →
      d.mem (dpBase x.arity + (S - 2 ^ i)) =
        widthDP x.function ((maskToFinset (n := x.arity) S).erase fi) ∧
      widthMinUpTo x S (i + 1) =
        min (widthDP x.function ((maskToFinset (n := x.arity) S).erase fi))
          (widthMinUpTo x S i) := fun hc_bit => by
    have hmem : fi ∈ maskToFinset (n := x.arity) S := by
      have hne : S.testBit i ≠ false := fun hf => hc_bit ((and_two_pow_eq_zero_iff S i).mpr hf)
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, fi]
      cases h : S.testBit i <;> simp_all
    refine ⟨by rw [hdmem, hydp (S - 2 ^ i) (by omega), (maskToFinset_sub_two_pow hS_lt hmem).2], ?_⟩
    dsimp only [widthMinUpTo]
    rw [finsetFilter_lt_succ_of_mem hilt hmem]
    have hwdp := widthDP_le_two_pow x.function ((maskToFinset (n := x.arity) S).erase fi)
    exact inf'_insert_dite fi _ _ _ (by omega)
  wram_exec [widthInnerBody, hdb.zero, hdb.one, hdb.n, hdb.dpB, hdU, hdi, hdbit, hdsub, h2i_add]
  · have hnotmem : fi ∉ maskToFinset (n := x.arity) S := by
      simp [maskToFinset, fi, (and_two_pow_eq_zero_iff S i).mp ‹_›]
    have hmin_eq : widthMinUpTo x S (i + 1) = widthMinUpTo x S i := by
      simp only [widthMinUpTo, finsetFilter_lt_succ_of_notMem hilt hnotmem]
    refine ⟨⟨by repeat (first | exact hdb | apply BaseRegs.st _ (by decide)),
      by wram_simp [hdU], by wram_simp, by wram_simp [h2i_add],
      by wram_simp [hdsub, hmin_eq], by simp only [Data.set_mem, hdmem]⟩, by wram_simp⟩
  · have hc_lt : d.mem (dpBase x.arity + (S - 2 ^ i)) < widthMinUpTo x S i := ‹_›
    obtain ⟨hread_dp, hmin_eq⟩ := hbit1 ‹_›
    have hmin_val : widthMinUpTo x S (i + 1) =
        widthDP x.function ((maskToFinset (n := x.arity) S).erase fi) := by
      rw [hmin_eq, min_eq_left]
      rw [hread_dp] at hc_lt
      omega
    refine ⟨⟨by repeat (first | exact hdb | apply BaseRegs.st _ (by decide)),
      by wram_simp [hdU], by wram_simp, by wram_simp [h2i_add],
      by wram_simp [hread_dp, hmin_val], by simp only [Data.set_mem, hdmem]⟩, by wram_simp⟩
  · have hc_ge : ¬d.mem (dpBase x.arity + (S - 2 ^ i)) < widthMinUpTo x S i := ‹_›
    obtain ⟨hread_dp, hmin_eq⟩ := hbit1 ‹_›
    have hmin_val : widthMinUpTo x S (i + 1) = widthMinUpTo x S i := by
      rw [hmin_eq, min_eq_right]
      rw [hread_dp] at hc_ge
      omega
    refine ⟨⟨by repeat (first | exact hdb | apply BaseRegs.st _ (by decide)),
      by wram_simp [hdU], by wram_simp, by wram_simp [h2i_add],
      by wram_simp [hdsub, hmin_val], by simp only [Data.set_mem, hdmem]⟩, by wram_simp⟩

private theorem exec_widthOuterBody (x : MCSP.Instance) {w S : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    {y : Data 28} (hy : WidthDPInv x S y) :
    ∃ z, ExecWithin w widthOuterBody y z (13 * x.arity + 21) ∧
      WidthDPInv x (S + 1) z ∧ z.regs rU = S + 1 := by
  obtain ⟨hS_pos, hyb, hyU, hydp, hycnt⟩ := hy
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hS_ne : (maskToFinset (n := x.arity) S).Nonempty := by
    obtain ⟨j, hj, _⟩ := exists_min_testBit_of_pos (by omega : 0 < S)
    have hjlt : j < x.arity := by
      by_contra hge
      have hf := Nat.testBit_lt_two_pow
        (hS_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hge)))
      rw [hj] at hf
      exact Bool.noConfusion hf
    exact ⟨⟨j, hjlt⟩, by simp [maskToFinset, hj]⟩
  have hfN1 : Fits w (2 ^ x.arity + 1) := obdd_addr_fits hw (by omega)
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  unfold widthOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hyb.twoN, hyb.one, hyb.n, hyb.all, hyb.cntB, hyb.dpB, hyU]
  refine WP.name fun d2 hd2 => ?_
  have hd2_rRowU : d2.regs rRowU = 0 := by subst hd2; wram_simp
  have hd2_Iin : WidthInnerInv x S y.mem 0 d2 := by
    subst hd2
    refine ⟨by repeat (first | exact hyb | apply BaseRegs.st _ (by decide)),
      by wram_simp [hyU], by wram_simp, by wram_simp [Nat.pow_zero], ?_,
      by simp only [Data.set_mem]⟩
    wram_simp [widthMinUpTo, Nat.not_lt_zero, Finset.filter_false, Finset.not_nonempty_empty,
      dite_false]
  have hinner : ∃ z1, ExecWithin w (.loop (.lt rRowU rN) widthInnerBody) d2 z1
      ((x.arity - 0) * (11 + 2) + 2) ∧ WidthInnerInv x S y.mem x.arity z1 ∧
      z1.regs rRowU = x.arity := by
    rw [← hd2_rRowU]
    apply ExecWithin.loop_count (index := rRowU) (limit := rN) (N := x.arity) (T := 11)
      (WidthInnerInv x S y.mem)
    · exact fun _ hd => hd.1.n
    · exact fun _ hd hilt => exec_widthInnerBody x hw hS_lt hilt hydp hd
    · omega
    · simpa only [hd2_rRowU] using hd2_Iin
  wram_call hinner with z1 ⟨⟨hz1b, hz1U, _, _, hz1sub, hz1mem⟩, _⟩
  have hmin_all : widthMinUpTo x S x.arity =
      (maskToFinset (n := x.arity) S).inf' hS_ne
        fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v) := by
    have hfilt : ((maskToFinset (n := x.arity) S).filter
        fun v : Fin x.arity => v.val < x.arity) = maskToFinset (n := x.arity) S := by
      ext v
      simp
    simp only [widthMinUpTo, hfilt, dite_eq_left hS_ne]
  have hcnt_comp : z1.mem (cntBase x.arity + (2 ^ x.arity - 1 - S)) =
      (subfunctions x.function (maskToFinset (n := x.arity) S)ᶜ).card := by
    rw [hz1mem, hycnt (2 ^ x.arity - 1 - S) (by omega), maskToFinset_compl hS_lt]
  have hfallS : Fits w (2 ^ x.arity - 1 - S) := obdd_addr_fits hw (by omega)
  have hfcntS : Fits w (cntBase x.arity + (2 ^ x.arity - 1 - S)) :=
    obdd_addr_fits hw (by dsimp only [cntBase]; omega)
  have hfdpS : Fits w (dpBase x.arity + S) := obdd_addr_fits hw (by dsimp only [dpBase]; omega)
  have hfS1 : Fits w (S + 1) := obdd_addr_fits hw (by omega)
  have hupd_mem (v : ℕ) (hmax_eq : widthDP x.function (maskToFinset (n := x.arity) S) = v) :
      (∀ T < S + 1, Function.update z1.mem (dpBase x.arity + S) v (dpBase x.arity + T) =
        widthDP x.function (maskToFinset (n := x.arity) T)) ∧
      (∀ U < 2 ^ x.arity, Function.update z1.mem (dpBase x.arity + S) v (cntBase x.arity + U) =
        (subfunctions x.function (maskToFinset (n := x.arity) U)).card) := by
    refine ⟨fun T hT => ?_, fun U hU => ?_⟩
    · by_cases hTS : T = S
      · subst hTS
        rw [Function.update_self, hmax_eq]
      · rw [Function.update_of_ne (by omega), hz1mem]
        exact hydp T (by omega)
    · rw [Function.update_of_ne (by dsimp only [cntBase, dpBase]; omega), hz1mem]
      exact hycnt U hU
  wram_exec [hz1b.all, hz1b.cntB, hz1b.dpB, hz1b.one, hz1U, hz1sub, hcnt_comp, hmin_all]
  · have hlt_cur : (maskToFinset (n := x.arity) S).inf' hS_ne
        (fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v)) <
        (subfunctions x.function (maskToFinset (n := x.arity) S)ᶜ).card := ‹_›
    obtain ⟨hdp_u, hcnt_u⟩ := hupd_mem _
      (by rw [widthDP_eq_of_nonempty x.function hS_ne, max_eq_left hlt_cur.le])
    refine ⟨⟨by omega,
      by repeat (first | exact hz1b | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
      by wram_simp,
      fun T hT => by simpa only [Data.set_mem, Data.write_mem] using hdp_u T hT,
      fun U hU => by simpa only [Data.set_mem, Data.write_mem] using hcnt_u U hU⟩, by wram_simp⟩
  · have hge_cur : ¬(maskToFinset (n := x.arity) S).inf' hS_ne
        (fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v)) <
        (subfunctions x.function (maskToFinset (n := x.arity) S)ᶜ).card := ‹_›
    obtain ⟨hdp_u, hcnt_u⟩ := hupd_mem _
      (by rw [widthDP_eq_of_nonempty x.function hS_ne, max_eq_right (Nat.le_of_not_lt hge_cur)])
    refine ⟨⟨by omega,
      by repeat (first | exact hz1b | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
      by wram_simp,
      fun T hT => by simpa only [Data.set_mem, Data.write_mem] using hdp_u T hT,
      fun U hU => by simpa only [Data.set_mem, Data.write_mem] using hcnt_u U hU⟩, by wram_simp⟩

/-- Execution of `widthDPCode` starting from the canonicalized subcube table. -/
private theorem exec_widthDPCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w)
    {d0 : Data 28} (hb : BaseRegs x d0) (hc : CanonUpTo x (2 ^ x.arity) d0.mem) :
    ∃ y, ExecWithin w widthDPCode d0 y (15 * x.arity * 2 ^ x.arity + 23 * 2 ^ x.arity + 18) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ PermOBDDWidthMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  set N := 2 ^ x.arity
  have hfcntAll : Fits w (cntBase x.arity + (N - 1)) :=
    obdd_addr_fits hw (by dsimp only [cntBase]; omega)
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hcnt_all : d0.mem (cntBase x.arity + (N - 1)) = widthDP x.function ∅ := by
    rw [hc.cnt (N - 1) (by omega), widthDP_empty, maskToFinset_all]
  unfold widthDPCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.cntB, hb.all, hb.dpB, hcnt_all]
  refine WP.name fun d1 hd1 => ?_
  have hd1_rU : d1.regs rU = 1 := by subst hd1; wram_simp
  have hd1_I : WidthDPInv x 1 d1 := by
    subst hd1
    refine ⟨le_rfl,
      by repeat (first | exact hb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
      by wram_simp, ?_, ?_⟩
    · intro S hS
      obtain rfl : S = 0 := by omega
      rw [maskToFinset_zero]
      simpa only [Data.set_mem, Data.write_mem, Nat.add_zero, Function.update_self] using hcnt_all
    · intro U hU
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by dsimp only [cntBase, dpBase]; omega)]
      exact hc.cnt U hU
  have hloop : ∃ z, ExecWithin w (.loop (.lt rU rTwoN) widthOuterBody) d1 z
      ((N - 1) * ((13 * x.arity + 21) + 2) + 2) ∧ WidthDPInv x N z ∧ z.regs rU = N := by
    rw [← hd1_rU]
    apply ExecWithin.loop_count (index := rU) (limit := rTwoN) (N := N) (T := 13 * x.arity + 21)
      (WidthDPInv x)
    · exact fun _ hy => hy.2.1.twoN
    · exact fun _ hy hlt => exec_widthOuterBody x hw hlt hy
    · omega
    · simpa only [hd1_rU] using hd1_I
  wram_call hloop with z ⟨⟨_, hzb, _, hzdp, _⟩, _⟩
  have hdp_all : z.mem (dpBase x.arity + (2 ^ x.arity - 1)) = widthDP x.function Finset.univ := by
    rw [hzdp (N - 1) (by omega), maskToFinset_all]
  have hmul_le : (N - 1) * (13 * x.arity + 21 + 2) ≤ 15 * x.arity * N + 23 * N := by
    have h1 : (N - 1) * (13 * x.arity + 21 + 2) ≤ N * (13 * x.arity + 23) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have h2 : N * (13 * x.arity + 23) = 13 * x.arity * N + 23 * N := by ring
    have h3 : 13 * x.arity * N ≤ 15 * x.arity * N := Nat.mul_le_mul_right N (by omega)
    omega
  wram_call (exec_dpDecisionCode x hw hzb hdp_all) with y ⟨hy1, hyiff⟩
  exact ⟨by omega, hy1, hyiff.trans (mem_permOBDDWidthMCSP_iff_widthDP_le x).symm⟩

/-! #### Execution proofs for `nodeDPCode` (Phase 2 of `PermOBDDReducedNodeMCSP`) -/

private theorem preserves_base_nodeCheckCount {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    nodeCheckCountCode.Preserves i := by
  simp only [nodeCheckCountCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, rTmp1, rTmp2, rTmp3, rNextId, Fin.ext_iff]
  omega

private theorem preserves_base_nodeSubStep {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    nodeSubStepCode.Preserves i := by
  simp only [nodeSubStepCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    rStamp, rDone, Fin.ext_iff]
  omega

private theorem preserves_base_nodeMidSetup {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    nodeMidSetupCode.Preserves i := by
  simp only [nodeMidSetupCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    rS, rTmp1, rTmp2, rRowUp, rTmp4, rNextId, rStamp, rDone, Fin.ext_iff]
  omega

private theorem preserves_base_nodeMidPost {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    nodeMidPostCode.Preserves i := by
  simp only [nodeMidPostCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    rEpoch, rTmp1, rTmp2, rSub, rRowU, Fin.ext_iff]
  omega

private theorem nodeDP_add_levelNodes_lt {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (v : Fin n) :
    nodeDP f (S.erase v) + levelNodes f (S.erase v) v < 2 ^ n := by
  have h1 := nodeDP_le_two_pow_sub_one f (S.erase v)
  have h2 : levelNodes f (S.erase v) v ≤ 2 ^ (S.erase v).card :=
    (Finset.card_filter_le _ _).trans (card_subfunctions_compl_le f (S.erase v))
  have hcard : (S.erase v).card + 1 ≤ n := by finset_card
  have hpow : 2 ^ ((S.erase v).card + 1) ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos hcard
  have hpos : 1 ≤ 2 ^ (S.erase v).card := Nat.one_le_two_pow
  rw [pow_succ] at hpow
  omega

/-- Subfunction non-redundancy predicate for `sub ∈ submaskSet S'` at variable `fi`. -/
private def isNonRedSub (x : MCSP.Instance) (S' : ℕ) (fi : Fin x.arity) (sub : ℕ) : Prop :=
  ∃ a : BitString x.arity,
    subfunAt x.function (2 ^ x.arity - 1 - S') sub (Function.update a fi false) ≠
      subfunAt x.function (2 ^ x.arity - 1 - S') sub (Function.update a fi true)

private instance decIsNonRedSub (x : MCSP.Instance) (S' : ℕ) (fi : Fin x.arity) (sub : ℕ) :
    Decidable (isNonRedSub x S' fi sub) := by
  unfold isNonRedSub; infer_instance

/-- Canonical IDs of non-redundant subfunctions processed so far in `nodeInnerBody`. -/
private def stampedNodeIds (x : MCSP.Instance) (mem0 : ℕ → ℕ) (S' : ℕ) (fi : Fin x.arity)
    (P : Finset ℕ) : Finset ℕ :=
  (P.filter fun sub => isNonRedSub x S' fi sub).image fun sub =>
    mem0 (idBase x.arity + ((2 ^ x.arity - 1 - S') <<< x.arity) + sub)

/-- Processed submasks in `nodeInnerBody` (strictly greater than `rStamp`, or all when done). -/
private def nodeProcessed (S' : ℕ) (d : Data 28) : Finset ℕ :=
  if d.regs rDone = 0 then submaskSet S'
  else (submaskSet S').filter fun s => d.regs rStamp < s

/-- Inner-loop invariant for counting `levelNodes f (maskToFinset S') fi`. -/
private structure NodeInnerInv (x : MCSP.Instance) (mem0 : ℕ → ℕ)
    (S : ℕ) (fi : Fin x.arity) (epoch best : ℕ) (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = S
  rS_eq : d.regs rS = S - 2 ^ fi.val
  rRowU_eq : d.regs rRowU = fi.val
  rBitJ_eq : d.regs rBitJ = 2 ^ fi.val
  rRowUp_eq : d.regs rRowUp = idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity)
  rTmp4_eq : d.regs rTmp4 = idBase x.arity + ((2 ^ x.arity - 1 - (S - 2 ^ fi.val)) <<< x.arity)
  rEpoch_eq : d.regs rEpoch = epoch
  rSub_eq : d.regs rSub = best
  rDone_le : d.regs rDone ≤ 1
  rStamp_mem : d.regs rDone = 1 → d.regs rStamp ∈ submaskSet (S - 2 ^ fi.val)
  rNextId_eq : d.regs rNextId =
    (stampedNodeIds x mem0 (S - 2 ^ fi.val) fi (nodeProcessed (S - 2 ^ fi.val) d)).card
  stamp_spec : ∀ key < 4 ^ x.arity,
    (d.mem (stampBase x.arity + key) = epoch ↔
      key ∈ stampedNodeIds x mem0 (S - 2 ^ fi.val) fi (nodeProcessed (S - 2 ^ fi.val) d)) ∧
    d.mem (stampBase x.arity + key) ≤ epoch
  frame : ∀ a, ¬(stampBase x.arity ≤ a ∧ a < valBase x.arity) → d.mem a = mem0 a

private theorem card_stampedNodeIds_all (x : MCSP.Instance) {mem0 memId : ℕ → ℕ}
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hmem_id : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → mem0 a = memId a)
    {S' : ℕ} (hS' : S' < 2 ^ x.arity) (fi : Fin x.arity) :
    (stampedNodeIds x mem0 S' fi (submaskSet S')).card =
      levelNodes x.function (maskToFinset (n := x.arity) S') fi := by
  let N := 2 ^ x.arity
  let U := N - 1 - S'
  have hU_lt : U < N := by have := Nat.one_le_two_pow (n := x.arity); omega
  have hS'_eq : N - 1 - U = S' := by omega
  have hmaskU : maskToFinset (n := x.arity) U = (maskToFinset (n := x.arity) S')ᶜ := by
    simpa only [U, N] using maskToFinset_compl hS'
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hN2 : 2 ^ x.arity * 2 ^ x.arity = 4 ^ x.arity := by
    rw [← pow_add, show x.arity + x.arity = 2 * x.arity by omega, pow_mul]; norm_num
  have hmem_sub : ∀ sub ∈ submaskSet S',
      mem0 (idBase x.arity + (U <<< x.arity) + sub) =
        memId (idBase x.arity + (U <<< x.arity) + sub) := by
    intro sub hsub
    have hsub_lt : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS').mp hsub).1
    have hsh_lt : U <<< x.arity + sub < 4 ^ x.arity := by
      rw [Nat.shiftLeft_eq]
      have hmul : U * 2 ^ x.arity ≤ (2 ^ x.arity - 1) * 2 ^ x.arity :=
        Nat.mul_le_mul_right (2 ^ x.arity) (by dsimp only [U, N]; omega)
      have hmul2 : (2 ^ x.arity - 1) * 2 ^ x.arity + 2 ^ x.arity = 4 ^ x.arity := by
        rw [Nat.sub_mul, Nat.one_mul, hN2]; have := obdd_two_pow_le_four_pow x.arity; omega
      omega
    exact hmem_id _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (by dsimp only [idBase, stampBase]; omega)
  let P := (submaskSet S').filter fun sub => isNonRedSub x S' fi sub
  let gId : ℕ → ℕ := fun sub => mem0 (idBase x.arity + (U <<< x.arity) + sub)
  let gFun : ℕ → BooleanFunction x.arity := subfunAt x.function U
  have hcard_eq : (P.image gId).card = (P.image gFun).card := by
    have h1 : ∀ a ∈ P, ∀ b ∈ P, gId a = gId b ↔ gFun a = gFun b := fun a ha b hb => by
      have haS : a ∈ submaskSet S' := (Finset.mem_filter.mp ha).1
      have hbS : b ∈ submaskSet S' := (Finset.mem_filter.mp hb).1
      have ha' : a ∈ submaskSet (N - 1 - U) := by rw [hS'_eq]; exact haS
      have hb' : b ∈ submaskSet (N - 1 - U) := by rw [hS'_eq]; exact hbS
      dsimp only [gId, gFun]
      rw [hmem_sub a haS, hmem_sub b hbS]
      exact hc.id_iff U hU_lt a ha' b hb'
    classical
    refine Finset.card_bij
      (fun id hid =>
        let s := Classical.choose (Finset.mem_image.mp hid)
        gFun s) ?_ ?_ ?_
    · intro id hid
      have hspec := Classical.choose_spec (Finset.mem_image.mp hid)
      exact Finset.mem_image.mpr ⟨_, hspec.1, rfl⟩
    · intro id₁ hid₁ id₂ hid₂ heq
      have hs₁ := Classical.choose_spec (Finset.mem_image.mp hid₁)
      have hs₂ := Classical.choose_spec (Finset.mem_image.mp hid₂)
      rw [← hs₁.2, ← hs₂.2]
      exact (h1 _ hs₁.1 _ hs₂.1).mpr heq
    · intro h hh
      obtain ⟨sub, hsub, rfl⟩ := Finset.mem_image.mp hh
      refine ⟨gId sub, Finset.mem_image.mpr ⟨sub, hsub, rfl⟩, ?_⟩
      have hs := Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨sub, hsub, rfl⟩ : gId sub ∈ P.image gId))
      exact (h1 _ hs.1 _ hsub).mp hs.2
  have himg_eq : P.image gFun =
      (subfunctions x.function (maskToFinset (n := x.arity) S')ᶜ).filter fun h =>
        ∃ a : BitString x.arity,
          h (Function.update a fi false) ≠ h (Function.update a fi true) := by
    rw [← hmaskU, ← image_subfunAt_eq_subfunctions x.function hU_lt, hS'_eq]
    ext h
    rw [Finset.mem_image, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨sub, hsubP, rfl⟩
      obtain ⟨hsub, hnr⟩ := Finset.mem_filter.mp hsubP
      exact ⟨⟨sub, hsub, rfl⟩, hnr⟩
    · rintro ⟨⟨sub, hsub, rfl⟩, hnr⟩
      exact ⟨sub, Finset.mem_filter.mpr ⟨hsub, hnr⟩, rfl⟩
  change (P.image gId).card = _
  rw [hcard_eq, himg_eq]
  rfl

private theorem node_submask_erase_info {n S cur : ℕ} {fi : Fin n}
    (hS_lt : S < 2 ^ n) (hfi : fi ∈ maskToFinset (n := n) S)
    (hcur_mem : cur ∈ submaskSet (S - 2 ^ fi.val)) :
    let Ubefore := 2 ^ n - 1 - (S - 2 ^ fi.val)
    let Uafter := 2 ^ n - 1 - S
    fi ∈ maskToFinset (n := n) Ubefore ∧
      maskToFinset (n := n) Uafter = (maskToFinset (n := n) Ubefore).erase fi ∧
      cur ∈ submaskSet (2 ^ n - 1 - Ubefore) ∧
      cur ∈ submaskSet (2 ^ n - 1 - Uafter) ∧
      cur + 2 ^ fi.val ∈ submaskSet (2 ^ n - 1 - Uafter) := by
  intro Ubefore Uafter
  have ⟨_, hmaskS'⟩ := maskToFinset_sub_two_pow hS_lt hfi
  have hS'_lt : S - 2 ^ fi.val < 2 ^ n := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hUb_lt : Ubefore < 2 ^ n := by
    dsimp only [Ubefore]
    omega
  have hUa_lt : Uafter < 2 ^ n := by
    dsimp only [Uafter]
    omega
  have hfi_Ub : fi ∈ maskToFinset (n := n) Ubefore := by
    rw [maskToFinset_compl hS'_lt, Finset.mem_compl, hmaskS']
    exact Finset.notMem_erase fi _
  have herase_Ua : maskToFinset (n := n) Uafter = (maskToFinset (n := n) Ubefore).erase fi := by
    rw [maskToFinset_compl hS_lt, maskToFinset_compl hS'_lt, hmaskS']
    ext v
    simp only [Finset.mem_compl, Finset.mem_erase]
    exact ⟨fun hv => ⟨fun heq => hv (heq ▸ hfi), fun h => hv h.2⟩, fun ⟨hne, hv⟩ hS => hv ⟨hne, hS⟩⟩
  have hcur_mem_Ub : cur ∈ submaskSet (2 ^ n - 1 - Ubefore) := by
    have : 2 ^ n - 1 - Ubefore = S - 2 ^ fi.val := by
      dsimp only [Ubefore]
      omega
    rwa [this]
  have ⟨hcur_Ua, hcur_add_Ua⟩ :=
    add_two_pow_mem_submaskSet_of_erase hUb_lt hUa_lt hfi_Ub herase_Ua hcur_mem_Ub
  exact ⟨hfi_Ub, herase_Ua, hcur_mem_Ub, hcur_Ua, hcur_add_Ua⟩

private theorem isNonRedSub_iff_id_ne (x : MCSP.Instance) {S cur : ℕ} {fi : Fin x.arity}
    {memId : ℕ → ℕ} (hS_lt : S < 2 ^ x.arity) (hfi : fi ∈ maskToFinset (n := x.arity) S)
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hcur_mem : cur ∈ submaskSet (S - 2 ^ fi.val)) :
    let S' := S - 2 ^ fi.val
    let Uafter := 2 ^ x.arity - 1 - S
    isNonRedSub x S' fi cur ↔
      memId (idBase x.arity + (Uafter <<< x.arity) + cur) ≠
        memId (idBase x.arity + (Uafter <<< x.arity) + (cur + 2 ^ fi.val)) := by
  intro S' Uafter
  let Ubefore := 2 ^ x.arity - 1 - S'
  have hUb_lt : Ubefore < 2 ^ x.arity := by
    dsimp only [Ubefore]
    omega
  have hUa_lt : Uafter < 2 ^ x.arity := by
    dsimp only [Uafter]
    omega
  obtain ⟨hfi_Ub, herase_Ua, hcur_mem_Ub, hcur_Ua, hcur_add_Ua⟩ :=
    node_submask_erase_info hS_lt hfi hcur_mem
  rw [ne_eq, hc.id_iff Uafter hUa_lt cur hcur_Ua (cur + 2 ^ fi.val) hcur_add_Ua]
  constructor
  · rintro ⟨a, ha⟩ heq
    have hcon := congrFun heq a
    rw [subfunAt_split_false x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a,
      subfunAt_split_true x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a] at hcon
    exact ha hcon
  · intro hne
    by_contra hnot
    dsimp only [isNonRedSub] at hnot
    push Not at hnot
    apply hne
    funext a
    rw [subfunAt_split_false x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a,
      subfunAt_split_true x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a]
    exact hnot a

private theorem card_stampedNodeIds_le (x : MCSP.Instance) (mem0 : ℕ → ℕ) {S' : ℕ}
    (hS'_lt : S' < 2 ^ x.arity) (fi : Fin x.arity) (d : Data 28) :
    (stampedNodeIds x mem0 S' fi (nodeProcessed S' d)).card ≤ 2 ^ x.arity := by
  calc (stampedNodeIds x mem0 S' fi (nodeProcessed S' d)).card
      ≤ (nodeProcessed S' d).card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
    _ ≤ (submaskSet S').card := by
        dsimp only [nodeProcessed]
        split_ifs
        · exact le_rfl
        · exact Finset.card_filter_le _ _
    _ = 2 ^ (maskToFinset (n := x.arity) S').card := card_submaskSet hS'_lt
    _ ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity))

private def NodeCheckPost (x : MCSP.Instance) (mem0 : ℕ → ℕ) (S epoch best cur : ℕ)
    (fi : Fin x.arity) (P' : Finset ℕ) (y : Data 28) : Prop :=
  y.regs rU = S ∧ y.regs rS = S - 2 ^ fi.val ∧ y.regs rRowU = fi.val ∧ y.regs rBitJ = 2 ^ fi.val ∧
  y.regs rRowUp = idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity) ∧
  y.regs rTmp4 = idBase x.arity + ((2 ^ x.arity - 1 - (S - 2 ^ fi.val)) <<< x.arity) ∧
  y.regs rEpoch = epoch ∧ y.regs rSub = best ∧
  y.regs rDone = 1 ∧ y.regs rStamp = cur ∧
  y.regs rNextId = (stampedNodeIds x mem0 (S - 2 ^ fi.val) fi P').card ∧
  (∀ key < 4 ^ x.arity,
    (y.mem (stampBase x.arity + key) = epoch ↔
      key ∈ stampedNodeIds x mem0 (S - 2 ^ fi.val) fi P') ∧
    y.mem (stampBase x.arity + key) ≤ epoch) ∧
  (∀ a, ¬(stampBase x.arity ≤ a ∧ a < valBase x.arity) → y.mem a = mem0 a)

private theorem nodeCheckPost_keep (x : MCSP.Instance) {mem0 : ℕ → ℕ} {S epoch best : ℕ}
    {fi : Fin x.arity} {d y : Data 28} (hInv : NodeInnerInv x mem0 S fi epoch best d)
    (hdDone : d.regs rDone = 1)
    (hr : ∀ r, r = rU ∨ r = rS ∨ r = rRowU ∨ r = rBitJ ∨ r = rRowUp ∨ r = rTmp4 ∨
        r = rEpoch ∨ r = rSub ∨ r = rDone ∨ r = rNextId → y.regs r = d.regs r)
    (hSt : y.regs rStamp = d.regs rStamp) (hm : y.mem = d.mem) {P' : Finset ℕ}
    (hst_eq : stampedNodeIds x mem0 (S - 2 ^ fi.val) fi P' =
      stampedNodeIds x mem0 (S - 2 ^ fi.val) fi (nodeProcessed (S - 2 ^ fi.val) d)) :
    NodeCheckPost x mem0 S epoch best (d.regs rStamp) fi P' y :=
  ⟨(hr rU (by simp)).trans hInv.rU_eq, (hr rS (by simp)).trans hInv.rS_eq,
    (hr rRowU (by simp)).trans hInv.rRowU_eq, (hr rBitJ (by simp)).trans hInv.rBitJ_eq,
    (hr rRowUp (by simp)).trans hInv.rRowUp_eq, (hr rTmp4 (by simp)).trans hInv.rTmp4_eq,
    (hr rEpoch (by simp)).trans hInv.rEpoch_eq, (hr rSub (by simp)).trans hInv.rSub_eq,
    (hr rDone (by simp)).trans hdDone, hSt,
    (hr rNextId (by simp)).trans (by rw [hInv.rNextId_eq, hst_eq]),
    fun key hkey => by rw [hm, hst_eq]; exact hInv.stamp_spec key hkey,
    fun a ha => by rw [hm]; exact hInv.frame a ha⟩

/-- First half of `nodeInnerBody`: checks non-redundancy of submask `rStamp` and deduplicates its
canonical ID via `stampTable` at `epoch`. -/
private theorem exec_nodeCheckCountCode (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {mem0 memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    (hfi : fi ∈ maskToFinset (n := x.arity) S)
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hmem_id : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → mem0 a = memId a)
    {d : Data 28}
    (hInv : NodeInnerInv x mem0 S fi epoch best d) (hdDone : d.regs rDone = 1) :
    let S' := S - 2 ^ fi.val
    let cur := d.regs rStamp
    let P' := insert cur (nodeProcessed S' d)
    ∃ y, ExecWithin w nodeCheckCountCode d y 14 ∧ BaseRegs x y ∧
      NodeCheckPost x mem0 S epoch best cur fi P' y := by
  intro S' cur P'
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  have h_idB : idBase x.arity = 3 * 2 ^ x.arity + 4 := rfl
  have h_stB : stampBase x.arity = 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  have h_valB : valBase x.arity = 2 * 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  let Uafter := 2 ^ x.arity - 1 - S
  let Ubefore := 2 ^ x.arity - 1 - S'
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hcur_mem : cur ∈ submaskSet S' := hInv.rStamp_mem hdDone
  have hcur_lt : cur < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS'_lt).mp hcur_mem).1
  obtain ⟨_, _, hcur_Ub, _, hcur_add_Ua⟩ := node_submask_erase_info hS_lt hfi hcur_mem
  have hcur_add_lt : cur + 2 ^ fi.val < 2 ^ x.arity :=
    ((mem_submaskSet_iff_subset (by omega : 2 ^ x.arity - 1 - Uafter < 2 ^ x.arity)).mp
      hcur_add_Ua).1
  have hUb_sh := obdd_shift_add_lt_four_pow (by omega : Ubefore < 2 ^ x.arity) hcur_lt
  have hUa_sh := obdd_shift_add_lt_four_pow (by omega : Uafter < 2 ^ x.arity) hcur_lt
  have hUa_sh1 := obdd_shift_add_lt_four_pow (by omega : Uafter < 2 ^ x.arity) hcur_add_lt
  have hf_a0 : Fits w (idBase x.arity + (Uafter <<< x.arity) + cur) := obdd_addr_fits hw (by omega)
  have hf_a1 : Fits w (idBase x.arity + (Uafter <<< x.arity) + cur + 2 ^ fi.val) :=
    obdd_addr_fits hw (by omega)
  have hf_ab : Fits w (idBase x.arity + (Ubefore <<< x.arity) + cur) := obdd_addr_fits hw (by omega)
  have hmem_at : ∀ U t, U <<< x.arity + t < 4 ^ x.arity →
      d.mem (idBase x.arity + (U <<< x.arity) + t) = mem0 (idBase x.arity + (U <<< x.arity) + t) :=
    fun U t hlt => hInv.frame _ (by omega)
  have hmem_a0 := hmem_at Uafter cur hUa_sh
  have hmem_a1 : d.mem (idBase x.arity + (Uafter <<< x.arity) + cur + 2 ^ fi.val) =
      mem0 (idBase x.arity + (Uafter <<< x.arity) + (cur + 2 ^ fi.val)) :=
    add_assoc (idBase x.arity + (Uafter <<< x.arity)) cur (2 ^ fi.val) ▸
      hmem_at Uafter (cur + 2 ^ fi.val) hUa_sh1
  have hmem_ab := hmem_at Ubefore cur hUb_sh
  have hid_eq : ∀ U t, U <<< x.arity + t < 4 ^ x.arity →
      mem0 (idBase x.arity + (U <<< x.arity) + t) = memId (idBase x.arity + (U <<< x.arity) + t) :=
    fun U t hlt => hmem_id _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (by omega)
  dsimp only [Uafter, Ubefore, S', cur] at hmem_a0 hmem_a1 hmem_ab
  set idCur := mem0 (idBase x.arity + ((2 ^ x.arity - 1 - (S - 2 ^ fi.val)) <<< x.arity) +
    d.regs rStamp)
  have hidCur_lt : idCur < 2 ^ x.arity := by
    change mem0 (idBase x.arity + (Ubefore <<< x.arity) + cur) < 2 ^ x.arity
    rw [hid_eq Ubefore cur hUb_sh]
    exact hc.id_lt Ubefore (by omega) cur hcur_Ub (Fin.pos fi)
  have hf_st : Fits w (stampBase x.arity + idCur) := obdd_addr_fits hw (by omega)
  have hcard_le := card_stampedNodeIds_le x mem0 hS'_lt fi d
  dsimp only [S'] at hcard_le
  have hf_next1 : Fits w (d.regs rNextId + 1) := hInv.rNextId_eq ▸ obdd_addr_fits hw (by omega)
  have hnr_iff : isNonRedSub x S' fi cur ↔
      mem0 (idBase x.arity + (Uafter <<< x.arity) + cur) ≠
        mem0 (idBase x.arity + (Uafter <<< x.arity) + (cur + 2 ^ fi.val)) :=
    (isNonRedSub_iff_id_ne x hS_lt hfi hc hcur_mem).trans
      (by rw [hid_eq Uafter cur hUa_sh, hid_eq Uafter (cur + 2 ^ fi.val) hUa_sh1])
  dsimp only [Uafter, S', cur] at hnr_iff
  refine (WP.mono' (Q := fun y t => t ≤ 14 ∧ NodeCheckPost x mem0 S epoch best cur fi P' y) ?_
    (fun y t he ⟨ht, hP⟩ =>
      ⟨ht, BaseRegs.of_preserves hInv.base he (fun _ => preserves_base_nodeCheckCount),
        hP⟩)).exists_execWithin
  wram_exec [nodeCheckCountCode, hInv.rRowUp_eq, hInv.rBitJ_eq, hInv.rTmp4_eq,
    hInv.base.stampB, hInv.base.one, hInv.rEpoch_eq, hmem_a0, hmem_a1, hmem_ab]
  · refine nodeCheckPost_keep x hInv hdDone
      (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
      (by wram_simp) (by simp only [Data.set_mem]) ?_
    simp only [stampedNodeIds, P', S', cur, Finset.filter_insert,
      ite_eq_right (fun h => hnr_iff.mp h ‹_›)]
  · refine nodeCheckPost_keep x hInv hdDone
      (by rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp)
      (by wram_simp) (by simp only [Data.set_mem]) ?_
    simp only [stampedNodeIds, P', S', cur, Finset.filter_insert,
      ite_eq_left (hnr_iff.mpr ‹_›), Finset.image_insert]
    exact Finset.insert_eq_of_mem ((hInv.stamp_spec idCur (lt_of_lt_of_le hidCur_lt h24)).1.mp ‹_›)
  · have hid_notmem : idCur ∉ stampedNodeIds x mem0 S' fi (nodeProcessed S' d) :=
      fun h => ‹¬d.mem (stampBase x.arity + idCur) = epoch›
        ((hInv.stamp_spec idCur (lt_of_lt_of_le hidCur_lt h24)).1.mpr h)
    have hst_ins : stampedNodeIds x mem0 S' fi P' =
        insert idCur (stampedNodeIds x mem0 S' fi (nodeProcessed S' d)) := by
      dsimp only [stampedNodeIds, P', S', cur]
      rw [Finset.filter_insert, ite_eq_left (hnr_iff.mpr ‹_›), Finset.image_insert]
    dsimp only [S'] at hst_ins hid_notmem
    refine ⟨by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rBitJ_eq],
      by wram_simp [hInv.rRowUp_eq], by wram_simp [hInv.rTmp4_eq],
      by wram_simp [hInv.rEpoch_eq], by wram_simp [hInv.rSub_eq],
      by wram_simp [hdDone], by wram_simp [cur],
      by wram_simp [hInv.rNextId_eq, hst_ins, Finset.card_insert_of_notMem hid_notmem], ?_, ?_⟩
    · intro key hkey
      simp only [Data.set_mem, Data.write_mem]
      by_cases hkeq : key = idCur
      · subst hkeq
        rw [Function.update_self, hst_ins]
        exact ⟨by simp, le_rfl⟩
      · rw [Function.update_of_ne (by omega), hst_ins, Finset.mem_insert]
        exact ⟨(hInv.stamp_spec key hkey).1.trans (or_iff_right hkeq).symm,
          (hInv.stamp_spec key hkey).2⟩
    · intro a ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hInv.frame a ha

/-- Second half of `nodeInnerBody`: advances `rStamp` to the next submask of `rS`. -/
private theorem exec_nodeSubStepCode (x : MCSP.Instance) {w S : ℕ} {fi : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) {d : Data 28}
    (hb : BaseRegs x d) (hdS : d.regs rS = S - 2 ^ fi.val) (hdDone : d.regs rDone = 1)
    (hcur : d.regs rStamp ∈ submaskSet (S - 2 ^ fi.val)) :
    let S' := S - 2 ^ fi.val
    let cur := d.regs rStamp
    ∃ y, ExecWithin w nodeSubStepCode d y 4 ∧
      BaseRegs x y ∧
      y.regs rU = d.regs rU ∧ y.regs rS = S' ∧ y.regs rRowU = d.regs rRowU ∧
      y.regs rBitJ = d.regs rBitJ ∧ y.regs rRowUp = d.regs rRowUp ∧
      y.regs rTmp4 = d.regs rTmp4 ∧ y.regs rEpoch = d.regs rEpoch ∧
      y.regs rSub = d.regs rSub ∧ y.regs rNextId = d.regs rNextId ∧
      y.mem = d.mem ∧
      y.regs rDone ≤ 1 ∧
      (y.regs rDone = 1 → y.regs rStamp ∈ submaskSet S') ∧
      nodeProcessed S' y = insert cur (nodeProcessed S' d) ∧
      (if y.regs rDone = 0 then 0 else y.regs rStamp + 1) < cur + 1 := by
  intro S' cur
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hcur_lt : cur < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS'_lt).mp hcur).1
  have hf_sub : Fits w (cur - 1) := obdd_addr_fits hw (by omega)
  have hf_and : Fits w ((cur - 1) &&& S') :=
    obdd_addr_fits hw (by have := Nat.and_le_right (n := cur - 1) (m := S'); omega)
  refine (WP.mono' (Q := fun y t => t ≤ 4 ∧
      y.regs rU = d.regs rU ∧ y.regs rS = S' ∧ y.regs rRowU = d.regs rRowU ∧
      y.regs rBitJ = d.regs rBitJ ∧ y.regs rRowUp = d.regs rRowUp ∧
      y.regs rTmp4 = d.regs rTmp4 ∧ y.regs rEpoch = d.regs rEpoch ∧
      y.regs rSub = d.regs rSub ∧ y.regs rNextId = d.regs rNextId ∧
      y.mem = d.mem ∧ y.regs rDone ≤ 1 ∧
      (y.regs rDone = 1 → y.regs rStamp ∈ submaskSet S') ∧
      nodeProcessed S' y = insert cur (nodeProcessed S' d) ∧
      (if y.regs rDone = 0 then 0 else y.regs rStamp + 1) < cur + 1) ?_
    (fun y t he ⟨ht, hP⟩ =>
      ⟨ht, BaseRegs.of_preserves hb he (fun _ => preserves_base_nodeSubStep),
        hP⟩)).exists_execWithin
  wram_exec [nodeSubStepCode, hb.zero, hb.one, hdS]
  · have hcur0 : d.regs rStamp = 0 := ‹_›
    have hcur' : d.regs rStamp ∈ submaskSet S' := hcur
    have hproc : nodeProcessed S' (d.set rDone 0) = insert cur (nodeProcessed S' d) := by
      dsimp only [nodeProcessed]
      rw [show (d.set rDone 0).regs rDone = 0 by wram_simp, ite_eq_left rfl,
        ite_eq_right (by omega : d.regs rDone ≠ 0), show cur = 0 from hcur0, hcur0]
      exact submask_filter_step_zero (hcur0 ▸ hcur')
    refine ⟨by wram_simp, by wram_simp [hdS, S'], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl, by wram_simp,
      fun h => by wram_simp at h, hproc, by wram_simp⟩
  · have hpos : 0 < cur := Nat.pos_of_ne_zero ‹_›
    have hcur' : cur ∈ submaskSet S' := hcur
    have hstep := submask_step_spec hcur' hpos
    have hproc : nodeProcessed S' ((d.set rStamp (cur - 1)).set rStamp ((cur - 1) &&& S')) =
        insert cur (nodeProcessed S' d) := by
      dsimp only [nodeProcessed]
      rw [show ((d.set rStamp (cur - 1)).set rStamp ((cur - 1) &&& S')).regs rDone = 1 by
          wram_simp [hdDone],
        show ((d.set rStamp (cur - 1)).set rStamp ((cur - 1) &&& S')).regs rStamp =
          (cur - 1) &&& S' by wram_simp,
        ite_eq_right (by decide), ite_eq_right (by omega : d.regs rDone ≠ 0)]
      exact submask_filter_step_pos hcur' hpos
    refine ⟨by wram_simp, by wram_simp [hdS, S'], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl, by wram_simp [hdDone],
      fun _ => by wram_simp [S', cur, hstep.1], hproc, ?_⟩
    wram_simp [hdDone]
    exact Nat.succ_lt_succ hstep.2.1

/-- Full execution of the `nodeInnerBody` submask loop computing `levelNodes`. -/
private theorem exec_nodeInnerLoop (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {mem0 memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    (hfi : fi ∈ maskToFinset (n := x.arity) S)
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hmem_id : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → mem0 a = memId a)
    {d0 : Data 28}
    (hInv0 : NodeInnerInv x mem0 S fi epoch best d0)
    (hd0_proc : nodeProcessed (S - 2 ^ fi.val) d0 = ∅) :
    let S' := S - 2 ^ fi.val
    ∃ y, ExecWithin w (.loop (.lt rZero rDone) nodeInnerBody) d0 y
        (2 ^ (maskToFinset (n := x.arity) S').card * 20 + 2) ∧
      NodeInnerInv x mem0 S fi epoch best y ∧
      y.regs rDone = 0 ∧
      y.regs rNextId = levelNodes x.function (maskToFinset (n := x.arity) S') fi := by
  intro S'
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  let μ : Data 28 → ℕ := fun d => (submaskSet S' \ nodeProcessed S' d).card
  let I : Data 28 → Data 28 → Prop := fun s d => d = s ∧ NodeInnerInv x mem0 S fi epoch best d
  have hloop := ExecWithin.loop_invariant_state (w := w) (T := 18) (cond := .lt rZero rDone)
    (body := nodeInnerBody) I μ (s := d0) (x := d0) (by
      intro s d ⟨rfl, hInv⟩ hcond
      have hdDone : d.regs rDone = 1 := by
        simp only [Cond.holds_lt, hInv.base.zero] at hcond
        have := hInv.rDone_le
        omega
      have hcur_mem : d.regs rStamp ∈ submaskSet S' := hInv.rStamp_mem hdDone
      have hcur_not_proc : d.regs rStamp ∉ nodeProcessed S' d := by
        dsimp only [nodeProcessed]
        rw [ite_eq_right (by omega)]
        simp
      obtain ⟨y1, he1, hy1b, hy1U, hy1S, hy1RU, hy1BJ, hy1RUp, hy1T4, hy1Ep, hy1Sub, hy1Done,
        hy1St, hy1Next, hy1Stamp, hy1Fr⟩ :=
        exec_nodeCheckCountCode x hw hS_lt hfi hc hmem_id hInv hdDone
      have hy1_proc : nodeProcessed S' y1 = nodeProcessed S' d := by
        simp only [nodeProcessed, hy1Done, hdDone, hy1St]
      obtain ⟨y2, he2, hy2b, hy2U, hy2S, hy2RU, hy2BJ, hy2RUp, hy2T4, hy2Ep, hy2Sub, hy2Next,
        hy2Mem, hy2Done, hy2StMem, hy2Proc, _⟩ :=
        exec_nodeSubStepCode x hw hS_lt hy1b hy1S hy1Done (hy1St ▸ hcur_mem)
      have hy2Proc' : nodeProcessed S' y2 = insert (d.regs rStamp) (nodeProcessed S' d) := by
        rw [hy2Proc, hy1St, hy1_proc]
      have hInv2 : NodeInnerInv x mem0 S fi epoch best y2 :=
        { base := hy2b, rU_eq := hy2U.trans hy1U, rS_eq := hy2S,
          rRowU_eq := hy2RU.trans hy1RU, rBitJ_eq := hy2BJ.trans hy1BJ,
          rRowUp_eq := hy2RUp.trans hy1RUp, rTmp4_eq := hy2T4.trans hy1T4,
          rEpoch_eq := hy2Ep.trans hy1Ep, rSub_eq := hy2Sub.trans hy1Sub,
          rDone_le := hy2Done, rStamp_mem := hy2StMem,
          rNextId_eq := by rw [hy2Next, hy1Next, hy2Proc'],
          stamp_spec := fun key hkey => by rw [hy2Mem, hy2Proc']; exact hy1Stamp key hkey,
          frame := fun a ha => hy2Mem ▸ hy1Fr a ha }
      have hμ_lt : μ y2 < μ d := by
        dsimp only [μ]
        rw [hy2Proc']
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _), fun heq => ?_⟩)
        have hmem_rhs : d.regs rStamp ∈ submaskSet S' \ nodeProcessed S' d :=
          Finset.mem_sdiff.mpr ⟨hcur_mem, hcur_not_proc⟩
        rw [← heq, Finset.mem_sdiff] at hmem_rhs
        exact hmem_rhs.2 (Finset.mem_insert_self _ _)
      exact ⟨y2, y2, (he1.seq he2), ⟨rfl, hInv2⟩, hμ_lt⟩) ⟨rfl, hInv0⟩
  obtain ⟨_, y, he, ⟨rfl, hInvY⟩, hexit⟩ := hloop
  have hyDone0 : y.regs rDone = 0 := by
    simp only [Cond.holds_lt, hInvY.base.zero] at hexit
    omega
  have hμ0 : μ d0 = 2 ^ (maskToFinset (n := x.arity) S').card := by
    dsimp only [μ]
    rw [hd0_proc, Finset.sdiff_empty]
    exact card_submaskSet hS'_lt
  have hprocY : nodeProcessed S' y = submaskSet S' := by simp [nodeProcessed, hyDone0]
  have hnextY : y.regs rNextId = levelNodes x.function (maskToFinset (n := x.arity) S') fi := by
    rw [hInvY.rNextId_eq, hprocY]
    exact card_stampedNodeIds_all x hc hmem_id hS'_lt fi
  exact ⟨y, hμ0 ▸ he, hInvY, hyDone0, hnextY⟩

private theorem exec_nodeMidSetupCode (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {mem0 : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    {d : Data 28} (hb : BaseRegs x d) (hdU : d.regs rU = S)
    (hdRowU : d.regs rRowU = fi.val) (hdBitJ : d.regs rBitJ = 2 ^ fi.val)
    (hdEpoch : d.regs rEpoch = epoch) (hdSub : d.regs rSub = best)
    (hdMem : d.mem = mem0)
    (hstamp_lt : ∀ key < 4 ^ x.arity, mem0 (stampBase x.arity + key) < epoch) :
    ∃ y, ExecWithin w nodeMidSetupCode d y 10 ∧
      NodeInnerInv x mem0 S fi epoch best y ∧
      nodeProcessed (S - 2 ^ fi.val) y = ∅ := by
  have h24 := obdd_two_pow_le_four_pow x.arity
  let allM := 2 ^ x.arity - 1
  let S' := S - 2 ^ fi.val
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hUa_lt : allM - S < 2 ^ x.arity := by dsimp only [allM]; omega
  have hUb_lt : allM - S' < 2 ^ x.arity := by dsimp only [allM]; omega
  have hsh_lt (U : ℕ) (hU : U < 2 ^ x.arity) : U <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hU (Nat.two_pow_pos x.arity)
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hfS' : Fits w S' := obdd_addr_fits hw (by omega)
  have hfUa : Fits w (allM - S) := obdd_addr_fits hw (by omega)
  have hfUb : Fits w (allM - S') := obdd_addr_fits hw (by omega)
  have hfUaSh : Fits w ((allM - S) <<< x.arity) :=
    obdd_addr_fits hw (by have := hsh_lt _ hUa_lt; omega)
  have hfUbSh : Fits w ((allM - S') <<< x.arity) :=
    obdd_addr_fits hw (by have := hsh_lt _ hUb_lt; omega)
  have hfRowUp : Fits w (idBase x.arity + ((allM - S) <<< x.arity)) :=
    obdd_addr_fits hw (by dsimp only [idBase]; have := hsh_lt _ hUa_lt; omega)
  have hfTmp4 : Fits w (idBase x.arity + ((allM - S') <<< x.arity)) :=
    obdd_addr_fits hw (by dsimp only [idBase]; have := hsh_lt _ hUb_lt; omega)
  have hS'_self : S' ∈ submaskSet S' :=
    (mem_submaskSet_iff_subset hS'_lt).mpr ⟨hS'_lt, subset_rfl⟩
  refine (WP.mono' (Q := fun y t => t ≤ 10 ∧
      y.regs rU = S ∧ y.regs rS = S' ∧ y.regs rRowU = fi.val ∧ y.regs rBitJ = 2 ^ fi.val ∧
      y.regs rRowUp = idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity) ∧
      y.regs rTmp4 = idBase x.arity + ((2 ^ x.arity - 1 - S') <<< x.arity) ∧
      y.regs rEpoch = epoch ∧ y.regs rSub = best ∧
      y.regs rDone ≤ 1 ∧ (y.regs rDone = 1 → y.regs rStamp ∈ submaskSet S') ∧
      y.regs rNextId = (stampedNodeIds x mem0 S' fi (nodeProcessed S' y)).card ∧
      (∀ key < 4 ^ x.arity,
        (y.mem (stampBase x.arity + key) = epoch ↔
          key ∈ stampedNodeIds x mem0 S' fi (nodeProcessed S' y)) ∧
        y.mem (stampBase x.arity + key) ≤ epoch) ∧
      (∀ a, ¬(stampBase x.arity ≤ a ∧ a < valBase x.arity) → y.mem a = mem0 a) ∧
      nodeProcessed S' y = ∅) ?_
    (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ =>
      ⟨ht,
        { base := BaseRegs.of_preserves hb he (fun _ => preserves_base_nodeMidSetup),
          rU_eq := h1, rS_eq := h2, rRowU_eq := h3, rBitJ_eq := h4,
          rRowUp_eq := h5, rTmp4_eq := h6, rEpoch_eq := h7, rSub_eq := h8,
          rDone_le := h9, rStamp_mem := h10, rNextId_eq := h11,
          stamp_spec := h12, frame := h13 },
        h14⟩)).exists_execWithin
  wram_exec [nodeMidSetupCode, hb.all, hb.n, hb.idB, hdU, hdBitJ]
  have hproc_empty : ∀ d' : Data 28, d'.regs rDone = 1 → d'.regs rStamp = S' →
      nodeProcessed S' d' = ∅ := fun d' h1 hst => by
    dsimp only [nodeProcessed]
    rw [h1, hst, ite_eq_right (by decide)]
    ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hs
    have hle : s < S' + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    omega
  refine ⟨by wram_simp [hdU], by wram_simp [S'], by wram_simp [hdRowU], by wram_simp [hdBitJ],
    by wram_simp, by wram_simp [S'], by wram_simp [hdEpoch], by wram_simp [hdSub],
    by wram_simp, fun _ => by wram_simp [S', hS'_self], ?_, ?_,
    fun a _ => by simp [Data.set_mem, hdMem], hproc_empty _ (by wram_simp) (by wram_simp [S'])⟩
  · rw [hproc_empty _ (by wram_simp) (by wram_simp [S'])]
    wram_simp [stampedNodeIds, Finset.filter_empty, Finset.image_empty, Finset.card_empty]
  · intro key hkey
    rw [hproc_empty _ (by wram_simp) (by wram_simp [S'])]
    simp only [Data.set_mem, hdMem, stampedNodeIds, Finset.filter_empty, Finset.image_empty,
      Finset.notMem_empty, iff_false]
    have := hstamp_lt key hkey
    exact ⟨by omega, by omega⟩

private theorem exec_nodeMidPostCode (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {d : Data 28}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    (hb : BaseRegs x d) (hdU : d.regs rU = S) (hdS : d.regs rS = S - 2 ^ fi.val)
    (hdRowU : d.regs rRowU = fi.val) (hdBitJ : d.regs rBitJ = 2 ^ fi.val)
    (hdEpoch : d.regs rEpoch = epoch) (hepoch_fits : Fits w (epoch + 1))
    (hdSub : d.regs rSub = best)
    (hdNext : d.regs rNextId =
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi)
    (hdp_val : d.mem (dpBase x.arity + (S - 2 ^ fi.val)) =
      nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi)) :
    ∃ y, ExecWithin w nodeMidPostCode d y 8 ∧
      BaseRegs x y ∧
      y.regs rU = S ∧ y.regs rRowU = fi.val + 1 ∧ y.regs rBitJ = 2 ^ fi.val ∧
      y.regs rEpoch = epoch + 1 ∧
      y.regs rSub = min (nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi) best ∧
      y.mem = d.mem := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h4n : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by omega)
  have h24 := obdd_two_pow_le_four_pow x.arity
  have hf_dp : Fits w (dpBase x.arity + (S - 2 ^ fi.val)) :=
    obdd_addr_fits hw (by dsimp only [dpBase]; omega)
  have hcand_lt : nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi < 2 ^ x.arity :=
    nodeDP_add_levelNodes_lt x.function (maskToFinset (n := x.arity) S) fi
  have hf_cand : Fits w (nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi) :=
    obdd_addr_fits hw (by omega)
  have hf_i1 : Fits w (fi.val + 1) := by
    have hi_le : fi.val + 1 ≤ x.arity := fi.isLt
    have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
    exact obdd_addr_fits hw (by omega)
  refine (WP.mono' (Q := fun y t => t ≤ 8 ∧
      y.regs rU = S ∧ y.regs rRowU = fi.val + 1 ∧ y.regs rBitJ = 2 ^ fi.val ∧
      y.regs rEpoch = epoch + 1 ∧
      y.regs rSub = min (nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi) best ∧
      y.mem = d.mem) ?_
    (fun y t he ⟨ht, hP⟩ =>
      ⟨ht, BaseRegs.of_preserves hb he (fun _ => preserves_base_nodeMidPost),
        hP⟩)).exists_execWithin
  wram_exec [nodeMidPostCode, hb.one, hb.dpB, hdEpoch, hdS, hdNext, hdSub, hdRowU, hdp_val]
  · have hlt : nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi < best := ‹_›
    refine ⟨by wram_simp [hdU], by wram_simp, by wram_simp [hdBitJ], by wram_simp,
      by wram_simp [min_eq_left hlt.le], rfl⟩
  · have hge : ¬nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi < best := ‹_›
    refine ⟨by wram_simp [hdU], by wram_simp, by wram_simp [hdBitJ], by wram_simp,
      by wram_simp [hdSub, min_eq_right (Nat.le_of_not_lt hge)], rfl⟩

/-- Per-variable inner charge for `nodeMidBody`: `2 ^ (|S| - 1)` when `i ∈ S`, else `0`. -/
private def nodeMidCharge (n S i : ℕ) : ℕ :=
  if S.testBit i then 2 ^ ((maskToFinset (n := n) S).card - 1) else 0

/-- Per-mask charge for `nodeOuterBody`: `∑ v ∈ maskToFinset S, 2 ^ (|S| - 1)`. -/
private def nodeOuterCharge (n S : ℕ) : ℕ :=
  ∑ _ ∈ maskToFinset (n := n) S, 2 ^ ((maskToFinset (n := n) S).card - 1)

private theorem sum_nodeMidCharge_eq_nodeOuterCharge {n S : ℕ} :
    ∑ i ∈ Finset.range n, nodeMidCharge n S i = nodeOuterCharge n S := by
  dsimp only [nodeMidCharge, nodeOuterCharge]
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    if S.testBit i then 2 ^ ((maskToFinset (n := n) S).card - 1) else 0)]
  rw [← Finset.sum_filter]
  rfl

private theorem obdd_epoch_fits {n w e : ℕ} (hw : 2 * n + 4 ≤ w)
    (he : e ≤ 2 ^ n + 1 + n * 2 ^ n) : Fits w e := by
  have h24 := obdd_two_pow_le_four_pow n
  have h4n : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hmul : n * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hn2
  have hsq : 2 ^ n * 2 ^ n = 4 ^ n := by
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  exact obdd_fits_bound hw (by omega)

private def nodeMinUpTo (x : MCSP.Instance) (S i : ℕ) : ℕ :=
  let F := (maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i
  if hF : F.Nonempty then
    F.inf' hF fun v =>
      nodeDP x.function ((maskToFinset (n := x.arity) S).erase v) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase v) v
  else 2 ^ x.arity

private def NodeOuterInv (x : MCSP.Instance) (memId : ℕ → ℕ) (rem S : ℕ) (d : Data 28) : Prop :=
  S + rem = 2 ^ x.arity ∧ 1 ≤ S ∧ BaseRegs x d ∧ d.regs rU = S ∧
  d.regs rEpoch ≤ 2 ^ x.arity + 1 + (S - 1) * x.arity ∧
  (∀ T < S, d.mem (dpBase x.arity + T) = nodeDP x.function (maskToFinset (n := x.arity) T)) ∧
  (∀ key < 4 ^ x.arity, d.mem (stampBase x.arity + key) < d.regs rEpoch) ∧
  (∀ a, idBase x.arity ≤ a → a < stampBase x.arity → d.mem a = memId a)

private def NodeMidInv (x : MCSP.Instance) (memId : ℕ → ℕ) (S mrem i : ℕ) (y : Data 28) : Prop :=
  i + mrem = x.arity ∧ BaseRegs x y ∧ y.regs rU = S ∧
  y.regs rRowU = i ∧ y.regs rBitJ = 2 ^ i ∧
  y.regs rSub = nodeMinUpTo x S i ∧
  y.regs rEpoch ≤ 2 ^ x.arity + 1 + (S - 1) * x.arity + i ∧
  (∀ T < S, y.mem (dpBase x.arity + T) = nodeDP x.function (maskToFinset (n := x.arity) T)) ∧
  (∀ key < 4 ^ x.arity, y.mem (stampBase x.arity + key) < y.regs rEpoch) ∧
  (∀ a, idBase x.arity ≤ a → a < stampBase x.arity → y.mem a = memId a)

private theorem exec_nodeMidBody_zero (x : MCSP.Instance) {w S mrem i : ℕ} {memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) (hi_lt : i < x.arity)
    (hbit : S.testBit i = false) {y : Data 28}
    (hy : NodeMidInv x memId S (mrem + 1) i y) :
    ∃ z, ExecWithin w nodeMidBody y z 4 ∧ NodeMidInv x memId S mrem (i + 1) z := by
  obtain ⟨hmrem, hyb, hyU, hyRU, hyBJ, hySub, hyEp, hyDp, hySt, hyId⟩ := hy
  have h24 := obdd_two_pow_le_four_pow x.arity
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by
    rw [pow_succ]
    omega
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have h2i_le := Nat.pow_le_pow_right Nat.two_pos hi_lt
  have hn_lt := Nat.lt_two_pow_self (n := x.arity)
  have hf_and : Fits w (S &&& 2 ^ i) := obdd_addr_fits hw (by omega)
  have hf_2i1 : Fits w (2 ^ i + 2 ^ i) := obdd_addr_fits hw (by omega)
  have hf_i1 : Fits w (i + 1) := obdd_addr_fits hw (by omega)
  have hnotmem : (⟨i, hi_lt⟩ : Fin x.arity) ∉ maskToFinset (n := x.arity) S := by
    simp [maskToFinset, hbit]
  have hmin_eq : nodeMinUpTo x S (i + 1) = nodeMinUpTo x S i := by
    dsimp only [nodeMinUpTo]
    rw [finsetFilter_lt_succ_of_notMem (i := i) hi_lt hnotmem]
  have hand0 : S &&& 2 ^ i = 0 := (and_two_pow_eq_zero_iff S i).mpr hbit
  let y0 := y.set rTmp1 (S &&& 2 ^ i)
  let y1 := y0.set rRowU (i + 1)
  let y2 := y1.set rBitJ (2 ^ i + 2 ^ i)
  have he0 : ExecWithin w (.op (.bin .and rTmp1 rU rBitJ)) y y0 1 := by
    simpa only [y0, BinOp.eval, hyU, hyBJ] using
      ExecWithin.bin (w := w) (x := y) (d := rTmp1) (i := rU) (j := rBitJ)
        (f := .and) (by simpa only [BinOp.eval, hyU, hyBJ] using hf_and)
  have hcond0 : Cond.Holds (.eq rTmp1 rZero) y0 := by
    simp only [Cond.holds_eq]
    wram_simp [y0, hyb.zero, hand0]
  have he1 : ExecWithin w (.op (.bin .add rRowU rRowU rOne)) y0 y1 1 := by
    have hRU0 : y0.regs rRowU = i := by wram_simp [y0, hyRU]
    have hOne0 : y0.regs rOne = 1 := by wram_simp [y0, hyb.one]
    simpa only [y1, BinOp.eval, hRU0, hOne0] using
      ExecWithin.bin (w := w) (x := y0) (d := rRowU) (i := rRowU) (j := rOne)
        (f := .add) (by simpa only [BinOp.eval, hRU0, hOne0] using hf_i1)
  have he2 : ExecWithin w (.op (.bin .add rBitJ rBitJ rBitJ)) y1 y2 1 := by
    have hBJ1 : y1.regs rBitJ = 2 ^ i := by wram_simp [y1, y0, hyBJ]
    simpa only [y2, BinOp.eval, hBJ1] using
      ExecWithin.bin (w := w) (x := y1) (d := rBitJ) (i := rBitJ) (j := rBitJ)
        (f := .add) (by simpa only [BinOp.eval, hBJ1] using hf_2i1)
  refine ⟨y2, (he0.seq ((ExecWithin.branch_pos hcond0 he1).seq he2)).mono (by omega),
    by omega, ?_, by wram_simp [y2, y1, y0, hyU], by wram_simp [y2, y1, y0],
    by wram_simp [y2, y1, y0, h2i_add], by wram_simp [y2, y1, y0, hySub, hmin_eq], ?_,
    fun T hT => by simp only [y2, y1, y0, Data.set_mem]; exact hyDp T hT,
    fun key hkey => by
      simp only [y2, y1, y0, Data.set_mem]
      wram_simp
      exact hySt key hkey,
    fun a ha1 ha2 => by simp only [y2, y1, y0, Data.set_mem]; exact hyId a ha1 ha2⟩
  · simp only [y2, y1, y0]
    repeat (first | exact hyb | apply BaseRegs.st _ (by decide))
  · wram_simp [y2, y1, y0]
    omega

private theorem exec_nodeMidBody_one (x : MCSP.Instance) {w S mrem i : ℕ} {memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS1 : 1 ≤ S) (hS_lt : S < 2 ^ x.arity) (hi_lt : i < x.arity)
    (hbit : S.testBit i = true) (hc : CanonUpTo x (2 ^ x.arity) memId) {y : Data 28}
    (hy : NodeMidInv x memId S (mrem + 1) i y) :
    ∃ z, ExecWithin w nodeMidBody y z (20 * (nodeMidCharge x.arity S i + 1) + 4) ∧
      NodeMidInv x memId S mrem (i + 1) z := by
  obtain ⟨hmrem, hyb, hyU, hyRU, hyBJ, hySub, hyEp, hyDp, hySt, hyId⟩ := hy
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  have h_dpB : dpBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  have h_stB : stampBase x.arity = 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  have h_valB : valBase x.arity = 2 * 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  let fi : Fin x.arity := ⟨i, hi_lt⟩
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := (two_mul _).symm.trans (pow_succ' 2 i).symm
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have h2i_le := Nat.pow_le_pow_right Nat.two_pos hi_lt
  have h2i_pos := Nat.two_pow_pos i
  have hf_and : Fits w (S &&& 2 ^ i) := obdd_addr_fits hw (by omega)
  have hf_2i1 : Fits w (2 ^ i + 2 ^ i) := obdd_addr_fits hw (by omega)
  have hand_ne : S &&& 2 ^ i ≠ 0 :=
    fun h => Bool.noConfusion (hbit ▸ (and_two_pow_eq_zero_iff S i).mp h)
  have hfi : fi ∈ maskToFinset (n := x.arity) S := by simp [maskToFinset, fi, hbit]
  have ⟨_, hmaskS'⟩ := maskToFinset_sub_two_pow hS_lt hfi
  have hcardS' : (maskToFinset (n := x.arity) (S - 2 ^ i)).card =
      (maskToFinset (n := x.arity) S).card - 1 :=
    hmaskS'.symm ▸ Finset.card_erase_of_mem hfi
  have hf_ep1 : Fits w (y.regs rEpoch + 1) := by
    have hmul1 : (S - 1) * x.arity + x.arity = S * x.arity := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hS1]
    have hmul2 : S * x.arity ≤ x.arity * 2 ^ x.arity :=
      Nat.mul_comm x.arity S ▸ Nat.mul_le_mul_left _ hS_lt.le
    exact obdd_epoch_fits hw (by omega)
  let y0 := y.set rTmp1 (S &&& 2 ^ i)
  have he0 : ExecWithin w (.op (.bin .and rTmp1 rU rBitJ)) y y0 1 := by wram_exec [hyU, hyBJ]
  have hy0b : BaseRegs x y0 := hyb.st (Or.inr (by decide)) _
  have hy0_cond : ¬Cond.Holds (.eq rTmp1 rZero) y0 := by
    simp only [Cond.holds_eq]
    wram_simp [y0, hyb.zero, hand_ne]
  obtain ⟨y1, he1, hInv1, hproc1⟩ :=
    exec_nodeMidSetupCode x (fi := fi) (epoch := y.regs rEpoch) (best := nodeMinUpTo x S i)
      hw hS_lt hy0b (by wram_simp [y0, hyU]) (by wram_simp [y0, hyRU, fi])
      (by wram_simp [y0, hyBJ, fi]) (by wram_simp [y0]) (by wram_simp [y0, hySub]) rfl hySt
  obtain ⟨y2, he2, hInv2, _, hnext2⟩ :=
    exec_nodeInnerLoop x hw hS_lt hfi hc hyId hInv1 hproc1
  have hdp_y2 : y2.mem (dpBase x.arity + (S - 2 ^ fi.val)) =
      nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) := by
    have h2fi : 2 ^ fi.val = 2 ^ i := rfl
    rw [hInv2.frame _ (by omega), hyDp (S - 2 ^ fi.val) (by omega)]
    exact congrArg (nodeDP x.function) hmaskS'
  have hnext2' : y2.regs rNextId =
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi :=
    hnext2.trans (congrArg (fun T => levelNodes x.function T fi) hmaskS')
  obtain ⟨y3, he3, hy3b, hy3U, hy3RU, hy3BJ, hy3Ep, hy3Sub, hy3Mem⟩ :=
    exec_nodeMidPostCode x hw hS_lt hInv2.base hInv2.rU_eq hInv2.rS_eq
      hInv2.rRowU_eq hInv2.rBitJ_eq hInv2.rEpoch_eq hf_ep1 hInv2.rSub_eq hnext2' hdp_y2
  let y4 := y3.set rBitJ (2 ^ i + 2 ^ i)
  have he4 : ExecWithin w (.op (.bin .add rBitJ rBitJ rBitJ)) y3 y4 1 := by wram_exec [hy3BJ]
  have hmin_next : min (nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi)
      (nodeMinUpTo x S i) = nodeMinUpTo x S (i + 1) := by
    dsimp only [nodeMinUpTo]
    rw [finsetFilter_lt_succ_of_mem (i := i) hi_lt hfi]
    exact (inf'_insert_dite fi _
      (fun v => nodeDP x.function ((maskToFinset (n := x.arity) S).erase v) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase v) v)
      (2 ^ x.arity)
      (nodeDP_add_levelNodes_lt x.function (maskToFinset (n := x.arity) S) fi).le).symm
  have hneg := ExecWithin.branch_neg (pos := .op (.bin .add rRowU rRowU rOne))
    hy0_cond (he1.seq (he2.seq he3))
  refine ⟨y4, (he0.seq (hneg.seq he4)).mono ?_, by omega, hy3b.st (Or.inr (by decide)) _,
    by wram_simp [y4, hy3U], by wram_simp [y4, hy3RU, fi], by wram_simp [y4, h2i_add], ?_,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [nodeMidCharge, fi]
    simp only [hbit, ↓reduceIte, ← hcardS']
    omega
  · wram_simp [y4, hy3Sub]
    exact hmin_next
  · wram_simp [y4, hy3Ep]
    omega
  · intro T hT
    simp only [y4, Data.set_mem, hy3Mem]
    rw [hInv2.frame _ (by omega)]
    exact hyDp T hT
  · intro key hkey
    simp only [y4, Data.set_mem, hy3Mem]
    have hle := (hInv2.stamp_spec key hkey).2
    wram_simp [hy3Ep]
    omega
  · intro a ha1 ha2
    simp only [y4, Data.set_mem, hy3Mem]
    rw [hInv2.frame _ (by omega)]
    exact hyId a ha1 ha2

private theorem exec_nodeOuterBody (x : MCSP.Instance) {w rem S : ℕ} {memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hc : CanonUpTo x (2 ^ x.arity) memId)
    {d : Data 28} (hd : NodeOuterInv x memId (rem + 1) S d) :
    ∃ z, ExecWithin w nodeOuterBody d z (20 * (nodeOuterCharge x.arity S + 1) + 26 * x.arity) ∧
      NodeOuterInv x memId rem (S + 1) z := by
  obtain ⟨hsum, hS1, hdb, hdU, hdep, hddp, hdstamp, hdid⟩ := hd
  have h24 := obdd_two_pow_le_four_pow x.arity
  have h_dpB : dpBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  have h_idB : idBase x.arity = 3 * 2 ^ x.arity + 4 := rfl
  have h_stB : stampBase x.arity = 4 ^ x.arity + 3 * 2 ^ x.arity + 4 := rfl
  have hS_lt : S < 2 ^ x.arity := by omega
  have hS_ne : (maskToFinset (n := x.arity) S).Nonempty := by
    by_contra h0
    have hmask := finsetToMask_maskToFinset hS_lt
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, finsetToMask, Finset.sum_empty] at hmask
    omega
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  unfold nodeOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hdb.twoN]
  refine WP.name fun d2 hd2 => ?_
  have hd2_I : NodeMidInv x memId S x.arity 0 d2 := by
    subst hd2
    have hmin0 : nodeMinUpTo x S 0 = 2 ^ x.arity := by
      have hf : ((maskToFinset (n := x.arity) S).filter
          fun v : Fin x.arity => v.val < 0) = ∅ := Finset.filter_eq_empty_iff.mpr (by simp)
      simp only [nodeMinUpTo, hf, Finset.not_nonempty_empty, ↓reduceDIte]
    refine ⟨by omega, by repeat (first | exact hdb | apply BaseRegs.st _ (by decide)),
      by wram_simp [hdU], by wram_simp, by wram_simp [Nat.pow_zero], by wram_simp [hmin0], ?_,
      fun T hT => hddp T hT, fun key hkey => ?_, fun a ha1 ha2 => hdid a ha1 ha2⟩
    · wram_simp
      omega
    · wram_simp
      exact hdstamp key hkey
  have hmid_loop : ∃ z1, ExecWithin w (.loop (.lt rRowU rN) nodeMidBody) d2 z1
      (20 * iterationSum (· + 1) (nodeMidCharge x.arity S) x.arity 0 +
        (20 + 4 + 2) * x.arity + 2) ∧
      NodeMidInv x memId S 0 ((· + 1)^[x.arity] 0) z1 := by
    apply ExecWithin.loop_invariant_state_additive (C := 20) (D := 4)
      (NodeMidInv x memId S) (· + 1) (nodeMidCharge x.arity S)
    · intro i y ⟨hmrem, hyb, _, hyRU, _⟩
      simp only [Cond.holds_lt, hyRU, hyb.n]
      omega
    · intro mrem i y hy
      have hi_lt : i < x.arity := by
        have := hy.1
        omega
      refine ⟨?_, ?_⟩
      · simp only [Cond.holds_lt, hy.2.2.2.1, hy.2.1.n]
        exact hi_lt
      · cases hbit : S.testBit i
        · obtain ⟨z, hz, hIz⟩ := exec_nodeMidBody_zero x hw hS_lt hi_lt hbit hy
          exact ⟨z, hz.mono (by dsimp only [nodeMidCharge]; omega), hIz⟩
        · exact exec_nodeMidBody_one x hw hS1 hS_lt hi_lt hbit hc hy
    · exact hd2_I
  wram_call hmid_loop with z1 ⟨_, hz1b, hz1U, _, _, hz1Sub, hz1Ep, hz1Dp, hz1St, hz1Id⟩
  rw [iterate_add_one, Nat.zero_add] at hz1Sub hz1Ep
  have hsum_mid : iterationSum (· + 1) (nodeMidCharge x.arity S) x.arity 0 =
      nodeOuterCharge x.arity S := by
    rw [iterationSum_add_one]
    simp only [Nat.zero_add]
    exact sum_nodeMidCharge_eq_nodeOuterCharge
  have hmin_all : nodeMinUpTo x S x.arity = nodeDP x.function (maskToFinset (n := x.arity) S) := by
    have hfilt : ((maskToFinset (n := x.arity) S).filter
        fun v : Fin x.arity => v.val < x.arity) = maskToFinset (n := x.arity) S := by
      ext v
      simp
    simp only [nodeMinUpTo, hfilt, dite_eq_left hS_ne]
    exact (nodeDP_eq_of_nonempty x.function hS_ne).symm
  have hf_dpS : Fits w (dpBase x.arity + S) := obdd_addr_fits hw (by omega)
  have hf_S1 : Fits w (S + 1) := obdd_addr_fits hw (by omega)
  wram_exec [hz1b.dpB, hz1b.one, hz1U, hz1Sub, hmin_all, hsum_mid]
  refine ⟨by omega, by omega,
    by repeat (first | exact hz1b | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
    by wram_simp, ?_, ?_, ?_, ?_⟩
  · have hmul_step : (S - 1) * x.arity + x.arity = S * x.arity := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hS1]
    wram_simp
    omega
  · intro T hT
    simp only [Data.set_mem, Data.write_mem]
    by_cases hTS : T = S
    · subst hTS
      rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]
      exact hz1Dp T (by omega)
  · intro key hkey
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    wram_simp
    exact hz1St key hkey
  · intro a ha1 ha2
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hz1Id a ha1 ha2

/-- Phase 2 execution for `PermOBDDReducedNodeMCSP` (`nodeDPCode`). -/
private theorem exec_nodeDPCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) {d0 : Data 28}
    (hb : BaseRegs x d0) (hc : CanonUpTo x (2 ^ x.arity) d0.mem) :
    ∃ y, ExecWithin w nodeDPCode d0 y
        (7 * x.arity * 3 ^ x.arity + (26 * x.arity + 22) * 2 ^ x.arity + 16) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ PermOBDDReducedNodeMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 := obdd_two_pow_le_four_pow x.arity
  let N := 2 ^ x.arity
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hfN1 : Fits w (N + 1) := obdd_addr_fits hw (by omega)
  have hdp0_eq : nodeDP x.function (maskToFinset (n := x.arity) 0) = 0 := by
    rw [maskToFinset_zero, nodeDP_empty]
  unfold nodeDPCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.dpB, hb.zero, hb.twoN, hb.one]
  refine WP.name fun d1 hd1 => ?_
  have hd1_I : NodeOuterInv x d0.mem (N - 1) 1 d1 := by
    subst hd1
    refine ⟨by omega, le_rfl,
      by repeat (first | exact hb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
      by wram_simp, by wram_simp [Nat.zero_mul, le_rfl], ?_, ?_, ?_⟩
    · intro T hT
      obtain rfl : T = 0 := by omega
      simp only [Data.set_mem, Data.write_mem, Nat.add_zero, Function.update_self, hdp0_eq]
    · intro key hkey
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by dsimp only [dpBase, stampBase]; omega)]
      have hst := hc.stamp_le key hkey
      wram_simp
      omega
    · intro a ha1 ha2
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by dsimp only [dpBase, idBase] at ha1 ⊢; omega)]
  have hloop : ∃ z, ExecWithin w (.loop (.lt rU rTwoN) nodeOuterBody) d1 z
      (20 * iterationSum (· + 1) (nodeOuterCharge x.arity) (N - 1) 1 +
        (20 + (26 * x.arity) + 2) * (N - 1) + 2) ∧
      NodeOuterInv x d0.mem 0 ((· + 1)^[N - 1] 1) z := by
    apply ExecWithin.loop_invariant_state_additive (C := 20) (D := 26 * x.arity)
      (NodeOuterInv x d0.mem) (· + 1) (nodeOuterCharge x.arity)
    · intro S d ⟨hsum, _, hdb, hdU, _⟩
      simp only [Cond.holds_lt, hdU, hdb.twoN]
      omega
    · intro rem S d hd
      refine ⟨by simp only [Cond.holds_lt, hd.2.2.2.1, hd.2.2.1.twoN]; have := hd.1; omega,
        exec_nodeOuterBody x hw hc hd⟩
    · exact hd1_I
  wram_call hloop with z ⟨hz_sum, _, hzb, _, _, hzdp, _, _⟩
  have hsum_out : 3 * iterationSum (· + 1) (nodeOuterCharge x.arity) (N - 1) 1 =
      x.arity * 3 ^ x.arity := by
    rw [iterationSum_add_one]
    have hch0 : nodeOuterCharge x.arity 0 = 0 := by simp [nodeOuterCharge, maskToFinset_zero]
    have hrange : ∑ i ∈ Finset.range (N - 1), nodeOuterCharge x.arity (1 + i) =
        ∑ S ∈ Finset.range N, nodeOuterCharge x.arity S := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ', hch0, Nat.add_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (nodeOuterCharge x.arity) (by omega)
    rw [hrange]
    exact sum_level_submasks_mul_three x.arity
  have h20_le : 20 * iterationSum (· + 1) (nodeOuterCharge x.arity) (N - 1) 1 ≤
      7 * x.arity * 3 ^ x.arity := by
    have : 7 * x.arity * 3 ^ x.arity = 7 * (x.arity * 3 ^ x.arity) := by ring
    omega
  have hlin_le : (20 + 26 * x.arity + 2) * (N - 1) ≤ (26 * x.arity + 22) * 2 ^ x.arity := by
    rw [show 20 + 26 * x.arity + 2 = 26 * x.arity + 22 by omega]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  have hdp_all : z.mem (dpBase x.arity + (2 ^ x.arity - 1)) = nodeDP x.function Finset.univ := by
    rw [hzdp (N - 1) (by rw [iterate_add_one]; omega), maskToFinset_all]
  wram_call (exec_dpDecisionCode x hw hzb hdp_all) with y ⟨hy1, hyiff⟩
  exact ⟨by omega, hy1, hyiff.trans (mem_permOBDDReducedNodeMCSP_iff_nodeDP_le x).symm⟩

end OBDDReg

/-! ### Section 3: Affine-subspace coset doubling (`O(2 ^ n)`) and Linear-junta FWHT -/

/-! #### Section 3a: Bit-vector XOR bridge and affine-subspace characterizations over `𝔽₂` -/

/-- Decode a natural number `u` into its `n`-bit vector `(u.testBit i)`. -/
private def decodeBit (n u : ℕ) : BitString n :=
  fun i => u.testBit i.val

private theorem equivFin_decodeBit {n u : ℕ} (hu : u < 2 ^ n) :
    (BitString.equivFin n (decodeBit n u) : ℕ) = u := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact BitString.testBit_equivFin (decodeBit n u) ⟨k, hk⟩
  · rw [testBit_val_equivFin_of_ge _ (by omega),
      Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]

private theorem decodeBit_equivFin {n : ℕ} (a : BitString n) :
    decodeBit n (BitString.equivFin n a : ℕ) = a := by
  funext i
  exact BitString.testBit_equivFin a i

private theorem decodeBit_xor {n u v : ℕ} :
    decodeBit n (u ^^^ v) = decodeBit n u + decodeBit n v := by
  funext i
  simp [decodeBit, Nat.testBit_xor, Pi.add_apply, Bool.add_eq_xor]

private theorem xor_lt_two_pow {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    u ^^^ v < 2 ^ n := by
  have heq : (BitString.equivFin n (decodeBit n (u ^^^ v)) : ℕ) = u ^^^ v := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · exact BitString.testBit_equivFin (decodeBit n (u ^^^ v)) ⟨k, hk⟩
    · rw [testBit_val_equivFin_of_ge _ (by omega), Nat.testBit_xor,
        Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))),
        Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      rfl
  rw [← heq]
  exact (BitString.equivFin n (decodeBit n (u ^^^ v))).isLt

private theorem decodeBit_injective {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (h : decodeBit n u = decodeBit n v) : u = v := by
  rw [← equivFin_decodeBit hu, ← equivFin_decodeBit hv, h]

private theorem function_decodeBit (x : MCSP.Instance) {u : ℕ} (hu : u < 2 ^ x.arity) :
    x.function (decodeBit x.arity u) = x.table ⟨u, hu⟩ := by
  simp only [MCSP.Instance.function, MCSP.truthTable_symm_apply]
  congr 1
  exact Fin.ext (equivFin_decodeBit hu)

private theorem bitString_add_self {n : ℕ} (a : BitString n) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.xor_self, Bool.zero_eq_false]

private theorem bitString_vsub_eq_add {n : ℕ} (a b : BitString n) : a -ᵥ b = a + b := by
  rw [vsub_eq_sub, sub_eq_add_neg]
  have hneg : -b = b := (neg_eq_of_add_eq_zero_right (bitString_add_self b)).symm
  rw [hneg]

private theorem not_mem_affineSubspaceMCSP_of_empty (x : MCSP.Instance)
    (h : ∀ j (hj : j < 2 ^ x.arity), x.table ⟨j, hj⟩ = false) :
    x ∉ AffineSubspaceMCSP := by
  rintro ⟨A, ⟨a, ha⟩, _, hiff⟩
  have htrue : x.function a = true := (hiff a).mpr ha
  have hu := (BitString.equivFin x.arity a).isLt
  have hfalse : x.function a = false := by
    rw [← decodeBit_equivFin a, function_decodeBit x hu]
    exact h _ hu
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

private theorem not_mem_affineSubspaceMCSP_of_three_point_fail (x : MCSP.Instance)
    {a b c : BitString x.arity}
    (ha : x.function a = true) (hb : x.function b = true) (hc : x.function c = true)
    (habc : x.function (a + b + c) = false) : x ∉ AffineSubspaceMCSP := by
  rintro ⟨A, _, _, hiff⟩
  have haA : a ∈ A := (hiff a).mp ha
  have hbA : b ∈ A := (hiff b).mp hb
  have hcA : c ∈ A := (hiff c).mp hc
  have hvsub : a -ᵥ b ∈ A.direction := AffineSubspace.vsub_mem_direction haA hbA
  have hmem : (a -ᵥ b) +ᵥ c ∈ A := AffineSubspace.vadd_mem_of_mem_direction hvsub hcA
  rw [bitString_vsub_eq_add, vadd_eq_add] at hmem
  have htrue : x.function (a + b + c) = true := (hiff _).mpr hmem
  rw [htrue] at habc
  exact Bool.noConfusion habc

private theorem mem_sup_span_singleton_bool {n : ℕ} (V : Submodule Bool (BitString n))
    (δ v : BitString n) :
    v ∈ V ⊔ Submodule.span Bool {δ} ↔ v ∈ V ∨ v + δ ∈ V := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    cases c
    · left
      change u + (0 : Bool) • δ ∈ V
      rwa [zero_smul, add_zero]
    · right
      change u + (1 : Bool) • δ + δ ∈ V
      rwa [one_smul, add_assoc, bitString_add_self, add_zero]
  · rintro (hv | hvd)
    · exact ⟨v, hv, 0, Submodule.zero_mem _, add_zero v⟩
    · refine ⟨v + δ, hvd, δ, Submodule.subset_span (Set.mem_singleton δ), ?_⟩
      rw [add_assoc, bitString_add_self, add_zero]

private theorem finrank_sup_span_singleton_of_notMem {n : ℕ} (V : Submodule Bool (BitString n))
    {δ : BitString n} (hδ : δ ∉ V) :
    Module.finrank Bool ↥(V ⊔ Submodule.span Bool {δ}) = Module.finrank Bool V + 1 := by
  have hmod := BitString.finrank_sup_add_finrank_inf_bool V (Submodule.span Bool {δ})
  have hinf : V ⊓ Submodule.span Bool {δ} = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyV, hyS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    cases c
    · change (0 : Bool) • δ ∈ (⊥ : Submodule Bool (BitString n))
      rw [zero_smul]; exact Submodule.zero_mem _
    · change (1 : Bool) • δ ∈ V at hyV
      rw [one_smul] at hyV
      exact False.elim (hδ hyV)
  have hinf0 : Module.finrank Bool ↥(V ⊓ Submodule.span Bool {δ}) = 0 := by
    rw [hinf, finrank_bot]
  have hne : δ ≠ 0 := fun h0 => hδ (h0 ▸ V.zero_mem)
  have hspan1 : Module.finrank Bool (Submodule.span Bool {δ}) = 1 := by
    rw [← BitString.finrank_submoduleZModIso, BitString.submoduleZModIso_span, Set.image_singleton]
    have hneZ : BitString.toZModSpace (Fin n) δ ≠ 0 :=
      fun h0 => hne ((BitString.toZModSpace (Fin n)).injective (by rwa [map_zero]))
    exact finrank_span_singleton hneZ
  change Module.finrank Bool ↥(V ⊔ Submodule.span Bool {δ}) +
      Module.finrank Bool ↥(V ⊓ Submodule.span Bool {δ}) =
      Module.finrank Bool V + Module.finrank Bool (Submodule.span Bool {δ}) at hmod
  rw [hinf0, hspan1, add_zero] at hmod
  exact hmod

private theorem finrank_le_arity_bool {n : ℕ} (V : Submodule Bool (BitString n)) :
    Module.finrank Bool V ≤ n := by
  have h := BitString.finrank_orthogonal_add_finrank_bool V
  change Module.finrank Bool (BitString.orthogonal V) + Module.finrank Bool V =
    Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  omega

private theorem two_mul_two_pow_finrank_le_of_notMem {n : ℕ} (V : Submodule Bool (BitString n))
    {δ : BitString n} (hδ : δ ∉ V) :
    2 * 2 ^ Module.finrank Bool V ≤ 2 ^ n := by
  have hlt : Module.finrank Bool V + 1 ≤ n := by
    rw [← finrank_sup_span_singleton_of_notMem V hδ]
    exact finrank_le_arity_bool (V ⊔ Submodule.span Bool {δ})
  calc 2 * 2 ^ Module.finrank Bool V = 2 ^ (Module.finrank Bool V + 1) := by
        rw [pow_succ, mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos hlt

private theorem affineSubspace_carrier_iff (x : MCSP.Instance) (v₀ : BitString x.arity)
    (V : Submodule Bool (BitString x.arity))
    (hcar : ∀ a : BitString x.arity, x.function a = true ↔ a + v₀ ∈ V) :
    x ∈ AffineSubspaceMCSP ↔ x.arity - Module.finrank Bool V ≤ x.threshold := by
  let A : AffineSubspace Bool (BitString x.arity) := AffineSubspace.mk' v₀ V
  have hAmem : ∀ a : BitString x.arity, x.function a = true ↔ a ∈ A := by
    intro a
    rw [hcar a, AffineSubspace.mem_mk', bitString_vsub_eq_add]
  have hAne : (A : Set (BitString x.arity)).Nonempty := ⟨v₀, AffineSubspace.self_mem_mk' v₀ V⟩
  have hAdir : A.direction = V := AffineSubspace.direction_mk' v₀ V
  constructor
  · rintro ⟨A', _, hcod, hA'iff⟩
    have hEq : A' = A := by
      apply SetLike.ext
      intro a
      rw [← hA'iff a, hAmem a]
    rwa [hEq, hAdir] at hcod
  · intro hcod
    exact ⟨A, hAne, hAdir ▸ hcod, hAmem⟩

/-! #### Section 3b: Register bank and `O(2 ^ n)` coset-doubling Word-RAM decider -/

namespace AffineReg

private abbrev rOut : Fin 20 := ⟨0, by omega⟩
private abbrev rZero : Fin 20 := ⟨1, by omega⟩
private abbrev rOne : Fin 20 := ⟨2, by omega⟩
private abbrev rThree : Fin 20 := ⟨3, by omega⟩
private abbrev rN : Fin 20 := ⟨4, by omega⟩
private abbrev rThr : Fin 20 := ⟨5, by omega⟩
private abbrev rTwoN : Fin 20 := ⟨6, by omega⟩
private abbrev rMarkBase : Fin 20 := ⟨7, by omega⟩
private abbrev rCosetBase : Fin 20 := ⟨8, by omega⟩
private abbrev rI : Fin 20 := ⟨9, by omega⟩
private abbrev rV0 : Fin 20 := ⟨10, by omega⟩
private abbrev rU : Fin 20 := ⟨11, by omega⟩
private abbrev rSize : Fin 20 := ⟨12, by omega⟩
private abbrev rDim : Fin 20 := ⟨13, by omega⟩
private abbrev rOk : Fin 20 := ⟨14, by omega⟩
private abbrev rDelta : Fin 20 := ⟨15, by omega⟩
private abbrev rDst : Fin 20 := ⟨16, by omega⟩
private abbrev rK : Fin 20 := ⟨17, by omega⟩
private abbrev rTmp1 : Fin 20 := ⟨18, by omega⟩
private abbrev rTmp2 : Fin 20 := ⟨19, by omega⟩

private def markBase (n : ℕ) : ℕ := 2 ^ n + 4
private def cosetBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4

private theorem affine_fits_bound {n w v : ℕ} (hw : n + 4 ≤ w) (hv : v < 16 * 2 ^ n) :
    Fits w v := by
  have h1 : 16 * 2 ^ n = 2 ^ (n + 4) := by rw [pow_add]; norm_num; ring
  have h2 : 2 ^ (n + 4) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  rw [fits_iff]; omega

private theorem affine_addr_fits {n w a : ℕ} (hw : n + 4 ≤ w) (ha : a ≤ 3 * 2 ^ n + 4) :
    Fits w a := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact affine_fits_bound hw (by omega)

/-- Constant base registers (`1..8`) preserved across all phases of `affineSubspaceCosetCode`. -/
private structure AffineBase (x : MCSP.Instance) (d : Data 20) : Prop where
  zero : d.regs rZero = 0
  one : d.regs rOne = 1
  three : d.regs rThree = 3
  n : d.regs rN = x.arity
  thr : d.regs rThr = x.threshold
  twoN : d.regs rTwoN = 2 ^ x.arity
  markB : d.regs rMarkBase = markBase x.arity
  cosetB : d.regs rCosetBase = cosetBase x.arity

private theorem AffineBase.of_regs_eq {x : MCSP.Instance} {d y : Data 20} (hb : AffineBase x d)
    (h : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → y.regs i = d.regs i) : AffineBase x y where
  zero := (h rZero (by decide) (by decide)).trans hb.zero
  one := (h rOne (by decide) (by decide)).trans hb.one
  three := (h rThree (by decide) (by decide)).trans hb.three
  n := (h rN (by decide) (by decide)).trans hb.n
  thr := (h rThr (by decide) (by decide)).trans hb.thr
  twoN := (h rTwoN (by decide) (by decide)).trans hb.twoN
  markB := (h rMarkBase (by decide) (by decide)).trans hb.markB
  cosetB := (h rCosetBase (by decide) (by decide)).trans hb.cosetB

private theorem AffineBase.st {x : MCSP.Instance} {d : Data 20} (hb : AffineBase x d)
    {r : Fin 20} (hr : r.val = 0 ∨ 8 < r.val) (v : ℕ) : AffineBase x (d.set r v) :=
  hb.of_regs_eq fun i h1 h2 => by
    have hne : i ≠ r := fun h => by subst h; omega
    wram_simp [hne]

private theorem AffineBase.of_preserves {x : MCSP.Instance} {w T : ℕ} {c : Code .standard 20}
    {d y : Data 20} (hb : AffineBase x d) (he : ExecWithin w c d y T)
    (hpres : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → c.Preserves i) : AffineBase x y :=
  hb.of_regs_eq fun i h1 h2 => he.regs_eq (hpres i h1 h2)

/-- Load parameters and array base pointers for coset-doubling (`12` instructions). -/
private def setupCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3;
  rN ← *rOne;
  rTmp1 ← #2;
  rThr ← *rTmp1;
  rTwoN ← rOne <<< rN;
  rTmp1 ← #4;
  rMarkBase ← rTwoN + rTmp1;
  rCosetBase ← rMarkBase + rTwoN;
  rI ← #0;
  rSize ← #0 ]

/-- Find the first `true` entry `v₀` of the truth table and initialize `{v₀}`. -/
private def findFirstBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rI;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rI ← rI + rOne
  ] else [
    rV0 ← rI;
    *rCosetBase ← rI;
    rTmp1 ← rMarkBase + rI;
    *rTmp1 ← rOne;
    rSize ← rOne;
    rDim ← rZero;
    rOk ← rOne;
    rDst ← rI + rOne;
    rI ← rTwoN
  ] ]

/-- Inner coset-doubling step verifying `table[coset[k] ^^^ δ] = 1` and appending to `coset`. -/
private def doubleStepBody : Code .standard 20 := ram[
  rTmp1 ← rCosetBase + rK;
  rTmp2 ← *rTmp1;
  rU ← rTmp2 ^^^ rDelta;
  rTmp1 ← rThree + rU;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rOk ← rZero;
    rK ← rSize
  ] else [
    rTmp1 ← rDst + rK;
    *rTmp1 ← rU;
    rTmp1 ← rMarkBase + rU;
    *rTmp1 ← rOne;
    rK ← rK + rOne
  ] ]

/-- Coset-doubling sub-block inside `scanBody` when `table[i] = 1` and `marked[i] = 0`. -/
private def scanDoubleCode : Code .standard 20 := ram[
  rDelta ← rI ^^^ rV0;
  rDst ← rCosetBase + rSize;
  rK ← #0;
  while rK < rSize do [ ⟪doubleStepBody⟫ ];
  if rOk = rZero then [
    rI ← rTwoN
  ] else [
    rSize ← rSize + rSize;
    rDim ← rDim + rOne;
    rI ← rI + rOne
  ] ]

/-- Outer coset-doubling scan step at index `rI`. -/
private def scanBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rI;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rI ← rI + rOne
  ] else [
    rTmp1 ← rMarkBase + rI;
    rTmp2 ← *rTmp1;
    if rTmp2 = rOne then [
      rI ← rI + rOne
    ] else [
      ⟪scanDoubleCode⟫
    ]
  ] ]

/-- Complete `O(2 ^ n)` coset-doubling Word-RAM decider for `AffineSubspaceMCSP`. -/
private def mainCode : Code .standard 20 := ram[
  ⟪setupCode⟫;
  while rI < rTwoN do [ ⟪findFirstBody⟫ ];
  if rSize = rZero then [
    rOut ← rZero
  ] else [
    rI ← rDst;
    while rI < rTwoN do [ ⟪scanBody⟫ ];
    if rOk = rZero then [
      rOut ← rZero
    ] else [
      rTmp1 ← rN - rDim;
      if rThr < rTmp1 then [ rOut ← rZero ] else [ rOut ← rOne ]
    ]
  ] ]

private theorem preserves_base_findFirstBody {i : Fin 20} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 8) :
    findFirstBody.Preserves i := by
  simp only [findFirstBody, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, rTmp1, rTmp2, rI, rV0, rSize, rDim, rOk, rDst,
    Fin.ext_iff]
  omega

private theorem preserves_base_doubleStepBody {i : Fin 20} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 8) :
    doubleStepBody.Preserves i := by
  simp only [doubleStepBody, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, rTmp1, rTmp2, rU, rOk, rK, Fin.ext_iff]
  omega

private theorem exec_setupCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 12 ∧
      AffineBase x y ∧ y.regs rI = 0 ∧ y.regs rSize = 0 ∧
      y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hfm, hfc⟩ := setup_fits_common hw
  have hsh : 1 <<< x.arity = 2 ^ x.arity := by rw [Nat.shiftLeft_eq, one_mul]
  have hmem1 : (Data.init (encodeMCSPWords x) : Data 20).mem 1 = x.arity := init_mem_one x
  have hmem2 : (Data.init (encodeMCSPWords x) : Data 20).mem 2 = x.threshold := init_mem_two x
  wram_exec [setupCode, hmem1, hmem2, hsh]
  refine ⟨?_, by wram_simp, by wram_simp, rfl⟩
  exact
    { zero := by wram_simp, one := by wram_simp, three := by wram_simp
      n := by wram_simp, thr := by wram_simp, twoN := by wram_simp
      markB := by wram_simp [markBase]
      cosetB := by wram_simp [cosetBase]; omega }

/-- Ghost state for the coset-doubling invariant during Phase 2 (`scanBody`). -/
private structure CosetInv (x : MCSP.Instance) (v0 : ℕ)
    (V : Submodule Bool (BitString x.arity)) (d : Data 20) : Prop where
  base : AffineBase x d
  v0_lt : v0 < 2 ^ x.arity
  rV0_eq : d.regs rV0 = v0
  rDim_eq : d.regs rDim = Module.finrank Bool V
  rSize_eq : d.regs rSize = 2 ^ Module.finrank Bool V
  rI_le : d.regs rI ≤ 2 ^ x.arity
  rOk_le : d.regs rOk ≤ 1
  ok0_exit : d.regs rOk = 0 → d.regs rI = 2 ^ x.arity
  not_aff : d.regs rOk = 0 → x ∉ AffineSubspaceMCSP
  table_eq : ∀ j (hj : j < 2 ^ x.arity), d.mem (3 + j) = (x.table ⟨j, hj⟩).toNat
  ok_coset_lt : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    d.mem (cosetBase x.arity + k) < 2 ^ x.arity
  ok_coset_mem : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    decodeBit x.arity (d.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V
  ok_coset_inj : d.regs rOk = 1 → ∀ k₁ < 2 ^ Module.finrank Bool V,
    ∀ k₂ < 2 ^ Module.finrank Bool V,
      d.mem (cosetBase x.arity + k₁) = d.mem (cosetBase x.arity + k₂) → k₁ = k₂
  ok_coset_true : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    x.function (decodeBit x.arity (d.mem (cosetBase x.arity + k))) = true
  ok_mark : d.regs rOk = 1 → ∀ u < 2 ^ x.arity,
    d.mem (markBase x.arity + u) ≤ 1 ∧
      (d.mem (markBase x.arity + u) = 1 ↔ decodeBit x.arity u + decodeBit x.arity v0 ∈ V)
  ok_covered : d.regs rOk = 1 → ∀ j, j < d.regs rI → ∀ (hjN : j < 2 ^ x.arity),
    x.table ⟨j, hjN⟩ = true → decodeBit x.arity j + decodeBit x.arity v0 ∈ V

private theorem coset_surj_of_inv {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hok : d.regs rOk = 1) :
    ∀ u < 2 ^ x.arity, decodeBit x.arity u + decodeBit x.arity v0 ∈ V →
      ∃ k < 2 ^ Module.finrank Bool V, d.mem (cosetBase x.arity + k) = u := by
  let S := 2 ^ Module.finrank Bool V
  let f : Fin S → V := fun k =>
    ⟨decodeBit x.arity (d.mem (cosetBase x.arity + k.val)) + decodeBit x.arity v0,
      hInv.ok_coset_mem hok k.val k.isLt⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    have hdec : decodeBit x.arity (d.mem (cosetBase x.arity + k₁.val)) =
        decodeBit x.arity (d.mem (cosetBase x.arity + k₂.val)) := by
      have h1 := congrArg (· + decodeBit x.arity v0) hval
      simpa only [add_assoc, bitString_add_self, add_zero] using h1
    exact Fin.ext (hInv.ok_coset_inj hok k₁.val k₁.isLt k₂.val k₂.isLt
      (decodeBit_injective (hInv.ok_coset_lt hok k₁.val k₁.isLt)
        (hInv.ok_coset_lt hok k₂.val k₂.isLt) hdec))
  have hcard : Nat.card (Fin S) = Nat.card V := by
    rw [Nat.card_fin, BitString.natCard_submodule_bool V]
  have e : Fin S ≃ V := Nonempty.some (Finite.card_eq.mp hcard)
  have hbij : Function.Bijective (e.symm ∘ f) :=
    Finite.injective_iff_bijective.mp (e.symm.injective.comp hinj)
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨k, hk⟩ := hbij.2 (e.symm v)
    exact ⟨k, e.symm.injective hk⟩
  intro u hu hmem
  obtain ⟨k, hk⟩ := hsurj ⟨decodeBit x.arity u + decodeBit x.arity v0, hmem⟩
  have hval := congrArg Subtype.val hk
  dsimp only [f] at hval
  have hdec : decodeBit x.arity (d.mem (cosetBase x.arity + k.val)) = decodeBit x.arity u := by
    have h1 := congrArg (· + decodeBit x.arity v0) hval
    simpa only [add_assoc, bitString_add_self, add_zero] using h1
  exact ⟨k.val, k.isLt, decodeBit_injective (hInv.ok_coset_lt hok k.val k.isLt) hu hdec⟩

private def DoubleInv (x : MCSP.Instance) (v0 curI : ℕ)
    (V : Submodule Bool (BitString x.arity)) (d0 : Data 20) (st : ℕ × ℕ) (d : Data 20) : Prop :=
  let S := 2 ^ Module.finrank Bool V
  st.1 ≤ S ∧ st.2 ≤ 1 ∧
  AffineBase x d ∧ d.regs rI = curI ∧ d.regs rV0 = v0 ∧
  d.regs rSize = S ∧ d.regs rDim = Module.finrank Bool V ∧
  d.regs rDelta = curI ^^^ v0 ∧ d.regs rDst = cosetBase x.arity + S ∧
  d.regs rOk = st.2 ∧
  (st.2 = 0 → d.regs rK = S ∧ x ∉ AffineSubspaceMCSP) ∧
  (st.2 = 1 → d.regs rK = st.1 ∧
    (∀ j < S, d.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j)) ∧
    (∀ j < st.1, d.mem (cosetBase x.arity + (S + j)) =
      d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0)) ∧
    (∀ j < st.1, x.function (decodeBit x.arity
      (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true) ∧
    (∀ u < 2 ^ x.arity, d.mem (markBase x.arity + u) ≤ 1 ∧
      (d.mem (markBase x.arity + u) = 1 ↔
        decodeBit x.arity u + decodeBit x.arity v0 ∈ V ∨
          ∃ j < st.1, d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = u))) ∧
  (∀ j (hj : j < 2 ^ x.arity), d.mem (3 + j) = (x.table ⟨j, hj⟩).toNat)

private theorem exec_doubleStepBody_fail (x : MCSP.Instance) {w v0 curI k : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hw : x.arity + 4 ≤ w)
    (hi_lt : curI < 2 ^ x.arity) (hcurI_true : x.function (decodeBit x.arity curI) = true)
    (hv0_true : x.function (decodeBit x.arity v0) = true)
    (hk_lt : k < 2 ^ Module.finrank Bool V)
    {d0 d : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hIn : DoubleInv x v0 curI V d0 (k, 1) d)
    (hu_val : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0),
      xor_lt_two_pow (hInv.ok_coset_lt hok0 k hk_lt) (xor_lt_two_pow hi_lt hInv.v0_lt)⟩ = false) :
    ∃ y, ExecWithin w doubleStepBody d y 8 ∧ DoubleInv x v0 curI V d0 (k, 0) y := by
  set S := 2 ^ Module.finrank Bool V
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hS_le : S ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (finrank_le_arity_bool V)
  have h_cosB : cosetBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  obtain ⟨_, _, hdb, hdI, hdV0, hdSz, hdDim, hdDel, hdDst, _, _, hd1, hdTab⟩ := hIn
  obtain ⟨hdK, hdOld, _, _, _⟩ := hd1 rfl
  set cK := d0.mem (cosetBase x.arity + k)
  have hcK_lt : cK < 2 ^ x.arity := hInv.ok_coset_lt hok0 k hk_lt
  have hcK_read : d.mem (cosetBase x.arity + k) = cK := hdOld k hk_lt
  set u := cK ^^^ (curI ^^^ v0)
  have hu_lt : u < 2 ^ x.arity := xor_lt_two_pow hcK_lt (xor_lt_two_pow hi_lt hInv.v0_lt)
  have hu_tab0 : d.mem (3 + u) = 0 := by
    rw [hdTab u hu_lt, hu_val]
    rfl
  have hf_ck : Fits w (cosetBase x.arity + k) := affine_addr_fits hw (by omega)
  have hf_u : Fits w u := affine_addr_fits hw (by omega)
  have hf_3u : Fits w (3 + u) := affine_addr_fits hw (by omega)
  have hnot_aff : x ∉ AffineSubspaceMCSP := by
    have hu_eq : decodeBit x.arity cK + decodeBit x.arity v0 + decodeBit x.arity curI =
        decodeBit x.arity u := by
      dsimp only [u]
      rw [decodeBit_xor, decodeBit_xor]
      abel
    have hu_false : x.function (decodeBit x.arity cK + decodeBit x.arity v0 +
        decodeBit x.arity curI) = false := by
      rw [hu_eq, function_decodeBit x hu_lt]
      exact hu_val
    exact not_mem_affineSubspaceMCSP_of_three_point_fail x (hInv.ok_coset_true hok0 k hk_lt)
      hv0_true hcurI_true hu_false
  refine (WP.mono' (Q := fun y t => t ≤ 8 ∧
      y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = S ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rDelta = curI ^^^ v0 ∧ y.regs rDst = cosetBase x.arity + S ∧
      y.regs rOk = 0 ∧ y.regs rK = S ∧
      ∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ?_
    (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨ht, by omega, by omega,
        AffineBase.of_preserves hdb he (fun _ => preserves_base_doubleStepBody),
        h1, h2, h3, h4, h5, h6, h7, fun _ => ⟨h8, hnot_aff⟩, fun h => by omega,
        h9⟩)).exists_execWithin
  wram_exec [doubleStepBody, hdb.cosetB, hdb.three, hdb.zero, hdK, hdDel, hdSz, hcK_read, hu_tab0]
  refine ⟨by wram_simp [hdI], by wram_simp [hdV0], by wram_simp [hdSz, S], by wram_simp [hdDim],
    by wram_simp [hdDel], by wram_simp [hdDst, S], by wram_simp, by wram_simp [S],
    fun j hj => by simp only [Data.set_mem]; exact hdTab j hj⟩

private theorem exec_doubleStepBody_ok (x : MCSP.Instance) {w v0 curI k : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hw : x.arity + 4 ≤ w)
    (hi_lt : curI < 2 ^ x.arity) (h2S_le : 2 * 2 ^ Module.finrank Bool V ≤ 2 ^ x.arity)
    (hk_lt : k < 2 ^ Module.finrank Bool V)
    {d0 d : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hIn : DoubleInv x v0 curI V d0 (k, 1) d)
    (hu_true : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0),
      xor_lt_two_pow (hInv.ok_coset_lt hok0 k hk_lt) (xor_lt_two_pow hi_lt hInv.v0_lt)⟩ = true) :
    ∃ y, ExecWithin w doubleStepBody d y 12 ∧ DoubleInv x v0 curI V d0 (k + 1, 1) y := by
  set S := 2 ^ Module.finrank Bool V
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h_mkB : markBase x.arity = 2 ^ x.arity + 4 := rfl
  have h_cosB : cosetBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  obtain ⟨_, _, hdb, hdI, hdV0, hdSz, hdDim, hdDel, hdDst, hdOk, _, hd1, hdTab⟩ := hIn
  obtain ⟨hdK, hdOld, hdNew, hdNewT, hdMark⟩ := hd1 rfl
  set cK := d0.mem (cosetBase x.arity + k)
  have hcK_lt : cK < 2 ^ x.arity := hInv.ok_coset_lt hok0 k hk_lt
  have hcK_read : d.mem (cosetBase x.arity + k) = cK := hdOld k hk_lt
  set u := cK ^^^ (curI ^^^ v0)
  have hu_lt : u < 2 ^ x.arity := xor_lt_two_pow hcK_lt (xor_lt_two_pow hi_lt hInv.v0_lt)
  have hu_tab1 : d.mem (3 + u) = 1 := by
    rw [hdTab u hu_lt, hu_true]
    rfl
  have hf_ck : Fits w (cosetBase x.arity + k) := affine_addr_fits hw (by omega)
  have hf_u : Fits w u := affine_addr_fits hw (by omega)
  have hf_3u : Fits w (3 + u) := affine_addr_fits hw (by omega)
  have hf_dstk : Fits w (cosetBase x.arity + S + k) := affine_addr_fits hw (by omega)
  have hf_mu : Fits w (markBase x.arity + u) := affine_addr_fits hw (by omega)
  have hf_k1 : Fits w (k + 1) := affine_addr_fits hw (by omega)
  refine (WP.mono' (Q := fun y t => t ≤ 12 ∧
      y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = S ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rDelta = curI ^^^ v0 ∧ y.regs rDst = cosetBase x.arity + S ∧
      y.regs rOk = 1 ∧ y.regs rK = k + 1 ∧
      (∀ j < S, y.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j)) ∧
      (∀ j < k + 1, y.mem (cosetBase x.arity + (S + j)) =
        d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0)) ∧
      (∀ j < k + 1, x.function (decodeBit x.arity
        (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true) ∧
      (∀ z < 2 ^ x.arity, y.mem (markBase x.arity + z) ≤ 1 ∧
        (y.mem (markBase x.arity + z) = 1 ↔
          decodeBit x.arity z + decodeBit x.arity v0 ∈ V ∨
            ∃ j < k + 1, d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = z)) ∧
      ∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ?_
    (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
      ⟨ht, by omega, by omega,
        AffineBase.of_preserves hdb he (fun _ => preserves_base_doubleStepBody),
        h1, h2, h3, h4, h5, h6, h7, fun h => by omega,
        fun _ => ⟨h8, h9, h10, h11, h12⟩, h13⟩)).exists_execWithin
  wram_exec [doubleStepBody, hdb.cosetB, hdb.three, hdb.zero, hdb.one, hdb.markB,
    hdK, hdDel, hdSz, hdDst, hcK_read, hu_tab1]
  refine ⟨by wram_simp [hdI], by wram_simp [hdV0], by wram_simp [hdSz, S], by wram_simp [hdDim],
    by wram_simp [hdDel], by wram_simp [hdDst, S], by wram_simp [hdOk], by wram_simp,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hdOld j hj
  · intro j hj
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    by_cases hjk : j = k
    · subst hjk
      rw [show cosetBase x.arity + (S + j) = cosetBase x.arity + S + j by omega,
        Function.update_self]
    · rw [Function.update_of_ne (by omega)]
      exact hdNew j (by omega)
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      change x.function (decodeBit x.arity u) = true
      rw [function_decodeBit x hu_lt]
      exact hu_true
    · exact hdNewT j (by omega)
  · intro z hz
    simp only [Data.set_mem, Data.write_mem]
    by_cases hzu : z = u
    · subst hzu
      rw [Function.update_self]
      exact ⟨le_rfl, ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩, fun _ => rfl⟩⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hm := hdMark z hz
      refine ⟨hm.1, hm.2.trans ⟨?_, ?_⟩⟩
      · rintro (hv | ⟨j, hj, rfl⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (hv | ⟨j, hj, hjeq⟩)
        · exact Or.inl hv
        · by_cases hjk : j = k
          · subst hjk
            exact False.elim (hzu hjeq.symm)
          · exact Or.inr ⟨j, by omega, hjeq⟩
  · intro j hj
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hdTab j hj

private theorem doubleLoop_post (x : MCSP.Instance) {v0 curI : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hi_lt : curI < 2 ^ x.arity)
    (hnotV : decodeBit x.arity curI + decodeBit x.arity v0 ∉ V)
    {d0 y : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hyOld : ∀ j < 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j))
    (hyNew : ∀ j < 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + (2 ^ Module.finrank Bool V + j)) =
        d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))
    (hyNewT : ∀ j < 2 ^ Module.finrank Bool V,
      x.function (decodeBit x.arity (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true)
    (hyMark : ∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
      (y.mem (markBase x.arity + u) = 1 ↔
        decodeBit x.arity u + decodeBit x.arity v0 ∈ V ∨
          ∃ j < 2 ^ Module.finrank Bool V,
            d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = u)) :
    let S := 2 ^ Module.finrank Bool V
    let δ := decodeBit x.arity curI + decodeBit x.arity v0
    let V' := V ⊔ Submodule.span Bool {δ}
    (∀ k < 2 * S, y.mem (cosetBase x.arity + k) < 2 ^ x.arity) ∧
    (∀ k < 2 * S,
      decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V') ∧
    (∀ k₁ < 2 * S, ∀ k₂ < 2 * S,
      y.mem (cosetBase x.arity + k₁) = y.mem (cosetBase x.arity + k₂) → k₁ = k₂) ∧
    (∀ k < 2 * S, x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true) ∧
    (∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
      (y.mem (markBase x.arity + u) = 1 ↔ decodeBit x.arity u + decodeBit x.arity v0 ∈ V')) := by
  intro S δ V'
  have hdelta_dec : decodeBit x.arity (curI ^^^ v0) = δ := decodeBit_xor
  have hdelta_lt : curI ^^^ v0 < 2 ^ x.arity := xor_lt_two_pow hi_lt hInv.v0_lt
  have hcancel : ∀ a b : BitString x.arity, a + δ + b + δ = a + b := fun a b => by
    calc a + δ + b + δ = a + b + (δ + δ) := by abel
      _ = a + b := by rw [bitString_add_self, add_zero]
  have hcross_ne : ∀ a b, a < S → b < S →
      d0.mem (cosetBase x.arity + a) ≠ d0.mem (cosetBase x.arity + b) ^^^ (curI ^^^ v0) := by
    intro a b ha hb heq
    have hdec : decodeBit x.arity (d0.mem (cosetBase x.arity + a)) =
        decodeBit x.arity (d0.mem (cosetBase x.arity + b)) + δ := by
      rw [heq, decodeBit_xor, hdelta_dec]
    have hδ_eq : δ =
        (decodeBit x.arity (d0.mem (cosetBase x.arity + a)) + decodeBit x.arity v0) +
        (decodeBit x.arity (d0.mem (cosetBase x.arity + b)) + decodeBit x.arity v0) := by
      rw [hdec]
      calc δ = δ + (decodeBit x.arity (d0.mem (cosetBase x.arity + b)) +
            decodeBit x.arity (d0.mem (cosetBase x.arity + b))) +
            (decodeBit x.arity v0 + decodeBit x.arity v0) := by
              rw [bitString_add_self, bitString_add_self, add_zero, add_zero]
        _ = _ := by abel
    apply hnotV
    change δ ∈ V
    rw [hδ_eq]
    exact V.add_mem (hInv.ok_coset_mem hok0 a ha) (hInv.ok_coset_mem hok0 b hb)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hkS : k < S
    · rw [hyOld k hkS]
      exact hInv.ok_coset_lt hok0 k hkS
    · rw [show k = S + (k - S) by omega, hyNew (k - S) (by omega)]
      exact xor_lt_two_pow (hInv.ok_coset_lt hok0 (k - S) (by omega)) hdelta_lt
  · intro k hk
    rw [mem_sup_span_singleton_bool]
    by_cases hkS : k < S
    · left
      rw [hyOld k hkS]
      exact hInv.ok_coset_mem hok0 k hkS
    · right
      rw [show k = S + (k - S) by omega, hyNew (k - S) (by omega), decodeBit_xor, hdelta_dec,
        hcancel]
      exact hInv.ok_coset_mem hok0 (k - S) (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    by_cases h1 : k₁ < S <;> by_cases h2 : k₂ < S
    · rw [hyOld k₁ h1, hyOld k₂ h2] at heq
      exact hInv.ok_coset_inj hok0 k₁ h1 k₂ h2 heq
    · rw [hyOld k₁ h1, show k₂ = S + (k₂ - S) by omega, hyNew (k₂ - S) (by omega)] at heq
      exact False.elim (hcross_ne k₁ (k₂ - S) h1 (by omega) heq)
    · rw [show k₁ = S + (k₁ - S) by omega, hyNew (k₁ - S) (by omega), hyOld k₂ h2] at heq
      exact False.elim (hcross_ne k₂ (k₁ - S) h2 (by omega) heq.symm)
    · rw [show k₁ = S + (k₁ - S) by omega, hyNew (k₁ - S) (by omega),
        show k₂ = S + (k₂ - S) by omega, hyNew (k₂ - S) (by omega)] at heq
      have hxor : d0.mem (cosetBase x.arity + (k₁ - S)) =
          d0.mem (cosetBase x.arity + (k₂ - S)) := by
        have h1 := congrArg (· ^^^ (curI ^^^ v0)) heq
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
      have := hInv.ok_coset_inj hok0 (k₁ - S) (by omega) (k₂ - S) (by omega) hxor
      omega
  · intro k hk
    by_cases hkS : k < S
    · rw [hyOld k hkS]
      exact hInv.ok_coset_true hok0 k hkS
    · rw [show k = S + (k - S) by omega, hyNew (k - S) (by omega)]
      exact hyNewT (k - S) (by omega)
  · intro u hu
    have hm := hyMark u hu
    refine ⟨hm.1, hm.2.trans ?_⟩
    rw [mem_sup_span_singleton_bool]
    constructor
    · rintro (hv | ⟨j, hj, rfl⟩)
      · exact Or.inl hv
      · right
        rw [decodeBit_xor, hdelta_dec, hcancel]
        exact hInv.ok_coset_mem hok0 j hj
    · rintro (hv | hvd)
      · exact Or.inl hv
      · right
        have hud_lt : u ^^^ (curI ^^^ v0) < 2 ^ x.arity := xor_lt_two_pow hu hdelta_lt
        have hud_mem : decodeBit x.arity (u ^^^ (curI ^^^ v0)) + decodeBit x.arity v0 ∈ V := by
          rw [decodeBit_xor, hdelta_dec]
          have : decodeBit x.arity u + δ + decodeBit x.arity v0 =
              decodeBit x.arity u + decodeBit x.arity v0 + δ := by abel
          rwa [this]
        obtain ⟨j, hj, hjeq⟩ := coset_surj_of_inv hInv hok0 (u ^^^ (curI ^^^ v0)) hud_lt hud_mem
        refine ⟨j, hj, ?_⟩
        rw [hjeq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem exec_doubleLoop (x : MCSP.Instance) {w v0 curI : ℕ}
    {V : Submodule Bool (BitString x.arity)}
    (hw : x.arity + 4 ≤ w) (hi_lt : curI < 2 ^ x.arity)
    (hi_true : x.table ⟨curI, hi_lt⟩ = true)
    (hnotV : decodeBit x.arity curI + decodeBit x.arity v0 ∉ V)
    {d0 : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hd0_rI : d0.regs rI = curI)
    (hd0_rDelta : d0.regs rDelta = curI ^^^ v0)
    (hd0_rDst : d0.regs rDst = cosetBase x.arity + 2 ^ Module.finrank Bool V)
    (hd0_rK : d0.regs rK = 0) :
    let S := 2 ^ Module.finrank Bool V
    let δ := decodeBit x.arity curI + decodeBit x.arity v0
    let V' := V ⊔ Submodule.span Bool {δ}
    ∃ y t, ExecWithin w (.loop (.lt rK rSize) doubleStepBody) d0 y t ∧
      AffineBase x y ∧ y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = S ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rOk ≤ 1 ∧
      (∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ∧
      (y.regs rOk = 0 → t ≤ 14 * S ∧ x ∉ AffineSubspaceMCSP) ∧
      (y.regs rOk = 1 → t ≤ 14 * S + 2 ∧
        (∀ k < 2 * S, y.mem (cosetBase x.arity + k) < 2 ^ x.arity) ∧
        (∀ k < 2 * S,
          decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V') ∧
        (∀ k₁ < 2 * S, ∀ k₂ < 2 * S,
          y.mem (cosetBase x.arity + k₁) = y.mem (cosetBase x.arity + k₂) → k₁ = k₂) ∧
        (∀ k < 2 * S, x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true) ∧
        (∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
          (y.mem (markBase x.arity + u) = 1 ↔
            decodeBit x.arity u + decodeBit x.arity v0 ∈ V'))) := by
  intro S δ V'
  have h2S_le : 2 * S ≤ 2 ^ x.arity := two_mul_two_pow_finrank_le_of_notMem V hnotV
  have hv0_true : x.function (decodeBit x.arity v0) = true := by
    obtain ⟨k0, hk0, hmem0⟩ := coset_surj_of_inv hInv hok0 v0 hInv.v0_lt
      (by rw [bitString_add_self]; exact V.zero_mem)
    rw [← hmem0]
    exact hInv.ok_coset_true hok0 k0 hk0
  have hcurI_true : x.function (decodeBit x.arity curI) = true := by
    rw [function_decodeBit x hi_lt]
    exact hi_true
  have hrec : ∀ rem k (d : Data 20), k + rem = S → DoubleInv x v0 curI V d0 (k, 1) d →
      ∃ y t, ExecWithin w (.loop (.lt rK rSize) doubleStepBody) d y t ∧
        (∃ st', DoubleInv x v0 curI V d0 st' y ∧ ¬Cond.Holds (.lt rK rSize) y ∧
          (y.regs rOk = 0 → t ≤ 14 * rem) ∧
          (y.regs rOk = 1 → t ≤ 14 * rem + 2 ∧ st' = (S, 1))) := by
    intro rem
    induction rem with
    | zero =>
      intro k d hsum hIn
      obtain rfl : k = S := by omega
      have hcond : ¬Cond.Holds (.lt rK rSize) d := by
        simp only [Cond.holds_lt, hIn.2.2.2.2.2.1, (hIn.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1]
        omega
      exact ⟨d, 2, ExecWithin.loop_exit hcond, ⟨(S, 1), hIn, hcond,
        fun h0 => by have := hIn.2.2.2.2.2.2.2.2.2.1; omega, fun _ => ⟨le_rfl, rfl⟩⟩⟩
    | succ rem ih =>
      intro k d hsum hIn
      have hk_lt : k < S := by omega
      have hcond : Cond.Holds (.lt rK rSize) d := by
        simp only [Cond.holds_lt, hIn.2.2.2.2.2.1, (hIn.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1]
        exact hk_lt
      have hu_lt := xor_lt_two_pow (hInv.ok_coset_lt hok0 k hk_lt) (xor_lt_two_pow hi_lt hInv.v0_lt)
      by_cases hu_val : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = false
      · obtain ⟨y, he_step, hIy⟩ :=
          exec_doubleStepBody_fail x hw hi_lt hcurI_true hv0_true hk_lt hInv hok0 hIn hu_val
        have hexit : ¬Cond.Holds (.lt rK rSize) y := by
          simp only [Cond.holds_lt, hIy.2.2.2.2.2.1, (hIy.2.2.2.2.2.2.2.2.2.2.1 rfl).1]
          omega
        exact ⟨y, 12, ExecWithin.loop_once hcond he_step hexit, ⟨(k, 0), hIy, hexit,
          fun _ => by omega, fun h1 => by have := hIy.2.2.2.2.2.2.2.2.2.1; omega⟩⟩
      · have hu_true : x.table ⟨_, hu_lt⟩ = true := by cases h : x.table ⟨_, hu_lt⟩ <;> simp_all
        obtain ⟨y1, he1, hIy1⟩ :=
          exec_doubleStepBody_ok x hw hi_lt h2S_le hk_lt hInv hok0 hIn hu_true
        obtain ⟨y2, t2, he2, st', hIst', hexit, hfail, hsucc⟩ := ih (k + 1) y1 (by omega) hIy1
        refine ⟨y2, 12 + t2 + 2, ExecWithin.loop_iter hcond he1 he2, ⟨st', hIst', hexit,
          fun h0 => by have := hfail h0; omega, fun h1 => ?_⟩⟩
        obtain ⟨ht2, hst⟩ := hsucc h1
        exact ⟨by omega, hst⟩
  have hIn0 : DoubleInv x v0 curI V d0 (0, 1) d0 :=
    ⟨Nat.zero_le S, le_rfl, hInv.base, hd0_rI, hInv.rV0_eq, hInv.rSize_eq, hInv.rDim_eq,
      hd0_rDelta, hd0_rDst, hok0, fun h => by omega,
      fun _ => ⟨hd0_rK, fun _ _ => rfl, fun _ h => by omega, fun _ h => by omega,
        fun u hu => by
          have hm := hInv.ok_mark hok0 u hu
          exact ⟨hm.1, hm.2.trans (by simp only [Nat.not_lt_zero, false_and, exists_false,
            or_false])⟩⟩,
      hInv.table_eq⟩
  obtain ⟨y, t, he, st', hIst', _, hfail, hsucc⟩ := hrec S 0 d0 (Nat.zero_add S) hIn0
  obtain ⟨_, hyOkLe, hyB, hyI, hyV0, hySz, hyDim, _, _, hyOkEq, hy0, hy1, hyTab⟩ := hIst'
  refine ⟨y, t, he, hyB, hyI, hyV0, hySz, hyDim, by omega, hyTab, ?_, ?_⟩
  · intro hok
    exact ⟨hfail hok, (hy0 (by omega)).2⟩
  · intro hok
    obtain ⟨ht_le, rfl⟩ := hsucc hok
    obtain ⟨_, hyOld, hyNew, hyNewT, hyMark⟩ := hy1 rfl
    exact ⟨ht_le, doubleLoop_post x hi_lt hnotV hInv hok0 hyOld hyNew hyNewT hyMark⟩

private noncomputable def scanPot (n : ℕ) (V : Submodule Bool (BitString n)) (d : Data 20) : ℕ :=
  if d.regs rOk = 0 then 0 else 10 * (2 ^ n - d.regs rI) + 24 * (2 ^ n - 2 ^ Module.finrank Bool V)

private theorem CosetInv.set_scratch {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20} (hInv : CosetInv x v0 V d)
    {r : Fin 20} (hr : 15 ≤ r.val) (v : ℕ) : CosetInv x v0 V (d.set r v) := by
  have hne : ∀ s : Fin 20, s.val ≤ 14 → s ≠ r := fun s hs h => by
    subst h
    omega
  exact
    { base := hInv.base.st (Or.inr (by omega)) v
      v0_lt := hInv.v0_lt
      rV0_eq := by wram_simp [hne rV0 (by decide), hInv.rV0_eq]
      rDim_eq := by wram_simp [hne rDim (by decide), hInv.rDim_eq]
      rSize_eq := by wram_simp [hne rSize (by decide), hInv.rSize_eq]
      rI_le := by wram_simp [hne rI (by decide), hInv.rI_le]
      rOk_le := by wram_simp [hne rOk (by decide), hInv.rOk_le]
      ok0_exit := fun h0 => by
        wram_simp [hne rOk (by decide), hne rI (by decide)] at h0 ⊢
        exact hInv.ok0_exit h0
      not_aff := fun h0 => by
        wram_simp [hne rOk (by decide)] at h0
        exact hInv.not_aff h0
      table_eq := hInv.table_eq
      ok_coset_lt := fun h1 => hInv.ok_coset_lt (by simpa [hne rOk (by decide)] using h1)
      ok_coset_mem := fun h1 => hInv.ok_coset_mem (by simpa [hne rOk (by decide)] using h1)
      ok_coset_inj := fun h1 => hInv.ok_coset_inj (by simpa [hne rOk (by decide)] using h1)
      ok_coset_true := fun h1 => hInv.ok_coset_true (by simpa [hne rOk (by decide)] using h1)
      ok_mark := fun h1 => hInv.ok_mark (by simpa [hne rOk (by decide)] using h1)
      ok_covered := fun h1 j hj =>
        hInv.ok_covered (by simpa [hne rOk (by decide)] using h1) j
          (by simpa [hne rI (by decide)] using hj) }

private theorem CosetInv.advance_i {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20} (hInv : CosetInv x v0 V d)
    (hok : d.regs rOk = 1) (hi_lt : d.regs rI < 2 ^ x.arity)
    (hcov : x.table ⟨d.regs rI, hi_lt⟩ = true →
      decodeBit x.arity (d.regs rI) + decodeBit x.arity v0 ∈ V) :
    CosetInv x v0 V (d.set rI (d.regs rI + 1)) :=
  { base := hInv.base.st (Or.inr (by decide)) _
    v0_lt := hInv.v0_lt
    rV0_eq := by wram_simp [hInv.rV0_eq]
    rDim_eq := by wram_simp [hInv.rDim_eq]
    rSize_eq := by wram_simp [hInv.rSize_eq]
    rI_le := by wram_simp; omega
    rOk_le := by wram_simp [hok]
    ok0_exit := fun h0 => by wram_simp [hok] at h0
    not_aff := fun h0 => by wram_simp [hok] at h0
    table_eq := hInv.table_eq
    ok_coset_lt := fun _ => hInv.ok_coset_lt hok
    ok_coset_mem := fun _ => hInv.ok_coset_mem hok
    ok_coset_inj := fun _ => hInv.ok_coset_inj hok
    ok_coset_true := fun _ => hInv.ok_coset_true hok
    ok_mark := fun _ => hInv.ok_mark hok
    ok_covered := fun _ j hj hjN hjt => by
      wram_simp at hj
      by_cases hji : j = d.regs rI
      · subst hji
        exact hcov hjt
      · exact hInv.ok_covered hok j (by omega) hjN hjt }

/-- Execution of `scanDoubleCode` (Case C of `scanBody`): doubles `V` via `exec_doubleLoop`. -/
private theorem exec_scanDoubleCode (x : MCSP.Instance) {w v0 : ℕ}
    (hw : x.arity + 4 ≤ w) {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hok : d.regs rOk = 1)
    (hi_lt : d.regs rI < 2 ^ x.arity) (hval1 : x.table ⟨d.regs rI, hi_lt⟩ = true)
    (hmemV : decodeBit x.arity (d.regs rI) + decodeBit x.arity v0 ∉ V) :
    ∃ V' y t, ExecWithin w scanDoubleCode d y t ∧ CosetInv x v0 V' y ∧
      t + 10 + scanPot x.arity V' y ≤ scanPot x.arity V d := by
  set N := 2 ^ x.arity
  set curI := d.regs rI
  set S := 2 ^ Module.finrank Bool V
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have h_cosB : cosetBase x.arity = 2 * N + 4 := rfl
  have hS_pos : 1 ≤ S := Nat.one_le_two_pow
  have h2S_le : 2 * S ≤ N := two_mul_two_pow_finrank_le_of_notMem V hmemV
  have hxor_lt : curI ^^^ v0 < N := xor_lt_two_pow hi_lt hInv.v0_lt
  have hf_del : Fits w (curI ^^^ v0) := affine_addr_fits hw (by omega)
  have hf_dst : Fits w (cosetBase x.arity + S) := affine_addr_fits hw (by omega)
  have hf_i1 : Fits w (curI + 1) := affine_addr_fits hw (by omega)
  have hf0 : Fits w 0 := fits_zero w
  have hpot_d : scanPot x.arity V d = 10 * (N - curI) + 24 * (N - S) := by
    simp only [scanPot, show d.regs rOk ≠ 0 by omega, ↓reduceIte, N, S, curI]
  let y6 := ((d.set rDelta (curI ^^^ v0)).set rDst (cosetBase x.arity + S)).set rK 0
  have hInv6 : CosetInv x v0 V y6 :=
    ((hInv.set_scratch (by decide) _).set_scratch (by decide) _).set_scratch (by decide) _
  obtain ⟨y7, t7, he7, hy7b, hy7I, hy7V0, hy7Sz, hy7Dim, hy7Ok, hy7Tab, hfail, hsucc⟩ :=
    exec_doubleLoop x hw hi_lt hval1 hmemV hInv6 (by wram_simp [y6, hok])
      (by wram_simp [y6, curI]) (by wram_simp [y6]) (by wram_simp [y6, S]) (by wram_simp [y6])
  have htail_code : ∀ {y : Data 20} {t : ℕ},
      ExecWithin w (ram[ if rOk = rZero then [ rI ← rTwoN ] else [
        rSize ← rSize + rSize; rDim ← rDim + rOne; rI ← rI + rOne ] ]) y7 y t →
      ExecWithin w scanDoubleCode d y (3 + (t7 + t)) := fun het => by
    have h4 : ExecWithin w (.op (.bin .xor rDelta rI rV0)) d (d.set rDelta (curI ^^^ v0)) 1 := by
      wram_exec [hInv.rV0_eq]
    have h5 : ExecWithin w (.op (.bin .add rDst rCosetBase rSize)) (d.set rDelta (curI ^^^ v0))
        ((d.set rDelta (curI ^^^ v0)).set rDst (cosetBase x.arity + S)) 1 := by
      wram_exec [hInv.base.cosetB, hInv.rSize_eq]
    exact (h4.seq (h5.seq ((ExecWithin.const hf0).seq (he7.seq het)))).mono (by omega)
  by_cases hok7 : y7.regs rOk = 0
  · obtain ⟨ht7, hnot_aff⟩ := hfail hok7
    have hbr : ∃ y8, ExecWithin w (ram[ if rOk = rZero then [ rI ← rTwoN ] else [
        rSize ← rSize + rSize; rDim ← rDim + rOne; rI ← rI + rOne ] ]) y7 y8 3 ∧
        y8 = y7.set rI N := by
      wram_exec [hok7, hy7b.zero, hy7b.twoN]
      rfl
    obtain ⟨y8, he8, rfl⟩ := hbr
    refine ⟨V, y7.set rI N, 3 + (t7 + 3), htail_code he8,
      { base := hy7b.st (Or.inr (by decide)) _, v0_lt := hInv.v0_lt
        rV0_eq := by wram_simp [hy7V0], rDim_eq := by wram_simp [hy7Dim]
        rSize_eq := by wram_simp [hy7Sz, S], rI_le := by wram_simp [N, le_rfl]
        rOk_le := by wram_simp [hok7], ok0_exit := fun _ => by wram_simp [N]
        not_aff := fun _ => hnot_aff, table_eq := hy7Tab
        ok_coset_lt := fun h1 => by wram_simp [hok7] at h1
        ok_coset_mem := fun h1 => by wram_simp [hok7] at h1
        ok_coset_inj := fun h1 => by wram_simp [hok7] at h1
        ok_coset_true := fun h1 => by wram_simp [hok7] at h1
        ok_mark := fun h1 => by wram_simp [hok7] at h1
        ok_covered := fun h1 => by wram_simp [hok7] at h1 }, ?_⟩
    rw [hpot_d]
    simp only [scanPot]
    wram_simp [hok7]
    omega
  · have hok7' : y7.regs rOk = 1 := by omega
    obtain ⟨ht7, hclt, hcmem, hcinj, hctrue, hmk⟩ := hsucc hok7'
    let V' := V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}
    have hdim' : Module.finrank Bool V' = Module.finrank Bool V + 1 :=
      finrank_sup_span_singleton_of_notMem V hmemV
    have h2S_eq : 2 ^ Module.finrank Bool V' = 2 * S := by rw [hdim', pow_succ, mul_comm]
    have hf_2S : Fits w (S + S) := affine_addr_fits hw (by omega)
    have hf_dim1 : Fits w (Module.finrank Bool V + 1) :=
      affine_addr_fits hw (le_trans (hdim' ▸ finrank_le_arity_bool V')
        (Nat.lt_two_pow_self.le.trans (by omega)))
    let y10 := ((y7.set rSize (S + S)).set rDim (Module.finrank Bool V + 1)).set rI (curI + 1)
    have hbr : ∃ y, ExecWithin w (ram[ if rOk = rZero then [ rI ← rTwoN ] else [
        rSize ← rSize + rSize; rDim ← rDim + rOne; rI ← rI + rOne ] ]) y7 y 5 ∧ y = y10 := by
      wram_exec [hok7', hy7b.zero, hy7b.one, hy7Sz, hy7Dim, hy7I]
      rfl
    obtain ⟨y, he10, rfl⟩ := hbr
    refine ⟨V', y10, 3 + (t7 + 5), htail_code he10,
      { base := ((hy7b.st (Or.inr (by decide)) _).st (Or.inr (by decide)) _).st
          (Or.inr (by decide)) _
        v0_lt := hInv.v0_lt, rV0_eq := by wram_simp [y10, hy7V0]
        rDim_eq := by wram_simp [y10, hdim'], rSize_eq := by wram_simp [y10]; omega
        rI_le := by wram_simp [y10]; omega, rOk_le := by wram_simp [y10, hok7']
        ok0_exit := fun h0 => by wram_simp [y10, hok7'] at h0
        not_aff := fun h0 => by wram_simp [y10, hok7'] at h0
        table_eq := hy7Tab
        ok_coset_lt := fun _ k hk => hclt k (h2S_eq ▸ hk)
        ok_coset_mem := fun _ k hk => hcmem k (h2S_eq ▸ hk)
        ok_coset_inj := fun _ k₁ hk₁ k₂ hk₂ => hcinj k₁ (h2S_eq ▸ hk₁) k₂ (h2S_eq ▸ hk₂)
        ok_coset_true := fun _ k hk => hctrue k (h2S_eq ▸ hk)
        ok_mark := fun _ => hmk
        ok_covered := fun _ j hj hjN hjt => by
          wram_simp [y10] at hj
          rw [mem_sup_span_singleton_bool]
          by_cases hji : j = curI
          · subst hji
            exact Or.inr (by rw [bitString_add_self]; exact V.zero_mem)
          · exact Or.inl (hInv.ok_covered hok j (by omega) hjN hjt) }, ?_⟩
    rw [hpot_d]
    simp only [scanPot, h2S_eq, N, S, y10]
    wram_simp [hok7']
    omega

/-- Execution of `scanBody` preserving `CosetInv` and paying via the linear potential
`10 * (N - i) + 24 * (N - size)`. -/
private theorem exec_scanBody (x : MCSP.Instance) {w v0 : ℕ}
    (hw : x.arity + 4 ≤ w) {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hcond : Cond.Holds (.lt rI rTwoN) d) (hok : d.regs rOk = 1) :
    ∃ V' y t, ExecWithin w scanBody d y t ∧ CosetInv x v0 V' y ∧
      t + 2 + scanPot x.arity V' y ≤ scanPot x.arity V d := by
  set N := 2 ^ x.arity
  set curI := d.regs rI
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have h_mkB : markBase x.arity = N + 4 := rfl
  have hi_lt : curI < N := by
    simp only [Cond.holds_lt, hInv.base.twoN] at hcond
    exact hcond
  have htab : d.mem (3 + curI) = (x.table ⟨curI, hi_lt⟩).toNat := hInv.table_eq curI hi_lt
  have hf_3i : Fits w (3 + curI) := affine_addr_fits hw (by omega)
  have hf_i1 : Fits w (curI + 1) := affine_addr_fits hw (by omega)
  have hf_mi : Fits w (markBase x.arity + curI) := affine_addr_fits hw (by omega)
  have hpot_d : scanPot x.arity V d = 10 * (N - curI) + 24 * (N - 2 ^ Module.finrank Bool V) := by
    simp only [scanPot, show d.regs rOk ≠ 0 by omega, ↓reduceIte, N, curI]
  have hpot_inc : ∀ z : Data 20, z.regs rOk = 1 → z.regs rI = curI + 1 →
      scanPot x.arity V z = 10 * (N - (curI + 1)) + 24 * (N - 2 ^ Module.finrank Bool V) :=
    fun z h1 h2 => by simp only [scanPot, h1, h2, Nat.one_ne_zero, ↓reduceIte, N]
  have hstepI : ∀ (z : Data 20), z.regs rI = curI → z.regs rOne = 1 →
      ExecWithin w (.op (.bin .add rI rI rOne)) z (z.set rI (curI + 1)) 1 := fun z hI hO => by
    wram_exec [hI, hO]
  have hload : ∀ (z : Data 20) (rA : Fin 20) (base : ℕ) (c : Code .standard 20) (y : Data 20)
      (t : ℕ), z.regs rA = base → z.regs rI = curI → Fits w (base + curI) → z.mem = d.mem →
      ExecWithin w c ((z.set rTmp1 (base + curI)).set rTmp2 (d.mem (base + curI))) y t →
      ExecWithin w (.seq (.op (.bin .add rTmp1 rA rI)) (.seq (.op (.load rTmp2 rTmp1)) c))
        z y (1 + (1 + t)) :=
    fun z rA base c y t hA hI hf hm htail =>
      (by wram_exec [hA, hI] : ExecWithin w (.op (.bin .add rTmp1 rA rI))
        z (z.set rTmp1 (base + curI)) 1).seq
        ((by wram_exec [hm] : ExecWithin (B := .standard) w (.op (.load rTmp2 rTmp1))
          (z.set rTmp1 (base + curI))
          ((z.set rTmp1 (base + curI)).set rTmp2 (d.mem (base + curI))) 1).seq htail)
  let y1 := (d.set rTmp1 (3 + curI)).set rTmp2 (d.mem (3 + curI))
  have hInv1 : CosetInv x v0 V y1 :=
    (hInv.set_scratch (by decide) _).set_scratch (by decide) _
  by_cases hval : x.table ⟨curI, hi_lt⟩ = false
  · have htab0 : d.mem (3 + curI) = 0 := by simpa [hval] using htab
    have hc1 : Cond.Holds (.eq rTmp2 rZero) y1 :=
      Cond.holds_eq.mpr (by wram_simp [y1, hInv.base.zero, htab0])
    have hI1 : y1.regs rI = curI := by wram_simp [y1, curI]
    have he2 := hstepI y1 hI1 (by wram_simp [y1, hInv.base.one])
    have hInv2 : CosetInv x v0 V (y1.set rI (curI + 1)) := by
      simpa only [hI1] using hInv1.advance_i (by wram_simp [y1, hok]) (hI1.symm ▸ hi_lt)
        fun ht => Bool.noConfusion
          ((congrArg x.table (Fin.ext hI1 :
            (⟨y1.regs rI, hI1.symm ▸ hi_lt⟩ : Fin (2 ^ x.arity)) =
              (⟨curI, hi_lt⟩ : Fin (2 ^ x.arity))) ▸ ht).symm.trans hval)
    refine ⟨V, y1.set rI (curI + 1), 4,
      (hload d rThree 3 _ _ _ hInv.base.three rfl hf_3i rfl
        (ExecWithin.branch_pos hc1 he2)).mono (by omega), hInv2, ?_⟩
    rw [hpot_d, hpot_inc _ (by wram_simp [y1, hok]) (by wram_simp)]
    omega
  · have hval1 : x.table ⟨curI, hi_lt⟩ = true := by cases h : x.table ⟨curI, hi_lt⟩ <;> simp_all
    have htab1 : d.mem (3 + curI) = 1 := by simpa [hval1] using htab
    have hc1 : ¬Cond.Holds (.eq rTmp2 rZero) y1 :=
      fun h => by wram_simp [Cond.holds_eq, y1, hInv.base.zero, htab1] at h
    let y3 := (y1.set rTmp1 (markBase x.arity + curI)).set rTmp2 (d.mem (markBase x.arity + curI))
    have hInv3 : CosetInv x v0 V y3 :=
      (hInv1.set_scratch (by decide) _).set_scratch (by decide) _
    have hI3 : y3.regs rI = curI := by wram_simp [y3, y1, curI]
    by_cases hmemV : decodeBit x.arity curI + decodeBit x.arity v0 ∈ V
    · have hmk1 : d.mem (markBase x.arity + curI) = 1 := (hInv.ok_mark hok curI hi_lt).2.mpr hmemV
      have hc2 : Cond.Holds (.eq rTmp2 rOne) y3 :=
        Cond.holds_eq.mpr (by wram_simp [y3, y1, hInv.base.one, hmk1])
      have he4 := hstepI y3 hI3 (by wram_simp [y3, y1, hInv.base.one])
      have hInv4 : CosetInv x v0 V (y3.set rI (curI + 1)) := by
        simpa only [hI3] using hInv3.advance_i (by wram_simp [y3, y1, hok]) (hI3.symm ▸ hi_lt)
          (fun _ => by simpa only [hI3] using hmemV)
      have hneg1 := ExecWithin.branch_neg (pos := .op (.bin .add rI rI rOne)) hc1
        (hload y1 rMarkBase (markBase x.arity) _ _ _ (by wram_simp [y1, hInv.base.markB])
          (by wram_simp [y1, curI]) hf_mi rfl
          (ExecWithin.branch_pos (neg := scanDoubleCode) hc2 he4))
      refine ⟨V, y3.set rI (curI + 1), 8,
        (hload d rThree 3 _ _ _ hInv.base.three rfl hf_3i rfl hneg1).mono (by omega), hInv4, ?_⟩
      rw [hpot_d, hpot_inc _ (by wram_simp [y3, y1, hok]) (by wram_simp)]
      omega
    · have hmk0 : d.mem (markBase x.arity + curI) = 0 := by
        have hm := hInv.ok_mark hok curI hi_lt
        have hne1 : d.mem (markBase x.arity + curI) ≠ 1 := fun h => hmemV (hm.2.mp h)
        omega
      have hc2 : ¬Cond.Holds (.eq rTmp2 rOne) y3 :=
        fun h => by wram_simp [Cond.holds_eq, y3, y1, hInv.base.one, hmk0] at h
      have hpot3 : scanPot x.arity V y3 = scanPot x.arity V d := by
        simp only [scanPot]
        wram_simp [y3, y1, curI]
      obtain ⟨V', y, t, heC, hInv', hpay⟩ :=
        exec_scanDoubleCode x hw hInv3 (by wram_simp [y3, y1, hok])
          (hI3.symm ▸ hi_lt) (by simpa only [hI3] using hval1) (by simpa only [hI3] using hmemV)
      have hneg1 := ExecWithin.branch_neg (pos := .op (.bin .add rI rI rOne)) hc1
        (hload y1 rMarkBase (markBase x.arity) _ _ _ (by wram_simp [y1, hInv.base.markB])
          (by wram_simp [y1, curI]) hf_mi rfl
          (ExecWithin.branch_neg (pos := .op (.bin .add rI rI rOne)) hc2 heC))
      refine ⟨V', y, t + 8,
        (hload d rThree 3 _ _ _ hInv.base.three rfl hf_3i rfl hneg1).mono (by omega), hInv', ?_⟩
      rw [hpot3] at hpay
      omega

private def FindFirstInv (x : MCSP.Instance) (i0 : ℕ) (st : ℕ × Bool) (d : Data 20) : Prop :=
  AffineBase x d ∧
  (st.2 = false → st.1 ≤ i0 ∧ d.regs rI = st.1 ∧ d.regs rSize = 0 ∧
    d.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) ∧
  (st.2 = true → ∃ _ : i0 < 2 ^ x.arity,
    d.regs rI = 2 ^ x.arity ∧ d.regs rSize = 1 ∧ d.regs rV0 = i0 ∧
    d.regs rDim = 0 ∧ d.regs rOk = 1 ∧ d.regs rDst = i0 + 1 ∧
    CosetInv x i0 ⊥ (d.set rI (i0 + 1)))

private theorem cosetInv_singleton (x : MCSP.Instance) {i0 : ℕ}
    (hi0_lt : i0 < 2 ^ x.arity) (htr : x.table ⟨i0, hi0_lt⟩ = true)
    (hi0_before : ∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false)
    {y : Data 20} (hyb : AffineBase x y) (h2 : y.regs rSize = 1) (h3 : y.regs rV0 = i0)
    (h4 : y.regs rDim = 0) (h5 : y.regs rOk = 1)
    (h7 : y.mem = Function.update
      (Function.update (Data.init (encodeMCSPWords x) : Data 20).mem
        (cosetBase x.arity) i0) (markBase x.arity + i0) 1) :
    CosetInv x i0 ⊥ (y.set rI (i0 + 1)) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h_mkB : markBase x.arity = 2 ^ x.arity + 4 := rfl
  have h_cosB : cosetBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  exact
    { base := hyb.st (Or.inr (by decide)) _, v0_lt := hi0_lt
      rV0_eq := by wram_simp [h3]
      rDim_eq := by wram_simp [h4, finrank_bot]
      rSize_eq := by wram_simp [h2, finrank_bot, pow_zero]
      rI_le := by wram_simp; omega
      rOk_le := by wram_simp [h5]
      ok0_exit := fun h0 => by wram_simp [h5] at h0
      not_aff := fun h0 => by wram_simp [h5] at h0
      table_eq := fun j hj => by
        simp only [Data.set_mem, h7]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact init_mem_table x hj
      ok_coset_lt := fun _ k hk => by
        simp only [finrank_bot, pow_zero] at hk
        obtain rfl : k = 0 := by omega
        simp only [Data.set_mem, h7, Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_self]
        exact hi0_lt
      ok_coset_mem := fun _ k hk => by
        simp only [finrank_bot, pow_zero] at hk
        obtain rfl : k = 0 := by omega
        simp only [Data.set_mem, h7, Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_self, bitString_add_self]
        exact Submodule.zero_mem _
      ok_coset_inj := fun _ k₁ hk₁ k₂ hk₂ _ => by
        simp only [finrank_bot, pow_zero] at hk₁ hk₂
        omega
      ok_coset_true := fun _ k hk => by
        simp only [finrank_bot, pow_zero] at hk
        obtain rfl : k = 0 := by omega
        simp only [Data.set_mem, h7, Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_self, function_decodeBit x hi0_lt]
        exact htr
      ok_mark := fun _ u hu => by
        simp only [Data.set_mem, h7]
        by_cases hui : u = i0
        · subst hui
          rw [Function.update_self, bitString_add_self]
          exact ⟨le_rfl, ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            init_mem_of_ge x (by omega)]
          refine ⟨Nat.zero_le 1, ⟨fun h => by omega, fun hmem => ?_⟩⟩
          rw [Submodule.mem_bot] at hmem
          have hdec : decodeBit x.arity u = decodeBit x.arity i0 := by
            have := congrArg (· + decodeBit x.arity i0) hmem
            simpa only [add_assoc, bitString_add_self, add_zero, zero_add] using this
          exact False.elim (hui (decodeBit_injective hu hi0_lt hdec))
      ok_covered := fun _ j hj hjN hjt => by
        wram_simp at hj
        by_cases hji : j = i0
        · subst hji
          rw [bitString_add_self]
          exact Submodule.zero_mem _
        · have hfalse := hi0_before j (by omega) hjN
          rw [hfalse] at hjt
          exact Bool.noConfusion hjt }

private theorem exec_findFirstLoop (x : MCSP.Instance) {w i0 : ℕ} (hw : x.arity + 4 ≤ w)
    (hi0_before : ∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false)
    (hi0_at : ∀ hi0 : i0 < 2 ^ x.arity, x.table ⟨i0, hi0⟩ = true)
    {d1 : Data 20} (hb1 : AffineBase x d1) (hd1I : d1.regs rI = 0) (hd1Sz : d1.regs rSize = 0)
    (hd1Mem : d1.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    ∃ st' d2, ExecWithin w (.loop (.lt rI rTwoN) findFirstBody) d1 d2 (6 * i0 + 17) ∧
      FindFirstInv x i0 st' d2 ∧ ¬Cond.Holds (.lt rI rTwoN) d2 := by
  let μ : ℕ × Bool → ℕ := fun st => if st.2 then 0 else 6 * (i0 - st.1) + 15
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h_mkB : markBase x.arity = 2 ^ x.arity + 4 := rfl
  have hloop : ∃ st' d2, ExecWithin w (.loop (.lt rI rTwoN) findFirstBody) d1 d2
      (μ (0, false) + 2) ∧ FindFirstInv x i0 st' d2 ∧ ¬Cond.Holds (.lt rI rTwoN) d2 := by
    apply ExecWithin.loop_potential_state (FindFirstInv x i0) μ
    · intro ⟨i, found⟩ d ⟨hdb, hnf, hf⟩ hcond
      cases found
      · obtain ⟨hi_le, hdI, hdSz, hdMem⟩ := hnf rfl
        have hi_lt : i < 2 ^ x.arity := by
          simp only [Cond.holds_lt, hdI, hdb.twoN] at hcond
          exact hcond
        have hf_3i : Fits w (3 + i) := affine_addr_fits hw (by omega)
        have hf_i1 : Fits w (i + 1) := affine_addr_fits hw (by omega)
        have hf_mi : Fits w (markBase x.arity + i) := affine_addr_fits hw (by omega)
        have htab : d.mem (3 + i) = (x.table ⟨i, hi_lt⟩).toNat := by
          rw [hdMem]
          exact init_mem_table x hi_lt
        by_cases hi_eq : i = i0
        · subst i
          have htr := hi0_at hi_lt
          have htab1 : d.mem (3 + i0) = 1 := by
            rw [htab, htr]
            rfl
          have hstep : ∃ y, ExecWithin w findFirstBody d y 13 ∧ FindFirstInv x i0 (i0, true) y := by
            refine (WP.mono' (Q := fun y t => t ≤ 13 ∧
                y.regs rI = 2 ^ x.arity ∧ y.regs rSize = 1 ∧ y.regs rV0 = i0 ∧
                y.regs rDim = 0 ∧ y.regs rOk = 1 ∧ y.regs rDst = i0 + 1 ∧
                y.mem = Function.update
                  (Function.update (Data.init (encodeMCSPWords x) : Data 20).mem
                    (cosetBase x.arity) i0) (markBase x.arity + i0) 1) ?_
              (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7⟩ => by
                have hyb := AffineBase.of_preserves hdb he (fun _ => preserves_base_findFirstBody)
                exact ⟨ht, hyb, fun h => Bool.noConfusion h, fun _ =>
                  ⟨hi_lt, h1, h2, h3, h4, h5, h6,
                    cosetInv_singleton x hi_lt htr hi0_before hyb h2 h3 h4 h5
                      h7⟩⟩)).exists_execWithin
            wram_exec [findFirstBody, hdb.three, hdb.zero, hdb.one, hdb.cosetB, hdb.markB,
              hdb.twoN, hdI, htab1]
            exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
              by wram_simp, by simp only [Data.set_mem, Data.write_mem, hdMem]⟩
          obtain ⟨y, he, hIy⟩ := hstep
          exact ⟨(i0, true), y, 13, he, hIy, by dsimp only [μ]; simp⟩
        · have htab0 : d.mem (3 + i) = 0 := by
            rw [htab, hi0_before i (by omega) hi_lt]
            rfl
          have hstep : ∃ y, ExecWithin w findFirstBody d y 4 ∧
              FindFirstInv x i0 (i + 1, false) y := by
            refine (WP.mono' (Q := fun y t => t ≤ 4 ∧
                y.regs rI = i + 1 ∧ y.regs rSize = 0 ∧
                y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) ?_
              (fun y t he ⟨ht, h1, h2, h3⟩ =>
                ⟨ht, AffineBase.of_preserves hdb he (fun _ => preserves_base_findFirstBody),
                  fun _ => ⟨by omega, h1, h2, h3⟩, fun h => Bool.noConfusion h⟩)).exists_execWithin
            wram_exec [findFirstBody, hdb.three, hdb.zero, hdb.one, hdI, htab0]
            exact ⟨by wram_simp, by wram_simp [hdSz], by simp only [Data.set_mem, hdMem]⟩
          obtain ⟨y, he, hIy⟩ := hstep
          refine ⟨(i + 1, false), y, 4, he, hIy, ?_⟩
          dsimp only [μ]
          simp
          omega
      · obtain ⟨_, hdI, _⟩ := hf rfl
        simp only [Cond.holds_lt, hdI, hdb.twoN] at hcond
        omega
    · exact ⟨hb1, fun _ => ⟨Nat.zero_le i0, hd1I, hd1Sz, hd1Mem⟩, fun h => Bool.noConfusion h⟩
  simpa only [μ, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hloop

/-- Complete execution proof for `affineSubspaceCosetCode` (`≤ 36 * 2 ^ n + 63`). -/
private theorem exec_mainCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w mainCode (.init (encodeMCSPWords x)) y (36 * 2 ^ x.arity + 63) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ AffineSubspaceMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  obtain ⟨d1, he_setup, hb1, hd1I, hd1Sz, hd1Mem⟩ := exec_setupCode x hw
  obtain ⟨i0, hi0_le, hi0_before, hi0_at⟩ : ∃ i0 ≤ N,
      (∀ j, j < i0 → ∀ hjN : j < N, x.table ⟨j, hjN⟩ = false) ∧
      (∀ hi0 : i0 < N, x.table ⟨i0, hi0⟩ = true) :=
    let S := Finset.univ.filter fun j : Fin N => x.table j = true
    if hne : S.Nonempty then
      ⟨(S.min' hne).val, (S.min' hne).isLt.le, fun j hj hjN => Bool.eq_false_iff.mpr fun htr =>
          Nat.not_le.mpr hj
            (Finset.min'_le S ⟨j, hjN⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)),
        fun _ => (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
    else
      ⟨N, le_rfl, fun j _ hjN => Bool.eq_false_iff.mpr fun htr =>
        hne ⟨⟨j, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩⟩, fun h => by omega⟩
  obtain ⟨⟨iEnd, found⟩, d2, he_find, ⟨hb2, hnf2, hf2⟩, hexit_find⟩ :=
    exec_findFirstLoop x hw hi0_before hi0_at hb1 hd1I hd1Sz hd1Mem
  cases found
  · obtain ⟨hi_le, hd2I, hd2Sz, _⟩ := hnf2 rfl
    have hiEnd_eq : iEnd = N := by
      simp only [Cond.holds_lt, hd2I, hb2.twoN] at hexit_find
      omega
    have hnot_aff : x ∉ AffineSubspaceMCSP :=
      not_mem_affineSubspaceMCSP_of_empty x fun j hj => hi0_before j (by omega) hj
    have hc_sz : Cond.Holds (.eq rSize rZero) d2 := by simp only [Cond.holds_eq, hd2Sz, hb2.zero]
    exact ⟨d2.set rOut 0, (he_setup.seq (he_find.seq (ExecWithin.branch_pos hc_sz
        (by wram_exec [hb2.zero] : ExecWithin (B := .standard) w (.op (.copy rOut rZero)) d2
          (d2.set rOut 0) 1)))).mono (by omega), by wram_simp, by wram_simp [hnot_aff]⟩
  · obtain ⟨hi0_lt, _, hd2Sz, _, _, hd2Ok, hd2Dst, hInv3⟩ := hf2 rfl
    let d3 := d2.set rI (i0 + 1)
    have hscan_loop : ∃ (st' : Submodule Bool (BitString x.arity) × ℕ) (d4 : Data 20),
        ExecWithin w (.loop (.lt rI rTwoN) scanBody) d3 d4
          (scanPot x.arity ⊥ d3 + 2) ∧
        (CosetInv x i0 st'.1 d4 ∧ scanPot x.arity st'.1 d4 = st'.2) ∧
        ¬Cond.Holds (.lt rI rTwoN) d4 := by
      apply ExecWithin.loop_potential_state (s := (⊥, scanPot x.arity ⊥ d3)) (x := d3)
        (fun st d => CosetInv x i0 st.1 d ∧ scanPot x.arity st.1 d = st.2) Prod.snd
      · intro ⟨V, p⟩ d ⟨hInv, hp⟩ hcond
        dsimp only at hp
        subst hp
        by_cases hok : d.regs rOk = 1
        · obtain ⟨V', y, t, he, hInv', hpay⟩ := exec_scanBody x hw hInv hcond hok
          exact ⟨(V', scanPot x.arity V' y), y, t, he, ⟨hInv', rfl⟩, hpay⟩
        · have hok_le := hInv.rOk_le
          have hI_eq : d.regs rI = N := hInv.ok0_exit (by omega)
          simp only [Cond.holds_lt, hI_eq, hInv.base.twoN] at hcond
          exact False.elim (Nat.lt_irrefl N hcond)
      · exact ⟨hInv3, rfl⟩
    obtain ⟨⟨Vfin, _⟩, d4, he_scan, ⟨hInv4, _⟩, hexit_scan⟩ := hscan_loop
    have hpot3 : scanPot x.arity ⊥ d3 = 10 * (N - (i0 + 1)) + 24 * (N - 1) := by
      simp only [scanPot, d3, finrank_bot, pow_zero, N]
      wram_simp [hd2Ok]
    have hn_leN : x.arity ≤ N := Nat.lt_two_pow_self.le
    have hcod_fits : Fits w (x.arity - Module.finrank Bool Vfin) := affine_addr_fits hw (by omega)
    have hok4_le := hInv4.rOk_le
    have hcar : d4.regs rOk = 1 → (x ∈ AffineSubspaceMCSP ↔
        x.arity - Module.finrank Bool Vfin ≤ x.threshold) := fun hok4' => by
      have hd4I_eq : d4.regs rI = N := by
        have := hInv4.rI_le
        simp only [Cond.holds_lt, hInv4.base.twoN] at hexit_scan
        omega
      refine affineSubspace_carrier_iff x (decodeBit x.arity i0) Vfin fun a => ?_
      set u := (BitString.equivFin x.arity a : ℕ)
      have hu_lt : u < N := (BitString.equivFin x.arity a).isLt
      rw [← decodeBit_equivFin a, function_decodeBit x hu_lt]
      refine ⟨fun ht => hInv4.ok_covered hok4' u (by omega) hu_lt ht, fun hmem => ?_⟩
      obtain ⟨k, hk, hkeq⟩ := coset_surj_of_inv hInv4 hok4' u hu_lt hmem
      have htrue := hInv4.ok_coset_true hok4' k hk
      rwa [hkeq, function_decodeBit x hu_lt] at htrue
    have hbranch : ∃ y, ExecWithin w (ram[
        rI ← rDst; while rI < rTwoN do [ ⟪scanBody⟫ ];
        if rOk = rZero then [ rOut ← rZero ] else [ rTmp1 ← rN - rDim;
          if rThr < rTmp1 then [ rOut ← rZero ] else [ rOut ← rOne ] ] ]) d2 y
          (1 + (scanPot x.arity ⊥ d3 + 2) + 8) ∧
        y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ AffineSubspaceMCSP) := by
      refine (WP.seq ?_).exists_execWithin
      wram_exec [hd2Dst]
      wram_call he_scan
      wram_exec [hInv4.base.zero, hInv4.base.one, hInv4.base.n, hInv4.rDim_eq, hInv4.base.thr]
      · exact ⟨by wram_simp, by wram_simp [hInv4.not_aff ‹_›]⟩
      · exact ⟨by wram_simp, by
          rw [hcar (by omega)]
          wram_simp
          exact ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · exact ⟨by wram_simp, by
          rw [hcar (by omega)]
          wram_simp
          exact ⟨fun _ => by omega, fun _ => trivial⟩⟩
    obtain ⟨y, he_br, hy_le, hy_iff⟩ := hbranch
    have hc_sz : ¬Cond.Holds (.eq rSize rZero) d2 := by
      rw [Cond.holds_eq, hd2Sz, hb2.zero]
      exact one_ne_zero
    exact ⟨y, (he_setup.seq (he_find.seq
      (ExecWithin.branch_neg (pos := .op (.copy rOut rZero)) hc_sz he_br))).mono (by omega),
      hy_le, hy_iff⟩

end AffineReg

/-! #### Section 3c: Fourier duality and `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot decider -/

/-- Unnormalized integer Walsh–Hadamard transform of `f : BooleanFunction n` at frequency `γ`. -/
private def wht {n : ℕ} (f : BooleanFunction n) (γ : BitString n) : ℤ :=
  ∑ a : BitString n,
    (f a).toNat * BitString.chi ℤ (Finset.univ.filter fun i : Fin n => γ i = true) a

private theorem dotProduct_eq_parityOn {n : ℕ} (δ γ : BitString n) :
    δ ⬝ᵥ γ = parityOn (Finset.univ.filter fun i : Fin n => γ i = true) δ := by
  rw [parityOn_eq_sum, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hγ : γ i
  · change δ i * (0 : Bool) = if false = true then δ i else 0
    simp
  · change δ i * (1 : Bool) = if true = true then δ i else 0
    simp

private theorem chi_real_eq_one_iff_dotProduct {n : ℕ} (δ γ : BitString n) :
    BitString.chi ℝ (Finset.univ.filter fun i : Fin n => γ i = true) δ = 1 ↔ δ ⬝ᵥ γ = 0 := by
  rw [BitString.chi_eq_neg_one_pow_parityOn, ← dotProduct_eq_parityOn]
  cases δ ⬝ᵥ γ
  · simp [Bool.zero_eq_false]
  · simp only [Bool.toNat_true, pow_one, Bool.zero_eq_false, reduceCtorEq, iff_false]
    norm_num

private theorem fourierCoeff_toNat_eq_wht {n : ℕ} (f : BooleanFunction n) (γ : BitString n) :
    BitString.fourierCoeff (fun a => ((f a).toNat : ℝ))
      (Finset.univ.filter fun i : Fin n => γ i = true) = (wht f γ : ℝ) / 2 ^ n := by
  rw [BitString.fourierCoeff_eq_sum, Fintype.card_fin]
  congr 1
  unfold wht
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.cast_mul, Int.cast_natCast]
  congr 1
  simp only [BitString.chi, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Exact Fourier duality for translational periods: `invarianceSubspace f` is the `𝔽₂`-orthogonal
complement of the span of the Walsh support `{γ | wht f γ ≠ 0}`. -/
private theorem invarianceSubspace_eq_orthogonal_span_wht {n : ℕ} (f : BooleanFunction n) :
    invarianceSubspace f = BitString.orthogonal (Submodule.span Bool {γ | wht f γ ≠ 0}) := by
  ext δ
  rw [BitString.mem_orthogonal]
  let fR : BitString n → ℝ := fun a => ((f a).toNat : ℝ)
  have h1 : δ ∈ invarianceSubspace f ↔ ∀ γ : BitString n, wht f γ ≠ 0 → γ ⬝ᵥ δ = 0 := by
    have hfun : (∀ a : BitString n, f (a + δ) = f a) ↔ (fun a => fR (a + δ)) = fR := by
      rw [funext_iff]
      refine forall_congr' fun a => ?_
      dsimp only [fR]
      cases f (a + δ) <;> cases f a <;> norm_num
    change (∀ a : BitString n, f (a + δ) = f a) ↔ _
    rw [hfun, ← BitString.fourierCoeff_injective.eq_iff, funext_iff]
    constructor
    · intro hS γ hne
      have hEq := hS (Finset.univ.filter fun i : Fin n => γ i = true)
      rw [BitString.fourierCoeff_comp_add fR δ, fourierCoeff_toNat_eq_wht] at hEq
      have hr : ((wht f γ : ℝ) / 2 ^ n) ≠ 0 := by
        apply div_ne_zero
        · exact_mod_cast hne
        · positivity
      have hchi : BitString.chi ℝ (Finset.univ.filter fun i : Fin n => γ i = true) δ = 1 :=
        mul_right_cancel₀ hr (by simpa only [one_mul] using hEq)
      rw [dotProduct_comm]
      exact (chi_real_eq_one_iff_dotProduct δ γ).mp hchi
    · intro hγ S
      let γ : BitString n := fun i => decide (i ∈ S)
      have hS : S = Finset.univ.filter fun i : Fin n => γ i = true := by
        ext i; simp [γ]
      rw [hS, BitString.fourierCoeff_comp_add fR δ, fourierCoeff_toNat_eq_wht]
      by_cases h0 : wht f γ = 0
      · simp [h0]
      · have hdot : δ ⬝ᵥ γ = 0 := by rw [dotProduct_comm]; exact hγ γ h0
        rw [(chi_real_eq_one_iff_dotProduct δ γ).mpr hdot, one_mul]
  rw [h1]
  constructor
  · intro hall x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hall y hy
    | zero => exact zero_dotProduct δ
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [add_dotProduct, ih₁, ih₂, add_zero]
    | smul c y _ ih => rw [smul_dotProduct, ih, smul_zero]
  · intro hall γ hγ
    exact hall γ (Submodule.subset_span hγ)

private theorem linearJuntaDim_eq_finrank_wht {n : ℕ} (f : BooleanFunction n) :
    n - Module.finrank Bool (invarianceSubspace f) =
      Module.finrank Bool (Submodule.span Bool {γ | wht f γ ≠ 0}) := by
  let U : Submodule Bool (BitString n) := Submodule.span Bool {γ : BitString n | wht f γ ≠ 0}
  rw [invarianceSubspace_eq_orthogonal_span_wht]
  have h := BitString.finrank_orthogonal_add_finrank_bool U
  change Module.finrank Bool (BitString.orthogonal U) + Module.finrank Bool U =
    Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  change n - Module.finrank Bool (BitString.orthogonal U) = Module.finrank Bool U
  omega

/-- Stage-`s` partial Walsh–Hadamard transform value at index `u`. -/
private def whtStage {n : ℕ} (f : BooleanFunction n) (s u : ℕ) : ℤ :=
  ∑ a : BitString n,
    if ∀ i : Fin n, s ≤ i.val → a i = u.testBit i.val then
      (f a).toNat *
        BitString.chi ℤ (Finset.univ.filter fun i : Fin n => i.val < s ∧ u.testBit i.val = true) a
    else 0

private theorem whtStage_zero {n : ℕ} (f : BooleanFunction n) (u : ℕ) :
    whtStage f 0 u = (f (decodeBit n u)).toNat := by
  unfold whtStage
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < 0 ∧ u.testBit i.val = true) = ∅ := by
    ext i; simp
  simp only [hfilt, BitString.chi_empty, mul_one, Nat.zero_le, forall_true_left]
  have hcond : ∀ a : BitString n, (∀ i : Fin n, a i = u.testBit i.val) ↔ a = decodeBit n u :=
    fun a => ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp_rw [hcond]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem whtStage_arity {n : ℕ} (f : BooleanFunction n) (u : ℕ) :
    whtStage f n u = wht f (decodeBit n u) := by
  unfold whtStage wht decodeBit
  refine Finset.sum_congr rfl fun a _ => ?_
  have htr : ∀ i : Fin n, n ≤ i.val → a i = u.testBit i.val := fun i hi => by
    have := i.isLt; omega
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < n ∧ u.testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => u.testBit i.val = true) := by
    ext i; simp
  rw [hfilt, ite_eq_left_of_eq_true _ _ (eq_true htr)]

private theorem whtStage_succ_aux {n s p : ℕ} (hs : s < n) (hp : p.testBit s = false)
    (a : BitString n) :
    (Finset.univ.filter fun i : Fin n => i.val < s ∧ (p + 2 ^ s).testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true) ∧
    ((∀ i : Fin n, s + 1 ≤ i.val → a i = (p + 2 ^ s).testBit i.val) ↔
      (∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val)) ∧
    ((∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val) →
      ((∀ i : Fin n, s ≤ i.val → a i = p.testBit i.val) ↔ a ⟨s, hs⟩ = false) ∧
      ((∀ i : Fin n, s ≤ i.val → a i = (p + 2 ^ s).testBit i.val) ↔ a ⟨s, hs⟩ = true)) ∧
    (¬(∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val) →
      ¬(∀ i : Fin n, s ≤ i.val → a i = p.testBit i.val) ∧
      ¬(∀ i : Fin n, s ≤ i.val → a i = (p + 2 ^ s).testBit i.val)) := by
  let fs : Fin n := ⟨s, hs⟩
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < s ∧ (p + 2 ^ s).testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, testBit_add_two_pow_of_false hp]
    refine ⟨fun ⟨hlt, hb⟩ => ?_, fun ⟨hlt, hb⟩ => ?_⟩
    · simp only [show i.val ≠ s by omega, ↓reduceIte] at hb
      exact ⟨hlt, hb⟩
    · simp only [show i.val ≠ s by omega, ↓reduceIte]
      exact ⟨hlt, hb⟩
  have hhi_iff : (∀ i : Fin n, s + 1 ≤ i.val → a i = (p + 2 ^ s).testBit i.val) ↔
      (∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val) :=
    forall_congr' fun i => imp_congr_right fun hi => by
      rw [testBit_add_two_pow_of_false hp, ite_eq_right (by omega)]
  refine ⟨hfilt, hhi_iff, fun hhi => ⟨?_, ?_⟩,
    fun hnhi => ⟨fun h => hnhi fun i hi => h i (by omega),
    fun h => hnhi (hhi_iff.mp fun i hi => h i (by omega))⟩⟩
  · refine ⟨fun h => by simpa only [fs, hp] using h fs le_rfl, fun h i hi => ?_⟩
    by_cases his : i.val = s
    · rw [show i = fs from Fin.ext his, h]
      exact hp.symm
    · exact hhi i (by omega)
  · refine ⟨fun h => ?_, fun h i hi => ?_⟩
    · have h' := h fs le_rfl
      rw [testBit_add_two_pow_of_false hp] at h'
      simpa only [fs, ↓reduceIte] using h'
    · rw [testBit_add_two_pow_of_false hp]
      by_cases his : i.val = s
      · rw [show i = fs from Fin.ext his, h]
        simp [fs]
      · simp only [his, ↓reduceIte]
        exact hhi i (by omega)

private theorem whtStage_succ_false {n s p : ℕ} (f : BooleanFunction n)
    (hs : s < n) (hp : p.testBit s = false) :
    whtStage f (s + 1) p = whtStage f s p + whtStage f s (p + 2 ^ s) := by
  unfold whtStage
  have hfilt_p : (Finset.univ.filter fun i : Fin n => i.val < s + 1 ∧ p.testBit i.val = true) =
      (Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, hbit⟩ => ⟨by
      by_contra hge; rw [show i.val = s by omega, hp] at hbit; exact Bool.noConfusion hbit, hbit⟩,
      fun ⟨hlt, hbit⟩ => ⟨by omega, hbit⟩⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hfilt_q, _, hpos, hneg⟩ := whtStage_succ_aux hs hp a
  rw [hfilt_p, hfilt_q]
  by_cases hhi : ∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val
  · obtain ⟨hcp, hcq⟩ := hpos hhi
    rw [ite_eq_left_of_eq_true _ _ (eq_true hhi)]; simp only [hcp, hcq]; cases a ⟨s, hs⟩ <;> simp
  · obtain ⟨hnp, hnq⟩ := hneg hhi
    rw [ite_eq_right_of_eq_false _ _ (eq_false hhi), ite_eq_right_of_eq_false _ _ (eq_false hnp),
      ite_eq_right_of_eq_false _ _ (eq_false hnq), add_zero]

private theorem whtStage_succ_true {n s p : ℕ} (f : BooleanFunction n)
    (hs : s < n) (hp : p.testBit s = false) :
    whtStage f (s + 1) (p + 2 ^ s) = whtStage f s p - whtStage f s (p + 2 ^ s) := by
  unfold whtStage
  let fs : Fin n := ⟨s, hs⟩
  let Ss := Finset.univ.filter fun i : Fin n => i.val < s ∧ p.testBit i.val = true
  have hfs_not : fs ∉ Ss := by simp [Ss, fs]
  have hfilt_q1 : (Finset.univ.filter fun i : Fin n =>
      i.val < s + 1 ∧ (p + 2 ^ s).testBit i.val = true) = insert fs Ss := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Ss, fs,
      testBit_add_two_pow_of_false hp]
    constructor
    · rintro ⟨hlt, hbit⟩
      by_cases his : i.val = s
      · left; exact Fin.ext his
      · right; simp only [his, ↓reduceIte] at hbit; exact ⟨by omega, hbit⟩
    · rintro (rfl | ⟨hlt, hbit⟩)
      · simp
      · simp only [show i.val ≠ s by omega, ↓reduceIte]; exact ⟨by omega, hbit⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hfilt_q0, hhi_iff, hpos, hneg⟩ := whtStage_succ_aux hs hp a
  rw [hfilt_q1, hfilt_q0]
  have hchi_ins :
      BitString.chi ℤ (insert fs Ss) a = (-1) ^ (a fs).toNat * BitString.chi ℤ Ss a := by
    simp only [BitString.chi, Finset.prod_insert hfs_not]
  by_cases hhi : ∀ i : Fin n, s + 1 ≤ i.val → a i = p.testBit i.val
  · obtain ⟨hcp, hcq⟩ := hpos hhi
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hhi_iff.mpr hhi))]
    simp only [hcp, hcq, hchi_ins, Ss]; cases a fs <;> simp
  · obtain ⟨hnp, hnq⟩ := hneg hhi
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hhi (hhi_iff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false hnp),
      ite_eq_right_of_eq_false _ _ (eq_false hnq), sub_zero]

private theorem whtStage_bounds {n s u : ℕ} (f : BooleanFunction n) (hs : s ≤ n) :
    -(2 ^ s : ℤ) ≤ whtStage f s u ∧ whtStage f s u ≤ (2 ^ s : ℤ) := by
  induction s generalizing u with
  | zero =>
    rw [whtStage_zero]
    cases f (decodeBit n u) <;> norm_num
  | succ s ih =>
    have hs_lt : s < n := by omega
    by_cases hbit : u.testBit s = false
    · rw [whtStage_succ_false f hs_lt hbit]
      have h1 := ih (u := u) (by omega)
      have h2 := ih (u := u + 2 ^ s) (by omega)
      rw [pow_succ]; omega
    · have hbit_t : u.testBit s = true := by cases h : u.testBit s <;> simp_all
      let p := u - 2 ^ s
      have hp_false : p.testBit s = false := by
        have hlt : 2 ^ s ≤ u := by
          by_contra hgt
          have := Nat.testBit_lt_two_pow (show u < 2 ^ s by omega)
          rw [hbit_t] at this; exact Bool.noConfusion this
        have hdiv : u / 2 ^ s % 2 = 1 := by
          have := Nat.testBit_eq_decide_div_mod_eq (x := u) (i := s)
          rw [hbit_t] at this
          simpa using this
        have hp_div : p / 2 ^ s = u / 2 ^ s - 1 := by
          have hadd : u = p + 2 ^ s := by dsimp only [p]; omega
          have h1 := Nat.add_div_right p (Nat.two_pow_pos s)
          rw [hadd, h1, Nat.add_sub_cancel]
        rw [Nat.testBit_eq_decide_div_mod_eq, hp_div]
        set q := u / 2 ^ s
        change q % 2 = 1 at hdiv
        have : (q - 1) % 2 = 0 := by omega
        simp [this]
      have hu_eq : p + 2 ^ s = u := by
        have hlt : 2 ^ s ≤ u := by
          by_contra hgt
          have := Nat.testBit_lt_two_pow (show u < 2 ^ s by omega)
          rw [hbit_t] at this; exact Bool.noConfusion this
        dsimp only [p]; omega
      rw [← hu_eq, whtStage_succ_true f hs_lt hp_false]
      have h1 := ih (u := p) (by omega)
      have h2 := ih (u := p + 2 ^ s) (by omega)
      rw [pow_succ]; omega

/-- `p` has lowest set bit at position `j` inside `n`-bit vectors. -/
private def isLowestBit (n p j : ℕ) : Prop :=
  p < 2 ^ n ∧ p.testBit j = true ∧ ∀ k < j, p.testBit k = false

/-- Distinct lowest-bit pivots are linearly independent over `𝔽₂`, so their span has dimension
equal to the number of nonzero pivots. -/
private theorem finrank_span_pivots {n : ℕ} (piv : ℕ → ℕ)
    (hpiv : ∀ j < n, piv j ≠ 0 → isLowestBit n (piv j) j) :
    Module.finrank Bool
      (Submodule.span Bool {v : BitString n | ∃ j < n, piv j ≠ 0 ∧ v = decodeBit n (piv j)}) =
      ((Finset.range n).filter fun j => piv j ≠ 0).card := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun j => piv j.val ≠ 0
  have hcard_J : J.card = ((Finset.range n).filter fun j => piv j ≠ 0).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro j hj
      obtain ⟨hjr, hne⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, Finset.mem_range.mp hjr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  let g : J → (Fin n → ZMod 2) := fun j =>
    BitString.toZModSpace (Fin n) (decodeBit n (piv j.val.val))
  have hli : LinearIndependent (ZMod 2) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hcj
    let S : Finset J := Finset.univ.filter fun k => c k ≠ 0
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
    let j0 : J := S.min' hSne
    have hj0_mem : j0 ∈ S := Finset.min'_mem S hSne
    have hcj0 : c j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
    have hsum0 : (∑ k : J, c k • g k) j0.val = 0 := congrFun hc j0.val
    rw [Finset.sum_apply] at hsum0
    have hterm : ∀ k : J, k ≠ j0 → (c k • g k) j0.val = 0 := by
      intro k hk
      by_cases hck : c k = 0
      · simp [hck]
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
        have hle : j0 ≤ k := Finset.min'_le S k hkS
        have hlt : j0.val.val < k.val.val := by
          have hne : j0.val ≠ k.val := fun h => hk (Subtype.ext h.symm)
          exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        have hkpiv : piv k.val.val ≠ 0 := (Finset.mem_filter.mp k.property).2
        have hlow := (hpiv k.val.val k.val.isLt hkpiv).2.2 j0.val.val hlt
        simp only [Pi.smul_apply, smul_eq_mul, g, BitString.toZModSpace_apply, decodeBit, hlow]
        change c k * BitString.bitEquiv.symm 0 = 0
        rw [map_zero, mul_zero]
    rw [Finset.sum_eq_single j0 (fun k _ hk => hterm k hk) (fun h => absurd (Finset.mem_univ j0) h)]
      at hsum0
    have hj0piv : piv j0.val.val ≠ 0 := (Finset.mem_filter.mp j0.property).2
    have hbit1 := (hpiv j0.val.val j0.val.isLt hj0piv).2.1
    simp only [Pi.smul_apply, smul_eq_mul, g, BitString.toZModSpace_apply, decodeBit, hbit1]
      at hsum0
    change c j0 * BitString.bitEquiv.symm 1 = 0 at hsum0
    rw [map_one, mul_one] at hsum0
    exact hcj0 hsum0
  have hspan_eq : BitString.submoduleZModIso (Fin n)
      (Submodule.span Bool {v : BitString n | ∃ j < n, piv j ≠ 0 ∧ v = decodeBit n (piv j)}) =
      Submodule.span (ZMod 2) (Set.range g) := by
    rw [BitString.submoduleZModIso_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, g]
    constructor
    · rintro ⟨_, ⟨j, hjn, hne, rfl⟩, rfl⟩
      exact ⟨⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, rfl⟩
    · rintro ⟨⟨⟨j, hjn⟩, hjmem⟩, rfl⟩
      exact ⟨decodeBit n (piv j), ⟨j, hjn, (Finset.mem_filter.mp hjmem).2, rfl⟩, rfl⟩
  rw [← BitString.finrank_submoduleZModIso, hspan_eq, finrank_span_eq_card hli,
    Fintype.card_coe, hcard_J]

/-! #### Section 3d: Register bank and `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot Word-RAM decider -/

namespace FWHTReg

private abbrev rOut : Fin 20 := ⟨0, by omega⟩
private abbrev rZero : Fin 20 := ⟨1, by omega⟩
private abbrev rOne : Fin 20 := ⟨2, by omega⟩
private abbrev rThree : Fin 20 := ⟨3, by omega⟩
private abbrev rN : Fin 20 := ⟨4, by omega⟩
private abbrev rThr : Fin 20 := ⟨5, by omega⟩
private abbrev rTwoN : Fin 20 := ⟨6, by omega⟩
private abbrev rFwhtBase : Fin 20 := ⟨7, by omega⟩
private abbrev rPivBase : Fin 20 := ⟨8, by omega⟩
private abbrev rS : Fin 20 := ⟨9, by omega⟩
private abbrev rStep : Fin 20 := ⟨10, by omega⟩
private abbrev rStride : Fin 20 := ⟨11, by omega⟩
private abbrev rBase : Fin 20 := ⟨12, by omega⟩
private abbrev rP : Fin 20 := ⟨13, by omega⟩
private abbrev rQ : Fin 20 := ⟨14, by omega⟩
private abbrev rK : Fin 20 := ⟨15, by omega⟩
private abbrev rU : Fin 20 := ⟨16, by omega⟩
private abbrev rV : Fin 20 := ⟨17, by omega⟩
private abbrev rTmp1 : Fin 20 := ⟨18, by omega⟩
private abbrev rTmp2 : Fin 20 := ⟨19, by omega⟩

private def fwhtBase (n : ℕ) : ℕ := 2 ^ n + 4
private def pivBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4

private theorem fwht_fits_bound {n w v : ℕ} (hw : n + 6 ≤ w) (hv : v < 64 * 2 ^ n) :
    Fits w v := by
  have h1 : 64 * 2 ^ n = 2 ^ (n + 6) := by rw [pow_add]; norm_num; ring
  have h2 : 2 ^ (n + 6) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  rw [fits_iff]; omega

private theorem fwht_val_fits {n w v : ℕ} (hw : n + 6 ≤ w) (hv : v ≤ 5 * 2 ^ n + 4) :
    Fits w v := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact fwht_fits_bound hw (by omega)

/-- Constant base registers (`1..8`) preserved across all FWHT and pivot phases. -/
private structure FWHTBase (x : MCSP.Instance) (d : Data 20) : Prop where
  zero : d.regs rZero = 0
  one : d.regs rOne = 1
  three : d.regs rThree = 3
  n : d.regs rN = x.arity
  thr : d.regs rThr = x.threshold
  twoN : d.regs rTwoN = 2 ^ x.arity
  fwhtB : d.regs rFwhtBase = fwhtBase x.arity
  pivB : d.regs rPivBase = pivBase x.arity

private theorem FWHTBase.of_regs_eq {x : MCSP.Instance} {d y : Data 20} (hb : FWHTBase x d)
    (h : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → y.regs i = d.regs i) : FWHTBase x y where
  zero := (h rZero (by decide) (by decide)).trans hb.zero
  one := (h rOne (by decide) (by decide)).trans hb.one
  three := (h rThree (by decide) (by decide)).trans hb.three
  n := (h rN (by decide) (by decide)).trans hb.n
  thr := (h rThr (by decide) (by decide)).trans hb.thr
  twoN := (h rTwoN (by decide) (by decide)).trans hb.twoN
  fwhtB := (h rFwhtBase (by decide) (by decide)).trans hb.fwhtB
  pivB := (h rPivBase (by decide) (by decide)).trans hb.pivB

private theorem FWHTBase.st {x : MCSP.Instance} {d : Data 20} (hb : FWHTBase x d)
    {r : Fin 20} (hr : r.val = 0 ∨ 8 < r.val) (v : ℕ) : FWHTBase x (d.set r v) :=
  hb.of_regs_eq fun i h1 h2 => by
    have hne : i ≠ r := fun h => by subst h; omega
    wram_simp [hne]

private theorem FWHTBase.wr {x : MCSP.Instance} {d : Data 20} (hb : FWHTBase x d) (a v : ℕ) :
    FWHTBase x (d.write a v) :=
  hb.of_regs_eq fun _ _ _ => rfl

private theorem FWHTBase.of_preserves {x : MCSP.Instance} {w T : ℕ} {c : Code .standard 20}
    {d y : Data 20} (hb : FWHTBase x d) (he : ExecWithin w c d y T)
    (hpres : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → c.Preserves i) : FWHTBase x y :=
  hb.of_regs_eq fun i h1 h2 => he.regs_eq (hpres i h1 h2)

/-- Load parameters and array bases (`10` instructions). -/
private def setupCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3;
  rN ← *rOne;
  rTmp1 ← #2;
  rThr ← *rTmp1;
  rTwoN ← rOne <<< rN;
  rTmp1 ← #4;
  rFwhtBase ← rTwoN + rTmp1;
  rPivBase ← rFwhtBase + rTwoN ]

/-- Copy truth table into `fwht[0 .. N - 1]` with offset `+ 2 ^ n`. -/
private def initFwhtBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rK;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rTwoN;
  rTmp1 ← rFwhtBase + rK;
  *rTmp1 ← rTmp2;
  rK ← rK + rOne ]

private def initFwhtCode : Code .standard 20 := ram[
  rK ← #0;
  while rK < rTwoN do [ ⟪initFwhtBody⟫ ] ]

/-- Single offset-unsigned FWHT butterfly (`11` instructions). -/
private def butterflyBody : Code .standard 20 := ram[
  rU ← *rP;
  rV ← *rQ;
  rTmp1 ← rU + rV;
  rTmp1 ← rTmp1 - rTwoN;
  *rP ← rTmp1;
  rTmp1 ← rU + rTwoN;
  rTmp1 ← rTmp1 - rV;
  *rQ ← rTmp1;
  rP ← rP + rOne;
  rQ ← rQ + rOne;
  rK ← rK + rOne ]

/-- Single FWHT block of `rStep` butterflies at offset `rBase`. -/
private def blockBody : Code .standard 20 := ram[
  rP ← rFwhtBase + rBase;
  rQ ← rP + rStep;
  rK ← #0;
  while rK < rStep do [ ⟪butterflyBody⟫ ];
  rBase ← rBase + rStride ]

/-- Single FWHT stage `s = rS` (`rStep = 2 ^ s`). -/
private def stageBody : Code .standard 20 := ram[
  rStride ← rStep + rStep;
  rBase ← #0;
  while rBase < rTwoN do [ ⟪blockBody⟫ ];
  rStep ← rStride;
  rS ← rS + rOne ]

/-- Complete `n`-stage in-place offset-unsigned FWHT. -/
private def fwhtCode : Code .standard 20 := ram[
  rS ← #0;
  rStep ← #1;
  while rS < rN do [ ⟪stageBody⟫ ] ]

/-- Single lowest-bit `𝔽₂` pivot reduction / insertion step at bit `j = rBase` (`rP = 2 ^ j`). -/
private def pivotInnerBody : Code .standard 20 := ram[
  rTmp1 ← rStride &&& rP;
  if rTmp1 = rZero then [
    rBase ← rBase + rOne;
    rP ← rP + rP
  ] else [
    rTmp1 ← rPivBase + rBase;
    rTmp2 ← *rTmp1;
    if rTmp2 = rZero then [
      *rTmp1 ← rStride;
      rStep ← rStep + rOne;
      rBase ← rN
    ] else [
      rStride ← rStride ^^^ rTmp2;
      rBase ← rBase + rOne;
      rP ← rP + rP
    ]
  ] ]

/-- Outer pivot-elimination step for frequency `γ = rS` (`rStep = rank`). -/
private def pivotOuterBody : Code .standard 20 := ram[
  rTmp1 ← rFwhtBase + rS;
  rTmp2 ← *rTmp1;
  if rTmp2 = rTwoN then [
    rS ← rS + rOne
  ] else [
    rStride ← rS;
    rBase ← #0;
    rP ← #1;
    while rBase < rN do [ ⟪pivotInnerBody⟫ ];
    rS ← rS + rOne
  ] ]

/-- Phase 3: compute `𝔽₂` rank of Walsh support and compare against `threshold`. -/
private def pivotCode : Code .standard 20 := ram[
  rS ← #0;
  rStep ← #0;
  while rS < rTwoN do [ ⟪pivotOuterBody⟫ ];
  if rThr < rStep then [ rOut ← rZero ] else [ rOut ← rOne ] ]

/-- Complete `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot Word-RAM decider for `LinearJuntaDimMCSP`. -/
private def mainCode : Code .standard 20 := ram[
  ⟪setupCode⟫;
  ⟪initFwhtCode⟫;
  ⟪fwhtCode⟫;
  ⟪pivotCode⟫ ]

private theorem preserves_base_initFwhtBody {i : Fin 20} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 8) :
    initFwhtBody.Preserves i := by
  simp only [initFwhtBody, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, rTmp1, rTmp2, rK, Fin.ext_iff]
  omega

private theorem exec_setupCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 10 ∧
      FWHTBase x y ∧ y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hff, hfp⟩ :=
    setup_fits_common (n := x.arity) (by omega : x.arity + 4 ≤ w)
  have hsh : 1 <<< x.arity = 2 ^ x.arity := by rw [Nat.shiftLeft_eq, one_mul]
  have hmem1 : (Data.init (encodeMCSPWords x) : Data 20).mem 1 = x.arity := init_mem_one x
  have hmem2 : (Data.init (encodeMCSPWords x) : Data 20).mem 2 = x.threshold := init_mem_two x
  wram_exec [setupCode, hmem1, hmem2, hsh]
  refine ⟨?_, rfl⟩
  exact
    { zero := by wram_simp, one := by wram_simp, three := by wram_simp
      n := by wram_simp, thr := by wram_simp, twoN := by wram_simp
      fwhtB := by wram_simp [fwhtBase]
      pivB := by wram_simp [pivBase]; omega }

private theorem exec_initFwhtCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hmem : d0.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    ∃ y, ExecWithin w initFwhtCode d0 y (8 * 2 ^ x.arity + 3) ∧
      FWHTBase x y ∧
      (∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
        whtStage x.function 0 u + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  let N := 2 ^ x.arity
  have hf0 : Fits w 0 := fits_zero w
  let I : ℕ → Data 20 → Prop := fun k d =>
    k ≤ N ∧ FWHTBase x d ∧ d.regs rK = k ∧
    (∀ u < k, (d.mem (fwhtBase x.arity + u) : ℤ) = whtStage x.function 0 u + (N : ℤ)) ∧
    (∀ a, ¬(fwhtBase x.arity ≤ a ∧ a < fwhtBase x.arity + k) →
      d.mem a = (Data.init (encodeMCSPWords x) : Data 20).mem a)
  unfold initFwhtCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.fwhtB, hb.pivB]
  refine WP.name fun d1 hd1 => ?_
  have hd1_rK : d1.regs rK = 0 := by subst hd1; wram_simp
  have hd1_I : I 0 d1 := by
    subst hd1
    refine ⟨Nat.zero_le N, ?_, by wram_simp, fun _ h => by omega,
      fun a _ => by simp [Data.set_mem, hmem]⟩
    repeat (first | exact hb | apply FWHTBase.st _ (by decide))
  have hloop : ∃ z, ExecWithin w (.loop (.lt rK rTwoN) initFwhtBody) d1 z
      ((N - 0) * (6 + 2) + 2) ∧ I N z ∧ z.regs rK = N := by
    rw [← hd1_rK]
    apply ExecWithin.loop_count (index := rK) (limit := rTwoN) (N := N) (T := 6) I
    · intro y hy; exact hy.2.1.twoN
    · intro y hy hlt
      obtain ⟨hkle, hyb, hyK, hyFw, hyFr⟩ := hy
      set k := y.regs rK
      have hk_lt : k < N := hlt
      have htab : y.mem (3 + y.regs rK) = (x.table ⟨k, hk_lt⟩).toNat := by
        rw [hyFr (3 + y.regs rK) (by dsimp only [fwhtBase]; omega)]
        exact init_mem_table x hk_lt
      have hf_3k : Fits w (3 + k) := fwht_val_fits hw (by omega)
      have hf_val : Fits w ((x.table ⟨k, hk_lt⟩).toNat + N) := by
        have : (x.table ⟨k, hk_lt⟩).toNat ≤ 1 := by cases x.table ⟨k, hk_lt⟩ <;> decide
        exact fwht_val_fits hw (by omega)
      have hf_fw : Fits w (fwhtBase x.arity + k) :=
        fwht_val_fits hw (by dsimp only [fwhtBase]; omega)
      have hf_k1 : Fits w (k + 1) := fwht_val_fits hw (by omega)
      refine (WP.mono' (Q := fun z t => t ≤ 6 ∧ z.regs rK = k + 1 ∧
          (∀ u < k + 1, (z.mem (fwhtBase x.arity + u) : ℤ) = whtStage x.function 0 u + (N : ℤ)) ∧
          (∀ a, ¬(fwhtBase x.arity ≤ a ∧ a < fwhtBase x.arity + (k + 1)) →
            z.mem a = (Data.init (encodeMCSPWords x) : Data 20).mem a)) ?_
        (fun z t he ⟨ht, hK, hFw, hFr⟩ =>
          ⟨ht, ⟨by omega, FWHTBase.of_preserves hyb he (fun _ => preserves_base_initFwhtBody),
            hK, hFw, hFr⟩, hK⟩)).exists_execWithin
      wram_exec [initFwhtBody, hyb.three, hyb.twoN, hyb.fwhtB, hyb.one, hyK, htab]
      refine ⟨by wram_simp; rfl, ?_, ?_⟩
      · intro u hu
        simp only [Data.set_mem, Data.write_mem]
        by_cases huk : u = k
        · subst huk
          rw [Function.update_self, whtStage_zero, function_decodeBit x hk_lt]
          push_cast; rfl
        · rw [Function.update_of_ne (by change fwhtBase x.arity + u ≠ fwhtBase x.arity + k; omega)]
          exact hyFw u (by omega)
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by change a ≠ fwhtBase x.arity + k; omega)]
        exact hyFr a (by omega)
    · omega
    · simpa only [hd1_rK] using hd1_I
  wram_call hloop with z ⟨⟨_, hzb, _, hzFw, hzFr⟩, _⟩
  refine ⟨by dsimp only [N]; omega, hzb, hzFw, fun j hj => ?_⟩
  rw [hzFr (pivBase x.arity + j) (by dsimp only [fwhtBase, pivBase]; omega)]
  exact init_mem_of_ge x (by dsimp only [pivBase]; omega)

private theorem exec_butterflyBody (x : MCSP.Instance) {w s b k : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    (hbase : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity) (hk : k < 2 ^ s)
    {m : Data 20} (hmb : FWHTBase x m)
    (hmS : m.regs rS = s) (hmStep : m.regs rStep = 2 ^ s) (hmStr : m.regs rStride = 2 ^ (s + 1))
    (hmBase : m.regs rBase = b * 2 ^ (s + 1))
    (hmP : m.regs rP = fwhtBase x.arity + b * 2 ^ (s + 1) + k)
    (hmQ : m.regs rQ = fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s + k)
    (hmK : m.regs rK = k)
    (hmFw : ∀ u < 2 ^ x.arity, (m.mem (fwhtBase x.arity + u) : ℤ) =
      (if u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + k) ∨
          (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + k)
        then whtStage x.function (s + 1) u
        else whtStage x.function s u) + (2 ^ x.arity : ℤ))
    (hmPiv : ∀ j < x.arity, m.mem (pivBase x.arity + j) = 0) :
    ∃ z, ExecWithin w butterflyBody m z 11 ∧
      FWHTBase x z ∧ z.regs rS = s ∧ z.regs rStep = 2 ^ s ∧ z.regs rStride = 2 ^ (s + 1) ∧
      z.regs rBase = b * 2 ^ (s + 1) ∧
      z.regs rP = fwhtBase x.arity + b * 2 ^ (s + 1) + (k + 1) ∧
      z.regs rQ = fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s + (k + 1) ∧
      z.regs rK = k + 1 ∧
      (∀ u < 2 ^ x.arity, (z.mem (fwhtBase x.arity + u) : ℤ) =
        (if u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + (k + 1)) ∨
            (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + (k + 1))
          then whtStage x.function (s + 1) u
          else whtStage x.function s u) + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, z.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hstep_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h_fwB : fwhtBase x.arity = 2 ^ x.arity + 4 := rfl
  have h_pivB : pivBase x.arity = 2 * 2 ^ x.arity + 4 := rfl
  have hstride_eq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := (pow_succ' 2 s).trans (two_mul _)
  have hstride_le : 2 ^ (s + 1) ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (by omega)
  set p := b * 2 ^ (s + 1) + k
  set q := b * 2 ^ (s + 1) + 2 ^ s + k
  have hq_eq : q = p + 2 ^ s := by omega
  have hp_bit : p.testBit s = false := by
    have hp_rew : p = k + (2 * b) * 2 ^ s := by
      dsimp only [p]
      rw [pow_succ]
      ring
    have hdiv2 : p / 2 ^ s = 2 * b := by
      rw [hp_rew, Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt hk, Nat.zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    simp
  set P : ℕ → ℕ → Prop := fun m u =>
    u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + m) ∨
      (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + m)
  set uVal := m.mem (fwhtBase x.arity + p)
  set vVal := m.mem (fwhtBase x.arity + q)
  have hcastN : (2 ^ x.arity : ℤ) = ((2 ^ x.arity : ℕ) : ℤ) := by norm_cast
  have hread_p : (uVal : ℤ) = whtStage x.function s p + ((2 ^ x.arity : ℕ) : ℤ) := by
    have h := hmFw p (by omega)
    rw [ite_eq_right (by dsimp only [p]; omega), hcastN] at h
    exact h
  have hread_q : (vVal : ℤ) = whtStage x.function s q + ((2 ^ x.arity : ℕ) : ℤ) := by
    have h := hmFw q (by omega)
    rw [ite_eq_right (by dsimp only [q]; omega), hcastN] at h
    exact h
  have hbp := whtStage_bounds x.function (u := p) (s := s) (by omega)
  have hbq := whtStage_bounds x.function (u := q) (s := s) (by omega)
  have hstep_le_half : 2 * (2 ^ s : ℤ) ≤ ((2 ^ x.arity : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 2 * 2 ^ s ≤ 2 ^ x.arity)
  have hu_bnd : uVal ≤ 2 * 2 ^ x.arity := by omega
  have hv_bnd : vVal ≤ 2 * 2 ^ x.arity := by omega
  have huv_ge : 2 ^ x.arity ≤ uVal + vVal := by omega
  have hv_le : vVal ≤ uVal + 2 ^ x.arity := by omega
  have hf_uv : Fits w (uVal + vVal) := fwht_val_fits hw (by omega)
  have hf_uvN : Fits w (uVal + vVal - 2 ^ x.arity) := fwht_val_fits hw (by omega)
  have hf_uN : Fits w (uVal + 2 ^ x.arity) := fwht_val_fits hw (by omega)
  have hf_uNv : Fits w (uVal + 2 ^ x.arity - vVal) := fwht_val_fits hw (by omega)
  have hf_p1 : Fits w (fwhtBase x.arity + p + 1) := fwht_val_fits hw (by omega)
  have hf_q1 : Fits w (fwhtBase x.arity + q + 1) := fwht_val_fits hw (by omega)
  have hf_k1 : Fits w (k + 1) := fwht_val_fits hw (by omega)
  have hmP' : m.regs rP = fwhtBase x.arity + p := by omega
  have hmQ' : m.regs rQ = fwhtBase x.arity + q := by omega
  wram_exec [butterflyBody, hmb.twoN, hmb.one, hmP', hmQ', hmK]
  refine ⟨by repeat (first | exact hmb | apply FWHTBase.wr | apply FWHTBase.st _ (by decide)),
    by wram_simp [hmS], by wram_simp [hmStep], by wram_simp [hmStr], by wram_simp [hmBase],
    by wram_simp [p]; omega, by wram_simp [q]; omega, by wram_simp, ?_, ?_⟩
  · intro u hu
    simp only [Data.set_mem, Data.write_mem]
    by_cases huq : u = q
    · subst huq
      rw [Function.update_self, ite_eq_left (by dsimp only [P, q]; omega)]
      have hcast : ((uVal + 2 ^ x.arity - vVal : ℕ) : ℤ) =
          (uVal : ℤ) + ((2 ^ x.arity : ℕ) : ℤ) - (vVal : ℤ) := by omega
      change ((uVal + 2 ^ x.arity - vVal : ℕ) : ℤ) = _
      rw [hcast, hread_p, hread_q, hq_eq, whtStage_succ_true x.function hs hp_bit, ← hcastN]
      ring
    · rw [Function.update_of_ne (by omega)]
      by_cases hup : u = p
      · subst hup
        rw [Function.update_self, ite_eq_left (by dsimp only [P, p]; omega)]
        have hcast : ((uVal + vVal - 2 ^ x.arity : ℕ) : ℤ) =
            (uVal : ℤ) + (vVal : ℤ) - ((2 ^ x.arity : ℕ) : ℤ) := by omega
        change ((uVal + vVal - 2 ^ x.arity : ℕ) : ℤ) = _
        rw [hcast, hread_p, hread_q, hq_eq, whtStage_succ_false x.function hs hp_bit, ← hcastN]
        ring
      · rw [Function.update_of_ne (by omega), hmFw u hu]
        have hiff : P k u ↔ P (k + 1) u := by
          dsimp only [P, p, q] at hup huq ⊢
          omega
        by_cases hc : P k u
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  · intro j hj
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hmPiv j hj

private theorem exec_blockBody (x : MCSP.Instance) {w s b : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    (hbase : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity)
    {d : Data 20} (hdb : FWHTBase x d)
    (hdS : d.regs rS = s) (hdStep : d.regs rStep = 2 ^ s) (hdStr : d.regs rStride = 2 ^ (s + 1))
    (hdBase : d.regs rBase = b * 2 ^ (s + 1))
    (hdFw : ∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
      (if u < b * 2 ^ (s + 1) then whtStage x.function (s + 1) u
        else whtStage x.function s u) + (2 ^ x.arity : ℤ))
    (hdPiv : ∀ j < x.arity, d.mem (pivBase x.arity + j) = 0) :
    ∃ d', ExecWithin w blockBody d d' (13 * 2 ^ s + 6) ∧
      FWHTBase x d' ∧ d'.regs rS = s ∧ d'.regs rStep = 2 ^ s ∧ d'.regs rStride = 2 ^ (s + 1) ∧
      d'.regs rBase = (b + 1) * 2 ^ (s + 1) ∧
      (∀ u < 2 ^ x.arity, (d'.mem (fwhtBase x.arity + u) : ℤ) =
        (if u < (b + 1) * 2 ^ (s + 1) then whtStage x.function (s + 1) u
          else whtStage x.function s u) + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, d'.mem (pivBase x.arity + j) = 0) := by
  have hstride_eq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
  have hf0 : Fits w 0 := fits_zero w
  have hf_p0 : Fits w (fwhtBase x.arity + b * 2 ^ (s + 1)) :=
    fwht_val_fits hw (by dsimp only [fwhtBase]; omega)
  have hf_q0 : Fits w (fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s) :=
    fwht_val_fits hw (by dsimp only [fwhtBase]; omega)
  have hf_bnext : Fits w (b * 2 ^ (s + 1) + 2 ^ (s + 1)) := fwht_val_fits hw (by omega)
  unfold blockBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hdb.fwhtB, hdBase, hdStep]
  refine WP.name fun d3 hd3 => ?_
  let Ibut : ℕ → Data 20 → Prop := fun k m =>
    k ≤ 2 ^ s ∧ FWHTBase x m ∧ m.regs rS = s ∧ m.regs rStep = 2 ^ s ∧
    m.regs rStride = 2 ^ (s + 1) ∧ m.regs rBase = b * 2 ^ (s + 1) ∧
    m.regs rP = fwhtBase x.arity + b * 2 ^ (s + 1) + k ∧
    m.regs rQ = fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s + k ∧
    m.regs rK = k ∧
    (∀ u < 2 ^ x.arity, (m.mem (fwhtBase x.arity + u) : ℤ) =
      (if u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + k) ∨
          (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + k)
        then whtStage x.function (s + 1) u
        else whtStage x.function s u) + (2 ^ x.arity : ℤ)) ∧
    (∀ j < x.arity, m.mem (pivBase x.arity + j) = 0)
  have hd3_rK : d3.regs rK = 0 := by subst hd3; wram_simp
  have hd3_I : Ibut 0 d3 := by
    subst hd3
    refine ⟨Nat.zero_le _, ?_, by wram_simp [hdS], by wram_simp [hdStep],
      by wram_simp [hdStr], by wram_simp [hdBase], by wram_simp, by wram_simp,
      by wram_simp, fun u hu => ?_, fun j hj => by simp only [Data.set_mem]; exact hdPiv j hj⟩
    · repeat (first | exact hdb | apply FWHTBase.st _ (by decide))
    · simp only [Data.set_mem, Nat.add_zero]
      rw [hdFw u hu]
      split_ifs <;> first | rfl | omega
  have hbut_loop : ∃ z2, ExecWithin w (.loop (.lt rK rStep) butterflyBody) d3 z2
      ((2 ^ s - 0) * (11 + 2) + 2) ∧ Ibut (2 ^ s) z2 ∧ z2.regs rK = 2 ^ s := by
    rw [← hd3_rK]
    apply ExecWithin.loop_count (index := rK) (limit := rStep) (N := 2 ^ s) (T := 11) Ibut
    · intro m hm; exact hm.2.2.2.1
    · intro m hm hklt
      obtain ⟨_, hmb, hmS, hmStep, hmStr, hmBase, hmP, hmQ, hmK, hmFw, hmPiv⟩ := hm
      obtain ⟨z, he, hzb, hzS, hzStep, hzStr, hzBase, hzP, hzQ, hzK, hzFw, hzPiv⟩ :=
        exec_butterflyBody x hw hs hbase hklt hmb hmS hmStep hmStr hmBase hmP hmQ hmK hmFw hmPiv
      exact ⟨z, he, ⟨by omega, hzb, hzS, hzStep, hzStr, hzBase, hzP, hzQ, hzK, hzFw, hzPiv⟩, hzK⟩
    · omega
    · simpa only [hd3_rK] using hd3_I
  wram_call hbut_loop with z2 ⟨⟨_, hz2b, hz2S, hz2Step, hz2Str, hz2Base, _, _, _,
    hz2Fw, hz2Piv⟩, _⟩
  wram_exec [hz2Base, hz2Str]
  refine ⟨?_, by wram_simp [hz2S], by wram_simp [hz2Step], by wram_simp [hz2Str],
    by wram_simp; rw [Nat.succ_mul], ?_,
    fun j hj => by simp only [Data.set_mem]; exact hz2Piv j hj⟩
  · repeat (first | exact hz2b | apply FWHTBase.st _ (by decide))
  · intro u hu
    simp only [Data.set_mem]
    rw [hz2Fw u hu]
    have hiff : (u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s) ∨
        (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + 2 ^ s)) ↔
        u < (b + 1) * 2 ^ (s + 1) := by
      rw [Nat.succ_mul]; omega
    by_cases hc : u < (b + 1) * 2 ^ (s + 1)
    · simp only [hc, hiff.mpr hc, ↓reduceIte]
    · have hc' : ¬(u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s) ∨
          (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + 2 ^ s)) :=
        fun h => hc (hiff.mp h)
      simp only [hc, hc', ↓reduceIte]

private theorem exec_stageBody (x : MCSP.Instance) {w s : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    {y : Data 20} (hyb : FWHTBase x y)
    (hyS : y.regs rS = s) (hyStep : y.regs rStep = 2 ^ s)
    (hyFw : ∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
      whtStage x.function s u + (2 ^ x.arity : ℤ))
    (hyPiv : ∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) :
    ∃ z, ExecWithin w stageBody y z (12 * 2 ^ x.arity + 10) ∧
      FWHTBase x z ∧ z.regs rS = s + 1 ∧ z.regs rStep = 2 ^ (s + 1) ∧
      (∀ u < 2 ^ x.arity, (z.mem (fwhtBase x.arity + u) : ℤ) =
        whtStage x.function (s + 1) u + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, z.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hstep_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hstride_add : 2 ^ s + 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ]; omega
  have hstride_le : 2 ^ (s + 1) ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (by omega)
  let numB := 2 ^ (x.arity - 1 - s)
  have hnum_blocks : 2 ^ x.arity = numB * 2 ^ (s + 1) := by
    dsimp only [numB]
    rw [← pow_add, show x.arity - 1 - s + (s + 1) = x.arity by omega]
  have hnumB_step : numB * 2 ^ s * 2 = 2 ^ x.arity := by
    have h1 : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [pow_succ]
    rw [hnum_blocks, h1, mul_assoc]
  have hnumB_le : numB * 2 ≤ 2 ^ x.arity := by
    have := Nat.mul_le_mul_left numB hstep_pos
    omega
  have hf0 : Fits w 0 := fits_zero w
  have hf_stride : Fits w (2 ^ (s + 1)) := fwht_val_fits hw (by omega)
  have hf_s1 : Fits w (s + 1) := by
    have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
    exact fwht_val_fits hw (by omega)
  unfold stageBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hyStep, hstride_add]
  refine WP.name fun d2 hd2 => ?_
  let Iblk : ℕ → Data 20 → Prop := fun b d =>
    b ≤ numB ∧ FWHTBase x d ∧ d.regs rS = s ∧ d.regs rStep = 2 ^ s ∧
    d.regs rStride = 2 ^ (s + 1) ∧ d.regs rBase = b * 2 ^ (s + 1) ∧
    (∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
      (if u < b * 2 ^ (s + 1) then whtStage x.function (s + 1) u
        else whtStage x.function s u) + (2 ^ x.arity : ℤ)) ∧
    (∀ j < x.arity, d.mem (pivBase x.arity + j) = 0)
  have hd2_I : Iblk 0 d2 := by
    subst hd2
    refine ⟨Nat.zero_le _, ?_, by wram_simp [hyS], by wram_simp [hyStep],
      by wram_simp, by wram_simp [Nat.zero_mul],
      fun u hu => by
        simp only [Data.set_mem, Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte]; exact hyFw u hu,
      fun j hj => by simp only [Data.set_mem]; exact hyPiv j hj⟩
    repeat (first | exact hyb | apply FWHTBase.st _ (by decide))
  have hblk_loop : ∃ z1, ExecWithin w (.loop (.lt rBase rTwoN) blockBody) d2 z1
      (numB * ((13 * 2 ^ s + 6) + 2) + 2) ∧ Iblk numB z1 := by
    have hinv := ExecWithin.loop_invariant_state (w := w) (T := 13 * 2 ^ s + 6)
      (cond := .lt rBase rTwoN) (body := blockBody) Iblk (fun b => numB - b)
      (s := 0) (x := d2) (by
        intro b d hIb hcond
        obtain ⟨hble, hdb, hdS, hdStep, hdStr, hdBase, hdFw, hdPiv⟩ := hIb
        have hb_lt : b < numB := by
          simp only [Cond.holds_lt, hdBase, hdb.twoN] at hcond
          by_contra hge
          have hmul : numB * 2 ^ (s + 1) ≤ b * 2 ^ (s + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [← hnum_blocks] at hmul; omega
        have hbase_lt : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity := by
          have h1 : (b + 1) * 2 ^ (s + 1) ≤ numB * 2 ^ (s + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [← hnum_blocks, Nat.succ_mul] at h1; exact h1
        obtain ⟨d', he', hdb', hdS', hdStep', hdStr', hdBase', hdFw', hdPiv'⟩ :=
          exec_blockBody x hw hs hbase_lt hdb hdS hdStep hdStr hdBase hdFw hdPiv
        exact ⟨b + 1, d', he', ⟨by omega, hdb', hdS', hdStep', hdStr', hdBase', hdFw', hdPiv'⟩,
          by omega⟩) hd2_I
    obtain ⟨bEnd, z1, he_blk, hIbEnd, hexit_blk⟩ := hinv
    have hbEnd_eq : bEnd = numB := by
      have hle := hIbEnd.1
      simp only [Cond.holds_lt, hIbEnd.2.2.2.2.2.1, hIbEnd.2.1.twoN] at hexit_blk
      by_contra hne
      have hmul : (bEnd + 1) * 2 ^ (s + 1) ≤ numB * 2 ^ (s + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← hnum_blocks, Nat.succ_mul] at hmul; omega
    subst hbEnd_eq
    exact ⟨z1, by simpa only [Nat.sub_zero] using he_blk, hIbEnd⟩
  wram_call hblk_loop with z1 ⟨_, hz1b, hz1S, hz1Step, hz1Str, _, hz1Fw, hz1Piv⟩
  have hcost_blk : numB * (13 * 2 ^ s + 6 + 2) + 2 ≤ 12 * 2 ^ x.arity + 2 := by
    have hexp : 2 * (numB * (13 * 2 ^ s + 6 + 2)) =
        13 * (numB * 2 ^ s * 2) + 8 * (numB * 2) := by ring
    omega
  wram_exec [hz1Str, hz1S, hz1b.one]
  refine ⟨?_, by wram_simp, by wram_simp, ?_,
    fun j hj => by simp only [Data.set_mem]; exact hz1Piv j hj⟩
  · repeat (first | exact hz1b | apply FWHTBase.st _ (by decide))
  · intro u hu
    simp only [Data.set_mem]
    rw [hz1Fw u hu, ← hnum_blocks]
    simp only [hu, ↓reduceIte]

private theorem exec_fwhtCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hfw0 : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      whtStage x.function 0 u + (2 ^ x.arity : ℤ))
    (hpiv0 : ∀ j < x.arity, d0.mem (pivBase x.arity + j) = 0) :
    ∃ y, ExecWithin w fwhtCode d0 y (12 * x.arity * 2 ^ x.arity + 12 * x.arity + 4) ∧
      FWHTBase x y ∧
      (∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
        wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := fwht_fits_bound hw (by omega)
  let Istage : ℕ → Data 20 → Prop := fun s d =>
    s ≤ x.arity ∧ FWHTBase x d ∧ d.regs rS = s ∧ d.regs rStep = 2 ^ s ∧
    (∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
      whtStage x.function s u + (2 ^ x.arity : ℤ)) ∧
    (∀ j < x.arity, d.mem (pivBase x.arity + j) = 0)
  unfold fwhtCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.fwhtB, hb.pivB]
  refine WP.name fun d1 hd1 => ?_
  have hd1_rS : d1.regs rS = 0 := by subst hd1; wram_simp
  have hd1_I : Istage 0 d1 := by
    subst hd1
    refine ⟨Nat.zero_le _, ?_, by wram_simp, by wram_simp [Nat.pow_zero],
      fun u hu => by simp only [Data.set_mem]; exact hfw0 u hu,
      fun j hj => by simp only [Data.set_mem]; exact hpiv0 j hj⟩
    repeat (first | exact hb | apply FWHTBase.st _ (by decide))
  have hstage_loop : ∃ z, ExecWithin w (.loop (.lt rS rN) stageBody) d1 z
      ((x.arity - 0) * ((12 * 2 ^ x.arity + 10) + 2) + 2) ∧
      Istage x.arity z ∧ z.regs rS = x.arity := by
    rw [← hd1_rS]
    apply ExecWithin.loop_count (index := rS) (limit := rN) (N := x.arity)
      (T := 12 * 2 ^ x.arity + 10) Istage
    · intro y hy; exact hy.2.1.n
    · intro y hy hs_lt
      obtain ⟨_, hyb, hyS, hyStep, hyFw, hyPiv⟩ := hy
      obtain ⟨z, he, hzb, hzS, hzStep, hzFw, hzPiv⟩ :=
        exec_stageBody x hw hs_lt hyb hyS hyStep hyFw hyPiv
      exact ⟨z, he, ⟨by omega, hzb, hzS, hzStep, hzFw, hzPiv⟩, hzS⟩
    · omega
    · simpa only [hd1_rS] using hd1_I
  have hmul_eq : (x.arity - 0) * (12 * 2 ^ x.arity + 10 + 2) =
      12 * x.arity * 2 ^ x.arity + 12 * x.arity := by
    rw [Nat.sub_zero]; ring
  wram_call hstage_loop with z ⟨⟨_, hzb, _, _, hzFw, hzPiv⟩, _⟩
  refine ⟨by omega, hzb, fun u hu => ?_, hzPiv⟩
  rw [hzFw u hu, whtStage_arity]

private def pivSpan (n : ℕ) (mem : ℕ → ℕ) : Submodule Bool (BitString n) :=
  Submodule.span Bool {v : BitString n |
    ∃ j < n, mem (pivBase n + j) ≠ 0 ∧ v = decodeBit n (mem (pivBase n + j))}

private def whtSpan (x : MCSP.Instance) (g : ℕ) : Submodule Bool (BitString x.arity) :=
  Submodule.span Bool {v : BitString x.arity |
    ∃ γ < g, γ < 2 ^ x.arity ∧ wht x.function (decodeBit x.arity γ) ≠ 0 ∧
      v = decodeBit x.arity γ}

private def PivotOuterInv (x : MCSP.Instance) (d0 : Data 20) (g : ℕ) (d : Data 20) : Prop :=
  g ≤ 2 ^ x.arity ∧ FWHTBase x d ∧ d.regs rS = g ∧
  d.regs rStep = ((Finset.range x.arity).filter fun j => d.mem (pivBase x.arity + j) ≠ 0).card ∧
  (∀ u < 2 ^ x.arity, d.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)) ∧
  (∀ j < x.arity, d.mem (pivBase x.arity + j) ≠ 0 →
    isLowestBit x.arity (d.mem (pivBase x.arity + j)) j) ∧
  pivSpan x.arity d.mem = whtSpan x g

private def PivotInnerInv (x : MCSP.Instance) (d0 y : Data 20) (g : ℕ) (st : ℕ × Bool)
    (m : Data 20) : Prop :=
  st.1 ≤ x.arity ∧ FWHTBase x m ∧ m.regs rS = g ∧
  m.regs rStep = ((Finset.range x.arity).filter fun k => m.mem (pivBase x.arity + k) ≠ 0).card ∧
  (∀ u < 2 ^ x.arity, m.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)) ∧
  (∀ k < x.arity, m.mem (pivBase x.arity + k) ≠ 0 →
    isLowestBit x.arity (m.mem (pivBase x.arity + k)) k) ∧
  (st.2 = false → m.regs rBase = st.1 ∧ m.regs rP = 2 ^ st.1 ∧
    m.regs rStride < 2 ^ x.arity ∧ (∀ k < st.1, (m.regs rStride).testBit k = false) ∧
    decodeBit x.arity (m.regs rStride) + decodeBit x.arity g ∈ pivSpan x.arity y.mem ∧
    m.mem = y.mem) ∧
  (st.2 = true → m.regs rBase = x.arity ∧
    pivSpan x.arity m.mem = pivSpan x.arity y.mem ⊔ Submodule.span Bool {decodeBit x.arity g})

private theorem pivSpan_insert_eq {n j vec g : ℕ} {mem : ℕ → ℕ}
    (hj : j < n) (hp0 : mem (pivBase n + j) = 0) (hvec_ne0 : vec ≠ 0)
    (hdiff : decodeBit n vec + decodeBit n g ∈ pivSpan n mem) :
    pivSpan n (Function.update mem (pivBase n + j) vec) =
      pivSpan n mem ⊔ Submodule.span Bool {decodeBit n g} := by
  have hset_eq : {v : BitString n | ∃ k < n,
      Function.update mem (pivBase n + j) vec (pivBase n + k) ≠ 0 ∧
        v = decodeBit n (Function.update mem (pivBase n + j) vec (pivBase n + k))} =
      insert (decodeBit n vec) {v : BitString n |
        ∃ k < n, mem (pivBase n + k) ≠ 0 ∧ v = decodeBit n (mem (pivBase n + k))} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨k, hk, hne, rfl⟩
      by_cases hkj : k = j
      · subst hkj
        left
        rw [Function.update_self]
      · right
        rw [Function.update_of_ne (by omega)] at hne ⊢
        exact ⟨k, hk, hne, rfl⟩
    · rintro (rfl | ⟨k, hk, hne, rfl⟩)
      · exact ⟨j, hj, by rw [Function.update_self]; exact hvec_ne0, by rw [Function.update_self]⟩
      · by_cases hkj : k = j
        · subst hkj
          exact absurd hp0 hne
        · exact ⟨k, hk, by rw [Function.update_of_ne (by omega)]; exact hne,
            by rw [Function.update_of_ne (by omega)]⟩
  dsimp only [pivSpan]
  rw [hset_eq, Submodule.span_insert, sup_comm]
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro v rfl
    have heq : decodeBit n vec = (decodeBit n vec + decodeBit n g) + decodeBit n g := by
      rw [add_assoc, bitString_add_self, add_zero]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro v rfl
    have heq : decodeBit n g = (decodeBit n vec + decodeBit n g) + decodeBit n vec := by
      calc decodeBit n g = (decodeBit n vec + decodeBit n vec) + decodeBit n g := by
            rw [bitString_add_self, zero_add]
        _ = (decodeBit n vec + decodeBit n g) + decodeBit n vec := by abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

private theorem exec_pivotInnerBody (x : MCSP.Instance) {w g j : ℕ}
    (hw : x.arity + 6 ≤ w) {d0 y m : Data 20}
    (hIm : PivotInnerInv x d0 y g (j, false) m) (hj : j < x.arity) :
    ∃ m', ExecWithin w pivotInnerBody m m' 11 ∧
      ∃ st', PivotInnerInv x d0 y g st' m' ∧
        (if st'.2 then 0 else x.arity - st'.1) < x.arity - j := by
  set N := 2 ^ x.arity
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hn2 : x.arity ≤ N := Nat.lt_two_pow_self.le
  have h_fwB : fwhtBase x.arity = N + 4 := rfl
  have h_pivB : pivBase x.arity = 2 * N + 4 := rfl
  obtain ⟨_, hmb, hmS, hmRank, hmFw, hmLow, hnf, _⟩ := hIm
  obtain ⟨hmJ, hmP, hmVecLt, hmZero, hmDiff, hmMem⟩ := hnf rfl
  set vec := m.regs rStride
  have h2j_lt : 2 ^ j < N := Nat.pow_lt_pow_right (by omega) hj
  have h2j_add : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := (two_mul _).symm.trans (pow_succ' 2 j).symm
  have h2j1_le : 2 ^ (j + 1) ≤ N := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hf_and : Fits w (vec &&& 2 ^ j) := fwht_val_fits hw (le_trans Nat.and_le_left (by omega))
  have hf_j1 : Fits w (j + 1) := fwht_val_fits hw (by omega)
  have hf_2j1 : Fits w (2 ^ j + 2 ^ j) := fwht_val_fits hw (by omega)
  have hf_pj : Fits w (pivBase x.arity + j) := fwht_val_fits hw (by omega)
  have hrank_le : m.regs rStep ≤ x.arity :=
    hmRank ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hf_rk1 : Fits w (m.regs rStep + 1) := fwht_val_fits hw (by omega)
  set pVal := m.mem (pivBase x.arity + j)
  have hpVal_lt : pVal < N := if hp0 : pVal = 0 then by omega else (hmLow j hj hp0).1
  have hxor_lt : vec ^^^ pVal < N := xor_lt_two_pow hmVecLt hpVal_lt
  have hf_xor : Fits w (vec ^^^ pVal) := fwht_val_fits hw (by omega)
  have hbit1_of : vec &&& 2 ^ j ≠ 0 → vec.testBit j = true := fun hne =>
    Bool.eq_true_of_not_eq_false fun h => hne ((OBDDReg.and_two_pow_eq_zero_iff vec j).mpr h)
  dsimp only [vec, pVal, N] at hmVecLt hmDiff hxor_lt hmZero
  wram_exec [pivotInnerBody, hmb.zero, hmb.one, hmb.pivB, hmb.n, hmJ, hmP]
  · have hbit0 : vec.testBit j = false := (OBDDReg.and_two_pow_eq_zero_iff vec j).mp ‹_›
    refine ⟨(j + 1, false), ⟨by omega,
      by repeat (first | exact hmb | apply FWHTBase.st _ (by decide)),
      by wram_simp [hmS], (by wram_simp : _ = m.regs rStep).trans hmRank, hmFw, hmLow,
      fun _ => ⟨by wram_simp, by wram_simp [h2j_add], by wram_simp [hmVecLt],
        fun k hk => by
          wram_simp
          exact if hkj : k = j then hkj ▸ hbit0 else hmZero k (by omega),
        by wram_simp [hmDiff], hmMem⟩,
      fun h => Bool.noConfusion h⟩, show x.arity - (j + 1) < x.arity - j by omega⟩
  · have hbit1 := hbit1_of ‹_›
    have hp0 : pVal = 0 := ‹_›
    have hvec_ne0 : vec ≠ 0 := fun h0 => Bool.noConfusion (Nat.zero_testBit j ▸ h0 ▸ hbit1)
    have hfilt_ins : ((Finset.range x.arity).filter fun k =>
        Function.update m.mem (pivBase x.arity + j) vec (pivBase x.arity + k) ≠ 0) =
        insert j ((Finset.range x.arity).filter fun k => m.mem (pivBase x.arity + k) ≠ 0) := by
      ext k
      by_cases hkj : k = j
      · simp [hkj, hj, hvec_ne0]
      · simp [hkj]
    refine ⟨(x.arity, true), ⟨le_rfl,
      by repeat (first | exact hmb | apply FWHTBase.wr | apply FWHTBase.st _ (by decide)),
      by wram_simp [hmS], ?_,
      fun u hu => by
        have : u < N := hu
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hmFw u hu,
      fun k hk hne => ?_, fun h => Bool.noConfusion h, fun _ => ?_⟩,
      show 0 < x.arity - j by omega⟩
    · change _ = ({k ∈ Finset.range x.arity |
        Function.update m.mem (pivBase x.arity + j) vec (pivBase x.arity + k) ≠ 0}).card
      wram_simp [hmRank]
      rw [hfilt_ins]
      symm
      exact Finset.card_insert_of_notMem fun hm => (Finset.mem_filter.mp hm).2 hp0
    · simp only [Data.set_mem, Data.write_mem] at hne ⊢
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        exact ⟨hmVecLt, hbit1, hmZero⟩
      · rw [Function.update_of_ne (by omega)] at hne ⊢
        exact hmLow k hk hne
    · exact ⟨by wram_simp, by
        simpa only [Data.set_mem, Data.write_mem, hmMem] using
          pivSpan_insert_eq hj (hmMem ▸ hp0) hvec_ne0 hmDiff⟩
  · have hbit1 : (m.regs rStride).testBit j = true := hbit1_of ‹_›
    have hp_ne0 : pVal ≠ 0 := ‹_›
    have hpLow := hmLow j hj hp_ne0
    refine ⟨(j + 1, false), ⟨by omega,
      by repeat (first | exact hmb | apply FWHTBase.st _ (by decide)),
      by wram_simp [hmS], (by wram_simp : _ = m.regs rStep).trans hmRank, hmFw, hmLow,
      fun _ => ⟨by wram_simp, by wram_simp [h2j_add], by wram_simp [hxor_lt],
        fun k hk => by
          wram_simp
          rw [Nat.testBit_xor]
          by_cases hkj : k = j
          · simp [hkj, hbit1, hpLow.2.1]
          · simp [hmZero k (by omega), hpLow.2.2 k (by omega)],
        by
          wram_simp
          rw [decodeBit_xor, show decodeBit x.arity vec + decodeBit x.arity pVal +
            decodeBit x.arity g = (decodeBit x.arity vec + decodeBit x.arity g) +
            decodeBit x.arity pVal by abel]
          exact Submodule.add_mem _ hmDiff
            (Submodule.subset_span ⟨j, hj, hmMem ▸ hp_ne0, by rw [← hmMem]⟩),
        hmMem⟩,
      fun h => Bool.noConfusion h⟩, show x.arity - (j + 1) < x.arity - j by omega⟩

private theorem exec_pivotOuterBody (x : MCSP.Instance) {w g : ℕ}
    (hw : x.arity + 6 ≤ w) {d0 y : Data 20}
    (hfw : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ))
    (hy : PivotOuterInv x d0 g y) (hg : g < 2 ^ x.arity) :
    ∃ z, ExecWithin w pivotOuterBody y z (13 * x.arity + 11) ∧
      PivotOuterInv x d0 (g + 1) z ∧ z.regs rS = g + 1 := by
  set N := 2 ^ x.arity
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have h_fwB : fwhtBase x.arity = N + 4 := rfl
  obtain ⟨_, hyb, hyS, hyRank, hyFw, hyLow, hySpan⟩ := hy
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := fwht_fits_bound hw (by omega)
  have hf_fw : Fits w (fwhtBase x.arity + g) := fwht_val_fits hw (by omega)
  have hf_g1 : Fits w (g + 1) := fwht_val_fits hw (by omega)
  have hread_fw : y.mem (fwhtBase x.arity + g) = d0.mem (fwhtBase x.arity + g) := hyFw g hg
  have hwht_iff : d0.mem (fwhtBase x.arity + g) = N ↔ wht x.function (decodeBit x.arity g) = 0 := by
    have h : (d0.mem (fwhtBase x.arity + g) : ℤ) =
        wht x.function (decodeBit x.arity g) + ((2 ^ x.arity : ℕ) : ℤ) := by
      simpa using hfw g hg
    constructor <;> intro heq <;> omega
  by_cases hwht0 : wht x.function (decodeBit x.arity g) = 0
  · have hfw_eq : d0.mem (fwhtBase x.arity + g) = N := hwht_iff.mpr hwht0
    have hspan_same : whtSpan x (g + 1) = whtSpan x g := by
      dsimp only [whtSpan]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨γ, hγ1, hγN, hne, hv⟩ =>
        ⟨γ, if h : γ = g then absurd (h ▸ hwht0) hne else by omega, hγN, hne, hv⟩,
        fun ⟨γ, hγ, hγN, hne, hv⟩ => ⟨γ, by omega, hγN, hne, hv⟩⟩
    wram_exec [pivotOuterBody, hyb.fwhtB, hyb.twoN, hyb.one, hyS, hread_fw, hfw_eq]
    refine ⟨⟨by omega, by repeat (first | exact hyb | apply FWHTBase.st _ (by decide)),
      by wram_simp, show _ = {j ∈ Finset.range x.arity |
        y.mem (pivBase x.arity + j) ≠ 0}.card by wram_simp [hyRank], hyFw, hyLow,
      by simp only [Data.set_mem, hspan_same, hySpan]⟩, by wram_simp⟩
  · have hfw_ne : d0.mem (fwhtBase x.arity + g) ≠ N := fun h => hwht0 (hwht_iff.mp h)
    unfold pivotOuterBody
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hyb.fwhtB, hyb.twoN, hyS, hread_fw, hfw_ne]
    refine WP.name fun y2 hy2 => ?_
    have hIin0 : PivotInnerInv x d0 y g (0, false) y2 := by
      subst hy2
      refine ⟨Nat.zero_le _, by repeat (first | exact hyb | apply FWHTBase.st _ (by decide)),
        by wram_simp [hyS], show _ = {j ∈ Finset.range x.arity |
          y.mem (pivBase x.arity + j) ≠ 0}.card by wram_simp [hyRank], hyFw, hyLow,
        fun _ => ⟨by wram_simp, by wram_simp [Nat.pow_zero], by wram_simp [N, hg],
          fun _ hk => by omega, ?_, rfl⟩,
        fun h => Bool.noConfusion h⟩
      wram_simp
      rw [bitString_add_self]
      exact Submodule.zero_mem _
    have hin_loop : ∃ z2, ExecWithin w (.loop (.lt rBase rN) pivotInnerBody) y2 z2
        (x.arity * (11 + 2) + 2) ∧ ∃ st', PivotInnerInv x d0 y g st' z2 ∧
        ¬Cond.Holds (.lt rBase rN) z2 := by
      obtain ⟨st', z2, he, hI, hex⟩ := ExecWithin.loop_invariant_state (w := w) (T := 11)
        (cond := .lt rBase rN) (body := pivotInnerBody) (PivotInnerInv x d0 y g)
        (fun st : ℕ × Bool => if st.2 then 0 else x.arity - st.1) (s := (0, false)) (x := y2)
        (fun ⟨j, ins⟩ m hIm hcond => by
          cases ins
          · obtain ⟨m', he, st', hI', hdec⟩ := exec_pivotInnerBody x hw hIm
              (by simpa only [Cond.holds_lt, (hIm.2.2.2.2.2.2.1 rfl).1, hIm.2.1.n] using hcond)
            exact ⟨st', m', he, hI', hdec⟩
          · simp only [Cond.holds_lt, (hIm.2.2.2.2.2.2.2 rfl).1, hIm.2.1.n] at hcond
            omega) hIin0
      exact ⟨z2, by simpa only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using he,
        st', hI, hex⟩
    wram_call hin_loop with z2 ⟨⟨jEnd, insEnd⟩, hIz2, hexit_in⟩
    obtain ⟨_, hz2b, hz2S, hz2Rank, hz2Fw, hz2Low, hnf2, hf2⟩ := hIz2
    have hspan_z2 : pivSpan x.arity z2.mem = whtSpan x (g + 1) := by
      have hw_succ : whtSpan x (g + 1) =
          whtSpan x g ⊔ Submodule.span Bool {decodeBit x.arity g} := by
        dsimp only [whtSpan]
        have hset : {v : BitString x.arity | ∃ γ < g + 1, γ < N ∧
            wht x.function (decodeBit x.arity γ) ≠ 0 ∧ v = decodeBit x.arity γ} =
            insert (decodeBit x.arity g) {v : BitString x.arity | ∃ γ < g, γ < N ∧
              wht x.function (decodeBit x.arity γ) ≠ 0 ∧ v = decodeBit x.arity γ} := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
          refine ⟨fun ⟨γ, hγ1, hγN, hne, hv⟩ => if h : γ = g then Or.inl (h ▸ hv)
              else Or.inr ⟨γ, by omega, hγN, hne, hv⟩,
            fun h => h.elim (fun hv => ⟨g, Nat.lt_succ_self g, hg, hwht0, hv⟩)
              (fun ⟨γ, hγ, hγN, hne, hv⟩ => ⟨γ, by omega, hγN, hne, hv⟩)⟩
        rw [hset, Submodule.span_insert, sup_comm]
      rw [hw_succ, ← hySpan]
      cases insEnd
      · obtain ⟨hz2J, _, _, hz2Zero, hz2Diff, hz2Mem⟩ := hnf2 rfl
        have hjEnd_eq : jEnd = x.arity := by
          simp only [Cond.holds_lt, hz2J, hz2b.n] at hexit_in
          omega
        have hdec0 : decodeBit x.arity (z2.regs rStride) = 0 :=
          funext fun i => hz2Zero i.val (by omega)
        rw [hdec0, zero_add] at hz2Diff
        rw [hz2Mem]
        exact (sup_eq_left.mpr (Submodule.span_le.mpr (by rintro v rfl; exact hz2Diff))).symm
      · exact (hf2 rfl).2
    wram_exec [hz2S, hz2b.one]
    refine ⟨⟨by omega, hz2b.st (Or.inr (by decide)) _, by wram_simp,
      show _ = {j ∈ Finset.range x.arity | z2.mem (pivBase x.arity + j) ≠ 0}.card by
        wram_simp [hz2Rank], hz2Fw, hz2Low, by simp only [Data.set_mem, hspan_z2]⟩, by wram_simp⟩

private theorem exec_pivotCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hfw : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ))
    (hpiv0 : ∀ j < x.arity, d0.mem (pivBase x.arity + j) = 0) :
    ∃ y, ExecWithin w pivotCode d0 y ((13 * x.arity + 13) * 2 ^ x.arity + 12) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ LinearJuntaDimMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  have hf0 : Fits w 0 := fits_zero w
  unfold pivotCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.fwhtB, hb.pivB]
  refine WP.name fun d1 hd1 => ?_
  have hd1_rS : d1.regs rS = 0 := by
    subst hd1
    wram_simp
  have hd1_I : PivotOuterInv x d0 0 d1 := by
    subst hd1
    refine ⟨Nat.zero_le N, by repeat (first | exact hb | apply FWHTBase.st _ (by decide)),
      by wram_simp, ?_, fun _ _ => rfl,
      fun j hj hne => absurd (hpiv0 j hj) hne, ?_⟩
    · have hempty : ((Finset.range x.arity).filter fun j =>
          ((d0.set rS 0).set rStep 0).mem (pivBase x.arity + j) ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => not_not.mpr (hpiv0 j (Finset.mem_range.mp hj))
      rw [hempty, Finset.card_empty]
      wram_simp
    · have hp : pivSpan x.arity ((d0.set rS 0).set rStep 0).mem = ⊥ :=
        Submodule.span_eq_bot.mpr fun v ⟨j, hj, hne, _⟩ => absurd (hpiv0 j hj) hne
      have hw0 : whtSpan x 0 = ⊥ := Submodule.span_eq_bot.mpr fun v ⟨γ, hγ, _⟩ => by omega
      rw [hp, hw0]
  have houter_loop : ∃ z, ExecWithin w (.loop (.lt rS rTwoN) pivotOuterBody) d1 z
      ((N - 0) * ((13 * x.arity + 11) + 2) + 2) ∧ PivotOuterInv x d0 N z ∧ z.regs rS = N := by
    rw [← hd1_rS]
    apply ExecWithin.loop_count (index := rS) (limit := rTwoN) (N := N)
      (T := 13 * x.arity + 11) (PivotOuterInv x d0)
    · intro y hy
      exact hy.2.1.twoN
    · intro y hy hg_lt
      exact exec_pivotOuterBody x hw hfw hy hg_lt
    · omega
    · simpa only [hd1_rS] using hd1_I
  wram_call houter_loop with z ⟨⟨_, hzb, _, hzRank, _, hzLow, hzSpan⟩, _⟩
  have hwhtSpan_all :
      whtSpan x N = Submodule.span Bool {γ : BitString x.arity | wht x.function γ ≠ 0} := by
    dsimp only [whtSpan]
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, _, hne, h⟩ => h ▸ hne, fun hne =>
      ⟨(BitString.equivFin x.arity γ : ℕ), (BitString.equivFin x.arity γ).isLt,
        (BitString.equivFin x.arity γ).isLt, by rw [decodeBit_equivFin]; exact hne,
        (decodeBit_equivFin γ).symm⟩⟩
  have hrank_eq : z.regs rStep = x.arity - Module.finrank Bool (invarianceSubspace x.function) := by
    rw [linearJuntaDim_eq_finrank_wht, ← hwhtSpan_all, ← hzSpan, hzRank]
    exact (finrank_span_pivots (fun j => z.mem (pivBase x.arity + j)) hzLow).symm
  have hcomm : N * (13 * x.arity + 11 + 2) = (13 * x.arity + 13) * N := by ring
  wram_exec [hzb.thr, hzb.zero, hzb.one, hrank_eq, hcomm]
  · refine ⟨by wram_simp, ?_⟩
    change (_ = 1) ↔ x.arity - Module.finrank Bool (invarianceSubspace x.function) ≤ x.threshold
    have hlt_thr :
        x.threshold < x.arity - Module.finrank Bool (invarianceSubspace x.function) := ‹_›
    wram_simp
    exact ⟨fun h => False.elim h, fun h => by omega⟩
  · refine ⟨by wram_simp, ?_⟩
    change (_ = 1) ↔ x.arity - Module.finrank Bool (invarianceSubspace x.function) ≤ x.threshold
    have hge_thr :
        ¬x.threshold < x.arity - Module.finrank Bool (invarianceSubspace x.function) := ‹_›
    wram_simp
    exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- Complete execution proof for `linearJuntaFWHTCode` (`≤ 44 * (n + 1) * 2 ^ n + 127`). -/
private theorem exec_mainCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    ∃ y, ExecWithin w mainCode (.init (encodeMCSPWords x)) y
        (44 * (x.arity + 1) * 2 ^ x.arity + 127) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ LinearJuntaDimMCSP) := by
  obtain ⟨y1, he1, hb1, hmem1⟩ := exec_setupCode x hw
  obtain ⟨y2, he2, hb2, hfw2, hpiv2⟩ := exec_initFwhtCode x hw hb1 hmem1
  obtain ⟨y3, he3, hb3, hfw3, hpiv3⟩ := exec_fwhtCode x hw hb2 hfw2 hpiv2
  obtain ⟨y4, he4, hle4, hiff4⟩ := exec_pivotCode x hw hb3 hfw3 hpiv3
  refine ⟨y4, (he1.seq (he2.seq (he3.seq he4))).mono ?_, hle4, hiff4⟩
  have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
  have hexp1 : 44 * (x.arity + 1) * 2 ^ x.arity =
      44 * (x.arity * 2 ^ x.arity) + 44 * 2 ^ x.arity := by ring
  have hexp2 : 12 * x.arity * 2 ^ x.arity = 12 * (x.arity * 2 ^ x.arity) := by ring
  have hexp3 : (13 * x.arity + 13) * 2 ^ x.arity =
      13 * (x.arity * 2 ^ x.arity) + 13 * 2 ^ x.arity := by ring
  omega

end FWHTReg

/-- Structured Word-RAM decider for `PermOBDDWidthMCSP`. -/
def permOBDDWidthCode : Code .standard 28 :=
  ram[ ⟪OBDDReg.canonicalizeCode⟫; ⟪OBDDReg.widthDPCode⟫ ]

/-- Structured Word-RAM decider for `PermOBDDReducedNodeMCSP`. -/
def permOBDDReducedNodeCode : Code .standard 28 :=
  ram[ ⟪OBDDReg.canonicalizeCode⟫; ⟪OBDDReg.nodeDPCode⟫ ]

/-- Structured Word-RAM coset-doubling decider for `AffineSubspaceMCSP`. -/
def affineSubspaceCosetCode : Code .standard 20 := AffineReg.mainCode

/-- Structured Word-RAM FWHT + `𝔽₂` pivot decider for `LinearJuntaDimMCSP`. -/
def linearJuntaFWHTCode : Code .standard 20 := FWHTReg.mainCode

/-- **Checked `WordRAM` subquadratic `O((n + 1) * 3 ^ n)` decider for `PermOBDDWidthMCSP`**. -/
theorem permOBDDWidthCode_answers (x : MCSP.Instance) (w : ℕ)
    (hw : 2 * x.arity + 4 ≤ w) (_hfit : Fits w x.threshold) :
    (permOBDDWidthCode.program outReg).Answers w (encodeMCSPWords x)
      (x ∈ PermOBDDWidthMCSP) (64 * (x.arity + 1) * 3 ^ x.arity + 256) := by
  have hcode : permOBDDWidthCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ PermOBDDWidthMCSP) (64 * (x.arity + 1) * 3 ^ x.arity + 255) := by
    obtain ⟨y1, he1, hb1, hc1⟩ := OBDDReg.exec_canonicalizeCode x hw
    obtain ⟨y2, he2, hle, hiff⟩ := OBDDReg.exec_widthDPCode x hw hb1 hc1
    refine ⟨y2, (he1.seq he2).mono ?_, hle, hiff⟩
    cases hn : x.arity with
    | zero => simp
    | succ m =>
      have h23 : 2 ^ (m + 1) ≤ 3 ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
      have h23n : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * 3 ^ (m + 1) := Nat.mul_le_mul_left _ h23
      have hge1 : 3 ^ (m + 1) ≤ (m + 1) * 3 ^ (m + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      have hexp : 64 * (m + 1 + 1) * 3 ^ (m + 1) =
          64 * ((m + 1) * 3 ^ (m + 1)) + 64 * 3 ^ (m + 1) := by ring
      have h15 : 15 * (m + 1) * 2 ^ (m + 1) = 15 * ((m + 1) * 2 ^ (m + 1)) := by ring
      omega
  exact hcode.program

/-- **Checked `WordRAM` subquadratic `O((n + 1) * 3 ^ n)` decider for `PermOBDDReducedNodeMCSP`**.
-/
theorem permOBDDReducedNodeCode_answers (x : MCSP.Instance) (w : ℕ)
    (hw : 2 * x.arity + 4 ≤ w) (_hfit : Fits w x.threshold) :
    (permOBDDReducedNodeCode.program outReg).Answers w (encodeMCSPWords x)
      (x ∈ PermOBDDReducedNodeMCSP) (80 * (x.arity + 1) * 3 ^ x.arity + 256) := by
  have hcode : permOBDDReducedNodeCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ PermOBDDReducedNodeMCSP) (80 * (x.arity + 1) * 3 ^ x.arity + 255) := by
    obtain ⟨y1, he1, hb1, hc1⟩ := OBDDReg.exec_canonicalizeCode x hw
    obtain ⟨y2, he2, hle, hiff⟩ := OBDDReg.exec_nodeDPCode x hw hb1 hc1
    refine ⟨y2, (he1.seq he2).mono ?_, hle, hiff⟩
    have h23 : 2 ^ x.arity ≤ 3 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
    have h23n : x.arity * 2 ^ x.arity ≤ x.arity * 3 ^ x.arity := Nat.mul_le_mul_left _ h23
    have hexp : 80 * (x.arity + 1) * 3 ^ x.arity =
        80 * (x.arity * 3 ^ x.arity) + 80 * 3 ^ x.arity := by ring
    have h7 : 7 * x.arity * 3 ^ x.arity = 7 * (x.arity * 3 ^ x.arity) := by ring
    have h26 : (26 * x.arity + 22) * 2 ^ x.arity =
        26 * (x.arity * 2 ^ x.arity) + 22 * 2 ^ x.arity := by ring
    omega
  exact hcode.program

/-! ### Section 4: `Complexity.P` transfers and constructive `levinKt` upper bounds -/

private theorem two_pow_le_length_encInstance (x : MCSP.Instance) :
    2 ^ x.arity ≤ (MCSP.encInstance x).length := by
  enc_len [MCSP.encInstance_apply, List.length_ofFn]

private theorem length_encNat_threshold_le (x : MCSP.Instance) :
    (encNat x.threshold).length ≤ (MCSP.encInstance x).length := by
  enc_len [MCSP.encInstance_apply]

private theorem inputFits_encodeMCSPWords_width (x : MCSP.Instance) :
    InputFits (4 * (MCSP.encInstance x).length + 8) (encodeMCSPWords x) := by
  have h2n : 2 ^ x.arity ≤ (MCSP.encInstance x).length := two_pow_le_length_encInstance x
  have hn_lt : x.arity < 2 ^ x.arity := Nat.lt_two_pow_self
  have hthr_len : (encNat x.threshold).length ≤ (MCSP.encInstance x).length :=
    length_encNat_threshold_le x
  set w := 4 * (MCSP.encInstance x).length + 8
  have hw_ge : 2 * x.arity + 6 ≤ w := by omega
  have hthr_lt : x.threshold < 2 ^ w := by
    have hsize : x.threshold < 2 ^ x.threshold.size := Nat.lt_size_self x.threshold
    have hlen : x.threshold.size = (encNat x.threshold).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    exact hsize.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  refine ⟨?_, ?_⟩
  · rw [encodeMCSPWords_length, fits_iff]
    have h1 : 2 ^ x.arity + 2 < 2 ^ (x.arity + 2) := by
      have := Nat.one_le_two_pow (n := x.arity); rw [pow_add]; norm_num; omega
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  · intro v hv
    simp only [encodeMCSPWords, List.mem_cons, List.mem_ofFn] at hv
    rcases hv with rfl | rfl | ⟨i, rfl⟩
    · rw [fits_iff]
      exact hn_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    · exact fits_iff.mpr hthr_lt
    · rw [fits_iff]
      have hle : (x.table i).toNat ≤ 1 := by cases x.table i <;> decide
      have hpow : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
      omega

private theorem computableInPolyTime_encodeMCSPWords :
    ComputableInPolyTime encodeMCSPWords MCSP.encInstance (encList encNat) := by
  open ComputableInPolyTime in
  have hraw : ComputableInPolyTime
      (fun x : MCSP.Instance => (List.ofFn x.table, x.threshold))
      MCSP.encInstance (encProd encBits encNat) := of_eq fun _ => rfl
  have htabBits : ComputableInPolyTime (fun x : MCSP.Instance => List.ofFn x.table)
      MCSP.encInstance encBits := (fst encBits encNat).comp hraw
  have hthr : ComputableInPolyTime (fun x : MCSP.Instance => x.threshold)
      MCSP.encInstance encNat := (snd encBits encNat).comp hraw
  have hlen : ComputableInPolyTime (fun x : MCSP.Instance => (List.ofFn x.table).length)
      MCSP.encInstance encUnary := (encoding_length encBits).comp htabBits
  have harityU : ComputableInPolyTime (fun x : MCSP.Instance => x.arity)
      MCSP.encInstance encUnary := by
    have hlog := binary_log_two.comp (unary_to_binary.comp hlen)
    convert hlog using 1
    funext x
    simp [Nat.log_pow Nat.one_lt_two]
  have harity : ComputableInPolyTime (fun x : MCSP.Instance => x.arity)
      MCSP.encInstance encNat := unary_to_binary.comp harityU
  have htabList : ComputableInPolyTime
      (fun x : MCSP.Instance => (List.ofFn x.table).map Bool.toNat)
      MCSP.encInstance (encList encNat) :=
    (map (of_finite Bool.toNat)).comp ((bits_encList_polyTime encBool).1.comp htabBits)
  have hcons := harity.cons' (hthr.cons' htabList)
  convert hcons using 1
  funext x
  simp [encodeMCSPWords, List.map_ofFn, Function.comp_def]

/-- Shared transfer from any checked polynomial-time `WordRAM` MCSP decider to
`Complexity.P MCSP.encInstance` via Cook–Reckhow simulation (`turingComputableInPolyTime_of_width`).
-/
private theorem mem_P_of_mcsp_wordRAM {r : ℕ} (p : WordRAM.Program .standard r)
    {A : Set MCSP.Instance}
    {T : MCSP.Instance → ℕ}
    (hT : PolyBounded (fun x => (MCSP.encInstance x).length) T)
    (hans : ∀ x w, 2 * x.arity + 6 ≤ w → Fits w x.threshold →
      p.Answers w (encodeMCSPWords x) (x ∈ A) (T x)) :
    A ∈ Complexity.P MCSP.encInstance := by
  classical
  let width : MCSP.Instance → ℕ := fun x => 4 * (MCSP.encInstance x).length + 8
  have hdec : p.DecidesInTime (fun _ => encodeMCSPWords) A (fun x _ => T x)
      (fun x w => 2 * x.arity + 6 ≤ w) := fun x w hw hfit =>
    hans x w hw (hfit.2 x.threshold (by simp [encodeMCSPWords]))
  have hcomp := hdec.computesInTime
  have hwidth : ComputableInPolyTime width MCSP.encInstance encUnary := by
    open ComputableInPolyTime in
    exact unary_add.comp
      ((unary_mul.comp ((const 4).prod (encoding_length MCSP.encInstance))).prod (const 8))
  have hnat : ComputableInPolyTime (fun x => if x ∈ A then 1 else 0)
      MCSP.encInstance encNat :=
    hcomp.turingComputableInPolyTime_of_width (encIn := MCSP.encInstance)
      WordRAM.checkedOp_polyTime hwidth
      (fun x => by
        have h1 := two_pow_le_length_encInstance x
        have h2 : x.arity < 2 ^ x.arity := Nat.lt_two_pow_self
        dsimp only [width]; omega)
      inputFits_encodeMCSPWords_width
      computableInPolyTime_encodeMCSPWords hT
  have hbool : ComputableInPolyTime (fun x => decide (0 < if x ∈ A then 1 else 0))
      MCSP.encInstance encBool :=
    ComputableInPolyTime.binary_lt' (.const 0) hnat
  refine ⟨fun x => decide (0 < if x ∈ A then 1 else 0), hbool, fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

private theorem polyBounded_obdd_three_pow (c : ℕ) :
    PolyBounded (fun x : MCSP.Instance => (MCSP.encInstance x).length)
      (fun x => c * (x.arity + 1) * 3 ^ x.arity + 256) := by
  refine PolyBounded.of_forall_le (c + 256) 3 fun x => ?_
  set L := (MCSP.encInstance x).length
  have h2n : 2 ^ x.arity ≤ L := two_pow_le_length_encInstance x
  have hn : x.arity + 1 ≤ L + 1 := by have := Nat.lt_two_pow_self (n := x.arity); omega
  have h3n : 3 ^ x.arity ≤ (L + 1) ^ 2 := by
    have h34 : 3 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
    have h42 : 4 ^ x.arity = (2 ^ x.arity) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq : (2 ^ x.arity) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h1 : (x.arity + 1) * 3 ^ x.arity ≤ (L + 1) ^ 3 :=
    (Nat.mul_le_mul hn h3n).trans_eq (by ring)
  have hpos : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (by omega)
  calc c * (x.arity + 1) * 3 ^ x.arity + 256
      = c * ((x.arity + 1) * 3 ^ x.arity) + 256 := by ring
    _ ≤ c * (L + 1) ^ 3 + 256 * (L + 1) ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left c h1) (by omega)
    _ = (c + 256) * (L + 1) ^ 3 := by ring

/-- **1-pass unknown-order layered OBDD-width MCSP lies in `P`**. -/
theorem permOBDDWidthMCSP_mem_P : PermOBDDWidthMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  exact mem_P_of_mcsp_wordRAM (permOBDDWidthCode.program outReg)
    (polyBounded_obdd_three_pow 64)
    (fun x w hw hfit => permOBDDWidthCode_answers x w (by omega) hfit)

/-- **1-pass unknown-order reduced OBDD node-count MCSP lies in `P`**. -/
theorem permOBDDReducedNodeMCSP_mem_P :
    PermOBDDReducedNodeMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  exact mem_P_of_mcsp_wordRAM (permOBDDReducedNodeCode.program outReg)
    (polyBounded_obdd_three_pow 80)
    (fun x w hw hfit => permOBDDReducedNodeCode_answers x w (by omega) hfit)

/-- **Checked `WordRAM` `O(2 ^ n)` coset-doubling decider for `AffineSubspaceMCSP`**. -/
theorem affineSubspaceCosetCode_answers (x : MCSP.Instance) (w : ℕ)
    (hw : x.arity + 4 ≤ w) (_hfit : Fits w x.threshold) :
    (affineSubspaceCosetCode.program outReg).Answers w (encodeMCSPWords x)
      (x ∈ AffineSubspaceMCSP) (36 * 2 ^ x.arity + 64) := by
  have hcode : affineSubspaceCosetCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ AffineSubspaceMCSP) (36 * 2 ^ x.arity + 63) :=
    AffineReg.exec_mainCode x hw
  exact hcode.program

/-- **`AffineSubspaceMCSP` lies in `UniformLinearTime` on the standard Word-RAM**. -/
theorem affineSubspaceMCSP_uniformLinearTime :
    UniformLinearTime .standard AffineSubspaceMCSP (fun _ => encodeMCSPWords)
      (fun x => 2 ^ x.arity) := by
  refine ⟨100, 4, by omega, 20, affineSubspaceCosetCode.program outReg, ?_,
    inputAdmissible_of_widthIndependent encodeMCSPWords (fun x => logWidth 4 (2 ^ x.arity))⟩
  intro x w hw hfit
  have hlog : Nat.log 2 (2 ^ x.arity) = x.arity := Nat.log_pow Nat.one_lt_two x.arity
  have hw4 : x.arity + 4 ≤ w := by
    simp only [logWidth, hlog] at hw
    omega
  have hthr : Fits w x.threshold :=
    hfit.2 x.threshold (by simp [encodeMCSPWords])
  exact (affineSubspaceCosetCode_answers x w hw4 hthr).mono (by dsimp only; omega)

/-- **Checked `WordRAM` `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot decider for
`LinearJuntaDimMCSP`**. -/
theorem linearJuntaFWHTCode_answers (x : MCSP.Instance) (w : ℕ)
    (hw : x.arity + 6 ≤ w) (_hfit : Fits w x.threshold) :
    (linearJuntaFWHTCode.program outReg).Answers w (encodeMCSPWords x)
      (x ∈ LinearJuntaDimMCSP) (44 * (x.arity + 1) * 2 ^ x.arity + 128) := by
  have hcode : linearJuntaFWHTCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ LinearJuntaDimMCSP) (44 * (x.arity + 1) * 2 ^ x.arity + 127) :=
    FWHTReg.exec_mainCode x hw
  exact hcode.program

/-- **`AffineSubspaceMCSP` lies in `P`**. -/
theorem affineSubspaceMCSP_mem_P : AffineSubspaceMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  refine mem_P_of_mcsp_wordRAM (affineSubspaceCosetCode.program outReg)
    (T := fun x => 36 * 2 ^ x.arity + 64) ?_
    (fun x w hw hfit => affineSubspaceCosetCode_answers x w (by omega) hfit)
  refine PolyBounded.of_forall_le 100 1 fun x => ?_
  have h2n : 2 ^ x.arity ≤ (MCSP.encInstance x).length := two_pow_le_length_encInstance x
  rw [pow_one]; omega

/-- **`LinearJuntaDimMCSP` lies in `P`**. -/
theorem linearJuntaDimMCSP_mem_P : LinearJuntaDimMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  refine mem_P_of_mcsp_wordRAM (linearJuntaFWHTCode.program outReg)
    (T := fun x => 44 * (x.arity + 1) * 2 ^ x.arity + 128) ?_
    (fun x w hw hfit => linearJuntaFWHTCode_answers x w (by omega) hfit)
  refine PolyBounded.of_forall_le 172 2 fun x => ?_
  set L := (MCSP.encInstance x).length
  have h2n : 2 ^ x.arity ≤ L := two_pow_le_length_encInstance x
  have hn : x.arity + 1 ≤ L + 1 := by have := Nat.lt_two_pow_self (n := x.arity); omega
  have h1 : (x.arity + 1) * 2 ^ x.arity ≤ (L + 1) ^ 2 := by
    calc (x.arity + 1) * 2 ^ x.arity
        ≤ (L + 1) * (L + 1) := Nat.mul_le_mul hn (by omega)
      _ = (L + 1) ^ 2 := by ring
  have hpos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega)
  have hmul : 44 * (x.arity + 1) * 2 ^ x.arity = 44 * ((x.arity + 1) * 2 ^ x.arity) := by ring
  omega

/-! #### Constructive `levinKt` upper bounds via padded polynomial-time decoders -/

private theorem levinKt_le_of_computableInO {α : Type} {enc : α ↪ List Bool}
    {G : α → List Bool} {T S : α → ℕ}
    (hG : ComputableInO G enc encBits T S) :
    ∃ C c : ℕ, ∀ a : α,
      levinKt (G a) ≤ ((enc a).length + c + Nat.clog 2 (C * (T a + 1)) : ℕ) := by
  obtain ⟨C, ⟨k, State, hfin, tm, htm⟩, _⟩ := hG
  obtain ⟨c_sim, hsim⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨C, c_sim, fun a => ?_⟩
  have hcomp := htm a
  have htm_le :
      (DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity (C * (T a + 1)) (G a) ≤
        ((enc a).length : ℕ∞) :=
    DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le hcomp.2.1 hcomp.1
  calc levinKt (G a)
      ≤ timeBoundedAt (C * (T a + 1)) (G a) + Nat.clog 2 (C * (T a + 1)) :=
        levinKt_le_timeBoundedAt_add _ _
    _ ≤ ((DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity (C * (T a + 1)) (G a) +
        c_sim) + Nat.clog 2 (C * (T a + 1)) :=
        add_le_add_left (hsim (C * (T a + 1)) (G a)) _
    _ ≤ (((enc a).length : ℕ∞) + c_sim) + Nat.clog 2 (C * (T a + 1)) :=
        add_le_add_left (add_le_add_left htm_le _) _
    _ = ((enc a).length + c_sim + Nat.clog 2 (C * (T a + 1)) : ℕ) := by
        rw [Nat.cast_add, Nat.cast_add]

private theorem exists_const_levinKt_le_of_pad {α : Type} {enc : α ↪ List Bool}
    {f : α × ℕ → List Bool} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd enc encUnary) encBits)
    (hν : ComputableInPolyTime ν enc encUnary) :
    ∃ C : ℕ, ∀ a : α,
      levinKt (f (a, 2 ^ ν a)) ≤ (C * ((enc a).length + ν a + 1) : ℕ) := by
  obtain ⟨C0, D, hO⟩ := hf.exists_computableInO_pad hν
  obtain ⟨C1, c_sim, hKt⟩ := levinKt_le_of_computableInO hO
  refine ⟨C1 * C0 + C1 + D + c_sim + 2, fun a => ?_⟩
  set L := (enc a).length
  set n := ν a
  have hclog : Nat.clog 2 (C1 * (C0 * 2 ^ (D * n) * (L + 1) ^ D + 1)) ≤
      (C1 * C0 + C1) + D * n + D * (L + 1) := by
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hL : (L + 1) ^ D ≤ 2 ^ (D * (L + 1)) := by
      calc (L + 1) ^ D ≤ (2 ^ (L + 1)) ^ D := Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
        _ = 2 ^ ((L + 1) * D) := (pow_mul 2 (L + 1) D).symm
        _ = 2 ^ (D * (L + 1)) := by rw [Nat.mul_comm]
    have hA : C1 * C0 + C1 ≤ 2 ^ (C1 * C0 + C1) := Nat.lt_two_pow_self.le
    have hpos1 : 1 ≤ 2 ^ (D * n) * (L + 1) ^ D :=
      Nat.mul_pos (Nat.two_pow_pos (D * n)) (Nat.pow_pos (Nat.succ_pos L))
    calc C1 * (C0 * 2 ^ (D * n) * (L + 1) ^ D + 1)
        = C1 * C0 * (2 ^ (D * n) * (L + 1) ^ D) + C1 := by ring
      _ ≤ (C1 * C0 + C1) * (2 ^ (D * n) * (L + 1) ^ D) := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right C1 hpos1) _
      _ ≤ 2 ^ (C1 * C0 + C1) * (2 ^ (D * n) * 2 ^ (D * (L + 1))) :=
          Nat.mul_le_mul hA (Nat.mul_le_mul_left _ hL)
      _ = 2 ^ ((C1 * C0 + C1) + D * n + D * (L + 1)) := by
          rw [← pow_add, ← pow_add, ← add_assoc]
  refine (hKt a).trans ?_
  exact_mod_cast (by
    have h1 : D * n + D * (L + 1) = D * (L + n + 1) := by ring
    have h2 : (C1 * C0 + C1 + D + c_sim + 2) * (L + n + 1) =
        (C1 * C0 + C1 + c_sim + 1) * (L + n + 1) + D * (L + n + 1) + (L + n + 1) := by ring
    have h3 : C1 * C0 + C1 + c_sim ≤ (C1 * C0 + C1 + c_sim + 1) * (L + n + 1) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega : L + c_sim + Nat.clog 2 (C1 * (C0 * 2 ^ (D * n) * (L + 1) ^ D + 1)) ≤
      (C1 * C0 + C1 + D + c_sim + 2) * (L + n + 1))

private abbrev OBDDWitness : Type :=
  ((List ℕ × ℕ) × List Bool) × List (List (ℕ × ℕ))

private def encOBDD : OBDDWitness ↪ List Bool :=
  encProd (encProd (encProd (encList encNat) encNat) encBits)
    (encList (encList (encProd encNat encNat)))

private def evalOBDD (ob : OBDDWitness) (idx : ℕ) : Bool :=
  let perm := ob.1.1.1
  let start := ob.1.1.2
  let accept := ob.1.2
  let layers := ob.2
  let finalState :=
    (perm.zip layers).foldl (fun state p =>
      let bit := idx.bits.getD (min perm.length p.1) false
      let pair := p.2.getD (min p.2.length state) (0, 0)
      if bit then pair.2 else pair.1) start
  accept.getD (min accept.length finalState) false

private def decodeOBDD (p : OBDDWitness × ℕ) : List Bool :=
  (List.range p.2).map fun idx => evalOBDD p.1 idx

private theorem bits_getD_eq_testBit (n j : ℕ) : n.bits.getD j false = n.testBit j := by
  induction n using Nat.binaryRec' generalizing j with
  | zero => simp [Nat.zero_testBit]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ, Nat.testBit_bit_succ]
      exact ih j

private theorem computableInPolyTime_evalOBDD :
    ComputableInPolyTime (fun p : OBDDWitness × ℕ => evalOBDD p.1 p.2)
      (encProd encOBDD encUnary) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd encOBDD encUnary
  have hob := fst encOBDD encUnary
  have hidxB := natBits.comp (unary_to_binary.comp (snd encOBDD encUnary))
  have htop := (fst (encProd (encProd (encList encNat) encNat) encBits)
    (encList (encList (encProd encNat encNat)))).comp hob
  have hlayers := (snd (encProd (encProd (encList encNat) encNat) encBits)
    (encList (encList (encProd encNat encNat)))).comp hob
  have hpermStart := (fst (encProd (encList encNat) encNat) encBits).comp htop
  have haccept := (snd (encProd (encList encNat) encNat) encBits).comp htop
  have hperm := (fst (encList encNat) encNat).comp hpermStart
  have hstart := (snd (encList encNat) encNat).comp hpermStart
  have hpermLen := (length encNat).comp hperm
  have hzip := (zip encNat (encList (encProd encNat encNat))).comp (hperm.prod hlayers)
  let encPar := encProd encBits encUnary
  let encElem := encProd encNat (encList (encProd encNat encNat))
  let stepFn : (List Bool × ℕ) → ℕ → (ℕ × List (ℕ × ℕ)) → ℕ := fun par state elem =>
    let bit := par.1.getD (min par.2 elem.1) false
    let pair := elem.2.getD (min elem.2.length state) (0, 0)
    if bit then pair.2 else pair.1
  have hstep : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encPar encNat) encElem) encNat := by
    have hpar := (fst encPar encNat).comp (fst (encProd encPar encNat) encElem)
    have hst := (snd encPar encNat).comp (fst (encProd encPar encNat) encElem)
    have helem := snd (encProd encPar encNat) encElem
    have he2 := (snd encNat (encList (encProd encNat encNat))).comp helem
    have hbit := bitsGetDWithInput ((fst encBits encUnary).comp hpar)
      (binary_min_unary' ((snd encBits encUnary).comp hpar)
        ((fst encNat (encList (encProd encNat encNat))).comp helem)) false
    have hpair := listGetDWithInput he2
      (binary_min_unary' ((length (encProd encNat encNat)).comp he2) hst) (0, 0)
    exact hbit.ite ((snd encNat encNat).comp hpair) ((fst encNat encNat).comp hpair)
  have hstate_le : ∀ (ob : OBDDWitness) (idx i : ℕ),
      (encNat (((ob.1.1.1.zip ob.2).take i).foldl
        (stepFn (idx.bits, ob.1.1.1.length)) ob.1.1.2)).length ≤ (encOBDD ob).length := by
    intro ob idx i
    have hstart_le : (encNat ob.1.1.2).length ≤ (encOBDD ob).length := by enc_len [encOBDD]
    have hstep_mem : ∀ l : List (ℕ × List (ℕ × ℕ)),
        (∀ elem ∈ l, elem.2 ∈ ob.2) → ∀ st, (encNat st).length ≤ (encOBDD ob).length →
        (encNat (l.foldl (stepFn (idx.bits, ob.1.1.1.length)) st)).length ≤
          (encOBDD ob).length := by
      intro l hl st hst
      induction l generalizing st with
      | nil => exact hst
      | cons elem rest ih =>
        apply ih (fun e he => hl e (List.mem_cons_of_mem _ he))
        have he_mem : elem.2 ∈ ob.2 := hl elem (List.mem_cons_self ..)
        dsimp only [stepFn]
        by_cases hlt : min elem.2.length st < elem.2.length
        · rw [List.getD_eq_getElem _ _ hlt]
          set pr := elem.2[min elem.2.length st]'hlt
          have h1 : (encProd encNat encNat pr).length ≤
              (encList (encProd encNat encNat) elem.2).length :=
            (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hlt))).trans
              (sum_length_le_length_encList _ elem.2)
          have h2 : (encList (encProd encNat encNat) elem.2).length ≤
              (encList (encList (encProd encNat encNat)) ob.2).length :=
            (List.le_sum_of_mem (List.mem_map_of_mem he_mem)).trans
              (sum_length_le_length_encList _ ob.2)
          have h3 : (encList (encList (encProd encNat encNat)) ob.2).length ≤
              (encOBDD ob).length := by enc_len [encOBDD]
          have hpr1 : (encNat pr.1).length ≤ (encProd encNat encNat pr).length := by enc_len
          have hpr2 : (encNat pr.2).length ≤ (encProd encNat encNat pr).length := by enc_len
          split_ifs <;> omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          split_ifs <;> simp [encNat_apply]
    exact hstep_mem _ (fun elem he => (List.of_mem_zip (List.mem_of_mem_take he)).2)
      ob.1.1.2 hstart_le
  have hfinal := foldlWith (encA := encElem) (encL := encList encElem) (encP := encPar)
    (encB := encNat) (hidxB.prod hpermLen) hzip hstart hstep
    (B := fun p : OBDDWitness × ℕ => (encOBDD p.1).length)
    ((fst encOBDD encUnary).polyBounded_length) (fun p i _ => hstate_le p.1 p.2 i)
  exact bitsGetDWithInput haccept
    (binary_min_unary' ((encoding_length encBits).comp haccept) hfinal) false

private theorem computableInPolyTime_decodeOBDD :
    ComputableInPolyTime decodeOBDD (encProd encOBDD encUnary) encBits := by
  open ComputableInPolyTime in
  have hlist : ComputableInPolyTime decodeOBDD (encProd encOBDD encUnary) (encList encBool) :=
    mapWithInput (range.comp (snd encOBDD encUnary))
      (computableInPolyTime_evalOBDD.comp
        (((fst encOBDD encUnary).comp (fst _ _)).prod (snd _ _)))
  exact (bits_encList_polyTime encBool).2.comp hlist

private def obddWitnessOf {n w : ℕ} (π : Equiv.Perm (Fin n)) (P : ReadOnceProgram n (Fin w) Bool) :
    OBDDWitness :=
  (((List.ofFn fun i : Fin n => (π i).val, P.start.val), List.ofFn fun q : Fin w => P.accept q),
    List.ofFn fun i : Fin n =>
      List.ofFn fun q : Fin w => ((P.step i q false).val, (P.step i q true).val))

private theorem decodeOBDD_obddWitnessOf (x : MCSP.Instance) {π : Equiv.Perm (Fin x.arity)}
    {P : ReadOnceProgram x.arity (Fin x.threshold) Bool}
    (hP : ∀ a : BitString x.arity, P.eval (a ∘ π) = x.function a) :
    decodeOBDD (obddWitnessOf π P, 2 ^ (obddWitnessOf π P).1.1.1.length) = List.ofFn x.table := by
  let n := x.arity
  let w := x.threshold
  let perm : List ℕ := List.ofFn fun i : Fin n => (π i).val
  let accept : List Bool := List.ofFn fun q : Fin w => P.accept q
  let layers : List (List (ℕ × ℕ)) := List.ofFn fun i : Fin n =>
    List.ofFn fun q : Fin w => ((P.step i q false).val, (P.step i q true).val)
  have hplen : (obddWitnessOf π P).1.1.1.length = n := by simp [obddWitnessOf, n]
  rw [hplen]
  apply List.ext_getElem (by simp [decodeOBDD, n])
  intro idx h1 _
  have hidx : idx < 2 ^ n := by simpa [decodeOBDD] using h1
  simp only [decodeOBDD, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let word : BitString n := decodeBit n idx ∘ π
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      ((perm.zip layers).take k).foldl (fun state p =>
        let bit := idx.bits.getD (min perm.length p.1) false
        let pair := p.2.getD (min p.2.length state) (0, 0)
        if bit then pair.2 else pair.1) P.start.val =
      (Fin.foldl k (fun s (i : Fin k) =>
        P.step ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ s
          (word ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) P.start).val := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlen_zip : (perm.zip layers).length = n := by simp [perm, layers]
      have hlt_zip : k < (perm.zip layers).length := by omega
      rw [List.take_succ_eq_append_getElem hlt_zip, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega), Fin.foldl_succ_last]
      set fk : Fin n := ⟨k, hk⟩
      set q := Fin.foldl k (fun s (i : Fin k) =>
        P.step ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ s
          (word ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)) P.start
      have hget : (perm.zip layers)[k]'hlt_zip =
          ((π fk).val, List.ofFn fun s : Fin w =>
            ((P.step fk s false).val, (P.step fk s true).val)) := by simp [perm, layers, fk]
      rw [hget]
      have hmin1 : min perm.length (π fk).val = (π fk).val :=
        Nat.min_eq_right
          ((List.length_ofFn (f := fun i : Fin n => (π i).val)).symm ▸ (π fk).isLt.le)
      have hbit : idx.bits.getD (min perm.length (π fk).val) false = word fk := by
        rw [hmin1, bits_getD_eq_testBit]
        rfl
      have hmin2 : min (List.ofFn fun s : Fin w =>
          ((P.step fk s false).val, (P.step fk s true).val)).length q.val = q.val :=
        Nat.min_eq_right ((List.length_ofFn ..).symm ▸ q.isLt.le)
      have hpair : (List.ofFn fun s : Fin w =>
          ((P.step fk s false).val, (P.step fk s true).val)).getD
          (min (List.ofFn fun s : Fin w =>
            ((P.step fk s false).val, (P.step fk s true).val)).length q.val) (0, 0) =
          ((P.step fk q false).val, (P.step fk q true).val) := by
        rw [hmin2, List.getD_eq_getElem _ _ ((List.length_ofFn ..).symm ▸ q.isLt)]
        simp
      rw [hbit, hpair]
      simp only [Fin.val_last, Fin.val_castSucc]
      change (if word fk then (P.step fk q true).val else (P.step fk q false).val) =
        (P.step fk q (word fk)).val
      cases word fk <;> rfl
  have hfinal := hfold n le_rfl
  rw [List.take_of_length_le (by simp [perm, layers])] at hfinal
  dsimp only [evalOBDD, obddWitnessOf]
  change accept.getD (min accept.length _) false = x.table ⟨idx, hidx⟩
  rw [hfinal]
  let qf : Fin w := P.finalState word
  have hacc_len : accept.length = w := List.length_ofFn
  have hmin_acc : min accept.length qf.val = qf.val :=
    Nat.min_eq_right (hacc_len.symm ▸ qf.isLt.le)
  change accept.getD (min accept.length qf.val) false = x.table ⟨idx, hidx⟩
  rw [hmin_acc, List.getD_eq_getElem _ _ (hacc_len.symm ▸ qf.isLt)]
  simp only [accept, List.getElem_ofFn]
  change P.eval (decodeBit n idx ∘ π) = x.table ⟨idx, hidx⟩
  rw [hP (decodeBit n idx), function_decodeBit x hidx]

private theorem length_encOBDD_obddWitnessOf_le {n w : ℕ} (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) :
    (encOBDD (obddWitnessOf π P)).length + (obddWitnessOf π P).1.1.1.length + 1 ≤
      128 * (w * Nat.clog 2 (w + 2) * (n + 1) + (n + 1) ^ 2) := by
  have hw_pos : 1 ≤ w := by
    have := P.start.isLt
    omega
  set Lc := Nat.clog 2 (w + 2)
  have hclog_pos : 1 ≤ Lc := by
    have h := (Nat.lt_clog_iff_pow_lt one_lt_two (x := w + 2) (y := 0)).mpr (by omega)
    omega
  let perm : List ℕ := List.ofFn fun i : Fin n => (π i).val
  let accept : List Bool := List.ofFn fun q : Fin w => P.accept q
  let layers : List (List (ℕ × ℕ)) := List.ofFn fun i : Fin n =>
    List.ofFn fun q : Fin w => ((P.step i q false).val, (P.step i q true).val)
  have hencNat_q : ∀ q : Fin w, (encNat q.val).length ≤ Lc := fun q => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact (lt_of_lt_of_le q.isLt (by omega)).trans_le (Nat.le_pow_clog one_lt_two (w + 2))
  have hencNat_i : ∀ i : Fin n, (encNat i.val).length ≤ n := fun i => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact i.isLt.trans Nat.lt_two_pow_self
  have hperm_len : (encList encNat perm).length ≤ n * (2 * n + 1) := by
    rw [length_encList]
    have hle : ∀ a ∈ perm.map (fun m => 2 * (encNat m).length + 1), a ≤ 2 * n + 1 := by
      rintro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      have := hencNat_i (π i)
      omega
    exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp [perm])
  have hlayer_len : ∀ lay ∈ layers,
      (encList (encProd encNat encNat) lay).length ≤ w * (6 * Lc + 3) := by
    rintro lay hlay
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hlay
    rw [length_encList]
    have hle : ∀ a ∈ (List.ofFn fun q : Fin w =>
        ((P.step i q false).val, (P.step i q true).val)).map
        (fun pr => 2 * (encProd encNat encNat pr).length + 1), a ≤ 6 * Lc + 3 := by
      rintro a ha
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hpr
      have h1 := hencNat_q (P.step i q false)
      have h2 := hencNat_q (P.step i q true)
      rw [length_encProd]
      dsimp only
      omega
    exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp)
  have hlayers_len : (encList (encList (encProd encNat encNat)) layers).length ≤
      n * (2 * (w * (6 * Lc + 3)) + 1) := by
    rw [length_encList]
    have hle : ∀ a ∈ layers.map (fun lay =>
        2 * (encList (encProd encNat encNat) lay).length + 1),
        a ≤ 2 * (w * (6 * Lc + 3)) + 1 := by
      rintro a ha
      obtain ⟨lay, hlay, rfl⟩ := List.mem_map.mp ha
      have := hlayer_len lay hlay
      omega
    exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp [layers])
  have hstart_len : (encNat P.start.val).length ≤ Lc := hencNat_q P.start
  have hlen_ob : (encOBDD (obddWitnessOf π P)).length =
      2 * (2 * (2 * (encList encNat perm).length + 1 + (encNat P.start.val).length) + 1 +
        (encBits accept).length) + 1 +
      (encList (encList (encProd encNat encNat)) layers).length := by
    simp only [encOBDD, obddWitnessOf, length_encProd, perm, accept, layers]
  have hplen : (obddWitnessOf π P).1.1.1.length = n := by simp [obddWitnessOf]
  have hacc_len : (encBits accept).length = w := by simp [accept]
  rw [hlen_ob, hplen, hacc_len]
  have h1 : n * (2 * n + 1) ≤ 2 * (n + 1) ^ 2 := by nlinarith
  have h2 : w ≤ w * Lc * (n + 1) := by
    have : 1 ≤ Lc * (n + 1) := Nat.mul_pos hclog_pos (Nat.succ_pos n)
    calc w = w * 1 := (Nat.mul_one w).symm
      _ ≤ w * (Lc * (n + 1)) := Nat.mul_le_mul_left w this
      _ = w * Lc * (n + 1) := (Nat.mul_assoc w Lc (n + 1)).symm
  have h3 : Lc ≤ w * Lc * (n + 1) := by
    calc Lc = 1 * Lc * 1 := by ring
      _ ≤ w * Lc * (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right Lc hw_pos) (by omega)
  have h4 : n * (2 * (w * (6 * Lc + 3)) + 1) ≤ 18 * (w * Lc * (n + 1)) + (n + 1) ^ 2 := by
    have h3w : 3 * w ≤ 3 * (w * Lc) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right w hclog_pos)
    nlinarith
  have h5 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have h6 : n ≤ (n + 1) ^ 2 := by nlinarith
  omega

/-- **Constructive `levinKt` upper bound for unknown-order OBDDs**. -/
theorem exists_const_levinKt_le_of_mem_permOBDDWidthMCSP :
    ∃ C : ℕ, ∀ x ∈ PermOBDDWidthMCSP,
      levinKt (List.ofFn x.table) ≤
        (C * (x.threshold * Nat.clog 2 (x.threshold + 2) * (x.arity + 1) +
          (x.arity + 1) ^ 2) : ℕ) := by
  have hν : ComputableInPolyTime (fun ob : OBDDWitness => ob.1.1.1.length) encOBDD encUnary := by
    open ComputableInPolyTime in
    exact (length encNat).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  obtain ⟨C0, hpad⟩ := exists_const_levinKt_le_of_pad computableInPolyTime_decodeOBDD hν
  refine ⟨C0 * 128 + 128, fun x ⟨π, P, hP⟩ => ?_⟩
  rw [← decodeOBDD_obddWitnessOf x hP]
  refine (hpad (obddWitnessOf π P)).trans ?_
  exact_mod_cast (by
    calc C0 * ((encOBDD (obddWitnessOf π P)).length + (obddWitnessOf π P).1.1.1.length + 1)
        ≤ C0 * (128 * (x.threshold * Nat.clog 2 (x.threshold + 2) * (x.arity + 1) +
            (x.arity + 1) ^ 2)) :=
          Nat.mul_le_mul_left C0 (length_encOBDD_obddWitnessOf_le π P)
      _ ≤ (C0 * 128 + 128) * (x.threshold * Nat.clog 2 (x.threshold + 2) * (x.arity + 1) +
            (x.arity + 1) ^ 2) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

private abbrev AffWitness : Type := ℕ × List (List Bool × Bool)

private def encAff : AffWitness ↪ List Bool :=
  encProd encUnary (encList (encProd encBits encBool))

private def evalAffEq (eq : List Bool × Bool) (idx : ℕ) : Bool :=
  (eq.1.zipIdx.foldl (fun acc p => acc ^^ (p.1 && idx.bits.getD p.2 false)) false) == eq.2

private def decodeAff (p : AffWitness × ℕ) : List Bool :=
  (List.range p.2).map fun idx => p.1.2.all fun eq => evalAffEq eq idx

private theorem computableInPolyTime_evalAffEq :
    ComputableInPolyTime (fun p : ℕ × (List Bool × Bool) => evalAffEq p.2 p.1)
      (encProd encUnary (encProd encBits encBool)) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd encUnary (encProd encBits encBool)
  have hbits : ComputableInPolyTime (fun p : ℕ × (List Bool × Bool) => p.1.bits) encIn encBits :=
    natBits.comp (unary_to_binary.comp (fst encUnary (encProd encBits encBool)))
  have heq1 : ComputableInPolyTime (fun p : ℕ × (List Bool × Bool) => p.2.1) encIn encBits :=
    (fst encBits encBool).comp (snd encUnary (encProd encBits encBool))
  have heq2 : ComputableInPolyTime (fun p : ℕ × (List Bool × Bool) => p.2.2) encIn encBool :=
    (snd encBits encBool).comp (snd encUnary (encProd encBits encBool))
  have hzip : ComputableInPolyTime (fun p : ℕ × (List Bool × Bool) => p.2.1.zipIdx) encIn
      (encList (encProd encBool encUnary)) :=
    (zipIdx encBool).comp ((bits_encList_polyTime encBool).1.comp heq1)
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × Bool) × (Bool × ℕ) => q.1.2 ^^ (q.2.1 && q.1.1.getD q.2.2 false))
      (encProd (encProd encBits encBool) (encProd encBool encUnary)) encBool := by
    let encQ := encProd (encProd encBits encBool) (encProd encBool encUnary)
    have hpar : ComputableInPolyTime (fun q : (List Bool × Bool) × (Bool × ℕ) => q.1.1) encQ
        encBits := (fst encBits encBool).comp (fst _ _)
    have hacc : ComputableInPolyTime (fun q : (List Bool × Bool) × (Bool × ℕ) => q.1.2) encQ
        encBool := (snd encBits encBool).comp (fst _ _)
    have hb1 : ComputableInPolyTime (fun q : (List Bool × Bool) × (Bool × ℕ) => q.2.1) encQ
        encBool := (fst encBool encUnary).comp (snd _ _)
    have hj : ComputableInPolyTime (fun q : (List Bool × Bool) × (Bool × ℕ) => q.2.2) encQ
        encUnary := (snd encBool encUnary).comp (snd _ _)
    have hbit := bitsGetDWithInput hpar hj false
    have hconj : ComputableInPolyTime
        (fun q : (List Bool × Bool) × (Bool × ℕ) => q.2.1 && q.1.1.getD q.2.2 false) encQ encBool :=
      (of_finite (fun r : Bool × Bool => r.1 && r.2)).comp (hb1.prod hbit)
    exact (of_finite (fun r : Bool × Bool => r.1 ^^ r.2)).comp (hacc.prod hconj)
  let stepAff : List Bool → Bool → (Bool × ℕ) → Bool :=
    fun bits acc r => acc ^^ (r.1 && bits.getD r.2 false)
  have hfold : ComputableInPolyTime
      (fun p : ℕ × (List Bool × Bool) => p.2.1.zipIdx.foldl (stepAff p.1.bits) false)
      encIn encBool :=
    foldlWith (encA := encProd encBool encUnary) (encL := encList (encProd encBool encUnary))
      (encP := encBits) (encB := encBool) (step := stepAff) hbits hzip (const false) hstep
      (B := fun _ => 1) (PolyBounded.of_forall_le 1 0 fun _ => by simp)
      (fun _ _ _ => by simp [encBool_apply])
  exact hfold.beq heq2

private theorem computableInPolyTime_decodeAff :
    ComputableInPolyTime decodeAff (encProd encAff encUnary) encBits := by
  open ComputableInPolyTime in
  let encP := encProd (encProd encAff encUnary) encUnary
  have hall : ComputableInPolyTime
      (fun p : (AffWitness × ℕ) × ℕ => p.1.1.2.all fun eq => evalAffEq eq p.2)
      encP encBool :=
    allWith (encIn := encP) (encP := encUnary) (encA := encProd encBits encBool)
      computableInPolyTime_evalAffEq
      (snd (encProd encAff encUnary) encUnary)
      ((snd encUnary (encList (encProd encBits encBool))).comp
        ((fst encAff encUnary).comp (fst _ _)))
  have hlist : ComputableInPolyTime decodeAff (encProd encAff encUnary) (encList encBool) :=
    mapWithInput (range.comp (snd encAff encUnary)) hall
  exact (bits_encList_polyTime encBool).2.comp hlist

private theorem foldl_zipIdx_eq_dotProduct {n : ℕ} (h : BitString n) (idx : ℕ) :
    (List.ofFn h).zipIdx.foldl (fun acc p => acc ^^ (p.1 && idx.bits.getD p.2 false)) false =
      h ⬝ᵥ decodeBit n idx := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n),
      (((List.ofFn h).zipIdx).take m).foldl
        (fun acc p => acc ^^ (p.1 && idx.bits.getD p.2 false)) false =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), h i * decodeBit n idx i := by
    intro m hm
    induction m with
    | zero => simp [Bool.zero_eq_false]
    | succ m ih =>
      have hlen : ((List.ofFn h).zipIdx).length = n := by simp
      have hlt : m < ((List.ofFn h).zipIdx).length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega)]
      set fm : Fin n := ⟨m, hm⟩
      have hget : ((List.ofFn h).zipIdx)[m]'hlt = (h fm, m) := by simp [fm]
      rw [hget, bits_getD_eq_testBit]
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < m + 1) =
          insert fm (Finset.univ.filter fun i : Fin n => i.val < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun hi => if him : i.val = m then Or.inl (Fin.ext him) else Or.inr (by omega),
          fun h => h.elim (fun he => he ▸ Nat.lt_succ_self m) (fun hi => by omega)⟩
      rw [hfilt, Finset.sum_insert (by simp [fm])]
      change _ + (h fm * decodeBit n idx fm) = h fm * decodeBit n idx fm + _
      rw [add_comm]
  have hall := haux n le_rfl
  rw [List.take_of_length_le (by simp), Finset.filter_eq_self.mpr fun i _ => i.isLt] at hall
  exact hall

/-- **Constructive `levinKt` upper bound for affine subspaces**. -/
theorem exists_const_levinKt_le_of_mem_affineSubspaceMCSP :
    ∃ C : ℕ, ∀ x ∈ AffineSubspaceMCSP,
      levinKt (List.ofFn x.table) ≤ (C * (x.threshold + 1) * (x.arity + 1) : ℕ) := by
  have hν : ComputableInPolyTime (fun w : AffWitness => w.1) encAff encUnary :=
    ComputableInPolyTime.fst encUnary _
  obtain ⟨C0, hpad⟩ := exists_const_levinKt_le_of_pad computableInPolyTime_decodeAff hν
  refine ⟨C0 * 32 + 32, fun x ⟨A, ⟨v₀, hv₀⟩, hcod, hiff⟩ => ?_⟩
  let n := x.arity
  let W : Submodule Bool (BitString n) := BitString.orthogonal A.direction
  have hdimW : Module.finrank Bool W = n - Module.finrank Bool A.direction := by
    have h := BitString.finrank_orthogonal_add_finrank_bool A.direction
    change Module.finrank Bool W + Module.finrank Bool A.direction = Fintype.card (Fin n) at h
    rw [Fintype.card_fin] at h
    omega
  set k := Module.finrank Bool W
  have hk_le : k ≤ x.threshold := by omega
  let WZ := BitString.submoduleZModIso (Fin n) W
  have hdimWZ : Module.finrank (ZMod 2) WZ = k := BitString.finrank_submoduleZModIso W
  let B := Module.finBasis (ZMod 2) WZ
  let hVec : Fin k → BitString n := fun j =>
    (BitString.toZModSpace (Fin n)).symm (B (Fin.cast hdimWZ.symm j)).val
  have hspan_W : ∀ a : BitString n, a ∈ A.direction ↔ ∀ j : Fin k, hVec j ⬝ᵥ a = 0 := by
    intro a
    rw [← BitString.orthogonal_orthogonal_bool A.direction, BitString.mem_orthogonal]
    refine ⟨fun hall j => hall (hVec j) (BitString.mem_submoduleZModIso.mp (B _).property),
      fun hall y hy => ?_⟩
    have hyZ : BitString.toZModSpace (Fin n) y ∈ WZ :=
      BitString.toZModSpace_mem_submoduleZModIso.mpr hy
    have hval : BitString.toZModSpace (Fin n) y =
        ∑ r, B.repr ⟨BitString.toZModSpace (Fin n) y, hyZ⟩ r • (B r).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (B.sum_repr ⟨BitString.toZModSpace (Fin n) y, hyZ⟩).symm
    apply BitString.bitEquiv.symm.injective
    rw [← BitString.toZModSpace_dotProduct, hval, sum_dotProduct, map_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [smul_dotProduct]
    have hBj : (B r).val = BitString.toZModSpace (Fin n) (hVec (Fin.cast hdimWZ r)) := by
      dsimp only [hVec]
      rw [(BitString.toZModSpace (Fin n)).apply_symm_apply]
      simp
    rw [hBj, BitString.toZModSpace_dotProduct, hall (Fin.cast hdimWZ r), map_zero, smul_zero]
  let eqs : List (List Bool × Bool) := List.ofFn fun j : Fin k => (List.ofFn (hVec j), hVec j ⬝ᵥ v₀)
  let wit : AffWitness := (n, eqs)
  have hdec_eq : decodeAff (wit, 2 ^ wit.1) = List.ofFn x.table := by
    apply List.ext_getElem (by simp [decodeAff, wit, n])
    intro idx h1 _
    have hidx : idx < 2 ^ n := by simpa [decodeAff, wit] using h1
    simp only [decodeAff, wit, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hiff_eq : (eqs.all fun eq => evalAffEq eq idx) = true ↔ x.table ⟨idx, hidx⟩ = true := by
      rw [← function_decodeBit x hidx, hiff (decodeBit n idx), List.all_eq_true]
      have hAmem : decodeBit n idx ∈ A ↔ decodeBit n idx + v₀ ∈ A.direction := by
        conv_lhs => rw [(AffineSubspace.mk'_eq (p := v₀) hv₀).symm]
        rw [AffineSubspace.mem_mk', bitString_vsub_eq_add]
      rw [hAmem, hspan_W]
      simp only [eqs, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, evalAffEq,
        beq_iff_eq, foldl_zipIdx_eq_dotProduct]
      refine forall_congr' fun j => ?_
      rw [dotProduct_add]
      cases hVec j ⬝ᵥ decodeBit n idx <;> cases hVec j ⬝ᵥ v₀ <;> decide
    cases hL : eqs.all fun eq => evalAffEq eq idx <;> cases hR : x.table ⟨idx, hidx⟩ <;> simp_all
  have hwit_len : (encAff wit).length + wit.1 + 1 ≤ 32 * (x.threshold + 1) * (n + 1) := by
    have heqs_len : (encList (encProd encBits encBool) eqs).length ≤ k * (4 * n + 5) := by
      rw [length_encList]
      have hle : ∀ a ∈ eqs.map (fun eq => 2 * (encProd encBits encBool eq).length + 1),
          a ≤ 4 * n + 5 := by
        rintro a ha
        obtain ⟨eq, heq, rfl⟩ := List.mem_map.mp ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp heq
        simp only [length_encProd, encBits_apply, encBool_apply, List.length_ofFn,
          List.length_singleton]
        omega
      exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp [eqs])
    have hlen_wit : (encAff wit).length =
        2 * n + 1 + (encList (encProd encBits encBool) eqs).length := by
      simp only [encAff, wit, length_encProd, encUnary_apply, List.length_replicate]
    rw [hlen_wit]
    dsimp only [wit]
    have h1 : k * (4 * n + 5) ≤ x.threshold * (5 * (n + 1)) := Nat.mul_le_mul hk_le (by omega)
    nlinarith
  rw [← hdec_eq]
  refine (hpad wit).trans ?_
  exact_mod_cast (by
    calc C0 * ((encAff wit).length + wit.1 + 1)
        ≤ C0 * (32 * (x.threshold + 1) * (n + 1)) := Nat.mul_le_mul_left C0 hwit_len
      _ ≤ (C0 * 32 + 32) * (x.threshold + 1) * (n + 1) := by nlinarith)

end Cslib.MCSP
