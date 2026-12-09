/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Arborescence
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Matrix.Mul

import CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.TypeStar

/-!
# De Bruijn Universal Cycles and Martin–Ford's Lex-Smallest Sequence

Computable formalization over exact integer and natural-number arithmetic of:

1. **Flye Sainte-Marie–de Bruijn digraphs and exact universal-cycle counts**
   (C. Flye Sainte-Marie 1894; N. G. de Bruijn 1946; T. van Aardenne-Ehrenfest and
   N. G. de Bruijn 1951): big-endian base-`k` encoding `finWordBaseEquiv`, `k`-regularity and the
   adjacency power law `A ^ (n - 1) = J` of `deBruijnDigraph k n` via
   `Cslib.Multidigraph.arcMatrix`, exact spanning in-arborescence count `k ^ (k ^ (n - 1) - n)` for
   all `1 ≤ k, 1 ≤ n` (bridged publicly to `Cslib.Multidigraph.IsInArborescence` via
   `deBruijnInArbEquivMultidigraph`), and exact zero-anchored
   `((k - 1)!) ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n)` and unanchored `(k!) ^ (k ^ (n - 1))`
   cyclic de Bruijn sequence counts.
2. **Martin–Ford lexicographically smallest cyclic de Bruijn sequence** (M. H. Martin 1934;
   L. R. Ford Jr. 1957): computable rotor construction `martinFordDeBruijn` and its strict
   lexicographic minimality among all cyclic de Bruijn sequences for all `1 ≤ k, 1 ≤ n`.

## Relationship to Existing Modules

* Directly reuses `CslibFrontier.Foundations.Combinatorics.Multidigraph.Arborescence`
  (`Cslib.Multidigraph.arcMatrix`,
  `Cslib.Multidigraph.det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence`) and
  `CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic`
  (`Cslib.Multidigraph.IsInArborescence`, publicly bridged via `deBruijnInArbEquivMultidigraph`),
  and privately reuses `CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST`
  (`Cslib.Multidigraph.natCard_isEulerianCircuit`) without re-exporting BEST or directed
  matrix-tree theorems.
* Disjoint from `CslibFrontier.Foundations.Combinatorics.PolyaRedfieldAndChenFoxLyndon`, which
  treats orbit-counting, Moreau–Witt necklaces, and Chen–Fox–Lyndon factorization rather than
  de Bruijn universal cycles or Martin–Ford sequences.

## Main definitions

* `Cslib.Combinatorics.DeBruijnUniversalCycles.cyclicWindow`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.IsCyclicDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.instDecidableIsCyclicDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.IsZeroAnchoredDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.instDecidableIsZeroAnchoredDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.finWordBaseEquiv`: cyclic windows, de Bruijn
  predicates, decidability instances, and big-endian base-`k` encoding.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.FinWordDigraph`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.wordOutDeg`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.wordInDeg`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.wordArbParent`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.DeBruijnInArborescence`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.instFintypeDeBruijnInArborescence`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnInArbEquivMultidigraph`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.martinFordDeBruijn`: finite multi-arc digraphs,
  converging spanning in-arborescences bridged to `Cslib.Multidigraph.IsInArborescence`, de Bruijn
  digraphs, and Martin–Ford's sequence.

## Main results

* `Cslib.Combinatorics.DeBruijnUniversalCycles.finWordBaseEquiv_zero`: all-zero words encode to
  `0`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.isCyclicDeBruijnSeq_iff_existsUnique_window`:
  unique cyclic-window characterization of cyclic de Bruijn sequences.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_regular`: `k`-regularity of
  `deBruijnDigraph k n`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_arcMatrix_pow`: adjacency power
  law `arcMatrix ^ (n - 1) = J`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_inArbCount`: spanning
  in-arborescence count `k ^ (k ^ (n - 1) - n)` for all `1 ≤ k, 1 ≤ n`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph_natCard_isInArborescence`: direct
  `Cslib.Multidigraph.IsInArborescence` cardinality transport via `deBruijnInArbEquivMultidigraph`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.card_isZeroAnchoredDeBruijnSeq`: Flye
  Sainte-Marie–de Bruijn exact zero-anchored universal-cycle count.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.card_isCyclicDeBruijnSeq`: Flye
  Sainte-Marie–de Bruijn exact unanchored cyclic de Bruijn sequence count.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.martinFordDeBruijn_is_lex_smallest`:
  zero-anchoring and strict lexicographic minimality of `martinFordDeBruijn`.

## References

* C. Flye Sainte-Marie, *Solution to question nr. 48*, L'Intermédiaire des Mathématiciens 1
  (1894).
* M. H. Martin, *A problem in arrangements*, Bull. Amer. Math. Soc. 40 (1934).
* N. G. de Bruijn, *A combinatorial problem*, Indag. Math. 8 (1946).
* T. van Aardenne-Ehrenfest and N. G. de Bruijn, *Circuits and trees in oriented linear graphs*,
  Simon Stevin 28 (1951).
* L. R. Ford Jr., *A cyclic arrangement of m-tuples*, Report P-922, RAND Corporation (1957).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.DeBruijnUniversalCycles

open scoped BigOperators

/-! ### 1. Flye Sainte-Marie–de Bruijn (1894/1946) digraphs, universal cycles, & Martin–Ford -/

/-- Length-`n` cyclic window starting at position `i` of a cyclic word `w : Fin (k ^ n) → Fin k`. -/
@[expose] def cyclicWindow (k n : ℕ) (hk : 1 ≤ k) (w : Fin (k ^ n) → Fin k)
    (i : Fin (k ^ n)) (j : Fin n) : Fin k :=
  w ⟨(i.val + j.val) % k ^ n, Nat.mod_lt _ (Nat.pow_pos hk)⟩

/-- Cyclic `k`-ary de Bruijn sequence of order `n`: all `k ^ n` cyclic length-`n` windows are
pairwise distinct. -/
@[expose] def IsCyclicDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k) (w : Fin (k ^ n) → Fin k) : Prop :=
  Function.Injective (cyclicWindow k n hk w)

/-- Computable decidability of `IsCyclicDeBruijnSeq`. -/
instance instDecidableIsCyclicDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) : Decidable (IsCyclicDeBruijnSeq k n hk w) :=
  inferInstanceAs (Decidable (Function.Injective (cyclicWindow k n hk w)))

/-- Zero-anchored cyclic de Bruijn sequence starting with `0 ^ n`. -/
@[expose] def IsZeroAnchoredDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) : Prop :=
  IsCyclicDeBruijnSeq k n hk w ∧
    cyclicWindow k n hk w ⟨0, Nat.pow_pos hk⟩ = fun _ => ⟨0, hk⟩

/-- Computable decidability of `IsZeroAnchoredDeBruijnSeq`. -/
instance instDecidableIsZeroAnchoredDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) : Decidable (IsZeroAnchoredDeBruijnSeq k n hk w) :=
  inferInstanceAs (Decidable (IsCyclicDeBruijnSeq k n hk w ∧
    cyclicWindow k n hk w ⟨0, Nat.pow_pos hk⟩ = fun _ => ⟨0, hk⟩))

/-! #### Private base-`k` big-endian encoding lemmas -/

private theorem finWordBase_sum_succ (k d : ℕ) (u : Fin (d + 1) → Fin k) :
    (∑ j : Fin (d + 1), (u j).val * k ^ (d + 1 - 1 - j.val)) =
      (u 0).val * k ^ d + ∑ j : Fin d, (u j.succ).val * k ^ (d - 1 - j.val) := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp : d + 1 - 1 - j.succ.val = d - 1 - j.val := by
    simp only [Fin.val_succ]
    omega
  rw [hexp]

private theorem finWordBase_sum_castSucc (k d : ℕ) (u : Fin (d + 1) → Fin k) :
    (∑ j : Fin (d + 1), (u j).val * k ^ (d + 1 - 1 - j.val)) =
      (∑ j : Fin d, (u j.castSucc).val * k ^ (d - 1 - j.val)) * k + (u (Fin.last d)).val := by
  rw [Fin.sum_univ_castSucc, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < d := j.is_lt
    have hexp : d + 1 - 1 - j.castSucc.val = (d - 1 - j.val) + 1 := by
      simp only [Fin.val_castSucc]
      omega
    rw [hexp, pow_succ, mul_assoc]
  · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]

private theorem finWordBase_val_lt (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (u : Fin d → Fin k), (∑ j : Fin d, (u j).val * k ^ (d - 1 - j.val)) < k ^ d
  | 0, _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Nat.zero_lt_one]
  | d + 1, u => by
    rw [finWordBase_sum_succ]
    have htail := finWordBase_val_lt k hk d (fun j => u j.succ)
    have h0 : (u 0).val + 1 ≤ k := (u 0).is_lt
    calc
      (u 0).val * k ^ d + ∑ j : Fin d, (u j.succ).val * k ^ (d - 1 - j.val)
          < (u 0).val * k ^ d + k ^ d := Nat.add_lt_add_left htail _
      _ = ((u 0).val + 1) * k ^ d := by ring
      _ ≤ k * k ^ d := Nat.mul_le_mul_right _ h0
      _ = k ^ (d + 1) := by rw [pow_succ']

private theorem finWordBase_left_inv (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (u : Fin d → Fin k) (j : Fin d),
      ((∑ i : Fin d, (u i).val * k ^ (d - 1 - i.val)) / k ^ (d - 1 - j.val)) % k = (u j).val
  | 0, _, j => Fin.elim0 j
  | d + 1, u, j => by
    rw [finWordBase_sum_castSucc]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (u (Fin.last d)).is_lt]
    · have hj' : j'.val < d := j'.is_lt
      have hexp : d + 1 - 1 - j'.castSucc.val = (d - 1 - j'.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv :
          ((∑ i : Fin d, (u i.castSucc).val * k ^ (d - 1 - i.val)) * k + (u (Fin.last d)).val) /
            k = ∑ i : Fin d, (u i.castSucc).val * k ^ (d - 1 - i.val) := by
        rw [mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt (u (Fin.last d)).is_lt, add_zero]
      rw [hdiv]
      exact finWordBase_left_inv k hk d (fun i => u i.castSucc) j'

private theorem finWordBase_right_inv (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (x : ℕ), x < k ^ d →
      (∑ j : Fin d, ((x / k ^ (d - 1 - j.val)) % k) * k ^ (d - 1 - j.val)) = x
  | 0, x, hx => by
    simp only [pow_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | d + 1, x, hx => by
    rw [Fin.sum_univ_castSucc]
    have hlast :
        ((x / k ^ (d + 1 - 1 - (Fin.last d).val)) % k) * k ^ (d + 1 - 1 - (Fin.last d).val) =
          x % k := by
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    have hinit :
        (∑ j : Fin d,
            ((x / k ^ (d + 1 - 1 - j.castSucc.val)) % k) * k ^ (d + 1 - 1 - j.castSucc.val)) =
          (∑ j : Fin d, (((x / k) / k ^ (d - 1 - j.val)) % k) * k ^ (d - 1 - j.val)) * k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val < d := j.is_lt
      have hexp : d + 1 - 1 - j.castSucc.val = (d - 1 - j.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    have hdiv_lt : x / k < k ^ d := by
      rw [Nat.div_lt_iff_lt_mul hk]
      rwa [← pow_succ]
    rw [hinit, hlast, finWordBase_right_inv k hk d (x / k) hdiv_lt, mul_comm, Nat.div_add_mod]

/-- Computable big-endian base-`k` encoding `(Fin d → Fin k) ≃ Fin (k ^ d)` for `1 ≤ k`. -/
@[expose] def finWordBaseEquiv (k d : ℕ) (hk : 1 ≤ k) : (Fin d → Fin k) ≃ Fin (k ^ d) where
  toFun u :=
    ⟨∑ j : Fin d, (u j).val * k ^ (d - 1 - j.val), by exact finWordBase_val_lt k hk d u⟩
  invFun x j := ⟨(x.val / k ^ (d - 1 - j.val)) % k, Nat.mod_lt _ hk⟩
  left_inv u := by
    funext j
    exact Fin.ext (finWordBase_left_inv k hk d u j)
  right_inv x := by
    exact Fin.ext (finWordBase_right_inv k hk d x.val x.is_lt)

/-- Computable finite multi-arc digraph on `Fin n` with arc set `Fin m`. -/
@[ext] structure FinWordDigraph (n m : ℕ) where
  /-- Source vertex of each arc. -/
  tail : Fin m → Fin n
  /-- Target vertex of each arc. -/
  head : Fin m → Fin n
  deriving DecidableEq

/-- Out-degree of vertex `v` in `D : FinWordDigraph n m`. -/
@[expose] def wordOutDeg {n m : ℕ} (D : FinWordDigraph n m) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun e => D.tail e = v).card

/-- In-degree of vertex `v` in `D : FinWordDigraph n m`. -/
@[expose] def wordInDeg {n m : ℕ} (D : FinWordDigraph n m) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun e => D.head e = v).card

/-- Parent step induced by a non-root outgoing-arc choice `f` toward root `r`. -/
@[expose] def wordArbParent {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n)
    (f : {v : Fin n // v ≠ r} → Fin m) (v : Fin n) : Fin n :=
  if h : v = r then r else D.head (f ⟨v, h⟩)

/-- Spanning in-arborescence of `D` converging to root `r : Fin n`. -/
@[ext] structure DeBruijnInArborescence {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n) where
  /-- Unique outgoing arc assigned to each non-root vertex. -/
  arc : {v : Fin n // v ≠ r} → Fin m
  /-- Each chosen arc originates at its vertex. -/
  tail_eq : ∀ v : {v : Fin n // v ≠ r}, D.tail (arc v) = v.val
  /-- Iterated parent pointers reach `r`. -/
  converges : ∀ v : Fin n, (wordArbParent D r arc)^[n] v = r
  deriving DecidableEq

/-- Computable `Fintype` instance on `DeBruijnInArborescence D r`. -/
instance instFintypeDeBruijnInArborescence {n m : ℕ} (D : FinWordDigraph n m)
    (r : Fin n) : Fintype (DeBruijnInArborescence D r) :=
  Fintype.ofEquiv
    { f : {v : Fin n // v ≠ r} → Fin m //
        (∀ v : {v : Fin n // v ≠ r}, D.tail (f v) = v.val) ∧
        (∀ v : Fin n, (wordArbParent D r f)^[n] v = r) }
    { toFun := fun ⟨f, htail, hconv⟩ => ⟨f, htail, hconv⟩
      invFun := fun T => ⟨T.arc, T.tail_eq, T.converges⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Computable `k`-ary order-`n` de Bruijn digraph on `k ^ (n - 1)` vertices and `k ^ n` arcs. -/
@[expose] def deBruijnDigraph (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    FinWordDigraph (k ^ (n - 1)) (k ^ n) where
  tail e := finWordBaseEquiv k (n - 1) hk fun j =>
    (finWordBaseEquiv k n hk).symm e ⟨j.val, Nat.lt_of_lt_of_le j.is_lt (Nat.sub_le n 1)⟩
  head e := finWordBaseEquiv k (n - 1) hk fun j =>
    (finWordBaseEquiv k n hk).symm e
      ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.is_lt 1) (Nat.sub_add_cancel hn).le⟩

/-! #### Private de Bruijn arc arithmetic, regularity, and `A ^ (n - 1) = J` -/

private theorem pow_sub_one_mul (k n : ℕ) (hn : 1 ≤ n) : k ^ (n - 1) * k = k ^ n := by
  conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]

private theorem finWordBase_sum_recast (k n : ℕ) (hn : 1 ≤ n) (u : Fin n → Fin k) :
    (∑ j : Fin n, (u j).val * k ^ (n - 1 - j.val)) =
      ∑ j : Fin ((n - 1) + 1), (u ⟨j.val, by omega⟩).val * k ^ ((n - 1) + 1 - 1 - j.val) := by
  have hcast : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  refine Fintype.sum_equiv (finCongr hcast) _ _ fun j => ?_
  simp only [finCongr_apply, Fin.val_cast, Nat.add_sub_cancel]

private theorem deBruijn_tail_val (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (e : Fin (k ^ n)) :
    ((deBruijnDigraph k n hk hn).tail e).val = e.val / k := by
  have h1 : (finWordBaseEquiv k n hk ((finWordBaseEquiv k n hk).symm e)).val = e.val :=
    congrArg Fin.val ((finWordBaseEquiv k n hk).apply_symm_apply e)
  set u := (finWordBaseEquiv k n hk).symm e
  have he_eq : e.val = ((deBruijnDigraph k n hk hn).tail e).val * k +
      (u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val := by
    rw [← h1]
    change (∑ j : Fin n, (u j).val * k ^ (n - 1 - j.val)) = _
    rw [finWordBase_sum_recast k n hn u, finWordBase_sum_castSucc]
    rfl
  rw [he_eq, mul_comm _ k, Nat.mul_add_div hk,
    Nat.div_eq_of_lt (u ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).is_lt, add_zero]

private theorem deBruijn_head_val (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (e : Fin (k ^ n)) :
    ((deBruijnDigraph k n hk hn).head e).val = e.val % k ^ (n - 1) := by
  have h1 : (finWordBaseEquiv k n hk ((finWordBaseEquiv k n hk).symm e)).val = e.val :=
    congrArg Fin.val ((finWordBaseEquiv k n hk).apply_symm_apply e)
  set u := (finWordBaseEquiv k n hk).symm e
  have he_eq : e.val =
      (u ⟨0, hn⟩).val * k ^ (n - 1) + ((deBruijnDigraph k n hk hn).head e).val := by
    rw [← h1]
    change (∑ j : Fin n, (u j).val * k ^ (n - 1 - j.val)) = _
    rw [finWordBase_sum_recast k n hn u, finWordBase_sum_succ]
    rfl
  rw [he_eq, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt ((deBruijnDigraph k n hk hn).head e).is_lt]

private theorem deBruijn_last_digit_val (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (e : Fin (k ^ n)) :
    ((finWordBaseEquiv k n hk).symm e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).val = e.val % k := by
  simp only [finWordBaseEquiv, Equiv.coe_fn_symm_mk, Nat.sub_self, pow_zero, Nat.div_one]

private def deBruijnAppendArc (k n : ℕ) (_hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) (c : Fin k) : Fin (k ^ n) :=
  ⟨v.val * k + c.val, by
    calc
      v.val * k + c.val < v.val * k + k := Nat.add_lt_add_left c.is_lt _
      _ = (v.val + 1) * k := by ring
      _ ≤ k ^ (n - 1) * k := Nat.mul_le_mul_right k v.is_lt
      _ = k ^ n := pow_sub_one_mul k n hn⟩

private theorem deBruijn_tail_appendArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) (c : Fin k) :
    (deBruijnDigraph k n hk hn).tail (deBruijnAppendArc k n hk hn v c) = v := by
  apply Fin.ext
  rw [deBruijn_tail_val, deBruijnAppendArc]
  dsimp only
  rw [mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.is_lt, add_zero]

private theorem deBruijn_appendArc_eq_of_tail (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (e : Fin (k ^ n)) :
    deBruijnAppendArc k n hk hn ((deBruijnDigraph k n hk hn).tail e)
      ((finWordBaseEquiv k n hk).symm e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) = e := by
  apply Fin.ext
  simp only [deBruijnAppendArc, deBruijn_tail_val]
  rw [deBruijn_last_digit_val k n hk hn e, mul_comm, Nat.div_add_mod]

private theorem deBruijn_outDeg_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    wordOutDeg (deBruijnDigraph k n hk hn) v = k := by
  unfold wordOutDeg
  have hset :
      ((Finset.univ : Finset (Fin (k ^ n))).filter
        fun e => (deBruijnDigraph k n hk hn).tail e = v) =
      (Finset.univ : Finset (Fin k)).image (deBruijnAppendArc k n hk hn v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      refine ⟨(finWordBaseEquiv k n hk).symm e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, ?_⟩
      rw [← ht]
      exact deBruijn_appendArc_eq_of_tail k n hk hn e
    · rintro ⟨c, rfl⟩
      exact deBruijn_tail_appendArc k n hk hn v c
  rw [hset, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro c₁ c₂ h
    have hv := congrArg Fin.val h
    simp only [deBruijnAppendArc] at hv
    exact Fin.ext (by omega)

private def deBruijnPrependArc (k n : ℕ) (_hk : 1 ≤ k) (hn : 1 ≤ n)
    (c : Fin k) (v : Fin (k ^ (n - 1))) : Fin (k ^ n) :=
  ⟨c.val * k ^ (n - 1) + v.val, by
    calc
      c.val * k ^ (n - 1) + v.val < c.val * k ^ (n - 1) + k ^ (n - 1) :=
        Nat.add_lt_add_left v.is_lt _
      _ = (c.val + 1) * k ^ (n - 1) := by ring
      _ ≤ k * k ^ (n - 1) := Nat.mul_le_mul_right _ c.is_lt
      _ = k ^ n := by rw [mul_comm, pow_sub_one_mul k n hn]⟩

private theorem deBruijn_head_prependArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (c : Fin k) (v : Fin (k ^ (n - 1))) :
    (deBruijnDigraph k n hk hn).head (deBruijnPrependArc k n hk hn c v) = v := by
  apply Fin.ext
  rw [deBruijn_head_val, deBruijnPrependArc, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt v.is_lt]

private theorem deBruijn_inDeg_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    wordInDeg (deBruijnDigraph k n hk hn) v = k := by
  unfold wordInDeg
  have hset :
      ((Finset.univ : Finset (Fin (k ^ n))).filter
        fun e => (deBruijnDigraph k n hk hn).head e = v) =
      (Finset.univ : Finset (Fin k)).image (fun c => deBruijnPrependArc k n hk hn c v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hh
      have hq : e.val / k ^ (n - 1) < k := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hk), mul_comm, pow_sub_one_mul k n hn]
        exact e.is_lt
      refine ⟨⟨e.val / k ^ (n - 1), hq⟩, ?_⟩
      apply Fin.ext
      simp only [deBruijnPrependArc, ← hh, deBruijn_head_val]
      rw [mul_comm, Nat.div_add_mod]
    · rintro ⟨c, rfl⟩
      exact deBruijn_head_prependArc k n hk hn c v
  rw [hset, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro c₁ c₂ h
    have hv := congrArg Fin.val h
    simp only [deBruijnPrependArc] at hv
    have hpos : 0 < k ^ (n - 1) := Nat.pow_pos hk
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (by omega))

private theorem deBruijn_adj_entry_of_two_le (k n : ℕ) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (u v : Fin (k ^ (n - 1))) :
    Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
        (deBruijnDigraph k n hk (by omega)).head ℤ u v =
      if ∀ j : Fin (n - 2),
          (finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + 1, by omega⟩ =
            (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, by omega⟩
      then 1 else 0 := by
  have hn : 1 ≤ n := by omega
  rw [Cslib.Multidigraph.arcMatrix_apply]
  set U := (finWordBaseEquiv k (n - 1) hk).symm u
  set V := (finWordBaseEquiv k (n - 1) hk).symm v
  split_ifs with hmatch
  · let w : Fin n → Fin k := fun i =>
      if hi : i.val < n - 1 then U ⟨i.val, hi⟩ else V ⟨n - 2, by omega⟩
    let e₀ : Fin (k ^ n) := finWordBaseEquiv k n hk w
    have hfilt :
        ((Finset.univ : Finset (Fin (k ^ n))).filter fun e =>
            (deBruijnDigraph k n hk hn).tail e = u ∧ (deBruijnDigraph k n hk hn).head e = v) =
          {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hh⟩
        apply (finWordBaseEquiv k n hk).symm.injective
        funext i
        rw [Equiv.symm_apply_apply]
        by_cases hi : i.val < n - 1
        · simp only [w, hi, ↓reduceDIte]
          have htu : (finWordBaseEquiv k (n - 1) hk).symm ((deBruijnDigraph k n hk hn).tail e) =
              U := congrArg (finWordBaseEquiv k (n - 1) hk).symm ht
          have hval := congrFun htu ⟨i.val, hi⟩
          simpa only [deBruijnDigraph, Equiv.symm_apply_apply] using hval
        · simp only [w, hi, ↓reduceDIte]
          have hhv : (finWordBaseEquiv k (n - 1) hk).symm ((deBruijnDigraph k n hk hn).head e) =
              V := congrArg (finWordBaseEquiv k (n - 1) hk).symm hh
          have hval := congrFun hhv ⟨n - 2, by omega⟩
          have hi_lt := i.is_lt
          have hi_eq : i = ⟨(n - 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi_eq]
          simpa only [deBruijnDigraph, Equiv.symm_apply_apply] using hval
      · rintro rfl
        constructor
        · apply (finWordBaseEquiv k (n - 1) hk).symm.injective
          funext j
          simp only [deBruijnDigraph, e₀, Equiv.symm_apply_apply, w, j.is_lt, ↓reduceDIte]
          rfl
        · apply (finWordBaseEquiv k (n - 1) hk).symm.injective
          funext j
          simp only [deBruijnDigraph, e₀, Equiv.symm_apply_apply, w]
          by_cases hj : j.val + 1 < n - 1
          · simp only [hj, ↓reduceDIte]
            exact hmatch ⟨j.val, by omega⟩
          · simp only [hj, ↓reduceDIte]
            have hj_lt := j.is_lt
            have hjeq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
            rw [hjeq]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt :
        ((Finset.univ : Finset (Fin (k ^ n))).filter fun e =>
            (deBruijnDigraph k n hk hn).tail e = u ∧ (deBruijnDigraph k n hk hn).head e = v) =
          ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ ⟨ht, hh⟩
      apply hmatch
      intro j
      have htu := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm ht) ⟨j.val + 1, by omega⟩
      have hhv := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hh) ⟨j.val, by omega⟩
      simp only [deBruijnDigraph, Equiv.symm_apply_apply] at htu hhv
      exact htu.symm.trans hhv
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

private theorem deBruijn_adj_pow_entry (k n : ℕ) (hk : 1 ≤ k) (hn2 : 2 ≤ n) :
    ∀ (t : ℕ) (_ht : t ≤ n - 1) (u v : Fin (k ^ (n - 1))),
      (Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
          (deBruijnDigraph k n hk (by omega)).head ℤ ^ t) u v =
        if ∀ j : Fin (n - 1 - t),
            (finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + t, by omega⟩ =
              (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, by omega⟩
        then 1 else 0
  | 0, _, u, v => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs with huv hmatch hmatch
    · rfl
    · exfalso; apply hmatch; intro j; subst huv; rfl
    · exfalso; apply huv
      apply (finWordBaseEquiv k (n - 1) hk).symm.injective
      funext j
      exact hmatch ⟨j.val, by omega⟩
    · rfl
  | t + 1, ht, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    set U := (finWordBaseEquiv k (n - 1) hk).symm u
    set V := (finWordBaseEquiv k (n - 1) hk).symm v
    have hsum :
        (∑ w : Fin (k ^ (n - 1)),
            (Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
                (deBruijnDigraph k n hk (by omega)).head ℤ ^ t) u w *
              Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk (by omega)).tail
                (deBruijnDigraph k n hk (by omega)).head ℤ w v) =
          ∑ w : Fin (k ^ (n - 1)),
            if (∀ j : Fin (n - 1 - t),
                  U ⟨j.val + t, by omega⟩ =
                    (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val, by omega⟩) ∧
               (∀ j : Fin (n - 2),
                  (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ =
                    V ⟨j.val, by omega⟩)
            then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [deBruijn_adj_pow_entry k n hk hn2 t (by omega) u w,
        deBruijn_adj_entry_of_two_le k n hk hn2 w v]
      dsimp only [U, V]
      by_cases h1 : ∀ j : Fin (n - 1 - t),
          (finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + t, by omega⟩ =
            (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val, by omega⟩
      · by_cases h2 : ∀ j : Fin (n - 2),
            (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ =
              (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, by omega⟩
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h,
            ite_eq_left_iff.mpr fun h => absurd h2 h,
            ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2⟩ h, mul_one]
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h,
            ite_eq_right_iff.mpr fun h => absurd h h2,
            ite_eq_right_iff.mpr fun h => absurd h.right h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul,
          ite_eq_right_iff.mpr fun h => absurd h.left h1]
    rw [hsum]
    split_ifs with hmatch
    · let W : Fin (n - 1) → Fin k := fun i =>
        if hi : i.val = 0 then U ⟨t, by omega⟩ else V ⟨i.val - 1, by omega⟩
      let w₀ : Fin (k ^ (n - 1)) := finWordBaseEquiv k (n - 1) hk W
      rw [Finset.sum_eq_single w₀]
      · have hcond :
            (∀ j : Fin (n - 1 - t),
                U ⟨j.val + t, by omega⟩ =
                  (finWordBaseEquiv k (n - 1) hk).symm w₀ ⟨j.val, by omega⟩) ∧
            (∀ j : Fin (n - 2),
                (finWordBaseEquiv k (n - 1) hk).symm w₀ ⟨j.val + 1, by omega⟩ =
                  V ⟨j.val, by omega⟩) := by
          constructor
          · intro j
            rw [Equiv.symm_apply_apply]
            by_cases hj : j.val = 0
            · simp only [W, hj, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
            · simp only [W, hj, ↓reduceDIte]
              have h := hmatch ⟨j.val - 1, by omega⟩
              have hidx : (j.val - 1) + (t + 1) = j.val + t := by omega
              simpa only [hidx] using h
          · intro j
            rw [Equiv.symm_apply_apply]
            simp only [W, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel]
        rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      · intro w _ hwne
        have hnot :
            ¬ ((∀ j : Fin (n - 1 - t),
                  U ⟨j.val + t, by omega⟩ =
                    (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val, by omega⟩) ∧
               (∀ j : Fin (n - 2),
                  (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ =
                    V ⟨j.val, by omega⟩)) := by
          rintro ⟨h1, h2⟩
          apply hwne
          apply (finWordBaseEquiv k (n - 1) hk).symm.injective
          rw [Equiv.symm_apply_apply]
          funext i
          have hi_lt := i.is_lt
          by_cases hi : i.val = 0
          · simp only [W, hi, ↓reduceDIte]
            have h := (h1 ⟨0, by omega⟩).symm
            have hi0 : (⟨0, by omega⟩ : Fin (n - 1)) = i := Fin.ext hi.symm
            have ht0 : (⟨0 + t, by omega⟩ : Fin (n - 1)) = ⟨t, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [← hi0, ← ht0]
            exact h
          · simp only [W, hi, ↓reduceDIte]
            have h := h2 ⟨i.val - 1, by omega⟩
            have hi1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n - 1)) = i :=
              Fin.ext (by dsimp only; omega)
            rwa [hi1] at h
        simp only [hnot, ↓reduceIte]
      · intro habs; exact absurd (Finset.mem_univ w₀) habs
    · refine Finset.sum_eq_zero fun w _ => ?_
      have hnot :
          ¬ ((∀ j : Fin (n - 1 - t),
                U ⟨j.val + t, by omega⟩ =
                  (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val, by omega⟩) ∧
             (∀ j : Fin (n - 2),
                (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ =
                  V ⟨j.val, by omega⟩)) := by
        rintro ⟨h1, h2⟩
        apply hmatch
        intro j
        have ha := h1 ⟨j.val + 1, by omega⟩
        have hb := h2 ⟨j.val, by omega⟩
        have hidx : (j.val + 1) + t = j.val + (t + 1) := by omega
        have ha' : U ⟨j.val + (t + 1), by omega⟩ =
            (finWordBaseEquiv k (n - 1) hk).symm w ⟨j.val + 1, by omega⟩ := by
          simpa only [hidx] using ha
        exact ha'.trans hb
      simp only [hnot, ↓reduceIte]

/-- The all-zero length-`d` word encodes to `0` under `finWordBaseEquiv`. -/
theorem finWordBaseEquiv_zero (k d : ℕ) (hk : 1 ≤ k) :
    (finWordBaseEquiv k d hk (fun _ => ⟨0, hk⟩)).val = 0 := by
  simp only [finWordBaseEquiv, Equiv.coe_fn_mk, zero_mul, Finset.sum_const_zero]

/-- A cyclic word of length `k ^ n` is a de Bruijn sequence iff every length-`n` word occurs
as a unique cyclic window. -/
theorem isCyclicDeBruijnSeq_iff_existsUnique_window (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) :
    IsCyclicDeBruijnSeq k n hk w ↔
      ∀ u : Fin n → Fin k, ∃! i : Fin (k ^ n), cyclicWindow k n hk w i = u := by
  rw [IsCyclicDeBruijnSeq, ← Function.bijective_iff_existsUnique]
  refine ⟨fun hinj => (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩,
    fun hbij => hbij.injective⟩
  simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]

/-- Every vertex of `deBruijnDigraph k n` has out-degree `k` and in-degree `k`. -/
theorem deBruijnDigraph_regular (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    wordOutDeg (deBruijnDigraph k n hk hn) v = k ∧
      wordInDeg (deBruijnDigraph k n hk hn) v = k :=
  ⟨deBruijn_outDeg_eq k n hk hn v, deBruijn_inDeg_eq k n hk hn v⟩

/-- Adjacency power law `A ^ (n - 1) = J` for `deBruijnDigraph k n` (`1 ≤ k, 1 ≤ n`). -/
theorem deBruijnDigraph_arcMatrix_pow (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Cslib.Multidigraph.arcMatrix (deBruijnDigraph k n hk hn).tail
        (deBruijnDigraph k n hk hn).head ℤ ^ (n - 1) =
      Matrix.of fun _ _ => 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    ext u v
    simp only [Nat.sub_self, pow_zero, Matrix.one_apply, Matrix.of_apply]
    have huv : u = v := Fin.ext (by
      have hu := u.is_lt; have hv := v.is_lt
      simp only [Nat.sub_self, pow_zero] at hu hv; omega)
    simp only [huv, ↓reduceIte]
  · have hn2 : 2 ≤ n := by omega
    ext u v
    rw [deBruijn_adj_pow_entry k n hk hn2 (n - 1) le_rfl u v, Matrix.of_apply]
    have hvac : ∀ j : Fin (n - 1 - (n - 1)),
        (finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + (n - 1), by omega⟩ =
          (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, by omega⟩ :=
      fun j => Fin.elim0 (j.cast (Nat.sub_self (n - 1)))
    rw [ite_eq_left_iff.mpr fun h => absurd hvac h]

/-! #### Private Tutte / determinant computation for `deBruijnDigraph_inArbCount` -/

private theorem deBruijn_n_le_pow (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) : n ≤ k ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp only [zero_add, Nat.sub_self, pow_zero, le_refl]
    | succ m' =>
      have hm : m' + 1 ≤ k ^ m' := ih (Nat.succ_pos m')
      simp only [Nat.add_sub_cancel]
      calc
        m' + 1 + 1 ≤ 2 * (m' + 1) := by omega
        _ ≤ k * (m' + 1) := Nat.mul_le_mul_right _ hk
        _ ≤ k * k ^ m' := Nat.mul_le_mul_left k hm
        _ = k ^ (m' + 1) := (pow_succ' k m').symm

private theorem iterate_eq_of_exists_iterate_fix {n : ℕ} {p : Fin n → Fin n} {r : Fin n}
    (hfix : p r = r) {v : Fin n} (hex : ∃ t, p^[t] v = r) : p^[n] v = r := by
  have hfix_iter : ∀ m : ℕ, p^[m] r = r := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  let t₀ := Nat.find hex
  have ht₀ : p^[t₀] v = r := Nat.find_spec hex
  have hmin : ∀ s < t₀, p^[s] v ≠ r := fun s hs => Nat.find_min hex hs
  have hinj : Function.Injective (fun i : Fin (t₀ + 1) => p^[i.val] v) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hstep : p^[t₀ - (j.val - i.val)] v = r := by
      have h1 : t₀ - (j.val - i.val) = (t₀ - j.val) + i.val := by omega
      have h2 : t₀ = (t₀ - j.val) + j.val := by omega
      rw [h1, Function.iterate_add_apply, hij, ← Function.iterate_add_apply, ← h2, ht₀]
    exact hmin (t₀ - (j.val - i.val)) (by omega) hstep
  have hcard : t₀ + 1 ≤ n := by
    have := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_fin] using this
  have hn_eq : n = (n - t₀) + t₀ := by omega
  calc
    p^[n] v = p^[(n - t₀) + t₀] v := congrArg (fun m => p^[m] v) hn_eq
    _ = p^[n - t₀] (p^[t₀] v) := Function.iterate_add_apply p (n - t₀) t₀ v
    _ = r := by rw [ht₀, hfix_iter]

/-- Canonical equivalence bridging `DeBruijnInArborescence D r` to
`Cslib.Multidigraph.IsInArborescence D.tail D.head r`. -/
def deBruijnInArbEquivMultidigraph {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n) :
    DeBruijnInArborescence D r ≃
      { f : {v : Fin n // v ≠ r} → Fin m // Cslib.Multidigraph.IsInArborescence D.tail D.head r f }
    where
  toFun T :=
    ⟨T.arc,
      (Cslib.Multidigraph.isInArborescence_iff_exists_iterate (p := wordArbParent D r T.arc)
        (fun v => by simp only [wordArbParent, v.property, ↓reduceDIte])).mpr
        ⟨T.tail_eq, fun v => ⟨n, T.converges v⟩⟩⟩
  invFun f :=
    have hiff :=
      (Cslib.Multidigraph.isInArborescence_iff_exists_iterate (p := wordArbParent D r f.val)
        (fun v => by simp only [wordArbParent, v.property, ↓reduceDIte])).mp f.property
    ⟨f.val, hiff.left, fun v =>
      iterate_eq_of_exists_iterate_fix (by simp only [wordArbParent, ↓reduceDIte]) (hiff.right v)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_deBruijnInArb_eq_det {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n) :
    (Fintype.card (DeBruijnInArborescence D r) : ℤ) =
      ((Cslib.Multidigraph.arcMatrix D.tail D.head ℤ).laplacian.submatrix
        (Subtype.val : {v : Fin n // v ≠ r} → Fin n) Subtype.val).det := by
  rw [Cslib.Multidigraph.det_laplacian_arcMatrix_submatrix_eq_natCard_isInArborescence,
    ← Nat.card_congr (deBruijnInArbEquivMultidigraph D r), Nat.card_eq_fintype_card]

private theorem det_one_sub_of_nilpotent {N : ℕ} {C : Matrix (Fin N) (Fin N) ℚ} {m : ℕ}
    (hC : C ^ m = 0) : (1 - C).det = 1 := by
  let Cp : Matrix (Fin N) (Fin N) (Polynomial ℚ) := C.map Polynomial.C
  let M : Matrix (Fin N) (Fin N) (Polynomial ℚ) := 1 - (Polynomial.X : Polynomial ℚ) • Cp
  let M' : Matrix (Fin N) (Fin N) (Polynomial ℚ) :=
    ∑ r ∈ Finset.range m, ((Polynomial.X : Polynomial ℚ) ^ r) • (Cp ^ r)
  have hCp_pow : ∀ r : ℕ, Cp ^ r = (C ^ r).map Polynomial.C := fun r => by
    induction r with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp only [map_one, map_zero]
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j
      simp only [Cp, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hCp_nil : Cp ^ m = 0 := by
    rw [hCp_pow, hC]
    ext i j
    simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
  have hmul : M * M' = 1 := by
    let Xq : Polynomial ℚ := Polynomial.X
    have htele : ∀ s : ℕ,
        (1 - Xq • Cp) * (∑ r ∈ Finset.range s, (Xq ^ r) • (Cp ^ r)) =
          1 - (Xq ^ s) • (Cp ^ s) := fun s => by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hterm :
          (∑ r ∈ Finset.range s, Xq • Cp * ((Xq ^ r) • (Cp ^ r))) =
            ∑ r ∈ Finset.range s, (Xq ^ (r + 1)) • (Cp ^ (r + 1)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ', pow_succ']
      rw [hterm]
      clear hterm
      induction s with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self, pow_zero, one_smul]
      | succ t ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep :
            (∑ x ∈ Finset.range t, (Xq ^ x) • (Cp ^ x)) + (Xq ^ t) • (Cp ^ t) -
              ((∑ x ∈ Finset.range t, (Xq ^ (x + 1)) • (Cp ^ (x + 1))) +
                (Xq ^ (t + 1)) • (Cp ^ (t + 1))) =
            ((∑ x ∈ Finset.range t, (Xq ^ x) • (Cp ^ x)) -
              ∑ x ∈ Finset.range t, (Xq ^ (x + 1)) • (Cp ^ (x + 1))) +
              (Xq ^ t) • (Cp ^ t) - (Xq ^ (t + 1)) • (Cp ^ (t + 1)) := by
          abel
        rw [hstep, ih]
        abel
    dsimp only [M, M']
    rw [htele m, hCp_nil, smul_zero, sub_zero]
  have hdet_mul : M.det * M'.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hunit : IsUnit M.det :=
    ⟨⟨M.det, M'.det, hdet_mul, (mul_comm M.det M'.det).symm.trans hdet_mul⟩, rfl⟩
  have hdeg : M.det.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hCeq : M.det = Polynomial.C (M.det.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hev0 : Polynomial.eval 0 M.det = 1 := by
    have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : ℚ)) M
    have hM0 : (Polynomial.evalRingHom (0 : ℚ)).mapMatrix M = (1 : Matrix (Fin N) (Fin N) ℚ) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Cp, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, map_sub, Polynomial.coe_evalRingHom]
      split_ifs <;>
        simp only [Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C, zero_mul, sub_zero]
    rw [hM0, Matrix.det_one] at hmap
    exact hmap
  have hcoeff0 : M.det.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hev0]
  have hev1 : Polynomial.eval 1 M.det = (1 - C).det := by
    have hmap := RingHom.map_det (Polynomial.evalRingHom (1 : ℚ)) M
    have hM1 : (Polynomial.evalRingHom (1 : ℚ)).mapMatrix M = 1 - C := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Cp, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, map_sub, Polynomial.coe_evalRingHom]
      split_ifs <;>
        simp only [Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C, one_mul]
    rw [hM1] at hmap
    exact hmap
  rw [← hev1, hCeq, hcoeff0, Polynomial.eval_C]

private theorem det_unit_col_elem {N : ℕ} (r : Fin N) (c : ℚ) :
    (Matrix.of fun i j : Fin N => if i = j then (1 : ℚ) else if j = r then c else 0).det = 1 := by
  have h := Matrix.det_eq_prod_diag_of_weight
    (Matrix.of fun i j : Fin N => if i = j then (1 : ℚ) else if j = r then c else 0)
    (fun i => if i = r then 1 else 0)
    (fun i j hij hne => by
      simp only [Matrix.of_apply, hij, ↓reduceIte] at hne
      by_cases hj : j = r
      · have hi : i ≠ r := fun h => hij (h.trans hj.symm)
        simp only [hi, hj, ↓reduceIte, Nat.zero_lt_one]
      · simp only [hj, ↓reduceIte, ne_eq, not_true_eq_false] at hne)
  rw [h]
  exact Finset.prod_eq_one fun i _ => by simp only [Matrix.of_apply, ↓reduceIte]

private theorem det_one_add_smul_allOnes {N : ℕ} (hN : 1 ≤ N) (a : ℚ) :
    ((1 : Matrix (Fin N) (Fin N) ℚ) + a • Matrix.of fun _ _ => (1 : ℚ)).det =
      1 + (N : ℚ) * a := by
  let r0 : Fin N := ⟨0, hN⟩
  let J : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun _ _ => 1
  let A : Matrix (Fin N) (Fin N) ℚ := 1 + a • J
  let E1 : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j => if i = j then 1 else if j = r0 then -1 else 0
  let E2 : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j => if i = j then 1 else if j = r0 then 1 else 0
  have hE1 : E1.det = 1 := det_unit_col_elem r0 (-1)
  have hE2 : E2.det = 1 := det_unit_col_elem r0 1
  have hE1A : E1 * A = Matrix.of fun i j =>
      if i = r0 then A r0 j else if i = j then 1 else if j = r0 then -1 else 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i = r0
    · rw [hi]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r0]
      · simp only [E1, Matrix.of_apply, ↓reduceIte, one_mul]
      · intro l _ hl
        simp only [E1, Matrix.of_apply, Ne.symm hl, hl, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r0) h
    · simp only [hi, ↓reduceIte]
      have hsum :
          (∑ l : Fin N, E1 i l * A l j) = A i j - A r0 j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ r0⟩)]
        have hzero :
            (∑ l ∈ (Finset.univ.erase i).erase r0, E1 i l * A l j) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlr : l ≠ r0 := (Finset.mem_erase.mp hl).left
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
          simp only [E1, Matrix.of_apply, Ne.symm hli, hlr, ↓reduceIte, zero_mul]
        rw [hzero, add_zero]
        simp only [E1, Matrix.of_apply, ↓reduceIte, hi, one_mul, neg_one_mul]
        ring
      rw [hsum]
      simp only [A, J, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one]
      by_cases hij : i = j <;> by_cases hj : j = r0
      · exact absurd (hij.trans hj) hi
      · simp only [hij, Ne.symm hj, ↓reduceIte]; ring
      · rw [hj]; simp only [hi, ↓reduceIte]; ring
      · simp only [hij, hj, ↓reduceIte, Ne.symm hj]; ring
  let B : Matrix (Fin N) (Fin N) ℚ := E1 * A * E2
  have hB : B = Matrix.of fun i j =>
      if i = r0 then (if j = r0 then 1 + (N : ℚ) * a else a)
      else (if i = j then 1 else 0) := by
    ext i j
    simp only [B, hE1A, Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i = r0
    · subst hi
      simp only [↓reduceIte]
      by_cases hj : j = r0
      · subst hj
        simp only [↓reduceIte]
        have hterm :
            (∑ l : Fin N, A r0 l * E2 l r0) = ∑ l : Fin N, A r0 l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : l = r0 <;> simp only [E2, Matrix.of_apply, hl, ↓reduceIte, mul_one]
        rw [hterm]
        simp only [A, J, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp only [E2, Matrix.of_apply, ↓reduceIte, mul_one, A, J, Matrix.add_apply,
            Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Ne.symm hj, zero_add]
        · intro l _ hlj
          simp only [E2, Matrix.of_apply, hlj, hj, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [hi, ↓reduceIte]
      by_cases hj : j = r0
      · subst hj
        simp only [hi, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ r0⟩)]
        have hzero :
            (∑ l ∈ (Finset.univ.erase i).erase r0,
                (if i = l then (1 : ℚ) else if l = r0 then -1 else 0) * E2 l r0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlr : l ≠ r0 := (Finset.mem_erase.mp hl).left
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
          simp only [Ne.symm hli, hlr, ↓reduceIte, zero_mul]
        rw [hzero, add_zero]
        simp only [E2, Matrix.of_apply, ↓reduceIte, hi, one_mul, neg_one_mul]
        ring
      · rw [Finset.sum_eq_single j]
        · by_cases hij : i = j
          · simp only [E2, Matrix.of_apply, hij, ↓reduceIte, mul_one]
          · simp only [E2, Matrix.of_apply, hij, hj, ↓reduceIte, mul_one]
        · intro l _ hlj
          simp only [E2, Matrix.of_apply, hlj, hj, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
  have hBdet : B.det = 1 + (N : ℚ) * a := by
    have h := Matrix.det_eq_prod_diag_of_weight B (fun i => if i = r0 then 0 else 1)
      (fun i j hij hne => by
        rw [hB, Matrix.of_apply] at hne
        by_cases hi : i = r0
        · have hj : j ≠ r0 := fun h => hij (hi.trans h.symm)
          simp only [hi, hj, ↓reduceIte, Nat.zero_lt_one]
        · simp only [hi, hij, ↓reduceIte, ne_eq, not_true_eq_false] at hne)
    rw [h, Finset.prod_eq_single r0]
    · simp only [hB, Matrix.of_apply, ↓reduceIte]
    · intro i _ hi
      simp only [hB, Matrix.of_apply, hi, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hAdet : A.det = B.det := by
    simp only [B, Matrix.det_mul, hE1, hE2, one_mul, mul_one]
  exact hAdet.trans hBdet

private theorem det_add_allOnes_eq_sq_mul_submatrix {N : ℕ} (L : Matrix (Fin N) (Fin N) ℚ)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, L i j = 0)
    (hcol : ∀ j : Fin N, ∑ i : Fin N, L i j = 0) (r : Fin N) :
    (L + Matrix.of fun _ _ => (1 : ℚ)).det =
      ((N : ℚ) ^ 2) *
        (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det := by
  have hNpos : 0 < N := Fin.pos r
  have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  let J : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun _ _ => 1
  let M1 : Matrix (Fin N) (Fin N) ℚ := (L + J).updateRow r (fun _ => (N : ℚ))
  have hdet1 : (L + J).det = M1.det := by
    have h := Matrix.det_updateRow_sum (L + J) r (fun _ => (1 : ℚ))
    simp only [one_smul] at h
    have hsum : (∑ k : Fin N, (L + J) k) = fun _ => (N : ℚ) := by
      funext j
      rw [Finset.sum_apply j Finset.univ (fun k => (L + J) k)]
      simp only [J, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib, hcol j, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum] at h
    exact h.symm
  let M2 : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.transpose (M1.transpose.updateRow r (fun i => if i = r then (N : ℚ) ^ 2 else (N : ℚ)))
  have hdet2 : M1.det = M2.det := by
    have h := Matrix.det_updateRow_sum M1.transpose r (fun _ => (1 : ℚ))
    simp only [one_smul] at h
    have hsum : (∑ k : Fin N, M1.transpose k) =
        fun i => if i = r then (N : ℚ) ^ 2 else (N : ℚ) := by
      funext i
      rw [Finset.sum_apply i Finset.univ (fun k => M1.transpose k)]
      by_cases hi : i = r
      · subst hi
        simp only [M1, Matrix.transpose_apply, Matrix.updateRow_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte, sq]
      · simp only [M1, J, Matrix.transpose_apply, Matrix.updateRow_ne hi, Matrix.add_apply,
          Matrix.of_apply, Finset.sum_add_distrib, hrow i, zero_add, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hi, ↓reduceIte]
    rw [hsum] at h
    rw [← Matrix.det_transpose M1, ← h, Matrix.det_transpose]
  let E : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j => if i = j then 1 else if j = r then -(N : ℚ)⁻¹ else 0
  have hE : E.det = 1 := det_unit_col_elem r (-(N : ℚ)⁻¹)
  let M3 : Matrix (Fin N) (Fin N) ℚ := E * M2
  have hM3 : M3 = Matrix.of fun i j =>
      if i = r then (if j = r then (N : ℚ) ^ 2 else (N : ℚ))
      else if j = r then 0 else L i j := by
    ext i j
    simp only [M3, Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i = r
    · rw [hi]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp only [E, M2, M1, Matrix.of_apply, Matrix.transpose_apply, ↓reduceIte, one_mul]
        by_cases hj : j = r
        · rw [hj]; simp only [Matrix.updateRow_self, ↓reduceIte]
        · simp only [Matrix.updateRow_ne hj, Matrix.transpose_apply, Matrix.updateRow_self, hj,
            ↓reduceIte]
      · intro l _ hlr
        simp only [E, Matrix.of_apply, Ne.symm hlr, hlr, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · simp only [hi, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ r⟩)]
      have hzero : (∑ l ∈ (Finset.univ.erase i).erase r, E i l * M2 l j) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlr : l ≠ r := (Finset.mem_erase.mp hl).left
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
        simp only [E, Matrix.of_apply, Ne.symm hli, hlr, ↓reduceIte, zero_mul]
      rw [hzero, add_zero]
      simp only [E, Matrix.of_apply, ↓reduceIte, hi, one_mul]
      by_cases hj : j = r
      · rw [hj]
        simp only [M2, Matrix.transpose_apply, Matrix.updateRow_self, hi, ↓reduceIte]
        field_simp [hNne]
        ring
      · simp only [M2, M1, J, Matrix.transpose_apply, Matrix.updateRow_ne hj,
          Matrix.updateRow_ne hi, Matrix.updateRow_self, Matrix.add_apply, Matrix.of_apply, hj,
          ↓reduceIte]
        field_simp [hNne]
        ring
  let b : Fin N → ℕ := fun i => if i = r then 0 else 1
  have hbt : M3.BlockTriangular b := by
    intro i j hij
    rw [hM3, Matrix.of_apply]
    by_cases hi : i = r
    · simp only [b, hi, ↓reduceIte] at hij
      omega
    · by_cases hj : j = r
      · simp only [hi, hj, ↓reduceIte]
      · simp only [b, hi, hj, ↓reduceIte] at hij
        omega
  have hdet3 : M3.det = ((N : ℚ) ^ 2) *
      (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det := by
    rw [Matrix.BlockTriangular.det hbt]
    by_cases hN1 : N = 1
    · have himg : Finset.image b Finset.univ = {0} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          have hi_lt := i.is_lt; have hr_lt := r.is_lt
          have hir : i = r := Fin.ext (by omega)
          simp only [b, hir, ↓reduceIte]
        · rintro rfl
          exact ⟨r, by simp only [b, ↓reduceIte]⟩
      rw [himg, Finset.prod_singleton]
      have hsub_empty : IsEmpty {v : Fin N // v ≠ r} :=
        ⟨fun v => v.property (Fin.ext (by have := v.val.is_lt; have := r.is_lt; omega))⟩
      have hsub_det :
          (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det = 1 :=
        @Matrix.det_isEmpty _ _ _ _ _ hsub_empty _
      rw [hsub_det, mul_one]
      have h0 : M3.toSquareBlock b 0 =
          Matrix.of fun _ _ => (N : ℚ) ^ 2 := by
        ext i j
        have hi : (i : Fin N) = r := Fin.ext (by have := i.val.is_lt; have := r.is_lt; omega)
        have hj : (j : Fin N) = r := Fin.ext (by have := j.val.is_lt; have := r.is_lt; omega)
        simp only [Matrix.toBlock_apply, hM3, Matrix.of_apply, hi, hj, ↓reduceIte]
      have heq0 : {i : Fin N // b i = 0} ≃ Fin 1 :=
        { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
          invFun := fun _ => ⟨r, by simp only [b, ↓reduceIte]⟩
          left_inv := fun i => Subtype.ext (Fin.ext (by
            have := i.val.is_lt; have := r.is_lt; omega))
          right_inv := fun j => Fin.ext (by have := j.is_lt; omega) }
      rw [← Matrix.det_submatrix_equiv_self heq0.symm, h0]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_one]
    · have hne_ex : ∃ v : Fin N, v ≠ r := by
        by_cases hr0 : r.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by
            have hv : (1 : ℕ) = r.val := congrArg Fin.val h
            omega⟩
        · exact ⟨⟨0, hNpos⟩, fun h => hr0 (congrArg Fin.val h).symm⟩
      obtain ⟨v0, hv0⟩ := hne_ex
      have himg : Finset.image b Finset.univ = {0, 1} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hi : i = r <;> simp only [b, hi, ↓reduceIte, true_or, or_true]
        · rintro (rfl | rfl)
          · exact ⟨r, by simp only [b, ↓reduceIte]⟩
          · exact ⟨v0, by simp only [b, hv0, ↓reduceIte]⟩
      rw [himg, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
      congr 1
      · let e0 : {i : Fin N // b i = 0} ≃ Fin 1 :=
          { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
            invFun := fun _ => ⟨r, by simp only [b, ↓reduceIte]⟩
            left_inv := fun i => Subtype.ext (by
              dsimp only
              have hi := i.property
              by_contra hne
              simp only [b, Ne.symm hne, ↓reduceIte] at hi
              omega)
            right_inv := fun j => Fin.ext (by dsimp only; have := j.is_lt; omega) }
        rw [← Matrix.det_submatrix_equiv_self e0.symm]
        have h0 : (M3.toSquareBlock b 0).submatrix e0.symm e0.symm =
            Matrix.of fun _ _ => (N : ℚ) ^ 2 := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, e0, Equiv.coe_fn_symm_mk,
            hM3, Matrix.of_apply, ↓reduceIte]
        rw [h0, Matrix.det_fin_one, Matrix.of_apply]
      · let e1 : {i : Fin N // b i = 1} ≃ {v : Fin N // v ≠ r} :=
          { toFun := fun i => ⟨i.val, fun h => by
              have hi := i.property
              simp only [b, h, ↓reduceIte] at hi
              omega⟩
            invFun := fun v => ⟨v.val, by simp only [b, v.property, ↓reduceIte]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Matrix.det_submatrix_equiv_self e1.symm]
        congr 1
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, e1, Equiv.coe_fn_symm_mk,
          hM3, Matrix.of_apply, i.property, j.property, ↓reduceIte]
  have hdetM3 : (L + J).det = M3.det := by
    rw [hdet1, hdet2]
    simp only [M3, Matrix.det_mul, hE, one_mul]
  exact hdetM3.trans hdet3

private theorem sum_filter_pair_eq_card_filter {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f g : α → β) (u : β) :
    (∑ v : β, ((Finset.univ : Finset α).filter fun e => f e = u ∧ g e = v).card) =
      ((Finset.univ : Finset α).filter fun e => f e = u).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    ((Finset.univ : Finset α).filter fun e => f e = u) Finset.univ g
  simp only [Finset.mem_univ, Finset.filter_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => congrArg Finset.card ?_
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Spanning In-Arborescence Count `k ^ (k ^ (n - 1) - n)` of `deBruijnDigraph` (`1 ≤ k, n`).** -/
theorem deBruijnDigraph_inArbCount (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (r : Fin (k ^ (n - 1))) :
    Fintype.card (DeBruijnInArborescence (deBruijnDigraph k n hk hn) r) =
      k ^ (k ^ (n - 1) - n) := by
  by_cases htriv : k = 1 ∨ n = 1
  · have hN1 : k ^ (n - 1) = 1 := by
      rcases htriv with rfl | rfl
      · exact one_pow _
      · simp only [Nat.sub_self, pow_zero]
    have hempty : IsEmpty {v : Fin (k ^ (n - 1)) // v ≠ r} :=
      ⟨fun v => v.property (Fin.ext (by have := v.val.is_lt; have := r.is_lt; omega))⟩
    have hdet : (Fintype.card (DeBruijnInArborescence (deBruijnDigraph k n hk hn) r) : ℤ) = 1 := by
      rw [card_deBruijnInArb_eq_det, Matrix.det_isEmpty]
    have hcard : Fintype.card (DeBruijnInArborescence (deBruijnDigraph k n hk hn) r) = 1 :=
      Int.ofNat.inj hdet
    rw [hcard, hN1]
    rcases htriv with rfl | rfl
    · simp only [one_pow]
    · simp only [Nat.sub_self, pow_zero]
  · have hk2 : 2 ≤ k := by omega
    have hn2 : 2 ≤ n := by omega
    let D := deBruijnDigraph k n hk hn
    let N := k ^ (n - 1)
    have hNn : n ≤ N := deBruijn_n_le_pow k n hk2 hn
    have hN1 : 1 ≤ N := by omega
    have hNne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let A : Matrix (Fin N) (Fin N) ℚ :=
      (Cslib.Multidigraph.arcMatrix D.tail D.head ℤ).map (Int.castRingHom ℚ)
    let J : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun _ _ => 1
    let P : Matrix (Fin N) (Fin N) ℚ := (N : ℚ)⁻¹ • J
    have hA_row : ∀ u : Fin N, ∑ v : Fin N, A u v = (k : ℚ) := fun u => by
      have hcard := sum_filter_pair_eq_card_filter D.tail D.head u
      have hout : ((Finset.univ : Finset (Fin (k ^ n))).filter fun e => D.tail e = u).card = k :=
        deBruijn_outDeg_eq k n hk hn u
      simp only [A, Matrix.map_apply, Cslib.Multidigraph.arcMatrix_apply, eq_intCast,
        Int.cast_natCast]
      rw [← Nat.cast_sum, hcard, hout]
    have hA_col : ∀ v : Fin N, ∑ u : Fin N, A u v = (k : ℚ) := fun v => by
      have hcard :
          (∑ u : Fin N,
              ((Finset.univ : Finset (Fin (k ^ n))).filter
                fun e => D.tail e = u ∧ D.head e = v).card) =
            ((Finset.univ : Finset (Fin (k ^ n))).filter fun e => D.head e = v).card := by
        rw [← sum_filter_pair_eq_card_filter D.head D.tail v]
        refine Finset.sum_congr rfl fun u _ => congrArg Finset.card ?_
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      have hin : ((Finset.univ : Finset (Fin (k ^ n))).filter fun e => D.head e = v).card = k :=
        deBruijn_inDeg_eq k n hk hn v
      simp only [A, Matrix.map_apply, Cslib.Multidigraph.arcMatrix_apply, eq_intCast,
        Int.cast_natCast]
      rw [← Nat.cast_sum, hcard, hin]
    let L : Matrix (Fin N) (Fin N) ℚ := A.laplacian
    have hL_eq : L = (k : ℚ) • 1 - A := by
      ext u v
      simp only [L, Matrix.laplacian_apply, hA_row u, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hL_row : ∀ u : Fin N, ∑ v : Fin N, L u v = 0 := fun u => by
      simp only [hL_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, hA_row u, sub_self]
    have hL_col : ∀ v : Fin N, ∑ u : Fin N, L u v = 0 := fun v => by
      simp only [hL_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hA_col v, sub_self]
    have hJJ : J * J = (N : ℚ) • J := by
      ext u v
      simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hPP : P * P = P := by
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
      congr 1
      field_simp [hNne]
    have hAJ : A * J = (k : ℚ) • J := by
      ext u v
      simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
        hA_row u]
    have hJA : J * A = (k : ℚ) • J := by
      ext u v
      simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul,
        mul_one, hA_col v]
    have hAP : A * P = (k : ℚ) • P := by
      dsimp only [P]
      rw [Matrix.mul_smul, hAJ, smul_comm]
    have hPA : P * A = (k : ℚ) • P := by
      dsimp only [P]
      rw [Matrix.smul_mul, hJA, smul_comm]
    have hApow : A ^ (n - 1) = J := by
      have hZ : Cslib.Multidigraph.arcMatrix D.tail D.head ℤ ^ (n - 1) = Matrix.of fun _ _ => 1 :=
        deBruijnDigraph_arcMatrix_pow k n hk hn
      have hmap :
          ∀ t : ℕ, A ^ t = (Cslib.Multidigraph.arcMatrix D.tail D.head ℤ ^ t).map
            (Int.castRingHom ℚ) := fun t => by
        induction t with
        | zero =>
          ext u v
          simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp only [map_one, map_zero]
        | succ t ih =>
          rw [pow_succ, ih, pow_succ]
          ext u v
          simp only [A, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      rw [hmap (n - 1), hZ]
      ext u v
      simp only [J, Matrix.map_apply, Matrix.of_apply, map_one]
    let B : Matrix (Fin N) (Fin N) ℚ := (1 - P) * A
    have hBP : B * P = 0 := by
      dsimp only [B]
      rw [Matrix.mul_assoc, hAP, Matrix.mul_smul, sub_mul, one_mul, hPP, sub_self, smul_zero]
    have hBpow : ∀ t : ℕ, 1 ≤ t → B ^ t = (1 - P) * A ^ t := fun t ht => by
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero => simp only [zero_add, pow_one, B]
        | succ t' =>
          rw [pow_succ, ih (Nat.succ_pos t'), pow_succ]
          have hcomm : A ^ (t' + 1) * (1 - P) = (1 - P) * A ^ (t' + 1) := by
            have hAcomm : A * (1 - P) = (1 - P) * A := by
              rw [mul_sub, mul_one, sub_mul, one_mul, hAP, hPA]
            exact Commute.pow_left hAcomm (t' + 1)
          have hidem : (1 - P) * (1 - P) = 1 - P := by
            rw [sub_mul, one_mul, mul_sub, mul_one, hPP]
            abel
          calc
            (1 - P) * A ^ (t' + 1) * ((1 - P) * A)
                = (1 - P) * (A ^ (t' + 1) * (1 - P)) * A := by simp only [Matrix.mul_assoc]
            _ = (1 - P) * ((1 - P) * A ^ (t' + 1)) * A := by rw [hcomm]
            _ = ((1 - P) * (1 - P)) * (A ^ (t' + 1) * A) := by simp only [Matrix.mul_assoc]
            _ = (1 - P) * (A ^ (t' + 1) * A) := by rw [hidem]
    have hBnil : B ^ (n - 1) = 0 := by
      rw [hBpow (n - 1) (by omega), hApow, sub_mul, one_mul]
      have hPJ : P * J = J := by
        simp only [P, Matrix.smul_mul, hJJ, smul_smul, inv_mul_cancel₀ hNne, one_smul]
      rw [hPJ, sub_self]
    let C : Matrix (Fin N) (Fin N) ℚ := (k : ℚ)⁻¹ • B
    have hCnil : C ^ (n - 1) = 0 := by
      simp only [C, smul_pow, hBnil, smul_zero]
    have hdet_kB : ((k : ℚ) • 1 - B).det = (k : ℚ) ^ N := by
      have hfac : (k : ℚ) • 1 - B = (k : ℚ) • (1 - C) := by
        rw [smul_sub]
        simp only [C, smul_smul, mul_inv_cancel₀ hkne, one_smul]
      rw [hfac, Matrix.det_smul, Fintype.card_fin, det_one_sub_of_nilpotent hCnil, mul_one]
    have hfactor :
        L + J = ((k : ℚ) • 1 - B) *
          (1 + (((N : ℚ) - (k : ℚ)) / ((k : ℚ) * (N : ℚ))) • J) := by
      have hPJ : B * J = 0 := by
        have h : B * ((N : ℚ) • P) = 0 := by rw [Matrix.mul_smul, hBP, smul_zero]
        have hNP : (N : ℚ) • P = J := by
          simp only [P, smul_smul, mul_inv_cancel₀ hNne, one_smul]
        rwa [hNP] at h
      have hBeq : B = A - ((k : ℚ) / (N : ℚ)) • J := by
        simp only [B, sub_mul, one_mul, hPA, P, smul_smul, div_eq_mul_inv]
      have hcoeff :
          (k : ℚ) * (((N : ℚ) - (k : ℚ)) / ((k : ℚ) * (N : ℚ))) + (k : ℚ) / (N : ℚ) = 1 := by
        field_simp [hkne, hNne]
        ring
      rw [mul_add, mul_one, Matrix.mul_smul, sub_mul, hPJ, sub_zero, Matrix.smul_mul, one_mul,
        smul_smul, hBeq, hL_eq]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, J, smul_eq_mul, mul_one]
      field_simp [hkne, hNne]
      ring
    have hdet_LJ : (L + J).det = (N : ℚ) * (k : ℚ) ^ (N - 1) := by
      rw [hfactor, Matrix.det_mul, hdet_kB, det_one_add_smul_allOnes hN1]
      have hfactor2 :
          1 + (N : ℚ) * (((N : ℚ) - (k : ℚ)) / ((k : ℚ) * (N : ℚ))) = (N : ℚ) / (k : ℚ) := by
        field_simp [hkne, hNne]
        ring
      rw [hfactor2]
      have hpow : (k : ℚ) ^ N = (k : ℚ) ^ (N - 1) * (k : ℚ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ]
      rw [hpow]
      field_simp [hkne]
    have hsub_det :
        (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det =
          ((k : ℚ) ^ (N - n)) := by
      have hsq := det_add_allOnes_eq_sq_mul_submatrix L hL_row hL_col r
      rw [hdet_LJ] at hsq
      have hpow_split : (k : ℚ) ^ (N - 1) = (N : ℚ) * (k : ℚ) ^ (N - n) := by
        have hNcast : (N : ℚ) = (k : ℚ) ^ (n - 1) := by simp only [N, Nat.cast_pow]
        rw [hNcast, ← pow_add]
        congr 1
        omega
      rw [hpow_split] at hsq
      have hsq' : (N : ℚ) ^ 2 * ((k : ℚ) ^ (N - n)) =
          (N : ℚ) ^ 2 *
            (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det := by
        calc
          (N : ℚ) ^ 2 * ((k : ℚ) ^ (N - n)) = (N : ℚ) * ((N : ℚ) * (k : ℚ) ^ (N - n)) := by ring
          _ = (N : ℚ) ^ 2 *
                (L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val).det := hsq
      exact (mul_left_cancel₀ (pow_ne_zero 2 hNne) hsq').symm
    have hcast_eq :
        ((Fintype.card (DeBruijnInArborescence D r) : ℕ) : ℚ) =
          (((k ^ (N - n) : ℕ) : ℚ)) := by
      have hZ := card_deBruijnInArb_eq_det D r
      have hQ := congrArg (Int.castRingHom ℚ) hZ
      rw [RingHom.map_det] at hQ
      simp only [eq_intCast, Int.cast_natCast] at hQ
      rw [hQ]
      have hLmap :
          ((Int.castRingHom ℚ).mapMatrix
            ((Cslib.Multidigraph.arcMatrix D.tail D.head ℤ).laplacian.submatrix
              (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val)) =
          L.submatrix (Subtype.val : {v : Fin N // v ≠ r} → Fin N) Subtype.val := by
        ext i j
        dsimp only [L, A]
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Matrix.laplacian_apply, map_sub]
        by_cases hij : i.val = j.val
        · simp only [hij, ↓reduceIte, map_sum]
          rfl
        · simp only [hij, ↓reduceIte, map_zero]
      rw [hLmap, hsub_det, Nat.cast_pow]
    exact Nat.cast_injective (R := ℚ) hcast_eq

/-- Direct `Cslib.Multidigraph.IsInArborescence` cardinality transport of
`deBruijnDigraph_inArbCount` via `deBruijnInArbEquivMultidigraph`. -/
theorem deBruijnDigraph_natCard_isInArborescence (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (r : Fin (k ^ (n - 1))) :
    Nat.card
        { f : {v : Fin (k ^ (n - 1)) // v ≠ r} → Fin (k ^ n) //
            Cslib.Multidigraph.IsInArborescence
              (deBruijnDigraph k n hk hn).tail (deBruijnDigraph k n hk hn).head r f } =
      k ^ (k ^ (n - 1) - n) := by
  rw [← Nat.card_congr (deBruijnInArbEquivMultidigraph (deBruijnDigraph k n hk hn) r),
    Nat.card_eq_fintype_card]
  exact deBruijnDigraph_inArbCount k n hk hn r

/-! #### Private Eulerian-circuit bijection and Flye Sainte-Marie–de Bruijn counts -/

private theorem eulerCircuit_length_eq {V : Type*} {m : ℕ}
    {src tgt : Fin m → V} {e₀ : Fin m}
    {l : List (Fin m)} (hl : Cslib.Multidigraph.IsEulerianCircuit src tgt e₀ l) :
    l.length = m := by
  have hmem : ∀ e : Fin m, e ∈ l.toFinset := fun e => List.mem_toFinset.mpr (hl.mem e)
  have hfin : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr hmem
  rw [← List.toFinset_card_of_nodup hl.nodup, hfin, Finset.card_univ, Fintype.card_fin]

private theorem eulerCircuit_isChain_getElem {V E : Type*} {src tgt : E → V} {e₀ : E}
    {l : List E} (hl : Cslib.Multidigraph.IsEulerianCircuit src tgt e₀ l)
    (i : ℕ) (hi : i + 1 < l.length) :
    tgt l[i] = src l[i + 1] := by
  exact (List.isChain_iff_getElem.mp hl.isChain) i hi

private theorem eulerCircuit_head_getElem {V E : Type*} {src tgt : E → V} {e₀ : E}
    {l : List E} (hl : Cslib.Multidigraph.IsEulerianCircuit src tgt e₀ l)
    (hpos : 0 < l.length) :
    l[0] = e₀ := by
  have h := hl.head
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hpos), Option.some.injEq] at h
  simpa only [List.head_eq_getElem_zero] using h

private theorem eulerCircuit_last_getElem {V E : Type*} {src tgt : E → V} {e₀ : E}
    {l : List E} (hl : Cslib.Multidigraph.IsEulerianCircuit src tgt e₀ l)
    (hpos : 0 < l.length) :
    tgt l[l.length - 1] = src e₀ := by
  refine hl.getLast _ ?_
  rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hpos), Option.mem_def,
    Option.some.injEq, List.getLast_eq_getElem]

private theorem deBruijn_anchored_equiv_eulerCircuit (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Nonempty
      ({ w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } ≃
        { l : List (Fin (k ^ n)) //
          Cslib.Multidigraph.IsEulerianCircuit
            (deBruijnDigraph k n hk hn).tail (deBruijnDigraph k n hk hn).head
            (finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩) l }) := by
  set D := deBruijnDigraph k n hk hn
  set e₀ : Fin (k ^ n) := finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  let toList : { w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } →
      { l : List (Fin (k ^ n)) // Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l } :=
    fun ⟨w, hw_cyc, hw_zero⟩ =>
      let f : Fin (k ^ n) → Fin (k ^ n) := fun i =>
        finWordBaseEquiv k n hk (cyclicWindow k n hk w i)
      have hf_inj : Function.Injective f := (finWordBaseEquiv k n hk).injective.comp hw_cyc
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
      ⟨List.ofFn f,
        List.nodup_ofFn.mpr hf_inj,
        fun e => by
          obtain ⟨i, hi⟩ := hf_bij.surjective e
          rw [← hi]
          exact List.mem_ofFn.mpr ⟨i, rfl⟩,
        by
          have hne : List.ofFn f ≠ [] := by
            rw [← List.length_pos_iff_ne_nil, List.length_ofFn]
            exact hkn_pos
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq]
          simp only [List.getElem_ofFn, f, hw_zero, e₀],
        by
          rw [List.isChain_iff_getElem]
          intro i hi
          simp only [List.length_ofFn] at hi
          simp only [List.getElem_ofFn, f, D, deBruijnDigraph, Equiv.symm_apply_apply]
          congr 1
          funext j
          simp only [cyclicWindow]
          congr 1
          exact Fin.ext (by
            dsimp only
            have h1 : i + (j.val + 1) = (i + 1) + j.val := by omega
            rw [h1]),
        by
          intro e he
          have hne : List.ofFn f ≠ [] := by
            rw [← List.length_pos_iff_ne_nil, List.length_ofFn]
            exact hkn_pos
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at he
          subst he
          rw [List.getLast_eq_getElem]
          simp only [List.length_ofFn, List.getElem_ofFn, f, D, deBruijnDigraph, e₀,
            Equiv.symm_apply_apply]
          congr 1
          funext j
          have hmod : (k ^ n - 1 + (j.val + 1)) % k ^ n = (0 + j.val) % k ^ n := by
            have h1 : k ^ n - 1 + (j.val + 1) = k ^ n + j.val := by omega
            rw [h1, Nat.add_mod_left, zero_add]
          have hwj := congrFun hw_zero ⟨j.val, by omega⟩
          simpa only [cyclicWindow, hmod] using hwj⟩
  have hofWin : ∀ (l : List (Fin (k ^ n)))
      (hl : Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l)
      (hlen : l.length = k ^ n) (m : ℕ) (hm : m < n) (i : Fin (k ^ n)),
      cyclicWindow k n hk (fun x => (finWordBaseEquiv k n hk).symm l[x.val] ⟨0, hn⟩) i ⟨m, hm⟩ =
        (finWordBaseEquiv k n hk).symm l[i.val] ⟨m, hm⟩ := by
    intro l hl hlen m
    induction m with
    | zero =>
      intro _ i
      simp only [cyclicWindow, add_zero, Nat.mod_eq_of_lt i.is_lt]
    | succ m ih =>
      intro hm i
      let i' : Fin (k ^ n) := ⟨(i.val + 1) % k ^ n, Nat.mod_lt _ hkn_pos⟩
      have hstep : D.head l[i.val] = D.tail l[i'.val] := by
        by_cases hlast : i.val + 1 < k ^ n
        · have hi' : i'.val = i.val + 1 := Nat.mod_eq_of_lt hlast
          have hch := eulerCircuit_isChain_getElem hl i.val (by omega)
          simpa only [hi'] using hch
        · have hi_eq : i.val = k ^ n - 1 := by omega
          have hi' : i'.val = 0 := by
            simp only [i', hi_eq, Nat.sub_add_cancel hkn_pos, Nat.mod_self]
          have hgl := eulerCircuit_last_getElem hl (by omega)
          have hhd := eulerCircuit_head_getElem hl (by omega)
          simp only [hlen, hi_eq, hi', hhd] at hgl ⊢
          exact hgl
      have hcoord :=
        congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hstep) ⟨m, by omega⟩
      simp only [D, deBruijnDigraph, Equiv.symm_apply_apply] at hcoord
      have hih := ih (by omega) i'
      have hmod : (i'.val + m) % k ^ n = (i.val + (m + 1)) % k ^ n := by
        simp only [i', Nat.mod_add_mod]
        congr 1
        omega
      calc
        cyclicWindow k n hk (fun x => (finWordBaseEquiv k n hk).symm l[x.val] ⟨0, hn⟩) i ⟨m + 1, hm⟩
            = cyclicWindow k n hk (fun x => (finWordBaseEquiv k n hk).symm l[x.val] ⟨0, hn⟩)
                i' ⟨m, by omega⟩ := by
              simp only [cyclicWindow, hmod]
        _ = (finWordBaseEquiv k n hk).symm l[i'.val] ⟨m, by omega⟩ := hih
        _ = (finWordBaseEquiv k n hk).symm l[i.val] ⟨m + 1, hm⟩ := hcoord.symm
  let ofList :
      { l : List (Fin (k ^ n)) // Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l } →
      { w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } :=
    fun ⟨l, hl⟩ =>
      have hlen : l.length = k ^ n := eulerCircuit_length_eq hl
      let w : Fin (k ^ n) → Fin k := fun i =>
        (finWordBaseEquiv k n hk).symm l[i.val] ⟨0, hn⟩
      ⟨w,
        ⟨fun i₁ i₂ h => by
          have heq : l[i₁.val] = l[i₂.val] := by
            apply (finWordBaseEquiv k n hk).symm.injective
            funext j
            rw [← hofWin l hl hlen j.val j.is_lt i₁, ← hofWin l hl hlen j.val j.is_lt i₂, h]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hl.nodup).mp heq),
        by
          funext j
          rw [hofWin l hl hlen j.val j.is_lt ⟨0, hkn_pos⟩]
          have h0 := eulerCircuit_head_getElem hl (by omega)
          simp only [h0, e₀, Equiv.symm_apply_apply]⟩⟩
  refine ⟨⟨toList, ofList, ?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    apply Subtype.ext
    funext i
    simp only [toList, ofList, List.getElem_ofFn, Equiv.symm_apply_apply, cyclicWindow, add_zero,
      Nat.mod_eq_of_lt i.is_lt]
  · rintro ⟨l, hl⟩
    apply Subtype.ext
    have hlen : l.length = k ^ n := by
      simpa only [Fintype.card_fin] using eulerCircuit_length_eq hl
    refine List.ext_getElem (by simp only [toList, ofList, List.length_ofFn, hlen])
      fun i _ h2 => ?_
    simp only [toList, ofList, List.getElem_ofFn]
    have hi_lt : i < k ^ n := by rw [← hlen]; exact h2
    have hwin_eq :
        cyclicWindow k n hk
            (fun x : Fin (k ^ n) => (finWordBaseEquiv k n hk).symm l[x.val] ⟨0, hn⟩)
            ⟨i, hi_lt⟩ = (finWordBaseEquiv k n hk).symm l[i] :=
      funext fun j => hofWin l hl hlen j.val j.is_lt ⟨i, hi_lt⟩
    rw [hwin_eq, Equiv.apply_symm_apply]

private theorem fin_add_mod_inj {M : ℕ} (hM : 0 < M) (s : ℕ) {i₁ i₂ : Fin M}
    (h : (i₁.val + s) % M = (i₂.val + s) % M) : i₁ = i₂ := by
  let s' := s % M
  have hs' : s' < M := Nat.mod_lt s hM
  have hv : (i₁.val + s') % M = (i₂.val + s') % M := by
    simpa only [s', Nat.add_mod_mod] using h
  apply Fin.ext
  have hi₁ := i₁.is_lt
  have hi₂ := i₂.is_lt
  by_cases h1 : i₁.val + s' < M <;> by_cases h2 : i₂.val + s' < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · have h2' : (i₂.val + s') % M = i₂.val + s' - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, h2'] at hv; omega
  · have h1' : (i₁.val + s') % M = i₁.val + s' - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', Nat.mod_eq_of_lt h2] at hv; omega
  · have h1' : (i₁.val + s') % M = i₁.val + s' - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (i₂.val + s') % M = i₂.val + s' - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at hv; omega

private theorem deBruijn_cyclic_rot_card (k n : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter (IsCyclicDeBruijnSeq k n hk)).card =
      k ^ n *
        ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
          (IsZeroAnchoredDeBruijnSeq k n hk)).card := by
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  let rot : Fin (k ^ n) → (Fin (k ^ n) → Fin k) → (Fin (k ^ n) → Fin k) :=
    fun s w i => w ⟨(i.val + s.val) % k ^ n, Nat.mod_lt _ hkn_pos⟩
  have hrot_win : ∀ (s : Fin (k ^ n)) (w : Fin (k ^ n) → Fin k) (i : Fin (k ^ n)),
      cyclicWindow k n hk (rot s w) i =
        cyclicWindow k n hk w ⟨(i.val + s.val) % k ^ n, Nat.mod_lt _ hkn_pos⟩ := by
    intro s w i
    funext j
    simp only [cyclicWindow, rot, Nat.mod_add_mod]
    congr 1
    exact Fin.ext (by
      dsimp only
      have h1 : i.val + j.val + s.val = i.val + s.val + j.val := by omega
      rw [h1])
  have hrot_shift_inj : ∀ s : Fin (k ^ n),
      Function.Injective (fun i : Fin (k ^ n) =>
        (⟨(i.val + s.val) % k ^ n, Nat.mod_lt _ hkn_pos⟩ : Fin (k ^ n))) := fun s _ _ h =>
    fin_add_mod_inj hkn_pos s.val (congrArg Fin.val h)
  have hrot_cyc : ∀ (s : Fin (k ^ n)) (w : Fin (k ^ n) → Fin k),
      IsCyclicDeBruijnSeq k n hk w → IsCyclicDeBruijnSeq k n hk (rot s w) := by
    intro s w hw i₁ i₂ h
    rw [hrot_win, hrot_win] at h
    exact hrot_shift_inj s (hw h)
  let zeroSet : (Fin (k ^ n) → Fin k) → Finset (Fin (k ^ n)) := fun w =>
    (Finset.univ : Finset (Fin (k ^ n))).filter fun i =>
      cyclicWindow k n hk w i = fun _ => ⟨0, hk⟩
  have hzeroSet_ne : ∀ w, IsCyclicDeBruijnSeq k n hk w → (zeroSet w).Nonempty := fun w hw =>
    let ⟨s, hs, _⟩ :=
      ((isCyclicDeBruijnSeq_iff_existsUnique_window k n hk w).mp hw)
        (fun _ => ⟨0, hk⟩)
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let e :
      { w : Fin (k ^ n) → Fin k // IsCyclicDeBruijnSeq k n hk w } ≃
        Fin (k ^ n) × { w : Fin (k ^ n) → Fin k // IsZeroAnchoredDeBruijnSeq k n hk w } :=
    { toFun := fun ⟨w, hw⟩ =>
        let s : Fin (k ^ n) := (zeroSet w).min' (hzeroSet_ne w hw)
        have hs : cyclicWindow k n hk w s = fun _ => ⟨0, hk⟩ :=
          (Finset.mem_filter.mp (Finset.min'_mem (zeroSet w) (hzeroSet_ne w hw))).right
        (s, ⟨rot s w, hrot_cyc s w hw, by
          rw [hrot_win]
          simpa only [Fin.val_zero, zero_add, Nat.mod_eq_of_lt s.is_lt] using hs⟩)
      invFun := fun ⟨s, ⟨w₀, hw₀_cyc, _⟩⟩ =>
        let sInv : Fin (k ^ n) := ⟨(k ^ n - s.val) % k ^ n, Nat.mod_lt _ hkn_pos⟩
        ⟨rot sInv w₀, hrot_cyc sInv w₀ hw₀_cyc⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        funext i
        dsimp only [rot]
        set s : Fin (k ^ n) := (zeroSet w).min' (hzeroSet_ne w hw)
        congr 1
        apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        have hsum : ((k ^ n - s.val) % k ^ n + s.val) % k ^ n = 0 := by
          rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt s.is_lt), Nat.mod_self]
        have h1 : i.val + (k ^ n - s.val) % k ^ n + s.val =
            i.val + ((k ^ n - s.val) % k ^ n + s.val) := by omega
        rw [h1, Nat.add_mod, hsum, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.is_lt]
      right_inv := fun ⟨s, ⟨w₀, hw₀_cyc, hw₀_zero⟩⟩ => by
        let sInv : Fin (k ^ n) := ⟨(k ^ n - s.val) % k ^ n, Nat.mod_lt _ hkn_pos⟩
        have hwin_s : cyclicWindow k n hk (rot sInv w₀) s = fun _ => ⟨0, hk⟩ := by
          rw [hrot_win]
          have h0 : (s.val + sInv.val) % k ^ n = 0 := by
            simp only [sInv, Nat.add_mod_mod, Nat.add_sub_of_le (le_of_lt s.is_lt), Nat.mod_self]
          simpa only [h0] using hw₀_zero
        have hfilt : zeroSet (rot sInv w₀) = {s} := by
          ext i
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hi => hrot_cyc sInv w₀ hw₀_cyc (hi.trans hwin_s.symm),
            fun hi => hi ▸ hwin_s⟩
        have hmin_eq :
            (zeroSet (rot sInv w₀)).min' (hzeroSet_ne _ (hrot_cyc sInv w₀ hw₀_cyc)) = s := by
          have hmem : (zeroSet (rot sInv w₀)).min' (hzeroSet_ne _ (hrot_cyc sInv w₀ hw₀_cyc)) ∈
              ({s} : Finset (Fin (k ^ n))) := hfilt ▸ Finset.min'_mem _ _
          exact Finset.mem_singleton.mp hmem
        apply Prod.ext
        · exact hmin_eq
        · apply Subtype.ext
          funext i
          change rot ((zeroSet (rot sInv w₀)).min' (hzeroSet_ne _ (hrot_cyc sInv w₀ hw₀_cyc)))
            (rot sInv w₀) i = w₀ i
          rw [hmin_eq]
          dsimp only [rot, sInv]
          congr 1
          apply Fin.ext
          dsimp only
          rw [Nat.mod_add_mod]
          have hsum : (s.val + (k ^ n - s.val) % k ^ n) % k ^ n = 0 := by
            rw [Nat.add_mod_mod, Nat.add_sub_of_le (le_of_lt s.is_lt), Nat.mod_self]
          have h1 : i.val + s.val + (k ^ n - s.val) % k ^ n =
              i.val + (s.val + (k ^ n - s.val) % k ^ n) := by omega
          rw [h1, Nat.add_mod, hsum, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.is_lt] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin] at hcard
  exact hcard

/-- **C. Flye Sainte-Marie (1894) and N. G. de Bruijn's (1946) Exact Zero-Anchored Universal Cycle
Count for All `1 ≤ k, 1 ≤ n`.** -/
theorem card_isZeroAnchoredDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
      (IsZeroAnchoredDeBruijnSeq k n hk)).card =
      (k - 1).factorial ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n) := by
  set D := deBruijnDigraph k n hk hn
  set e₀ : Fin (k ^ n) := finWordBaseEquiv k n hk fun _ => ⟨0, hk⟩
  have hbal : ∀ v : Fin (k ^ (n - 1)),
      (Finset.univ.filter fun e => D.tail e = v).card =
        (Finset.univ.filter fun e => D.head e = v).card := fun v =>
    (deBruijn_outDeg_eq k n hk hn v).trans (deBruijn_inDeg_eq k n hk hn v).symm
  have hpos : ∀ v : Fin (k ^ (n - 1)), ∃ e : Fin (k ^ n), D.tail e = v := fun v =>
    ⟨deBruijnAppendArc k n hk hn v ⟨0, hk⟩, deBruijn_tail_appendArc k n hk hn v ⟨0, hk⟩⟩
  obtain ⟨e⟩ := deBruijn_anchored_equiv_eulerCircuit k n hk hn
  have h1 :
      ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
        (IsZeroAnchoredDeBruijnSeq k n hk)).card =
        Nat.card { l : List (Fin (k ^ n)) //
          Cslib.Multidigraph.IsEulerianCircuit D.tail D.head e₀ l } := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  rw [h1, Cslib.Multidigraph.natCard_isEulerianCircuit D.tail D.head hbal hpos e₀]
  have harb :
      Nat.card { f : {v // v ≠ D.tail e₀} → Fin (k ^ n) //
          Cslib.Multidigraph.IsInArborescence D.tail D.head (D.tail e₀) f } =
        k ^ (k ^ (n - 1) - n) := by
    rw [← Nat.card_congr (deBruijnInArbEquivMultidigraph D (D.tail e₀)),
      Nat.card_eq_fintype_card]
    exact deBruijnDigraph_inArbCount k n hk hn (D.tail e₀)
  have hprod :
      (∏ v : Fin (k ^ (n - 1)), ((Finset.univ.filter fun e => D.tail e = v).card - 1).factorial) =
        (k - 1).factorial ^ (k ^ (n - 1)) := by
    have hconst : ∀ v : Fin (k ^ (n - 1)),
        ((Finset.univ.filter fun e => D.tail e = v).card - 1).factorial = (k - 1).factorial :=
      fun v => congrArg (fun m => (m - 1).factorial) (deBruijn_outDeg_eq k n hk hn v)
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [harb, hprod, mul_comm]

/-- **C. Flye Sainte-Marie (1894) and N. G. de Bruijn's (1946) Exact Unanchored Cyclic De Bruijn
Sequence Count `(k!) ^ (k ^ (n - 1))` for All `1 ≤ k, 1 ≤ n`.** -/
theorem card_isCyclicDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin (k ^ n) → Fin k)).filter
      (IsCyclicDeBruijnSeq k n hk)).card =
      k.factorial ^ (k ^ (n - 1)) := by
  have halg :
      k.factorial ^ (k ^ (n - 1)) =
        k ^ n * ((k - 1).factorial ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n)) := by
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.factorial_one, one_pow, Nat.sub_self, Nat.factorial_zero, mul_one]
    · have hk2 : 2 ≤ k := by omega
      have hle : n ≤ k ^ (n - 1) := deBruijn_n_le_pow k n hk2 hn
      have hfac : k.factorial = k * (k - 1).factorial :=
        (Nat.mul_factorial_pred (Nat.ne_of_gt hk)).symm
      rw [hfac, mul_pow]
      calc
        k ^ (k ^ (n - 1)) * (k - 1).factorial ^ (k ^ (n - 1))
            = k ^ (n + (k ^ (n - 1) - n)) * (k - 1).factorial ^ (k ^ (n - 1)) := by
              rw [Nat.add_sub_of_le hle]
        _ = k ^ n * k ^ (k ^ (n - 1) - n) * (k - 1).factorial ^ (k ^ (n - 1)) := by
              rw [pow_add]
        _ = k ^ n * ((k - 1).factorial ^ (k ^ (n - 1)) * k ^ (k ^ (n - 1) - n)) := by ring
  rw [deBruijn_cyclic_rot_card k n hk, card_isZeroAnchoredDeBruijnSeq k n hk hn, ← halg]

/-! #### Martin–Ford (1934/1957) computable lex-smallest de Bruijn sequence -/

/-- Computable M. H. Martin (1934) / L. R. Ford Jr. (1957) lex-smallest cyclic de Bruijn
sequence. -/
@[expose] def martinFordDeBruijn (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : Fin (k ^ n) → Fin k :=
  fun i =>
    let N := k ^ (n - 1)
    let hN : 0 < N := Nat.pow_pos hk
    let step : Fin N × (Fin N → ℕ) → Fin N × (Fin N → ℕ) := fun st =>
      match st with
      | (v, used) =>
        let c := used v
        let e : Fin (k ^ n) :=
          ⟨v.val * k + c % k, by
            have hc : c % k < k := Nat.mod_lt _ hk
            have hv : v.val < k ^ (n - 1) := v.is_lt
            have hmul : k ^ (n - 1) * k = k ^ n := by
              conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
            calc
              v.val * k + c % k < v.val * k + k := Nat.add_lt_add_left hc _
              _ = (v.val + 1) * k := by ring
              _ ≤ k ^ (n - 1) * k := Nat.mul_le_mul_right k hv
              _ = k ^ n := hmul⟩
        ((deBruijnDigraph k n hk hn).head e, fun u => if u = v then c + 1 else used u)
    let init : Fin N × (Fin N → ℕ) := (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩, fun _ => 0)
    match step^[i.val] init with
    | (v, used) => ⟨used v % k, Nat.mod_lt _ hk⟩

/-! #### Private rotor-walk invariants and Cut Lemma for `martinFordDeBruijn_is_lex_smallest` -/

private def mfStep (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fin (k ^ (n - 1)) × (Fin (k ^ (n - 1)) → ℕ) →
      Fin (k ^ (n - 1)) × (Fin (k ^ (n - 1)) → ℕ) := fun st =>
  match st with
  | (v, used) =>
    let c := used v
    let e : Fin (k ^ n) := deBruijnAppendArc k n hk hn v ⟨c % k, Nat.mod_lt _ hk⟩
    ((deBruijnDigraph k n hk hn).head e, fun u => if u = v then c + 1 else used u)

private def mfInit (k n : ℕ) (hk : 1 ≤ k) : Fin (k ^ (n - 1)) × (Fin (k ^ (n - 1)) → ℕ) :=
  (⟨k ^ (n - 1) - 1, Nat.sub_lt (Nat.pow_pos hk) Nat.zero_lt_one⟩, fun _ => 0)

private def mfVert (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : Fin (k ^ (n - 1)) :=
  ((mfStep k n hk hn)^[t] (mfInit k n hk)).fst

private def mfUsed (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : Fin (k ^ (n - 1)) → ℕ :=
  ((mfStep k n hk hn)^[t] (mfInit k n hk)).snd

private def mfArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) : Fin (k ^ n) :=
  deBruijnAppendArc k n hk hn (mfVert k n hk hn t)
    ⟨mfUsed k n hk hn t (mfVert k n hk hn t) % k, Nat.mod_lt _ hk⟩

private theorem martinFordDeBruijn_eq_mfUsed (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (i : Fin (k ^ n)) :
    martinFordDeBruijn k n hk hn i =
      ⟨mfUsed k n hk hn i.val (mfVert k n hk hn i.val) % k, Nat.mod_lt _ hk⟩ := by
  rfl

private theorem mfVert_zero (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    mfVert k n hk hn 0 = ⟨k ^ (n - 1) - 1, Nat.sub_lt (Nat.pow_pos hk) Nat.zero_lt_one⟩ := rfl

private theorem mfUsed_zero (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn 0 u = 0 := rfl

private theorem mfVert_succ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) :
    mfVert k n hk hn (t + 1) = (deBruijnDigraph k n hk hn).head (mfArc k n hk hn t) := by
  simp only [mfVert, mfUsed, mfArc, Function.iterate_succ_apply', mfStep]

private theorem mfUsed_succ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn (t + 1) u =
      if u = mfVert k n hk hn t then mfUsed k n hk hn t u + 1 else mfUsed k n hk hn t u := by
  by_cases h : u = mfVert k n hk hn t
  · subst h
    simp only [mfUsed, mfVert, Function.iterate_succ_apply', mfStep, ↓reduceIte]
  · simp only [mfUsed, mfVert, Function.iterate_succ_apply', mfStep] at h ⊢
    simp only [h, ↓reduceIte]

private theorem mfUsed_mono (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {s t : ℕ} (hst : s ≤ t)
    (u : Fin (k ^ (n - 1))) : mfUsed k n hk hn s u ≤ mfUsed k n hk hn t u := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [mfUsed_succ]
    split_ifs <;> omega

private theorem mfUsed_eq_card_visits (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn t u = ((Finset.range t).filter fun s => mfVert k n hk hn s = u).card := by
  induction t with
  | zero => simp only [mfUsed_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
  | succ t ih =>
    rw [mfUsed_succ, Finset.range_add_one, Finset.filter_insert, ih]
    by_cases h : u = mfVert k n hk hn t
    · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem
        (fun hm => (Finset.mem_range.mp (Finset.mem_filter.mp hm).left).ne rfl)]
    · have h' : mfVert k n hk hn t ≠ u := Ne.symm h
      simp only [h, h', ↓reduceIte]

private theorem mfSum_used (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ) :
    (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn t u) = t := by
  induction t with
  | zero => simp only [mfUsed_zero, Finset.sum_const_zero]
  | succ t ih =>
    have hsum :
        (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn (t + 1) u) =
          (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn t u) + 1 := by
      have h1 :
          (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn (t + 1) u) =
            ∑ u : Fin (k ^ (n - 1)),
              (mfUsed k n hk hn t u + if u = mfVert k n hk hn t then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mfUsed_succ]
        split_ifs <;> omega
      rw [h1, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, ih]

private theorem mfFlow_balance (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t : ℕ)
    (u : Fin (k ^ (n - 1))) :
    mfUsed k n hk hn t u + (if mfVert k n hk hn t = u then 1 else 0) =
      ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card +
        (if mfVert k n hk hn 0 = u then 1 else 0) := by
  induction t with
  | zero => simp only [mfUsed_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
  | succ t ih =>
    rw [mfUsed_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases hcur : mfVert k n hk hn t = u <;> by_cases hnext : mfVert k n hk hn (t + 1) = u
    · simp only [hcur, hnext, ↓reduceIte, Finset.card_insert_of_notMem
        (fun hm => (Finset.mem_range.mp (Finset.mem_filter.mp hm).left).ne rfl)] at ih ⊢
      omega
    · simp only [hcur, hnext, ↓reduceIte] at ih ⊢
      omega
    · have hcur' : u ≠ mfVert k n hk hn t := Ne.symm hcur
      simp only [hcur, hcur', hnext, ↓reduceIte, Finset.card_insert_of_notMem
        (fun hm => (Finset.mem_range.mp (Finset.mem_filter.mp hm).left).ne rfl)] at ih ⊢
      omega
    · have hcur' : u ≠ mfVert k n hk hn t := Ne.symm hcur
      simp only [hcur, hcur', hnext, ↓reduceIte] at ih ⊢
      omega

private theorem mfArc_injOn_of_used_le (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k) :
    Set.InjOn (mfArc k n hk hn) (Finset.range t) := by
  intro s₁ hs₁ s₂ hs₂ harc
  rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hs₂ hs₁ harc.symm (Ne.symm hne) (by omega)
  have htail : mfVert k n hk hn s₁ = mfVert k n hk hn s₂ := by
    have h1 := congrArg (deBruijnDigraph k n hk hn).tail harc
    simpa only [mfArc, deBruijn_tail_appendArc] using h1
  have hval := congrArg Fin.val harc
  simp only [mfArc, deBruijnAppendArc, htail] at hval
  have hlt1 := hbound s₁ hs₁
  have hlt2 := hbound s₂ hs₂
  rw [Nat.mod_eq_of_lt (htail ▸ hlt1), Nat.mod_eq_of_lt hlt2] at hval
  have hstep : mfUsed k n hk hn s₁ (mfVert k n hk hn s₁) + 1 ≤
      mfUsed k n hk hn s₂ (mfVert k n hk hn s₂) := by
    have h1 : mfUsed k n hk hn (s₁ + 1) (mfVert k n hk hn s₁) =
        mfUsed k n hk hn s₁ (mfVert k n hk hn s₁) + 1 := by
      simp only [mfUsed_succ, ↓reduceIte]
    rw [← h1, ← htail]
    exact mfUsed_mono k n hk hn (Nat.succ_le_of_lt hlt) _
  rw [htail] at hstep
  omega

private theorem mf_in_image_card (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    (u : Fin (k ^ (n - 1))) :
    (((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).image
      (mfArc k n hk hn)).card =
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card :=
  Finset.card_image_of_injOn ((mfArc_injOn_of_used_le k n hk hn hbound).mono fun _ hs =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp hs).left)

private theorem mfInCount_le_k (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    (u : Fin (k ^ (n - 1))) :
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card ≤ k := by
  calc
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).card
        = (((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = u).image
            (mfArc k n hk hn)).card := (mf_in_image_card k n hk hn hbound u).symm
    _ ≤ wordInDeg (deBruijnDigraph k n hk hn) u := by
        unfold wordInDeg
        refine Finset.card_le_card fun e he => ?_
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
        have hhead : (deBruijnDigraph k n hk hn).head (mfArc k n hk hn s) = u := by
          rw [← mfVert_succ]
          exact (Finset.mem_filter.mp hs).right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead⟩
    _ = k := deBruijn_inDeg_eq k n hk hn u

private theorem mfInCount_lt_k_of_unused_max (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℕ}
    (hbound : ∀ s < t, mfUsed k n hk hn s (mfVert k n hk hn s) < k)
    {v : Fin (k ^ (n - 1))} (hv : mfUsed k n hk hn t v < k) :
    ((Finset.range t).filter fun s =>
        mfVert k n hk hn (s + 1) =
          (deBruijnDigraph k n hk hn).head
            (deBruijnAppendArc k n hk hn v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)).card < k := by
  set eMax := deBruijnAppendArc k n hk hn v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  set w := (deBruijnDigraph k n hk hn).head eMax
  calc
    ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = w).card
        = (((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = w).image
            (mfArc k n hk hn)).card := (mf_in_image_card k n hk hn hbound w).symm
    _ < wordInDeg (deBruijnDigraph k n hk hn) w := by
        unfold wordInDeg
        refine Finset.card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← mfVert_succ]; exact (Finset.mem_filter.mp hs).right⟩
        · have hmem : eMax ∈ ((Finset.range t).filter fun s => mfVert k n hk hn (s + 1) = w).image
              (mfArc k n hk hn) := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hmem
          have hst : s < t := Finset.mem_range.mp (Finset.mem_filter.mp hs).left
          have htv : mfVert k n hk hn s = v := by
            have h1 := congrArg (deBruijnDigraph k n hk hn).tail hs_eq
            simpa only [mfArc, eMax, deBruijn_tail_appendArc] using h1
          have hval := congrArg Fin.val hs_eq
          simp only [mfArc, eMax, deBruijnAppendArc, htv] at hval
          have hlt_s := hbound s hst
          rw [htv] at hlt_s
          rw [Nat.mod_eq_of_lt hlt_s] at hval
          have hval' : mfUsed k n hk hn s v = k - 1 := Nat.add_left_cancel hval
          have hmono : mfUsed k n hk hn (s + 1) v ≤ mfUsed k n hk hn t v :=
            mfUsed_mono k n hk hn (Nat.succ_le_of_lt hst) v
          rw [mfUsed_succ, ite_eq_left_iff.mpr fun h => absurd htv.symm h] at hmono
          omega
    _ = k := deBruijn_inDeg_eq k n hk hn w

private theorem deBruijn_word_appendArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) (c : Fin k) (j : Fin n) :
    (finWordBaseEquiv k n hk).symm (deBruijnAppendArc k n hk hn v c) j =
      if hj : j.val < n - 1 then
        (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, hj⟩
      else c := by
  have he :
      (finWordBaseEquiv k n hk).symm (deBruijnAppendArc k n hk hn v c) =
        fun i : Fin n =>
          if hi : i.val < n - 1 then (finWordBaseEquiv k (n - 1) hk).symm v ⟨i.val, hi⟩ else c := by
    apply (finWordBaseEquiv k n hk).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have hcast : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    let w : Fin n → Fin k := fun i =>
      if hi : i.val < n - 1 then (finWordBaseEquiv k (n - 1) hk).symm v ⟨i.val, hi⟩ else c
    let w' : Fin ((n - 1) + 1) → Fin k := fun i => w ⟨i.val, by omega⟩
    have hsum :
        (finWordBaseEquiv k n hk w).val =
          (finWordBaseEquiv k (n - 1) hk ((finWordBaseEquiv k (n - 1) hk).symm v)).val * k +
            c.val := by
      have h1 :
          (finWordBaseEquiv k n hk w).val =
            ∑ i : Fin ((n - 1) + 1), (w' i).val * k ^ ((n - 1) + 1 - 1 - i.val) := by
        simp only [finWordBaseEquiv, Equiv.coe_fn_mk]
        refine Fintype.sum_equiv (finCongr hcast) _ _ fun i => ?_
        simp only [w', finCongr_apply, Fin.val_cast, Nat.add_sub_cancel]
      rw [h1, finWordBase_sum_castSucc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w', w, Fin.val_castSucc, i.is_lt, ↓reduceDIte]
      · simp only [w', w, Fin.val_last, lt_irrefl, ↓reduceDIte]
    rw [hsum, Equiv.apply_symm_apply]
    rfl
  exact congrFun he j

private theorem deBruijn_word_prependArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (c : Fin k) (v : Fin (k ^ (n - 1))) (j : Fin n) :
    (finWordBaseEquiv k n hk).symm (deBruijnPrependArc k n hk hn c v) j =
      if hj : j.val = 0 then c
      else (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val - 1, by omega⟩ := by
  have he :
      (finWordBaseEquiv k n hk).symm (deBruijnPrependArc k n hk hn c v) =
        fun i : Fin n =>
          if hi : i.val = 0 then c
          else (finWordBaseEquiv k (n - 1) hk).symm v ⟨i.val - 1, by omega⟩ := by
    apply (finWordBaseEquiv k n hk).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have hcast : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    let w : Fin n → Fin k := fun i =>
      if hi : i.val = 0 then c
      else (finWordBaseEquiv k (n - 1) hk).symm v ⟨i.val - 1, by omega⟩
    let w' : Fin ((n - 1) + 1) → Fin k := fun i => w ⟨i.val, by omega⟩
    have hsum :
        (finWordBaseEquiv k n hk w).val =
          c.val * k ^ (n - 1) +
            (finWordBaseEquiv k (n - 1) hk ((finWordBaseEquiv k (n - 1) hk).symm v)).val := by
      have h1 :
          (finWordBaseEquiv k n hk w).val =
            ∑ i : Fin ((n - 1) + 1), (w' i).val * k ^ ((n - 1) + 1 - 1 - i.val) := by
        simp only [finWordBaseEquiv, Equiv.coe_fn_mk]
        refine Fintype.sum_equiv (finCongr hcast) _ _ fun i => ?_
        simp only [w', finCongr_apply, Fin.val_cast, Nat.add_sub_cancel]
      rw [h1, finWordBase_sum_succ]
      rfl
    rw [hsum, Equiv.apply_symm_apply]
    rfl
  exact congrFun he j

private theorem mfVert_zero_word (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn 0) =
      fun _ => ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  apply (finWordBaseEquiv k (n - 1) hk).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [mfVert_zero]
  simp only [finWordBaseEquiv, Equiv.coe_fn_mk]
  have hgeo : ∀ d : ℕ, (∑ j : Fin d, (k - 1) * k ^ (d - 1 - j.val)) = k ^ d - 1 := fun d => by
    induction d with
    | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Nat.sub_self]
    | succ d ih =>
      have h := finWordBase_sum_castSucc k d (fun _ => ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
      dsimp only at h
      rw [h, ih]
      have hpos : 1 ≤ k ^ d := Nat.pow_pos hk
      have hmul : (k ^ d - 1) * k = k ^ d * k - k := by rw [Nat.sub_mul, one_mul]
      rw [hmul, ← pow_succ]
      have hge : k ≤ k ^ (d + 1) := by
        calc
          k = 1 * k := (one_mul k).symm
          _ ≤ k ^ d * k := Nat.mul_le_mul_right k hpos
          _ = k ^ (d + 1) := (pow_succ k d).symm
      omega
  exact (hgeo (n - 1)).symm

private theorem mfShiftMax_iter_eq_root (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    (fun u : Fin (k ^ (n - 1)) =>
      (deBruijnDigraph k n hk hn).head
        (deBruijnAppendArc k n hk hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))^[n - 1] v =
      mfVert k n hk hn 0 := by
  let f : Fin (k ^ (n - 1)) → Fin (k ^ (n - 1)) := fun u =>
    (deBruijnDigraph k n hk hn).head
      (deBruijnAppendArc k n hk hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
  have hstep : ∀ (u : Fin (k ^ (n - 1))) (j : Fin (n - 1)),
      ((finWordBaseEquiv k (n - 1) hk).symm (f u) j).val =
        if hj : j.val + 1 < n - 1 then
          ((finWordBaseEquiv k (n - 1) hk).symm u ⟨j.val + 1, hj⟩).val
        else k - 1 := by
    intro u j
    have h1 : (finWordBaseEquiv k (n - 1) hk).symm (f u) j =
        (finWordBaseEquiv k n hk).symm
          (deBruijnAppendArc k n hk hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.is_lt 1)
            (Nat.sub_add_cancel hn).le⟩ := by
      simp only [f, deBruijnDigraph, Equiv.symm_apply_apply]
    rw [h1, deBruijn_word_appendArc]
    split_ifs <;> rfl
  have hiter : ∀ (t : ℕ) (j : Fin (n - 1)), n - 1 - t ≤ j.val →
      ((finWordBaseEquiv k (n - 1) hk).symm (f^[t] v) j).val = k - 1 := by
    intro t
    induction t with
    | zero => intro j hj; have := j.is_lt; omega
    | succ t ih =>
      intro j hj
      rw [Function.iterate_succ_apply', hstep]
      split_ifs with hlt
      · exact ih ⟨j.val + 1, hlt⟩ (by dsimp only; omega)
      · rfl
  apply (finWordBaseEquiv k (n - 1) hk).symm.injective
  funext j
  rw [mfVert_zero_word k n hk hn]
  exact Fin.ext (hiter (n - 1) j (by omega))

private theorem mfUsed_bound_all (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ t ≤ k ^ n, (∀ u, mfUsed k n hk hn t u ≤ k) ∧
      (t < k ^ n → mfUsed k n hk hn t (mfVert k n hk hn t) < k) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    cases t with
    | zero => exact ⟨fun _ => Nat.zero_le k, fun _ => hk⟩
    | succ t =>
      have hprev := ih t (Nat.lt_succ_self t) (Nat.le_of_succ_le ht)
      have hbound : ∀ s < t + 1, mfUsed k n hk hn s (mfVert k n hk hn s) < k := by
        intro s hs
        exact (ih s hs (by omega)).right (by omega)
      have hle : ∀ u, mfUsed k n hk hn (t + 1) u ≤ k := by
        intro u
        rw [mfUsed_succ]
        split_ifs with hu
        · subst hu; exact hprev.right (by omega)
        · exact hprev.left u
      refine ⟨hle, fun hlt => ?_⟩
      by_contra hge
      have hfull_cur : mfUsed k n hk hn (t + 1) (mfVert k n hk hn (t + 1)) = k :=
        le_antisymm (hle _) (not_lt.mp hge)
      have hroot : mfVert k n hk hn (t + 1) = mfVert k n hk hn 0 := by
        by_contra hne
        have hbal := mfFlow_balance k n hk hn (t + 1) (mfVert k n hk hn (t + 1))
        have hin := mfInCount_le_k k n hk hn hbound (mfVert k n hk hn (t + 1))
        simp only [hfull_cur, ↓reduceIte, Ne.symm hne] at hbal
        omega
      have hfull_root : mfUsed k n hk hn (t + 1) (mfVert k n hk hn 0) = k :=
        hroot ▸ hfull_cur
      let f : Fin (k ^ (n - 1)) → Fin (k ^ (n - 1)) := fun u =>
        (deBruijnDigraph k n hk hn).head
          (deBruijnAppendArc k n hk hn u ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
      have hstep_lt : ∀ v, mfUsed k n hk hn (t + 1) v < k →
          mfUsed k n hk hn (t + 1) (f v) < k := by
        intro v hv
        have hin := mfInCount_lt_k_of_unused_max k n hk hn hbound hv
        have hbal := mfFlow_balance k n hk hn (t + 1) (f v)
        rw [hroot] at hbal
        have hlt_in : ((Finset.range (t + 1)).filter fun s => mfVert k n hk hn (s + 1) = f v).card <
            k := hin
        omega
      have hall_full : ∀ v, mfUsed k n hk hn (t + 1) v = k := by
        intro v
        by_contra hne
        have hv_lt : mfUsed k n hk hn (t + 1) v < k := lt_of_le_of_ne (hle v) hne
        have hiter_lt : ∀ m, mfUsed k n hk hn (t + 1) (f^[m] v) < k := fun m => by
          induction m with
          | zero => exact hv_lt
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hstep_lt _ ihm
        have hroot_lt := hiter_lt (n - 1)
        rw [mfShiftMax_iter_eq_root k n hk hn v, hfull_root] at hroot_lt
        exact lt_irrefl k hroot_lt
      have hsum := mfSum_used k n hk hn (t + 1)
      have hsum_k : (∑ u : Fin (k ^ (n - 1)), mfUsed k n hk hn (t + 1) u) = k ^ n := by
        simp only [hall_full, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          pow_sub_one_mul k n hn]
      omega

private theorem mfVert_end_eq_root (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    mfVert k n hk hn (k ^ n) = mfVert k n hk hn 0 := by
  have hbound : ∀ s < k ^ n, mfUsed k n hk hn s (mfVert k n hk hn s) < k :=
    fun s hs => (mfUsed_bound_all k n hk hn s (le_of_lt hs)).right hs
  have hall_le : ∀ u, mfUsed k n hk hn (k ^ n) u ≤ k :=
    (mfUsed_bound_all k n hk hn (k ^ n) le_rfl).left
  have hsum := mfSum_used k n hk hn (k ^ n)
  have hall_full : ∀ u, mfUsed k n hk hn (k ^ n) u = k := by
    intro u
    by_contra hne
    have hlt : mfUsed k n hk hn (k ^ n) u < k := lt_of_le_of_ne (hall_le u) hne
    have hsum_lt :
        (∑ v : Fin (k ^ (n - 1)), mfUsed k n hk hn (k ^ n) v) <
          ∑ _v : Fin (k ^ (n - 1)), k :=
      Finset.sum_lt_sum (fun v _ => hall_le v) ⟨u, Finset.mem_univ u, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      pow_sub_one_mul k n hn] at hsum_lt
    omega
  by_contra hne
  have hbal := mfFlow_balance k n hk hn (k ^ n) (mfVert k n hk hn (k ^ n))
  have hin := mfInCount_le_k k n hk hn hbound (mfVert k n hk hn (k ^ n))
  simp only [hall_full, ↓reduceIte, Ne.symm hne] at hbal
  omega

private theorem mfWord_arc_eq_cyclicWindow (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (i : Fin (k ^ n)) (j : Fin n) :
    cyclicWindow k n hk (martinFordDeBruijn k n hk hn) i j =
      (finWordBaseEquiv k n hk).symm
        (mfArc k n hk hn ((i.val + (n - 1)) % k ^ n)) j := by
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have hprev_step : ∀ (t : ℕ), t < k ^ n →
      (deBruijnDigraph k n hk hn).tail (mfArc k n hk hn t) =
        (deBruijnDigraph k n hk hn).head (mfArc k n hk hn ((t + k ^ n - 1) % k ^ n)) := by
    intro t ht
    rw [mfArc, deBruijn_tail_appendArc, ← mfVert_succ]
    by_cases ht0 : t = 0
    · subst ht0
      have hmod : (0 + k ^ n - 1) % k ^ n = k ^ n - 1 := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt (Nat.sub_lt hkn_pos Nat.zero_lt_one)
      rw [hmod, Nat.sub_add_cancel hkn_pos, mfVert_end_eq_root]
    · have hmod : (t + k ^ n - 1) % k ^ n = t - 1 := by
        have h1 : t + k ^ n - 1 = (t - 1) + k ^ n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.sub_add_cancel (by omega)]
  have hback : ∀ (d : ℕ) (hd : d < n) (t : Fin (k ^ n)),
      (finWordBaseEquiv k n hk).symm (mfArc k n hk hn t.val) ⟨n - 1 - d, by omega⟩ =
        martinFordDeBruijn k n hk hn
          ⟨(t.val + k ^ n * n - d) % k ^ n, Nat.mod_lt _ hkn_pos⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ t
      rw [mfArc, deBruijn_word_appendArc]
      simp only [Nat.sub_zero, lt_irrefl, ↓reduceDIte]
      have hmod : (t.val + k ^ n * n) % k ^ n = t.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.is_lt]
      simp only [martinFordDeBruijn_eq_mfUsed, hmod]
    | succ d ih =>
      intro hd t
      let tPrev : Fin (k ^ n) := ⟨(t.val + k ^ n - 1) % k ^ n, Nat.mod_lt _ hkn_pos⟩
      have hstep := hprev_step t.val t.is_lt
      have hcoord :=
        congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hstep) ⟨n - 1 - (d + 1), by omega⟩
      simp only [deBruijnDigraph, Equiv.symm_apply_apply] at hcoord
      have hidx : n - 1 - (d + 1) + 1 = n - 1 - d := by omega
      have hih := ih (by omega) tPrev
      have hmod :
          (tPrev.val + k ^ n * n - d) % k ^ n = (t.val + k ^ n * n - (d + 1)) % k ^ n := by
        by_cases hkn1 : k ^ n = 1
        · simp only [hkn1, Nat.mod_one]
        · have hdle : d + 1 ≤ k ^ n * n := by
            have : 1 * n ≤ k ^ n * n := Nat.mul_le_mul_right n hkn_pos
            omega
          have h1 : tPrev.val + k ^ n * n - d = tPrev.val + (k ^ n * n - d) := by omega
          have hprev_eq : tPrev.val % k ^ n = (t.val + k ^ n - 1) % k ^ n :=
            Nat.mod_eq_of_lt tPrev.is_lt
          have hsub_mod : (tPrev.val + (k ^ n * n - d)) % k ^ n =
              ((t.val + k ^ n - 1) + (k ^ n * n - d)) % k ^ n := by
            rw [Nat.add_mod, hprev_eq, ← Nat.add_mod]
          rw [h1, hsub_mod]
          have hadd : (t.val + k ^ n - 1) + (k ^ n * n - d) =
              (t.val + k ^ n * n - (d + 1)) + k ^ n := by omega
          rw [hadd, Nat.add_mod_right]
      calc
        (finWordBaseEquiv k n hk).symm (mfArc k n hk hn t.val) ⟨n - 1 - (d + 1), by omega⟩
            = (finWordBaseEquiv k n hk).symm (mfArc k n hk hn tPrev.val) ⟨n - 1 - d, by omega⟩ := by
              simpa only [hidx] using hcoord
        _ = martinFordDeBruijn k n hk hn
              ⟨(tPrev.val + k ^ n * n - d) % k ^ n, Nat.mod_lt _ hkn_pos⟩ := hih
        _ = martinFordDeBruijn k n hk hn
              ⟨(t.val + k ^ n * n - (d + 1)) % k ^ n, Nat.mod_lt _ hkn_pos⟩ := by
              congr 1; exact Fin.ext hmod
  let t : Fin (k ^ n) := ⟨(i.val + (n - 1)) % k ^ n, Nat.mod_lt _ hkn_pos⟩
  have hj_lt := j.is_lt
  have hj_eq : j = ⟨n - 1 - (n - 1 - j.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hj_eq, hback (n - 1 - j.val) (by omega) t]
  simp only [cyclicWindow]
  congr 1
  apply Fin.ext
  dsimp only
  have hle : n - 1 - j.val ≤ k ^ n * n := by
    have : 1 * n ≤ k ^ n * n := Nat.mul_le_mul_right n hkn_pos
    omega
  have h1 : t.val + k ^ n * n - (n - 1 - j.val) = t.val + (k ^ n * n - (n - 1 - j.val)) := by omega
  have h2 : (i.val + (n - 1)) + (k ^ n * n - (n - 1 - j.val)) =
      (i.val + j.val) + k ^ n * n := by omega
  have h3 : n - 1 - (n - 1 - j.val) = j.val := by omega
  rw [h3]
  conv_rhs =>
    rw [h1, Nat.add_mod,
      show t.val % k ^ n = (i.val + (n - 1)) % k ^ n from Nat.mod_eq_of_lt t.is_lt,
      ← Nat.add_mod, h2, Nat.add_mul_mod_self_left]

private theorem mfVert_initial_word (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n) :
    ∀ s < n,
      (∀ j : Fin (n - 1),
        (finWordBaseEquiv k (n - 1) (by omega)).symm (mfVert k n (by omega) (by omega) s) j =
          if j.val < n - 1 - s then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩) ∧
      mfUsed k n (by omega) (by omega) s (mfVert k n (by omega) (by omega) s) = 0 := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    have hword : ∀ j : Fin (n - 1),
        (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn s) j =
          if j.val < n - 1 - s then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩ := by
      cases s with
      | zero =>
        intro j
        rw [mfVert_zero_word k n hk hn]
        simp only [Nat.sub_zero, j.is_lt, ↓reduceIte]
      | succ s' =>
        intro j
        have hprev := ih s' (Nat.lt_succ_self s') (by omega)
        rw [mfVert_succ]
        have h1 : (finWordBaseEquiv k (n - 1) hk).symm
            ((deBruijnDigraph k n hk hn).head (mfArc k n hk hn s')) j =
            (finWordBaseEquiv k n hk).symm (mfArc k n hk hn s') ⟨j.val + 1, by omega⟩ := by
          simp only [deBruijnDigraph, Equiv.symm_apply_apply]
        rw [h1, mfArc, deBruijn_word_appendArc]
        have hj_lt := j.is_lt
        split_ifs with hj hlt1 hlt2
        · dsimp only at hj
          rw [hprev.left ⟨j.val + 1, hj⟩]
          simp only [show j.val + 1 < n - 1 - s' by omega, ↓reduceIte]
        · dsimp only at hj
          rw [hprev.left ⟨j.val + 1, hj⟩]
          simp only [show ¬ (j.val + 1 < n - 1 - s') by omega, ↓reduceIte]
        · dsimp only at hj; omega
        · exact Fin.ext (by simp only [hprev.right, Nat.zero_mod])
    refine ⟨hword, ?_⟩
    rw [mfUsed_eq_card_visits, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hEq
    rw [Finset.mem_range] at hr
    have hprev := (ih r hr (by omega)).left
    have hidx : n - 1 - s < n - 1 := by omega
    have h1 := hword ⟨n - 1 - s, hidx⟩
    have h2 := hprev ⟨n - 1 - s, hidx⟩
    rw [hEq] at h2
    have hval := congrArg Fin.val (h1.symm.trans h2)
    simp only [lt_irrefl, ↓reduceIte, show n - 1 - s < n - 1 - r by omega] at hval
    omega

private theorem mfArc_initial_word (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {p : ℕ} (hp : p < n) (j : Fin n) :
    (finWordBaseEquiv k n (by omega)).symm (mfArc k n (by omega) (by omega) p) j =
      if j.val < n - 1 - p then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩ := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  have hinit := mfVert_initial_word k n hk2 hn2 p hp
  rw [mfArc, deBruijn_word_appendArc]
  split_ifs with hj hlt
  · rw [hinit.left ⟨j.val, hj⟩]
    simp only [hlt, ↓reduceIte]
  · rw [hinit.left ⟨j.val, hj⟩]
    simp only [hlt, ↓reduceIte]
  · omega
  · exact Fin.ext (by simp only [hinit.right, Nat.zero_mod])

private theorem mfCut_step (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {s t : ℕ} (hs : s < n - 1) (ht_lo : n ≤ t) (ht_hi : t < k ^ n)
    (hvisit : mfVert k n (by omega) (by omega) t = mfVert k n (by omega) (by omega) s) :
    mfUsed k n (by omega) (by omega) t (mfVert k n (by omega) (by omega) (s + 1)) = k := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  set m := n - 1 - s
  have hm1 : 1 ≤ m := by omega
  have hbound_all : ∀ r < k ^ n, mfUsed k n hk hn r (mfVert k n hk hn r) < k :=
    fun r hr => (mfUsed_bound_all k n hk hn r (le_of_lt hr)).right hr
  let hasRun : Fin (k ^ n) → Prop := fun e =>
    ∃ pos : Fin (n - m + 1), ∀ q : Fin m,
      ((finWordBaseEquiv k n hk).symm e ⟨pos.val + q.val, by
        have := pos.is_lt; have := q.is_lt; omega⟩).val = k - 1
  have htm1_run : hasRun (mfArc k n hk hn (t - 1)) := by
    refine ⟨⟨1, by omega⟩, fun q => ?_⟩
    have hq := q.is_lt
    have hhead : (deBruijnDigraph k n hk hn).head (mfArc k n hk hn (t - 1)) =
        mfVert k n hk hn s := by
      rw [← mfVert_succ, Nat.sub_add_cancel (by omega), hvisit]
    have hcoord := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hhead) ⟨q.val, by omega⟩
    simp only [deBruijnDigraph, Equiv.symm_apply_apply] at hcoord
    have hinit := (mfVert_initial_word k n hk2 hn2 s (by omega)).left ⟨q.val, by omega⟩
    have hval := congrArg Fin.val (hcoord.trans hinit)
    have hq_lt : q.val < n - 1 - s := by omega
    have hcomm : 1 + q.val = q.val + 1 := by omega
    simpa only [hq_lt, ↓reduceIte, hcomm] using hval
  let cand : Finset ℕ :=
    (Finset.range t).filter fun q => s < q ∧ hasRun (mfArc k n hk hn q)
  have hcand_ne : cand.Nonempty :=
    ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, htm1_run⟩⟩
  let Q := cand.min' hcand_ne
  have hQ_mem : Q ∈ cand := Finset.min'_mem cand hcand_ne
  have hQ_lt : Q < t := Finset.mem_range.mp (Finset.mem_filter.mp hQ_mem).left
  have hQ_gt : s < Q := (Finset.mem_filter.mp hQ_mem).right.left
  have hQ_run : hasRun (mfArc k n hk hn Q) := (Finset.mem_filter.mp hQ_mem).right.right
  have hQ_min : ∀ q, s < q → q < Q → ¬ hasRun (mfArc k n hk hn q) := by
    intro q hqs hqQ hrun
    have hmem : q ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqs, hrun⟩
    have hle := Finset.min'_le cand q hmem
    omega
  have hQ_ne_succ : Q ≠ s + 1 := by
    intro hEq
    rw [hEq] at hQ_run
    obtain ⟨pos, hrun⟩ := hQ_run
    have hpos := pos.is_lt
    have hq := hrun ⟨m - 1, by omega⟩
    have hinit := mfArc_initial_word k n hk2 hn2 (p := s + 1) (by omega)
      ⟨pos.val + (m - 1), by omega⟩
    have hval := congrArg Fin.val hinit
    have hnot : ¬ (pos.val + (m - 1) < n - 1 - (s + 1)) := by omega
    simp only [hnot, ↓reduceIte] at hval
    have hq' : ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn (s + 1))
        ⟨pos.val + (m - 1), by omega⟩).val = k - 1 := hq
    omega
  have hQm1_no : ¬ hasRun (mfArc k n hk hn (Q - 1)) := hQ_min (Q - 1) (by omega) (by omega)
  have hvQ_no : ∀ (pos : ℕ) (_hpos : pos + m ≤ n - 1),
      ¬ (∀ q : Fin m,
        ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨pos + q.val, by
          have := q.is_lt; omega⟩).val = k - 1) := by
    intro pos hpos hrun
    apply hQm1_no
    refine ⟨⟨pos + 1, by omega⟩, fun q => ?_⟩
    have hq := q.is_lt
    have hhead : (deBruijnDigraph k n hk hn).head (mfArc k n hk hn (Q - 1)) =
        (deBruijnDigraph k n hk hn).tail (mfArc k n hk hn Q) := by
      rw [← mfVert_succ, Nat.sub_add_cancel (by omega), mfArc, deBruijn_tail_appendArc]
    have hcoord := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hhead)
      ⟨pos + q.val, by omega⟩
    simp only [deBruijnDigraph, Equiv.symm_apply_apply] at hcoord
    have hidx : pos + 1 + q.val = pos + q.val + 1 := by omega
    have hval := congrArg Fin.val hcoord
    have h1 := hrun q
    dsimp only at hval ⊢
    simpa only [hidx] using hval.trans h1
  obtain ⟨posQ, hposQ_run⟩ := hQ_run
  have hposQ_lt := posQ.is_lt
  have hposQ_eq : posQ.val = s + 1 := by
    by_contra hne
    have hlt : posQ.val + m ≤ n - 1 := by omega
    exact hvQ_no posQ.val hlt hposQ_run
  have hQ_tail_max : ∀ q : ℕ, (hq : q < m) →
      ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨s + 1 + q, by omega⟩).val = k - 1 := by
    intro q hq
    have h1 := hposQ_run ⟨q, hq⟩
    simpa only [hposQ_eq] using h1
  have hQ_s_ne :
      ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨s, by omega⟩).val ≠ k - 1 := by
    intro heq
    apply hvQ_no s (by omega)
    intro q
    have hq := q.is_lt
    by_cases hq0 : q.val = 0
    · have hidx : (⟨s + q.val, by omega⟩ : Fin n) = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact heq
    · have h1 := hQ_tail_max (q.val - 1) (by omega)
      have hidx : (⟨s + q.val, by omega⟩ : Fin n) = ⟨s + 1 + (q.val - 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact h1
  have hQ_last : ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨n - 1, by omega⟩).val =
      k - 1 := by
    have h1 := hQ_tail_max (m - 1) (by omega)
    have hidx : s + 1 + (m - 1) = n - 1 := by omega
    simpa only [hidx] using h1
  let nonMax : Finset ℕ :=
    (Finset.range n).filter fun idx =>
      ∃ h : idx < n, ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨idx, h⟩).val ≠ k - 1
  have hnonMax_ne : nonMax.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hQ_s_ne⟩⟩⟩
  let i0 := nonMax.min' hnonMax_ne
  have hi0_mem := Finset.min'_mem nonMax hnonMax_ne
  have hi0_le_s : i0 ≤ s := Finset.min'_le nonMax s
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hQ_s_ne⟩⟩)
  have hi0_ne : ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨i0, by omega⟩).val ≠ k - 1 :=
    (Finset.mem_filter.mp hi0_mem).right.choose_spec
  have hi0_pref : ∀ (idx : ℕ) (_hidx : idx < i0),
      ((finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q) ⟨idx, by omega⟩).val = k - 1 := by
    intro idx hidx
    by_contra hne
    have hmem : idx ∈ nonMax :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hne⟩⟩
    have hle := Finset.min'_le nonMax idx hmem
    omega
  have hi0_lt_m : i0 < m := by
    by_contra hge
    exact hvQ_no 0 (by omega) fun q => by
      have hq := q.is_lt
      simpa only [zero_add] using hi0_pref q.val (by omega)
  let aQword : Fin n → Fin k := (finWordBaseEquiv k n hk).symm (mfArc k n hk hn Q)
  let uWord : ℕ → Fin (n - 1) → Fin k := fun r j =>
    if hj1 : j.val < i0 + r then ⟨k - 1, by omega⟩
    else if hj2 : j.val ≤ s + r then aQword ⟨j.val - r, by omega⟩
    else ⟨k - 1, by omega⟩
  let uVert : ℕ → Fin (k ^ (n - 1)) := fun r => finWordBaseEquiv k (n - 1) hk (uWord r)
  have hu0 : uVert 0 = mfVert k n hk hn Q := by
    apply (finWordBaseEquiv k (n - 1) hk).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    have hj_lt := j.is_lt
    have htail : (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn Q) j =
        aQword ⟨j.val, by omega⟩ := by
      have h1 : (deBruijnDigraph k n hk hn).tail (mfArc k n hk hn Q) = mfVert k n hk hn Q :=
        deBruijn_tail_appendArc k n hk hn _ _
      rw [← h1]
      simp only [deBruijnDigraph, Equiv.symm_apply_apply, aQword]
    rw [htail]
    simp only [uWord, add_zero, Nat.sub_zero]
    split_ifs with h1 h2
    · exact Fin.ext (hi0_pref j.val h1).symm
    · rfl
    · have hlt : j.val - (s + 1) < m := by omega
      have hmax := hQ_tail_max (j.val - (s + 1)) hlt
      have hidx : s + 1 + (j.val - (s + 1)) = j.val := by omega
      exact Fin.ext (by simpa only [hidx] using hmax.symm)
  have hu_ne_root : ∀ r, r ≤ m - 1 - i0 → uVert r ≠ mfVert k n hk hn 0 := by
    intro r hr hEq
    have h0 := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hEq) ⟨i0 + r, by omega⟩
    rw [Equiv.symm_apply_apply] at h0
    have hroot := (mfVert_initial_word k n hk2 hn2 0 (by omega)).left ⟨i0 + r, by omega⟩
    have hval := congrArg Fin.val (h0.trans hroot)
    simp only [uWord, lt_irrefl, ↓reduceDIte, show i0 + r ≤ s + r by omega, Nat.add_sub_cancel,
      Nat.sub_zero, show i0 + r < n - 1 by omega, ↓reduceIte] at hval
    exact hi0_ne hval
  have hQ_used : mfUsed k n hk hn (Q + 1) (uVert 0) = k := by
    rw [hu0, mfUsed_succ, ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hlt := hbound_all Q (by omega)
    have hlast : mfUsed k n hk hn Q (mfVert k n hk hn Q) % k = k - 1 := by
      have h1 := deBruijn_word_appendArc k n hk hn (mfVert k n hk hn Q)
        ⟨mfUsed k n hk hn Q (mfVert k n hk hn Q) % k, Nat.mod_lt _ hk⟩ ⟨n - 1, by omega⟩
      simp only [lt_irrefl, ↓reduceDIte] at h1
      exact (congrArg Fin.val h1).symm.trans hQ_last
    rw [Nat.mod_eq_of_lt hlt] at hlast
    omega
  have hstep_in : ∀ r, r ≤ m - 1 - i0 → mfUsed k n hk hn (Q + 1) (uVert r) = k →
      ∃ p < Q, mfArc k n hk hn p = deBruijnPrependArc k n hk hn ⟨k - 1, by omega⟩ (uVert r) := by
    intro r hr hfull
    have hboundQ : ∀ q < Q + 1, mfUsed k n hk hn q (mfVert k n hk hn q) < k :=
      fun q hq => hbound_all q (by omega)
    have hbal := mfFlow_balance k n hk hn (Q + 1) (uVert r)
    have hin_le := mfInCount_le_k k n hk hn hboundQ (uVert r)
    have hne_root : mfVert k n hk hn 0 ≠ uVert r := (hu_ne_root r hr).symm
    simp only [hfull, hne_root, ↓reduceIte] at hbal
    have hin_eq :
        ((Finset.range (Q + 1)).filter fun q => mfVert k n hk hn (q + 1) = uVert r).card = k := by
      omega
    have hinj := mfArc_injOn_of_used_le k n hk hn hboundQ
    let img := ((Finset.range (Q + 1)).filter fun q => mfVert k n hk hn (q + 1) = uVert r).image
      (mfArc k n hk hn)
    have himg_sub : img ⊆ (Finset.univ : Finset (Fin (k ^ n))).filter
        fun e => (deBruijnDigraph k n hk hn).head e = uVert r := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← mfVert_succ]; exact (Finset.mem_filter.mp hq).right⟩
    have himg_card : img.card =
        ((Finset.univ : Finset (Fin (k ^ n))).filter
          fun e => (deBruijnDigraph k n hk hn).head e = uVert r).card := by
      have h1 : img.card =
          ((Finset.range (Q + 1)).filter fun q => mfVert k n hk hn (q + 1) = uVert r).card :=
        Finset.card_image_of_injOn (hinj.mono fun q hq =>
          Finset.mem_coe.mpr (Finset.mem_filter.mp hq).left)
      rw [h1, hin_eq]
      exact (deBruijn_inDeg_eq k n hk hn (uVert r)).symm
    have himg_eq := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    let er := deBruijnPrependArc k n hk hn ⟨k - 1, by omega⟩ (uVert r)
    have her_mem : er ∈ img := by
      rw [himg_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, deBruijn_head_prependArc k n hk hn _ _⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp her_mem
    have hp_le : p < Q + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).left
    have hp_ne : p ≠ Q := by
      intro hEq
      subst hEq
      have hcoord := congrFun (congrArg (finWordBaseEquiv k n hk).symm hp_eq) ⟨i0, by omega⟩
      rw [deBruijn_word_prependArc] at hcoord
      have hval : (aQword ⟨i0, by omega⟩).val = k - 1 := by
        have h2 := congrArg Fin.val hcoord
        split_ifs at h2 with h0
        · exact h2
        · dsimp only at h0 h2
          simp only [uVert, Equiv.symm_apply_apply, uWord, show i0 - 1 < i0 + r by omega,
            ↓reduceDIte] at h2
          exact h2
      exact hi0_ne hval
    exact ⟨p, by omega, hp_eq⟩
  have hu_full : ∀ r, r ≤ m - 1 - i0 → mfUsed k n hk hn (Q + 1) (uVert r) = k := by
    intro r
    induction r with
    | zero => intro _; exact hQ_used
    | succ r ih =>
      intro hr
      obtain ⟨p, hpQ, hpeq⟩ := hstep_in r (by omega) (ih (by omega))
      have hpre_eq : deBruijnPrependArc k n hk hn ⟨k - 1, by omega⟩ (uVert r) =
          deBruijnAppendArc k n hk hn (uVert (r + 1)) ⟨k - 1, by omega⟩ := by
        apply (finWordBaseEquiv k n hk).symm.injective
        funext j
        rw [deBruijn_word_prependArc, deBruijn_word_appendArc]
        simp only [uVert, Equiv.symm_apply_apply]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte, show 0 < n - 1 by omega, uWord,
            show 0 < i0 + (r + 1) by omega]
        · by_cases hjl : j.val < n - 1
          · simp only [hj0, hjl, ↓reduceDIte, uWord]
            split_ifs with h1 h2 h3 h4 h5 h6
            · rfl
            · omega
            · omega
            · omega
            · congr 1; exact Fin.ext (by dsimp only; omega)
            · omega
            · omega
            · omega
            · rfl
          · simp only [hj0, hjl, ↓reduceDIte, uWord]
            have hj_lt := j.is_lt
            have hj_eq : j.val = n - 1 := by omega
            have hnot1 : ¬ (j.val - 1 < i0 + r) := by omega
            have hnot2 : ¬ (j.val - 1 ≤ s + r) := by omega
            simp only [hnot1, hnot2, ↓reduceDIte]
      rw [hpre_eq] at hpeq
      have hvp : mfVert k n hk hn p = uVert (r + 1) := by
        have h1 := congrArg (deBruijnDigraph k n hk hn).tail hpeq
        simpa only [mfArc, deBruijn_tail_appendArc] using h1
      have hval := congrArg Fin.val hpeq
      simp only [mfArc, deBruijnAppendArc, hvp] at hval
      have hlt_p := hbound_all p (by omega)
      rw [hvp] at hlt_p
      rw [Nat.mod_eq_of_lt hlt_p] at hval
      have hval' : mfUsed k n hk hn p (uVert (r + 1)) = k - 1 := Nat.add_left_cancel hval
      have hmono := mfUsed_mono k n hk hn (show p + 1 ≤ Q + 1 by omega) (uVert (r + 1))
      rw [mfUsed_succ, ite_eq_left_iff.mpr fun h => absurd hvp.symm h] at hmono
      have hle := (mfUsed_bound_all k n hk hn (Q + 1) (by omega)).left (uVert (r + 1))
      omega
  obtain ⟨p, hpQ, hpeq⟩ := hstep_in (m - 1 - i0) le_rfl (hu_full (m - 1 - i0) le_rfl)
  have hp_run : hasRun (mfArc k n hk hn p) := by
    refine ⟨⟨0, by omega⟩, fun q => ?_⟩
    have hq := q.is_lt
    rw [hpeq, deBruijn_word_prependArc]
    split_ifs with h0
    · rfl
    · dsimp only at h0 ⊢
      simp only [uVert, Equiv.symm_apply_apply, uWord,
        show 0 + q.val - 1 < i0 + (m - 1 - i0) by omega, ↓reduceDIte]
  have hp_le_s : p ≤ s := by
    by_contra hgt
    exact hQ_min p (by omega) hpQ hp_run
  have hi0_zero : i0 = 0 := by
    by_contra hi0_pos
    have hlast_p := congrArg Fin.val
      (mfArc_initial_word k n hk2 hn2 (p := p) (by omega) ⟨n - 1, by omega⟩)
    simp only [show ¬ (n - 1 < n - 1 - p) by omega, ↓reduceIte] at hlast_p
    have hlast_e := congrArg Fin.val
      (congrFun (congrArg (finWordBaseEquiv k n hk).symm hpeq) ⟨n - 1, by omega⟩)
    rw [deBruijn_word_prependArc] at hlast_e
    simp only [show ¬ (n - 1 = 0) by omega, ↓reduceDIte, uVert, Equiv.symm_apply_apply, uWord,
      show ¬ (n - 1 - 1 < i0 + (m - 1 - i0)) by omega,
      show ¬ (n - 1 - 1 ≤ s + (m - 1 - i0)) by omega] at hlast_e
    omega
  have hp_eq_s : p = s := by
    have hm_val := congrArg Fin.val
      (congrFun (congrArg (finWordBaseEquiv k n hk).symm hpeq) ⟨m, by omega⟩)
    rw [deBruijn_word_prependArc] at hm_val
    simp only [show ¬ (m = 0) by omega, ↓reduceDIte, uVert, Equiv.symm_apply_apply, uWord,
      hi0_zero, zero_add, Nat.sub_zero, lt_irrefl, show m - 1 ≤ s + (m - 1) by omega,
      Nat.sub_self] at hm_val
    have hp_m := congrArg Fin.val
      (mfArc_initial_word k n hk2 hn2 (p := p) (by omega) ⟨m, by omega⟩)
    rw [hp_m] at hm_val
    have hnot : ¬ (m < n - 1 - p) := by
      intro hlt
      simp only [hlt, ↓reduceIte] at hm_val
      exact hi0_ne (by simpa only [hi0_zero] using hm_val.symm)
    omega
  have hu_final : uVert (m - 1 - i0) = mfVert k n hk hn (s + 1) := by
    apply (finWordBaseEquiv k (n - 1) hk).symm.injective
    funext j
    rw [(mfVert_initial_word k n hk2 hn2 (s + 1) (by omega)).left j]
    simp only [uVert, Equiv.symm_apply_apply, uWord, hi0_zero, zero_add, Nat.sub_zero]
    by_cases hj : j.val < m - 1
    · simp only [hj, ↓reduceDIte, show j.val < n - 1 - (s + 1) by omega, ↓reduceIte]
    · have hle_s : j.val ≤ s + (m - 1) := by omega
      simp only [hj, hle_s, ↓reduceDIte, show ¬ (j.val < n - 1 - (s + 1)) by omega, ↓reduceIte]
      have hcoord := congrFun (congrArg (finWordBaseEquiv k n hk).symm hpeq) ⟨j.val + 1, by omega⟩
      rw [mfArc_initial_word k n hk2 hn2 (p := p) (by omega), deBruijn_word_prependArc] at hcoord
      simp only [hp_eq_s, show ¬ (j.val + 1 < n - 1 - s) by omega, ↓reduceIte,
        show ¬ (j.val + 1 = 0) by omega, ↓reduceDIte,
        Nat.add_sub_cancel, uVert, Equiv.symm_apply_apply, uWord, hi0_zero, zero_add, Nat.sub_zero,
        hj, hle_s] at hcoord
      exact hcoord.symm
  have hfull_Q1 : mfUsed k n hk hn (Q + 1) (mfVert k n hk hn (s + 1)) = k :=
    hu_final ▸ hu_full (m - 1 - i0) le_rfl
  have hmono := mfUsed_mono k n hk hn (show Q + 1 ≤ t by omega) (mfVert k n hk hn (s + 1))
  have hle_t := (mfUsed_bound_all k n hk hn t (le_of_lt ht_hi)).left (mfVert k n hk hn (s + 1))
  omega

private theorem mfCut_all (k n : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {s t : ℕ} (hs : s < n - 1) (ht_lo : n ≤ t) (ht_hi : t < k ^ n)
    (hvisit : mfVert k n (by omega) (by omega) t = mfVert k n (by omega) (by omega) s) :
    ∀ j, s + 1 ≤ j → j ≤ n - 1 →
      mfUsed k n (by omega) (by omega) t (mfVert k n (by omega) (by omega) j) = k := by
  have hk : 1 ≤ k := by omega
  have hn : 1 ≤ n := by omega
  intro j hj1 hj2
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hjs : j = s
    · subst hjs
      exact mfCut_step k n hk2 hn2 hs ht_lo ht_hi hvisit
    · have hj_full : mfUsed k n hk hn t (mfVert k n hk hn j) = k := ih (by omega) (by omega)
      rw [mfUsed_eq_card_visits] at hj_full
      have hlt_card :
          1 < ((Finset.range t).filter fun q => mfVert k n hk hn q = mfVert k n hk hn j).card := by
        omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hlt_card
      have hdistinct : ∀ a b, a < n → b < n →
          mfVert k n hk hn a = mfVert k n hk hn b → a = b := by
        intro a b ha hb hEq
        by_contra hab
        wlog hlt : a < b generalizing a b
        · exact this b a hb ha hEq.symm (Ne.symm hab) (by omega)
        have h1 := (mfVert_initial_word k n hk2 hn2 a ha).left ⟨n - 1 - b, by omega⟩
        have h2 := (mfVert_initial_word k n hk2 hn2 b hb).left ⟨n - 1 - b, by omega⟩
        rw [hEq] at h1
        have hval := congrArg Fin.val (h1.symm.trans h2)
        simp only [show n - 1 - b < n - 1 - a by omega, lt_irrefl, ↓reduceIte] at hval
        omega
      have hex_ge : ∃ t', n ≤ t' ∧ t' < t ∧ mfVert k n hk hn t' = mfVert k n hk hn j := by
        by_cases h1 : n ≤ q₁
        · exact ⟨q₁, h1, Finset.mem_range.mp (Finset.mem_filter.mp hq₁).left,
            (Finset.mem_filter.mp hq₁).right⟩
        · by_cases h2 : n ≤ q₂
          · exact ⟨q₂, h2, Finset.mem_range.mp (Finset.mem_filter.mp hq₂).left,
              (Finset.mem_filter.mp hq₂).right⟩
          · have he1 := hdistinct q₁ j (by omega) (by omega) (Finset.mem_filter.mp hq₁).right
            have he2 := hdistinct q₂ j (by omega) (by omega) (Finset.mem_filter.mp hq₂).right
            exact absurd (he1.trans he2.symm) hne
      obtain ⟨t', ht'_lo, ht'_hi, ht'_eq⟩ := hex_ge
      have hstep := mfCut_step k n hk2 hn2 (by omega) ht'_lo (by omega) ht'_eq
      have hmono := mfUsed_mono k n hk hn (le_of_lt ht'_hi) (mfVert k n hk hn (j + 1))
      have hle := (mfUsed_bound_all k n hk hn t (le_of_lt ht_hi)).left (mfVert k n hk hn (j + 1))
      omega

/-- **M. H. Martin (1934) and L. R. Ford Jr.'s (1957) Strict Lex-Minimality Theorem (`1 ≤ k,
n`).** -/
theorem martinFordDeBruijn_is_lex_smallest (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsZeroAnchoredDeBruijnSeq k n hk (martinFordDeBruijn k n hk hn) ∧
      ∀ w : Fin (k ^ n) → Fin k,
        IsCyclicDeBruijnSeq k n hk w → w ≠ martinFordDeBruijn k n hk hn →
        ∃ t : Fin (k ^ n),
          (∀ r : Fin (k ^ n), r < t → w r = martinFordDeBruijn k n hk hn r) ∧
          martinFordDeBruijn k n hk hn t < w t := by
  have hkn_pos : 0 < k ^ n := Nat.pow_pos hk
  have hbound : ∀ s < k ^ n, mfUsed k n hk hn s (mfVert k n hk hn s) < k :=
    fun s hs => (mfUsed_bound_all k n hk hn s (le_of_lt hs)).right hs
  have hmf_cyc : IsCyclicDeBruijnSeq k n hk (martinFordDeBruijn k n hk hn) := by
    intro i₁ i₂ hwin
    have harc_eq :
        mfArc k n hk hn ((i₁.val + (n - 1)) % k ^ n) =
          mfArc k n hk hn ((i₂.val + (n - 1)) % k ^ n) := by
      apply (finWordBaseEquiv k n hk).symm.injective
      funext j
      rw [← mfWord_arc_eq_cyclicWindow k n hk hn i₁ j,
        ← mfWord_arc_eq_cyclicWindow k n hk hn i₂ j, hwin]
    have hidx := mfArc_injOn_of_used_le k n hk hn hbound
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hkn_pos)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hkn_pos))) harc_eq
    exact fin_add_mod_inj hkn_pos (n - 1) hidx
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨⟨hmf_cyc, funext fun j => Fin.ext (by omega)⟩, fun w _ hne => ?_⟩
    exfalso
    apply hne
    funext i
    exact Fin.ext (by omega)
  · have hk2 : 2 ≤ k := by omega
    by_cases hn1 : n = 1
    · subst hn1
      have hpos1 : 0 < k ^ (1 - 1) := by simp only [Nat.sub_self, pow_zero, Nat.zero_lt_one]
      let v0 : Fin (k ^ (1 - 1)) := ⟨0, hpos1⟩
      have hfin1 : ∀ u : Fin (k ^ (1 - 1)), u = v0 := fun u =>
        Fin.ext (by
          have hu := u.is_lt
          simp only [Nat.sub_self, pow_zero] at hu
          dsimp only [v0]
          omega)
      have hmf_id : ∀ i : Fin (k ^ 1), (martinFordDeBruijn k 1 hk hn i).val = i.val := by
        intro i
        have hval : ∀ t : ℕ, mfUsed k 1 hk hn t v0 = t := fun t => by
          induction t with
          | zero => rfl
          | succ t ih =>
            rw [mfUsed_succ, hfin1 (mfVert k 1 hk hn t), ih]
            simp only [↓reduceIte]
        rw [martinFordDeBruijn_eq_mfUsed, hfin1 (mfVert k 1 hk hn i.val), hval i.val]
        exact Nat.mod_eq_of_lt (by simpa only [pow_one] using i.is_lt)
      have hzero : cyclicWindow k 1 hk (martinFordDeBruijn k 1 hk hn) ⟨0, hkn_pos⟩ =
          fun _ => ⟨0, hk⟩ := by
        funext j
        apply Fin.ext
        simp only [cyclicWindow, zero_add, show j.val = 0 by omega, Nat.zero_mod, hmf_id]
      refine ⟨⟨hmf_cyc, hzero⟩, fun w hw hne => ?_⟩
      let diff := (Finset.univ : Finset (Fin (k ^ 1))).filter fun i =>
        w i ≠ martinFordDeBruijn k 1 hk hn i
      have hdiff_ne : diff.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
        apply hne
        funext i
        exact not_not.mp (hemp (Finset.mem_univ i))
      let t := diff.min' hdiff_ne
      have ht_ne : w t ≠ martinFordDeBruijn k 1 hk hn t :=
        (Finset.mem_filter.mp (Finset.min'_mem diff hdiff_ne)).right
      have hpre : ∀ r : Fin (k ^ 1), r < t → w r = martinFordDeBruijn k 1 hk hn r := by
        intro r hr
        by_contra hneq
        have hle := Finset.min'_le diff r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneq⟩)
        exact not_le_of_gt hr hle
      refine ⟨t, hpre, ?_⟩
      by_contra hge
      have hlt : (w t).val < t.val := by
        have h1 : (w t).val ≠ (martinFordDeBruijn k 1 hk hn t).val := fun h => ht_ne (Fin.ext h)
        rw [hmf_id t] at h1
        have h2 : ¬ ((martinFordDeBruijn k 1 hk hn t).val < (w t).val) := hge
        rw [hmf_id t] at h2
        omega
      let r : Fin (k ^ 1) := ⟨(w t).val, by simpa only [pow_one] using (w t).is_lt⟩
      have hwr : w r = w t := by
        rw [hpre r hlt]
        exact Fin.ext (hmf_id r)
      have hwin_eq : cyclicWindow k 1 hk w r = cyclicWindow k 1 hk w t := by
        funext j
        simp only [cyclicWindow, show j.val = 0 by omega, add_zero, Nat.mod_eq_of_lt r.is_lt,
          Nat.mod_eq_of_lt t.is_lt, hwr]
      have hrt := hw hwin_eq
      exact (ne_of_lt hlt) (congrArg Fin.val hrt)
    · have hn2 : 2 ≤ n := by omega
      have hle_pow : n ≤ k ^ (n - 1) := deBruijn_n_le_pow k n hk2 hn
      have hn_lt_kn : n < k ^ n := by
        calc
          n ≤ k ^ (n - 1) := hle_pow
          _ < k ^ (n - 1) * k := lt_mul_of_one_lt_right (Nat.pow_pos hk) hk2
          _ = k ^ n := pow_sub_one_mul k n hn
      have hmf_init_zero : ∀ r : Fin (k ^ n), r.val < n →
          martinFordDeBruijn k n hk hn r = ⟨0, hk⟩ := by
        intro r hr
        rw [martinFordDeBruijn_eq_mfUsed]
        exact Fin.ext (by
          simp only [(mfVert_initial_word k n hk2 hn2 r.val hr).right, Nat.zero_mod])
      have hzero : IsZeroAnchoredDeBruijnSeq k n hk (martinFordDeBruijn k n hk hn) := by
        refine ⟨hmf_cyc, funext fun j => ?_⟩
        simp only [cyclicWindow, zero_add,
          Nat.mod_eq_of_lt (lt_trans j.is_lt hn_lt_kn)]
        exact hmf_init_zero ⟨j.val, lt_trans j.is_lt hn_lt_kn⟩ j.is_lt
      refine ⟨hzero, fun w hw hne => ?_⟩
      let diff := (Finset.univ : Finset (Fin (k ^ n))).filter fun i =>
        w i ≠ martinFordDeBruijn k n hk hn i
      have hdiff_ne : diff.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
        apply hne
        funext i
        exact not_not.mp (hemp (Finset.mem_univ i))
      let t := diff.min' hdiff_ne
      have ht_ne : w t ≠ martinFordDeBruijn k n hk hn t :=
        (Finset.mem_filter.mp (Finset.min'_mem diff hdiff_ne)).right
      have hpre : ∀ r : Fin (k ^ n), r < t → w r = martinFordDeBruijn k n hk hn r := by
        intro r hr
        by_contra hneq
        have hle := Finset.min'_le diff r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneq⟩)
        exact not_le_of_gt hr hle
      refine ⟨t, hpre, ?_⟩
      by_contra hnotlt
      have hwt_lt : (w t).val < (martinFordDeBruijn k n hk hn t).val := by
        have h1 : (w t).val ≠ (martinFordDeBruijn k n hk hn t).val := fun h => ht_ne (Fin.ext h)
        have h2 : ¬ ((martinFordDeBruijn k n hk hn t).val < (w t).val) := hnotlt
        omega
      have ht_ge_n : n ≤ t.val := by
        by_contra hlt
        have hz := hmf_init_zero t (by omega)
        have hval : (martinFordDeBruijn k n hk hn t).val = 0 := congrArg Fin.val hz
        omega
      have hmf_t_eq : (martinFordDeBruijn k n hk hn t).val =
          mfUsed k n hk hn t.val (mfVert k n hk hn t.val) := by
        rw [martinFordDeBruijn_eq_mfUsed]
        exact Nat.mod_eq_of_lt (hbound t.val t.is_lt)
      have hwt_lt_used : (w t).val < mfUsed k n hk hn t.val (mfVert k n hk hn t.val) :=
        hmf_t_eq ▸ hwt_lt
      have hex_s : ∃ s < t.val,
          mfVert k n hk hn s = mfVert k n hk hn t.val ∧
          mfUsed k n hk hn s (mfVert k n hk hn s) = (w t).val := by
        have hstep_val : ∀ u, ∀ r ≤ t.val, ∀ c < mfUsed k n hk hn r u,
            ∃ s < r, mfVert k n hk hn s = u ∧ mfUsed k n hk hn s u = c := by
          intro u r
          induction r with
          | zero => intro _ c hc; rw [mfUsed_zero] at hc; omega
          | succ r ihr =>
            intro hr c hc
            rw [mfUsed_succ] at hc
            split_ifs at hc with hu
            · by_cases hce : c = mfUsed k n hk hn r u
              · exact ⟨r, Nat.lt_succ_self r, hu.symm, hce.symm⟩
              · obtain ⟨s, hsr, hsv, hsu⟩ := ihr (by omega) c (by omega)
                exact ⟨s, by omega, hsv, hsu⟩
            · obtain ⟨s, hsr, hsv, hsu⟩ := ihr (by omega) c hc
              exact ⟨s, by omega, hsv, hsu⟩
        obtain ⟨s, hst, hsv, hsu⟩ :=
          hstep_val (mfVert k n hk hn t.val) t.val le_rfl (w t).val hwt_lt_used
        exact ⟨s, hst, hsv, by rwa [hsv]⟩
      obtain ⟨s, hst, hs_vert, hs_used⟩ := hex_s
      have hwin_w_t :
          cyclicWindow k n hk w ⟨t.val - (n - 1), by omega⟩ =
            (finWordBaseEquiv k n hk).symm (mfArc k n hk hn s) := by
        funext j
        by_cases hj : j.val < n - 1
        · have hidx_lt : t.val - (n - 1) + j.val < t.val := by omega
          have hidx_kn : t.val - (n - 1) + j.val < k ^ n := by omega
          have hw_eq : w ⟨t.val - (n - 1) + j.val, hidx_kn⟩ =
              martinFordDeBruijn k n hk hn ⟨t.val - (n - 1) + j.val, hidx_kn⟩ :=
            hpre ⟨t.val - (n - 1) + j.val, hidx_kn⟩ hidx_lt
          have hmf_win := mfWord_arc_eq_cyclicWindow k n hk hn ⟨t.val - (n - 1), by omega⟩ j
          have hmod_t : (t.val - (n - 1) + (n - 1)) % k ^ n = t.val := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt t.is_lt]
          rw [hmod_t] at hmf_win
          simp only [cyclicWindow, Nat.mod_eq_of_lt hidx_kn] at hmf_win ⊢
          rw [hw_eq, hmf_win, mfArc, mfArc, deBruijn_word_appendArc, deBruijn_word_appendArc]
          simp only [hj, ↓reduceDIte, hs_vert]
        · have hj_lt := j.is_lt
          have hj_eq : j.val = n - 1 := by omega
          have hidx_eq : (t.val - (n - 1) + j.val) % k ^ n = t.val := by
            rw [hj_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt t.is_lt]
          simp only [cyclicWindow, hidx_eq, mfArc, deBruijn_word_appendArc, hj, ↓reduceDIte]
          apply Fin.ext
          dsimp only
          rw [hs_used, Nat.mod_eq_of_lt (w t).is_lt]
      have hwin_pre : ∀ (q : ℕ), n - 1 ≤ q → (_hq : q < t.val) →
          cyclicWindow k n hk w ⟨q - (n - 1), by have := t.is_lt; omega⟩ =
            (finWordBaseEquiv k n hk).symm (mfArc k n hk hn q) := by
        intro q hq_lo hq_hi
        funext l
        have hidx_lt : q - (n - 1) + l.val < t.val := by omega
        have hidx_kn : q - (n - 1) + l.val < k ^ n := by omega
        have hw_eq := hpre ⟨q - (n - 1) + l.val, hidx_kn⟩ hidx_lt
        have hmf_win := mfWord_arc_eq_cyclicWindow k n hk hn ⟨q - (n - 1), by omega⟩ l
        have hmod_q : (q - (n - 1) + (n - 1)) % k ^ n = q := by
          rw [Nat.sub_add_cancel hq_lo, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_q] at hmf_win
        simp only [cyclicWindow, Nat.mod_eq_of_lt hidx_kn] at hmf_win ⊢
        rw [hw_eq, hmf_win]
      by_cases hs_ge : n - 1 ≤ s
      · have hEq := hw ((hwin_pre s hs_ge hst).trans hwin_w_t.symm)
        have hval : s - (n - 1) = t.val - (n - 1) := congrArg Fin.val hEq
        omega
      · have hs_lt : s < n - 1 := by omega
        have hcut := mfCut_all k n hk2 hn2 hs_lt ht_ge_n t.is_lt hs_vert.symm
        have hstep_full : ∀ j, s + 1 ≤ j → j ≤ n - 1 → ∀ c : Fin k, 1 ≤ c.val →
            ∃ p, n ≤ p ∧ p < t.val ∧
              mfArc k n hk hn p = deBruijnAppendArc k n hk hn (mfVert k n hk hn j) c := by
          intro j hj1 hj2 c hc1
          have hfull_j := hcut j hj1 hj2
          have hstep_val : ∀ r ≤ t.val, c.val < mfUsed k n hk hn r (mfVert k n hk hn j) →
              ∃ p < r, mfVert k n hk hn p = mfVert k n hk hn j ∧
                mfUsed k n hk hn p (mfVert k n hk hn j) = c.val := by
            intro r
            induction r with
            | zero => intro _ hc; rw [mfUsed_zero] at hc; omega
            | succ r ihr =>
              intro hr hc
              rw [mfUsed_succ] at hc
              split_ifs at hc with hu
              · by_cases hce : c.val = mfUsed k n hk hn r (mfVert k n hk hn j)
                · exact ⟨r, Nat.lt_succ_self r, hu.symm, hce.symm⟩
                · obtain ⟨p, hpr, hpv, hpu⟩ := ihr (by omega) (by omega)
                  exact ⟨p, by omega, hpv, hpu⟩
              · obtain ⟨p, hpr, hpv, hpu⟩ := ihr (by omega) hc
                exact ⟨p, by omega, hpv, hpu⟩
          obtain ⟨p, hpt, hpv, hpu⟩ := hstep_val t.val le_rfl (by omega)
          have hp_ge_n : n ≤ p := by
            by_contra hlt
            have hz := (mfVert_initial_word k n hk2 hn2 p (by omega)).right
            rw [hpv] at hz
            omega
          refine ⟨p, hp_ge_n, hpt, ?_⟩
          simp only [mfArc, hpv, hpu, Nat.mod_eq_of_lt c.is_lt]
        have hwin_pre_dup : ∀ (p : ℕ) (idx : Fin (k ^ n)) (v : Fin (k ^ (n - 1))),
            n ≤ p → p < t.val → p - (n - 1) ≠ idx.val →
            mfArc k n hk hn p =
              deBruijnAppendArc k n hk hn v (cyclicWindow k n hk w idx ⟨n - 1, by omega⟩) →
            (∀ q : Fin (n - 1), cyclicWindow k n hk w idx ⟨q.val, by have := q.is_lt; omega⟩ =
              (finWordBaseEquiv k (n - 1) hk).symm v q) → False := by
          intro p idx v hp_lo hp_hi hne_idx hpeq hpref_v
          have hwin_idx : cyclicWindow k n hk w idx =
              (finWordBaseEquiv k n hk).symm (mfArc k n hk hn p) := by
            funext l
            have hl_lt := l.is_lt
            rw [hpeq, deBruijn_word_appendArc]
            split_ifs with hl
            · exact hpref_v ⟨l.val, hl⟩
            · have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hl_eq]
          exact hne_idx (congrArg Fin.val (hw ((hwin_pre p (by omega) hp_hi).trans hwin_idx.symm)))
        have hchain : ∀ (d : ℕ) (hd : s + 1 + d ≤ n - 1),
            ∀ q : Fin (n - 1),
              cyclicWindow k n hk w ⟨t.val - (n - 1) + 1 + d, by
                have := t.is_lt; omega⟩ ⟨q.val, by have := q.is_lt; omega⟩ =
                (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn (s + 1 + d)) q := by
          intro d
          induction d with
          | zero =>
            intro _ q
            have hhead : (deBruijnDigraph k n hk hn).head (mfArc k n hk hn s) =
                mfVert k n hk hn (s + 1) := (mfVert_succ k n hk hn s).symm
            have hcoord := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hhead) q
            simp only [deBruijnDigraph, Equiv.symm_apply_apply] at hcoord
            rw [← hcoord, ← hwin_w_t]
            simp only [cyclicWindow, add_zero]
            congr 1
            exact Fin.ext (by
              dsimp only
              have h1 : t.val - (n - 1) + 1 + q.val = t.val - (n - 1) + (q.val + 1) := by omega
              rw [h1])
          | succ d ih =>
            intro hd q
            have hpref := ih (by omega)
            let idx : Fin (k ^ n) := ⟨t.val - (n - 1) + 1 + d, by have := t.is_lt; omega⟩
            let c : Fin k := cyclicWindow k n hk w idx ⟨n - 1, by omega⟩
            have hc0 : c = ⟨0, hk⟩ := by
              by_contra hcne
              have hc1 : 1 ≤ c.val := by
                have : c.val ≠ 0 := fun h => hcne (Fin.ext h)
                omega
              obtain ⟨p, hp_lo, hp_hi, hpeq⟩ := hstep_full (s + 1 + d) (by omega) (by omega) c hc1
              exact hwin_pre_dup p idx (mfVert k n hk hn (s + 1 + d)) hp_lo hp_hi
                (by dsimp only [idx]; omega) hpeq hpref
            have hstep_v : (deBruijnDigraph k n hk hn).head (mfArc k n hk hn (s + 1 + d)) =
                mfVert k n hk hn (s + 1 + (d + 1)) := by
              have h1 : s + 1 + (d + 1) = (s + 1 + d) + 1 := by omega
              rw [h1, mfVert_succ]
            have hcoord := congrFun (congrArg (finWordBaseEquiv k (n - 1) hk).symm hstep_v) q
            simp only [deBruijnDigraph, Equiv.symm_apply_apply] at hcoord
            rw [← hcoord, mfArc, deBruijn_word_appendArc]
            split_ifs with hq1
            · have h1 := hpref ⟨q.val + 1, hq1⟩
              rw [← h1]
              simp only [cyclicWindow]
              congr 1
              exact Fin.ext (by
                dsimp only [idx]
                have ha : t.val - (n - 1) + 1 + (d + 1) + q.val =
                    t.val - (n - 1) + 1 + d + (q.val + 1) := by omega
                rw [ha])
            · dsimp only at hq1
              have hq_lt := q.is_lt
              have hq_eq : q.val = n - 2 := by omega
              have hzero_u := (mfVert_initial_word k n hk2 hn2 (s + 1 + d) (by omega)).right
              have hmod_c : (t.val - (n - 1) + 1 + (d + 1) + q.val) % k ^ n =
                  (idx.val + (n - 1)) % k ^ n := by
                congr 1; simp only [idx]; omega
              have hc_val : cyclicWindow k n hk w ⟨t.val - (n - 1) + 1 + (d + 1), by
                  have := t.is_lt; omega⟩ ⟨q.val, by omega⟩ = c := by
                simp only [cyclicWindow, c, hmod_c]
              rw [hc_val, hc0]
              exact Fin.ext (by simp only [hzero_u, Nat.zero_mod])
        let idxEnd : Fin (k ^ n) := ⟨t.val - s, by have := t.is_lt; omega⟩
        have hpref_end : ∀ q : Fin (n - 1),
            cyclicWindow k n hk w idxEnd ⟨q.val, by have := q.is_lt; omega⟩ =
              (finWordBaseEquiv k (n - 1) hk).symm (mfVert k n hk hn (n - 1)) q := by
          intro q
          have h := hchain (n - 1 - (s + 1)) (by omega) q
          have hidx_eq : t.val - (n - 1) + 1 + (n - 1 - (s + 1)) = t.val - s := by omega
          have hs_eq : s + 1 + (n - 1 - (s + 1)) = n - 1 := by omega
          simpa only [idxEnd, hidx_eq, hs_eq] using h
        let cEnd : Fin k := cyclicWindow k n hk w idxEnd ⟨n - 1, by omega⟩
        by_cases hc0 : cEnd.val = 0
        · have hwin_end : cyclicWindow k n hk w idxEnd = fun _ => ⟨0, hk⟩ := by
            funext l
            have hl_lt := l.is_lt
            by_cases hl : l.val < n - 1
            · rw [hpref_end ⟨l.val, hl⟩, (mfVert_initial_word k n hk2 hn2 (n - 1) (by omega)).left]
              simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte]
            · have hl_eq : l = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hl_eq]
              exact Fin.ext hc0
          have hwin_zero : cyclicWindow k n hk w ⟨0, hkn_pos⟩ = fun _ => ⟨0, hk⟩ := by
            funext l
            have hl_lt : l.val < t.val := by omega
            have hl_kn : l.val < k ^ n := lt_trans l.is_lt hn_lt_kn
            simp only [cyclicWindow, zero_add, Nat.mod_eq_of_lt hl_kn]
            rw [hpre ⟨l.val, hl_kn⟩ hl_lt, hmf_init_zero ⟨l.val, hl_kn⟩ l.is_lt]
          have hEq := hw (hwin_zero.trans hwin_end.symm)
          have hval : 0 = t.val - s := congrArg Fin.val hEq
          omega
        · obtain ⟨p, hp_lo, hp_hi, hpeq⟩ := hstep_full (n - 1) (by omega) le_rfl cEnd (by omega)
          exact hwin_pre_dup p idxEnd (mfVert k n hk hn (n - 1)) hp_lo hp_hi
            (by dsimp only [idxEnd]; omega) hpeq hpref_end


end Cslib.Combinatorics.DeBruijnUniversalCycles
