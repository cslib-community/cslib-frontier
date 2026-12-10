/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.HamiltonianCount
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Karp–Bax inclusion–exclusion Hamiltonian path counting on the word RAM

Checked explicit standard-basis word-RAM (`Cslib.WordRAM.Basis.standard`) implementation of Karp
and Bax's inclusion–exclusion Hamiltonian-path counter
(`CslibFrontier.Algorithms.Lean.TSP.HamiltonianCount`) [Karp1982] [Bax1993]
([FominKratsch2010], Section 4.2.2, Theorem 4.5 and Eq. (4.4)):

* **`program`**: explicit computable `20`-register width-blind `Program .standard countRegs` that,
  given an `n`-vertex directed graph `I : Instance` encoded as `I.n` followed by the `n × n`
  row-major adjacency matrix (`0`/`1` words), computes `#(hamPaths I.adj)` in at most
  `countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)` standard-basis instructions at every width `w`
  with `I.FitsWidth w`.
* **`decideProgram`**: explicit computable `20`-register width-blind `Program .standard decideRegs`
  that decides `(hamPaths I.adj).Nonempty` (returning `1` or `0`) within
  `decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)` instructions.

For `n = 0`, both programs immediately return `1`. For `n ≥ 1`, subsets `S ⊆ Fin n` are enumerated
by bitmasks `mask ∈ [0, 2 ^ n)`. Using `2 * n` working words (`cur`, `next`) placed immediately
after the encoded input at `n² + 2`, each mask iteration initializes `cur[u] = [u ∈ S]` and its
subset parity `#S % 2`, runs `n - 1` rounds of restricted matrix–vector multiplication maintaining
row addresses and bit powers additively (without using the multiplier instruction), sums `cur` into
`evenSum` or `oddSum` according to `#S % 2 = n % 2`, and subtracts `evenSum - oddSum` at the end.
Neither program reads the machine word size (`¬ReadsWidth`).

## Word-size condition

During every mask `k < 2 ^ n` and round `r < n`, every entry `walkCountFrom I.adj S r u` is at
most `n ^ r`, so `totalWalkCount I.adj S ≤ (n + 1) ^ n` and both partial sums `evenSum` and
`oddSum` stay at most `2 ^ n * (n + 1) ^ n`. The envelope
`I.wordBound = 4 * (2 ^ I.n * (I.n + 1) ^ I.n + (I.n + 1) ^ 2 + 16)` (requiring `O(n log n)`-bit
words, matching [FominKratsch2010], Section 4.2.2) covers the input, all working addresses, and all
accumulated walk counts.

## Main definitions

* `Cslib.Algorithms.WordRAM.HamiltonianCount.Instance`: directed graph instance and flat
  word-RAM encoding (`Instance.encode`, `Instance.wordBound`, `Instance.FitsWidth`).
* `Cslib.Algorithms.WordRAM.HamiltonianCount.countRegs`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.program`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.countTimeFactor`: explicit computable width-blind
  standard-basis Word-RAM program counting Hamiltonian paths, with its register count and
  time-bound constant factor.
* `Cslib.Algorithms.WordRAM.HamiltonianCount.decideRegs`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.decideProgram`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.decideTimeFactor`: explicit computable width-blind
  standard-basis Word-RAM program deciding existence of a Hamiltonian path, with its register count
  and time-bound constant factor.

## Main results

* `Cslib.Algorithms.WordRAM.HamiltonianCount.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.not_readsWidth_decideProgram`: width-blindness.
* `Cslib.Algorithms.WordRAM.HamiltonianCount.computesInTime_program`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.computesInTime_decideProgram`:
  `O((I.n ^ 3 + 1) * 2 ^ I.n)` instruction bounds for counting and deciding Hamiltonian paths.

## References

* [E. T. Bax, *Inclusion and exclusion algorithm for the Hamiltonian path problem*][Bax1993]
* [F. V. Fomin and D. Kratsch, *Exact Exponential Algorithms*][FominKratsch2010], Section 4.2.2
* [R. M. Karp, *Dynamic programming meets the principle of inclusion and exclusion*][Karp1982]
-/

public section

namespace Cslib.Algorithms.WordRAM.HamiltonianCount

open Cslib.Algorithms.Lean.TSP
open Cslib.Algorithms.Lean.Yates
open Cslib.WordRAM
open Finset

private def finPrefSum {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ v : Fin n, if v.val < k then f v else 0

private theorem finPrefSum_zero {n : ℕ} (f : Fin n → ℕ) : finPrefSum f 0 = 0 := by
  simp [finPrefSum]

private theorem finPrefSum_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    finPrefSum f n = ∑ v : Fin n, f v :=
  Finset.sum_congr rfl fun v _ => by simp [v.isLt]

private theorem finPrefSum_mono {n : ℕ} (f : Fin n → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    finPrefSum f k₁ ≤ finPrefSum f k₂ := by
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega

private theorem finPrefSum_succ {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    finPrefSum f (k + 1) = finPrefSum f k + f ⟨k, hk⟩ := by
  have hsplit : ∀ v : Fin n,
      (if v.val < k + 1 then f v else 0) =
        (if v.val < k then f v else 0) + (if v = ⟨k, hk⟩ then f v else 0) := fun v => by
    rcases lt_trichotomy v.val k with hlt | heq | hgt
    · have hne : v ≠ ⟨k, hk⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, hlt.trans (Nat.lt_succ_self k), hne]
    · have hv : v = ⟨k, hk⟩ := Fin.ext heq
      subst hv
      simp
    · have hne : v ≠ ⟨k, hk⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, show ¬ v.val < k by omega, show ¬ v.val < k + 1 by omega]
  simp only [finPrefSum, hsplit, Finset.sum_add_distrib]
  congr 1
  simp

private theorem totalWalkCount_succ_vertices {n : ℕ} (hn : 0 < n)
    (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    (∑ u : Fin n, walkCountFrom adj S (n - 1) u) = totalWalkCount adj S := by
  cases n with
  | zero => omega
  | succ m => rfl

/-! ## Encoded instances and walk-count bounds -/

/-- A directed graph on `Fin n` given by its boolean adjacency matrix. -/
structure Instance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Adjacency predicate `adj u v = true` when `(u, v)` is an arc. -/
  adj : Fin n → Fin n → Bool

namespace Instance

/-- Flat Word-RAM input `[n] ++ rowMajor adj`. -/
@[expose] def encode (I : Instance) : List ℕ :=
  I.n :: (List.finRange I.n).flatMap fun u =>
    List.ofFn fun v => if I.adj u v then 1 else 0

/-- Word-size envelope covering the input matrix, `O(n²)` working addresses, and `n^n`-scale walk
counts accumulated across `2 ^ n` subsets. -/
@[expose] def wordBound (I : Instance) : ℕ :=
  4 * (2 ^ I.n * (I.n + 1) ^ I.n + (I.n + 1) ^ 2 + 16)

/-- Width admissibility predicate for `Instance`. -/
abbrev FitsWidth (I : Instance) (w : ℕ) : Prop :=
  Fits w I.wordBound

private theorem one_le_word_prod (n : ℕ) : 1 ≤ 2 ^ n * (n + 1) ^ n :=
  Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ (by omega))

@[simp] theorem length_encode (I : Instance) : I.encode.length = I.n * I.n + 1 := by
  simp [encode, List.length_flatMap]

theorem inputFits (I : Instance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  have h1 := one_le_word_prod I.n
  unfold FitsWidth wordBound at hfit
  rw [Instance.encode, ← List.singleton_append]
  simp only [List.ofFn_eq_map]
  exact InputFits.flatMap_finRange [I.n] (fun u v => if I.adj u v then 1 else 0)
    (by simp only [List.length_singleton]; fits)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; fits)
    (fun _ _ => by split_ifs <;> fits)

private theorem init_mem_zero {r : ℕ} (I : Instance) :
    (Data.init I.encode : Data r).mem 0 = I.n * I.n + 1 := by
  rw [Data.init_mem_zero, length_encode]

private theorem init_mem_n {r : ℕ} (I : Instance) :
    (Data.init I.encode : Data r).mem 1 = I.n := by
  rw [Data.init_mem_succ, encode, List.getD_cons_zero]

private theorem init_mem_adj {r : ℕ} (I : Instance) (u v : Fin I.n) :
    (Data.init I.encode : Data r).mem (2 + u.val * I.n + v.val) = if I.adj u v then 1 else 0 := by
  rw [show (2 : ℕ) + u.val * I.n + v.val =
      [I.n].length + 1 + (u.val * I.n + v.val) by simp [Nat.add_assoc],
    Instance.encode, ← List.singleton_append]
  simp only [List.ofFn_eq_map]
  exact Data.init_mem_flatMap_finRange (r := r) [I.n] (fun u' v' => if I.adj u' v' then 1 else 0)
    u v

end Instance

private theorem walkCountFrom_le_pow {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (r : ℕ) (u : Fin n) : walkCountFrom adj S r u ≤ n ^ r := by
  induction r generalizing u with
  | zero =>
    simp only [walkCountFrom, pow_zero]
    split_ifs <;> omega
  | succ r ih =>
    rw [walkCountFrom, pow_succ']
    calc
      ∑ v : Fin n, (if u ∈ S ∧ adj u v then walkCountFrom adj S r v else 0)
          ≤ ∑ _v : Fin n, n ^ r := by
            refine Finset.sum_le_sum fun v _ => ?_
            split_ifs
            · exact ih v
            · exact Nat.zero_le _
      _ = n * n ^ r := by simp

private theorem totalWalkCount_le {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    totalWalkCount adj S ≤ (n + 1) ^ n := by
  cases n with
  | zero => simp [totalWalkCount]
  | succ m =>
    rw [totalWalkCount]
    calc
      ∑ u : Fin (m + 1), walkCountFrom adj S m u
          ≤ ∑ _u : Fin (m + 1), (m + 1) ^ m :=
            Finset.sum_le_sum fun u _ => walkCountFrom_le_pow adj S m u
      _ = (m + 1) * (m + 1) ^ m := by simp
      _ = (m + 1) ^ (m + 1) := by rw [← pow_succ']
      _ ≤ (m + 2) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _

/-! ## Pure subset-prefix and inclusion–exclusion lemmas -/

private def PrefixSet (I : Instance) (mask k : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun i => i.val < k ∧ mask.testBit i.val = true

private theorem prefixSet_zero (I : Instance) (mask : ℕ) : PrefixSet I mask 0 = ∅ := by
  simp [PrefixSet]

private theorem prefixSet_full (I : Instance) (mask : ℕ) :
    PrefixSet I mask I.n = maskSet I.n mask := by
  ext i
  simp [PrefixSet, maskSet]

private theorem prefixSet_succ (I : Instance) (mask : ℕ) {k : ℕ} (hk : k < I.n) :
    PrefixSet I mask (k + 1) =
      if mask.testBit k then insert ⟨k, hk⟩ (PrefixSet I mask k) else PrefixSet I mask k := by
  ext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    split_ifs <;> simp_all [PrefixSet]
  · have hjk : j.val ≠ k := fun h => hj (Fin.ext h)
    have : j.val ≤ k ↔ j.val < k := by omega
    split_ifs <;> simp [PrefixSet, this, hj]

private theorem notMem_prefixSet (I : Instance) (mask : ℕ) {k : ℕ} (hk : k < I.n) :
    (⟨k, hk⟩ : Fin I.n) ∉ PrefixSet I mask k := by
  simp [PrefixSet]

private def evenPart (I : Instance) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m,
    if (maskSet I.n j).card % 2 = I.n % 2 then totalWalkCount I.adj (maskSet I.n j) else 0

private def oddPart (I : Instance) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m,
    if (maskSet I.n j).card % 2 ≠ I.n % 2 then totalWalkCount I.adj (maskSet I.n j) else 0

private theorem evenPart_zero (I : Instance) : evenPart I 0 = 0 := by
  simp [evenPart]

private theorem oddPart_zero (I : Instance) : oddPart I 0 = 0 := by
  simp [oddPart]

private theorem evenPart_succ (I : Instance) (k : ℕ) :
    evenPart I (k + 1) = evenPart I k +
      if (maskSet I.n k).card % 2 = I.n % 2 then totalWalkCount I.adj (maskSet I.n k) else 0 :=
  Finset.sum_range_succ _ k

private theorem oddPart_succ (I : Instance) (k : ℕ) :
    oddPart I (k + 1) = oddPart I k +
      if (maskSet I.n k).card % 2 ≠ I.n % 2 then totalWalkCount I.adj (maskSet I.n k) else 0 :=
  Finset.sum_range_succ _ k

private theorem part_le_mul (I : Instance) {m : ℕ} (hm : m ≤ 2 ^ I.n) :
    evenPart I m ≤ 2 ^ I.n * (I.n + 1) ^ I.n ∧ oddPart I m ≤ 2 ^ I.n * (I.n + 1) ^ I.n := by
  have hbound : ∀ (p : ℕ → Prop) [DecidablePred p],
      ∑ j ∈ Finset.range m, (if p j then totalWalkCount I.adj (maskSet I.n j) else 0) ≤
        2 ^ I.n * (I.n + 1) ^ I.n := fun p _ => by
    calc ∑ j ∈ Finset.range m, (if p j then totalWalkCount I.adj (maskSet I.n j) else 0)
        ≤ ∑ _j ∈ Finset.range m, (I.n + 1) ^ I.n := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact totalWalkCount_le I.adj _
          · exact Nat.zero_le _
      _ = m * (I.n + 1) ^ I.n := by simp
      _ ≤ 2 ^ I.n * (I.n + 1) ^ I.n := Nat.mul_le_mul_right _ hm
  exact ⟨hbound _, hbound _⟩

private theorem evenPart_sub_oddPart (I : Instance) :
    (evenPart I (2 ^ I.n) : ℤ) - (oddPart I (2 ^ I.n) : ℤ) = #(hamPaths I.adj) := by
  have hcast : ∀ (m : ℕ), (evenPart I m : ℤ) - (oddPart I m : ℤ) =
      ∑ j ∈ Finset.range m,
        (-1 : ℤ) ^ (I.n - (maskSet I.n j).card) * (totalWalkCount I.adj (maskSet I.n j) : ℤ) := by
    intro m
    induction m with
    | zero => simp [evenPart, oddPart]
    | succ m ih =>
      rw [evenPart_succ, oddPart_succ, Finset.sum_range_succ]
      push_cast
      have hcard_le : (maskSet I.n m).card ≤ I.n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (maskSet I.n m)
      have hpar : ((-1 : ℤ) ^ (I.n - (maskSet I.n m).card)) =
          if (maskSet I.n m).card % 2 = I.n % 2 then 1 else -1 := by
        have hdiff : Even (I.n - (maskSet I.n m).card) ↔ (maskSet I.n m).card % 2 = I.n % 2 := by
          rw [Nat.even_iff]
          omega
        by_cases hp : (maskSet I.n m).card % 2 = I.n % 2
        · simp [hp, (hdiff.2 hp).neg_one_pow]
        · have hodd : Odd (I.n - (maskSet I.n m).card) := by
            rw [Nat.odd_iff]
            have : ¬ Even (I.n - (maskSet I.n m).card) := fun h => hp (hdiff.1 h)
            rw [Nat.even_iff] at this
            omega
          simp [hp, hodd.neg_one_pow]
      by_cases hp : (maskSet I.n m).card % 2 = I.n % 2
      · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false] at hpar ⊢
        rw [hpar, one_mul]
        omega
      · simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true] at hpar ⊢
        rw [hpar]
        omega
  rw [hcast, ← countHamPaths_eq I.adj, countHamPaths, fin_foldl_eq_sum]
  have hsum_fin :
      (∑ k : Fin (2 ^ I.n),
        (-1 : ℤ) ^ (I.n - maskCard I.n k) * (subsetWalks I.adj k : ℤ)) =
      ∑ k : Fin (2 ^ I.n),
        (-1 : ℤ) ^ (I.n - (maskSet I.n k.val).card) *
          (totalWalkCount I.adj (maskSet I.n k.val) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [maskCard_eq_card_maskSet, subsetWalks_eq]
  rw [hsum_fin, Finset.sum_range]

private theorem evenPart_sub_oddPart_nat (I : Instance) :
    evenPart I (2 ^ I.n) - oddPart I (2 ^ I.n) = #(hamPaths I.adj) := by
  have h := evenPart_sub_oddPart I
  omega

private theorem card_hamPaths_zero (I : Instance) (hn : I.n = 0) : #(hamPaths I.adj) = 1 := by
  rcases I with ⟨n, adj⟩
  dsimp only at hn
  subst hn
  have h := evenPart_sub_oddPart_nat ⟨0, adj⟩
  have h0 : maskSet 0 0 = ∅ := Finset.eq_empty_of_isEmpty _
  rw [← h]
  simp [evenPart, oddPart, totalWalkCount, Finset.filter_singleton, h0]

/-! ## Word-size envelope arithmetic helpers -/

private theorem sq_add_two_n_add_two_le_wordBound (I : Instance) :
    I.n * I.n + 2 + 2 * I.n ≤ I.wordBound := by
  have h1 := Instance.one_le_word_prod I.n
  unfold Instance.wordBound
  nlinarith

private theorem fits_layout {w : ℕ} {I : Instance} (hfit : I.FitsWidth w) :
    Fits w (I.n * I.n + 2 + 2 * I.n) :=
  hfit.of_le (sq_add_two_n_add_two_le_wordBound I)

private theorem fits_two_pow {w : ℕ} {I : Instance} (hfit : I.FitsWidth w) :
    Fits w (2 ^ I.n) := by
  have h1 : 1 ≤ (I.n + 1) ^ I.n := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ I.n ≤ 2 ^ I.n * (I.n + 1) ^ I.n := Nat.le_mul_of_pos_right _ h1
  exact hfit.of_le (by unfold Instance.wordBound; omega)

private theorem totalWalkCount_le_wordBound (I : Instance) (S : Finset (Fin I.n)) :
    totalWalkCount I.adj S ≤ I.wordBound := by
  have hle := totalWalkCount_le I.adj S
  have hpow : (I.n + 1) ^ I.n ≤ 2 ^ I.n * (I.n + 1) ^ I.n :=
    Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  unfold Instance.wordBound
  omega

private theorem walkCountFrom_le_wordBound (I : Instance) (S : Finset (Fin I.n))
    {r : ℕ} (hr : r ≤ I.n) (u : Fin I.n) :
    walkCountFrom I.adj S r u ≤ I.wordBound := by
  have hle := walkCountFrom_le_pow I.adj S r u
  have hpow : I.n ^ r ≤ (I.n + 1) ^ I.n :=
    (Nat.pow_le_pow_left (Nat.le_succ _) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
  have hprod : (I.n + 1) ^ I.n ≤ 2 ^ I.n * (I.n + 1) ^ I.n :=
    Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  unfold Instance.wordBound
  omega

/-! ## Explicit structured Word-RAM programs -/

/-- Number of registers used by `program`. -/
abbrev countRegs : ℕ := 20

/-- Number of registers used by `decideProgram`. -/
abbrev decideRegs : ℕ := 20

/-- Constant factor in `computesInTime_program`. -/
@[expose] def countTimeFactor : ℕ := 72

/-- Constant factor in `computesInTime_decideProgram`. -/
@[expose] def decideTimeFactor : ℕ := 72

private abbrev rZero : Fin countRegs := 0
private abbrev rOne : Fin countRegs := 1
private abbrev rN : Fin countRegs := 2
private abbrev rNMinus1 : Fin countRegs := 3
private abbrev rNPar : Fin countRegs := 4
private abbrev rCurBase : Fin countRegs := 5
private abbrev rNextBase : Fin countRegs := 6
private abbrev rPowN : Fin countRegs := 7
private abbrev rMask : Fin countRegs := 8
private abbrev rEven : Fin countRegs := 9
private abbrev rOdd : Fin countRegs := 10
private abbrev rPar : Fin countRegs := 11
private abbrev rRound : Fin countRegs := 12
private abbrev rU : Fin countRegs := 13
private abbrev rBit : Fin countRegs := 14
private abbrev rRowAddr : Fin countRegs := 15
private abbrev rV : Fin countRegs := 16
private abbrev rAcc : Fin countRegs := 17
private abbrev rTmp0 : Fin countRegs := 18
private abbrev rTmp1 : Fin countRegs := 19

private def prologueCode : Code .standard countRegs :=
  ram[ rZero ← #0; rOne ← #1; rN ← *rOne ]

private def setupPosInit : Code .standard countRegs :=
  ram[
    rNMinus1 ← rN - rOne;
    rNPar ← rN &&& rOne;
    rCurBase ← *rZero;
    rCurBase ← rCurBase + rOne;
    rNextBase ← rCurBase + rN;
    rPowN ← #1;
    rU ← #0 ]

private def setupPowStep : Code .standard countRegs :=
  ram[ rPowN ← rPowN + rPowN; rU ← rU + rOne ]

private def setupMaskInit : Code .standard countRegs :=
  ram[ rMask ← #0; rEven ← #0; rOdd ← #0 ]

private def setupPosCode : Code .standard countRegs :=
  .seq setupPosInit (.seq (.loop (.lt rU rN) setupPowStep) setupMaskInit)

private def initCurInit : Code .standard countRegs :=
  ram[ rPar ← #0; rU ← #0; rBit ← #1 ]

private def initCurStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rMask &&& rBit;
    rTmp1 ← rCurBase + rU;
    if rZero < rTmp0 then [
      *rTmp1 ← rOne;
      rPar ← rOne - rPar
    ] else [
      *rTmp1 ← rZero
    ];
    rBit ← rBit + rBit;
    rU ← rU + rOne ]

private def initCurCode : Code .standard countRegs :=
  .seq initCurInit (.loop (.lt rU rN) initCurStep)

private def dotStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rRowAddr + rV;
    rTmp0 ← *rTmp0;
    if rZero < rTmp0 then [
      rTmp1 ← rCurBase + rV;
      rTmp1 ← *rTmp1;
      rAcc ← rAcc + rTmp1
    ] else [
      ⟪.skip⟫
    ];
    rV ← rV + rOne ]

private def dotLoopInit : Code .standard countRegs :=
  ram[ rV ← #0 ]

private def dotLoopCode : Code .standard countRegs :=
  .seq dotLoopInit (.loop (.lt rV rN) dotStep)

private def stepCellPre : Code .standard countRegs :=
  ram[ rAcc ← #0; rTmp0 ← rMask &&& rBit ]

private def stepCellPost : Code .standard countRegs :=
  ram[
    rTmp0 ← rNextBase + rU;
    *rTmp0 ← rAcc;
    rBit ← rBit + rBit;
    rRowAddr ← rRowAddr + rN;
    rU ← rU + rOne ]

private def stepCellCode : Code .standard countRegs :=
  .seq stepCellPre (.seq (.branch (.lt rZero rTmp0) dotLoopCode .skip) stepCellPost)

private def copyStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rNextBase + rU;
    rTmp1 ← *rTmp0;
    rTmp0 ← rCurBase + rU;
    *rTmp0 ← rTmp1;
    rU ← rU + rOne ]

private def roundInitU : Code .standard countRegs :=
  ram[ rU ← #0; rBit ← #1; rRowAddr ← #2 ]

private def roundInitCopy : Code .standard countRegs :=
  ram[ rU ← #0 ]

private def roundInc : Code .standard countRegs :=
  ram[ rRound ← rRound + rOne ]

private def roundStep : Code .standard countRegs :=
  .seq roundInitU
    (.seq (.loop (.lt rU rN) stepCellCode)
      (.seq roundInitCopy (.seq (.loop (.lt rU rN) copyStep) roundInc)))

private def roundsInit : Code .standard countRegs :=
  ram[ rRound ← #0 ]

private def roundsCode : Code .standard countRegs :=
  .seq roundsInit (.loop (.lt rRound rNMinus1) roundStep)

private def sumInit : Code .standard countRegs :=
  ram[ rAcc ← #0; rU ← #0 ]

private def sumStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rCurBase + rU;
    rTmp0 ← *rTmp0;
    rAcc ← rAcc + rTmp0;
    rU ← rU + rOne ]

private def sumUpdate : Code .standard countRegs :=
  ram[
    if rPar = rNPar then [
      rEven ← rEven + rAcc
    ] else [
      rOdd ← rOdd + rAcc
    ];
    rMask ← rMask + rOne ]

private def sumAndUpdateCode : Code .standard countRegs :=
  .seq sumInit (.seq (.loop (.lt rU rN) sumStep) sumUpdate)

private def maskStep : Code .standard countRegs :=
  .seq initCurCode (.seq roundsCode sumAndUpdateCode)

private def finalSubCode : Code .standard countRegs :=
  ram[ rAcc ← rEven - rOdd ]

private def countPosCode : Code .standard countRegs :=
  .seq setupPosCode (.seq (.loop (.lt rMask rPowN) maskStep) finalSubCode)

private def countCode : Code .standard countRegs :=
  .seq prologueCode (.branch (.eq rN rZero) (ram[ rAcc ← #1 ]) countPosCode)

private def decidePostCode : Code .standard decideRegs :=
  .branch (.lt rZero rAcc) (ram[ rAcc ← #1 ]) (ram[ rAcc ← #0 ])

private def decideCode : Code .standard decideRegs :=
  .seq countCode decidePostCode

/-- Standard-basis width-blind Word-RAM program computing `#(hamPaths I.adj)` in
`O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions. -/
def program : Program .standard countRegs :=
  countCode.program rAcc

/-- Standard-basis width-blind Word-RAM program deciding `(hamPaths I.adj).Nonempty` (`1` or `0`)
in `O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions. -/
def decideProgram : Program .standard decideRegs :=
  decideCode.program rAcc

/-- `program` never reads the machine word size (`¬ReadsWidth`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) rAcc

/-- `decideProgram` never reads the machine word size (`¬ReadsWidth`). -/
theorem not_readsWidth_decideProgram : ¬ decideProgram.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) rAcc

/-! ## Symbolic execution and loop invariants -/

private structure FixedRegs (I : Instance) (s : Data countRegs) : Prop where
  zero : s.regs rZero = 0
  one : s.regs rOne = 1
  n_eq : s.regs rN = I.n
  nMinus1 : s.regs rNMinus1 = I.n - 1
  nPar : s.regs rNPar = I.n % 2
  curB : s.regs rCurBase = I.n * I.n + 2
  nextB : s.regs rNextBase = I.n * I.n + 2 + I.n
  powN : s.regs rPowN = 2 ^ I.n

private def AdjIntact (I : Instance) (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Fin I.n, mem (2 + u.val * I.n + v.val) = if I.adj u v then 1 else 0

private theorem AdjIntact.update_of_ge {I : Instance} {mem : ℕ → ℕ} (h : AdjIntact I mem)
    {a v : ℕ} (ha : I.n * I.n + 2 ≤ a) : AdjIntact I (Function.update mem a v) := fun x y => by
  have hlt : x.val * I.n + y.val < I.n * I.n := Cslib.Matrix.pairIndex_lt (x, y)
  rw [Function.update_of_ne (by omega)]
  exact h x y

private def VecAt {n : ℕ} (base : ℕ) (vec : Fin n → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u : Fin n, mem (base + u.val) = vec u

private theorem VecAt.update_of_ge {n base : ℕ} {vec : Fin n → ℕ} {mem : ℕ → ℕ}
    (h : VecAt base vec mem) {a v : ℕ} (ha : base + n ≤ a) :
    VecAt base vec (Function.update mem a v) := fun u => by
  rw [Function.update_of_ne (by have := u.isLt; omega)]
  exact h u

private theorem exec_setupPos {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (s₀ : Data countRegs) (h0 : s₀.regs rZero = 0) (h1 : s₀.regs rOne = 1)
    (hn : s₀.regs rN = I.n) (hm0 : s₀.mem 0 = I.n * I.n + 1)
    (hadj : AdjIntact I s₀.mem) :
    ∃ s, ExecWithin w setupPosCode s₀ s (4 * I.n + 12) ∧
      FixedRegs I s ∧
      AdjIntact I s.mem ∧
      s.regs rMask = 0 ∧ s.regs rEven = 0 ∧ s.regs rOdd = 0 := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  have hmod : I.n &&& 1 = I.n % 2 := Nat.and_one_is_mod I.n
  wram_exec * [setupPosCode, setupPosInit, h0, h1, hn, hm0, hmod]
  wram_loop_count
    (fun k y => y.mem = s₀.mem ∧ y.regs rPowN = 2 ^ k)
    limit I.n cost 2 [Nat.pow_zero]
  · intro k hk v m hidx ⟨hm, hp⟩
    have hp_eq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have hp_le : 2 ^ (k + 1) ≤ 2 ^ I.n := Nat.pow_le_pow_right two_pos hk
    have hp_fit : Fits w (2 ^ (k + 1)) := hpow.of_le hp_le
    wram_exec * [setupPowStep, hidx, hp, hp_eq]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp⟩
  · intro v m _ ⟨hm, hp⟩
    wram_exec * [setupMaskInit]
    exact ⟨by regs_frame, by wram_simp [hm, hadj], by regs_frame, by regs_frame, by regs_frame⟩

private theorem exec_initCur {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    {mask : ℕ} (s : Data countRegs) (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hmask : s.regs rMask = mask) :
    ∃ z, ExecWithin w initCurCode s z (10 * I.n + 5) ∧
      AdjIntact I z.mem ∧
      z.regs rPar = (maskSet I.n mask).card % 2 ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) 0) z.mem := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  wram_exec * [initCurCode, initCurInit]
  wram_loop_count
    (fun k y => AdjIntact I y.mem ∧ y.regs rBit = 2 ^ k ∧
      y.regs rPar = (PrefixSet I mask k).card % 2 ∧
      ∀ u : Fin I.n, u.val < k →
        y.mem (I.n * I.n + 2 + u.val) = if mask.testBit u.val then 1 else 0)
    limit I.n cost 8 [Nat.pow_zero, prefixSet_zero, Finset.card_empty]
  · intro k hk v m hidx ⟨hadj_k, hbit, hpar, hcur⟩
    have hpow2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have hpow_fit : Fits w (2 ^ (k + 1)) := hpow.of_le (Nat.pow_le_pow_right two_pos hk)
    have hbit_fit : Fits w (2 ^ k) := hpow.of_le (Nat.pow_le_pow_right two_pos hk.le)
    have hps := prefixSet_succ I mask hk
    have hnm := notMem_prefixSet I mask hk
    rcases Bool.eq_false_or_eq_true (mask.testBit k) with htb | htb
    · have hand : mask &&& 2 ^ k = 2 ^ k := by simp [Nat.and_two_pow, htb]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      wram_exec * [initCurStep, hidx, hbit, hpar, hand, hpos, hpow2]
      refine ⟨by wram_simp, ?_, by wram_simp, ?_, fun u hu => ?_⟩
      · wram_simp [Data.write_mem]
        exact hadj_k.update_of_ge (by omega)
      · wram_simp [hps, htb, Finset.card_insert_of_notMem hnm]
        omega
      · wram_simp [Data.write_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hlt | heq
        · rw [Function.update_of_ne (by omega)]
          exact hcur u hlt
        · rw [heq, Function.update_self, htb]
          rfl
    · have hand : mask &&& 2 ^ k = 0 := by simp [Nat.and_two_pow, htb]
      wram_exec * [initCurStep, hidx, hbit, hpar, hand, hpow2]
      refine ⟨by wram_simp, ?_, by wram_simp, by wram_simp [hps, htb, hpar, Bool.false_eq_true],
        fun u hu => ?_⟩
      · wram_simp [Data.write_mem]
        exact hadj_k.update_of_ge (by omega)
      · wram_simp [Data.write_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hlt | heq
        · rw [Function.update_of_ne (by omega)]
          exact hcur u hlt
        · rw [heq, Function.update_self, htb]
          rfl
  · intro v m _ ⟨hadj_n, _, hpar_n, hcur_n⟩
    refine ⟨by omega, hadj_n, by rw [hpar_n, prefixSet_full], fun u => ?_⟩
    simp only [walkCountFrom, mem_maskSet]
    exact hcur_n u u.isLt

private theorem exec_dotLoop {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (S : Finset (Fin I.n)) {rd : ℕ} (hrd : rd + 1 ≤ I.n) (u : Fin I.n) (huS : u ∈ S)
    (s : Data countRegs) (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj S rd) s.mem)
    (hrow : s.regs rRowAddr = 2 + u.val * I.n) (hacc0 : s.regs rAcc = 0) :
    ∃ z, ExecWithin w dotLoopCode s z (10 * I.n + 3) ∧
      z.mem = s.mem ∧
      z.regs rAcc = walkCountFrom I.adj S (rd + 1) u := by
  have hlay := fits_layout hfit
  let rowFn : Fin I.n → ℕ := fun v => if I.adj u v then walkCountFrom I.adj S rd v else 0
  have hrow_sum : (∑ v : Fin I.n, rowFn v) = walkCountFrom I.adj S (rd + 1) u := by
    simp [walkCountFrom, rowFn, huS]
  have hsum_fit : Fits w (∑ v : Fin I.n, rowFn v) :=
    hrow_sum ▸ hfit.of_le (walkCountFrom_le_wordBound I S hrd u)
  wram_exec * [dotLoopCode, dotLoopInit]
  wram_loop_count
    (fun k y => y.mem = s.mem ∧ y.regs rAcc = finPrefSum rowFn k)
    limit I.n cost 8 [hacc0, finPrefSum_zero]
  · intro k hk v m hidx ⟨hm, hacc⟩
    have hidx_lt : u.val * I.n + k < I.n * I.n := Cslib.Matrix.pairIndex_lt (u, ⟨k, hk⟩)
    have hstep := finPrefSum_succ rowFn hk
    have hle : finPrefSum rowFn (k + 1) ≤ ∑ x : Fin I.n, rowFn x :=
      finPrefSum_eq_sum rowFn ▸ finPrefSum_mono rowFn hk
    have hm_adj : m (2 + u.val * I.n + k) = if I.adj u ⟨k, hk⟩ then 1 else 0 := by
      rw [hm]; exact hadj u ⟨k, hk⟩
    have hm_cur : m (I.n * I.n + 2 + k) = walkCountFrom I.adj S rd ⟨k, hk⟩ := by
      rw [hm]; exact hcur ⟨k, hk⟩
    rcases Bool.eq_false_or_eq_true (I.adj u ⟨k, hk⟩) with ha | ha
    · simp only [ha, ↓reduceIte] at hm_adj
      have hfit_next : Fits w (finPrefSum rowFn k + walkCountFrom I.adj S rd ⟨k, hk⟩) :=
        hsum_fit.of_le (by simpa [hstep, rowFn, ha] using hle)
      wram_exec * [dotStep, hidx, hacc, hm_adj, hm_cur]
      refine ⟨by wram_simp, by wram_simp [hm], ?_⟩
      wram_simp [hstep, rowFn, ha]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hm_adj
      wram_exec * [dotStep, hidx, hacc, hm_adj]
      refine ⟨by wram_simp, by wram_simp [hm], ?_⟩
      wram_simp [hstep, rowFn, ha, hacc, Bool.false_eq_true]
  · intro v m _ ⟨hm, hacc⟩
    exact ⟨by omega, hm, by rw [hacc, finPrefSum_eq_sum, hrow_sum]⟩

private theorem exec_stepCell {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    {mask rd : ℕ} (hrd : rd + 1 ≤ I.n) {u : ℕ} (hu : u < I.n)
    (s : Data countRegs) (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) rd) s.mem)
    (hmask : s.regs rMask = mask) (hu_eq : s.regs rU = u)
    (hbit : s.regs rBit = 2 ^ u) (hrow : s.regs rRowAddr = 2 + u * I.n) :
    ∃ z, ExecWithin w stepCellCode s z (10 * I.n + 12) ∧
      z.mem = Function.update s.mem (I.n * I.n + 2 + I.n + u)
        (walkCountFrom I.adj (maskSet I.n mask) (rd + 1) ⟨u, hu⟩) ∧
      z.regs rBit = 2 ^ (u + 1) ∧
      z.regs rRowAddr = 2 + (u + 1) * I.n ∧
      z.regs rU = u + 1 := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  have hpow2 : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by ring
  have hpow_fit : Fits w (2 ^ (u + 1)) := hpow.of_le (Nat.pow_le_pow_right two_pos hu)
  have hbit_fit : Fits w (2 ^ u) := hpow.of_le (Nat.pow_le_pow_right two_pos hu.le)
  have hrow2 : 2 + u * I.n + I.n = 2 + (u + 1) * I.n := by ring
  have hrow_le : 2 + (u + 1) * I.n ≤ I.n * I.n + 2 := by
    have hmul : (u + 1) * I.n ≤ I.n * I.n := Nat.mul_le_mul_right I.n hu
    omega
  have hrow_fit : Fits w (2 + (u + 1) * I.n) := hlay.of_le (by omega)
  let S := maskSet I.n mask
  rcases Bool.eq_false_or_eq_true (mask.testBit u) with htb | htb
  · have hand : mask &&& 2 ^ u = 2 ^ u := by simp [Nat.and_two_pow, htb]
    have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
    have huS : (⟨u, hu⟩ : Fin I.n) ∈ S := mem_maskSet.2 htb
    refine WP.exists_execWithin ?_
    unfold stepCellCode
    wram_exec * [stepCellPre, hmask, hbit, hand, hpos]
    wram_call (exec_dotLoop I hfit S hrd ⟨u, hu⟩ huS _ (by regs_frame) ..) framed
      [hadj, hcur, hrow] with v m ⟨hm, hacc⟩
    wram_exec * [stepCellPost, hu_eq, hbit, hrow, hpow2, hrow2]
    exact ⟨by wram_simp [Data.write_mem, hm, hacc, S], by wram_simp, by wram_simp, by wram_simp⟩
  · have hand : mask &&& 2 ^ u = 0 := by simp [Nat.and_two_pow, htb]
    have hzero : walkCountFrom I.adj S (rd + 1) ⟨u, hu⟩ = 0 := by
      simp [walkCountFrom, S, mem_maskSet, htb]
    wram_exec * [stepCellCode, stepCellPre, stepCellPost, hmask, hu_eq, hbit, hrow, hand,
      hpow2, hrow2]
    exact ⟨by wram_simp [Data.write_mem, hzero, S], by wram_simp, by wram_simp, by wram_simp⟩

private theorem exec_roundStep {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    {mask rd : ℕ} (hrd : rd + 1 ≤ I.n) (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) rd) s.mem)
    (hmask : s.regs rMask = mask) (hrd_eq : s.regs rRound = rd) :
    ∃ z, ExecWithin w roundStep s z (10 * I.n ^ 2 + 21 * I.n + 9) ∧
      AdjIntact I z.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) (rd + 1)) z.mem ∧
      z.regs rRound = rd + 1 := by
  have hlay := fits_layout hfit
  let S := maskSet I.n mask
  refine WP.exists_execWithin ?_
  unfold roundStep
  wram_exec * [roundInitU]
  wram_loop_count
    (fun k y => AdjIntact I y.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj S rd) y.mem ∧
      y.regs rBit = 2 ^ k ∧ y.regs rRowAddr = 2 + k * I.n ∧
      ∀ j : Fin I.n, j.val < k →
        y.mem (I.n * I.n + 2 + I.n + j.val) = walkCountFrom I.adj S (rd + 1) j)
    limit I.n cost (10 * I.n + 12) [Nat.pow_zero, Nat.zero_mul]
  · exact ⟨hadj, hcur⟩
  · intro k hk v m hidx ⟨hadj_k, hcur_k, hbit_k, hrow_k, hnext_k⟩
    wram_call (exec_stepCell I hfit (mask := mask) (rd := rd) hrd hk _ (by regs_frame) ..) framed
      [hadj_k, hcur_k, hmask, hidx, hbit_k, hrow_k] with v' m' ⟨hm', hbit', hrow', hu'⟩
    refine ⟨le_rfl, hu', hm' ▸ hadj_k.update_of_ge (by omega),
      hm' ▸ hcur_k.update_of_ge (by omega), hbit', hrow', fun j hj => ?_⟩
    rw [hm']
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
    · rw [Function.update_of_ne (by omega)]
      exact hnext_k j hlt
    · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq
      simp [S]
  · intro v₁ m₁ _ ⟨hadj₁, _, _, _, hnext₁⟩
    wram_exec * [roundInitCopy]
    wram_loop_count
      (fun k y => AdjIntact I y.mem ∧
        VecAt (I.n * I.n + 2 + I.n) (walkCountFrom I.adj S (rd + 1)) y.mem ∧
        ∀ j : Fin I.n, j.val < k →
          y.mem (I.n * I.n + 2 + j.val) = walkCountFrom I.adj S (rd + 1) j)
      limit I.n cost 5
    · exact ⟨hadj₁, fun j => hnext₁ j j.isLt⟩
    · intro k hk v m hidx ⟨hadj_c, hnext_c, hdone_c⟩
      have hval : m (I.n * I.n + 2 + I.n + k) = walkCountFrom I.adj S (rd + 1) ⟨k, hk⟩ :=
        hnext_c ⟨k, hk⟩
      wram_exec * [copyStep, hidx, hval]
      refine ⟨by wram_simp, ?_, fun j => ?_, fun j hj => ?_⟩
      · wram_simp [Data.write_mem]
        exact hadj_c.update_of_ge (by omega)
      · wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hnext_c j
      · wram_simp [Data.write_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
        · rw [Function.update_of_ne (by omega)]
          exact hdone_c j hlt
        · obtain rfl : j = ⟨k, hk⟩ := Fin.ext heq
          simp
    · intro v₂ m₂ _ ⟨hadj₂, _, hdone₂⟩
      wram_exec * [roundInc, hrd_eq]
      refine ⟨?_, by wram_simp [hadj₂], fun j => by wram_simp [S, hdone₂ j j.isLt], by wram_simp⟩
      have : I.n * (10 * I.n + 12 + 2) + I.n * (5 + 2) = 10 * I.n ^ 2 + 21 * I.n := by ring
      omega

private theorem exec_rounds {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (hn : 0 < I.n) {mask : ℕ} (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) 0) s.mem)
    (hmask : s.regs rMask = mask) :
    ∃ z, ExecWithin w roundsCode s z ((I.n - 1) * (10 * I.n ^ 2 + 21 * I.n + 11) + 3) ∧
      AdjIntact I z.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) (I.n - 1)) z.mem := by
  refine WP.exists_execWithin ?_
  unfold roundsCode
  wram_exec * [roundsInit]
  wram_loop_count
    (fun k y => AdjIntact I y.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) k) y.mem)
    limit (I.n - 1) cost (10 * I.n ^ 2 + 21 * I.n + 9)
  · exact ⟨hadj, hcur⟩
  · intro rd hrd v m hidx ⟨hadj_r, hcur_r⟩
    wram_call (exec_roundStep I hfit (mask := mask) (rd := rd) (by omega) _ (by regs_frame) ..)
      framed [hadj_r, hcur_r, hmask, hidx] with v' m' ⟨hadj', hcur', hrd'⟩
    exact ⟨le_rfl, hrd', hadj', hcur'⟩
  · intro v m _ ⟨hadj_f, hcur_f⟩
    refine ⟨?_, hadj_f, hcur_f⟩
    have : 10 * I.n ^ 2 + 21 * I.n + 9 + 2 = 10 * I.n ^ 2 + 21 * I.n + 11 := by omega
    rw [this]

private theorem exec_sumAndUpdate {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (hn : 0 < I.n) {mask : ℕ} (hmask_lt : mask < 2 ^ I.n) (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) (I.n - 1)) s.mem)
    (hmask : s.regs rMask = mask) (hpar : s.regs rPar = (maskSet I.n mask).card % 2)
    (heven : s.regs rEven = evenPart I mask) (hodd : s.regs rOdd = oddPart I mask) :
    ∃ z, ExecWithin w sumAndUpdateCode s z (6 * I.n + 8) ∧
      AdjIntact I z.mem ∧
      z.regs rMask = mask + 1 ∧
      z.regs rEven = evenPart I (mask + 1) ∧
      z.regs rOdd = oddPart I (mask + 1) := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  let S := maskSet I.n mask
  let f : Fin I.n → ℕ := walkCountFrom I.adj S (I.n - 1)
  have hsum_eq : (∑ u : Fin I.n, f u) = totalWalkCount I.adj S :=
    totalWalkCount_succ_vertices hn I.adj S
  have hsum_fit : Fits w (∑ u : Fin I.n, f u) :=
    hsum_eq ▸ hfit.of_le (totalWalkCount_le_wordBound I S)
  have hpart := part_le_mul I hmask_lt
  have hle_wb : 2 ^ I.n * (I.n + 1) ^ I.n ≤ I.wordBound := by unfold Instance.wordBound; omega
  wram_exec * [sumAndUpdateCode, sumInit]
  wram_loop_count
    (fun k y => y.mem = s.mem ∧ y.regs rAcc = finPrefSum f k)
    limit I.n cost 4 [finPrefSum_zero]
  · intro k hk v m hidx ⟨hm, hacc⟩
    have hm_cur : m (I.n * I.n + 2 + k) = f ⟨k, hk⟩ := by rw [hm]; exact hcur ⟨k, hk⟩
    have hstep := finPrefSum_succ f hk
    have hle : finPrefSum f (k + 1) ≤ ∑ u : Fin I.n, f u :=
      finPrefSum_eq_sum f ▸ finPrefSum_mono f hk
    have hfit_next : Fits w (finPrefSum f k + f ⟨k, hk⟩) :=
      hsum_fit.of_le (hstep ▸ hle)
    wram_exec * [sumStep, hidx, hacc, hm_cur]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [hstep]⟩
  · intro v m _ ⟨hm, hacc⟩
    have hacc_eq : v rAcc = totalWalkCount I.adj S := by
      rw [hacc, finPrefSum_eq_sum, hsum_eq]
    have hmask_fit : Fits w (mask + 1) := hpow.of_le hmask_lt
    by_cases hp : (maskSet I.n mask).card % 2 = I.n % 2
    · have hev_eq : evenPart I mask + totalWalkCount I.adj S = evenPart I (mask + 1) := by
        rw [evenPart_succ, ite_eq_left hp]
      have hodd_eq : oddPart I mask = oddPart I (mask + 1) := by
        rw [oddPart_succ, ite_eq_right (not_not.2 hp), add_zero]
      have hev_fit : Fits w (evenPart I mask + totalWalkCount I.adj S) :=
        hfit.of_le (hev_eq ▸ hpart.1.trans hle_wb)
      wram_exec * [sumUpdate, hpar, heven, hodd, hmask, hacc_eq, hp]
      exact ⟨by wram_simp [hm, hadj], by wram_simp, by wram_simp [hev_eq],
        by wram_simp [hodd, hodd_eq]⟩
    · have hev_eq : evenPart I mask = evenPart I (mask + 1) := by
        rw [evenPart_succ, ite_eq_right hp, add_zero]
      have hodd_eq : oddPart I mask + totalWalkCount I.adj S = oddPart I (mask + 1) := by
        rw [oddPart_succ, ite_eq_left hp]
      have hodd_fit : Fits w (oddPart I mask + totalWalkCount I.adj S) :=
        hfit.of_le (hodd_eq ▸ hpart.2.trans hle_wb)
      wram_exec * [sumUpdate, hpar, heven, hodd, hmask, hacc_eq, hp]
      exact ⟨by wram_simp [hm, hadj], by wram_simp, by wram_simp [heven, hev_eq],
        by wram_simp [hodd_eq]⟩

private theorem exec_maskStep {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (hn : 0 < I.n) {mask : ℕ} (hmask_lt : mask < 2 ^ I.n) (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hmask : s.regs rMask = mask) (heven : s.regs rEven = evenPart I mask)
    (hodd : s.regs rOdd = oddPart I mask) :
    ∃ z, ExecWithin w maskStep s z (58 * I.n ^ 3 + 16) ∧
      AdjIntact I z.mem ∧
      z.regs rMask = mask + 1 ∧
      z.regs rEven = evenPart I (mask + 1) ∧
      z.regs rOdd = oddPart I (mask + 1) := by
  refine WP.exists_execWithin ?_
  unfold maskStep
  wram_call (exec_initCur I hfit (mask := mask) _ (by regs_frame) ..) framed [hadj, hmask]
    with v₁ m₁ ⟨hadj₁, hpar₁, hcur₁⟩
  wram_call (exec_rounds I hfit hn (mask := mask) _ (by regs_frame) ..) framed [hadj₁, hcur₁, hmask]
    with v₂ m₂ ⟨hadj₂, hcur₂⟩
  wram_call (exec_sumAndUpdate I hfit hn (mask := mask) hmask_lt _ (by regs_frame) ..) framed
    [hadj₂, hcur₂, hmask, hpar₁, heven, hodd] with v₃ m₃ ⟨hadj₃, hmask₃, heven₃, hodd₃⟩
  refine ⟨?_, hadj₃, hmask₃, heven₃, hodd₃⟩
  have h1 : I.n ≤ I.n ^ 3 := Nat.le_self_pow (by norm_num) _
  have h2 : I.n ^ 2 ≤ I.n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 := Nat.mul_le_mul_right (10 * I.n ^ 2 + 21 * I.n + 11) (Nat.sub_le I.n 1)
  have h4 : I.n * (10 * I.n ^ 2 + 21 * I.n + 11) = 10 * I.n ^ 3 + 21 * I.n ^ 2 + 11 * I.n := by
    ring
  nlinarith

private theorem exec_countCode {w : ℕ} (I : Instance) (hfit : I.FitsWidth w) :
    ∃ z, ExecWithin w countCode (.init I.encode) z
        (countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 4) ∧
      z.regs rZero = 0 ∧
      z.regs rAcc = #(hamPaths I.adj) := by
  have hlay := fits_layout hfit
  have hm0 := I.init_mem_zero (r := countRegs)
  have hmn := I.init_mem_n (r := countRegs)
  have hadj0 : AdjIntact I (Data.init I.encode : Data countRegs).mem :=
    fun u v => I.init_mem_adj u v
  refine WP.exists_execWithin ?_
  unfold countCode
  rcases Nat.eq_zero_or_pos I.n with hn0 | hn_pos
  · wram_exec * [prologueCode, hmn, hn0]
    exact ⟨by wram_simp, by wram_simp [card_hamPaths_zero I hn0]⟩
  · have hne : I.n ≠ 0 := hn_pos.ne'
    wram_exec * [prologueCode, hmn, hne]
    unfold countPosCode
    wram_call (exec_setupPos I hfit _ ..) framed [hm0, hadj0]
      with v₀ m₀ ⟨hfix₀, hadj₀, hmask₀, heven₀, hodd₀⟩
    wram_loop_count
      (fun k y => AdjIntact I y.mem ∧ y.regs rEven = evenPart I k ∧ y.regs rOdd = oddPart I k)
      limit (2 ^ I.n) cost (58 * I.n ^ 3 + 16) [hmask₀, evenPart_zero, oddPart_zero, Nat.zero_le]
    · exact ⟨hadj₀, heven₀, hodd₀⟩
    · intro mask hlt v m hidx ⟨hadj_m, hev_m, hodd_m⟩
      wram_call (exec_maskStep I hfit hn_pos (mask := mask) hlt _ (by regs_frame) ..) framed
        [hadj_m, hidx, hev_m, hodd_m] with v' m' ⟨hadj', hmask', hev', hodd'⟩
      exact ⟨le_rfl, hmask', hadj', hev', hodd'⟩
    · intro v m _ ⟨_, hev_f, hodd_f⟩
      have hpart := part_le_mul I (m := 2 ^ I.n) le_rfl
      have hle_wb : 2 ^ I.n * (I.n + 1) ^ I.n ≤ I.wordBound := by unfold Instance.wordBound; omega
      have hfit_sub : Fits w (evenPart I (2 ^ I.n) - oddPart I (2 ^ I.n)) :=
        hfit.of_le ((Nat.sub_le _ _).trans (hpart.1.trans hle_wb))
      wram_exec * [finalSubCode, hev_f, hodd_f]
      refine ⟨?_, by regs_frame, by wram_simp [evenPart_sub_oddPart_nat]⟩
      have hn3 : I.n ≤ I.n ^ 3 := Nat.le_self_pow (by norm_num) _
      have h2n : 2 ≤ 2 ^ I.n := by
        simpa only [pow_one] using Nat.pow_le_pow_right two_pos hn_pos
      have hstep_le : 58 * I.n ^ 3 + 18 ≤ 58 * (I.n ^ 3 + 1) := by omega
      have hmul_le := Nat.mul_le_mul_left (2 ^ I.n) hstep_le
      have hmain : 1 + (2 ^ I.n * (58 * I.n ^ 3 + 16 + 2) + 2) + (4 * I.n + 12) + 2 + 3 + 4 ≤
          72 * ((I.n ^ 3 + 1) * 2 ^ I.n) := by
        nlinarith
      unfold countTimeFactor
      omega

private theorem exec_decideCode {w : ℕ} (I : Instance) (hfit : I.FitsWidth w) :
    ∃ z, ExecWithin w decideCode (.init I.encode) z
        (decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 1) ∧
      z.regs rAcc = if (hamPaths I.adj).Nonempty then 1 else 0 := by
  have hlay := fits_layout hfit
  have h1_fit : Fits w 1 := by fits
  refine WP.exists_execWithin ?_
  unfold decideCode
  wram_call (exec_countCode I hfit) with z ⟨hz0, hzacc⟩
  by_cases hne : (hamPaths I.adj).Nonempty
  · have hpos : 0 < #(hamPaths I.adj) := Finset.card_pos.2 hne
    wram_exec * [decidePostCode, hz0, hzacc, hpos]
    refine ⟨?_, by wram_simp [hne]⟩
    have hpos_t : 1 ≤ (I.n ^ 3 + 1) * 2 ^ I.n := Nat.mul_pos (by omega) Nat.one_le_two_pow
    unfold countTimeFactor decideTimeFactor
    omega
  · have hzero : #(hamPaths I.adj) = 0 :=
      Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
    wram_exec * [decidePostCode, hz0, hzacc, hzero]
    refine ⟨?_, by wram_simp [hne]⟩
    have hpos_t : 1 ≤ (I.n ^ 3 + 1) * 2 ^ I.n := Nat.mul_pos (by omega) Nat.one_le_two_pow
    unfold countTimeFactor decideTimeFactor
    omega

/-! ## Public running-time theorems -/

/-- Standard-basis `Program.ComputesInTime` certificate for `program`: computes
`#(hamPaths I.adj)` on `I.encode` in `O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions at every word
width `w` satisfying `I.FitsWidth w` (`O(n log n)` bits). -/
theorem computesInTime_program :
    program.ComputesInTime (fun _ => Instance.encode)
      (fun I _ => countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n))
      Instance.FitsWidth (fun I => #(hamPaths I.adj)) := by
  exact (countCode.computesInTime_program rAcc
    (encode := fun _ => Instance.encode)
    (time := fun I _ => countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 4)
    fun I w hfit _ => (exec_countCode I hfit).imp fun _ ⟨he, _, ha⟩ => ⟨he, ha⟩).mono
    (fun I _ => by
      have hpos : 1 ≤ (I.n ^ 3 + 1) * 2 ^ I.n := Nat.mul_pos (by omega) Nat.one_le_two_pow
      unfold countTimeFactor
      omega)
    (fun _ _ h => h)

/-- Standard-basis `Program.ComputesInTime` certificate for `decideProgram`: decides
`(hamPaths I.adj).Nonempty` (`1` iff nonempty, `0` otherwise) on `I.encode` in
`O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions at every word width `w` satisfying `I.FitsWidth w`
(`O(n log n)` bits). -/
theorem computesInTime_decideProgram :
    decideProgram.ComputesInTime (fun _ => Instance.encode)
      (fun I _ => decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n))
      Instance.FitsWidth (fun I => if (hamPaths I.adj).Nonempty then 1 else 0) := by
  exact (decideCode.computesInTime_program rAcc
    (encode := fun _ => Instance.encode)
    (time := fun I _ => decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 1)
    fun I w hfit _ => exec_decideCode I hfit).mono
    (fun I _ => by
      have hpos : 1 ≤ (I.n ^ 3 + 1) * 2 ^ I.n := Nat.mul_pos (by omega) Nat.one_le_two_pow
      unfold decideTimeFactor
      omega)
    (fun _ _ h => h)

end Cslib.Algorithms.WordRAM.HamiltonianCount
