/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ROABP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Certified quasipolynomial-time hitting-set generator for unknown-order ROABPs

This module gives a computable, native multi-tape quasipolynomial-time generator
`genROABPHittingSet n w δ` producing the finite hitting set `roabpHittingSet F n w δ` of
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABP.lean` for width-`w` read-once
oblivious algebraic branching programs in `n` variables with univariate layer degrees at most `δ`
in an unknown variable order, over any field of characteristic zero
([AgrawalGurjarKorwarSaxena2015], Theorem 1).

## Construction

1. **Exact prime selection (`computeROABPPrime`):** scans `[2 n² w⁸ + δ + 1, 2 (2 n² w⁸ + δ + 1)]`
   with trial division to locate `roabpPrime n w δ` exactly (`computeROABPPrime_eq_roabpPrime`),
   in time polynomial in unary `(n, w, δ)`.
2. **Level parameter lists (`levelListsList`):** enumerates all lists of length at most
   `L = ⌈lg n⌉` over `0, …, p - 1` by `L` rounds of extension from `[[]]`, matching
   `levelLists p L` (`mem_levelListsList`) with length at most `(L + 1) * p ^ L`.
3. **Weight and point evaluation (`evalLevelWeight`, `genROABPPoint`, `genROABPHittingSet`):**
   computes `levelWeight p B a i` via modular exponentiation `powMod p x (i + 1)` folded over
   `a.reverse`, and raises each `τ ∈ {0, …, n δ (B + p) ^ L}` to that weight in binary `encNat`.
   Casting entries into any `[Field F]` reproduces `roabpHittingSet F n w δ` verbatim
   (`toFinset_map_genROABPHittingSet`), transferring `isHittingSet_roabpHittingSet` over any
   `[CharZero F]` (`isHittingSet_genROABPHittingSet`, `exists_mem_genROABPHittingSet_eval_ne_zero`).
4. **Native quasipolynomial runtime (`exists_computableInO_genROABPHittingSet`):** certifies a
   polynomial-time padded generator on `((n, w, δ), N)` (capping intermediate list lengths and
   power exponents by unary `N`), instantiates `N = 2 ^ ν(n, w, δ)` with
   `ν(n, w, δ) = (⌈lg n⌉ + 1) * ((B + p).size + 1)` via
   `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`, and bounds the resulting
   time, space, and encoded output length (including binary bit-lengths of `τ ^ (levelWeight ...)`)
   by `(n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))` (and hence `(n * w * δ + 2) ^ O(⌈lg n⌉ + 1)`
   for positive `n, w, δ`).

## Main definitions

* `Cslib.Circuits.Arithmetic.encROABPParams`, `Cslib.Circuits.Arithmetic.encNatPointList`:
  documented unary parameter-triple and binary point-list encodings.
* `Cslib.Circuits.Arithmetic.computeROABPPrime`: computable exact prime matching `roabpPrime`.
* `Cslib.Circuits.Arithmetic.levelListsList`: computable list enumeration of `levelLists`.
* `Cslib.Circuits.Arithmetic.evalLevelWeight`: computable evaluation of `levelWeight`.
* `Cslib.Circuits.Arithmetic.genROABPPoint`, `Cslib.Circuits.Arithmetic.genROABPHittingSet`:
  computable point and hitting-set list generators.
* `Cslib.Circuits.Arithmetic.pointToVec`: casts a generated `List ℕ` point into `Fin n → F`.

## Main results

* `Cslib.Circuits.Arithmetic.computeROABPPrime_eq_roabpPrime`: exact agreement with `roabpPrime`.
* `Cslib.Circuits.Arithmetic.toFinset_map_genROABPHittingSet`: exact equality with
  `roabpHittingSet F n w δ` over any field `F`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genROABPHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_mem_genROABPHittingSet_eval_ne_zero`: hitting-set correctness
  for unknown-order ROABPs over any `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.exists_computableInO_genROABPHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_computableInBigO_genROABPHittingSet`: native multi-tape
  quasipolynomial time, workspace, and encoded-output bounds on unary `(n, w, δ)`.

## References

* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015], arXiv:1406.7535v1, Theorem 1 (p. 2),
  §2 (p. 5), and §3, Lemmas 6 and 8 (pp. 7–8) (locator not re-verified against primary PDF)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-! ### Encodings and computable generator definitions -/

/-- Unary encoding of an ROABP parameter triple `(n, w, δ)`. -/
abbrev encROABPParams : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- Binary encoding of a list of `ℕ`-valued evaluation points. -/
abbrev encNatPointList : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Lower bound `2 n² w⁸ + δ + 1` for the prime selected in the ROABP hitting set. -/
@[expose]
def roabpPrimeBound (n w δ : ℕ) : ℕ :=
  2 * n * (w ^ 2) ^ 4 * n + δ + 1

/-- Computable trial-division search finding the least prime `≥ roabpPrimeBound n w δ` within
the Bertrand window `[roabpPrimeBound n w δ, 2 * roabpPrimeBound n w δ]`. -/
@[expose]
def computeROABPPrime (n w δ : ℕ) : ℕ :=
  let b := roabpPrimeBound n w δ
  ((List.range (2 * b + 1)).find? fun q => decide (b ≤ q) && decide q.Prime).getD 0

/-- One extension round for parameter lists over `0, …, p - 1`: keep the empty list and prepend
every `x < p` to every list in `acc`. -/
@[expose]
def levelListsStep (p : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  [] :: (List.range p).flatMap fun x => acc.map (x :: ·)

/-- Computable enumeration of all parameter lists of length at most `L` with entries below `p`. -/
@[expose]
def levelListsList (p L : ℕ) : List (List ℕ) :=
  (levelListsStep p)^[L] [[]]

/-- Computable evaluation of `levelWeight p B a i` by folding `x ^ (i + 1) % p` (or `1` at
`p = 0`) over `a.reverse`. -/
@[expose]
def evalLevelWeight (p B : ℕ) (a : List ℕ) (i : ℕ) : ℕ :=
  a.reverse.foldl (fun acc x => B * acc + if p = 0 then 1 else x ^ (i + 1) % p) 1

/-- A single `n`-coordinate hitting-set point `(τ ^ evalLevelWeight p B a i)_{i < n}`. -/
@[expose]
def genROABPPoint (n p B : ℕ) (a : List ℕ) (τ : ℕ) : List ℕ :=
  (List.range n).map fun i => τ ^ evalLevelWeight p B a i

/-- Computable quasipolynomial hitting-set generator for width-`w` unknown-order ROABPs in `n`
variables with layer degrees at most `δ`. -/
@[expose]
def genROABPHittingSet (n w δ : ℕ) : List (List ℕ) :=
  let p := computeROABPPrime n w δ
  let B := n * δ * p + 1
  let L := Nat.clog 2 n
  let T := n * δ * (B + p) ^ L + 1
  (levelListsList p L).flatMap fun a =>
    (List.range T).map fun τ =>
      genROABPPoint n p B a τ

/-- Cast a generated `List ℕ` point to a vector `Fin n → F` over any semiring `F` (zero-padding
out-of-range coordinates). -/
@[expose]
def pointToVec (F : Type*) [Semiring F] (n : ℕ) (pt : List ℕ) : Fin n → F :=
  fun i => (pt.getD i.val 0 : F)

/-! ### Correctness and exact bridge to `roabpHittingSet` -/

/-- `computeROABPPrime` agrees exactly with `roabpPrime`. -/
theorem computeROABPPrime_eq_roabpPrime (n w δ : ℕ) :
    computeROABPPrime n w δ = roabpPrime n w δ := by
  unfold computeROABPPrime
  set b := roabpPrimeBound n w δ
  set pred : ℕ → Bool := fun q => decide (b ≤ q) && decide q.Prime
  have hmem : roabpPrime n w δ ∈ List.range (2 * b + 1) :=
    List.mem_range.2 (Nat.lt_succ_of_le (roabpPrime_le n w δ))
  have hpred : pred (roabpPrime n w δ) = true := by
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lt_roabpPrime n w δ, roabpPrime_prime n w δ⟩
  rcases hfind : (List.range (2 * b + 1)).find? pred with _ | q
  · exact absurd (List.find?_eq_none.1 hfind _ hmem) (by simp [hpred])
  · dsimp only
    rw [hfind]
    simp only [Option.getD_some]
    have hq_pred := List.find?_some hfind
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hq_pred
    have hle1 : roabpPrime n w δ ≤ q := roabpPrime_le_of_prime hq_pred.2 hq_pred.1
    have hle2 : q ≤ roabpPrime n w δ := by
      by_contra hgt
      have hidx := List.find?_eq_some_iff_getElem.1 hfind
      obtain ⟨_, i, hi, hqi, hmin⟩ := hidx
      simp only [List.length_range] at hi
      simp only [List.getElem_range] at hqi
      have hlt : roabpPrime n w δ < i := by omega
      have hfalse := hmin (roabpPrime n w δ) hlt
      simp only [List.getElem_range] at hfalse
      exact absurd hfalse (by simp [hpred])
    omega

private theorem mem_levelListsStep {p : ℕ} {acc : List (List ℕ)} {a : List ℕ} :
    a ∈ levelListsStep p acc ↔ a = [] ∨ ∃ x < p, ∃ as ∈ acc, a = x :: as := by
  simp only [levelListsStep, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (rfl | ⟨x, hx, as, has, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, as, has, rfl⟩
  · rintro (rfl | ⟨x, hx, as, has, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, as, has, rfl⟩

/-- `levelListsList p L` contains precisely the lists of length at most `L` with entries `< p`. -/
theorem mem_levelListsList {p L : ℕ} {a : List ℕ} :
    a ∈ levelListsList p L ↔ a.length ≤ L ∧ ∀ x ∈ a, x < p := by
  induction L generalizing a with
  | zero =>
    simp only [levelListsList, Function.iterate_zero, id_eq, List.mem_singleton, Nat.le_zero,
      List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ L ih =>
    rw [levelListsList, Function.iterate_succ_apply', ← levelListsList, mem_levelListsStep]
    cases a with
    | nil => simp
    | cons x as =>
      simp only [reduceCtorEq, List.cons.injEq, false_or, List.length_cons,
        Nat.add_le_add_iff_right, List.mem_cons, forall_eq_or_imp, ih]
      refine ⟨fun ⟨y, hy, bs, ⟨hlen, hbs⟩, hxy, has⟩ => ?_,
        fun ⟨hlen, hx, has⟩ => ⟨x, hx, as, ⟨hlen, has⟩, rfl, rfl⟩⟩
      subst hxy
      subst has
      exact ⟨hlen, hy, hbs⟩

private theorem length_levelListsStep (p : ℕ) (acc : List (List ℕ)) :
    (levelListsStep p acc).length = 1 + p * acc.length := by
  simp [levelListsStep, List.length_flatMap, List.sum_replicate, Nat.add_comm]

/-- `levelListsList p L` has at most `(L + 1) * max 1 p ^ L` entries. -/
theorem length_levelListsList_le_max (p L : ℕ) :
    (levelListsList p L).length ≤ (L + 1) * max 1 p ^ L := by
  induction L with
  | zero => simp [levelListsList]
  | succ L ih =>
    rw [levelListsList, Function.iterate_succ_apply', ← levelListsList, length_levelListsStep]
    have hm : 1 ≤ max 1 p := le_max_left 1 p
    have hp : p ≤ max 1 p := le_max_right 1 p
    have hpow : 1 ≤ max 1 p ^ (L + 1) := Nat.one_le_pow _ _ hm
    calc 1 + p * (levelListsList p L).length
        ≤ 1 + max 1 p * ((L + 1) * max 1 p ^ L) :=
          Nat.add_le_add_left (Nat.mul_le_mul hp ih) 1
      _ = 1 + (L + 1) * max 1 p ^ (L + 1) := by
          rw [pow_succ']
          ring
      _ ≤ max 1 p ^ (L + 1) + (L + 1) * max 1 p ^ (L + 1) := Nat.add_le_add_right hpow _
      _ = (L + 2) * max 1 p ^ (L + 1) := by ring

/-- For `0 < p`, `levelListsList p L` has at most `(L + 1) * p ^ L` entries. -/
theorem length_levelListsList_le {p : ℕ} (hp : 0 < p) (L : ℕ) :
    (levelListsList p L).length ≤ (L + 1) * p ^ L := by
  simpa [max_eq_right (Nat.succ_le_of_lt hp)] using length_levelListsList_le_max p L

/-- For `p ≠ 0`, `evalLevelWeight p B a i.val` equals `levelWeight p B a i`. -/
theorem evalLevelWeight_eq_levelWeight {n p B : ℕ} (hp : p ≠ 0) (a : List ℕ) (i : Fin n) :
    evalLevelWeight p B a i.val = levelWeight p B a i := by
  induction a with
  | nil => simp [evalLevelWeight]
  | cons x xs ih =>
    unfold evalLevelWeight at ih ⊢
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      levelWeight_cons]
    rw [ih]
    simp only [hp, ↓reduceIte]

/-- Every point produced by `genROABPPoint` has length `n`. -/
@[simp]
theorem length_genROABPPoint (n p B : ℕ) (a : List ℕ) (τ : ℕ) :
    (genROABPPoint n p B a τ).length = n := by
  simp [genROABPPoint]

/-- Every point in `genROABPHittingSet n w δ` has length `n`. -/
theorem length_eq_of_mem_genROABPHittingSet {n w δ : ℕ} {pt : List ℕ}
    (hpt : pt ∈ genROABPHittingSet n w δ) : pt.length = n := by
  simp only [genROABPHittingSet, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨a, -, τ, -, rfl⟩
  exact length_genROABPPoint n _ _ a τ

/-- Quasipolynomial upper bound on the number of generated points in `genROABPHittingSet n w δ`. -/
theorem length_genROABPHittingSet_le (n w δ : ℕ) :
    (genROABPHittingSet n w δ).length ≤
      (Nat.clog 2 n + 1) * roabpPrime n w δ ^ Nat.clog 2 n *
        (n * δ * (n * δ * roabpPrime n w δ + 1 + roabpPrime n w δ) ^ Nat.clog 2 n + 1) := by
  simp only [genROABPHittingSet, computeROABPPrime_eq_roabpPrime, List.length_flatMap,
    List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (length_levelListsList_le (roabpPrime_prime n w δ).pos _)

private theorem pointToVec_genROABPPoint {F : Type*} [Semiring F] {n p B : ℕ} (hp : p ≠ 0)
    (a : List ℕ) (τ : ℕ) :
    pointToVec F n (genROABPPoint n p B a τ) = fun i => (τ : F) ^ levelWeight p B a i := by
  funext i
  have hi : i.val < (genROABPPoint n p B a τ).length := by
    rw [length_genROABPPoint]
    exact i.isLt
  simp only [pointToVec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.getD_some, genROABPPoint, List.getElem_map, List.getElem_range,
    evalLevelWeight_eq_levelWeight hp, Nat.cast_pow]

/-- Exact membership equivalence between `roabpHittingSet F n w δ` and the points produced by
`genROABPHittingSet n w δ` cast into any field `F`. -/
theorem mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet {F : Type*} [Field F]
    {n w δ : ℕ} {v : Fin n → F} :
    v ∈ roabpHittingSet F n w δ ↔
      ∃ pt ∈ genROABPHittingSet n w δ, pointToVec F n pt = v := by
  have hp : roabpPrime n w δ ≠ 0 := (roabpPrime_prime n w δ).ne_zero
  rw [mem_roabpHittingSet]
  simp only [genROABPHittingSet, computeROABPPrime_eq_roabpPrime, List.mem_flatMap, List.mem_map,
    List.mem_range, mem_levelListsList]
  constructor
  · rintro ⟨a, hlen, ha, τ, hτ, rfl⟩
    exact ⟨genROABPPoint n (roabpPrime n w δ) (n * δ * roabpPrime n w δ + 1) a τ,
      ⟨a, ⟨hlen, ha⟩, τ, hτ, rfl⟩, pointToVec_genROABPPoint hp a τ⟩
  · rintro ⟨pt, ⟨a, ⟨hlen, ha⟩, τ, hτ, rfl⟩, rfl⟩
    exact ⟨a, hlen, ha, τ, hτ, pointToVec_genROABPPoint hp a τ⟩

/-- Over any field `F`, casting `genROABPHittingSet n w δ` into `Fin n → F` reproduces
`roabpHittingSet F n w δ` exactly. -/
theorem toFinset_map_genROABPHittingSet (F : Type*) [Field F] (n w δ : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genROABPHittingSet n w δ).map (pointToVec F n)).toFinset = roabpHittingSet F n w δ := by
  ext v
  simp only [List.mem_toFinset, List.mem_map, mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet]

/-- **Hitting-set correctness of `genROABPHittingSet`:** over any field of characteristic zero,
the points produced by `genROABPHittingSet n w δ` form a hitting set for width-`w` unknown-order
ROABPs in `n` variables with layer degrees at most `δ`. -/
theorem isHittingSet_genROABPHittingSet (F : Type*) [Field F] [CharZero F] (n w δ : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genROABPHittingSet n w δ).map (pointToVec F n)).toFinset)
      {f | IsROABP w δ f} := by
  rw [toFinset_map_genROABPHittingSet]
  exact isHittingSet_roabpHittingSet

/-- Explicit point-witness form of `isHittingSet_genROABPHittingSet`: for every nonzero polynomial
`f` with `IsROABP w δ f` over a characteristic-zero field `F`, some `n`-entry point generated by
`genROABPHittingSet n w δ` evaluates `f` to a nonzero value. -/
theorem exists_mem_genROABPHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n w δ : ℕ} {f : MvPolynomial (Fin n) F} (hf : IsROABP w δ f) (hf0 : f ≠ 0) :
    ∃ pt ∈ genROABPHittingSet n w δ,
      pt.length = n ∧ MvPolynomial.eval (pointToVec F n pt) f ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := isHittingSet_roabpHittingSet (F := F) (n := n) (w := w) (δ := δ) f hf hf0
  obtain ⟨pt, hpt, rfl⟩ := mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet.1 hv
  exact ⟨pt, hpt, length_eq_of_mem_genROABPHittingSet hpt, hne⟩

/-! ### Native multi-tape quasipolynomial running-time certificate -/

private theorem clog_two_eq_size_sub_one (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> decide
  · refine le_antisymm ?_ ?_
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have hlt := Nat.lt_size_self (n - 1)
      omega
    · refine Nat.size_le.2 ?_
      have hle := Nat.le_pow_clog (by decide : 1 < 2) n
      omega

private theorem computableInPolyTime_roabpPrimeBound :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => let (n, w, δ) := q; roabpPrimeBound n w δ)
      encROABPParams encUnary := by
  have h : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ =>
        2 * q.1 * (q.2.1 * q.2.1 * q.2.1 * q.2.1 * q.2.1 * q.2.1 * q.2.1 * q.2.1) * q.1 +
          q.2.2 + 1)
      encROABPParams encUnary := by
    polytime
  refine h.of_enc_eq fun ⟨n, w, δ⟩ => congrArg encUnary ?_
  unfold roabpPrimeBound
  ring

private theorem computableInPolyTime_computeROABPPrime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => let (n, w, δ) := q; computeROABPPrime n w δ)
      encROABPParams encUnary := by
  have hb := computableInPolyTime_roabpPrimeBound
  have hlist : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ => List.range (2 * (let (n, w, δ) := q; roabpPrimeBound n w δ) + 1))
      encROABPParams (encList encUnary) := by
    polytime
  have htest : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × ℕ =>
        decide ((let (n, w, δ) := p.1; roabpPrimeBound n w δ) ≤ p.2) && decide p.2.Prime)
      (encProd encROABPParams encUnary) encBool := by
    have hb' : ComputableInPolyTime
        (fun p : (ℕ × ℕ × ℕ) × ℕ => let (n, w, δ) := p.1; roabpPrimeBound n w δ)
        (encProd encROABPParams encUnary) encUnary :=
      hb.comp (by polytime)
    have hprime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => decide p.2.Prime)
        (encProd encROABPParams encUnary) encBool :=
      ComputableInPolyTime.unary_decide_prime.comp (by polytime)
    polytime
  exact (ComputableInPolyTime.findWithInput hlist htest).optionGetDWithInput (.const 0)

private theorem computableInPolyTime_clog_two :
    ComputableInPolyTime (fun n : ℕ => Nat.clog 2 n) encUnary encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ => (n - 1).size) encUnary encUnary := by polytime
  exact h.of_enc_eq fun n => congrArg encUnary (clog_two_eq_size_sub_one n)

/-- Capped extension round for `levelListsList`: keeps at most `N` lists so every intermediate
iterate has polynomially bounded encoded size in `(p, N)`. -/
private def levelListsStepPadded (p N : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (levelListsStep p acc).take N

private theorem levelListsStepPadded_inv (p N : ℕ) :
    ∀ i, ((levelListsStepPadded p N)^[i] [[]]).length ≤ N + 1 ∧
      ∀ a ∈ (levelListsStepPadded p N)^[i] [[]], a.length ≤ i ∧ ∀ x ∈ a, x < p := by
  intro i
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.length_singleton, List.mem_singleton]
    refine ⟨Nat.le_add_left 1 N, ?_⟩
    rintro _ rfl
    simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun a ha => ?_⟩
    have ha' := mem_levelListsStep.1 (List.mem_of_mem_take ha)
    rcases ha' with rfl | ⟨x, hx, as, has, rfl⟩
    · simp
    · obtain ⟨hlen, hasp⟩ := ih.2 as has
      exact ⟨Nat.succ_le_succ hlen, fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hasp y hy⟩

private theorem levelListsStepPadded_eq_of_le (p L N : ℕ)
    (hN : (L + 1) * max 1 p ^ L ≤ N) :
    ∀ i ≤ L, (levelListsStepPadded p N)^[i] [[]] = (levelListsStep p)^[i] [[]] := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have hlen : ((levelListsStep p)^[i + 1] [[]]).length ≤ N := by
      have h1 : ((levelListsStep p)^[i + 1] [[]]).length ≤ (i + 2) * max 1 p ^ (i + 1) :=
        length_levelListsList_le_max p (i + 1)
      have h2 : (i + 2) * max 1 p ^ (i + 1) ≤ (L + 1) * max 1 p ^ L :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (le_max_left 1 p) hi)
      exact h1.trans (h2.trans hN)
    rw [levelListsStepPadded, List.take_of_length_le]
    simpa [Function.iterate_succ_apply'] using hlen

private theorem computableInPolyTime_levelListsStepPadded :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => levelListsStepPadded q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encNatPointList) encNatPointList := by
  let encIn := encProd (encProd encUnary encUnary) encNatPointList
  have hrange : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (List ℕ) => List.range q.1.1)
      encIn (encList encUnary) := by
    polytime
  have hacc : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List (List ℕ)) × ℕ => r.1.2)
      (encProd encIn encUnary) encNatPointList := by
    polytime
  have hcons : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ => s.1.2 :: s.2)
      (encProd (encProd encIn encUnary) (encList encNat)) (encList encNat) := by
    polytime
  have hflat : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => (List.range q.1.1).flatMap fun x => q.2.map (x :: ·))
      encIn encNatPointList :=
    ComputableInPolyTime.flatMapWithInput hrange (ComputableInPolyTime.mapWithInput hacc hcons)
  exact ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.cons' (.const []) hflat) (by polytime)

private theorem computableInPolyTime_levelListsPadded :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => (levelListsStepPadded q.1.1 q.2)^[q.1.2] [[]])
      (encProd (encProd encUnary encUnary) encUnary) encNatPointList := by
  let encIn := encProd (encProd encUnary encUnary) encUnary
  have hbound : PolyBounded (fun q : (ℕ × ℕ) × ℕ => (encIn q).length)
      (fun q => (q.2 + 1) * (2 * (q.1.2 * (2 * q.1.1 + 1)) + 1)) := by
    refine PolyBounded.of_forall_le 8 3 fun q => ?_
    have hS : q.1.1 + q.1.2 + q.2 + 1 ≤ (encIn q).length + 1 := by enc_len [encIn]
    set S := (encIn q).length + 1
    have hLS : q.1.2 ≤ S := by omega
    have hNS : q.2 + 1 ≤ S := by omega
    have h1 : 2 * q.1.1 + 1 ≤ 2 * S := by omega
    have h2 : q.1.2 * (2 * q.1.1 + 1) ≤ 2 * S ^ 2 := by
      calc q.1.2 * (2 * q.1.1 + 1) ≤ S * (2 * S) := Nat.mul_le_mul hLS h1
        _ = 2 * S ^ 2 := by ring
    have h3 : 2 * (q.1.2 * (2 * q.1.1 + 1)) + 1 ≤ 8 * S ^ 2 := by
      have hS1 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
      omega
    calc (q.2 + 1) * (2 * (q.1.2 * (2 * q.1.1 + 1)) + 1)
        ≤ S * (8 * S ^ 2) := Nat.mul_le_mul hNS h3
      _ = 8 * S ^ 3 := by ring
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.2))
      encIn (encProd encUnary encUnary) := by polytime
  have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encIn encUnary := by polytime
  refine ComputableInPolyTime.iterateWith (encState := encNatPointList)
    (step := fun par acc => levelListsStepPadded par.1 par.2 acc)
    hpar hL (.const [[]]) computableInPolyTime_levelListsStepPadded hbound
    fun q i hi => ?_
  obtain ⟨hlen, hmem⟩ := levelListsStepPadded_inv q.1.1 q.2 i
  refine (length_encList_le (encList encNat) _ (b := q.1.2 * (2 * q.1.1 + 1)) fun a ha => ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  obtain ⟨hal, hax⟩ := hmem a ha
  refine (length_encList_le encNat a (b := q.1.1) fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (hal.trans hi))
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact (Nat.size_le_self x).trans (hax x hx).le

private theorem evalLevelWeight_fold_le (p B i : ℕ) (l : List ℕ) :
    l.foldl (fun acc x => B * acc + powMod p x (i + 1)) 1 ≤ (B + max 1 p + 1) ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ']
    have hpm : powMod p x (i + 1) ≤ max 1 p := by
      unfold powMod
      split_ifs with hp0
      · exact le_max_left 1 p
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le.trans (le_max_right 1 p)
    have hpow : 1 ≤ (B + max 1 p + 1) ^ l.length :=
      Nat.one_le_pow _ _ (by omega)
    calc B * l.foldl (fun acc y => B * acc + powMod p y (i + 1)) 1 + powMod p x (i + 1)
        ≤ B * (B + max 1 p + 1) ^ l.length + max 1 p * (B + max 1 p + 1) ^ l.length :=
          Nat.add_le_add (Nat.mul_le_mul_left B ih) (hpm.trans (Nat.le_mul_of_pos_right _ hpow))
      _ = (B + max 1 p) * (B + max 1 p + 1) ^ l.length := (add_mul _ _ _).symm
      _ ≤ (B + max 1 p + 1) * (B + max 1 p + 1) ^ l.length :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)

private theorem size_evalLevelWeight_fold_le (p B i : ℕ) (l : List ℕ) (j : ℕ) :
    ((l.reverse.take j).foldl (fun acc x => B * acc + powMod p x (i + 1)) 1).size ≤
      l.length * (B.size + p.size + 3) + 1 := by
  have hle := evalLevelWeight_fold_le p B i (l.reverse.take j)
  have hsz_base : (B + max 1 p + 1).size ≤ B.size + p.size + 3 := by
    refine Nat.size_le.2 ?_
    have hB := Nat.lt_size_self B
    have hp := Nat.lt_size_self p
    have h1 : 2 ^ B.size ≤ 2 ^ (B.size + p.size) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h2 : 2 ^ p.size ≤ 2 ^ (B.size + p.size) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    have h3 : 1 ≤ 2 ^ (B.size + p.size) := Nat.one_le_two_pow
    rw [pow_add]
    have h8 : (2 : ℕ) ^ 3 = 8 := rfl
    rw [h8]
    omega
  have hsz_pow : ((B + max 1 p + 1) ^ (l.reverse.take j).length).size ≤
      l.length * (B.size + p.size + 3) + 1 := by
    refine Nat.size_le.2 ?_
    have hbase : B + max 1 p + 1 < 2 ^ (B.size + p.size + 3) := Nat.size_le.1 hsz_base
    have hlen : (l.reverse.take j).length ≤ l.length := by
      simp only [List.length_take, List.length_reverse]
      exact Nat.min_le_right _ _
    calc (B + max 1 p + 1) ^ (l.reverse.take j).length
        ≤ (2 ^ (B.size + p.size + 3)) ^ (l.reverse.take j).length :=
          Nat.pow_le_pow_left hbase.le _
      _ = 2 ^ ((B.size + p.size + 3) * (l.reverse.take j).length) := by rw [← pow_mul]
      _ ≤ 2 ^ (l.length * (B.size + p.size + 3)) := by
          rw [Nat.mul_comm (B.size + p.size + 3)]
          exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hlen)
      _ < 2 ^ (l.length * (B.size + p.size + 3) + 1) :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact (Nat.size_le_size hle).trans hsz_pow

private theorem computableInPolyTime_evalLevelWeight :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => evalLevelWeight q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encList encNat)) encNat := by
  let encPar := encProd (encProd encNat encNat) encNat
  let encIn := encProd encPar (encList encNat)
  have hstep : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        r.1.1.1.2 * r.1.2 + powMod r.1.1.1.1 r.2 (r.1.1.2 + 1))
      (encProd (encProd encPar encNat) encNat) encNat :=
    ComputableInPolyTime.binary_add' (by polytime)
      (computableInPolyTime_powMod (by polytime) (by polytime) (by polytime))
  have hbound : PolyBounded (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => (encIn q).length)
      (fun q => q.2.length * (q.1.1.2.size + q.1.1.1.size + 3) + 1) := by
    refine PolyBounded.of_forall_le 4 2 fun q => ?_
    have hl : q.2.length ≤ (encIn q).length :=
      (length_le_length_encList encNat q.2).trans (length_le_encProd_right encPar _ q)
    have hsz : (encNat q.1.1.2).length + (encNat q.1.1.1).length ≤ 2 * (encIn q).length := by
      enc_len [encIn, encPar]
    simp only [encNat_apply, Nat.size_eq_bits_len] at hsz
    set S := (encIn q).length + 1
    have hsum : q.1.1.2.size + q.1.1.1.size + 3 ≤ 3 * S := by omega
    calc q.2.length * (q.1.1.2.size + q.1.1.1.size + 3) + 1
        ≤ S * (3 * S) + S ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul (by omega) hsum) (Nat.one_le_pow 2 S (by omega))
      _ = 4 * S ^ 2 := by ring
  have hpar : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.1) encIn encPar := by
    polytime
  have hrev : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => q.2.reverse)
      encIn (encList encNat) := by
    polytime
  have hfold := ComputableInPolyTime.foldlWith (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encP := encPar)
    (step := fun par acc x => par.1.2 * acc + powMod par.1.1 x (par.2 + 1))
    hpar hrev (.const 1) hstep hbound fun q j _ => by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact size_evalLevelWeight_fold_le q.1.1.1 q.1.1.2 q.1.2 q.2 j
  exact hfold.of_enc_eq fun _ => rfl

/-- Padded polynomial-time version of `genROABPHittingSet`: caps the intermediate level-list count,
the `τ`-range bound `(B + p) ^ L`, and each exponent `evalLevelWeight p B a i` by the unary
padding parameter `N`. -/
private def genROABPHittingSetPadded (q : (ℕ × ℕ × ℕ) × ℕ) : List (List ℕ) :=
  let (n, w, δ) := q.1
  let N := q.2
  let p := computeROABPPrime n w δ
  let B := n * δ * p + 1
  let L := Nat.clog 2 n
  let M := min N ((B + p) ^ L)
  let T := n * δ * M + 1
  ((levelListsStepPadded p N)^[L] [[]]).flatMap fun a =>
    (List.range T).map fun τ =>
      (List.range n).map fun i =>
        τ ^ min N (evalLevelWeight p B a i)

/-- Padding exponent `ν(n, w, δ) = (⌈lg n⌉ + 1) * ((B + p).size + 1)`: computable in polynomial
time in unary, with `2 ^ ν` dominating both `(B + p) ^ ⌈lg n⌉` and `(⌈lg n⌉ + 1) * p ^ ⌈lg n⌉`. -/
private def roabpPadExp (q : ℕ × ℕ × ℕ) : ℕ :=
  let (n, w, δ) := q
  let p := computeROABPPrime n w δ
  let B := n * δ * p + 1
  (Nat.clog 2 n + 1) * ((B + p).size + 1)

private theorem computableInPolyTime_roabpPadExp :
    ComputableInPolyTime roabpPadExp encROABPParams encUnary := by
  unfold roabpPadExp
  have hp := computableInPolyTime_computeROABPPrime
  have hL : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => Nat.clog 2 q.1)
      encROABPParams encUnary :=
    computableInPolyTime_clog_two.comp (by polytime)
  polytime

private theorem genROABPHittingSetPadded_eq (q : ℕ × ℕ × ℕ) :
    genROABPHittingSetPadded (q, 2 ^ roabpPadExp q) =
      let (n, w, δ) := q; genROABPHittingSet n w δ := by
  rcases q with ⟨n, w, δ⟩
  dsimp only [genROABPHittingSetPadded, genROABPHittingSet, roabpPadExp]
  set p := computeROABPPrime n w δ
  set B := n * δ * p + 1
  set L := Nat.clog 2 n
  set N := 2 ^ ((L + 1) * ((B + p).size + 1))
  have hp_pos : 0 < p := by
    rw [show p = roabpPrime n w δ from computeROABPPrime_eq_roabpPrime n w δ]
    exact (roabpPrime_prime n w δ).pos
  have hBp_lt : B + p < 2 ^ (B + p).size := Nat.lt_size_self (B + p)
  have hM_le : (B + p) ^ L ≤ N := by
    calc (B + p) ^ L ≤ (2 ^ (B + p).size) ^ L := Nat.pow_le_pow_left hBp_lt.le L
      _ = 2 ^ ((B + p).size * L) := by rw [← pow_mul]
      _ ≤ N := Nat.pow_le_pow_right (by decide) (by
          rw [Nat.mul_comm (B + p).size]
          exact Nat.mul_le_mul (Nat.le_succ L) (Nat.le_succ _))
  have hL_le : (L + 1) * max 1 p ^ L ≤ N := by
    have hmax : max 1 p ≤ B + p := max_le (by omega) (Nat.le_add_left p B)
    have hL2 : L + 1 ≤ 2 ^ L := by
      have := Nat.lt_two_pow_self (n := L)
      omega
    calc (L + 1) * max 1 p ^ L ≤ 2 ^ L * (B + p) ^ L :=
          Nat.mul_le_mul hL2 (Nat.pow_le_pow_left hmax L)
      _ ≤ 2 ^ L * (2 ^ (B + p).size) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBp_lt.le L)
      _ = 2 ^ (L * ((B + p).size + 1)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ N := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hlists : (levelListsStepPadded p N)^[L] [[]] = levelListsList p L :=
    levelListsStepPadded_eq_of_le p L N hL_le L le_rfl
  rw [hlists, Nat.min_eq_right hM_le]
  refine congrArg List.flatten (List.map_congr_left fun a ha => List.map_congr_left fun τ _ => ?_)
  refine List.map_congr_left fun i hi => ?_
  have hlen : a.length ≤ L := (mem_levelListsList.1 ha).1
  have hi_lt : i < n := List.mem_range.1 hi
  have he : evalLevelWeight p B a i ≤ N := by
    have heq := evalLevelWeight_eq_levelWeight (n := n) (B := B) hp_pos.ne' a ⟨i, hi_lt⟩
    have hle := levelWeight_le (n := n) (B := B) hp_pos (Nat.succ_pos (n * δ * p)) a ⟨i, hi_lt⟩
    calc evalLevelWeight p B a i = levelWeight p B a ⟨i, hi_lt⟩ := heq
      _ ≤ (B + p) ^ a.length := hle
      _ ≤ (B + p) ^ L := Nat.pow_le_pow_right (by omega) hlen
      _ ≤ N := hM_le
  rw [Nat.min_eq_right he]

private theorem computableInPolyTime_genROABPHittingSetPadded :
    ComputableInPolyTime genROABPHittingSetPadded
      (encProd encROABPParams encUnary) encNatPointList := by
  let enc0 := encProd encROABPParams encUnary
  let enc1 := encProd enc0 (encList encNat)
  let enc2 := encProd enc1 encUnary
  let enc3 := encProd enc2 encUnary
  let p (q : ℕ × ℕ × ℕ) : ℕ := computeROABPPrime q.1 q.2.1 q.2.2
  have hp0 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => p q.1) enc0 encUnary :=
    computableInPolyTime_computeROABPPrime.comp (by polytime)
  have hL0 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => Nat.clog 2 q.1.1) enc0 encUnary :=
    computableInPolyTime_clog_two.comp (by polytime)
  have hlists0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => (levelListsStepPadded (p q.1) q.2)^[Nat.clog 2 q.1.1] [[]])
      enc0 encNatPointList :=
    computableInPolyTime_levelListsPadded.comp ((hp0.prod hL0).prod (by polytime))
  have hT0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ =>
        q.1.1 * q.1.2.2 *
          min q.2 ((q.1.1 * q.1.2.2 * p q.1 + 1 + p q.1) ^ Nat.clog 2 q.1.1) + 1)
      enc0 encUnary := by
    have hM0 : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ) × ℕ =>
          min q.2 ((q.1.1 * q.1.2.2 * p q.1 + 1 + p q.1) ^ Nat.clog 2 q.1.1)) enc0 encUnary :=
      ComputableInPolyTime.binary_min_unary' (by polytime)
        (ComputableInPolyTime.binary_pow' (by polytime) hL0)
    polytime
  have hrangeT1 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × ℕ) × ℕ) × List ℕ =>
        List.range (r.1.1.1 * r.1.1.2.2 *
          min r.1.2 ((r.1.1.1 * r.1.1.2.2 * p r.1.1 + 1 + p r.1.1) ^ Nat.clog 2 r.1.1.1) + 1))
      enc1 (encList encUnary) :=
    ComputableInPolyTime.range.comp (hT0.comp (by polytime))
  have hrangen2 : ComputableInPolyTime
      (fun s : (((ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ => List.range s.1.1.1.1)
      enc2 (encList encUnary) := by
    polytime
  have hp3 : ComputableInPolyTime
      (fun t : ((((ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => p t.1.1.1.1) enc3 encUnary :=
    hp0.comp (by polytime)
  have harg3 : ComputableInPolyTime
      (fun t : ((((ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        (((p t.1.1.1.1, t.1.1.1.1.1 * t.1.1.1.1.2.2 * p t.1.1.1.1 + 1), t.2), t.1.1.2))
      enc3 (encProd (encProd (encProd encNat encNat) encNat) (encList encNat)) := by
    polytime
  have he3 := computableInPolyTime_evalLevelWeight.comp harg3
  have hτ3 : ComputableInPolyTime
      (fun t : ((((ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => t.1.2) enc3 encNat := by
    polytime
  have hN3 : ComputableInPolyTime
      (fun t : ((((ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => t.1.1.1.2) enc3 encUnary := by
    polytime
  have hentry3 := ComputableInPolyTime.binary_pow' hτ3
    (ComputableInPolyTime.binary_min_unary' hN3 he3)
  exact ComputableInPolyTime.flatMapWithInput hlists0
    (ComputableInPolyTime.mapWithInput hrangeT1
      (ComputableInPolyTime.mapWithInput hrangen2 hentry3))

private theorem two_pow_padExp_le_of_prime_le {n w δ p : ℕ}
    (hp : p ≤ 2 * roabpPrimeBound n w δ) :
    2 ^ ((Nat.clog 2 n + 1) * ((n * δ * p + 1 + p).size + 1)) ≤
      (n + w + δ + 2) ^ (19 * (Nat.clog 2 n + 1)) := by
  generalize hQ : n + w + δ + 2 = Q
  have hQ2 : 2 ≤ Q := by omega
  have hQ4 : 4 ≤ Q ^ 2 := by
    have : 2 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ2 2
    omega
  have hpb : roabpPrimeBound n w δ ≤ Q ^ 12 := by
    unfold roabpPrimeBound
    have hw8 : (w ^ 2) ^ 4 ≤ Q ^ 8 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_left (by omega) 8
    have h1 : 2 * n * (w ^ 2) ^ 4 * n ≤ Q ^ 11 := by
      calc 2 * n * (w ^ 2) ^ 4 * n ≤ Q * Q * Q ^ 8 * Q :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hQ2 (by omega)) hw8) (by omega)
        _ = Q ^ 11 := by ring
    have h2 : δ + 1 ≤ Q ^ 11 := (by omega : δ + 1 ≤ Q).trans (Nat.le_self_pow (by decide) Q)
    calc 2 * n * (w ^ 2) ^ 4 * n + δ + 1 = 2 * n * (w ^ 2) ^ 4 * n + (δ + 1) := by omega
      _ ≤ Q ^ 11 + Q ^ 11 := Nat.add_le_add h1 h2
      _ = 2 * Q ^ 11 := by ring
      _ ≤ Q * Q ^ 11 := Nat.mul_le_mul_right _ hQ2
      _ = Q ^ 12 := by ring
  have hpQ : p ≤ Q ^ 13 := by
    calc p ≤ 2 * Q ^ 12 := hp.trans (Nat.mul_le_mul_left 2 hpb)
      _ ≤ Q * Q ^ 12 := Nat.mul_le_mul_right _ hQ2
      _ = Q ^ 13 := by ring
  have hBpQ : n * δ * p + 1 + p ≤ Q ^ 17 := by
    have hndp : n * δ * p ≤ Q ^ 15 := by
      calc n * δ * p ≤ Q * Q * Q ^ 13 :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hpQ
        _ = Q ^ 15 := by ring
    have hp15 : p ≤ Q ^ 15 := hpQ.trans (Nat.pow_le_pow_right (by omega) (by decide))
    have h115 : 1 ≤ Q ^ 15 := Nat.one_le_pow 15 Q (by omega)
    calc n * δ * p + 1 + p ≤ Q ^ 15 + Q ^ 15 + Q ^ 15 := by omega
      _ ≤ 4 * Q ^ 15 := by omega
      _ ≤ Q ^ 2 * Q ^ 15 := Nat.mul_le_mul_right _ hQ4
      _ = Q ^ 17 := by ring
  have hsz_pos : 0 < (n * δ * p + 1 + p).size := Nat.size_pos.2 (by omega)
  have h2sz : 2 ^ ((n * δ * p + 1 + p).size + 1) ≤ Q ^ 19 := by
    have hlow : 2 ^ ((n * δ * p + 1 + p).size - 1) ≤ n * δ * p + 1 + p := Nat.lt_size.1 (by omega)
    calc 2 ^ ((n * δ * p + 1 + p).size + 1) = 4 * 2 ^ ((n * δ * p + 1 + p).size - 1) := by
          rw [show (n * δ * p + 1 + p).size + 1 = ((n * δ * p + 1 + p).size - 1) + 2 by omega,
            pow_add]
          ring
      _ ≤ 4 * (n * δ * p + 1 + p) := Nat.mul_le_mul_left 4 hlow
      _ ≤ Q ^ 2 * Q ^ 17 := Nat.mul_le_mul hQ4 hBpQ
      _ = Q ^ 19 := by ring
  rw [Nat.mul_comm (Nat.clog 2 n + 1), pow_mul]
  calc (2 ^ ((n * δ * p + 1 + p).size + 1)) ^ (Nat.clog 2 n + 1)
      ≤ (Q ^ 19) ^ (Nat.clog 2 n + 1) := Nat.pow_le_pow_left h2sz _
    _ = Q ^ (19 * (Nat.clog 2 n + 1)) := by rw [← pow_mul]

private theorem two_pow_roabpPadExp_le (n w δ : ℕ) :
    2 ^ roabpPadExp (n, w, δ) ≤ (n + w + δ + 2) ^ (19 * (Nat.clog 2 n + 1)) :=
  two_pow_padExp_le_of_prime_le (by
    rw [computeROABPPrime_eq_roabpPrime]
    exact roabpPrime_le n w δ)

/-- **Native multi-tape quasipolynomial time, workspace, and output-length certificate for
`genROABPHittingSet`:** on unary `(n, w, δ)`, `genROABPHittingSet n w δ` (with binary-encoded
integer coordinates `τ ^ levelWeight ...`) is computable in `ComputableInO` time and space
`O((n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)))` for an absolute constant `C`. -/
theorem exists_computableInO_genROABPHittingSet :
    ∃ C : ℕ, ComputableInO
      (fun q : ℕ × ℕ × ℕ => let (n, w, δ) := q; genROABPHittingSet n w δ)
      encROABPParams encNatPointList
      (fun q => let (n, w, δ) := q; (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)))
      (fun q => let (n, w, δ) := q; (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))) := by
  obtain ⟨C₀, D, hpad⟩ :=
    computableInPolyTime_genROABPHittingSetPadded.exists_computableInO_pad
      computableInPolyTime_roabpPadExp
  have hgen : ComputableInO
      (fun q : ℕ × ℕ × ℕ => let (n, w, δ) := q; genROABPHittingSet n w δ)
      encROABPParams encNatPointList
      (fun q => C₀ * 2 ^ (D * roabpPadExp q) * ((encROABPParams q).length + 1) ^ D)
      (fun q => C₀ * 2 ^ (D * roabpPadExp q) * ((encROABPParams q).length + 1) ^ D) :=
    hpad.of_enc_eq fun q => congrArg encNatPointList (genROABPHittingSetPadded_eq q).symm
  refine ⟨21 * D, hgen.mono (C₀ + 1) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨n, w, δ⟩
    set Q := n + w + δ + 2
    set L1 := Nat.clog 2 n + 1
    have hQ2 : 2 ≤ Q := by omega
    have h1 : 2 ^ (D * roabpPadExp (n, w, δ)) ≤ Q ^ (19 * D * L1) := by
      rw [Nat.mul_comm D, pow_mul]
      calc (2 ^ roabpPadExp (n, w, δ)) ^ D ≤ (Q ^ (19 * L1)) ^ D :=
            Nat.pow_le_pow_left (two_pow_roabpPadExp_le n w δ) D
        _ = Q ^ (19 * D * L1) := by
            rw [← pow_mul]
            congr 1
            ring
    have hlen : (encROABPParams (n, w, δ)).length + 1 ≤ Q ^ 2 := by
      have h2Q : (encROABPParams (n, w, δ)).length + 1 ≤ 2 * Q := by
        enc_len [encROABPParams]
      exact h2Q.trans (Nat.mul_le_mul_right Q hQ2 |>.trans_eq (sq Q).symm)
    have h2 : ((encROABPParams (n, w, δ)).length + 1) ^ D ≤ Q ^ (2 * D * L1) := by
      calc ((encROABPParams (n, w, δ)).length + 1) ^ D ≤ (Q ^ 2) ^ D :=
            Nat.pow_le_pow_left hlen D
        _ = Q ^ (2 * D) := by rw [← pow_mul]
        _ ≤ Q ^ (2 * D * L1) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc C₀ * 2 ^ (D * roabpPadExp (n, w, δ)) * ((encROABPParams (n, w, δ)).length + 1) ^ D
        ≤ C₀ * Q ^ (19 * D * L1) * Q ^ (2 * D * L1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C₀ h1) h2
      _ = C₀ * Q ^ (21 * D * L1) := by
          rw [Nat.mul_assoc, ← pow_add]
          congr 2
          ring
      _ ≤ (C₀ + 1) * (Q ^ (21 * D * L1) + 1) :=
          Nat.mul_le_mul (Nat.le_succ C₀) (Nat.le_succ _)

/-- Uncharged `ComputableInBigO` form of `exists_computableInO_genROABPHittingSet`. -/
theorem exists_computableInBigO_genROABPHittingSet :
    ∃ C : ℕ, ComputableInBigO
      (fun q : ℕ × ℕ × ℕ => let (n, w, δ) := q; genROABPHittingSet n w δ)
      encROABPParams encNatPointList
      (fun q => let (n, w, δ) := q; (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)))
      (fun q => let (n, w, δ) := q; (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))) :=
  let ⟨C, h⟩ := exists_computableInO_genROABPHittingSet
  ⟨C, h.computableInBigO⟩

/-- On positive parameters `1 ≤ n`, `1 ≤ w`, `1 ≤ δ`, the additive quasipolynomial bound
`(n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))` is bounded by the multiplicative form
`(n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1))`. -/
theorem additive_quasipoly_le_mul {n w δ C : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (hδ : 1 ≤ δ) :
    (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)) ≤
      (n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1)) := by
  have hnw : n ≤ n * w * δ := by
    calc n = n * 1 * 1 := by ring
      _ ≤ n * w * δ := Nat.mul_le_mul (Nat.mul_le_mul_left n hw) hδ
  have hwn : w ≤ n * w * δ := by
    calc w = 1 * w * 1 := by ring
      _ ≤ n * w * δ := Nat.mul_le_mul (Nat.mul_le_mul_right w hn) hδ
  have hδn : δ ≤ n * w * δ := by
    calc δ = 1 * 1 * δ := by ring
      _ ≤ n * w * δ := Nat.mul_le_mul (Nat.mul_le_mul hn hw) le_rfl
  have hbase : n + w + δ + 2 ≤ (n * w * δ + 2) ^ 2 := by
    have h1 : 1 ≤ n * w * δ := by
      calc 1 = 1 * 1 * 1 := rfl
        _ ≤ n * w * δ := Nat.mul_le_mul (Nat.mul_le_mul hn hw) hδ
    have h3 : 3 ≤ n * w * δ + 2 := by omega
    calc n + w + δ + 2 ≤ 3 * (n * w * δ + 2) := by omega
      _ ≤ (n * w * δ + 2) * (n * w * δ + 2) := Nat.mul_le_mul_right _ h3
      _ = (n * w * δ + 2) ^ 2 := (sq _).symm
  calc (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))
      ≤ ((n * w * δ + 2) ^ 2) ^ (C * (Nat.clog 2 n + 1)) := Nat.pow_le_pow_left hbase _
    _ = (n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1)) := by
        rw [← pow_mul]
        congr 1
        ring

/-! ### Boundary and non-vacuity checks -/

-- Boundary check (`n = 0`): for zero variables, `Nat.clog 2 0 = 0`, `T = 1`, and the generator
-- emits the single empty point `[[]]`.
private example (w δ : ℕ) : genROABPHittingSet 0 w δ = [[]] := by
  simp [genROABPHittingSet, levelListsList, genROABPPoint]

-- Non-vacuity check (`n = 1, w = 1, δ = 1` over `ℚ`): `genROABPHittingSet 1 1 1` hits the
-- nonzero width-1 degree-1 ROABP polynomial `X 0 - 1` (showing that the generated set contains
-- a point where `X 0 ≠ 1`).
private example :
    ∃ pt ∈ genROABPHittingSet 1 1 1,
      pt.length = 1 ∧
        MvPolynomial.eval (pointToVec ℚ 1 pt)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 := by
  have hroabp : IsROABP (F := ℚ) (n := 1) 1 1 ((MvPolynomial.X 0) - 1) := by
    refine ⟨[0], fun _ _ _ => Polynomial.X - 1, 0, 0, by simp, fun _ _ _ => ?_, ?_⟩
    · rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
    · simp only [roabpProd, List.map_singleton, List.prod_singleton]
      change MvPolynomial.X 0 - 1 = Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X - 1)
      simp
  have hne : ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h
    norm_num at h0
  exact exists_mem_genROABPHittingSet_eval_ne_zero hroabp hne

end Cslib.Circuits.Arithmetic
