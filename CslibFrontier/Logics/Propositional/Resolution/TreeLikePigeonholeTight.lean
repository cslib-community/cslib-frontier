/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Pigeonhole.Functional
public import CslibFrontier.Logics.Propositional.Resolution.TreeLikePigeonhole
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `2 ^ Θ(n log n)` tree-like resolution bounds for `PHP^m_n` and `FPHP^m_n`

This module completes the tree-like resolution characterization of the weak pigeonhole principle
`PHP^m_n` (`Cslib.Logic.PL.CNF.pigeonhole m n`) and the functional pigeonhole principle `FPHP^m_n`
(`Cslib.Logic.PL.CNF.functionalPigeonhole m n`) for all `m > n`
[DantchevRiis2001][BeyersdorffGalesiLauria2010]:

1. **Matching `O((n + 1)!) = 2 ^ O(n log n)` DPLL and tree-like resolution upper bounds**
   (`Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_factorial_pigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pow_pigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_two_pow_pigeonhole`): placing the first `n + 1`
   pigeons one by one into unoccupied holes yields an explicit DPLL search tree finding a falsified
   clause of `PHP^m_n` (and hence also of `FPHP^m_n`) with at most `3 * (n + 1)! ≤ 3 * (n + 1) ^ n`
   leaves, which converts via `Cslib.DecisionTree.FindsFalsifiedClause.exists_derivation` into a
   tree-like resolution refutation of at most `6 * (n + 1)! ≤ 6 * (n + 1) ^ n` (and hence at most
   `2 ^ (n * ⌈log₂(n + 1)⌉ + 3)`) nodes, uniformly in `m > n`.
2. **Exact size-preserving tree-like and DPLL reduction from `FPHP^m_n` to `PHP^m_n`**
   (`Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole_of_functional`,
   `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pigeonhole_of_functional`,
   `Cslib.Logic.PL.CNF.minTreeSize_functionalPigeonhole_eq`): dynamically pruning second-hole
   queries along each root-to-leaf path converts any DPLL tree (or tree-like resolution refutation)
   of `FPHP^m_n` into one for `PHP^m_n` with no more leaves and no more nodes, proving that
   `minTreeSize (functionalPigeonhole m n) = minTreeSize (pigeonhole m n)` for all `m, n`.
   Consequently, all `2 ^ Ω(n log n)` lower bounds of `TreeLikePigeonhole` transfer directly to
   `FPHP^m_n` (`Cslib.Logic.PL.CNF.Derivation.pow_le_leafCount_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.pow_le_size_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.pow_half_le_size_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.pow_lt_two_mul_leafCount_functionalPigeonhole`,
   `Cslib.Logic.PL.CNF.Derivation.pow_half_le_leafCount_relabel_functionalPigeonhole`).
3. **Two-sided `2 ^ Θ(n log n)` bounds and exact `2 ^ ((1 + o(1)) n log₂ n)` asymptotics**
   (`Cslib.Logic.PL.CNF.pigeonhole_treelike_two_pow_bounds`,
   `Cslib.Logic.PL.CNF.functionalPigeonhole_treelike_two_pow_bounds`,
   `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_pigeonhole`,
   `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_functionalPigeonhole`): for any family
   `m : ℕ → ℕ` with `∀ n, n < m n`, the minimum tree-like resolution refutation size
   `Cslib.Logic.PL.CNF.minTreeSize` of both `PHP^{m(n)}_n` and `FPHP^{m(n)}_n` satisfies
   `log₂ (minTreeSize) / (n * log₂ n) → 1` as `n → ∞`.

## Main definitions

* `Cslib.Logic.PL.CNF.minTreeSize`: minimum number of nodes in a tree-like resolution refutation of
  a CNF formula.

## Main results

* `Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_factorial_pigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pow_pigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_two_pow_pigeonhole`: `O((n + 1)!)` and
  `2 ^ O(n log n)` DPLL and tree-like upper bounds for `PHP^m_n`, `m > n`.
* `Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_pigeonhole_of_functional`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_pigeonhole_of_functional`,
  `Cslib.Logic.PL.CNF.minTreeSize_functionalPigeonhole_eq`: exact size-preserving elimination of
  functionality clauses from tree-like resolution refutations and DPLL trees.
* `Cslib.Logic.PL.CNF.Derivation.pow_le_leafCount_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.pow_half_le_size_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.exists_findsFalsifiedClause_functionalPigeonhole`,
  `Cslib.Logic.PL.CNF.Derivation.exists_size_le_two_pow_functionalPigeonhole`: matching lower and
  upper bounds for `FPHP^m_n`, `m > n`.
* `Cslib.Logic.PL.CNF.pigeonhole_treelike_two_pow_bounds`,
  `Cslib.Logic.PL.CNF.functionalPigeonhole_treelike_two_pow_bounds`: explicit two-sided
  `2 ^ Θ(n log n)` sandwiches.
* `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_pigeonhole`,
  `Cslib.Logic.PL.CNF.tendsto_logb_minTreeSize_div_functionalPigeonhole`: sharp
  `2 ^ ((1 + o(1)) n log₂ n)` asymptotics uniformly in `m > n`.

## References

* [S. Dantchev, S. Riis, *Tree resolution proofs of the weak pigeon-hole
  principle*][DantchevRiis2001]
* [O. Beyersdorff, N. Galesi, M. Lauria, *A lower bound for the pigeonhole principle in tree-like
  Resolution by asymmetric Prover–Delayer games*][BeyersdorffGalesiLauria2010]
* [S. R. Buss, J. Nordström, *Proof complexity and SAT solving*][BussNordstrom2021]
-/

public section

namespace Cslib.Logic.PL

namespace CNF

open Cslib

/-! ### Matching `O((n + 1)!) = 2 ^ O(n log n)` upper bound for `PHP^m_n` -/

section UpperBound

variable {m n : ℕ}

/-- Given previously placed `(pigeon, hole)` pairs `occ` and a continuation `sub j` for each
unoccupied hole `j`, query `(i, j)` across `js` to place pigeon `i = ⟨k, _⟩`:
if `j` is already occupied by some `p ∈ occ`, answer `true` immediately falsifies
`holeClause p.1 i j`; if `j` is unoccupied, answer `true` continues with `sub j`; if all holes
in `js` answer `false`, conclude with `pigeonClause n i`. -/
private def placePigeon (hnm : n < m) (k : ℕ) (hk : k ≤ n)
    (occ : List (Fin m × Fin n))
    (sub : Fin n → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))) :
    List (Fin n) → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | [] => .leaf (pigeonClause n ⟨k, by omega⟩)
  | j :: js =>
      match occ.find? (fun p => p.2 == j) with
      | some p =>
          .node (⟨k, by omega⟩, j) (placePigeon hnm k hk occ sub js)
            (.leaf (holeClause p.1 ⟨k, by omega⟩ j))
      | none =>
          .node (⟨k, by omega⟩, j) (placePigeon hnm k hk occ sub js) (sub j)

/-- Recursive DPLL search tree placing pigeons `n - rem, …, n` one by one into unoccupied holes,
where `occ` records the `n - rem` previously placed `(pigeon, hole)` pairs. -/
private def dpllPigeonholeAux (hnm : n < m) :
    (rem : ℕ) → rem ≤ n → List (Fin m × Fin n) →
      DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | 0, _, occ =>
      placePigeon hnm n le_rfl occ (fun _ => .leaf (pigeonClause n ⟨n, hnm⟩)) (List.finRange n)
  | rem + 1, hrem, occ =>
      let k := n - (rem + 1)
      let i : Fin m := ⟨k, by omega⟩
      placePigeon hnm k (by omega) occ
        (fun j => dpllPigeonholeAux hnm rem (by omega) ((i, j) :: occ))
        (List.finRange n)

/-- Exact leaf count recurrence of `dpllPigeonholeAux` with `rem` remaining unoccupied holes. -/
private def dpllLeaves (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | rem + 1 => (n - rem) + (rem + 1) * dpllLeaves n rem

/-- Number of ordered partial arrangements `∑_{j=0}^r r! / j!`. -/
private def arrCount : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + (r + 1) * arrCount r

private theorem dpllLeaves_le_mul_arrCount (n : ℕ) :
    ∀ r, r ≤ n → dpllLeaves n r ≤ (n + 1) * arrCount r
  | 0, _ => by simp [dpllLeaves, arrCount]
  | r + 1, hr => by
    have ih := dpllLeaves_le_mul_arrCount n r (by omega)
    simp only [dpllLeaves, arrCount, mul_add, mul_one]
    have hmul : (r + 1) * dpllLeaves n r ≤ (r + 1) * ((n + 1) * arrCount r) :=
      Nat.mul_le_mul_left _ ih
    have hcomm : (r + 1) * ((n + 1) * arrCount r) = (n + 1) * ((r + 1) * arrCount r) := by ring
    omega

private theorem arrCount_add_one_le_three_mul_factorial :
    ∀ r : ℕ, arrCount r + 1 ≤ 3 * r.factorial
  | 0 => by decide
  | 1 => by decide
  | r + 2 => by
    have ih := arrCount_add_one_le_three_mul_factorial (r + 1)
    rw [arrCount, Nat.factorial_succ]
    calc 1 + (r + 1 + 1) * arrCount (r + 1) + 1
        ≤ (r + 2) * (arrCount (r + 1) + 1) := by nlinarith
      _ ≤ (r + 2) * (3 * (r + 1).factorial) := Nat.mul_le_mul_left _ ih
      _ = 3 * ((r + 1 + 1) * (r + 1).factorial) := by ring

private theorem dpllLeaves_self_le_three_mul_factorial (n : ℕ) :
    dpllLeaves n n ≤ 3 * (n + 1).factorial := by
  have h1 := dpllLeaves_le_mul_arrCount n n le_rfl
  have h2 := arrCount_add_one_le_three_mul_factorial n
  have h3 : (n + 1) * arrCount n ≤ (n + 1) * (3 * n.factorial) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : (n + 1) * (3 * n.factorial) = 3 * (n + 1).factorial := by
    rw [Nat.factorial_succ]; ring
  omega

private theorem factorial_succ_le_pow (n : ℕ) : (n + 1).factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (n + 2) (ih.trans (Nat.pow_le_pow_left (by omega) n))

private theorem leafCount_placePigeon (hnm : n < m) (k : ℕ) (hk : k ≤ n)
    (occ : List (Fin m × Fin n))
    (sub : Fin n → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
    (L : ℕ) (hsub : ∀ j : Fin n, j ∉ occ.map Prod.snd → (sub j).leafCount = L) :
    ∀ js : List (Fin n),
      (placePigeon hnm k hk occ sub js).leafCount =
        1 + js.countP (fun j => decide (j ∈ occ.map Prod.snd)) +
          js.countP (fun j => decide (j ∉ occ.map Prod.snd)) * L
  | [] => by simp [placePigeon, DecisionTree.leafCount]
  | j :: js => by
    have ih := leafCount_placePigeon hnm k hk occ sub L hsub js
    unfold placePigeon
    cases hfind : occ.find? (fun p => p.2 == j) with
    | some p =>
      have hjmem : j ∈ occ.map Prod.snd := by
        have hp := List.mem_of_find?_eq_some hfind
        have hpeq : p.2 = j := by simpa using List.find?_some hfind
        exact List.mem_map.2 ⟨p, hp, hpeq⟩
      simp only [DecisionTree.leafCount, ih, List.countP_cons, hjmem, decide_true,
        not_true_eq_false, decide_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
      omega
    | none =>
      have hjnot : j ∉ occ.map Prod.snd := by
        intro hmem
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hmem
        have hnone := List.find?_eq_none.1 hfind p hp
        simp [hpeq] at hnone
      simp only [DecisionTree.leafCount, ih, hsub j hjnot, List.countP_cons, hjnot, decide_false,
        not_false_eq_true, decide_true, Bool.false_eq_true, ite_true, ite_false, add_zero]
      ring

private theorem countP_finRange_mem_of_nodup {n : ℕ} {l : List (Fin n)} (hnodup : l.Nodup) :
    (List.finRange n).countP (fun j => decide (j ∈ l)) = l.length ∧
    (List.finRange n).countP (fun j => decide (j ∉ l)) = n - l.length := by
  have hsum :
      (List.finRange n).countP (fun j => decide (j ∈ l)) +
      (List.finRange n).countP (fun j => decide (j ∉ l)) = n := by
    have h1 := List.length_eq_countP_add_countP (p := fun j : Fin n => decide (j ∈ l))
      (l := List.finRange n)
    have h2 :
        (fun a : Fin n => decide (¬decide (a ∈ l) = true)) = (fun j : Fin n => decide (j ∉ l)) := by
      funext j; simp
    rw [h2, List.length_finRange] at h1
    omega
  have hmem : (List.finRange n).countP (fun j => decide (j ∈ l)) = l.length := by
    rw [List.countP_eq_length_filter]
    have hfnodup : ((List.finRange n).filter fun j => decide (j ∈ l)).Nodup :=
      (List.nodup_finRange n).filter _
    have hcard :
        ((List.finRange n).filter fun j => decide (j ∈ l)).toFinset = l.toFinset := by
      ext j
      simp
    have hlen1 := List.toFinset_card_of_nodup hfnodup
    have hlen2 := List.toFinset_card_of_nodup hnodup
    rw [← hlen1, hcard, hlen2]
  exact ⟨hmem, by omega⟩

private theorem leafCount_dpllPigeonholeAux (hnm : n < m) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (occ : List (Fin m × Fin n)),
      occ.length = n - rem → (occ.map Prod.snd).Nodup →
      (dpllPigeonholeAux hnm rem hrem occ).leafCount = dpllLeaves n rem
  | 0, hrem, occ, hlen, hnodup => by
    unfold dpllPigeonholeAux
    have hcnt := countP_finRange_mem_of_nodup hnodup
    have hmaplen : (occ.map Prod.snd).length = n := by simp [hlen]
    rw [leafCount_placePigeon hnm n le_rfl occ _ 1 (fun _ _ => rfl), hcnt.1, hcnt.2, hmaplen]
    simp only [dpllLeaves, Nat.sub_self, zero_mul, add_zero]
    omega
  | rem + 1, hrem, occ, hlen, hnodup => by
    unfold dpllPigeonholeAux
    have hsub : ∀ j : Fin n, j ∉ occ.map Prod.snd →
        (dpllPigeonholeAux hnm rem (by omega) ((⟨n - (rem + 1), by omega⟩, j) :: occ)).leafCount =
          dpllLeaves n rem := fun j hj =>
      leafCount_dpllPigeonholeAux hnm rem (by omega) _ (by simp [hlen]; omega)
        (by simp [List.nodup_cons, hj, hnodup])
    have hcnt := countP_finRange_mem_of_nodup hnodup
    have hmaplen : (occ.map Prod.snd).length = n - (rem + 1) := by simp [hlen]
    rw [leafCount_placePigeon hnm _ _ occ _ (dpllLeaves n rem) hsub, hcnt.1, hcnt.2, hmaplen]
    simp only [dpllLeaves]
    have h1 : 1 + (n - (rem + 1)) = n - rem := by omega
    have h2 : n - (n - (rem + 1)) = rem + 1 := by omega
    rw [h1, h2]

private theorem eval_placePigeon_spec (hnm : n < m) (k : ℕ) (hk : k ≤ n)
    (occ : List (Fin m × Fin n))
    (hocc_lt : ∀ p ∈ occ, p.1.val < k)
    (sub : Fin n → DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
    (σ : Fin m × Fin n → Bool) (hσ : ∀ p ∈ occ, σ p = true)
    (hsub : ∀ j : Fin n, j ∉ occ.map Prod.snd → σ (⟨k, by omega⟩, j) = true →
      (sub j).eval σ ∈ pigeonhole m n ∧ ((sub j).eval σ).eval σ = false) :
    ∀ js : List (Fin n),
      (∀ j : Fin n, j ∉ js → σ (⟨k, by omega⟩, j) = false) →
      (placePigeon hnm k hk occ sub js).eval σ ∈ pigeonhole m n ∧
        ((placePigeon hnm k hk occ sub js).eval σ).eval σ = false
  | [], hfalse => by
    refine ⟨mem_pigeonhole.2 (Or.inl ⟨⟨k, by omega⟩, rfl⟩), ?_⟩
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨j, hj⟩ := (eval_pigeonClause σ ⟨k, by omega⟩).1 htrue
    have h0 := hfalse j List.not_mem_nil
    rw [hj] at h0
    exact Bool.noConfusion h0
  | j :: js, hfalse => by
    unfold placePigeon
    have hfalse_next : σ (⟨k, by omega⟩, j) = false →
        ∀ j' : Fin n, j' ∉ js → σ (⟨k, by omega⟩, j') = false := by
      intro hj0 j' hj'
      by_cases hjj' : j' = j
      · exact hjj' ▸ hj0
      · exact hfalse j' (by simp [hjj', hj'])
    cases hfind : occ.find? (fun p => p.2 == j) with
    | some p =>
      simp only [DecisionTree.eval_node]
      cases hval : σ (⟨k, by omega⟩, j) with
      | false =>
        exact eval_placePigeon_spec hnm k hk occ hocc_lt sub σ hσ hsub js (hfalse_next hval)
      | true =>
        have hp_mem : p ∈ occ := List.mem_of_find?_eq_some hfind
        have hp_snd : p.2 = j := by simpa using List.find?_some hfind
        have hp_lt : p.1 < ⟨k, by omega⟩ := hocc_lt p hp_mem
        refine ⟨mem_pigeonhole.2 (Or.inr ⟨p.1, ⟨k, by omega⟩, j, hp_lt, rfl⟩), ?_⟩
        simp only [Bool.cond_true, DecisionTree.eval_leaf, Bool.eq_false_iff]
        have hp_true : σ (p.1, j) = true := hp_snd ▸ hσ p hp_mem
        simp [hp_true, hval]
    | none =>
      simp only [DecisionTree.eval_node]
      cases hval : σ (⟨k, by omega⟩, j) with
      | false =>
        exact eval_placePigeon_spec hnm k hk occ hocc_lt sub σ hσ hsub js (hfalse_next hval)
      | true =>
        have hjnot : j ∉ occ.map Prod.snd := by
          intro hmem
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 hmem
          have hnone := List.find?_eq_none.1 hfind p hp
          simp [hpeq] at hnone
        exact hsub j hjnot hval

private theorem eval_dpllPigeonholeAux_spec (hnm : n < m) :
    ∀ (rem : ℕ) (hrem : rem ≤ n) (occ : List (Fin m × Fin n)),
      occ.length = n - rem → (occ.map Prod.snd).Nodup →
      (∀ p ∈ occ, p.1.val < n - rem) →
      ∀ σ : Fin m × Fin n → Bool, (∀ p ∈ occ, σ p = true) →
        (dpllPigeonholeAux hnm rem hrem occ).eval σ ∈ pigeonhole m n ∧
          ((dpllPigeonholeAux hnm rem hrem occ).eval σ).eval σ = false
  | 0, hrem, occ, hlen, hnodup, hlt, σ, hσ => by
    unfold dpllPigeonholeAux
    refine eval_placePigeon_spec hnm n le_rfl occ hlt _ σ hσ (fun j hjnot _ => ?_)
      (List.finRange n) (fun j hj => absurd (List.mem_finRange j) hj)
    have hcard : (occ.map Prod.snd).toFinset.card = Fintype.card (Fin n) := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen, Nat.sub_zero,
        Fintype.card_fin]
    have huniv : (occ.map Prod.snd).toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    have hjmem : j ∈ occ.map Prod.snd := by
      rw [← List.mem_toFinset, huniv]
      exact Finset.mem_univ j
    exact absurd hjmem hjnot
  | rem + 1, hrem, occ, hlen, hnodup, hlt, σ, hσ => by
    unfold dpllPigeonholeAux
    refine eval_placePigeon_spec hnm (n - (rem + 1)) (by omega) occ hlt _ σ hσ
      (fun j hjnot hjtrue => ?_) (List.finRange n) (fun j hj => absurd (List.mem_finRange j) hj)
    refine eval_dpllPigeonholeAux_spec hnm rem (by omega) ((⟨n - (rem + 1), by omega⟩, j) :: occ)
      (by simp [hlen]; omega) (by simp [List.nodup_cons, hjnot, hnodup]) (fun p hp => ?_) σ
      (fun p hp => ?_)
    · rcases List.mem_cons.1 hp with rfl | hp
      · dsimp only; omega
      · have := hlt p hp; omega
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hjtrue
      · exact hσ p hp

/-- **DPLL search-tree upper bound for `PHP^m_n`** [DantchevRiis2001]: for every `m > n`, there is
a DPLL search tree finding a falsified clause of `PHP^m_n` with at most `3 * (n + 1)!` leaves,
independent of `m`. -/
theorem exists_findsFalsifiedClause_pigeonhole (hnm : n < m) :
    ∃ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T.FindsFalsifiedClause (pigeonhole m n) ∧ T.leafCount ≤ 3 * (n + 1).factorial := by
  refine ⟨dpllPigeonholeAux hnm n le_rfl [], fun σ => ?_, ?_⟩
  · exact eval_dpllPigeonholeAux_spec hnm n le_rfl [] (by simp) (by simp) (by simp) σ (by simp)
  · rw [leafCount_dpllPigeonholeAux hnm n le_rfl [] (by simp) (by simp)]
    exact dpllLeaves_self_le_three_mul_factorial n

/-- **DPLL `3 * (n + 1) ^ n` upper bound for `PHP^m_n`**: for every `m > n`, there is a DPLL search
tree finding a falsified clause of `PHP^m_n` with at most `3 * (n + 1) ^ n` leaves. -/
theorem exists_findsFalsifiedClause_pow_pigeonhole (hnm : n < m) :
    ∃ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T.FindsFalsifiedClause (pigeonhole m n) ∧ T.leafCount ≤ 3 * (n + 1) ^ n := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_pigeonhole hnm
  exact ⟨T, hT, hle.trans (Nat.mul_le_mul_left 3 (factorial_succ_le_pow n))⟩

/-- **Tree-like resolution `6 * (n + 1)!` upper bound for `PHP^m_n`** [DantchevRiis2001]: for every
`m > n`, there is a tree-like resolution refutation of `PHP^m_n` with at most `6 * (n + 1)!` nodes
(and at most `3 * (n + 1)!` leaves), independent of `m`. -/
theorem Derivation.exists_size_le_factorial_pigeonhole (hnm : n < m) :
    ∃ d : (pigeonhole m n).Derivation [],
      d.size + 1 ≤ 6 * (n + 1).factorial ∧ d.toDecisionTree.leafCount ≤ 3 * (n + 1).factorial := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_pigeonhole hnm
  obtain ⟨d, hd⟩ := hT.exists_derivation
  have h2 := d.two_mul_leafCount_toDecisionTree
  exact ⟨d, by omega, by omega⟩

/-- **Tree-like resolution `6 * (n + 1) ^ n` upper bound for `PHP^m_n`**: for every `m > n`, there
is a tree-like resolution refutation of `PHP^m_n` with at most `6 * (n + 1) ^ n` nodes. -/
theorem Derivation.exists_size_le_pow_pigeonhole (hnm : n < m) :
    ∃ d : (pigeonhole m n).Derivation [], d.size ≤ 6 * (n + 1) ^ n := by
  obtain ⟨d, hd, -⟩ := Derivation.exists_size_le_factorial_pigeonhole hnm
  have hfac := factorial_succ_le_pow n
  exact ⟨d, by have := Nat.mul_le_mul_left 6 hfac; omega⟩

/-- **Explicit `2 ^ O(n log n)` tree-like resolution upper bound for `PHP^m_n`**
[DantchevRiis2001]: for every `m > n`, `PHP^m_n` admits a tree-like resolution refutation with at
most `2 ^ (n * Nat.clog 2 (n + 1) + 3)` nodes. -/
theorem Derivation.exists_size_le_two_pow_pigeonhole (hnm : n < m) :
    ∃ d : (pigeonhole m n).Derivation [], d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_pigeonhole hnm
  refine ⟨d, hd.trans ?_⟩
  have hclog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
  have hpow : (n + 1) ^ n ≤ 2 ^ (n * Nat.clog 2 (n + 1)) := by
    calc (n + 1) ^ n ≤ (2 ^ Nat.clog 2 (n + 1)) ^ n := Nat.pow_le_pow_left hclog n
      _ = 2 ^ (Nat.clog 2 (n + 1) * n) := (pow_mul 2 _ _).symm
      _ = 2 ^ (n * Nat.clog 2 (n + 1)) := by rw [Nat.mul_comm]
  calc 6 * (n + 1) ^ n ≤ 8 * (n + 1) ^ n := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 8 * 2 ^ (n * Nat.clog 2 (n + 1)) := Nat.mul_le_mul_left 8 hpow
    _ = 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by rw [pow_add]; ring

end UpperBound

/-! ### Functional pigeonhole principle `FPHP^m_n`: exact reduction to `PHP^m_n` and bounds -/

section FunctionalPigeonholeBounds

variable {m n : ℕ}

/-- Dynamically prune queries to a pigeon `i` once it has already been assigned a hole `j₀` along
the current root-to-node path: if `matched i = some j₀`, force `(i, j₀)` to `true` and every
`(i, j)` with `j ≠ j₀` to `false` without querying. -/
private def pruneFunc (matched : Fin m → Option (Fin n)) :
    DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)) →
      DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))
  | .leaf c => .leaf c
  | .node (i, j) t₀ t₁ =>
      match matched i with
      | some j₀ => if j = j₀ then pruneFunc matched t₁ else pruneFunc matched t₀
      | none =>
          .node (i, j) (pruneFunc matched t₀) (pruneFunc (Function.update matched i (some j)) t₁)

private theorem leafCount_pruneFunc_le (matched : Fin m → Option (Fin n)) :
    ∀ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      (pruneFunc matched T).leafCount ≤ T.leafCount
  | .leaf _ => le_rfl
  | .node (i, j) t₀ t₁ => by
    unfold pruneFunc
    cases matched i with
    | some j₀ =>
      dsimp only
      split_ifs
      · exact (leafCount_pruneFunc_le matched t₁).trans (Nat.le_add_left _ _)
      · exact (leafCount_pruneFunc_le matched t₀).trans (Nat.le_add_right _ _)
    | none =>
      exact Nat.add_le_add (leafCount_pruneFunc_le matched t₀)
        (leafCount_pruneFunc_le (Function.update matched i (some j)) t₁)

private theorem eval_pruneFunc_spec :
    ∀ (T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)))
      (matched : Fin m → Option (Fin n)) (σ : Fin m × Fin n → Bool),
      (∀ i j, matched i = some j → σ (i, j) = true) →
      ∃ matched' : Fin m → Option (Fin n),
        (∀ i j, matched i = some j → matched' i = some j) ∧
        (∀ i j, matched' i = some j → σ (i, j) = true) ∧
        ∀ σ' : Fin m × Fin n → Bool,
          (∀ i j, σ' (i, j) = true → σ (i, j) = true) →
          (∀ i j₀, matched' i = some j₀ → ∀ j, σ' (i, j) = decide (j = j₀)) →
          T.eval σ' = (pruneFunc matched T).eval σ
  | .leaf c, matched, _, hσ => ⟨matched, fun _ _ h => h, hσ, fun _ _ _ => rfl⟩
  | .node (i, j) t₀ t₁, matched, σ, hσ => by
    unfold pruneFunc
    cases hmi : matched i with
    | some j₀ =>
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₁ matched σ hσ
        refine ⟨matched', hmono, hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = true := by simpa using hmatch i j (hmono i j hmi) j
        simp only [ite_true, DecisionTree.eval_node, hσ', Bool.cond_true]
        exact heval σ' hle hmatch
      · obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₀ matched σ hσ
        refine ⟨matched', hmono, hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = false := by simp [hmatch i j₀ (hmono i j₀ hmi) j, hjj₀]
        simp only [ite_eq_right hjj₀, DecisionTree.eval_node, hσ', Bool.cond_false]
        exact heval σ' hle hmatch
    | none =>
      cases hval : σ (i, j) with
      | false =>
        obtain ⟨matched', hmono, hfaith, heval⟩ := eval_pruneFunc_spec t₀ matched σ hσ
        refine ⟨matched', hmono, hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = false := by
          cases h : σ' (i, j)
          · rfl
          · exact absurd (hle i j h) (by simp [hval])
        simp only [DecisionTree.eval_node, hval, hσ', Bool.cond_false]
        exact heval σ' hle hmatch
      | true =>
        have hσ'upd : ∀ a b, Function.update matched i (some j) a = some b → σ (a, b) = true := by
          intro a b hab
          by_cases hai : a = i
          · subst hai
            simp only [Function.update_self, Option.some.injEq] at hab
            exact hab ▸ hval
          · rw [Function.update_of_ne hai] at hab
            exact hσ a b hab
        obtain ⟨matched', hmono, hfaith, heval⟩ :=
          eval_pruneFunc_spec t₁ (Function.update matched i (some j)) σ hσ'upd
        have hmono' : ∀ a b, matched a = some b → matched' a = some b := by
          intro a b hab
          by_cases hai : a = i
          · subst hai; rw [hmi] at hab; cases hab
          · exact hmono a b (by rwa [Function.update_of_ne hai])
        have hmi' : matched' i = some j := hmono i j (Function.update_self i (some j) matched)
        refine ⟨matched', hmono', hfaith, fun σ' hle hmatch => ?_⟩
        have hσ' : σ' (i, j) = true := by simpa using hmatch i j hmi' j
        simp only [DecisionTree.eval_node, hval, hσ', Bool.cond_true]
        exact heval σ' hle hmatch

/-- **Exact leaf-preserving DPLL reduction from `FPHP^m_n` to `PHP^m_n`**: any DPLL search tree
finding a falsified clause of `FPHP^m_n` converts into one for `PHP^m_n` with no more leaves. -/
theorem exists_findsFalsifiedClause_pigeonhole_of_functional
    {T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    (hT : T.FindsFalsifiedClause (functionalPigeonhole m n)) :
    ∃ T' : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T'.FindsFalsifiedClause (pigeonhole m n) ∧ T'.leafCount ≤ T.leafCount := by
  refine ⟨pruneFunc (fun _ => none) T, fun σ => ?_, leafCount_pruneFunc_le _ T⟩
  obtain ⟨matched', -, hfaith, heval⟩ :=
    eval_pruneFunc_spec T (fun _ => none) σ (fun _ _ h => by cases h)
  classical
  let σ' : Fin m × Fin n → Bool := fun p =>
    match matched' p.1 with
    | some j₀ => decide (p.2 = j₀)
    | none =>
        if h : ∃ j₁, σ (p.1, j₁) = true then decide (p.2 = Classical.choose h) else false
  have hle : ∀ i j, σ' (i, j) = true → σ (i, j) = true := by
    intro i j h
    dsimp only [σ'] at h
    cases hm : matched' i with
    | some j₀ =>
      rw [hm, decide_eq_true_iff] at h
      exact h ▸ hfaith i j₀ hm
    | none =>
      rw [hm] at h
      split_ifs at h with hex
      rw [decide_eq_true_iff] at h
      exact h ▸ Classical.choose_spec hex
  have hmatch : ∀ i j₀, matched' i = some j₀ → ∀ j, σ' (i, j) = decide (j = j₀) := by
    intro i j₀ hm j
    dsimp only [σ']
    rw [hm]
  have hfunc : ∀ i j j', σ' (i, j) = true → σ' (i, j') = true → j = j' := by
    intro i j j' hj hj'
    dsimp only [σ'] at hj hj'
    cases hm : matched' i with
    | some j₀ =>
      rw [hm, decide_eq_true_iff] at hj hj'
      exact hj.trans hj'.symm
    | none =>
      rw [hm] at hj hj'
      split_ifs at hj hj' with hex
      rw [decide_eq_true_iff] at hj hj'
      exact hj.trans hj'.symm
  have hfalse : ∀ i, (∀ j, σ' (i, j) = false) → ∀ j, σ (i, j) = false := by
    intro i h0 j
    cases hσij : σ (i, j)
    · rfl
    · exfalso
      cases hm : matched' i with
      | some j₀ =>
        have h1 := h0 j₀
        rw [hmatch i j₀ hm j₀] at h1
        simp at h1
      | none =>
        have hex : ∃ j₁, σ (i, j₁) = true := ⟨j, hσij⟩
        have h1 := h0 (Classical.choose hex)
        dsimp only [σ'] at h1
        rw [hm, dite_eq_left hex] at h1
        simp at h1
  have hEq : T.eval σ' = (pruneFunc (fun _ => none) T).eval σ := heval σ' hle hmatch
  obtain ⟨hmem, hev⟩ := hT σ'
  rw [hEq] at hmem hev
  rcases mem_functionalPigeonhole.1 hmem with ⟨i, hc⟩ | ⟨i, j, j', hjj', hc⟩ |
      ⟨i, i', j, hii', hc⟩
  · refine ⟨hc ▸ mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩), ?_⟩
    simp only [hc, Bool.eq_false_iff, ne_eq, eval_pigeonClause, not_exists] at hev ⊢
    intro j
    have h0 : ∀ j', σ' (i, j') = false := fun j' => by
      cases h : σ' (i, j')
      · rfl
      · exact absurd h (hev j')
    simp [hfalse i h0 j]
  · change _ = funcClause i j j' at hc
    simp only [hc, Bool.eq_false_iff, ne_eq, eval_funcClause, not_or] at hev
    have hj : σ' (i, j) = true := by cases h : σ' (i, j) <;> simp_all
    have hj' : σ' (i, j') = true := by cases h : σ' (i, j') <;> simp_all
    exact absurd (hfunc i j j' hj hj') hjj'.ne
  · refine ⟨hc ▸ mem_pigeonhole.2 (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
    simp only [hc, Bool.eq_false_iff, ne_eq, eval_holeClause, not_or] at hev ⊢
    have hi : σ' (i, j) = true := by cases h : σ' (i, j) <;> simp_all
    have hi' : σ' (i', j) = true := by cases h : σ' (i', j) <;> simp_all
    exact ⟨by simp [hle i j hi], by simp [hle i' j hi']⟩

/-- **Exact size-preserving tree-like resolution reduction from `FPHP^m_n` to `PHP^m_n`**:
eliminating functionality clauses never increases tree-like resolution size or leaf count. -/
theorem Derivation.exists_size_le_pigeonhole_of_functional
    (d : (functionalPigeonhole m n).Derivation []) :
    ∃ d' : (pigeonhole m n).Derivation [],
      d'.size ≤ d.size ∧ d'.toDecisionTree.leafCount ≤ d.toDecisionTree.leafCount := by
  obtain ⟨T', hT', hleaf⟩ :=
    exists_findsFalsifiedClause_pigeonhole_of_functional d.findsFalsifiedClause_toDecisionTree
  obtain ⟨d', hd'⟩ := hT'.exists_derivation
  have h1 := d.two_mul_leafCount_toDecisionTree
  have h2 := d'.two_mul_leafCount_toDecisionTree
  exact ⟨d', by omega, by omega⟩

namespace Derivation

/-- **Leaves of tree-like refutations of `FPHP^m_n`** [BeyersdorffGalesiLauria2010, Theorem 2]:
for `m > n` and every `h`, every tree-like resolution refutation of `functionalPigeonhole m n` has
at least `(n + 1 - h) ^ h` leaves. -/
theorem pow_le_leafCount_functionalPigeonhole (h : ℕ) (hnm : n < m)
    (d : (functionalPigeonhole m n).Derivation []) :
    (n + 1 - h) ^ h ≤ d.toDecisionTree.leafCount := by
  obtain ⟨d', -, hleaf⟩ := exists_size_le_pigeonhole_of_functional d
  exact (d'.pow_le_leafCount_pigeonhole h hnm).trans hleaf

/-- **Tree-like resolution lower bound for `FPHP^m_n`**: for `m > n` and every `h`, every tree-like
resolution refutation of `functionalPigeonhole m n` has at least `(n + 1 - h) ^ h` nodes. -/
theorem pow_le_size_functionalPigeonhole (h : ℕ) (hnm : n < m)
    (d : (functionalPigeonhole m n).Derivation []) : (n + 1 - h) ^ h ≤ d.size :=
  (pow_le_leafCount_functionalPigeonhole h hnm d).trans d.leafCount_toDecisionTree_le_size

/-- **Tree-like resolution needs `2 ^ Ω(n log n)` nodes for `FPHP^m_n`**: for `m > n`, every
tree-like resolution refutation of `functionalPigeonhole m n` has at least `(n / 2 + 1) ^ (n / 2)`
nodes. -/
theorem pow_half_le_size_functionalPigeonhole (hnm : n < m)
    (d : (functionalPigeonhole m n).Derivation []) : (n / 2 + 1) ^ (n / 2) ≤ d.size :=
  (Nat.pow_le_pow_left (by omega) _).trans (pow_le_size_functionalPigeonhole (n / 2) hnm d)

/-- **Relabelled functional pigeonhole formulas**: for `m > n` and an injective map `f`, every
tree-like refutation of `(functionalPigeonhole m n).relabel f` has at least `(n / 2 + 1) ^ (n / 2)`
leaves. -/
theorem pow_half_le_leafCount_relabel_functionalPigeonhole {W : Type*} [DecidableEq W]
    {f : Fin m × Fin n → W} (hf : Function.Injective f) (hnm : n < m)
    (d : ((functionalPigeonhole m n).relabel f).Derivation []) :
    (n / 2 + 1) ^ (n / 2) ≤ d.toDecisionTree.leafCount := by
  obtain ⟨d', hs⟩ := exists_size_eq_of_relabel hf d
  have h₁ := d.two_mul_leafCount_toDecisionTree
  have h₂ := d'.two_mul_leafCount_toDecisionTree
  have hle := (Nat.pow_le_pow_left (by omega : n / 2 + 1 ≤ n + 1 - n / 2) (n / 2)).trans
    (d'.pow_le_leafCount_functionalPigeonhole (n / 2) hnm)
  omega

end Derivation

/-- **DPLL search-tree lower bound for `FPHP^m_n`**: for `m > n` and every `h`, every decision tree
finding a falsified clause of `functionalPigeonhole m n` has at least `(n + 1 - h) ^ h` leaves. -/
theorem pow_le_leafCount_functionalPigeonhole (h : ℕ) (hnm : n < m)
    {T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    (hT : T.FindsFalsifiedClause (functionalPigeonhole m n)) :
    (n + 1 - h) ^ h ≤ T.leafCount := by
  obtain ⟨d, hd⟩ := hT.exists_derivation_leafCount_le
  exact (d.pow_le_leafCount_functionalPigeonhole h hnm).trans hd

/-- **DPLL search-tree lower bound for `FPHP^m_n` (`< 2 * leafCount` form)**. -/
theorem pow_lt_two_mul_leafCount_functionalPigeonhole (h : ℕ) (hnm : n < m)
    {T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n))}
    (hT : T.FindsFalsifiedClause (functionalPigeonhole m n)) :
    (n + 1 - h) ^ h < 2 * T.leafCount := by
  obtain ⟨d, hd⟩ := hT.exists_derivation
  have := d.pow_le_size_functionalPigeonhole h hnm
  omega

/-- **DPLL search-tree lower bound for relabelled `FPHP^m_n`**. -/
theorem pow_half_le_leafCount_relabel_functionalPigeonhole {W : Type*} {f : Fin m × Fin n → W}
    (hf : Function.Injective f) (hnm : n < m) {T : DecisionTree W (Clause W)}
    (hT : T.FindsFalsifiedClause ((functionalPigeonhole m n).relabel f)) :
    (n / 2 + 1) ^ (n / 2) ≤ T.leafCount := by
  classical
  obtain ⟨d, hd⟩ := hT.exists_derivation_leafCount_le
  exact (d.pow_half_le_leafCount_relabel_functionalPigeonhole hf hnm).trans hd

/-- **DPLL `3 * (n + 1)!` upper bound for `FPHP^m_n`**: inherited directly from `PHP^m_n`. -/
theorem exists_findsFalsifiedClause_functionalPigeonhole (hnm : n < m) :
    ∃ T : DecisionTree (Fin m × Fin n) (Clause (Fin m × Fin n)),
      T.FindsFalsifiedClause (functionalPigeonhole m n) ∧ T.leafCount ≤ 3 * (n + 1).factorial := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_pigeonhole hnm
  exact ⟨T, fun σ => ⟨mem_functionalPigeonhole_of_mem_pigeonhole (hT σ).1, (hT σ).2⟩, hle⟩

/-- **Tree-like resolution `6 * (n + 1)!` upper bound for `FPHP^m_n`**. -/
theorem Derivation.exists_size_le_factorial_functionalPigeonhole (hnm : n < m) :
    ∃ d : (functionalPigeonhole m n).Derivation [],
      d.size + 1 ≤ 6 * (n + 1).factorial ∧ d.toDecisionTree.leafCount ≤ 3 * (n + 1).factorial := by
  obtain ⟨T, hT, hle⟩ := exists_findsFalsifiedClause_functionalPigeonhole hnm
  obtain ⟨d, hd⟩ := hT.exists_derivation
  have h2 := d.two_mul_leafCount_toDecisionTree
  exact ⟨d, by omega, by omega⟩

/-- **Tree-like resolution `6 * (n + 1) ^ n` upper bound for `FPHP^m_n`**. -/
theorem Derivation.exists_size_le_pow_functionalPigeonhole (hnm : n < m) :
    ∃ d : (functionalPigeonhole m n).Derivation [], d.size ≤ 6 * (n + 1) ^ n := by
  obtain ⟨d, hd, -⟩ := Derivation.exists_size_le_factorial_functionalPigeonhole hnm
  have hfac := factorial_succ_le_pow n
  exact ⟨d, by have := Nat.mul_le_mul_left 6 hfac; omega⟩

/-- **Explicit `2 ^ O(n log n)` tree-like resolution upper bound for `FPHP^m_n`**. -/
theorem Derivation.exists_size_le_two_pow_functionalPigeonhole (hnm : n < m) :
    ∃ d : (functionalPigeonhole m n).Derivation [],
      d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_functionalPigeonhole hnm
  refine ⟨d, hd.trans ?_⟩
  have hclog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
  have hpow : (n + 1) ^ n ≤ 2 ^ (n * Nat.clog 2 (n + 1)) := by
    calc (n + 1) ^ n ≤ (2 ^ Nat.clog 2 (n + 1)) ^ n := Nat.pow_le_pow_left hclog n
      _ = 2 ^ (Nat.clog 2 (n + 1) * n) := (pow_mul 2 _ _).symm
      _ = 2 ^ (n * Nat.clog 2 (n + 1)) := by rw [Nat.mul_comm]
  calc 6 * (n + 1) ^ n ≤ 8 * (n + 1) ^ n := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 8 * 2 ^ (n * Nat.clog 2 (n + 1)) := Nat.mul_le_mul_left 8 hpow
    _ = 2 ^ (n * Nat.clog 2 (n + 1) + 3) := by rw [pow_add]; ring

end FunctionalPigeonholeBounds

/-! ### Explicit `2 ^ Θ(n log n)` sandwiches and sharp `2 ^ ((1 + o(1)) n log₂ n)` asymptotics -/

section TightAsymptotics

/-- The minimum number of nodes in a tree-like resolution refutation of `φ` (`0` if `φ` has no
refutation). -/
noncomputable def minTreeSize {V : Type*} [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf { s : ℕ | ∃ d : φ.Derivation [], d.size = s }

theorem minTreeSize_le_size {V : Type*} [DecidableEq V] {φ : CNF V} (d : φ.Derivation []) :
    minTreeSize φ ≤ d.size :=
  Nat.sInf_le ⟨d, rfl⟩

theorem le_minTreeSize_of_forall {V : Type*} [DecidableEq V] {φ : CNF V} {b : ℕ}
    (hne : Nonempty (φ.Derivation [])) (hb : ∀ d : φ.Derivation [], b ≤ d.size) :
    b ≤ minTreeSize φ := by
  obtain ⟨d⟩ := hne
  exact le_csInf ⟨d.size, d, rfl⟩ (by rintro _ ⟨d', rfl⟩; exact hb d')

theorem exists_derivation_size_eq_minTreeSize {V : Type*} [DecidableEq V] {φ : CNF V}
    (hne : Nonempty (φ.Derivation [])) : ∃ d : φ.Derivation [], d.size = minTreeSize φ := by
  obtain ⟨d⟩ := hne
  exact Nat.sInf_mem (s := { s : ℕ | ∃ d : φ.Derivation [], d.size = s }) ⟨d.size, d, rfl⟩

private def Derivation.liftSubset {V : Type*} [DecidableEq V] {φ ψ : CNF V}
    (hsub : ∀ c ∈ φ, c ∈ ψ) : {c : Clause V} → φ.Derivation c → ψ.Derivation c
  | _, .mem hc => .mem (hsub _ hc)
  | _, .resolvent v d₁ d₂ hv₁ hv₂ =>
      .resolvent v (d₁.liftSubset hsub) (d₂.liftSubset hsub) hv₁ hv₂

private theorem Derivation.size_liftSubset {V : Type*} [DecidableEq V] {φ ψ : CNF V}
    (hsub : ∀ c ∈ φ, c ∈ ψ) :
    {c : Clause V} → (d : φ.Derivation c) → (d.liftSubset hsub).size = d.size
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
      simp only [liftSubset, size_resolvent, size_liftSubset hsub d₁, size_liftSubset hsub d₂]

/-- **Functionality clauses do not reduce tree-like resolution size**: for all `m, n : ℕ`, the
minimum tree-like resolution refutation size of `FPHP^m_n` equals that of `PHP^m_n` exactly. -/
theorem minTreeSize_functionalPigeonhole_eq (m n : ℕ) :
    minTreeSize (functionalPigeonhole m n) = minTreeSize (pigeonhole m n) := by
  by_cases hnm : n < m
  · obtain ⟨d₀, -⟩ := Derivation.exists_size_le_pow_pigeonhole hnm
    have hnePHP : Nonempty ((pigeonhole m n).Derivation []) := ⟨d₀⟩
    have hneFPHP : Nonempty ((functionalPigeonhole m n).Derivation []) :=
      ⟨d₀.liftSubset fun _ hc => mem_functionalPigeonhole_of_mem_pigeonhole hc⟩
    apply le_antisymm
    · obtain ⟨d, hd⟩ := exists_derivation_size_eq_minTreeSize hnePHP
      have hle := minTreeSize_le_size
        (d.liftSubset fun _ hc => mem_functionalPigeonhole_of_mem_pigeonhole hc)
      rwa [Derivation.size_liftSubset, hd] at hle
    · obtain ⟨d, hd⟩ := exists_derivation_size_eq_minTreeSize hneFPHP
      obtain ⟨d', hsz, -⟩ := Derivation.exists_size_le_pigeonhole_of_functional d
      exact (minTreeSize_le_size d').trans (hd ▸ hsz)
  · have hsat : (functionalPigeonhole m n).Satisfiable :=
      satisfiable_functionalPigeonhole_iff.2 (by omega)
    have hsat' : (pigeonhole m n).Satisfiable :=
      satisfiable_pigeonhole_iff.2 (by omega)
    have hemp1 : { s : ℕ | ∃ d : (functionalPigeonhole m n).Derivation [], d.size = s } = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro d -
      obtain ⟨σ, hσ⟩ := hsat
      have ⟨hmem, hev⟩ := d.findsFalsifiedClause_toDecisionTree σ
      have htrue := (eval_eq_true_iff σ _).1 hσ _ hmem
      rw [htrue] at hev
      exact Bool.noConfusion hev
    have hemp2 : { s : ℕ | ∃ d : (pigeonhole m n).Derivation [], d.size = s } = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro d -
      obtain ⟨σ, hσ⟩ := hsat'
      have ⟨hmem, hev⟩ := d.findsFalsifiedClause_toDecisionTree σ
      have htrue := (eval_eq_true_iff σ _).1 hσ _ hmem
      rw [htrue] at hev
      exact Bool.noConfusion hev
    simp [minTreeSize, hemp1, hemp2]

private theorem two_pow_half_mul_log_le_pow_half (n : ℕ) :
    2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1)) ≤ (n / 2 + 1) ^ (n / 2) := by
  have hlog : 2 ^ Nat.log 2 (n / 2 + 1) ≤ n / 2 + 1 := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1))
      = 2 ^ (Nat.log 2 (n / 2 + 1) * (n / 2)) := by rw [Nat.mul_comm]
    _ = (2 ^ Nat.log 2 (n / 2 + 1)) ^ (n / 2) := pow_mul 2 _ _
    _ ≤ (n / 2 + 1) ^ (n / 2) := Nat.pow_le_pow_left hlog (n / 2)

/-- **Two-sided `2 ^ Θ(n log n)` tree-like resolution bounds for `PHP^m_n`** [DantchevRiis2001]
[BeyersdorffGalesiLauria2010]: for every `m > n`, every tree-like refutation has at least
`2 ^ ((n / 2) * ⌊log₂(n / 2 + 1)⌋)` nodes and some tree-like refutation has at most
`2 ^ (n * ⌈log₂(n + 1)⌉ + 3)` nodes. -/
theorem pigeonhole_treelike_two_pow_bounds {m n : ℕ} (hnm : n < m) :
    (∀ d : (pigeonhole m n).Derivation [], 2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1)) ≤ d.size) ∧
    (∃ d : (pigeonhole m n).Derivation [], d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3)) :=
  ⟨fun d => (two_pow_half_mul_log_le_pow_half n).trans (d.pow_half_le_size_pigeonhole hnm),
    Derivation.exists_size_le_two_pow_pigeonhole hnm⟩

/-- **Two-sided `2 ^ Θ(n log n)` tree-like resolution bounds for `FPHP^m_n`**. -/
theorem functionalPigeonhole_treelike_two_pow_bounds {m n : ℕ} (hnm : n < m) :
    (∀ d : (functionalPigeonhole m n).Derivation [],
      2 ^ ((n / 2) * Nat.log 2 (n / 2 + 1)) ≤ d.size) ∧
    (∃ d : (functionalPigeonhole m n).Derivation [],
      d.size ≤ 2 ^ (n * Nat.clog 2 (n + 1) + 3)) :=
  ⟨fun d =>
      (two_pow_half_mul_log_le_pow_half n).trans (d.pow_half_le_size_functionalPigeonhole hnm),
    Derivation.exists_size_le_two_pow_functionalPigeonhole hnm⟩

private theorem eventually_logb_two_gt (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M < Real.logb 2 (n : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_gt_atTop (M * Real.log 2)] with n hn
  rw [Real.logb, lt_div_iff₀ hlog2]
  exact hn

private theorem eventually_logb_lower_aux {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ h : ℕ, h ≤ n ∧
        (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          Real.logb 2 (((n + 1 - h) ^ h : ℕ) : ℝ) := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  obtain ⟨K, hKlt⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε' / 2)
  let K' : ℕ := K + 1
  have hK'_pos : 0 < K' := Nat.succ_pos K
  have hK'_real_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.2 hK'_pos
  have hinv : (1 : ℝ) / (K' : ℝ) < ε' / 2 := by
    simpa [K', Nat.cast_add, Nat.cast_one] using hKlt
  have hM := eventually_logb_two_gt (max 1 (Real.logb 2 (K' : ℝ) / (ε' / 2)))
  filter_upwards [hM, Filter.eventually_ge_atTop (max K' 2)] with n hlogn hn
  have hnK : K' ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hlogn)
  have hlogK_le : Real.logb 2 (K' : ℝ) ≤ (ε' / 2) * Real.logb 2 (n : ℝ) := by
    have hgt : Real.logb 2 (K' : ℝ) / (ε' / 2) < Real.logb 2 (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hlogn
    have hlt := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε' / 2)).1 hgt
    linarith
  set q : ℕ := n / K'
  set h : ℕ := n - q
  have hqn : q ≤ n := Nat.div_le_self n K'
  refine ⟨h, Nat.sub_le n q, ?_⟩
  have hbase_nat : n + 1 - h = q + 1 := by
    change n + 1 - (n - q) = q + 1
    rw [Nat.sub_add_comm (Nat.sub_le n q), Nat.sub_sub_self hqn]
  have hdiv_lt : n < (q + 1) * K' := by
    have hmod : K' * q + n % K' = n := Nat.div_add_mod n K'
    have hlt : n % K' < K' := Nat.mod_lt n hK'_pos
    have : K' * q + K' = (q + 1) * K' := by ring
    omega
  have hbase_real : (n : ℝ) / (K' : ℝ) ≤ ((n + 1 - h : ℕ) : ℝ) := by
    rw [hbase_nat, div_le_iff₀ hK'_real_pos]
    exact_mod_cast hdiv_lt.le
  have hq_real : (q : ℝ) ≤ (n : ℝ) / (K' : ℝ) := by
    rw [le_div_iff₀ hK'_real_pos]
    exact_mod_cast Nat.div_mul_le_self n K'
  have hh_real : (1 - ε' / 2) * (n : ℝ) ≤ (h : ℝ) := by
    have hcast : (h : ℝ) = (n : ℝ) - (q : ℝ) := Nat.cast_sub hqn
    rw [hcast]
    have hmul : (n : ℝ) / (K' : ℝ) ≤ (ε' / 2) * (n : ℝ) := by
      have : (n : ℝ) / (K' : ℝ) = (1 / (K' : ℝ)) * (n : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hinv.le hn_pos.le
    linarith
  have hlog_base : (1 - ε' / 2) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n + 1 - h : ℕ) : ℝ) := by
    have h1 : Real.logb 2 ((n : ℝ) / (K' : ℝ)) ≤ Real.logb 2 ((n + 1 - h : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hn_pos hK'_real_pos) hbase_real
    rw [Real.logb_div hn_pos.ne' hK'_real_pos.ne'] at h1
    linarith
  have hpow_log : Real.logb 2 (((n + 1 - h) ^ h : ℕ) : ℝ) =
      (h : ℝ) * Real.logb 2 ((n + 1 - h : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow]
  rw [hpow_log]
  have hfac_nonneg : 0 ≤ (1 - ε' / 2) * (n : ℝ) := by nlinarith
  have hlog_nonneg : 0 ≤ (1 - ε' / 2) * Real.logb 2 (n : ℝ) := by nlinarith
  have hprod :
      ((1 - ε' / 2) * (n : ℝ)) * ((1 - ε' / 2) * Real.logb 2 (n : ℝ)) ≤
        (h : ℝ) * Real.logb 2 ((n + 1 - h : ℕ) : ℝ) :=
    mul_le_mul hh_real hlog_base hlog_nonneg (hfac_nonneg.trans hh_real)
  have hsq : (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
      ((1 - ε' / 2) * (n : ℝ)) * ((1 - ε' / 2) * Real.logb 2 (n : ℝ)) := by
    have h1 : 1 - ε ≤ (1 - ε' / 2) * (1 - ε' / 2) := by nlinarith
    have hnlog_nonneg : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := mul_nonneg hn_pos.le hlogn_pos.le
    calc (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ))
        ≤ ((1 - ε' / 2) * (1 - ε' / 2)) * ((n : ℝ) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hnlog_nonneg
      _ = ((1 - ε' / 2) * (n : ℝ)) * ((1 - ε' / 2) * Real.logb 2 (n : ℝ)) := by ring
  exact hsq.trans hprod

private theorem eventually_logb_upper_aux {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((6 * (n + 1) ^ n : ℕ) : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hM := eventually_logb_two_gt (max 1 (4 / ε))
  filter_upwards [hM, Filter.eventually_ge_atTop 2] with n hlogn hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h4_le : 4 ≤ ε * Real.logb 2 (n : ℝ) := by
    have hgt : 4 / ε < Real.logb 2 (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogn
    have hlt := (div_lt_iff₀ hε).1 hgt
    linarith
  have h6_le : Real.logb 2 (6 : ℝ) ≤ 3 := by
    have hle : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
    calc Real.logb 2 (6 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
      _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hlog_n1 : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 (n : ℝ) := by
    calc Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hn1_pos hn1_le
      _ = Real.logb 2 2 + Real.logb 2 (n : ℝ) := Real.logb_mul (by norm_num) hn_pos.ne'
      _ = 1 + Real.logb 2 (n : ℝ) := by rw [Real.logb_self_eq_one (by norm_num)]
  have hexpand : Real.logb 2 ((6 * (n + 1) ^ n : ℕ) : ℝ) =
      Real.logb 2 (6 : ℝ) + (n : ℝ) * Real.logb 2 ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by norm_num) (pow_pos hn1_pos n).ne',
      Real.logb_pow]
    norm_cast
  rw [hexpand]
  have h1 : (n : ℝ) * Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + (n : ℝ) * Real.logb 2 (n : ℝ) := by
    nlinarith
  have h2 : (3 : ℝ) + (n : ℝ) ≤ 4 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h3 : 4 * (n : ℝ) ≤ ε * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    calc 4 * (n : ℝ) ≤ (ε * Real.logb 2 (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h4_le hn_pos.le
      _ = ε * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by ring
  linarith

/-- **Sharp `2 ^ ((1 - ε) n log₂ n)` lower bound for `PHP^m_n`** (uniformly in `m > n`): for
every `ε > 0`, eventually in `n`, every tree-like resolution refutation of `PHP^m_n` (`m > n`)
satisfies `(1 - ε) * (n * log₂ n) ≤ log₂ (d.size)`. -/
theorem eventually_logb_size_ge_pigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∀ d : (pigeonhole m n).Derivation [],
        (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (d.size : ℝ) := by
  filter_upwards [eventually_logb_lower_aux hε] with n ⟨h, hhn, hlb⟩ m hnm d
  have hbase_pos : 0 < (n + 1 - h) ^ h := Nat.pos_of_ne_zero (by
    have : 0 < n + 1 - h := by omega
    exact pow_ne_zero h this.ne')
  have hsz : ((n + 1 - h) ^ h : ℕ) ≤ d.size := d.pow_le_size_pigeonhole h hnm
  exact hlb.trans (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hbase_pos)
    (Nat.cast_le.2 hsz))

/-- **Sharp `2 ^ ((1 - ε) n log₂ n)` lower bound for `FPHP^m_n`** (uniformly in `m > n`). -/
theorem eventually_logb_size_ge_functionalPigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∀ d : (functionalPigeonhole m n).Derivation [],
        (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (d.size : ℝ) := by
  filter_upwards [eventually_logb_lower_aux hε] with n ⟨h, hhn, hlb⟩ m hnm d
  have hbase_pos : 0 < (n + 1 - h) ^ h := Nat.pos_of_ne_zero (by
    have : 0 < n + 1 - h := by omega
    exact pow_ne_zero h this.ne')
  have hsz : ((n + 1 - h) ^ h : ℕ) ≤ d.size := d.pow_le_size_functionalPigeonhole h hnm
  exact hlb.trans (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hbase_pos)
    (Nat.cast_le.2 hsz))

/-- **Sharp `2 ^ ((1 + ε) n log₂ n)` upper bound for `PHP^m_n`** (uniformly in `m > n`). -/
theorem eventually_exists_logb_size_le_pigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∃ d : (pigeonhole m n).Derivation [],
        Real.logb 2 (d.size : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  filter_upwards [eventually_logb_upper_aux hε] with n hub m hnm
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_pigeonhole hnm
  refine ⟨d, ?_⟩
  exact (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 d.size_pos)
    (Nat.cast_le.2 hd)).trans hub

/-- **Sharp `2 ^ ((1 + ε) n log₂ n)` upper bound for `FPHP^m_n`** (uniformly in `m > n`). -/
theorem eventually_exists_logb_size_le_functionalPigeonhole {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ m : ℕ, n < m → ∃ d : (functionalPigeonhole m n).Derivation [],
        Real.logb 2 (d.size : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  filter_upwards [eventually_logb_upper_aux hε] with n hub m hnm
  obtain ⟨d, hd⟩ := Derivation.exists_size_le_pow_functionalPigeonhole hnm
  refine ⟨d, ?_⟩
  exact (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 d.size_pos)
    (Nat.cast_le.2 hd)).trans hub

private theorem tendsto_logb_minTreeSize_div_aux {f : ℕ → ℕ}
    (hlb : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (f n : ℝ))
    (hub : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (f n : ℝ) ≤ (1 + ε) * ((n : ℝ) * Real.logb 2 (n : ℝ))) :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      dist (Real.logb 2 (f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ))) 1 < ε := by
    filter_upwards [hlb (ε / 2) hε2, hub (ε / 2) hε2, Filter.eventually_ge_atTop 2] with n h1 h2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (n : ℝ) * Real.logb 2 (n : ℝ) := mul_pos hn_pos hlogn_pos
    have hge : 1 - ε / 2 ≤ Real.logb 2 (f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) :=
      (le_div_iff₀ hden_pos).2 h1
    have hle : Real.logb 2 (f n : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ 1 + ε / 2 :=
      (div_le_iff₀ hden_pos).2 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.1 hev

/-- **Exact `2 ^ ((1 + o(1)) n log₂ n)` asymptotic tree-like resolution size of `PHP^m_n`**
[DantchevRiis2001][BeyersdorffGalesiLauria2010]: for any pigeon-count family `m : ℕ → ℕ` with
`∀ n, n < m n`, `log₂ (minTreeSize (pigeonhole (m n) n)) / (n * log₂ n) → 1` as `n → ∞`. -/
theorem tendsto_logb_minTreeSize_div_pigeonhole {m : ℕ → ℕ} (hm : ∀ n, n < m n) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 (minTreeSize (pigeonhole (m n) n) : ℝ) / ((n : ℝ) * Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 1) := by
  refine tendsto_logb_minTreeSize_div_aux (fun ε hε => ?_) (fun ε hε => ?_)
  · filter_upwards [eventually_logb_size_ge_pigeonhole hε] with n hlb
    obtain ⟨d₀, -⟩ := Derivation.exists_size_le_pow_pigeonhole (hm n)
    obtain ⟨d, hd⟩ := exists_derivation_size_eq_minTreeSize ⟨d₀⟩
    rw [← hd]
    exact hlb (m n) (hm n) d
  · filter_upwards [eventually_exists_logb_size_le_pigeonhole hε] with n hub
    obtain ⟨d, hd⟩ := hub (m n) (hm n)
    obtain ⟨d_min, hd_min⟩ := exists_derivation_size_eq_minTreeSize ⟨d⟩
    have hpos : 0 < minTreeSize (pigeonhole (m n) n) := hd_min ▸ d_min.size_pos
    exact (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 hpos)
      (Nat.cast_le.2 (minTreeSize_le_size d))).trans hd

/-- **Exact `2 ^ ((1 + o(1)) n log₂ n)` asymptotic tree-like resolution size of `FPHP^m_n`**
[DantchevRiis2001][BeyersdorffGalesiLauria2010]: for any pigeon-count family `m : ℕ → ℕ` with
`∀ n, n < m n`, `log₂ (minTreeSize (functionalPigeonhole (m n) n)) / (n * log₂ n) → 1` as
`n → ∞`. -/
theorem tendsto_logb_minTreeSize_div_functionalPigeonhole {m : ℕ → ℕ} (hm : ∀ n, n < m n) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 (minTreeSize (functionalPigeonhole (m n) n) : ℝ) /
          ((n : ℝ) * Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 1) := by
  simpa only [minTreeSize_functionalPigeonhole_eq] using tendsto_logb_minTreeSize_div_pigeonhole hm

end TightAsymptotics

end CNF

end Cslib.Logic.PL
