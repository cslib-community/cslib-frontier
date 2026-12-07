/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict infinite exponential hierarchy `Res(k) ⊊ Res(k + 1)` for `k`-DNF Resolution

This module formalizes the strict infinite exponential separation between consecutive levels
`Res(k)` and `Res(k + 1)` of Krajíček's `k`-DNF resolution hierarchy [Krajicek2001], building on
Segerlind, Buss, and Impagliazzo's covering-number switching-lemma framework and decision-tree
bottleneck [SegerlindBussImpagliazzo2004], Esteban, Galesi, and Messner's `Res(k)` framework
[EstebanGalesiMessner2004], and the Bonet–Galesi / Stålmarck `3`-CNF extended ordering principle
`EGT_n` (`Cslib.Logic.PL.CNF.orderingExt`) [Stalmarck1996] [BonetGalesi2001] [AtseriasDalmau2008]:

1. **`(k + 1)`-ary XOR gadget substitution (`xorLiftCNF`):**
   Given a CNF formula `φ` over `V`, `xorLiftCNF k φ` over `V × Fin (k + 1)` replaces every
   variable `v : V` by the parity `vecXor (fun r => σ (v, r))` of `k + 1` fresh variables. Every
   `w`-clause expands into `(2 ^ k) ^ w` clauses of length at most `w * (k + 1)`, preserving
   unsatisfiability (`not_satisfiable_xorLiftCNF`).
2. **Polynomial-size `Res(k + 1)` simulation (`refutableInSize_xorLiftCNF_of_res1`):**
   Every `Res(1)` (canonical resolution) refutation of a `w`-CNF `φ` of size `s` lifts to a
   `Res(k + 1)` refutation of `xorLiftCNF k φ` of size at most `resKLiftFactor k w * s`. Each
   clause `c` is translated to the `(k + 1)`-DNF `xorClauseDNF k c` replacing each literal by the
   `2 ^ k` parity-consistent `(k + 1)`-terms, derived from the CNF axioms via a `2 ^ (k + 1)`
   prefix-tree of `taut`, `andIntro`, `weaken`, and `cut`; each resolution cut on `v` is simulated
   in `3 * 2 ^ k + 3` steps by cutting each odd-parity `(k + 1)`-term against a subterm weakening
   of the even-parity terms. Instantiated on `EGT_n`, this gives an `O_k(n³)` `Res(k + 1)`
   refutation (`refutableInSize_resKHierarchyCNF`).
3. **Block-projecting random restrictions and deterministic width preservation:**
   Over the product space `ω : V → BlockSample k` (`Fin (k + 1) × (Fin (k + 1) → Bool)`),
   `blockRestrict ω` leaves one random coordinate `(ω v).1` free in each block `v : V` and fixes
   the remaining `k` coordinates to uniform independent random bits. For *every* outcome `ω`,
   `(xorLiftCNF k φ).restrictBy (blockRestrict ω)` is a literal-renaming / polarity-flipping image
   of `φ`, deterministically preserving clause width (`width_le_of_mem_restrictBy_xorLiftCNF`) and
   any Atserias–Dalmau `W`-pebble `DuplicatorStrategy` (`liftDuplicatorStrategy`).
4. **Block-projecting covering-number switching lemma (`blockSwitching_prob_le`):**
   Every consistent `j`-term with `j ≤ k` leaves at least one coordinate free in every block it
   touches, so it is satisfied by `blockRestrict ω` with probability at least
   `(1 / (2 * (k + 1))) ^ j` (constant in `n`, failing precisely at `j = k + 1`). By induction on
   `j ≤ k` via the greedy block-disjoint packing vs. block-cover dichotomy, every `k`-DNF `F`
   collapses under `blockRestrict ω` to a decision tree of depth at most
   `xorHeight k k b ≤ b * xorHeightConst k` except on a fraction at most `(1 / 2) ^ b` of
   outcomes.
5. **Strict infinite exponential hierarchy `Res(k) ⊊ Res(k + 1)`:**
   Combining `blockSwitching_prob_le` with `ResK.exists_refutableInWidth_restrictBy_of_decisionTree`
   and `CNF.orderingExtStrategy n` yields the explicit `(3 * (k + 1))`-CNF family
   `resKHierarchyCNF k n := xorLiftCNF k (CNF.orderingExt n)` on `≤ 2 * (k + 1) * n ^ 2` variables
   with `O_k(n³)` clauses that admits `O_k(n³)` DAG-like `Res(k + 1)` refutations while every
   DAG-like `Res(k)` refutation requires size at least
   `2 ^ ((n / 2 - 1) / (3 * xorHeightConst k))` (`resK_strict_hierarchy_exponential`,
   `resK_strict_hierarchy_superpolynomial`, `resolution_vs_res2_exponential_separation`). The
   genuine non-vacuous hierarchy starts at `k ≥ 1`: at the degenerate `k = 0` level, `Res(0)`
   cannot refute any CNF without the empty clause, so the `k = 0` lower-bound conjunct is vacuous.

## Main definitions

* `Cslib.Logic.PL.ResKHierarchy.vecXor`, `Cslib.Logic.PL.ResKHierarchy.otherXor`: parity of a
  `(k + 1)`-bit vector and parity excluding one coordinate.
* `Cslib.Logic.PL.ResKHierarchy.xorLiftClause`, `Cslib.Logic.PL.ResKHierarchy.xorLiftCNF`:
  `(k + 1)`-ary XOR gadget substitution on clauses and CNFs.
* `Cslib.Logic.PL.ResKHierarchy.xorLitDNF`, `Cslib.Logic.PL.ResKHierarchy.xorClauseDNF`:
  `(k + 1)`-DNF translation of literals and clauses for `Res(k + 1)` simulation.
* `Cslib.Logic.PL.ResKHierarchy.BlockSample`, `Cslib.Logic.PL.ResKHierarchy.blockRestrict`,
  `Cslib.Logic.PL.ResKHierarchy.blockProb`: block-projecting random restriction space.
* `Cslib.Logic.PL.ResKHierarchy.xorCover`, `Cslib.Logic.PL.ResKHierarchy.xorHeight`,
  `Cslib.Logic.PL.ResKHierarchy.xorHeightConst`: cover and depth bounds in the block-projecting
  switching lemma.
* `Cslib.Logic.PL.ResKHierarchy.resKHierarchyCNF`: the explicit separating `(3 * (k + 1))`-CNF
  family `xorLiftCNF k (CNF.orderingExt n)`.

## Main results

* `Cslib.Logic.PL.ResKHierarchy.refutableInSize_xorLiftCNF_of_res1`: linear-factor `Res(k + 1)`
  simulation of canonical resolution refutations on `xorLiftCNF k φ`.
* `Cslib.Logic.PL.ResKHierarchy.liftDuplicatorStrategy`: deterministic
  `DuplicatorStrategy` preservation under every block-projecting restriction.
* `Cslib.Logic.PL.ResKHierarchy.blockSwitching_prob_le`: block-projecting covering-number
  switching lemma for `j`-DNFs (`j ≤ k`).
* `Cslib.Logic.PL.ResKHierarchy.resK_size_lower_bound_xorLiftCNF`: parametric `2 ^ b` DAG-like
  `Res(k)` size lower bound from a `W`-pebble `DuplicatorStrategy`.
* `Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_exponential`: for every `k : ℕ` and `n ≥ 8`,
  `O_k(n³)` `Res(k + 1)` refutation vs. `2 ^ Ω_k(n)` DAG-like `Res(k)` lower bound on
  `resKHierarchyCNF k n`.
* `Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_superpolynomial`: strict infinite separation
  `Res(k) ⊊ Res(k + 1)` against every polynomial degree `d`.
* `Cslib.Logic.PL.ResKHierarchy.resolution_vs_res2_exponential_separation`: explicit `k = 1`
  exponential separation between canonical Resolution and `Res(2)`.

## References

* [J. Krajíček, *On the weak pigeonhole principle*][Krajicek2001]
* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*][SegerlindBussImpagliazzo2004]
* [J. L. Esteban, N. Galesi, J. Messner, *On the complexity of resolution with bounded
  conjunctions*][EstebanGalesiMessner2004]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
-/

public section

namespace Cslib.Logic.PL

namespace ResKHierarchy

open Cslib.BitString Finset

/-! ### Section 1: `(k + 1)`-ary XOR gadget and `xorLiftCNF` -/

/-- Parity (XOR) of a `(k + 1)`-bit vector: `true` iff an odd number of coordinates are `true`. -/
@[expose] def vecXor {k : ℕ} (a : Fin (k + 1) → Bool) : Bool :=
  ((Finset.univ : Finset (Fin (k + 1))).filter fun r => a r = true).card % 2 == 1

/-- Parity (XOR) of all coordinates of `a` other than `r₀`. -/
@[expose] def otherXor {k : ℕ} (r₀ : Fin (k + 1)) (a : Fin (k + 1) → Bool) : Bool :=
  ((Finset.univ.erase r₀ : Finset (Fin (k + 1))).filter fun r => a r = true).card % 2 == 1

/-- Splitting `vecXor a` at any coordinate `r₀`. -/
theorem vecXor_eq_xor_otherXor {k : ℕ} (r₀ : Fin (k + 1)) (a : Fin (k + 1) → Bool) :
    vecXor a = xor (a r₀) (otherXor r₀ a) := by
  unfold vecXor otherXor
  have hins : (Finset.univ : Finset (Fin (k + 1))).filter (fun r => a r = true) =
      (insert r₀ (Finset.univ.erase r₀)).filter (fun r => a r = true) := by
    rw [Finset.insert_erase (Finset.mem_univ r₀)]
  rw [hins, Finset.filter_insert]
  have hnot : r₀ ∉ (Finset.univ.erase r₀).filter (fun r => a r = true) := fun h =>
    (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl
  set m := ((Finset.univ.erase r₀).filter fun r => a r = true).card
  cases ha : a r₀
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rfl
  · simp only [↓reduceIte, Finset.card_insert_of_notMem hnot, Bool.true_xor]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have h1' : (m + 1) % 2 = 1 := by omega
      change ((m + 1) % 2 == 1) = !(m % 2 == 1)
      rw [h0, h1']; rfl
    · have h0' : (m + 1) % 2 = 0 := by omega
      change ((m + 1) % 2 == 1) = !(m % 2 == 1)
      rw [h0', h1]; rfl

/-- `otherXor r₀ a` depends only on coordinates `r ≠ r₀`. -/
theorem otherXor_congr {k : ℕ} {r₀ : Fin (k + 1)} {a b : Fin (k + 1) → Bool}
    (h : ∀ r, r ≠ r₀ → a r = b r) : otherXor r₀ a = otherXor r₀ b := by
  unfold otherXor
  have hfilt : ((Finset.univ.erase r₀ : Finset (Fin (k + 1))).filter fun r => a r = true) =
      ((Finset.univ.erase r₀ : Finset (Fin (k + 1))).filter fun r => b r = true) := by
    refine Finset.filter_congr fun r hr => ?_
    rw [h r (Finset.ne_of_mem_erase hr)]
  rw [hfilt]

/-- Computable enumeration of all Boolean vectors `Fin m → Bool`. -/
@[expose] def allVecs : ∀ m : ℕ, List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allVecs m).map (fun v => Fin.cons false v) ++
      (allVecs m).map (fun v => Fin.cons true v)

private theorem length_allVecs : ∀ m : ℕ, (allVecs m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [allVecs, List.length_append, List.length_map, length_allVecs m, pow_succ']
    ring

private theorem mem_allVecs : ∀ {m : ℕ} (v : Fin m → Bool), v ∈ allVecs m
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    simp [allVecs, hv]
  | m + 1, v => by
    have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hv, allVecs, List.mem_append, List.mem_map, List.mem_map]
    cases v 0
    · exact Or.inl ⟨fun i => v i.succ, mem_allVecs _, rfl⟩
    · exact Or.inr ⟨fun i => v i.succ, mem_allVecs _, rfl⟩

private theorem nodup_allVecs : ∀ m : ℕ, (allVecs m).Nodup
  | 0 => List.nodup_singleton _
  | m + 1 => by
    rw [allVecs, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (nodup_allVecs m).map fun u v h => by
        funext i
        have := congrFun h i.succ
        simpa using this
    · exact (nodup_allVecs m).map fun u v h => by
        funext i
        have := congrFun h i.succ
        simpa using this
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨v, -, rfl⟩ := hy
      have := congrFun hxy 0
      simp at this

/-- All `(k + 1)`-bit vectors with parity `b`. -/
@[expose] def xorVecs (k : ℕ) (b : Bool) : List (Fin (k + 1) → Bool) :=
  (allVecs (k + 1)).filter fun a => vecXor a == b

theorem mem_xorVecs {k : ℕ} {b : Bool} {a : Fin (k + 1) → Bool} :
    a ∈ xorVecs k b ↔ vecXor a = b := by
  simp [xorVecs, mem_allVecs]

theorem nodup_xorVecs (k : ℕ) (b : Bool) : (xorVecs k b).Nodup :=
  (nodup_allVecs (k + 1)).filter _

theorem length_xorVecs (k : ℕ) (b : Bool) : (xorVecs k b).length = 2 ^ k := by
  have hcard_eq : ∀ c : Bool,
      (xorVecs k c).length =
        (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = c).card := by
    intro c
    rw [← List.toFinset_card_of_nodup (nodup_xorVecs k c)]
    congr 1
    ext a
    simp [mem_xorVecs]
  have hflip : ∀ a : Fin (k + 1) → Bool,
      vecXor (Function.update a 0 (!a 0)) = !vecXor a := by
    intro a
    have h0 := vecXor_eq_xor_otherXor (0 : Fin (k + 1)) a
    have h1 := vecXor_eq_xor_otherXor (0 : Fin (k + 1)) (Function.update a 0 (!a 0))
    have hoth : otherXor (0 : Fin (k + 1)) (Function.update a 0 (!a 0)) =
        otherXor (0 : Fin (k + 1)) a :=
      otherXor_congr fun r hr => Function.update_of_ne hr _ _
    rw [h0, h1, hoth, Function.update_self]
    cases a 0 <;> cases otherXor (0 : Fin (k + 1)) a <;> rfl
  have hbij :
      (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = true).card =
        (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = false).card := by
    refine Finset.card_bij (fun a _ => Function.update a 0 (!a 0)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hflip, ha]; rfl
    · intro a₁ _ a₂ _ heq
      funext r
      by_cases hr : r = 0
      · subst hr
        have h0 := congrFun heq 0
        simp only [Function.update_self, Bool.not_inj_iff] at h0
        exact h0
      · have h1 := congrFun heq r
        simpa [Function.update_of_ne hr] using h1
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨Function.update a 0 (!a 0), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hflip, ha]; rfl
      · funext r
        by_cases hr : r = 0
        · subst hr; simp
        · simp [Function.update_of_ne hr]
  have hsum :
      (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = true).card +
        (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = false).card =
        2 ^ (k + 1) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = true)
        (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = false) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    have hunion :
        (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = true) ∪
          (Finset.univ.filter fun a : Fin (k + 1) → Bool => vecXor a = false) =
          Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases vecXor a <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [hcard_eq b]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  cases b <;> omega

/-- The clause forbidding block `v` from taking bit-pattern `a`: false iff `∀ r, σ (v, r) = a r`. -/
@[expose] def forbidBlock {V : Type*} {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) :
    Clause (V × Fin (k + 1)) :=
  (List.finRange (k + 1)).map fun r => ((v, r), !a r)

/-- The `(k + 1)`-term asserting that block `v` takes bit-pattern `a`. -/
@[expose] def termOfVec {V : Type*} {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) :
    Term (V × Fin (k + 1)) :=
  (List.finRange (k + 1)).map fun r => ((v, r), a r)

private theorem length_forbidBlock {V : Type*} {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) :
    (forbidBlock v a).length = k + 1 := by
  simp [forbidBlock]

private theorem length_termOfVec {V : Type*} {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) :
    (termOfVec v a).length = k + 1 := by
  simp [termOfVec]

private theorem eval_forbidBlock_eq_false_iff {V : Type*} {k : ℕ} (σ : V × Fin (k + 1) → Bool)
    (v : V) (a : Fin (k + 1) → Bool) :
    (forbidBlock v a).eval σ = false ↔ ∀ r, σ (v, r) = a r := by
  simp only [forbidBlock, Clause.eval, List.any_map, List.any_eq_false, List.mem_finRange,
    true_implies, Function.comp_apply, Literal.eval]
  constructor
  · intro h r
    have hr := h r
    cases h1 : σ (v, r) <;> cases h2 : a r <;> simp_all
  · intro h r
    rw [h r]
    cases a r <;> simp

/-- `(k + 1)`-ary XOR lift of a single clause `c` to a CNF over `V × Fin (k + 1)`. -/
@[expose] def xorLiftClause {V : Type*} (k : ℕ) : Clause V → CNF (V × Fin (k + 1))
  | [] => [[]]
  | (v, pol) :: rest =>
    (xorVecs k (!pol)).flatMap fun a =>
      (xorLiftClause k rest).map fun d => forbidBlock v a ++ d

/-- `(k + 1)`-ary XOR lift of a CNF formula `φ` over `V` to `V × Fin (k + 1)`. -/
@[expose] def xorLiftCNF {V : Type*} (k : ℕ) (φ : CNF V) : CNF (V × Fin (k + 1)) :=
  φ.flatMap (xorLiftClause k)

/-- The induced assignment on `V` obtained by taking block parities of `σ : V × Fin (k + 1) → Bool`.
-/
@[expose] def parityAssign {V : Type*} {k : ℕ} (σ : V × Fin (k + 1) → Bool) : V → Bool :=
  fun v => vecXor fun r => σ (v, r)

theorem eval_xorLiftClause {V : Type*} (k : ℕ) (σ : V × Fin (k + 1) → Bool) :
    ∀ c : Clause V, (xorLiftClause k c).eval σ = c.eval (parityAssign σ)
  | [] => rfl
  | (v, pol) :: rest => by
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
    simp only [xorLiftClause, List.mem_flatMap, List.mem_map, mem_xorVecs, Clause.eval_cons,
      Bool.or_eq_true, Literal.eval, parityAssign, beq_iff_eq]
    constructor
    · intro h
      by_cases hv : vecXor (fun r => σ (v, r)) = pol
      · exact Or.inl hv
      · right
        rw [← eval_xorLiftClause k σ rest, CNF.eval_eq_true_iff]
        intro d hd
        have hfv : vecXor (fun r => σ (v, r)) = !pol := by
          cases h1 : vecXor (fun r => σ (v, r)) <;> cases pol <;> simp_all
        have hcd := h (forbidBlock v (fun r => σ (v, r)) ++ d)
          ⟨fun r => σ (v, r), hfv, d, hd, rfl⟩
        simp only [Clause.eval, List.any_append] at hcd
        change ((forbidBlock v fun r => σ (v, r)).eval σ || d.eval σ) = true at hcd
        rw [(eval_forbidBlock_eq_false_iff σ v _).2 (fun _ => rfl), Bool.false_or] at hcd
        exact hcd
    · rintro (hv | hrest) _ ⟨a, ha, d, hd, rfl⟩
      · simp only [Clause.eval, List.any_append, Bool.or_eq_true]
        left
        by_contra hfb
        have hfb' : (forbidBlock v a).eval σ = false := Bool.eq_false_iff.2 hfb
        have heq : (fun r => σ (v, r)) = a := funext ((eval_forbidBlock_eq_false_iff σ v a).1 hfb')
        rw [heq, ha] at hv
        cases pol <;> simp at hv
      · rw [← eval_xorLiftClause k σ rest, CNF.eval_eq_true_iff] at hrest
        simp only [Clause.eval, List.any_append, Bool.or_eq_true]
        exact Or.inr (hrest d hd)

theorem eval_xorLiftCNF {V : Type*} (k : ℕ) (σ : V × Fin (k + 1) → Bool) (φ : CNF V) :
    (xorLiftCNF k φ).eval σ = φ.eval (parityAssign σ) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [xorLiftCNF, List.mem_flatMap]
  constructor
  · intro h c hc
    rw [← eval_xorLiftClause k σ c, CNF.eval_eq_true_iff]
    exact fun d hd => h d ⟨c, hc, hd⟩
  · rintro h d ⟨c, hc, hd⟩
    have hc' := h c hc
    rw [← eval_xorLiftClause k σ c, CNF.eval_eq_true_iff] at hc'
    exact hc' d hd

/-- `(k + 1)`-ary XOR lifting preserves unsatisfiability. -/
theorem not_satisfiable_xorLiftCNF {V : Type*} (k : ℕ) {φ : CNF V} (h : ¬ φ.Satisfiable) :
    ¬ (xorLiftCNF k φ).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [eval_xorLiftCNF] at hσ
  exact h ⟨parityAssign σ, hσ⟩

private theorem length_of_mem_xorLiftClause {V : Type*} (k : ℕ) :
    ∀ {c : Clause V} {d : Clause (V × Fin (k + 1))},
      d ∈ xorLiftClause k c → d.length = c.length * (k + 1)
  | [], d, hd => by
    simp only [xorLiftClause, List.mem_singleton] at hd
    subst hd; simp
  | (v, pol) :: rest, d, hd => by
    simp only [xorLiftClause, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨a, -, d', hd', rfl⟩ := hd
    rw [List.length_append, length_forbidBlock, length_of_mem_xorLiftClause k hd', List.length_cons]
    ring

private theorem length_xorLiftClause {V : Type*} (k : ℕ) :
    ∀ c : Clause V, (xorLiftClause k c).length = (2 ^ k) ^ c.length
  | [] => rfl
  | (v, pol) :: rest => by
    simp only [xorLiftClause, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_xorVecs, length_xorLiftClause k rest,
      List.length_cons, pow_succ']

private theorem length_le_of_mem_xorLiftCNF {V : Type*} {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) {d : Clause (V × Fin (k + 1))} (hd : d ∈ xorLiftCNF k φ) :
    d.length ≤ w * (k + 1) := by
  simp only [xorLiftCNF, List.mem_flatMap] at hd
  obtain ⟨c, hc, hd'⟩ := hd
  rw [length_of_mem_xorLiftClause k hd']
  exact Nat.mul_le_mul_right (k + 1) (hw c hc)

theorem width_le_of_mem_xorLiftCNF {V : Type*} [DecidableEq V] {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) {d : Clause (V × Fin (k + 1))} (hd : d ∈ xorLiftCNF k φ) :
    d.width ≤ w * (k + 1) :=
  (List.toFinset_card_le d).trans (length_le_of_mem_xorLiftCNF hw hd)

theorem length_xorLiftCNF_le {V : Type*} {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) :
    (xorLiftCNF k φ).length ≤ 2 ^ (w * k) * φ.length := by
  induction φ with
  | nil => simp [xorLiftCNF]
  | cons c rest ih =>
    simp only [xorLiftCNF, List.flatMap_cons, List.length_append, List.length_cons]
    have hc : (xorLiftClause k c).length ≤ 2 ^ (w * k) := by
      rw [length_xorLiftClause, ← pow_mul, mul_comm k c.length]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (hw c List.mem_cons_self))
    have hrest := ih fun c' hc' => hw c' (List.mem_cons_of_mem c hc')
    calc (xorLiftClause k c).length + (xorLiftCNF k rest).length
        ≤ 2 ^ (w * k) + 2 ^ (w * k) * rest.length := Nat.add_le_add hc hrest
      _ = 2 ^ (w * k) * (rest.length + 1) := by ring

/-! ### Section 2: Polynomial-size `Res(k + 1)` simulation of `Res(1)` on `xorLiftCNF k φ` -/

/-- The `(k + 1)`-DNF representing literal `(v, pol)` under `(k + 1)`-ary XOR substitution: the
disjunction of all `2 ^ k` parity-consistent `(k + 1)`-terms on block `v`. -/
@[expose] def xorLitDNF {V : Type*} (k : ℕ) (l : Literal V) : DNF (V × Fin (k + 1)) :=
  (xorVecs k l.2).map (termOfVec l.1)

/-- The `(k + 1)`-DNF translating a clause `c : Clause V` under `(k + 1)`-ary XOR substitution. -/
@[expose] def xorClauseDNF {V : Type*} (k : ℕ) (c : Clause V) : DNF (V × Fin (k + 1)) :=
  c.flatMap (xorLitDNF k)

@[simp] private theorem xorClauseDNF_nil {V : Type*} (k : ℕ) :
    xorClauseDNF k ([] : Clause V) = [] := rfl

private theorem termWidth_xorLitDNF_le {V : Type*} [DecidableEq V] (k : ℕ) (l : Literal V) :
    DNF.termWidth (xorLitDNF k l) ≤ k + 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  simp only [xorLitDNF, List.mem_map] at ht
  obtain ⟨a, -, rfl⟩ := ht
  exact (List.toFinset_card_le _).trans (length_termOfVec l.1 a).le

private theorem termWidth_xorClauseDNF_le {V : Type*} [DecidableEq V] (k : ℕ) (c : Clause V) :
    DNF.termWidth (xorClauseDNF k c) ≤ k + 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  simp only [xorClauseDNF, List.mem_flatMap] at ht
  obtain ⟨l, -, htl⟩ := ht
  exact (DNF.termWidth_le_iff.1 (termWidth_xorLitDNF_le k l)) t htl

section ResKUpper

variable {V : Type*} [DecidableEq V]

private theorem termWidth_map_singleton_le_succ (k : ℕ) (c : Clause (V × Fin (k + 1))) :
    DNF.termWidth (c.map fun l => [l]) ≤ k + 1 :=
  (DNF.termWidth_map_singleton_le c).trans (Nat.le_add_left 1 k)

private def prefixTerm {k : ℕ} (v : V) (i : ℕ) (hi : i ≤ k + 1) (p : Fin i → Bool) :
    Term (V × Fin (k + 1)) :=
  (List.finRange i).map fun r => ((v, r.castLE hi), p r)

private def prefixNegDNF {k : ℕ} (v : V) (i : ℕ) (hi : i ≤ k + 1) (p : Fin i → Bool) :
    DNF (V × Fin (k + 1)) :=
  (List.finRange i).map fun r => [((v, r.castLE hi), !p r)]

private theorem termWidth_prefixNegDNF_le {k : ℕ} (v : V) (i : ℕ) (hi : i ≤ k + 1)
    (p : Fin i → Bool) : DNF.termWidth (prefixNegDNF v i hi p) ≤ k + 1 := by
  rw [DNF.termWidth_le_iff]
  intro t ht
  simp only [prefixNegDNF, List.mem_map] at ht
  obtain ⟨r, -, rfl⟩ := ht
  simp

private theorem toFinset_card_prefixTerm_le {k : ℕ} (v : V) (i : ℕ) (hi : i ≤ k + 1)
    (p : Fin i → Bool) : (prefixTerm v i hi p).toFinset.card ≤ i := by
  calc (prefixTerm v i hi p).toFinset.card
      ≤ (prefixTerm v i hi p).length := List.toFinset_card_le _
    _ = i := by simp [prefixTerm]

/-- Derive `prefixTerm v i hi p :: prefixNegDNF v i hi p` in `Res(k + 1)` in at most `4 * i` lines
for `1 ≤ i ≤ k + 1`. -/
private theorem derive_prefixTerm {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V) :
    ∀ (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ k + 1) (p : Fin i → Bool)
      {ls : List (DNF (V × Fin (k + 1)))},
      ResK.IsProof (k + 1) φ ls →
      ∃ ls', ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
        ls'.length ≤ ls.length + 4 * i ∧
        (prefixTerm v i hi p :: prefixNegDNF v i hi p) ∈ ls'
  | 0, hi1, _, _, _, _ => by omega
  | 1, _, hi, p, ls, hpf => by
    let r0 : Fin (k + 1) := ⟨0, hi⟩
    let ls1 := [[((v, r0), true)], [((v, r0), false)]] :: ls
    have hpf1 : ResK.IsProof (k + 1) φ ls1 := hpf.taut (v, r0) (Nat.succ_pos k)
    let target := prefixTerm v 1 hi p :: prefixNegDNF v 1 hi p
    have htarget_w : DNF.termWidth target ≤ k + 1 := by
      rw [DNF.termWidth_cons, max_le_iff]
      exact ⟨(toFinset_card_prefixTerm_le v 1 hi p).trans hi,
        termWidth_prefixNegDNF_le v 1 hi p⟩
    have hsub : ∀ t ∈ [[((v, r0), true)], [((v, r0), false)]],
        ∃ t' ∈ target, ∀ l ∈ t', l ∈ t := by
      intro t ht
      have hp0 : prefixTerm v 1 hi p = [((v, r0), p 0)] := by
        simp [prefixTerm, r0, List.finRange_succ]
      have hn0 : prefixNegDNF v 1 hi p = [[((v, r0), !p 0)]] := by
        simp [prefixNegDNF, r0, List.finRange_succ]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · cases h : p 0
        · refine ⟨[((v, r0), !p 0)], ?_, fun l hl => by simpa [h] using hl⟩
          simp [target, hn0]
        · refine ⟨[((v, r0), p 0)], ?_, fun l hl => by simpa [h] using hl⟩
          simp [target, hp0]
      · cases h : p 0
        · refine ⟨[((v, r0), p 0)], ?_, fun l hl => by simpa [h] using hl⟩
          simp [target, hp0]
        · refine ⟨[((v, r0), !p 0)], ?_, fun l hl => by simpa [h] using hl⟩
          simp [target, hn0]
    refine ⟨target :: ls1, hpf1.weaken List.mem_cons_self hsub htarget_w,
      fun F hF => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hF), ?_, List.mem_cons_self⟩
    simp [ls1]
  | i + 2, _, hi, p, ls, hpf => by
    let p' : Fin (i + 1) → Bool := fun r => p r.castSucc
    have hi' : i + 1 ≤ k + 1 := by omega
    obtain ⟨ls1, hpf1, hsub1, hlen1, hmem1⟩ :=
      derive_prefixTerm v (i + 1) (Nat.succ_pos i) hi' p' hpf
    let rlast : Fin (k + 1) := ⟨i + 1, by omega⟩
    let b : Bool := p (Fin.last (i + 1))
    let ls2 := [[((v, rlast), true)], [((v, rlast), false)]] :: ls1
    have hpf2 : ResK.IsProof (k + 1) φ ls2 := hpf1.taut (v, rlast) (Nat.succ_pos k)
    let tautOrd : DNF (V × Fin (k + 1)) := [[((v, rlast), b)], [((v, rlast), !b)]]
    have htaut_w : DNF.termWidth tautOrd ≤ k + 1 := by
      simp [tautOrd]
    have hsub_taut : ∀ t ∈ [[((v, rlast), true)], [((v, rlast), false)]],
        ∃ t' ∈ tautOrd, ∀ l ∈ t', l ∈ t := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases hb : b
      · exact ⟨[((v, rlast), !b)], by simp [tautOrd], fun l hl => by simpa [hb] using hl⟩
      · exact ⟨[((v, rlast), b)], by simp [tautOrd], fun l hl => by simpa [hb] using hl⟩
      · exact ⟨[((v, rlast), b)], by simp [tautOrd], fun l hl => by simpa [hb] using hl⟩
      · exact ⟨[((v, rlast), !b)], by simp [tautOrd], fun l hl => by simpa [hb] using hl⟩
    let ls3 := tautOrd :: ls2
    have hpf3 : ResK.IsProof (k + 1) φ ls3 := hpf2.weaken List.mem_cons_self hsub_taut htaut_w
    have hlen_and :
        (prefixTerm v (i + 1) hi' p' ++ [((v, rlast), b)]).toFinset.card ≤ k + 1 := by
      calc (prefixTerm v (i + 1) hi' p' ++ [((v, rlast), b)]).toFinset.card
          ≤ (prefixTerm v (i + 1) hi' p' ++ [((v, rlast), b)]).length :=
            List.toFinset_card_le _
        _ = (i + 1) + 1 := by simp [prefixTerm]
        _ ≤ k + 1 := hi
    let combined : DNF (V × Fin (k + 1)) :=
      (prefixTerm v (i + 1) hi' p' ++ [((v, rlast), b)]) ::
        (prefixNegDNF v (i + 1) hi' p' ++ [[((v, rlast), !b)]])
    let ls4 := combined :: ls3
    have hmem1_3 : (prefixTerm v (i + 1) hi' p' :: prefixNegDNF v (i + 1) hi' p') ∈ ls3 :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem1)
    have hpf4 : ResK.IsProof (k + 1) φ ls4 :=
      hpf3.andIntro hmem1_3 List.mem_cons_self hlen_and
    let target := prefixTerm v (i + 2) hi p :: prefixNegDNF v (i + 2) hi p
    have htarget_w : DNF.termWidth target ≤ k + 1 := by
      rw [DNF.termWidth_cons, max_le_iff]
      exact ⟨(toFinset_card_prefixTerm_le v (i + 2) hi p).trans hi,
        termWidth_prefixNegDNF_le v (i + 2) hi p⟩
    have hsub_fin : ∀ t ∈ combined, ∃ t' ∈ target, ∀ l ∈ t', l ∈ t := by
      intro t ht
      simp only [combined, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | hneg | rfl
      · refine ⟨prefixTerm v (i + 2) hi p, List.mem_cons_self, fun l hl => ?_⟩
        simp only [prefixTerm, List.mem_map, List.mem_finRange, true_and] at hl
        obtain ⟨r, rfl⟩ := hl
        simp only [List.mem_append, prefixTerm, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton]
        refine Fin.lastCases ?_ ?_ r
        · exact Or.inr rfl
        · intro r'
          exact Or.inl ⟨r', rfl⟩
      · simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and] at hneg
        obtain ⟨r', rfl⟩ := hneg
        refine ⟨[((v, (r'.castSucc).castLE hi), !p r'.castSucc)], ?_, fun _ h => h⟩
        apply List.mem_cons_of_mem
        simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and]
        exact ⟨r'.castSucc, rfl⟩
      · refine ⟨[((v, rlast), !b)], ?_, fun _ h => h⟩
        apply List.mem_cons_of_mem
        simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and]
        exact ⟨Fin.last (i + 1), rfl⟩
    refine ⟨target :: ls4, hpf4.weaken List.mem_cons_self hsub_fin htarget_w,
      fun F hF => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub1 F hF)))), ?_, List.mem_cons_self⟩
    simp only [ls4, ls3, ls2, List.length_cons]
    omega

/-- Given `((forbidBlock v a).map ([·])) ++ R` already in `ls` for every falsifying vector
`a ∈ xorVecs k (!pol)`, derive `prefixNegDNF ... ++ (xorLitDNF k (v, pol) ++ R)` in `Res(k + 1)`
via a depth-`d` prefix cut tree in at most `(4 * k + 13) * 2 ^ d - 4` lines. -/
private theorem derive_xorLitDNF_tree {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V) (pol : Bool)
    (R : DNF (V × Fin (k + 1))) (hRw : DNF.termWidth R ≤ k + 1) :
    ∀ (d : ℕ) (hd : d ≤ k + 1) (p : Fin (k + 1 - d) → Bool)
      {ls : List (DNF (V × Fin (k + 1)))},
      ResK.IsProof (k + 1) φ ls →
      (∀ a : Fin (k + 1) → Bool, vecXor a = !pol →
        ((forbidBlock v a).map (fun l => [l]) ++ R) ∈ ls) →
      ∃ ls', ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
        ls'.length + 4 ≤ ls.length + (4 * k + 13) * 2 ^ d ∧
        (prefixNegDNF v (k + 1 - d) (by omega) p ++ (xorLitDNF k (v, pol) ++ R)) ∈ ls'
  | 0, _, p, ls, hpf, hax => by
    have heq : k + 1 - 0 = k + 1 := Nat.sub_zero _
    let a : Fin (k + 1) → Bool := fun r => p (r.cast heq.symm)
    let target := prefixNegDNF v (k + 1 - 0) (by omega) p ++ (xorLitDNF k (v, pol) ++ R)
    have htarget_w : DNF.termWidth target ≤ k + 1 := by
      rw [DNF.termWidth_append, DNF.termWidth_append, max_le_iff, max_le_iff]
      exact ⟨termWidth_prefixNegDNF_le v _ _ p, termWidth_xorLitDNF_le k (v, pol), hRw⟩
    by_cases hv : vecXor a = pol
    · obtain ⟨ls1, hpf1, hsub1, hlen1, hmem1⟩ :=
        derive_prefixTerm v (k + 1) (Nat.succ_pos k) le_rfl a hpf
      have hsub : ∀ t ∈ (prefixTerm v (k + 1) le_rfl a :: prefixNegDNF v (k + 1) le_rfl a),
          ∃ t' ∈ target, ∀ l ∈ t', l ∈ t := by
        intro t ht
        rcases List.mem_cons.1 ht with rfl | hneg
        · refine ⟨termOfVec v a, ?_, fun l hl => ?_⟩
          · apply List.mem_append_right
            apply List.mem_append_left
            exact List.mem_map.2 ⟨a, mem_xorVecs.2 hv, rfl⟩
          · simpa [termOfVec, prefixTerm] using hl
        · simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and] at hneg
          obtain ⟨r, rfl⟩ := hneg
          refine ⟨[((v, r), !a r)], ?_, fun _ h => h⟩
          apply List.mem_append_left
          simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and]
          exact ⟨r.cast heq.symm, rfl⟩
      refine ⟨target :: ls1, hpf1.weaken hmem1 hsub htarget_w,
        fun F hF => List.mem_cons_of_mem _ (hsub1 F hF), ?_, List.mem_cons_self⟩
      simp only [List.length_cons, pow_zero, mul_one]
      omega
    · have hfv : vecXor a = !pol := by
        cases h1 : vecXor a <;> cases pol <;> simp_all
      have hmem_ax := hax a hfv
      have hsub : ∀ t ∈ ((forbidBlock v a).map (fun l => [l]) ++ R),
          ∃ t' ∈ target, ∀ l ∈ t', l ∈ t := by
        intro t ht
        rcases List.mem_append.1 ht with hfb | hR
        · simp only [forbidBlock, List.map_map, List.mem_map, List.mem_finRange, true_and,
            Function.comp_apply] at hfb
          obtain ⟨r, rfl⟩ := hfb
          refine ⟨[((v, r), !a r)], ?_, fun _ h => h⟩
          apply List.mem_append_left
          simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and]
          exact ⟨r.cast heq.symm, rfl⟩
        · exact ⟨t, List.mem_append_right _ (List.mem_append_right _ hR), fun _ h => h⟩
      refine ⟨target :: ls, hpf.weaken hmem_ax hsub htarget_w,
        fun F hF => List.mem_cons_of_mem _ hF, ?_, List.mem_cons_self⟩
      simp only [List.length_cons, pow_zero, mul_one]
      omega
  | d + 1, hd, p, ls, hpf, hax => by
    let i := k + 1 - (d + 1)
    let ext (b : Bool) : Fin (k + 1 - d) → Bool := fun r =>
      if hr : r.val < i then p ⟨r.val, hr⟩ else b
    obtain ⟨ls1, hpf1, hsub1, hlen1, hmem0⟩ :=
      derive_xorLitDNF_tree v pol R hRw d (by omega) (ext false) hpf hax
    obtain ⟨ls2, hpf2, hsub2, hlen2, hmem1⟩ :=
      derive_xorLitDNF_tree v pol R hRw d (by omega) (ext true) hpf1
        (fun a ha => hsub1 _ (hax a ha))
    let ri : Fin (k + 1) := ⟨i, by omega⟩
    let rest := prefixNegDNF v i (by omega) p ++ (xorLitDNF k (v, pol) ++ R)
    have hrest_w : DNF.termWidth rest ≤ k + 1 := by
      rw [DNF.termWidth_append, DNF.termWidth_append, max_le_iff, max_le_iff]
      exact ⟨termWidth_prefixNegDNF_le v i (by omega) p, termWidth_xorLitDNF_le k (v, pol), hRw⟩
    let L0 : DNF (V × Fin (k + 1)) := [((v, ri), true)] :: rest
    let L1 : DNF (V × Fin (k + 1)) := [((v, ri), false)] :: rest
    have hL0_w : DNF.termWidth L0 ≤ k + 1 := by
      rw [DNF.termWidth_cons, max_le_iff]; exact ⟨by simp, hrest_w⟩
    have hL1_w : DNF.termWidth L1 ≤ k + 1 := by
      rw [DNF.termWidth_cons, max_le_iff]; exact ⟨by simp, hrest_w⟩
    have hsub_ext (b : Bool) :
        ∀ t ∈ (prefixNegDNF v (k + 1 - d) (by omega) (ext b) ++ (xorLitDNF k (v, pol) ++ R)),
          ∃ t' ∈ ([((v, ri), !b)] :: rest), ∀ l ∈ t', l ∈ t := by
      intro t ht
      rcases List.mem_append.1 ht with hneg | htail
      · simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and] at hneg
        obtain ⟨r, rfl⟩ := hneg
        by_cases hlt : r.val < i
        · refine ⟨[((v, r.castLE (by omega)), !ext b r)], ?_, fun _ h => h⟩
          apply List.mem_cons_of_mem
          apply List.mem_append_left
          simp only [prefixNegDNF, List.mem_map, List.mem_finRange, true_and]
          refine ⟨⟨r.val, hlt⟩, ?_⟩
          simp only [ext, hlt, ↓reduceDIte]
          rfl
        · have hreq : r.val = i := by omega
          refine ⟨[((v, ri), !b)], List.mem_cons_self, fun l hl => ?_⟩
          simp only [List.mem_singleton] at hl ⊢
          rw [hl]
          have hrcast : r.castLE (by omega : k + 1 - d ≤ k + 1) = ri := Fin.ext hreq
          have hext : ext b r = b := by simp [ext, hlt]
          simp [hrcast, hext]
      · exact ⟨t, List.mem_cons_of_mem _ (List.mem_append_right _ htail), fun _ h => h⟩
    let ls3 := L0 :: ls2
    have hpf3 : ResK.IsProof (k + 1) φ ls3 :=
      hpf2.weaken (hsub2 _ hmem0) (by simpa [L0] using hsub_ext false) hL0_w
    let ls4 := L1 :: ls3
    have hpf4 : ResK.IsProof (k + 1) φ ls4 :=
      hpf3.weaken (List.mem_cons_of_mem _ hmem1) (by simpa [L1] using hsub_ext true) hL1_w
    let ls5 := (rest ++ rest) :: ls4
    let tSingle : Term (V × Fin (k + 1)) := [((v, ri), true)]
    have hcut_mem : (tSingle.negate.map (fun l => [l]) ++ rest) ∈ ls4 := by
      change L1 ∈ L1 :: ls3
      exact List.mem_cons_self
    have hpf5 : ResK.IsProof (k + 1) φ ls5 :=
      hpf4.cut (List.mem_cons_of_mem _ List.mem_cons_self) hcut_mem
    let ls6 := rest :: ls5
    have hpf6 : ResK.IsProof (k + 1) φ ls6 :=
      hpf5.weaken List.mem_cons_self
        (fun t ht => ⟨t, by rcases List.mem_append.1 ht with h | h <;> exact h, fun _ h => h⟩)
        hrest_w
    refine ⟨ls6, hpf6, fun F hF => ?_, ?_, List.mem_cons_self⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (hsub2 F (hsub1 F hF)))))
    · have hlen6 : ls6.length = ls2.length + 4 := by simp [ls6, ls5, ls4, ls3]
      have hpow : (4 * k + 13) * 2 ^ (d + 1) = (4 * k + 13) * 2 ^ d + (4 * k + 13) * 2 ^ d := by
        rw [pow_succ']; ring
      omega

/-- Upper-bound factor for deriving a single axiom clause `c` of length `≤ w` in `Res(k + 1)`. -/
@[expose] def resKAxiomSteps (k w : ℕ) : ℕ :=
  (4 * k + 15) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w

/-- Upper-bound factor per `Res(1)` step when lifting to `Res(k + 1)` on `xorLiftCNF k φ`. -/
@[expose] def resKLiftFactor (k w : ℕ) : ℕ :=
  resKAxiomSteps k w + 3 * 2 ^ k + 4

/-- Derive `P ++ xorClauseDNF k c` in `Res(k + 1)` with exact geometric bound
`(4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ c.length` (valid for all `k : ℕ`, including `k = 0`).
-/
private theorem derive_xorClauseDNF_geom {k : ℕ} {φ : CNF (V × Fin (k + 1))} :
    ∀ (c : Clause V) (P : DNF (V × Fin (k + 1))),
      DNF.termWidth P ≤ k + 1 →
      ∀ {ls : List (DNF (V × Fin (k + 1)))},
        ResK.IsProof (k + 1) φ ls →
        (∀ d ∈ xorLiftClause k c, (P ++ d.map (fun l => [l])) ∈ ls) →
        ∃ ls', ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
          ls'.length ≤ ls.length + (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ c.length ∧
          (P ++ xorClauseDNF k c) ∈ ls'
  | [], P, _, ls, hpf, hax => by
    refine ⟨ls, hpf, fun _ h => h, Nat.le_add_right _ _, ?_⟩
    simpa [xorClauseDNF] using hax [] (by simp [xorLiftClause])
  | (v, pol) :: rest, P, hPw, ls, hpf, hax => by
    let R := P ++ xorClauseDNF k rest
    have hRw : DNF.termWidth R ≤ k + 1 := by
      rw [DNF.termWidth_append, max_le_iff]
      exact ⟨hPw, termWidth_xorClauseDNF_le k rest⟩
    have hloop : ∀ (as : List (Fin (k + 1) → Bool)),
        (∀ a ∈ as, vecXor a = !pol) →
        ∃ ls', ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
          ls'.length ≤ ls.length +
            as.length * ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length + 1) ∧
          ∀ a ∈ as, ((forbidBlock v a).map (fun l => [l]) ++ R) ∈ ls' := by
      intro as
      induction as with
      | nil =>
        intro _
        exact ⟨ls, hpf, fun _ h => h, by simp, by simp⟩
      | cons a as ih =>
        intro has
        obtain ⟨ls1, hpf1, hsub1, hlen1, hmem_as⟩ :=
          ih fun a' ha' => has a' (List.mem_cons_of_mem a ha')
        have ha : vecXor a = !pol := has a List.mem_cons_self
        let P' := P ++ (forbidBlock v a).map (fun l => [l])
        have hP'w : DNF.termWidth P' ≤ k + 1 := by
          rw [DNF.termWidth_append, max_le_iff]
          exact ⟨hPw, termWidth_map_singleton_le_succ k _⟩
        have hmem_P' : ∀ d ∈ xorLiftClause k rest, (P' ++ d.map (fun l => [l])) ∈ ls1 := by
          intro d hd
          have hd_mem : (forbidBlock v a ++ d) ∈ xorLiftClause k ((v, pol) :: rest) := by
            simp only [xorLiftClause, List.mem_flatMap, List.mem_map, mem_xorVecs]
            exact ⟨a, ha, d, hd, rfl⟩
          have hmem_orig := hsub1 _ (hax _ hd_mem)
          have heq_list : P ++ (forbidBlock v a ++ d).map (fun l => [l]) =
              P' ++ d.map (fun l => [l]) := by
            simp [P', List.map_append, List.append_assoc]
          exact heq_list ▸ hmem_orig
        obtain ⟨ls3, hpf3, hsub3, hlen3, hmem_res⟩ :=
          derive_xorClauseDNF_geom rest P' hP'w hpf1 hmem_P'
        let target_a := (forbidBlock v a).map (fun l => [l]) ++ R
        have htarget_aw : DNF.termWidth target_a ≤ k + 1 := by
          rw [DNF.termWidth_append, max_le_iff]
          exact ⟨termWidth_map_singleton_le_succ k _, hRw⟩
        have hsub_a : ∀ t ∈ (P' ++ xorClauseDNF k rest),
            ∃ t' ∈ target_a, ∀ l ∈ t', l ∈ t := by
          intro t ht
          simp only [P', List.append_assoc, List.mem_append] at ht
          rcases ht with hP | hfb | hrest
          · exact ⟨t, List.mem_append_right _ (List.mem_append_left _ hP), fun _ h => h⟩
          · exact ⟨t, List.mem_append_left _ hfb, fun _ h => h⟩
          · exact ⟨t, List.mem_append_right _ (List.mem_append_right _ hrest), fun _ h => h⟩
        let ls4 := target_a :: ls3
        have hpf4 : ResK.IsProof (k + 1) φ ls4 :=
          hpf3.weaken hmem_res hsub_a htarget_aw
        refine ⟨ls4, hpf4, fun F hF => List.mem_cons_of_mem _ (hsub3 _ (hsub1 _ hF)),
          ?_, fun a' ha' => ?_⟩
        · simp only [ls4, List.length_cons]
          have : (as.length + 1) * ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length + 1) =
              as.length * ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length + 1) +
                ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length + 1) := by ring
          omega
        · rcases List.mem_cons.1 ha' with rfl | ha'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub3 _ (hmem_as a' ha'))
    obtain ⟨ls1, hpf1, hsub1, hlen1, hmem_all⟩ :=
      hloop (xorVecs k (!pol)) (fun a ha => mem_xorVecs.1 ha)
    obtain ⟨ls2, hpf2, hsub2, hlen2, hmem_lit⟩ :=
      derive_xorLitDNF_tree v pol R hRw (k + 1) le_rfl
        (fun r => (r.cast (Nat.sub_self (k + 1))).elim0) hpf1
        (fun a ha => hmem_all a (mem_xorVecs.2 ha))
    have hmem_lit' : (xorLitDNF k (v, pol) ++ R) ∈ ls2 := by
      have hnil_p : prefixNegDNF (k := k) v (k + 1 - (k + 1)) (by omega)
          (fun r => (r.cast (Nat.sub_self (k + 1))).elim0) = [] := by
        simp [prefixNegDNF]
      rw [hnil_p, List.nil_append] at hmem_lit
      exact hmem_lit
    let finalTarget := P ++ xorClauseDNF k ((v, pol) :: rest)
    have hfinal_w : DNF.termWidth finalTarget ≤ k + 1 := by
      rw [DNF.termWidth_append, max_le_iff]
      exact ⟨hPw, termWidth_xorClauseDNF_le k _⟩
    have hsub_final : ∀ t ∈ (xorLitDNF k (v, pol) ++ R),
        ∃ t' ∈ finalTarget, ∀ l ∈ t', l ∈ t := by
      intro t ht
      simp only [R, List.mem_append] at ht
      rcases ht with hlit | hP | hrest
      · exact ⟨t, List.mem_append_right _ (List.mem_append_left _ hlit), fun _ h => h⟩
      · exact ⟨t, List.mem_append_left _ hP, fun _ h => h⟩
      · exact ⟨t, List.mem_append_right _ (List.mem_append_right _ hrest), fun _ h => h⟩
    let ls3 := finalTarget :: ls2
    have hpf3 : ResK.IsProof (k + 1) φ ls3 :=
      hpf2.weaken hmem_lit' hsub_final hfinal_w
    refine ⟨ls3, hpf3, fun F hF => List.mem_cons_of_mem _ (hsub2 _ (hsub1 _ hF)),
      ?_, List.mem_cons_self⟩
    rw [length_xorVecs] at hlen1
    have hlen3 : ls3.length = ls2.length + 1 := rfl
    have hpow_rest : 1 ≤ (2 ^ k + 1) ^ rest.length := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left (2 ^ k) (by decide : 0 < 2)
    have hmul_expand :
        (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ ((v, pol) :: rest).length =
          2 ^ k * ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length) +
            (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length := by
      simp only [List.length_cons, pow_succ']; ring
    have htail_le : 2 ^ k + (4 * k + 13) * 2 ^ (k + 1) ≤
        (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length := by
      have h1 : 2 ^ k + (4 * k + 13) * 2 ^ (k + 1) ≤ (4 * k + 14) * 2 ^ (k + 1) := by
        have hstep : (4 * k + 14) * 2 ^ (k + 1) =
            (4 * k + 13) * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
        omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow_rest)
    rw [hmul_expand]
    have hdist : 2 ^ k * ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length + 1) =
        2 ^ k * ((4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ rest.length) + 2 ^ k := by ring
    omega

/-- Derive `xorClauseDNF k c` in `Res(k + 1)` from `xorLiftCNF k φ` for any axiom `c ∈ φ` with
`c.length ≤ w`. -/
private theorem derive_xorClauseDNF {k w : ℕ} {φ : CNF V} {c : Clause V}
    (hc : c ∈ φ) (hcw : c.length ≤ w) {ls : List (DNF (V × Fin (k + 1)))}
    (hpf : ResK.IsProof (k + 1) (xorLiftCNF k φ) ls) :
    ∃ ls', ResK.IsProof (k + 1) (xorLiftCNF k φ) ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
      ls'.length ≤ ls.length + resKAxiomSteps k w ∧
      xorClauseDNF k c ∈ ls' := by
  have hpush : ∀ (ds : List (Clause (V × Fin (k + 1)))),
      (∀ d ∈ ds, d ∈ xorLiftCNF k φ) →
      ∃ ls1, ResK.IsProof (k + 1) (xorLiftCNF k φ) ls1 ∧ (∀ F ∈ ls, F ∈ ls1) ∧
        ls1.length ≤ ls.length + ds.length ∧
        ∀ d ∈ ds, (d.map fun l => [l]) ∈ ls1 := by
    intro ds
    induction ds with
    | nil =>
      intro _
      exact ⟨ls, hpf, fun _ h => h, by simp, by simp⟩
    | cons d ds ih =>
      intro hds
      obtain ⟨ls1, hpf1, hsub1, hlen1, hmem1⟩ :=
        ih fun d' hd' => hds d' (List.mem_cons_of_mem d hd')
      refine ⟨(d.map fun l => [l]) :: ls1,
        hpf1.axiom_ (hds d List.mem_cons_self) (termWidth_map_singleton_le_succ k d),
        fun F hF => List.mem_cons_of_mem _ (hsub1 F hF),
        by simp only [List.length_cons]; omega,
        fun d' hd' => ?_⟩
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem1 d' hd')
  obtain ⟨ls1, hpf1, hsub1, hlen1, hmem1⟩ :=
    hpush (xorLiftClause k c) fun d hd => List.mem_flatMap.2 ⟨c, hc, hd⟩
  obtain ⟨ls2, hpf2, hsub2, hlen2, hmem2⟩ :=
    derive_xorClauseDNF_geom c [] (by simp) hpf1 (fun d hd => by simpa using hmem1 d hd)
  refine ⟨ls2, hpf2, fun F hF => hsub2 F (hsub1 F hF), ?_, by simpa using hmem2⟩
  rw [length_xorLiftClause] at hlen1
  have hpow1 : (2 ^ k) ^ c.length ≤ (2 ^ k + 1) ^ w :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hcw)
  have hpow2 : (2 ^ k + 1) ^ c.length ≤ (2 ^ k + 1) ^ w :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hcw
  have h1 : (2 ^ k) ^ c.length ≤ 2 ^ (k + 1) * (2 ^ k + 1) ^ w :=
    hpow1.trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  have h2 : (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ c.length ≤
      (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w :=
    Nat.mul_le_mul_left _ hpow2
  have hsum : 2 ^ (k + 1) * (2 ^ k + 1) ^ w + (4 * k + 14) * 2 ^ (k + 1) * (2 ^ k + 1) ^ w =
      resKAxiomSteps k w := by
    simp only [resKAxiomSteps]; ring
  omega

/-- Clean loop eliminating `as.map (termOfVec v)` from `as.map (termOfVec v) ++ A` against
`xorLitDNF k (v, false) ++ B` in at most `3 * as.length` steps, accumulating `B` inside `A`. -/
private theorem cut_xorLit_accum {k : ℕ} {φ : CNF (V × Fin (k + 1))} (v : V)
    (B : DNF (V × Fin (k + 1))) (hBw : DNF.termWidth B ≤ k + 1) :
    ∀ (as : List (Fin (k + 1) → Bool)) (A : DNF (V × Fin (k + 1))),
      DNF.termWidth A ≤ k + 1 →
      (∀ a ∈ as, vecXor a = true) →
      ∀ {ls : List (DNF (V × Fin (k + 1)))},
        ResK.IsProof (k + 1) φ ls →
        (as.map (termOfVec v) ++ A) ∈ ls →
        (xorLitDNF k (v, false) ++ B) ∈ ls →
        ∃ ls', ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
          ls'.length ≤ ls.length + 3 * as.length ∧
          ∃ C ∈ ls', ∀ u ∈ C, u ∈ A ∨ u ∈ B
  | [], A, _, _, ls, hpf, hA, _ =>
    ⟨ls, hpf, fun _ h => h, le_rfl, A, by simpa using hA, fun _ hu => Or.inl hu⟩
  | a :: as, A, hAw, has, ls, hpf, hA, hB => by
    have ha : vecXor a = true := has a List.mem_cons_self
    let t := termOfVec v a
    let negT : DNF (V × Fin (k + 1)) := t.negate.map fun l => [l]
    have hnegTw : DNF.termWidth (negT ++ B) ≤ k + 1 := by
      rw [DNF.termWidth_append, max_le_iff]
      exact ⟨termWidth_map_singleton_le_succ k t.negate, hBw⟩
    have hsub_neg : ∀ u ∈ (xorLitDNF k (v, false) ++ B),
        ∃ u' ∈ (negT ++ B), ∀ l ∈ u', l ∈ u := by
      intro u hu
      rcases List.mem_append.1 hu with hlit | hBu
      · simp only [xorLitDNF, List.mem_map, mem_xorVecs] at hlit
        obtain ⟨b, hb, rfl⟩ := hlit
        have hne : a ≠ b := fun h => by rw [h, hb] at ha; exact Bool.noConfusion ha
        have hex : ∃ r : Fin (k + 1), a r ≠ b r := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        obtain ⟨r, hr⟩ := hex
        have hbr : b r = !a r := by
          cases h1 : a r <;> cases h2 : b r <;> simp_all
        refine ⟨[((v, r), !a r)], ?_, fun l hl => ?_⟩
        · apply List.mem_append_left
          simp only [negT, t, termOfVec, Term.negate, List.map_map, List.mem_map,
            List.mem_finRange, true_and, Function.comp_apply]
          exact ⟨r, rfl⟩
        · simp only [List.mem_singleton] at hl
          subst hl
          simp only [termOfVec, List.mem_map, List.mem_finRange, true_and]
          exact ⟨r, by rw [hbr]⟩
      · exact ⟨u, List.mem_append_right _ hBu, fun _ h => h⟩
    let ls1 := (negT ++ B) :: ls
    have hpf1 : ResK.IsProof (k + 1) φ ls1 := hpf.weaken hB hsub_neg hnegTw
    let ls2 := ((as.map (termOfVec v) ++ A) ++ B) :: ls1
    have hA1 : (t :: (as.map (termOfVec v) ++ A)) ∈ ls1 := List.mem_cons_of_mem _ hA
    have hpf2 : ResK.IsProof (k + 1) φ ls2 := hpf1.cut hA1 List.mem_cons_self
    let nextA := as.map (termOfVec v) ++ (A ++ B)
    have hABw : DNF.termWidth (A ++ B) ≤ k + 1 := by
      rw [DNF.termWidth_append, max_le_iff]; exact ⟨hAw, hBw⟩
    have hnext_w : DNF.termWidth nextA ≤ k + 1 := by
      rw [DNF.termWidth_append, max_le_iff]
      refine ⟨?_, hABw⟩
      rw [DNF.termWidth_le_iff]
      intro u hu
      obtain ⟨a', -, rfl⟩ := List.mem_map.1 hu
      exact (List.toFinset_card_le _).trans (length_termOfVec v a').le
    let ls3 := nextA :: ls2
    have hpf3 : ResK.IsProof (k + 1) φ ls3 :=
      hpf2.weaken List.mem_cons_self
        (fun u hu => ⟨u, by simpa [nextA, List.append_assoc] using hu, fun _ h => h⟩) hnext_w
    have hB3 : (xorLitDNF k (v, false) ++ B) ∈ ls3 :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))
    obtain ⟨ls4, hpf4, hsub4, hlen4, C, hCmem, hCsub⟩ :=
      cut_xorLit_accum v B hBw as (A ++ B) hABw
        (fun x hx => has x (List.mem_cons_of_mem a hx)) hpf3 List.mem_cons_self hB3
    refine ⟨ls4, hpf4,
      fun F hF => hsub4 _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hF))),
      ?_, C, hCmem, fun u hu => ?_⟩
    · simp only [ls3, ls2, ls1, List.length_cons] at hlen4 ⊢
      omega
    · rcases hCsub u hu with hABu | hBu
      · exact List.mem_append.1 hABu
      · exact Or.inr hBu

/-- Simulate a single canonical resolution step `c₁.resolvent c₂ v` in `Res(k + 1)` in at most
`3 * 2 ^ k + 3` lines. -/
private theorem derive_xorResolvent {k : ℕ} {φ : CNF (V × Fin (k + 1))} {c₁ c₂ : Clause V} {v : V}
    {ls : List (DNF (V × Fin (k + 1)))}
    (hpf : ResK.IsProof (k + 1) φ ls)
    (h₁ : xorClauseDNF k c₁ ∈ ls) (h₂ : xorClauseDNF k c₂ ∈ ls) :
    ∃ ls', ResK.IsProof (k + 1) φ ls' ∧ (∀ F ∈ ls, F ∈ ls') ∧
      ls'.length ≤ ls.length + (3 * 2 ^ k + 3) ∧
      xorClauseDNF k (c₁.resolvent c₂ v) ∈ ls' := by
  let A := xorClauseDNF k (c₁.filter (· ≠ (v, true)))
  let B := xorClauseDNF k (c₂.filter (· ≠ (v, false)))
  have hAw : DNF.termWidth A ≤ k + 1 := termWidth_xorClauseDNF_le k _
  have hBw : DNF.termWidth B ≤ k + 1 := termWidth_xorClauseDNF_le k _
  let L₁ := xorLitDNF k (v, true) ++ A
  let L₂ := xorLitDNF k (v, false) ++ B
  have hL₁w : DNF.termWidth L₁ ≤ k + 1 := by
    rw [DNF.termWidth_append, max_le_iff]; exact ⟨termWidth_xorLitDNF_le k _, hAw⟩
  have hL₂w : DNF.termWidth L₂ ≤ k + 1 := by
    rw [DNF.termWidth_append, max_le_iff]; exact ⟨termWidth_xorLitDNF_le k _, hBw⟩
  have hsub₁ : ∀ t ∈ xorClauseDNF k c₁, ∃ t' ∈ L₁, ∀ l ∈ t', l ∈ t := by
    intro t ht
    obtain ⟨l, hlc, htl⟩ := List.mem_flatMap.1 ht
    by_cases hlv : l = (v, true)
    · subst hlv
      exact ⟨t, List.mem_append_left A htl, fun _ h => h⟩
    · refine ⟨t, List.mem_append_right _ ?_, fun _ h => h⟩
      exact List.mem_flatMap.2 ⟨l, List.mem_filter.2 ⟨hlc, by simp [hlv]⟩, htl⟩
  have hsub₂ : ∀ t ∈ xorClauseDNF k c₂, ∃ t' ∈ L₂, ∀ l ∈ t', l ∈ t := by
    intro t ht
    obtain ⟨l, hlc, htl⟩ := List.mem_flatMap.1 ht
    by_cases hlv : l = (v, false)
    · subst hlv
      exact ⟨t, List.mem_append_left B htl, fun _ h => h⟩
    · refine ⟨t, List.mem_append_right _ ?_, fun _ h => h⟩
      exact List.mem_flatMap.2 ⟨l, List.mem_filter.2 ⟨hlc, by simp [hlv]⟩, htl⟩
  let ls1 := L₁ :: ls
  have hpf1 : ResK.IsProof (k + 1) φ ls1 := hpf.weaken h₁ hsub₁ hL₁w
  let ls2 := L₂ :: ls1
  have hpf2 : ResK.IsProof (k + 1) φ ls2 := hpf1.weaken (List.mem_cons_of_mem _ h₂) hsub₂ hL₂w
  obtain ⟨ls3, hpf3, hsub3, hlen3, C, hCmem, hCsub⟩ :=
    cut_xorLit_accum v B hBw (xorVecs k true) A hAw
      (fun a ha => mem_xorVecs.1 ha) hpf2 (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self
  have hsub_res : ∀ u ∈ C, ∃ u' ∈ xorClauseDNF k (c₁.resolvent c₂ v), ∀ l ∈ u', l ∈ u := by
    intro u hu
    refine ⟨u, ?_, fun _ h => h⟩
    rcases hCsub u hu with hAu | hBu
    · obtain ⟨l, hl, hlu⟩ := List.mem_flatMap.1 hAu
      obtain ⟨hlc, hne⟩ := List.mem_filter.1 hl
      exact List.mem_flatMap.2
        ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hlc, of_decide_eq_true hne⟩), hlu⟩
    · obtain ⟨l, hl, hlu⟩ := List.mem_flatMap.1 hBu
      obtain ⟨hlc, hne⟩ := List.mem_filter.1 hl
      exact List.mem_flatMap.2
        ⟨l, Clause.mem_resolvent.2 (Or.inr ⟨hlc, of_decide_eq_true hne⟩), hlu⟩
  refine ⟨xorClauseDNF k (c₁.resolvent c₂ v) :: ls3,
    hpf3.weaken hCmem hsub_res (termWidth_xorClauseDNF_le k _),
    fun F hF => List.mem_cons_of_mem _ (hsub3 _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hF))),
    ?_, List.mem_cons_self⟩
  rw [length_xorVecs] at hlen3
  simp only [ls2, ls1, List.length_cons] at hlen3 ⊢
  omega

/-- Lift a canonical resolution proof `ls` of a `w`-CNF `φ` to a `Res(k + 1)` proof of
`xorLiftCNF k φ` with at most `resKLiftFactor k w * ls.length` lines. -/
private theorem lift_isProof_to_resK {k w : ℕ} {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ w)
    {ls : List (Clause V)} (hpf : φ.IsProof ls) :
    ∃ ls' : List (DNF (V × Fin (k + 1))),
      ResK.IsProof (k + 1) (xorLiftCNF k φ) ls' ∧
      ls'.length ≤ resKLiftFactor k w * ls.length ∧
      ∀ c ∈ ls, xorClauseDNF k c ∈ ls' := by
  induction hpf with
  | nil =>
    exact ⟨[], .nil, by simp, by simp⟩
  | @mem ls₁ c _ hc ih =>
    obtain ⟨ls', hpf', hlen', hcov'⟩ := ih
    obtain ⟨ls'', hpf'', hsub'', hlen'', hmem''⟩ := derive_xorClauseDNF hc (hw c hc) hpf'
    refine ⟨ls'', hpf'', ?_, fun d hd => ?_⟩
    · have hmul : resKLiftFactor k w * (c :: ls₁).length =
          resKLiftFactor k w * ls₁.length + resKLiftFactor k w := by
        simp [Nat.mul_succ]
      rw [hmul]
      have hfac : resKAxiomSteps k w ≤ resKLiftFactor k w := by
        simp only [resKLiftFactor]; omega
      omega
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact hmem''
      · exact hsub'' _ (hcov' d hd)
  | @resolvent ls₁ c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨ls', hpf', hlen', hcov'⟩ := ih
    obtain ⟨ls'', hpf'', hsub'', hlen'', hmem''⟩ :=
      derive_xorResolvent (v := v) hpf' (hcov' c₁ h₁) (hcov' c₂ h₂)
    refine ⟨ls'', hpf'', ?_, fun d hd => ?_⟩
    · have hmul : resKLiftFactor k w * (c₁.resolvent c₂ v :: ls₁).length =
          resKLiftFactor k w * ls₁.length + resKLiftFactor k w := by
        simp [Nat.mul_succ]
      rw [hmul]
      have hfac : 3 * 2 ^ k + 3 ≤ resKLiftFactor k w := by
        simp only [resKLiftFactor]; omega
      omega
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact hmem''
      · exact hsub'' _ (hcov' d hd)

/-- **Polynomial-size `Res(k + 1)` simulation of canonical resolution on `xorLiftCNF k φ`**:
any `Res(1)` refutation of a `w`-CNF `φ` of size `s` lifts to a `Res(k + 1)` refutation of
`xorLiftCNF k φ` of size at most `resKLiftFactor k w * s`. -/
theorem refutableInSize_xorLiftCNF_of_res1 {k w s : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) (h : φ.RefutableInSize s) :
    ResK.RefutableInSize (k + 1) (xorLiftCNF k φ) (resKLiftFactor k w * s) := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hlen', hcov'⟩ := lift_isProof_to_resK hw hpf
  refine ⟨ls', hpf', ?_, hlen'.trans (Nat.mul_le_mul_left _ hlen)⟩
  simpa using hcov' [] hnil

end ResKUpper

/-! ### Section 3: Block-projecting random restrictions and deterministic width preservation -/

/-- One block's sample in the block-projecting restriction distribution: a free coordinate
`r₀ : Fin (k + 1)` and random bits `bits : Fin (k + 1) → Bool` for all fixed coordinates. -/
abbrev BlockSample (k : ℕ) : Type := Fin (k + 1) × (Fin (k + 1) → Bool)

/-- The block-projecting partial assignment induced by `ω : V → BlockSample k`: in each block `v`,
coordinate `(ω v).1` stays free (`none`) and every other coordinate `r ≠ (ω v).1` is fixed to
`some ((ω v).2 r)`. -/
@[expose] def blockRestrict {V : Type*} {k : ℕ} (ω : V → BlockSample k) :
    PartialAssignment (V × Fin (k + 1)) :=
  fun p => if p.2 = (ω p.1).1 then none else some ((ω p.1).2 p.2)

/-- Literal renaming + polarity flip induced by `ω` on a single literal of the base formula. -/
@[expose] def projectedLiteral {V : Type*} {k : ℕ} (ω : V → BlockSample k) (l : Literal V) :
    Literal (V × Fin (k + 1)) :=
  ((l.1, (ω l.1).1), xor (otherXor (ω l.1).1 (ω l.1).2) l.2)

private theorem filter_forbidBlock_eq {V : Type*} {k : ℕ} (ω : V → BlockSample k)
    (v : V) (pol : Bool) {a : Fin (k + 1) → Bool} (ha : vecXor a = !pol)
    (hunsat : ∀ l ∈ forbidBlock v a, blockRestrict ω l.1 ≠ some l.2) :
    (forbidBlock v a).filter (fun l => decide (blockRestrict ω l.1 = none)) =
      [projectedLiteral ω (v, pol)] := by
  have hagree : ∀ r : Fin (k + 1), r ≠ (ω v).1 → a r = (ω v).2 r := by
    intro r hr
    have hmem : ((v, r), !a r) ∈ forbidBlock v a :=
      List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩
    have hne := hunsat _ hmem
    simp only [blockRestrict, hr, ↓reduceIte, ne_eq, Option.some.injEq] at hne
    cases h1 : (ω v).2 r <;> cases h2 : a r <;> simp_all
  have hoth : otherXor (ω v).1 a = otherXor (ω v).1 (ω v).2 := otherXor_congr hagree
  have hbit : (!a (ω v).1) = xor (otherXor (ω v).1 (ω v).2) pol := by
    have hsp := vecXor_eq_xor_otherXor (ω v).1 a
    rw [ha, hoth] at hsp
    revert hsp
    cases a (ω v).1 <;> cases otherXor (ω v).1 (ω v).2 <;> cases pol <;> decide
  have hfilt : ((List.finRange (k + 1)).filter fun r => decide (r = (ω v).1)) = [(ω v).1] := by
    have hnd : ((List.finRange (k + 1)).filter fun r => decide (r = (ω v).1)).Nodup :=
      (List.nodup_finRange (k + 1)).filter _
    have hmem : ∀ r, r ∈ ((List.finRange (k + 1)).filter fun r => decide (r = (ω v).1)) ↔
        r = (ω v).1 := fun r => by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange r, h⟩⟩
    cases hL : (List.finRange (k + 1)).filter fun r => decide (r = (ω v).1) with
    | nil =>
      have := (hmem (ω v).1).2 rfl
      rw [hL] at this; exact absurd this List.not_mem_nil
    | cons x xs =>
      have hx : x = (ω v).1 := (hmem x).1 (hL ▸ List.mem_cons_self)
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = (ω v).1 := (hmem y).1 (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hL, List.nodup_cons] at hnd
        exact absurd (hy ▸ List.mem_cons_self) hnd.1
  calc (forbidBlock v a).filter (fun l => decide (blockRestrict ω l.1 = none))
      = ((List.finRange (k + 1)).filter fun r => decide (r = (ω v).1)).map
          (fun r => ((v, r), !a r)) := by
        unfold forbidBlock
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun r _ => ?_
        by_cases hr : r = (ω v).1
        · simp only [Function.comp_apply, blockRestrict, hr, ↓reduceIte, decide_true]
        · simp only [Function.comp_apply, blockRestrict, hr, ↓reduceIte, reduceCtorEq,
            decide_false]
    _ = [((v, (ω v).1), !a (ω v).1)] := by rw [hfilt]; rfl
    _ = [projectedLiteral ω (v, pol)] := by rw [hbit]; rfl

private theorem filter_xorLiftClause_eq {V : Type*} {k : ℕ} (ω : V → BlockSample k) :
    ∀ {c : Clause V} {d : Clause (V × Fin (k + 1))},
      d ∈ xorLiftClause k c →
      (∀ l ∈ d, blockRestrict ω l.1 ≠ some l.2) →
      d.filter (fun l => decide (blockRestrict ω l.1 = none)) = c.map (projectedLiteral ω)
  | [], d, hd, _ => by
    simp only [xorLiftClause, List.mem_singleton] at hd
    subst hd; rfl
  | (v, pol) :: rest, d, hd, hunsat => by
    simp only [xorLiftClause, List.mem_flatMap, List.mem_map, mem_xorVecs] at hd
    obtain ⟨a, ha, d', hd', rfl⟩ := hd
    rw [List.filter_append]
    rw [filter_forbidBlock_eq ω v pol ha fun l hl => hunsat l (List.mem_append_left _ hl)]
    rw [filter_xorLiftClause_eq ω hd' fun l hl => hunsat l (List.mem_append_right _ hl)]
    rfl

/-- Every clause of `(xorLiftCNF k φ).restrictBy (blockRestrict ω)` is the projected image of some
clause of `φ`. -/
theorem mem_restrictBy_xorLiftCNF {V : Type*} {k : ℕ} {φ : CNF V} (ω : V → BlockSample k)
    {c' : Clause (V × Fin (k + 1))} (hc' : c' ∈ (xorLiftCNF k φ).restrictBy (blockRestrict ω)) :
    ∃ c ∈ φ, c' = c.map (projectedLiteral ω) := by
  obtain ⟨d, hd, hunsat, rfl⟩ := CNF.mem_restrictBy.1 hc'
  obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.1 hd
  exact ⟨c, hc, filter_xorLiftClause_eq ω hd' hunsat⟩

/-- Every block-projecting restriction collapses clause width of `xorLiftCNF k φ` back to `w`. -/
theorem width_le_of_mem_restrictBy_xorLiftCNF {V : Type*} [DecidableEq V] {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) (ω : V → BlockSample k)
    {c' : Clause (V × Fin (k + 1))} (hc' : c' ∈ (xorLiftCNF k φ).restrictBy (blockRestrict ω)) :
    c'.width ≤ w := by
  obtain ⟨c, hc, rfl⟩ := mem_restrictBy_xorLiftCNF ω hc'
  calc Clause.width (c.map (projectedLiteral ω))
      ≤ (c.map (projectedLiteral ω)).length := List.toFinset_card_le _
    _ = c.length := List.length_map _
    _ ≤ w := hw c hc

/-- **Deterministic `DuplicatorStrategy` preservation**: for every outcome `ω : V → BlockSample k`,
any `W`-pebble `DuplicatorStrategy` for `φ` lifts directly to a `W`-pebble `DuplicatorStrategy`
for `(xorLiftCNF k φ).restrictBy (blockRestrict ω)`. -/
def liftDuplicatorStrategy {V : Type*} [DecidableEq V] {k W : ℕ} {φ : CNF V}
    (S : CNF.DuplicatorStrategy φ W) (ω : V → BlockSample k) :
    CNF.DuplicatorStrategy ((xorLiftCNF k φ).restrictBy (blockRestrict ω)) W where
  Mem τ d :=
    d.card ≤ W ∧
      S.Mem (fun v => xor (otherXor (ω v).1 (ω v).2) (τ (v, (ω v).1))) (d.image Prod.fst)
  nonempty := by
    obtain ⟨σ, d, hSd⟩ := S.nonempty
    refine ⟨fun p => xor (otherXor (ω p.1).1 (ω p.1).2) (σ p.1),
      d.image (fun v => (v, (ω v).1)), ?_, ?_⟩
    · exact Finset.card_image_le.trans (S.card_le hSd)
    · have himg : (d.image (fun v => (v, (ω v).1))).image Prod.fst = d := by
        ext v; simp
      have heq : (fun v => xor (otherXor (ω v).1 (ω v).2)
          (xor (otherXor (ω v).1 (ω v).2) (σ v))) = σ := by
        funext v
        cases otherXor (ω v).1 (ω v).2 <;> cases σ v <;> rfl
      rw [himg, heq]
      exact hSd
  card_le h := h.1
  restrict h hed :=
    ⟨(Finset.card_le_card hed).trans h.1, S.restrict h.2 (Finset.image_subset_image hed)⟩
  extend := by
    rintro τ d ⟨hdW, hSd⟩ hlt ⟨v, r⟩
    have himg_lt : (d.image Prod.fst).card < W := Finset.card_image_le.trans_lt hlt
    obtain ⟨σ', hσ'_agree, hS'⟩ := S.extend hSd himg_lt v
    let τ' : V × Fin (k + 1) → Bool := fun p =>
      if p ∈ d then τ p else xor (otherXor (ω p.1).1 (ω p.1).2) (σ' p.1)
    have hτ'_agree : ∀ x ∈ d, τ' x = τ x := fun x hx => by simp [τ', hx]
    have hS'_τ' : S.Mem (fun u => xor (otherXor (ω u).1 (ω u).2) (τ' (u, (ω u).1)))
        ((insert (v, r) d).image Prod.fst) := by
      rw [Finset.image_insert]
      have hfun_eq : (fun u => xor (otherXor (ω u).1 (ω u).2) (τ' (u, (ω u).1))) = σ' := by
        funext u
        by_cases hmem : (u, (ω u).1) ∈ d
        · have hu_img : u ∈ d.image Prod.fst := Finset.mem_image.2 ⟨(u, (ω u).1), hmem, rfl⟩
          simp only [τ', hmem, ↓reduceIte]
          exact (hσ'_agree u hu_img).symm
        · simp only [τ', hmem, ↓reduceIte]
          cases otherXor (ω u).1 (ω u).2 <;> cases σ' u <;> rfl
      rw [hfun_eq]
      exact hS'
    exact ⟨τ', hτ'_agree, (Finset.card_insert_le _ _).trans hlt, hS'_τ'⟩
  not_falsifies := by
    rintro τ d ⟨-, hSd⟩ c' hc' hf
    obtain ⟨c, hc, rfl⟩ := mem_restrictBy_xorLiftCNF ω hc'
    refine S.not_falsifies hSd c hc fun l hl => ?_
    have hfl := hf (projectedLiteral ω l) (List.mem_map.2 ⟨l, hl, rfl⟩)
    refine ⟨Finset.mem_image.2 ⟨(l.1, (ω l.1).1), hfl.1, rfl⟩, ?_⟩
    intro heq
    apply hfl.2
    simp only [projectedLiteral]
    dsimp only at heq
    rw [← heq]
    cases otherXor (ω l.1).1 (ω l.1).2 <;> cases τ (l.1, (ω l.1).1) <;> rfl

/-- Resolution width lower bound for every block-projecting restriction of `xorLiftCNF k φ`. -/
theorem le_of_refutableInWidth_restrictBy_xorLiftCNF {V : Type*} [DecidableEq V] {k W w : ℕ}
    {φ : CNF V} (S : CNF.DuplicatorStrategy φ W) (ω : V → BlockSample k)
    (h : ((xorLiftCNF k φ).restrictBy (blockRestrict ω)).RefutableInWidth w) :
    W ≤ w := by
  by_contra hlt
  have hpos : 0 < W := by omega
  have hmono := h.mono (by omega : w ≤ W - 1)
  have hS : CNF.DuplicatorStrategy
      ((xorLiftCNF k φ).restrictBy (blockRestrict ω)) ((W - 1) + 1) := by
    rw [Nat.sub_add_cancel hpos]
    exact liftDuplicatorStrategy S ω
  exact hS.not_refutableInWidth hmono

/-! ### Section 4: Block-projecting covering-number switching lemma -/

/-- Uniform probability over the finite product space `V → BlockSample k`, delegating to
`SBI.prodProb`. -/
@[expose] noncomputable def blockProb {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : (V → BlockSample k) → Prop) : ℝ :=
  SBI.prodProb P

private lemma card_blockSample (k : ℕ) :
    Fintype.card (BlockSample k) = (k + 1) * 2 ^ (k + 1) := by
  simp [BlockSample]

/-- The set of blocks `v : V` touched by a term `t : Term (V × Fin (k + 1))`. -/
private abbrev termBlocks {V : Type*} [DecidableEq V] {k : ℕ}
    (t : Term (V × Fin (k + 1))) : Finset V :=
  SBI.termKeys (fun l => l.1.1) t

private lemma termSatBy_congr_blocks {V : Type*} [DecidableEq V] {k : ℕ}
    {t : Term (V × Fin (k + 1))} {ω₁ ω₂ : V → BlockSample k}
    (h : ∀ v ∈ termBlocks t, ω₁ v = ω₂ v) :
    SBI.termSatisfiedBy (blockRestrict ω₁) t ↔ SBI.termSatisfiedBy (blockRestrict ω₂) t := by
  refine forall₂_congr fun l hl => ?_
  have hv : l.1.1 ∈ termBlocks t := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
  simp [blockRestrict, h l.1.1 hv]

/-- Single-block satisfaction probability: if `t` mentions only variables in block `v` with distinct
coordinates and `t.length ≤ k`, then
`blockProb (SBI.termSatisfiedBy (blockRestrict ·) t) ≥ (1 / (2 * (k + 1))) ^ t.length`. -/
private lemma blockProb_singleBlock_termSatBy_ge {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (v : V) (t : Term (V × Fin (k + 1)))
    (hblk : ∀ l ∈ t, l.1.1 = v) (hnd : (t.map Prod.fst).Nodup) (hlen : t.length ≤ k) :
    (1 / (2 * (k + 1) : ℝ)) ^ t.length ≤ blockProb (fun ω => SBI.termSatisfiedBy (blockRestrict
      ω) t) := by
  classical
  let coords : Finset (Fin (k + 1)) := (t.map fun l => l.1.2).toFinset
  have hnd_coords : (t.map fun l => l.1.2).Nodup := by
    have hmap_eq : t.map Prod.fst = (t.map fun l => l.1.2).map (fun r => (v, r)) := by
      rw [List.map_map]
      refine List.map_congr_left fun l hl => ?_
      exact Prod.ext (hblk l hl) rfl
    rw [hmap_eq] at hnd
    exact List.Nodup.of_map _ hnd
  have hcoords_card : coords.card = t.length := by
    rw [List.toFinset_card_of_nodup hnd_coords, List.length_map]
  let reqBit (r : Fin (k + 1)) : Bool :=
    match t.find? (fun l => decide (l.1.2 = r)) with
    | some l => l.2
    | none => false
  have hreq_spec : ∀ l ∈ t, reqBit l.1.2 = l.2 := by
    intro l hl
    have hex : ∃ l' ∈ t, decide (l'.1.2 = l.1.2) = true := ⟨l, hl, by simp⟩
    obtain ⟨l', hfind⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hl't : l' ∈ t := List.mem_of_find?_eq_some hfind
    have hl'r : l'.1.2 = l.1.2 :=
      of_decide_eq_true (List.find?_some (p := fun x : Literal (V × Fin (k + 1)) =>
        decide (x.1.2 = l.1.2)) hfind)
    have hl'v : l'.1 = l.1 := Prod.ext ((hblk l' hl't).trans (hblk l hl).symm) hl'r
    have hll' : l' = l := by
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl't
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      rw [List.nodup_iff_injective_getElem] at hnd
      have hi' : i < (t.map Prod.fst).length := by simpa using hi
      have hj' : j < (t.map Prod.fst).length := by simpa using hj
      have hfin : (⟨i, hi'⟩ : Fin (t.map Prod.fst).length) = ⟨j, hj'⟩ :=
        hnd (by simpa using hl'v)
      exact hij (Fin.mk.inj hfin)
    simp [reqBit, hfind, hll']
  let GoodS (s : BlockSample k) : Prop :=
    s.1 ∉ coords ∧ ∀ r ∈ coords, s.2 r = reqBit r
  have hiff_single : ∀ ω : V → BlockSample k,
      SBI.termSatisfiedBy (blockRestrict ω) t ↔ GoodS (ω v) := by
    intro ω
    constructor
    · intro hsat
      refine ⟨?_, ?_⟩
      · intro hmem
        simp only [coords, List.mem_toFinset, List.mem_map] at hmem
        obtain ⟨l, hl, hr⟩ := hmem
        have h1 := hsat l hl
        simp only [blockRestrict, hblk l hl, hr, ↓reduceIte] at h1
        exact absurd h1 (by simp)
      · intro r hr
        simp only [coords, List.mem_toFinset, List.mem_map] at hr
        obtain ⟨l, hl, rfl⟩ := hr
        have h1 := hsat l hl
        simp only [blockRestrict, hblk l hl] at h1
        by_cases h2 : l.1.2 = (ω v).1
        · simp only [h2, ↓reduceIte, reduceCtorEq] at h1
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h1
          rw [hreq_spec l hl]
          exact h1
    · rintro ⟨hr0, hbits⟩ l hl
      have hr_mem : l.1.2 ∈ coords := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
      have hne : l.1.2 ≠ (ω v).1 := fun h => hr0 (h ▸ hr_mem)
      simp only [blockRestrict, hblk l hl, hne, ↓reduceIte, Option.some.injEq]
      rw [hbits l.1.2 hr_mem, hreq_spec l hl]
  have : DecidablePred GoodS := Classical.decPred GoodS
  have hcard_goodS : ((Finset.univ : Finset (BlockSample k)).filter GoodS).card =
      (k + 1 - coords.card) * 2 ^ (k + 1 - coords.card) := by
    let R0 : Finset (Fin (k + 1)) := Finset.univ \ coords
    have hbij : ((Finset.univ : Finset (BlockSample k)).filter GoodS).card =
        (R0 ×ˢ (Finset.univ : Finset (R0 → Bool))).card := by
      refine Finset.card_bij (fun s _ => (s.1, fun r : R0 => s.2 r.val)) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodS] at hs
        exact Finset.mem_product.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hs.1⟩, Finset.mem_univ _⟩
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodS] at hs₁ hs₂
        simp only [Prod.mk.injEq] at h
        refine Prod.ext h.1 ?_
        funext r
        by_cases hrc : r ∈ coords
        · rw [hs₁.2 r hrc, hs₂.2 r hrc]
        · exact congrFun h.2 ⟨r, Finset.mem_sdiff.2 ⟨Finset.mem_univ r, hrc⟩⟩
      · intro p hp
        obtain ⟨hp1, -⟩ := Finset.mem_product.1 hp
        refine ⟨(p.1, fun r => if h : r ∈ coords then reqBit r else
          p.2 ⟨r, Finset.mem_sdiff.2 ⟨Finset.mem_univ r, h⟩⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodS]
          exact ⟨(Finset.mem_sdiff.1 hp1).2, fun r hr => by simp [hr]⟩
        · refine Prod.ext rfl (funext fun r => ?_)
          have hnc : r.val ∉ coords := (Finset.mem_sdiff.1 r.property).2
          simp [hnc]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    have hR0 : R0.card = k + 1 - coords.card := by
      simp [R0, Finset.card_sdiff, Finset.card_univ]
    rw [hR0]
  have : Nonempty (BlockSample k) := ⟨(⟨0, Nat.succ_pos k⟩, fun _ => false)⟩
  rw [blockProb, SBI.prodProb_eq_of_iff hiff_single, SBI.prodProb_single v GoodS,
    hcard_goodS, hcoords_card, card_blockSample, Nat.cast_mul, Nat.cast_mul]
  by_cases h0 : t.length = 0
  · simp only [h0, pow_zero, Nat.sub_zero]
    rw [div_self (by positivity)]
  · have hpos_den : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hpos_lhs : (0 : ℝ) < (2 * (k + 1 : ℝ)) ^ t.length := by positivity
    rw [one_div, inv_pow, le_div_iff₀ hpos_den, ← div_eq_inv_mul, div_le_iff₀ hpos_lhs]
    have h1 : 1 ≤ k + 1 - t.length := by omega
    have hk1_pow : k + 1 ≤ (k + 1) ^ t.length := Nat.le_self_pow h0 (k + 1)
    have h2_split : 2 ^ (k + 1) = 2 ^ (k + 1 - t.length) * 2 ^ t.length := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hnat : (k + 1) * 2 ^ (k + 1) ≤
        (k + 1 - t.length) * 2 ^ (k + 1 - t.length) * (2 * (k + 1)) ^ t.length := by
      rw [h2_split, mul_pow]
      calc (k + 1) * (2 ^ (k + 1 - t.length) * 2 ^ t.length)
          ≤ (k + 1) ^ t.length * (2 ^ (k + 1 - t.length) * 2 ^ t.length) :=
            Nat.mul_le_mul_right _ hk1_pow
        _ = 1 * 2 ^ (k + 1 - t.length) * (2 ^ t.length * (k + 1) ^ t.length) := by ring
        _ ≤ (k + 1 - t.length) * 2 ^ (k + 1 - t.length) * (2 ^ t.length * (k + 1) ^ t.length) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    have hR : ((k + 1 : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        ((k + 1 - t.length : ℕ) : ℝ) * ((2 ^ (k + 1 - t.length) : ℕ) : ℝ) *
          ((2 * (k + 1) : ℕ) : ℝ) ^ t.length := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hR

private lemma length_filter_split {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | x :: rest => by
    have ih := length_filter_split p rest
    cases hx : p x <;> simp [hx] <;> omega

/-- Multi-block satisfaction probability: every consistent nodup term `t` with `t.length ≤ k` is
satisfied by `blockRestrict ω` with probability at least `(1 / (2 * (k + 1))) ^ t.length`. -/
private lemma blockProb_termSatBy_ge {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (t : Term (V × Fin (k + 1))) (hnd : (t.map Prod.fst).Nodup) (hlen : t.length ≤ k) :
    (1 / (2 * (k + 1) : ℝ)) ^ t.length ≤ blockProb (fun ω => SBI.termSatisfiedBy (blockRestrict
      ω) t) := by
  classical
  suffices h : ∀ (m : ℕ) (t : Term (V × Fin (k + 1))),
      (termBlocks t).card = m → (t.map Prod.fst).Nodup → t.length ≤ k →
      (1 / (2 * (k + 1) : ℝ)) ^ t.length ≤ blockProb (fun ω => SBI.termSatisfiedBy
        (blockRestrict ω) t) by
    exact h (termBlocks t).card t rfl hnd hlen
  intro m
  induction m with
  | zero =>
    intro t hm _ _
    have hnil : t = [] := by
      cases t with
      | nil => rfl
      | cons l rest =>
        have hmem : l.1.1 ∈ termBlocks (l :: rest) :=
          List.mem_toFinset.2 (List.mem_map.2 ⟨l, List.mem_cons_self, rfl⟩)
        rw [Finset.card_eq_zero.1 hm] at hmem
        simp at hmem
    subst hnil
    have h1 : blockProb (fun ω : V → BlockSample k => SBI.termSatisfiedBy (blockRestrict ω) [])
      = 1 :=
      SBI.prodProb_eq_one_of_forall fun _ _ hl => absurd hl List.not_mem_nil
    rw [h1]; simp
  | succ m ih =>
    intro t hm hnd hlen
    have hne : (termBlocks t).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := hne
    let t₁ := t.filter fun l => decide (l.1.1 = v)
    let t₂ := t.filter fun l => decide (l.1.1 ≠ v)
    have hlen_split : t₁.length + t₂.length = t.length := by
      have h1 := length_filter_split (fun l : Literal (V × Fin (k + 1)) => decide (l.1.1 = v)) t
      have h2 : t₂ = t.filter (fun l => !decide (l.1.1 = v)) :=
        List.filter_congr fun l _ => by simp
      rw [h2]; exact h1
    have hnd₁ : (t₁.map Prod.fst).Nodup := hnd.sublist (List.filter_sublist.map Prod.fst)
    have hnd₂ : (t₂.map Prod.fst).Nodup := hnd.sublist (List.filter_sublist.map Prod.fst)
    have hblocks₂ : termBlocks t₂ = (termBlocks t).erase v := by
      ext u
      simp only [termBlocks, SBI.termKeys, t₂, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Finset.mem_erase]
      constructor
      · rintro ⟨l, ⟨hlt, hne⟩, rfl⟩
        exact ⟨hne, l, hlt, rfl⟩
      · rintro ⟨hne, l, hlt, rfl⟩
        exact ⟨l, ⟨hlt, hne⟩, rfl⟩
    have hcard₂ : (termBlocks t₂).card = m := by
      rw [hblocks₂, Finset.card_erase_of_mem hv, hm]
      omega
    have hiff : ∀ ω : V → BlockSample k,
        SBI.termSatisfiedBy (blockRestrict ω) t ↔
          SBI.termSatisfiedBy (blockRestrict ω) t₁ ∧ SBI.termSatisfiedBy (blockRestrict ω) t₂ := by
      intro ω
      constructor
      · intro hs
        exact ⟨fun l hl => hs l (List.mem_filter.1 hl).1,
          fun l hl => hs l (List.mem_filter.1 hl).1⟩
      · rintro ⟨h1, h2⟩ l hl
        by_cases hlv : l.1.1 = v
        · exact h1 l (List.mem_filter.2 ⟨hl, by simp [hlv]⟩)
        · exact h2 l (List.mem_filter.2 ⟨hl, by simp [hlv]⟩)
    have hdisj : Disjoint (termBlocks t₁) (termBlocks t₂) := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [termBlocks, SBI.termKeys, t₁, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hu₁
      obtain ⟨l, ⟨-, hlv⟩, rfl⟩ := hu₁
      rw [hblocks₂] at hu₂
      exact (Finset.mem_erase.1 hu₂).1 hlv
    rw [blockProb, SBI.prodProb_eq_of_iff hiff,
      SBI.prodProb_and_of_disjoint hdisj
        (fun _ _ h => termSatBy_congr_blocks h)
        (fun _ _ h => termSatBy_congr_blocks h)]
    have h1 := blockProb_singleBlock_termSatBy_ge v t₁
      (fun l hl => of_decide_eq_true (List.mem_filter.1 hl).2) hnd₁ (by omega)
    have h2 := ih t₂ hcard₂ hnd₂ (by omega)
    rw [← hlen_split, pow_add]
    exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

private lemma disjoint_termBlocks_foldr {V : Type*} [DecidableEq V] {k : ℕ}
    {t : Term (V × Fin (k + 1))} :
    ∀ {rest : List (Term (V × Fin (k + 1)))},
      (∀ u ∈ rest, Disjoint (termBlocks t) (termBlocks u)) →
      Disjoint (termBlocks t) (rest.foldr (fun u acc => termBlocks u ∪ acc) ∅)
  | [], _ => by simp
  | u :: rest', h => by
    simp only [List.foldr_cons, Finset.disjoint_union_right]
    exact ⟨h u List.mem_cons_self,
      disjoint_termBlocks_foldr fun w hw => h w (List.mem_cons_of_mem u hw)⟩

/-- For pairwise block-disjoint terms `ts`, each of length `≤ j ≤ k`, the probability that none is
satisfied is at most `(1 - (1 / (2 * (k + 1))) ^ j) ^ ts.length`. -/
private lemma blockProb_forall_not_termSatBy_le {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}
    (hj : j ≤ k) (ts : List (Term (V × Fin (k + 1))))
    (htspec : ∀ t ∈ ts, (t.map Prod.fst).Nodup ∧ t.length ≤ j)
    (hpw : ts.Pairwise fun t₁ t₂ => Disjoint (termBlocks t₁) (termBlocks t₂)) :
    blockProb (fun ω => ∀ t ∈ ts, ¬ SBI.termSatisfiedBy (blockRestrict ω) t) ≤
      (1 - (1 / (2 * (k + 1) : ℝ)) ^ j) ^ ts.length := by
  classical
  induction ts with
  | nil =>
    have h1 : blockProb (fun ω : V → BlockSample k =>
        ∀ t ∈ ([] : List (Term (V × Fin (k + 1)))),
          ¬ SBI.termSatisfiedBy (blockRestrict ω) t) = 1 :=
      SBI.prodProb_eq_one_of_forall fun _ _ h => absurd h List.not_mem_nil
    rw [h1]; simp
  | cons t rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint (termBlocks t) (rest.foldr (fun u acc => termBlocks u ∪ acc) ∅) :=
      disjoint_termBlocks_foldr hpw.1
    have hiff : ∀ ω : V → BlockSample k,
        (∀ u ∈ t :: rest, ¬ SBI.termSatisfiedBy (blockRestrict ω) u) ↔
          (¬ SBI.termSatisfiedBy (blockRestrict ω) t) ∧
            (∀ u ∈ rest, ¬ SBI.termSatisfiedBy (blockRestrict ω) u) := fun _ => by simp
    have hdep_rest : ∀ ω₁ ω₂ : V → BlockSample k,
        (∀ v ∈ rest.foldr (fun u acc => termBlocks u ∪ acc) ∅, ω₁ v = ω₂ v) →
        ((∀ u ∈ rest, ¬ SBI.termSatisfiedBy (blockRestrict ω₁) u) ↔
          (∀ u ∈ rest, ¬ SBI.termSatisfiedBy (blockRestrict ω₂) u)) := by
      intro ω₁ ω₂ hω
      refine forall₂_congr fun u hu => not_congr (termSatBy_congr_blocks fun v hv => hω v ?_)
      clear hdisj hpw ih htspec hiff hω
      induction rest with
      | nil => cases hu
      | cons w rest' ihr =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inl hv
        · exact Or.inr (ihr hu)
    rw [blockProb, SBI.prodProb_eq_of_iff hiff,
      SBI.prodProb_and_of_disjoint hdisj (fun _ _ h => not_congr (termSatBy_congr_blocks h))
        hdep_rest]
    have hnot : blockProb (fun ω => ¬ SBI.termSatisfiedBy (blockRestrict ω) t) =
        1 - blockProb (fun ω => SBI.termSatisfiedBy (blockRestrict ω) t) :=
      SBI.prodProb_not _
    have hts := htspec t List.mem_cons_self
    have hsat_ge : (1 / (2 * (k + 1) : ℝ)) ^ j ≤
        blockProb (fun ω => SBI.termSatisfiedBy (blockRestrict ω) t) := by
      have hpow_le : (1 / (2 * (k + 1) : ℝ)) ^ j ≤ (1 / (2 * (k + 1) : ℝ)) ^ t.length :=
        pow_le_pow_of_le_one (by positivity)
          (by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))) hts.2
      exact hpow_le.trans (blockProb_termSatBy_ge t hts.1 (hts.2.trans hj))
    have h1 : blockProb (fun ω => ¬ SBI.termSatisfiedBy (blockRestrict ω) t) ≤
        1 - (1 / (2 * (k + 1) : ℝ)) ^ j := by linarith
    have h2 := ih (fun u hu => htspec u (List.mem_cons_of_mem t hu)) hpw.2
    have hle1 : (1 / (2 * (k + 1) : ℝ)) ^ j ≤ 1 :=
      pow_le_one₀ (by positivity)
        (by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
    simp only [List.length_cons, pow_succ']
    exact mul_le_mul h1 h2 (by unfold SBI.prodProb; positivity) (by linarith)

/-- Substitute an assignment `α : B → Fin (k + 1) → Bool` to all blocks in `B`. -/
private def substBlocks {V : Type*} [DecidableEq V] {k : ℕ}
    (F : DNF (V × Fin (k + 1))) (B : Finset V) (α : B → Fin (k + 1) → Bool) :
    DNF (V × Fin (k + 1)) :=
  F.filterMap fun t =>
    if ∀ l ∈ t, ∀ h : l.1.1 ∈ B, α ⟨l.1.1, h⟩ l.1.2 = l.2 then
      some (t.filter fun l => decide (l.1.1 ∉ B))
    else
      none

private lemma substBlocks_termWidth_le {V : Type*} [DecidableEq V] {k j : ℕ}
    {F : DNF (V × Fin (k + 1))} {B : Finset V}
    (hj : ∀ t ∈ F, t.length ≤ j + 1) (hcov : ∀ t ∈ F, ∃ l ∈ t, l.1.1 ∈ B)
    (α : B → Fin (k + 1) → Bool) :
    DNF.termWidth (substBlocks F B α) ≤ j := by
  rw [DNF.termWidth_le_iff]
  intro t' ht'
  obtain ⟨t, htF, hspec⟩ := List.mem_filterMap.1 ht'
  split_ifs at hspec with hok
  · cases hspec
    obtain ⟨l, hl, hlB⟩ := hcov t htF
    have hlt : (t.filter fun x => decide (x.1.1 ∉ B)).length < t.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨l, hl, by simp [hlB]⟩
    exact (List.toFinset_card_le _).trans (Nat.le_of_lt_succ (hlt.trans_le (hj t htF)))

private lemma eval_substBlocks {V : Type*} [DecidableEq V] {k : ℕ}
    (F : DNF (V × Fin (k + 1))) (B : Finset V) (α : B → Fin (k + 1) → Bool)
    {x : V × Fin (k + 1) → Bool} (hx : ∀ v (hv : v ∈ B) r, x (v, r) = α ⟨v, hv⟩ r) :
    (substBlocks F B α).eval x = F.eval x := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    rw [substBlocks, List.mem_filterMap] at ht'
    obtain ⟨t, htF, hspec⟩ := ht'
    split_ifs at hspec with hok
    · cases hspec
      refine ⟨t, htF, (Term.eval_eq_true_iff x t).2 fun l hl => ?_⟩
      by_cases hlB : l.1.1 ∈ B
      · rw [hx l.1.1 hlB l.1.2, hok l hl hlB]
      · exact (Term.eval_eq_true_iff x _).1 hev' l (List.mem_filter.2 ⟨hl, by simp [hlB]⟩)
  · rintro ⟨t, htF, hev⟩
    have hok : ∀ l ∈ t, ∀ h : l.1.1 ∈ B, α ⟨l.1.1, h⟩ l.1.2 = l.2 := fun l hl h => by
      rw [← hx l.1.1 h l.1.2]
      exact (Term.eval_eq_true_iff x t).1 hev l hl
    refine ⟨t.filter fun l => decide (l.1.1 ∉ B), ?_, ?_⟩
    · rw [substBlocks, List.mem_filterMap]
      exact ⟨t, htF, ite_eq_left_iff.2 fun h => absurd hok h⟩
    · rw [Term.eval_eq_true_iff]
      intro l hl
      exact (Term.eval_eq_true_iff x t).1 hev l (List.mem_filter.1 hl).1

/-- Build a decision tree querying ONLY the single free variable `(v, (ω v).1)` in each block
`v ∈ L`, recording all `k + 1` bit values of each block `v ∈ L` into `acc : V → Fin (k + 1) → Bool`.
-/
private def queryBlocks {V : Type*} [DecidableEq V] {k : ℕ} (ω : V → BlockSample k) :
    List V → ((V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool) →
      (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool
  | [], leafTree, acc => leafTree acc
  | v :: rest, leafTree, acc =>
    let r₀ := (ω v).1
    let row (b : Bool) : Fin (k + 1) → Bool := fun r => if r = r₀ then b else (ω v).2 r
    DecisionTree.node (v, r₀)
      (queryBlocks ω rest leafTree (Function.update acc v (row false)))
      (queryBlocks ω rest leafTree (Function.update acc v (row true)))

private lemma depth_queryBlocks_le {V : Type*} [DecidableEq V] {k : ℕ} (ω : V → BlockSample k)
    (h : ℕ) :
    ∀ (L : List V) (leafTree : (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool)
      (acc : V → Fin (k + 1) → Bool),
      (∀ α, (leafTree α).depth ≤ h) →
      (queryBlocks ω L leafTree acc).depth ≤ L.length + h
  | [], leafTree, acc, hleaf => by simp [queryBlocks, hleaf acc]
  | v :: rest, leafTree, acc, hleaf => by
    simp only [queryBlocks, DecisionTree.depth, List.length_cons]
    have h0 := depth_queryBlocks_le ω h rest leafTree
      (Function.update acc v fun r => if r = (ω v).1 then false else (ω v).2 r) hleaf
    have h1 := depth_queryBlocks_le ω h rest leafTree
      (Function.update acc v fun r => if r = (ω v).1 then true else (ω v).2 r) hleaf
    omega

private lemma eval_queryBlocks {V : Type*} [DecidableEq V] {k : ℕ} (ω : V → BlockSample k) :
    ∀ (L : List V) (leafTree : (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool)
      (acc : V → Fin (k + 1) → Bool) (x : V × Fin (k + 1) → Bool),
      ∃ α : V → Fin (k + 1) → Bool,
        (∀ v ∈ L, ∀ r, α v r = (blockRestrict ω).fill x (v, r)) ∧
        (∀ v ∉ L, α v = acc v) ∧
        (queryBlocks ω L leafTree acc).eval x = (leafTree α).eval x
  | [], leafTree, acc, x => ⟨acc, by simp, fun _ _ => rfl, rfl⟩
  | v :: rest, leafTree, acc, x => by
    simp only [queryBlocks, DecisionTree.eval]
    let r₀ := (ω v).1
    let row (b : Bool) : Fin (k + 1) → Bool := fun r => if r = r₀ then b else (ω v).2 r
    obtain ⟨α, hαL, hαout, hev⟩ :=
      eval_queryBlocks ω rest leafTree (Function.update acc v (row (x (v, r₀)))) x
    refine ⟨α, ?_, ?_, ?_⟩
    · intro u hu r
      rcases List.mem_cons.1 hu with rfl | hu
      · by_cases hur : u ∈ rest
        · exact hαL u hur r
        · rw [hαout u hur, Function.update_self]
          by_cases hr : r = r₀ <;> simp [row, hr, PartialAssignment.fill, blockRestrict, r₀]
      · exact hαL u hu r
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
      have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem v h)
      rw [hαout u hur, Function.update_of_ne huv]
    · cases hx : x (v, r₀)
      · rw [hx] at hev; exact hev
      · rw [hx] at hev; exact hev

/-- Block-cover threshold at level `j` for XOR arity `k + 1` and failure exponent `b`. -/
@[expose] def xorCover (k j b : ℕ) : ℕ :=
  j * b * (2 * (k + 1)) ^ j

/-- Decision-tree depth bound in the block-projecting covering-number switching lemma. -/
@[expose] def xorHeight (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, b =>
    xorCover k (j + 1) b + xorHeight k j (b + (k + 1) * xorCover k (j + 1) b)

/-- Explicit constant factor `C_k` such that `xorHeight k k b ≤ b * xorHeightConst k`. -/
@[expose] def xorHeightConst (k : ℕ) : ℕ :=
  (k + 2) ^ (2 * k) * (2 * (k + 1)) ^ (k * (k + 1) / 2)

private lemma add_xorHeight_le (k : ℕ) :
    ∀ j ≤ k, ∀ b : ℕ,
      b + xorHeight k j b ≤ b * (k + 2) ^ (2 * j) * (2 * (k + 1)) ^ (j * (j + 1) / 2)
  | 0, _, b => by simp [xorHeight]
  | j + 1, hj, b => by
    simp only [xorHeight]
    let c := xorCover k (j + 1) b
    have hle_b' : b + (c + xorHeight k j (b + (k + 1) * c)) ≤
        (b + (k + 1) * c) + xorHeight k j (b + (k + 1) * c) := by
      have : c ≤ (k + 1) * c := Nat.le_mul_of_pos_left c (Nat.succ_pos k)
      omega
    have ih := add_xorHeight_le k j (by omega) (b + (k + 1) * c)
    have hstep : b + (k + 1) * c ≤ b * (k + 2) ^ 2 * (2 * (k + 1)) ^ (j + 1) := by
      have hpow : 1 ≤ (2 * (k + 1)) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      have hcoef : 1 + (k + 1) * (j + 1) ≤ (k + 2) ^ 2 := by nlinarith
      simp only [c, xorCover]
      calc b + (k + 1) * ((j + 1) * b * (2 * (k + 1)) ^ (j + 1))
          ≤ b * (2 * (k + 1)) ^ (j + 1) +
              (k + 1) * (j + 1) * b * (2 * (k + 1)) ^ (j + 1) := by
            have hb : b ≤ b * (2 * (k + 1)) ^ (j + 1) := Nat.le_mul_of_pos_right b hpow
            linarith
        _ = (1 + (k + 1) * (j + 1)) * (b * (2 * (k + 1)) ^ (j + 1)) := by ring
        _ ≤ (k + 2) ^ 2 * (b * (2 * (k + 1)) ^ (j + 1)) := Nat.mul_le_mul_right _ hcoef
        _ = b * (k + 2) ^ 2 * (2 * (k + 1)) ^ (j + 1) := by ring
    have htri : j * (j + 1) / 2 + (j + 1) = (j + 1) * (j + 2) / 2 := by
      obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self j).two_dvd
      have h2 : (j + 1) * (j + 2) = 2 * (q + (j + 1)) := by nlinarith
      rw [hq, h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    calc b + (c + xorHeight k j (b + (k + 1) * c))
        ≤ (b + (k + 1) * c) + xorHeight k j (b + (k + 1) * c) := hle_b'
      _ ≤ (b + (k + 1) * c) * (k + 2) ^ (2 * j) * (2 * (k + 1)) ^ (j * (j + 1) / 2) := ih
      _ ≤ (b * (k + 2) ^ 2 * (2 * (k + 1)) ^ (j + 1)) * (k + 2) ^ (2 * j) *
            (2 * (k + 1)) ^ (j * (j + 1) / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
      _ = b * (k + 2) ^ (2 * (j + 1)) * (2 * (k + 1)) ^ (j * (j + 1) / 2 + (j + 1)) := by
          rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, pow_add]; ring
      _ = b * (k + 2) ^ (2 * (j + 1)) * (2 * (k + 1)) ^ ((j + 1) * (j + 2) / 2) := by rw [htri]

/-- Explicit linear-in-`b` upper bound on `xorHeight k k b`. -/
theorem xorHeight_le (k b : ℕ) : xorHeight k k b ≤ b * xorHeightConst k := by
  have h := (Nat.le_add_left _ _).trans (add_xorHeight_le k k le_rfl b)
  simpa [xorHeightConst, mul_assoc] using h

/-- **Block-projecting covering-number switching lemma**: for every `k`, every `j ≤ k`, every
`b : ℕ`, and every `j`-DNF `F` over `V × Fin (k + 1)`, the fraction of block-projecting
restrictions `ω : V → BlockSample k` under which `F ↾ blockRestrict ω` fails to have a decision
tree of depth at most `xorHeight k j b` is at most `(1 / 2) ^ b`. -/
theorem blockSwitching_prob_le {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    ∀ (j : ℕ), j ≤ k → ∀ (b : ℕ) (F : DNF (V × Fin (k + 1))),
      DNF.termWidth F ≤ j →
      blockProb (fun ω => ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k j b)) ≤
        (1 / 2 : ℝ) ^ b
  | 0, _, b, F, hj => by
    classical
    have hgood : ∀ ω : V → BlockSample k, SBI.HasShallowTree F (blockRestrict ω) 0 := by
      intro ω
      by_cases hnil : [] ∈ F
      · refine ⟨DecisionTree.leaf true, le_rfl, fun x => ?_⟩
        symm
        exact (DNF.eval_eq_true_iff _ F).2 ⟨[], hnil, rfl⟩
      · refine ⟨DecisionTree.leaf false, le_rfl, fun x => ?_⟩
        simp only [DecisionTree.eval_leaf]
        symm
        rw [Bool.eq_false_iff]
        intro ht
        obtain ⟨t, htF, _⟩ := (DNF.eval_eq_true_iff _ F).1 ht
        have hw0 : t.toFinset.card = 0 := Nat.le_zero.1 ((DNF.termWidth_le_iff.1 hj) t htF)
        have hte : t = [] := by
          cases t with
          | nil => rfl
          | cons l rest =>
            have hpos : 0 < (l :: rest).toFinset.card :=
              Finset.card_pos.2 ⟨l, List.mem_toFinset.2 List.mem_cons_self⟩
            omega
        exact hnil (hte ▸ htF)
    have hzero : blockProb
        (fun ω => ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k 0 b)) = 0 := by
      simp [blockProb, SBI.prodProb, xorHeight, hgood]
    rw [hzero]
    positivity
  | j + 1, hj, b, F, hFw => by
    classical
    let F' := SBI.normalizeDNF F
    obtain ⟨hF'spec, hF'eval⟩ := SBI.normalizeDNF_spec hFw
    have hiff : ∀ ω : V → BlockSample k,
        (¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k (j + 1) b)) ↔
          (¬ SBI.HasShallowTree F' (blockRestrict ω) (xorHeight k (j + 1) b)) := by
      intro ω
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨T, hd, hc⟩; exact ⟨T, hd, fun x => (hc x).trans (hF'eval _).symm⟩
      · rintro ⟨T, hd, hc⟩; exact ⟨T, hd, fun x => (hc x).trans (hF'eval _)⟩
    rw [blockProb, SBI.prodProb_eq_of_iff hiff]
    by_cases hnil : [] ∈ F'
    · have hgood : ∀ ω : V → BlockSample k,
          SBI.HasShallowTree F' (blockRestrict ω) (xorHeight k (j + 1) b) := fun ω =>
        ⟨DecisionTree.leaf true, Nat.zero_le _, fun x => by
          symm; exact (DNF.eval_eq_true_iff _ F').2 ⟨[], hnil, rfl⟩⟩
      simp only [SBI.prodProb, hgood, not_true_eq_false, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_div]
      positivity
    · rcases SBI.exists_disjoint_or_cover_by (fun l => l.1.1) (fun t ht => (hF'spec t ht).2) hnil
          (xorCover k (j + 1) b) with ⟨ts, hts_sub, hts_pw, hts_len⟩ | ⟨B, hBcard, hBcov⟩
      · -- Case 1: Large block-disjoint packing of `(j + 1)`-terms (`j + 1 ≤ k`).
        have hbad_sub : ∀ ω : V → BlockSample k,
            ¬ SBI.HasShallowTree F' (blockRestrict ω) (xorHeight k (j + 1) b) →
              ∀ t ∈ ts, ¬ SBI.termSatisfiedBy (blockRestrict ω) t := by
          intro ω hbad t ht hsat
          apply hbad
          refine ⟨DecisionTree.leaf true, Nat.zero_le _, fun x => ?_⟩
          simp only [DecisionTree.eval_leaf]
          symm
          rw [DNF.eval_eq_true_iff]
          exact ⟨t, hts_sub t ht, (Term.eval_eq_true_iff _ t).2 fun l hl =>
            PartialAssignment.fill_of_eq_some (hsat l hl) x⟩
        have h1 := SBI.prodProb_mono hbad_sub
        have h2 := blockProb_forall_not_termSatBy_le hj ts
          (fun t ht => hF'spec t (hts_sub t ht)) hts_pw
        have hm : b * (2 * (k + 1)) ^ (j + 1) ≤ ts.length := by
          simp only [xorCover] at hts_len
          exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.succ_pos j)
        have hq_le1 : (1 / (2 * (k + 1) : ℝ)) ^ (j + 1) ≤ 1 :=
          pow_le_one₀ (by positivity)
            (by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
        have hexp1 : (1 - (1 / (2 * (k + 1) : ℝ)) ^ (j + 1)) ^ ts.length ≤
            Real.exp (-(ts.length : ℝ) * (1 / (2 * (k + 1) : ℝ)) ^ (j + 1)) := by
          have hbase := Real.add_one_le_exp (-((1 / (2 * (k + 1) : ℝ)) ^ (j + 1)))
          calc (1 - (1 / (2 * (k + 1) : ℝ)) ^ (j + 1)) ^ ts.length
              ≤ (Real.exp (-((1 / (2 * (k + 1) : ℝ)) ^ (j + 1)))) ^ ts.length :=
                pow_le_pow_left₀ (by linarith) (by linarith) ts.length
            _ = Real.exp (-(ts.length : ℝ) * (1 / (2 * (k + 1) : ℝ)) ^ (j + 1)) := by
                rw [← Real.exp_natCast_mul]; ring_nf
        have hexp2 : Real.exp (-(ts.length : ℝ) * (1 / (2 * (k + 1) : ℝ)) ^ (j + 1)) ≤
            Real.exp (-(b : ℝ)) := by
          apply Real.exp_le_exp.2
          have hmR : (b : ℝ) * (2 * (k + 1 : ℝ)) ^ (j + 1) ≤ (ts.length : ℝ) := by
            exact_mod_cast hm
          have hpos : (0 : ℝ) < (2 * (k + 1 : ℝ)) ^ (j + 1) := by positivity
          have hdiv : (b : ℝ) ≤ (ts.length : ℝ) * (1 / (2 * (k + 1) : ℝ)) ^ (j + 1) := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
            exact hmR
          linarith
        exact h1.trans (h2.trans (hexp1.trans (hexp2.trans (SBI.exp_neg_nat_le_half_pow b))))
      · -- Case 2: Small block-cover `B` with `B.card ≤ xorCover k (j + 1) b`.
        let b' := b + (k + 1) * xorCover k (j + 1) b
        have hbad_sub : ∀ ω : V → BlockSample k,
            ¬ SBI.HasShallowTree F' (blockRestrict ω) (xorHeight k (j + 1) b) →
              ∃ α : B → Fin (k + 1) → Bool,
                ¬ SBI.HasShallowTree (substBlocks F' B α) (blockRestrict ω) (xorHeight k j b') := by
          intro ω hbad
          by_contra hall
          push Not at hall
          apply hbad
          choose T hTd hTc using hall
          let leafTree : (V → Fin (k + 1) → Bool) → DecisionTree (V × Fin (k + 1)) Bool :=
            fun acc => T fun v => acc v.val
          let Tbig := queryBlocks ω B.toList leafTree (fun _ _ => false)
          refine ⟨Tbig, ?_, fun x => ?_⟩
          · calc Tbig.depth ≤ B.toList.length + xorHeight k j b' :=
                  depth_queryBlocks_le ω _ B.toList leafTree _ fun acc => hTd (fun v => acc v.val)
              _ = B.card + xorHeight k j b' := by rw [Finset.length_toList]
              _ ≤ xorCover k (j + 1) b + xorHeight k j b' := Nat.add_le_add_right hBcard _
              _ = xorHeight k (j + 1) b := rfl
          · obtain ⟨α, hαL, -, hev⟩ :=
              eval_queryBlocks ω B.toList leafTree (fun _ _ => false) x
            rw [hev]
            dsimp only [leafTree]
            rw [hTc (fun v => α v.val) x]
            exact eval_substBlocks F' B (fun v => α v.val) fun v hv r =>
              (hαL v (Finset.mem_toList.2 hv) r).symm
        have h1 := SBI.prodProb_mono hbad_sub
        have h2 := SBI.prodProb_exists_le
          (fun (α : B → Fin (k + 1) → Bool) ω =>
            ¬ SBI.HasShallowTree (substBlocks F' B α) (blockRestrict ω) (xorHeight k j b'))
        have h3 : ∑ α : B → Fin (k + 1) → Bool,
            blockProb (fun ω =>
              ¬ SBI.HasShallowTree (substBlocks F' B α) (blockRestrict ω) (xorHeight k j b')) ≤
            ∑ _α : B → Fin (k + 1) → Bool, (1 / 2 : ℝ) ^ b' := by
          refine Finset.sum_le_sum fun α _ => ?_
          exact blockSwitching_prob_le k j (by omega) b' (substBlocks F' B α)
            (substBlocks_termWidth_le (fun t ht => (hF'spec t ht).2) hBcov α)
        have h4 : ∑ _α : B → Fin (k + 1) → Bool, (1 / 2 : ℝ) ^ b' ≤ (1 / 2 : ℝ) ^ b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, ← pow_mul]
          have hpow : ((2 ^ ((k + 1) * B.card) : ℕ) : ℝ) ≤
              (2 : ℝ) ^ ((k + 1) * xorCover k (j + 1) b) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left (k + 1) hBcard)
          calc ((2 ^ ((k + 1) * B.card) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b'
              ≤ (2 : ℝ) ^ ((k + 1) * xorCover k (j + 1) b) *
                  (1 / 2 : ℝ) ^ (b + (k + 1) * xorCover k (j + 1) b) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = (1 / 2 : ℝ) ^ b := by
                rw [pow_add, one_div, inv_pow, inv_pow, ← mul_assoc,
                  mul_comm ((2 : ℝ) ^ _), mul_assoc,
                  mul_inv_cancel₀ (by positivity), mul_one]
        exact h1.trans (h2.trans (h3.trans h4))

/-! ### Section 5: Exponential `Res(k)` lower bound & strict infinite `Res(k) ⊊ Res(k + 1)` -/

/-- **Parametric DAG-like `Res(k)` lower bound on `xorLiftCNF k φ`**: if `φ` is a `w`-CNF
admitting a `W`-pebble `DuplicatorStrategy` with `max w (3 * xorHeight k k b) < W`, then every
DAG-like `Res(k)` refutation of `xorLiftCNF k φ` has size at least `2 ^ b`. -/
theorem resK_size_lower_bound_xorLiftCNF {V : Type*} [Finite V] [DecidableEq V]
    {k w W b s : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) (S : CNF.DuplicatorStrategy φ W)
    (hdepth : max w (3 * xorHeight k k b) < W)
    (href : ResK.RefutableInSize k (xorLiftCNF k φ) s) :
    2 ^ b ≤ s := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ls, hpf, hbot, hlen⟩ := href
  by_contra hlt
  have hls_lt : ls.length < 2 ^ b := by omega
  have hunion :
      blockProb (fun ω : V → BlockSample k =>
          ∃ F ∈ ls, ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k k b)) < 1 := by
    have h1 := SBI.prodProb_list_exists_le ls
      (fun F (ω : V → BlockSample k) =>
        ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k k b))
    have hterm : ∀ F ∈ ls,
        blockProb (fun ω : V → BlockSample k =>
          ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k k b)) ≤ (1 / 2 : ℝ) ^ b :=
      fun F hF => blockSwitching_prob_le k k le_rfl b F (hpf.termWidth_le F hF)
    have h2 : (ls.map fun F =>
        blockProb (fun ω : V → BlockSample k =>
          ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k k b))).sum ≤
        (ls.length : ℝ) * (1 / 2 : ℝ) ^ b := by
      clear h1 hpf hbot hlen hls_lt
      induction ls with
      | nil => simp
      | cons F rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hF := hterm F List.mem_cons_self
        have hrest := ih (fun G hG => hterm G (List.mem_cons_of_mem F hG))
        linarith
    have h3 : (ls.length : ℝ) * (1 / 2 : ℝ) ^ b < 1 := by
      have hlsR : (ls.length : ℝ) < ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hls_lt
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      simpa using hlsR
    exact (h1.trans h2).trans_lt h3
  have hex : ∃ ω : V → BlockSample k,
      ∀ F ∈ ls, SBI.HasShallowTree F (blockRestrict ω) (xorHeight k k b) := by
    by_contra hnone
    push Not at hnone
    have hall : blockProb (fun ω : V → BlockSample k =>
        ∃ F ∈ ls, ¬ SBI.HasShallowTree F (blockRestrict ω) (xorHeight k k b)) = 1 :=
      SBI.prodProb_eq_one_of_forall hnone
    linarith
  obtain ⟨ω, hω⟩ := hex
  have hwid := ResK.exists_refutableInWidth_restrictBy_of_decisionTree hpf hbot
    (fun c' hc' => width_le_of_mem_restrictBy_xorLiftCNF hw ω hc') hω
  have hlb := le_of_refutableInWidth_restrictBy_xorLiftCNF S ω hwid
  omega

/-- The explicit separating `(3 * (k + 1))`-CNF family: the `(k + 1)`-ary XOR lift of the
Bonet–Galesi `3`-CNF extended ordering principle `EGT_n`. -/
@[expose] def resKHierarchyCNF (k n : ℕ) : CNF (CNF.OrdExtVar n × Fin (k + 1)) :=
  xorLiftCNF k (CNF.orderingExt n)

/-- Cubic coefficient for the `Res(k + 1)` refutation size of `resKHierarchyCNF k n`. -/
@[expose] def resKUpperConst (k : ℕ) : ℕ :=
  5 * resKLiftFactor k 3

theorem not_satisfiable_resKHierarchyCNF {k n : ℕ} (hn : 1 ≤ n) :
    ¬ (resKHierarchyCNF k n).Satisfiable :=
  not_satisfiable_xorLiftCNF k (CNF.not_satisfiable_orderingExt hn)

theorem width_le_resKHierarchyCNF (k n : ℕ) {c : Clause (CNF.OrdExtVar n × Fin (k + 1))}
    (hc : c ∈ resKHierarchyCNF k n) : c.width ≤ 3 * (k + 1) :=
  width_le_of_mem_xorLiftCNF (fun _ h => CNF.length_le_three_of_mem_orderingExt h) hc

theorem length_resKHierarchyCNF_le (k n : ℕ) :
    (resKHierarchyCNF k n).length ≤ 2 ^ (3 * k) * (CNF.orderingExt n).length :=
  length_xorLiftCNF_le fun _ h => CNF.length_le_three_of_mem_orderingExt h

/-- Every variable `(v, r)` occurring in `xorLiftCNF k φ` comes from a variable `v` of `φ`. -/
theorem card_vars_xorLiftCNF_le {V : Type*} [DecidableEq V] (k : ℕ) (φ : CNF V) :
    (xorLiftCNF k φ).vars.toFinset.card ≤ (k + 1) * φ.vars.toFinset.card := by
  have hmem_clause : ∀ {c : Clause V} {d : Clause (V × Fin (k + 1))}
      {l : Literal (V × Fin (k + 1))},
      d ∈ xorLiftClause k c → l ∈ d → ∃ l' ∈ c, l'.1 = l.1.1 := by
    intro c
    induction c with
    | nil =>
      intro d l hd hl
      simp only [xorLiftClause, List.mem_singleton] at hd
      subst hd; simp at hl
    | cons l₀ rest ih =>
      intro d l hd hl
      simp only [xorLiftClause, List.mem_flatMap, List.mem_map] at hd
      obtain ⟨a, -, d', hd', rfl⟩ := hd
      rcases List.mem_append.1 hl with hfb | hd'l
      · simp only [forbidBlock, List.mem_map, List.mem_finRange, true_and] at hfb
        obtain ⟨r, rfl⟩ := hfb
        exact ⟨l₀, List.mem_cons_self, rfl⟩
      · obtain ⟨l', hl', heq⟩ := ih hd' hd'l
        exact ⟨l', List.mem_cons_of_mem l₀ hl', heq⟩
  have hsub : (xorLiftCNF k φ).vars.toFinset ⊆
      φ.vars.toFinset ×ˢ (Finset.univ : Finset (Fin (k + 1))) := by
    intro p hp
    simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten] at hp
    obtain ⟨l, ⟨d, hd, hld⟩, rfl⟩ := hp
    obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.1 hd
    obtain ⟨l', hl', heq⟩ := hmem_clause hd' hld
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten]
    exact ⟨l', ⟨c, hc, hl'⟩, heq⟩
  calc (xorLiftCNF k φ).vars.toFinset.card
      ≤ (φ.vars.toFinset ×ˢ (Finset.univ : Finset (Fin (k + 1)))).card := Finset.card_le_card hsub
    _ = φ.vars.toFinset.card * (k + 1) := by simp
    _ = (k + 1) * φ.vars.toFinset.card := Nat.mul_comm _ _

/-- `resKHierarchyCNF k n` mentions at most `2 * (k + 1) * n ^ 2` distinct variables. -/
theorem card_vars_resKHierarchyCNF_le (k n : ℕ) :
    (resKHierarchyCNF k n).vars.toFinset.card ≤ 2 * (k + 1) * n ^ 2 := by
  calc (resKHierarchyCNF k n).vars.toFinset.card
      ≤ (k + 1) * (CNF.orderingExt n).vars.toFinset.card := card_vars_xorLiftCNF_le k _
    _ ≤ (k + 1) * (2 * n ^ 2) := Nat.mul_le_mul_left _ (CNF.card_vars_orderingExt_le n)
    _ = 2 * (k + 1) * n ^ 2 := by ring

/-- **`O_k(n³)` `Res(k + 1)` upper bound** on `resKHierarchyCNF k n`. -/
theorem refutableInSize_resKHierarchyCNF {k n : ℕ} (hn : 1 ≤ n) :
    ResK.RefutableInSize (k + 1) (resKHierarchyCNF k n) (resKUpperConst k * n ^ 3) := by
  have h := refutableInSize_xorLiftCNF_of_res1 (k := k) (w := 3)
    (fun _ hc => CNF.length_le_three_of_mem_orderingExt hc) (CNF.refutableInSize_orderingExt hn)
  simpa [resKHierarchyCNF, resKUpperConst, mul_assoc, mul_left_comm, mul_comm] using h

/-- **Exponential `2 ^ Ω_k(n)` DAG-like `Res(k)` size lower bound** on `resKHierarchyCNF k n`. -/
theorem resKHierarchyCNF_resK_size_ge {k n s : ℕ} (hn : 8 ≤ n)
    (href : ResK.RefutableInSize k (resKHierarchyCNF k n) s) :
    2 ^ ((n / 2 - 1) / (3 * xorHeightConst k)) ≤ s := by
  let b := (n / 2 - 1) / (3 * xorHeightConst k)
  have h3h : 3 * xorHeight k k b < n / 2 := by
    have h1 := xorHeight_le k b
    have h2 : 3 * xorHeight k k b ≤ b * (3 * xorHeightConst k) := by nlinarith
    have h3 : b * (3 * xorHeightConst k) ≤ n / 2 - 1 := Nat.div_mul_le_self _ _
    omega
  have hdepth : max 3 (3 * xorHeight k k b) < n / 2 := max_lt (by omega) h3h
  exact resK_size_lower_bound_xorLiftCNF
    (fun _ hc => CNF.length_le_three_of_mem_orderingExt hc)
    (CNF.orderingExtStrategy n) hdepth href

/-- **Strict infinite exponential `Res(k) ⊊ Res(k + 1)` hierarchy theorem**: for every `k : ℕ`
and `n ≥ 8`, `resKHierarchyCNF k n` is an explicit unsatisfiable `(3 * (k + 1))`-CNF that admits
a cubic-in-`n` DAG-like `Res(k + 1)` refutation (`≤ resKUpperConst k * n ^ 3` lines), while every
DAG-like `Res(k)` refutation requires exponential size at least
`2 ^ ((n / 2 - 1) / (3 * xorHeightConst k))`. The genuine non-vacuous hierarchy starts at
`1 ≤ k` (where `Res(k)` is complete); at the degenerate `k = 0` level, `Res(0)` cannot refute any
CNF without the empty clause, so `ResK.RefutableInSize 0 (resKHierarchyCNF 0 n) s` is false and
the lower-bound conjunct holds vacuously. -/
theorem resK_strict_hierarchy_exponential {k n : ℕ} (hn : 8 ≤ n) :
    ¬ (resKHierarchyCNF k n).Satisfiable ∧
    (∀ c ∈ resKHierarchyCNF k n, c.width ≤ 3 * (k + 1)) ∧
    ResK.RefutableInSize (k + 1) (resKHierarchyCNF k n) (resKUpperConst k * n ^ 3) ∧
    ∀ s, ResK.RefutableInSize k (resKHierarchyCNF k n) s →
      2 ^ ((n / 2 - 1) / (3 * xorHeightConst k)) ≤ s :=
  ⟨not_satisfiable_resKHierarchyCNF (by omega),
    fun _ hc => width_le_resKHierarchyCNF k n hc,
    refutableInSize_resKHierarchyCNF (by omega),
    fun _ href => resKHierarchyCNF_resK_size_ge hn href⟩

/-- **Explicit `k = 1` exponential separation between canonical Resolution and `Res(2)`**: for
every `n ≥ 8`, `resKHierarchyCNF 1 n` is an unsatisfiable `6`-CNF admitting an `O(n³)` `Res(2)`
refutation while every canonical resolution refutation of size `s` satisfies
`2 ^ ((n / 2 - 1) / 108) ≤ 3 * s`. -/
theorem resolution_vs_res2_exponential_separation {n : ℕ} (hn : 8 ≤ n) :
    ¬ (resKHierarchyCNF 1 n).Satisfiable ∧
    (∀ c ∈ resKHierarchyCNF 1 n, c.width ≤ 6) ∧
    ResK.RefutableInSize 2 (resKHierarchyCNF 1 n) (resKUpperConst 1 * n ^ 3) ∧
    ∀ s, (resKHierarchyCNF 1 n).RefutableInSize s →
      2 ^ ((n / 2 - 1) / 108) ≤ 3 * s := by
  have hC : 3 * xorHeightConst 1 = 108 := by decide
  refine ⟨not_satisfiable_resKHierarchyCNF (by omega),
    fun _ hc => width_le_resKHierarchyCNF 1 n hc,
    refutableInSize_resKHierarchyCNF (by omega),
    fun s href => ?_⟩
  rw [← hC]
  exact resKHierarchyCNF_resK_size_ge hn href.toResK

private lemma exists_nat_pow_lt_two_pow (A d : ℕ) (hA : 1 ≤ A) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (A * (m + 1)) ^ d < 2 ^ m := by
  have hlim : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℝ) ^ d) / (2 : ℝ) ^ m)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
    have hshift : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (m + 1))
        Filter.atTop (nhds 0) := h0.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul (2 : ℝ)
    simp only [mul_zero] at hmul
    refine hmul.congr fun m => ?_
    rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast; rfl
  have hposA : (0 : ℝ) < ((A : ℝ) ^ d)⁻¹ := by positivity
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hposA))
  refine ⟨m₀, fun m hm => ?_⟩
  have hlt := hm₀ m hm
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hAd_pos : (0 : ℝ) < (A : ℝ) ^ d := by positivity
  have hR : ((A : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ d < (2 : ℝ) ^ m := by
    rw [mul_pow]
    rw [div_lt_iff₀ h2m_pos] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hAd_pos
    have hcancel : (A : ℝ) ^ d * (((A : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ m) = (2 : ℝ) ^ m := by
      rw [← mul_assoc, mul_inv_cancel₀ hAd_pos.ne', one_mul]
    rw [hcancel] at hmul
    simpa [Nat.cast_add, Nat.cast_one] using hmul
  exact_mod_cast hR

/-- **Superpolynomial `Res(k) ⊊ Res(k + 1)` hierarchy separation**: for every `k : ℕ` and every
polynomial degree `d : ℕ`, for all sufficiently large `n`, `resKHierarchyCNF k n` has a cubic
`Res(k + 1)` refutation (`≤ resKUpperConst k * n ^ 3`) yet no DAG-like `Res(k)` refutation of
size `≤ n ^ d`. As in `resK_strict_hierarchy_exponential`, the non-vacuous levels are `1 ≤ k`
(at the degenerate `k = 0` level, `Res(0)` refutes no non-empty-clause CNF). -/
theorem resK_strict_hierarchy_superpolynomial (k d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ¬ (resKHierarchyCNF k n).Satisfiable ∧
      (∀ c ∈ resKHierarchyCNF k n, c.width ≤ 3 * (k + 1)) ∧
      ResK.RefutableInSize (k + 1) (resKHierarchyCNF k n) (resKUpperConst k * n ^ 3) ∧
      ¬ ResK.RefutableInSize k (resKHierarchyCNF k n) (n ^ d) := by
  let D := 3 * xorHeightConst k
  have hDpos : 1 ≤ D := by
    have : 0 < D := by simp only [D, xorHeightConst]; positivity
    omega
  obtain ⟨m₀, hm₀⟩ := exists_nat_pow_lt_two_pow (2 * D + 4) d (by omega)
  refine ⟨max 8 (2 * (D * m₀ + 2)), fun n hn => ?_⟩
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hn
  refine ⟨not_satisfiable_resKHierarchyCNF (by omega),
    fun _ hc => width_le_resKHierarchyCNF k n hc,
    refutableInSize_resKHierarchyCNF (by omega),
    fun href => ?_⟩
  have hlb := resKHierarchyCNF_resK_size_ge hn8 href
  let m := (n / 2 - 1) / D
  have hm0 : m₀ ≤ m := by
    have h1 : 2 * (D * m₀ + 2) ≤ n := (le_max_right _ _).trans hn
    have h2 : D * m₀ ≤ n / 2 - 1 := by omega
    exact (Nat.le_div_iff_mul_le hDpos).2 (by linarith)
  have hn_ub : n ≤ (2 * D + 4) * (m + 1) := by
    have hdiv : n / 2 - 1 < D * (m + 1) := by
      have := Nat.lt_div_mul_add (a := n / 2 - 1) (b := D) hDpos
      have hmul : (n / 2 - 1) / D * D + D = D * (m + 1) := by
        simp only [m]; ring
      omega
    have h2n : n ≤ 2 * (n / 2) + 1 := by omega
    have hdiv' : n / 2 ≤ D * (m + 1) := by omega
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    nlinarith
  have hnd : n ^ d < 2 ^ m :=
    (Nat.pow_le_pow_left hn_ub d).trans_lt (hm₀ m hm0)
  exact absurd (hlb.trans_lt hnd) (lt_irrefl _)

end ResKHierarchy

end Cslib.Logic.PL
