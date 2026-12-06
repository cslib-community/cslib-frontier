/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.PermutationIndependentSet
public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.PartialETH

/-!
# MCSP and read-once nondeterministic branching programs

Syntactically read-once nondeterministic branching programs deciding the Minimum Circuit Size
Problem on truth tables of arity `6 n` with threshold `6 n - 1` have size at least `n ! / 4`
[Glinskih, Theorem 15][Glinskih2024] [GlinskihRiazanov2022], and there is one of size
`2 ^ (6 n (2 ⌈log₂ (12 n)⌉ + 4))` [Glinskih, Lemma 25][Glinskih2024]. Both bounds are
`2 ^ Θ(n log n)`, which is `N ^ Θ(log log N)` in the length `N = 2 ^ (6 n)` of the table. For
partial truth tables the lower bound is `n ! / 2`.

The size of a program of `NBP` is its number of contacts (`NBP.size`). The source's programs have
nodes that query a variable and unlabelled guessing nodes, and their size counts the nodes that do
not guess; such a program is an `NBP` that is querying (`NBP.IsQuerying`) with at most that many
nodes with contacts (`NBP.contactNodes`). In that measure the lower bounds are `n ! / 6` for
partial tables and `n ! / 8` for total ones, and the program of the upper bound is querying.

The lower bounds hold for both circuit measures of the library: all gates (`MCSP`,
`PartialMCSP`) and AND and OR gates alone (`PartialMCSP.BinaryGate`). The upper bounds are for
all gates.

* **Ilango's reduction is a substitution** [Glinskih, Theorem 21][Glinskih2024]. In the reduction
  from Bipartite Permutation Independent Set to partial MCSP [Ilango2020FOCS], each potential
  edge controls one entry of the table, and every other entry does not depend on the graph. So a
  read-once program for a problem on partial tables for which the reduction is correct gives one
  for the graph problem of at most the same size
  (`NBP.exists_isReadOnce_independentSet_of_forall_accepts_iff`), and the lower bound for that
  problem applies.
* **Total and partial tables** [Glinskih, Theorem 23][Glinskih2024]: a read-once program on total
  tables becomes one on partial tables by guessing an extension, and conversely by restriction,
  on the same nodes.
* **The threshold as part of the input** [Glinskih, Theorem 15][Glinskih2024]: fixing further
  input bits keeps a program read-once and does not increase its size, so the lower bound holds
  for any program that decides MCSP at threshold `6 n - 1` under some setting of further inputs.
* **Upper bound** [Glinskih, Lemma 25][Glinskih2024]: a program can try every function with a
  circuit of size at most `s`.

The bounds are stated for arities `6 n`, the arities the reduction produces.

## Main results

* `Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP`,
  `Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_binaryGate`: the
  lower bounds for partial truth tables.
* `Cslib.BranchingPrograms.NBP.factorial_le_four_mul_size_of_forall_accepts_iff_mcsp`,
  `Cslib.BranchingPrograms.NBP.factorial_le_four_mul_size_of_forall_accepts_iff_total_binaryGate`,
  `Cslib.BranchingPrograms.NBP.factorial_le_four_mul_size_of_forall_accepts_sumElim_iff_mcsp`:
  the lower bounds for total truth tables.
* `Cslib.BranchingPrograms.NBP.factorial_le_six_mul_contactNodes_of_forall_accepts_iff_partialMCSP`,
  `Cslib.BranchingPrograms.NBP.factorial_le_eight_mul_contactNodes_of_forall_accepts_iff_mcsp`:
  the lower bounds in the source's measure, the number of nodes with contacts of a querying
  program.
* `Cslib.BranchingPrograms.NBP.exists_isReadOnce_independentSet_of_forall_accepts_iff`: a program
  for partial MCSP gives one for Bipartite Permutation Independent Set.
* `Cslib.BranchingPrograms.NBP.accepts_toPartial_iff_mem_partialMCSP`,
  `Cslib.BranchingPrograms.NBP.accepts_toPartial_iff_mem_binaryGate`,
  `Cslib.BranchingPrograms.NBP.accepts_toTotal_iff_mem_mcsp`: total and partial tables.
* `Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_mcsp`,
  `Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_partialMCSP`,
  `Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_mcsp_linear`: the upper bounds.

## References

* [L. Glinskih, *Circuits and branching programs in meta-complexity*, Chapter 3][Glinskih2024]
* [L. Glinskih, A. Riazanov, *MCSP is hard for read-once nondeterministic branching
  programs*][GlinskihRiazanov2022]
* [R. Ilango, *Constant depth formula and partial function versions of MCSP are
  hard*][Ilango2020FOCS]
-/

public section

namespace Cslib.BranchingPrograms.NBP

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean BipartitePermutationGraph

variable {m n s k : ℕ}

/-! ### Ilango's reduction as a substitution -/

/-- The entry of Ilango's truth table that the potential edge `e` controls. -/
private def edgeEntry (e : BipartiteEdge n) : Fin (2 ^ (6 * n)) :=
  BitString.equivFin (6 * n) (PartialMCSP.packXYZ (PartialMCSP.antiUnitPair e.left.2 e.right.2)
    PartialMCSP.zeros2n (PartialMCSP.unitPair e.left.1 e.right.1))

/-- The truth table of Ilango's instance for the graph marked by `E`. -/
private def ilangoTable (E : BipartiteEdge n → Bool) : Fin (2 ^ (6 * n)) → Option Bool :=
  fun i => PartialMCSP.ilangoGamma (ofIndicator E) ((BitString.equivFin (6 * n)).symm i)

private theorem ilangoTable_edgeEntry (hn : 2 ≤ n) (E : BipartiteEdge n → Bool)
    (e : BipartiteEdge n) : ilangoTable E (edgeEntry e) = if E e then some true else none := by
  obtain ⟨⟨j, k⟩, ⟨j', k'⟩⟩ := e
  unfold ilangoTable edgeEntry
  rw [Equiv.symm_apply_apply]
  exact (PartialMCSP.ilangoGamma_packXYZ_antiUnitPair (G := ofIndicator E) hn j j' k k').trans
    (if_congr (mem_ofIndicator_snd_iff E j k j' k') rfl rfl)

private theorem ilangoTable_of_forall_ne (E : BipartiteEdge n → Bool) {i : Fin (2 ^ (6 * n))}
    (hi : ¬ ∃ e : BipartiteEdge n, edgeEntry e = i) :
    ilangoTable E i = ilangoTable (fun _ => false) i :=
  PartialMCSP.ilangoGamma_congr_of_forall_packXYZ_ne _ _ _ fun j j' k k' h =>
    hi ⟨⟨(j, k), (j', k')⟩,
      (congrArg (BitString.equivFin (6 * n)) h).trans (Equiv.apply_symm_apply _ _)⟩

open scoped Classical in
/-- The tests on the edge bits that replace a test of one entry of Ilango's table. -/
private noncomputable def reductionTests (p : Fin (2 ^ (6 * n)) × Option Bool) :
    List (Option (BipartiteEdge n × Bool)) :=
  if h : ∃ e : BipartiteEdge n, edgeEntry e = p.1 then
    match p.2 with
    | none => [some (h.choose, false)]
    | some true => [some (h.choose, true)]
    | some false => []
  else if p.2 = ilangoTable (fun _ : BipartiteEdge n => false) p.1 then [none] else []

private theorem exists_mem_reductionTests_iff (hn : 2 ≤ n) (E : BipartiteEdge n → Bool)
    (p : Fin (2 ^ (6 * n)) × Option Bool) :
    (∃ o ∈ reductionTests p, ∀ q ∈ o, E q.1 = q.2) ↔ ilangoTable E p.1 = p.2 := by
  classical
  by_cases h : ∃ e : BipartiteEdge n, edgeEntry e = p.1
  · have hv : ilangoTable E p.1 = if E h.choose then some true else none :=
      (congrArg (ilangoTable E) h.choose_spec).symm.trans (ilangoTable_edgeEntry hn E _)
    rw [reductionTests, dite_eq_left h, hv]
    generalize h.choose = e
    rcases p.2 with _ | _ | _ <;> cases he : E e <;> simp [he, -Prod.exists, -Prod.forall]
  · rw [reductionTests, dite_eq_right h, ilangoTable_of_forall_ne E h]
    split_ifs with hv
    · simp [hv]
    · simp [Ne.symm hv]

private theorem eq_edgeEntry_of_mem_reductionTests {p : Fin (2 ^ (6 * n)) × Option Bool}
    {q : BipartiteEdge n × Bool} (hq : some q ∈ reductionTests p) : p.1 = edgeEntry q.1 := by
  classical
  by_cases h : ∃ e : BipartiteEdge n, edgeEntry e = p.1
  · rw [reductionTests, dite_eq_left h] at hq
    have : q.1 = h.choose := by split at hq <;> simp_all
    rw [this, h.choose_spec]
  · rw [reductionTests, dite_eq_right h] at hq
    split_ifs at hq <;> simp at hq

private theorem countP_reductionTests_le (p : Fin (2 ^ (6 * n)) × Option Bool) :
    (reductionTests p).countP Option.isSome ≤ 1 := by
  classical
  by_cases h : ∃ e : BipartiteEdge n, edgeEntry e = p.1
  · rw [reductionTests, dite_eq_left h]
    split <;> simp
  · rw [reductionTests, dite_eq_right h]
    split_ifs <;> simp

/-- **Ilango's reduction as a substitution** [Glinskih, Theorem 21][Glinskih2024]: let `S` be a
set of partial instances for which Ilango's reduction is correct, as it is for `PartialMCSP` and
for `PartialMCSP.BinaryGate`. For `n ≥ 2`, a read-once program deciding `S` on tables of arity
`6 n` with threshold `6 n - 1` gives a read-once program on the same nodes, of at most the same
size, deciding Bipartite Permutation Independent Set with parameter `n`. -/
theorem exists_isReadOnce_independentSet_of_forall_accepts_iff (hn : 2 ≤ n)
    {S : Set PartialMCSP.Instance}
    (hS : ∀ G : BipartitePermutationGraph, 2 ≤ G.1 →
      (G ∈ BipartitePermutationIndependentSet ↔ PartialMCSP.ilangoInstance G ∈ S))
    {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k} (hP : P.IsReadOnce)
    (h : ∀ t, P.Accepts t ↔ (⟨6 * n, t, 6 * n - 1⟩ : PartialMCSP.Instance) ∈ S) :
    ∃ Q : NBP (BipartiteEdge n) Bool k, Q.IsReadOnce ∧ Q.size ≤ P.size ∧
      ∀ E, Q.Accepts E ↔ ofIndicator E ∈ BipartitePermutationIndependentSet := by
  refine ⟨P.mapTests reductionTests, hP.mapTests fun p p' q q' hq hq' e => ?_,
    (size_mapTests_le countP_reductionTests_le P).trans_eq (one_mul _), fun E => ?_⟩
  · rw [eq_edgeEntry_of_mem_reductionTests hq, eq_edgeEntry_of_mem_reductionTests hq', e]
  · rw [accepts_mapTests_of_forall (x := ilangoTable E) (exists_mem_reductionTests_iff hn E) P, h]
    exact (hS (ofIndicator E) hn).symm

private theorem factorial_le_two_mul_size_of_forall_accepts_iff_set (hn : 2 ≤ n)
    {S : Set PartialMCSP.Instance}
    (hS : ∀ G : BipartitePermutationGraph, 2 ≤ G.1 →
      (G ∈ BipartitePermutationIndependentSet ↔ PartialMCSP.ilangoInstance G ∈ S))
    {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k} (hP : P.IsReadOnce)
    (h : ∀ t, P.Accepts t ↔ (⟨6 * n, t, 6 * n - 1⟩ : PartialMCSP.Instance) ∈ S) :
    n.factorial ≤ 2 * P.size := by
  obtain ⟨Q, hQ, hs, h'⟩ := exists_isReadOnce_independentSet_of_forall_accepts_iff hn hS hP h
  exact (factorial_le_two_mul_size_of_forall_accepts_iff_independentSet (by omega) hQ h').trans
    (Nat.mul_le_mul_left 2 hs)

/-- **Partial MCSP is hard for read-once nondeterministic branching programs**
[Glinskih, Theorems 18 and 21][Glinskih2024]: for `n ≥ 2`, a read-once program deciding partial
MCSP on tables of arity `6 n` with threshold `6 n - 1` has `n ! ≤ 2 * size`. -/
theorem factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP (hn : 2 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k} (hP : P.IsReadOnce)
    (h : ∀ t, P.Accepts t ↔
      (⟨6 * n, t, 6 * n - 1⟩ : PartialMCSP.Instance) ∈ PartialMCSP) :
    n.factorial ≤ 2 * P.size :=
  factorial_le_two_mul_size_of_forall_accepts_iff_set hn
    (fun _ hG => PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem hG) hP h

/-- The same when only AND and OR gates count [Glinskih, Theorems 18 and 21][Glinskih2024]. -/
theorem factorial_le_two_mul_size_of_forall_accepts_iff_binaryGate (hn : 2 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k} (hP : P.IsReadOnce)
    (h : ∀ t, P.Accepts t ↔
      (⟨6 * n, t, 6 * n - 1⟩ : PartialMCSP.Instance) ∈ PartialMCSP.BinaryGate) :
    n.factorial ≤ 2 * P.size :=
  factorial_le_two_mul_size_of_forall_accepts_iff_set hn
    (fun _ hG =>
      PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoInstance_mem_binaryGate hG)
    hP h

/-! ### Total and partial truth tables -/

/-- **Guessing an extension** [Glinskih, Theorem 23][Glinskih2024]: if a read-once program decides
MCSP on tables of arity `m` with threshold `s`, then the program reading partial tables decides
partial MCSP. -/
theorem accepts_toPartial_iff_mem_partialMCSP {P : NBP (Fin (2 ^ m)) Bool k} (hP : P.IsReadOnce)
    (h : ∀ T, P.Accepts T ↔ (⟨m, T, s⟩ : MCSP.Instance) ∈ MCSP)
    (y : Fin (2 ^ m) → Option Bool) :
    P.toPartial.Accepts y ↔ (⟨m, y, s⟩ : PartialMCSP.Instance) ∈ PartialMCSP := by
  rw [accepts_toPartial_iff hP, PartialMCSP.mem_iff_exists_total_extension]
  refine (Equiv.exists_congr (MCSP.truthTable m) fun f => ?_).symm
  rw [h, MCSP.mk_truthTable_mem_iff]
  exact and_congr_left' PartialMCSP.Instance.agreesWith_iff_table

/-- **Guessing an extension** when only AND and OR gates count
[Glinskih, Theorem 23][Glinskih2024]. -/
theorem accepts_toPartial_iff_mem_binaryGate {P : NBP (Fin (2 ^ m)) Bool k} (hP : P.IsReadOnce)
    (h : ∀ T, P.Accepts T ↔
      (⟨m, fun i => some (T i), s⟩ : PartialMCSP.Instance) ∈ PartialMCSP.BinaryGate)
    (y : Fin (2 ^ m) → Option Bool) :
    P.toPartial.Accepts y ↔ (⟨m, y, s⟩ : PartialMCSP.Instance) ∈ PartialMCSP.BinaryGate := by
  rw [accepts_toPartial_iff hP]
  constructor
  · rintro ⟨T, hT, hacc⟩
    obtain ⟨c, hc, ha⟩ := (h T).1 hacc
    rw [PartialMCSP.Instance.agreesWith_iff_table] at ha
    refine ⟨c, hc, PartialMCSP.Instance.agreesWith_iff_table.2 fun i b e => ?_⟩
    rw [← hT i b e]
    exact ha i (T i) rfl
  · rintro ⟨c, hc, ha⟩
    refine ⟨fun i => c.eval interpretation ((BitString.equivFin m).symm i) 0,
      fun i b e => PartialMCSP.Instance.agreesWith_iff_table.1 ha i b e,
      (h _).2 ⟨c, hc, PartialMCSP.Instance.agreesWith_iff_table.2 fun i b e => Option.some.inj e⟩⟩

/-- **Restriction to total tables** [Glinskih, Theorem 23][Glinskih2024]: if a program decides
partial MCSP on tables of arity `m` with threshold `s`, then its restriction to total tables
decides MCSP. -/
theorem accepts_toTotal_iff_mem_mcsp {Q : NBP (Fin (2 ^ m)) (Option Bool) k}
    (h : ∀ y, Q.Accepts y ↔ (⟨m, y, s⟩ : PartialMCSP.Instance) ∈ PartialMCSP)
    (T : Fin (2 ^ m) → Bool) :
    Q.toTotal.Accepts T ↔ (⟨m, T, s⟩ : MCSP.Instance) ∈ MCSP := by
  rw [accepts_toTotal, h, PartialMCSP.mem_iff_exists_total_extension]
  constructor
  · rintro ⟨f, hf, hc⟩
    obtain rfl : f = (MCSP.truthTable m).symm T := funext fun z => hf z _ rfl
    exact hc
  · exact fun hc => ⟨_, fun _ _ e => Option.some.inj e, hc⟩

/-! ### Lower bounds for MCSP -/

/-- **MCSP is hard for read-once nondeterministic branching programs**
[Glinskih, Theorem 15][Glinskih2024]: for `n ≥ 2`, a read-once program deciding MCSP on truth
tables of arity `6 n` with threshold `6 n - 1` has `n ! ≤ 4 * size`, so its size is
`2 ^ Ω(n log n)`. -/
theorem factorial_le_four_mul_size_of_forall_accepts_iff_mcsp (hn : 2 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) Bool k} (hP : P.IsReadOnce)
    (h : ∀ T, P.Accepts T ↔ (⟨6 * n, T, 6 * n - 1⟩ : MCSP.Instance) ∈ MCSP) :
    n.factorial ≤ 4 * P.size := by
  refine (factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP hn hP.toPartial
    (accepts_toPartial_iff_mem_partialMCSP hP h)).trans ?_
  have := size_toPartial_le P
  omega

/-- The same when only AND and OR gates count [Glinskih, Theorem 15][Glinskih2024]. -/
theorem factorial_le_four_mul_size_of_forall_accepts_iff_total_binaryGate (hn : 2 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) Bool k} (hP : P.IsReadOnce)
    (h : ∀ T, P.Accepts T ↔
      (⟨6 * n, fun i => some (T i), 6 * n - 1⟩ : PartialMCSP.Instance) ∈ PartialMCSP.BinaryGate) :
    n.factorial ≤ 4 * P.size := by
  refine (factorial_le_two_mul_size_of_forall_accepts_iff_binaryGate hn hP.toPartial
    (accepts_toPartial_iff_mem_binaryGate hP h)).trans ?_
  have := size_toPartial_le P
  omega

/-- **The threshold as part of the input** [Glinskih, Theorem 15][Glinskih2024]: for `n ≥ 2`, if a
read-once program reads a truth table of arity `6 n` and further inputs, and under some setting `z`
of the further inputs decides MCSP with threshold `6 n - 1`, then `n ! ≤ 4 * size`. In particular
this applies to every encoding of the threshold as further input bits. -/
theorem factorial_le_four_mul_size_of_forall_accepts_sumElim_iff_mcsp (hn : 2 ≤ n) {κ : Type*}
    (z : κ → Bool) {P : NBP (Fin (2 ^ (6 * n)) ⊕ κ) Bool k} (hP : P.IsReadOnce)
    (h : ∀ T, P.Accepts (Sum.elim T z) ↔ (⟨6 * n, T, 6 * n - 1⟩ : MCSP.Instance) ∈ MCSP) :
    n.factorial ≤ 4 * P.size := by
  classical
  -- fix the further inputs
  set τ : (Fin (2 ^ (6 * n)) ⊕ κ) × Bool → List (Option (Fin (2 ^ (6 * n)) × Bool)) :=
    fun p => p.1.elim (fun i => [some (i, p.2)]) fun j => if z j = p.2 then [none] else [] with hτ
  have key : ∀ p q, some q ∈ τ p → p.1 = Sum.inl q.1 := by
    rintro ⟨i | j, b⟩ q hq
    · simp only [hτ, Sum.elim_inl, List.mem_singleton, Option.some.injEq] at hq
      rw [hq]
    · simp only [hτ, Sum.elim_inr] at hq
      split_ifs at hq <;> simp at hq
  have hQ : (P.mapTests τ).IsReadOnce := hP.mapTests fun p p' q q' hq hq' e => by
    rw [key p q hq, key p' q' hq', e]
  have hsize : (P.mapTests τ).size ≤ P.size := by
    refine (size_mapTests_le (k := 1) (fun p => ?_) P).trans_eq (one_mul _)
    obtain ⟨i | j, b⟩ := p
    · simp [hτ]
    · simp only [hτ, Sum.elim_inr]
      split_ifs <;> simp
  have hacc : ∀ T, (P.mapTests τ).Accepts T ↔ P.Accepts (Sum.elim T z) := fun T => by
    refine accepts_mapTests_of_forall (fun p => ?_) P
    obtain ⟨i | j, b⟩ := p
    · simp only [hτ, Sum.elim_inl, List.mem_singleton, exists_eq_left, Option.mem_def,
        Option.some.injEq, forall_eq']
    · simp only [hτ, Sum.elim_inr]
      split_ifs with hz <;> simp [hz]
  exact (factorial_le_four_mul_size_of_forall_accepts_iff_mcsp hn hQ
    fun T => (hacc T).trans (h T)).trans (Nat.mul_le_mul_left 4 hsize)

/-! ### The source's measure -/

/-- The lower bound for partial MCSP for querying programs, counting nodes
[Glinskih, Theorem 15][Glinskih2024]. -/
theorem factorial_le_six_mul_contactNodes_of_forall_accepts_iff_partialMCSP (hn : 2 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k} (hP : P.IsReadOnce) (hq : P.IsQuerying)
    (h : ∀ y, P.Accepts y ↔ (⟨6 * n, y, 6 * n - 1⟩ : PartialMCSP.Instance) ∈ PartialMCSP) :
    n.factorial ≤ 6 * P.contactNodes := by
  have h₁ := factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP hn hP h
  have h₂ := hq.size_le
  rw [Fintype.card_option, Fintype.card_bool] at h₂
  omega

/-- The lower bound for MCSP for querying programs, counting nodes
[Glinskih, Theorem 15][Glinskih2024]. -/
theorem factorial_le_eight_mul_contactNodes_of_forall_accepts_iff_mcsp (hn : 2 ≤ n)
    {P : NBP (Fin (2 ^ (6 * n))) Bool k} (hP : P.IsReadOnce) (hq : P.IsQuerying)
    (h : ∀ T, P.Accepts T ↔ (⟨6 * n, T, 6 * n - 1⟩ : MCSP.Instance) ∈ MCSP) :
    n.factorial ≤ 8 * P.contactNodes := by
  have h₁ := factorial_le_four_mul_size_of_forall_accepts_iff_mcsp hn hP h
  have h₂ := hq.size_le
  rw [Fintype.card_bool] at h₂
  omega

/-! ### Upper bounds -/

/-- **A program trying every small circuit** [Glinskih, Lemma 25][Glinskih2024]: MCSP on truth
tables of arity `m` with threshold `s` is decided by a read-once nondeterministic branching program
whose size is at most the number of functions allowed by
`Cslib.Circuits.Boolean.computableFunctionsLogBound`, times the length of the table. -/
theorem exists_isReadOnce_accepts_iff_mcsp (m s : ℕ) :
    ∃ (k : ℕ) (P : NBP (Fin (2 ^ m)) Bool k), P.IsReadOnce ∧
      P.size ≤ 2 ^ computableFunctionsLogBound m s * 2 ^ m ∧ P.IsQuerying ∧
      ∀ T, P.Accepts T ↔ (⟨m, T, s⟩ : MCSP.Instance) ∈ MCSP := by
  classical
  obtain ⟨k, P, hP, hs, hq, h⟩ := exists_isReadOnce_accepts_iff_mem
    ((Set.toFinite (computableFunctions m s)).toFinset.image (MCSP.truthTable m))
  refine ⟨k, P, hP, ?_, hq, fun T => ?_⟩
  · rw [hs, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_)
    rw [← Set.ncard_eq_toFinset_card _]
    exact card_computableFunctions_le_two_pow m s
  · simp only [h, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact MCSP.mk_truthTable_mem_iff_mem.2 hf
    · intro hT
      refine ⟨(MCSP.truthTable m).symm T, MCSP.mk_truthTable_mem_iff_mem.1 ?_,
        Equiv.apply_symm_apply _ _⟩
      rwa [Equiv.apply_symm_apply]

/-- The same for partial truth tables, with at most twice as many contacts
[Glinskih, Lemma 25 and Theorem 23][Glinskih2024]. -/
theorem exists_isReadOnce_accepts_iff_partialMCSP (m s : ℕ) :
    ∃ (k : ℕ) (P : NBP (Fin (2 ^ m)) (Option Bool) k), P.IsReadOnce ∧
      P.size ≤ 2 * (2 ^ computableFunctionsLogBound m s * 2 ^ m) ∧
      ∀ y, P.Accepts y ↔ (⟨m, y, s⟩ : PartialMCSP.Instance) ∈ PartialMCSP := by
  obtain ⟨k, P, hP, hs, -, h⟩ := exists_isReadOnce_accepts_iff_mcsp m s
  exact ⟨k, P.toPartial, hP.toPartial, (size_toPartial_le P).trans (Nat.mul_le_mul_left 2 hs),
    accepts_toPartial_iff_mem_partialMCSP hP h⟩

/-- **The lower bound is tight** [Glinskih, Theorem 15][Glinskih2024]: for `n ≥ 1`, MCSP on truth
tables of arity `6 n` with threshold `6 n - 1` is decided by a read-once nondeterministic branching
program of size at most `2 ^ (6 n (2 ⌈log₂ (12 n)⌉ + 4))`. -/
theorem exists_isReadOnce_accepts_iff_mcsp_linear (hn : 1 ≤ n) :
    ∃ (k : ℕ) (P : NBP (Fin (2 ^ (6 * n))) Bool k), P.IsReadOnce ∧
      P.size ≤ 2 ^ (6 * n * (2 * Nat.clog 2 (12 * n) + 4)) ∧ P.IsQuerying ∧
      ∀ T, P.Accepts T ↔ (⟨6 * n, T, 6 * n - 1⟩ : MCSP.Instance) ∈ MCSP := by
  obtain ⟨k, P, hP, hs, hq, h⟩ := exists_isReadOnce_accepts_iff_mcsp (6 * n) (6 * n - 1)
  refine ⟨k, P, hP, hs.trans_eq ?_, hq, h⟩
  rw [← pow_add, computableFunctionsLogBound, show 6 * n - 1 + 1 = 6 * n by omega,
    show 6 * n + (6 * n - 1) + 1 = 12 * n by omega]
  congr 1

end Cslib.BranchingPrograms.NBP
