/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Argon2.Spec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Parallel Black Pebbling, Depth-Robustness, and Cumulative Memory Complexity (CMC) for Argon2

This module formalizes the parallel black pebbling game and cumulative memory complexity (`CMC`,
also written `cc(P)` in [AlwenSerbinenko2015] and [AlwenBlocki2016]) on finite directed acyclic
graphs `DAG n`, proves the fundamental depth-robustness CMC lower bound, and constructs the exact
multi-lane, multi-pass memory-dependency DAG of RFC 9106 Argon2 (`argon2MemoryDAG` and
`argon2iMemoryDAG`) directly from `CslibFrontier.Crypto.Protocols.Argon2.Spec`.

## Main definitions

* `Cslib.Crypto.Protocols.Argon2.DAG`: a finite DAG on `Fin n` with topological predecessor sets
  (`u ∈ parents v → u < v`).
* `Cslib.Crypto.Protocols.Argon2.DAG.IsDirectedPath`, `DAG.Reaches`, `DAG.IsDepthRobust`:
  directed paths, reachability, and `(e, d)`-depth-robustness (every subset `S` of size `≤ e`
  leaves a directed path of at least `d` vertices disjoint from `S`).
* `Cslib.Crypto.Protocols.Argon2.IsParallelStep`, `ParallelPebbling`,
  `ParallelPebbling.cumulativeMemoryComplexity`, `ParallelPebbling.steps`: the parallel black
  pebbling game and cumulative memory complexity `∑_k |P_k|`.
* `Cslib.Crypto.Protocols.Argon2.ValidRefSchedule`, `argon2MemoryDAG`, `argon2iMemoryDAG`:
  the exact memory-dependency DAG of RFC 9106 Argon2 (linking each block to its lane predecessor,
  its reference block, and on passes `r > 0` its overwritten predecessor, feeding the final column
  into `finalSink`).
* `Cslib.Crypto.Protocols.Argon2.completeDAG`: the complete DAG on `Fin n` (concrete non-vacuity
  family).

## Main results

* `Cslib.Crypto.Protocols.Argon2.cmc_ge_of_depthRobust_sharp` and `cmc_ge_of_depthRobust`:
  if `G : DAG n` is `(e, d)`-depth-robust and every vertex reaches `targets`, then every parallel
  pebbling `P` of `(G, targets)` satisfies `(e + 1) * d ≤ P.cumulativeMemoryComplexity` (hence
  `e * d ≤ P.cumulativeMemoryComplexity`).
* `Cslib.Crypto.Protocols.Argon2.argon2_steps_lower_bound`: unconditional parallel-depth lower
  bound `t * q ≤ P.steps` for every valid Argon2 parameter set.
* `Cslib.Crypto.Protocols.Argon2.argon2_cmc_ge_total_blocks`: whenever `2 ≤ params.passes`, every
  block reaches `finalSink` and every parallel pebbling satisfies
  `t * m' + 1 ≤ P.cumulativeMemoryComplexity`.
* `Cslib.Crypto.Protocols.Argon2.argon2_cmc_ge_of_depthRobust`,
  `argon2i_cmc_ge_of_depthRobust`: whenever `argon2MemoryDAG` (or `argon2iMemoryDAG`) is
  `(e, d)`-depth-robust, every parallel pebbling has `CMC ≥ (e + 1) * d` (and `≥ e * d`).
* `Cslib.Crypto.Protocols.Argon2.completeDAG_isDepthRobust`, `argon2iMemoryDAG_small_depthRobust`:
  non-vacuity witnesses on `completeDAG` and on a concrete 2-pass Argon2i DAG.

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard Functions*,
  STOC 2015][AlwenSerbinenko2015].
* [J. Alwen and J. Blocki, *Efficiently Computing Data-Independent Memory-Hard Functions*,
  CRYPTO 2016][AlwenBlocki2016].
* [A. Biryukov, D. Dinu, D. Khovratovich, and S. Josefsson, *Argon2 Memory-Hard Function for
  Password Hashing and Proof-of-Work Applications*, RFC 9106, September 2021]
  [BiryukovDinuKhovratovich2021], Sections 3.2 and 3.4.
-/

public section

namespace Cslib.Crypto.Protocols.Argon2

open Finset

/-! ### Finite Directed Acyclic Graphs (`DAG n`) -/

/-- A finite directed acyclic graph on `n` vertices `Fin n`, topologically ordered so that every
incoming predecessor `u ∈ parents v` satisfies `u < v`. -/
structure DAG (n : ℕ) where
  /-- Incoming predecessor set of each vertex `v : Fin n`. -/
  parents : Fin n → Finset (Fin n)
  /-- Acyclicity via strict topological ordering: `u → v` implies `u < v`. -/
  acyclic : ∀ v : Fin n, ∀ u ∈ parents v, u < v

/-- A nonempty directed path in `G`: consecutive vertices satisfy
`path[i] ∈ G.parents path[i + 1]`. -/
@[expose] def DAG.IsDirectedPath {n : ℕ} (G : DAG n) (path : List (Fin n)) : Prop :=
  path ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < path.length),
    path[i]'(Nat.lt_of_succ_lt hi) ∈ G.parents (path[i + 1]'hi)

/-- Directed reachability in `G` (reflexive-transitive closure of the edge relation). -/
@[expose] def DAG.Reaches {n : ℕ} (G : DAG n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ G.parents y) u v

/-- A DAG `G` is `(e, d)`-depth-robust if removing any subset `S` of at most `e` vertices leaves a
directed path of at least `d` vertices disjoint from `S` ([AlwenBlocki2016]). -/
@[expose] def DAG.IsDepthRobust {n : ℕ} (G : DAG n) (e d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ e →
    ∃ path : List (Fin n), G.IsDirectedPath path ∧ (∀ v ∈ path, v ∉ S) ∧ d ≤ path.length

/-! ### Parallel Black Pebbling Game and Cumulative Memory Complexity -/

/-- One legal parallel black-pebbling transition `C → D`: any vertex newly pebbled (`v ∈ D \ C`)
must have all of its predecessors already pebbled in `C`. Pebbles may be removed arbitrarily. -/
@[expose] def IsParallelStep {n : ℕ} (G : DAG n) (C D : Finset (Fin n)) : Prop :=
  ∀ v ∈ D, v ∉ C → G.parents v ⊆ C

/-- A legal parallel black pebbling of `G` reaching target set `targets` ([AlwenBlocki2016]):
starts from `∅`, advances via legal parallel steps, and ends with `targets` pebbled. -/
structure ParallelPebbling {n : ℕ} (G : DAG n) (targets : Finset (Fin n)) where
  /-- Sequence of pebble configurations `P₀, P₁, …, P_T`. -/
  configs : List (Finset (Fin n))
  /-- The sequence contains at least the initial configuration `P₀`. -/
  nonempty : configs ≠ []
  /-- Starts from the empty configuration `P₀ = ∅`. -/
  init_empty : configs.head nonempty = ∅
  /-- Every consecutive transition is a legal parallel pebbling step. -/
  valid_steps : ∀ (i : ℕ) (hi : i + 1 < configs.length),
    IsParallelStep G (configs[i]'(Nat.lt_of_succ_lt hi)) (configs[i + 1]'hi)
  /-- All target vertices are pebbled in the final configuration `P_T`. -/
  targets_pebbled : targets ⊆ configs.getLast nonempty

/-- Number of parallel steps `T = configs.length - 1` of a parallel pebbling. -/
@[expose] def ParallelPebbling.steps {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) : ℕ :=
  P.configs.length - 1

/-- Cumulative memory complexity `CMC(P) = ∑_k |P_k|` of a parallel pebbling. -/
@[expose] def ParallelPebbling.cumulativeMemoryComplexity {n : ℕ} {G : DAG n}
    {targets : Finset (Fin n)} (P : ParallelPebbling G targets) : ℕ :=
  (P.configs.map Finset.card).sum

/-- The configuration list of any parallel pebbling has positive length. -/
theorem ParallelPebbling.length_pos {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) : 0 < P.configs.length :=
  List.length_pos_of_ne_nil P.nonempty

/-- The initial configuration `P.configs[0]` is empty. -/
@[simp, scoped grind =]
theorem ParallelPebbling.configs_zero {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) :
    P.configs[0]'P.length_pos = ∅ := by
  simpa [List.head_eq_getElem_zero] using P.init_empty

/-- Sum of a mapped list equals the `Fin`-indexed sum. -/
private theorem list_sum_map_eq_sum_fin {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l[i.val]'i.isLt) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

/-- Express `cumulativeMemoryComplexity` as a finite sum over `Fin P.configs.length`. -/
theorem ParallelPebbling.cmc_eq_sum {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) :
    P.cumulativeMemoryComplexity =
      ∑ i : Fin P.configs.length, (P.configs[i.val]'i.isLt).card :=
  list_sum_map_eq_sum_fin P.configs Finset.card

/-- Any vertex `v` pebbled at some step forces every predecessor `u ∈ G.parents v` to have been
pebbled at an earlier step. -/
private theorem pebbled_of_parent {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) {u v : Fin n} (huv : u ∈ G.parents v)
    (hv : ∃ k : ℕ, ∃ hk : k < P.configs.length, v ∈ P.configs[k]'hk) :
    ∃ j : ℕ, ∃ hj : j < P.configs.length, u ∈ P.configs[j]'hj := by
  classical
  let k0 := Nat.find hv
  obtain ⟨hk0_lt, hv_k0⟩ := Nat.find_spec hv
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have heq : k0 = 0 := by omega
    have hmem0 : v ∈ P.configs[0]'P.length_pos := by
      convert hv_k0 using 2; exact heq.symm
    rw [P.configs_zero] at hmem0
    exact Finset.notMem_empty v hmem0
  have hprev_lt : k0 - 1 < P.configs.length := by omega
  have hv_not_prev : v ∉ P.configs[k0 - 1]'hprev_lt := fun hmem =>
    Nat.find_min hv (show k0 - 1 < k0 by omega) ⟨hprev_lt, hmem⟩
  have hstep := P.valid_steps (k0 - 1) (by omega)
  have hv_succ : v ∈ P.configs[k0 - 1 + 1]'(by omega) := by
    convert hv_k0 using 2; omega
  exact ⟨k0 - 1, hprev_lt, hstep v hv_succ hv_not_prev huv⟩

/-- If `u` reaches `v` and `v` is pebbled at some step, then `u` is pebbled at some step. -/
theorem ParallelPebbling.pebbled_of_reaches {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) {u v : Fin n} (huv : G.Reaches u v)
    (hv : ∃ k : ℕ, ∃ hk : k < P.configs.length, v ∈ P.configs[k]'hk) :
    ∃ j : ℕ, ∃ hj : j < P.configs.length, u ∈ P.configs[j]'hj := by
  induction huv with
  | refl => exact hv
  | tail _ hstep ih => exact ih (pebbled_of_parent P hstep hv)

/-- Every target vertex is pebbled in the final configuration. -/
theorem ParallelPebbling.target_pebbled {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) {t : Fin n} (ht : t ∈ targets) :
    ∃ k : ℕ, ∃ hk : k < P.configs.length, t ∈ P.configs[k]'hk := by
  refine ⟨P.configs.length - 1, by have := P.length_pos; omega, ?_⟩
  have hmem := P.targets_pebbled ht
  rwa [List.getLast_eq_getElem] at hmem

/-- **Path Progress Lemma:** Along any directed path `path` whose vertices are all absent at step
`t0`, pebbling `path[k]` at step `t0 + s` requires `s ≥ k + 1`. -/
theorem ParallelPebbling.path_progress {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) {path : List (Fin n)} (hpath : G.IsDirectedPath path)
    {t0 : ℕ} (ht0 : t0 < P.configs.length)
    (habs : ∀ v ∈ path, v ∉ P.configs[t0]'ht0) :
    ∀ (k : ℕ) (hk : k < path.length) (s : ℕ) (hs : t0 + s < P.configs.length),
      path[k]'hk ∈ P.configs[t0 + s]'hs → k + 1 ≤ s := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk s hs hmem
    by_contra hle
    have hs0 : s = 0 := by omega
    subst hs0
    exact habs (path[0]'hk) (List.getElem_mem hk) (by simpa using hmem)
  | succ k ih =>
    intro hk s hs hmem
    have hex : ∃ m : ℕ, ∃ hm : t0 + m < P.configs.length, path[k + 1]'hk ∈ P.configs[t0 + m]'hm :=
      ⟨s, hs, hmem⟩
    let s' := Nat.find hex
    have hs'_le : s' ≤ s := Nat.find_min' hex ⟨hs, hmem⟩
    obtain ⟨hs'_lt, hmem'⟩ := Nat.find_spec hex
    have hs'_pos : 0 < s' := by
      by_contra h0
      have heq : s' = 0 := by omega
      have hmem0 : path[k + 1]'hk ∈ P.configs[t0]'ht0 := by
        convert hmem' using 2; omega
      exact habs (path[k + 1]'hk) (List.getElem_mem hk) hmem0
    have hprev_lt : t0 + (s' - 1) < P.configs.length := by omega
    have hnot_prev : path[k + 1]'hk ∉ P.configs[t0 + (s' - 1)]'hprev_lt := fun hm =>
      Nat.find_min hex (show s' - 1 < s' by omega) ⟨hprev_lt, hm⟩
    have hstep := P.valid_steps (t0 + (s' - 1)) (by omega)
    have hmem_succ : path[k + 1]'hk ∈ P.configs[t0 + (s' - 1) + 1]'(by omega) := by
      convert hmem' using 2; omega
    have hparent : path[k]'(Nat.lt_of_succ_lt hk) ∈ G.parents (path[k + 1]'hk) := hpath.2 k hk
    have hk_prev : path[k]'(Nat.lt_of_succ_lt hk) ∈ P.configs[t0 + (s' - 1)]'hprev_lt :=
      hstep (path[k + 1]'hk) hmem_succ hnot_prev hparent
    have hih := ih (Nat.lt_of_succ_lt hk) (s' - 1) hprev_lt hk_prev
    omega

/-- Any directed path whose endpoint reaches a target forces at least `path.length` parallel
steps. -/
theorem steps_ge_of_directedPath {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) {path : List (Fin n)} (hpath : G.IsDirectedPath path)
    {t : Fin n} (ht : t ∈ targets) (hreach : G.Reaches (path.getLast hpath.1) t) :
    path.length ≤ P.steps := by
  obtain ⟨k, hk, hmem⟩ := P.pebbled_of_reaches hreach (P.target_pebbled ht)
  have hlen : 0 < path.length := List.length_pos_of_ne_nil hpath.1
  have hmem' : path[path.length - 1]'(by omega) ∈ P.configs[0 + k]'(by simpa using hk) := by
    simpa [List.getLast_eq_getElem] using hmem
  have hprog := P.path_progress hpath P.length_pos
    (fun v _ => by rw [P.configs_zero]; exact Finset.notMem_empty v)
    (path.length - 1) (by omega) k (by simpa using hk) hmem'
  unfold ParallelPebbling.steps
  omega

/-- Every parallel pebbling has cumulative memory complexity at least the number of distinct
vertices reaching `targets`. -/
theorem cmc_ge_card_reaches {n : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) (A : Finset (Fin n))
    (hA : ∀ v ∈ A, ∃ t ∈ targets, G.Reaches v t) :
    A.card ≤ P.cumulativeMemoryComplexity := by
  rw [P.cmc_eq_sum]
  have hsub : A ⊆
      Finset.univ.biUnion (fun i : Fin P.configs.length => P.configs[i.val]'i.isLt) := by
    intro v hv
    obtain ⟨t, ht, hreach⟩ := hA v hv
    obtain ⟨k, hk, hmem⟩ := P.pebbled_of_reaches hreach (P.target_pebbled ht)
    exact Finset.mem_biUnion.2 ⟨⟨k, hk⟩, Finset.mem_univ _, hmem⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Helper: in the residue-class partition mod `d`, each residue union `S_r` must have cardinality
strictly greater than `e` whenever `G` is `(e, d)`-depth-robust and every vertex reaches
`targets`. -/
private theorem residue_union_gt_of_depthRobust {n e d : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) (hdr : G.IsDepthRobust e d)
    (hreach : ∀ v : Fin n, ∃ t ∈ targets, G.Reaches v t) (hd : 0 < d) (r : Fin d) :
    e + 1 ≤
      ((Finset.univ.filter (fun i : Fin P.configs.length => i.val % d = r.val)).biUnion
        (fun i => P.configs[i.val]'i.isLt)).card := by
  set I := Finset.univ.filter (fun i : Fin P.configs.length => i.val % d = r.val)
  set S := I.biUnion (fun i => P.configs[i.val]'i.isLt)
  by_contra hlt
  obtain ⟨path, hpath, hdisj, hdlen⟩ := hdr S (by omega)
  have hlast_idx : d - 1 < path.length := by omega
  let u := path[d - 1]'hlast_idx
  obtain ⟨t, ht, hru⟩ := hreach u
  obtain ⟨k, hk, hmem⟩ := P.pebbled_of_reaches hru (P.target_pebbled ht)
  have hk_ne_r : k % d ≠ r.val := fun heq =>
    hdisj u (List.getElem_mem hlast_idx)
      (Finset.mem_biUnion.2 ⟨⟨k, hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩, hmem⟩)
  let t0 := if k < r.val then 0 else ((k - r.val) / d) * d + r.val
  have hdm := Nat.div_add_mod (k - r.val) d
  rw [Nat.mul_comm] at hdm
  have hmod_lt : (k - r.val) % d < d := Nat.mod_lt _ hd
  have ht0_le : t0 ≤ k := by dsimp only [t0]; split_ifs <;> omega
  have hk_sub_lt : k - t0 < d := by dsimp only [t0]; split_ifs <;> omega
  have ht0_lt : t0 < P.configs.length := Nat.lt_of_le_of_lt ht0_le hk
  have habs : ∀ v ∈ path, v ∉ P.configs[t0]'ht0_lt := by
    intro v hv hvt0
    by_cases hkr : k < r.val
    · have ht0_eq : t0 = 0 := by simp [t0, hkr]
      simp [ht0_eq] at hvt0
    · have ht0_mod : t0 % d = r.val := by
        simp only [t0, hkr, ↓reduceIte]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      exact hdisj v hv (Finset.mem_biUnion.2
        ⟨⟨t0, ht0_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0_mod⟩, hvt0⟩)
  have hmem_shift : path[d - 1]'hlast_idx ∈ P.configs[t0 + (k - t0)]'(by omega) := by
    convert hmem using 2; omega
  have hprog := P.path_progress hpath ht0_lt habs (d - 1) hlast_idx (k - t0) (by omega) hmem_shift
  omega

/-- **Sharp Depth-Robustness Cumulative Memory Complexity Lower Bound** ([AlwenSerbinenko2015];
[AlwenBlocki2016]):
If `G : DAG n` is `(e, d)`-depth-robust and every vertex of `G` reaches some target in `targets`,
then every valid parallel black pebbling `P` of `(G, targets)` satisfies
`(e + 1) * d ≤ P.cumulativeMemoryComplexity`. -/
theorem cmc_ge_of_depthRobust_sharp {n e d : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) (hdr : G.IsDepthRobust e d)
    (hreach : ∀ v : Fin n, ∃ t ∈ targets, G.Reaches v t) :
    (e + 1) * d ≤ P.cumulativeMemoryComplexity := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hdpos : 0 < d := by omega
    rw [P.cmc_eq_sum]
    let f : Fin P.configs.length → Fin d := fun i => ⟨i.val % d, Nat.mod_lt _ hdpos⟩
    have hpart : ∑ i : Fin P.configs.length, (P.configs[i.val]'i.isLt).card =
        ∑ r : Fin d, ∑ i ∈ Finset.univ.filter (fun i => f i = r),
          (P.configs[i.val]'i.isLt).card :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpart]
    calc
      (e + 1) * d = ∑ _r : Fin d, (e + 1) := by
        simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ r : Fin d,
          ((Finset.univ.filter (fun i : Fin P.configs.length => f i = r)).biUnion
            (fun i => P.configs[i.val]'i.isLt)).card := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hfilt : Finset.univ.filter (fun i : Fin P.configs.length => f i = r) =
            Finset.univ.filter (fun i : Fin P.configs.length => i.val % d = r.val) := by
          ext i; simp [f, Fin.ext_iff]
        rw [hfilt]
        exact residue_union_gt_of_depthRobust P hdr hreach hdpos r
      _ ≤ ∑ r : Fin d, ∑ i ∈ Finset.univ.filter (fun i : Fin P.configs.length => f i = r),
          (P.configs[i.val]'i.isLt).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le

/-- **Depth-Robustness CMC Lower Bound (`e * d ≤ CMC`)** ([AlwenSerbinenko2015];
[AlwenBlocki2016]): immediate corollary of `cmc_ge_of_depthRobust_sharp`. -/
theorem cmc_ge_of_depthRobust {n e d : ℕ} {G : DAG n} {targets : Finset (Fin n)}
    (P : ParallelPebbling G targets) (hdr : G.IsDepthRobust e d)
    (hreach : ∀ v : Fin n, ∃ t ∈ targets, G.Reaches v t) :
    e * d ≤ P.cumulativeMemoryComplexity :=
  (Nat.mul_le_mul_right d (Nat.le_succ e)).trans (cmc_ge_of_depthRobust_sharp P hdr hreach)

/-! ### Exact Memory-Dependency DAG of RFC 9106 Argon2 -/

/-- A causal reference-block schedule `refFn pass slice lane idx` satisfying RFC 9106 Section 3.4.2
bounds and slicewise topological causality. -/
@[expose] def ValidRefSchedule (params : Argon2Params) (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) : Prop :=
  ∀ pass slice lane idx,
    pass < params.passes → slice < 4 → lane < params.lanes →
    idx < params.segmentLength → segmentStartIdx pass slice ≤ idx →
    let tgt := refFn pass slice lane idx
    tgt.lane < params.lanes ∧
    tgt.col < params.laneLength ∧
    (pass = 0 →
      tgt.col / params.segmentLength < slice ∨
        (tgt.col / params.segmentLength = slice ∧ tgt.lane = lane ∧
          tgt.col % params.segmentLength < idx)) ∧
    (0 < pass →
      tgt.col / params.segmentLength = slice →
        tgt.lane = lane ∧ tgt.col % params.segmentLength < idx)

/-- The RFC 9106 `Argon2i` data-independent schedule `dataIndependentRefTarget` satisfies
`ValidRefSchedule` for every valid parameter set. -/
theorem validRefSchedule_dataIndependent {params : Argon2Params} (hval : params.Valid) :
    ValidRefSchedule params (dataIndependentRefTarget params) := by
  intro pass slice lane idx _ hs hl hidx hstart
  unfold dataIndependentRefTarget
  have hb := mapIndices_bounds hval (pass := pass) (slice := slice) (idx := idx)
    (j1 := dataIndependentWord params pass slice lane idx % 0x100000000)
    (j2 := dataIndependentWord params pass slice lane idx / 0x100000000) hl
  have hc := mapIndices_causal hval (lane := lane)
    (j1 := dataIndependentWord params pass slice lane idx % 0x100000000)
    (j2 := dataIndependentWord params pass slice lane idx / 0x100000000) hs hidx hstart
  exact ⟨hb.1, hb.2, hc.1, hc.2⟩

/-- Total number of vertices in `argon2MemoryDAG`: `t * m'` block evaluations plus 1 finalization
sink `C`. -/
@[expose] def argon2DAGSize (params : Argon2Params) : ℕ :=
  params.passes * params.memoryBlocks + 1

/-- Slicewise topological index `((pass * 4 + slice) * p + lane) * seg + idx` of block
`(pass, slice, lane, idx)`. -/
@[expose] def argon2VertexVal (params : Argon2Params) (pass slice lane idx : ℕ) : ℕ :=
  ((pass * 4 + slice) * params.lanes + lane) * params.segmentLength + idx

/-- Product identity `params.passes * params.memoryBlocks = ((t * 4) * p) * seg`. -/
private theorem passes_mul_memoryBlocks_eq {params : Argon2Params} (hval : params.Valid) :
    params.passes * params.memoryBlocks =
      ((params.passes * 4) * params.lanes) * params.segmentLength := by
  have hlp := hval.lanes_pos
  rw [params.memoryBlocks_eq_lanes_mul_laneLength hlp,
    params.laneLength_eq_four_mul_segmentLength hlp]
  rw [Nat.mul_left_comm params.lanes 4 params.segmentLength]
  simp [Nat.mul_assoc]

/-- Bound: `argon2VertexVal` stays strictly below `t * m'`. -/
theorem argon2VertexVal_lt {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength) :
    argon2VertexVal params pass slice lane idx < params.passes * params.memoryBlocks := by
  rw [passes_mul_memoryBlocks_eq hval]
  unfold argon2VertexVal
  have h1 : pass * 4 + slice < params.passes * 4 := by omega
  have h2 : (pass * 4 + slice) * params.lanes + lane < (params.passes * 4) * params.lanes := by
    have : (pass * 4 + slice + 1) * params.lanes ≤ (params.passes * 4) * params.lanes :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have : ((pass * 4 + slice) * params.lanes + lane + 1) * params.segmentLength ≤
      ((params.passes * 4) * params.lanes) * params.segmentLength :=
    Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Strict lexicographic monotonicity of `argon2VertexVal`. -/
private theorem argon2VertexVal_lt_of_lex {params : Argon2Params}
    {p1 s1 l1 i1 p2 s2 l2 i2 : ℕ}
    (hs1 : s1 < 4) (hl1 : l1 < params.lanes) (hi1 : i1 < params.segmentLength)
    (hlex : p1 < p2 ∨ (p1 = p2 ∧ (s1 < s2 ∨ (s1 = s2 ∧ (l1 < l2 ∨ (l1 = l2 ∧ i1 < i2)))))) :
    argon2VertexVal params p1 s1 l1 i1 < argon2VertexVal params p2 s2 l2 i2 := by
  unfold argon2VertexVal
  have hstep : ∀ {a b : ℕ} {k x y : ℕ}, a < b → x < k → a * k + x < b * k + y := by
    intro a b k x y hab hxk
    have : (a + 1) * k ≤ b * k := Nat.mul_le_mul_right k hab
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rcases hlex with hp | ⟨rfl, hs | ⟨rfl, hl | ⟨rfl, hi⟩⟩⟩
  · exact hstep (hstep (by omega) hl1) hi1
  · exact hstep (hstep (by omega) hl1) hi1
  · exact hstep (by omega) hi1
  · omega

/-- Construct a `Fin (argon2DAGSize params)` vertex for block `(pass, slice, lane, idx)`. -/
@[expose] def argon2BlockVertex {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength) :
    Fin (argon2DAGSize params) :=
  ⟨argon2VertexVal params pass slice lane idx,
    Nat.lt_succ_of_lt (argon2VertexVal_lt hval hp hs hl hidx)⟩

/-- The finalization sink vertex `C = B[0][q-1] ⊕ … ⊕ B[p-1][q-1]` of `argon2MemoryDAG`. -/
@[expose] def argon2FinalSink (params : Argon2Params) : Fin (argon2DAGSize params) :=
  ⟨params.passes * params.memoryBlocks, Nat.lt_succ_self _⟩

/-- Decode a block vertex index `v < t * m'` back into `(pass, slice, lane, idx)` and verify
exact reconstruction. -/
theorem decode_argon2Vertex {params : Argon2Params} (hval : params.Valid)
    {v : ℕ} (hv : v < params.passes * params.memoryBlocks) :
    let seg := params.segmentLength
    let p := params.lanes
    let idx := v % seg
    let q1 := v / seg
    let lane := q1 % p
    let q2 := q1 / p
    let slice := q2 % 4
    let pass := q2 / 4
    pass < params.passes ∧ slice < 4 ∧ lane < p ∧ idx < seg ∧
    argon2VertexVal params pass slice lane idx = v := by
  have hlp := hval.lanes_pos
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  dsimp only
  have hidx : v % params.segmentLength < params.segmentLength := Nat.mod_lt _ hseg
  have hlane : (v / params.segmentLength) % params.lanes < params.lanes := Nat.mod_lt _ hlp
  have hslice : (v / params.segmentLength / params.lanes) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hrec : argon2VertexVal params (v / params.segmentLength / params.lanes / 4)
      ((v / params.segmentLength / params.lanes) % 4)
      ((v / params.segmentLength) % params.lanes)
      (v % params.segmentLength) = v := by
    unfold argon2VertexVal
    have h1 := Nat.div_add_mod (v / params.segmentLength / params.lanes) 4
    have h2 := Nat.div_add_mod (v / params.segmentLength) params.lanes
    have h3 := Nat.div_add_mod v params.segmentLength
    rw [Nat.mul_comm] at h1 h2 h3
    rw [h1, h2, h3]
  have hv1 : v < ((params.passes * 4) * params.lanes) * params.segmentLength := by
    rwa [passes_mul_memoryBlocks_eq hval] at hv
  have hq1 : v / params.segmentLength < (params.passes * 4) * params.lanes :=
    (Nat.div_lt_iff_lt_mul hseg).2 hv1
  have hq2 : v / params.segmentLength / params.lanes < params.passes * 4 :=
    (Nat.div_lt_iff_lt_mul hlp).2 hq1
  have hpass : v / params.segmentLength / params.lanes / 4 < params.passes :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 hq2
  exact ⟨hpass, hslice, hlane, hidx, hrec⟩

/-- Helper: when `idx = 0`, `slice = 0`, and `segmentStartIdx pass slice ≤ idx`, we have
`0 < pass`. -/
theorem pass_pos_of_segmentStartIdx_zero {pass slice idx : ℕ}
    (hstart : segmentStartIdx pass slice ≤ idx) (hi : ¬ 0 < idx) (hs : ¬ 0 < slice) :
    0 < pass := by
  unfold segmentStartIdx at hstart
  by_contra hp0
  have hpz : pass = 0 := by omega
  have hsz : slice = 0 := by omega
  simp [hpz, hsz] at hstart
  omega

/-- Predecessor set of vertex `v` in `argon2MemoryDAG`. -/
@[expose] def argon2Parents (params : Argon2Params) (hval : params.Valid)
    (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) (href : ValidRefSchedule params refFn)
    (v : Fin (argon2DAGSize params)) : Finset (Fin (argon2DAGSize params)) :=
  if hv : v.val < params.passes * params.memoryBlocks then
    let seg := params.segmentLength
    let p := params.lanes
    let idx := v.val % seg
    let q1 := v.val / seg
    let lane := q1 % p
    let q2 := q1 / p
    let slice := q2 % 4
    let pass := q2 / 4
    have hdec := decode_argon2Vertex hval hv
    have hp_lt : pass < params.passes := hdec.1
    have hs_lt : slice < 4 := hdec.2.1
    have hl_lt : lane < params.lanes := hdec.2.2.1
    have hi_lt : idx < params.segmentLength := hdec.2.2.2.1
    if hstart : segmentStartIdx pass slice ≤ idx then
      let prevV : Fin (argon2DAGSize params) :=
        if hi : 0 < idx then
          argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx - 1)
            hp_lt hs_lt hl_lt (by omega)
        else if hs : 0 < slice then
          argon2BlockVertex hval (pass := pass) (slice := slice - 1) (lane := lane)
            (idx := params.segmentLength - 1)
            hp_lt (by omega) hl_lt (by have := hval.two_le_segmentLength; omega)
        else
          have hppos : 0 < pass := pass_pos_of_segmentStartIdx_zero hstart hi hs
          argon2BlockVertex hval (pass := pass - 1) (slice := 3) (lane := lane)
            (idx := params.segmentLength - 1)
            (by omega) (by decide) hl_lt (by have := hval.two_le_segmentLength; omega)
      let tgt := refFn pass slice lane idx
      have htgt := href pass slice lane idx hp_lt hs_lt hl_lt hi_lt hstart
      let refSlice := tgt.col / seg
      let refIdx := tgt.col % seg
      have hseg : 0 < seg := by have := hval.two_le_segmentLength; omega
      have hq : params.laneLength = 4 * seg :=
        params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
      have hrefSlice : refSlice < 4 :=
        (Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq htgt.2.1 hq)
      have hrefIdx : refIdx < seg := Nat.mod_lt _ hseg
      let refPass := if pass = 0 then 0 else if refSlice ≤ slice then pass else pass - 1
      have hrefPass : refPass < params.passes := by
        have hppos := hval.passes_pos
        dsimp only [refPass]
        split_ifs <;> omega
      let refV : Fin (argon2DAGSize params) :=
        argon2BlockVertex hval (pass := refPass) (slice := refSlice) (lane := tgt.lane)
          (idx := refIdx) hrefPass hrefSlice htgt.1 hrefIdx
      if hpp : 0 < pass then
        let oldV : Fin (argon2DAGSize params) :=
          argon2BlockVertex hval (pass := pass - 1) (slice := slice) (lane := lane) (idx := idx)
            (by omega) hs_lt hl_lt hi_lt
        {prevV, refV, oldV}
      else
        {prevV, refV}
    else
      ∅
  else
    Finset.univ.image fun l : Fin params.lanes =>
      argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := l.val)
        (idx := params.segmentLength - 1)
        (by have := hval.passes_pos; omega) (by decide) l.isLt
        (by have := hval.two_le_segmentLength; omega)

/-- Helper: reference block vertex strictly precedes `(pass, slice, lane, idx)`. -/
private theorem argon2Ref_lt {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) :
    let seg := params.segmentLength
    let tgt := refFn pass slice lane idx
    let refSlice := tgt.col / seg
    let refPass := if pass = 0 then 0 else if refSlice ≤ slice then pass else pass - 1
    argon2VertexVal params refPass refSlice tgt.lane (tgt.col % seg) <
      argon2VertexVal params pass slice lane idx := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have htgt := href pass slice lane idx hp hs hl hidx hstart
  have hrefSlice : (refFn pass slice lane idx).col / params.segmentLength < 4 :=
    (Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq htgt.2.1 hq)
  have hrefIdx : (refFn pass slice lane idx).col % params.segmentLength < params.segmentLength :=
    Nat.mod_lt _ hseg
  dsimp only
  by_cases hp0 : pass = 0
  · subst hp0
    simp only [↓reduceIte]
    rcases htgt.2.2.1 rfl with hslt | ⟨hseq, hleq, hilt⟩
    · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx (Or.inr ⟨rfl, Or.inl hslt⟩)
    · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx
        (Or.inr ⟨rfl, Or.inr ⟨hseq, Or.inr ⟨hleq, hilt⟩⟩⟩)
  · simp only [hp0, ↓reduceIte]
    by_cases hle : (refFn pass slice lane idx).col / params.segmentLength ≤ slice
    · simp only [hle, ↓reduceIte]
      rcases lt_or_eq_of_le hle with hslt | hseq
      · exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx (Or.inr ⟨rfl, Or.inl hslt⟩)
      · obtain ⟨hleq, hilt⟩ := htgt.2.2.2 (by omega) hseq
        exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx
          (Or.inr ⟨rfl, Or.inr ⟨hseq, Or.inr ⟨hleq, hilt⟩⟩⟩)
    · simp only [hle, ↓reduceIte]
      exact argon2VertexVal_lt_of_lex hrefSlice htgt.1 hrefIdx (Or.inl (by omega))

/-- Helper: the lane-predecessor vertex of any non-source block `(pass, slice, lane, idx)` strictly
precedes `(pass, slice, lane, idx)` in topological order. -/
private theorem argon2Prev_lt {params : Argon2Params} (hval : params.Valid)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) :
    (if hi : 0 < idx then
      argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx - 1)
        hp hs hl (by omega)
    else if hs0 : 0 < slice then
      argon2BlockVertex hval (pass := pass) (slice := slice - 1) (lane := lane)
        (idx := params.segmentLength - 1) hp (by omega) hl
        (by have := hval.two_le_segmentLength; omega)
    else
      have hppos := pass_pos_of_segmentStartIdx_zero hstart hi hs0
      argon2BlockVertex hval (pass := pass - 1) (slice := 3) (lane := lane)
        (idx := params.segmentLength - 1) (by omega) (by decide) hl
        (by have := hval.two_le_segmentLength; omega)).val <
      argon2VertexVal params pass slice lane idx := by
  have hseg := hval.two_le_segmentLength
  split_ifs with hi hs0
  · exact argon2VertexVal_lt_of_lex hs hl (by omega)
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩⟩)
  · exact argon2VertexVal_lt_of_lex (by omega) hl (by omega) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
  · have hppos := pass_pos_of_segmentStartIdx_zero hstart hi hs0
    exact argon2VertexVal_lt_of_lex (by decide) hl (by omega) (Or.inl (by omega))

/-- Acyclicity of `argon2Parents`: every predecessor strictly precedes `v`. -/
theorem argon2Parents_acyclic (params : Argon2Params) (hval : params.Valid)
    (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) (href : ValidRefSchedule params refFn)
    (v u : Fin (argon2DAGSize params))
    (hu : u ∈ argon2Parents params hval refFn href v) : u < v := by
  unfold argon2Parents at hu
  by_cases hv : v.val < params.passes * params.memoryBlocks
  · rw [dite_eq_left hv] at hu
    dsimp only at hu
    have hdec := decode_argon2Vertex hval hv
    have hveq := hdec.2.2.2.2
    by_cases hstart : segmentStartIdx (v.val / params.segmentLength / params.lanes / 4)
        ((v.val / params.segmentLength / params.lanes) % 4) ≤ v.val % params.segmentLength
    · rw [dite_eq_left hstart] at hu
      have hprev_lt := argon2Prev_lt hval hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hstart
      have href_lt := argon2Ref_lt hval href hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hstart
      by_cases hpp : 0 < v.val / params.segmentLength / params.lanes / 4
      · rw [dite_eq_left hpp] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Fin.lt_def.2 (lt_of_lt_of_eq hprev_lt hveq)
        · exact Fin.lt_def.2 (lt_of_lt_of_eq href_lt hveq)
        · exact Fin.lt_def.2 (lt_of_lt_of_eq
            (argon2VertexVal_lt_of_lex hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 (Or.inl (by omega))) hveq)
      · rw [dite_eq_right hpp] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Fin.lt_def.2 (lt_of_lt_of_eq hprev_lt hveq)
        · exact Fin.lt_def.2 (lt_of_lt_of_eq href_lt hveq)
    · rw [dite_eq_right hstart] at hu
      exact absurd hu (Finset.notMem_empty u)
  · rw [dite_eq_right hv] at hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨l, rfl⟩ := hu
    apply Fin.lt_def.2
    have hlt := argon2VertexVal_lt hval (pass := params.passes - 1) (slice := 3) (lane := l.val)
      (idx := params.segmentLength - 1)
      (by have := hval.passes_pos; omega) (by decide) l.isLt
      (by have := hval.two_le_segmentLength; omega)
    have hveq : v.val = params.passes * params.memoryBlocks := by
      have hvl := v.isLt
      unfold argon2DAGSize at hvl
      omega
    dsimp only [argon2BlockVertex]
    omega

/-- The exact multi-lane, multi-pass memory-dependency DAG of RFC 9106 Argon2 for any causal
reference schedule `refFn`. -/
@[expose] def argon2MemoryDAG (params : Argon2Params) (hval : params.Valid)
    (refFn : ℕ → ℕ → ℕ → ℕ → RefTarget) (href : ValidRefSchedule params refFn) :
    DAG (argon2DAGSize params) where
  parents := argon2Parents params hval refFn href
  acyclic := argon2Parents_acyclic params hval refFn href

/-- The exact data-independent memory-dependency DAG of RFC 9106 `Argon2i`, constructed directly
from `dataIndependentRefTarget params`. -/
@[expose] def argon2iMemoryDAG (params : Argon2Params) (hval : params.Valid) :
    DAG (argon2DAGSize params) :=
  argon2MemoryDAG params hval (dataIndependentRefTarget params)
    (validRefSchedule_dataIndependent hval)

/-! ### Sequential-Chain Reachability and Unconditional / Depth-Robustness Bounds on Argon2 -/

/-- Helper: `(a * b + r) / b = a` when `r < b`. -/
private theorem mul_add_div_right_of_lt {a b r : ℕ} (hr : r < b) :
    (a * b + r) / b = a := by
  have hb : 0 < b := by omega
  rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Helper: decode-encode round-trip on `argon2VertexVal`. -/
private theorem decode_argon2VertexVal {params : Argon2Params}
    (pass : ℕ) {slice lane idx : ℕ} (hs : slice < 4) (hl : lane < params.lanes)
    (hidx : idx < params.segmentLength) :
    let v := argon2VertexVal params pass slice lane idx
    v % params.segmentLength = idx ∧
    (v / params.segmentLength) % params.lanes = lane ∧
    (v / params.segmentLength / params.lanes) % 4 = slice ∧
    v / params.segmentLength / params.lanes / 4 = pass := by
  dsimp only [argon2VertexVal]
  have h1 : (((pass * 4 + slice) * params.lanes + lane) * params.segmentLength + idx) %
      params.segmentLength = idx := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx]
  have hq1 := mul_add_div_right_of_lt (a := (pass * 4 + slice) * params.lanes + lane) hidx
  have h2 : ((pass * 4 + slice) * params.lanes + lane) % params.lanes = lane := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
  have hq2 := mul_add_div_right_of_lt (a := pass * 4 + slice) hl
  have h3 : (pass * 4 + slice) % 4 = slice := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
  have hq3 := mul_add_div_right_of_lt (a := pass) hs
  exact ⟨h1, by rw [hq1, h2], by rw [hq1, hq2, h3], by rw [hq1, hq2, hq3]⟩

/-- Helper: membership of `prevV` in `argon2Parents` for any non-source block `(pass, slice,
lane, idx)`. -/
private theorem mem_argon2Parents_prev {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength)
    (hstart : segmentStartIdx pass slice ≤ idx) :
    (if hi : 0 < idx then
      argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx - 1)
        hp hs hl (by omega)
    else if hs0 : 0 < slice then
      argon2BlockVertex hval (pass := pass) (slice := slice - 1) (lane := lane)
        (idx := params.segmentLength - 1)
        hp (by omega) hl (by have := hval.two_le_segmentLength; omega)
    else
      have hppos := pass_pos_of_segmentStartIdx_zero hstart hi hs0
      argon2BlockVertex hval (pass := pass - 1) (slice := 3) (lane := lane)
        (idx := params.segmentLength - 1)
        (by omega) (by decide) hl (by have := hval.two_le_segmentLength; omega)) ∈
    (argon2MemoryDAG params hval refFn href).parents
      (argon2BlockVertex hval hp hs hl hidx) := by
  have hlt := argon2VertexVal_lt hval hp hs hl hidx
  have hdec := decode_argon2VertexVal pass hs hl hidx
  dsimp only [argon2MemoryDAG, argon2Parents, argon2BlockVertex]
  simp only [hlt, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, hstart]
  split_ifs <;> simp

/-- Membership of the pass-overwrite predecessor `(pass - 1, slice, lane, idx)` when `0 < pass`. -/
private theorem mem_argon2Parents_old {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {pass slice lane idx : ℕ} (hp : pass < params.passes) (hppos : 0 < pass) (hs : slice < 4)
    (hl : lane < params.lanes) (hidx : idx < params.segmentLength) :
    argon2BlockVertex hval (pass := pass - 1) (slice := slice) (lane := lane) (idx := idx)
        (by omega) hs hl hidx ∈
      (argon2MemoryDAG params hval refFn href).parents
        (argon2BlockVertex hval hp hs hl hidx) := by
  have hlt := argon2VertexVal_lt hval hp hs hl hidx
  have hdec := decode_argon2VertexVal pass hs hl hidx
  have hstart : segmentStartIdx pass slice ≤ idx := by
    have : (pass == 0) = false := beq_false_of_ne (by omega)
    simp [segmentStartIdx, this]
  dsimp only [argon2MemoryDAG, argon2Parents, argon2BlockVertex]
  simp only [hlt, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, hstart, hppos]
  simp

/-- Membership of the last block of lane `lane` in the predecessors of `argon2FinalSink`. -/
private theorem mem_argon2Parents_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) :
    argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := lane)
        (idx := params.segmentLength - 1)
        (by have := hval.passes_pos; omega) (by decide) hl
        (by have := hval.two_le_segmentLength; omega) ∈
      (argon2MemoryDAG params hval refFn href).parents (argon2FinalSink params) := by
  dsimp only [argon2MemoryDAG, argon2Parents, argon2FinalSink]
  rw [dite_eq_right (fun h => absurd h (lt_irrefl _))]
  exact Finset.mem_image.2 ⟨⟨lane, hl⟩, Finset.mem_univ _, rfl⟩

/-- Map a linear lane-step position `pos ∈ [0, t * q)` in lane `lane` to its block vertex. -/
@[expose] def laneStepVertex {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) (pos : ℕ)
    (hpos : pos < params.passes * params.laneLength) : Fin (argon2DAGSize params) :=
  let seg := params.segmentLength
  let q := params.laneLength
  have hq : q = 4 * seg := params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hseg : 0 < seg := by have := hval.two_le_segmentLength; omega
  have hqpos : 0 < q := by omega
  let pass := pos / q
  let col := pos % q
  let slice := col / seg
  let idx := col % seg
  argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx)
    ((Nat.div_lt_iff_lt_mul hqpos).2 hpos)
    ((Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq (Nat.mod_lt pos hqpos) hq))
    hl
    (Nat.mod_lt _ hseg)

/-- Helper: decrementing `k + 1` in base `d` (`0 < d`). -/
private theorem div_mod_pred_of_mod_pos {n d : ℕ} (hd : 0 < d) (hmod : 0 < (n + 1) % d) :
    n / d = (n + 1) / d ∧ n % d = (n + 1) % d - 1 := by
  have h1 := Nat.div_add_mod (n + 1) d
  have h2 := Nat.div_add_mod n d
  have hm1 : (n + 1) % d < d := Nat.mod_lt _ hd
  have hm2 : n % d < d := Nat.mod_lt _ hd
  have hdiv : n / d = (n + 1) / d := by
    have hge : ((n + 1) / d) * d ≤ n := by rw [Nat.mul_comm]; omega
    have hlt : n < ((n + 1) / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n + 1) / d)]; omega
    exact le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 hlt))
      ((Nat.le_div_iff_mul_le hd).2 hge)
  exact ⟨hdiv, by rw [hdiv] at h2; omega⟩

/-- Helper: decrementing `n + 1` across a multiple of `d` (`(n + 1) % d = 0`). -/
private theorem div_mod_pred_of_mod_zero {n d : ℕ} (hd : 0 < d) (hmod : (n + 1) % d = 0) :
    n / d = (n + 1) / d - 1 ∧ n % d = d - 1 := by
  have h1 := Nat.div_add_mod (n + 1) d
  have h2 := Nat.div_add_mod n d
  have hm2 : n % d < d := Nat.mod_lt _ hd
  have hqpos : 1 ≤ (n + 1) / d := by
    by_contra h0
    have hz : (n + 1) / d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, hmod, Nat.mul_zero, Nat.add_zero] at h1
    omega
  have hmul : ((n + 1) / d - 1) * d + d = n + 1 := by
    have : ((n + 1) / d - 1 + 1) * d = ((n + 1) / d) * d := by congr 1; omega
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm] at h1
    omega
  have hdiv : n / d = (n + 1) / d - 1 := by
    have hge : ((n + 1) / d - 1) * d ≤ n := by omega
    have hlt : n < ((n + 1) / d - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 hlt))
      ((Nat.le_div_iff_mul_le hd).2 hge)
  exact ⟨hdiv, by rw [hdiv, Nat.mul_comm] at h2; omega⟩

/-- Helper: `laneStepVertex` at `pos` matches the 3-way predecessor case split of `pos + 1`. -/
private theorem laneStepVertex_pred_eq {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) {pos : ℕ}
    (hpos : pos + 1 < params.passes * params.laneLength) :
    let q := params.laneLength
    let seg := params.segmentLength
    let pass := (pos + 1) / q
    let col := (pos + 1) % q
    let slice := col / seg
    let idx := col % seg
    have hseg : 0 < seg := by have := hval.two_le_segmentLength; omega
    have hq : q = 4 * seg := params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
    have hqpos : 0 < q := by omega
    have hp_lt : pass < params.passes := (Nat.div_lt_iff_lt_mul hqpos).2 hpos
    have hs_lt : slice < 4 :=
      (Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq (Nat.mod_lt (pos + 1) hqpos) hq)
    laneStepVertex hval hl pos (by omega) =
      (if hi : 0 < idx then
        argon2BlockVertex hval (pass := pass) (slice := slice) (lane := lane) (idx := idx - 1)
          hp_lt hs_lt hl (by have := Nat.mod_lt col hseg; omega)
      else if hs0 : 0 < slice then
        argon2BlockVertex hval (pass := pass) (slice := slice - 1) (lane := lane)
          (idx := seg - 1) hp_lt (by omega) hl (by omega)
      else
        argon2BlockVertex hval (pass := pass - 1) (slice := 3) (lane := lane)
          (idx := seg - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp_lt) (by decide) hl
          (by omega)) := by
  dsimp only
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hqpos : 0 < params.laneLength := by omega
  apply Fin.ext
  dsimp only [laneStepVertex, argon2BlockVertex]
  set col := (pos + 1) % params.laneLength
  have hdm_c1 : params.segmentLength * (col / params.segmentLength) +
      col % params.segmentLength = col := Nat.div_add_mod col _
  split_ifs with hi hs0
  · change 0 < col % params.segmentLength at hi
    have hcol_pos : 0 < col := by omega
    obtain ⟨hd_p, hm_p⟩ := div_mod_pred_of_mod_pos hqpos hcol_pos
    have hcol_eq : col - 1 + 1 = col := by omega
    obtain ⟨hd_s, hm_s⟩ := div_mod_pred_of_mod_pos hseg (by rwa [hcol_eq])
    rw [hcol_eq] at hd_s hm_s
    simp only [hd_p, hm_p]
    change argon2VertexVal params ((pos + 1) / params.laneLength)
      ((col - 1) / params.segmentLength) lane ((col - 1) % params.segmentLength) = _
    rw [hd_s, hm_s]
  · change ¬ 0 < col % params.segmentLength at hi
    change 0 < col / params.segmentLength at hs0
    have hcol_pos : 0 < col := by
      have : params.segmentLength ≤ params.segmentLength * (col / params.segmentLength) := by
        simpa using Nat.mul_le_mul_left params.segmentLength hs0
      omega
    obtain ⟨hd_p, hm_p⟩ := div_mod_pred_of_mod_pos hqpos hcol_pos
    have hcol_eq : col - 1 + 1 = col := by omega
    obtain ⟨hd_s, hm_s⟩ := div_mod_pred_of_mod_zero hseg (by rw [hcol_eq]; omega)
    rw [hcol_eq] at hd_s
    simp only [hd_p, hm_p]
    change argon2VertexVal params ((pos + 1) / params.laneLength)
      ((col - 1) / params.segmentLength) lane ((col - 1) % params.segmentLength) = _
    rw [hd_s, hm_s]
  · change ¬ 0 < col % params.segmentLength at hi
    change ¬ 0 < col / params.segmentLength at hs0
    have hcol0 : col = 0 := by
      have hi0 : col % params.segmentLength = 0 := Nat.eq_zero_of_not_pos hi
      have hs0' : col / params.segmentLength = 0 := Nat.eq_zero_of_not_pos hs0
      rw [hs0', hi0, Nat.mul_zero, Nat.add_zero] at hdm_c1
      exact hdm_c1.symm
    obtain ⟨hd_p, hm_p⟩ := div_mod_pred_of_mod_zero hqpos hcol0
    have hq_eq : params.laneLength - 1 + 1 = 4 * params.segmentLength := by omega
    obtain ⟨hd_s, hm_s⟩ := div_mod_pred_of_mod_zero hseg (by rw [hq_eq]; exact Nat.mul_mod_left 4 _)
    rw [hq_eq, Nat.mul_div_cancel 4 hseg] at hd_s
    simp only [hd_p, hm_p, hd_s, hm_s]

/-- Consecutive blocks along any lane (`pos ≥ 1`) are connected by a direct edge in
`argon2MemoryDAG`. -/
theorem laneStepVertex_edge {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) {pos : ℕ}
    (hpos1 : 1 ≤ pos) (hpos : pos + 1 < params.passes * params.laneLength) :
    laneStepVertex hval hl pos (by omega) ∈
      (argon2MemoryDAG params hval refFn href).parents
        (laneStepVertex hval hl (pos + 1) hpos) := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hqpos : 0 < params.laneLength := by omega
  set pass := (pos + 1) / params.laneLength
  set col := (pos + 1) % params.laneLength
  set slice := col / params.segmentLength
  set idx := col % params.segmentLength
  have hp_lt : pass < params.passes := (Nat.div_lt_iff_lt_mul hqpos).2 hpos
  have hs_lt : slice < 4 :=
    (Nat.div_lt_iff_lt_mul hseg).2 (lt_of_lt_of_eq (Nat.mod_lt (pos + 1) hqpos) hq)
  have hi_lt : idx < params.segmentLength := Nat.mod_lt _ hseg
  have hdm_p1 : params.laneLength * pass + col = pos + 1 := Nat.div_add_mod (pos + 1) _
  have hdm_c1 : params.segmentLength * slice + idx = col := Nat.div_add_mod col _
  have hstart : segmentStartIdx pass slice ≤ idx := by
    unfold segmentStartIdx
    split_ifs with h0
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [h0.1, Nat.mul_zero, Nat.zero_add] at hdm_p1
      rw [h0.2, Nat.mul_zero, Nat.zero_add] at hdm_c1
      omega
    · omega
  rw [laneStepVertex_pred_eq hval hl hpos]
  exact mem_argon2Parents_prev hval href hp_lt hs_lt hl hi_lt hstart

/-- Sequential chain along lane `lane` from step `1` (`(0, lane, 1)`) through `(t-1, lane, q-1)`
and ending at `argon2FinalSink`, having exact length `t * q`. -/
@[expose] def argon2LaneChain {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) : List (Fin (argon2DAGSize params)) :=
  (List.ofFn (n := params.passes * params.laneLength - 1) fun i =>
    laneStepVertex hval hl (i.val + 1) (by
      have : 1 ≤ params.passes * params.laneLength := by
        calc 1 ≤ 1 * 8 := by decide
          _ ≤ params.passes * params.laneLength :=
            Nat.mul_le_mul hval.passes_pos hval.eight_le_laneLength
      omega)) ++ [argon2FinalSink params]

/-- `argon2LaneChain` has exact length `params.passes * params.laneLength`. -/
@[simp, scoped grind =]
theorem argon2LaneChain_length {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) :
    (argon2LaneChain hval hl).length = params.passes * params.laneLength := by
  have htot : 1 ≤ params.passes * params.laneLength := by
    calc 1 ≤ 1 * 8 := by decide
      _ ≤ params.passes * params.laneLength :=
        Nat.mul_le_mul hval.passes_pos hval.eight_le_laneLength
  simp only [argon2LaneChain, List.length_append, List.length_ofFn, List.length_singleton]
  omega

/-- The final block along lane `lane` equals `(t - 1, 3, lane, seg - 1)`. -/
private theorem laneStepVertex_last {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) (hlt : params.passes * params.laneLength - 1 <
      params.passes * params.laneLength) :
    laneStepVertex hval hl (params.passes * params.laneLength - 1) hlt =
      argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := lane)
        (idx := params.segmentLength - 1)
        (by have := hval.passes_pos; omega) (by decide) hl
        (by have := hval.two_le_segmentLength; omega) := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hqpos : 0 < params.laneLength := by omega
  have htot_eq : params.passes * params.laneLength - 1 + 1 = params.passes * params.laneLength := by
    omega
  obtain ⟨hd_p, hm_p⟩ := div_mod_pred_of_mod_zero hqpos
    (by rw [htot_eq]; exact Nat.mul_mod_left _ _)
  rw [htot_eq, Nat.mul_div_cancel params.passes hqpos] at hd_p
  have hq_eq : params.laneLength - 1 + 1 = 4 * params.segmentLength := by omega
  obtain ⟨hd_s, hm_s⟩ := div_mod_pred_of_mod_zero hseg (by rw [hq_eq]; exact Nat.mul_mod_left 4 _)
  rw [hq_eq, Nat.mul_div_cancel 4 hseg] at hd_s
  apply Fin.ext
  dsimp only [laneStepVertex, argon2BlockVertex]
  simp [hd_p, hm_p, hd_s, hm_s]

/-- Element `i < t * q - 1` of `argon2LaneChain` is `laneStepVertex hval hl (i + 1)`. -/
private theorem argon2LaneChain_getElem_lt {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes) {i : ℕ}
    (hi : i < params.passes * params.laneLength - 1)
    (hi_len : i < (argon2LaneChain hval hl).length) :
    (argon2LaneChain hval hl)[i]'hi_len =
      laneStepVertex hval hl (i + 1) (by omega) := by
  unfold argon2LaneChain at hi_len ⊢
  rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hi)]
  simp only [List.getElem_ofFn]

/-- The last element of `argon2LaneChain` is `argon2FinalSink`. -/
private theorem argon2LaneChain_getElem_last {params : Argon2Params} (hval : params.Valid)
    {lane : ℕ} (hl : lane < params.lanes)
    (hi_len : params.passes * params.laneLength - 1 < (argon2LaneChain hval hl).length) :
    (argon2LaneChain hval hl)[params.passes * params.laneLength - 1]'hi_len =
      argon2FinalSink params := by
  unfold argon2LaneChain at hi_len ⊢
  rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl)]
  simp

/-- `argon2LaneChain` is a valid directed path in `argon2MemoryDAG` ending at `argon2FinalSink`. -/
theorem argon2LaneChain_isDirectedPath {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) :
    (argon2MemoryDAG params hval refFn href).IsDirectedPath (argon2LaneChain hval hl) := by
  have htot : 2 ≤ params.passes * params.laneLength := by
    calc 2 ≤ 1 * 8 := by decide
      _ ≤ params.passes * params.laneLength :=
        Nat.mul_le_mul hval.passes_pos hval.eight_le_laneLength
  refine ⟨by simp [argon2LaneChain], fun i hi => ?_⟩
  have hclen := argon2LaneChain_length hval hl
  have hi_tot : i + 1 < params.passes * params.laneLength := by omega
  have hi_lt : i < params.passes * params.laneLength - 1 := by omega
  by_cases hlast : i + 1 < params.passes * params.laneLength - 1
  · rw [argon2LaneChain_getElem_lt hval hl hi_lt, argon2LaneChain_getElem_lt hval hl hlast]
    exact laneStepVertex_edge hval href hl (by omega) (by omega)
  · have hpos_eq : i + 1 = params.passes * params.laneLength - 1 := by omega
    rw [argon2LaneChain_getElem_lt hval hl hi_lt]
    have hget_last : (argon2LaneChain hval hl)[i + 1]'hi = argon2FinalSink params := by
      have := argon2LaneChain_getElem_last hval hl (by omega)
      convert this using 2
    rw [hget_last]
    have hlast_v : laneStepVertex hval hl (i + 1) (by omega) =
        argon2BlockVertex hval (pass := params.passes - 1) (slice := 3) (lane := lane)
          (idx := params.segmentLength - 1)
          (by have := hval.passes_pos; omega) (by decide) hl
          (by have := hval.two_le_segmentLength; omega) := by
      simpa [hpos_eq] using laneStepVertex_last hval hl (by omega)
    rw [hlast_v]
    exact mem_argon2Parents_finalSink hval href hl

/-- Every vertex in a directed path reaches every later vertex in the path. -/
private theorem reaches_of_isDirectedPath {n : ℕ} {G : DAG n} {path : List (Fin n)}
    (hpath : G.IsDirectedPath path) {i j : ℕ} (hi : i ≤ j) (hj : j < path.length) :
    G.Reaches (path[i]'(Nat.lt_of_le_of_lt hi hj)) (path[j]'hj) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact .refl
  | succ j ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact .refl
    · exact Relation.ReflTransGen.tail (ih (by omega) (by omega)) (hpath.2 j hj)

/-- Every lane-step vertex with `1 ≤ pos` reaches `argon2FinalSink`. -/
private theorem laneStepVertex_reaches_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    {lane : ℕ} (hl : lane < params.lanes) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos < params.passes * params.laneLength) :
    (argon2MemoryDAG params hval refFn href).Reaches
      (laneStepVertex hval hl pos hlt) (argon2FinalSink params) := by
  have hchain := argon2LaneChain_isDirectedPath hval href hl
  have hclen := argon2LaneChain_length hval hl
  have hr := reaches_of_isDirectedPath hchain
    (i := pos - 1) (j := params.passes * params.laneLength - 1) (by omega) (by rw [hclen]; omega)
  have hlast := argon2LaneChain_getElem_last hval hl (by rw [hclen]; omega)
  have hpos_v : (argon2LaneChain hval hl)[pos - 1]'(by rw [hclen]; omega) =
      laneStepVertex hval hl pos hlt := by
    rw [argon2LaneChain_getElem_lt hval hl (by omega)]
    congr 1; omega
  rw [hlast, hpos_v] at hr
  exact hr

/-- Helper: the initial lane block `(pass = 0, col = 0)` reaches `argon2FinalSink` via pass 1's
overwrite edge whenever `2 ≤ params.passes`. -/
private theorem laneStepVertex_zero_reaches_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes) {lane : ℕ} (hl : lane < params.lanes)
    (h0 : 0 < params.passes * params.laneLength) :
    (argon2MemoryDAG params hval refFn href).Reaches
      (laneStepVertex hval hl 0 h0) (argon2FinalSink params) := by
  have hseg : 0 < params.segmentLength := by have := hval.two_le_segmentLength; omega
  have hq : params.laneLength = 4 * params.segmentLength :=
    params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
  have hv0 : laneStepVertex hval hl 0 h0 =
      argon2BlockVertex hval (pass := 0) (slice := 0) (lane := lane) (idx := 0)
        (by omega) (by decide) hl hseg := by
    apply Fin.ext
    dsimp only [laneStepVertex, argon2BlockVertex]
    simp only [Nat.zero_div, Nat.zero_mod]
  have hedge := mem_argon2Parents_old hval href (pass := 1) (slice := 0) (lane := lane)
    (idx := 0) (by omega) (by decide) (by decide) hl hseg
  have hlt_q : params.laneLength < params.passes * params.laneLength := by
    have : 1 * params.laneLength < params.passes * params.laneLength :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    simpa using this
  have hv1_eq : argon2BlockVertex hval (pass := 1) (slice := 0) (lane := lane) (idx := 0)
      (by omega) (by decide) hl hseg =
      laneStepVertex hval hl params.laneLength hlt_q := by
    apply Fin.ext
    dsimp only [laneStepVertex, argon2BlockVertex]
    simp only [Nat.div_self (show 0 < params.laneLength by omega), Nat.mod_self,
      Nat.zero_div, Nat.zero_mod]
  rw [hv0]
  exact Relation.ReflTransGen.head hedge
    (hv1_eq ▸ laneStepVertex_reaches_finalSink hval href hl (by omega) hlt_q)

/-- Every vertex in `argon2MemoryDAG` reaches `argon2FinalSink` whenever `2 ≤ params.passes`
(since pass 1 overwrites every pass-0 block, including `B[i][0]`). -/
theorem argon2_reaches_finalSink {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes) (v : Fin (argon2DAGSize params)) :
    (argon2MemoryDAG params hval refFn href).Reaches v (argon2FinalSink params) := by
  by_cases hv : v.val < params.passes * params.memoryBlocks
  · have hdec := decode_argon2Vertex hval hv
    set seg := params.segmentLength
    set p := params.lanes
    set idx := v.val % seg
    set lane := (v.val / seg) % p
    set slice := (v.val / seg / p) % 4
    set pass := v.val / seg / p / 4
    have hq : params.laneLength = 4 * seg :=
      params.laneLength_eq_four_mul_segmentLength hval.lanes_pos
    let pos := pass * params.laneLength + (slice * seg + idx)
    have hcol_lt : slice * seg + idx < params.laneLength := by
      have : (slice + 1) * seg ≤ 4 * seg := Nat.mul_le_mul_right seg hdec.2.1
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hpos_lt : pos < params.passes * params.laneLength := by
      have : (pass + 1) * params.laneLength ≤ params.passes * params.laneLength :=
        Nat.mul_le_mul_right _ hdec.1
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hv_eq : v = laneStepVertex hval hdec.2.2.1 pos hpos_lt := by
      apply Fin.ext
      have hdiv_p : pos / params.laneLength = pass := mul_add_div_right_of_lt hcol_lt
      have hmod_p : pos % params.laneLength = slice * seg + idx := by
        dsimp only [pos]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcol_lt]
      have hdiv_s : (slice * seg + idx) / seg = slice := mul_add_div_right_of_lt hdec.2.2.2.1
      have hmod_s : (slice * seg + idx) % seg = idx := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdec.2.2.2.1]
      change v.val = argon2VertexVal params (pos / params.laneLength)
        ((pos % params.laneLength) / seg) lane ((pos % params.laneLength) % seg)
      rw [hdiv_p, hmod_p, hdiv_s, hmod_s]
      exact hdec.2.2.2.2.symm
    rw [hv_eq]
    by_cases hpos1 : 1 ≤ pos
    · exact laneStepVertex_reaches_finalSink hval href hdec.2.2.1 hpos1 hpos_lt
    · have hpos0 : pos = 0 := by omega
      have hv0 : laneStepVertex hval hdec.2.2.1 pos hpos_lt =
          laneStepVertex hval hdec.2.2.1 0 (by omega) := by
        congr 1
      rw [hv0]
      exact laneStepVertex_zero_reaches_finalSink hval href hp2 hdec.2.2.1 (by omega)
  · have hveq : v = argon2FinalSink params := by
      apply Fin.ext
      have hvl := v.isLt
      unfold argon2DAGSize at hvl
      dsimp only [argon2FinalSink]
      omega
    rw [hveq]
    exact .refl

/-- **Unconditional Argon2 Sequential-Depth Lower Bound:**
For every valid RFC 9106 parameter set and any causal reference schedule, every parallel black
pebbling `P` of `argon2MemoryDAG` targeting `{argon2FinalSink params}` requires at least
`params.passes * params.laneLength` parallel steps. -/
theorem argon2_steps_lower_bound {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (P : ParallelPebbling (argon2MemoryDAG params hval refFn href) {argon2FinalSink params}) :
    params.passes * params.laneLength ≤ P.steps := by
  have hchain := argon2LaneChain_isDirectedPath hval href hval.lanes_pos
  have hlast : (argon2LaneChain hval hval.lanes_pos).getLast hchain.1 = argon2FinalSink params := by
    simp [argon2LaneChain]
  have hge := steps_ge_of_directedPath P hchain (Finset.mem_singleton_self _)
    (hlast ▸ Relation.ReflTransGen.refl)
  simpa [argon2LaneChain_length] using hge

/-- **Unconditional Multi-Pass Argon2 Linear CMC Lower Bound:**
Whenever `2 ≤ params.passes`, every vertex in `argon2MemoryDAG` reaches `argon2FinalSink`, so
every parallel pebbling `P` has `CMC(P) ≥ t * m' + 1`. -/
theorem argon2_cmc_ge_total_blocks {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes)
    (P : ParallelPebbling (argon2MemoryDAG params hval refFn href) {argon2FinalSink params}) :
    params.passes * params.memoryBlocks + 1 ≤ P.cumulativeMemoryComplexity := by
  have h := cmc_ge_card_reaches P Finset.univ fun v _ =>
    ⟨argon2FinalSink params, Finset.mem_singleton_self _, argon2_reaches_finalSink hval href hp2 v⟩
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **Argon2 Depth-Robustness CMC Lower Bound (`(e + 1) * d` and `e * d`):**
Whenever `argon2MemoryDAG` is `(e, d)`-depth-robust (with `2 ≤ params.passes`), EVERY parallel
black pebbling `P` of Argon2 has `cumulativeMemoryComplexity P ≥ (e + 1) * d` (and `≥ e * d`). -/
theorem argon2_cmc_ge_of_depthRobust {params : Argon2Params} (hval : params.Valid)
    {refFn : ℕ → ℕ → ℕ → ℕ → RefTarget} (href : ValidRefSchedule params refFn)
    (hp2 : 2 ≤ params.passes) {e d : ℕ}
    (hdr : (argon2MemoryDAG params hval refFn href).IsDepthRobust e d)
    (P : ParallelPebbling (argon2MemoryDAG params hval refFn href) {argon2FinalSink params}) :
    (e + 1) * d ≤ P.cumulativeMemoryComplexity ∧ e * d ≤ P.cumulativeMemoryComplexity := by
  have hreach : ∀ v : Fin (argon2DAGSize params),
      ∃ t ∈ ({argon2FinalSink params} : Finset _),
        (argon2MemoryDAG params hval refFn href).Reaches v t :=
    fun v => ⟨argon2FinalSink params, Finset.mem_singleton_self _,
      argon2_reaches_finalSink hval href hp2 v⟩
  exact ⟨cmc_ge_of_depthRobust_sharp P hdr hreach, cmc_ge_of_depthRobust P hdr hreach⟩

/-- **Argon2i Depth-Robustness CMC Lower Bound Corollary:**
Instantiation of `argon2_cmc_ge_of_depthRobust` directly on RFC 9106's data-independent
`argon2iMemoryDAG`. -/
theorem argon2i_cmc_ge_of_depthRobust {params : Argon2Params} (hval : params.Valid)
    (hp2 : 2 ≤ params.passes) {e d : ℕ}
    (hdr : (argon2iMemoryDAG params hval).IsDepthRobust e d)
    (P : ParallelPebbling (argon2iMemoryDAG params hval) {argon2FinalSink params}) :
    (e + 1) * d ≤ P.cumulativeMemoryComplexity ∧ e * d ≤ P.cumulativeMemoryComplexity :=
  argon2_cmc_ge_of_depthRobust hval (validRefSchedule_dataIndependent hval) hp2 hdr P

/-! ### Non-Vacuity Witnesses (`completeDAG` and Concrete Argon2i DAG) -/

/-- The complete DAG `K_n` on `Fin n`, where every pair `u < v` is a directed edge. -/
@[expose] def completeDAG (n : ℕ) : DAG n where
  parents v := Finset.univ.filter (· < v)
  acyclic _ _ hu := (Finset.mem_filter.1 hu).2

/-- `completeDAG n` is `(e, n - e)`-depth-robust for every `e < n`. -/
theorem completeDAG_isDepthRobust {n e : ℕ} (he : e < n) :
    (completeDAG n).IsDepthRobust e (n - e) := by
  intro S hS
  let rem : Finset (Fin n) := Finset.univ \ S
  have hcard : n - e ≤ rem.card := by
    dsimp only [rem]
    have h1 := Finset.card_sdiff_add_card_inter Finset.univ S
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    omega
  let path : List (Fin n) := rem.sort (· ≤ ·)
  have hlen : path.length = rem.card := Finset.length_sort (· ≤ ·)
  have hne : path ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  have hle : path.Pairwise (· ≤ ·) := rem.pairwise_sort (· ≤ ·)
  have hnd : path.Nodup := rem.sort_nodup (· ≤ ·)
  refine ⟨path, ⟨hne, fun i hi => ?_⟩, ?_, by omega⟩
  · simp only [completeDAG, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle_ij := List.pairwise_iff_getElem.1 hle i (i + 1) (Nat.lt_of_succ_lt hi) hi (by omega)
    have hne_ij := List.pairwise_iff_getElem.1 hnd i (i + 1) (Nat.lt_of_succ_lt hi) hi (by omega)
    exact lt_of_le_of_ne hle_ij hne_ij
  · intro v hv
    have hvrem : v ∈ rem := (Finset.mem_sort (· ≤ ·)).1 hv
    exact (Finset.mem_sdiff.1 hvrem).2

/-- Any directed path of length `L` in `G` yields `(1, L / 2)`-depth-robustness (deleting any
single vertex splits the chain into a prefix and suffix whose larger side has length `≥ L / 2`). -/
theorem isDepthRobust_one_of_directedPath {n : ℕ} {G : DAG n} {path : List (Fin n)}
    (hpath : G.IsDirectedPath path) (h2 : 2 ≤ path.length) :
    G.IsDepthRobust 1 (path.length / 2) := by
  intro S hS
  have hnodup : path.Pairwise (· < ·) :=
    List.IsChain.pairwise (List.isChain_iff_getElem.2 fun i hi => G.acyclic _ _ (hpath.2 i hi))
  by_cases hempty : ∃ x ∈ S, x ∈ path
  · obtain ⟨x, hxS, hxpath⟩ := hempty
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxpath
    have hS_eq : S = {path[idx]'hidx} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hxS) (by simpa using hS)).symm
    by_cases hleft : path.length / 2 ≤ idx
    · refine ⟨path.take idx, ⟨by
          intro h0
          have hl0 := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at hl0; omega,
        fun i hi => ?_⟩, fun v hv hvS => ?_, by simp; omega⟩
      · simp only [List.length_take] at hi
        simp only [List.getElem_take]
        exact hpath.2 i (by omega)
      · rw [hS_eq, Finset.mem_singleton] at hvS
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        simp only [List.length_take] at hj
        simp only [List.getElem_take] at hvS
        exact ne_of_lt (List.pairwise_iff_getElem.1 hnodup j idx (by omega) hidx (by omega)) hvS
    · refine ⟨path.drop (idx + 1), ⟨by
          intro h0
          have hl0 := congrArg List.length h0
          simp only [List.length_drop, List.length_nil] at hl0; omega,
        fun i hi => ?_⟩, fun v hv hvS => ?_, by simp; omega⟩
      · simp only [List.length_drop] at hi
        simp only [List.getElem_drop]
        convert hpath.2 (idx + 1 + i) (by omega) using 2
      · rw [hS_eq, Finset.mem_singleton] at hvS
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        simp only [List.length_drop] at hj
        simp only [List.getElem_drop] at hvS
        exact ne_of_gt (List.pairwise_iff_getElem.1 hnodup idx (idx + 1 + j) hidx
          (by omega) (by omega)) hvS
  · refine ⟨path, hpath, fun v hv hvS => hempty ⟨v, hvS, hv⟩, by omega⟩

/-- Concrete non-vacuity witness on a 2-pass `Argon2i` parameter set (`p = 1, m = 8, t = 2`):
`argon2iMemoryDAG` is `(1, 8)`-depth-robust, so `argon2i_cmc_ge_of_depthRobust` yields a
non-trivial lower bound `(1 + 1) * 8 = 16` on every parallel pebbling. -/
theorem argon2iMemoryDAG_small_depthRobust :
    let params : Argon2Params :=
      { lanes := 1, tagLen := 32, memKiB := 8, passes := 2, variant := .argon2i }
    have hval : params.Valid := by decide
    (argon2iMemoryDAG params hval).IsDepthRobust 1 8 := by
  intro params hval
  unfold argon2iMemoryDAG
  have hchain := argon2LaneChain_isDirectedPath hval (validRefSchedule_dataIndependent hval)
    hval.lanes_pos
  have hlen : (argon2LaneChain hval hval.lanes_pos).length = 16 := by
    rw [argon2LaneChain_length]
    decide
  simpa [hlen] using isDepthRobust_one_of_directedPath hchain (by omega)

end Cslib.Crypto.Protocols.Argon2
