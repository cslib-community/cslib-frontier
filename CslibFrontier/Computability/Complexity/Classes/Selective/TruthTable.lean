/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Selective
public import CslibFrontier.Computability.Complexity.Classes.UP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.USAT
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Ko
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.LeftSet
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Truth-table reductions from `NP` to `P`-selective sets

This module formalizes an independent native multi-tape development of the collapses induced by
polynomial-time truth-table reductions from `SAT` (and `NP`) to `P`-selective sets via a unified
selector-chain batch engine (`Cslib.Complexity.batchCandidates`), crediting the classical results
without claiming verified primary-source theorem/page correspondences:

1. **Ogihara's membership-comparability theorem** [Ogihara1995]: if `SAT` is
   `c log n`-membership comparable (`Cslib.Complexity.PolyMembershipComparable`) for a constant
   `c < 1`, then `SAT ∈ P` and `P = NP` (`Cslib.Complexity.SAT.mem_P_of_sublogMC`,
   `Cslib.Complexity.P_eq_NP_of_SAT_sublogMC`). Every language reducing to a `P`-selective set via
   a sublinear `O(n^{a/b})-tt` reduction (`a < b`, `Cslib.Complexity.PolyTimeSublinearTTReducible`)
   is `c log n`-membership comparable for `c < 1`
   (`Cslib.Complexity.PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel`). Consequently, no
   `P`-selective set is `≤_{n^α-tt}^p`-hard (`α < 1`) or `≤_{btt}^p`-hard for `NP` (or `coNP`)
   unless `P = NP` (`Cslib.Complexity.P_eq_NP_of_mem_PSel_of_sublinearTT`,
   `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_btt`,
   `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_UNSAT_btt`).
2. **Unbounded truth-table reductions to `P`-selective sets**: whether unbounded `≤ₜₜᵖ`-hardness of
   a `P`-selective set for `NP` implies `P = NP` is a well-known open question
   [BuhrmanFortnowTorenvliet1997]. Unconditionally, an unbounded `≤ₜₜᵖ` reduction from `SAT` to a
   `P`-selective set collapses `UP = P` (`Cslib.Complexity.P_eq_UP_of_SAT_tt_mem_PSel`)
   [Toda1991Selective], collapses `NP = RP` (`Cslib.Complexity.NP_eq_RP_of_SAT_tt_mem_PSel`) via
   Valiant–Vazirani isolation [Toda1991Selective], [ValiantVazirani1986], and collapses `PH = Σ₂^P`
   (`Cslib.Complexity.PH_eq_SigmaP_two_of_SAT_tt_mem_PSel`) via Ko's theorem and Karp–Lipton
   [Ko1983], [KarpLipton1980].

## Main definitions

* `Cslib.Complexity.batchCandidates`: polynomial-time batch candidate enumeration for a
  truth-table reduction to a `P`-selective set.
* `Cslib.Complexity.maxEncodedLen`: maximum encoded length across a list of instances.
* `Cslib.Complexity.PolyMembershipComparable`: Ogihara's `g`-membership comparability.
* `Cslib.Complexity.PolyTimeSublinearTTReducible`: truth-table reduction with query bound
  `r x ^ b ≤ C * (|encA x| + 1) ^ a`.
* `Cslib.Complexity.SAT.orCNF`: linear-size Tseitin-selector CNF disjunction.

## Main results

* `Cslib.Complexity.trueVec_mem_batchCandidates`: the true membership vector of any batch appears
  among the `(xs.map r).sum + 1` selector-chain candidates.
* `Cslib.Complexity.SAT.mem_P_of_sublogMC`, `Cslib.Complexity.P_eq_NP_of_SAT_sublogMC`: Ogihara's
  `c log n`-membership-comparability collapse (`c < 1`).
* `Cslib.Complexity.PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_sublinearTT`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_btt`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_UNSAT_btt`: sublinear and bounded truth-table hardness
  for `NP` or `coNP` implies `P = NP`.
* `Cslib.Complexity.P_eq_UP_of_SAT_tt_mem_PSel`, `Cslib.Complexity.NP_eq_RP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.PH_eq_SigmaP_two_of_SAT_tt_mem_PSel`: unbounded truth-table collapses.

## References

* [M. Ogihara, *Polynomial-Time Membership Comparable Sets*][Ogihara1995]
* [S. Toda, *On polynomial-time truth-table reducibility of intractable sets to P-selective
  sets*][Toda1991Selective]
* [L. A. Hemaspaandra and L. Torenvliet, *Theory of Semi-Feasible
  Algorithms*][HemaspaandraTorenvliet2003]
* [H. Buhrman, L. Fortnow, L. Torenvliet, *Six Hypotheses in Search of a
  Theorem*][BuhrmanFortnowTorenvliet1997]
* [K.-I. Ko, *On self-reducibility and weak P-selectivity*][Ko1983]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [L. G. Valiant, V. V. Vazirani, *NP is as easy as detecting unique
  solutions*][ValiantVazirani1986]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Logic.PL Circuits.Boolean Probability Turing.MultiTapeTM

/-! ### Batch query sorting and selector-chain candidate enumeration -/

/-- Flatten the truth-table query batches of all inputs in `xs` into a single list. -/
private def batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (xs : List α) : List β :=
  xs.flatMap fun x => (List.range (r x)).map fun i => q (x, i)

private theorem length_batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (xs : List α) :
    (batchQueries r q xs).length = (xs.map r).sum := by
  simp [batchQueries, List.length_flatMap]

/-- Indexing into `batchQueries` at the offset of `xs[m]` plus `i` recovers `q (xs[m], i)`. -/
private theorem getElem_batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) :
    ∀ (xs : List α) {m i : ℕ} (hm : m < xs.length), i < r xs[m] →
      ∃ hlt : ((xs.take m).map r).sum + i < (batchQueries r q xs).length,
        (batchQueries r q xs)[((xs.take m).map r).sum + i]'hlt = q (xs[m], i)
  | [], _, _, hm, _ => (Nat.not_lt_zero _ hm).elim
  | x :: xs, 0, i, _, hi => by
    simp only [List.getElem_cons_zero] at hi
    refine ⟨by simp [batchQueries]; omega, ?_⟩
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, batchQueries,
      List.flatMap_cons, List.getElem_cons_zero]
    rw [List.getElem_append_left (by simp [hi])]
    simp
  | x :: xs, m + 1, i, hm, hi => by
    have hm' : m < xs.length := Nat.lt_of_succ_lt_succ hm
    simp only [List.getElem_cons_succ] at hi
    obtain ⟨hlt, hget⟩ := getElem_batchQueries r q xs hm' hi
    let pre := (List.range (r x)).map fun j => q (x, j)
    have hpre : pre.length = r x := by simp [pre]
    have hidx : ((List.take (m + 1) (x :: xs)).map r).sum + i =
        pre.length + (((xs.take m).map r).sum + i) := by
      simp [hpre, Nat.add_assoc]
    have hlt_app : pre.length + (((xs.take m).map r).sum + i) <
        (pre ++ batchQueries r q xs).length := by
      rw [List.length_append]; omega
    have hlt_orig : ((List.take (m + 1) (x :: xs)).map r).sum + i <
        (batchQueries r q (x :: xs)).length := by
      rw [hidx]; simpa [batchQueries, pre] using hlt_app
    refine ⟨hlt_orig, ?_⟩
    have hget_app : (pre ++ batchQueries r q xs)[pre.length + (((xs.take m).map r).sum + i)]'
        hlt_app = q (xs[m], i) := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simpa using hget
    simpa only [batchQueries, List.flatMap_cons, pre, hidx, List.getElem_cons_succ] using hget_app

/-- Sort all query indices `0, ..., (batchQueries r q xs).length - 1` into a selector covering
chain using `selectorChain` on `(batchQueries r q xs).zipIdx`. -/
private def batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : List ℕ :=
  (selectorChain (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
    (batchQueries r q xs).zipIdx).map Prod.snd

private theorem perm_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) :
    (batchOrder r q g xs).Perm (List.range (batchQueries r q xs).length) := by
  have hperm := (perm_selectorChain (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
    (batchQueries r q xs).zipIdx).map Prod.snd
  exact hperm.trans (List.Perm.of_eq (List.ext_getElem (by simp) fun i hi _ => by simp))

private theorem length_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : (batchOrder r q g xs).length = (xs.map r).sum := by
  rw [(perm_batchOrder r q g xs).length_eq, List.length_range, length_batchQueries]

private theorem nodup_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : (batchOrder r q g xs).Nodup :=
  (perm_batchOrder r q g xs).nodup_iff.mpr List.nodup_range

/-- The candidate decision vector produced by evaluating the combiner `d` on every input in `xs`
at cut `t` of the sorted batch index order. -/
private def batchCutVec {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool) (order : List ℕ)
    (xs : List α) (t : ℕ) : List Bool :=
  xs.zipIdx.map fun p => d (p.1, cutAnswers order ((xs.take p.2).map r).sum (r p.1) t)

/-- Enumerate all `(xs.map r).sum + 1` selector-chain candidate membership vectors for `xs`. -/
def batchCandidates {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List (List Bool) :=
  let order := batchOrder r q g xs
  (List.range (order.length + 1)).map (batchCutVec r d order xs)

/-- `batchCandidates` outputs exactly `(xs.map r).sum + 1` candidate vectors. -/
@[simp]
theorem length_batchCandidates {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) :
    (batchCandidates r q d g xs).length = (xs.map r).sum + 1 := by
  simp [batchCandidates, length_batchOrder]

/-- Every candidate vector produced by `batchCandidates` has length `xs.length`. -/
theorem length_of_mem_batchCandidates {α β : Type*} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool} {xs : List α} {v : List Bool}
    (hv : v ∈ batchCandidates r q d g xs) : v.length = xs.length := by
  simp only [batchCandidates, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp [batchCutVec]

/-- **Selector-chain batch completeness.** For any truth-table reduction `(r, q, d)` from `L` to
`B` and any Boolean selector `g` for `B`, the true membership vector of `xs` in `L` belongs to
`batchCandidates r q d g xs`. -/
theorem trueVec_mem_batchCandidates {α β : Type*} {L : Set α} {B : Set β}
    {r : α → ℕ} {q : α × ℕ → β} {d : α × List Bool → Bool} {g : β × β → Bool}
    (hsel : ∀ u v, u ∈ B ∨ v ∈ B → (if g (u, v) then u else v) ∈ B)
    (hred : ∀ x, x ∈ L ↔ d (x, truthTableAnswers (q ⁻¹' B) r x) = true)
    (xs : List α) :
    (letI := Classical.propDecidable; xs.map fun x => decide (x ∈ L)) ∈
      batchCandidates r q d g xs := by
  classical
  let qs := batchQueries r q xs
  let g' : (β × ℕ) × (β × ℕ) → Bool := fun p => g (p.1.1, p.2.1)
  let chain := selectorChain g' qs.zipIdx
  let order := batchOrder r q g xs
  have horder : order = chain.map Prod.snd := rfl
  let A' : Set (β × ℕ) := {p | p.1 ∈ B}
  have hsel' : ∀ p₁ p₂, p₁ ∈ A' ∨ p₂ ∈ A' → (if g' (p₁, p₂) then p₁ else p₂) ∈ A' := by
    intro p₁ p₂ hp
    by_cases h : g (p₁.1, p₂.1) = true <;> simpa [g', A', h] using hsel p₁.1 p₂.1 hp
  obtain ⟨k, hk_chain, hcut_chain⟩ := exists_cut_selectorChain hsel' qs.zipIdx
  have hk : k ≤ order.length := by simpa [horder, chain] using hk_chain
  have hperm_zip : chain.Perm qs.zipIdx := perm_selectorChain g' qs.zipIdx
  let P : ℕ → Prop := fun idx => ∃ h : idx < qs.length, qs[idx]'h ∈ B
  have hmem_zip : ∀ {p : β × ℕ}, p ∈ chain → ∃ h : p.2 < qs.length, p.1 = qs[p.2]'h := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm_zip.mem_iff.mp hp)
    simp only [List.length_zipIdx] at hj
    exact ⟨by simpa using hj, by simp⟩
  have hcut : ∀ i (hi : i < order.length), P order[i] ↔ i < k := fun i hi => by
    have hi' : i < chain.length := by simpa [horder] using hi
    obtain ⟨hlt, heq⟩ := hmem_zip (List.getElem_mem hi')
    have hiff : (chain[i]'hi').1 ∈ B ↔ i < k := by simpa [chain, A'] using hcut_chain i hi'
    simp only [horder, List.getElem_map, P]
    exact ⟨fun ⟨_, hB⟩ => hiff.mp (by rwa [heq]),
      fun hik => ⟨hlt, by rw [← heq]; exact hiff.mpr hik⟩⟩
  have hk_mem : k ∈ List.range (order.length + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  refine List.mem_map.mpr ⟨k, hk_mem, ?_⟩
  refine List.ext_getElem (by simp [batchCutVec]) fun m hm _ => ?_
  have hm' : m < xs.length := by simpa [batchCutVec] using hm
  simp only [batchCutVec, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hans : cutAnswers order ((xs.take m).map r).sum (r xs[m]) k =
      truthTableAnswers (q ⁻¹' B) r xs[m] := by
    rw [cutAnswers, truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < r xs[m] := List.mem_range.mp hi
    obtain ⟨hlt, hget⟩ := getElem_batchQueries r q xs hm' hi'
    have hmem : ((xs.take m).map r).sum + i ∈ order :=
      (perm_batchOrder r q g xs).mem_iff.mpr (List.mem_range.mpr hlt)
    rw [any_take_eq_decide_of_cut (nodup_batchOrder r q g xs) hk hcut hmem]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [Set.mem_preimage, P]
    exact ⟨fun ⟨_, hB⟩ => hget ▸ hB, fun hB => ⟨hlt, hget.symm ▸ hB⟩⟩
  rw [hans, Bool.eq_iff_iff, decide_eq_true_eq, hred xs[m]]

private theorem computableInPolyTime_sum_map_unary {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {l : γ → List α} {f : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hf : ComputableInPolyTime f encA encUnary) :
    ComputableInPolyTime (fun x => ((l x).map f).sum) encIn encUnary := by
  have hrep : ComputableInPolyTime
      (fun x => (l x).flatMap fun a => List.replicate (f a) true) encIn (encList encBool) :=
    ComputableInPolyTime.flatMapWithInput hl
      (ComputableInPolyTime.replicate (by polytime) (by polytime))
  exact ((ComputableInPolyTime.length_list encBool).comp hrep).of_enc_eq fun x => by
    simp [List.length_flatMap]

private theorem computableInPolyTime_batchQueries {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB) :
    ComputableInPolyTime (batchQueries r q) (encList encA) (encList encB) := by
  unfold batchQueries
  exact ComputableInPolyTime.flatMapWithInput (by polytime)
    (ComputableInPolyTime.listTabulate (by polytime) (by polytime))

private theorem computableInPolyTime_batchOrder {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (batchOrder r q g) (encList encA) (encList encUnary) := by
  have hqs := computableInPolyTime_batchQueries hr hq
  have hg' : ComputableInPolyTime
      (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
      (encProd (encProd encB encUnary) (encProd encB encUnary)) encBool :=
    hg.comp (by polytime)
  have hchain :=
    computableInPolyTime_selectorChain hg' ((ComputableInPolyTime.zipIdx encB).comp hqs)
  exact ComputableInPolyTime.mapWithInput hchain (by polytime)

/-- `batchCandidates` is computable in polynomial time whenever the reduction data and selector
are. -/
theorem computableInPolyTime_batchCandidates {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (batchCandidates r q d g) (encList encA) (encList encBits) := by
  have hord := computableInPolyTime_batchOrder hr hq hg
  have hcut : ComputableInPolyTime
      (fun p : (List α × ℕ) × (α × ℕ) =>
        d (p.2.1, cutAnswers (batchOrder r q g p.1.1) ((p.1.1.take p.2.2).map r).sum
          (r p.2.1) p.1.2))
      (encProd (encProd (encList encA) encUnary) (encProd encA encUnary)) encBool := by
    let encL := encProd (encList encA) encUnary
    let encR := encProd encA encUnary
    have hxs : ComputableInPolyTime (fun p : (List α × ℕ) × (α × ℕ) => p.1.1)
        (encProd encL encR) (encList encA) :=
      (ComputableInPolyTime.fst (encList encA) encUnary).comp (ComputableInPolyTime.fst encL encR)
    have ht : ComputableInPolyTime (fun p : (List α × ℕ) × (α × ℕ) => p.1.2)
        (encProd encL encR) encUnary :=
      (ComputableInPolyTime.snd (encList encA) encUnary).comp (ComputableInPolyTime.fst encL encR)
    have hx : ComputableInPolyTime (fun p : (List α × ℕ) × (α × ℕ) => p.2.1)
        (encProd encL encR) encA :=
      (ComputableInPolyTime.fst encA encUnary).comp (ComputableInPolyTime.snd encL encR)
    have hm : ComputableInPolyTime (fun p : (List α × ℕ) × (α × ℕ) => p.2.2)
        (encProd encL encR) encUnary :=
      (ComputableInPolyTime.snd encA encUnary).comp (ComputableInPolyTime.snd encL encR)
    have htake := ComputableInPolyTime.listTakeWithInput hxs hm
    have hoff := computableInPolyTime_sum_map_unary htake hr
    have hca := computableInPolyTime_cutAnswers (hord.comp hxs) hoff (hr.comp hx) ht
    exact hd.comp (hx.prod hca)
  have hvec : ComputableInPolyTime
      (fun p : List α × ℕ => batchCutVec r d (batchOrder r q g p.1) p.1 p.2)
      (encProd (encList encA) encUnary) encBits := by
    unfold batchCutVec
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encA).comp (by polytime))
        hcut)
  have hcnt : ComputableInPolyTime (fun xs : List α => (batchOrder r q g xs).length + 1)
      (encList encA) encUnary :=
    ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.length_list encUnary).comp hord).prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.listTabulate hcnt hvec

/-! ### Membership comparability and sublinear truth-table reductions -/

/-- The maximum encoded length of the elements of `xs` (zero on the empty list). -/
@[expose] def maxEncodedLen {α : Type*} (enc : α ↪ List Bool) (xs : List α) : ℕ :=
  xs.foldl (fun m x => max m (enc x).length) 0

private theorem le_maxEncodedLen_of_mem {α : Type*} (enc : α ↪ List Bool) {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ maxEncodedLen enc xs := by
  have hgen : ∀ (l : List α) (init : ℕ),
      init ≤ l.foldl (fun m y => max m (enc y).length) init ∧
      ∀ y ∈ l, (enc y).length ≤ l.foldl (fun m z => max m (enc z).length) init := fun l => by
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (enc a).length)
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (le_max_right _ _).trans h1
      · exact h2 y hy'
  exact (hgen xs 0).2 x hx

private theorem exists_eq_maxEncodedLen_of_ne_nil {α : Type*} (enc : α ↪ List Bool) :
    ∀ {xs : List α}, xs ≠ [] → ∃ x ∈ xs, maxEncodedLen enc xs = (enc x).length
  | [], h => (h rfl).elim
  | y :: rest, _ => by
    by_cases hr : rest = []
    · subst hr; exact ⟨y, List.mem_cons_self, by simp [maxEncodedLen]⟩
    · obtain ⟨z, hz, hzeq⟩ := exists_eq_maxEncodedLen_of_ne_nil enc hr
      have hfold : ∀ (l' : List α) (a b : ℕ),
          l'.foldl (fun m x => max m (enc x).length) (max a b) =
            max a (l'.foldl (fun m x => max m (enc x).length) b) := fun l' => by
        induction l' with
        | nil => intros; rfl
        | cons w ws ihw =>
          intro a b
          simp only [List.foldl_cons, max_assoc]
          exact ihw a (max b (enc w).length)
      have hmax_cons : maxEncodedLen enc (y :: rest) =
          max (enc y).length (maxEncodedLen enc rest) := by
        simpa [maxEncodedLen] using hfold rest (enc y).length 0
      rw [hmax_cons, hzeq]
      rcases le_total (enc y).length (enc z).length with hle' | hle'
      · exact ⟨z, List.mem_cons_of_mem _ hz, max_eq_right hle'⟩
      · exact ⟨y, List.mem_cons_self, max_eq_left hle'⟩

/-- **Ogihara's `g`-membership comparability** [Ogihara1995]: a polynomial-time function
`f : List α → List Bool` rules out one length-`xs.length` membership vector for every list `xs`
with `xs.length ≥ g (maxEncodedLen enc xs)`. -/
@[expose] def PolyMembershipComparable {α : Type} (g : ℕ → ℕ) (enc : α ↪ List Bool)
    (A : Set α) : Prop :=
  ∃ f : List α → List Bool,
    ComputableInPolyTime f (encList enc) encBits ∧
    ∀ xs : List α, g (maxEncodedLen enc xs) ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun x => decide (x ∈ A))

/-- No set is `0`-membership comparable: on the empty list, the unique length-`0` vector cannot be
avoided. -/
theorem not_polyMembershipComparable_zero {α : Type} (enc : α ↪ List Bool) (A : Set α) :
    ¬ PolyMembershipComparable (fun _ => 0) enc A := by
  rintro ⟨f, -, hf⟩
  obtain ⟨hlen, hne⟩ := hf [] le_rfl
  exact hne (by simpa using List.eq_nil_of_length_eq_zero hlen)

/-- Increasing the threshold `g` preserves membership comparability. -/
theorem PolyMembershipComparable.mono {α : Type} {g₁ g₂ : ℕ → ℕ} {enc : α ↪ List Bool}
    {A : Set α} (h : PolyMembershipComparable g₁ enc A) (hle : ∀ n, g₁ n ≤ g₂ n) :
    PolyMembershipComparable g₂ enc A :=
  let ⟨f, hf, hspec⟩ := h
  ⟨f, hf, fun xs hxs => hspec xs ((hle _).trans hxs)⟩

/-- `1`-membership comparability characterizes `P` [Ogihara1995]. -/
theorem polyMembershipComparable_one_iff_mem_P {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PolyMembershipComparable (fun _ => 1) enc A ↔ A ∈ P enc := by
  classical
  constructor
  · rintro ⟨f, hf, hspec⟩
    have hf1 : ComputableInPolyTime (fun x : α => !(f [x]).getD 0 false) enc encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (by polytime) (by polytime) false)
    refine ⟨_, hf1, fun x => ?_⟩
    obtain ⟨hlen, hne⟩ := hspec [x] le_rfl
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
    rw [hb] at hne ⊢
    cases b <;> cases h : decide (x ∈ A) <;> simp_all
  · rintro ⟨d, hd, hA⟩
    refine ⟨fun xs => xs.map fun x => !(d x),
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.mapWithInput (by polytime) (by polytime)),
      fun xs hxs => ⟨by simp, fun heq => ?_⟩⟩
    cases xs with
    | nil => simp at hxs
    | cons x rest =>
      have h0 := congrArg List.head? heq
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h0
      have hdx : d x = decide (x ∈ A) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (hA x).symm
      rw [hdx] at h0
      cases decide (x ∈ A) <;> simp at h0

private def pselAvoid {α : Type} (g : α × α → Bool) : List α → List Bool
  | [] => []
  | [_] => [false]
  | x :: y :: rest =>
    (if g (x, y) then [false, true] else [true, false]) ++ List.replicate rest.length false

private theorem computableInPolyTime_pselAvoid {α : Type} {enc : α ↪ List Bool}
    {g : α × α → Bool} (hg : ComputableInPolyTime g (encProd enc enc) encBool) :
    ComputableInPolyTime (pselAvoid g) (encList enc) encBits := by
  have h0 : ComputableInPolyTime (fun xs : List α => xs[0]?) (encList enc)
      (encSilentOption enc) :=
    ComputableInPolyTime.getElem? ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime (fun p : List α × α => p.1[1]?)
      (encProd (encList enc) enc) (encSilentOption enc) :=
    ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const 1)
  have hpair : ComputableInPolyTime
      (fun p : (List α × α) × α =>
        (if g (p.1.2, p.2) then [false, true] else [true, false]) ++
          List.replicate (p.1.1.length - 2) false)
      (encProd (encProd (encList enc) enc) enc) encBits := by
    have hrep : ComputableInPolyTime
        (fun p : (List α × α) × α => List.replicate (p.1.1.length - 2) false)
        (encProd (encProd (encList enc) enc) enc) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (by polytime) (ComputableInPolyTime.const false))
    have hpre : ComputableInPolyTime
        (fun p : (List α × α) × α => if g (p.1.2, p.2) then [false, true] else [true, false])
        (encProd (encProd (encList enc) enc) enc) encBits := by polytime
    exact ComputableInPolyTime.bitsAppend hpre hrep
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List α × α) (y : α) =>
      (if g (p.2, y) then [false, true] else [true, false]) ++
        List.replicate (p.1.length - 2) false)
    h1 (ComputableInPolyTime.const [false]) hpair
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (xs : List α) (x : α) =>
      (xs[1]?).elim [false] fun y =>
        (if g (x, y) then [false, true] else [true, false]) ++
          List.replicate (xs.length - 2) false)
    h0 (ComputableInPolyTime.const []) hbody).of_enc_eq fun xs => by
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => rfl
        | cons y tl => simp [pselAvoid]

/-- Every `P`-selective set is `2`-membership comparable. -/
theorem PSel.polyMembershipComparable_two {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSel enc) : PolyMembershipComparable (fun _ => 2) enc A := by
  classical
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hA
  refine ⟨pselAvoid g, computableInPolyTime_pselAvoid hg, fun xs hxs => ?_⟩
  rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hxs
  · simp at hxs
  · refine ⟨by cases hxy : g (x, y) <;> simp [pselAvoid, hxy], fun heq => ?_⟩
    have h0 := congrArg (fun l => l.getD 0 false) heq
    have h1 := congrArg (fun l => l.getD 1 false) heq
    cases hxy : g (x, y)
    · simp only [pselAvoid, hxy, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      have hx : x ∈ A := of_decide_eq_true h0.symm
      have hy : y ∉ A := of_decide_eq_false h1.symm
      exact hy (by simpa [hxy] using hsel x y (.inl hx))
    · simp only [pselAvoid, hxy, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      have hx : x ∉ A := of_decide_eq_false h0.symm
      have hy : y ∈ A := of_decide_eq_true h1.symm
      exact hx (by simpa [hxy] using hsel x y (.inr hy))

/-- A polynomial-time truth-table reduction from `L` to `B` whose query count satisfies
`(r x) ^ b ≤ C * ((encA x).length + 1) ^ a` (`O(n^{a/b})` queries). When `a < b`, this is a
strictly sublinear polynomial query bound. -/
@[expose] def PolyTimeSublinearTTReducible {α β : Type} (a b : ℕ) (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (L : Set α) (B : Set β) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → β) (d : α × List Bool → Bool) (C : ℕ),
    (ComputableInPolyTime r encA encUnary ∧
      ComputableInPolyTime q (encProd encA encUnary) encB ∧
      ComputableInPolyTime d (encProd encA encBits) encBool ∧
      ∀ x, (r x) ^ b ≤ C * ((encA x).length + 1) ^ a) ∧
    ∀ x, x ∈ L ↔ d (x, truthTableAnswers (q ⁻¹' B) r x) = true

/-- Every sublinear truth-table reduction is a polynomial-time truth-table reduction. -/
theorem PolyTimeSublinearTTReducible.polyTimeTruthTableReducible {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeTruthTableReducible encA encB L B :=
  let ⟨r, q, d, _, ⟨hr, hq, hd, _⟩, hred⟩ := h
  ⟨r, q, d, ⟨hr, hq, hd⟩, hred⟩

/-- Complementing the source language preserves sublinear truth-table reducibility. -/
theorem PolyTimeSublinearTTReducible.compl_left {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeSublinearTTReducible a b encA encB Lᶜ B := by
  obtain ⟨r, q, d, C, ⟨hr, hq, hd, hbound⟩, hred⟩ := h
  refine ⟨r, q, fun p => !d p, C, ⟨hr, hq, by fun_prop, hbound⟩, fun x => ?_⟩
  simp [hred x]

/-- Complementing the target language preserves sublinear truth-table reducibility. -/
theorem PolyTimeSublinearTTReducible.compl_right {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeSublinearTTReducible a b encA encB L Bᶜ := by
  obtain ⟨r, q, d, C, ⟨hr, hq, hd, hbound⟩, hred⟩ := h
  refine ⟨r, q, fun p => d (p.1, p.2.map (!·)), C, ⟨hr, hq, by fun_prop, hbound⟩, fun x => ?_⟩
  dsimp only
  rw [hred x, Set.preimage_compl, truthTableAnswers_compl, List.map_map]
  simp [Function.comp_def]

/-- Every bounded truth-table reduction is a sublinear `O(1)` (`a = 0, b = 1`) truth-table
reduction. -/
theorem PolyTimeBTTReducible.polyTimeSublinearTTReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeBTTReducible encA encB L B) :
    PolyTimeSublinearTTReducible 0 1 encA encB L B := by
  obtain ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hred⟩ := h
  exact ⟨r, q, d, k, ⟨hr, hq, hd, fun x => by simpa using hrk x⟩, hred⟩

/-! ### Sublinear truth-table reductions to `P`-selective sets yield `c log n`-MC (`c < 1`) -/

private theorem exists_missed_of_length_lt {α : Type*} {scan cands : List α}
    (hnodup : scan.Nodup) (hlt : cands.length < scan.length) :
    ∃ v ∈ scan, v ∉ cands := by
  classical
  by_contra hall
  push Not at hall
  have hsub : scan.toFinset ⊆ cands.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hall v (List.mem_toFinset.mp hv))
  have hcard : scan.length ≤ cands.length := calc
    scan.length = scan.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ cands.toFinset.card := Finset.card_le_card hsub
    _ ≤ cands.length := List.toFinset_card_le cands
  omega

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow_le_two_pow_add_sq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (k + 1) ^ m ≤ 2 ^ (k + m * m) := by
  set q := k / m
  have h1 : k + 1 ≤ m * (q + 1) := by
    have hdm : m * q + k % m = k := Nat.div_add_mod k m
    have hmod : k % m < m := Nat.mod_lt k (by omega)
    rw [Nat.mul_add_one]
    omega
  have h2 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have h3 : q + 1 ≤ 2 ^ q := succ_le_two_pow q
  have hbase : k + 1 ≤ 2 ^ (q + m) := calc
    k + 1 ≤ m * (q + 1) := h1
    _ ≤ 2 ^ m * 2 ^ q := Nat.mul_le_mul h2 h3
    _ = 2 ^ (q + m) := by rw [← Nat.pow_add, Nat.add_comm]
  calc (k + 1) ^ m ≤ (2 ^ (q + m)) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ (q * m + m * m) := by rw [← Nat.pow_mul, Nat.add_mul]
    _ ≤ 2 ^ (k + m * m) := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (by rw [Nat.mul_comm]; exact Nat.mul_div_le k m) _)

private theorem sum_map_le_length_mul_max {α : Type*} (r : α → ℕ) (xs : List α) :
    ∃ R : ℕ, (xs.map r).sum ≤ xs.length * R ∧ (R = 0 ∨ ∃ x ∈ xs, r x = R) := by
  induction xs with
  | nil => exact ⟨0, by simp, .inl rfl⟩
  | cons x rest ih =>
    obtain ⟨R, hsum, hR⟩ := ih
    refine ⟨max (r x) R, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 : r x ≤ max (r x) R := le_max_left _ _
      have h2 : rest.length * R ≤ rest.length * max (r x) R :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      omega
    · rcases le_total (r x) R with hle | hle
      · rw [max_eq_right hle]
        exact hR.imp id fun ⟨y, hy, hyR⟩ => ⟨y, List.mem_cons_of_mem _ hy, hyR⟩
      · rw [max_eq_left hle]
        exact .inr ⟨x, List.mem_cons_self, rfl⟩

private theorem sublinear_sum_lt_two_pow {a b C k N M : ℕ} (hab : a < b)
    (hMb : (M + 1) ^ b ≤ (k + 1) ^ b * ((C + 1) * (N + 1) ^ a))
    (hk : (2 * a * Nat.log 2 (N + 1) + (4 * b * b + 2 * (C + 1) + 2 * a)) / (2 * b - 1) + 1 ≤ k) :
    M + 1 < 2 ^ k := by
  have hb1 : 1 ≤ b := by omega
  have hsq : ((M + 1) ^ b) ^ 2 ≤ (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := by
    calc ((M + 1) ^ b) ^ 2
        ≤ ((k + 1) ^ b * ((C + 1) * (N + 1) ^ a)) ^ 2 := Nat.pow_le_pow_left hMb 2
      _ = (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := by
          simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b 2, Nat.mul_comm a 2]
  have hpowk : (k + 1) ^ (2 * b) ≤ 2 ^ (k + 4 * b * b) := by
    convert pow_le_two_pow_add_sq (m := 2 * b) (by omega) k using 2; ring
  have hpowC : (C + 1) ^ 2 < 2 ^ (2 * (C + 1)) := calc
    (C + 1) ^ 2 < (2 ^ (C + 1)) ^ 2 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (2 * (C + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpowN : (N + 1) ^ (2 * a) ≤ 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a) := calc
    (N + 1) ^ (2 * a) ≤ (2 ^ (Nat.log 2 (N + 1) + 1)) ^ (2 * a) :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) (N + 1)).le _
    _ = 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a) := by
        rw [← Nat.pow_mul, Nat.mul_comm, Nat.mul_add_one]
  have hexp : k + 4 * b * b + 2 * (C + 1) + (2 * a * Nat.log 2 (N + 1) + 2 * a) ≤ 2 * b * k := by
    set X := 2 * a * Nat.log 2 (N + 1) + (4 * b * b + 2 * (C + 1) + 2 * a)
    have hmul : X < (2 * b - 1) * (X / (2 * b - 1) + 1) := by
      have hdm : (2 * b - 1) * (X / (2 * b - 1)) + X % (2 * b - 1) = X :=
        Nat.div_add_mod X (2 * b - 1)
      have hmod := Nat.mod_lt X (by omega : 0 < 2 * b - 1)
      rw [Nat.mul_add_one]; omega
    have hle : X ≤ (2 * b - 1) * k := (Nat.le_of_lt hmul).trans (Nat.mul_le_mul_left _ hk)
    have hsplit : (2 * b - 1) * k + k = 2 * b * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hfinal : (M + 1) ^ (2 * b) < (2 ^ k) ^ (2 * b) := calc
    (M + 1) ^ (2 * b) = ((M + 1) ^ b) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := hsq
    _ < 2 ^ (k + 4 * b * b) * (2 ^ (2 * (C + 1)) * 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a)) :=
        Nat.mul_lt_mul_of_le_of_lt' hpowk
          (Nat.mul_lt_mul_of_lt_of_le' hpowC hpowN (by positivity)) (by positivity)
    _ = 2 ^ (k + 4 * b * b + 2 * (C + 1) + (2 * a * Nat.log 2 (N + 1) + 2 * a)) := by
        simp only [← Nat.pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (2 * b * k) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ k) ^ (2 * b) := by rw [← Nat.pow_mul, Nat.mul_comm]
  by_contra hge
  push Not at hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hge (2 * b)) hfinal

private def sublinearAvoid {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List Bool :=
  let cands := batchCandidates r q d g xs
  let scan := (List.range (cands.length + 1)).map (lowBits xs.length)
  (scan.find? fun v => !(cands.any fun c => decide (c = v))).getD
    (List.replicate xs.length false)

private theorem computableInPolyTime_sublinearAvoid {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (sublinearAvoid r q d g) (encList encA) encBits := by
  have hcands := computableInPolyTime_batchCandidates hr hq hd hg
  have hscan : ComputableInPolyTime
      (fun xs : List α => (List.range ((batchCandidates r q d g xs).length + 1)).map
        (lowBits xs.length))
      (encList encA) (encList encBits) := by
    have hlow : ComputableInPolyTime (fun p : List α × ℕ => lowBits p.1.length p.2)
        (encProd (encList encA) encUnary) encBits :=
      ComputableInPolyTime.bitsLow (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.listTabulate (by polytime) hlow
  have htest : ComputableInPolyTime
      (fun p : List α × List Bool =>
        !((batchCandidates r q d g p.1).any fun c => decide (c = p.2)))
      (encProd (encList encA) encBits) encBool := by
    have heq : ComputableInPolyTime
        (fun p : (List α × List Bool) × List Bool => decide (p.2 = p.1.2))
        (encProd (encProd (encList encA) encBits) encBits) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hany := ComputableInPolyTime.anyWithInput
      (test := fun (p : List α × List Bool) (c : List Bool) => decide (c = p.2))
      (hcands.comp (ComputableInPolyTime.fst _ _)) heq
    exact ComputableInPolyTime.bool_not.comp hany
  have hfall : ComputableInPolyTime (fun xs : List α => List.replicate xs.length false)
      (encList encA) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (by polytime) (ComputableInPolyTime.const false))
  exact ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput hscan htest) hfall

/-- **Sublinear truth-table reductions to `P`-selective sets yield `c log n`-membership
comparability (`c < 1`)** [Ogihara1995]. -/
theorem PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hab : a < b) (hred : PolyTimeSublinearTTReducible a b encA encB L B)
    (hB : B ∈ PSel encB) :
    ∃ C₀ : ℕ, PolyMembershipComparable
      (fun N => (2 * a * Nat.log 2 (N + 1) + C₀) / (2 * b - 1) + 1) encA L := by
  classical
  obtain ⟨r, q, d, C, ⟨hr, hq, hd, hbound⟩, hL⟩ := hred
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  refine ⟨4 * b * b + 2 * (C + 1) + 2 * a, sublinearAvoid r q d g,
    computableInPolyTime_sublinearAvoid hr hq hd hg, fun xs hxs => ?_⟩
  set N := maxEncodedLen encA xs
  set M := (xs.map r).sum
  obtain ⟨R, hMle, hR⟩ := sum_map_le_length_mul_max r xs
  have hR_pow : (max R 1) ^ b ≤ (C + 1) * (N + 1) ^ a := by
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · simp only [max_eq_right (Nat.zero_le 1), one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · rw [max_eq_left hRpos]
      obtain ⟨x, hx, rfl⟩ := hR.resolve_left (by omega)
      exact (hbound x).trans (Nat.mul_le_mul (Nat.le_succ C)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (le_maxEncodedLen_of_mem encA hx) 1) a))
  have hMb : (M + 1) ^ b ≤ (xs.length + 1) ^ b * ((C + 1) * (N + 1) ^ a) := by
    have h1 : M + 1 ≤ (xs.length + 1) * max R 1 := by
      have hm1 : 1 ≤ max R 1 := le_max_right R 1
      have hRm : R ≤ max R 1 := le_max_left R 1
      calc M + 1 ≤ xs.length * R + 1 := Nat.add_le_add_right hMle 1
        _ ≤ xs.length * max R 1 + max R 1 := Nat.add_le_add (Nat.mul_le_mul_left _ hRm) hm1
        _ = (xs.length + 1) * max R 1 := by rw [Nat.add_one_mul]
    calc (M + 1) ^ b ≤ ((xs.length + 1) * max R 1) ^ b := Nat.pow_le_pow_left h1 b
      _ = (xs.length + 1) ^ b * (max R 1) ^ b := Nat.mul_pow _ _ _
      _ ≤ (xs.length + 1) ^ b * ((C + 1) * (N + 1) ^ a) := Nat.mul_le_mul_left _ hR_pow
  have hMlt : M + 1 < 2 ^ xs.length := sublinear_sum_lt_two_pow hab hMb hxs
  set cands := batchCandidates r q d g xs
  set scan := (List.range (cands.length + 1)).map (lowBits xs.length)
  have hnodup : scan.Nodup := List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq => by
    rw [List.mem_range, length_batchCandidates] at hj₁ hj₂
    rw [← ofBits_lowBits (by omega : j₁ < 2 ^ xs.length),
      ← ofBits_lowBits (by omega : j₂ < 2 ^ xs.length), heq]) List.nodup_range
  obtain ⟨v₀, hv₀_mem, hv₀_not⟩ :=
    exists_missed_of_length_lt (cands := cands) hnodup (by simp [scan])
  have hsome : (scan.find? fun v => !(cands.any fun c => decide (c = v))).isSome = true :=
    List.find?_isSome.mpr ⟨v₀, hv₀_mem, by
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact fun c hc hcv => hv₀_not (hcv ▸ hc)⟩
  obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp hsome
  have hv_not_mem : v ∉ cands := fun hv => by
    have htest := List.find?_some hv_eq
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at htest
    exact htest v hv rfl
  have hv_len : v.length = xs.length := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hv_eq)
    exact length_lowBits _ _
  have havoid_eq : sublinearAvoid r q d g xs = v := by
    dsimp only [sublinearAvoid]
    change (scan.find? fun v => !(cands.any fun c => decide (c = v))).getD _ = v
    rw [hv_eq]; rfl
  rw [havoid_eq]
  exact ⟨hv_len, fun heq => hv_not_mem (heq ▸ trueVec_mem_batchCandidates hsel hL xs)⟩

/-! ### Linear-size CNF disjunction and Ogihara's `c log n`-MC collapse -/

namespace SAT

/-- Fresh variable strictly exceeding every variable occurring in `φ`. -/
private def freshVar (φ : CNF ℕ) : ℕ := φ.vars.sum + 1

private theorem lt_freshVar {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) : v < freshVar φ :=
  Nat.lt_succ_of_le (List.le_sum_of_mem hv)

private theorem size_freshVar_le (φ : CNF ℕ) : (freshVar φ).size ≤ 2 * (encCNF φ).length + 2 := by
  have hsum : φ.vars.sum.size ≤ (encCNF φ).length + φ.vars.length.size :=
    Nat.size_sum_le fun v hv => by
      simpa [encNat_apply, Nat.size_eq_bits_len] using length_encNat_le_of_mem_vars hv
  have hvl : φ.vars.length.size ≤ (encCNF φ).length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (length_vars_le φ)
  have hadd := Nat.size_add_le φ.vars.sum 1
  have h1 : (1 : ℕ).size = 1 := by decide
  rw [freshVar]
  omega

/-- Linear-size Tseitin-selector disjunction of a list of CNF formulas `fs`, using fresh selector
variables `selBase + 0, ..., selBase + (fs.length - 1)`. -/
@[expose] def orCNF (selBase : ℕ) (fs : List (CNF ℕ)) : CNF ℕ :=
  ((List.range fs.length).map fun i => (selBase + i, true)) ::
    fs.zipIdx.flatMap fun p => p.1.map fun c => (selBase + p.2, false) :: c

/-- `SAT.orCNF selBase fs` is satisfiable iff some formula in `fs` is satisfiable, provided
`selBase` exceeds every variable of every formula in `fs`. -/
theorem orCNF_mem_SAT_iff {selBase : ℕ} {fs : List (CNF ℕ)}
    (hfresh : ∀ ψ ∈ fs, ∀ v ∈ ψ.vars, v < selBase) :
    orCNF selBase fs ∈ SAT ↔ ∃ ψ ∈ fs, ψ ∈ SAT := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [orCNF, CNF.eval_cons, Bool.and_eq_true, Clause.eval_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff] at hσ
    obtain ⟨⟨l, hl, hlt⟩, hblocks⟩ := hσ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' : i < fs.length := List.mem_range.mp hi
    refine ⟨fs[i], List.getElem_mem hi', σ, (CNF.eval_eq_true_iff σ _).mpr fun c hc => ?_⟩
    have hmem : (fs[i], i) ∈ fs.zipIdx := List.mem_iff_getElem.mpr
      ⟨i, by simpa using hi', by simp⟩
    have hblock := (CNF.eval_eq_true_iff σ _).mp (hblocks (fs[i], i) hmem)
    have hcl := hblock ((selBase + i, false) :: c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [Clause.eval_cons, Literal.eval_mk, hlt] at hcl
    simpa using hcl
  · rintro ⟨ψ, hψ, σ, hσ⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
    let σ' : ℕ → Bool := fun v => if v < selBase then σ v else decide (v = selBase + i)
    refine ⟨σ', ?_⟩
    rw [orCNF, CNF.eval_cons, Bool.and_eq_true, Clause.eval_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff]
    refine ⟨⟨(selBase + i, true),
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, by simp [σ']⟩, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < fs.length := by simpa using hj
    simp only [List.getElem_zipIdx, Nat.zero_add, CNF.eval_map_eq_true_iff, Clause.eval_cons,
      Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
    intro c hc
    by_cases hji : j = i
    · subst hji
      right
      have hagree : ∀ v ∈ fs[j].vars, σ' v = σ v := fun v hv => by
        simp [σ', hfresh fs[j] (List.getElem_mem hj') v hv]
      have heval : fs[j].eval σ' = true := (CNF.eval_congr hagree).trans hσ
      exact (CNF.eval_eq_true_iff σ' _).mp heval c hc
    · left
      simp [σ', hji]

private theorem computableInPolyTime_orCNF {γ : Type} {encIn : γ ↪ List Bool}
    {selBase : γ → ℕ} {fs : γ → List (CNF ℕ)}
    (hsel : ComputableInPolyTime selBase encIn encNat)
    (hfs : ComputableInPolyTime fs encIn (encList encCNF)) :
    ComputableInPolyTime (fun x => orCNF (selBase x) (fs x)) encIn encCNF := by
  have hcl0 : ComputableInPolyTime
      (fun x => (List.range (fs x).length).map fun i => (selBase x + i, true))
      encIn (encClause encNat) :=
    ComputableInPolyTime.listTabulate ((ComputableInPolyTime.length_list encCNF).comp hfs)
      ((ComputableInPolyTime.binary_add' (hsel.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.const true))
  have hblocks : ComputableInPolyTime
      (fun x => (fs x).zipIdx.flatMap fun p => p.1.map fun c => (selBase x + p.2, false) :: c)
      encIn encCNF := by
    refine ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encCNF).comp hfs) ?_
    have hlit : ComputableInPolyTime
        (fun p : (γ × (CNF ℕ × ℕ)) × Clause ℕ => (selBase p.1.1 + p.1.2.2, false))
        (encProd (encProd encIn (encProd encCNF encUnary)) (encClause encNat))
        (encProd encNat encBool) :=
      (ComputableInPolyTime.binary_add' (hsel.comp (by polytime))
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))).prod
        (ComputableInPolyTime.const false)
    exact ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.cons' hlit (by polytime))
  exact SAT.computableInPolyTime_cons hcl0 hblocks

/-- Formula obtained by fixing the first `u.length` occurrences of `φ` to the bits of `u`. -/
private def prefixFormula (φ : CNF ℕ) (u : List Bool) : CNF ℕ :=
  units (φ.vars.zip u) ++ φ

private theorem prefixFormula_mem_SAT_iff {φ : CNF ℕ} {u : List Bool}
    (hu : u.length ≤ φ.vars.length) :
    prefixFormula φ u ∈ SAT ↔ (φ, u) ∈ witnessTree.prefixSet := by
  have hsv : ∀ {w : List Bool},
      strictVerifier (φ, w) = true ↔ ∃ σ, φ.eval σ = true ∧ w = φ.vars.map σ := by
    intro w
    simp only [strictVerifier, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨hV, hw⟩ => ⟨assignment φ w, hV, hw⟩, ?_⟩
    rintro ⟨σ, hσ, rfl⟩
    have hcongr : ∀ v ∈ φ.vars, assignment φ (φ.vars.map σ) v = σ v :=
      fun _ hv => assignment_vars_map φ σ hv
    exact ⟨(CNF.eval_congr hcongr).trans hσ,
      List.map_congr_left fun v hv => (hcongr v hv).symm⟩
  simp only [WitnessTree.prefixSet, witnessTree_len, witnessTree_verify, Set.mem_ofPred_eq,
    hsv, and_iff_right hu, prefixFormula, mem_SAT, CNF.Satisfiable, eval_units_append]
  constructor
  · rintro ⟨σ, hzip, hσ⟩
    refine ⟨φ.vars.map σ, List.length_map .., ⟨σ, hσ, rfl⟩, (φ.vars.map σ).drop u.length, ?_⟩
    have htake : (φ.vars.map σ).take u.length = u := by
      refine List.ext_getElem (by simp [hu]) fun i hi _ => ?_
      have hzi : i < (φ.vars.zip u).length := by simp; omega
      simpa [List.getElem_zip] using hzip _ (List.getElem_mem hzi)
    conv_lhs => arg 1; rw [← htake]
    exact List.take_append_drop u.length (φ.vars.map σ)
  · rintro ⟨_, -, ⟨σ, hσ, rfl⟩, t, ht⟩
    refine ⟨σ, fun l hl => ?_, hσ⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    have hi' : i < u.length := by simp at hi; omega
    have htake : (φ.vars.map σ).take u.length = u := by rw [← ht, List.take_left]
    have := congrArg (·[i]?) htake
    simp only [List.getElem?_take_of_lt hi', List.getElem?_map,
      List.getElem?_eq_getElem (hi'.trans_le hu), List.getElem?_eq_getElem hi',
      Option.map_some, Option.some.injEq] at this
    simpa [List.getElem_zip] using this

private theorem vars_prefixFormula_subset (φ : CNF ℕ) (u : List Bool) {v : ℕ}
    (hv : v ∈ (prefixFormula φ u).vars) : v ∈ φ.vars := by
  rw [prefixFormula, vars_units_append, List.mem_append] at hv
  rcases hv with h1 | h2
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h1
    exact (List.of_mem_zip hl).1
  · exact h2

private theorem length_encCNF_prefixFormula_le (φ : CNF ℕ) (u : List Bool) :
    (encCNF (prefixFormula φ u)).length ≤ 20 * ((encCNF φ).length + 1) ^ 2 := by
  rw [prefixFormula, length_encCNF_append]
  have h1 : (encCNF (units (φ.vars.zip u))).length ≤
      (φ.vars.zip u).length * (8 * (encCNF φ).length + 11) :=
    length_encCNF_units_le fun l hl => (List.of_mem_zip hl).1
  have h2 : (φ.vars.zip u).length ≤ (encCNF φ).length := by
    rw [List.length_zip]
    exact (Nat.min_le_left _ _).trans (length_vars_le φ)
  have h3 : (φ.vars.zip u).length * (8 * (encCNF φ).length + 11) ≤
      (encCNF φ).length * (8 * (encCNF φ).length + 11) := Nat.mul_le_mul_right _ h2
  set L := (encCNF φ).length
  have hsq : L * (8 * L + 11) + L ≤ 20 * (L + 1) ^ 2 := by
    have : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
    nlinarith
  omega

private theorem length_encCNF_map_cons_le (lit : Literal ℕ) (ψ : CNF ℕ) :
    (encCNF (ψ.map (lit :: ·))).length ≤
      (encCNF ψ).length * (4 * (encProd encNat encBool lit).length + 3) := by
  have hmap : (encCNF (ψ.map (lit :: ·))).length =
      (encCNF ψ).length + ψ.length * (4 * (encProd encNat encBool lit).length + 2) := by
    induction ψ with
    | nil => simp [encCNF]
    | cons c rest ih =>
      simp only [List.map_cons, encCNF, encList_cons, List.length_append, length_delimit,
        List.length_cons] at ih ⊢
      have := ih
      ring_nf at this ⊢
      omega
  have hlen : ψ.length ≤ (encCNF ψ).length := length_le_length_encList _ ψ
  rw [hmap]
  have := Nat.mul_le_mul_right (4 * (encProd encNat encBool lit).length + 2) hlen
  nlinarith

private theorem length_encCNF_orCNF_blocks_le {φ : CNF ℕ} {fs : List (CNF ℕ)} {B : ℕ}
    (hψ : ∀ ψ ∈ fs, (encCNF ψ).length ≤ 20 * ((encCNF φ).length + 1) ^ 2)
    (hlit : ∀ i < fs.length, (encProd encNat encBool (freshVar φ + i, false)).length ≤ B) :
    (encCNF (fs.zipIdx.flatMap fun p => p.1.map fun c =>
      (freshVar φ + p.2, false) :: c)).length ≤
      fs.length * (20 * ((encCNF φ).length + 1) ^ 2 * (4 * B + 3)) := by
  have hflat : ∀ (l : List (CNF ℕ × ℕ)),
      (∀ p ∈ l, p.1 ∈ fs ∧ p.2 < fs.length) →
      (encCNF (l.flatMap fun p => p.1.map fun c => (freshVar φ + p.2, false) :: c)).length ≤
        l.length * (20 * ((encCNF φ).length + 1) ^ 2 * (4 * B + 3)) := fun l => by
    induction l with
    | nil => intro _; simp [encCNF]
    | cons p rest ih =>
      intro hp
      rw [List.flatMap_cons, length_encCNF_append, List.length_cons, Nat.succ_mul]
      obtain ⟨hp1, hp2⟩ := hp p List.mem_cons_self
      have h1 := length_encCNF_map_cons_le (freshVar φ + p.2, false) p.1
      have h2 : (encCNF p.1).length * (4 * (encProd encNat encBool
          (freshVar φ + p.2, false)).length + 3) ≤
          20 * ((encCNF φ).length + 1) ^ 2 * (4 * B + 3) :=
        Nat.mul_le_mul (hψ p.1 hp1) (by have := hlit p.2 hp2; omega)
      have h3 := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
      omega
  simpa [List.length_zipIdx] using hflat fs.zipIdx fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < fs.length := by simpa using hj
    exact ⟨by simp, by simpa using hj'⟩

private theorem length_encCNF_orCNF_le {φ : CNF ℕ} {fs : List (CNF ℕ)} {k : ℕ}
    (hlen : fs.length ≤ 2 ^ k)
    (hψ : ∀ ψ ∈ fs, (encCNF ψ).length ≤ 20 * ((encCNF φ).length + 1) ^ 2) :
    (encCNF (orCNF (freshVar φ) fs)).length + 1 ≤
      2 ^ (k + 10) * ((encCNF φ).length + k + 1) ^ 3 := by
  set L := (encCNF φ).length
  set B := 8 * (L + k + 1)
  have hlit_le : ∀ i < fs.length, ∀ pol : Bool,
      (encProd encNat encBool (freshVar φ + i, pol)).length ≤ B := fun i hi pol => by
    have hisz : i.size ≤ k := Nat.size_le.mpr (hi.trans_le hlen)
    have hfsz := size_freshVar_le φ
    have hadd := Nat.size_add_le (freshVar φ) i
    simp only [length_encProd, encNat_apply, encBool_apply, List.length_singleton,
      Nat.size_eq_bits_len]
    omega
  have hcl0 : (encList (encProd encNat encBool)
      ((List.range fs.length).map fun i => (freshVar φ + i, true))).length ≤
      fs.length * (2 * B + 1) := by
    refine (length_encList_le _ _ (b := B) fun l hl => ?_).trans (by simp)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact hlit_le i (List.mem_range.mp hi) true
  have hblocks := length_encCNF_orCNF_blocks_le hψ fun i hi => hlit_le i hi false
  have h0' : 2 * (encList (encProd encNat encBool)
      ((List.range fs.length).map fun i => (freshVar φ + i, true))).length ≤
      2 ^ k * (4 * B + 2) := calc
    2 * _ ≤ 2 * (fs.length * (2 * B + 1)) := Nat.mul_le_mul_left 2 hcl0
    _ ≤ 2 * (2 ^ k * (2 * B + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hlen)
    _ = 2 ^ k * (4 * B + 2) := by ring
  have h1' : (encCNF (fs.zipIdx.flatMap fun p => p.1.map fun c =>
      (freshVar φ + p.2, false) :: c)).length ≤
      2 ^ k * (20 * (L + 1) ^ 2 * (4 * B + 3)) :=
    hblocks.trans (Nat.mul_le_mul_right _ hlen)
  have htot : (encCNF (orCNF (freshVar φ) fs)).length + 1 ≤
      2 ^ k * (4 * B + 3 + 20 * (L + 1) ^ 2 * (4 * B + 3) + 2) := by
    rw [orCNF, encCNF, encList_cons, List.length_append, length_delimit]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    change 2 * _ + 1 + (encCNF _).length + 1 ≤ _
    nlinarith
  have hpoly : 4 * B + 3 + 20 * (L + 1) ^ 2 * (4 * B + 3) + 2 ≤ 1024 * (L + k + 1) ^ 3 := by
    have h1 : 4 * B + 3 ≤ 35 * (L + k + 1) := by dsimp [B]; omega
    have h2 : 1 + 20 * (L + 1) ^ 2 ≤ 21 * (L + k + 1) ^ 2 := by nlinarith
    have h3 : (L + k + 1) ^ 3 = (L + k + 1) * (L + k + 1) ^ 2 := by ring
    nlinarith
  calc (encCNF (orCNF (freshVar φ) fs)).length + 1
      ≤ 2 ^ k * (4 * B + 3 + 20 * (L + 1) ^ 2 * (4 * B + 3) + 2) := htot
    _ ≤ 2 ^ k * (1024 * (L + k + 1) ^ 3) := Nat.mul_le_mul_left _ hpoly
    _ = 2 ^ (k + 10) * (L + k + 1) ^ 3 := by rw [Nat.pow_add]; ring

private theorem acceptsWith_iff_of_exists_mem_prune {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (T : WitnessTree enc A) {prune : List (List Bool) → List (List Bool)} {x : α}
    (hsub : ∀ l, ∀ u ∈ prune l, u ∈ l)
    (hkeep : ∀ {k : ℕ}, k ≤ T.len x → ∀ {l : List (List Bool)},
      (∀ u ∈ l, u.length = k) →
        (∃ u ∈ l, (x, u) ∈ T.prefixSet) → ∃ u ∈ prune l, (x, u) ∈ T.prefixSet) :
    WitnessTree.acceptsWith T.len T.verify prune x = true ↔ x ∈ A := by
  have hinv : ∀ k ≤ T.len x,
      (∀ u ∈ WitnessTree.searchWith prune k, u.length = k) ∧
      (x ∈ A → ∃ u ∈ WitnessTree.searchWith prune k, (x, u) ∈ T.prefixSet) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [WitnessTree.searchWith], fun hx => ?_⟩
      obtain ⟨w, hw, hV⟩ := (T.mem_iff x).mp hx
      exact ⟨[], by simp [WitnessTree.searchWith], Nat.zero_le _, w, hw, hV, List.nil_prefix⟩
    | succ k ih =>
      obtain ⟨hlen, hex⟩ := ih (Nat.le_of_succ_le hk)
      have hexp_len : ∀ u ∈ WitnessTree.expand (WitnessTree.searchWith prune k),
          u.length = k + 1 := fun u hu => by
        simp only [WitnessTree.expand, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hu
        obtain ⟨a, ha, rfl | rfl⟩ := hu <;> simp [hlen a ha]
      simp only [WitnessTree.searchWith, Function.iterate_succ_apply']
      refine ⟨fun u hu => hexp_len u (hsub _ u hu), fun hx => ?_⟩
      obtain ⟨u, hu, hupref⟩ := hex hx
      obtain ⟨b, hb⟩ := T.exists_child_mem_prefixSet hupref (hlen u hu ▸ hk)
      refine hkeep hk hexp_len ⟨u ++ [b], ?_, hb⟩
      simp only [WitnessTree.expand, List.mem_flatMap]
      exact ⟨u, hu, by cases b <;> simp⟩
  obtain ⟨hlen, hex⟩ := hinv (T.len x) le_rfl
  rw [WitnessTree.acceptsWith, List.any_eq_true]
  refine ⟨fun ⟨w, hw, hV⟩ => (T.mem_iff x).mpr ⟨w, hlen w hw, hV⟩, fun hx => ?_⟩
  obtain ⟨u, hu, -, w, hw, hV, t, rfl⟩ := hex hx
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by have := hlen u hu; simp at hw; omega)
  exact ⟨u, hu, by simpa [ht] using hV⟩

/-- The `t`-th bit-group disjunction over the first `limit` prefixes of `l`. -/
private def ogiharaGroupCNF (φ : CNF ℕ) (limit : ℕ) (l : List (List Bool)) (t : ℕ) : CNF ℕ :=
  let group := ((l.take limit).zipIdx.filter fun p => p.2.testBit t).map
    fun p => prefixFormula φ p.1
  orCNF (freshVar φ) group

/-- One Ogihara elimination step: if `l.length ≥ limit`, drop the index identified by the
membership-comparability oracle `f` on the `k` bit-group disjunctions. -/
private def ogiharaPruneOne (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ) (k limit : ℕ)
    (l : List (List Bool)) : List (List Bool) :=
  if limit ≤ l.length then
    let queries := (List.range k).map (ogiharaGroupCNF φ limit l)
    let j := min (limit - 1) (ofBits (f queries))
    l.take j ++ l.drop (j + 1)
  else l

/-- Full Ogihara level pruning: repeat `ogiharaPruneOne` `l.length` times so the surviving list
has length `< limit` (at most `limit - 1`). -/
private def ogiharaPrune (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ) (k limit : ℕ)
    (l : List (List Bool)) : List (List Bool) :=
  (ogiharaPruneOne f φ k limit)^[l.length] l

private theorem ogiharaPruneOne_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    {l : List (List Bool)} {u : List Bool} (hu : u ∈ ogiharaPruneOne f φ k limit l) :
    u ∈ l := by
  unfold ogiharaPruneOne at hu
  split_ifs at hu
  · rcases List.mem_append.mp hu with h1 | h2
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop h2
  · exact hu

private theorem ogiharaPruneOne_length {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    (hlim : 1 ≤ limit) (l : List (List Bool)) :
    (ogiharaPruneOne f φ k limit l).length =
      if limit ≤ l.length then l.length - 1 else l.length := by
  unfold ogiharaPruneOne
  split_ifs with hle
  · set j := min (limit - 1) (ofBits (f ((List.range k).map (ogiharaGroupCNF φ limit l))))
    have hj : j < l.length := (Nat.min_le_left _ _).trans_lt (by omega)
    rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hj.le]
    omega
  · rfl

private theorem ogiharaPrune_length_le {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    (hlim : 1 ≤ limit) (l : List (List Bool)) :
    (ogiharaPrune f φ k limit l).length ≤ limit - 1 := by
  have hiter : ∀ t : ℕ, ((ogiharaPruneOne f φ k limit)^[t] l).length ≤
      max (limit - 1) (l.length - t) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ogiharaPruneOne_length hlim]
      split_ifs <;> omega
  simpa [ogiharaPrune] using hiter l.length

private theorem ogiharaPruneOne_iterate_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ}
    {k limit : ℕ} {l : List (List Bool)} (t : ℕ) :
    ∀ u ∈ (ogiharaPruneOne f φ k limit)^[t] l, u ∈ l := by
  induction t with
  | zero => intro _ hu; exact hu
  | succ t ih =>
    intro u hu
    rw [Function.iterate_succ_apply'] at hu
    exact ih u (ogiharaPruneOne_mem hu)

private theorem ogiharaPrune_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    {l : List (List Bool)} {u : List Bool} (hu : u ∈ ogiharaPrune f φ k limit l) : u ∈ l :=
  ogiharaPruneOne_iterate_mem l.length u hu

private theorem mem_eraseIdx_append {α : Type*} {l : List α} {idx j₀ : ℕ}
    (hidx : idx < l.length) (hne : idx ≠ j₀) : l[idx] ∈ l.take j₀ ++ l.drop (j₀ + 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact List.mem_append_left _ (List.mem_iff_getElem.mpr
      ⟨idx, by rw [List.length_take]; omega, by simp⟩)
  · exact List.mem_append_right _ (List.mem_iff_getElem.mpr
      ⟨idx - (j₀ + 1), by rw [List.length_drop]; omega, by
        rw [List.getElem_drop]; congr 1; omega⟩)

private theorem ogiharaGroupCNF_mem_SAT_iff_testBit {φ : CNF ℕ} {k j₀ t : ℕ}
    {l : List (List Bool)} (hj₀ : j₀ < l.length) (hj₀2k : j₀ < 2 ^ k)
    (hulen : ∀ u ∈ l, u.length ≤ φ.vars.length)
    (hpref : (φ, l[j₀]) ∈ witnessTree.prefixSet)
    (huniq : ∀ idx (hidx : idx < l.length), (φ, l[idx]) ∈ witnessTree.prefixSet → idx = j₀) :
    ogiharaGroupCNF φ (2 ^ k) l t ∈ SAT ↔ j₀.testBit t = true := by
  rw [ogiharaGroupCNF, orCNF_mem_SAT_iff fun ψ hψ v hv => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hψ
    exact lt_freshVar (vars_prefixFormula_subset φ p.1 hv)]
  constructor
  · rintro ⟨ψ, hψ_mem, hψ_sat⟩
    obtain ⟨⟨u, m⟩, hm_filt, rfl⟩ := List.mem_map.mp hψ_mem
    obtain ⟨hm_zip, hm_bit⟩ := List.mem_filter.mp hm_filt
    obtain ⟨m', hm', hm_eq⟩ := List.getElem_of_mem hm_zip
    have hm_lt : m' < 2 ^ k ∧ m' < l.length := by
      rw [List.length_zipIdx, List.length_take] at hm'; omega
    simp only [List.getElem_zipIdx, List.getElem_take, Nat.zero_add, Prod.mk.injEq] at hm_eq
    rcases hm_eq with ⟨rfl, rfl⟩
    have hmeq : m' = j₀ := huniq m' hm_lt.2
      ((prefixFormula_mem_SAT_iff (hulen _ (List.getElem_mem hm_lt.2))).mp hψ_sat)
    subst hmeq
    exact hm_bit
  · intro htb
    refine ⟨prefixFormula φ l[j₀], List.mem_map.mpr ⟨(l[j₀], j₀), List.mem_filter.mpr ⟨?_, ?_⟩,
      rfl⟩, (prefixFormula_mem_SAT_iff (hulen _ (List.getElem_mem hj₀))).mpr hpref⟩
    · exact List.mem_iff_getElem.mpr ⟨j₀, by rw [List.length_zipIdx, List.length_take]; omega,
        by simp⟩
    · exact htb

private theorem ogiharaPruneOne_preserves_prefix {f : List (CNF ℕ) → List Bool}
    {g : ℕ → ℕ} {φ : CNF ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ∀ xs : List (CNF ℕ), g (maxEncodedLen encCNF xs) ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun ψ => decide (ψ ∈ SAT)))
    {l : List (List Bool)} (hulen : ∀ u ∈ l, u.length ≤ φ.vars.length)
    (hgc : ∀ t < k, g (encCNF (ogiharaGroupCNF φ (2 ^ k) l t)).length ≤ k)
    (hex : ∃ u ∈ l, (φ, u) ∈ witnessTree.prefixSet) :
    ∃ u ∈ ogiharaPruneOne f φ k (2 ^ k) l, (φ, u) ∈ witnessTree.prefixSet := by
  classical
  unfold ogiharaPruneOne
  split_ifs with hle
  · set queries := (List.range k).map (ogiharaGroupCNF φ (2 ^ k) l)
    have hq_len : queries.length = k := by simp [queries]
    have hq_ne : queries ≠ [] := fun h => by simp [h] at hq_len; omega
    obtain ⟨ψ, hψ, hmeq⟩ := exists_eq_maxEncodedLen_of_ne_nil encCNF hq_ne
    have hmax_g : g (maxEncodedLen encCNF queries) ≤ queries.length := by
      rw [hmeq, hq_len]
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
      exact hgc t (List.mem_range.mp ht)
    obtain ⟨hv_len, hv_ne⟩ := hf queries hmax_g
    have hlt2k : ofBits (f queries) < 2 ^ k := by
      have := ofBits_lt_two_pow (f queries); rwa [hv_len, hq_len] at this
    have hj_eq : min (2 ^ k - 1) (ofBits (f queries)) = ofBits (f queries) :=
      min_eq_right (by omega)
    set j₀ := ofBits (f queries)
    dsimp only
    rw [hj_eq]
    by_contra hnone
    push Not at hnone
    have huniq : ∀ idx (hidx : idx < l.length),
        (φ, l[idx]) ∈ witnessTree.prefixSet → idx = j₀ := fun idx hidx hpref =>
      by_contra fun hne => hnone l[idx] (mem_eraseIdx_append hidx hne) hpref
    obtain ⟨u₀, hu₀_mem, hu₀_pref⟩ := hex
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu₀_mem
    have hidx_eq := huniq idx hidx hu₀_pref
    subst hidx_eq
    refine hv_ne (List.ext_getElem (by simp [hv_len]) fun t ht _ => ?_)
    have ht_k : t < k := by rwa [hv_len, hq_len] at ht
    rw [List.getElem_map, Bool.eq_iff_iff, decide_eq_true_eq]
    have hqt : queries[t]'(by rwa [hq_len]) = ogiharaGroupCNF φ (2 ^ k) l t := by simp [queries]
    rw [hqt, ogiharaGroupCNF_mem_SAT_iff_testBit hidx hlt2k hulen hu₀_pref huniq]
    change (f queries)[t] = true ↔ (ofBits (f queries)).testBit t = true
    rw [ofBits_eq_lsbValue, testBit_lsbValue, List.getD_eq_getElem _ _ ht]
  · exact hex

private theorem ogihara_const_cube {a b C : ℕ} :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let d₁ := 3 * a + 1
    let d₂ := a * (13 + Ec) + C + b + 1
    (d₁ + d₂ + 1) ^ 3 < 2 ^ Ec := by
  intro M₀ Ec d₁ d₂
  have hM0 : 4 ≤ M₀ := by omega
  have hd_le : d₁ + d₂ + 1 ≤ M₀ * (Ec + 1) := by
    have h1 : a ≤ M₀ := by omega
    have h2 : 16 * a + b + C + 3 ≤ M₀ := by omega
    have : d₁ + d₂ + 1 = a * Ec + (16 * a + b + C + 3) := by dsimp [d₁, d₂]; ring
    nlinarith
  have hconst_base : d₁ + d₂ + 1 < 2 ^ (2 * M₀ + 4) := by
    have h2M : M₀ ≤ 2 ^ M₀ := Nat.lt_two_pow_self.le
    calc d₁ + d₂ + 1 ≤ M₀ * (Ec + 1) := hd_le
      _ ≤ M₀ * (10 * M₀) := Nat.mul_le_mul_left _ (by omega)
      _ < 16 * (M₀ * M₀) := by nlinarith
      _ ≤ 2 ^ 4 * (2 ^ M₀ * 2 ^ M₀) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul h2M h2M)
      _ = 2 ^ (2 * M₀ + 4) := by
        simp only [← Nat.pow_add]
        ring_nf
  calc (d₁ + d₂ + 1) ^ 3 < (2 ^ (2 * M₀ + 4)) ^ 3 :=
        Nat.pow_lt_pow_left hconst_base (by decide)
    _ = 2 ^ Ec := by
        rw [← Nat.pow_mul]
        congr 1
        dsimp [Ec]
        ring

private theorem ogihara_param_bound {a b C : ℕ} (hab : a < b) (L : ℕ) :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let d₁ := 3 * a + 1
    let d₂ := a * (13 + Ec) + C + b + 1
    let k := d₁ * Nat.log 2 (L + 2) + d₂
    ∀ N : ℕ, N + 1 ≤ 2 ^ (k + 10) * (L + k + 1) ^ 3 →
      (a * Nat.log 2 (N + 1) + C) / b + 1 ≤ k := by
  intro M₀ Ec d₁ d₂ k N hN
  have hconst_cube : (d₁ + d₂ + 1) ^ 3 < 2 ^ Ec := ogihara_const_cube
  have hLk_le : L + k + 1 ≤ (d₁ + d₂ + 1) * (L + 2) := by
    have hlog : Nat.log 2 (L + 2) ≤ L + 2 := Nat.log_le_self 2 (L + 2)
    have : L + k + 1 ≤ (L + 2) + d₁ * (L + 2) + d₂ * (L + 2) := by
      dsimp [k]
      nlinarith
    linarith
  have hL2 : (L + 2) ^ 3 < 2 ^ (3 * Nat.log 2 (L + 2) + 3) := calc
    (L + 2) ^ 3 < (2 ^ (Nat.log 2 (L + 2) + 1)) ^ 3 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) (L + 2)) (by decide)
    _ = 2 ^ (3 * Nat.log 2 (L + 2) + 3) := by
      rw [← Nat.pow_mul]
      congr 1
      ring
  have hN_lt : N + 1 < 2 ^ (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) := calc
    N + 1 ≤ 2 ^ (k + 10) * (L + k + 1) ^ 3 := hN
    _ ≤ 2 ^ (k + 10) * ((d₁ + d₂ + 1) * (L + 2)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLk_le 3)
    _ = 2 ^ (k + 10) * ((d₁ + d₂ + 1) ^ 3 * (L + 2) ^ 3) := by rw [Nat.mul_pow]
    _ < 2 ^ (k + 10) * (2 ^ Ec * 2 ^ (3 * Nat.log 2 (L + 2) + 3)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hconst_cube hL2) (by positivity)
    _ = 2 ^ (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) := by
        simp only [← Nat.pow_add]
        congr 1
        ring
  have hlogN : Nat.log 2 (N + 1) ≤ k + 13 + 3 * Nat.log 2 (L + 2) + Ec :=
    (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero N) hN_lt).le
  have hmul : a * Nat.log 2 (N + 1) + C + b ≤ b * k := by
    have h1 : a * Nat.log 2 (N + 1) ≤ a * k + 3 * a * Nat.log 2 (L + 2) + a * (13 + Ec) := by
      have := Nat.mul_le_mul_left a hlogN
      linarith
    have hlog_mul : 3 * a * Nat.log 2 (L + 2) ≤ d₁ * Nat.log 2 (L + 2) :=
      Nat.mul_le_mul_right _ (by dsimp [d₁]; omega)
    have hk_ge : 3 * a * Nat.log 2 (L + 2) + a * (13 + Ec) + C + b ≤ k := by
      dsimp [k, d₂]
      omega
    have h2 : k ≤ (b - a) * k := Nat.le_mul_of_pos_left k (by omega)
    have hsplit : a * k + (b - a) * k = b * k := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hab.le]
    omega
  calc (a * Nat.log 2 (N + 1) + C) / b + 1
      = (a * Nat.log 2 (N + 1) + C + b) / b := (Nat.add_div_right _ (by omega)).symm
    _ ≤ (b * k) / b := Nat.div_le_div_right hmul
    _ = k := Nat.mul_div_cancel_left k (by omega)

private theorem computableInPolyTime_pow_log (d₁ d₂ : ℕ) :
    ComputableInPolyTime (fun L : ℕ => 2 ^ (d₁ * Nat.log 2 (L + 2) + d₂)) encUnary encUnary := by
  have hbase : ComputableInPolyTime (fun L : ℕ => 2 ^ Nat.log 2 (L + 2)) encUnary encUnary := by
    have hmin : ComputableInPolyTime
        (fun L : ℕ => min (L + 2) (2 ^ Nat.log 2 (L + 2))) encUnary encUnary :=
      ComputableInPolyTime.binary_min_unary' (by polytime)
        (ComputableInPolyTime.binary_two_pow.comp
          (ComputableInPolyTime.unary_log_two.comp (by polytime)))
    exact hmin.of_enc_eq fun L => congrArg encUnary
      (min_eq_right (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))).symm
  have hfull : ComputableInPolyTime
      (fun L : ℕ => 2 ^ d₂ * (2 ^ Nat.log 2 (L + 2)) ^ d₁) encUnary encUnary := by polytime
  exact hfull.of_enc_eq fun L => congrArg encUnary (by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ d₂), ← Nat.pow_mul, Nat.mul_comm d₁])

private theorem computableInPolyTime_ogiharaGroupCNF :
    ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ =>
        ogiharaGroupCNF p.1.1.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)) encUnary)
      encCNF := by
  let encP := encProd encCNF (encProd encUnary encUnary)
  let encIn := encProd encP (encList encBits)
  let encArg := encProd encIn encUnary
  have hpref : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => prefixFormula p.1 p.2)
      (encProd encCNF encBits) encCNF := by
    have hbits : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.2)
        (encProd encCNF encBits) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp (by fun_prop)
    fun_prop [prefixFormula, units, encCNF]
  have hφ : ComputableInPolyTime (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ => p.1.1.1)
      encArg encCNF := by polytime
  have hlim : ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ => p.1.1.2.2) encArg encUnary := by
    polytime
  have hl : ComputableInPolyTime (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ => p.1.2)
      encArg (encList encBits) := by polytime
  have htake : ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ => (p.1.2.take p.1.1.2.2).zipIdx)
      encArg (encList (encProd encBits encUnary)) :=
    (ComputableInPolyTime.zipIdx encBits).comp (ComputableInPolyTime.listTakeWithInput hl hlim)
  have hfilt : ComputableInPolyTime
      (fun p : (((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ) × (List Bool × ℕ) =>
        p.2.2.testBit p.1.2)
      (encProd encArg (encProd encBits encUnary)) encBool :=
    ComputableInPolyTime.binary_testBit
      (ComputableInPolyTime.unary_to_binary.comp (by polytime)) (by polytime)
  have hpair : ComputableInPolyTime
      (fun p : (((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ) × (List Bool × ℕ) =>
        (p.1.1.1.1, p.2.1))
      (encProd encArg (encProd encBits encUnary)) (encProd encCNF encBits) := by polytime
  have hlist : ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ =>
        (((p.1.2.take p.1.1.2.2).zipIdx.filter fun q => q.2.testBit p.2)).map
          fun q => prefixFormula p.1.1.1 q.1)
      encArg (encList encCNF) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput htake hfilt)
      (hpref.comp hpair)
  have hfresh : ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ => freshVar p.1.1.1) encArg encNat :=
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_sum.comp SAT.computableInPolyTime_vars)
      (ComputableInPolyTime.const 1)).comp hφ
  exact computableInPolyTime_orCNF hfresh hlist

private theorem computableInPolyTime_ogiharaPruneOne {f : List (CNF ℕ) → List Bool}
    (hf : ComputableInPolyTime f (encList encCNF) encBits) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        ogiharaPruneOne f p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits))
      (encList encBits) := by
  let encP := encProd encCNF (encProd encUnary encUnary)
  let encIn := encProd encP (encList encBits)
  have hk : ComputableInPolyTime (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => p.1.2.1)
      encIn encUnary := by polytime
  have hlim : ComputableInPolyTime (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => p.1.2.2)
      encIn encUnary := by polytime
  have hl : ComputableInPolyTime (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => p.2)
      encIn (encList encBits) := by polytime
  have hqs : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        (List.range p.1.2.1).map (ogiharaGroupCNF p.1.1 p.1.2.2 p.2))
      encIn (encList encCNF) :=
    ComputableInPolyTime.listTabulate hk computableInPolyTime_ogiharaGroupCNF
  have hj : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        min (p.1.2.2 - 1) (ofBits (f ((List.range p.1.2.1).map
          (ogiharaGroupCNF p.1.1 p.1.2.2 p.2)))))
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.unary_sub.comp (hlim.prod (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.bitsToNat.comp (hf.comp hqs))
  have hdel : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        let j := min (p.1.2.2 - 1) (ofBits (f ((List.range p.1.2.1).map
          (ogiharaGroupCNF p.1.1 p.1.2.2 p.2))))
        p.2.take j ++ p.2.drop (j + 1))
      encIn (encList encBits) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listTakeWithInput hl hj)
      (ComputableInPolyTime.listDropWithInput hl
        (ComputableInPolyTime.unary_add.comp (hj.prod (ComputableInPolyTime.const 1))))
  have hcond : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => decide (p.1.2.2 ≤ p.2.length))
      encIn encBool :=
    ComputableInPolyTime.unary_le.comp
      (hlim.prod ((ComputableInPolyTime.length_list encBits).comp hl))
  exact (ComputableInPolyTime.ite' hcond hdel hl).of_enc_eq fun p => by
    simp [ogiharaPruneOne]

private theorem computableInPolyTime_ogiharaPrune {f : List (CNF ℕ) → List Bool}
    (hf : ComputableInPolyTime f (encList encCNF) encBits) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        ogiharaPrune f p.1.1 p.1.2.1 p.1.2.2 (WitnessTree.expand p.2))
      (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits))
      (encList encBits) := by
  let encP := encProd encCNF (encProd encUnary encUnary)
  let encIn := encProd encP (encList encBits)
  have hexp : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => WitnessTree.expand p.2)
      encIn (encList encBits) := by
    unfold WitnessTree.expand
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd encP _) (by polytime)
  have hsub_len : ∀ (p : CNF ℕ × (ℕ × ℕ)) (l : List (List Bool)) (i : ℕ),
      (encList encBits ((ogiharaPruneOne f p.1 p.2.1 p.2.2)^[i] l)).length ≤
        (encList encBits l).length := fun p l i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ ih
      set cur := (ogiharaPruneOne f p.1 p.2.1 p.2.2)^[i] l
      unfold ogiharaPruneOne
      split_ifs
      · set j := min (p.2.2 - 1) (ofBits (f ((List.range p.2.1).map
            (ogiharaGroupCNF p.1 p.2.2 cur))))
        rw [encList_append, List.length_append]
        have hdrop : (encList encBits (cur.drop (j + 1))).length ≤
            (encList encBits (cur.drop j)).length := by
          rcases lt_or_ge j cur.length with hlt | hge
          · rw [List.drop_eq_getElem_cons hlt, encList_cons, List.length_append]
            exact Nat.le_add_left _ _
          · rw [List.drop_of_length_le hge, List.drop_of_length_le (by omega)]
        calc (encList encBits (cur.take j)).length + (encList encBits (cur.drop (j + 1))).length
            ≤ (encList encBits (cur.take j)).length + (encList encBits (cur.drop j)).length :=
              Nat.add_le_add_left hdrop _
          _ = (encList encBits cur).length := by
              rw [← List.length_append, ← encList_append, List.take_append_drop]
      · exact le_rfl
  exact ComputableInPolyTime.iterateWith (par := Prod.fst)
    (count := fun p => (WitnessTree.expand p.2).length) (init := fun p => WitnessTree.expand p.2)
    (step := fun par s => ogiharaPruneOne f par.1 par.2.1 par.2.2 s)
    (ComputableInPolyTime.fst encP _) ((ComputableInPolyTime.length_list encBits).comp hexp) hexp
    (computableInPolyTime_ogiharaPruneOne hf)
    (bound := fun p => (encList encBits (WitnessTree.expand p.2)).length)
    hexp.polyBounded_length fun p i _ => hsub_len p.1 (WitnessTree.expand p.2) i

private theorem ogiharaPrune_preserves_prefix {a b C : ℕ} (hab : a < b)
    {f : List (CNF ℕ) → List Bool}
    (hspec : ∀ xs : List (CNF ℕ),
      (a * Nat.log 2 (maxEncodedLen encCNF xs + 1) + C) / b + 1 ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun ψ => decide (ψ ∈ SAT)))
    (φ : CNF ℕ) {depth : ℕ} (hdepth : depth ≤ φ.vars.length) {l : List (List Bool)}
    (hlen : ∀ u ∈ l, u.length = depth)
    (hex : ∃ u ∈ l, (φ, u) ∈ witnessTree.prefixSet) :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let k := (3 * a + 1) * Nat.log 2 ((encCNF φ).length + 2) + (a * (13 + Ec) + C + b + 1)
    ∃ u ∈ ogiharaPrune f φ k (2 ^ k) l, (φ, u) ∈ witnessTree.prefixSet := by
  intro M₀ Ec k
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkeep : ∀ t : ℕ, ∃ u ∈ (ogiharaPruneOne f φ k (2 ^ k))^[t] l,
      (φ, u) ∈ witnessTree.prefixSet := fun t => by
    induction t with
    | zero => exact hex
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine ogiharaPruneOne_preserves_prefix
        (g := fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) hk1 hspec
        (fun u hu => (hlen u (ogiharaPruneOne_iterate_mem t u hu)).le.trans hdepth)
        (fun r _ => ?_) ih
      refine ogihara_param_bound hab (encCNF φ).length _ (length_encCNF_orCNF_le ?_ ?_)
      · calc (((((ogiharaPruneOne f φ k (2 ^ k))^[t] l).take (2 ^ k)).zipIdx.filter
              fun p => p.2.testBit r).map fun p => prefixFormula φ p.1).length
            ≤ (((((ogiharaPruneOne f φ k (2 ^ k))^[t] l).take (2 ^ k)).zipIdx)).length := by
              rw [List.length_map]; exact List.length_filter_le _ _
          _ ≤ 2 ^ k := by rw [List.length_zipIdx]; exact List.length_take_le _ _
      · intro ψ hψ
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hψ
        exact length_encCNF_prefixFormula_le φ p.1
  exact hkeep l.length

/-- **Ogihara's `c log n`-MC collapse**: if `SAT` is `c log n`-membership comparable for a constant
`c < 1` (expressed rationally as `(a * Nat.log 2 (N + 1) + C) / b + 1` with `a < b`), then
`SAT ∈ P` [Ogihara1995]. -/
theorem mem_P_of_sublogMC {a b C : ℕ} (hab : a < b)
    (hmc : PolyMembershipComparable
      (fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) encCNF SAT) :
    SAT ∈ P encCNF := by
  obtain ⟨f, hf, hspec⟩ := hmc
  let M₀ := 16 * a + b + C + 4
  let Ec := 6 * M₀ + 12
  let d₁ := 3 * a + 1
  let d₂ := a * (13 + Ec) + C + b + 1
  let kFn (L : ℕ) : ℕ := d₁ * Nat.log 2 (L + 2) + d₂
  let par (φ : CNF ℕ) : CNF ℕ × (ℕ × ℕ) :=
    (φ, (kFn (encCNF φ).length, 2 ^ kFn (encCNF φ).length))
  have hkFn : ComputableInPolyTime (fun φ => d₁ * Nat.log 2 ((encCNF φ).length + 2) + d₂)
      encCNF encUnary := by polytime
  have hpar : ComputableInPolyTime par encCNF
      (encProd encCNF (encProd encUnary encUnary)) :=
    ComputableInPolyTime.id'.prod
      (hkFn.prod ((computableInPolyTime_pow_log d₁ d₂).comp (by polytime)))
  have hwidth : PolyBounded (fun φ => (encCNF φ).length)
      (fun φ => 2 ^ kFn (encCNF φ).length) :=
    ((computableInPolyTime_pow_log d₁ d₂).comp (by polytime)).polyBounded
  have hacc_pt : ComputableInPolyTime
      (fun φ => WitnessTree.acceptsWith witnessTree.len witnessTree.verify
        (fun l => ogiharaPrune f (par φ).1 (par φ).2.1 (par φ).2.2 l) φ)
      encCNF encBool :=
    witnessTree.computableInPolyTime_acceptsWith
      (prune := fun (p : CNF ℕ × (ℕ × ℕ)) l => ogiharaPrune f p.1 p.2.1 p.2.2 l)
      hpar (computableInPolyTime_ogiharaPrune hf)
      (fun _ _ _ hu => ogiharaPrune_mem hu) hwidth fun φ l =>
        (ogiharaPrune_length_le Nat.one_le_two_pow l).trans (Nat.sub_le _ 1)
  refine ⟨_, hacc_pt, fun φ => (acceptsWith_iff_of_exists_mem_prune witnessTree
    (fun _ _ hu => ogiharaPrune_mem hu) fun {depth} hdepth {l} hlen hex =>
      ogiharaPrune_preserves_prefix hab hspec φ (by simpa [witnessTree_len] using hdepth) hlen
        hex).symm⟩

end SAT

/-- **Ogihara's `c log n`-MC collapse (`c < 1`)**: if `SAT` is `c log n`-membership comparable for
`c < 1`, then `P = NP` for every encoding [Ogihara1995]. -/
theorem P_eq_NP_of_SAT_sublogMC {α : Type} {a b C : ℕ} (hab : a < b)
    (hmc : PolyMembershipComparable
      (fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) encCNF SAT)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_sublogMC hab hmc) enc

/-- **Ogihara's sublinear truth-table theorem**: if `SAT` reduces to a `P`-selective set via an
`O(n^{a/b})-tt` reduction with `a < b`, then `SAT ∈ P` [Ogihara1995]. -/
theorem SAT.mem_P_of_sublinearTT_mem_PSel {β : Type} {a b : ℕ} {encB : β ↪ List Bool}
    {B : Set β} (hab : a < b)
    (hred : PolyTimeSublinearTTReducible a b encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  let ⟨_, hmc⟩ := hred.mem_sublogMC_of_mem_PSel hab hB
  SAT.mem_P_of_sublogMC (by omega : 2 * a < 2 * b - 1) hmc

/-- **Sublinear `≤_{n^α-tt}^p`-hardness (`α < 1`) of a `P`-selective set for `NP` implies
`P = NP`** [Ogihara1995]. -/
theorem P_eq_NP_of_mem_PSel_of_sublinearTT {α β : Type} {a b : ℕ} {encB : β ↪ List Bool}
    {B : Set β} (hab : a < b)
    (hred : PolyTimeSublinearTTReducible a b encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_sublinearTT_mem_PSel hab hred hB) enc

/-- **Bounded truth-table reductions from `SAT` to a `P`-selective set place `SAT` in `P`**
[Ogihara1995]. -/
theorem SAT.mem_P_of_btt_mem_PSel {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  SAT.mem_P_of_sublinearTT_mem_PSel (by decide : 0 < 1) hred.polyTimeSublinearTTReducible hB

/-- **No `P`-selective set is `≤_{btt}^p`-hard for `NP` unless `P = NP`** [Ogihara1995]. -/
theorem P_eq_NP_of_mem_PSel_of_btt {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_sublinearTT (by decide : 0 < 1) hred.polyTimeSublinearTTReducible hB enc

/-- **No `P`-selective set is `≤_{btt}^p`-hard for `coNP` unless `P = NP`** [Ogihara1995]. -/
theorem P_eq_NP_of_mem_PSel_of_UNSAT_btt {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB UNSAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_btt (by simpa [← compl_SAT, compl_compl] using hred.compl_left) hB enc

/-! ### Unbounded truth-table reductions from `SAT` to `P`-selective sets -/

private theorem witnessBit_mem_NP {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    {q : α × ℕ | ∃ w : List Bool, w.length = p.eval (enc q.1).length ∧
      V (q.1, w) = true ∧ w.getD q.2 false = true} ∈ NP (encProd enc encUnary) := by
  let encIn := encProd (encProd enc encUnary) encBits
  let V' (x : (α × ℕ) × List Bool) : Bool :=
    let w := x.2.take (p.eval (enc x.1.1).length)
    V (x.1.1, w) && w.getD x.1.2 false
  have hV' : ComputableInPolyTime V' encIn encBool := by
    have ha : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => x.1.1) encIn enc := by polytime
    have hi : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => x.1.2) encIn encUnary := by
      polytime
    have hlen : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => p.eval (enc x.1.1).length)
        encIn encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (by polytime)
    have hw : ComputableInPolyTime
        (fun x : (α × ℕ) × List Bool => x.2.take (p.eval (enc x.1.1).length)) encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by polytime) hlen
    exact ComputableInPolyTime.bool_and.comp
      ((hV.comp (ha.prod hw)).prod (ComputableInPolyTime.bitsGetDWithInput hw hi false))
  refine mem_NP.mpr ⟨p, V', hV', fun ⟨a, i⟩ => ?_⟩
  have hle : p.eval (enc a).length ≤ p.eval (encProd enc encUnary (a, i)).length :=
    p.eval_mono (length_le_encProd_left enc encUnary (a, i))
  constructor
  · rintro ⟨w, hw, hVw, hbit⟩
    refine ⟨w ++ List.replicate (p.eval (encProd enc encUnary (a, i)).length - w.length) false,
      by simp only [List.length_append, List.length_replicate, hw]; omega, ?_⟩
    simp only [V', ← hw, List.take_left, hVw, hbit, Bool.and_self]
  · rintro ⟨w, hw, hVw⟩
    simp only [V', Bool.and_eq_true] at hVw
    exact ⟨w.take (p.eval (enc a).length), by rw [List.length_take, hw, Nat.min_eq_left hle],
      hVw.1, hVw.2⟩

private theorem eq_of_acceptCount_le_one {α : Type} {V : α × List Bool → Bool} {a : α} {m : ℕ}
    (hle1 : acceptCount V a m ≤ 1) {w₀ w : List Bool}
    (hw₀_len : w₀.length = m) (hw₀_V : V (a, w₀) = true)
    (hw_len : w.length = m) (hw_V : V (a, w) = true) : w = w₀ := by
  by_contra hne
  let f₀ : Fin m → Bool := fun i => w₀[i.val]'(by omega)
  let f₁ : Fin m → Bool := fun i => w[i.val]'(by omega)
  have hf0 : List.ofFn f₀ = w₀ := List.ext_getElem (by simp [hw₀_len]) fun _ _ _ => by simp [f₀]
  have hf1 : List.ofFn f₁ = w := List.ext_getElem (by simp [hw_len]) fun _ _ _ => by simp [f₁]
  have hne_f : f₁ ≠ f₀ := fun h => hne (by rw [← hf1, ← hf0, h])
  have hsub : ({f₀, f₁} : Finset (Fin m → Bool)) ⊆
      Finset.univ.filter fun u : Fin m → Bool => V (a, List.ofFn u) = true := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf0]⟩
    · rw [Finset.mem_singleton.mp hu']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf1]⟩
  have hcard : 2 ≤ acceptCount V a m := by
    change 2 ≤ (Finset.univ.filter fun u : Fin m → Bool => V (a, List.ofFn u) = true).card
    simpa [Finset.card_pair hne_f.symm] using Finset.card_le_card hsub
  omega

/-- **Toda's `P = UP` collapse**: if `SAT` reduces via an unbounded polynomial-time truth-table
reduction to a `P`-selective set, then every language in `UP` lies in `P` [Toda1991Selective]. -/
theorem UP.mem_P_of_SAT_tt_mem_PSel {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {B : Set β} (hL : L ∈ UP enc)
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    L ∈ P enc := by
  classical
  obtain ⟨p, V, hV, hle1, hiff⟩ := mem_UP.mp hL
  let WBit : Set (α × ℕ) := {q | ∃ w : List Bool, w.length = p.eval (enc q.1).length ∧
    V (q.1, w) = true ∧ w.getD q.2 false = true}
  have hWBit_tt : PolyTimeTruthTableReducible (encProd enc encUnary) encB WBit B :=
    ((CookLevin.SAT_npHard _ _ (witnessBit_mem_NP hV)).polyTimeTruthTableReducible).trans hred
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hWred⟩ := hWBit_tt
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  let batch (a : α) : List (α × ℕ) := (List.range (p.eval (enc a).length)).map fun i => (a, i)
  let decider (a : α) : Bool := (batchCandidates r q d g (batch a)).any fun w => V (a, w)
  have hbatch : ComputableInPolyTime batch enc (encList (encProd enc encUnary)) :=
    ComputableInPolyTime.listTabulate
      ((ComputableInPolyTime.unary_eval p).comp (by polytime)) (by polytime)
  have hdec : ComputableInPolyTime decider enc encBool :=
    ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_batchCandidates hr hq hd hg).comp hbatch) hV
  refine ⟨decider, hdec, fun a => ?_⟩
  rw [hiff a]
  constructor
  · intro h1
    set m := p.eval (enc a).length
    obtain ⟨w₀, hw₀_len, hw₀_V⟩ := acceptCount_pos_iff.mp (by omega : 0 < acceptCount V a m)
    have hvec : (batch a).map (fun x => decide (x ∈ WBit)) = w₀ := by
      refine List.ext_getElem (by simp [batch, m, hw₀_len]) fun i hi _ => ?_
      have hi' : i < m := by simpa [batch, m] using hi
      simp only [batch, List.getElem_map, List.getElem_range]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨w, hw, hVw, hbit⟩ => ?_, fun hbit => ⟨w₀, hw₀_len, hw₀_V, ?_⟩⟩
      · rw [eq_of_acceptCount_le_one (hle1 a) hw₀_len hw₀_V hw hVw] at hbit
        rwa [List.getD_eq_getElem _ _ (by omega : i < w₀.length)] at hbit
      · rwa [List.getD_eq_getElem _ _ (by omega : i < w₀.length)]
    exact List.any_eq_true.mpr
      ⟨w₀, hvec ▸ trueVec_mem_batchCandidates hsel hWred (batch a), hw₀_V⟩
  · intro hdecT
    obtain ⟨w, hw_mem, hw_V⟩ := List.any_eq_true.mp hdecT
    have hw_len : w.length = p.eval (enc a).length := by
      simpa [batch] using length_of_mem_batchCandidates hw_mem
    have hpos : 0 < acceptCount V a (p.eval (enc a).length) :=
      acceptCount_pos_iff.mpr ⟨w, hw_len, hw_V⟩
    have := hle1 a; omega

/-- **Toda's theorem (`P = UP`)**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set, then
`P = UP` for every encoding [Toda1991Selective]. -/
theorem P_eq_UP_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = UP enc :=
  Set.Subset.antisymm P_subset_UP fun _ hL => UP.mem_P_of_SAT_tt_mem_PSel hL hred hB

/-- **Toda's `PromiseUSAT` solver**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set, then
`PromiseUSAT` admits a deterministic polynomial-time solver [Toda1991Selective]. -/
theorem exists_polyTime_solver_PromiseUSAT_of_SAT_tt_mem_PSel {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    ∃ f : CNF ℕ → Bool, ComputableInPolyTime f encCNF encBool ∧ PromiseUSAT.SolvedBy f := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hSAT⟩ := hred
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  let batch (φ : CNF ℕ) : List (CNF ℕ) := φ.vars.map fun v => [(v, true)] :: φ
  let f (φ : CNF ℕ) : Bool :=
    (batchCandidates r q d g (batch φ)).any fun w => SAT.verifier (φ, w)
  have hbatch : ComputableInPolyTime batch encCNF (encList encCNF) :=
    ComputableInPolyTime.mapWithInput SAT.computableInPolyTime_vars
      (SAT.computableInPolyTime_cons
        (ComputableInPolyTime.cons' (by polytime) (by polytime)) (by polytime))
  have hf : ComputableInPolyTime f encCNF encBool :=
    ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_batchCandidates hr hq hd hg).comp hbatch)
      SAT.computableInPolyTime_verifier
  refine ⟨f, hf, solvedBy_PromiseUSAT_iff.mpr ⟨fun φ hφ => ?_, fun φ hfT => ?_⟩⟩
  · obtain ⟨σ, hσ, huniq⟩ := hφ
    have hvec : (batch φ).map (fun ψ => decide (ψ ∈ SAT)) = φ.vars.map σ := by
      simp only [batch, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨τ, hτ⟩ => ?_, fun hσv => ⟨σ, by simp [hσ, hσv]⟩⟩
      simp only [CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.and_eq_true, beq_iff_eq] at hτ
      rw [← huniq τ hτ.2 v hv, hτ.1]
    have hver : SAT.verifier (φ, φ.vars.map σ) = true :=
      (CNF.eval_congr fun _ hv => SAT.assignment_vars_map φ σ hv).trans hσ
    exact List.any_eq_true.mpr
      ⟨φ.vars.map σ, hvec ▸ trueVec_mem_batchCandidates hsel hSAT (batch φ), hver⟩
  · obtain ⟨w, -, hV⟩ := List.any_eq_true.mp hfT
    exact ⟨SAT.assignment φ w, hV⟩

/-- **Toda + Valiant–Vazirani (`NP = RP`)**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set,
then `NP = RP` for every encoding [Toda1991Selective], [ValiantVazirani1986]. -/
theorem NP_eq_RP_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : NP enc = RP enc := by
  obtain ⟨f, hf, hsol⟩ := exists_polyTime_solver_PromiseUSAT_of_SAT_tt_mem_PSel hred hB
  let fBits (w : List Bool) : Bool := f (cnfDecoder.decode w)
  have hfBits : ComputableInPolyTime fBits encBits encBool :=
    hf.comp cnfDecoder.computableInPolyTime
  let Asol : Set (List Bool) := {w | fBits w = true}
  have hAsol : Asol ∈ P encBits := ⟨fBits, hfBits, fun _ => Iff.rfl⟩
  have hsolA : PromiseUSAT.SolvedBy fun φ =>
      @decide (encCNF φ ∈ Asol) (Classical.propDecidable _) := by
    convert hsol using 1
    funext φ
    rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _)]
    simp [Asol, fBits, cnfDecoder.decode_enc]
  refine Set.Subset.antisymm (fun L hL => ?_) RP_subset_NP
  obtain ⟨p, V, hV, hdec⟩ := NP_subset_RPWithOracle_of_solvedBy hsolA enc hL
  exact ⟨p, V, hV.computableInPolyTime hAsol, hdec⟩

/-- **Truth-table reductions enter `P` with an oracle**: if `L ≤ₜₜᵖ B` and `L_B` agrees with `B`
on `encB`, then `L ∈ P^{L_B}`. -/
theorem PolyTimeTruthTableReducible.mem_PWithOracle {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {L : Set α} {B : Set β} {L_B : Set (List Bool)}
    (hred : PolyTimeTruthTableReducible encA encB L B) (hLB : ∀ b, b ∈ B ↔ encB b ∈ L_B) :
    L ∈ PWithOracle L_B encA := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hL⟩ := hred
  have hbatch : ComputableInPolyTime
      (fun a => (List.range (r a)).map fun i => encB (q (a, i))) encA (encList encBits) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr) hq.encoding_comp
  have hans := (computableInPolyTimeWithOracle_map_mem L_B).preprocess hbatch
  refine ⟨fun a => d (a, truthTableAnswers (q ⁻¹' B) r a), ?_, hL⟩
  convert hans.map_with (g := fun a ans => d (a, ans)) hd using 2 with a
  rw [truthTableAnswers_eq_map_range, List.map_map]
  refine congrArg (fun ans => d (a, ans)) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, Set.mem_preimage]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact hLB (q (a, i))

/-- **`P`-selective sets only truth-table absorb `P/poly` languages**: if `L ≤ₜₜᵖ B` and
`B ∈ PSel`, then `L ∈ P/poly` [Ko1983]. -/
theorem PolyTimeTruthTableReducible.mem_PPolyOn_of_mem_PSel {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hred : PolyTimeTruthTableReducible encA encB L B) (hB : B ∈ PSel encB) :
    L ∈ PPolyOn encA := by
  obtain ⟨L_B, hLB_pp, hLB_iff⟩ := PSel_subset_PPolyOn hB
  obtain ⟨S, hS, hLBS⟩ :=
    mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle.mp (mem_PPolyOn_encBits_iff.mpr hLB_pp)
  exact PWithOracle_subset_PPolyOn hS encA
    (PWithOracle_subset_of_mem_PWithOracle hLBS encA (hred.mem_PWithOracle hLB_iff))

/-- **Ko + Karp–Lipton (`PH = Σ₂^P`)**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set, then
the polynomial hierarchy collapses to its second level for every encoding [Ko1983],
[KarpLipton1980]. -/
theorem PH_eq_SigmaP_two_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_SAT (hred.mem_PPolyOn_of_mem_PSel hB)

end Cslib.Complexity
