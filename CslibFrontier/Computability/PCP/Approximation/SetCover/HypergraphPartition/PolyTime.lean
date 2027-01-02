/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Explicit hypergraph partition systems: polynomial-time certificates

This module defines the `SetSystem` materialization (`HypergraphPartitionSystem.toSetSystem`),
bridges `Cslib.Complexity.SetSystem` coverability and covers to `HypergraphPartitionSystem`
separation (`HypergraphPartitionSystem.toSetSystem_coverable`,
`HypergraphPartitionSystem.exists_same_partition_of_isCover_toSetSystem`), and certifies multi-tape
Turing-machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) for every
stage of the explicit three-stage hypergraph partition system defined in
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.Core`, together with
the fuel-capped `SetSystem` encoder `explicitPartitionSetSystemCapped`. Paired with
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition`, it supplies the
executable materialization and polynomial-time certificates for the selected-size explicit variant
of [Moshkovitz2015], Lemma 4.9; the arbitrary prescribed universe-size extension and downstream
`(1 - α) ln N` Set Cover inapproximability reductions remain open.

## Main definitions

* `Cslib.PCP.HypergraphPartitionSystem.toSetSystem`: `SetSystem` materialization of a hypergraph
  partition system.
* `Cslib.PCP.explicitPartitionSetSystemCapped`: fuel-bounded polynomial-time `SetSystem` encoder.
* `Cslib.PCP.encTupleList`, `Cslib.PCP.encUnaryTable`, `Cslib.PCP.encStage3Input`: named framed
  unary encodings shared with downstream Set Cover reductions.

## Main results

* `Cslib.PCP.HypergraphPartitionSystem.length_toSetSystem_sets`,
  `Cslib.PCP.HypergraphPartitionSystem.mem_toSetSystem_sets_getElem`,
  `Cslib.PCP.HypergraphPartitionSystem.toSetSystem_coverable`,
  `Cslib.PCP.HypergraphPartitionSystem.exists_same_partition_of_isCover_toSetSystem`: semantic
  `SetSystem` indexing, partition coverability (`optCoverSize ≤ P.numParts`), and anti-cover
  bridge connecting `Cslib.Complexity.SetSystem.IsCover` to
  `HypergraphPartitionSystem.exists_same_partition_of_covers`.
* `Cslib.PCP.explicitPartitionSetSystemCapped_eq`: exact equality with
  `(explicitPartitionSystem p hD).toSetSystem` once the unary cap `M` dominates Stage 3 and `u`.
* `Cslib.PCP.computableInPolyTime_stage1Primes`, `Cslib.PCP.computableInPolyTime_stage2Prime`,
  `Cslib.PCP.computableInPolyTime_bucketOf`,
  `Cslib.PCP.computableInPolyTime_antiUniversalTableCapped`,
  `Cslib.PCP.computableInPolyTime_explicitPartEval`,
  `Cslib.PCP.computableInPolyTime_explicitPartitionSetSystemCapped`: multi-tape polynomial-time
  certificates for Stages 1–3 and the combined `SetSystem` materialization.

## References

Reuses in-repo multi-tape polynomial-time libraries by Christian Reitwiessner, Samuel Schlesinger,
Erik Demaine, Karn Seth, Phillipp Schoppmann, Vincent Liew, Anton Kovsharov, and OpenAI
(`SetCover.lean`, `FoldBounds.lean`, `BaseDigits.lean`, `BinaryDiv.lean`, `BinaryLog.lean`,
`Prime.lean`, `Encodings.Length`, `Encodings.List.Size`, `Polynomial.Automation`, `EncLen.lean`,
`PolyTime.lean`).

* [I. Dinur, D. Steurer, *Analytical approach to parallel repetition*][DinurSteurer2014]
  (arXiv:1305.1979v3, Definition 6.5)
* [D. Moshkovitz, *The projection games conjecture and the NP-hardness of ln n-approximating
  set-cover*][Moshkovitz2015] (ToC 11(7):221–235, Lemma 4.9)
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### `SetSystem` materialization and named encodings -/

namespace HypergraphPartitionSystem

/-- Materialize `P` as a `Cslib.Complexity.SetSystem` with ground `[0, P.size)` and blocks
`{x < P.size | P.part x i = j}` for `i < P.numPartitions`, `j < P.numParts`. -/
def toSetSystem (P : HypergraphPartitionSystem) : Cslib.Complexity.SetSystem :=
  ⟨List.range P.size,
    (List.range P.numPartitions).flatMap fun i =>
      (List.range P.numParts).map fun j =>
        (List.range P.size).filter fun x => decide (P.part x i = j)⟩

/-- Defining equation for `HypergraphPartitionSystem.toSetSystem`. -/
theorem toSetSystem_eq (P : HypergraphPartitionSystem) :
    P.toSetSystem =
      ⟨List.range P.size,
        (List.range P.numPartitions).flatMap fun i =>
          (List.range P.numParts).map fun j =>
            (List.range P.size).filter fun x => decide (P.part x i = j)⟩ := by rfl

private theorem flatMap_range_map_length {α : Type*} (L D : ℕ) (f : ℕ → ℕ → α) :
    ((List.range L).flatMap fun i => (List.range D).map (f i)).length = L * D := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]

private theorem flatMap_range_map_getElem {α : Type*} (L D : ℕ) (f : ℕ → ℕ → α) {k : ℕ}
    (hk : k < ((List.range L).flatMap fun i => (List.range D).map (f i)).length) :
    ((List.range L).flatMap fun i => (List.range D).map (f i))[k]'hk = f (k / D) (k % D) := by
  induction L with
  | zero => simp at hk
  | succ L ih =>
    have hlt : k < (L + 1) * D := flatMap_range_map_length (L + 1) D f ▸ hk
    have hlen : ((List.range L).flatMap fun i => (List.range D).map (f i)).length = L * D :=
      flatMap_range_map_length L D f
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.getElem_append]
    split_ifs with h
    · exact ih h
    · have hD : 0 < D := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
      have hge : L * D ≤ k := hlen ▸ Nat.le_of_not_lt h
      have hrem : k - L * D < D := by rw [Nat.succ_mul] at hlt; omega
      have hdecomp : k = D * L + (k - L * D) := by rw [Nat.mul_comm]; omega
      have hdiv : k / D = L := by
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hrem, Nat.add_zero]
      have hmod : k % D = k - L * D := by
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      simp [hlen, hdiv, hmod]

/-- `P.toSetSystem.sets` has exact length `P.numPartitions * P.numParts`. -/
@[simp, scoped grind =]
theorem length_toSetSystem_sets (P : HypergraphPartitionSystem) :
    P.toSetSystem.sets.length = P.numPartitions * P.numParts := by
  rw [toSetSystem_eq]
  exact flatMap_range_map_length P.numPartitions P.numParts _

/-- Element membership in the `k`-th block of `P.toSetSystem.sets`: index `k` encodes partition
`k / P.numParts` and block `k % P.numParts`. -/
theorem mem_toSetSystem_sets_getElem (P : HypergraphPartitionSystem)
    (k : Fin P.toSetSystem.sets.length) (x : ℕ) :
    x ∈ P.toSetSystem.sets[k] ↔
      x < P.size ∧ P.part x ((k : ℕ) / P.numParts) = (k : ℕ) % P.numParts := by
  have hk : (k : ℕ) < ((List.range P.numPartitions).flatMap fun i =>
      (List.range P.numParts).map fun j =>
        (List.range P.size).filter fun y => decide (P.part y i = j)).length :=
    k.isLt
  change x ∈ ((List.range P.numPartitions).flatMap fun i =>
      (List.range P.numParts).map fun j =>
        (List.range P.size).filter fun y => decide (P.part y i = j))[k.val]'hk ↔ _
  rw [flatMap_range_map_getElem]
  simp

/-- Each partition of `P` covers `P.toSetSystem` with `P.numParts` blocks, so whenever
`0 < P.numPartitions`, `P.toSetSystem` is coverable with `optCoverSize ≤ P.numParts`. -/
theorem toSetSystem_coverable {P : HypergraphPartitionSystem} (hL : 0 < P.numPartitions) :
    P.toSetSystem.Coverable ∧ P.toSetSystem.optCoverSize ≤ P.numParts := by
  let f : Fin P.numParts ↪ Fin P.toSetSystem.sets.length :=
    ⟨fun j => ⟨j.val, by
      rw [length_toSetSystem_sets]
      exact j.isLt.trans_le (Nat.le_mul_of_pos_left _ hL)⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin P.toSetSystem.sets.length → ℕ) h)⟩
  let C : Finset (Fin P.toSetSystem.sets.length) := Finset.univ.map f
  have hcov : P.toSetSystem.IsCover C := by
    intro x hx
    have hx' : x < P.size := by simpa [toSetSystem_eq] using hx
    have hj : P.part x 0 < P.numParts := P.part_lt x hx' 0 hL
    refine ⟨f ⟨P.part x 0, hj⟩, Finset.mem_map_of_mem f (Finset.mem_univ _), ?_⟩
    rw [mem_toSetSystem_sets_getElem]
    exact ⟨hx', by
      change P.part x (P.part x 0 / P.numParts) = P.part x 0 % P.numParts
      rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]⟩
  have hcard : C.card = P.numParts := by
    simp [C]
  exact ⟨⟨C, hcov⟩, (Cslib.Complexity.SetSystem.optCoverSize_le hcov).trans_eq hcard⟩

/-- **Set-system anti-cover bridge**: if `P.Separates ℓ`, then every cover `C` of `P.toSetSystem`
of size at most `ℓ` contains two distinct blocks from the same partition
(`(k₁ : ℕ) / P.numParts = (k₂ : ℕ) / P.numParts` and
`(k₁ : ℕ) % P.numParts ≠ (k₂ : ℕ) % P.numParts`). -/
theorem exists_same_partition_of_isCover_toSetSystem {P : HypergraphPartitionSystem} {ℓ : ℕ}
    (hsep : P.Separates ℓ) {C : Finset (Fin P.toSetSystem.sets.length)}
    (hcov : P.toSetSystem.IsCover C) (hcard : C.card ≤ ℓ) :
    ∃ k₁ ∈ C, ∃ k₂ ∈ C,
      (k₁ : ℕ) / P.numParts = (k₂ : ℕ) / P.numParts ∧
      (k₁ : ℕ) % P.numParts ≠ (k₂ : ℕ) % P.numParts := by
  let C' : Finset (ℕ × ℕ) :=
    C.image fun k : Fin P.toSetSystem.sets.length => ((k : ℕ) / P.numParts, (k : ℕ) % P.numParts)
  have hC' : ∀ p ∈ C', p.1 < P.numPartitions := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hp
    have hk : (k : ℕ) < P.numPartitions * P.numParts := by
      simpa [length_toSetSystem_sets] using k.isLt
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm P.numPartitions P.numParts ▸ hk)
  have hcov' : ∀ x < P.size, ∃ p ∈ C', P.part x p.1 = p.2 := by
    intro x hx
    obtain ⟨k, hkC, hxk⟩ := hcov x (by simpa [toSetSystem_eq] using hx)
    exact ⟨((k : ℕ) / P.numParts, (k : ℕ) % P.numParts),
      Finset.mem_image_of_mem _ hkC, ((mem_toSetSystem_sets_getElem P k x).1 hxk).2⟩
  obtain ⟨p, hp, q, hq, h1, h2⟩ :=
    P.exists_same_partition_of_covers hsep C' hC' (Finset.card_image_le.trans hcard) hcov'
  obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨k₁, hk₁, k₂, hk₂, h1, h2⟩

end HypergraphPartitionSystem

/-- Fuel-capped `SetSystem` materialization of the three-stage explicit partition system. -/
def explicitPartitionSetSystemCapped (p : PartitionParams) (M : ℕ) : Cslib.Complexity.SetSystem :=
  let r := stage1Bound p.numPartitions p.target
  let primes := stage1Primes p.numPartitions p.target
  let A₁ := antiUniversalTableCapped r p.numParts p.bucketCap M
  let u := min M (explicitSize p)
  let L := min M p.numPartitions
  ⟨List.range u,
    (List.range L).flatMap fun i =>
      (List.range p.numParts).map fun j =>
        (List.range u).filter fun x => decide (explicitPartEval p primes A₁ x i = j)⟩

/-- Defining equation for `explicitPartitionSetSystemCapped`. -/
theorem explicitPartitionSetSystemCapped_eq_def (p : PartitionParams) (M : ℕ) :
    explicitPartitionSetSystemCapped p M =
      let r := stage1Bound p.numPartitions p.target
      let primes := stage1Primes p.numPartitions p.target
      let A₁ := antiUniversalTableCapped r p.numParts p.bucketCap M
      let u := min M (explicitSize p)
      let L := min M p.numPartitions
      ⟨List.range u,
        (List.range L).flatMap fun i =>
          (List.range p.numParts).map fun j =>
            (List.range u).filter fun x => decide (explicitPartEval p primes A₁ x i = j)⟩ := by rfl

/-- When the unary cap `M` dominates `explicitSize p`, `p.numPartitions`, `stage3Size`, and
`(r * D) ^ min r t`, `explicitPartitionSetSystemCapped p M` equals
`(explicitPartitionSystem p hD).toSetSystem`. -/
theorem explicitPartitionSetSystemCapped_eq {p : PartitionParams} (hD : 2 ≤ p.numParts) {M : ℕ}
    (hW : (stage1Bound p.numPartitions p.target * p.numParts) ^
      min (stage1Bound p.numPartitions p.target) p.bucketCap ≤ M)
    (hu₁ : stage3Size (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap ≤ M)
    (hu : explicitSize p ≤ M) (hL : p.numPartitions ≤ M) :
    explicitPartitionSetSystemCapped p M = (explicitPartitionSystem p hD).toSetSystem := by
  rw [explicitPartitionSetSystemCapped_eq_def, HypergraphPartitionSystem.toSetSystem_eq,
    explicitPartitionSystem_size, explicitPartitionSystem_numPartitions,
    explicitPartitionSystem_numParts]
  dsimp only
  rw [antiUniversalTableCapped_eq hW hu₁, Nat.min_eq_right hu, Nat.min_eq_right hL]
  simp only [explicitPartitionSystem_part]

/-- Framed unary encoding of lists of Stage 3 coordinate-color tuples. -/
abbrev encTupleList : List (List (ℕ × ℕ)) ↪ List Bool :=
  encList (encList (encProd encUnary encUnary))

/-- Framed unary encoding of two-dimensional tables of natural numbers (such as anti-universal
color tables and agreement-sampler tuple families). -/
abbrev encUnaryTable : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

/-- Framed unary encoding of the Stage 3 parameter quadruple `(((r, D), t), M)`. -/
abbrev encStage3Input : (((ℕ × ℕ) × ℕ) × ℕ) ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encUnary) encUnary

/-! ### Stage 1 and Stage 2 polynomial-time certificates -/

/-- Polynomial-time computability of `stage1Count`. -/
@[fun_prop]
theorem computableInPolyTime_stage1Count :
    ComputableInPolyTime (fun p : PartitionParams => stage1Count p.numPartitions p.target)
      encPartitionParams encUnary := by
  have h : (fun p : PartitionParams => stage1Count p.numPartitions p.target) =
      fun p => p.target * p.target * (Nat.clog 2 p.numPartitions + 1) + 1 :=
    funext fun p => stage1Count_eq _ _
  rw [h]
  polytime

/-- Polynomial-time computability of `stage1Bound`. -/
@[fun_prop]
theorem computableInPolyTime_stage1Bound :
    ComputableInPolyTime (fun p : PartitionParams => stage1Bound p.numPartitions p.target)
      encPartitionParams encUnary := by
  have h : (fun p : PartitionParams => stage1Bound p.numPartitions p.target) =
      fun p => (stage1Count p.numPartitions p.target + 1) *
        (2 * Nat.clog 2 (stage1Count p.numPartitions p.target + 1) + 4) :=
    funext fun p => stage1Bound_eq _ _
  have _ : ComputableInPolyTime
      (fun p : PartitionParams => Nat.clog 2 (stage1Count p.numPartitions p.target + 1))
      encPartitionParams encUnary :=
    binary_clog_two.comp (unary_to_binary.comp (by polytime))
  rw [h]
  polytime

/-- Polynomial-time computability of `stage1Primes`. -/
@[fun_prop]
theorem computableInPolyTime_stage1Primes :
    ComputableInPolyTime (fun p : PartitionParams => stage1Primes p.numPartitions p.target)
      encPartitionParams (encList encUnary) := by
  have h : (fun p : PartitionParams => stage1Primes p.numPartitions p.target) =
      fun p => ((List.range (stage1Bound p.numPartitions p.target + 1)).filter
        fun q => decide q.Prime).take (stage1Count p.numPartitions p.target) :=
    funext fun p => stage1Primes_eq _ _
  have _ : ComputableInPolyTime (fun q : PartitionParams × ℕ => decide q.2.Prime)
      (encProd encPartitionParams encUnary) encBool := unary_decide_prime.comp (.snd _ _)
  rw [h]
  polytime

/-- Polynomial-time computability of `stage2Prime`. -/
@[fun_prop]
theorem computableInPolyTime_stage2Prime :
    ComputableInPolyTime (fun q : ℕ × ℕ => stage2Prime q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  have h : (fun q : ℕ × ℕ => stage2Prime q.1 q.2) =
      fun q => Cslib.bertrandPrime ((if decide (q.1 ≤ q.2 * q.2) then q.2 * q.2 else q.1) + 1) := by
    funext q
    rw [stage2Prime_eq]
    simp [max_def]
  rw [h]
  exact unary_bertrandPrime (by polytime)

private theorem computableInPolyTime_evalPolyMod :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => evalPolyMod q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) encUnary) encNat := by
  let encIn := encProd (encProd encUnary (encList encNat)) encUnary
  let encP := encProd encNat encNat
  let encSt := encProd encNat encNat
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        if decide (q.1.1.1 = 0) then (0, 0)
        else ((q.1.2.1 + q.2 * q.1.2.2) % q.1.1.1, (q.1.2.2 * q.1.1.2) % q.1.1.1))
      (encProd (encProd encP encSt) encNat) encSt :=
    ite' (by polytime) (const (0, 0))
      ((binary_mod' (by fun_prop) (by fun_prop)).prod (binary_mod' (by fun_prop) (by fun_prop)))
  have hfold := foldlWith_inv (encIn := encIn) (encA := encNat) (encB := encSt)
    (encL := encList encNat) (encP := encP)
    (par := fun q => (q.1.1, q.2)) (list := fun q => q.1.2)
    (init := fun q => if decide (q.1.1 = 0) then (0, 0) else (0, 1 % q.1.1))
    (step := fun par st c =>
      if decide (par.1 = 0) then (0, 0)
      else ((st.1 + c * st.2) % par.1, (st.2 * par.2) % par.1))
    (by fun_prop) (by fun_prop)
    (ite' (by polytime) (const (0, 0))
      ((const 0).prod (binary_mod' (const 1) (unary_to_binary.comp (by fun_prop)))))
    hstep (inv := fun q st => st.1 ≤ q.1.1 ∧ st.2 ≤ q.1.1)
    (fun q => by
      split_ifs with h0
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨Nat.zero_le _, (Nat.mod_lt _ (Nat.pos_of_ne_zero (by simpa using h0))).le⟩)
    (fun q _ _ _ _ => by
      dsimp only; split_ifs with h0
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · have hp : 0 < q.1.1 := Nat.pos_of_ne_zero (by simpa using h0)
        exact ⟨(Nat.mod_lt _ hp).le, (Nat.mod_lt _ hp).le⟩)
    (size := fun q => 2 * (encNat q.1.1).length + 1 + (encNat q.1.1).length)
    (by
      have _ : PolyBounded (fun q : (ℕ × List ℕ) × ℕ => (encIn q).length)
          (fun q => (encNat q.1.1).length) :=
        (unary_to_binary.comp ((fst encUnary (encList encNat)).comp
          (fst _ encUnary))).polyBounded_length
      growth_poly)
    (fun q st hinv => by
      have h1 := length_encNat_mono hinv.1
      have h2 := length_encNat_mono hinv.2
      enc_len [encSt])
  rw [show (fun q : (ℕ × List ℕ) × ℕ => evalPolyMod q.1.1 q.1.2 q.2) = fun q =>
      (q.1.2.foldl (fun st c => if decide (q.1.1 = 0) then (0, 0)
        else ((st.1 + c * st.2) % q.1.1, (st.2 * q.2) % q.1.1))
        (if decide (q.1.1 = 0) then (0, 0) else (0, 1 % q.1.1))).1 from funext fun q => by
    rw [evalPolyMod_eq]
    by_cases h0 : q.1.1 = 0
    · simp only [h0, ↓reduceIte, decide_true]
      clear hfold hstep
      exact (List.rec rfl (fun _ _ ih => ih) q.1.2 :
        (q.1.2.foldl (fun _ _ => (0, 0)) (0, 0)).1 = 0).symm
    · simp [h0]]
  exact (fst encNat encNat).comp hfold

/-! ### Stage 3 polynomial-time certificates -/

/-- Polynomial-time computability of `stage3Size`. -/
@[fun_prop]
theorem computableInPolyTime_stage3Size :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => stage3Size q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat := by
  let encIn := encProd (encProd encUnary encUnary) encUnary
  have ht' : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min q.1.1 q.2) encIn encUnary := by
    rw [show (fun q : (ℕ × ℕ) × ℕ => min q.1.1 q.2) =
      fun q => if decide (q.1.1 ≤ q.2) then q.1.1 else q.2 from
        funext fun q => by simp [min_def]]
    polytime
  have hW := binary_pow' (unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 * q.1.2) encIn encUnary)) ht'
  have hDt := binary_pow' (unary_to_binary.comp (by fun_prop :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encIn encUnary)) ht'
  have hDm1t := binary_pow' (unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 - 1) encIn encUnary)) ht'
  have hq := binary_div' (binary_sub' (binary_add' hDt hDm1t) (const 1)) hDm1t
  have hlog := binary_add' (binary_clog_two_nat' (binary_add' hW (const 1))) (const 1)
  rw [show (fun q : (ℕ × ℕ) × ℕ => stage3Size q.1.1 q.1.2 q.2) = fun q =>
      ((q.1.2 ^ min q.1.1 q.2 + (q.1.2 - 1) ^ min q.1.1 q.2 - 1) / (q.1.2 - 1) ^ min q.1.1 q.2) *
        (Nat.clog 2 ((q.1.1 * q.1.2) ^ min q.1.1 q.2 + 1) + 1) from
    funext fun q => stage3Size_eq q.1.1 q.1.2 q.2]
  exact binary_mul' hq hlog

private theorem computableInPolyTime_condScore :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) => condScore q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encUnary)) (encList (encProd encUnary encUnary)))
      encNat := by
  let encIn := encProd (encProd encUnary (encList encUnary)) (encList (encProd encUnary encUnary))
  have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) =>
      q.2.any fun p => decide (p.1 < q.1.2.length) && decide (q.1.2.getD p.1 q.1.1 = p.2))
      encIn encBool := by polytime
  have hpow1 := binary_pow' (unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) => q.1.1 - 1) encIn encUnary))
    (by polytime : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) =>
      q.2.countP fun p => decide (q.1.2.length ≤ p.1)) encIn encUnary)
  have hpow2 := binary_pow' (unary_to_binary.comp (by fun_prop :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) => q.1.1) encIn encUnary))
    (by polytime : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) =>
      q.2.countP fun p => decide (p.1 < q.1.2.length)) encIn encUnary)
  rw [show (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) => condScore q.1.1 q.1.2 q.2) = fun q =>
      if q.2.any (fun p => decide (p.1 < q.1.2.length) && decide (q.1.2.getD p.1 q.1.1 = p.2))
      then 0 else (q.1.1 - 1) ^ (q.2.countP fun p => decide (q.1.2.length ≤ p.1)) *
        q.1.1 ^ (q.2.countP fun p => decide (p.1 < q.1.2.length)) from
    funext fun q => condScore_eq_pow q.1.1 q.1.2 q.2]
  exact ite' h1 (const 0) (binary_mul' hpow1 hpow2)

private theorem totalCondScore_le_two_pow (D : ℕ) (rem : List (List (ℕ × ℕ))) (v : List ℕ) :
    totalCondScore D rem v ≤ 2 ^ (rem.length + (rem.map List.length).sum * (D + 1)) := by
  have hcell (ts : List (ℕ × ℕ)) : condScore D v ts ≤ D ^ ts.length := by
    induction ts with
    | nil => simp [condScore_eq]
    | cons p ps ih =>
      rw [condScore_eq, List.map_cons, List.prod_cons, ← condScore_eq, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (by split_ifs <;> omega) ih
  have hsum : totalCondScore D rem v ≤ rem.length * (D + 1) ^ (rem.map List.length).sum := by
    rw [totalCondScore_eq]
    exact (List.sum_le_sum fun ts hts => (hcell ts).trans <|
      (Nat.pow_le_pow_left (Nat.le_succ D) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _)
          (List.le_sum_of_mem (List.mem_map_of_mem hts)))).trans_eq (by simp)
  have h2 : (D + 1) ^ (rem.map List.length).sum ≤ 2 ^ ((rem.map List.length).sum * (D + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  exact hsum.trans ((Nat.mul_le_mul (Nat.lt_two_pow_self).le h2).trans_eq (pow_add _ _ _).symm)

/-- Polynomial-time computability of `totalCondScore`. -/
theorem computableInPolyTime_totalCondScore :
    ComputableInPolyTime (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ =>
      totalCondScore q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encTupleList) (encList encUnary)) encNat := by
  let encIn := encProd (encProd encUnary encTupleList) (encList encUnary)
  have harg : ComputableInPolyTime
      (fun p : ((ℕ × List (List (ℕ × ℕ))) × List ℕ) × List (ℕ × ℕ) =>
        ((p.1.1.1, p.1.2), p.2))
      (encProd encIn (encList (encProd encUnary encUnary)))
      (encProd (encProd encUnary (encList encUnary)) (encList (encProd encUnary encUnary))) := by
    fun_prop
  have hmap := mapWith (computableInPolyTime_condScore.comp harg) id' (by fun_prop :
    ComputableInPolyTime (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ => q.1.2)
      encIn encTupleList)
  rw [show (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ => totalCondScore q.1.1 q.1.2 q.2) =
    fun q => (q.1.2.map (condScore q.1.1 q.2)).sum from funext fun q => totalCondScore_eq _ _ _]
  exact binary_sum.comp hmap

/-- Polynomial-time computability of `pickBestColor`. -/
theorem computableInPolyTime_pickBestColor :
    ComputableInPolyTime (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ =>
      pickBestColor q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encTupleList) (encList encUnary)) encUnary := by
  let encIn := encProd (encProd encUnary encTupleList) (encList encUnary)
  let encSt := encProd encUnary encNat
  have hsc : ComputableInPolyTime
      (fun p : (((ℕ × List (List (ℕ × ℕ))) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        totalCondScore p.1.1.1.1 p.1.1.1.2 (p.1.1.2 ++ [p.2]))
      (encProd (encProd encIn encSt) encUnary) encNat :=
    computableInPolyTime_totalCondScore.comp (by polytime : ComputableInPolyTime
      (fun p : (((ℕ × List (List (ℕ × ℕ))) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        (p.1.1.1, p.1.1.2 ++ [p.2]))
      (encProd (encProd encIn encSt) encUnary) encIn)
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × List (List (ℕ × ℕ))) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        if decide (p.1.2.2 < totalCondScore p.1.1.1.1 p.1.1.1.2 (p.1.1.2 ++ [p.2]))
        then (p.2, totalCondScore p.1.1.1.1 p.1.1.1.2 (p.1.1.2 ++ [p.2])) else p.1.2)
      (encProd (encProd encIn encSt) encUnary) encSt :=
    ite' (binary_lt' (by fun_prop) hsc)
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × List (List (ℕ × ℕ))) × List ℕ) × (ℕ × ℕ)) × ℕ => p.2)
        (encProd (encProd encIn encSt) encUnary) encUnary).prod hsc) (by fun_prop)
  have hS_poly : PolyBounded (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ => (encIn q).length)
      (fun q => (q.1.2.map List.length).sum) :=
    ((by fun_prop : ComputableInPolyTime
        (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ => q.1.2)
        encIn encTupleList).polyBounded_length).mono fun q =>
      (List.sum_le_sum fun ts _ => length_le_length_encList _ ts).trans
        (sum_length_le_length_encList (enc := encList (encProd encUnary encUnary)) q.1.2)
  have hfold := foldlWith_inv (encIn := encIn) (encA := encUnary) (encB := encSt)
    (encL := encList encUnary) (encP := encIn) (par := id) (list := fun q => List.range q.1.1)
    (init := fun _ => (0, 0))
    (step := fun q b c =>
      if decide (b.2 < totalCondScore q.1.1 q.1.2 (q.2 ++ [c]))
      then (c, totalCondScore q.1.1 q.1.2 (q.2 ++ [c])) else b)
    (by fun_prop) (by polytime) (const (0, 0)) hstep
    (inv := fun q b => b.1 ≤ q.1.1 ∧
      b.2 ≤ 2 ^ (q.1.2.length + (q.1.2.map List.length).sum * (q.1.1 + 1)))
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun q b c hc hinv => by
      split_ifs
      · exact ⟨(List.mem_range.1 hc).le, totalCondScore_le_two_pow _ _ _⟩
      · exact hinv)
    (size := fun q => 2 * q.1.1 + 1 +
      (q.1.2.length + (q.1.2.map List.length).sum * (q.1.1 + 1) + 1))
    (by growth_poly)
    (fun q b hinv => by
      have h1 : (encUnary b.1).length ≤ q.1.1 := by simpa using hinv.1
      have h2 : (encNat b.2).length ≤
          q.1.2.length + (q.1.2.map List.length).sum * (q.1.1 + 1) + 1 := by
        rw [length_encNat_eq_size, Nat.size_le]
        exact hinv.2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      enc_len [encSt])
  rw [show (fun q : (ℕ × List (List (ℕ × ℕ))) × List ℕ => pickBestColor q.1.1 q.1.2 q.2) =
      fun q => ((List.range q.1.1).foldl (fun b c =>
        if decide (b.2 < totalCondScore q.1.1 q.1.2 (q.2 ++ [c]))
        then (c, totalCondScore q.1.1 q.1.2 (q.2 ++ [c])) else b) (0, 0)).1 from
    funext fun q => by simp [pickBestColor_eq]]
  exact (fst encUnary encNat).comp hfold

/-- Polynomial-time computability of `greedyNextVec`. -/
theorem computableInPolyTime_greedyNextVec :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List (List (ℕ × ℕ)) => greedyNextVec q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encTupleList) (encList encUnary) := by
  let encIn := encProd (encProd encUnary encUnary) encTupleList
  have hpick : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List (ℕ × ℕ))) × List ℕ) × ℕ =>
        pickBestColor p.1.1.1.2 p.1.1.2 p.1.2)
      (encProd (encProd encIn (encList encUnary)) encUnary) encUnary :=
    computableInPolyTime_pickBestColor.comp (by fun_prop : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List (ℕ × ℕ))) × List ℕ) × ℕ => ((p.1.1.1.2, p.1.1.2), p.1.2))
      (encProd (encProd encIn (encList encUnary)) encUnary)
      (encProd (encProd encUnary encTupleList) (encList encUnary)))
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List (ℕ × ℕ))) × List ℕ) × ℕ =>
        p.1.2 ++ [pickBestColor p.1.1.1.2 p.1.1.2 p.1.2])
      (encProd (encProd encIn (encList encUnary)) encUnary) (encList encUnary) :=
    (ComputableInDegree.listAppend encUnary).computableInPolyTime.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × List (List (ℕ × ℕ))) × List ℕ) × ℕ => p.1.2)
        (encProd (encProd encIn (encList encUnary)) encUnary) (encList encUnary)).prod
        ((cons encUnary).comp (hpick.prod (const []))))
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encList encUnary)
    (encL := encList encUnary) (encP := encIn) (par := id) (list := fun q => List.range q.1.1)
    (init := fun _ => []) (step := fun q v _ => v ++ [pickBestColor q.1.2 q.2 v])
    id' (by polytime) (const []) hstep
    (invariant := fun q consumed v => v.length = consumed.length ∧ ∀ c ∈ v, c ≤ q.1.2)
    (fun _ => ⟨rfl, by simp⟩)
    (fun q _ v _ _ hinv => ⟨by simp [hinv.1], fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact hinv.2 c hc
      · rw [List.mem_singleton.1 hc]
        rcases Nat.eq_zero_or_pos q.1.2 with h0 | hpos
        · simp [pickBestColor_eq, h0]
        · exact (pickBestColor_spec hpos q.2 v).1.le⟩)
    (size := fun q => q.1.1 * (2 * q.1.2 + 1)) (by growth_poly)
    (fun q _ v hpre hinv => length_encList_unary_le
      (hinv.1.le.trans (by simpa only [List.length_range] using hpre.length_le)) hinv.2)).1
  rw [show (fun q : (ℕ × ℕ) × List (List (ℕ × ℕ)) => greedyNextVec q.1.1 q.1.2 q.2) =
      fun q => (List.range q.1.1).foldl (fun v _ => v ++ [pickBestColor q.1.2 q.2 v]) [] from
    funext fun q => greedyNextVec_eq _ _ _]
  exact hfold

/-- Polynomial-time computability of `enumBadTuplesCapped`. -/
theorem computableInPolyTime_enumBadTuplesCapped :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      enumBadTuplesCapped q.1.1.1 q.1.1.2 q.1.2 q.2)
      encStage3Input encTupleList := by
  let encIn := encStage3Input
  have hcap : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => min q.2 ((q.1.1.1 * q.1.1.2) ^ q.1.2)) encIn encUnary :=
    binary_min_unary' (by fun_prop) (binary_pow' (unary_to_binary.comp (by polytime)) (by fun_prop))
  have hdigs : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        (Cslib.Radix.baseDigits (p.1.1.1.1 * p.1.1.1.2) p.1.1.2 p.2).map fun x =>
          min (p.1.1.1.1 * p.1.1.1.2) x)
      (encProd encIn encUnary) (encList encUnary) := by
    have hraw : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
          Cslib.Radix.baseDigits (p.1.1.1.1 * p.1.1.1.2) p.1.1.2 p.2)
        (encProd encIn encUnary) (encList encNat) :=
      baseDigits' (unary_to_binary.comp (by polytime)) (by fun_prop)
        (unary_to_binary.comp (by fun_prop))
    have hprod_u : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.1 * p.1.1.1.1.2)
        (encProd (encProd encIn encUnary) encNat) encUnary := by polytime
    exact mapWith (binary_min_unary' hprod_u (snd (encProd encIn encUnary) encNat)) id' hraw
  have hcode : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        ((Cslib.Radix.baseDigits (p.1.1.1.1 * p.1.1.1.2) p.1.1.2 p.2).map fun x =>
          min (p.1.1.1.1 * p.1.1.1.2) x).map fun x => (x / p.1.1.1.2, x % p.1.1.1.2))
      (encProd encIn encUnary) (encList (encProd encUnary encUnary)) := by
    have _ := hdigs
    polytime
  have hbranch : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ((List.range (min q.2 ((q.1.1.1 * q.1.1.2) ^ q.1.2))).map fun code =>
          ((Cslib.Radix.baseDigits (q.1.1.1 * q.1.1.2) q.1.2 code).map fun x =>
            min (q.1.1.1 * q.1.1.2) x).map fun x => (x / q.1.1.2, x % q.1.1.2)).filter
          hasDistinctCoords) encIn encTupleList := by
    have _ := mapWith hcode id' (range.comp hcap)
    polytime [hasDistinctCoords]
  have hite := ite' (by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      decide (q.1.1.1 * q.1.1.2 = 0)) encIn encBool) (const []) hbranch
  have heq : (fun q : ((ℕ × ℕ) × ℕ) × ℕ => enumBadTuplesCapped q.1.1.1 q.1.1.2 q.1.2 q.2) =
      fun q => if decide (q.1.1.1 * q.1.1.2 = 0) then [] else
        ((List.range (min q.2 ((q.1.1.1 * q.1.1.2) ^ q.1.2))).map fun code =>
          ((Cslib.Radix.baseDigits (q.1.1.1 * q.1.1.2) q.1.2 code).map fun x =>
            min (q.1.1.1 * q.1.1.2) x).map fun x => (x / q.1.1.2, x % q.1.1.2)).filter
          hasDistinctCoords := by
    funext q
    rw [enumBadTuplesCapped_eq_def]
    by_cases h0 : q.1.1.1 * q.1.1.2 = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < q.1.1.1 * q.1.1.2 := Nat.pos_of_ne_zero h0
      congr 1
      refine List.map_congr_left fun code _ => ?_
      congr 1
      symm
      exact (List.map_congr_left fun x hx =>
        Nat.min_eq_right (Cslib.Radix.mem_baseDigits_lt hpos q.1.2 code x hx).le).trans
        (List.map_id _)
  rw [heq]
  exact hite

private theorem computableInPolyTime_antiUniversalTableStep :
    let encSt := encProd encUnaryTable encTupleList
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × List (List (ℕ × ℕ)))) × ℕ =>
        let v := greedyNextVec p.1.1.1.1.1 p.1.1.1.1.2 p.1.2.2
        (p.1.2.1 ++ [v], p.1.2.2.filter (vecHitsTuple p.1.1.1.1.2 v)))
      (encProd (encProd encStage3Input encSt) encUnary) encSt := by
  let encSt := encProd encUnaryTable encTupleList
  let encP := encProd (encProd encStage3Input encSt) encUnary
  have hg_call : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × List (List (ℕ × ℕ)))) × ℕ =>
        greedyNextVec p.1.1.1.1.1 p.1.1.1.1.2 p.1.2.2)
      encP (encList encUnary) :=
    computableInPolyTime_greedyNextVec.comp (by fun_prop : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × List (List (ℕ × ℕ)))) × ℕ =>
        ((p.1.1.1.1.1, p.1.1.1.1.2), p.1.2.2))
      encP (encProd (encProd encUnary encUnary) encTupleList))
  have hvec_app : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × List (List (ℕ × ℕ)))) × ℕ =>
        p.1.2.1 ++ [greedyNextVec p.1.1.1.1.1 p.1.1.1.1.2 p.1.2.2])
      encP encUnaryTable :=
    (ComputableInDegree.listAppend (encList encUnary)).computableInPolyTime.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × List (List (ℕ × ℕ)))) × ℕ => p.1.2.1)
        encP encUnaryTable).prod ((cons (encList encUnary)).comp (hg_call.prod (const []))))
  have hhit : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × List (ℕ × ℕ) => vecHitsTuple q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encUnary)) (encList (encProd encUnary encUnary)))
      encBool := by polytime [vecHitsTuple]
  exact hvec_app.prod (filterWith hhit
    ((by fun_prop : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × (List (List ℕ) × List (List (ℕ × ℕ)))) × ℕ =>
        p.1.1.1.1.2) encP encUnary).prod hg_call) (by fun_prop))

/-- Polynomial-time computability of the Stage 3 capped anti-universal table builder. -/
@[fun_prop]
theorem computableInPolyTime_antiUniversalTableCapped :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      antiUniversalTableCapped q.1.1.1 q.1.1.2 q.1.2 q.2)
      encStage3Input encUnaryTable := by
  let encIn := encStage3Input
  let encSt := encProd encUnaryTable encTupleList
  have ht' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => min q.1.1.1 q.1.2)
      encIn encUnary := by
    rw [show (fun q : ((ℕ × ℕ) × ℕ) × ℕ => min q.1.1.1 q.1.2) =
      fun q => if decide (q.1.1.1 ≤ q.1.2) then q.1.1.1 else q.1.2 from
        funext fun q => by simp [min_def]]
    polytime
  have hu1 := binary_min_unary' (snd (encProd (encProd encUnary encUnary) encUnary) encUnary)
    (computableInPolyTime_stage3Size.comp
      (fst (encProd (encProd encUnary encUnary) encUnary) encUnary))
  have hinit_rem := computableInPolyTime_enumBadTuplesCapped.comp
    (((by fun_prop : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1)
      encIn (encProd encUnary encUnary)).prod ht').prod
      (snd (encProd (encProd encUnary encUnary) encUnary) encUnary))
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encSt)
    (encL := encList encUnary) (encP := encIn) (par := id)
    (list := fun q => List.range (min q.2 (stage3Size q.1.1.1 q.1.1.2 q.1.2)))
    (init := fun q => ([], enumBadTuplesCapped q.1.1.1 q.1.1.2 (min q.1.1.1 q.1.2) q.2))
    (step := fun q st _ =>
      let v := greedyNextVec q.1.1.1 q.1.1.2 st.2
      (st.1 ++ [v], st.2.filter (vecHitsTuple q.1.1.2 v)))
    id' (range.comp hu1) ((const []).prod hinit_rem) computableInPolyTime_antiUniversalTableStep
    (invariant := fun q consumed st =>
      st.1.length = consumed.length ∧
      (∀ v ∈ st.1, v.length = q.1.1.1 ∧ ∀ c ∈ v, c ≤ q.1.1.2) ∧
      (encTupleList st.2).length ≤
        (encTupleList (enumBadTuplesCapped q.1.1.1 q.1.1.2 (min q.1.1.1 q.1.2) q.2)).length)
    (fun _ => ⟨rfl, by simp, le_rfl⟩)
    (fun q _ st _ _ hinv => ⟨by simp [hinv.1], fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        exacts [hinv.2.1 v hv, (List.mem_singleton.1 hv).symm ▸ greedyNextVec_length_and_le _ _ _],
      (length_encList_sublist _ List.filter_sublist).trans hinv.2.2⟩)
    (size := fun q => 2 * (q.2 * (2 * (q.1.1.1 * (2 * q.1.1.2 + 1)) + 1)) + 1 +
      (encTupleList (enumBadTuplesCapped q.1.1.1 q.1.1.2 (min q.1.1.1 q.1.2) q.2)).length)
    (by have _ := hinit_rem.polyBounded_length; growth_poly)
    (fun q consumed st hpre hinv => by
      have hc : consumed.length ≤ min q.2 (stage3Size q.1.1.1 q.1.1.2 q.1.2) := by
        simpa only [List.length_range] using hpre.length_le
      have hlen : st.1.length ≤ q.2 := hinv.1.le.trans (hc.trans (Nat.min_le_left _ _))
      have h1 : (encUnaryTable st.1).length ≤
          q.2 * (2 * (q.1.1.1 * (2 * q.1.1.2 + 1)) + 1) :=
        length_encList_le_mul _ hlen fun v hv =>
          length_encList_unary_le (hinv.2.1 v hv).1.le (hinv.2.1 v hv).2
      enc_len [encSt])).1
  rw [show (fun q : ((ℕ × ℕ) × ℕ) × ℕ => antiUniversalTableCapped q.1.1.1 q.1.1.2 q.1.2 q.2) =
      fun q => ((List.range (min q.2 (stage3Size q.1.1.1 q.1.1.2 q.1.2))).foldl (fun st _ =>
        let v := greedyNextVec q.1.1.1 q.1.1.2 st.2
        (st.1 ++ [v], st.2.filter (vecHitsTuple q.1.1.2 v)))
        ([], enumBadTuplesCapped q.1.1.1 q.1.1.2 (min q.1.1.1 q.1.2) q.2)).1 from
    funext fun q => antiUniversalTableCapped_eq_def _ _ _ _]
  exact (fst _ _).comp hfold

/-! ### Combined `bucketOf`, `explicitPartEval`, `explicitSize`, and `SetSystem` certificates -/

/-- Polynomial-time computability of `bucketOf`. -/
@[fun_prop]
theorem computableInPolyTime_bucketOf :
    ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      bucketOf q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat) encUnary)
      encUnary := by
  let encIn := encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat) encUnary
  have hP_u : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) encIn encUnary :=
    by fun_prop
  have hb_u : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) encIn encUnary :=
    by fun_prop
  have hy_u : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2) encIn encUnary :=
    by fun_prop
  have hcoeffs : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.2 q.1.2)
      encIn (encList encNat) :=
    baseDigits' (encIn := encIn) (unary_to_binary.comp hP_u) (by fun_prop) (by fun_prop)
  have heval := computableInPolyTime_evalPolyMod.comp ((hP_u.prod hcoeffs).prod hy_u)
  have hmod := binary_min_unary' hb_u (binary_mod' heval (unary_to_binary.comp hb_u))
  have hite := ite' (by polytime : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => decide (q.1.1.1.2 = 0)) encIn encBool) (const 0) hmod
  rw [show (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        bucketOf q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) = fun q =>
      if decide (q.1.1.1.2 = 0) then 0 else min q.1.1.1.2
        (evalPolyMod q.1.1.1.1 (Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.2 q.1.2) q.2 %
          q.1.1.1.2) from funext fun q => by
    rw [bucketOf_eq]
    rcases Nat.eq_zero_or_pos q.1.1.1.2 with h0 | hpos
    · simp [h0]
    · simp [hpos.ne', Nat.min_eq_right (Nat.mod_lt _ hpos).le]]
  exact hite

private theorem computableInPolyTime_explicitPartEval_stage1Coord :
    ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        q.2.2 % max 1 (q.1.1.2.getD
          (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1))
      (encProd (encProd (encProd encPartitionParams (encList encUnary))
        encUnaryTable) (encProd encNat encNat)) encUnary := by
  let encIn := encProd (encProd (encProd encPartitionParams (encList encUnary))
    encUnaryTable) (encProd encNat encNat)
  have hT1 := computableInPolyTime_stage1Count.comp (by fun_prop :
    ComputableInPolyTime (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
      q.1.1.1) encIn encPartitionParams)
  have hidx1 : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) encIn encUnary := by
    rw [show (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) = fun q =>
        min (stage1Count q.1.1.1.numPartitions q.1.1.1.target)
          (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) from funext fun q =>
      (Nat.min_eq_right (Nat.mod_lt _ (stage1Count_pos _ _)).le).symm]
    exact binary_min_unary' hT1 (binary_mod' (by fun_prop) (unary_to_binary.comp hT1))
  have hq_raw := listGetDWithInput (by fun_prop : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) => q.1.1.2)
      encIn (encList encUnary)) hidx1 1
  have hq : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        max 1 (q.1.1.2.getD (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1))
      encIn encUnary := by
    rw [show (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        max 1 (q.1.1.2.getD (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1)) =
        fun q => if decide (1 ≤ q.1.1.2.getD
            (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1)
        then q.1.1.2.getD (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1 else 1
      from funext fun q => by simp [max_def]]
    exact ite' (by have _ := hq_raw; polytime) hq_raw (const 1)
  rw [show (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
      q.2.2 % max 1 (q.1.1.2.getD
        (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1)) =
      fun q => min (max 1 (q.1.1.2.getD
          (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1))
        (q.2.2 % max 1 (q.1.1.2.getD
          (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1))
      from funext fun q => (Nat.min_eq_right (Nat.mod_lt _ (by omega)).le).symm]
  exact binary_min_unary' hq (binary_mod' (by fun_prop) (unary_to_binary.comp hq))

/-- Polynomial-time computability of `explicitPartEval` given precomputed `primes` and `A₁`. -/
@[fun_prop]
theorem computableInPolyTime_explicitPartEval :
    ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        explicitPartEval q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encPartitionParams (encList encUnary))
        encUnaryTable) (encProd encNat encNat)) encUnary := by
  let encIn := encProd (encProd (encProd encPartitionParams (encList encUnary))
    encUnaryTable) (encProd encNat encNat)
  have hp : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) => q.1.1.1)
      encIn encPartitionParams := by fun_prop
  have hb : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) => q.1.1.1.buckets)
      encIn encUnary := by fun_prop
  have hT1 := computableInPolyTime_stage1Count.comp hp
  have hP := computableInPolyTime_stage2Prime.comp
    ((computableInPolyTime_stage1Bound.comp hp).prod hb)
  have h2m : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) => 2 * q.1.1.1.halfIndep)
      encIn encUnary := by polytime
  have hH2 := binary_pow' (unary_to_binary.comp hP) h2m
  have hrest := binary_div' ((fst encNat encNat).comp (snd _ _)) (unary_to_binary.comp hT1)
  have hk := computableInPolyTime_bucketOf.comp
    ((((hP.prod hb).prod h2m).prod (binary_mod' hrest hH2)).prod
      computableInPolyTime_explicitPartEval_stage1Coord)
  have hA1 : ComputableInPolyTime
      (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) => q.1.2)
      encIn encUnaryTable := by fun_prop
  have hdigs := baseDigits' (unary_to_binary.comp (length_list' hA1)) hb
    (binary_div' hrest hH2)
  have hres := listGetDWithInput (listGetDWithInput hA1
    (binary_min_unary' (length_list' hA1) (listGetDWithInput hdigs hk 0)) [])
    computableInPolyTime_explicitPartEval_stage1Coord 0
  rw [show (fun q : ((PartitionParams × List ℕ) × List (List ℕ)) × (ℕ × ℕ) =>
        explicitPartEval q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) = fun q =>
      (q.1.2.getD (min q.1.2.length ((Cslib.Radix.baseDigits q.1.2.length q.1.1.1.buckets
        ((q.2.1 / stage1Count q.1.1.1.numPartitions q.1.1.1.target) /
          stage2Prime (stage1Bound q.1.1.1.numPartitions q.1.1.1.target) q.1.1.1.buckets ^
            (2 * q.1.1.1.halfIndep))).getD
        (bucketOf (stage2Prime (stage1Bound q.1.1.1.numPartitions q.1.1.1.target) q.1.1.1.buckets)
          q.1.1.1.buckets (2 * q.1.1.1.halfIndep)
          ((q.2.1 / stage1Count q.1.1.1.numPartitions q.1.1.1.target) %
            stage2Prime (stage1Bound q.1.1.1.numPartitions q.1.1.1.target) q.1.1.1.buckets ^
              (2 * q.1.1.1.halfIndep))
          (q.2.2 % max 1 (q.1.1.2.getD
            (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1)))
        0)) []).getD
        (q.2.2 % max 1 (q.1.1.2.getD
          (q.2.1 % stage1Count q.1.1.1.numPartitions q.1.1.1.target) 1)) 0 from funext fun q => by
    rw [explicitPartEval_eq]
    rcases Nat.eq_zero_or_pos q.1.2.length with h0 | hpos
    · rw [List.length_eq_zero_iff.1 h0]
      simp
    · simp only [Nat.min_eq_right (Cslib.Radix.getD_baseDigits_lt hpos).le]]
  exact hres

/-- Polynomial-time computability of `explicitSize`. -/
@[fun_prop]
theorem computableInPolyTime_explicitSize :
    ComputableInPolyTime explicitSize encPartitionParams encNat := by
  have hP := computableInPolyTime_stage2Prime.comp (computableInPolyTime_stage1Bound.prod
    (encPartitionParams_buckets_polyTime id'))
  have hH2 := binary_pow' (unary_to_binary.comp hP) (by polytime :
    ComputableInPolyTime (fun p : PartitionParams => 2 * p.halfIndep) encPartitionParams encUnary)
  have hu1 := computableInPolyTime_stage3Size.comp
    ((computableInPolyTime_stage1Bound.prod (encPartitionParams_numParts_polyTime id')).prod
      (encPartitionParams_bucketCap_polyTime id'))
  have hu1b := binary_pow' hu1 (encPartitionParams_buckets_polyTime id')
  rw [show explicitSize = fun p => stage1Count p.numPartitions p.target *
      stage2Prime (stage1Bound p.numPartitions p.target) p.buckets ^ (2 * p.halfIndep) *
      stage3Size (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap ^ p.buckets from
    funext explicitSize_eq]
  exact binary_mul' (binary_mul' (unary_to_binary.comp computableInPolyTime_stage1Count) hH2) hu1b

private theorem computableInPolyTime_explicitPartitionBlockCapped :
    let encIn := encProd encPartitionParams encUnary
    ComputableInPolyTime
      (fun s : ((PartitionParams × ℕ) × ℕ) × ℕ =>
        (List.range (min s.1.1.2 (explicitSize s.1.1.1))).filter fun x =>
          decide (explicitPartEval s.1.1.1 (stage1Primes s.1.1.1.numPartitions s.1.1.1.target)
            (antiUniversalTableCapped (stage1Bound s.1.1.1.numPartitions s.1.1.1.target)
              s.1.1.1.numParts s.1.1.1.bucketCap s.1.1.2) x s.1.2 = s.2))
      (encProd (encProd encIn encUnary) encUnary) (encList encNat) := by
  let encIn := encProd encPartitionParams encUnary
  let encS := encProd (encProd encIn encUnary) encUnary
  have hu := binary_min_unary' (snd encPartitionParams encUnary)
    (computableInPolyTime_explicitSize.comp (fst encPartitionParams encUnary))
  have hpre : ComputableInPolyTime (fun q : PartitionParams × ℕ =>
      ((q.1, stage1Primes q.1.numPartitions q.1.target),
        antiUniversalTableCapped (stage1Bound q.1.numPartitions q.1.target)
          q.1.numParts q.1.bucketCap q.2))
      encIn (encProd (encProd encPartitionParams (encList encUnary)) encUnaryTable) :=
    ((fst encPartitionParams encUnary).prod
      (computableInPolyTime_stage1Primes.comp (fst encPartitionParams encUnary))).prod
      (computableInPolyTime_antiUniversalTableCapped.comp
        ((((computableInPolyTime_stage1Bound.comp (fst encPartitionParams encUnary)).prod
          (encPartitionParams_numParts_polyTime (fst encPartitionParams encUnary))).prod
          (encPartitionParams_bucketCap_polyTime (fst encPartitionParams encUnary))).prod
          (snd encPartitionParams encUnary)))
  have htest : ComputableInPolyTime
      (fun t : (((PartitionParams × ℕ) × ℕ) × ℕ) × ℕ =>
        decide (explicitPartEval t.1.1.1.1
          (stage1Primes t.1.1.1.1.numPartitions t.1.1.1.1.target)
          (antiUniversalTableCapped (stage1Bound t.1.1.1.1.numPartitions t.1.1.1.1.target)
            t.1.1.1.1.numParts t.1.1.1.1.bucketCap t.1.1.1.2) t.2 t.1.1.2 = t.1.2))
      (encProd encS encUnary) encBool := by
    have _ := computableInPolyTime_explicitPartEval.comp
      ((hpre.comp (by fun_prop : ComputableInPolyTime
        (fun t : (((PartitionParams × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.1)
        (encProd encS encUnary) encIn)).prod
        ((unary_to_binary.comp (snd encS encUnary)).prod
          (unary_to_binary.comp (by fun_prop : ComputableInPolyTime
            (fun t : (((PartitionParams × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.2)
            (encProd encS encUnary) encUnary))))
    polytime
  have hfilt := filterWith htest id' (range.comp (hu.comp (by fun_prop : ComputableInPolyTime
    (fun s : ((PartitionParams × ℕ) × ℕ) × ℕ => s.1.1) encS encIn)))
  simpa only [Function.comp_def, List.map_id'] using
    mapWith (unary_to_binary.comp (snd encS encUnary)) id' hfilt

/-- Polynomial-time computability of `explicitPartitionSetSystemCapped`. -/
@[fun_prop]
theorem computableInPolyTime_explicitPartitionSetSystemCapped :
    ComputableInPolyTime (fun q : PartitionParams × ℕ => explicitPartitionSetSystemCapped q.1 q.2)
      (encProd encPartitionParams encUnary) Cslib.Complexity.encSetSystem := by
  let encIn := encProd encPartitionParams encUnary
  have hu := binary_min_unary' (snd encPartitionParams encUnary)
    (computableInPolyTime_explicitSize.comp (fst encPartitionParams encUnary))
  have hL := binary_min_unary' (snd encPartitionParams encUnary)
    (encPartitionParams_numPartitions_polyTime (fst encPartitionParams encUnary))
  have hground : ComputableInPolyTime (fun q : PartitionParams × ℕ =>
      List.range (min q.2 (explicitSize q.1))) encIn (encList encNat) := by
    have h1 := mapWith (unary_to_binary.comp (snd encIn encUnary)) id' (range.comp hu)
    simpa only [Function.comp_def, List.map_id'] using h1
  have hsets := flatMapWith (mapWith computableInPolyTime_explicitPartitionBlockCapped id'
    (range.comp (encPartitionParams_numParts_polyTime
      ((fst encPartitionParams encUnary).comp (fst encIn encUnary))))) id' (range.comp hL)
  rw [show (fun q : PartitionParams × ℕ => explicitPartitionSetSystemCapped q.1 q.2) = fun q =>
      ⟨List.range (min q.2 (explicitSize q.1)),
        (List.range (min q.2 q.1.numPartitions)).flatMap fun i =>
          (List.range q.1.numParts).map fun j =>
            (List.range (min q.2 (explicitSize q.1))).filter fun x =>
              decide (explicitPartEval q.1 (stage1Primes q.1.numPartitions q.1.target)
                (antiUniversalTableCapped (stage1Bound q.1.numPartitions q.1.target)
                  q.1.numParts q.1.bucketCap q.2) x i = j)⟩ from
    funext fun q => explicitPartitionSetSystemCapped_eq_def q.1 q.2]
  exact Cslib.Complexity.encSetSystem_mk_polyTime hground hsets

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Non-vacuity check: capped `SetSystem` materialization respects the universe cap, matches
-- `(explicitPartitionSystem p hD).toSetSystem` once the cap dominates the construction sizes,
-- and satisfies partition coverability (`optCoverSize ≤ p.numParts`).
private example :
    let p : PartitionParams := ⟨4, 3, 2, 1, 1, 1⟩
    let r := stage1Bound p.numPartitions p.target
    let M :=
      max (max ((r * p.numParts) ^ min r p.bucketCap) (stage3Size r p.numParts p.bucketCap))
        (max (explicitSize p) p.numPartitions)
    let P := explicitPartitionSystem p (by decide)
    (explicitPartitionSetSystemCapped p 5).ground.length ≤ 5 ∧
      explicitPartitionSetSystemCapped p M = P.toSetSystem ∧
      P.toSetSystem.Coverable ∧
      P.toSetSystem.optCoverSize ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [explicitPartitionSetSystemCapped_eq_def]
    simp
  · exact explicitPartitionSetSystemCapped_eq (by decide)
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  · simpa using HypergraphPartitionSystem.toSetSystem_coverable
      (P := explicitPartitionSystem ⟨4, 3, 2, 1, 1, 1⟩ (by decide)) (by simp)

end Cslib.PCP
